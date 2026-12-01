(* Distributed under the terms of the MIT license. *)
(** Native mutual fixpoints: simultaneous abstraction of source recursor names
    and the exact substitution equation for unfolding the resulting block. *)
From Stdlib Require Import List Bool Lia.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonTerm LeanQuotient.
Import ListNotations.

Fixpoint mutual_ref_index (refs : list (kername * nat)) (key : kername) : option nat :=
 match refs with
 | [] => None
 | (name,j)::rest => if Kername.eqb key name then Some j else mutual_ref_index rest key
 end.

Fixpoint mutual_bind_refs (refs : list (kername * nat)) (width : nat) (depth : nat) (t : term) : term :=
 match t with
 | tRel i => tRel (if Nat.leb depth i then width + i else i)
 | tConst key u => match mutual_ref_index refs key with
     | Some j => tRel (depth + j) | None => tConst key u end
 | tEvar ev xs => tEvar ev (map (mutual_bind_refs refs width depth) xs)
 | tCast a ck b => tCast (mutual_bind_refs refs width depth a) ck (mutual_bind_refs refs width depth b)
 | tProd na a b => tProd na (mutual_bind_refs refs width depth a) (mutual_bind_refs refs width (S depth) b)
 | tLambda na a b => tLambda na (mutual_bind_refs refs width depth a) (mutual_bind_refs refs width (S depth) b)
 | tLetIn na a ty b => tLetIn na (mutual_bind_refs refs width depth a) (mutual_bind_refs refs width depth ty) (mutual_bind_refs refs width (S depth) b)
 | tApp f xs => tApp (mutual_bind_refs refs width depth f) (map (mutual_bind_refs refs width depth) xs)
 | tCase ci p c bs => tCase ci
     {| puinst := puinst p; pparams := map (mutual_bind_refs refs width depth) (pparams p);
        pcontext := pcontext p; preturn := mutual_bind_refs refs width (List.length (pcontext p) + depth) (preturn p);
        pinvert := option_map (map (mutual_bind_refs refs width depth)) (pinvert p) |}
     (mutual_bind_refs refs width depth c)
     (map (fun b => {| bcontext := bcontext b;
         bbody := mutual_bind_refs refs width (List.length (bcontext b) + depth) (bbody b) |}) bs)
 | tProj p c => tProj p (mutual_bind_refs refs width depth c)
 | tFix ds j => tFix (map (map_def (mutual_bind_refs refs width depth) (mutual_bind_refs refs width (List.length ds + depth))) ds) j
 | tCoFix ds j => tCoFix (map (map_def (mutual_bind_refs refs width depth) (mutual_bind_refs refs width (List.length ds + depth))) ds) j
 | tArray u xs d ty => tArray u (map (mutual_bind_refs refs width depth) xs) (mutual_bind_refs refs width depth d) (mutual_bind_refs refs width depth ty)
 | tStr n p x => tStr n p (mutual_bind_refs refs width depth x)
 | t => t
 end.

Fixpoint mutual_expand_refs (refs : list (kername * nat)) (values : list term) (depth : nat) (t : term) : term :=
 match t with
 | tConst key u => match mutual_ref_index refs key with
     | Some j => match nth_error values j with
         | Some value => lift0 depth value | None => tConst key u end
     | None => tConst key u end
 | tEvar ev xs => tEvar ev (map (mutual_expand_refs refs values depth) xs)
 | tCast a ck b => tCast (mutual_expand_refs refs values depth a) ck (mutual_expand_refs refs values depth b)
 | tProd na a b => tProd na (mutual_expand_refs refs values depth a) (mutual_expand_refs refs values (S depth) b)
 | tLambda na a b => tLambda na (mutual_expand_refs refs values depth a) (mutual_expand_refs refs values (S depth) b)
 | tLetIn na a ty b => tLetIn na (mutual_expand_refs refs values depth a) (mutual_expand_refs refs values depth ty) (mutual_expand_refs refs values (S depth) b)
 | tApp f xs => mkApps (mutual_expand_refs refs values depth f) (map (mutual_expand_refs refs values depth) xs)
 | tCase ci p c bs => tCase ci
     {| puinst := puinst p; pparams := map (mutual_expand_refs refs values depth) (pparams p);
        pcontext := pcontext p; preturn := mutual_expand_refs refs values (List.length (pcontext p) + depth) (preturn p);
        pinvert := option_map (map (mutual_expand_refs refs values depth)) (pinvert p) |}
     (mutual_expand_refs refs values depth c)
     (map (fun b => {| bcontext := bcontext b;
         bbody := mutual_expand_refs refs values (List.length (bcontext b) + depth) (bbody b) |}) bs)
 | tProj p c => tProj p (mutual_expand_refs refs values depth c)
 | tFix ds j => tFix (map (map_def (mutual_expand_refs refs values depth) (mutual_expand_refs refs values (List.length ds + depth))) ds) j
 | tCoFix ds j => tCoFix (map (map_def (mutual_expand_refs refs values depth) (mutual_expand_refs refs values (List.length ds + depth))) ds) j
 | tArray u xs d ty => tArray u (map (mutual_expand_refs refs values depth) xs) (mutual_expand_refs refs values depth d) (mutual_expand_refs refs values depth ty)
 | tStr n p x => tStr n p (mutual_expand_refs refs values depth x)
 | t => t
 end.

Lemma mutual_ref_index_member refs key j :
 mutual_ref_index refs key = Some j -> In (key,j) refs.
Proof.
 induction refs as [|[name k] rest IH]; cbn; [discriminate|].
 destruct (Kername.eqb key name) eqn:same.
 - intros [= <-]. apply (@ReflectEq.eqb_eq kername Kername.reflect_kername) in same. subst name. now left.
 - intro found. right. now apply IH.
Qed.

Lemma mutual_bind_substitution refs values :
 (forall key j, mutual_ref_index refs key = Some j -> j < List.length values) ->
 forall t depth,
 subst values depth (mutual_bind_refs refs (List.length values) depth t) =
 mutual_expand_refs refs values depth t.
Proof.
 intro bounded. induction t using term_export_ind; intro depth;
   cbn [mutual_bind_refs mutual_expand_refs subst map_predicate map_branch map_def
        pparams preturn pcontext pinvert bcontext bbody dtype dbody]; try reflexivity.
 - destruct (Nat.leb depth n) eqn:above.
   + assert (shifted : Nat.leb depth (List.length values + n) = true) by (apply Nat.leb_le; apply Nat.leb_le in above; lia).
     rewrite shifted.
     assert (missing : nth_error values (List.length values + n - depth) = None).
     { apply nth_error_None. apply Nat.leb_le in above. lia. }
     rewrite missing. f_equal. apply Nat.leb_le in above. lia.
   + now rewrite above.
 - f_equal. rewrite map_map. induction H; cbn; [reflexivity|]. f_equal; auto.
 - now rewrite IHt1, IHt2.
 - now rewrite IHt1, IHt2.
 - now rewrite IHt1, IHt2.
 - now rewrite IHt1, IHt2, IHt3.
 - rewrite IHt. f_equal. rewrite map_map. induction H; cbn; [reflexivity|]. f_equal; auto.
 - match goal with |- context [mutual_ref_index refs ?key] =>
     destruct (mutual_ref_index refs key) as [j|] eqn:found end; [|reflexivity].
   cbn [subst].
   assert (above : Nat.leb depth (depth+j) = true) by (apply Nat.leb_le; lia).
   rewrite above. replace (depth+j-depth) with j by lia.
   destruct (nth_error values j) eqn:place.
   + reflexivity.
   + apply nth_error_None in place. specialize (bounded _ _ found). lia.
 - unfold Ast.map_predicate. cbn [pparams pcontext preturn pinvert puinst].
   rewrite IHt, IHt0. f_equal.
   + f_equal.
     * rewrite map_map. induction H; cbn; [reflexivity|]. f_equal; auto.
     * destruct (pinvert p) as [indices|] eqn:inverted; cbn in H0 |- *; [|reflexivity].
       f_equal. rewrite map_map. clear inverted. induction H0; cbn; [reflexivity|]. f_equal; auto.
   + rewrite map_map. induction H1; cbn; [reflexivity|]. f_equal; [unfold Ast.map_branch; cbn; f_equal; auto|assumption].
 - now rewrite IHt.
 - rewrite length_map, map_map. f_equal. apply map_ext_in. intros d present.
   apply Forall_forall with (x := d) in H; [|exact present].
   destruct H as [type_ok body_ok]. unfold map_def; cbn. now rewrite type_ok, body_ok.
 - rewrite length_map, map_map. f_equal. apply map_ext_in. intros d present.
   apply Forall_forall with (x := d) in H; [|exact present].
   destruct H as [type_ok body_ok]. unfold map_def; cbn. now rewrite type_ok, body_ok.
 - rewrite IHt1, IHt2. f_equal. rewrite map_map.
   induction H; cbn; [reflexivity|]. f_equal; auto.
 - cbn. f_equal. auto.
Qed.

Definition native_mutual_refs (group : list (kername * def term)) :=
 combine (map fst group) (List.rev (seq 0 (List.length group))).

Definition native_mutual_definitions (group : list (kername * def term)) :=
 map (fun entry => let d := snd entry in
   {| dname := dname d; dtype := dtype d;
      dbody := mutual_bind_refs (native_mutual_refs group) (List.length group) 0 (dbody d);
      rarg := rarg d |}) group.

Fixpoint native_mutual_walk (definitions : list (def term)) (n : nat) :=
 match n with 0 => [] | S k => tFix definitions k :: native_mutual_walk definitions k end.

Definition native_mutual_values (definitions : list (def term)) :=
 native_mutual_walk definitions (List.length definitions).

Definition native_mutual_unfold (definitions : list (def term)) (j : nat) :=
 option_map (fun d => (rarg d, subst (native_mutual_values definitions) 0 (dbody d)))
   (nth_error definitions j).

Lemma native_mutual_definitions_length group :
 List.length (native_mutual_definitions group) = List.length group.
Proof. apply length_map. Qed.

Lemma native_mutual_values_length definitions :
 List.length (native_mutual_values definitions) = List.length definitions.
Proof.
 unfold native_mutual_values. generalize (List.length definitions) as n.
 induction n; cbn; congruence.
Qed.

Lemma native_mutual_reference_bound group key j :
 mutual_ref_index (native_mutual_refs group) key = Some j -> j < List.length group.
Proof.
 intro selected. apply mutual_ref_index_member in selected.
 apply in_combine_r in selected. apply in_rev in selected. apply in_seq in selected. lia.
Qed.

Theorem native_mutual_unfold_source group j key definition :
 nth_error group j = Some (key,definition) ->
 native_mutual_unfold (native_mutual_definitions group) j =
 Some (rarg definition,
   mutual_expand_refs (native_mutual_refs group)
     (native_mutual_values (native_mutual_definitions group)) 0 (dbody definition)).
Proof.
 intro selected. unfold native_mutual_unfold, native_mutual_definitions.
 rewrite nth_error_map, selected. cbn [option_map snd rarg dbody]. f_equal. f_equal.
 pose proof (native_mutual_values_length (native_mutual_definitions group)) as count.
 rewrite native_mutual_definitions_length in count.
 assert (bounded : forall k n,
   mutual_ref_index (native_mutual_refs group) k = Some n ->
   n < List.length (native_mutual_values (native_mutual_definitions group))).
 { intros k n found. rewrite count. now apply (native_mutual_reference_bound group k n). }
 pose proof (mutual_bind_substitution (native_mutual_refs group)
   (native_mutual_values (native_mutual_definitions group)) bounded (dbody definition) 0) as equation.
 rewrite count in equation. exact equation.
Qed.

Lemma native_mutual_walk_at definitions n j : j < n ->
 nth_error (native_mutual_walk definitions n) (n - S j) = Some (tFix definitions j).
Proof.
 revert j. induction n as [|n IH]; intros j bound; [lia|].
 destruct (Nat.eq_dec j n) as [same|different].
 - subst j. replace (S n - S n) with 0 by lia. reflexivity.
 - replace (S n - S j) with (S (n - S j)) by lia. cbn. apply IH. lia.
Qed.

Lemma native_reverse_sequence n :
 List.rev (seq 0 (S n)) = n :: List.rev (seq 0 n).
Proof. rewrite seq_S, List.rev_app_distr. cbn. reflexivity. Qed.

Lemma native_mutual_reference_at group j key definition :
 NoDup (map fst group) -> nth_error group j = Some (key,definition) ->
 mutual_ref_index (native_mutual_refs group) key = Some (List.length group - S j).
Proof.
 revert j key definition. induction group as [|[name d] rest IH]; intros j key definition distinct selected;
   [destruct j; discriminate|].
 inversion distinct as [|? ? absent tail]; subst.
 unfold native_mutual_refs. cbn [map length]. rewrite native_reverse_sequence.
 cbn [combine mutual_ref_index fst].
 destruct j as [|j].
 - inversion selected; subst key definition.
   assert (same : Kername.eqb name name = true) by exact (@ReflectEq.eqb_refl kername Kername.reflect_kername name).
   rewrite same. cbn. now rewrite Nat.sub_0_r.
 - assert (different : Kername.eqb key name = false).
   { destruct (Kername.eqb key name) eqn:same; [|reflexivity].
     apply (@ReflectEq.eqb_eq kername Kername.reflect_kername) in same. subst key.
     exfalso. apply absent. apply in_map_iff. exists (name,definition). split; [reflexivity|].
     apply nth_error_In with (n := j). exact selected. }
   rewrite different. apply (IH j key definition tail selected).
Qed.

Theorem native_mutual_reference_value group j key definition depth u :
 NoDup (map fst group) -> nth_error group j = Some (key,definition) ->
 mutual_expand_refs (native_mutual_refs group)
   (native_mutual_values (native_mutual_definitions group)) depth (tConst key u) =
 lift0 depth (tFix (native_mutual_definitions group) j).
Proof.
 intros distinct selected. cbn [mutual_expand_refs].
 rewrite (native_mutual_reference_at group j key definition distinct selected).
 unfold native_mutual_values. rewrite native_mutual_definitions_length.
 rewrite native_mutual_walk_at; [reflexivity|].
 apply nth_error_Some. rewrite selected. discriminate.
Qed.
