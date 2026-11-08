(* Distributed under the terms of the MIT license. *)
(** * Route (b1): the MVP compiler satisfies the copy certificate

    For every occurrence [k] of a source compiled by
    [NestedMvpCompile.mvp_compile], the copies of the container bodies
    satisfy the M5 certificate [nested_copy_certb] of
    [ModelNestedSupportedCorr.v] ([mvp_compile_copy_certb]).  The premises
    are syntactic and decidable: the container fields are [wfm]-scoped,
    do not name the target, and name their own block only at existing
    bodies ([mvp_container_fields_ok]); the occurrence arguments name the
    target only at original bodies. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICReflect.
From MetaRocq.SetModel Require Import SetTheory SetLogic SupportedNestedSpec NestedMutualSyntax
 NestedMutualDeclarations NestedMvpCompile ModelNestedBlockRealization ModelNestedSupportedCorr.
Set Default Goal Selector "!".

Module ModelNestedMvpCorr (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedSupportedCorr.ModelNestedSupportedCorr Z C.

Lemma rels_eqb_refl ks : rels_eqb ks (map tRel ks) = true.
Proof. induction ks; cbn; [reflexivity|]. now rewrite Nat.eqb_refl IHks. Qed.

Lemma rels_eqb_eq ks args : rels_eqb ks args = (args == map tRel ks).
Proof.
  destruct (eqb_spec args (map tRel ks)) as [->|ne]; [apply rels_eqb_refl|].
  destruct (rels_eqb ks args) eqn:e; [|reflexivity]. now apply rels_eqb_spec in e.
Qed.

Lemma uniform_rec_mvp kn sel uv n d t :
  uniform_rec kn sel uv n d t =
  match mvp_uniform_rec kn uv n d t with Some b => if sel b then Some b else None | None => None end.
Proof.
  destruct t; try reflexivity. cbn [uniform_rec mvp_uniform_rec].
  rewrite rels_eqb_eq /mvp_params_at map_map.
  destruct (inductive_mind ind == kn), (ui == uv),
    (args == map (fun x => tRel (d + (n - S x))) (seq 0 n)); cbn;
    destruct (sel (inductive_ind ind)); reflexivity.
Qed.

Definition to_fk (k : mvp_field_kind) : field_kind :=
  match k with mk_rec b => fk_rec b | mk_pi na s1 s2 X b => fk_pi na s1 s2 X b | mk_fixed => fk_fixed end.

Lemma classify_mvp kn uv n d t :
  classify_field kn (fun _ => true) uv n d t = to_fk (mvp_classify kn uv n d t).
Proof.
  unfold classify_field, mvp_classify. rewrite !uniform_rec_mvp.
  destruct (mvp_uniform_rec kn uv n d t); [reflexivity|].
  destruct t as [| | | |na s1 s2 X B| | | | | | | | | | |]; try reflexivity.
  destruct (Sort.is_propositional s2); [reflexivity|]. rewrite uniform_rec_mvp.
  destruct (mvp_uniform_rec kn uv n (S d) B); reflexivity.
Qed.

Lemma mvp_uniform_rec_canonical kn uv n d j :
  mvp_uniform_rec kn uv n d (tInd (mkInd kn j) uv (mvp_params_at n d)) = Some j.
Proof. cbn. now rewrite !eqb_refl. Qed.

Lemma mvp_uniform_rec_spec kn uv n d t b : mvp_uniform_rec kn uv n d t = Some b ->
  t = tInd (mkInd kn b) uv (mvp_params_at n d).
Proof.
  destruct t; cbn; try discriminate.
  destruct (eqb_spec (inductive_mind ind) kn) as [e1|]; cbn; [|discriminate].
  destruct (eqb_spec ui uv) as [->|]; cbn; [|discriminate].
  destruct (eqb_spec args (mvp_params_at n d)) as [->|]; cbn; [|discriminate].
  intros [= <-]. destruct ind; cbn in *; now subst.
Qed.

Lemma mvp_classify_rec kn uv n d t b : mvp_classify kn uv n d t = mk_rec b ->
  t = tInd (mkInd kn b) uv (mvp_params_at n d).
Proof.
  unfold mvp_classify. destruct (mvp_uniform_rec kn uv n d t) eqn:e.
  - intros [= <-]. now apply mvp_uniform_rec_spec.
  - destruct t as [| | | |na s1 s2 X B| | | | | | | | | | |]; try discriminate. destruct (Sort.is_propositional s2); [discriminate|].
    destruct (mvp_uniform_rec kn uv n (S d) B); discriminate.
Qed.

Lemma mvp_classify_pi kn uv n d t na s1 s2 X b : mvp_classify kn uv n d t = mk_pi na s1 s2 X b ->
  t = tProd na s1 s2 X (tInd (mkInd kn b) uv (mvp_params_at n (S d))) /\ Sort.is_propositional s2 = false.
Proof.
  unfold mvp_classify. destruct (mvp_uniform_rec kn uv n d t); [discriminate|].
  destruct t as [| | | |na' s1' s2' X' B| | | | | | | | | | |]; try discriminate.
  destruct (Sort.is_propositional s2') eqn:p; [discriminate|].
  destruct (mvp_uniform_rec kn uv n (S d) B) eqn:e; [|discriminate].
  intros [= <- <- <- <- <-]. split; [|exact p]. now rewrite (mvp_uniform_rec_spec _ _ _ _ _ _ e).
Qed.

Lemma classify_canonical kn sel uv n d j : sel j = true ->
  classify_field kn sel uv n d (tInd (mkInd kn j) uv (mvp_params_at n d)) = fk_rec j.
Proof. intros hs. unfold classify_field. now rewrite uniform_rec_mvp mvp_uniform_rec_canonical hs. Qed.

Lemma classify_canonical_pi kn sel uv n d j na s1 s2 X : sel j = true -> Sort.is_propositional s2 = false ->
  classify_field kn sel uv n d (tProd na s1 s2 X (tInd (mkInd kn j) uv (mvp_params_at n (S d)))) =
  fk_pi na s1 s2 X j.
Proof.
  intros hs hp. unfold classify_field. rewrite uniform_rec_mvp. cbn [mvp_uniform_rec].
  now rewrite hp uniform_rec_mvp mvp_uniform_rec_canonical hs.
Qed.

Lemma spine_rec_none target o sel uv n d t :
  mvp_spine_below target o t = true -> (forall j, sel j = true -> o <= j) ->
  uniform_rec target sel uv n d t = None.
Proof.
  intros spine hsel. rewrite uniform_rec_mvp. destruct t; try reflexivity.
  cbn in spine. cbn [mvp_uniform_rec].
  destruct (eqb_spec (inductive_mind ind) target) as [e|]; cbn; [|reflexivity].
  move: spine => /= spine.
  destruct ((ui == uv) && (args == mvp_params_at n d)); cbn; [|reflexivity].
  destruct (sel (inductive_ind ind)) eqn:es; [|reflexivity].
  apply hsel in es. apply Nat.ltb_lt in spine. lia.
Qed.

Lemma classify_spine_fixed target o sel uv n d t :
  mvp_spine_below target o t = true -> (forall j, sel j = true -> o <= j) ->
  classify_field target sel uv n d t = fk_fixed.
Proof.
  intros spine hsel. unfold classify_field. rewrite (spine_rec_none target o) //.
  destruct t as [| | | |na s1 s2 X B| | | | | | | | | | |]; try reflexivity. destruct (Sort.is_propositional s2); [reflexivity|].
  rewrite (spine_rec_none target o) //.
Qed.

(** ** The certificate for one occurrence *)

Fixpoint mvp_container_fields_ok (C target : kername) (w n : nat) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T => wfm (fun _ => true) (q + n) d.(decl_type) && no_ind_occ target d.(decl_type) &&
      mvp_spine_below C w d.(decl_type) && mvp_container_fields_ok C target w n (S q) T
  end.

(** ** Locating the copies of an occurrence *)

Lemma mvp_copies_of_length Σ kn target md k : #|mvp_copies_of Σ kn target md k| = mvp_width Σ k.
Proof. rewrite /mvp_copies_of /mvp_width. destruct (mvp_container Σ k); [apply length_map|reflexivity]. Qed.

Lemma mvp_copies_nth_in Σ kn target md keys k b :
  In k keys -> b < mvp_width Σ k ->
  nth_error (concat (map (mvp_copies_of Σ kn target md) keys)) (mvp_base_in Σ keys k + b) =
  nth_error (mvp_copies_of Σ kn target md k) b.
Proof.
  induction keys as [|k' keys IH]; [intros []|]. intros hin hb. cbn [map concat mvp_base_in].
  destruct (eqb_spec k k') as [<-|ne].
  - rewrite nth_error_app_lt //. now rewrite mvp_copies_of_length.
  - destruct hin as [->|hin]; [congruence|].
    rewrite nth_error_app_ge; rewrite mvp_copies_of_length; [lia|].
    rewrite -(IH hin hb). f_equal. lia.
Qed.

Lemma mvp_copies_nth Σ kn target md k cmd b bc :
  In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc ->
  nth_error (mvp_copies Σ kn target md) (mvp_base Σ kn target md k + b) = Some (mvp_copy_body Σ kn target md k.1.1 cmd k bc).
Proof.
  intros hin hc hb. rewrite /mvp_copies /mvp_base mvp_copies_nth_in //.
  - rewrite /mvp_width hc. apply nth_error_Some_length in hb. exact hb.
  - rewrite /mvp_copies_of hc nth_error_map hb. reflexivity.
Qed.

Lemma mvp_compile_body Σ kn target md k cmd b bc :
  In k (mvp_keys Σ kn target md) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc ->
  nth_error (mvp_compile Σ kn target md).(ind_bodies) (#|md.(ind_bodies)| + (mvp_base Σ kn target md k + b)) =
  Some (nested_declaration_body target (mvp_instance md) #|mvp_originals Σ kn target md| (mvp_params md)
     (#|md.(ind_bodies)| + (mvp_base Σ kn target md k + b)) (mvp_copy_body Σ kn target md k.1.1 cmd k bc)).
Proof.
  intros hin hc hb. cbn [mvp_compile nested_declaration_block ind_bodies].
  rewrite nth_error_mapi.
  have lo : #|mvp_originals Σ kn target md| = #|md.(ind_bodies)| by rewrite /mvp_originals length_map.
  rewrite nth_error_app_ge; [lia|]. rewrite lo.
  replace (#|md.(ind_bodies)| + _ - #|md.(ind_bodies)|) with (mvp_base Σ kn target md k + b) by lia.
  rewrite (mvp_copies_nth Σ kn target md k cmd b bc) //; cbn; now rewrite ?lo.
Qed.

Section Occurrence.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  (k : mvp_key) (cmd : mutual_inductive_body).
Let o := #|md.(ind_bodies)|.
Let mt := mvp_compile Σ kn target md.
Let u := mvp_instance md.
Let Cn := k.1.1.
Let w := #|cmd.(ind_bodies)|.
Let base := mvp_base Σ kn target md k.
Definition mvp_copy_indices : list nat := map (fun b => o + base + b) (seq 0 w).
Definition mvp_target_selection (j : nat) : bool := o <=? j.

Lemma mvp_compile_npars : mt.(ind_npars) = mvp_npars md.
Proof. cbn. now rewrite /mvp_params List.length_rev length_map. Qed.

Context (hargs : forallb (mvp_spine_below target o) k.2).

Lemma mvp_copy_field_certb q tc :
  wfm (fun _ => true) (q + cmd.(ind_npars)) tc -> no_ind_occ target tc ->
  mvp_spine_below Cn w tc ->
  nested_field_certb Cn cmd (fun _ => true) target mt mvp_target_selection mvp_copy_indices k.2 q tc
    (nested_field_target target u o (mvp_copy_field Σ kn target md Cn cmd k q tc)) = true.
Proof.
  intros hw hno hsp. unfold nested_field_certb. rewrite classify_mvp. unfold mvp_copy_field.
  rewrite mvp_compile_npars.
  have selj : forall j, mvp_target_selection j = true -> o <= j.
  { intros j. unfold mvp_target_selection. now move/Nat.leb_le. }
  have copy : forall b, b < w -> nth_error mvp_copy_indices b = Some (o + (base + b)).
  { intros b hb. rewrite /mvp_copy_indices nth_error_map nth_error_seq.
    destruct (Nat.ltb_spec b w); [|lia]. cbn. f_equal. lia. }
  destruct (mvp_classify Cn (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc) eqn:ec; cbn [to_fk].
  - apply mvp_classify_rec in ec. subst tc. cbn in hsp. rewrite eqb_refl in hsp. cbn in hsp.
    apply Nat.ltb_lt in hsp. cbn [nested_field_target]. rewrite app_nil_r.
    rewrite (classify_canonical target) /mvp_target_selection; [apply/Nat.leb_le; lia|].
    rewrite (copy b hsp). apply eqb_refl.
  - destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ ec) as [-> hp]. cbn in hsp. rewrite eqb_refl in hsp.
    cbn in hsp. apply Nat.ltb_lt in hsp. cbn [nested_field_target]. rewrite app_nil_r.
    rewrite (classify_canonical_pi target) /mvp_target_selection //; [apply/Nat.leb_le; lia|].
    rewrite (copy b hsp) !eqb_refl /=. cbn in hw. move/andP: hw=> [hX _]. now rewrite hX.
  - rewrite mvp_view_of_term_target.
    rewrite (classify_spine_fixed target o) //.
    { apply mvp_spine_below_subst; [now rewrite forallb_rev|exact hno]. }
    now rewrite hw eqb_refl.
Qed.

(** ** Lifting to constructors, bodies and the whole certificate *)

Lemma mvp_copy_fields_certb q T result :
  mvp_container_fields_ok Cn target w cmd.(ind_npars) q T ->
  nested_fields_certb Cn cmd (fun _ => true) target mt mvp_target_selection mvp_copy_indices k.2 q T
    (nested_constructor_fields target u o (mvp_fields (mvp_copy_field Σ kn target md Cn cmd k) q T result)) = true.
Proof.
  induction T as [|d T IH] in q |- *; [reflexivity|]. cbn [mvp_container_fields_ok].
  move/andP=> [/andP [/andP [hw hno] hsp] hT]. cbn [mvp_fields nested_constructor_fields nested_fields_certb decl_type].
  now rewrite mvp_copy_field_certb // IH.
Qed.

Definition mvp_container_ok : bool :=
  forallb (fun bc => forallb (fun c => mvp_container_fields_ok Cn target w cmd.(ind_npars) 0 (List.rev c.(cstr_args)))
    bc.(ind_ctors)) cmd.(ind_bodies).

Context (hin : In k (mvp_keys Σ kn target md)) (hc : mvp_container Σ k = Some cmd)
  (hok : mvp_container_ok).

Lemma mvp_compile_copy_certb :
  nested_copy_certb Cn cmd (fun _ => true) target mt mvp_target_selection mvp_copy_indices k.2 = true.
Proof.
  unfold nested_copy_certb.
  enough (forall b0 bs, b0 + #|bs| = w -> skipn b0 cmd.(ind_bodies) = bs ->
    nested_copies_certb Cn cmd (fun _ => true) target mt mvp_target_selection mvp_copy_indices k.2 b0
      (map (fun b => o + base + b) (seq b0 #|bs|)) = true) as H.
  { exact (H 0 cmd.(ind_bodies) eq_refl eq_refl). }
  intros b0 bs. induction bs as [|bc bs IH] in b0 |- *; intros hl hs; [reflexivity|].
  cbn [length seq map nested_copies_certb]. rewrite (IH (S b0)); [cbn in hl; lia| |].
  { have -> : S b0 = b0 + 1 by lia. rewrite -(skipn_skipn 1 b0) hs. reflexivity. }
  rewrite andb_true_r /nested_body_certb /mvp_target_selection.
  have hb : nth_error cmd.(ind_bodies) b0 = Some bc.
  { rewrite -(Nat.add_0_r b0) -nth_error_skipn hs. reflexivity. }
  have -> : o + base + b0 = o + (base + b0) by lia.
  rewrite hb (mvp_compile_body Σ kn target md k cmd b0 bc hin hc hb).
  have -> : (o <=? o + (base + b0)) = true by apply Nat.leb_le; lia.
  cbn [andb ind_ctors nested_declaration_body mvp_copy_body nbv_constructors].
  move: hok => /forallb_forall /(_ bc (nth_error_In _ _ hb)).
  induction bc.(ind_ctors) as [|c cs IHc]; [reflexivity|]. cbn [forallb map nested_ctors_certb].
  move/andP=> [hf hcs]. rewrite IHc // andb_true_r.
  cbn [nested_declaration_constructor mvp_copy_constructor cstr_args fst snd]. rewrite List.rev_involutive.
  move: (mvp_copy_fields_certb 0 _ (mvp_params_at (mvp_npars md)) hf). by rewrite /mvp_originals length_map.
Qed.

End Occurrence.

(** ** All copies of the compiled block certify *)

(** Decidable per-occurrence check: the container exists, its fields are
    well formed, do not mention the target and only reach the container's own
    bodies through their spines, and the occurrence's actual parameters only
    reach the originals of the target through their spines.  It is checked on
    the compiled keys; the discharge from typing and freshness of [target] is
    listed in the handoff (route (b), b1). *)
Definition mvp_key_certb Σ (target : kername) md (k : mvp_key) : bool :=
  match mvp_container Σ k with
  | Some cmd => forallb (mvp_spine_below target #|md.(ind_bodies)|) k.2 && mvp_container_ok target k cmd
  | None => false
  end.

Definition mvp_occurrences_okb Σ kn target md : bool :=
  forallb (mvp_key_certb Σ target md) (mvp_keys Σ kn target md).

Theorem mvp_compile_copies_certb Σ kn target md : mvp_occurrences_okb Σ kn target md ->
  forall k, In k (mvp_keys Σ kn target md) ->
  exists cmd, mvp_container Σ k = Some cmd /\
    nested_copy_certb k.1.1 cmd (fun _ => true) target (mvp_compile Σ kn target md)
      (mvp_target_selection md) (mvp_copy_indices Σ kn target md k cmd) k.2 = true.
Proof.
  intros hok k hk. move: hok => /forallb_forall /(_ k hk). rewrite /mvp_key_certb.
  destruct (mvp_container Σ k) as [cmd|] eqn:hc; [|discriminate]. move/andP=> [hargs hcok].
  exists cmd. split; [reflexivity|]. exact (mvp_compile_copy_certb Σ kn target md k cmd hargs hk hc hcok).
Qed.
End ModelNestedMvpCorr.
