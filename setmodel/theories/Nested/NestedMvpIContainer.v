(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst Stdlib.ssr.ssreflect.
Require Stdlib.ssr.ssrbool.
(** * G5 phase 2: the MVP indexed-container check

    [mvp_icontainer cdecl] admits containers with indices and with
    dependent (assumption) constructor fields; all parameters must be
    uniform ([ind_npars = ind_npars_rec = #|ind_params|], decision (a) of
    the G5 entry in NESTED_MODEL_HANDOFF.md: nonuniform container
    parameters are deferred).  A nested occurrence of such a container
    applies it to [ind_npars] key arguments followed by its indices.

    The historical [nested_container cdecl n] (index-free, nondependent
    fields, [n = ind_npars]) implies it ([nested_container_icontainer]). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICInduction.
From MetaRocq.SetModel Require Import SupportedNestedSpec.
From Stdlib Require Import ssreflect ssrbool.

Definition mvp_icontainer (cdecl : mutual_inductive_body) : bool :=
  (cdecl.(ind_npars_rec) =? cdecl.(ind_npars)) &&
  (#|cdecl.(ind_params)| =? cdecl.(ind_npars)) && forallb is_assumption cdecl.(ind_params) &&
  forallb (fun idecl =>
    negb (Sort.is_propositional idecl.(ind_sort)) &&
    forallb (fun c => forallb is_assumption c.(cstr_args)) idecl.(ind_ctors))
    cdecl.(ind_bodies).

(** The specification. *)
Record icontainer_spec (cdecl : mutual_inductive_body) : Prop := {
  ics_uniform : cdecl.(ind_npars_rec) = cdecl.(ind_npars);
  ics_count : #|cdecl.(ind_params)| = cdecl.(ind_npars);
  ics_parameters : Forall (fun d => d.(decl_body) = None) cdecl.(ind_params);
  ics_bodies : Forall (fun idecl =>
    Sort.is_propositional idecl.(ind_sort) = false /\
    Forall (fun c => Forall (fun d => d.(decl_body) = None) c.(cstr_args)) idecl.(ind_ctors))
    cdecl.(ind_bodies) }.

Lemma is_assumption_spec d : is_assumption d <-> d.(decl_body) = None.
Proof. rw /is_assumption; destruct decl_body; split; easy. Qed.

Lemma forallb_assumption_spec l :
  forallb is_assumption l <-> Forall (fun d => d.(decl_body) = None) l.
Proof.
  induction l as [|d l IH]; cbn; [split; constructor|].
  split.
  - move/andP => [h1 h2]. constructor; [exact (proj1 (is_assumption_spec d) h1)|exact (proj1 IH h2)].
  - intros h; inversion h; subst. apply/andP; split; [exact (proj2 (is_assumption_spec d) H1)|exact (proj2 IH H2)].
Qed.

Lemma mvp_icontainer_spec cdecl : mvp_icontainer cdecl <-> icontainer_spec cdecl.
Proof.
  rw /mvp_icontainer. split.
  - move/andP => [/andP [/andP [/Nat.eqb_spec h1 /Nat.eqb_spec h2] h3] h4].
    constructor; [exact h1|exact h2|exact (proj1 (forallb_assumption_spec _) h3)|].
    apply forallb_Forall in h4. eapply Forall_impl; [exact h4|]. cbn.
    move=> idecl /andP [hp hc]. split; [destruct Sort.is_propositional; easy|].
    apply forallb_Forall in hc. eapply Forall_impl; [exact hc|]. cbn.
    move=> c h. exact (proj1 (forallb_assumption_spec _) h).
  - intros [h1 h2 h3 h4]. rw h1 h2 Nat.eqb_refl /=.
    apply/andP; split; [exact (proj2 (forallb_assumption_spec _) h3)|].
    apply Forall_forallb with (1 := h4). move=> idecl [hp hc]. rw hp /=.
    apply Forall_forallb with (1 := hc). move=> c h. exact (proj2 (forallb_assumption_spec _) h).
Qed.

Lemma nondep_fields_assumptions n A :
  nondep_fields n A -> Forall (fun d => d.(decl_body) = None) A.
Proof.
  induction A as [|d0 A IH] in n |- *; cbn; [constructor|].
  destruct (decl_body d0) eqn:e; [discriminate|]. move/andP => [_ h].
  constructor; [exact e|exact (IH _ h)].
Qed.

(** The historical check implies the new one. *)
Lemma nested_container_icontainer cdecl n :
  nested_container cdecl n -> mvp_icontainer cdecl /\ cdecl.(ind_npars) = n.
Proof.
  rw /nested_container /mvp_icontainer.
  move/andP => [/andP [/andP [/andP [/Nat.eqb_spec e1 /Nat.eqb_spec e2] /Nat.eqb_spec e3] hp] hb].
  split; [|exact e1]. rw e1 e2 e3 Nat.eqb_refl hp /=.
  move: hb. apply forallb_impl. move=> idecl _ /andP [/andP [_ hs] hc]. rw hs /=.
  move: hc. apply forallb_impl. move=> c _ /andP [_ hn].
  apply/forallb_assumption_spec. apply Forall_forall => d hd.
  apply (proj1 (Forall_forall _ _) (nondep_fields_assumptions _ _ hn)). now apply in_rev in hd.
Qed.

(** A nested occurrence of the block [kn] in an indexed container: the
    [ind_npars] key arguments are [mvp_key_arg]s (direct block references,
    lambda abstractions of direct references (G6), or
    closed block-free terms); the index arguments are block-free (they may
    mention earlier fields). *)
(** G6 (A): a lambda key argument [fun _ : A => t], [A] closed and
    block-free, [t] a direct block reference. *)
Definition lam_occ_arg1 (kn : kername) (a : term) : bool :=
  match a with
  | tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && direct_occ kn t
  | _ => false
  end.

(** G7c-3: a lambda telescope [fun (x1 : A1) .. (xn : An) => t], every
    [Ai] closed and block-free, [t] a direct block reference.  The
    single-binder shape [lam_occ_arg1] is the case [n = 1]
    ([lam_occ_arg_of1], [lam_occ_arg_single]). *)
Fixpoint lam_occ_arg_s2 (kn : kername) (a : term) : bool :=
  match a with
  | tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && (direct_occ kn t || lam_occ_arg_s2 kn t)
  | _ => false
  end.

(** E2 stage 3 (K1): the outer lifts of a term, and the source sort of the
    innermost one (the sort at which the stripped term is typed). *)
Fixpoint mvp_strip_up (t : term) : term :=
  match t with tUp _ _ t => mvp_strip_up t | _ => t end.

Fixpoint mvp_up_src (t : term) : option sort :=
  match t with
  | tUp s _ t => Some (match mvp_up_src t with Some s0 => s0 | None => s end)
  | _ => None
  end.

Definition mvp_noup (t : term) : bool := match t with tUp _ _ _ => false | _ => true end.

Lemma mvp_strip_up_noup t : mvp_noup t -> mvp_strip_up t = t.
Proof. destruct t; try discriminate; reflexivity. Qed.

Lemma mvp_up_src_noup t : mvp_noup t -> mvp_up_src t = None.
Proof. destruct t; try discriminate; reflexivity. Qed.

Lemma mvp_up_src_none t : mvp_up_src t = None -> mvp_strip_up t = t.
Proof. destruct t; try discriminate; reflexivity. Qed.

Lemma mvp_strip_up_occ kn t : no_ind_occ kn (mvp_strip_up t) = no_ind_occ kn t.
Proof. induction t; try reflexivity. cbn. assumption. Qed.

Lemma mvp_strip_up_idem t : mvp_strip_up (mvp_strip_up t) = mvp_strip_up t.
Proof. induction t; try reflexivity. cbn. assumption. Qed.

Lemma mvp_strip_up_strip_noup t : mvp_noup (mvp_strip_up t).
Proof. induction t; try reflexivity. cbn. assumption. Qed.

(** E2 stage 3 (K1): the body of the telescope is the block under outer
    lifts, [fun x1 .. xn => tUp b a (T idx)].  The previous recogniser is
    [lam_occ_arg_s2] (the body is the block itself). *)
Fixpoint lam_occ_arg (kn : kername) (a : term) : bool :=
  match a with
  | tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && (direct_occ kn (mvp_strip_up t) || lam_occ_arg kn t)
  | _ => false
  end.

Lemma direct_occ_noup kn t : direct_occ kn t -> mvp_noup t.
Proof. destruct t; try discriminate; reflexivity. Qed.

Lemma lam_occ_arg_of_s2 kn a : lam_occ_arg_s2 kn a -> lam_occ_arg kn a.
Proof.
  induction a; try discriminate. cbn [lam_occ_arg_s2 lam_occ_arg].
  move=> /andP [-> /orP [hd|hl]]; cbn [andb].
  - by rw (mvp_strip_up_noup _ (direct_occ_noup _ _ hd)) hd.
  - match goal with IH : is_true (lam_occ_arg_s2 kn ?b) -> _ |- _ => rw (IH hl) end. by rw orb_true_r.
Qed.

(** No body of the telescope carries an outer lift. *)
Fixpoint mvp_lam_noup (a : term) : bool :=
  match a with
  | tLambda _ _ _ _ _ t => mvp_noup t && mvp_lam_noup t
  | _ => true
  end.

Lemma lam_occ_arg_eq_s2 kn a : mvp_lam_noup a -> lam_occ_arg kn a = lam_occ_arg_s2 kn a.
Proof.
  induction a; try reflexivity. cbn [mvp_lam_noup lam_occ_arg_s2 lam_occ_arg].
  move=> /andP [hn hl]. rw (mvp_strip_up_noup _ hn).
  match goal with IH : is_true (mvp_lam_noup ?b) -> _ |- _ => rw (IH hl) end. reflexivity.
Qed.

Lemma lam_occ_arg_of1 kn a : lam_occ_arg1 kn a -> lam_occ_arg kn a.
Proof.
  destruct a; try discriminate. cbn. move=> /andP [-> hd].
  by rw (mvp_strip_up_noup _ (direct_occ_noup _ _ hd)) hd.
Qed.

Lemma lam_occ_arg_s2_of1 kn a : lam_occ_arg1 kn a -> lam_occ_arg_s2 kn a.
Proof. destruct a; try discriminate. cbn. move=> /andP [-> ->]. reflexivity. Qed.

(** A lambda whose body is neither a lambda nor a lift is a telescope key
    argument iff it is a single-binder one. *)
Lemma lam_occ_arg_single kn na sA sS A B t :
  match t with tLambda _ _ _ _ _ _ => false | tUp _ _ _ => false | _ => true end ->
  lam_occ_arg kn (tLambda na sA sS A B t) = lam_occ_arg1 kn (tLambda na sA sS A B t).
Proof. destruct t; try discriminate; intros _; cbn; rw ?orb_false_r; reflexivity. Qed.

(** G6b: an open key argument: a bare variable, i.e. an earlier field of the
    constructor, captured by the copy (which field, and whether it is a fixed
    field, is checked by [mvp_occ_depsb]; [mvp_iocc] is a shape check). *)
Definition rel_occ_arg (a : term) : bool := match a with tRel _ => true | _ => false end.

Definition mvp_key_arg (kn : kername) (a : term) : bool := nested_arg kn a || lam_occ_arg kn a || rel_occ_arg a.

Definition mvp_iocc_r9 (Σ : global_declarations) (kn : kername) (t : term) : bool :=
  match t with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        mvp_icontainer cdecl &&
        (#|args| =? cdecl.(ind_npars) + #|idecl.(ind_indices)|) &&
        forallb (mvp_key_arg kn) (firstn cdecl.(ind_npars) args) &&
        forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

(** ** G7c-3 invariance of the recogniser

    [mvp_iocc1] is the recogniser before G7c-3 (single-binder lambda keys).
    [mvp_iocc_r9] only widens it ([mvp_iocc_r9_of1]), and a type recognised by
    [mvp_iocc_r9] alone mentions the block ([mvp_iocc_r9_not1]): its head is another
    inductive, so it failed the old field check (see [mvp_field_okb1] in
    NestedMvpTarget.v). *)
Definition mvp_key_arg1 (kn : kername) (a : term) : bool := nested_arg kn a || lam_occ_arg1 kn a || rel_occ_arg a.

Definition mvp_iocc1 (Σ : global_declarations) (kn : kername) (t : term) : bool :=
  match t with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        mvp_icontainer cdecl &&
        (#|args| =? cdecl.(ind_npars) + #|idecl.(ind_indices)|) &&
        forallb (mvp_key_arg1 kn) (firstn cdecl.(ind_npars) args) &&
        forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

Lemma mvp_key_arg_of1 kn a : mvp_key_arg1 kn a -> mvp_key_arg kn a.
Proof.
  rw /mvp_key_arg1 /mvp_key_arg. destruct (nested_arg kn a); [reflexivity|]. cbn [orb].
  destruct (lam_occ_arg1 kn a) eqn:e; [by rw (lam_occ_arg_of1 kn a e)|]. cbn [orb].
  move=> ->. by rw orb_true_r.
Qed.

Lemma lam_occ_arg_occ kn a : lam_occ_arg kn a = true -> no_ind_occ kn a = false.
Proof.
  induction a; try discriminate. cbn [lam_occ_arg].
  match goal with |- context [lam_occ_arg kn ?b] => set (body := b) in * end.
  move=> /andP [_ /orP [hd|hl]]; cbn; fold body.
  - have -> : no_ind_occ kn body = false; [|by rw andb_false_r].
    rw -mvp_strip_up_occ.
    clear -hd. destruct (mvp_strip_up body); try discriminate. cbn in hd. move/andP: hd => [e _]. apply eqb_eq in e. cbn.
    by rw e eqb_refl.
  - match goal with IH : lam_occ_arg kn body = true -> _ |- _ => rw (IH hl) end. by rw andb_false_r.
Qed.

Lemma mvp_key_args_not1 kn l : forallb (mvp_key_arg kn) l = true -> forallb (mvp_key_arg1 kn) l = false ->
  forallb (no_ind_occ kn) l = false.
Proof.
  induction l as [|a l IH]; cbn; [discriminate|]. move=> /andP [ha hl].
  destruct (mvp_key_arg1 kn a) eqn:e1; cbn.
  - intros h. by rw (IH hl h) andb_false_r.
  - intros _. move: ha e1. rw /mvp_key_arg /mvp_key_arg1.
    destruct (nested_arg kn a); [cbn; intros _ h; discriminate h|]. cbn [orb].
    destruct (rel_occ_arg a); [rw !orb_true_r; intros _ h; discriminate h|].
    rw !orb_false_r. intros h _. by rw (lam_occ_arg_occ kn a h).
Qed.

(** The two recognisers agree on a type none of whose arguments is a lambda
    telescope of two binders or more over the block. *)
Lemma mvp_key_arg_eq1 kn a : (lam_occ_arg kn a = true -> lam_occ_arg1 kn a = true) ->
  mvp_key_arg kn a = mvp_key_arg1 kn a.
Proof.
  intros h. rw /mvp_key_arg /mvp_key_arg1. destruct (lam_occ_arg kn a) eqn:e.
  - by rw (h eq_refl).
  - destruct (lam_occ_arg1 kn a) eqn:e1; [|reflexivity]. rw (lam_occ_arg_of1 kn a e1) in e. discriminate.
Qed.

Lemma mvp_key_args_eq1 kn l : (forall a, In a l -> lam_occ_arg kn a = true -> lam_occ_arg1 kn a = true) ->
  forallb (mvp_key_arg kn) l = forallb (mvp_key_arg1 kn) l.
Proof.
  induction l as [|a l IH]; cbn [forallb]; [reflexivity|]. intros h.
  rw (mvp_key_arg_eq1 kn a (h a (or_introl eq_refl))) IH; [|reflexivity].
  intros b hb. exact (h b (or_intror hb)).
Qed.

Lemma mvp_iocc_r9_eq1 Σ kn t :
  (forall ind u args a, t = tInd ind u args -> In a args -> lam_occ_arg kn a = true -> lam_occ_arg1 kn a = true) ->
  mvp_iocc_r9 Σ kn t = mvp_iocc1 Σ kn t.
Proof.
  intros h. rw /mvp_iocc1 /mvp_iocc_r9. destruct t; try reflexivity.
  destruct (negb _); [|reflexivity]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try reflexivity.
  destruct (nth_error _ _) as [idecl|]; try reflexivity.
  rw (mvp_key_args_eq1 kn (firstn (ind_npars cdecl) args)); [|reflexivity].
  intros a ha. apply (h ind ui args a eq_refl).
  rw -(firstn_skipn (ind_npars cdecl) args). apply in_or_app. by left.
Qed.

Lemma mvp_iocc_r9_of1 Σ kn t : mvp_iocc1 Σ kn t = true -> mvp_iocc_r9 Σ kn t = true.
Proof.
  rw /mvp_iocc1 /mvp_iocc_r9. destruct t; try discriminate.
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [-> hk] ->]. rw andb_true_r /=.
  apply forallb_forall. intros a ha. exact (mvp_key_arg_of1 kn a (proj1 (forallb_forall _ _) hk a ha)).
Qed.

Lemma mvp_iocc_r9_not1 Σ kn t : mvp_iocc_r9 Σ kn t = true -> mvp_iocc1 Σ kn t = false ->
  no_ind_occ kn t = false /\ exists ind u args, t = tInd ind u args /\ (ind.(inductive_mind) == kn) = false.
Proof.
  rw /mvp_iocc1 /mvp_iocc_r9. destruct t; try discriminate.
  destruct (inductive_mind ind == kn) eqn:ek; [discriminate|]. cbn [negb andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [h12 hk] hidx] h1. rw h12 hidx andb_true_r /= in h1.
  split; [|by eexists _, _, _].
  cbn. have h := mvp_key_args_not1 kn _ hk h1.
  rw -(firstn_skipn (ind_npars cdecl) args) forallb_app h /=. by rw andb_false_r.
Qed.

(** ** E2 stage 3 (K1) invariance of the recogniser

    [mvp_iocc_s2] is the recogniser before stage 3 (the body of a lambda
    key is the block itself).  [mvp_iocc_r9] only widens it ([mvp_iocc_r9_of_s2]),
    the two are equal on a type none of whose arguments has a lifted
    telescope body ([mvp_iocc_r9_eq_s2]), and a type recognised by [mvp_iocc_r9]
    alone mentions the block ([mvp_iocc_r9_not_s2]): it failed the previous
    field check ([mvp_field_okb_s2] in NestedMvpTarget.v). *)
Definition mvp_key_arg_s2 (kn : kername) (a : term) : bool := nested_arg kn a || lam_occ_arg_s2 kn a || rel_occ_arg a.

Definition mvp_iocc_s2 (Σ : global_declarations) (kn : kername) (t : term) : bool :=
  match t with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        mvp_icontainer cdecl &&
        (#|args| =? cdecl.(ind_npars) + #|idecl.(ind_indices)|) &&
        forallb (mvp_key_arg_s2 kn) (firstn cdecl.(ind_npars) args) &&
        forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

Lemma mvp_key_arg_of_s2 kn a : mvp_key_arg_s2 kn a -> mvp_key_arg kn a.
Proof.
  rw /mvp_key_arg_s2 /mvp_key_arg. destruct (nested_arg kn a); [reflexivity|]. cbn [orb].
  destruct (lam_occ_arg_s2 kn a) eqn:e; [by rw (lam_occ_arg_of_s2 kn a e)|]. cbn [orb].
  move=> ->. by rw orb_true_r.
Qed.

Lemma mvp_key_arg_s2_of1 kn a : mvp_key_arg1 kn a -> mvp_key_arg_s2 kn a.
Proof.
  rw /mvp_key_arg_s2 /mvp_key_arg1. destruct (nested_arg kn a); [reflexivity|]. cbn [orb].
  destruct (lam_occ_arg1 kn a) eqn:e; [by rw (lam_occ_arg_s2_of1 kn a e)|]. cbn [orb].
  move=> ->. by rw orb_true_r.
Qed.

Lemma mvp_key_args_not_s2 kn l : forallb (mvp_key_arg kn) l = true -> forallb (mvp_key_arg_s2 kn) l = false ->
  forallb (no_ind_occ kn) l = false.
Proof.
  induction l as [|a l IH]; cbn; [discriminate|]. move=> /andP [ha hl].
  destruct (mvp_key_arg_s2 kn a) eqn:e1; cbn.
  - intros h. by rw (IH hl h) andb_false_r.
  - intros _. move: ha e1. rw /mvp_key_arg /mvp_key_arg_s2.
    destruct (nested_arg kn a); [cbn; intros _ h; discriminate h|]. cbn [orb].
    destruct (rel_occ_arg a); [rw !orb_true_r; intros _ h; discriminate h|].
    rw !orb_false_r. intros h _. by rw (lam_occ_arg_occ kn a h).
Qed.

Lemma mvp_key_arg_eq_s2 kn a : mvp_lam_noup a -> mvp_key_arg kn a = mvp_key_arg_s2 kn a.
Proof. intros h. by rw /mvp_key_arg /mvp_key_arg_s2 (lam_occ_arg_eq_s2 kn a h). Qed.

Lemma mvp_key_args_eq_s2 kn l : forallb mvp_lam_noup l ->
  forallb (mvp_key_arg kn) l = forallb (mvp_key_arg_s2 kn) l.
Proof.
  induction l as [|a l IH]; cbn [forallb]; [reflexivity|]. move=> /andP [ha hl].
  by rw (mvp_key_arg_eq_s2 kn a ha) (IH hl).
Qed.

(** The two recognisers agree on a type none of whose arguments is a lambda
    telescope with a lifted body. *)
Lemma mvp_iocc_r9_eq_s2 Σ kn t :
  match t with tInd _ _ args => forallb mvp_lam_noup args | _ => true end ->
  mvp_iocc_r9 Σ kn t = mvp_iocc_s2 Σ kn t.
Proof.
  intros h. rw /mvp_iocc_s2 /mvp_iocc_r9. destruct t; try reflexivity.
  destruct (negb _); [|reflexivity]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try reflexivity.
  destruct (nth_error _ _) as [idecl|]; try reflexivity.
  rw (mvp_key_args_eq_s2 kn (firstn (ind_npars cdecl) args)); [|reflexivity].
  move: h. rw -{1}(firstn_skipn (ind_npars cdecl) args) forallb_app. by move=> /andP [-> _].
Qed.

Lemma mvp_iocc_r9_of_s2 Σ kn t : mvp_iocc_s2 Σ kn t = true -> mvp_iocc_r9 Σ kn t = true.
Proof.
  rw /mvp_iocc_s2 /mvp_iocc_r9. destruct t; try discriminate.
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [-> hk] ->]. rw andb_true_r /=.
  apply forallb_forall. intros a ha. exact (mvp_key_arg_of_s2 kn a (proj1 (forallb_forall _ _) hk a ha)).
Qed.

Lemma mvp_iocc_s2_of1 Σ kn t : mvp_iocc1 Σ kn t = true -> mvp_iocc_s2 Σ kn t = true.
Proof.
  rw /mvp_iocc_s2 /mvp_iocc1. destruct t; try discriminate.
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [-> hk] ->]. rw andb_true_r /=.
  apply forallb_forall. intros a ha. exact (mvp_key_arg_s2_of1 kn a (proj1 (forallb_forall _ _) hk a ha)).
Qed.

Lemma mvp_iocc_r9_not_s2 Σ kn t : mvp_iocc_r9 Σ kn t = true -> mvp_iocc_s2 Σ kn t = false ->
  no_ind_occ kn t = false /\ exists ind u args, t = tInd ind u args /\ (ind.(inductive_mind) == kn) = false.
Proof.
  rw /mvp_iocc_s2 /mvp_iocc_r9. destruct t; try discriminate.
  destruct (inductive_mind ind == kn) eqn:ek; [discriminate|]. cbn [negb andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [h12 hk] hidx] h1. rw h12 hidx andb_true_r /= in h1.
  split; [|by eexists _, _, _].
  cbn. have h := mvp_key_args_not_s2 kn _ hk h1.
  rw -(firstn_skipn (ind_npars cdecl) args) forallb_app h /=. by rw andb_false_r.
Qed.

Lemma mvp_iocc_r9_spec Σ kn t :
  mvp_iocc_r9 Σ kn t <->
  exists ind u args cdecl idecl,
    t = tInd ind u args /\ inductive_mind ind <> kn /\
    lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\
    icontainer_spec cdecl /\ #|args| = cdecl.(ind_npars) + #|idecl.(ind_indices)| /\
    forallb (mvp_key_arg kn) (firstn cdecl.(ind_npars) args) /\
    forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args).
Proof.
  split.
  - destruct t; cbn; try discriminate. move/andP => [hk h].
    destruct lookup_global as [[|cdecl]|] eqn:hl; try discriminate.
    destruct nth_error as [idecl|] eqn:hb; [|discriminate].
    move/andP: h => [/andP [/andP [hc /Nat.eqb_spec hn] ha] hi].
    lazymatch goal with |- exists _ _ _ _ _, tInd ?i ?v ?l = _ /\ _ => exists i, v, l, cdecl, idecl end.
    refine (conj eq_refl (conj _ (conj hl (conj hb (conj (proj1 (mvp_icontainer_spec _) hc) (conj hn (conj ha hi))))))).
    move=> e. move: hk. rw e eqb_refl. discriminate.
  - move=> [ind [u [args [cdecl [idecl [-> [hk [hl [hb [hc [hn [ha hi]]]]]]]]]]]]. cbn.
    rw hl hb hn Nat.eqb_refl ha hi (proj2 (mvp_icontainer_spec _) hc).
    destruct (eqb_spec (inductive_mind ind) kn); [contradiction|reflexivity].
Qed.

(** The historical occurrence check implies the indexed one. *)
Lemma nested_occ_iocc_r9 Σ kn t : nested_occ Σ kn t -> mvp_iocc_r9 Σ kn t.
Proof.
  destruct t; cbn; try discriminate. move/andP => [hk h]. rw hk /=.
  destruct lookup_global as [[|cdecl]|]; try discriminate.
  destruct nth_error as [idecl|] eqn:hb; [|discriminate].
  move/andP: h => [hc ha].
  have [hi e] := nested_container_icontainer _ _ hc.
  have hidx : ind_indices idecl = [].
  { move: hc. rw /nested_container. move/andP => [_ hbs]. apply forallb_Forall in hbs.
    apply nth_error_In in hb. have := proj1 (Forall_forall _ _) hbs _ hb.
    move/andP => [/andP [h0 _] _]. destruct (ind_indices idecl); [reflexivity|discriminate]. }
  rw hi hidx e /= Nat.add_0_r Nat.eqb_refl firstn_all skipn_all
    (forallb_impl _ _ _ (fun a _ h => orb_true_intro _ _ (or_introl (orb_true_intro _ _ (or_introl h)))) ha). reflexivity.
Qed.

(** ** Run 9 (O2): copies of copies, the recogniser

    [mvp_iocc_r9] above is the recogniser as it was until run 9 (key
    arguments of the three classes of [mvp_key_arg]); it is kept literally,
    with its lemmas.  The present recogniser admits a fourth class of key
    argument, an INNER OCCURRENCE [mvp_inner_occ]: the argument is itself an
    occurrence of an index-free container body at arguments that are direct
    occurrences of the block or closed block-free terms ([nested_arg]), and
    it mentions the block.  No recursion at this stage (nesting depth 2).
    The class is disjoint from the three others ([mvp_inner_occ_not_key]).
    [mvp_iocc] only widens [mvp_iocc_r9] ([mvp_iocc_of_r9]), the two are
    equal on a type none of whose arguments is an inner occurrence
    ([mvp_iocc_eq_r9]), and a type recognised by [mvp_iocc] alone mentions
    the block and has a non-block inductive head ([mvp_iocc_not_r9]). *)
Definition mvp_inner_occ_s3 (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  match a with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        mvp_icontainer cdecl && is_nil idecl.(ind_indices) && (#|args| =? cdecl.(ind_npars)) &&
        forallb (nested_arg kn) args && negb (forallb (no_ind_occ kn) args)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

(** Run 9, stage 3 (ML1): a key lambda whose body is an inner occurrence,
    [fun _ : A => C (I ..)] with [A] closed and block-free.  [mvp_inner_x]
    is the class of the key arguments compiled to (a lambda over) a
    reference to an earlier copy. *)
Definition mvp_lam_inner_occ_s3 (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  match a with
  | tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && mvp_inner_occ_s3 Σ kn t
  | _ => false
  end.

Definition mvp_inner_x_s3 (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  mvp_inner_occ_s3 Σ kn a || mvp_lam_inner_occ_s3 Σ kn a.

Definition mvp_key_arg_x_s3 (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  mvp_key_arg kn a || mvp_inner_x_s3 Σ kn a.

(** Run 9, stage 4 (D1, general depth): the recogniser of an inner
    occurrence is recursive.  An argument of an inner occurrence is a direct
    occurrence of the block or a closed block-free term ([nested_arg]), or
    again an inner occurrence, or a lambda with a closed block-free domain
    over one ([mvp_inner_x], unfolded below so that the recursion is
    structural).  The stage 3 recogniser (arguments [nested_arg] only, depth
    2) is kept above under the suffix [_s3], with [mvp_inner_occ_of_s3]. *)
Fixpoint mvp_inner_occ_r10 (Σ : global_declarations) (kn : kername) (a : term) {struct a} : bool :=
  match a with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        mvp_icontainer cdecl && is_nil idecl.(ind_indices) && (#|args| =? cdecl.(ind_npars)) &&
        forallb (fun x => nested_arg kn x || (mvp_inner_occ_r10 Σ kn x ||
          match x with
          | tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && mvp_inner_occ_r10 Σ kn t
          | _ => false
          end)) args &&
        negb (forallb (no_ind_occ kn) args)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

(** Run 11 (C1/C4): an argument of an inner occurrence may be any key
    argument of the first level ([mvp_key_arg]: besides [nested_arg], a
    lambda telescope over a direct occurrence, [lam_occ_arg], or a bare
    variable, [rel_occ_arg], i.e. an open block-free data argument such as an
    earlier field).  The run 10 recogniser (arguments [nested_arg] or inner)
    is kept just above under the suffix [_r10], with [mvp_inner_occ_of_r10]
    and [mvp_inner_occ_eq_r10]. *)
Fixpoint mvp_inner_occ (Σ : global_declarations) (kn : kername) (a : term) {struct a} : bool :=
  match a with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        mvp_icontainer cdecl && is_nil idecl.(ind_indices) && (#|args| =? cdecl.(ind_npars)) &&
        forallb (fun x => mvp_key_arg kn x || (mvp_inner_occ Σ kn x ||
          match x with
          | tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && mvp_inner_occ Σ kn t
          | _ => false
          end)) args &&
        negb (forallb (no_ind_occ kn) args)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

Definition mvp_lam_inner_occ (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  match a with
  | tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && mvp_inner_occ Σ kn t
  | _ => false
  end.

Definition mvp_inner_x (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  mvp_inner_occ Σ kn a || mvp_lam_inner_occ Σ kn a.

(** The run 11 key recogniser, kept literally under the suffix [_r13]
    ([mvp_key_arg_x_of_r13]). *)
Definition mvp_key_arg_x_r13 (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  mvp_key_arg kn a || mvp_inner_x Σ kn a.

(** Run 14 (K): an opaque lambda key [fun x : A => t], with [A] closed and
    block-free and [t] closed under the binder and mentioning the block
    (anywhere, e.g. in a branch of a [match] on [x]).  The recogniser is only
    a syntactic filter: the key argument is compiled by renaming
    ([mvp_arg_old]) and checked against the container's parameter type by
    the cap gate ([mvp_args_capb]), which the model relies on. *)
Definition mvp_opq_arg_r16 (kn : kername) (a : term) : bool :=
  match a with
  | tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && closedn 1 t && negb (no_ind_occ kn t)
  | _ => false
  end.

(** Run 17 (M3b): an opaque lambda key open in the block parameters or the
    earlier fields, [fun x : A => t] with [A] block-free and [t] mentioning
    the block.  Like the run 14 one ([mvp_opq_arg_r16], kept by name) it is
    only a syntactic filter: the open variables of the key are those of any
    key argument (parameters are lifted over the captures by
    [mvp_abstract], earlier fields are captured), and the abstracted key is
    checked against the container's parameter type by the cap gate. *)
Definition mvp_opq_arg_p (kn : kername) (a : term) : bool :=
  match a with
  | tLambda _ _ _ A _ t => no_ind_occ kn A && negb (no_ind_occ kn t)
  | _ => false
  end.

Definition mvp_opq_arg (kn : kername) (a : term) : bool := mvp_opq_arg_r16 kn a || mvp_opq_arg_p kn a.

Lemma mvp_opq_arg_of_r16 kn a : mvp_opq_arg_r16 kn a = true -> mvp_opq_arg kn a = true.
Proof. rw /mvp_opq_arg. by move=> ->. Qed.

Definition mvp_key_arg_x (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  mvp_key_arg kn a || mvp_inner_x Σ kn a || mvp_opq_arg kn a.

(** The run 14 to run 16 key recogniser, kept literally under the suffix
    [_r16] ([mvp_key_arg_x_of_r16]). *)
Definition mvp_key_arg_x_r16 (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  mvp_key_arg kn a || mvp_inner_x Σ kn a || mvp_opq_arg_r16 kn a.

Lemma mvp_key_arg_x_of_r16 Σ kn a : mvp_key_arg_x_r16 Σ kn a = true -> mvp_key_arg_x Σ kn a = true.
Proof.
  rw /mvp_key_arg_x_r16 /mvp_key_arg_x. move=> /orP [->|h]; [done|].
  by rw (mvp_opq_arg_of_r16 _ _ h) orb_true_r.
Qed.

Lemma mvp_key_arg_x_of_r13 Σ kn a : mvp_key_arg_x_r13 Σ kn a = true -> mvp_key_arg_x Σ kn a = true.
Proof. rw /mvp_key_arg_x_r13 /mvp_key_arg_x. by move=> ->. Qed.

Lemma mvp_opq_arg_occ kn a : mvp_opq_arg kn a = true -> no_ind_occ kn a = false.
Proof.
  destruct a; try discriminate. rw /mvp_opq_arg. cbn [mvp_opq_arg_r16 mvp_opq_arg_p].
  move=> /orP [/andP [_ h]|/andP [_ h]]; cbn; move: h; destruct (no_ind_occ kn a3); try discriminate;
    by rw !andb_false_r.
Qed.

(** Run 19 (coordinator ruling 1): the mode switch of the run 18 arms (the
    parameter-open hole arm [mvp_hole_arg_p_mb] and the table replay under
    the block parameters [mvp_tbl_dpredb]).  Threaded like [mvp_ftab]; the
    global instance is OFF, so every gate defined without an explicit
    [mvp_hxf] (the plain gate [mvp_env_okb] and every frozen gate) keeps its
    run 17 acceptance; only the [_x] / [_n] gates pass [mvp_hx_on].

    Run 21 (coordinator ruling 3): the class moved here from
    [NestedMvpCompile] and got a second switch [mvp_kx], read by the
    occurrence recogniser [mvp_iocc] ([mvp_key_args_ok]): at [mvp_kx] a key
    argument may also be an OPEN argument without block occurrence.  Both
    [mvp_hx_off] (global instance) and [mvp_hx_on] (the [_x] gate and the
    run 19 / run 20 arms) have [mvp_kx = false], so every gate defined
    before run 21 keeps exactly its acceptance; only the run 21 arm passes
    [mvp_hkx_on]. *)
Class mvp_hxf := { mvp_hx : bool ; mvp_kx : bool ; mvp_cx : bool ; mvp_ux : bool ; mvp_sx : bool ; mvp_wx : bool ; mvp_nx : bool ; mvp_ox : bool ; mvp_px : bool ; mvp_lx : bool ; mvp_lc : bool ; mvp_li : bool ; mvp_tx : bool ; mvp_bx : bool ; mvp_dx : bool ; mvp_ex : bool ; mvp_rx : bool ; mvp_gx : bool ; mvp_yx : bool ; mvp_ax : bool ; mvp_fx : bool }.
#[global] Instance mvp_hx_off : mvp_hxf | 100 := {| mvp_hx := false ; mvp_kx := false ; mvp_cx := false ; mvp_ux := false ; mvp_sx := false ; mvp_wx := false ; mvp_nx := false ; mvp_ox := false ; mvp_px := false ; mvp_lx := false ; mvp_lc := false ; mvp_li := false ; mvp_tx := false ; mvp_bx := false ; mvp_dx := false ; mvp_ex := false ; mvp_rx := false ; mvp_gx := false ; mvp_yx := false ; mvp_ax := false ; mvp_fx := false |}.
Definition mvp_hx_on : mvp_hxf := {| mvp_hx := true ; mvp_kx := false ; mvp_cx := false ; mvp_ux := false ; mvp_sx := false ; mvp_wx := false ; mvp_nx := false ; mvp_ox := false ; mvp_px := false ; mvp_lx := false ; mvp_lc := false ; mvp_li := false ; mvp_tx := false ; mvp_bx := false ; mvp_dx := false ; mvp_ex := false ; mvp_rx := false ; mvp_gx := false ; mvp_yx := false ; mvp_ax := false ; mvp_fx := false |}.
Definition mvp_hkx_on : mvp_hxf := {| mvp_hx := true ; mvp_kx := true ; mvp_cx := false ; mvp_ux := false ; mvp_sx := false ; mvp_wx := false ; mvp_nx := false ; mvp_ox := false ; mvp_px := false ; mvp_lx := false ; mvp_lc := false ; mvp_li := false ; mvp_tx := false ; mvp_bx := false ; mvp_dx := false ; mvp_ex := false ; mvp_rx := false ; mvp_gx := false ; mvp_yx := false ; mvp_ax := false ; mvp_fx := false |}.
(** Run 26 (coordinator ruling 1, C3): a third switch [mvp_cx], read by the
    compiler ([mvp_lam_capb], [mvp_ref_idx_x], the lambda arm of
    [mvp_inner_caps]) and by the lambda copy-reference check
    ([mvp_lccap_typeb]): at [mvp_cx] an inner occurrence below a lambda
    argument may capture the lambda's own variable; its copy then takes
    that variable as an index (binder type: the lambda's closed domain).
    Every earlier instance has [mvp_cx = false]; only the run 26 arm passes
    [mvp_hkcx_on]. *)
Definition mvp_hkcx_on : mvp_hxf := {| mvp_hx := true ; mvp_kx := true ; mvp_cx := true ; mvp_ux := false ; mvp_sx := false ; mvp_wx := false ; mvp_nx := false ; mvp_ox := false ; mvp_px := false ; mvp_lx := false ; mvp_lc := false ; mvp_li := false ; mvp_tx := false ; mvp_bx := false ; mvp_dx := false ; mvp_ex := false ; mvp_rx := false ; mvp_gx := false ; mvp_yx := false ; mvp_ax := false ; mvp_fx := false |}.
(** Run 28 (coordinator ruling 2, S2): a fourth switch [mvp_ux]: at
    [mvp_ux] a container key argument may be a direct block occurrence
    under (possibly stacked) explicit lifts [tUp s s' X], read by the
    recogniser, the compiler and the copy gate.  Every earlier instance has
    [mvp_ux = false]; only the run 28 arm passes [mvp_hkcux_on]. *)
Definition mvp_hkcux_on : mvp_hxf := {| mvp_hx := true ; mvp_kx := true ; mvp_cx := true ; mvp_ux := true ; mvp_sx := false ; mvp_wx := false ; mvp_nx := false ; mvp_ox := false ; mvp_px := false ; mvp_lx := false ; mvp_lc := false ; mvp_li := false ; mvp_tx := false ; mvp_bx := false ; mvp_dx := false ; mvp_ex := false ; mvp_rx := false ; mvp_gx := false ; mvp_yx := false ; mvp_ax := false ; mvp_fx := false |}.
(** Run 30 (S2): a fifth switch [mvp_sx], read only through [mvp_ssw]
    below (so only together with [mvp_kx] and [mvp_ux]): at [mvp_ssw] a
    fixed copy field whose key-specialised type is a lifted reference to the
    target ([tUp .. (tInd target ..)]) is compiled at the body of the lift,
    and a container argument may be such a lifted reference.  Every earlier
    instance, [mvp_hkcux_on] included, has [mvp_sx = false], so the run 29
    arm is unchanged; only the run 30 arm passes [mvp_hkcusx_on]. *)
Definition mvp_hkcusx_on : mvp_hxf := {| mvp_hx := true ; mvp_kx := true ; mvp_cx := true ; mvp_ux := true ; mvp_sx := true ; mvp_wx := false ; mvp_nx := false ; mvp_ox := false ; mvp_px := false ; mvp_lx := false ; mvp_lc := false ; mvp_li := false ; mvp_tx := false ; mvp_bx := false ; mvp_dx := false ; mvp_ex := false ; mvp_rx := false ; mvp_gx := false ; mvp_yx := false ; mvp_ax := false ; mvp_fx := false |}.
(** Run 32 (D4, N4, N1): a sixth switch [mvp_wx], read only by checks
    (never by the compiler): at [mvp_wx] the capture telescopes of the
    occurrences of a key are compared up to the binder name
    ([mvp_binder_eqwb], NestedMvpCompile.v), a capture binder type and a key
    index type may be accepted by the lift-aware level test and inference
    ([mvp_cap_binder_wb], [mvp_copy_ix_wb]), and the level set of the level
    tests also reads the constructor argument telescopes ([mvp_levels_w]).
    Each new alternative is written [if old then true else if mvp_wx then
    new else false], so every earlier instance, [mvp_hkcusx_on] included,
    has [mvp_wx = false] and runs its previous checks; only the run 32 arm
    passes [mvp_hkcusxw_on]. *)
Definition mvp_hkcusxw_on : mvp_hxf := {| mvp_hx := true ; mvp_kx := true ; mvp_cx := true ; mvp_ux := true ; mvp_sx := true ; mvp_wx := true ; mvp_nx := false ; mvp_ox := false ; mvp_px := false ; mvp_lx := false ; mvp_lc := false ; mvp_li := false ; mvp_tx := false ; mvp_bx := false ; mvp_dx := false ; mvp_ex := false ; mvp_rx := false ; mvp_gx := false ; mvp_yx := false ; mvp_ax := false ; mvp_fx := false |}.
(** Run 33 (N4 at the argument side; reserved for N2): a seventh switch
    [mvp_nx].  In run 33 it is read only by checks (never by the compiler):
    at [mvp_nx] the type of a DEPENDENT container parameter, instantiated at
    the earlier key arguments, may be accepted by the lift-aware level test
    and the application-aware inference ([mvp_dtype_wb], NestedMvpTarget.v)
    when the run 32 test ([mvp_dtype_okb]) refuses it.  The new alternative
    is written [if old then true else if mvp_nx then new else false], so
    every earlier instance, [mvp_hkcusxw_on] included, has [mvp_nx = false]
    and runs its previous checks; only the run 33 arm passes
    [mvp_hkcusxwn_on]. *)
Definition mvp_hkcusxwn_on : mvp_hxf := {| mvp_hx := true ; mvp_kx := true ; mvp_cx := true ; mvp_ux := true ; mvp_sx := true ; mvp_wx := true ; mvp_nx := true ; mvp_ox := false ; mvp_px := false ; mvp_lx := false ; mvp_lc := false ; mvp_li := false ; mvp_tx := false ; mvp_bx := false ; mvp_dx := false ; mvp_ex := false ; mvp_rx := false ; mvp_gx := false ; mvp_yx := false ; mvp_ax := false ; mvp_fx := false |}.
(** Run 35 (S2 leaf with index arguments; reserved for N3): an eighth
    switch [mvp_ox].  In run 35 it is read only by one check (never by the
    compiler): at [mvp_ox] a container argument that is a lifted direct
    occurrence of the target ([mvp_s2_arg_mb], NestedMvpTarget.v) may have
    index arguments outside the fragment of the plain inference; they are
    then checked by the lift-aware level test and the conversion-aware
    instance check at the copy-side oracle ([mvp_clam0_ib]).  The new
    alternative is written [if old then true else if mvp_ox then new else
    false], so every earlier instance, [mvp_hkcusxwn_on] included, has
    [mvp_ox = false] and runs its previous checks; only the run 35 arms
    pass [mvp_hkcusxwno_on]. *)
Definition mvp_hkcusxwno_on : mvp_hxf := {| mvp_hx := true ; mvp_kx := true ; mvp_cx := true ; mvp_ux := true ; mvp_sx := true ; mvp_wx := true ; mvp_nx := true ; mvp_ox := true ; mvp_px := false ; mvp_lx := false ; mvp_lc := false ; mvp_li := false ; mvp_tx := false ; mvp_bx := false ; mvp_dx := false ; mvp_ex := false ; mvp_rx := false ; mvp_gx := false ; mvp_yx := false ; mvp_ax := false ; mvp_fx := false |}.

(** Run 35: a flag record with its eighth switch set.  Used only in
    statements (monotonicity of the checks in [mvp_ox], NestedMvpTarget.v
    and ModelNestedEnv.v): [mvp_hkcusxwn_on] is [mvp_ox_set false
    mvp_hkcusxwn_on] and [mvp_hkcusxwno_on] is [mvp_ox_set true
    mvp_hkcusxwn_on], both by conversion. *)
Definition mvp_ox_set (o : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := o ; mvp_px := @mvp_px h ; mvp_lx := @mvp_lx h ; mvp_lc := @mvp_lc h ; mvp_li := @mvp_li h ; mvp_tx := @mvp_tx h ; mvp_bx := @mvp_bx h ; mvp_dx := @mvp_dx h ; mvp_ex := @mvp_ex h ; mvp_rx := @mvp_rx h ; mvp_gx := @mvp_gx h ; mvp_yx := @mvp_yx h ; mvp_ax := @mvp_ax h ; mvp_fx := @mvp_fx h |}.

(** Run 36 (decision P): the ninth switch [mvp_px].  It is read only by
    the open argument class of [NestedMvpTarget] ([mvp_arg_capb], through
    the flag-free dispatcher [mvp_open_arg_wb]): at [mvp_px] a sort [Prop]
    may occur in an open key argument, in its parameter type and in the
    capture types.  Every instance above has [mvp_px = false].  The live
    gate of ModelNestedEnv.v sets it to [negb use_sprop], i.e. it reads
    the checker flag [use_sprop]; the soundness proofs only use
    [mvp_px_sound] below, which holds there by construction.  [mvp_px_set]
    changes only that switch. *)
Definition mvp_px_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := b ; mvp_lx := @mvp_lx h ; mvp_lc := @mvp_lc h ; mvp_li := @mvp_li h ; mvp_tx := @mvp_tx h ; mvp_bx := @mvp_bx h ; mvp_dx := @mvp_dx h ; mvp_ex := @mvp_ex h ; mvp_rx := @mvp_rx h ; mvp_gx := @mvp_gx h ; mvp_yx := @mvp_yx h ; mvp_ax := @mvp_ax h ; mvp_fx := @mvp_fx h |}.

(** The switch [mvp_px] is on only when the sort [Prop] is well formed,
    i.e. when the checker flag [use_sprop] is off.  A class, so that it is
    found from the section contexts and at the concrete records. *)
Class mvp_px_sound {cf : checker_flags} (h : mvp_hxf) : Prop :=
  mvp_px_ok : @mvp_px h = true -> use_sprop = false.

#[global] Instance mvp_px_sound_ox {cf : checker_flags} o h {hs : mvp_px_sound h} : mvp_px_sound (mvp_ox_set o h) := hs.
#[global] Instance mvp_px_sound_neg {cf : checker_flags} h : mvp_px_sound (mvp_px_set (negb use_sprop) h).
Proof. rw /mvp_px_sound /=. destruct use_sprop; [discriminate|reflexivity]. Qed.
#[global] Hint Extern 3 (@mvp_px_sound _ _) => (intro; discriminate) : typeclass_instances.

(** Run 36: the live instance, [mvp_hkcusxwno_on] with [mvp_px] set to
    [negb use_sprop] (the sort [Prop] in a container argument is accepted
    exactly when the checker flags make it well formed). *)
Definition mvp_hkcusxwnop_on {cf : checker_flags} : mvp_hxf := mvp_px_set (negb use_sprop) mvp_hkcusxwno_on.
#[global] Instance mvp_px_sound_hkcusxwnop {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnop_on :=
  mvp_px_sound_neg mvp_hkcusxwno_on.

(** Run 37 (D1): the tenth switch [mvp_lx], the lifted inner occurrence
    (read by [mvp_key_args_ok] and, through [mvp_lsw], by the compiler of
    NestedMvpCompile.v and the cap check of NestedMvpTarget.v).  Every
    instance above has [mvp_lx = false]; [mvp_lx_set] changes only that
    switch. *)
Definition mvp_lx_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := @mvp_px h ; mvp_lx := b ; mvp_lc := @mvp_lc h ; mvp_li := @mvp_li h ; mvp_tx := @mvp_tx h ; mvp_bx := @mvp_bx h ; mvp_dx := @mvp_dx h ; mvp_ex := @mvp_ex h ; mvp_rx := @mvp_rx h ; mvp_gx := @mvp_gx h ; mvp_yx := @mvp_yx h ; mvp_ax := @mvp_ax h ; mvp_fx := @mvp_fx h |}.
#[global] Instance mvp_px_sound_lx {cf : checker_flags} b h {hs : mvp_px_sound h} : mvp_px_sound (mvp_lx_set b h) := hs.

(** Run 37: the live instance, [mvp_hkcusxwnop_on] with [mvp_lx] on. *)
Definition mvp_hkcusxwnopl_on {cf : checker_flags} : mvp_hxf := mvp_lx_set true mvp_hkcusxwnop_on.
#[global] Instance mvp_px_sound_hkcusxwnopl {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnopl_on :=
  mvp_px_sound_lx true mvp_hkcusxwnop_on.

(** Run 41 (D1, route a2): the eleventh switch [mvp_lc], read only by the
    compiler of NestedMvpCompile.v ([mvp_lcs]): at [mvp_lc] the innermost
    lift of a lifted copy reference [tUp^m (I_c ..)] gets as source sort the
    capture-lifted sort of the copy, computed at the occurrence from its own
    captures.  Every instance above has [mvp_lc = false] (their compiled
    texts are unchanged); [mvp_lc_set] changes only that switch. *)
Definition mvp_lc_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := @mvp_px h ; mvp_lx := @mvp_lx h ; mvp_lc := b ; mvp_li := @mvp_li h ; mvp_tx := @mvp_tx h ; mvp_bx := @mvp_bx h ; mvp_dx := @mvp_dx h ; mvp_ex := @mvp_ex h ; mvp_rx := @mvp_rx h ; mvp_gx := @mvp_gx h ; mvp_yx := @mvp_yx h ; mvp_ax := @mvp_ax h ; mvp_fx := @mvp_fx h |}.
#[global] Instance mvp_px_sound_lc {cf : checker_flags} b h {hs : mvp_px_sound h} : mvp_px_sound (mvp_lc_set b h) := hs.

(** Run 41: the live instance, [mvp_hkcusxwnopl_on] with [mvp_lc] on. *)
Definition mvp_hkcusxwnoplc_on {cf : checker_flags} : mvp_hxf := mvp_lc_set true mvp_hkcusxwnopl_on.
#[global] Instance mvp_px_sound_hkcusxwnoplc {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnoplc_on :=
  mvp_px_sound_lc true mvp_hkcusxwnopl_on.

(** Run 42: the twelfth switch [mvp_li], read only by the capture
    computation of NestedMvpCompile.v ([mvp_inner_caps]): at [mvp_li] the
    search for the captures of a key goes on below a lifted inner
    occurrence [tUp^m (C ..)] of another key (before, an inner occurrence
    nested under a lifted one contributed no captures).  Every instance
    above has [mvp_li = false] (their compiled texts are unchanged);
    [mvp_li_set] changes only that switch. *)
Definition mvp_li_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := @mvp_px h ; mvp_lx := @mvp_lx h ;
     mvp_lc := @mvp_lc h ; mvp_li := b ; mvp_tx := @mvp_tx h ; mvp_bx := @mvp_bx h ; mvp_dx := @mvp_dx h ; mvp_ex := @mvp_ex h ; mvp_rx := @mvp_rx h ; mvp_gx := @mvp_gx h ; mvp_yx := @mvp_yx h ; mvp_ax := @mvp_ax h ; mvp_fx := @mvp_fx h |}.
#[global] Instance mvp_px_sound_li {cf : checker_flags} b h {hs : mvp_px_sound h} : mvp_px_sound (mvp_li_set b h) := hs.

(** Run 42: the live instance, [mvp_hkcusxwnoplc_on] with [mvp_li] on. *)
Definition mvp_hkcusxwnoplci_on {cf : checker_flags} : mvp_hxf := mvp_li_set true mvp_hkcusxwnoplc_on.
#[global] Instance mvp_px_sound_hkcusxwnoplci {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnoplci_on :=
  mvp_px_sound_li true mvp_hkcusxwnoplc_on.

(** Run 43 (key 10): the thirteenth switch [mvp_tx], read only by one check
    of NestedMvpTarget.v (never by the compiler): at [mvp_tx] a container
    argument that is a lambda telescope over a reference to the block may
    have the remaining telescopes of its lambdas and of the parameter type
    outside the fragment of the plain inference; they are then checked by
    the lift-aware level test and the conversion-aware inference at the
    copy-side oracle ([mvp_tele_ib], through [mvp_clamn_arg_ib]).  The new
    alternative is the last arm of [mvp_arg_capb], written [if old then true
    else if mvp_tx then new else false], so every instance above has
    [mvp_tx = false] and runs its previous checks; [mvp_tx_set] changes only
    that switch. *)
Definition mvp_tx_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := @mvp_px h ; mvp_lx := @mvp_lx h ;
     mvp_lc := @mvp_lc h ; mvp_li := @mvp_li h ; mvp_tx := b ; mvp_bx := @mvp_bx h ; mvp_dx := @mvp_dx h ; mvp_ex := @mvp_ex h ; mvp_rx := @mvp_rx h ; mvp_gx := @mvp_gx h ; mvp_yx := @mvp_yx h ; mvp_ax := @mvp_ax h ; mvp_fx := @mvp_fx h |}.
#[global] Instance mvp_px_sound_tx {cf : checker_flags} b h {hs : mvp_px_sound h} : mvp_px_sound (mvp_tx_set b h) := hs.

(** Run 43: the live instance, [mvp_hkcusxwnoplci_on] with [mvp_tx] on. *)
Definition mvp_hkcusxwnoplcit_on {cf : checker_flags} : mvp_hxf := mvp_tx_set true mvp_hkcusxwnoplci_on.
#[global] Instance mvp_px_sound_hkcusxwnoplcit {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnoplcit_on :=
  mvp_px_sound_tx true mvp_hkcusxwnoplci_on.

(** Run 44 (B'): the fourteenth switch [mvp_bx], read only by the oracle of
    the β-field check of NestedMvpTarget.v ([mvp_beta_xokw], never by the
    compiler): at [mvp_bx] an argument of a β-field (a field
    [(fun (x : A) .. => I ..) a ..] of a container, replaced by its reduct)
    that the closed-argument oracle [mvp_xokb] refuses may mention the
    earlier fields and the captures whose types are closed; it is then
    typed in the context of these types by the conversion-aware inference
    at the copy-side oracle ([mvp_xoko] of NestedMvpXOracle.v).  The new
    alternative is written [if old then true else if mvp_bx then new else
    false], so every instance above has [mvp_bx = false] and runs its
    previous checks; [mvp_bx_set] changes only that switch. *)
Definition mvp_bx_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := @mvp_px h ; mvp_lx := @mvp_lx h ;
     mvp_lc := @mvp_lc h ; mvp_li := @mvp_li h ; mvp_tx := @mvp_tx h ; mvp_bx := b ; mvp_dx := @mvp_dx h ; mvp_ex := @mvp_ex h ; mvp_rx := @mvp_rx h ; mvp_gx := @mvp_gx h ; mvp_yx := @mvp_yx h ; mvp_ax := @mvp_ax h ; mvp_fx := @mvp_fx h |}.
#[global] Instance mvp_px_sound_bx {cf : checker_flags} b h {hs : mvp_px_sound h} : mvp_px_sound (mvp_bx_set b h) := hs.

(** Run 44: the live instance, [mvp_hkcusxwnoplcit_on] with [mvp_bx] on. *)
Definition mvp_hkcusxwnoplcitb_on {cf : checker_flags} : mvp_hxf := mvp_bx_set true mvp_hkcusxwnoplcit_on.
#[global] Instance mvp_px_sound_hkcusxwnoplcitb {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnoplcitb_on :=
  mvp_px_sound_bx true mvp_hkcusxwnoplcit_on.

(** Run 45 (D2): the fifteenth switch [mvp_dx], read only by the capture
    gate's order check [mvp_order_capb] of NestedMvpTarget.v (never by the
    compiler): at [mvp_dx] a late field that the literal late check
    [mvp_late_fieldb true] refuses is checked again by the conversion-aware
    inference [mvp_infer_cv] at the oracle [mvp_late_cv].  The new
    alternative is written [if old then true else if dx then new else
    false] with the switch passed as an explicit argument, so every instance
    above has [mvp_dx = false] and runs its previous checks; [mvp_dx_set]
    changes only that switch. *)
Definition mvp_dx_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := @mvp_px h ; mvp_lx := @mvp_lx h ;
     mvp_lc := @mvp_lc h ; mvp_li := @mvp_li h ; mvp_tx := @mvp_tx h ; mvp_bx := @mvp_bx h ; mvp_dx := b ; mvp_ex := @mvp_ex h ; mvp_rx := @mvp_rx h ; mvp_gx := @mvp_gx h ; mvp_yx := @mvp_yx h ; mvp_ax := @mvp_ax h ; mvp_fx := @mvp_fx h |}.
#[global] Instance mvp_px_sound_dx {cf : checker_flags} b h {hs : mvp_px_sound h} : mvp_px_sound (mvp_dx_set b h) := hs.

(** Run 45: the live instance, [mvp_hkcusxwnoplcitb_on] with [mvp_dx] on. *)
Definition mvp_hkcusxwnoplcitbd_on {cf : checker_flags} : mvp_hxf := mvp_dx_set true mvp_hkcusxwnoplcitb_on.
#[global] Instance mvp_px_sound_hkcusxwnoplcitbd {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnoplcitbd_on :=
  mvp_px_sound_dx true mvp_hkcusxwnoplcitb_on.

(** Run 46: the sixteenth switch [mvp_ex], read only by the capture gate's
    order check [mvp_order_capb] of NestedMvpTarget.v (never by the
    compiler): at [mvp_ex] the late oracle gains one entry, [mvp_cv_d2u] of
    NestedMvpConvD.v (an inferred type under outer lifts is lowered,
    [type_Lower], then compared by [mvp_cv_d2]).  The entry is written [if
    old then true else if ex then new else false] with the switch passed as
    an explicit argument ([mvp_late_cve]), so every instance above has
    [mvp_ex = false] and accepts what it accepted; [mvp_ex_set] changes only
    that switch. *)
Definition mvp_ex_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := @mvp_px h ; mvp_lx := @mvp_lx h ;
     mvp_lc := @mvp_lc h ; mvp_li := @mvp_li h ; mvp_tx := @mvp_tx h ; mvp_bx := @mvp_bx h ; mvp_dx := @mvp_dx h ; mvp_ex := b ; mvp_rx := @mvp_rx h ; mvp_gx := @mvp_gx h ; mvp_yx := @mvp_yx h ; mvp_ax := @mvp_ax h ; mvp_fx := @mvp_fx h |}.
#[global] Instance mvp_px_sound_ex {cf : checker_flags} b h {hs : mvp_px_sound h} : mvp_px_sound (mvp_ex_set b h) := hs.

(** Run 46: the live instance, [mvp_hkcusxwnoplcitbd_on] with [mvp_ex] on. *)
Definition mvp_hkcusxwnoplcitbde_on {cf : checker_flags} : mvp_hxf := mvp_ex_set true mvp_hkcusxwnoplcitbd_on.
#[global] Instance mvp_px_sound_hkcusxwnoplcitbde {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnoplcitbde_on :=
  mvp_px_sound_ex true mvp_hkcusxwnoplcitbd_on.

(** Run 47: the seventeenth switch [mvp_rx], read only by the capture
    gate's result-index check [mvp_indexed_capb] of NestedMvpTarget.v
    (never by the compiler): at [mvp_rx] the instance check of the result
    indices of a constructor with a genuine occurrence
    ([mvp_res_inst_cvib]) reads the late oracle [mvp_late_cve] (the oracle
    of the late and lead checks, runs 45 and 46, at the switch [mvp_ex])
    instead of the gate oracle [mvp_gate_cv].  The late oracle extends the
    gate oracle ([mvp_gate_cv_late_e]), so the switch only adds successes
    ([mvp_indexed_dvb_on]); it is passed as an explicit argument and
    exactly one oracle is run ([mvp_indexed_dvb]).  Every instance
    above has [mvp_rx = false] and accepts what it accepted; [mvp_rx_set]
    changes only that switch. *)
Definition mvp_rx_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := @mvp_px h ; mvp_lx := @mvp_lx h ;
     mvp_lc := @mvp_lc h ; mvp_li := @mvp_li h ; mvp_tx := @mvp_tx h ; mvp_bx := @mvp_bx h ; mvp_dx := @mvp_dx h ;
     mvp_ex := @mvp_ex h ; mvp_rx := b ; mvp_gx := @mvp_gx h ; mvp_yx := @mvp_yx h ; mvp_ax := @mvp_ax h ; mvp_fx := @mvp_fx h |}.
#[global] Instance mvp_px_sound_rx {cf : checker_flags} b h {hs : mvp_px_sound h} : mvp_px_sound (mvp_rx_set b h) := hs.

(** Run 47: the live instance, [mvp_hkcusxwnoplcitbde_on] with [mvp_rx] on. *)
Definition mvp_hkcusxwnoplcitbder_on {cf : checker_flags} : mvp_hxf := mvp_rx_set true mvp_hkcusxwnoplcitbde_on.
#[global] Instance mvp_px_sound_hkcusxwnoplcitbder {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnoplcitbder_on :=
  mvp_px_sound_rx true mvp_hkcusxwnoplcitbde_on.

(** Run 49 (route G): the eighteenth switch [mvp_gx].  It is read by the
    compiler of NestedMvpCompile.v through [mvp_gsw] (below, Section KX),
    passed as an explicit argument: at [mvp_gsw] a key argument
    [fun t : A => tUp .. (tUp .. X)] with [X] an inner occurrence (a lambda
    over a lifted inner occurrence, the family argument of a polymorphic
    container such as [sigT] after the certified eta step of run 48) is
    read as the inner occurrence [X] at lambda depth 1, and compiled to the
    lambda over the lift chain over the reference to the copy of [X]
    ([mvp_lam_up_inner_u], below, is the flag-free recogniser).  Such an
    argument is accepted by the earlier recognisers as an opaque key
    argument ([mvp_opq_arg_p]) and compiled as such when the switch is off,
    so the arm changes the compiled text of inputs the earlier instances
    read: it sits behind the switch.  Every instance above has
    [mvp_gx = false] and compiles to the text it compiled to;
    [mvp_gx_set] changes only that switch. *)
Definition mvp_gx_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := @mvp_px h ; mvp_lx := @mvp_lx h ;
     mvp_lc := @mvp_lc h ; mvp_li := @mvp_li h ; mvp_tx := @mvp_tx h ; mvp_bx := @mvp_bx h ; mvp_dx := @mvp_dx h ;
     mvp_ex := @mvp_ex h ; mvp_rx := @mvp_rx h ; mvp_gx := b ; mvp_yx := @mvp_yx h ; mvp_ax := @mvp_ax h ; mvp_fx := @mvp_fx h |}.
#[global] Instance mvp_px_sound_gx {cf : checker_flags} b h {hs : mvp_px_sound h} : mvp_px_sound (mvp_gx_set b h) := hs.

(** Run 49: [mvp_hkcusxwnoplcitbder_on] with [mvp_gx] on. *)
Definition mvp_hkcusxwnoplcitbderg_on {cf : checker_flags} : mvp_hxf := mvp_gx_set true mvp_hkcusxwnoplcitbder_on.
#[global] Instance mvp_px_sound_hkcusxwnoplcitbderg {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnoplcitbderg_on :=
  mvp_px_sound_gx true mvp_hkcusxwnoplcitbder_on.

(** Run 53: the nineteenth switch [mvp_yx].  It is read only by the capture
    check of a key ([mvp_container_capb_at] / [mvp_container_capb_atl] of
    NestedMvpTarget.v): after the lead restriction with the conversion
    oracle of the copies [mvp_copy_cv] has refused, the same restriction
    with the oracle [mvp_copy_cvy] (the δ/β-aware oracle [mvp_cv_d2] of
    NestedMvpConvD.v: n-ary δβ on the inferred or the expected side,
    [mvp_cv_upind] in both directions, Lower moves), and likewise for the
    lead checks at the β-lead ([mvp_beta_idx_okb_y]).  The compiler does not
    read it.  Every instance above has [mvp_yx = false]; [mvp_yx_set]
    changes only that switch. *)
Definition mvp_yx_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := @mvp_px h ; mvp_lx := @mvp_lx h ;
     mvp_lc := @mvp_lc h ; mvp_li := @mvp_li h ; mvp_tx := @mvp_tx h ; mvp_bx := @mvp_bx h ; mvp_dx := @mvp_dx h ;
     mvp_ex := @mvp_ex h ; mvp_rx := @mvp_rx h ; mvp_gx := @mvp_gx h ; mvp_yx := b ; mvp_ax := @mvp_ax h ; mvp_fx := @mvp_fx h |}.
#[global] Instance mvp_px_sound_yx {cf : checker_flags} b h {hs : mvp_px_sound h} : mvp_px_sound (mvp_yx_set b h) := hs.

(** Run 53: [mvp_hkcusxwnoplcitbderg_on] with [mvp_yx] on. *)
Definition mvp_hkcusxwnoplcitbdergy_on {cf : checker_flags} : mvp_hxf := mvp_yx_set true mvp_hkcusxwnoplcitbderg_on.
#[global] Instance mvp_px_sound_hkcusxwnoplcitbdergy {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnoplcitbdergy_on :=
  mvp_px_sound_yx true mvp_hkcusxwnoplcitbderg_on.

(** Run 55: the twentieth switch [mvp_ax].  Two readers, both in the form
    [if old then true else if mvp_ax then new else false]: the eighth arm of
    the key-argument check ([mvp_arg_capb] / [mvp_arg_capb_mt] of
    NestedMvpTarget.v), the run 51 class [mvp_lamupx_arg_mb] (a lambda over
    a lifted reference to a copy whose domain is a lift, route E stage 1),
    and the domain-annotation test of the β side condition in capture mode
    ([mvp_beta_aok]): [mvp_wfc 0], else [mvp_wfu 0] (the same test through
    [tUp]).  The compiler does not read it.  Every instance above has
    [mvp_ax = false]; [mvp_ax_set] changes only that switch. *)
Definition mvp_ax_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := @mvp_px h ; mvp_lx := @mvp_lx h ;
     mvp_lc := @mvp_lc h ; mvp_li := @mvp_li h ; mvp_tx := @mvp_tx h ; mvp_bx := @mvp_bx h ; mvp_dx := @mvp_dx h ;
     mvp_ex := @mvp_ex h ; mvp_rx := @mvp_rx h ; mvp_gx := @mvp_gx h ; mvp_yx := @mvp_yx h ; mvp_ax := b ; mvp_fx := @mvp_fx h |}.
#[global] Instance mvp_px_sound_ax {cf : checker_flags} b h {hs : mvp_px_sound h} : mvp_px_sound (mvp_ax_set b h) := hs.

(** Run 55: [mvp_hkcusxwnoplcitbdergy_on] with [mvp_ax] on. *)
Definition mvp_hkcusxwnoplcitbdergya_on {cf : checker_flags} : mvp_hxf := mvp_ax_set true mvp_hkcusxwnoplcitbdergy_on.
#[global] Instance mvp_px_sound_hkcusxwnoplcitbdergya {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnoplcitbdergya_on :=
  mvp_px_sound_ax true mvp_hkcusxwnoplcitbdergy_on.

(** Run 58: the twenty-first switch [mvp_fx] (late fields of container
    copies, option C).  One reader, [mvp_copy_late_lt] of NestedMvpTarget.v
    (the late-field test of the third β arm [mvp_beta_key_okb_wyl]): with the
    switch off it is the run 18 test [mvp_copy_late_fieldb] (the late field
    is typed in the container's parameters alone); with it on, a field that
    fails it is retried in the parameters and the leading fields
    ([mvp_copy_late_field1b], in the form [if old then true else new]).  The
    compiler does not read it.  Every instance above has [mvp_fx = false];
    [mvp_fx_set] changes only that switch. *)
Definition mvp_fx_set (b : bool) (h : mvp_hxf) : mvp_hxf :=
  {| mvp_hx := @mvp_hx h ; mvp_kx := @mvp_kx h ; mvp_cx := @mvp_cx h ; mvp_ux := @mvp_ux h ; mvp_sx := @mvp_sx h ;
     mvp_wx := @mvp_wx h ; mvp_nx := @mvp_nx h ; mvp_ox := @mvp_ox h ; mvp_px := @mvp_px h ; mvp_lx := @mvp_lx h ;
     mvp_lc := @mvp_lc h ; mvp_li := @mvp_li h ; mvp_tx := @mvp_tx h ; mvp_bx := @mvp_bx h ; mvp_dx := @mvp_dx h ;
     mvp_ex := @mvp_ex h ; mvp_rx := @mvp_rx h ; mvp_gx := @mvp_gx h ; mvp_yx := @mvp_yx h ; mvp_ax := @mvp_ax h ; mvp_fx := b |}.
#[global] Instance mvp_px_sound_fx {cf : checker_flags} b h {hs : mvp_px_sound h} : mvp_px_sound (mvp_fx_set b h) := hs.

(** Run 58: [mvp_hkcusxwnoplcitbdergya_on] with [mvp_fx] on. *)
Definition mvp_hkcusxwnoplcitbdergyaf_on {cf : checker_flags} : mvp_hxf := mvp_fx_set true mvp_hkcusxwnoplcitbdergya_on.
#[global] Instance mvp_px_sound_hkcusxwnoplcitbdergyaf {cf : checker_flags} : mvp_px_sound mvp_hkcusxwnoplcitbdergyaf_on :=
  mvp_px_sound_fx true mvp_hkcusxwnoplcitbdergya_on.

(* Run 39: the temporary class [mvp_lx_off] of runs 37-38 is retired; the
   soundness proofs now cover the lifted inner occurrence at [mvp_lx = true]. *)

(** Run 21: the key arguments of an occurrence that mentions the block,
    each one recognised by [mvp_key_arg_x] or free of the block (possibly
    open: e.g. a let body of the zeta'd block replacing a variable key). *)
Definition mvp_keys_open (Σ : global_declarations) (kn : kername) (l : list term) : bool :=
  negb (forallb (no_ind_occ kn) l) && forallb (fun a => mvp_key_arg_x Σ kn a || no_ind_occ kn a) l.

(** Run 29 (coordinator rulings 1 and (b), S2/S3): the widened recogniser,
    kept in NEW flag-free constants ([_u]) so that no earlier constant reads
    the switch [mvp_ux].  [mvp_up_direct]: a direct block occurrence under at
    least one explicit lift [tUp s s' X] (stacked lifts allowed; the model
    reads a lift as its body, soundness through the FAS rules [type_Up] /
    [type_Raise] only).  [mvp_ux_arg]: such a lifted occurrence, or an
    argument free of the block (possibly open, e.g. mentioning a lambda
    variable or an earlier field; typed by the copy gate like any key
    argument).  [mvp_inner_occ_u] is [mvp_inner_occ] whose arguments may also
    be [mvp_ux_arg]s.  The compiler reads these only through the dispatchers
    [mvp_inner_occ_h] / [mvp_lam_inner_occ_h] below (at [mvp_kx && mvp_ux]),
    and the occurrence recogniser [mvp_iocc] through [mvp_keys_up]. *)
Definition mvp_up_direct (kn : kername) (a : term) : bool := negb (mvp_noup a) && direct_occ kn (mvp_strip_up a).
Definition mvp_ux_arg (kn : kername) (a : term) : bool := mvp_up_direct kn a || no_ind_occ kn a.

Fixpoint mvp_inner_occ_u (Σ : global_declarations) (kn : kername) (a : term) {struct a} : bool :=
  match a with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        mvp_icontainer cdecl && is_nil idecl.(ind_indices) && (#|args| =? cdecl.(ind_npars)) &&
        forallb (fun x => mvp_ux_arg kn x || mvp_key_arg kn x || (mvp_inner_occ_u Σ kn x ||
          match x with
          | tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && mvp_inner_occ_u Σ kn t
          | _ => false
          end)) args &&
        negb (forallb (no_ind_occ kn) args)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

Definition mvp_lam_inner_occ_u (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  match a with
  | tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && mvp_inner_occ_u Σ kn t
  | _ => false
  end.

Definition mvp_inner_x_u (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  mvp_inner_occ_u Σ kn a || mvp_lam_inner_occ_u Σ kn a.

(** Run 29 (S2/S3): a key list read under [mvp_kx && mvp_ux] by
    [mvp_key_args_ok]: it mentions the block and each argument is a key
    argument, a widened inner occurrence or an [mvp_ux_arg]. *)
Definition mvp_keys_up (Σ : global_declarations) (kn : kername) (l : list term) : bool :=
  negb (forallb (no_ind_occ kn) l) &&
  forallb (fun a => mvp_key_arg_x Σ kn a || mvp_inner_x_u Σ kn a || mvp_ux_arg kn a) l.

(** Run 37 (D1, decided by the user: the generator-mask route): the
    LIFTED inner occurrence, [tUp s1 s2 (.. (tUp _ _ X))] with at least one
    explicit lift and [X] a widened inner occurrence ([mvp_inner_occ_u]).
    With the probe mask [[true;true]] the elaborator lifts the [sigT] key
    arguments of the four [prod] fields of [PCUICTyping.typing] (Prod 7,
    Lambda 8, LetIn 9, App 9) in this way.  The compiler reads it as the
    inner occurrence [X] and rebuilds the lifts around the reference to the
    copy of [X] ([mvp_rewrap]); the model reads a lift as its body.
    Flag-free; read by [mvp_key_args_ok] only under [mvp_ux], behind the
    tenth switch [mvp_lx] ([mvp_keys_ul]), and by the compiler only at
    [mvp_lsw] (which implies [mvp_kx && mvp_ux]). *)
Definition mvp_up_inner_u (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  if mvp_noup a then false else mvp_inner_occ_u Σ kn (mvp_strip_up a).

(** Run 49 (route G): a lambda over a lifted inner occurrence
    [fun t : A => tUp .. (tUp .. X)], flag-free (the lambda arm of
    [mvp_lam_inner_occ_u] with the lifted body of [mvp_up_inner_u]). *)
Definition mvp_lam_up_inner_u (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  match a with
  | tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && mvp_up_inner_u Σ kn t
  | _ => false
  end.

(** Run 37: the key list of [mvp_keys_up] in which an argument may also be
    a lifted inner occurrence.  Each argument is tested by the run 29 test
    first ([if], not [||]). *)
Definition mvp_keys_ul (Σ : global_declarations) (kn : kername) (l : list term) : bool :=
  negb (forallb (no_ind_occ kn) l) &&
  forallb (fun a => if mvp_key_arg_x Σ kn a || mvp_inner_x_u Σ kn a || mvp_ux_arg kn a then true
                    else mvp_up_inner_u Σ kn a) l.

Lemma mvp_keys_ul_of_up Σ kn l : mvp_keys_up Σ kn l = true -> mvp_keys_ul Σ kn l = true.
Proof.
  rw /mvp_keys_up /mvp_keys_ul. move=> /andP [-> h]. cbn [andb].
  apply forallb_forall => x hx. by rw (proj1 (forallb_forall _ _) h x hx).
Qed.

(** Run 49 (route G): the inner occurrence one of whose arguments may also
    be a lambda over a lifted inner occurrence ([mvp_lam_up_inner_u]): the
    [sigT] of the four [prod] fields of [PCUICTyping.typing] under the
    variant D certificate, [sigT A (fun t : A => tUp .. X)], which sits
    itself under a lift inside the [prod].  NOT recursive: the other
    arguments are those of [mvp_inner_occ_u], and the body [X] of the
    lambda is an [mvp_inner_occ_u].  Flag-free; read by the compiler only
    at [mvp_gsw] (dispatcher [mvp_inner_occ_c] below) and by
    [mvp_key_args_ok] only at [mvp_gsw] ([mvp_keys_ug]). *)
Definition mvp_inner_occ_g (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  match a with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        mvp_icontainer cdecl && is_nil idecl.(ind_indices) && (#|args| =? cdecl.(ind_npars)) &&
        forallb (fun x => if mvp_ux_arg kn x || mvp_key_arg kn x || mvp_inner_x_u Σ kn x then true
                          else mvp_lam_up_inner_u Σ kn x) args &&
        negb (forallb (no_ind_occ kn) args)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

Definition mvp_up_inner_g (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  if mvp_noup a then false else mvp_inner_occ_g Σ kn (mvp_strip_up a).

(** Run 49: the key list of [mvp_keys_ul] in which an argument may also be
    an [mvp_inner_occ_g], possibly lifted.  Each argument is tested by the
    earlier tests first ([if], not [||]). *)
Definition mvp_keys_ug (Σ : global_declarations) (kn : kername) (l : list term) : bool :=
  negb (forallb (no_ind_occ kn) l) &&
  forallb (fun a => if mvp_key_arg_x Σ kn a || mvp_inner_x_u Σ kn a || mvp_ux_arg kn a then true
                    else if mvp_up_inner_u Σ kn a then true
                    else if mvp_inner_occ_g Σ kn a then true else mvp_up_inner_g Σ kn a) l.

Section KX.
Context {hxf : mvp_hxf}.

(* Run 49: the switch constants, moved here unchanged (read by
   [mvp_key_args_ok] below through [mvp_gsw]). *)
(** Run 29: the switch of the widened recogniser (a constant, so that
    [_ && _] patterns in proofs about the compiler do not see it). *)
Definition mvp_sw : bool := mvp_kx && mvp_ux.
(** Run 30: the switch of S2 (lifted references in copy fields), a constant
    for the same reason; an explicit [if], [mvp_sx] is read only at
    [mvp_sw]. *)
Definition mvp_ssw : bool := if mvp_sw then mvp_sx else false.
(** Run 37: the switch of the lifted inner occurrence in the compiler (a
    constant, read only at [mvp_sw]). *)
Definition mvp_lsw : bool := if mvp_sw then mvp_lx else false.

Lemma mvp_lsw_sw : mvp_lsw = true -> mvp_sw = true.
Proof. rw /mvp_lsw. by case: mvp_sw. Qed.
Lemma mvp_lsw_off : mvp_lx = false -> mvp_lsw = false.
Proof. rw /mvp_lsw. move=> ->. by case: mvp_sw. Qed.

(* Run 49: the switch of the lambda-over-lift arm of the compiler. *)
Definition mvp_gsw : bool := if mvp_lsw then mvp_gx else false.

Lemma mvp_gsw_lsw : mvp_gsw = true -> mvp_lsw = true.
Proof. rw /mvp_gsw. by destruct mvp_lsw. Qed.

Lemma mvp_gsw_off : mvp_gx = false -> mvp_gsw = false.
Proof. rw /mvp_gsw. move=> ->. by destruct mvp_lsw. Qed.


(** Run 29: under [mvp_kx && mvp_ux] also an [mvp_keys_up] list (the
    disjunct is [false] at every earlier instance).  It sits under an
    explicit [if mvp_ux] and not [mvp_ux && _]: [vm_compute] is
    call-by-value, so an [andb] argument would be evaluated at every call
    whatever the switch (measured in run 29: +30% on the test file); with
    the [if], the switch off does exactly the earlier work. *)
Definition mvp_key_args_ok (Σ : global_declarations) (kn : kername) (l : list term) : bool :=
  if forallb (mvp_key_arg_x Σ kn) l || (mvp_kx && (mvp_keys_open Σ kn l ||
    (if mvp_ux then (if mvp_keys_up Σ kn l then true else if mvp_lx then mvp_keys_ul Σ kn l else false) else false)))
  then true else if mvp_gsw then mvp_keys_ug Σ kn l else false.
(* Run 49 (route G): at [mvp_gsw] also an [mvp_keys_ug] list, in the form
   [if old then true else if switch then new else false]
   ([mvp_key_args_ok_gx_off]: with the switch off the text has the value of
   the run 37 one). *)
(* Run 37 (D1): under [mvp_ux], at [mvp_lx] also an [mvp_keys_ul] list,
   in the form [if old then true else if switch then new else false]
   ([mvp_key_args_ok_lx_off]: with [mvp_lx] off the text has the value of
   the run 29 one). *)

Lemma mvp_key_args_ok_lx_off Σ kn l : mvp_lx = false -> mvp_key_args_ok Σ kn l =
  forallb (mvp_key_arg_x Σ kn) l || (mvp_kx && (mvp_keys_open Σ kn l || (if mvp_ux then mvp_keys_up Σ kn l else false))).
Proof.
  rw /mvp_key_args_ok /mvp_gsw. move=> hl. rw (mvp_lsw_off hl) hl.
  destruct (forallb _ l), mvp_kx, (mvp_keys_open Σ kn l), mvp_ux, (mvp_keys_up Σ kn l); reflexivity.
Qed.

Lemma mvp_key_args_ok_gx_off Σ kn l : mvp_gsw = false -> mvp_key_args_ok Σ kn l =
  forallb (mvp_key_arg_x Σ kn) l || (mvp_kx && (mvp_keys_open Σ kn l ||
    (if mvp_ux then (if mvp_keys_up Σ kn l then true else if mvp_lx then mvp_keys_ul Σ kn l else false) else false))).
Proof. rw /mvp_key_args_ok. move=> ->. by case: (_ || _). Qed.

Lemma mvp_key_args_ok_ug Σ kn l : mvp_gsw = true -> mvp_keys_ug Σ kn l = true -> mvp_key_args_ok Σ kn l = true.
Proof. rw /mvp_key_args_ok. move=> -> ->. by case: (_ || _). Qed.

Lemma mvp_key_args_ok_up Σ kn l : mvp_kx = true -> mvp_ux = true -> mvp_keys_up Σ kn l = true ->
  mvp_key_args_ok Σ kn l = true.
Proof. rw /mvp_key_args_ok. move=> -> -> ->. by rw !orb_true_r. Qed.

Lemma mvp_key_args_ok_ul Σ kn l : mvp_kx = true -> mvp_ux = true -> mvp_lx = true -> mvp_keys_ul Σ kn l = true ->
  mvp_key_args_ok Σ kn l = true.
Proof. rw /mvp_key_args_ok. move=> -> -> -> ->. case: (mvp_keys_up Σ kn l); by rw !orb_true_r. Qed.

Lemma mvp_key_args_ok_of Σ kn l : forallb (mvp_key_arg_x Σ kn) l = true -> mvp_key_args_ok Σ kn l = true.
Proof. rw /mvp_key_args_ok. by move=> ->. Qed.

Lemma mvp_key_args_ok_off Σ kn l : mvp_kx = false -> mvp_key_args_ok Σ kn l = forallb (mvp_key_arg_x Σ kn) l.
Proof.
  rw /mvp_key_args_ok /mvp_gsw /mvp_lsw /mvp_sw. move=> ->. cbn [andb]. rw orb_false_r.
  by case: (forallb _ l).
Qed.

Definition mvp_iocc (Σ : global_declarations) (kn : kername) (t : term) : bool :=
  match t with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        mvp_icontainer cdecl &&
        (#|args| =? cdecl.(ind_npars) + #|idecl.(ind_indices)|) &&
        mvp_key_args_ok Σ kn (firstn cdecl.(ind_npars) args) &&
        forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

(** The occurrence recogniser of run 9 stage 3, kept literally. *)
Definition mvp_iocc_s3 (Σ : global_declarations) (kn : kername) (t : term) : bool :=
  match t with
  | tInd ind _ args =>
    negb (ind.(inductive_mind) == kn) &&
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl cdecl) =>
      match nth_error cdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        mvp_icontainer cdecl &&
        (#|args| =? cdecl.(ind_npars) + #|idecl.(ind_indices)|) &&
        forallb (mvp_key_arg_x_s3 Σ kn) (firstn cdecl.(ind_npars) args) &&
        forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args)
      | None => false
      end
    | _ => false
    end
  | _ => false
  end.

Lemma mvp_inner_occ_s3_iocc_r9 Σ kn a : mvp_inner_occ_s3 Σ kn a = true -> mvp_iocc_r9 Σ kn a = true.
Proof.
  rw /mvp_inner_occ_s3 /mvp_iocc_r9. destruct a; try discriminate.
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [/andP [/andP [-> hi] /Nat.eqb_spec hn] ha] _].
  destruct (ind_indices idecl); [|cbn in hi; discriminate hi]. cbn [andb length].
  rw Nat.add_0_r -hn Nat.eqb_refl firstn_all skipn_all /= andb_true_r.
  apply forallb_forall => x hx. rw /mvp_key_arg (proj1 (forallb_forall _ _) ha x hx). reflexivity.
Qed.

Lemma mvp_iocc_r9_args Σ kn ind u args : mvp_iocc_r9 Σ kn (tInd ind u args) = true ->
  exists cdecl, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    forallb (mvp_key_arg kn) (firstn cdecl.(ind_npars) args) = true.
Proof.
  rw /mvp_iocc_r9. destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [_ hk] _]. by exists cdecl.
Qed.

Lemma mvp_inner_occ_occ Σ kn a : mvp_inner_occ Σ kn a = true -> no_ind_occ kn a = false.
Proof.
  destruct a; try discriminate. cbn [mvp_inner_occ].
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [_ /negbTE h]. cbn. by rw h andb_false_r.
Qed.

Lemma mvp_inner_occ_not_key Σ kn a : mvp_inner_occ Σ kn a = true -> mvp_key_arg kn a = false.
Proof.
  intros h. have ho := mvp_inner_occ_occ _ _ _ h. move: h ho.
  rw /mvp_key_arg /nested_arg. destruct a; try discriminate. cbn [mvp_inner_occ].
  destruct (inductive_mind ind == kn) eqn:ek; [discriminate|]. intros _ ho.
  rw ho /= ek /=. reflexivity.
Qed.

(** Run 9, stage 2: what the stage 3 recogniser of an inner occurrence gives. *)
Lemma mvp_inner_occ_s3_inv Σ kn ind u args : mvp_inner_occ_s3 Σ kn (tInd ind u args) = true ->
  exists cdecl idecl, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\ idecl.(ind_indices) = [] /\
    #|args| = cdecl.(ind_npars) /\ forallb (nested_arg kn) args = true.
Proof.
  cbn. intros h. apply andb_prop in h as [_ h]. revert h.
  destruct (lookup_global Σ (inductive_mind ind)) as [[|cdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies cdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
  intros h.
  apply andb_prop in h as [h _]. apply andb_prop in h as [h h4]. apply andb_prop in h as [h h3].
  apply andb_prop in h as [_ h2].
  exists cdecl, idecl. split; [reflexivity|]. split; [exact hb|]. split; [|split; [|exact h4]].
  - revert h2. destruct (ind_indices idecl); [reflexivity|discriminate].
  - apply Nat.eqb_eq. exact h3.
Qed.

(** Stage 4: what the recursive recogniser of an inner occurrence gives. *)
Lemma mvp_inner_occ_inv Σ kn ind u args : mvp_inner_occ Σ kn (tInd ind u args) = true ->
  exists cdecl idecl, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\ idecl.(ind_indices) = [] /\
    #|args| = cdecl.(ind_npars) /\ forallb (fun x => mvp_key_arg kn x || mvp_inner_x Σ kn x) args = true.
Proof.
  cbn [mvp_inner_occ]. intros h. apply andb_prop in h as [_ h]. revert h.
  destruct (lookup_global Σ (inductive_mind ind)) as [[|cdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies cdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
  intros h.
  apply andb_prop in h as [h _]. apply andb_prop in h as [h h4]. apply andb_prop in h as [h h3].
  apply andb_prop in h as [_ h2].
  exists cdecl, idecl. split; [reflexivity|]. split; [exact hb|]. split; [|split; [|exact h4]].
  - revert h2. destruct (ind_indices idecl); [reflexivity|discriminate].
  - apply Nat.eqb_eq. exact h3.
Qed.

Lemma mvp_lam_inner_occ_inv Σ kn a : mvp_lam_inner_occ Σ kn a = true ->
  exists na sA sS A S t, a = tLambda na sA sS A S t /\ no_ind_occ kn A = true /\ closedn 0 A = true /\
    mvp_inner_occ Σ kn t = true.
Proof.
  destruct a; try discriminate. cbn. move=> /andP [/andP [h1 h2] h3]. by eexists _, _, _, _, _, _.
Qed.

Lemma mvp_lam_inner_occ_not Σ kn a : mvp_lam_inner_occ Σ kn a = true -> mvp_inner_occ Σ kn a = false.
Proof. destruct a; try discriminate. reflexivity. Qed.

Lemma mvp_inner_x_occ Σ kn a : mvp_inner_x Σ kn a = true -> no_ind_occ kn a = false.
Proof.
  rw /mvp_inner_x. destruct (mvp_inner_occ Σ kn a) eqn:e; [intros _; exact (mvp_inner_occ_occ _ _ _ e)|].
  cbn [orb]. intros h. destruct (mvp_lam_inner_occ_inv _ _ _ h) as (na & sA & sS & A & S & t & -> & _ & _ & ht).
  cbn. by rw (mvp_inner_occ_occ _ _ _ ht) !andb_false_r.
Qed.

Lemma mvp_inner_x_not_key Σ kn a : mvp_inner_x Σ kn a = true -> mvp_key_arg kn a = false.
Proof.
  rw /mvp_inner_x. destruct (mvp_inner_occ Σ kn a) eqn:e; [intros _; exact (mvp_inner_occ_not_key _ _ _ e)|].
  cbn [orb]. intros h. have ho := mvp_inner_x_occ Σ kn a. rw /mvp_inner_x e h in ho. specialize (ho eq_refl).
  destruct (mvp_lam_inner_occ_inv _ _ _ h) as (na & sA & sS & A & S & t & -> & _ & _ & ht).
  rw /mvp_key_arg /nested_arg ho /= !orb_false_r.
  move: ht. destruct t; try discriminate. cbn [mvp_inner_occ].
  destruct (inductive_mind ind == kn) eqn:ek; [discriminate|]. intros _. cbn.
  by rw ek /= andb_false_r.
Qed.

Lemma mvp_key_arg_x_of Σ kn a : mvp_key_arg kn a = true -> mvp_key_arg_x Σ kn a = true.
Proof. rw /mvp_key_arg_x. by move=> ->. Qed.

Lemma mvp_key_args_x_eq Σ kn l : (forall a, In a l -> mvp_inner_x Σ kn a = false /\ mvp_opq_arg kn a = false) ->
  forallb (mvp_key_arg_x Σ kn) l = forallb (mvp_key_arg kn) l.
Proof.
  induction l as [|a l IH]; cbn [forallb]; [reflexivity|]. intros h.
  rw IH; [intros b hb; exact (h b (or_intror hb))|].
  destruct (h a (or_introl eq_refl)) as [h1 h2].
  by rw /mvp_key_arg_x h1 h2 !orb_false_r.
Qed.

Lemma mvp_key_args_x_not Σ kn l : forallb (mvp_key_arg_x Σ kn) l = true -> forallb (mvp_key_arg kn) l = false ->
  forallb (no_ind_occ kn) l = false.
Proof.
  induction l as [|a l IH]; cbn [forallb]; [discriminate|]. move=> /andP [ha hl].
  destruct (mvp_key_arg kn a) eqn:e1; cbn [andb].
  - intros h. by rw (IH hl h) andb_false_r.
  - intros _. move: ha. rw /mvp_key_arg_x e1 /=. move=> /orP [h|h].
    + by rw (mvp_inner_x_occ _ _ _ h).
    + by rw (mvp_opq_arg_occ _ _ h).
Qed.

Lemma mvp_iocc_of_r9 Σ kn t : mvp_iocc_r9 Σ kn t = true -> mvp_iocc Σ kn t = true.
Proof.
  rw /mvp_iocc_r9 /mvp_iocc. destruct t; try discriminate.
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [-> hk] ->]. rw andb_true_r /=.
  apply mvp_key_args_ok_of.
  apply forallb_forall. intros a ha. exact (mvp_key_arg_x_of Σ kn a (proj1 (forallb_forall _ _) hk a ha)).
Qed.

Lemma mvp_iocc_eq_r9 Σ kn t : mvp_kx = false ->
  (forall ind u args a, t = tInd ind u args -> In a args -> mvp_inner_x Σ kn a = false /\ mvp_opq_arg kn a = false) ->
  mvp_iocc Σ kn t = mvp_iocc_r9 Σ kn t.
Proof.
  intros hx h. rw /mvp_iocc_r9 /mvp_iocc. destruct t; try reflexivity.
  destruct (negb _); [|reflexivity]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try reflexivity.
  destruct (nth_error _ _) as [idecl|]; try reflexivity.
  rw (mvp_key_args_ok_off _ _ _ hx) (mvp_key_args_x_eq Σ kn (firstn (ind_npars cdecl) args)); [|reflexivity].
  intros a ha. apply (h _ _ _ a eq_refl).
  rw -(firstn_skipn (ind_npars cdecl) args). apply in_or_app. now left.
Qed.

Lemma mvp_iocc_not_r9 Σ kn t : mvp_iocc Σ kn t = true -> mvp_iocc_r9 Σ kn t = false ->
  no_ind_occ kn t = false /\ exists ind u args, t = tInd ind u args /\ (ind.(inductive_mind) == kn) = false.
Proof.
  rw /mvp_iocc_r9 /mvp_iocc. destruct t; try discriminate.
  destruct (inductive_mind ind == kn) eqn:ek; [discriminate|]. cbn [negb andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [h12 hk] hidx] h1. rw h12 hidx andb_true_r /= in h1.
  split; [|by eexists _, _, _].
  move: hk. rw /mvp_key_args_ok.
  destruct (forallb (mvp_key_arg_x Σ kn) _ || _) eqn:hk; [intros _|destruct mvp_gsw; [move=> /andP [hno _]|discriminate]].
  1: move: hk => /orP [hk|/andP [_ /orP [/andP [hno _]|hu]]].
  3: move: hu; destruct mvp_ux; [|discriminate];
     destruct (mvp_keys_up Σ kn (firstn (ind_npars cdecl) args)) eqn:hup;
     [move=> _; move: hup => /andP [hno _]|destruct mvp_lx; [move=> /andP [hno _]|discriminate]].
  2-5: apply negbTE; apply/negP => /= /andP [_ h]; move/negP: hno; apply;
      move: h; rw -{1}(firstn_skipn (ind_npars cdecl) args) forallb_app; by move/andP=> [-> _].
  cbn. have h := mvp_key_args_x_not Σ kn _ hk h1.
  rw -(firstn_skipn (ind_npars cdecl) args) forallb_app h /=. by rw andb_false_r.
Qed.

(** The lemmas of the earlier recognisers, for the present one. *)
Lemma mvp_iocc_of1 Σ kn t : mvp_iocc1 Σ kn t = true -> mvp_iocc Σ kn t = true.
Proof. intros h. exact (mvp_iocc_of_r9 _ _ _ (mvp_iocc_r9_of1 _ _ _ h)). Qed.

Lemma mvp_iocc_not1 Σ kn t : mvp_iocc Σ kn t = true -> mvp_iocc1 Σ kn t = false ->
  no_ind_occ kn t = false /\ exists ind u args, t = tInd ind u args /\ (ind.(inductive_mind) == kn) = false.
Proof.
  intros h h1. destruct (mvp_iocc_r9 Σ kn t) eqn:e;
    [exact (mvp_iocc_r9_not1 _ _ _ e h1)|exact (mvp_iocc_not_r9 _ _ _ h e)].
Qed.

Lemma mvp_iocc_of_s2 Σ kn t : mvp_iocc_s2 Σ kn t = true -> mvp_iocc Σ kn t = true.
Proof. intros h. exact (mvp_iocc_of_r9 _ _ _ (mvp_iocc_r9_of_s2 _ _ _ h)). Qed.

Lemma mvp_iocc_not_s2 Σ kn t : mvp_iocc Σ kn t = true -> mvp_iocc_s2 Σ kn t = false ->
  no_ind_occ kn t = false /\ exists ind u args, t = tInd ind u args /\ (ind.(inductive_mind) == kn) = false.
Proof.
  intros h h1. destruct (mvp_iocc_r9 Σ kn t) eqn:e;
    [exact (mvp_iocc_r9_not_s2 _ _ _ e h1)|exact (mvp_iocc_not_r9 _ _ _ h e)].
Qed.

(** An inner occurrence is an occurrence (stage 4: through any depth). *)
Lemma mvp_inner_occ_iocc Σ kn a : mvp_inner_occ Σ kn a = true -> mvp_iocc Σ kn a = true.
Proof.
  destruct a; try discriminate. intros h.
  destruct (mvp_inner_occ_inv _ _ _ _ _ h) as (cdecl & idecl & hl & hb & hi & hn & ha).
  move: h. cbn [mvp_inner_occ]. rw hl hb.
  move=> /andP [hne /andP [/andP [/andP [/andP [hc _] _] _] _]].
  rw /mvp_iocc hne hl hb hc hi /= -hn Nat.add_0_r Nat.eqb_refl firstn_all skipn_all /= andb_true_r.
  apply mvp_key_args_ok_of.
  apply forallb_forall => x hx. rw /mvp_key_arg_x.
  destruct (orP (proj1 (forallb_forall _ _) ha x hx)) as [h1|h1]; rw h1; [reflexivity|by rw !orb_true_r].
Qed.

(** Stage 4: the stage 3 recogniser only narrows the present one. *)
Lemma mvp_inner_occ_of_s3 Σ kn a : mvp_inner_occ_s3 Σ kn a = true -> mvp_inner_occ Σ kn a = true.
Proof.
  destruct a; try discriminate. rw /mvp_inner_occ_s3. cbn [mvp_inner_occ].
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [h1 h2] h3]. rw h1 h3 andb_true_r /=.
  apply forallb_forall => x hx. by rw /mvp_key_arg (proj1 (forallb_forall _ _) h2 x hx).
Qed.

(** Run 11: the run 10 recogniser only narrows the present one, and they agree
    on terms none of whose nested inner-occurrence arguments is a [lam_occ_arg]
    or a [rel_occ_arg] outside [nested_arg]. *)
Lemma mvp_inner_occ_of_r10 Σ kn a : mvp_inner_occ_r10 Σ kn a = true -> mvp_inner_occ Σ kn a = true.
Proof.
  enough (H : forall a, (mvp_inner_occ_r10 Σ kn a = true -> mvp_inner_occ Σ kn a = true) /\
    forall na sA sS A B b, a = tLambda na sA sS A B b -> mvp_inner_occ_r10 Σ kn b = true -> mvp_inner_occ Σ kn b = true)
    by exact (proj1 (H a)).
  clear a. induction a using term_forall_list_ind.
  all: split; [|intros na0 sA0 sS0 A0 B0 b0 e; try discriminate].
  all: try (injection e; intros; subst; tauto).
  all: try discriminate.
  cbn [mvp_inner_occ_r10 mvp_inner_occ].
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [h1 h2] h3]. rw h1 h3 andb_true_r /=.
  apply forallb_forall => x hx. move: (proj1 (forallb_forall _ _) h2 x hx).
  have [IH1 IH2] : (mvp_inner_occ_r10 Σ kn x = true -> mvp_inner_occ Σ kn x = true) /\
    forall na sA sS A B b, x = tLambda na sA sS A B b -> mvp_inner_occ_r10 Σ kn b = true -> mvp_inner_occ Σ kn b = true.
  { clear -X hx. induction X; [destruct hx|destruct hx; [subst; assumption|auto]]. }
  move=> /orP [h|/orP [h|h]].
  - by rw /mvp_key_arg h.
  - by rw (IH1 h) orb_true_r.
  - destruct x; try discriminate. move: h => /andP [/andP [ha hc] ht].
    by rw ha hc (IH2 _ _ _ _ _ _ eq_refl ht) /= !orb_true_r.
Qed.

(** The condition under which the run 11 recogniser is the run 10 one: no
    argument of an inner occurrence (through arguments and bodies of lambda
    arguments) is a key argument outside [nested_arg]. *)
Fixpoint mvp_r10_args (kn : kername) (a : term) {struct a} : bool :=
  match a with
  | tInd _ _ args =>
    forallb (fun x => nested_arg kn x || (negb (mvp_key_arg kn x) && mvp_r10_args kn x &&
      match x with tLambda _ _ _ _ _ t => mvp_r10_args kn t | _ => true end)) args
  | _ => true
  end.

Lemma mvp_inner_occ_eq_r10 Σ kn a : mvp_r10_args kn a = true -> mvp_inner_occ Σ kn a = mvp_inner_occ_r10 Σ kn a.
Proof.
  enough (H : forall a, (mvp_r10_args kn a = true -> mvp_inner_occ Σ kn a = mvp_inner_occ_r10 Σ kn a) /\
    forall na sA sS A B b, a = tLambda na sA sS A B b -> mvp_r10_args kn b = true ->
      mvp_inner_occ Σ kn b = mvp_inner_occ_r10 Σ kn b)
    by exact (proj1 (H a)).
  clear a. induction a using term_forall_list_ind.
  all: split; [|intros na0 sA0 sS0 A0 B0 b0 e; try discriminate].
  all: try (injection e; intros; subst; tauto).
  all: try reflexivity.
  cbn [mvp_r10_args mvp_inner_occ_r10 mvp_inner_occ]. intros hr.
  destruct (negb _); [|reflexivity]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try reflexivity.
  destruct (nth_error _ _) as [idecl|]; try reflexivity.
  f_equal. f_equal.
  have fin : forall (l0 : list term) (p q : term -> bool), (forall x, In x l0 -> p x = q x) -> forallb p l0 = forallb q l0.
  { induction l0 as [|y l0 IHl]; [reflexivity|]. intros p q h. cbn.
    rw (h y (or_introl eq_refl)) (IHl p q (fun x hx => h x (or_intror hx))). reflexivity. }
  apply fin => x hx.
  have [IH1 IH2] : (mvp_r10_args kn x = true -> mvp_inner_occ Σ kn x = mvp_inner_occ_r10 Σ kn x) /\
    forall na sA sS A B b, x = tLambda na sA sS A B b -> mvp_r10_args kn b = true ->
      mvp_inner_occ Σ kn b = mvp_inner_occ_r10 Σ kn b.
  { clear -X hx. induction X; [destruct hx|destruct hx; [subst; assumption|auto]]. }
  move: (proj1 (forallb_forall _ _) hr x hx).
  destruct (nested_arg kn x) eqn:hn.
  - by rw /mvp_key_arg hn.
  - move=> /= /andP [/andP [/negbTE hk hx1] hx2]. rw hk (IH1 hx1) /=. f_equal.
    destruct x; try reflexivity. by rw (IH2 _ _ _ _ _ _ eq_refl hx2).
Qed.



Lemma mvp_lam_inner_occ_of_s3 Σ kn a : mvp_lam_inner_occ_s3 Σ kn a = true -> mvp_lam_inner_occ Σ kn a = true.
Proof.
  destruct a; try discriminate. cbn. move=> /andP [h1 h2]. by rw h1 (mvp_inner_occ_of_s3 _ _ _ h2).
Qed.

Lemma mvp_inner_x_of_s3 Σ kn a : mvp_inner_x_s3 Σ kn a = true -> mvp_inner_x Σ kn a = true.
Proof.
  rw /mvp_inner_x_s3 /mvp_inner_x. move=> /orP [h|h].
  - by rw (mvp_inner_occ_of_s3 _ _ _ h).
  - by rw (mvp_lam_inner_occ_of_s3 _ _ _ h) orb_true_r.
Qed.

Lemma mvp_key_arg_x_of_s3 Σ kn a : mvp_key_arg_x_s3 Σ kn a = true -> mvp_key_arg_x Σ kn a = true.
Proof.
  rw /mvp_key_arg_x_s3 /mvp_key_arg_x. move=> /orP [h|h]; [by rw h|].
  by rw (mvp_inner_x_of_s3 _ _ _ h) orb_true_r.
Qed.

Lemma mvp_iocc_of_s3 Σ kn t : mvp_iocc_s3 Σ kn t = true -> mvp_iocc Σ kn t = true.
Proof.
  rw /mvp_iocc_s3 /mvp_iocc. destruct t; try discriminate.
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [-> hk] ->]. rw andb_true_r /=.
  apply mvp_key_args_ok_of.
  apply forallb_forall. intros a ha. exact (mvp_key_arg_x_of_s3 Σ kn a (proj1 (forallb_forall _ _) hk a ha)).
Qed.

Lemma mvp_iocc_spec Σ kn t :
  mvp_iocc Σ kn t <->
  exists ind u args cdecl idecl,
    t = tInd ind u args /\ inductive_mind ind <> kn /\
    lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\
    icontainer_spec cdecl /\ #|args| = cdecl.(ind_npars) + #|idecl.(ind_indices)| /\
    mvp_key_args_ok Σ kn (firstn cdecl.(ind_npars) args) /\
    forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args).
Proof.
  split.
  - destruct t; cbn; try discriminate. move/andP => [hk h].
    destruct lookup_global as [[|cdecl]|] eqn:hl; try discriminate.
    destruct nth_error as [idecl|] eqn:hb; [|discriminate].
    move/andP: h => [/andP [/andP [hc /Nat.eqb_spec hn] ha] hi].
    lazymatch goal with |- exists _ _ _ _ _, tInd ?i ?v ?l = _ /\ _ => exists i, v, l, cdecl, idecl end.
    refine (conj eq_refl (conj _ (conj hl (conj hb (conj (proj1 (mvp_icontainer_spec _) hc) (conj hn (conj ha hi))))))).
    move=> e. move: hk. rw e eqb_refl. discriminate.
  - move=> [ind [u [args [cdecl [idecl [-> [hk [hl [hb [hc [hn [ha hi]]]]]]]]]]]]. cbn.
    rw hl hb hn Nat.eqb_refl ha hi (proj2 (mvp_icontainer_spec _) hc).
    destruct (eqb_spec (inductive_mind ind) kn); [contradiction|reflexivity].
Qed.

Lemma nested_occ_iocc Σ kn t : nested_occ Σ kn t -> mvp_iocc Σ kn t.
Proof. intros h. exact (mvp_iocc_of_r9 _ _ _ (nested_occ_iocc_r9 _ _ _ h)). Qed.

(** Run 29 (S2/S3, coordinator decision (b)): the dispatchers read by the
    compiler in place of [mvp_inner_occ] / [mvp_lam_inner_occ].  With
    [mvp_kx && mvp_ux = false] (every instance but [mvp_hkcux_on]) they
    reduce to the old recognisers by evaluating the switch only, so texts
    at two such flag records compare without unfolding a recogniser. *)
End KX.

Definition mvp_inner_occ_b (b : bool) (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  if b then mvp_inner_occ_u Σ kn a else mvp_inner_occ Σ kn a.
Definition mvp_lam_inner_occ_b (b : bool) (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  if b then mvp_lam_inner_occ_u Σ kn a else mvp_lam_inner_occ Σ kn a.
Definition mvp_inner_x_b (b : bool) (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  mvp_inner_occ_b b Σ kn a || mvp_lam_inner_occ_b b Σ kn a.

(** The switch is an explicit boolean argument [mvp_kx && mvp_ux] at every
    use (abbreviations below, through the small constant [mvp_sw]), never a flag record: two texts at flag records
    with the switch off compare by evaluating that boolean only (run 29
    diagnosis: a recogniser constant taking the record forced the unifier to
    unfold it at every occurrence when comparing texts at two records). *)
(** Run 49 (route G): the dispatcher with the second explicit switch
    [mvp_gsw]: at [mvp_gsw] an inner occurrence is an [mvp_inner_occ_u] or
    an [mvp_inner_occ_g]; with [mvp_gsw] off it is the run 29 dispatcher
    [mvp_inner_occ_b] (by evaluating the boolean only). *)
Definition mvp_inner_occ_c (b g : bool) (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  if g then (if mvp_inner_occ_u Σ kn a then true else mvp_inner_occ_g Σ kn a) else mvp_inner_occ_b b Σ kn a.
Definition mvp_inner_x_c (b g : bool) (Σ : global_declarations) (kn : kername) (a : term) : bool :=
  mvp_inner_occ_c b g Σ kn a || mvp_lam_inner_occ_b b Σ kn a.
Abbreviation mvp_inner_occ_h := (mvp_inner_occ_c mvp_sw mvp_gsw).
Abbreviation mvp_lam_inner_occ_h := (mvp_lam_inner_occ_b mvp_sw).
Abbreviation mvp_inner_x_h := (mvp_inner_x_c mvp_sw mvp_gsw).

(* ---- run 212: merged from NestedMvpIContainerNpr.v ---- *)
Module NestedMvpIContainerNpr.
(** * Run 159 (C1): containers with non-uniform data parameters

    [mvp_npr_full cmd] is [cmd] with every parameter declared recursively
    uniform ([ind_npars_rec := ind_npars]), so
    [mvp_icontainer (mvp_npr_full cmd)] is [mvp_icontainer cmd] without its
    uniformity conjunct.  No proof reads that conjunct: a non-uniform
    argument of a key is a capture of its born copies (run 92,
    [NestedMvpBornNu]), and a recursive occurrence of the container at
    another non-uniform argument is the same key at another capture.  The
    old fact is the special case [mvp_icontainer_npr_full]. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

Import PCUICEnvironment.

Definition mvp_npr_full (cmd : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := cmd.(ind_finite); ind_npars := cmd.(ind_npars); ind_npars_rec := cmd.(ind_npars);
     ind_params := cmd.(ind_params); ind_bodies := cmd.(ind_bodies);
     ind_universes := cmd.(ind_universes); ind_variance := cmd.(ind_variance) |}.

Lemma mvp_icontainer_npr_full cmd : mvp_icontainer cmd -> mvp_icontainer (mvp_npr_full cmd).
Proof. rw /mvp_icontainer /= => /andP [/andP [/andP [_ ->] ->] ->]. by rw Nat.eqb_refl. Qed.

End NestedMvpIContainerNpr.
