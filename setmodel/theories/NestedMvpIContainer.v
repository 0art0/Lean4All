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
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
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
  - by rewrite (mvp_strip_up_noup _ (direct_occ_noup _ _ hd)) hd.
  - match goal with IH : is_true (lam_occ_arg_s2 kn ?b) -> _ |- _ => rewrite (IH hl) end. by rewrite orb_true_r.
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
  move=> /andP [hn hl]. rewrite (mvp_strip_up_noup _ hn).
  match goal with IH : is_true (mvp_lam_noup ?b) -> _ |- _ => rewrite (IH hl) end. reflexivity.
Qed.

Lemma lam_occ_arg_of1 kn a : lam_occ_arg1 kn a -> lam_occ_arg kn a.
Proof.
  destruct a; try discriminate. cbn. move=> /andP [-> hd].
  by rewrite (mvp_strip_up_noup _ (direct_occ_noup _ _ hd)) hd.
Qed.

Lemma lam_occ_arg_s2_of1 kn a : lam_occ_arg1 kn a -> lam_occ_arg_s2 kn a.
Proof. destruct a; try discriminate. cbn. move=> /andP [-> ->]. reflexivity. Qed.

(** A lambda whose body is neither a lambda nor a lift is a telescope key
    argument iff it is a single-binder one. *)
Lemma lam_occ_arg_single kn na sA sS A B t :
  match t with tLambda _ _ _ _ _ _ => false | tUp _ _ _ => false | _ => true end ->
  lam_occ_arg kn (tLambda na sA sS A B t) = lam_occ_arg1 kn (tLambda na sA sS A B t).
Proof. destruct t; try discriminate; intros _; cbn; rewrite ?orb_false_r; reflexivity. Qed.

(** G6b: an open key argument: a bare variable, i.e. an earlier field of the
    constructor, captured by the copy (which field, and whether it is a fixed
    field, is checked by [mvp_occ_depsb]; [mvp_iocc] is a shape check). *)
Definition rel_occ_arg (a : term) : bool := match a with tRel _ => true | _ => false end.

Definition mvp_key_arg (kn : kername) (a : term) : bool := nested_arg kn a || lam_occ_arg kn a || rel_occ_arg a.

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
    [mvp_iocc] only widens it ([mvp_iocc_of1]), and a type recognised by
    [mvp_iocc] alone mentions the block ([mvp_iocc_not1]): its head is another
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
  rewrite /mvp_key_arg1 /mvp_key_arg. destruct (nested_arg kn a); [reflexivity|]. cbn [orb].
  destruct (lam_occ_arg1 kn a) eqn:e; [by rewrite (lam_occ_arg_of1 kn a e)|]. cbn [orb].
  move=> ->. by rewrite orb_true_r.
Qed.

Lemma lam_occ_arg_occ kn a : lam_occ_arg kn a = true -> no_ind_occ kn a = false.
Proof.
  induction a; try discriminate. cbn [lam_occ_arg].
  match goal with |- context [lam_occ_arg kn ?b] => set (body := b) in * end.
  move=> /andP [_ /orP [hd|hl]]; cbn; fold body.
  - have -> : no_ind_occ kn body = false; [|by rewrite andb_false_r].
    rewrite -mvp_strip_up_occ.
    clear -hd. destruct (mvp_strip_up body); try discriminate. cbn in hd. move/andP: hd => [e _]. apply eqb_eq in e. cbn.
    by rewrite e eqb_refl.
  - match goal with IH : lam_occ_arg kn body = true -> _ |- _ => rewrite (IH hl) end. by rewrite andb_false_r.
Qed.

Lemma mvp_key_args_not1 kn l : forallb (mvp_key_arg kn) l = true -> forallb (mvp_key_arg1 kn) l = false ->
  forallb (no_ind_occ kn) l = false.
Proof.
  induction l as [|a l IH]; cbn; [discriminate|]. move=> /andP [ha hl].
  destruct (mvp_key_arg1 kn a) eqn:e1; cbn.
  - intros h. by rewrite (IH hl h) andb_false_r.
  - intros _. move: ha e1. rewrite /mvp_key_arg /mvp_key_arg1.
    destruct (nested_arg kn a); [cbn; intros _ h; discriminate h|]. cbn [orb].
    destruct (rel_occ_arg a); [rewrite !orb_true_r; intros _ h; discriminate h|].
    rewrite !orb_false_r. intros h _. by rewrite (lam_occ_arg_occ kn a h).
Qed.

(** The two recognisers agree on a type none of whose arguments is a lambda
    telescope of two binders or more over the block. *)
Lemma mvp_key_arg_eq1 kn a : (lam_occ_arg kn a = true -> lam_occ_arg1 kn a = true) ->
  mvp_key_arg kn a = mvp_key_arg1 kn a.
Proof.
  intros h. rewrite /mvp_key_arg /mvp_key_arg1. destruct (lam_occ_arg kn a) eqn:e.
  - by rewrite (h eq_refl).
  - destruct (lam_occ_arg1 kn a) eqn:e1; [|reflexivity]. rewrite (lam_occ_arg_of1 kn a e1) in e. discriminate.
Qed.

Lemma mvp_key_args_eq1 kn l : (forall a, In a l -> lam_occ_arg kn a = true -> lam_occ_arg1 kn a = true) ->
  forallb (mvp_key_arg kn) l = forallb (mvp_key_arg1 kn) l.
Proof.
  induction l as [|a l IH]; cbn [forallb]; [reflexivity|]. intros h.
  rewrite (mvp_key_arg_eq1 kn a (h a (or_introl eq_refl))) IH; [|reflexivity].
  intros b hb. exact (h b (or_intror hb)).
Qed.

Lemma mvp_iocc_eq1 Σ kn t :
  (forall ind u args a, t = tInd ind u args -> In a args -> lam_occ_arg kn a = true -> lam_occ_arg1 kn a = true) ->
  mvp_iocc Σ kn t = mvp_iocc1 Σ kn t.
Proof.
  intros h. rewrite /mvp_iocc1 /mvp_iocc. destruct t; try reflexivity.
  destruct (negb _); [|reflexivity]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try reflexivity.
  destruct (nth_error _ _) as [idecl|]; try reflexivity.
  rewrite (mvp_key_args_eq1 kn (firstn (ind_npars cdecl) args)); [|reflexivity].
  intros a ha. apply (h ind ui args a eq_refl).
  rewrite -(firstn_skipn (ind_npars cdecl) args). apply in_or_app. by left.
Qed.

Lemma mvp_iocc_of1 Σ kn t : mvp_iocc1 Σ kn t = true -> mvp_iocc Σ kn t = true.
Proof.
  rewrite /mvp_iocc1 /mvp_iocc. destruct t; try discriminate.
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [-> hk] ->]. rewrite andb_true_r /=.
  apply forallb_forall. intros a ha. exact (mvp_key_arg_of1 kn a (proj1 (forallb_forall _ _) hk a ha)).
Qed.

Lemma mvp_iocc_not1 Σ kn t : mvp_iocc Σ kn t = true -> mvp_iocc1 Σ kn t = false ->
  no_ind_occ kn t = false /\ exists ind u args, t = tInd ind u args /\ (ind.(inductive_mind) == kn) = false.
Proof.
  rewrite /mvp_iocc1 /mvp_iocc. destruct t; try discriminate.
  destruct (inductive_mind ind == kn) eqn:ek; [discriminate|]. cbn [negb andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [h12 hk] hidx] h1. rewrite h12 hidx andb_true_r /= in h1.
  split; [|by eexists _, _, _].
  cbn. have h := mvp_key_args_not1 kn _ hk h1.
  rewrite -(firstn_skipn (ind_npars cdecl) args) forallb_app h /=. by rewrite andb_false_r.
Qed.

(** ** E2 stage 3 (K1) invariance of the recogniser

    [mvp_iocc_s2] is the recogniser before stage 3 (the body of a lambda
    key is the block itself).  [mvp_iocc] only widens it ([mvp_iocc_of_s2]),
    the two are equal on a type none of whose arguments has a lifted
    telescope body ([mvp_iocc_eq_s2]), and a type recognised by [mvp_iocc]
    alone mentions the block ([mvp_iocc_not_s2]): it failed the previous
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
  rewrite /mvp_key_arg_s2 /mvp_key_arg. destruct (nested_arg kn a); [reflexivity|]. cbn [orb].
  destruct (lam_occ_arg_s2 kn a) eqn:e; [by rewrite (lam_occ_arg_of_s2 kn a e)|]. cbn [orb].
  move=> ->. by rewrite orb_true_r.
Qed.

Lemma mvp_key_arg_s2_of1 kn a : mvp_key_arg1 kn a -> mvp_key_arg_s2 kn a.
Proof.
  rewrite /mvp_key_arg_s2 /mvp_key_arg1. destruct (nested_arg kn a); [reflexivity|]. cbn [orb].
  destruct (lam_occ_arg1 kn a) eqn:e; [by rewrite (lam_occ_arg_s2_of1 kn a e)|]. cbn [orb].
  move=> ->. by rewrite orb_true_r.
Qed.

Lemma mvp_key_args_not_s2 kn l : forallb (mvp_key_arg kn) l = true -> forallb (mvp_key_arg_s2 kn) l = false ->
  forallb (no_ind_occ kn) l = false.
Proof.
  induction l as [|a l IH]; cbn; [discriminate|]. move=> /andP [ha hl].
  destruct (mvp_key_arg_s2 kn a) eqn:e1; cbn.
  - intros h. by rewrite (IH hl h) andb_false_r.
  - intros _. move: ha e1. rewrite /mvp_key_arg /mvp_key_arg_s2.
    destruct (nested_arg kn a); [cbn; intros _ h; discriminate h|]. cbn [orb].
    destruct (rel_occ_arg a); [rewrite !orb_true_r; intros _ h; discriminate h|].
    rewrite !orb_false_r. intros h _. by rewrite (lam_occ_arg_occ kn a h).
Qed.

Lemma mvp_key_arg_eq_s2 kn a : mvp_lam_noup a -> mvp_key_arg kn a = mvp_key_arg_s2 kn a.
Proof. intros h. by rewrite /mvp_key_arg /mvp_key_arg_s2 (lam_occ_arg_eq_s2 kn a h). Qed.

Lemma mvp_key_args_eq_s2 kn l : forallb mvp_lam_noup l ->
  forallb (mvp_key_arg kn) l = forallb (mvp_key_arg_s2 kn) l.
Proof.
  induction l as [|a l IH]; cbn [forallb]; [reflexivity|]. move=> /andP [ha hl].
  by rewrite (mvp_key_arg_eq_s2 kn a ha) (IH hl).
Qed.

(** The two recognisers agree on a type none of whose arguments is a lambda
    telescope with a lifted body. *)
Lemma mvp_iocc_eq_s2 Σ kn t :
  match t with tInd _ _ args => forallb mvp_lam_noup args | _ => true end ->
  mvp_iocc Σ kn t = mvp_iocc_s2 Σ kn t.
Proof.
  intros h. rewrite /mvp_iocc_s2 /mvp_iocc. destruct t; try reflexivity.
  destruct (negb _); [|reflexivity]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try reflexivity.
  destruct (nth_error _ _) as [idecl|]; try reflexivity.
  rewrite (mvp_key_args_eq_s2 kn (firstn (ind_npars cdecl) args)); [|reflexivity].
  move: h. rewrite -{1}(firstn_skipn (ind_npars cdecl) args) forallb_app. by move=> /andP [-> _].
Qed.

Lemma mvp_iocc_of_s2 Σ kn t : mvp_iocc_s2 Σ kn t = true -> mvp_iocc Σ kn t = true.
Proof.
  rewrite /mvp_iocc_s2 /mvp_iocc. destruct t; try discriminate.
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [-> hk] ->]. rewrite andb_true_r /=.
  apply forallb_forall. intros a ha. exact (mvp_key_arg_of_s2 kn a (proj1 (forallb_forall _ _) hk a ha)).
Qed.

Lemma mvp_iocc_s2_of1 Σ kn t : mvp_iocc1 Σ kn t = true -> mvp_iocc_s2 Σ kn t = true.
Proof.
  rewrite /mvp_iocc_s2 /mvp_iocc1. destruct t; try discriminate.
  destruct (negb _); [|discriminate]. cbn [andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [-> hk] ->]. rewrite andb_true_r /=.
  apply forallb_forall. intros a ha. exact (mvp_key_arg_s2_of1 kn a (proj1 (forallb_forall _ _) hk a ha)).
Qed.

Lemma mvp_iocc_not_s2 Σ kn t : mvp_iocc Σ kn t = true -> mvp_iocc_s2 Σ kn t = false ->
  no_ind_occ kn t = false /\ exists ind u args, t = tInd ind u args /\ (ind.(inductive_mind) == kn) = false.
Proof.
  rewrite /mvp_iocc_s2 /mvp_iocc. destruct t; try discriminate.
  destruct (inductive_mind ind == kn) eqn:ek; [discriminate|]. cbn [negb andb].
  destruct (lookup_global _ _) as [[|cdecl]|]; try discriminate.
  destruct (nth_error _ _) as [idecl|]; try discriminate.
  move=> /andP [/andP [h12 hk] hidx] h1. rewrite h12 hidx andb_true_r /= in h1.
  split; [|by eexists _, _, _].
  cbn. have h := mvp_key_args_not_s2 kn _ hk h1.
  rewrite -(firstn_skipn (ind_npars cdecl) args) forallb_app h /=. by rewrite andb_false_r.
Qed.

Lemma mvp_iocc_spec Σ kn t :
  mvp_iocc Σ kn t <->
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
Lemma nested_occ_iocc Σ kn t : nested_occ Σ kn t -> mvp_iocc Σ kn t.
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
