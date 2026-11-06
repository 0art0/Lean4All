(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality PCUICSigmaCalculus PCUICGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICGuardCorrectProofs
     PCUICFixShapeAlpha PCUICFixShapeInst PCUICFixShapeUnivSubst.
Import FixShape.

(** * The structural guard satisfies the laws

    [structural_guard_checker] ([PCUICStructuralGuard.v]) satisfies
    [GuardCheckerCorrect] for every [checker_flags]; its obligations satisfy
    [GuardObligationsCorrect].  The laws are proved in
    [PCUICGuardCorrectProofs.v], [PCUICFixShapeAlpha.v], [PCUICFixShapeInst.v]
    and [PCUICFixShapeUnivSubst.v]. *)

#[local] Existing Instance structural_guard_checker.

Section Obligations.
Context {cf : checker_flags}.

(** Typed obligations are those of a block whose annotations pass the
    check, whose obligations commute with the operations. *)
Lemma structural_obligations_eq (Σ Σ' : global_env_ext) Γ mfix mfix' (f : fix_obligation -> fix_obligation) :
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
  (forall obs, fix_obligations Σ.1 mfix = Some obs -> fix_obligations Σ'.1 mfix' = Some (map f obs)) ->
  guard_obligations Σ' mfix' = map f (guard_obligations Σ mfix).
Proof.
  intros hty h. destruct (typed_obligations_real Σ Γ mfix (fun ob h => fst h) hty) as [obs e].
  rw !structural_obligations_spec /fix_obligation_list (h _ e) e //.
Qed.

(** Raising a definition ([raise_def]) lifts the domain of its recursive
    argument, which the shape reads through [strip_up_s], and changes the
    codomain sorts around it, keeping their relevance, which is all
    [sorted_prods] reads: the shape, hence the obligations, do not change.
    A let-in the raise crosses is kept, and the shape stops at it on both
    sides. *)
Lemma strip_prods_raise n s t t' :
  raise_rarg n s t = Some t' ->
  (exists Δ na sA sB A B,
    strip_prods n t = Some (Δ, tProd na sA sB A B) /\
    strip_prods n t' = Some (Δ, tProd na s sB (tUp sA s A) B)) \/
  (exists Δ na sb b B u T u',
    strip_prods n t = Some (Δ, tLetIn na sb b B u T) /\
    strip_prods n t' = Some (Δ, tLetIn na sb b B u' (tSort s))) \/
  (strip_prods n t = None /\ strip_prods n t' = None).
Proof.
  induction t in n, t' |- *; intros h; cbn in h; try discriminate h.
  - destruct n as [|n].
    + injection h as <-. left. do 6 eexists. split; reflexivity.
    + destruct Bool.eqb; [|discriminate h].
      destruct (raise_rarg n s t2) eqn:e; cbn in h; [|discriminate h].
      injection h as <-.
      destruct (IHt2 _ _ e) as [(Δ & na' & sA' & sB' & A' & B' & e1 & e2)
        | [(Δ & na' & sb' & b' & B' & u & T & u' & e1 & e2) | [e1 e2]]].
      * left. eexists _, na', sA', sB', A', B'. cbn. rewrite e1 e2. split; reflexivity.
      * right; left. eexists _, na', sb', b', B', u, T, u'. cbn. rewrite e1 e2.
        split; reflexivity.
      * right; right. cbn. rewrite e1 e2. split; reflexivity.
  - destruct (raise_rarg n s t3) eqn:e; cbn in h; [|discriminate h].
    injection h as <-. destruct n as [|n].
    + right; left. do 8 eexists. split; reflexivity.
    + right; right. split; reflexivity.
Qed.

Lemma proprods_raise n s t t' m :
  raise_rarg n s t = Some t' -> proprods m t' = proprods m t /\ relprods m t' = relprods m t.
Proof.
  revert n t t'. induction m as [|m IH]; intros n t t' h; [split; reflexivity|].
  destruct t; cbn in h; try discriminate h.
  - destruct n as [|n].
    + injection h as <-. split; reflexivity.
    + destruct (Bool.eqb _ _) eqn:eb; [|discriminate h].
      destruct (raise_rarg n s t2) eqn:e; cbn in h; [|discriminate h].
      injection h as <-. apply Bool.eqb_prop in eb.
      destruct (IH _ _ _ e) as [h1 h2]. cbn. rewrite h1 h2 eb. split; reflexivity.
  - destruct (raise_rarg n s t3); cbn in h; [|discriminate h].
    injection h as <-. split; reflexivity.
Qed.

Lemma def_shape_raise lk s d d' :
  raise_def s d = Some d' -> def_shape_lk lk d' = def_shape_lk lk d.
Proof.
  unfold raise_def. destruct (raise_rarg _ _ _) eqn:e; cbn; [|discriminate].
  intros [= <-].
  destruct (strip_prods_raise _ _ _ _ e) as [(Δ & na & sA & sB & A & B & e1 & e2)
    | [(Δ & na & sb & b & B & u & T & u' & e1 & e2) | [e1 e2]]].
  2,3: unfold def_shape_lk; cbn -[sorted_prods]; rewrite e1 e2; reflexivity.
  assert (hs : forall b m, sorted_prods b m t = sorted_prods b m d.(dtype)).
  { intros [] m; unfold sorted_prods; apply (proprods_raise _ _ _ _ m e). }
  unfold def_shape_lk; cbn -[sorted_prods]. rewrite e1 e2. cbn -[sorted_prods].
  do 12 (try rewrite hs; try reflexivity; cbn -[sorted_prods];
    first [ match goal with |- context [obind ?o _] => is_var o || destruct o end
          | match goal with |- context [match ?x with _ => _ end] => is_var x || destruct x end ];
    cbn -[sorted_prods]; try reflexivity).
  all: rewrite hs; reflexivity.
Qed.

Lemma fix_obligation_list_raise (Σ : global_env) mfix mfix' :
  raised_mfix mfix mfix' -> fix_obligation_list Σ mfix' = fix_obligation_list Σ mfix.
Proof.
  intros h.
  assert (hs : map (def_shape Σ) mfix' = map (def_shape Σ) mfix).
  { induction h as [|d d' l l' hd _ IH]; cbn; [reflexivity|]. f_equal; [|exact IH].
    destruct hd as [-> | [s' hd]]; [reflexivity|]. exact (def_shape_raise _ _ _ _ hd). }
  assert (hl : #|mfix'| = #|mfix|) by (symmetry; exact (Forall2_length h)).
  unfold fix_obligation_list, fix_obligations, fix_obligations_lk.
  unfold def_shape in hs. rewrite hs hl. reflexivity.
Qed.

Lemma structural_guard_obligations_correct : GuardObligationsCorrect.
Proof.
  constructor.
  - intros Σ Σ' Γ mfix hag h. apply (structural_obligations_lookups Σ Σ' Γ mfix); [|exact h].
    intros kn m hl _. rw /lookup_ind hl (hag _ _ hl) //.
  - intros Σ kn md Γ mfix _ h.
    exact (structural_obligations_lookups (arities_env Σ kn md) Σ Γ mfix (answers_alike_arities Σ kn md) h).
  - intros Σ kn md md' Γ mfix h.
    exact (structural_obligations_lookups (arities_env Σ kn md) (arities_env Σ kn md') Γ mfix
             (answers_alike_arities_swap Σ kn md md') h).
  - intros Σ Γ mfix u univs _ hty. apply (structural_obligations_eq Σ (Σ.1, univs) Γ mfix); [exact hty|].
    intros obs e. exact (fix_obligations_lk_si _ mfix u obs e).
  - intros pc Σ wfΣ Γ mfix σ _ hty. apply (structural_obligations_eq Σ Σ Γ mfix); [exact hty|].
    intros obs e. exact (fix_obligations_inst (wfΣ := wfΣ) mfix σ obs e).
  - intros pc Σ wfΣ Γ mfix f _ hty. rw rename_mfix_inst.
    apply (structural_obligations_eq Σ Σ Γ mfix); [exact hty|].
    intros obs e. exact (fix_obligations_inst (wfΣ := wfΣ) mfix (ren f) obs e).
  - intros Σ Γ mfix mfix' _ h. rw !structural_obligations_spec.
    exact (fix_obligation_list_raise Σ mfix mfix' h).
Qed.

End Obligations.

Lemma structural_guard_checker_correct {cf : checker_flags} : GuardCheckerCorrect.
Proof.
  constructor.
  - constructor.
    + exact (structural_term_reannotation Fix).
    + exact (structural_environment_reannotation Fix).
    + intros Σ Γ mfix mfix' idx he h.
      apply structural_guard_spec in h. apply structural_guard_spec. cbn in *.
      rw -(skeleton_accepted_upto_names Σ.1 mfix mfix' idx he) //.
    + exact (structural_guard_extends Fix).
    + exact (structural_guard_complete Fix).
    + intros cf' Σ Γ Γ' mfix _. exact (guard_local_context Fix Σ Γ Γ' mfix).
    + intros cf' Σ Γ mfix u univs _ h.
      exact (structural_fix_guard_subst_instance Σ Γ mfix u univs h).
    + intros cf' pc Σ wfΣ Γ Δ mfix σ _ h. exact (structural_fix_guard_inst Σ Γ Δ mfix σ h).
    + intros cf' pc P Σ wfΣ Γ Δ mfix f _ h; rw rename_mfix_inst.
      exact (structural_fix_guard_inst Σ Δ Γ mfix (ren f) h).
  - (* No block of cofixpoints is guarded. *)
    constructor; intros;
      match goal with h : guard CoFix _ _ _ |- _ => destruct (structural_cofix_guard_false _ _ _ h) end.
  - exact structural_guard_obligations_correct.
Qed.

(** The guard and its laws as instances, for the files about this guard (the
    set model, examples, extraction).  Neither is global: the code generic in
    the guard must not resolve an open guard to this one. *)
Module StructuralGuardInstances.
  #[export] Existing Instances structural_guard_checker structural_guard_checker_correct.
End StructuralGuardInstances.
