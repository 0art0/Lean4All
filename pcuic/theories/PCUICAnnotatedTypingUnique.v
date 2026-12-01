(* Distributed under the terms of the MIT license. *)
(** Uniqueness of typing for the fully annotated syntax. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICUnivSubst
  PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICConversionChain PCUICAnnotatedCumulTyping.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Set Default Goal Selector "!".
Local Open Scope type_scope.

(** A head type is the result fixed by the last rule before any trailing
    [type_Conv].  Only declaration lookup and the two list lookups remain as
    evidence; every other component is stored on the subject term. *)
Inductive head_type {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
    term -> term -> Type :=
| head_Rel n decl :
    nth_error Γ n = Some decl ->
    head_type Σ Γ (tRel n) (lift0 (S n) decl.(decl_type))
| head_Sort s :
    head_type Σ Γ (tSort s) (tSort (Sort.super s))
| head_Prod na sA sB A B :
    head_type Σ Γ (tProd na sA sB A B)
      (tSort (Sort.sort_of_product sA sB))
| head_Lambda na sA sB A B t :
    head_type Σ Γ (tLambda na sA sB A B t) (tProd na sA sB A B)
| head_LetIn na sB b B t T :
    head_type Σ Γ (tLetIn na sB b B t T) (T{0 := b})
| head_App na sA sB A B f a :
    head_type Σ Γ (tApp na sA sB A B f a) (B{0 := a})
| head_Const c u decl :
    declared_constant Σ c decl ->
    head_type Σ Γ (tConst c u) decl.(cst_type)@[u]
| head_Ind ind u args mdecl idecl :
    declared_inductive Σ ind mdecl idecl ->
    head_type Σ Γ (tInd ind u args) (tSort idecl.(ind_sort)@[u])
| head_Construct ind i u args mdecl idecl cdecl :
    declared_constructor Σ (ind, i) mdecl idecl cdecl ->
    head_type Σ Γ (tConstruct ind i u args)
      (cstr_node_type ind mdecl cdecl u args)
| head_Case ci p c brs indices mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    p.(pindices) = indices ->
    head_type Σ Γ (tCase ci p c brs)
      (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p)
        p indices c)
| head_Proj p u args s c mdecl idecl cdecl pdecl :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    head_type Σ Γ (tProj p u args s c)
      (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
| head_Fix mfix n decl :
    nth_error mfix n = Some decl ->
    head_type Σ Γ (tFix mfix n) decl.(dtype)
| head_CoFix mfix n decl :
    nth_error mfix n = Some decl ->
    head_type Σ Γ (tCoFix mfix n) decl.(dtype)
| head_Prim p prim_ty :
    primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
    head_type Σ Γ (tPrim p) (prim_type p prim_ty)
| head_Up s s' A :
    head_type Σ Γ (tUp s s' A) (tSort s')
| head_UpA T s' f :
    head_type Σ Γ (tUpA T s' f) (arity_up T s')
| head_Nat ind value :
    head_type Σ Γ (tNat ind value) (tInd ind [] [])
| head_Str n p e :
    head_type Σ Γ (tStr n p e) (PCUICEraseAnnotations.string_type n).

Derive Signature for head_type.

(** A head type is unique because lookups are functional. *)
Lemma head_type_unique {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ t A B} : head_type Σ Γ t A -> head_type Σ Γ t B -> A = B.
Proof.
  intros hA. depind hA; intro hB; depelim hB; try reflexivity.
  - congruence.
  - assert (decl = decl0).
    { unshelve eapply declared_constant_to_gen in d; tea.
      unshelve eapply declared_constant_to_gen in d0; tea.
      eapply declared_constant_inj; eassumption. }
    now subst decl0.
  - unshelve eapply declared_inductive_to_gen in d; tea.
    unshelve eapply declared_inductive_to_gen in d0; tea.
    destruct (declared_inductive_inj d d0) as [-> ->]. reflexivity.
  - unshelve eapply declared_constructor_to_gen in d; tea.
    unshelve eapply declared_constructor_to_gen in d0; tea.
    destruct (declared_constructor_inj d d0) as [-> [-> ->]]. reflexivity.
  - unshelve eapply declared_inductive_to_gen in d; tea.
    unshelve eapply declared_inductive_to_gen in d0; tea.
    destruct (declared_inductive_inj d d0) as [-> ->].
    congruence.
  - unshelve eapply declared_projection_to_gen in d; tea.
    unshelve eapply declared_projection_to_gen in d0; tea.
    destruct (declared_projection_inj d d0) as [-> [-> [-> ->]]].
    reflexivity.
  - congruence.
  - congruence.
  - congruence.
Qed.

(** Removing trailing [type_Conv], [type_Raise] and [type_Lower] rules
    yields a head type and records the type changes in [Chain]. *)
Lemma typing_head_chain {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ t T} :
  Σ ⨾ Γ ⊢ t : T ->
  ∑ A, head_type Σ Γ t A * Chain Σ Γ A T.
Proof.
  intro h. induction h.
  all: try solve [eexists; split; [econstructor; try eassumption|constructor]].
  - destruct c0.
    eexists. split; [econstructor; eassumption|constructor].
  - destruct IHh1 as [A0 [hhead ch]].
    exists A0. split; [exact hhead|].
    eapply chain_snoc; [exact ch|]. eexists. eassumption.
  - destruct IHh1 as [A0 [hhead ch]].
    exists A0. split; [exact hhead|].
    eapply chain_trans; [exact ch|].
    eapply chain_raise; [eassumption|eassumption|eassumption|apply chain_nil].
  - destruct IHh1 as [A0 [hhead ch]].
    exists A0. split; [exact hhead|].
    eapply chain_trans; [exact ch|].
    eapply chain_lower; [eassumption|eassumption|eassumption|apply chain_nil].
Qed.

(** Any two types assigned to the same annotated term are connected by
    [Chain], allowing typed conversion and explicit lift coherence at
    different sorts. *)
Theorem typing_unique {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ) :
  forall Γ t A B, Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ t : B -> Chain Σ Γ A B.
Proof.
  intros Γ t A B hA hB.
  destruct (typing_head_chain hA) as (A0 & hA0 & chA).
  destruct (typing_head_chain hB) as (B0 & hB0 & chB).
  pose proof (head_type_unique wfΣ hA0 hB0) as ->.
  exact (chain_trans (chain_sym chA) chB).
Qed.

(** The conversion boundary decorates every edge of the uniqueness chain with the
    target sorting needed to retype along it. *)
Lemma chain_target_sortings_of {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ A B} (ch : Chain Σ Γ A B) :
  chain_target_sortings ch.
Proof.
  induction ch as [A|A B C [s c] ch IH|A s s' C h w l ch IH|A s s' C h w l ch IH];
    cbn; [exact tt| |exact IH|exact IH].
  exact ((conv_typing wfΣ Γ  A B (tSort s) c).2, IH).
Qed.

Corollary typing_unique_path {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ t A B :
  Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ t : B -> typed_conv_path Σ Γ A B.
Proof.
  intros hA hB. pose proof (ch := typing_unique wfΣ Γ t A B hA hB).
  exact (existT _ ch (chain_target_sortings_of wfΣ ch)).
Qed.

End AbstractPositivity.

Set Default Goal Selector "!".
