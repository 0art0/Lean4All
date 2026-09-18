(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEquality PCUICCumulativitySpec PCUICTyping
  PCUICOpenStatementsCore PCUICWfUniverses
  PCUICUnivSubst
  PCUICWeakeningEnvTyp PCUICWeakeningTyp PCUICSubstitution
  PCUICContextConversionTyp PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp
  PCUICLiftSubst PCUICOnFreeVars PCUICOnFreeVarsSpec PCUICClosed PCUICClosedTyp
  PCUICUnivInstanceCongr PCUICReduction PCUICValidity
  PCUICAbstractInstance PCUICValidityCtor PCUICValidityDecl
  PCUICIndSpine PCUICValidityFull PCUICIotaTyping PCUICSubstCongr.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Derive Signature for typing.

(** Helpers and the endpoint-typing interface used below normalization. *)

Lemma wf_sort_super {cf : checker_flags} (Σ : global_env_ext) s :
  wf_sort Σ s -> wf_sort Σ (Sort.super s).
Proof.
  destruct s as [|u].
  - intros _ l hl.
    apply LevelExprSet.singleton_spec in hl. subst l.
    apply global_ext_levels_InSet.
  - intros hu l hl.
    unfold Universe.succ in hl.
    apply (proj1 (Universe.map_spec _ _ _)) in hl as [l' [hl' ->]].
    cbn. now apply hu.
Qed.

Lemma compare_sort_leq_sort {cf : checker_flags} (Σ : global_env_ext) pb s s' :
  compare_sort Σ pb s s' -> leq_sort Σ s s'.
Proof.
  destruct pb; cbn; [|trivial].
  destruct s as [|u], s' as [|u']; cbn; try trivial.
  apply eq_universe_leq_universe.
Qed.

Lemma compare_sort_super {cf : checker_flags} (Σ : global_env_ext) s s' :
  compare_sort Σ Conv s s' -> compare_sort Σ Conv (Sort.super s) (Sort.super s').
Proof.
  apply cmp_sort_super.
Qed.

(** Typing a constant guarantees a consistent universe instance. *)
Lemma inversion_Const_consistent {cf : checker_flags} {Σ : global_env_ext} {Γ c u T} :
  Σ ;;; Γ |- tConst c u : T ->
  ∑ decl, declared_constant Σ c decl
        × consistent_instance_ext Σ decl.(cst_universes) u.
Proof.
  intros H. depind H.
  - exists decl. split; assumption.
  - exact IHtyping1.
Qed.

(** Universe instantiation commutes with the constructor's type. *)
Lemma subst_instance_type_of_constructor {mdecl cdecl c u v} :
  (type_of_constructor mdecl cdecl c u)@[v]
  = type_of_constructor mdecl cdecl c u@[v].
Proof.
  unfold type_of_constructor; cbn.
  now rw subst_instance_subst subst_instance_two
    [(inds _ _ _)@[v]]subst_instance_inds.
Qed.

Lemma declared_constant_lookup {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {c decl} :
  declared_constant Σ c decl -> lookup_env Σ.1 c = Some (ConstantDecl decl).
Proof.
  intro isdecl. unshelve eapply declared_constant_to_gen in isdecl; tea.
Qed.

Lemma declared_constant_body_typing {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {Γ c decl body u} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  decl.(cst_body) = Some body ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  Σ ;;; Γ |- body@[u] : decl.(cst_type)@[u].
Proof.
  intros wfΓ isdecl hbody cu.
  pose proof (on_declared_constant wfΣ isdecl) as ond.
  unfold on_constant_decl in ond. rw hbody in ond.
  pose proof (unlift_TermTyp ond) as hb. cbn in hb.
  eapply (weaken_ctx (Γ := []) Γ wfΓ).
  eapply (typing_subst_instance_decl Σ [] body decl.(cst_type) c
            (ConstantDecl decl) u).
  - exact wfΣ.
  - exact (declared_constant_lookup (wfΣ := wfΣ) isdecl).
  - exact hb.
  - exact cu.
Qed.

(** Instantiate and weaken the declared constant's type sorting. *)
Lemma declared_constant_type_typing {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {Γ c decl u} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  ∑ s, Σ ;;; Γ |- decl.(cst_type)@[u] : tSort s.
Proof.
  intros wfΓ isdecl cu.
  pose proof (on_declared_constant wfΣ isdecl) as ond.
  destruct ond as (_ & s & hs & _). cbn in hs.
  exists s@[u].
  eapply (weaken_ctx (Γ := []) Γ wfΓ).
  exact (typing_subst_instance_decl Σ [] decl.(cst_type) (tSort s) c
           (ConstantDecl decl) u wfΣ
           (declared_constant_lookup (wfΣ := wfΣ) isdecl) hs cu).
Qed.

(** Closedness lets context weakening leave the compared terms unchanged. *)
Lemma closed_of_is_open_nil {t} : is_open_term ([] : context) t -> closed t.
Proof. unfold is_open_term. cbn. now rw closed_on_free_vars_none. Qed.

Lemma weaken_ctx_cumulSpec0 {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {pb M N A} Δ :
  wf_local Σ Δ ->
  @cumulSpec0 cf typing Σ [] pb M N A ->
  @cumulSpec0 cf typing Σ Δ pb M N A.
Proof.
  intros wfΔ h.
  destruct (cumulSpec0_is_open (Γ := []) eq_refl h) as (hM & hN & hA).
  epose proof (X := weakening_cumulSpec0 (Σ := Σ) (Γ := []) (Γ' := [])
                      (Γ'' := Δ) (pb := pb) (M := M) (N := N) (A := A)).
  rw !app_context_nil_l in X.
  forward X by exact wfΔ.
  forward X by reflexivity.
  specialize (X h). cbn in X.
  rw (lift_closed #|Δ| 0 M (closed_of_is_open_nil hM)) in X.
  rw (lift_closed #|Δ| 0 N (closed_of_is_open_nil hN)) in X.
  rw (lift_closed #|Δ| 0 A (closed_of_is_open_nil hA)) in X.
  exact X.
Qed.

(** Explicit endpoint-typing obligation; unary normalization does not supply it. *)
Definition CumulTypingStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A ->
    (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).

Lemma cumulSpec0_typing_of_boundary {cf : checker_flags} (Σ : global_env_ext)
    (wfΣ : wf Σ) (boundary : CumulTypingStatement Σ) Γ pb t u A :
  cumulSpec0 typing Σ Γ pb t u A -> (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).
Proof. exact (boundary Γ pb t u A). Qed.
