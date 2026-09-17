(* Distributed under the terms of the MIT license. *)

(** Validity of constant and inductive types. Their declarations provide
   sorting in the declaration's universe environment; universe substitution
   and weakening transport it to the ambient context. Longer notes:
   [proof-commentary.md#pcuicvaliditydecl]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWeakeningTyp
     PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp.

From Stdlib Require Import ssreflect.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(** The [In]-style [declared_*] predicates of this branch are turned into the
    [lookup_env]-style ones that [typing_subst_instance_decl] wants by the
    [_to_gen] lemmas of [PCUICGlobalEnv]; both need [wf Σ] because the
    translation goes through the fact that a well-formed environment has no
    duplicate declarations. *)

Lemma declared_constant_lookup_env {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {c decl} :
  declared_constant Σ c decl -> lookup_env Σ.1 c = Some (ConstantDecl decl).
Proof.
  intro isdecl. unshelve eapply declared_constant_to_gen in isdecl; tea.
Qed.

Lemma declared_minductive_lookup_env {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {mind mdecl} :
  declared_minductive Σ mind mdecl -> lookup_env Σ.1 mind = Some (InductiveDecl mdecl).
Proof.
  intro isdecl. unshelve eapply declared_minductive_to_gen in isdecl; tea.
Qed.

(** ** [type_Const]

    [on_declared_constant] gives the declared type a sort in the empty
    context under [cst_universes]; [typing_subst_instance_decl] moves that
    derivation along [u] (the empty context is stable under instantiation),
    and [weaken_ctx] moves it under [Γ], which is legitimate because the
    declared type is closed. *)
Lemma validity_Const {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ cst u decl} :
  wf_local Σ Γ ->
  declared_constant Σ cst decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  isType Σ Γ decl.(cst_type)@[u].
Proof.
  intros wfΓ isdecl cu.
  pose proof (on_declared_constant wfΣ isdecl) as ond.
  destruct ond as (_ & s & hs & _). cbn in hs.
  eapply has_sort_isType with (s := s@[u]).
  eapply (weaken_ctx (Γ := []) Γ wfΓ).
  exact (typing_subst_instance_decl Σ [] decl.(cst_type) (tSort s) cst
           (ConstantDecl decl) u wfΣ
           (declared_constant_lookup_env (wfΣ := wfΣ) isdecl) hs cu).
Qed.

(** ** [type_Ind]

    The same chain one level down.  The arity of an inductive is required to
    be well-typed in the empty context by [onArity], a field of the
    [on_ind_body] record that [on_declared_inductive] produces, and the
    universe context it is typed under is the block's [ind_universes], which
    is also the one [type_Ind] checks [u] against.  So the instantiation and
    the two weakenings apply verbatim. *)
Lemma validity_Ind {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ ind u mdecl idecl} :
  wf_local Σ Γ ->
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  isType Σ Γ idecl.(ind_type)@[u].
Proof.
  intros wfΓ isdecl cu.
  pose proof (on_declared_inductive isdecl) as [_ oib].
  destruct (onArity oib) as (_ & s & hs & _). cbn in hs.
  eapply has_sort_isType with (s := s@[u]).
  eapply (weaken_ctx (Γ := []) Γ wfΓ).
  exact (typing_subst_instance_decl Σ [] idecl.(ind_type) (tSort s)
           (inductive_mind ind) (InductiveDecl mdecl) u wfΣ
           (declared_minductive_lookup_env (wfΣ := wfΣ) (proj1 isdecl)) hs cu).
Qed.
