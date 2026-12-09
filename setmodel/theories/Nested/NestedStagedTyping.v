(* Distributed under the terms of the MIT license. *)
(** * M3: the staged parameter typing is derived

    [nested_declaration_block_checked] asks for the parameters typed twice:
    in the base environment and in the staged environment [arities_env Σ
    target md] where the constructors are checked.  The second premise
    follows from the first: the arities of a checked block form a
    well-formed [arities_decl], so the staged environment is well formed and
    extends the base one, and typing weakens along it.  This file proves it
    and restates the checking theorems without the staged premise. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICGuard.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations NestedMutualChecking.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Staged.
Context {cf : checker_flags} {gc : GuardChecker}.

Lemma nested_binders_typed_weaken {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Σ' Γ bs :
 wf Σ' -> extends Σ.1 Σ' ->
 nested_binders_typed Σ Γ bs -> nested_binders_typed (Σ', Σ.2) Γ bs.
Proof.
 intros wfΣ' ext. induction 1 as [Γ wfΓ|Γ b bs typed rest IH].
 - constructor. exact (weakening_env_wf_local Σ Γ wfΓ Σ' wfΣ' ext).
 - constructor; [|exact IH]. exact (weakening_env_lift_typing Σ Γ _ typed Σ' wfΣ' ext).
Qed.

(** Converse of [nested_binders_context_typed]: well-formed parameters are
    typed binders.  With [onParams] of the source, the base premise
    [nested_binders_typed Σ [] params] follows whenever the target reuses
    the source parameters. *)
Lemma nested_binders_typed_of_wf_local Σ Γ bs :
 wf_local Σ (nested_binders_context bs ++ Γ) -> nested_binders_typed Σ Γ bs.
Proof.
 induction bs as [|b bs IH] in Γ |- *; cbn [nested_binders_context map List.rev].
 - intro h. constructor. exact h.
 - rw -app_assoc. intro h. cbn in h.
   have h' := h. apply IH in h'. constructor; [|exact h'].
   apply wf_local_app_l in h. inversion h; subst. assumption.
Qed.

Lemma nested_binders_typed_of_on_inductive Σ kn mdecl bs :
 on_inductive (lift_typing typing) Σ kn mdecl -> mdecl.(ind_params) = nested_binders_context bs ->
 nested_binders_typed Σ [] bs.
Proof.
 intros oi e. apply nested_binders_typed_of_wf_local. rw app_nil_r -e. exact (onParams oi).
Qed.

(** The arities of a block are an inductive as soon as each arity is typed
    and each relevance is compatible; the constructors play no role. *)
Definition nested_arity_check Σ target md originals params (r : nat) (view : nested_body_view) : Type :=
 Σ ⨾ [] ⊢ ind_type (nested_declaration_body target (abstract_ind_instance md) originals params r view) :
   tSort (ind_type_sort (nested_declaration_body target (abstract_ind_instance md) originals params r view)) ×
 isSortRel view.(nbv_sort) view.(nbv_relevance).

Theorem nested_declaration_arities_typed Σ target universes params originals copies :
 let md := nested_declaration_block target universes params originals copies in
 nested_binders_typed Σ [] params ->
 Alli (nested_arity_check Σ target md #|originals| params) 0 (originals ++ copies) ->
 on_inductive (lift_typing typing) Σ target (arities_decl md).
Proof.
 intros md typed bodies. constructor.
 - apply forall_nth_error_Alli. intros i body lookup.
   change (nth_error (map arities_body (mapi (nested_declaration_body target (abstract_ind_instance md) #|originals| params)
     (originals ++ copies))) i = Some body) in lookup.
   rw nth_error_map nth_error_mapi in lookup.
   destruct (nth_error (originals ++ copies) i) as [view|] eqn:found; [|discriminate].
   injection lookup as <-.
   destruct (Alli_nth_error _ _ _ _ _ _ bodies found) as [arity relevance].
   refine {| ind_cunivs := [] |}.
   + apply nested_declaration_body_arity.
   + apply nested_declaration_body_sort.
   + split; [exact tt|]. exists (ind_type_sort (nested_declaration_body target (abstract_ind_instance md) #|originals| params i view)).
     split; [exact arity|]. constructor. split; [exact I|].
     cbn [ind_type_sort]. rw !nested_binders_sort_relevance. apply relevance_super.
   + constructor.
   + exact tt.
   + unfold check_ind_sorts. cbn.
     split; [constructor; right; split; reflexivity|].
     constructor. destruct Sort.to_family; constructor.
   + exact relevance.
 - change (wf_local Σ (nested_binders_context params)).
   rewrite <- (app_nil_r (nested_binders_context params)).
   exact (nested_binders_context_typed _ _ _ typed).
 - apply nested_declaration_block_parameters.
 - reflexivity.
 - reflexivity.
 - left. apply arities_decl_idempotent.
Qed.

(** The arities of a checked block are an inductive. *)
Theorem nested_declaration_arities_checked Σ source target universes params originals copies :
 let md := nested_declaration_block target universes params originals copies in
 nested_binders_typed Σ [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 on_inductive (lift_typing typing) Σ target (arities_decl md).
Proof.
 intros md typed bodies. apply nested_declaration_arities_typed; [exact typed|].
 eapply Alli_impl; [exact bodies|]. intros r view [arity _ _ relevance]. split; [exact arity|exact relevance].
Qed.

(** The arities environment of a block whose arities are checked is well formed. *)
Theorem nested_arities_env_wf_of_arities univs retro rest target universes params originals copies :
 let base := mk_global_env univs rest retro in
 let Σ := (base, universes) in
 let md := nested_declaration_block target universes params originals copies in
 wf base -> fresh_global target rest -> on_udecl univs universes ->
 nested_binders_typed Σ [] params ->
 Alli (nested_arity_check Σ target md #|originals| params) 0 (originals ++ copies) ->
 wf (arities_env Σ target md).1.
Proof.
 intros base Σ md [univs_wf decls_wf] fresh universes_wf typed bodies.
 split; [exact univs_wf|]. cbn. constructor; [exact decls_wf|].
 constructor; [exact fresh|exact universes_wf|].
 exact (nested_declaration_arities_typed Σ target universes params originals copies typed bodies).
Qed.

Section Env.
Context {gcc : GuardCheckerCorrect}.

Lemma nested_arities_extends (Σ : global_env_ext) kn md : extends Σ.1 (arities_env Σ kn md).1.
Proof.
 apply strictly_extends_decls_extends_subrel. split; cbn; try reflexivity.
 exists [(kn, InductiveDecl (arities_decl md))]. reflexivity.
Qed.

Theorem nested_arities_env_wf univs retro rest source target universes params originals copies :
 let base := mk_global_env univs rest retro in
 let Σ := (base, universes) in
 let md := nested_declaration_block target universes params originals copies in
 wf base -> fresh_global target rest -> on_udecl univs universes ->
 nested_binders_typed Σ [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 wf (arities_env Σ target md).1.
Proof.
 intros base Σ md [univs_wf decls_wf] fresh universes_wf typed bodies.
 split; [exact univs_wf|]. cbn. constructor; [exact decls_wf|].
 constructor; [exact fresh|exact universes_wf|].
 exact (nested_declaration_arities_checked Σ source target universes params originals copies typed bodies).
Qed.

Theorem nested_staged_binders_typed univs retro rest source target universes params originals copies :
 let base := mk_global_env univs rest retro in
 let Σ := (base, universes) in
 let md := nested_declaration_block target universes params originals copies in
 wf base -> fresh_global target rest -> on_udecl univs universes ->
 nested_binders_typed Σ [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 nested_binders_typed (arities_env Σ target md) [] params.
Proof.
 intros base Σ md wellformed fresh universes_wf typed bodies.
 exact (nested_binders_typed_weaken Σ _ [] params
   (nested_arities_env_wf univs retro rest source target universes params originals copies
     wellformed fresh universes_wf typed bodies)
   (nested_arities_extends Σ target md) typed).
Qed.

(** [nested_declaration_environment_checked] without the staged premise. *)
Theorem nested_declaration_environment_checked_unstaged univs retro rest source target universes params originals copies :
 let base := mk_global_env univs rest retro in
 let Σ := (base, universes) in
 let md := nested_declaration_block target universes params originals copies in
 wf base -> fresh_global target rest -> on_udecl univs universes ->
 nested_binders_valid source target [] params ->
 nested_binders_typed Σ [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 wf (mk_global_env univs ((target, InductiveDecl md) :: rest) retro) ×
 on_inductive (lift_typing typing) Σ target md.
Proof.
 intros base Σ md wellformed fresh universes_wf valid typed bodies.
 have staged := nested_staged_binders_typed univs retro rest source target universes params originals copies
   wellformed fresh universes_wf typed bodies.
 split.
 - exact (nested_declaration_environment_checked univs retro rest source target universes params originals copies
     wellformed fresh universes_wf valid typed staged bodies).
 - exact (nested_declaration_block_checked Σ source target universes params originals copies valid typed staged bodies).
Qed.
End Env.
End Staged.
