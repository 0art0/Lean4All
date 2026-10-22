(* Distributed under the terms of the MIT license. *)
(** * Declaration typing for reconstructed case contexts *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICConversionBoundary PCUICCtxInst PCUICSubslet PCUICSubstitution
  PCUICProofSubstitution PCUICCaseInstantiation PCUICUnivSubst PCUICGlobalEnv PCUICWfUniverses
  PCUICContextSubst PCUICLiftSubst PCUICClosed.
From MetaRocq.SafeChecker Require Import TemplateBidirectional PCUICCaseParameters.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICUnivSubstitutionConv PCUICInstConv.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICWeakeningEnvTyp PCUICSubstCongr
  PCUICContextConversionTyp PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICRenameConv PCUICWeakeningConv.
From MetaRocq.PCUIC Require Import PCUICInstDef PCUICSigmaCalculus.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Definition split_case_certificates {X : Type} {P : X -> Type} x xs (certificates : All P (x :: xs)) :
    P x * All P xs :=
  match certificates in All _ terms return
    match terms with [] => unit | head :: tail => P head * All P tail end
  with All_nil => tt | All_cons _ _ head tail => (head, tail) end.

Definition constructor_context_certificate {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    Γ ind md p cd : Type :=
  forall br, eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd) ->
    wf_local Σ (Γ ,,, case_branch_context ind md p (forget_types br.(bcontext)) cd).

Section DeclarationContexts.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Instantiating declared parameters is a typed substitution. Expanding
    parameter lets and substituting the assumption arguments computes the
    same context as that substitution, including declarations with bodies. *)
Lemma recovered_declaration_context_wf {Γ md u params Ξ}
    (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance u md.(ind_params))))
    (declaration : wf_local Σ (Γ ,,, subst_instance u md.(ind_params) ,,, subst_instance u Ξ)) :
  wf_local Σ (Γ ,,, inst_case_context params u (expand_lets_ctx md.(ind_params) Ξ)).
Proof.
  pose proof (hwPars := (All_local_env_app_inv declaration).1).
  pose proof (substitution := ctx_inst_subslet hwPars parameters).
  assert (length : context_assumptions md.(ind_params) = #|params|).
  { pose proof (bound := ctx_inst_length parameters).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  unfold inst_case_context.
  rw -(subst_context_params_expand_lets_gen u md Ξ params (ctx_inst_sub parameters)
    length (ctx_inst_context_subst parameters)).
  exact (substitution_wf_local (wfΣ := wfΣ) substitution declaration).
Qed.

(** The index part of the predicate context follows from the inductive
    telescope by the same parameter substitution. *)
Lemma recovered_index_context_wf {Γ ind md id u params}
    (hwΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance u md.(ind_params)))) :
  wf_local Σ (Γ ,,, inst_case_context params u (expand_lets_ctx md.(ind_params) id.(ind_indices))).
Proof.
  pose proof (declaration := (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ declared instance).1).
  unfold ind_telescope in declaration.
  change (wf_local Σ (Γ ,,, map (subst_instance u) (md.(ind_params) ,,, id.(ind_indices))))
    in declaration.
  rw /app_context map_app -app_assoc in declaration.
  exact (recovered_declaration_context_wf parameters declaration).
Qed.

(** Only the final inductive application remains to certify after the index
    declarations have been instantiated. Its arguments are the lifted
    parameters and the index variables; no recovered annotation is traversed. *)
Definition recovered_predicate_context_wf {Γ ind md id u params}
    (hwΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : ctx_inst (typing Σ) Γ params (List.rev (subst_instance u md.(ind_params))))
    (head : typing Σ
      (Γ ,,, inst_case_context params u (expand_lets_ctx md.(ind_params) id.(ind_indices)))
      (tInd ind u (map (lift0 #|expand_lets_ctx md.(ind_params) id.(ind_indices)|) params ++
        to_extended_list (expand_lets_ctx md.(ind_params) id.(ind_indices))))
      (tSort id.(ind_sort)@[u])) :
    wf_local Σ (Γ ,,, inst_case_context params u (ind_predicate_context ind md id)).
Proof.
  rw inst_case_ind_predicate_context.
  assert (length : context_assumptions md.(ind_params) = #|params|).
  { pose proof (bound := ctx_inst_length parameters).
    now rw context_assumptions_rev context_assumptions_subst_instance in bound. }
  rw (case_predicate_head_args length (subst_instance_id_mdecl Σ u md instance)).
  constructor; [exact (recovered_index_context_wf hwΓ declared instance parameters)|].
  apply recovered_assumption; [exact head|].
  rw relevance_subst_eq.
  exact (ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) declared).2).
Defined.

Definition recovered_cached_predicate_context_wf {Γ ind md id u params cache}
    (hw : wf_local Σ (Γ ,,, inst_case_context params u (ind_predicate_context ind md id)))
    (cached : eq_context_upto_names cache (ind_predicate_context ind md id)) :
    wf_local Σ (Γ ,,, case_predicate_context_gen ind md id params u (forget_types cache)).
Proof.
  pose (p := {| puinst := u; pparams := params; pcontext := cache; preturn := tRel 0;
       psort := Sort.type0; pindices := [] |}).
  change (wf_local Σ (Γ ,,, case_predicate_context ind md id
    p)).
  rw (case_predicate_context_eq (p := p) cached).
  eapply wf_local_alpha_context; [|exact hw].
  apply All2_app; [|reflexivity].
  apply inst_case_context_alpha. now symmetry.
Defined.

(** The constructor declaration supplies the branch context certificate;
    recovered parameter terms do not need another metadata traversal. *)
Lemma recovered_constructor_context_wf {Γ ind k md id cd p br}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))))
    (cache : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd)) :
  wf_local Σ (Γ ,,, case_branch_context ind md p (forget_types br.(bcontext)) cd).
Proof.
  pose proof (declaration := conv_boundary_cstr_telescope (wfΣ := wfΣ) hwΓ declared instance).
  unfold cstr_telescope in declaration.
  rw app_context_assoc in declaration.
  pose proof (canonical := recovered_declaration_context_wf parameters declaration).
  rw (case_branch_context_eq cache).
  eapply wf_local_alpha_context; [|exact canonical].
  apply All2_app; [|reflexivity].
  apply inst_case_context_alpha. now symmetry.
Qed.

Definition recovered_constructor_context_certificates {Γ ind md id p}
    (hwΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (parameters : ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params)))) :
  All (constructor_context_certificate (Σ := Σ) Γ ind md p) id.(ind_ctors).
Proof.
  eapply All_impl; [exact (all_declared_ctors declared)|].
  intros cd [i constructor] br cache.
  exact (recovered_constructor_context_wf hwΓ constructor instance parameters cache).
Defined.
End DeclarationContexts.
