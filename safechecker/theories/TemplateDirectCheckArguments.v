(* Distributed under the terms of the MIT license. *)
(** * Checking arguments against a declared telescope

    Structural recursion is on the original telescope. A substitution holds
    already checked arguments and local definitions, so no search bound or
    reconstructed annotated term is needed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateAnnotationSearch TemplateDirectCheck TemplateDirectConversionModel TemplateConversionTwoContexts.
From Partial Require Import Util Partial.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition direct_argument := (Ast.term * (unit -> partial (option Ast.term))).
Fixpoint direct_arguments declarations universes
    `{backend : template_split_backend declarations universes} Γ (Δ : Ast.Env.context)
    (subs : list Ast.term) (inputs : list direct_argument) : partial (option unit) :=
  match Δ with
  | [] => match inputs with [] => p_ret (Some tt) | _ => p_ret None end
  | d :: rest =>
    match d.(TemplateBasicAst.decl_body) with
    | Some b => direct_arguments declarations universes Γ rest (Ast.subst0 subs b :: subs) inputs
    | None => match inputs with
      | [] => p_ret None
      | (a, infer) :: args =>
        direct_bind (direct_check declarations universes Γ (infer tt)
          (Ast.subst0 subs d.(TemplateBasicAst.decl_type))) (fun _ =>
            direct_arguments declarations universes Γ rest (a :: subs) args)
      end
    end
  end.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma direct_arguments_correct Γ Δ subs inputs
    (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope subs 0 Δ)))
    (correct : All (fun i => direct_inference_correct (Σ := Σ) Γ i.1 (i.2 tt)) inputs) :
  exists result, direct_arguments declarations universes (trans_local Γ)
    (trans_local Δ) (map trans subs) inputs ↦ result /\
    match result with
    | None => True
    | Some _ => ∥ ∑ args, ctx_inst (typing Σ) Γ args (subst_telescope subs 0 Δ) *
        (map trans args = map fst inputs) ∥
    end.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in subs, inputs, wfΔ, correct |- *.
  - destruct inputs; eexists; split; try apply hasdef_ret; [|exact I].
    apply sq. exists []. split; [constructor|reflexivity].
  - rw subst_telescope_cons in wfΔ. cbn [map_decl] in wfΔ.
    pose proof (wfRest := telescope_definition_context wfΣ wfΔ).
    change (wf_local Σ (Γ ,,, List.rev
      (subst_telescope [subst0 subs b] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
    rw -subst_app_telescope in wfRest.
    destruct (ih (subst0 subs b :: subs) inputs wfRest correct) as [result [computed sound]].
    exists result. split.
    + cbn [trans_local map trans_decl direct_arguments TemplateBasicAst.decl_body TemplateBasicAst.decl_type decl_body decl_type option_map]. rw -trans_subst. exact computed.
    + destruct result; [|exact I]. destruct sound as [[args [typed erased]]].
      apply sq. exists args. split; [|exact erased].
      rw subst_telescope_cons. constructor. now rw -subst_app_telescope.
  - rw subst_telescope_cons in wfΔ. cbn [map_decl] in wfΔ.
    destruct inputs as [|[a infer] inputs].
    + exists None. split; [apply hasdef_ret|exact I].
    + depelim correct.
      pose proof (sorted := unlift_TypUniv (All_local_env_tip (telescope_head wfΔ)).2).
      destruct (direct_check_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ _ _ sorted d)
        as [[checked|] [computed sound]].
      * destruct sound as [[arg [typed erased]]].
        pose proof (wfRest := telescope_argument_context wfΣ wfΔ typed).
        change (wf_local Σ (Γ ,,, List.rev
          (subst_telescope [arg] 0 (subst_telescope subs (1 + 0) Δ)))) in wfRest.
        rw -subst_app_telescope in wfRest.
        destruct (ih (arg :: subs) inputs wfRest correct) as [result [executed spec]].
        exists result. split.
        -- cbn [trans_local map trans_decl direct_arguments TemplateBasicAst.decl_body TemplateBasicAst.decl_type decl_body decl_type option_map]. rw -trans_subst.
           eapply direct_bind_some; [exact computed|]. cbn [map] in executed.
           now rw erased in executed.
        -- destruct result; [|exact I]. destruct spec as [[args [typedArgs erasedArgs]]].
           apply sq. exists (arg :: args). split.
           ++ rw subst_telescope_cons. constructor; [exact typed|]. now rw -subst_app_telescope.
           ++ cbn [map]. now rw erased erasedArgs.
      * exists None. split; [|exact I].
        cbn [trans_local map trans_decl direct_arguments TemplateBasicAst.decl_body TemplateBasicAst.decl_type decl_body decl_type option_map]. rw -trans_subst.
        now apply direct_bind_none.
Qed.
End Correctness.
