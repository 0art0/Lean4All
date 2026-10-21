(* Distributed under the terms of the MIT license. *)
(** * Saturated global applications

    Check arguments directly against the declaration telescope. Fully applied
    inductives and constructors remain nodes in the checked view, preserving
    the syntactic shape required by the recursive-block rules. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionAgreements TemplateDirectCheck TemplateDirectCheckHeads TemplateDirectCheckArguments.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition direct_saturated declarations head count : bool :=
  match head with
  | Ast.tInd ind inst =>
    match template_inductive declarations ind with
    | Some (md,id) => Nat.eqb count #|template_context_arguments
        (List.rev (template_inductive_telescope inst md id)) 0|
    | None => false
    end
  | Ast.tConstruct ind k inst =>
    match template_constructor declarations ind k with
    | Some (md,cd) => Nat.eqb count #|template_context_arguments
        (List.rev (template_constructor_telescope ind inst md cd)) 0|
    | None => false
    end
  | _ => false
  end.

Definition direct_global_application declarations universes valid_instance Γ head
    (inputs : list direct_argument) : partial (option Ast.term) :=
  match head with
  | Ast.tInd ind inst =>
    match template_inductive declarations ind with
    | Some (md,id) =>
      if valid_instance md.(Ast.Env.ind_universes) inst then
        direct_bind (direct_arguments declarations universes Γ
          (template_inductive_telescope inst md id) [] inputs) (fun _ =>
            p_ret (Some (Ast.tSort (subst_instance_sort inst id.(Ast.Env.ind_sort)))))
      else p_ret None
    | None => p_ret None
    end
  | Ast.tConstruct ind k inst =>
    match template_constructor declarations ind k with
    | Some (md,cd) =>
      if valid_instance md.(Ast.Env.ind_universes) inst then
        let Δ := template_constructor_telescope ind inst md cd in
        direct_bind (direct_arguments declarations universes Γ Δ [] inputs) (fun _ =>
          p_ret (Some (direct_constructor_result ind inst md cd (List.rev Δ) (map fst inputs))))
      else p_ret None
    | None => p_ret None
    end
  | _ => p_ret None
  end.

Section Correctness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (valid_instance : universes_decl -> Instance.t -> bool)
  (valid_instance_spec : forall univs inst,
    valid_instance univs inst = true <-> consistent_instance_ext Σ univs inst).
Local Abbreviation universes := (template_constraint_universes Σ).

Theorem direct_global_application_correct Γ head inputs
    (wfΓ : wf_local Σ Γ)
    (correct : All (fun i => direct_inference_correct (Σ := Σ) Γ i.1 (i.2 tt)) inputs) :
  direct_inference_correct (Σ := Σ) Γ (Ast.mkApps head (map fst inputs))
    (direct_global_application declarations universes valid_instance (trans_local Γ) head inputs).
Proof.
  destruct head; cbn [direct_global_application];
    try solve [exists None; split; [apply hasdef_ret|exact I]].
  - destruct (template_inductive declarations ind) as [[rmd rid]|] eqn:lookup;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (valid_instance rmd.(Ast.Env.ind_universes) u) eqn:valid;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (direct_inductive_lookup translated _ _ _ lookup)
      as [md [id [[declared block] body]]].
    rw (direct_translated_universes _ _ _ block) in valid.
    apply valid_instance_spec in valid.
    pose proof (boundary := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared valid).1).
    assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (ind_telescope md id u))))).
    { now rw subst_telescope_empty List.rev_involutive. }
    destruct (direct_arguments_correct wfΣ hInj hNorm hComparison translated _ _ [] inputs wfΔ correct)
      as [[[]|] [computed sound]].
    + destruct sound as [[args [typed erased]]]. rw subst_telescope_empty in typed.
      exists (Some (Ast.tSort (subst_instance_sort u rid.(Ast.Env.ind_sort)))). split.
      * eapply direct_bind_some; [|apply hasdef_ret].
        rw (template_inductive_telescope_trans _ _ _ _ _ u block body). exact computed.
      * apply sq. exists (tInd ind u args), (tSort (subst_instance_sort u id.(ind_sort))).
        split; [split|].
        -- eapply type_Ind; eassumption.
        -- cbn [trans]. now rw erased.
        -- cbn [trans]. now rw (template_translated_sort _ _ _ _ _ _ body).
    + exists None. split; [|exact I]. apply direct_bind_none.
      rw (template_inductive_telescope_trans _ _ _ _ _ u block body). exact computed.
  - destruct (template_constructor declarations ind idx) as [[rmd rcd]|] eqn:lookup;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (valid_instance rmd.(Ast.Env.ind_universes) u) eqn:valid;
      [|exists None; split; [apply hasdef_ret|exact I]].
    destruct (direct_constructor_lookup translated _ _ _ _ lookup)
      as [md [id [cd [[declared block] body]]]].
    rw (direct_translated_universes _ _ _ block) in valid.
    apply valid_instance_spec in valid. subst rcd.
    pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared valid).
    assert (wfΔ : wf_local Σ (Γ ,,, List.rev (subst_telescope [] 0 (List.rev (cstr_telescope ind md cd u))))).
    { now rw subst_telescope_empty List.rev_involutive. }
    destruct (direct_arguments_correct wfΣ hInj hNorm hComparison translated _ _ [] inputs wfΔ correct)
      as [[[]|] [computed sound]].
    + destruct sound as [[args [typed erased]]]. rw subst_telescope_empty in typed.
      eexists (Some _). split.
      * eapply direct_bind_some; [|apply hasdef_ret].
        rw (template_constructor_telescope_trans ind md cd rmd u block valid). exact computed.
      * apply sq. exists (tConstruct ind idx u args), (cstr_node_type ind md cd u args).
        split; [split|].
        -- eapply type_Construct; eassumption.
        -- cbn [trans]. now rw erased.
        -- rw (template_constructor_telescope_trans ind md cd rmd u block valid).
           rw direct_telescope_trans -erased.
           symmetry. exact (direct_constructor_result_trans ind u md rmd cd args block valid).
    + exists None. split; [|exact I]. apply direct_bind_none.
      rw (template_constructor_telescope_trans ind md cd rmd u block valid). exact computed.
Qed.
End Correctness.
