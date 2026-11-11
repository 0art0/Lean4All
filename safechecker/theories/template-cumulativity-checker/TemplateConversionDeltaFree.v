(* Distributed under the terms of the MIT license. *)
(** Weak-head exposure with constants kept opaque. Recursive weak-head calls
    use this machine, so beta, zeta, iota, projections, fixpoints and cofixpoints
    can expose a constant without immediately unfolding its body. Other local
    operations retain the selected backend's inference and comparison policy. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution.
From Partial Require Import Util Partial PFix.

Module TemplateDeltaFree.
Section Machine.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison)
  `{backend : template_split_backend declarations universes}.

Definition local_reference q : partial (template_response q) :=
  @template_execution_run
    (@template_split_body declarations universes backend) q.

(** Transparent function constants block before quotient dispatch, matching
    the retained machine's delta priority even for arbitrary raw metadata. *)
Definition application_step Γ head args : TemplatePartial.action Ast.term :=
  match head with
  | Ast.tConst name _ =>
    match template_lookup declarations name with
    | Some (Ast.Env.ConstantDecl cb) =>
      match Ast.Env.cst_body cb with
      | Some _ => o_ret (Some (Ast.mkApps head args))
      | None => TemplatePartial.p_application_step declarations universes Γ head args
      end
    | _ => TemplatePartial.p_application_step declarations universes Γ head args
    end
  | _ => TemplatePartial.p_application_step declarations universes Γ head args
  end.
Definition whnf_application Γ f args : TemplatePartial.action Ast.term :=
  TemplatePartial.action_bind (TemplatePartial.call_whnf Γ f) (fun f' =>
    let '(head,prefix) := AstUtils.decompose_app f' in
    application_step Γ head (prefix ++ args)).

Definition step q : orec template_request template_response (template_response q) :=
  match q as request return
    orec template_request template_response (template_response request) with
  | request_whnf Γ (Ast.tConst name instance) =>
      o_ret (Some (Ast.tConst name instance))
  | request_whnf Γ (Ast.tApp f args) => whnf_application Γ f args
  | request_whnf Γ term => TemplatePartial.whnf_step declarations universes Γ term
  | request => o_grd (defined (local_reference request))
      (fun ready => o_ret (value (local_reference request) ready))
  end.

Definition run q := computational_pfix step q.
Definition expose Γ term : partial (option Ast.term) := run (request_whnf Γ term).

Lemma constants_remain_opaque Γ name instance :
  expose Γ (Ast.tConst name instance) ↦ Some (Ast.tConst name instance).
Proof.
  unfold expose, run.
  apply (proj1 (computational_pfix_graph_iff step (request_whnf Γ (Ast.tConst name instance))
    (Some (Ast.tConst name instance)))).
  constructor.
Qed.

End Machine.
End TemplateDeltaFree.
