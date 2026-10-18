(* Distributed under the terms of the MIT license. *)
(** Opaque variable and constant leaves of evaluated Template heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionApplication
  TemplateConversionReduction TemplateSyntaxEquality.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".


Fixpoint template_head_opaque_leaves (declarations : Ast.Env.global_declarations) (Γ : Ast.Env.context) (t : Ast.term) : Prop :=
 match t with
 | Ast.tRel k => option_map TemplateBasicAst.decl_body (nth_error Γ k) = Some None
 | Ast.tConst kn _ => exists cb, template_lookup declarations kn = Some (Ast.Env.ConstantDecl cb) /\ cb.(Ast.Env.cst_body) = None
 | Ast.tApp f _ => template_head_opaque_leaves declarations Γ f
 | Ast.tProj _ c => template_head_opaque_leaves declarations Γ c
 | _ => True
 end.

Lemma template_opaque_leaves_decompose declarations Γ t h args
 (opaque : template_head_opaque_leaves declarations Γ t)
 (decomposed : AstUtils.decompose_app t = (h,args)) :
 template_head_opaque_leaves declarations Γ h.
Proof.
 destruct t; cbn [AstUtils.decompose_app] in decomposed; injection decomposed as <- <-; exact opaque.
Qed.

Lemma template_opaque_leaves_mkApps declarations Γ t args
 (opaque : template_head_opaque_leaves declarations Γ t) :
 template_head_opaque_leaves declarations Γ (Ast.mkApps t args).
Proof. destruct args, t; exact opaque. Qed.

Section OpaqueApplication.
Context (declarations : Ast.Env.global_declarations)
 (reduce infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort).
Hypothesis reductions : forall Γ t result, reduce Γ t = Some result -> template_head_opaque_leaves declarations Γ result.

Lemma template_application_step_opaque Γ f args result
 (opaque : template_head_opaque_leaves declarations Γ f)
 (computed : template_application_step reduce infer sort_of Γ f args = Some result) :
 template_head_opaque_leaves declarations Γ result.
Proof.
 destruct f;
   try (match type of opaque with template_head_opaque_leaves _ _ ?f =>
     change (Some (Ast.mkApps f args) = Some result) in computed;
     injection computed as <-; now apply template_opaque_leaves_mkApps end).
 - destruct args as [|a args]; [injection computed as <-; exact I|].
   exact (reductions _ _ _ computed).
 - cbn [template_application_step] in computed.
   destruct (template_unfold false mfix idx) as [[rarg body]|]; [|discriminate].
   destruct (nth_error args rarg) as [arg|].
   2:{ injection computed as <-. apply template_opaque_leaves_mkApps. exact I. }
   destruct (infer Γ arg) as [A|]; [|discriminate].
   destruct (sort_of Γ A) as [s|]; [|discriminate].
   destruct (Sort.is_sprop s).
   + injection computed as <-. apply template_opaque_leaves_mkApps. exact I.
   + destruct (reduce Γ arg) as [arg'|]; [|discriminate].
     destruct (AstUtils.decompose_app arg') as [h values].
     destruct h; try (injection computed as <-; apply template_opaque_leaves_mkApps; exact I).
     exact (reductions _ _ _ computed).
Qed.
End OpaqueApplication.

Section Case.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (reduce infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis reductions : forall Γ t result, reduce Γ t = Some result -> template_head_opaque_leaves declarations Γ result.

Lemma template_case_step_opaque Γ ci p c brs result
 (computed : template_case_step declarations universes reduce sort_of infer compare Γ ci p c brs = Some result) :
 template_head_opaque_leaves declarations Γ result.
Proof.
 unfold template_case_step in computed.
 repeat match type of computed with
 | context [match ?value with _ => _ end] =>
   destruct value eqn:?; cbn beta iota zeta in computed; try discriminate
 end.
 all: first [eapply reductions; exact computed | injection computed as <-; exact I].
Qed.
End Case.

From MetaRocq.SafeChecker Require Import TemplateConversionHeadReduction.

Theorem template_whnf_opaque_leaves declarations universes fuel :
 forall Γ t result, template_whnf declarations universes fuel Γ t = Some result ->
 template_head_opaque_leaves declarations Γ result.
Proof.
 induction fuel as [|n ih]; intros Γ t result computed; [discriminate|].
 destruct t; try (injection computed as <-; exact I).
 - change (match nth_error Γ n0 with
     | Some d => match d.(TemplateBasicAst.decl_body) with
       | Some body => template_whnf declarations universes n Γ (Ast.lift (S n0) 0 body)
       | None => Some (Ast.tRel n0) end
     | None => None end = Some result) in computed.
   destruct (nth_error Γ n0) as [d|] eqn:lookup; [|discriminate].
   destruct d.(TemplateBasicAst.decl_body) as [body|] eqn:body_shape.
   + exact (ih _ _ _ computed).
   + injection computed as <-. cbn [template_head_opaque_leaves]. now rw lookup /= body_shape.
 - exact (ih _ _ _ computed).
 - exact (ih _ _ _ computed).
 - rw template_whnf_application_next in computed.
   destruct (template_whnf declarations universes n Γ t) as [h|] eqn:exposed; [|discriminate].
   destruct (AstUtils.decompose_app h) as [f prefix] eqn:decomposed.
   pose proof (opaque := template_opaque_leaves_decompose declarations Γ h f prefix (ih _ _ _ exposed) decomposed).
   exact (template_application_step_opaque declarations _ _ _ ih Γ f (prefix ++ args) result opaque computed).
 - change (match template_lookup declarations c with
     | Some (Ast.Env.ConstantDecl cb) => match cb.(Ast.Env.cst_body) with
       | Some body => template_whnf declarations universes n Γ (subst_instance u body)
       | None => Some (Ast.tConst c u) end
     | _ => None end = Some result) in computed.
   destruct (template_lookup declarations c) as [[cb|md]|] eqn:lookup; try discriminate.
   destruct cb.(Ast.Env.cst_body) as [body|] eqn:body_shape.
   + exact (ih _ _ _ computed).
   + injection computed as <-. exists cb. now split.
 - rw template_whnf_case_next in computed.
   exact (template_case_step_opaque _ _ _ _ _ _ ih _ _ _ _ _ _ computed).
 - rw template_whnf_projection_next in computed.
   destruct (template_whnf declarations universes n Γ t) as [c|] eqn:exposed; [|discriminate].
   pose proof (ready := ih _ _ _ exposed).
   destruct (AstUtils.decompose_app c) as [h args].
   destruct h; try (injection computed as <-; exact ready).
   + destruct (eqb ind proj.(proj_ind)); [|discriminate].
     destruct (nth_error args (proj.(proj_npars) + proj.(proj_arg))); [exact (ih _ _ _ computed)|discriminate].
   + destruct (template_unfold true mfix idx) as [[rarg body]|]; [exact (ih _ _ _ computed)|discriminate].
Qed.

From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironment.

Section OpaqueSourceLeaves.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_opaque_source_rel {Γ k}
 (opaque : template_head_opaque_leaves declarations (trans_local Γ) (trans (tRel k))) :
 PCUICDeepNormal.whne Σ Γ (tRel k).
Proof.
 apply PCUICDeepNormal.dn_whne_rel.
 change (option_map TemplateBasicAst.decl_body (nth_error (map trans_decl Γ) k) = Some None) in opaque.
 rw nth_error_map in opaque.
 destruct (nth_error Γ k) as [[na [body|] A s]|] eqn:selected; try discriminate opaque.
 reflexivity.
Qed.

Lemma template_opaque_source_constant {Γ kn inst A}
 (typed : typing Σ Γ (tConst kn inst) A)
 (opaque : template_head_opaque_leaves declarations (trans_local Γ) (trans (tConst kn inst))) :
 ∥ PCUICDeepNormal.whne Σ Γ (tConst kn inst) ∥.
Proof.
 destruct (inversion_tConst typed) as [cb [context [declared consistent]]].
 destruct opaque as [raw [lookup body]].
 rw (template_declared_constant wfΣ translated _ _ declared) in lookup.
 injection lookup as <-.
 change (option_map trans cb.(cst_body) = None) in body.
 assert (source_body : cb.(cst_body) = None).
 { destruct cb.(cst_body) as [value|] eqn:source; [discriminate body|reflexivity]. }
 sq. eapply PCUICDeepNormal.dn_whne_const; eassumption.
Qed.


Definition template_simple_source_head (t : term) : bool :=
 match t with
 | tRel _ | tSort _ | tProd _ _ _ _ _ | tLambda _ _ _ _ _ _ | tConst _ _
 | tInd _ _ _ | tConstruct _ _ _ _ | tFix _ _ | tCoFix _ _ => true
 | _ => false
 end.

Theorem template_simple_source_whnf {Γ t A}
 (typed : typing Σ Γ t A) (simple : template_simple_source_head t = true)
 (opaque : template_head_opaque_leaves declarations (trans_local Γ) (trans t)) :
 ∥ PCUICDeepNormal.whnf Σ Γ t ∥.
Proof.
 destruct t; try discriminate simple;
   try solve [sq; first [apply PCUICDeepNormal.dn_whnf_sort | apply PCUICDeepNormal.dn_whnf_prod |
     apply PCUICDeepNormal.dn_whnf_lambda | apply PCUICDeepNormal.dn_whnf_ind |
     apply PCUICDeepNormal.dn_whnf_construct | apply PCUICDeepNormal.dn_whnf_cofix]].
 - sq. apply PCUICDeepNormal.dn_whnf_ne. exact (template_opaque_source_rel opaque).
 - destruct (template_opaque_source_constant typed opaque) as [neutral].
   sq. now apply PCUICDeepNormal.dn_whnf_ne.
 - sq. apply PCUICDeepNormal.dn_whnf_ne.
   destruct (unfold_fix mfix idx) as [[rarg body]|] eqn:unfolded.
   + change (PCUICDeepNormal.whne Σ Γ (mkApps (tFix mfix idx) [])).
     eapply PCUICDeepNormal.dn_whne_fix_short; [exact unfolded|]. destruct rarg; reflexivity.
   + now apply PCUICDeepNormal.dn_whne_fix_undef.
Qed.
End OpaqueSourceLeaves.
