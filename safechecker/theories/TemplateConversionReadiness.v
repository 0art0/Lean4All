(* Distributed under the terms of the MIT license. *)
(** Syntactic invariants of successful direct weak-head evaluation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionApplication
  TemplateConversionReduction TemplateSyntaxEquality.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** Only heads inspected recursively by neutral comparison are constrained.
    Case scrutinees may be retained when a singleton guard rejects. *)
Fixpoint template_head_ready (t : Ast.term) : Prop :=
 match t with
 | Ast.tCast _ _ _ | Ast.tLetIn _ _ _ _ => False
 | Ast.tApp f args => Ast.isApp f = false /\ args <> [] /\
     template_head_ready f /\ Ast.isLambda f = false
 | Ast.tProj _ c => template_head_ready c
 | _ => True
 end.

Lemma template_head_ready_decompose t f args
 (ready : template_head_ready t) (decomposed : AstUtils.decompose_app t = (f,args)) :
 template_head_ready f /\ Ast.isApp f = false.
Proof.
 destruct t; cbn [AstUtils.decompose_app] in decomposed;
   injection decomposed as <- <-; try (split; [exact ready|reflexivity]).
 cbn [template_head_ready] in ready. tauto.
Qed.

Lemma template_head_ready_mkApps f args
 (ready : template_head_ready f) (not_app : Ast.isApp f = false)
 (not_lambda : Ast.isLambda f = false) :
 template_head_ready (Ast.mkApps f args).
Proof.
 destruct args as [|a args]; [exact ready|].
 destruct f; cbn [Ast.mkApps template_head_ready Ast.isApp Ast.isLambda] in *;
   try contradiction; try discriminate; repeat split; try assumption; discriminate.
Qed.

Lemma template_head_ready_surface t (ready : template_head_ready t) :
 template_surface_step t = None.
Proof.
 destruct t; try reflexivity; try contradiction.
 destruct ready as [not_app [nonempty [ready not_lambda]]].
 destruct t; cbn [Ast.isApp Ast.isLambda template_head_ready] in *;
   try contradiction; try discriminate; reflexivity.
Qed.

Section Application.
Context (reduce infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort).
Hypothesis reductions : forall Γ t result, reduce Γ t = Some result -> template_head_ready result.

Lemma template_application_step_ready Γ f args result
 (ready : template_head_ready f) (not_app : Ast.isApp f = false)
 (computed : template_application_step reduce infer sort_of Γ f args = Some result) :
 template_head_ready result.
Proof.
 destruct f; try contradiction ready; try discriminate not_app;
   try (match type of ready with template_head_ready ?f =>
     change (Some (Ast.mkApps f args) = Some result) in computed;
     injection computed as <-; apply template_head_ready_mkApps; [exact ready|reflexivity|reflexivity] end).
 - destruct args as [|a args]; [injection computed as <-; exact I|].
   exact (reductions _ _ _ computed).
 - cbn [template_application_step] in computed.
   destruct (template_unfold false mfix idx) as [[rarg body]|]; [|discriminate].
   destruct (nth_error args rarg) as [arg|].
   2: { injection computed as <-. apply template_head_ready_mkApps; reflexivity || exact I. }
   destruct (infer Γ arg) as [A|]; [|discriminate].
   destruct (sort_of Γ A) as [s|]; [|discriminate].
   destruct (Sort.is_sprop s).
   + injection computed as <-. apply template_head_ready_mkApps; reflexivity || exact I.
   + destruct (reduce Γ arg) as [arg'|]; [|discriminate].
     destruct (AstUtils.decompose_app arg') as [h values].
     destruct h; try (injection computed as <-; apply template_head_ready_mkApps; reflexivity || exact I).
     exact (reductions _ _ _ computed).
Qed.
End Application.

Section Case.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (reduce infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis reductions : forall Γ t result, reduce Γ t = Some result -> template_head_ready result.

Lemma template_case_step_ready Γ ci p c brs result
 (computed : template_case_step declarations universes reduce sort_of infer compare Γ ci p c brs = Some result) :
 template_head_ready result.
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

Theorem template_whnf_head_ready declarations universes fuel :
 forall Γ t result, template_whnf declarations universes fuel Γ t = Some result ->
 template_head_ready result.
Proof.
 induction fuel as [|n ih]; intros Γ t result computed; [discriminate|].
 destruct t; try (injection computed as <-; exact I).
 - change (match nth_error Γ n0 with
     | Some d => match d.(TemplateBasicAst.decl_body) with
       | Some body => template_whnf declarations universes n Γ (Ast.lift (S n0) 0 body)
       | None => Some (Ast.tRel n0) end
     | None => None end = Some result) in computed.
   destruct (nth_error Γ n0) as [d|]; [|discriminate].
   destruct d.(TemplateBasicAst.decl_body) as [body|].
   + exact (ih _ _ _ computed).
   + injection computed as <-. exact I.
 - exact (ih _ _ _ computed).
 - exact (ih _ _ _ computed).
 - rw template_whnf_application_next in computed.
   destruct (template_whnf declarations universes n Γ t) as [h|] eqn:exposed; [|discriminate].
   destruct (AstUtils.decompose_app h) as [f prefix] eqn:decomposed.
   destruct (template_head_ready_decompose h f prefix (ih _ _ _ exposed) decomposed) as [ready not_app].
   exact (template_application_step_ready _ _ _ ih Γ f (prefix ++ args) result ready not_app computed).
 - change (match template_lookup declarations c with
     | Some (Ast.Env.ConstantDecl cb) => match cb.(Ast.Env.cst_body) with
       | Some body => template_whnf declarations universes n Γ (subst_instance u body)
       | None => Some (Ast.tConst c u) end
     | _ => None end = Some result) in computed.
   destruct (template_lookup declarations c) as [[cb|md]|]; try discriminate.
   destruct cb.(Ast.Env.cst_body) as [body|].
   + exact (ih _ _ _ computed).
   + injection computed as <-. exact I.
 - rw template_whnf_case_next in computed.
   exact (template_case_step_ready _ _ _ _ _ _ ih _ _ _ _ _ _ computed).
 - rw template_whnf_projection_next in computed.
   destruct (template_whnf declarations universes n Γ t) as [c|] eqn:exposed; [|discriminate].
   pose proof (ready := ih _ _ _ exposed).
   destruct (AstUtils.decompose_app c) as [h args].
   destruct h; try (injection computed as <-; exact ready).
   + destruct (eqb ind proj.(proj_ind)); [|discriminate].
     destruct (nth_error args (proj.(proj_npars) + proj.(proj_arg))); [exact (ih _ _ _ computed)|discriminate].
   + destruct (template_unfold true mfix idx) as [[rarg body]|]; [exact (ih _ _ _ computed)|discriminate].
Qed.

From MetaRocq.SafeChecker Require Import TemplateConversionSyntactic TemplateConversionSpine.

Lemma template_neutral_ready_tag declarations universes fuel Γ t u
 (left : template_head_ready t) (right : template_head_ready u)
 (computed : template_compare_neutral declarations universes fuel Γ t u = Some true) :
 template_syntactic_tag t = template_syntactic_tag u.
Proof.
 destruct fuel as [|n]; cbn [template_compare_neutral] in computed;
   fold template_compare_neutral template_compare_worker template_whnf template_infer template_sort in computed.
 - destruct (TemplateSyntacticComparison.template_syntax_equal 0 t u) eqn:shortcut; [|discriminate].
   exact (template_syntactic_stopped_tag _ _ _
     (template_head_ready_surface _ left) (template_head_ready_surface _ right) shortcut).
 - destruct (TemplateSyntacticComparison.template_syntax_equal (S n) t u) eqn:shortcut.
   + exact (template_syntactic_stopped_tag _ _ _
       (template_head_ready_surface _ left) (template_head_ready_surface _ right) shortcut).
   + destruct t, u; try reflexivity; discriminate computed.
Qed.

Lemma template_neutral_ready_global declarations universes fuel Γ t u
 (left : template_head_ready t) (right : template_head_ready u)
 (computed : template_compare_neutral declarations universes fuel Γ t u = Some true) :
 template_global_head t = template_global_head u.
Proof.
 pose proof (tags := template_neutral_ready_tag _ _ _ _ _ _ left right computed).
 destruct t,u; cbn [template_syntactic_tag template_global_head] in *; try discriminate; reflexivity.
Qed.

Lemma template_neutral_ready_application_origin declarations universes fuel Γ t u
 (left : template_head_ready t) (right : template_head_ready u)
 (computed : template_compare_neutral declarations universes fuel Γ t u = Some true) :
 template_ordinary_application t = template_ordinary_application u.
Proof.
 destruct fuel as [|n]; cbn [template_compare_neutral] in computed;
   fold template_compare_neutral template_compare_worker template_whnf template_infer template_sort in computed.
 - destruct (TemplateSyntacticComparison.template_syntax_equal 0 t u) eqn:shortcut; [|discriminate].
   exact (template_syntactic_stopped_application_origin _ _ _
     (template_head_ready_surface _ left) (template_head_ready_surface _ right) shortcut).
 - destruct (TemplateSyntacticComparison.template_syntax_equal (S n) t u) eqn:shortcut.
   + exact (template_syntactic_stopped_application_origin _ _ _
       (template_head_ready_surface _ left) (template_head_ready_surface _ right) shortcut).
   + destruct t,u; try reflexivity; try discriminate computed.
     match type of computed with
     | context [template_compare_neutral declarations universes n Γ ?f ?g] =>
       destruct (template_compare_neutral declarations universes n Γ f g) as [accepted|] eqn:heads
     end; [|discriminate].
     destruct accepted; [|discriminate].
     cbn [template_head_ready] in left, right.
     unfold template_ordinary_application.
     now rw (template_neutral_ready_global _ _ _ _ _ _ (proj1 (proj2 (proj2 left))) (proj1 (proj2 (proj2 right))) heads).
Qed.
