(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateConversionTestFixtures TemplateDirectCheck TemplateDirectCheckHeads
  TemplateDirectCheckRecursive TemplateDirectCheckCasts TemplateDirectCheckHeadTests.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require Import TemplateSyntaxEquality TemplateConversion
  TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitValues PartialFixpointGraph TemplateConversionTestFixtures
  TemplateDirectCheck TemplateDirectCheckHeads TemplateDirectCheckSpines TemplateDirectCheckArguments TemplateDirectCheckCasts.
From MetaRocq.SafeChecker Require Import TemplateConversionBackend TemplateDirectConversionModel.
From MetaRocq.SafeChecker Require Import TemplateConversionCumul.
From MetaRocq.SafeChecker Require PartialFixpoint.
From Partial Require Import Util Partial PFix.
Set Default Goal Selector "!".


Definition recursive_context := [Ast.Env.vass heads_name (Ast.tSort Sort.type0)].
Definition recursive_signature_type := Ast.tProd heads_name (Ast.tRel 0) (Ast.tRel 1).
Definition recursive_identity :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := recursive_signature_type;
     TemplateBasicAst.dbody := Ast.tLambda heads_name (Ast.tRel 1) (Ast.tRel 0);
     TemplateBasicAst.rarg := 0 |}.
Definition recursive_reference :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := recursive_signature_type;
     TemplateBasicAst.dbody := Ast.tRel 0; TemplateBasicAst.rarg := 0 |}.
Definition recursive_bad_type :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := Ast.tRel 8;
     TemplateBasicAst.dbody := Ast.tRel 0; TemplateBasicAst.rarg := 0 |}.
Definition recursive_bad_body :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := recursive_signature_type;
     TemplateBasicAst.dbody := Ast.tSort Sort.type0; TemplateBasicAst.rarg := 0 |}.
Definition recursive_run guard raw := template_direct_infer_terms []
  (template_constraint_universes UnivConstraintSet.empty) (fun _ => true) heads_instance
  guard raw recursive_context.

(** Run the direct checker symbolically. Computed subterms are replaced by
    equations proved with [vm_compute], and binds are introduced with explicit
    instances, so that both the run and the kernel check of the proof stay
    tractable. *)
Lemma hasdef_ret_eq_local {A} (a b : A) : a = b -> p_ret a ↦ b.
Proof. intros ->. apply hasdef_ret. Qed.
Ltac dbind :=
  lazymatch goal with
  | |- @direct_bind ?X ?Y ?p ?k ↦ ?v =>
      refine (@hasdef_bind (option X) (option Y) p
        (fun answer => match answer with Some x => k x | None => p_ret None end) v _ _ _)
  end.
Ltac pbind :=
  lazymatch goal with
  | |- @p_bind ?A ?B ?a ?f ↦ ?v => refine (@hasdef_bind A B a f v _ _ _)
  end.
Ltac vm_replace t :=
  let r := eval vm_compute in t in
  let E := fresh "E" in
  assert (E : t = r) by (vm_compute; reflexivity); rw E; clear E.
Ltac hs :=
  cbv beta iota zeta delta [Ast.isApp map option_map nth_error List.rev app eqb relevance_of_sort heads_name binder_relevance
    template_direct_infer template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_spine direct_product
    direct_lambda direct_let direct_apply direct_application direct_global_infer direct_global_checked_view direct_cast direct_sort direct_check direct_head
    direct_check_with direct_redex_head direct_product_view template_cumul_conv]; 
  lazymatch goal with
  | |- direct_global_application _ _ _ _ _ _ ↦ _ => 
      cbn [direct_global_application]; hs
  | |- context [@direct_signature_lookup ?ds ?sig ?ind] => 
      vm_replace (@direct_signature_lookup ds sig ind); hs
  | |- context [template_inductive ?ds ?ind] => 
      vm_replace (template_inductive ds ind); hs
  | |- context [template_constructor ?ds ?ind ?k] => 
      vm_replace (template_constructor ds ind k); hs
  | |- direct_arguments ?ds ?u ?Γ ?Δ ?subs ?inputs ↦ _ => 
      let telescope := eval vm_compute in Δ in
      change Δ with telescope;
      cbn [direct_arguments map fst snd TemplateBasicAst.decl_body TemplateBasicAst.decl_type]; hs
  | |- p_ret ?computed ↦ ?expected => 
      first [apply hasdef_ret_eq_local; vm_compute; reflexivity | apply hasdef_ret |
        let same := fresh "same" in
        assert (same : computed = expected) by heads_compute;
        rw same; apply hasdef_ret | fail 1 "RET" computed "VS" expected]
  | |- template_backend_run _ _ _ ↦ _ => 
      apply template_backend_graph_value;
      solve_partial_graph
  | |- template_split_run _ _ _ ↦ _ => 
      apply template_split_graph_value;
      solve_partial_graph
  | |- direct_bind _ _ ↦ _ => 
      dbind; [hs|cbv beta iota; hs]
  | |- direct_check_lambda _ _ _ _ _ _ _ _ _ ↦ _ => 
      unfold direct_check_lambda; dbind; [hs|cbv beta iota; hs]
  | |- p_bind _ _ ↦ _ => pbind; [hs|hs]
  | |- infer_template_backend_conversion _ _ _ _ _ ↦ _ => 
      unfold infer_template_backend_conversion, infer_template_conversion_with; hs
  | |- infer_template_conversion_split _ _ _ _ _ ↦ _ => 
      unfold infer_template_conversion_split, infer_template_conversion_with; hs
  | |- template_join_with _ _ _ _ ↦ _ => 
      unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cbn [template_join_step];
      repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); hs|]; cbv beta iota);
      cbn; constructor
  | |- (if ?g ?a ?b ?c then _ else _) ↦ _ =>
      is_var g; let E := fresh "E" in
      case E: (g a b c); rw ?E; apply hasdef_ret_eq_local; reflexivity
  | |- (if ?b then _ else _) ↦ _ => 
      vm_replace b; hs
  | |- context [TemplateDirectCheck.T.lift ?n ?k ?t] => 
      vm_replace (TemplateDirectCheck.T.lift n k t); cbv beta iota; hs
  | |- context [TemplateDirectCheck.T.subst ?n ?k ?t] => 
      vm_replace (TemplateDirectCheck.T.subst n k t); cbv beta iota; hs
  | |- context [direct_constructor_result ?a ?b ?c ?d ?e ?f] => 
      vm_replace (direct_constructor_result a b c d e f); cbv beta iota; hs
  | |- context [direct_constructor_head ?a ?b ?c ?d ?e] => 
      vm_replace (direct_constructor_head a b c d e); cbv beta iota delta [fst snd]; hs
  | |- context [template_sort_leq ?u ?a ?b] => 
      vm_replace (template_sort_leq u a b); cbv beta iota; hs
  | |- ?G =>  fail 1 "Unsupported execution goal:" G
  end.

Ltac recursive_exec :=
  unfold recursive_run;
  cbv beta iota zeta delta [template_direct_infer_terms direct_cast_view direct_recursive
    direct_recursive_types direct_recursive_bodies direct_recursive_definitions
    recursive_context recursive_identity recursive_reference recursive_bad_type recursive_bad_body
    recursive_signature_type template_fix_context TemplateBasicAst.map_def map mapi mapi_rec rev app
    TemplateBasicAst.dtype TemplateBasicAst.dbody TemplateBasicAst.dname TemplateBasicAst.rarg];
  hs.

(** One symbolic run per recursive kind, shared by the examples: the guard
    and the requested index stay abstract. *)
Lemma recursive_identity_fix_run guard n :
  recursive_run guard (Ast.tFix [recursive_identity] n) ↦
  (if guard false recursive_context [recursive_identity]
   then option_map TemplateBasicAst.dtype (nth_error [recursive_identity] n) else None).
Proof. recursive_exec. Qed.
