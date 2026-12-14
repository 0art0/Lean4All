(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List BinPos BinNat.
From Stdlib Require Import Relation_Operators.
From Stdlib Require Operators_Properties.
From Stdlib Require Import PrimInt63.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Common Require Import StringLit.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.Export Require TemplateContract.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNReadback TemplateLNContexts
  TemplateLNConversion TemplateLNInferenceComparison TemplateLNAtomicInference TemplateLNBinderInference TemplateConversion
  TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitInferred
  TemplateConversionTestFixtures TemplateConversionDeltaFreeWork TemplateConversionDeltaFreeTotality
  TemplateLNConstantCheck TemplateLNEnvironment
  TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateLNComplete
  TemplateLNKernelReadback TemplateLNKernelSubstitution TemplateLNKernelConversion
  TemplateLNKernelTyping.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateLNNatShortcut TemplateLNSameHeadShortcut.
From MetaRocq.SafeChecker Require Import TemplateConversionDirectTests.
From MetaRocq.SafeChecker Require TemplateDirectQuotTests.
From MetaRocq.SafeChecker Require TemplateDirectDeclarationTests.
From MetaRocq.SafeChecker Require Import TemplateDirectArityTests TemplateDirectInductive.
From Partial Require Import PFix.
From Partial Require Import Util Partial.
Import ListNotations.

Module R := TemplateLNReadback.
Module C := TemplateLNContexts.
Module V := TemplateLNConversion.
Module L := TemplateLN.
Module I := TemplateLNBinderInference.

Local Definition label := mkBindAnn nAnon Relevant.
Local Definition ty := Ast.tSort Sort.type0.
Local Definition identity := Ast.tLambda label ty (Ast.tRel 0).
Local Definition local_type := TemplateBasicAst.mkdecl label None ty.
Local Definition local_def := TemplateBasicAst.mkdecl label (Some (Ast.tRel 0)) ty.
Local Definition allow (_ : kername) : bool := true.

Example context_read_issues_names_in_dependency_order :
  option_map C.names (R.read_context [local_type; local_def; local_type]) =
    Some [3%positive; 2%positive; 1%positive].
Proof. reflexivity. Qed.

Example context_read_declines_dangling_declaration_type :
  R.read_context [TemplateBasicAst.mkdecl label None (Ast.tRel 0)] = None.
Proof. reflexivity. Qed.

Example compare_batch_beta_with_a_single_contraction :
  V.probe [] allow 2 [local_type] Sort.type1
    (Ast.mkApps (Ast.tLambda label ty identity) [Ast.tRel 0; Ast.tRel 0])
    (Ast.tRel 0) = Some true.
Proof. reflexivity. Qed.

Example compare_zeta_then_an_older_local_definition :
  V.probe [] allow 3 [local_type; local_def; local_type] Sort.type1
    (Ast.tLetIn label (Ast.tRel 1) ty (Ast.tRel 0)) (Ast.tRel 2) = Some true.
Proof. reflexivity. Qed.

Example proof_carrier_uses_the_reference_fallback :
  V.with_fallback [] allow 3 [local_type] Sort.sSProp
    (Ast.mkApps identity [Ast.tRel 0]) (Ast.tRel 0) (p_ret (Some false))
    ↦ Some false.
Proof. apply hasdef_ret. Qed.

Example exhausted_reduction_uses_the_reference_fallback :
  V.with_fallback [] allow 1 [local_type] Sort.type1
    (Ast.mkApps identity [Ast.tRel 0]) (Ast.tRel 0) (p_ret (Some true))
    ↦ Some true.
Proof. apply hasdef_ret. Qed.

Local Definition renamed_label := mkBindAnn (nNamed "renamed"%bs) Relevant.
Local Definition irrelevant_label := mkBindAnn (nNamed "renamed"%bs) Irrelevant.

Example comparison_accepts_renamed_binders_without_reduction :
  V.probe [] allow 0 [] Sort.type1 identity
    (Ast.tLambda renamed_label ty (Ast.tRel 0)) = Some true.
Proof. reflexivity. Qed.

Example comparison_does_not_erase_binder_relevance :
  V.probe [] allow 0 [] Sort.type1 identity
    (Ast.tLambda irrelevant_label ty (Ast.tRel 0)) = None.
Proof. reflexivity. Qed.

Example unrelated_residuals_decline :
  V.probe [] allow 3 [local_type] Sort.type1
    (Ast.tRel 0) (Ast.tSort Sort.type0) = None.
Proof. reflexivity. Qed.

Example positive_probe_can_return_without_forcing_the_fallback :
  V.with_fallback [] allow 2 [local_type] Sort.type1
    (Ast.mkApps identity [Ast.tRel 0]) (Ast.tRel 0) (p_ret (Some false))
    ↦ Some true.
Proof. apply hasdef_ret. Qed.

Local Definition local_identity := TemplateBasicAst.mkdecl label (Some identity)
  (Ast.tProd label ty ty).

Example comparison_exposes_a_local_definition_at_the_head :
  V.probe [] allow 3 [local_identity; local_type] Sort.type1
    (Ast.mkApps (Ast.tRel 0) [Ast.tRel 1]) (Ast.tRel 1) = Some true.
Proof. reflexivity. Qed.

Local Open Scope bs_scope.
Local Definition global_key : kername := (MPfile [], "ln_identity").
Local Definition global_identity relevance : Ast.Env.global_declarations :=
  [(global_key, Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := Ast.tProd label ty ty;
       Ast.Env.cst_body := Some identity;
       Ast.Env.cst_universes := Monomorphic_ctx;
       Ast.Env.cst_relevance := relevance;
       Ast.Env.cst_quot := None;
       Ast.Env.cst_height := 1;
       Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false |})].
Local Definition call_identity := Ast.mkApps (Ast.tConst global_key []) [Ast.tRel 0].

Module BetaSpineTests.
Module H := TemplateLNSameHeadShortcut.TemplateLNSameHeadShortcut.
Local Definition applied := Ast.tApp (Ast.tLambda label ty call_identity) [Ast.tRel 0].
Local Definition compare := H.same_head_compare (global_identity Relevant)
  template_exact_universes (fun _ _ => None) (fun _ _ => None) 4 [local_type; local_type].

Example compare_after_beta_on_either_side :
  compare applied call_identity = true /\ compare call_identity applied = true.
Proof. split; reflexivity. Qed.

Example matching_head_does_not_skip_arguments :
  compare applied (Ast.tApp (Ast.tConst global_key []) [Ast.tRel 1]) = false.
Proof. reflexivity. Qed.

Example different_arities_are_not_nominated :
  H.beta_pair applied (Ast.tApp (Ast.tConst global_key []) [Ast.tRel 0; Ast.tRel 1]) = None.
Proof. reflexivity. Qed.

Local Definition box body :=
  Ast.tApp (Ast.tConst (MPfile [], "apply") [])
    [Ast.tApp (Ast.tConst (MPfile [], "box") []) [Ast.tLambda label ty body]].

Example find_projected_function_in_either_orientation :
  H.projected_pair call_identity (box call_identity) = Some global_key /\
  H.projected_pair (box call_identity) call_identity = Some global_key /\
  H.projected_pair (box ty) call_identity = None.
Proof. repeat split; reflexivity. Qed.

Example proof_argument_uses_declared_relevance :
  H.proof_argument (global_identity Irrelevant) [] call_identity = true /\
  H.proof_argument (global_identity Relevant) [] call_identity = false /\
  H.proof_argument [] [] call_identity = false.
Proof. repeat split; reflexivity. Qed.

Local Definition wrap value := Ast.tApp (Ast.tConstruct (mkInd global_key 0) 0 []) [value].
Local Definition apply_id value := Ast.tApp (Ast.tConst global_key []) [value].
Local Definition compare_closed :=
  H.spine_compare (global_identity Relevant) template_exact_universes
    (H.quiet_evaluator (global_identity Relevant) template_exact_universes (fun _ => false) 8)
    (fun _ _ => None) 4 [].

Example compare_inside_closed_constructor :
  compare_closed (apply_id (wrap ty)) (wrap (apply_id ty)) = true /\
  compare_closed (wrap (apply_id ty)) (apply_id (wrap ty)) = true /\
  compare_closed (apply_id (wrap ty)) (wrap (apply_id identity)) = false /\
  H.constructor_pair (apply_id (wrap ty)) (wrap (Ast.tRel 0)) = false.
Proof. repeat split; reflexivity. Qed.

Module N := TemplateLNNatShortcut.TemplateLNNatShortcut.

Local Definition indexed_env family : Ast.Env.global_declarations :=
  [(global_key, Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := Ast.tProd label ty (Ast.tApp family [Ast.tRel 0]);
       Ast.Env.cst_body := None;
       Ast.Env.cst_universes := Monomorphic_ctx;
       Ast.Env.cst_relevance := Relevant;
       Ast.Env.cst_quot := None;
       Ast.Env.cst_height := 1;
       Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false |})].

Example nominate_matching_applications_with_indexed_result :
  N.shortcut_inductive_head (indexed_env (Ast.tInd (mkInd global_key 0) [])) global_key 1 = true /\
  N.shortcut_inductive_head (indexed_env (Ast.tConst global_key [])) global_key 1 = true /\
  N.shortcut_inductive_head (indexed_env (Ast.tRel 0)) global_key 1 = true /\
  N.shortcut_inductive_head (indexed_env (Ast.tConst global_key [])) global_key 2 = false.
Proof. repeat split; reflexivity. Qed.

Local Definition other_key : kername := (MPfile [], "ln_other").
Local Definition producer family := Ast.Env.ConstantDecl
  {| Ast.Env.cst_type := Ast.tProd label ty (Ast.tApp family [Ast.tRel 0]);
     Ast.Env.cst_body := Some identity;
     Ast.Env.cst_universes := Monomorphic_ctx;
     Ast.Env.cst_relevance := Relevant;
     Ast.Env.cst_quot := None;
     Ast.Env.cst_height := 1;
     Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false |}.
Local Definition producers family : Ast.Env.global_declarations :=
  [(global_key, producer (Ast.tInd (mkInd global_key 0) [])); (other_key, producer family)].
Local Definition same_result := producers (Ast.tInd (mkInd global_key 0) []).
Local Definition other_call i := Ast.tApp (Ast.tConst other_key []) [Ast.tRel i].
Local Definition compare_producers := H.family_compare same_result
  template_exact_universes (fun _ _ => None) 4 [local_type; local_type].

Example match_result_families_only_for_distinct_known_heads :
  H.common_family same_result call_identity (other_call 0) = Some global_key /\
  H.common_family same_result call_identity call_identity = None /\
  H.common_family (producers (Ast.tInd (mkInd global_key 1) []))
    call_identity (other_call 0) = None /\
  H.common_family [] call_identity (other_call 0) = None.
Proof. repeat split; reflexivity. Qed.

Example matching_families_still_require_conversion :
  compare_producers call_identity (other_call 0) = true /\
  compare_producers (other_call 0) call_identity = true /\
  compare_producers call_identity (other_call 1) = false.
Proof. repeat split; reflexivity. Qed.

Example guarded_spine_reduces_arguments_before_the_head :
  let env := global_identity Relevant in
  let cmp := H.guarded_spine_compare env template_exact_universes
    (fun _ _ => None) 4 [local_type; local_type] in
  cmp (apply_id call_identity) call_identity = true /\
  cmp (apply_id call_identity) (apply_id (Ast.tRel 1)) = false /\
  cmp (other_call 0) call_identity = false.
Proof. repeat split; reflexivity. Qed.

Example constant_result_is_a_candidate :
  N.shortcut_inductive_head (global_identity Relevant) global_key 1 = false /\
  N.shortcut_inductive_head
    [(global_key, Ast.Env.ConstantDecl
      {| Ast.Env.cst_type := Ast.tProd label ty (Ast.tConst other_key []);
         Ast.Env.cst_body := None; Ast.Env.cst_universes := Monomorphic_ctx;
         Ast.Env.cst_relevance := Relevant; Ast.Env.cst_quot := None;
         Ast.Env.cst_height := 1; Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false |})]
    global_key 1 = true.
Proof. split; reflexivity. Qed.

Local Definition signed := Ast.tInd (mkInd (MPfile [], "[""Int32""]@0") 0) [].
Local Definition operation carrier arg := Ast.tApp (Ast.tConst global_key []) [carrier; arg].

Example scalar_nominations_require_closed_operands :
  H.scalar_pair (operation signed ty) (apply_id ty) = Some global_key /\
  H.scalar_pair (apply_id ty) (operation signed ty) = Some global_key /\
  H.scalar_pair (operation signed ty) call_identity = None /\
  H.scalar_pair (operation ty ty) (apply_id ty) = None.
Proof. repeat split; reflexivity. Qed.

Local Definition under_lambda := H.lambda_with [] template_exact_universes
  (fun Γ t u => match Γ, t with [_], Ast.tRel 0 => Ast.isApp u | _, _ => false end) [].

Example lambda_comparison_checks_bodies_in_extended_context :
  under_lambda identity (Ast.tLambda label ty call_identity) = true /\
  under_lambda (Ast.tLambda label ty call_identity) identity = false /\
  under_lambda identity call_identity = false.
Proof. repeat split; reflexivity. Qed.

Local Definition bits := Ast.tInd (mkInd (MPfile [], "[""BitVec""]@0") 0) [].

Example open_native_pair_uses_declared_result :
  H.native_pair (indexed_env bits) call_identity call_identity = true /\
  H.native_pair (indexed_env bits) call_identity (Ast.tRel 0) = false /\
  H.native_pair (indexed_env signed) call_identity call_identity = false /\
  H.native_pair [] call_identity call_identity = false.
Proof. repeat split; reflexivity. Qed.

Local Definition guard_reply ev left right :=
  H.case_reply (global_identity Relevant) template_exact_universes ev
    (request_compare [] ty Sort.type1 left right).

Example case_guard_requires_a_successful_conversion :
  let ev := H.guarded_eval (global_identity Relevant) template_exact_universes (fun _ => false) 8 in
  guard_reply ev (apply_id ty) ty = Some true /\
  guard_reply ev (apply_id ty) identity = None /\
  guard_reply (fun _ _ => None) ty ty = Some true /\
  guard_reply (fun _ _ => None) (apply_id ty) ty = None.
Proof. repeat split; reflexivity. Qed.

Example grind_nomination_is_only_a_hint :
  let denotation := Ast.tApp (Ast.tConst (MPfile [], "[""Lean"",""Grind"",""denote""]@0") []) [ty] in
  H.grind_argument denotation = true /\
  H.grind_argument call_identity = false /\
  compare (apply_id denotation) (apply_id ty) = false.
Proof. repeat split; reflexivity. Qed.

Example case_guard_compares_both_parts_of_a_product :
  let ev := H.guarded_eval (global_identity Relevant) template_exact_universes (fun _ => false) 8 in
  let plain := Ast.tProd label ty ty in
  guard_reply ev plain (Ast.tProd label (apply_id ty) (apply_id ty)) = Some true /\
  guard_reply ev plain (Ast.tProd label identity ty) = None /\
  guard_reply ev plain (Ast.tProd label ty identity) = None.
Proof. repeat split; reflexivity. Qed.

Example decisions_request_guarded_evaluation :
  let rat := Ast.tInd (mkInd (MPfile [], "[""Rat""]@0") 0) [] in
  let decide carrier arg := Ast.tApp (Ast.tConst (MPfile [], "[""Decidable"",""decide""]@0") [])
    [Ast.tApp (Ast.tInd (mkInd global_key 0) []) [carrier; arg]] in
  N.decidable_call (decide rat ty) = true /\
  N.decidable_call (decide rat (Ast.tRel 0)) = true /\
  N.decidable_call (decide signed ty) = true.
Proof. repeat split; reflexivity. Qed.

Example shift_probe_requires_equal_operands :
  let shift x := Ast.tApp (Ast.tConst (MPfile [], "[""HShiftLeft"",""hShiftLeft""]@0") []) [x] in
  H.shift_application (shift ty) = true /\
  H.shift_application call_identity = false /\
  H.keep_shift (MPfile [], "[""BitVec"",""shiftLeft""]@0") = true /\
  compare (shift ty) (shift identity) = false.
Proof. repeat split; reflexivity. Qed.

Example remainder_probe_keeps_the_operation_but_checks_its_arguments :
  let modulus x := Ast.tApp (Ast.tConst (MPfile [], "[""HMod"",""hMod""]@0") []) [x] in
  H.remainder_application (modulus ty) = true /\
  H.keep_remainder (MPfile [], "[""Nat"",""mod""]@0") = true /\
  H.keep_remainder (MPfile [], "[""Nat"",""modCore""]@0") = false /\
  compare (modulus ty) call_identity = false.
Proof. repeat split; reflexivity. Qed.

Example getter_comparison_stops_at_the_selected_head :
  let at_head := H.compare_at_head (global_identity Relevant)
    template_exact_universes (fun _ _ => None) 4 [local_type; local_type] in
  at_head applied call_identity global_key = true /\
  at_head call_identity applied global_key = true /\
  at_head applied (Ast.tApp (Ast.tConst global_key []) [Ast.tRel 1]) global_key = false.
Proof. repeat split; reflexivity. Qed.

Example signed_word_nomination_needs_conversion :
  let key := (MPfile [], "[""Int32"",""minValue""]@0") in
  let minimum := Ast.tConst key [] in
  H.guarded_pair minimum call_identity = Some key /\
  H.guarded_pair call_identity minimum = Some global_key /\
  H.guarded_pair minimum minimum = None /\
  H.guarded_pair call_identity call_identity = None /\
  compare minimum call_identity = false.
Proof. repeat split; reflexivity. Qed.

Example range_conditional_is_a_hint_in_both_directions :
  let dep := (MPfile [], "[""dite""]@0") in
  let plain := (MPfile [], "[""ite""]@0") in
  let app k := Ast.tApp (Ast.tConst k []) [ty] in
  H.guarded_pair (app dep) (app plain) = Some dep /\
  H.guarded_pair (app plain) (app dep) = Some plain /\
  H.guarded_pair (app dep) call_identity = None /\
  compare (app dep) (app plain) = false.
Proof. repeat split; reflexivity. Qed.

Example append_cast_meets_at_bitwise_or :
  let app name := Ast.tApp (Ast.tConst (MPfile [], name) []) [Ast.tRel 0] in
  let append := app "[""HAppend"",""hAppend""]@0" in
  let cast := app "[""BitVec"",""cast""]@0" in
  let key := (MPfile [], "[""Nat"",""lor""]@0") in
  H.append_cast_head append cast = Some key /\
  H.append_cast_head cast append = Some key /\
  H.append_cast_head append append = None /\
  H.append_cast_head cast call_identity = None /\
  compare append cast = false.
Proof. repeat split; reflexivity. Qed.

Example unsigned_operands_still_require_conversion :
  let k := (MPfile [], "[""UInt8"",""toFin""]@0") in
  let word := Ast.tApp (Ast.tConst k []) [Ast.tRel 0] in
  H.guarded_pair word call_identity = Some k /\
  H.guarded_pair call_identity word = Some global_key /\
  compare word call_identity = false.
Proof. repeat split; reflexivity. Qed.

Example motive_domains_only_nominate_matching_inductives :
  let app k := Ast.tApp (Ast.tLambda label (Ast.tProd label (Ast.tInd (mkInd k 0) []) ty) ty)
    [Ast.tLambda label ty ty; Ast.tRel 0] in
  H.beta_pair (app global_key) (app global_key) = Some global_key /\
  H.beta_pair (app global_key) (app (MPfile [], "other")) = None /\
  H.beta_pair applied applied = None.
Proof. repeat split; reflexivity. Qed.

Example eta_probe_requires_evidence :
  let v := Ast.tRel 0 in
  H.eta_variable (Ast.tLambda label ty call_identity) v = true /\
  H.eta_variable v (Ast.tLambda label ty call_identity) = true /\
  H.eta_variable (wrap v) v = true /\
  H.eta_variable v (wrap v) = true /\
  H.eta_variable v v = false /\
  H.eta_compare [] template_exact_universes [] (wrap v) v = false /\
  H.eta_compare [] template_exact_universes [] v (wrap v) = false.
Proof. repeat split; reflexivity. Qed.

Example map_operators_are_only_hints :
  let k := (MPfile [], "[""Std"",""DHashMap"",""insert""]@0") in
  let op := Ast.tApp (Ast.tConst k []) [Ast.tRel 0] in
  H.guarded_pair op call_identity = Some k /\
  compare op call_identity = false /\
  H.field_compare [] template_exact_universes (fun _ _ _ => false)
    [] (wrap (Ast.tRel 0)) op = false.
Proof. repeat split; reflexivity. Qed.

Example defer_expensive_instance_projections :
  let app := fun name => Ast.tApp (Ast.tConst (MPfile [], name) []) [Ast.tRel 0] in
  N.shortcut_nominate [] (app "[""Dist"",""dist""]@0") call_identity = None /\
  N.shortcut_nominate [] call_identity (app "[""DFunLike"",""coe""]@0") = None /\
  N.prefer_kernel (app "[""Quot"",""lift""]@0") = true /\
  N.prefer_kernel (app "[""Dist"",""distance""]@0") = false.
Proof. repeat split; reflexivity. Qed.

Example local_constructor_comparisons_defer_only_matching_spines :
  let app x y := Ast.tApp (Ast.tConst global_key []) [x; y] in
  let v := Ast.tRel 0 in
  N.defer_local_comparison (app v ty) (app (wrap ty) ty) = true /\
  N.defer_local_comparison (app (wrap ty) ty) (app v ty) = true /\
  N.defer_local_comparison (app v ty) (app (wrap ty) v) = false /\
  N.defer_local_comparison (app v ty) call_identity = false.
Proof. repeat split; reflexivity. Qed.

Example guarded_operations_require_conversion :
  let app := fun name => Ast.tApp (Ast.tConst (MPfile [], name) []) [Ast.tRel 0] in
  let linear := app "[""Nat"",""Internal"",""Linear"",""Expr"",""denote_k""]@0" in
  let insert := app "[""Std"",""ExtDHashMap"",""insert""]@0" in
  H.linear_call linear = true /\ H.ext_hash_call insert = true /\
  H.keep_linear_operation (MPfile [], "[""Nat"",""sub""]@0") = true /\
  H.keep_linear_operation global_key = false /\
  H.keep_map_insert (MPfile [], "[""Std"",""DHashMap"",""Internal"",""Raw₀"",""insert""]@0") = true /\
  H.operation_compare [] template_exact_universes (fun _ _ => None) 4 [] linear call_identity = false /\
  H.operation_compare [] template_exact_universes (fun _ _ => None) 4 [] insert call_identity = false.
Proof. repeat split; reflexivity. Qed.

Example map_operations_nominate_without_guarded_arithmetic :
  let app := fun name => Ast.tApp (Ast.tConst (MPfile [], name) []) [Ast.tRel 0] in
  let bucket := app "[""Std"",""DHashMap"",""Internal"",""bucket"",""match_1""]@0" in
  let word := app "[""UInt32"",""toNat""]@0" in
  H.guarded_pair call_identity bucket = Some global_key /\
  N.guarded_arithmetic call_identity bucket = false /\
  N.guarded_arithmetic bucket call_identity = false /\
  N.guarded_arithmetic word call_identity = true.
Proof. repeat split; reflexivity. Qed.

Example signed_addition_nominates_both_orientations :
  let key := (MPfile [], "[""Int"",""add""]@0") in
  let negative := (MPfile [], "[""Int"",""negOfNat""]@0") in
  let sum := Ast.tApp (Ast.tConst key []) [Ast.tRel 0; Ast.tRel 1] in
  let numeral := Ast.tApp (Ast.tConst negative []) [Ast.tRel 0] in
  H.guarded_pair sum numeral = Some key /\
  H.guarded_pair numeral sum = Some negative /\
  H.guarded_pair numeral numeral = None /\
  compare sum numeral = false.
Proof. repeat split; reflexivity. Qed.

Example integer_linear_calls_still_require_conversion :
  let k := (MPfile [], "[""Int"",""Internal"",""Linear"",""Poly"",""denote'""]@0") in
  let app := Ast.tApp (Ast.tConst k []) [Ast.tRel 0] in
  H.guarded_pair app (wrap ty) = Some k /\
  H.guarded_pair (wrap ty) app = Some k /\
  H.guarded_pair (wrap ty) call_identity = None /\
  H.linear_call app = true /\ H.integer_operation k = true /\
  H.operation_compare [] template_exact_universes (fun _ _ => None) 4 [] app call_identity = false.
Proof. repeat split; reflexivity. Qed.

Example character_offsets_defer_only_matching_data :
  let app name args := Ast.tApp (Ast.tConst (MPfile [], name) []) args in
  let offset := app "[""HAdd"",""hAdd""]@0"
    [ty; ty; ty; ty; app "[""HSub"",""hSub""]@0" [ty; Ast.tRel 0]; ty] in
  let aux x h := app "[""Char"",""ofNatAux""]@0" [x; h] in
  let fin := mkInd (MPfile [], "[""Fin""]@0") 0 in
  let field n := Ast.tProj (mkProjection fin 1 n)
    (Ast.tApp (Ast.tConstruct fin 0 []) [ty; offset; ty]) in
  N.defer_character_offset (aux offset ty) (aux offset identity) = true /\
  N.defer_character_offset (aux offset ty) (aux ty ty) = false /\
  N.defer_character_offset (field 0) (field 0) = true /\
  N.defer_character_offset (field 0) (field 1) = false.
Proof. repeat split; reflexivity. Qed.

Example arithmetic_guards_for_character_bounds :
  let app name args := Ast.tApp (Ast.tConst (MPfile [], name) []) args in
  let sub x := app "[""HSub"",""hSub""]@0" [ty; x] in
  H.guarded_bound (app "[""Char"",""succ?""]@0" [ty]) = true /\
  H.guarded_bound (app "[""Std"",""Rxi"",""HasSize"",""size""]@0" [ty]) = true /\
  H.guarded_bound (sub (app "[""Int"",""Internal"",""Linear"",""Poly"",""denote'""]@0" [ty])) = true /\
  H.guarded_bound (sub ty) = false.
Proof. repeat split; reflexivity. Qed.

Example pending_byte_updates_use_matching_projections :
  let i := mkInd global_key 0 in
  let field n := Ast.tProj (mkProjection i 0 n)
    (Ast.tApp (Ast.tConst (MPfile [], "[""ByteArray"",""set!""]@0") []) [ty]) in
  N.shortcut_nominate_projection [] (field 0) (field 0) = Some (true, mkInd (MPfile [], "[""Nat""]@0") 0) /\
  N.shortcut_nominate_projection [] (field 0) (field 1) = None.
Proof. repeat split; reflexivity. Qed.

Example loop_branches_expose_before_revalidating_the_body :
  let big := TemplateBasicAst.mkdecl label None
    (TemplateLNKernelReadback.encode
      (Ast.tInd (mkInd (MPfile [], "[""Lean"",""Runtime"",""Big"",""BigNat""]@0") 0) [])) in
  let app name := Ast.tApp (Ast.tConst (MPfile [], name) []) [ty] in
  let pair := TemplateBasicAst.mkdecl label None
    (TemplateLNKernelReadback.encode
      (Ast.tApp (Ast.tInd (mkInd (MPfile [], "[""PSigma""]@0") 0) []) [ty; identity])) in
  N.defer_loop_branch [big; pair] (app "[""HAdd"",""hAdd""]@0") = true /\
  N.defer_loop_branch [pair; big] (app "[""HSub"",""hSub""]@0") = true /\
  N.defer_loop_branch [big] (app "[""HAdd"",""hAdd""]@0") = false /\
  N.defer_loop_branch [pair] (app "[""HSub"",""hSub""]@0") = false /\
  N.defer_loop_branch [big] (Ast.tApp identity [ty]) = true /\
  N.defer_loop_branch [big] (app "[""PSigma"",""casesOn""]@2") = true /\
  N.defer_loop_branch [big] (app "[""PSigma"",""fst""]@0") = false /\
  N.defer_loop_branch [] (Ast.tApp identity [ty]) = false /\
  N.defer_loop_branch [] (Ast.tApp identity
    [Ast.tApp (Ast.tConstruct (mkInd (MPfile [], "[""PSigma""]@0") 0) 0 []) [ty]]) = true.
Proof. repeat split; reflexivity. Qed.

Example sum_branches_require_a_visible_constructor :
  let k := (MPfile [], "[""PSum"",""casesOn""]@0") in
  let i := mkInd (MPfile [], "[""PSum""]@0") 0 in
  let cases x := Ast.tApp (Ast.tConst k []) [ty; ty; identity; x; identity; identity] in
  H.sum_branch
    (cases (Ast.tApp (Ast.tConstruct i 0 []) [ty; ty; Ast.tRel 0])) = Some k /\
  H.sum_branch (cases (Ast.tRel 0)) = None /\
  H.keep_sum_branch (MPfile [], "[""PSum"",""rec""]@0") = false /\
  H.keep_sum_branch (MPfile [], "[""Bind"",""bind""]@0") = true.
Proof. repeat split; reflexivity. Qed.

Example folded_matcher_arguments_expose_well_founded_parameters :
  let k := (MPfile [], "[""_private"",""example"",""match_1""]@0") in
  let param := (MPfile [], "[""wfParam""]@0") in
  let call x := Ast.tApp (Ast.tConst k []) [x] in
  let wrapped := Ast.tApp (Ast.tConst param []) [ty; Ast.tRel 0] in
  H.branch_pair (call wrapped) (call (Ast.tRel 0)) = Some k /\
  H.branch_pair (call (Ast.tRel 1)) (call (Ast.tRel 0)) = None /\
  H.keep_sum_branch param = false.
Proof. repeat split; reflexivity. Qed.

Example folded_identity_binds_require_matching_heads :
  let k := (MPfile [], "[""Bind"",""bind""]@0") in
  let call m := Ast.tApp (Ast.tConst k []) [Ast.tConst (MPfile [], m) []; identity] in
  let bind := call "[""Id""]@0" in
  H.branch_pair bind bind = Some k /\
  H.branch_pair bind identity = None /\
  H.identity_bind (call "[""IO""]@0") = false /\
  H.keep_bind_operation k = true.
Proof. repeat split; reflexivity. Qed.

Example integer_sum_contexts_use_nested_validation :
  let ind name := Ast.tInd (mkInd (MPfile [], name) 0) [] in
  let sum := Ast.tApp (Ast.tConst (MPfile [], "[""HAdd"",""hAdd""]@0") []) [Ast.tRel 0; Ast.tRel 1] in
  let entry name := TemplateBasicAst.mkdecl label None
    (Ast.tApp (ind "[""Eq""]@0") [ind name; sum; Ast.tRel 2]) in
  TemplateNatStagedContext.has_integer_sum [entry "[""Int""]@0"] = true /\
  TemplateNatStagedContext.has_integer_sum [entry "[""Nat""]@0"] = false.
Proof. repeat split; reflexivity. Qed.

Example products_compare_before_real_quotient_lifts :
  let carrier name := Ast.tInd (mkInd (MPfile [], name) 0) [] in
  let mul A := Ast.tApp (Ast.tConst (MPfile [], "[""HMul"",""hMul""]@0") []) [A] in
  let real := mul (carrier "[""Real""]@0") in
  let pointwise := mul (Ast.tApp (Ast.tLambda label ty (carrier "[""Rat""]@0")) [ty]) in
  N.real_product_pair real real = true /\
  N.real_product_pair pointwise pointwise = true /\
  N.real_product_pair real identity = false /\
  N.real_product_pair (mul (carrier "[""Nat""]@0")) real = false.
Proof. repeat split; reflexivity. Qed.

Example expose_scalar_tower_tensor_projections :
  let local_type t := TemplateBasicAst.mkdecl label None
    (TemplateLNKernelReadback.encode (Ast.tApp t [ty])) in
  let tower := local_type (Ast.tInd (mkInd (MPfile [], "[""IsScalarTower""]@0") 0) []) in
  let tensor := local_type (Ast.tConst (MPfile [], "[""TensorProduct""]@0") []) in
  N.defer_projection_context [tensor; tower] = true /\
  N.defer_projection_context [tensor] = false /\
  N.defer_projection_context [tower] = false.
Proof. repeat split; reflexivity. Qed.

Example expose_trim_and_equalizer_projections :
  let local_type t := TemplateBasicAst.mkdecl label None
    (TemplateLNKernelReadback.encode t) in
  let ind name := Ast.tApp (Ast.tInd (mkInd (MPfile [], name) 0) []) [ty] in
  let app name x := Ast.tApp (Ast.tConst (MPfile [], name) []) [x] in
  let measurable := local_type (app "[""Measurable""]@0" ty) in
  let smaller := local_type (app "[""LE"",""le""]@0" (ind "[""MeasurableSpace""]@0")) in
  let hom := local_type (ind "[""NormedAddGroupHom""]@0") in
  let action := local_type (ind "[""MulSemiringAction""]@0") in
  N.defer_projection_context [action] = true /\
  N.defer_projection_context [measurable; smaller] = true /\
  N.defer_projection_context [hom] = true /\
  N.defer_projection_context [measurable] = false /\
  N.defer_projection_context [smaller] = false.
Proof. repeat split; reflexivity. Qed.

Example defer_products_and_membership_for_finite_families_of_maps :
  let local_type name := TemplateBasicAst.mkdecl label None
    (TemplateLNKernelReadback.encode
      (Ast.tApp (Ast.tInd (mkInd (MPfile [], name) 0) []) [ty])) in
  let linear := local_type "[""ContinuousLinearMap""]@0" in
  let finite := local_type "[""Fintype""]@0" in
  let app name := Ast.tApp (Ast.tConst (MPfile [], name) []) [ty] in
  let mul := app "[""HMul"",""hMul""]@0" in
  let mem := app "[""Membership"",""mem""]@0" in
  N.finite_map_operation [linear; finite] mul = true /\
  N.finite_map_operation [finite; linear] mem = true /\
  N.finite_map_operation [linear] mem = false /\
  N.finite_map_operation [finite] mul = false /\
  N.finite_map_operation [linear; finite] (app "[""HAdd"",""hAdd""]@0") = false.
Proof. repeat split; reflexivity. Qed.

Example compare_matching_measure_restrictions :
  let k := (MPfile [], "[""MeasureTheory"",""Measure"",""restrict""]@0") in
  let call x := Ast.tApp (Ast.tConst k []) [ty; ty; ty; x] in
  H.folded_application (call ty) (call (Ast.tRel 0)) = true /\
  H.folded_application (call ty) ty = false /\
  H.folded_application ty (call ty) = false.
Proof. repeat split; reflexivity. Qed.

Example compare_series_bounds_before_unfolding :
  let k := (MPfile [], "[""Membership"",""mem""]@0") in
  let real := Ast.tInd (mkInd (MPfile [], "[""Real""]@0") 0) [] in
  let set := Ast.tInd (mkInd (MPfile [], "[""Set""]@0") 0) [] in
  let uniform := Ast.tApp (Ast.tConst (MPfile [], "[""UniformOnFun""]@0") []) [ty] in
  let bound := Ast.tApp (Ast.tConst (MPfile [], "[""upperBounds""]@0") []) [ty] in
  let call x s := Ast.tApp (Ast.tConst k []) [x; Ast.tApp set [x]; ty; s; ty] in
  H.real_bound (call real bound) = true /\
  H.real_bound (call real ty) = false /\
  H.uniform_collection (call uniform ty) = true /\
  H.uniform_collection (call real bound) = false.
Proof. repeat split; reflexivity. Qed.

Example compare_rational_inequalities_before_expansion :
  let app name x := Ast.tApp (Ast.tConst (MPfile [], name) []) [x; ty] in
  let lt := app "[""Rat"",""blt""]@0" in
  H.folded_application (lt ty) (lt identity) = true /\
  H.folded_application (lt ty) (app "[""Rat"",""ble""]@0" ty) = false /\
  H.folded_application (lt ty) ty = false.
Proof. repeat split; reflexivity. Qed.

Example preserve_eigenbasis_under_coercions :
  let app name := Ast.tApp (Ast.tConst (MPfile [], name) []) [ty] in
  let forget := app "[""WithLp"",""ofLp""]@0" in
  let coe := app "[""Equiv"",""toFun""]@0" in
  let mul := app "[""Matrix"",""mulVec""]@0" in
  H.euclidean_coercion forget mul = true /\
  H.euclidean_coercion forget (app "[""HSMul"",""hSMul""]@0") = true /\
  H.euclidean_coercion coe forget = true /\
  H.euclidean_coercion coe mul = false /\
  H.euclidean_coercion mul forget = false /\
  H.euclidean_coercion forget ty = false.
Proof. repeat split; reflexivity. Qed.

Example compare_coerced_euclidean_maps :
  let k := (MPfile [], "[""DFunLike"",""coe""]@0") in
  let map := Ast.tInd (mkInd (MPfile [], "[""LinearMap""]@0") 0) [] in
  let equiv := Ast.tInd (mkInd (MPfile [], "[""Equiv""]@0") 0) [] in
  let space := Ast.tApp (Ast.tConst (MPfile [], "[""EuclideanSpace""]@0") []) [ty; ty] in
  let call h args := Ast.tApp (Ast.tConst k []) [Ast.tApp h args] in
  let basis := Ast.tInd (mkInd (MPfile [], "[""OrthonormalBasis""]@0") 0) [] in
  let index := Ast.tApp (Ast.tInd (mkInd (MPfile [], "[""Subtype""]@0") 0) []) [ty; identity] in
  let sub := Ast.tApp (Ast.tConst (MPfile [], "[""EuclideanSpace""]@0") []) [ty; index] in
  H.euclidean_basis (call basis [ty; ty; ty; space]) = true /\
  H.euclidean_basis (call basis [ty; ty; ty; index]) = false /\
  H.euclidean_map (call equiv [space; sub]) = false /\
  H.euclidean_map (call map [ty; ty; ty; ty; ty; sub; space]) = false /\
  H.euclidean_map (call equiv [space; space]) = true /\
  H.euclidean_map (call map [ty; ty; ty; ty; ty; space; space]) = true /\
  H.euclidean_map (call equiv [space; ty]) = false /\
  H.euclidean_map (call map [space; space]) = false.
Proof. repeat split; reflexivity. Qed.

Example compare_additive_maps_into_tensor_products :
  let k := (MPfile [], "[""DFunLike"",""coe""]@0") in
  let hom := Ast.tInd (mkInd (MPfile [], "[""AddMonoidHom""]@0") 0) [] in
  let call x := Ast.tApp (Ast.tConst k []) [Ast.tApp hom [ty; x]] in
  let tensor := Ast.tApp (Ast.tConst (MPfile [], "[""TensorProduct""]@0") []) [ty] in
  H.tensor_hom_application (call tensor) = true /\
  H.tensor_hom_application (call ty) = false.
Proof. split; reflexivity. Qed.

Example defer_only_two_large_beta_spines :
  let app n := Ast.tApp identity (List.repeat identity n) in
  N.defer_large_beta (app 16) (app 24) = true /\
  N.defer_large_beta (app 16) (app 15) = false /\
  N.defer_large_beta (Ast.tApp identity (List.repeat ty 16)) (app 16) = false.
Proof. repeat split; reflexivity. Qed.

Example folded_measure_and_tensor_calls :
  let k := (MPfile [], "[""DFunLike"",""coe""]@0") in
  let l := (MPfile [], "[""Polynomial"",""map""]@0") in
  let measure := Ast.tApp (Ast.tInd (mkInd (MPfile [], "[""MeasureTheory"",""Measure""]@0") 0) []) [ty] in
  let tensor := Ast.tApp (Ast.tConst (MPfile [], "[""TensorProduct""]@0") []) [ty] in
  let map x := Ast.tApp (Ast.tConst l []) [ty; x] in
  H.measure_application (Ast.tApp (Ast.tConst k []) [measure]) = true /\
  H.measure_application (Ast.tApp (Ast.tConst k []) [tensor]) = false /\
  H.branch_pair (map tensor) (map tensor) = Some l /\
  H.tensor_operation (map ty) (map ty) = false.
Proof. repeat split; reflexivity. Qed.

Example compare_matching_eigenvalues_and_measurability :
  let k := (MPfile [], "[""Module"",""End"",""Eigenvalues"",""val""]@0") in
  let l := (MPfile [], "[""MeasureTheory"",""AEStronglyMeasurable""]@0") in
  let call c x := Ast.tApp (Ast.tConst c []) [x] in
  H.branch_pair (call k ty) (call k (Ast.tRel 0)) = Some k /\
  H.branch_pair (call l ty) (call l (Ast.tRel 0)) = Some l /\
  H.matching_calls H.eigenvalue_name (call k ty) (call l ty) = false.
Proof. repeat split; reflexivity. Qed.

Example compare_dyadic_numerals_by_fields :
  let n := Ast.tApp (Ast.tConst (MPfile [], "[""OfNat"",""ofNat""]@0") []) [ty] in
  let convert x := Ast.tApp (Ast.tConst (MPfile [], "[""Dyadic"",""toRat""]@0") []) [x] in
  H.dyadic_numeral (convert n) n = true /\
  H.dyadic_numeral (convert ty) n = false.
Proof. split; reflexivity. Qed.

Example conditional_comparison_checks_the_discriminant :
  let k := (MPfile [], "[""ite""]@0") in
  let c := Ast.tConst k [] in
  let eq := Ast.tInd (mkInd (MPfile [], "[""Eq""]@0") 0) [] in
  let cond x := Ast.tApp c [ty; Ast.tApp eq [x; ty; ty]; ty; ty; ty] in
  let norm := cond (Ast.tConst (MPfile [], "[""ENNReal""]@0") []) in
  let byte := Ast.tApp c [Ast.tInd (mkInd (MPfile [], "[""ByteArray"",""Internal"",""FirstByte""]@0") 0) []] in
  let parse := Ast.tApp (Ast.tConst (MPfile [], "[""ByteArray"",""Internal"",""parseFirstByte""]@0") []) [ty] in
  H.exponent_branch norm norm = true /\
  H.exponent_branch (cond ty) norm = false /\
  H.branch_pair norm norm = Some k /\
  H.branch_pair byte parse = Some k /\
  H.byte_branch byte norm = false.
Proof. repeat split; reflexivity. Qed.

Example radius_comparisons_keep_the_outer_call :
  let k := (MPfile [], "[""FormalMultilinearSeries"",""radius""]@0") in
  let radius x := Ast.tApp (Ast.tConst k []) [x] in
  let map := Ast.tApp (Ast.tConst (MPfile [], "[""LinearIsometry"",""toContinuousLinearMap""]@0") []) [ty] in
  H.radius_pair (radius map) (radius (Ast.tRel 0)) = true /\
  H.branch_pair (radius map) (radius (Ast.tRel 0)) = Some k /\
  H.radius_pair (radius map) map = false /\
  H.coercion_pair map (Ast.tRel 0) = true /\
  H.coercion_pair (radius map) (Ast.tRel 0) = false.
Proof. repeat split; reflexivity. Qed.

Example syntax_branch_requires_constructor :
  let k := (MPfile [], "[""_private"",""example"",""_sparseCasesOn_3""]@0") in
  let i := mkInd (MPfile [], "[""Lean"",""Syntax""]@0") 0 in
  let call x := Ast.tApp (Ast.tConst k []) [identity; x] in
  H.syntax_branch (call (Ast.tApp (Ast.tConstruct i 0 []) [ty])) = Some k /\
  H.syntax_branch (call (Ast.tRel 0)) = None.
Proof. repeat split; reflexivity. Qed.

Example expose_pair_indexed_branches :
  let pair index := TemplateBasicAst.mkdecl label None
    (TemplateLNKernelReadback.encode
      (Ast.tApp (Ast.tInd (mkInd (MPfile [], "[""PSigma""]@0") 0) [])
        [Ast.tInd (mkInd (MPfile [], index) 0) []; identity])) in
  N.defer_loop_branch [pair "[""USize""]@0"] (Ast.tApp identity [ty]) = true /\
  N.defer_loop_branch [pair "[""Lean"",""Name""]@0"] (Ast.tApp identity [ty]) = true /\
  N.defer_loop_branch [pair "[""Nat""]@0"] (Ast.tApp identity [ty]) = false.
Proof. repeat split; reflexivity. Qed.

Example arithmetic_fields_are_nominated_only_in_machine_contexts :
  let poly := mkInd (MPfile [], "[""Int"",""Internal"",""Linear"",""Poly""]@0") 0 in
  let word := mkInd (MPfile [], "[""USize""]@0") 0 in
  let local_word := TemplateBasicAst.mkdecl label None (Ast.tInd word []) in
  let data := Ast.tApp (Ast.tConstruct poly 0 []) [ty] in
  let probe := TemplateNatArithmeticIslands.islands_probe_family in
  probe [local_word] data ty = Some poly /\
  probe [local_word] ty data = Some poly /\
  probe [local_word] data data = None /\
  probe [] data ty = None /\
  TemplateNatArithmeticIslands.islands_word_fields word = false.
Proof. repeat split; reflexivity. Qed.

Example bounded_decision_enlarges_only_the_guarded_search :
  let decision d := Ast.tApp (Ast.tConst (MPfile [], "[""Decidable"",""decide""]@0") [])
    [ty; Ast.tApp (Ast.tConst (MPfile [], d) []) [ty]] in
  N.bounded_decision (decision "[""Nat"",""decidableBallLT""]@0") = true /\
  N.bounded_decision (decision "[""Nat"",""decLe""]@0") = false /\
  N.bounded_decision call_identity = false.
Proof. repeat split; reflexivity. Qed.

Example word_loop_compares_local_conditionals_before_delta :
  let branch := (MPfile [], "[""dite""]@0") in
  let project := (MPfile [], "[""UInt64"",""toNat""]@0") in
  let local_branch name := Ast.tLetIn label
    (Ast.tApp (Ast.tConst branch []) [Ast.tInd (mkInd (MPfile [], name) 0) []])
    ty (Ast.tRel 0) in
  let applied := Ast.tApp identity [ty] in
  H.word_pair applied (local_branch "[""UInt64""]@0") = Some branch /\
  H.word_pair (local_branch "[""Nat""]@0") applied = None /\
  H.word_pair (Ast.tApp (Ast.tConst project []) [ty]) applied = Some project /\
  H.word_pair call_identity applied = None.
Proof. repeat split; reflexivity. Qed.

Example word_chunk_preserves_the_existing_folding_policy :
  H.keep_word_chunk (fun _ => false) (MPfile [], "[""UInt64"",""powModChunk""]@0") = true /\
  H.keep_word_chunk (fun _ => false) (MPfile [], "[""UInt64"",""mulMod""]@0") = false /\
  H.keep_word_chunk (fun _ => true) global_key = true.
Proof. repeat split; reflexivity. Qed.

Example compare_matching_big_integer_projections_before_unfolding :
  let app name x := Ast.tApp (Ast.tConst (MPfile [], name) []) [x] in
  let size := app "[""Lean"",""Runtime"",""Big"",""BigNat"",""n""]@0" in
  let loop := app "[""Lean"",""Runtime"",""Big"",""mul1Loop""]@0" ty in
  H.compare_folded_fields (size loop) (size (Ast.tRel 0)) = true /\
  H.compare_folded_fields (size loop) loop = false /\
  H.compare_folded_fields call_identity call_identity = false.
Proof. repeat split; reflexivity. Qed.

Example projection_probe_preserves_computations_on_fields :
  H.keep_projection_operation (MPfile [], "[""wfParam""]@1") = false /\
  H.keep_projection_operation (MPfile [], "[""PSigma"",""snd""]@0") = false /\
  H.keep_projection_operation (MPfile [], "[""Hashable"",""hash""]@0") = true /\
  H.keep_projection_operation (MPfile [], "[""PSigma"",""casesOn""]@0") = true.
Proof. repeat split; reflexivity. Qed.

Example open_subtraction_uses_lazy_conversion_on_both_sides :
  let app name args := Ast.tApp (Ast.tConst (MPfile [], name) []) args in
  let sub x := app "[""HSub"",""hSub""]@0" [ty; ty; ty; ty; x; ty] in
  let field x := app "[""Fin"",""val""]@0" [ty; Ast.tApp (Ast.tConstruct (mkInd global_key 0) 0 []) [ty; x; ty]] in
  let defer x := TemplateNatContextStage.arithmetic_subtraction_field
    (split_local (request_whnf [local_type] x)) in
  defer (sub (Ast.tRel 0)) = true /\ defer (field (sub (Ast.tRel 0))) = true /\
  defer (sub ty) = false /\ defer (field (Ast.tRel 0)) = false.
Proof. repeat split; reflexivity. Qed.

Example projection_probe_does_not_identify_distinct_fields :
  let field n := Ast.tProj (mkProjection (mkInd global_key 0) 0 0) (wrap (Ast.tRel n)) in
  H.projection_compare [] template_exact_universes (fun _ _ => None) 4
    [local_type; local_type] (field 0) (field 1) = false.
Proof. reflexivity. Qed.

Example matrix_context_defers_instance_comparison :
  let local_matrix name := TemplateBasicAst.mkdecl label None
    (TemplateLNKernelReadback.encode
      (Ast.tApp (Ast.tConst (MPfile [], name) []) [ty; ty; ty])) in
  N.algebraic_context [local_matrix "[""Matrix""]@0"] = true /\
  N.algebraic_context [local_matrix "[""Matrix"",""rank""]@0"] = false /\
  N.algebraic_context [] = false.
Proof. repeat split; reflexivity. Qed.

Example algebraic_context_declines_instance_revalidation :
  let local_class name := TemplateBasicAst.mkdecl label None
    (TemplateLNKernelReadback.encode
      (Ast.tApp (Ast.tInd (mkInd (MPfile [], name) 0) []) [ty])) in
  let group := [local_class "[""NormedAddCommGroup""]@0"] in
  let inner := Ast.tApp (Ast.tConst (MPfile [], "[""Inner"",""inner""]@0") []) [ty] in
  let app name xs := Ast.tApp (Ast.tConst (MPfile [], name) []) xs in
  let lt x := app "[""LT"",""lt""]@0" [ty; ty; x; ty] in
  let val x := app "[""Subtype"",""val""]@0" [ty; ty; x] in
  let norm x := val (app "[""NNNorm"",""nnNorm""]@0" [ty; ty; x]) in
  let measure := local_class "[""MeasurableSpace""]@0" :: group in
  N.defer_algebraic_comparison group (lt (norm ty)) (lt (norm call_identity)) = false /\
  N.defer_algebraic_comparison group (norm ty) (norm call_identity) = false /\
  N.defer_algebraic_comparison group (lt ty) (lt call_identity) = true /\
  N.defer_algebraic_comparison group (val ty) (val call_identity) = true /\
  N.defer_algebraic_comparison measure (lt ty) (lt call_identity) = false /\
  N.defer_algebraic_comparison measure (val ty) (val call_identity) = true /\
  N.defer_algebraic_comparison measure (lt ty) (val ty) = true /\
  compare (norm ty) (norm call_identity) = false /\
  let member name x := app "[""Membership"",""mem""]@0"
    [ty; Ast.tApp (Ast.tInd (mkInd (MPfile [], name) 0) []) [ty]; ty; ty; x] in
  let mem := member "[""Set""]@0" in
  N.defer_algebraic_comparison measure (mem ty) (mem call_identity) = false /\
  N.defer_algebraic_comparison group (mem ty) (mem call_identity) = true /\
  N.defer_algebraic_comparison measure (mem ty) (member "[""List""]@0" ty) = true /\
  compare (mem ty) (mem call_identity) = false /\
  let bound name x := app "[""LE"",""le""]@0"
    [Ast.tInd (mkInd (MPfile [], "[""Real""]@0") 0) []; ty;
     app "[""Norm"",""norm""]@0" [app name [ty]; ty; x]; ty] in
  let lp := bound "[""PiLp""]@0" ty in
  let euclidean := bound "[""EuclideanSpace""]@0" call_identity in
  let other := bound "[""Other""]@0" ty in
  N.defer_algebraic_comparison group lp euclidean = false /\
  N.defer_algebraic_comparison group euclidean lp = false /\
  N.defer_algebraic_comparison group lp other = true /\
  N.defer_algebraic_comparison group other other = true /\
  compare lp euclidean = false /\
  let bounds := app "[""upperBounds""]@0" [ty; ty; ty] in
  N.comparison_depth (mem bounds) ty = 12 /\
  N.comparison_depth ty (app "[""InfSet"",""sInf""]@0" [ty]) = 12 /\
  N.comparison_depth (mem ty) ty = N.shortcut_same_head_depth /\
  compare bounds ty = false /\
  let sum name x := app "[""HAdd"",""hAdd""]@0" [app name [ty]; x] in
  let add := sum "[""Polynomial""]@0" in
  let count name := app "[""Multiset"",""card""]@0" [ty; app name [ty]] in
  let roots := count "[""Polynomial"",""roots""]@0" in
  let aroots := count "[""Polynomial"",""aroots""]@0" in
  N.defer_algebraic_comparison group (add ty) (add call_identity) = false /\
  N.defer_algebraic_comparison group (add ty) (sum "[""Other""]@0" ty) = true /\
  N.defer_algebraic_comparison group roots aroots = false /\
  N.defer_algebraic_comparison group aroots (count "[""Other""]@0") = true /\
  N.defer_algebraic_comparison group roots (add ty) = true /\
  compare roots aroots = false /\
  compare (add ty) (add call_identity) = false /\
  let integral x := app "[""MeasureTheory"",""integral""]@0" [ty; x] in
  N.defer_algebraic_comparison group (integral ty) (integral call_identity) = false /\
  N.defer_algebraic_comparison group (integral ty) ty = true /\
  N.defer_algebraic_comparison group (integral ty) (app "[""intervalIntegral""]@0" [ty]) = true /\
  compare (integral ty) (integral call_identity) = false /\
  let finite x := app "[""MeasureTheory"",""HasFiniteIntegral""]@0" [ty; x] in
  N.defer_algebraic_comparison group (finite ty) (finite call_identity) = false /\
  N.defer_algebraic_comparison group (integral ty) (finite ty) = true /\
  N.defer_algebraic_comparison group (finite ty) (integral ty) = true /\
  compare (finite ty) (finite call_identity) = false /\
  let product name x := Ast.tApp (Ast.tConst (MPfile [], "[""HMul"",""hMul""]@0") [])
    [Ast.tInd (mkInd (MPfile [], name) 0) []; x] in
  let mul := product "[""Complex""]@0" in
  N.defer_algebraic_comparison group (mul ty) (mul call_identity) = false /\
  N.defer_algebraic_comparison group (mul ty) (product "[""Real""]@0" ty) = true /\
  N.defer_algebraic_comparison group call_identity (mul ty) = true /\
  compare (mul ty) (mul call_identity) = false /\
  N.defer_algebraic_comparison [local_class "[""Algebra""]@0"] call_identity ty = true /\
  N.defer_algebraic_comparison [local_class "[""RCLike""]@0"] call_identity ty = true /\
  N.algebraic_context [local_class "[""CommSemiring""]@0"] = true /\
  (let value := Ast.tConstruct (mkInd (MPfile [], "[""Bool""]@0") 0) 0 [] in
   N.defer_algebraic_comparison group call_identity value = false /\
   N.defer_algebraic_comparison group value call_identity = false) /\
  N.defer_algebraic_comparison group call_identity ty = true /\
  N.defer_algebraic_comparison group inner ty = false /\
  N.algebraic_context [local_class "[""Fin""]@0"] = false.
Proof. repeat split; reflexivity. Qed.

Example keep_product_and_power_spine_operations :
  H.keep_spine_operation (MPfile [], "[""Multiset"",""prod""]@0") = true /\
  H.keep_spine_operation (MPfile [], "[""npowRec""]@0") = true /\
  H.keep_spine_operation (MPfile [], "[""HPow"",""hPow""]@0") = false.
Proof. repeat split; reflexivity. Qed.

Example recursor_nomination_uses_parent_carrier :
  let parent := MPfile ["LeanDirect"] in
  let recursor suffix :=
    Ast.tApp (Ast.tConst (MPdot parent suffix, "[""Bool"",""rec""]@0") []) [Ast.tRel 0] in
  N.shortcut_nominate [] (recursor "Rec") call_identity =
    Some (true, mkInd (parent, "[""Nat""]@0") 0) /\
  N.shortcut_nominate [] (recursor "Other") call_identity =
    Some (true, mkInd (MPdot parent "Other", "[""Nat""]@0") 0) /\
  compare (recursor "Rec") call_identity = false.
Proof. repeat split; reflexivity. Qed.

End BetaSpineTests.

Example comparison_exposes_a_global_definition_at_the_head :
  V.probe (global_identity Relevant) allow 3 [local_type] Sort.type1
    call_identity (Ast.tRel 0) = Some true.
Proof. reflexivity. Qed.

Example comparison_preserves_the_supplied_unfolding_policy :
  V.probe (global_identity Relevant) (fun _ => false) 3 [local_type] Sort.type1
    call_identity (Ast.tRel 0) = None.
Proof. reflexivity. Qed.

Example comparison_does_not_unfold_irrelevant_declarations :
  V.probe (global_identity Irrelevant) allow 3 [local_type] Sort.type1
    call_identity (Ast.tRel 0) = None.
Proof. reflexivity. Qed.


(** Only the join's reference calls cross guards. The final comparison
    reduces through the actual LN probe at the inferred carrier. *)
Ltac ln_fixture_split :=
  apply template_split_graph_value; solve_partial_graph.

Ltac ln_fixture_join_returns :=
  cbn [template_join_step];
  repeat (eapply orec_returns_bind;
    [refine (TemplateConversionTwoContextsInferredTotal.o_lift_returns _ _ _ _);
     ln_fixture_split|]; cbv beta iota);
  first [constructor
        | eapply returns_call;
          [unfold graph; apply orec_returns_graph; ln_fixture_join_returns
          | cbn; constructor]].

Ltac ln_fixture_join :=
  unfold template_join_with;
  refine (proj1 (computational_pfix_graph_iff _ _ _) _);
  unfold graph; apply orec_returns_graph; ln_fixture_join_returns.

Local Definition proof_context :=
  let proof := TemplateBasicAst.mkdecl irrelevant_label None (Ast.tRel 0) in
  TemplateBasicAst.mkdecl irrelevant_label None (Ast.tRel 1) ::
  proof :: [TemplateBasicAst.mkdecl label None (Ast.tSort Sort.sSProp)].

Local Definition ln_fixture_run declarations
    (decline : Sort.t -> Ast.term -> Ast.term -> bool) (q : template_split_request)
    : partial (template_split_response q) :=
  match q as request return partial (template_split_response request) with
  | split_compare Γ A s Δ B r t u =>
      if decline s t u then p_ret (Some false)
      else template_split_run declarations template_exact_universes
        (split_compare Γ A s Δ B r t u)
  | split_local req => template_split_run declarations template_exact_universes (split_local req)
  | split_neutral Γ Δ t u => template_split_run declarations template_exact_universes (split_neutral Γ Δ t u)
  end.

Example inferred_comparison_accepts_distinct_proofs_at_a_common_carrier :
  TemplateLNInferenceComparison.infer [] allow 3
    (ln_fixture_run [] (fun sort _ _ => Sort.is_sprop sort)) proof_context (Ast.tRel 0) (Ast.tRel 1) ↦ Some true.
Proof.
  unfold TemplateLNInferenceComparison.infer,
    TemplateLNInferenceComparison.infer_using,
    ln_fixture_run, proof_context.
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  apply hasdef_ret.
Qed.


Local Definition eta_context :=
  [TemplateBasicAst.mkdecl label None (Ast.tProd label ty ty)].

Example inferred_comparison_accepts_function_eta_at_a_product :
  TemplateLNInferenceComparison.infer [] allow 0
    (ln_fixture_run [] (fun _ t u => xorb (Ast.isLambda t) (Ast.isLambda u))) eta_context
    (Ast.tLambda label ty (Ast.mkApps (Ast.tRel 1) [Ast.tRel 0])) (Ast.tRel 0) ↦ Some true.
Proof.
  unfold TemplateLNInferenceComparison.infer, TemplateLNInferenceComparison.infer_using,
    ln_fixture_run, eta_context.
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  apply hasdef_ret.
Qed.

Local Definition unit_eta_type := Ast.tInd direct_wrapper [].
Local Definition unit_eta_env :=
  [(direct_wrapper.(inductive_mind), Ast.Env.InductiveDecl
    (direct_block BiFinite (direct_ind_body "Unit"%bs Sort.type0 Relevant
      [direct_ctor "unit"%bs (Ast.tRel 0) 0] [])))].
Local Definition unit_eta_context :=
  [Ast.Env.vass label unit_eta_type; Ast.Env.vass label unit_eta_type].

Example inferred_comparison_accepts_distinct_locals_at_a_unit_record :
  TemplateLNInferenceComparison.infer unit_eta_env allow 0
    (ln_fixture_run unit_eta_env
      (fun _ t u => match t, u with Ast.tRel _, Ast.tRel _ => true | _, _ => false end))
    unit_eta_context (Ast.tRel 0) (Ast.tRel 1) ↦ Some true.
Proof.
  unfold TemplateLNInferenceComparison.infer, TemplateLNInferenceComparison.infer_using,
    ln_fixture_run, unit_eta_context.
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  apply hasdef_ret.
Qed.

Example record_eta_declines_a_type_with_two_constructors :
  TemplateLNInferenceComparison.record_eta_fields direct_env direct_B direct_true direct_false =
  false.
Proof. reflexivity. Qed.

Local Definition parameterized_eta_type := direct_parameterized_type direct_B.
Local Definition parameterized_eta_context :=
  [Ast.Env.vass label parameterized_eta_type].
Local Definition parameterized_eta_expansion :=
  direct_parameterized_box direct_B (Ast.tProj direct_parameterized_projection (Ast.tRel 0)).

Example inferred_comparison_accepts_parameterized_record_eta :
  TemplateLNInferenceComparison.infer direct_parameterized_env allow 0
    (ln_fixture_run direct_parameterized_env
      (fun _ t u => match t, u with Ast.tRel _, Ast.tApp _ _ => true | _, _ => false end))
    parameterized_eta_context (Ast.tRel 0) parameterized_eta_expansion ↦ Some true.
Proof.
  unfold TemplateLNInferenceComparison.infer, TemplateLNInferenceComparison.infer_using,
    ln_fixture_run, parameterized_eta_context, parameterized_eta_type, parameterized_eta_expansion.
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  apply hasdef_ret.
Qed.

Example record_eta_declines_distinct_fields :
  TemplateLNInferenceComparison.record_eta_fields direct_parameterized_env
    parameterized_eta_type (direct_parameterized_box direct_B direct_true)
    (direct_parameterized_box direct_B direct_false) = false.
Proof. reflexivity. Qed.

Example inferred_comparison_accepts_a_global_beta_redex :
  TemplateLNInferenceComparison.infer_completed (global_identity Relevant)
    template_exact_universes allow 3 [local_type] call_identity (Ast.tRel 0)
    ↦ Some true.
Proof.
  unfold TemplateLNInferenceComparison.infer_completed, TemplateLNInferenceComparison.infer,
    TemplateLNInferenceComparison.infer_using.
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  apply hasdef_ret.
Qed.


Example inferred_comparison_uses_reference_for_distinct_residuals :
  TemplateLNInferenceComparison.infer_completed [] template_exact_universes
    allow 3 [local_type; local_type] (Ast.tRel 0) (Ast.tRel 1) ↦ Some false.
Proof.
  unfold TemplateLNInferenceComparison.infer_completed, TemplateLNInferenceComparison.infer,
    TemplateLNInferenceComparison.infer_using.
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  ln_fixture_split.
Qed.

Example comparison_recovers_spines_created_by_substitution :
  V.probe [] allow 5 [local_type] Sort.type1
    (Ast.mkApps (Ast.tLambda label ty (Ast.mkApps (Ast.tRel 0) [Ast.tRel 1]))
      [Ast.mkApps identity [identity]])
    (Ast.tRel 0) = Some true.
Proof. reflexivity. Qed.

Example atomic_inference_lifts_an_older_dependent_type :
  TemplateLNAtomicInference.infer_template [] (fun _ => true) (fun _ _ => true)
    [local_type; TemplateBasicAst.mkdecl label None (Ast.tRel 0); local_type]
    (Ast.tRel 1) = Some (Ast.tRel 2).
Proof. reflexivity. Qed.

Example atomic_inference_retains_reference_universe_instantiation :
  TemplateLNAtomicInference.infer_template (global_identity Relevant)
    (fun _ => true) (fun _ _ => true) [local_type] (Ast.tConst global_key []) =
    Some (Ast.subst_instance_constr [] (Ast.tProd label ty ty)).
Proof. reflexivity. Qed.

Example atomic_inference_calls_reference_when_instance_check_declines :
  TemplateLNAtomicInference.run (global_identity Relevant) template_exact_universes
    (fun _ => true) (fun _ _ => false)
    (split_local (request_infer [local_type] (Ast.tConst global_key [])))
    ↦ Some (Ast.subst_instance_constr [] (Ast.tProd label ty ty)).
Proof. ln_fixture_split. Qed.

Example comparison_with_atomic_inference_preserves_a_negative_answer :
  TemplateLNInferenceComparison.infer_atomic_completed [] template_exact_universes
    allow 3 (fun _ => true) (fun _ _ => true)
    [local_type; local_type] (Ast.tRel 0) (Ast.tRel 1) ↦ Some false.
Proof.
  unfold TemplateLNInferenceComparison.infer_atomic_completed,
    TemplateLNInferenceComparison.infer_using.
  eapply hasdef_bind with (w := Some ty); [apply hasdef_ret|].
  eapply hasdef_bind with (w := Some ty); [apply hasdef_ret|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  ln_fixture_split.
Qed.

Example infer_lambda_with_a_dependent_result_type :
  I.infer [] (fun _ => true) (fun _ _ => true) 4 1%positive []
    (L.lam label (L.sort Sort.type0) (L.lam label (L.bvar 0) (L.bvar 0))) =
  Some (L.prod label (L.sort Sort.type0) (L.prod label (L.bvar 0) (L.bvar 1))).
Proof. reflexivity. Qed.

Example infer_dependent_product :
  I.infer [] (fun _ => true) (fun _ _ => true) 3 1%positive []
    (L.prod label (L.sort Sort.type0) (L.bvar 0)) =
  Some (L.sort (Sort.sort_of_product (Sort.super Sort.type0) Sort.type0)).
Proof. reflexivity. Qed.

Example binder_inference_declines_a_dangling_body_index :
  I.infer [] (fun _ => true) (fun _ _ => true) 3 1%positive []
    (L.lam label (L.sort Sort.type0) (L.bvar 1)) = None.
Proof. reflexivity. Qed.

Example binder_inference_declines_a_wrong_relevance :
  I.infer [] (fun _ => true) (fun _ _ => true) 3 1%positive []
    (L.lam (mkBindAnn nAnon Irrelevant) (L.sort Sort.type0) (L.bvar 0)) = None.
Proof. reflexivity. Qed.

Example binder_inference_declines_when_out_of_fuel :
  I.infer [] (fun _ => true) (fun _ _ => true) 1 1%positive []
    (L.lam label (L.sort Sort.type0) (L.bvar 0)) = None.
Proof. reflexivity. Qed.

Module K := TemplateLNConstantCheck.

Local Definition always_sort (_ : sort) := true.
Local Definition always_instance (_ : universes_decl) (_ : Instance.t) := true.

Local Definition dependent_identity_ty :=
  Ast.tProd label ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)).
Local Definition dependent_identity :=
  Ast.tLambda label ty (Ast.tLambda label (Ast.tRel 0) (Ast.tRel 0)).

Example binder_inference_declines_an_argument_at_the_wrong_universe :
  I.infer_template [] always_sort always_instance 5 [local_type;
    TemplateBasicAst.mkdecl label None ty]
    (Ast.mkApps dependent_identity [ty; Ast.tRel 0]) = None.
Proof. reflexivity. Qed.

Example binder_inference_checks_a_whole_dependent_application_spine :
  I.infer_template [] always_sort always_instance 5
    [TemplateBasicAst.mkdecl label None (Ast.tRel 0); local_type]
    (Ast.mkApps dependent_identity [Ast.tRel 1; Ast.tRel 0]) = Some (Ast.tRel 1).
Proof. reflexivity. Qed.

Local Definition product_alias_key : kername := (MPfile [], "ln_product_alias").
Local Definition product_alias_sort :=
  Sort.sort_of_product (Sort.super Sort.type0) (Sort.super Sort.type0).
Local Definition product_alias height : Ast.Env.global_declarations :=
  [(product_alias_key, Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := Ast.tSort product_alias_sort;
       Ast.Env.cst_body := Some (Ast.tProd label ty ty);
       Ast.Env.cst_universes := Monomorphic_ctx;
       Ast.Env.cst_relevance := Relevant;
       Ast.Env.cst_quot := None;
       Ast.Env.cst_height := height;
       Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false |})].
Local Definition aliased_function_context :=
  [TemplateBasicAst.mkdecl label None (Ast.tConst product_alias_key []); local_type].
Local Definition aliased_function_application := Ast.mkApps (Ast.tRel 0) [Ast.tRel 1].

Example binder_inference_exposes_a_transparent_function_type :
  I.infer_template (product_alias 1) always_sort always_instance 5
    aliased_function_context aliased_function_application =
  Some (Ast.subst_instance_constr [] ty).
Proof. reflexivity. Qed.

Example binder_inference_defers_a_zero_height_function_type :
  I.infer_template (product_alias 0) always_sort always_instance 5
    aliased_function_context aliased_function_application = None.
Proof. reflexivity. Qed.

Example reduction_cache_distinguishes_reused_local_names :
  let input := L.fvar 1%positive in
  let local value := [C.Decl 1%positive label (Some value) (L.sort Sort.type1)] in
  let left := local (L.sort Sort.type0) in
  let right := local (L.sort Sort.type1) in
  let '(_, cached) := I.reduce_cached [] left input I.empty_reduction_cache in
  fst (I.reduce_cached [] right input cached) = Some (L.sort Sort.type1).
Proof. reflexivity. Qed.

Example reduction_cache_reuses_a_successful_reduction :
  let input := L.fvar 1%positive in
  let delta := [C.Decl 1%positive label (Some (L.sort Sort.type0)) (L.sort Sort.type1)] in
  let '(answer, cached) := I.reduce_cached [] delta input I.empty_reduction_cache in
  I.reduce_cached [] delta input cached = (answer, cached).
Proof. reflexivity. Qed.

Example binder_checking_compares_a_transparent_type_alias :
  I.check_template (product_alias 1) always_sort always_instance 5
    [local_type] identity (Ast.tConst product_alias_key []) =
  match Ast.subst_instance_constr [] (Ast.tSort product_alias_sort) with
  | Ast.tSort s => Some s
  | _ => None
  end.
Proof. reflexivity. Qed.

Example binder_checking_defers_a_zero_height_type_alias :
  I.check_template (product_alias 0) always_sort always_instance 5
    [local_type] identity (Ast.tConst product_alias_key []) = None.
Proof. reflexivity. Qed.

Local Definition parameterized_record_type :=
  Ast.mkApps (Ast.tInd direct_parameterized_record []) [Ast.tRel 0].
Local Definition parameterized_record_context :=
  [TemplateBasicAst.mkdecl label None parameterized_record_type; local_type].

Example binder_inference_instantiates_a_dependent_projection_type :
  I.infer_template direct_parameterized_env always_sort always_instance 5
    parameterized_record_context
    (Ast.tProj direct_parameterized_projection (Ast.tRel 0)) = Some (Ast.tRel 1).
Proof. reflexivity. Qed.

Example binder_inference_declines_the_wrong_projection_parameter_count :
  I.infer_template direct_parameterized_env always_sort always_instance 5
    parameterized_record_context
    (Ast.tProj (mkProjection direct_parameterized_record 0 0) (Ast.tRel 0)) = None.
Proof. reflexivity. Qed.

Local Definition projected_identity :=
  Ast.tProj direct_parameterized_projection
    (Ast.mkApps (Ast.tConstruct direct_parameterized_record 0 []) [ty; Ast.tRel 0]).

Example comparison_selects_field_after_record_parameter :
  V.probe direct_parameterized_env allow 2 [local_type] Sort.type1
    projected_identity (Ast.tRel 0) = Some true.
Proof. reflexivity. Qed.

Example comparison_declines_an_out_of_bounds_projection :
  V.probe direct_parameterized_env allow 2 [local_type] Sort.type1
    (Ast.tProj (mkProjection direct_parameterized_record 1 1)
      (Ast.mkApps (Ast.tConstruct direct_parameterized_record 0 []) [ty; Ast.tRel 0]))
    (Ast.tRel 0) = None.
Proof. reflexivity. Qed.

Example comparison_exposes_a_local_record_before_selecting_its_field :
  V.probe direct_parameterized_env allow 3
    [TemplateBasicAst.mkdecl label
      (Some (Ast.mkApps (Ast.tConstruct direct_parameterized_record 0 []) [ty; Ast.tRel 0]))
      (Ast.mkApps (Ast.tInd direct_parameterized_record []) [ty]); local_type]
    Sort.type1 (Ast.tProj direct_parameterized_projection (Ast.tRel 0)) (Ast.tRel 1) =
  Some true.
Proof. reflexivity. Qed.

Example comparison_reduces_a_projection_inside_a_projection :
  V.probe direct_parameterized_env allow 3 [] Sort.type0
    (Ast.tProj direct_parameterized_projection
      (Ast.tProj direct_parameterized_projection
        (direct_parameterized_box (direct_parameterized_type direct_B)
          (direct_parameterized_box direct_B direct_true)))) direct_true =
  Some true.
Proof. reflexivity. Qed.

Example comparison_applies_a_projected_function :
  V.probe direct_parameterized_env allow 3 [] Sort.type0
    (Ast.mkApps
      (Ast.tProj direct_parameterized_projection
        (direct_parameterized_box (Ast.tProd label direct_B direct_B)
          (Ast.tLambda label direct_B (Ast.tRel 0))))
      [direct_true]) direct_true =
  Some true.
Proof. reflexivity. Qed.

Local Definition heads_name := mkBindAnn nAnon Relevant.
Local Definition heads_unit := mkInd (MPfile [], "DirectUnit") 0.
Local Definition heads_box := mkInd (MPfile [], "DirectBox") 0.
Local Definition heads_indexed := mkInd (MPfile [], "DirectIndexed") 0.
Local Definition heads_decl (ind : inductive) params indices ctors : Ast.Env.global_decl :=
  Ast.Env.InductiveDecl
    {| Ast.Env.ind_finite := Finite;
       Ast.Env.ind_npars := TemplateConversion.template_assumptions params; Ast.Env.ind_npars_rec := TemplateConversion.template_assumptions params;
       Ast.Env.ind_params := params;
       Ast.Env.ind_bodies :=
         [{| Ast.Env.ind_name := "DirectHead";
             Ast.Env.ind_indices := indices; Ast.Env.ind_sort := Sort.type0;
             Ast.Env.ind_type := TemplateDirectCheck.direct_abstract_type (List.app indices params) (Ast.tSort Sort.type0);
             Ast.Env.ind_kelim := IntoAny; Ast.Env.ind_ctors := ctors;
             Ast.Env.ind_projs := []; Ast.Env.ind_relevance := Relevant |}];
       Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Local Definition heads_ctor args indices conclusion : Ast.Env.constructor_body :=
  {| Ast.Env.cstr_name := "direct_intro"; Ast.Env.cstr_args := args;
     Ast.Env.cstr_indices := indices; Ast.Env.cstr_type := conclusion;
     Ast.Env.cstr_arity := TemplateConversion.template_assumptions args |}.
Local Definition heads_parameter := Ast.Env.vass heads_name (Ast.tSort Sort.type0).
Local Definition heads_field := Ast.Env.vass heads_name (Ast.tRel 0).
Local Definition heads_declarations :=
  [(heads_unit.(inductive_mind), heads_decl heads_unit [] []
    [heads_ctor [] [] (Ast.tRel 0)]);
   (heads_box.(inductive_mind), heads_decl heads_box [heads_parameter] []
    [heads_ctor [heads_field] []
      (Ast.tProd heads_name (Ast.tSort Sort.type0)
        (Ast.tProd heads_name (Ast.tRel 0) (Ast.mkApps (Ast.tRel 2) [Ast.tRel 1])))]);
   (heads_indexed.(inductive_mind), heads_decl heads_indexed [heads_parameter] [heads_field]
    [heads_ctor [heads_field] [Ast.tRel 0]
      (Ast.tProd heads_name (Ast.tSort Sort.type0)
        (Ast.tProd heads_name (Ast.tRel 0) (Ast.mkApps (Ast.tRel 2) [Ast.tRel 1; Ast.tRel 0])))])].
Local Definition heads_let_parameters :=
  [Ast.Env.vdef heads_name (Ast.tRel 0) (Ast.tSort Sort.type0); heads_parameter].
Local Definition heads_let_declarations :=
  [(heads_box.(inductive_mind), heads_decl heads_box heads_let_parameters []
    [heads_ctor [heads_field] []
      (Ast.tProd heads_name (Ast.tSort Sort.type0)
        (Ast.tLetIn heads_name (Ast.tRel 0) (Ast.tSort Sort.type0)
          (Ast.tProd heads_name (Ast.tRel 0) (Ast.mkApps (Ast.tRel 3) [Ast.tRel 2]))))])].

Example check_accepts_a_renamed_product_binder :
  I.check_template [] always_sort always_instance 4 [] identity
    (Ast.tProd renamed_label ty ty) =
  Some (Sort.sort_of_product (Sort.super Sort.type0) (Sort.super Sort.type0)).
Proof. reflexivity. Qed.

Example infer_saturated_inductive :
  I.infer_template heads_declarations always_sort always_instance 5 []
    (Ast.mkApps (Ast.tInd heads_indexed [])
      [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]) =
  Some (Ast.tSort (subst_instance_sort [] Sort.type0)).
Proof. reflexivity. Qed.

Example infer_saturated_indexed_constructor :
  I.infer_template heads_declarations always_sort always_instance 5 []
    (Ast.mkApps (Ast.tConstruct heads_indexed 0 [])
      [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]) =
  Some (Ast.mkApps (Ast.tInd heads_indexed [])
    [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]).
Proof. reflexivity. Qed.

Example infer_saturated_constructor_checks_dependent_argument :
  I.infer_template heads_declarations always_sort always_instance 5 []
    (Ast.mkApps (Ast.tConstruct heads_box 0 [])
      [Ast.tInd heads_unit []; Ast.tInd heads_unit []]) = None.
Proof. reflexivity. Qed.

Example infer_saturated_constructor_substitutes_telescope_definition :
  I.infer_template (List.app heads_let_declarations heads_declarations)
    always_sort always_instance 5 []
    (Ast.mkApps (Ast.tConstruct heads_box 0 [])
      [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]) =
  Some (Ast.mkApps (Ast.tInd heads_box []) [Ast.tInd heads_unit []]).
Proof. reflexivity. Qed.

Example binder_inference_checks_a_dependent_let_result :
  I.infer_template [] always_sort always_instance 5 [local_type]
    (Ast.tLetIn label (Ast.tRel 0) ty (Ast.tLambda label (Ast.tRel 0) (Ast.tRel 0))) =
  Some (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)).
Proof. reflexivity. Qed.

Local Definition constant_fixture body : Ast.Env.constant_body :=
  {| Ast.Env.cst_type := dependent_identity_ty;
     Ast.Env.cst_body := body;
     Ast.Env.cst_universes := Monomorphic_ctx;
     Ast.Env.cst_relevance := Relevant;
     Ast.Env.cst_quot := None;
     Ast.Env.cst_height := 1;
     Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false |}.

Example constant_entry_checks_a_dependent_definition :
  K.check_constant [] template_exact_universes always_sort always_instance
    (fun _ _ _ => false) 5 MetaRocq.Common.Environment.Retroknowledge.empty global_key
    (constant_fixture (Some dependent_identity)) ↦
    Some (Sort.sort_of_product (Sort.super Sort.type0)
      (Sort.sort_of_product Sort.type0 Sort.type0)).
Proof. apply hasdef_ret. Qed.

Example constant_entry_falls_back_on_exhaustion :
  K.check_constant [] template_exact_universes always_sort always_instance
    (fun _ _ _ => false) 0 MetaRocq.Common.Environment.Retroknowledge.empty global_key
    (constant_fixture (Some dependent_identity)) =
  direct_constant_declaration [] template_exact_universes always_sort always_instance
    (fun _ _ _ => false) MetaRocq.Common.Environment.Retroknowledge.empty global_key
    (constant_fixture (Some dependent_identity)).
Proof. reflexivity. Qed.

Example constant_entry_falls_back_for_bodyless_declarations :
  K.check_constant [] template_exact_universes always_sort always_instance
    (fun _ _ _ => false) 5 MetaRocq.Common.Environment.Retroknowledge.empty global_key (constant_fixture None) =
  direct_constant_declaration [] template_exact_universes always_sort always_instance
    (fun _ _ _ => false) MetaRocq.Common.Environment.Retroknowledge.empty global_key (constant_fixture None).
Proof. reflexivity. Qed.

Local Definition ln_test_guard : direct_environment_guard := fun _ _ _ _ => false.
Local Definition ln_test_inductive : direct_inductive_worker := fun _ _ _ => p_ret None.
Local Definition ln_test_retro := MetaRocq.Common.Environment.Retroknowledge.empty.
Local Definition ln_test_declaration := Ast.Env.ConstantDecl (constant_fixture (Some dependent_identity)).

Example ln_environment_rejects_a_duplicate_declared_name :
  TemplateLNEnvironment.check_declaration true ln_test_guard ln_test_inductive
    8 ContextSet.empty ln_test_retro [(global_key, ln_test_declaration)]
    global_key ln_test_declaration ↦ None.
Proof. apply hasdef_ret. Qed.

From MetaRocq.PCUIC Require Import PCUICNatRegistrationTests.
From MetaRocq.TemplatePCUIC Require Import PCUICNatRegistrationBridgeTests.
From MetaRocq.Common Require Import NatLit.

Definition ln_test_nat := mkInd nr_nat 0.
Definition ln_test_bool := mkInd nr_bool 0.

Example atomic_inference_checks_the_declared_natural_family :
  TemplateLNAtomicInference.infer_template tr_declarations (fun _ => true)
    (fun _ _ => true) [] (Ast.tNat ln_test_nat (NatLit.of_N 42%N)) =
  Some (Ast.tInd ln_test_nat []).
Proof. reflexivity. Qed.

Example atomic_inference_rejects_a_literal_in_a_different_family :
  TemplateLNAtomicInference.infer_template tr_declarations (fun _ => true)
    (fun _ _ => true) [] (Ast.tNat ln_test_bool (NatLit.of_N 42%N)) = None.
Proof. reflexivity. Qed.

Example atomic_inference_checks_a_bare_inductive :
  TemplateLNAtomicInference.infer_template tr_declarations (fun _ => true)
    (fun _ _ => true) [] (Ast.tInd ln_test_nat []) =
  Some (Ast.subst_instance_constr [] (Ast.tSort Sort.type1)).
Proof. vm_compute. reflexivity. Qed.

Example atomic_inference_checks_a_nullary_constructor :
  TemplateLNAtomicInference.infer_template tr_declarations (fun _ => true)
    (fun _ _ => true) [] (Ast.tConstruct ln_test_nat 0 []) =
  Some (Ast.tInd ln_test_nat []).
Proof. vm_compute. reflexivity. Qed.

Example atomic_inference_defers_a_constructor_that_needs_eta_expansion :
  TemplateLNAtomicInference.infer_template tr_declarations (fun _ => true)
    (fun _ _ => true) [] (Ast.tConstruct ln_test_nat 1 []) = None.
Proof. vm_compute. reflexivity. Qed.

Example comparison_exposes_compact_zero :
  V.probe tr_declarations allow 2 [] Sort.type1
    (Ast.tNat ln_test_nat (NatLit.of_N 0%N)) (Ast.tConstruct ln_test_nat 0 [])
  = Some true.
Proof. reflexivity. Qed.

Example comparison_exposes_only_one_successor_of_a_large_literal :
  V.probe tr_declarations allow 2 [] Sort.type1
    (Ast.tNat ln_test_nat (NatLit.of_N 100000%N))
    (Ast.mkApps (Ast.tConstruct ln_test_nat 1 []) [Ast.tNat ln_test_nat (NatLit.of_N 99999%N)])
  = Some true.
Proof. reflexivity. Qed.

Example comparison_declines_to_expose_a_literal_at_sprop :
  V.probe tr_declarations allow 2 [] Sort.sSProp
    (Ast.tNat ln_test_nat (NatLit.of_N 0%N)) (Ast.tConstruct ln_test_nat 0 [])
  = None.
Proof. reflexivity. Qed.

Local Definition sort_alias : kername := (MPfile [], "ln_sort_alias"%bs).
Local Definition sort_alias_declarations height : Ast.Env.global_declarations :=
  [(sort_alias, Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := Ast.tSort (Sort.super Sort.type0);
       Ast.Env.cst_body := Some ty;
       Ast.Env.cst_universes := Monomorphic_ctx;
       Ast.Env.cst_relevance := Relevant;
       Ast.Env.cst_quot := None;
       Ast.Env.cst_height := height;
       Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false |})].
Local Definition type_at_sort_alias :=
  TemplateBasicAst.mkdecl label None (Ast.tConst sort_alias []).

Example infer_exposes_a_binder_sort_hidden_by_a_transparent_alias :
  I.infer_template (sort_alias_declarations 1) (fun _ => true) always_instance 8
    [type_at_sort_alias] (Ast.tLambda label (Ast.tRel 0) (Ast.tRel 0))
  = Some (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)).
Proof. reflexivity. Qed.

Example check_exposes_the_expected_types_sort :
  I.check_template (sort_alias_declarations 1) (fun _ => true) always_instance 8
    [TemplateBasicAst.mkdecl label None (Ast.tRel 0); type_at_sort_alias]
    (Ast.tRel 0) (Ast.tRel 1) =
    match Ast.subst_instance_constr [] ty with
    | Ast.tSort s => Some s
    | _ => None
    end.
Proof. reflexivity. Qed.

Example infer_keeps_the_unfolding_policy_for_sort_aliases :
  I.infer_template (sort_alias_declarations 0) (fun _ => true) always_instance 8
    [type_at_sort_alias] (Ast.tLambda label (Ast.tRel 0) (Ast.tRel 0))
  = None.
Proof. reflexivity. Qed.

From MetaRocq.SafeChecker Require Import TemplateLNRecursiveInference TemplateLNCaseInference TemplateLNClosing TemplateDirectCheck
  TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateConversionBackend
  TemplateConversionCumul TemplateDirectCheckApplication TemplateCaseTyping.
From MetaRocq.UntypedSafeChecker Require Import UntypedOpaqueTests.

Example extension_keeps_names_and_reads_new_definitions_in_the_older_tail :
  R.read_extension 2%positive [C.Decl 1%positive label None (L.sort Sort.type0)]
    [local_def; local_type] =
  Some (4%positive,
    [C.Decl 3%positive label (Some (L.fvar 2%positive)) (L.sort Sort.type0);
     C.Decl 2%positive label None (L.sort Sort.type0);
     C.Decl 1%positive label None (L.sort Sort.type0)]).
Proof. reflexivity. Qed.

Example opening_two_binders_preserves_their_indices_and_older_names :
  L.close_at 0 (TemplateLNClosing.extend_many [3%positive; 2%positive] (fun _ => 0))
    (L.instantiate [L.fvar 3%positive; L.fvar 2%positive]
      (L.app (L.fvar 1%positive) [L.bvar 1; L.bvar 0])) =
  Ast.mkApps (Ast.tRel 2) [Ast.tRel 1; Ast.tRel 0].
Proof. reflexivity. Qed.

Local Definition ln_case_info : case_info :=
  {| ci_ind := direct_bool; ci_npar := 0; ci_relevance := Relevant |}.
Local Definition ln_case_predicate : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
     Ast.preturn := direct_B; Ast.pinvert := Some [] |}.
Local Definition ln_case_branch value : Ast.branch Ast.term :=
  {| Ast.bcontext := []; Ast.bbody := value |}.
Local Definition ln_case branches :=
  Ast.tCase ln_case_info ln_case_predicate direct_true branches.

Ltac ln_case_fixture :=
  cbn beta iota zeta delta [TemplateLNCaseInference.infer TemplateLNCaseInference.infer_with_guard
    TemplateLNCaseInference.case_body TemplateLNCaseInference.check_sorted
    TemplateLNCaseInference.infer_with_retry TemplateLNCaseInference.infer_open_in_context
    TemplateLNCaseInference.infer_case TemplateLNCaseInference.infer_open_step TemplateLNCaseInference.infer_child
    TemplateLNCaseInference.infer_here TemplateLNCaseInference.infer_branch
    TemplateLNCaseInference.argument TemplateLNCaseInference.branch
    TemplateLNCaseInference.read_branch_context ln_case ln_case_info
    ln_case_predicate ln_case_branch direct_case direct_case_branches direct_lambda direct_let
    TemplateLNCaseInference.infer_application TemplateLNCaseInference.infer_checked_spine
    TemplateLNCaseInference.inferred_argument TemplateLNCaseInference.infer_local_spine
    TemplateLNCaseInference.infer_relative
    template_direct_infer_terms template_direct_infer direct_check_with
    direct_spine direct_apply direct_application direct_product_view Ast.isApp
    TemplateLNRecursiveInference.infer TemplateLNCaseInference.infer_block
    TemplateLNCaseInference.recursive_callbacks
    direct_recursive direct_recursive_types direct_recursive_bodies direct_recursive_definitions
    TemplateBasicAst.dtype TemplateBasicAst.dname TemplateBasicAst.dbody Ast.mkApps
    Ast.Env.ind_universes Ast.Env.ind_npars Ast.Env.ind_ctors Ast.Env.ind_indices
    Ast.Env.ind_relevance
    ci_ind ci_npar ci_relevance Ast.puinst Ast.pparams Ast.pcontext Ast.preturn
    Ast.pinvert Ast.bcontext Ast.bbody List.map List.app List.existsb orb fst snd
    TemplateLNReadback.read_context_from TemplateLNReadback.read_extension];
  first
  [ apply hasdef_ret
  | lazymatch goal with
    | |- TemplateLNCaseInference.infer_branch _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.infer_branch; ln_case_fixture
    | |- TemplateLNCaseInference.infer_open _ _ _ _ _ _ 0 _ _ _ _ ↦ _ =>
        rewrite TemplateLNCaseInference.infer_open_zero; apply hasdef_ret
    | |- TemplateLNCaseInference.infer_open _ _ _ _ _ _ (S _) _ _ _ _ ↦ _ =>
        rewrite TemplateLNCaseInference.infer_open_next; ln_case_fixture
    | |- template_direct_infer_terms _ _ _ _ _ ?raw _ ↦ _ =>
        let shape := eval hnf in raw in
        progress change raw with shape; ln_case_fixture
    | |- direct_bind _ _ ↦ _ =>
        unfold direct_bind; eapply hasdef_bind;
          [ln_case_fixture| cbv beta iota; ln_case_fixture]
    | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [ln_case_fixture|cbv beta iota; ln_case_fixture]
    | |- TemplateLNCaseInference.infer_block _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.infer_block; ln_case_fixture
    | |- direct_recursive _ _ _ _ _ _ _ ↦ _ => unfold direct_recursive; ln_case_fixture
    | |- context [template_fix_context ?ds] =>
        let computed := eval vm_compute in (template_fix_context ds) in
        progress change (template_fix_context ds) with computed; ln_case_fixture
    | |- direct_arguments ?ds ?u ?ctx ?telescope ?subs ?inputs ↦ _ =>
        let reduced := eval vm_compute in telescope in
        change telescope with reduced; cbn [direct_arguments]; ln_case_fixture
    | |- match ?x with Some _ => _ | None => _ end ↦ _ =>
        let reduced := eval vm_compute in x in
        progress change x with reduced; cbv beta iota; ln_case_fixture
    | |- context [TemplateLN.close ?assign ?raw] =>
        let closed := eval vm_compute in (TemplateLN.close assign raw) in
        progress change (TemplateLN.close assign raw) with closed;
        cbv beta iota; ln_case_fixture
    | |- @direct_apply _ _ _ _ _ _ _ ↦ _ => unfold direct_apply; ln_case_fixture
    | |- @direct_application _ _ _ _ _ _ ↦ _ => unfold direct_application; ln_case_fixture
    | |- @direct_product_view _ _ _ _ _ ↦ _ => unfold direct_product_view; ln_case_fixture
    | |- direct_product _ _ _ _ _ _ _ ↦ _ => unfold direct_product; ln_case_fixture
    | |- direct_projection _ _ _ _ _ _ ↦ _ => unfold direct_projection; ln_case_fixture
    | |- direct_lambda _ _ _ _ _ _ _ ↦ _ => unfold direct_lambda; ln_case_fixture
    | |- direct_let _ _ _ _ _ _ _ _ _ ↦ _ => unfold direct_let; ln_case_fixture
    | |- TemplateLNConstantCheck.check_inferred_body _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNConstantCheck.check_inferred_body,
          TemplateLNCaseInference.check_inferred; ln_case_fixture
    | |- TemplateLNCaseInference.infer_with_retry _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.infer_with_retry; ln_case_fixture
    | |- TemplateLNCaseInference.infer_open_in_context _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.infer_open_in_context; ln_case_fixture
    | |- direct_sort _ _ _ _ ↦ _ => unfold direct_sort; ln_case_fixture
    | |- TemplateLNCaseInference.check_let _ _ _ _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.check_let; ln_case_fixture
    | |- TemplateLNCaseInference.check_lambda _ _ _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.check_lambda; ln_case_fixture
    | |- TemplateLNCaseInference.check_sorted _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.check_sorted; ln_case_fixture
    | |- TemplateLNCaseInference.check_binders _ _ _ _ _ _ _ _ _ _ ↦ _ =>
        cbn [TemplateLNCaseInference.check_binders]; ln_case_fixture
    | |- TemplateLNCaseInference.check_by_inference _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.check_by_inference; ln_case_fixture
    | |- direct_check_let _ _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold direct_check_let; ln_case_fixture
    | |- direct_check_lambda _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold direct_check_lambda; ln_case_fixture
    | |- @infer_template_backend_conversion ?ds ?universes ?backend ?ctx ?left ?right ↦ ?result =>
        change (@UntypedNativeBytes.native_opaque_conversion ds universes backend ctx left right ↦ result);
        test_opaque_delta_step
    | |- direct_check_with _ _ _ _ _ _ _ ↦ _ => unfold direct_check_with; ln_case_fixture
    | |- direct_check _ _ _ _ _ ↦ _ => unfold direct_check; ln_case_fixture
    | |- direct_head _ _ _ _ ↦ _ =>
        unfold direct_head, template_backend_run; cbn [template_completed_backend template_reference_backend template_split_execute];
        ln_fixture_split
    | |- direct_backend_cumul _ _ _ _ _ ↦ _ =>
        unfold direct_backend_cumul;
        lazymatch goal with
        | |- (if ?equal then _ else _) ↦ _ =>
          let decision := eval vm_compute in equal in
          let equation := fresh "equal_types" in
          assert (equation : equal = decision) by (vm_compute; reflexivity);
          rewrite equation; clear equation
        end;
        unfold template_cumul_policy_with;
        first [apply hasdef_ret
        | refine (proj1 (computational_pfix_graph_iff _ _ _) _);
          unfold graph; apply orec_returns_graph;
          cbn [template_cumul_policy_step];
          eapply orec_returns_bind;
          [ refine (TemplateConversionTwoContextsInferredTotal.o_lift_returns _ _ _ _);
            unfold template_cumul_conv, direct_cumul_run; ln_case_fixture
          | cbv beta iota; constructor ]]
    | |- context [template_inductive ?ds ?ind] =>
        let found := eval vm_compute in (template_inductive ds ind) in
        progress change (template_inductive ds ind) with found; ln_case_fixture
    | |- context [template_predicate_context ?ci ?md ?id ?p] =>
        let found := eval vm_compute in (template_predicate_context ci md id p) in
        progress change (template_predicate_context ci md id p) with found; ln_case_fixture
    | |- context [template_branch_application ?ci ?md ?id ?p ?cd ?k ?names] =>
        let found := eval vm_compute in (template_branch_application ci md id p cd k names) in
        progress change (template_branch_application ci md id p cd k names) with found;
        ln_case_fixture
    | |- (if ?b then _ else _) ↦ _ =>
        let decision := eval vm_compute in b in
        progress change b with decision; cbv beta iota; ln_case_fixture
    | |- context [if ?b then _ else _] =>
        let decision := eval vm_compute in b in
        progress change b with decision; cbv beta iota; ln_case_fixture
    end ].

Example case_inference_checks_the_original_motive_and_both_branches :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 []
    (ln_case [ln_case_branch direct_false; ln_case_branch direct_true]) ↦
  Some (Ast.mkApps (Ast.tLambda label direct_B direct_B) [direct_true]).
Proof. Timeout 15 ln_case_fixture. Qed.

Example case_inference_declines_a_missing_branch :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 []
    (ln_case [ln_case_branch direct_false]) ↦ None.
Proof. Timeout 15 ln_case_fixture. Qed.

Example case_inference_declines_an_irrelevant_case_before_checking_its_scrutinee :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 []
    (Ast.tCase {| ci_ind := direct_bool; ci_npar := 0; ci_relevance := Irrelevant |}
      ln_case_predicate (Ast.tRel 100) []) ↦ None.
Proof. apply hasdef_ret. Qed.

Example case_constant_checks_without_using_the_fallback :
  TemplateLNConstantCheck.check_elimination_body direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance (fun _ _ _ => false) 8 Relevant direct_B
    (ln_case [ln_case_branch direct_false; ln_case_branch direct_true])
    (fun _ => p_ret None) ↦
  match Ast.subst_instance_constr [] (Ast.tSort Sort.type0) with
  | Ast.tSort s => Some s
  | _ => None
  end.
Proof.
  unfold TemplateLNConstantCheck.check_elimination_body, TemplateLNConstantCheck.check_body_attempt,
    TemplateLNCaseInference.check_with_guard, TemplateLNCaseInference.check_inferred.
  Timeout 20 ln_case_fixture.
Qed.

Example case_inference_checks_a_case_under_a_lambda :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 []
    (Ast.tLambda label direct_B
      (Ast.tCase ln_case_info ln_case_predicate (Ast.tRel 0)
        [ln_case_branch direct_false; ln_case_branch direct_true])) ↦
  Some (Ast.tProd label direct_B
    (Ast.mkApps (Ast.tLambda label direct_B direct_B) [Ast.tRel 0])).
Proof. unfold direct_lambda. Timeout 20 ln_case_fixture. Qed.

Example case_inference_checks_a_case_under_a_let :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 []
    (Ast.tLetIn label direct_true direct_B
      (Ast.tCase ln_case_info ln_case_predicate (Ast.tRel 0)
        [ln_case_branch direct_false; ln_case_branch direct_true])) ↦
  Some (Ast.subst [direct_true] 0
    (Ast.mkApps (Ast.tLambda label direct_B direct_B) [Ast.tRel 0])).
Proof. Timeout 20 ln_case_fixture. Qed.

Local Definition ln_nested_case :=
  ln_case [ln_case_branch (ln_case [ln_case_branch direct_false; ln_case_branch direct_true]);
           ln_case_branch direct_true].

Example case_inference_checks_nested_branches :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 2 [] ln_nested_case ↦
  Some (Ast.mkApps (Ast.tLambda label direct_B direct_B) [direct_true]).
Proof. unfold ln_nested_case. Timeout 20 ln_case_fixture. Qed.

Example case_inference_declines_when_a_branch_exhausts_the_budget :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 1 [] ln_nested_case ↦ None.
Proof. unfold ln_nested_case. Timeout 20 ln_case_fixture. Qed.

Local Definition ln_boolean_function := Ast.tProd label direct_B direct_B.
Local Definition ln_recursive_identity : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := label;
     TemplateBasicAst.dtype := ln_boolean_function;
     TemplateBasicAst.dbody := Ast.tLambda label direct_B (Ast.tRel 0);
     TemplateBasicAst.rarg := 0 |}.

Local Definition ln_recursive_with guard raw :=
  TemplateLNRecursiveInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 guard [] raw.

(** The fixture oracle exercises dispatch. The soundness theorem requires
    [direct_recursive_guard_spec] of the caller's actual guard. *)
Example recursive_inference_checks_the_original_signature_and_body :
  ln_recursive_with (fun kind _ _ => negb kind)
    (Ast.tFix [ln_recursive_identity] 0) ↦ Some ln_boolean_function.
Proof.
  unfold ln_recursive_with, ln_recursive_identity, ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Example recursive_inference_respects_a_guard_decline :
  ln_recursive_with (fun _ _ _ => false)
    (Ast.tFix [ln_recursive_identity] 0) ↦ None.
Proof.
  unfold ln_recursive_with, ln_recursive_identity, ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Example recursive_inference_passes_the_cofix_flag :
  ln_recursive_with (fun kind _ _ => kind)
    (Ast.tCoFix [ln_recursive_identity] 0) ↦ Some ln_boolean_function.
Proof.
  unfold ln_recursive_with, ln_recursive_identity, ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Local Definition ln_recursive_call : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := label;
     TemplateBasicAst.dtype := ln_boolean_function;
     TemplateBasicAst.dbody :=
       Ast.tLambda label direct_B (Ast.mkApps (Ast.tRel 1) [Ast.tRel 0]);
     TemplateBasicAst.rarg := 0 |}.

Example recursive_inference_checks_a_call_in_the_extended_context :
  ln_recursive_with (fun _ _ _ => true)
    (Ast.tFix [ln_recursive_call] 0) ↦ Some ln_boolean_function.
Proof.
  unfold ln_recursive_with, ln_recursive_call, ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Example recursive_inference_declines_a_missing_definition_index :
  ln_recursive_with (fun _ _ _ => true)
    (Ast.tFix [ln_recursive_identity] 1) ↦ None.
Proof.
  unfold ln_recursive_with, ln_recursive_identity, ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Local Definition ln_case_argument :=
  Ast.tApp (Ast.tLambda label direct_B (Ast.tRel 0)) [ln_nested_case].

Example case_inference_checks_a_case_in_a_branch_application :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 4 []
    (ln_case [ln_case_branch ln_case_argument; ln_case_branch direct_true])
    ↦ Some (Ast.mkApps (Ast.tLambda label direct_B direct_B) [direct_true]).
Proof. unfold ln_case_argument, ln_nested_case. Timeout 20 ln_case_fixture. Qed.

Example case_inference_declines_a_noncanonical_branch_application :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 4 []
    (ln_case [ln_case_branch (Ast.tApp ln_case_argument [direct_true]);
      ln_case_branch direct_true]) ↦ None.
Proof. unfold ln_case_argument, ln_nested_case. Timeout 20 ln_case_fixture. Qed.

Local Definition ln_recursive_with_nested_block : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := label;
     TemplateBasicAst.dtype := ln_boolean_function;
     TemplateBasicAst.dbody := Ast.tLambda label direct_B
       (Ast.mkApps (Ast.tFix [ln_recursive_identity] 0) [Ast.tRel 0]);
     TemplateBasicAst.rarg := 0 |}.

Example recursive_inference_checks_a_nested_fix_in_its_original_context :
  ln_recursive_with (fun kind ctx _ =>
    andb (negb kind) (orb (Nat.eqb (length ctx) 0) (Nat.eqb (length ctx) 2)))
    (Ast.tFix [ln_recursive_with_nested_block] 0) ↦ Some ln_boolean_function.
Proof.
  unfold ln_recursive_with, ln_recursive_with_nested_block, ln_recursive_identity,
    ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Example recursive_inference_respects_a_nested_guard_decline :
  ln_recursive_with (fun _ ctx _ => Nat.eqb (length ctx) 0)
    (Ast.tFix [ln_recursive_with_nested_block] 0) ↦ None.
Proof.
  unfold ln_recursive_with, ln_recursive_with_nested_block, ln_recursive_identity,
    ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Local Definition ln_case_type :=
  Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := Ast.tSort Sort.type0; Ast.pinvert := Some [] |}
    direct_true [ln_case_branch direct_B; ln_case_branch direct_B].

Example bounded_inference_checks_a_product_with_a_case_codomain :
  TemplateLNCaseInference.infer_open direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 None 2
    (Ast.tProd label direct_B ln_case_type) [] 1%positive [] ↦
  Some (Ast.tSort (Sort.sort_of_product (subst_instance_sort [] Sort.type0) Sort.type0)).
Proof. unfold ln_case_type. Timeout 20 ln_case_fixture. Qed.

Local Definition ln_case_record :=
  Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := direct_parameterized_type direct_B; Ast.pinvert := Some [] |}
    direct_true
    [ln_case_branch (direct_parameterized_box direct_B direct_true);
     ln_case_branch (direct_parameterized_box direct_B direct_false)].

Example bounded_inference_checks_a_projection_of_a_case :
  TemplateLNCaseInference.infer_open
    direct_parameterized_env template_exact_universes
    (backend := template_completed_backend direct_parameterized_env template_exact_universes)
    (fun _ => true) always_instance 8 None 2
    (Ast.tProj direct_parameterized_projection ln_case_record) [] 1%positive []
  ↦ Some direct_B.
Proof. unfold ln_case_record. Timeout 20 ln_case_fixture. Qed.

Example case_constant_checks_against_a_case_type :
  TemplateLNConstantCheck.check_elimination_body direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance (fun _ _ _ => false) 8 Relevant ln_case_type
    (ln_case [ln_case_branch direct_false; ln_case_branch direct_true])
    (fun _ => p_ret None) ↦ Some Sort.type0.
Proof.
  unfold ln_case_type, TemplateLNConstantCheck.check_elimination_body,
    TemplateLNConstantCheck.check_body_attempt, TemplateLNCaseInference.check_with_guard,
    TemplateLNCaseInference.check_inferred.
  Timeout 30 ln_case_fixture.
Qed.

Example constant_projection_checks_a_case_receiver :
  TemplateLNConstantCheck.check_elimination_body direct_parameterized_env
    template_exact_universes
    (backend := template_completed_backend direct_parameterized_env template_exact_universes)
    (fun _ => true) always_instance (fun _ _ _ => false) 8 Relevant direct_B
    (Ast.tProj direct_parameterized_projection ln_case_record)
    (fun _ => p_ret None) ↦ Some (subst_instance_sort [] Sort.type0).
Proof.
  unfold ln_case_record, TemplateLNConstantCheck.check_elimination_body,
    TemplateLNConstantCheck.check_body_attempt, TemplateLNCaseInference.check_inferred.
  Timeout 25 ln_case_fixture.
Qed.


Local Definition ln_case_with_recursive_branch :=
  ln_case [ln_case_branch (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [direct_true]);
    ln_case_branch direct_false].

Local Definition ln_check_case_with_recursive_branch guard fallback :=
  TemplateLNConstantCheck.check_elimination_body direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance guard 8 Relevant direct_B
    ln_case_with_recursive_branch fallback.

Example case_constant_checks_a_nested_fix_with_the_supplied_guard :
  ln_check_case_with_recursive_branch
    (fun kind ctx _ => andb (negb kind) (Nat.eqb (length ctx) 0))
    (fun _ => p_ret None) ↦ Some (subst_instance_sort [] Sort.type0).
Proof.
  unfold ln_check_case_with_recursive_branch, ln_case_with_recursive_branch,
    ln_recursive_identity, ln_boolean_function,
    TemplateLNConstantCheck.check_elimination_body, TemplateLNConstantCheck.check_body_attempt,
    TemplateLNCaseInference.check_with_guard, TemplateLNCaseInference.check_inferred.
  Timeout 20 ln_case_fixture.
Qed.

Example case_constant_calls_the_reference_after_a_nested_guard_decline :
  ln_check_case_with_recursive_branch
    (fun _ _ _ => false) (fun _ => p_ret (Some Sort.type0)) ↦ Some Sort.type0.
Proof.
  unfold ln_check_case_with_recursive_branch, ln_case_with_recursive_branch,
    ln_recursive_identity, ln_boolean_function,
    TemplateLNConstantCheck.check_elimination_body, TemplateLNConstantCheck.check_body_attempt,
    TemplateLNCaseInference.check_with_guard, TemplateLNCaseInference.check_inferred.
  Timeout 20 ln_case_fixture.
Qed.

Example constant_application_checks_its_recursive_head_with_the_supplied_guard :
  TemplateLNConstantCheck.check_elimination_body direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance
    (fun kind ctx _ => andb (negb kind) (Nat.eqb (length ctx) 0)) 8 Relevant direct_B
    (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [direct_true])
    (fun _ => p_ret None) ↦ Some (subst_instance_sort [] Sort.type0).
Proof.
  unfold ln_recursive_identity, ln_boolean_function,
    TemplateLNConstantCheck.check_elimination_body, TemplateLNConstantCheck.check_body_attempt,
    TemplateLNCaseInference.check_inferred.
  Timeout 20 ln_case_fixture.
Qed.

Example constant_lambda_checks_an_application_with_a_recursive_head :
  TemplateLNConstantCheck.check_elimination_body direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance
    (fun kind ctx _ => andb (negb kind) (Nat.eqb (length ctx) 1)) 8 Relevant ln_boolean_function
    (Ast.tLambda label direct_B (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [Ast.tRel 0]))
    (fun _ => p_ret None) ↦
  Some (Sort.sort_of_product (subst_instance_sort [] Sort.type0)
    (subst_instance_sort [] Sort.type0)).
Proof.
  unfold ln_recursive_identity, ln_boolean_function,
    TemplateLNConstantCheck.check_elimination_body, TemplateLNConstantCheck.check_body_attempt.
  Timeout 20 ln_case_fixture.
Qed.

Example bidirectional_lambda_checks_the_body_against_the_declared_codomain :
  TemplateLNCaseInference.check_lambda direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 None [] label direct_B (Ast.tRel 0)
    (Ast.tProd label direct_B (Ast.tLetIn label direct_true direct_B direct_B))
  ↦ Some (Sort.sort_of_product (subst_instance_sort [] Sort.type0) (subst_instance_sort [] Sort.type0)).
Proof.
  unfold TemplateLNCaseInference.check_lambda.
  ln_case_fixture.
Qed.

Example bidirectional_let_checks_the_body_in_the_original_definition_context :
  TemplateLNConstantCheck.check_elimination_body direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance
    (fun kind ctx _ => andb (negb kind)
      (match ctx with
       | [{| TemplateBasicAst.decl_body := Some _ |}] => true
       | _ => false
       end))
    8 Relevant direct_B
    (Ast.tLetIn label direct_true direct_B
      (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [Ast.tRel 0]))
    (fun _ => p_ret None) ↦ Some (subst_instance_sort [] Sort.type0).
Proof.
  unfold ln_recursive_identity, ln_boolean_function,
    TemplateLNConstantCheck.check_elimination_body, TemplateLNConstantCheck.check_body_attempt.
  Timeout 20 ln_case_fixture.
Qed.

Example bidirectional_checking_descends_through_nested_lambdas_and_a_let :
  TemplateLNCaseInference.check_lambda direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8
    (Some (fun kind ctx _ => andb (negb kind)
      (match ctx with
       | [_; {| TemplateBasicAst.decl_body := Some _ |}; _] => true
       | _ => false
       end))) [] label direct_B
    (Ast.tLetIn label (Ast.tRel 0) direct_B (Ast.tLambda label direct_B
      (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [Ast.tRel 0])))
    (Ast.tProd label direct_B ln_boolean_function) ↦
  let s := subst_instance_sort [] Sort.type0 in
  Some (Sort.sort_of_product s (Sort.sort_of_product s s)).
Proof.
  unfold ln_recursive_identity, ln_boolean_function,
    TemplateLNCaseInference.check_lambda.
  Timeout 25 ln_case_fixture.
Qed.

Example bidirectional_lambda_checks_a_variable_bound_at_a_case_type :
  TemplateLNCaseInference.check_lambda direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 None [] label ln_case_type
    (Ast.tRel 0) ln_boolean_function ↦
  Some (Sort.sort_of_product (subst_instance_sort [] Sort.type0)
    (subst_instance_sort [] Sort.type0)).
Proof.
  unfold ln_case_type, ln_boolean_function, TemplateLNCaseInference.check_lambda.
  Timeout 25 ln_case_fixture.
Qed.

Example bidirectional_lambda_checks_a_local_spine_at_a_case_type :
  TemplateLNCaseInference.check_lambda direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 None [Ast.Env.vass label ln_boolean_function]
    label ln_case_type (Ast.tApp (Ast.tRel 1) [Ast.tRel 0]) ln_boolean_function ↦
  let s := subst_instance_sort [] Sort.type0 in
  Some (Sort.sort_of_product s s).
Proof.
  unfold ln_case_type, ln_boolean_function, TemplateLNCaseInference.check_lambda.
  Timeout 25 ln_case_fixture.
Qed.

Local Definition ln_convertible_product :=
  Ast.tProd label direct_B (Ast.tLetIn label direct_B (Ast.tSort Sort.type0) (Ast.tRel 0)).

Example lambda_with_a_convertible_product_declines_pure_comparison :
  TemplateLNConstantCheck.probe direct_env
    (fun _ => true) always_instance 8 Relevant ln_convertible_product
    (Ast.tLambda label direct_B (Ast.tRel 0)) = None.
Proof. reflexivity. Qed.

Example lambda_uses_reference_conversion_at_its_inferred_type :
  TemplateLNConstantCheck.check_elimination_body direct_env
    template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance (fun _ _ _ => false) 8 Relevant
    ln_convertible_product (Ast.tLambda label direct_B (Ast.tRel 0))
    (fun _ => p_ret None) ↦
  Some (Sort.sort_of_product (subst_instance_sort [] Sort.type0) Sort.type0).
Proof.
  unfold ln_convertible_product, TemplateLNConstantCheck.check_elimination_body,
    TemplateLNConstantCheck.check_body_attempt.
  Timeout 30 ln_case_fixture.
Qed.

Module KFull := TemplateLNKernelReadback.
Module KSubst := TemplateLNKernelSubstitution.

Example kernel_instantiation_preserves_bound_and_free_variables :
  KSubst.instantiate [KFull.read 1 (Ast.tRel 0)]
    (KFull.read_at 1 1 (Ast.tLambda label ty (Ast.tApp (Ast.tRel 1) [Ast.tRel 0]))) =
  KFull.read 1 (Ast.tLambda label ty (Ast.tApp (Ast.tRel 1) [Ast.tRel 0])).
Proof. reflexivity. Qed.

Example kernel_head_comparison_contracts_beta_and_zeta :
  KSubst.compare_heads [] template_exact_universes (fun _ => false) (KFull.read_context [local_type]) 2 Relevant
    (KFull.read 1 (Ast.tApp
      (Ast.tLambda label ty (Ast.tLetIn label (Ast.tRel 0) ty (Ast.tRel 0)))
      [Ast.tRel 0]))
    (KFull.read 1 (Ast.tRel 0)) = true.
Proof. reflexivity. Qed.

Example kernel_head_contraction_batches_beta_with_a_free_argument :
  KSubst.contract_head Relevant
    (KFull.read 1 (Ast.tApp (Ast.tLambda label ty (Ast.tLambda label ty (Ast.tRel 1)))
      [Ast.tRel 0; direct_true])) =
  Some (KFull.read 1 (Ast.tRel 0)).
Proof. reflexivity. Qed.

Example kernel_head_contraction_selects_the_original_projection_field :
  KSubst.contract_head Relevant (KFull.read 1
    (Ast.tProj direct_parameterized_projection
      (direct_parameterized_box direct_B (Ast.tRel 0)))) =
  Some (KFull.read 1 (Ast.tRel 0)).
Proof. reflexivity. Qed.

Example kernel_head_comparison_exposes_one_compact_natural_constructor :
  KSubst.compare_heads [] template_exact_universes (fun _ => false) [] 1 Relevant
    (KFull.read 0 (Ast.tNat ln_test_nat (NatLit.of_N 100000%N)))
    (KFull.read 0 (Ast.mkApps (Ast.tConstruct ln_test_nat 1 [])
      [Ast.tNat ln_test_nat (NatLit.of_N 99999%N)])) = true.
Proof. reflexivity. Qed.

Local Definition kernel_string_names : string_names :=
  {| sn_string := mkInd (MPfile [], "String") 0;
     sn_char := mkInd (MPfile [], "Char") 0;
     sn_list := mkInd (MPfile [], "List") 0;
     sn_list_univ := [];
     sn_nat := nr_nat;
     sn_of_list := (MPfile [], "String.ofList");
     sn_of_nat := (MPfile [], "Char.ofNat") |}.

Example kernel_head_contraction_exposes_annotated_string :
  let expansion := Ast.string_expansion kernel_string_names [] in
  KSubst.contract_head Relevant
    (KFull.read 0 (Ast.tStr kernel_string_names [] expansion)) =
  Some (KFull.read 0 expansion).
Proof. reflexivity. Qed.

Local Definition kernel_stream_def : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := label;
     TemplateBasicAst.dtype := direct_S;
     TemplateBasicAst.dbody := Ast.mkApps (Ast.tConstruct direct_stream 0 []) [Ast.tRel 1; Ast.tRel 0];
     TemplateBasicAst.rarg := 0 |}.

Example kernel_head_comparison_unfolds_a_cofix_under_its_projection :
  KSubst.compare_heads direct_env template_exact_universes (fun _ => false)
    (KFull.read_context [local_type]) 2 Relevant
    (KFull.read 1 (Ast.tProj (mkProjection direct_stream 0 0) (Ast.tCoFix [kernel_stream_def] 0)))
    (KFull.read 1 (Ast.tRel 0)) = true.
Proof. reflexivity. Qed.

Example kernel_head_contraction_leaves_a_bare_cofix_suspended :
  KSubst.contract_head Relevant (KFull.read 1 (Ast.tCoFix [kernel_stream_def] 0)) = None.
Proof. reflexivity. Qed.

Example kernel_head_comparison_does_not_compare_irrelevant_operands :
  KSubst.compare_heads [] template_exact_universes (fun _ => false) [] 2 Irrelevant
    (KFull.read 0 (Ast.tApp identity [direct_true]))
    (KFull.read 0 (Ast.tApp identity [direct_true])) = false.
Proof. reflexivity. Qed.

Example kernel_sorted_comparison_uses_sprop_irrelevance :
  KSubst.compare_at_sort [] template_exact_universes (fun _ => false) [] 0 Sort.sSProp
    (KFull.read 0 (Ast.tRel 0)) (KFull.read 0 (Ast.tRel 1)) = true.
Proof. reflexivity. Qed.

Local Definition kernel_encoded_context :=
  [Ast.Env.vass label ty; Ast.Env.vdef label (Ast.tRel 0) ty; Ast.Env.vass label ty].

Example kernel_local_contraction_returns_the_stored_free_name :
  KSubst.contract_local (KFull.read_context kernel_encoded_context) Relevant
    (KFull.read 3 (Ast.tRel 1)) = Some (KFull.read 3 (Ast.tRel 2)).
Proof. reflexivity. Qed.

Example kernel_local_contraction_declines_a_dangling_index :
  KSubst.contract_local (KFull.read_context kernel_encoded_context) Relevant
    (KFull.read 3 (Ast.tRel 3)) = None.
Proof. reflexivity. Qed.

Example kernel_head_comparison_unfolds_delta_and_beta_on_encoded_arguments :
  KSubst.compare_heads (global_identity Relevant) template_exact_universes (fun _ => true)
    (KFull.read_context [local_type]) 2 Relevant
    (KFull.read 1 call_identity) (KFull.read 1 (Ast.tRel 0)) = true.
Proof. reflexivity. Qed.

Example kernel_head_comparison_exposes_a_local_function_under_an_application :
  KSubst.compare_heads [] template_exact_universes (fun _ => false)
    (KFull.read_context [local_identity; local_type]) 2 Relevant
    (KFull.read 2 (Ast.tApp (Ast.tRel 0) [Ast.tRel 1]))
    (KFull.read 2 (Ast.tRel 1)) = true.
Proof. reflexivity. Qed.

Example kernel_head_comparison_exposes_a_local_projection_receiver :
  let record := direct_parameterized_box direct_B direct_true in
  let declaration := TemplateBasicAst.mkdecl label (Some record)
    (direct_parameterized_type direct_B) in
  KSubst.compare_heads [] template_exact_universes (fun _ => false) (KFull.read_context [declaration]) 2 Relevant
    (KFull.read 1 (Ast.tProj direct_parameterized_projection (Ast.tRel 0)))
    (KFull.read 1 direct_true) = true.
Proof. reflexivity. Qed.

Example kernel_head_reduction_exposes_an_applied_projection :
  let function_type := Ast.tProd label direct_B direct_B in
  let record := direct_parameterized_box function_type (Ast.tLambda label direct_B (Ast.tRel 0)) in
  let declaration := Ast.Env.vdef label record (direct_parameterized_type function_type) in
  KSubst.reduce_head direct_parameterized_env template_exact_universes (fun _ => false)
    (KFull.read_context [declaration]) Relevant
    (KFull.read 1 (Ast.tApp (Ast.tProj direct_parameterized_projection (Ast.tRel 0)) [direct_true]))
    ↦ KFull.read 1 direct_true.
Proof.
  cbv zeta. apply KSubst.reduce_head_execution.
  do 3 (eapply KSubst.head_advance; [reflexivity|]).
  apply KSubst.head_stable. reflexivity.
Qed.

Example kernel_global_contraction_checks_declaration_relevance :
  KSubst.contract_global (global_identity Irrelevant) (fun _ => true) 1 Relevant
    (KFull.read 1 call_identity) = None.
Proof. reflexivity. Qed.

Example kernel_relevance_finds_a_free_proof_beneath_a_relevant_binder :
  let proof := Ast.Env.vass irrelevant_label ty in
  KSubst.term_relevance [] (KFull.read_context [proof])
    (KFull.read 1 (Ast.tLambda label ty (Ast.tRel 1))) = Some Irrelevant.
Proof. reflexivity. Qed.

Example kernel_relevance_distinguishes_a_bound_variable_from_a_free_proof :
  let proof := Ast.Env.vass irrelevant_label ty in
  KSubst.term_relevance [] (KFull.read_context [proof])
    (KFull.read 1 (Ast.tLambda label ty (Ast.tRel 0))) = Some Relevant.
Proof. reflexivity. Qed.

Local Definition kernel_block_def : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := label;
     TemplateBasicAst.dtype := ty;
     TemplateBasicAst.dbody := Ast.tApp (Ast.tRel 0) [Ast.tRel 1];
     TemplateBasicAst.rarg := 0 |}.

Example kernel_head_reduction_unfolds_a_fix_at_a_constructor :
  KSubst.compare_heads direct_env template_exact_universes (fun _ => false) [] 2 Relevant
    (KFull.read 0 (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [direct_true]))
    (KFull.read 0 direct_true) = true.
Proof. reflexivity. Qed.

Example kernel_head_reduction_exposes_the_selected_fix_argument :
  let locals := KFull.read_context [TemplateBasicAst.mkdecl label (Some direct_true) direct_B] in
  KSubst.compare_heads direct_env template_exact_universes (fun _ => false) locals 3 Relevant
    (KFull.read 1 (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [Ast.tRel 0]))
    (KFull.read 1 direct_true) = true.
Proof. reflexivity. Qed.

Module QuotFixture := TemplateDirectQuotTests.

Local Definition kernel_quot_universes :=
  template_environment_universes UnivConstraintSet.empty
    QuotFixture.quot_test_retro (template_summary_of QuotFixture.quot_test_declarations).

Example kernel_quot_contraction_uses_the_registered_constructor :
  KSubst.contract_quot QuotFixture.quot_test_declarations kernel_quot_universes Relevant
    (KFull.read 0 QuotFixture.quot_test_lift) =
  Some (KFull.read 0 (Ast.mkApps QuotFixture.quot_test_f [QuotFixture.quot_test_true])).
Proof. reflexivity. Qed.

Example kernel_head_comparison_reduces_registered_quotient_lift :
  KSubst.compare_heads QuotFixture.quot_test_declarations kernel_quot_universes
    (fun _ => false) [] 2 Relevant (KFull.read 0 QuotFixture.quot_test_lift)
    (KFull.read 0 QuotFixture.quot_test_true) = true.
Proof. reflexivity. Qed.

Example kernel_head_comparison_exposes_the_selected_quotient_argument :
  let locals := KFull.read_context
    [TemplateBasicAst.mkdecl label (Some QuotFixture.quot_test_mk)
      (Ast.mkApps (Ast.tConst QuotFixture.quot_kn [QuotFixture.quot_test_set])
        [QuotFixture.quot_test_bool; QuotFixture.quot_test_r])] in
  let subject :=
    match QuotFixture.quot_test_lift with
    | Ast.tApp head args => Ast.tApp head (firstn 5 args ++ [Ast.tRel 0])
    | raw => raw
    end in
  KSubst.compare_heads QuotFixture.quot_test_declarations kernel_quot_universes
    (fun _ => false) locals 3 Relevant (KFull.read 1 subject)
    (KFull.read 1 QuotFixture.quot_test_true) = true.
Proof. reflexivity. Qed.

Example kernel_quot_contraction_declines_an_unregistered_eliminator :
  KSubst.contract_quot QuotFixture.quot_test_declarations template_exact_universes Relevant
    (KFull.read 0 QuotFixture.quot_test_lift) = None.
Proof. reflexivity. Qed.

Example kernel_fix_contraction_requires_a_constructor_argument :
  KSubst.contract_fix Relevant
    (KFull.read 1 (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [Ast.tRel 0])) = None.
Proof. reflexivity. Qed.

Example kernel_fix_contraction_declines_an_empty_constructor_application :
  KSubst.contract_fix Relevant
    (KFull.read 0 (Ast.tApp (Ast.tFix [ln_recursive_identity] 0)
      [Ast.tApp direct_true []])) = None.
Proof. reflexivity. Qed.

Example kernel_fix_contraction_declines_an_irrelevant_recursive_binder :
  let fix_body := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd irrelevant_label direct_B direct_B;
    TemplateBasicAst.dbody := Ast.tLambda irrelevant_label direct_B (Ast.tRel 0);
    TemplateBasicAst.rarg := 0 |} in
  KSubst.contract_fix Relevant
    (KFull.read 0 (Ast.tApp (Ast.tFix [fix_body] 0) [direct_true])) = None.
Proof. reflexivity. Qed.

Example kernel_recursive_instantiation_keeps_the_outer_free_name :
  KSubst.unfold_recursive false (KSubst.read_block 1 [kernel_block_def]) 0 =
  Some (0, KFull.read 1 (Ast.tApp (Ast.tFix [kernel_block_def] 0) [Ast.tRel 0])).
Proof. reflexivity. Qed.

Example kernel_branch_instantiation_materializes_a_let_field :
  KSubst.instantiate_branch 1
    [Ast.Env.vdef label (Ast.tRel 0) ty; Ast.Env.vass label ty]
    [KFull.read 1 (Ast.tRel 0)]
    (KFull.read_at 1 2 (Ast.tApp (Ast.tRel 0) [Ast.tRel 1; Ast.tRel 2])) =
  Some (KFull.read 1 (Ast.tApp (Ast.tRel 0) [Ast.tRel 0; Ast.tRel 0])).
Proof. reflexivity. Qed.

Local Definition kernel_parameterized_case receiver :=
  Ast.tCase direct_parameterized_case_info
    {| Ast.puinst := []; Ast.pparams := [Ast.tRel 1]; Ast.pcontext := [label];
       Ast.preturn := Ast.tRel 2; Ast.pinvert := Some [] |}
    receiver [direct_field_branch (Ast.tRel 0)].

Local Definition kernel_parameterized_motive :=
  Ast.tLambda label (direct_parameterized_variant_type (Ast.tRel 1)) (Ast.tRel 2).

Example kernel_case_motive_application_preserves_an_open_parameter :
  let ci := direct_parameterized_case_info in
  match template_inductive direct_parameterized_case_env ci.(ci_ind),
        KFull.syntax (KFull.read 2 (kernel_parameterized_case (Ast.tRel 0))) with
  | Some (md, body), Ast.tCase _ p receiver _ =>
      option_map KFull.encode (KSubst.case_motive_application 2 ci md body p [] receiver)
  | _, _ => None
  end = Some (KFull.read 2 (Ast.mkApps kernel_parameterized_motive [Ast.tRel 0])).
Proof. reflexivity. Qed.

Example kernel_case_branch_type_keeps_its_field_bound :
  let ci := direct_parameterized_case_info in
  match template_inductive direct_parameterized_case_env ci.(ci_ind),
        KFull.syntax (KFull.read 2 (kernel_parameterized_case (Ast.tRel 0))) with
  | Some (md, body), Ast.tCase _ p _ [br] =>
      match nth_error body.(Ast.Env.ind_ctors) 0 with
      | Some cd => option_map (fun pair => KFull.encode (snd pair))
          (KSubst.case_branch_type 2 ci md body p cd 0 br.(Ast.bcontext))
      | None => None
      end
  | _, _ => None
  end = Some (KFull.read_at 2 1
    (Ast.mkApps (Ast.tLambda label (direct_parameterized_variant_type (Ast.tRel 2)) (Ast.tRel 3))
      [Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 []) [Ast.tRel 2; Ast.tRel 0]])).
Proof. reflexivity. Qed.

Example kernel_case_contraction_instantiates_an_open_parameter_and_field :
  let constructor := Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 [])
    [Ast.tRel 1; Ast.tRel 0] in
  KSubst.contract_case direct_parameterized_case_env template_exact_universes 2 Relevant
    (KFull.read 2 (kernel_parameterized_case constructor)) = Some (KFull.read 2 (Ast.tRel 0)).
Proof. reflexivity. Qed.

Example kernel_case_contraction_declines_a_different_constructor_family :
  KSubst.contract_case direct_parameterized_case_env template_exact_universes 2 Relevant
    (KFull.read 2 (kernel_parameterized_case direct_true)) = None.
Proof. reflexivity. Qed.

Example kernel_head_comparison_exposes_a_case_receiver_before_iota :
  let constructor := Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 [])
    [Ast.tRel 1; Ast.tRel 0] in
  let stored := Ast.Env.vdef label constructor (direct_parameterized_variant_type (Ast.tRel 1)) in
  let locals := KFull.read_context [stored; local_type; local_type] in
  KSubst.compare_heads direct_parameterized_case_env template_exact_universes
    (fun _ => false) locals 2 Relevant
    (KFull.read 3 (kernel_parameterized_case (Ast.tRel 0)))
    (KFull.read 3 (Ast.tRel 1)) = true.
Proof. reflexivity. Qed.

Example kernel_head_reduction_reaches_a_stable_case_result :
  let constructor := Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 [])
    [Ast.tRel 1; Ast.tRel 0] in
  let stored := Ast.Env.vdef label constructor (direct_parameterized_variant_type (Ast.tRel 1)) in
  let locals := KFull.read_context [stored; local_type; local_type] in
  KSubst.reduce_head direct_parameterized_case_env template_exact_universes
    (fun _ => false) locals Relevant (KFull.read 3 (kernel_parameterized_case (Ast.tRel 0))) ↦
    KFull.read 3 (Ast.tRel 1).
Proof.
  cbv zeta.
  apply KSubst.reduce_head_execution.
  eapply KSubst.head_advance; [reflexivity|].
  eapply KSubst.head_advance; [reflexivity|].
  apply KSubst.head_stable. reflexivity.
Qed.

Example kernel_head_residual_comparison_checks_a_reducible_case :
  let constructor := Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 [])
    [Ast.tRel 1; Ast.tRel 0] in
  let stored := Ast.Env.vdef label constructor (direct_parameterized_variant_type (Ast.tRel 1)) in
  let locals := KFull.read_context [stored; local_type; local_type] in
  KSubst.compare_head_residuals direct_parameterized_case_env template_exact_universes
    (fun _ => false) locals Sort.type0 (KFull.read 3 (kernel_parameterized_case (Ast.tRel 0)))
    (KFull.read 3 (Ast.tRel 1)) ↦ true.
Proof.
  cbv zeta. unfold KSubst.compare_head_residuals. cbn [Sort.is_sprop].
  assert (different : TemplateSyntaxEquality.eqb_template_term
    (KFull.syntax (KFull.read 3 (kernel_parameterized_case (Ast.tRel 0))))
    (KFull.syntax (KFull.read 3 (Ast.tRel 1))) = false) by reflexivity.
  rewrite different.
  eapply hasdef_bind.
  - apply kernel_head_reduction_reaches_a_stable_case_result.
  - eapply hasdef_bind.
    + apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
    + apply hasdef_ret.
Qed.

Example kernel_head_residual_comparison_handles_sprop_before_head_reduction :
  KSubst.compare_head_residuals [] template_exact_universes (fun _ => false) [] Sort.sSProp
    (KFull.read 0 (Ast.tRel 0)) (KFull.read 0 (Ast.tRel 1)) ↦ true.
Proof. apply hasdef_ret. Qed.

Local Definition kernel_singleton_context :=
  [Ast.Env.vass irrelevant_label (Ast.mkApps (Ast.tInd direct_proof []) [direct_true])].

Local Definition kernel_singleton_case :=
  let info := {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Relevant |} in
  let predicate : Ast.predicate Ast.term :=
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [irrelevant_label; label];
       Ast.preturn := direct_B; Ast.pinvert := Some [direct_true] |} in
  Ast.tCase info predicate (Ast.tRel 0) [ln_case_branch direct_true].

Example kernel_singleton_reduces_with_a_stuck_proof_receiver :
  KSubst.contract_singleton direct_env (fun _ _ _ => p_ret (Some true))
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 kernel_singleton_case) ↦ Some (KFull.read 1 direct_true).
Proof.
  unfold KSubst.contract_singleton.
  eapply hasdef_bind; apply hasdef_ret.
Qed.

Example kernel_singleton_requires_a_positive_type_guard :
  KSubst.contract_singleton direct_env (fun _ _ _ => p_ret (Some false))
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 kernel_singleton_case) ↦ None.
Proof.
  unfold KSubst.contract_singleton.
  eapply hasdef_bind; apply hasdef_ret.
Qed.

Example kernel_singleton_declines_without_inversion_indices :
  let subject :=
    match kernel_singleton_case with
    | Ast.tCase info predicate receiver branches =>
        Ast.tCase info
          {| Ast.puinst := predicate.(Ast.puinst); Ast.pparams := predicate.(Ast.pparams);
             Ast.pcontext := predicate.(Ast.pcontext); Ast.preturn := predicate.(Ast.preturn);
             Ast.pinvert := None |} receiver branches
    | term => term
    end in
  KSubst.contract_singleton direct_env (fun _ _ _ => p_ret (Some true))
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 subject) ↦ None.
Proof. apply hasdef_ret. Qed.

Module KTyping := TemplateLNKernelTyping.
From MetaRocq.SafeChecker Require TemplateLNReferenceLeaves.
Module RefLeaves := TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.
Module KConv := TemplateLNKernelConversion.
Module NS := TemplateLNNatShortcut.TemplateLNNatShortcut.

Local Ltac kernel_comparison_graph :=
  lazymatch goal with
  | |- @orec_graph ?Q ?B ?step ?q ?tree ?result =>
    let tree := eval hnf in tree in
    change (@orec_graph Q B step q tree result);
    lazymatch tree with
    | o_ret ?value => exact (@ret_graph Q B step q value)
    | o_grd (defined (KSubst.reduce_head ?ds ?un ?policy ?locals ?rel ?input)) _ =>
        let next_step := eval hnf in (KSubst.head_step ds un policy locals rel input) in
        let residual := lazymatch next_step with Some ?r => r | None => input end in
        let observed := fresh "observed" in
        assert (observed : KSubst.reduce_head ds un policy locals rel input ↦ residual);
        [ apply KSubst.reduce_head_execution;
          first [apply KSubst.head_stable; reflexivity
                | eapply KSubst.head_advance; [reflexivity|apply KSubst.head_stable; reflexivity]]
        | let ready := fresh "ready" in
          destruct observed as [ready observed];
          refine (@grd_graph Q B step q _ _ result ready _);
          rewrite (observed ready); clear observed ready; kernel_comparison_graph ]
    | o_grd (defined (KConv.reduce_with_singleton ?ds ?un ?policy ?locals ?rel ?input)) _ =>
        let next_step := eval hnf in (KSubst.head_step ds un policy locals rel input) in
        let residual := lazymatch next_step with Some ?r => r | None => input end in
        let observed := fresh "observed" in
        assert (observed : KConv.reduce_with_singleton ds un policy locals rel input ↦ residual);
        [ eapply KConv.reduce_with_singleton_stop;
          [ apply KSubst.reduce_head_execution;
            first [apply KSubst.head_stable; reflexivity
                  | eapply KSubst.head_advance; [reflexivity|apply KSubst.head_stable; reflexivity]]
          | apply hasdef_ret ]
        | let ready := fresh "ready" in
          destruct observed as [ready observed];
          refine (@grd_graph Q B step q _ _ result ready _);
          rewrite (observed ready); clear observed ready; kernel_comparison_graph ]
    | o_grd (defined (KConv.run_with_singleton ?ds ?un ?policy ?locals ?lhs ?rhs)) _ =>
        let observed := fresh "observed" in
        assert (observed : KConv.run_with_singleton ds un policy locals lhs rhs ↦ Some true);
        [ unfold KConv.run_with_singleton, KConv.run_with_head;
          lazymatch goal with
          | |- (@computational_pfix ?CQ ?CB ?convert ?input) ↦ ?answer =>
            apply (proj1 (@computational_pfix_graph_iff CQ CB convert input answer))
          end;
          unfold graph; kernel_comparison_graph
        | let ready := fresh "ready" in
          destruct observed as [ready observed];
          refine (@grd_graph Q B step q _ _ result ready _);
          rewrite (observed ready); clear observed ready; kernel_comparison_graph ]
    | o_grd (defined (KConv.run ?ds ?un ?policy ?locals ?lhs ?rhs)) _ =>
        let observed := fresh "observed" in
        assert (observed : KConv.run ds un policy locals lhs rhs ↦ Some true);
        [ unfold KConv.run;
          unfold KConv.run_with_head;
          lazymatch goal with
          | |- (@computational_pfix ?CQ ?CB ?convert ?input) ↦ ?answer =>
            apply (proj1 (@computational_pfix_graph_iff CQ CB convert input answer))
          end;
          unfold graph; kernel_comparison_graph
        | let ready := fresh "ready" in
          destruct observed as [ready observed];
          refine (@grd_graph Q B step q _ _ result ready _);
          rewrite (observed ready); clear observed ready; kernel_comparison_graph ]
    | o_rec ?request ?next =>
        refine (@rec_graph Q B step q request next (Some true) result _ _);
        kernel_comparison_graph
    end
  end.

Local Definition kernel_compare ctx lhs rhs :=
  KConv.run direct_env template_exact_universes (fun _ => false) (KFull.read_context ctx)
    (KFull.read (length ctx) lhs) (KFull.read (length ctx) rhs).

Local Ltac kernel_compare_fixture :=
  unfold kernel_compare, KConv.run;
  unfold KConv.run_with_head;
  lazymatch goal with
  | |- (@computational_pfix ?Q ?B ?step ?q) ↦ ?result =>
    apply (proj1 (@computational_pfix_graph_iff Q B step q result))
  end;
  unfold graph; kernel_comparison_graph.

Example kernel_conversion_compares_products_under_an_opened_binder :
  kernel_compare [] (Ast.tProd label ty (Ast.tRel 0))
    (Ast.tProd label (Ast.tLetIn label ty ty (Ast.tRel 0)) (Ast.tRel 0)) ↦ Some true.
Proof.
  kernel_compare_fixture.
Qed.

Example kernel_conversion_checks_function_eta_with_a_free_function :
  let function := Ast.Env.vass label (Ast.tProd label direct_B direct_B) in
  kernel_compare [function] (Ast.tLambda label direct_B (Ast.tApp (Ast.tRel 1) [Ast.tRel 0]))
    (Ast.tRel 0) ↦ Some true.
Proof.
  cbv zeta. kernel_compare_fixture.
Qed.

Example kernel_conversion_compares_arguments_of_matching_inductives :
  let head := Ast.tInd direct_parameterized_variant [] in
  kernel_compare [] (Ast.tApp head [direct_B])
    (Ast.tApp head [Ast.tLetIn label direct_B ty (Ast.tRel 0)]) ↦ Some true.
Proof.
  cbv zeta. kernel_compare_fixture.
Qed.

Example kernel_conversion_compares_arguments_of_a_neutral_function :
  let function := Ast.Env.vass label (Ast.tProd label direct_B direct_B) in
  kernel_compare [function] (Ast.tApp (Ast.tRel 0) [direct_true])
    (Ast.tApp (Ast.tRel 0) [Ast.tLetIn label direct_true direct_B (Ast.tRel 0)]) ↦ Some true.
Proof. cbv zeta. kernel_compare_fixture. Qed.

Example kernel_conversion_compares_fixpoint_bodies_in_the_encoded_recursive_context :
  let recursive_call := Ast.tApp (Ast.tRel 1) [Ast.tRel 0] in
  let reduced_body := Ast.tLambda label direct_B recursive_call in
  let wrapped_body := Ast.tLambda label direct_B
    (Ast.tLetIn label (Ast.tRel 0) direct_B (Ast.tApp (Ast.tRel 2) [Ast.tRel 0])) in
  let left := TemplateBasicAst.map_def id (fun _ => reduced_body) ln_recursive_identity in
  let right := TemplateBasicAst.map_def id (fun _ => wrapped_body) ln_recursive_identity in
  kernel_compare [] (Ast.tFix [left] 0) (Ast.tFix [right] 0) ↦ Some true.
Proof. cbv zeta. kernel_compare_fixture. Qed.

Example kernel_conversion_compares_branches_of_a_stuck_case :
  let locals := [Ast.Env.vass label direct_B] in
  let left := Ast.tCase ln_case_info ln_case_predicate (Ast.tRel 0)
    [ln_case_branch direct_false; ln_case_branch direct_true] in
  let right := Ast.tCase ln_case_info ln_case_predicate (Ast.tRel 0)
    [ln_case_branch direct_false;
     ln_case_branch (Ast.tLetIn label direct_true direct_B (Ast.tRel 0))] in
  kernel_compare locals left right ↦ Some true.
Proof. cbv zeta. kernel_compare_fixture. Qed.

Local Definition kernel_cumul ctx lhs rhs :=
  KConv.run_cumul direct_env (template_constraint_universes UnivConstraintSet.empty)
    (fun _ => false) (KFull.read_context ctx)
    (KFull.read (length ctx) lhs) (KFull.read (length ctx) rhs).

Local Ltac kernel_cumul_fixture :=
  unfold kernel_cumul, KConv.run_cumul;
  lazymatch goal with
  | |- (@computational_pfix ?Q ?B ?step ?q) ↦ ?result =>
    apply (proj1 (@computational_pfix_graph_iff Q B step q result))
  end;
  unfold graph; kernel_comparison_graph.

Example kernel_cumulativity_raises_a_sort :
  kernel_cumul [] ty (Ast.tSort Sort.type1) ↦ Some true.
Proof. kernel_cumul_fixture. Qed.

Example kernel_cumulativity_rejects_a_lower_sort :
  kernel_cumul [] (Ast.tSort Sort.type1) ty ↦ Some false.
Proof. kernel_cumul_fixture. Qed.

Example kernel_cumulativity_raises_the_codomain_of_a_product :
  kernel_cumul [] (Ast.tProd label direct_B ty)
    (Ast.tProd label direct_B (Ast.tSort Sort.type1)) ↦ Some true.
Proof. kernel_cumul_fixture. Qed.

Example kernel_conversion_discriminates_compact_naturals_before_exposure :
  kernel_compare [] (Ast.tNat ln_test_nat (NatLit.of_N 100000%N))
    (Ast.tNat ln_test_nat (NatLit.of_N 99999%N)) ↦ Some false.
Proof. kernel_compare_fixture. Qed.

Example kernel_conversion_discriminates_distinct_primitive_integers :
  kernel_compare [] (Ast.tInt 0%uint63) (Ast.tInt 1%uint63) ↦ Some false.
Proof. kernel_compare_fixture. Qed.

Example kernel_conversion_checks_record_eta_in_application_arguments :
  KConv.run unit_eta_env template_exact_universes (fun _ => false)
    (KFull.read_context (Ast.Env.vass label (Ast.tProd label unit_eta_type ty) :: unit_eta_context))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 1]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2])) ↦ Some true.
Proof. cbv zeta. kernel_compare_fixture. Qed.

Example kernel_conversion_compares_record_fields_from_a_right_local :
  KConv.run direct_parameterized_env template_exact_universes (fun _ => false)
    (KFull.read_context parameterized_eta_context)
    (KFull.read 1 parameterized_eta_expansion) (KFull.read 1 (Ast.tRel 0)) ↦ Some true.
Proof. kernel_compare_fixture. Qed.

Example kernel_conversion_at_a_unit_record_accepts_distinct_locals :
  KConv.run_at_carrier unit_eta_env template_exact_universes (fun _ => false)
    (KFull.read_context unit_eta_context) Sort.type0 (KFull.read 2 unit_eta_type)
    (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof. apply hasdef_ret. Qed.

Example kernel_conversion_at_a_record_compares_its_encoded_fields :
  KConv.run_at_carrier direct_parameterized_env template_exact_universes (fun _ => false)
    (KFull.read_context parameterized_eta_context) Sort.type0 (KFull.read 1 parameterized_eta_type)
    (KFull.read 1 (Ast.tRel 0)) (KFull.read 1 parameterized_eta_expansion) ↦ Some true.
Proof.
  unfold KConv.run_at_carrier, parameterized_eta_context, parameterized_eta_type,
    parameterized_eta_expansion.
  eapply hasdef_bind.
  - kernel_compare_fixture.
  - apply hasdef_ret.
Qed.

Example kernel_conversion_exposes_a_function_carrier_before_eta :
  let carrier := Ast.tProd label direct_B direct_B in
  let ctx := [Ast.Env.vass label carrier] in
  KConv.run_at_type direct_env template_exact_universes (fun _ => false)
    (KFull.read_context ctx) Sort.type0
    (KFull.read 1 (Ast.tLetIn label carrier ty (Ast.tRel 0)))
    (KFull.read 1 (Ast.tRel 0))
    (KFull.read 1 (Ast.tLambda label direct_B (Ast.tApp (Ast.tRel 1) [Ast.tRel 0])))
    ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_at_type.
  eapply hasdef_bind.
  - apply KSubst.reduce_head_execution. eapply KSubst.head_advance.
    + reflexivity.
    + apply KSubst.head_stable. reflexivity.
  - let application := constr:(Ast.tApp (Ast.tRel 1) [Ast.tRel 0]) in
    change (kernel_compare [Ast.Env.vass label direct_B;
      Ast.Env.vass label (Ast.tProd label direct_B direct_B)] application application ↦ Some true).
    kernel_compare_fixture.
Qed.

Example kernel_singleton_head_reduction_restarts_after_a_guard_accepts :
  KConv.reduce_with_singleton direct_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) Relevant (KFull.read 1 kernel_singleton_case)
    ↦ KFull.read 1 direct_true.
Proof.
  eapply KConv.reduce_with_singleton_advance.
  - apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
  - unfold KConv.run_singleton, KSubst.contract_singleton_in_head, KSubst.contract_singleton.
    eapply hasdef_bind; [kernel_compare_fixture|apply hasdef_ret].
  - eapply KConv.reduce_with_singleton_stop.
    + apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
    + apply hasdef_ret.
Qed.

Example kernel_singleton_head_reduction_descends_through_a_relevant_case :
  let wrap receiver :=
    Ast.tCase ln_case_info ln_case_predicate receiver
      [ln_case_branch direct_false; ln_case_branch direct_true] in
  KConv.reduce_with_singleton direct_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 (wrap kernel_singleton_case)) ↦ KFull.read 1 direct_true.
Proof.
  cbv zeta.
  eapply KConv.reduce_with_singleton_advance.
  - apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
  - unfold KConv.run_singleton.
    eapply hasdef_bind.
    + unfold KSubst.contract_singleton.
      eapply hasdef_bind; [kernel_compare_fixture|apply hasdef_ret].
    + apply hasdef_ret.
  - eapply KConv.reduce_with_singleton_stop.
    + apply KSubst.reduce_head_execution.
      eapply KSubst.head_advance; [reflexivity|].
      apply KSubst.head_stable. reflexivity.
    + apply hasdef_ret.
Qed.

Example kernel_singleton_head_reduction_descends_through_a_projection :
  let record := direct_parameterized_box direct_B direct_true in
  let singleton :=
    match kernel_singleton_case with
    | Ast.tCase info predicate receiver _ =>
      Ast.tCase info
        {| Ast.puinst := predicate.(Ast.puinst); Ast.pparams := predicate.(Ast.pparams);
           Ast.pcontext := predicate.(Ast.pcontext); Ast.preturn := direct_parameterized_type direct_B;
           Ast.pinvert := predicate.(Ast.pinvert) |}
        receiver [ln_case_branch record]
    | term => term
    end in
  KConv.reduce_with_singleton direct_parameterized_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 (Ast.tProj direct_parameterized_projection singleton))
    ↦ KFull.read 1 direct_true.
Proof.
  cbv zeta.
  eapply KConv.reduce_with_singleton_advance.
  - apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
  - unfold KConv.run_singleton.
    eapply hasdef_bind.
    + unfold KSubst.contract_singleton.
      eapply hasdef_bind; [kernel_compare_fixture|apply hasdef_ret].
    + apply hasdef_ret.
  - eapply KConv.reduce_with_singleton_stop.
    + apply KSubst.reduce_head_execution.
      eapply KSubst.head_advance; [reflexivity|].
      apply KSubst.head_stable. reflexivity.
    + apply hasdef_ret.
Qed.

Example kernel_singleton_head_reduction_descends_through_an_application_head :
  let identity := Ast.tLambda label direct_B (Ast.tRel 0) in
  let singleton :=
    match kernel_singleton_case with
    | Ast.tCase info predicate receiver _ =>
      Ast.tCase info
        {| Ast.puinst := predicate.(Ast.puinst); Ast.pparams := predicate.(Ast.pparams);
           Ast.pcontext := predicate.(Ast.pcontext); Ast.preturn := Ast.tProd label direct_B direct_B;
           Ast.pinvert := predicate.(Ast.pinvert) |}
        receiver [ln_case_branch identity]
    | term => term
    end in
  KConv.reduce_with_singleton direct_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 (Ast.mkApps singleton [direct_true]))
    ↦ KFull.read 1 direct_true.
Proof.
  cbv zeta.
  eapply KConv.reduce_with_singleton_advance.
  - apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
  - unfold KConv.run_singleton.
    eapply hasdef_bind.
    + unfold KSubst.contract_singleton.
      eapply hasdef_bind; [kernel_compare_fixture|apply hasdef_ret].
    + apply hasdef_ret.
  - eapply KConv.reduce_with_singleton_stop.
    + apply KSubst.reduce_head_execution.
      eapply KSubst.head_advance; [reflexivity|].
      apply KSubst.head_stable. reflexivity.
    + apply hasdef_ret.
Qed.

Example kernel_singleton_head_reduction_descends_through_the_selected_fix_argument :
  KConv.reduce_with_singleton direct_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [kernel_singleton_case]))
    ↦ KFull.read 1 direct_true.
Proof.
  eapply KConv.reduce_with_singleton_advance.
  - apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
  - unfold KConv.run_singleton.
    eapply hasdef_bind.
    + unfold KSubst.contract_singleton.
      eapply hasdef_bind; [kernel_compare_fixture|apply hasdef_ret].
    + apply hasdef_ret.
  - eapply KConv.reduce_with_singleton_stop.
    + apply KSubst.reduce_head_execution.
      eapply KSubst.head_advance; [reflexivity|].
      eapply KSubst.head_advance; [reflexivity|].
      apply KSubst.head_stable. reflexivity.
    + apply hasdef_ret.
Qed.

Example kernel_singleton_head_reduction_descends_through_the_selected_quotient_argument :
  let declarations := List.app QuotFixture.quot_test_declarations direct_env in
  let universes := template_environment_universes UnivConstraintSet.empty
    QuotFixture.quot_test_retro (template_summary_of declarations) in
  let quotient := Ast.mkApps
    (Ast.tConst QuotFixture.quot_kn [QuotFixture.quot_test_set])
    [QuotFixture.quot_test_bool; QuotFixture.quot_test_r] in
  let singleton :=
    match kernel_singleton_case with
    | Ast.tCase ci p receiver _ =>
        Ast.tCase ci {| Ast.puinst := Ast.puinst p; Ast.pparams := Ast.pparams p;
          Ast.pcontext := Ast.pcontext p; Ast.preturn := quotient;
          Ast.pinvert := Ast.pinvert p |} receiver [ln_case_branch QuotFixture.quot_test_mk]
    | other => other
    end in
  let with_argument := fun replacement =>
    match QuotFixture.quot_test_lift with
    | Ast.tApp fn [a; r; b; h; respects; _] =>
        Ast.tApp fn [a; r; b; h; respects; replacement]
    | other => other
    end in
  KSubst.contract_singleton_in_head declarations universes (fun _ _ _ => p_ret (Some true))
    (KFull.read_context kernel_singleton_context) Relevant (KFull.read 1 (with_argument singleton))
    ↦ Some (KFull.read 1 (with_argument QuotFixture.quot_test_mk)).
Proof.
  cbv beta zeta iota.
  unfold KSubst.contract_singleton_in_head.
  eapply hasdef_bind.
  - unfold KSubst.contract_singleton.
    eapply hasdef_bind; apply hasdef_ret.
  - apply hasdef_ret.
Qed.

Example kernel_conversion_observes_guarded_singleton_reduction :
  KConv.run_with_singleton direct_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) (KFull.read 1 kernel_singleton_case)
    (KFull.read 1 direct_true) ↦ Some true.
Proof.
  unfold KConv.run_with_singleton, KConv.run_with_head.
  lazymatch goal with
  | |- (@computational_pfix ?Q ?B ?step ?q) ↦ ?result =>
    apply (proj1 (@computational_pfix_graph_iff Q B step q result))
  end.
  unfold graph.
  lazymatch goal with
  | |- @orec_graph ?Q ?B ?step ?q _ ?result =>
    destruct kernel_singleton_head_reduction_restarts_after_a_guard_accepts as [ready observed];
    refine (@grd_graph Q B step q _ _ result ready _);
    rewrite (observed ready); clear ready observed;
    kernel_comparison_graph
  end.
Qed.

Local Ltac enter_coupled_graph :=
  lazymatch goal with
  | |- (@computational_pfix ?Q ?B ?step ?q) ↦ ?result =>
    apply (proj1 (@computational_pfix_graph_iff Q B step q result))
  end;
  unfold graph.

Local Ltac coupled_plain_head ds un policy locals rel input :=
  let next_step := eval hnf in (KSubst.head_step ds un policy locals rel input) in
  lazymatch next_step with
  | Some ?next => coupled_plain_head ds un policy locals rel next
  | None => input
  end.

Local Ltac coupled_plain_reduction :=
  solve [apply KSubst.head_stable; reflexivity
        |eapply KSubst.head_advance; [reflexivity|coupled_plain_reduction]].

Local Ltac coupled_graph_using allow_request :=
  lazymatch goal with
  | |- @orec_graph ?Q ?B ?step ?q ?tree ?result =>
    let tree := eval hnf in tree in
    change (@orec_graph Q B step q tree result);
    lazymatch tree with
    | o_ret ?answer => exact (@ret_graph Q B step q answer)
    | o_grd (defined (RefLeaves.head ?ds ?un (RefLeaves.reference_leaves ?lg) ?ctx ?rel ?input)) _ =>
        let reply := fresh "reply" in evar (reply : KFull.term);
        let seen := fresh "seen" in
        assert (seen : RefLeaves.head ds un (RefLeaves.reference_leaves lg) ctx rel input ↦ reply);
        [unfold reply, RefLeaves.head, RefLeaves.run;
         apply NS.short_run_cached_request_spec;
         enter_coupled_graph; coupled_graph_using allow_request
        |let ready := fresh "ready" in destruct seen as [ready seen];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (seen ready); subst reply; clear seen ready; coupled_graph_using allow_request]
    | o_grd (defined (RefLeaves.sorted ?ds ?un ?leaf ?ctx ?lhs ?rhs)) _ =>
        let reply := fresh "reply" in evar (reply : option bool);
        let seen := fresh "seen" in
        assert (seen : RefLeaves.sorted ds un leaf ctx lhs rhs ↦ reply);
        [unfold reply, RefLeaves.sorted, RefLeaves.run;
         apply NS.short_run_cached_request_spec;
         enter_coupled_graph; coupled_graph_using allow_request
        |let ready := fresh "ready" in destruct seen as [ready seen];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (seen ready); subst reply; clear seen ready; coupled_graph_using allow_request]
    | o_grd (defined (RefLeaves.reference_leaf ?ds ?un ?ctx ?lhs ?rhs)) _ =>
        let seen := fresh "seen" in
        let verdict := fresh "verdict" in evar (verdict : option bool);
        assert (seen : RefLeaves.reference_leaf ds un ctx lhs rhs ↦ verdict);
        [unfold verdict, RefLeaves.reference_leaf, template_types_conv;
         apply template_split_graph_value; solve_partial_graph
        |let ready := fresh "ready" in destruct seen as [ready seen];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (seen ready); subst verdict; clear seen ready; coupled_graph_using allow_request]
    | o_grd (defined (RefLeaves.arithmetic_leaf_reference ?ds ?un ?vs ?vi ?lg ?ctx ?lhs ?rhs)) _ =>
        let seen := fresh "seen" in
        let verdict := fresh "verdict" in evar (verdict : option bool);
        assert (seen : RefLeaves.arithmetic_leaf_reference ds un vs vi lg ctx lhs rhs ↦ verdict);
        [unfold verdict, RefLeaves.arithmetic_leaf_reference, template_types_conv;
         apply template_split_graph_value; solve_partial_graph
        |let ready := fresh "ready" in destruct seen as [ready seen];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (seen ready); subst verdict; clear seen ready; coupled_graph_using allow_request]
    | o_grd (defined (KSubst.reduce_head ?ds ?un ?policy ?locals ?rel ?input)) _ =>
        let residual := coupled_plain_head ds un policy locals rel input in
        let observed := fresh "observed" in
        assert (observed : KSubst.reduce_head ds un policy locals rel input ↦ residual);
        [apply KSubst.reduce_head_execution; coupled_plain_reduction
        |let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_grd (defined (KConv.expose_coupled ?ds ?un ?policy ?locals ?rel ?input)) _ =>
        let residual := fresh "residual" in
        evar (residual : KFull.term);
        let observed := fresh "observed" in
        assert (observed : KConv.expose_coupled ds un policy locals rel input ↦ residual);
        [unfold residual, KConv.expose_coupled;
         enter_coupled_graph; coupled_graph_using allow_request
        |unfold residual in observed; clear residual;
         let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_grd (defined (KConv.run_coupled ?ds ?un ?policy ?locals ?lhs ?rhs)) _ =>
        let observed := fresh "observed" in
        assert (observed : KConv.run_coupled ds un policy locals lhs rhs ↦ Some true);
        [unfold KConv.run_coupled;
         enter_coupled_graph; coupled_graph_using allow_request
        |let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_grd (defined (KConv.run_coupled_sorted ?ds ?un ?policy ?locals ?lhs ?rhs)) _ =>
        let observed := fresh "observed" in
        assert (observed : KConv.run_coupled_sorted ds un policy locals lhs rhs ↦ Some true);
        [unfold KConv.run_coupled_sorted;
         enter_coupled_graph; coupled_graph_using allow_request
        |let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_grd (defined (KConv.expose_cached ?ds ?un ?policy ?locals ?rel ?input)) _ =>
        let residual := fresh "residual" in
        evar (residual : KFull.term);
        let observed := fresh "observed" in
        assert (observed : KConv.expose_cached ds un policy locals rel input ↦ residual);
        [unfold residual, KConv.expose_cached, KConv.share_ln_exposure; apply KConv.run_cached_request_spec;
         enter_coupled_graph; coupled_graph_using allow_request
        |unfold residual in observed; clear residual;
         let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_grd (defined (NS.run_short ?guard ?fuel ?ds ?un ?policy ?vs ?vi ?locals ?lhs ?rhs)) _ =>
        let observed := fresh "observed" in
        assert (observed : NS.run_short guard fuel ds un policy vs vi locals lhs rhs ↦ Some true);
        [unfold NS.run_short; apply NS.run_short_request_spec;
         enter_coupled_graph; coupled_graph_using allow_request
        |let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_grd (defined (NS.run_short_sorted ?guard ?fuel ?ds ?un ?policy ?vs ?vi ?locals ?lhs ?rhs)) _ =>
        let observed := fresh "observed" in
        assert (observed : NS.run_short_sorted guard fuel ds un policy vs vi locals lhs rhs ↦ Some true);
        [unfold NS.run_short_sorted; apply NS.run_short_request_spec;
         enter_coupled_graph; coupled_graph_using allow_request
        |let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_rec ?request ?next =>
        allow_request request; eapply (@rec_graph Q B step q request next); coupled_graph_using allow_request
    end
  end.

Local Ltac coupled_graph := coupled_graph_using ltac:(fun _ => idtac).

Example kernel_cached_exposure_checks_local_definition :
  let input := KFull.read 1 (Ast.tRel 0) in
  let locals body := KFull.read_context [TemplateBasicAst.mkdecl label (Some body) direct_B] in
  let entry := {| KConv.cached_locals := locals direct_true;
                 KConv.cached_subject := input;
                 KConv.cached_residual := KFull.read 1 direct_true |} in
  (KConv.find_exposure (locals direct_true) input [entry] = Some (KFull.read 1 direct_true)) /\
  (KConv.find_exposure (locals direct_false) input [entry] = None).
Proof. split; reflexivity. Qed.

Example kernel_coupled_comparison_observes_singleton_guard :
  KConv.run_coupled direct_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) (KFull.read 1 kernel_singleton_case)
    (KFull.read 1 direct_true) ↦ Some true.
Proof.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example ln_only_head_exposure_compares_the_singleton_guard :
  RefLeaves.head direct_env template_exact_universes (RefLeaves.ln_only (fun _ _ _ => true))
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 kernel_singleton_case) ↦ KFull.read 1 direct_true.
Proof.
  unfold RefLeaves.head, KConv.expose_cached.
  apply KConv.run_cached_request_spec.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_uses_an_opaque_record_argument_carrier :
  let name := TemplateDirectDeclarationTests.declaration_test_kn "opaque_unit"%bs in
  let opaque := TemplateDirectDeclarationTests.declaration_test_constant unit_eta_type None in
  let declarations := (name, Ast.Env.ConstantDecl opaque) :: unit_eta_env in
  let ctx := [Ast.Env.vass label (Ast.tProd label unit_eta_type ty)] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    (KFull.read_context ctx)
    (KFull.read 1 (Ast.mkApps (Ast.tRel 0) [Ast.tConst name []]))
    (KFull.read 1 (Ast.mkApps (Ast.tRel 0) [Ast.tConstruct direct_wrapper 0 []])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_observes_a_nonempty_record_eta_walk :
  let locals := KFull.read_context [Ast.Env.vass label parameterized_eta_type] in
  KConv.run_coupled direct_parameterized_env template_exact_universes (fun _ => false)
    locals (KFull.read 1 (Ast.tRel 0)) (KFull.read 1 parameterized_eta_expansion) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_uses_the_right_record_carrier :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let identity := Ast.tFix [ln_recursive_identity] 0 in
  let receiver := Ast.tApp identity [Ast.tApp identity [direct_true]] in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    receiver [ln_case_branch product; ln_case_branch product] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 2 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 1]))
    (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_fixpoint_carrier :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier_function :=
    {| TemplateBasicAst.dname := label;
       TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
       TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
       TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [carrier_function] 0) [direct_true] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_case_in_a_fixpoint_carrier :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let result := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    direct_true [ln_case_branch product; ln_case_branch product] in
  let carrier_function :=
    {| TemplateBasicAst.dname := label;
       TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
       TemplateBasicAst.dbody := Ast.tLambda label direct_B result;
       TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [carrier_function] 0) [direct_true] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_fixpoint_carrier_after_argument_reduction :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier_function :=
    {| TemplateBasicAst.dname := label;
       TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
       TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
       TemplateBasicAst.rarg := 0 |} in
  let argument := Ast.tApp (Ast.tLambda label direct_B (Ast.tRel 0)) [direct_true] in
  let carrier := Ast.tApp (Ast.tFix [carrier_function] 0) [argument] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_fixpoint_carrier_with_a_case_argument :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier_function :=
    {| TemplateBasicAst.dname := label;
       TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
       TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
       TemplateBasicAst.rarg := 0 |} in
  let argument := ln_case [ln_case_branch direct_true; ln_case_branch direct_false] in
  let carrier := Ast.tApp (Ast.tFix [carrier_function] 0) [argument] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_projected_case_in_a_fixpoint_argument :
  let declarations := (unit_eta_env ++ direct_parameterized_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier_function :=
    {| TemplateBasicAst.dname := label;
       TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
       TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
       TemplateBasicAst.rarg := 0 |} in
  let field := ln_case [ln_case_branch direct_true; ln_case_branch direct_true] in
  let argument := Ast.tProj direct_parameterized_projection (direct_parameterized_box direct_B field) in
  let carrier := Ast.tApp (Ast.tFix [carrier_function] 0) [argument] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_projected_case_behind_nested_aliases :
  let field := ln_case [ln_case_branch direct_true; ln_case_branch direct_true] in
  let inner_name := TemplateDirectDeclarationTests.declaration_test_kn "inner_box_alias"%bs in
  let inner_alias := TemplateDirectDeclarationTests.declaration_test_constant
    (direct_parameterized_type direct_B) (Some (direct_parameterized_box direct_B field)) in
  let inner_projection := Ast.tProj direct_parameterized_projection (Ast.tConst inner_name []) in
  let name := TemplateDirectDeclarationTests.declaration_test_kn "box_alias"%bs in
  let alias := TemplateDirectDeclarationTests.declaration_test_constant
    (direct_parameterized_type direct_B) (Some (direct_parameterized_box direct_B inner_projection)) in
  let declarations := ((name, Ast.Env.ConstantDecl alias) ::
    (inner_name, Ast.Env.ConstantDecl inner_alias) :: unit_eta_env ++ direct_parameterized_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let function := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
    TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
    TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [function] 0)
    [Ast.tProj direct_parameterized_projection (Ast.tConst name [])] in
  let locals := [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
    Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context locals)
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_carrier_with_a_compact_nat_case :
  let nat_name := TemplateDirectDeclarationTests.declaration_test_kn "Nat"%bs in
  let nat_family := mkInd nat_name 0 in
  let nat_env := [(nat_name, Ast.Env.InductiveDecl
    (direct_block Finite (direct_ind_body "Nat"%bs Sort.type0 Relevant
      [direct_ctor "zero"%bs (Ast.tRel 0) 0;
       direct_ctor "succ"%bs (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)) 1] [])))] in
  let argument := Ast.tCase
    {| ci_ind := nat_family; ci_npar := 0; ci_relevance := Relevant |}
    ln_case_predicate (Ast.tNat nat_family (NatLit.of_N 0))
    [ln_case_branch direct_true; {| Ast.bcontext := [label]; Ast.bbody := direct_false |}] in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let function := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
    TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
    TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [function] 0) [argument] in
  let locals := [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
    Ast.Env.vass label unit_eta_type] in
  let declarations := (nat_env ++ unit_eta_env ++ direct_parameterized_env)%list in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context locals)
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_recursive_application_carrier :
  let nat_name := TemplateDirectDeclarationTests.declaration_test_kn "Nat"%bs in
  let nat_family := mkInd nat_name 0 in
  let nat_env := [(nat_name, Ast.Env.InductiveDecl
    (direct_block Finite (direct_ind_body "Nat"%bs Sort.type0 Relevant
      [direct_ctor "zero"%bs (Ast.tRel 0) 0;
       direct_ctor "succ"%bs (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)) 1] [])))] in
  let nat_type := Ast.tInd nat_family [] in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let predicate := {| Ast.puinst := []; Ast.pparams := [];
    Ast.pcontext := [label]; Ast.preturn := ty; Ast.pinvert := Some [] |} in
  let function := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd label nat_type ty;
    TemplateBasicAst.dbody := Ast.tLambda label nat_type (Ast.tCase
      {| ci_ind := nat_family; ci_npar := 0; ci_relevance := Relevant |}
      predicate (Ast.tRel 0)
      [ln_case_branch product;
       {| Ast.bcontext := [label]; Ast.bbody := Ast.tApp (Ast.tRel 2) [Ast.tRel 0] |}]);
    TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [function] 0) [Ast.tNat nat_family (NatLit.of_N 1)] in
  let locals := [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
    Ast.Env.vass label unit_eta_type] in
  let declarations := (nat_env ++ unit_eta_env ++ direct_parameterized_env)%list in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context locals)
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_guarded_singleton_application_carrier :
  let proof_label := mkBindAnn nAnon Irrelevant in
  let carrier := Ast.tCase
    {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := [];
       Ast.pcontext := [proof_label; label]; Ast.preturn := ty;
       Ast.pinvert := Some [direct_true] |}
    (Ast.tRel 0) [ln_case_branch (Ast.tProd label unit_eta_type unit_eta_type)] in
  let locals :=
    [Ast.Env.vass label (Ast.lift0 2 carrier); Ast.Env.vass label (Ast.lift0 1 carrier);
     Ast.Env.vass label unit_eta_type;
     Ast.Env.vass proof_label (Ast.mkApps (Ast.tInd direct_proof []) [direct_true])] in
  KConv.run_coupled (unit_eta_env ++ direct_env)%list template_exact_universes (fun _ => true)
    (KFull.read_context locals)
    (KFull.read 4 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 4 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_guarded_singleton_projection_carrier :
  let proof_label := mkBindAnn nAnon Irrelevant in
  let carrier := Ast.tCase
    {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := [];
       Ast.pcontext := [proof_label; label]; Ast.preturn := ty;
       Ast.pinvert := Some [direct_true] |}
    (Ast.tRel 0) [ln_case_branch (direct_parameterized_type unit_eta_type)] in
  let locals :=
    [Ast.Env.vass label (Ast.lift0 1 carrier); Ast.Env.vass label carrier;
     Ast.Env.vass proof_label (Ast.mkApps (Ast.tInd direct_proof []) [direct_true])] in
  KConv.run_coupled (unit_eta_env ++ direct_parameterized_env)%list
    template_exact_universes (fun _ => true) (KFull.read_context locals)
    (KFull.read 3 (Ast.tProj direct_parameterized_projection (Ast.tRel 0)))
    (KFull.read 3 (Ast.tProj direct_parameterized_projection (Ast.tRel 1))) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Local Definition nested_singleton_type_case index motive receiver body :=
  Ast.tCase
    {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := [];
       Ast.pcontext := [irrelevant_label; label]; Ast.preturn := motive;
       Ast.pinvert := Some [index] |}
    receiver [ln_case_branch body].

Local Definition nested_singleton_sort_carrier :=
  let higher := Ast.tSort (Sort.super Sort.type0) in
  let top := Ast.tSort (Sort.super (Sort.super Sort.type0)) in
  nested_singleton_type_case direct_true
    (nested_singleton_type_case (Ast.tRel 1) top (Ast.tRel 0) higher) (Ast.tRel 0) ty.

Local Definition nested_singleton_sort_locals :=
  ([Ast.Env.vass label (Ast.lift0 1 nested_singleton_sort_carrier);
   Ast.Env.vass label nested_singleton_sort_carrier] ++ kernel_singleton_context)%list.

Local Definition nested_singleton_sort_guard :=
  KSubst.prepare_singleton_request direct_env template_exact_universes
    (KFull.read_context nested_singleton_sort_locals) Relevant
    (KFull.read 3 (Ast.lift0 2 nested_singleton_sort_carrier)).

Local Fixpoint counted_trace_cost (trace : test_trace) : nat :=
  match trace with
  | trace_ret => 1
  | trace_call called rest => S (counted_trace_cost called + counted_trace_cost rest)
  end.

Local Lemma counted_trace_execution {Q R}
    (step : forall q : Q, orec Q R (R q)) trace :
  forall q (tree : orec Q R (R q)) answer,
    trace_run step trace tree = Some answer ->
    TemplateDeltaFreeTotality.execution_work step tree answer (counted_trace_cost trace).
Proof.
  induction trace as [|called IHcall rest IHrest]; intros q tree answer ran;
    destruct tree as [value|condition next|query next];
    cbn [trace_run counted_trace_cost] in *; try discriminate ran.
  - injection ran as <-. constructor.
  - destruct (trace_run step called (step query)) as [intermediate|] eqn:child;
      try discriminate ran.
    exact (@TemplateDeltaFreeTotality.work_call Q R step q query next intermediate answer
      (counted_trace_cost called) (counted_trace_cost rest)
      (IHcall query _ intermediate child) (IHrest q _ answer ran)).
Qed.

Local Ltac counted_execution :=
  lazymatch goal with
  | |- @TemplateDeltaFreeTotality.execution_work ?Q ?R ?step ?q ?tree ?answer ?cost =>
    trace_certificate step tree ltac:(fun value trace =>
      refine (@counted_trace_execution Q R step trace q tree answer _);
      vm_compute; reflexivity)
  end.

(** The reference comparison of two distinct relatives does not expose
    their declaration types. LN carrier inference exposes the left
    declaration type, whose singleton guard has more reference work. *)
Example nested_singleton_carrier_guard_exceeds_sorted_comparison_work :
  match nested_singleton_sort_guard with
  | None => False
  | Some request =>
    let backend := template_completed_backend direct_env template_exact_universes in
    request.(KSubst.singleton_locals) = KFull.read_context nested_singleton_sort_locals /\
    TemplateDeltaFreeWork.split_calls direct_env template_exact_universes backend
      (split_compare nested_singleton_sort_locals ty (Sort.super Sort.type0)
        nested_singleton_sort_locals ty (Sort.super Sort.type0) (Ast.tRel 0) (Ast.tRel 1))
      (Some false) 11 /\
    TemplateDeltaFreeWork.local_calls direct_env template_exact_universes backend
      (request_compare nested_singleton_sort_locals ty (Sort.super Sort.type0)
        (KFull.close 3 request.(KSubst.singleton_left))
        (KFull.close 3 request.(KSubst.singleton_right))) (Some true) 41
  end.
Proof.
  cbv zeta.
  unfold nested_singleton_sort_guard.
  cbn.
  split; [reflexivity|].
  split.
  - unfold TemplateDeltaFreeWork.split_calls. counted_execution.
  - unfold TemplateDeltaFreeWork.local_calls, TemplateDeltaFreeWork.split_calls.
    counted_execution.
Qed.

(** The generic comparison reaches a carrier exposure before deciding
    that the two neutral variables differ. Its next edge is the singleton
    guard whose separate reference count is 41. *)
Example generic_comparison_reaches_the_nested_carrier_guard :
  let locals := KFull.read_context nested_singleton_sort_locals in
  let carrier := KFull.read 3 (Ast.lift0 2 nested_singleton_sort_carrier) in
  let child := partial_lt (KConv.kernel_step direct_env template_exact_universes (fun _ => false)) in
  let query := KConv.comparison_request
    (KConv.compare locals (KFull.read 3 (Ast.tRel 0)) (KFull.read 3 (Ast.tRel 1))) in
  let expose := KConv.exposure_request locals Relevant carrier in
  match nested_singleton_sort_guard with
  | None => False
  | Some request =>
    child expose query /\
    child (KConv.sorted_comparison_request request.(KSubst.singleton_locals)
      request.(KSubst.singleton_left) request.(KSubst.singleton_right)) expose
  end.
Proof.
  cbv zeta.
  unfold nested_singleton_sort_guard.
  cbn.
  split.
  - unfold partial_lt.
    repeat lazymatch goal with
    | |- @orec_lt ?Q ?B ?step ?q ?child ?tree =>
      let tree := eval hnf in tree in
      lazymatch tree with o_rec ?req ?next =>
        first [exact (@top_lt Q B step q req next)
              |eapply (@rec_lt Q B step q req next); [unfold graph; coupled_graph|]]
      end
    end.
  - pose (carrier := KFull.read 3 (Ast.lift0 2 nested_singleton_sort_carrier)).
    assert (seen : KSubst.reduce_head direct_env template_exact_universes (fun _ => false)
      (KFull.read_context nested_singleton_sort_locals) Relevant carrier ↦ carrier)
      by (apply KSubst.reduce_head_execution; coupled_plain_reduction).
    unfold partial_lt.
    lazymatch goal with
    | |- @orec_lt ?Q ?B ?step ?parent ?child _ =>
      apply (proj2 (KConv.lift_bind_edges direct_env template_exact_universes
        (fun _ => false) parent child
        (KSubst.reduce_head direct_env template_exact_universes (fun _ => false)
          (KFull.read_context nested_singleton_sort_locals) Relevant carrier)
        (KConv.after_ordinary direct_env template_exact_universes
          (KFull.read_context nested_singleton_sort_locals))))
    end.
    exists carrier. split; [exact seen|].
    lazymatch goal with
    | |- @orec_lt ?Q ?B ?step ?request _ ?tree =>
      let tree := eval hnf in tree in
      lazymatch tree with o_rec ?req ?next => exact (@top_lt Q B step request req next) end
    end.
Qed.

(** A split comparison unfolds the right relative in its source context.
    Opening the same operand in the left telescope reaches a singleton whose
    guard alone costs more reference steps than the split comparison. *)
Example case_telescope_target_guard_exceeds_split_comparison_work :
  let higher := Ast.tSort (Sort.super Sort.type0) in
  let ctx body := Ast.Env.vdef label body higher :: kernel_singleton_context in
  let target := ctx nested_singleton_sort_carrier in
  let source := ctx ty in
  let backend := template_completed_backend direct_env template_exact_universes in
  let input := Ast.mkApps (Ast.tLambda label higher (Ast.tRel 0)) [Ast.tRel 0] in
  match KSubst.prepare_singleton_request direct_env template_exact_universes
    (KFull.read_context target) Relevant (KFull.read 2 (Ast.lift0 1 nested_singleton_sort_carrier)) with
  | None => False
  | Some request =>
    request.(KSubst.singleton_locals) = KFull.read_context target /\
    KSubst.reduce_head direct_env template_exact_universes (fun _ => true) (KFull.read_context target)
      Relevant (KFull.read 2 input) ↦ KFull.read 2 (Ast.lift0 1 nested_singleton_sort_carrier) /\
    TemplateDeltaFreeWork.split_calls direct_env template_exact_universes backend
      (split_compare target ty (Sort.super Sort.type0) source ty (Sort.super Sort.type0) ty input)
      (Some true) 15 /\
    TemplateDeltaFreeWork.local_calls direct_env template_exact_universes backend
      (request_compare target ty (Sort.super Sort.type0)
        (KFull.close 2 request.(KSubst.singleton_left))
        (KFull.close 2 request.(KSubst.singleton_right))) (Some true) 41 /\
    TemplateDeltaFreeWork.local_calls direct_env template_exact_universes backend
      (request_whnf target input) (Some ty) 51
  end.
Proof.
  cbv zeta. cbn. split; [reflexivity|]. split; [|split; [|split]].
  - apply KSubst.reduce_head_execution. coupled_plain_reduction.
  - unfold TemplateDeltaFreeWork.split_calls. counted_execution.
  - unfold TemplateDeltaFreeWork.local_calls, TemplateDeltaFreeWork.split_calls. counted_execution.
  - unfold TemplateDeltaFreeWork.local_calls, TemplateDeltaFreeWork.split_calls. counted_execution.
Qed.

(** These definitions have the same final sort. The selected telescope
    nonetheless introduces a recursive sorted call absent from the source. *)
Example changed_telescope_adds_an_ln_guard_call :
  let fields body := KFull.read_context
    (Ast.Env.vdef label body (Ast.tSort (Sort.super Sort.type0)) :: kernel_singleton_context) in
  let input := KFull.read 2 (Ast.mkApps
    (Ast.tLambda label (Ast.tSort (Sort.super Sort.type0)) (Ast.tRel 0)) [Ast.tRel 0]) in
  let step := KConv.kernel_step direct_env template_exact_universes (fun _ => true) in
  let expose body := KConv.exposure_request (fields body) Relevant input in
  KConv.bounded_call_depth step 1 (expose ty) /\
  ~ KConv.bounded_call_depth step 1 (expose nested_singleton_sort_carrier).
Proof.
  cbv zeta. split.
  - intros child edge.
    unfold partial_lt in edge. cbn [KConv.kernel_step KConv.expose_in_kernel o_lift orec_bind] in edge.
    lazymatch type of edge with
    | @orec_lt ?Q ?B ?step ?request _ (o_grd ?P ?next) =>
      destruct (@orec_lt_guard_inv Q B step request child P next edge) as [ready tail]
    end.
    assert (seen : KSubst.reduce_head direct_env template_exact_universes (fun _ => true)
      (KFull.read_context (Ast.Env.vdef label ty
        (Ast.tSort (Sort.super Sort.type0)) :: kernel_singleton_context))
      Relevant (KFull.read 2 (Ast.mkApps
        (Ast.tLambda label (Ast.tSort (Sort.super Sort.type0)) (Ast.tRel 0)) [Ast.tRel 0]))
      ↦ KFull.read 2 ty)
      by (apply KSubst.reduce_head_execution; coupled_plain_reduction).
    rewrite (proj2 seen ready) in tail.
    lazymatch type of tail with
    | @orec_lt ?Q ?B ?step ?request _ ?tree =>
      let tree := eval hnf in tree in
      lazymatch tree with o_ret ?result =>
        exact (@orec_lt_ret_inv Q B step request child result tail)
      end
    end.
  - intro bounded.
    pose (exposed := KFull.read 2 (Ast.lift0 1 nested_singleton_sort_carrier)).
    assert (seen : KSubst.reduce_head direct_env template_exact_universes (fun _ => true)
      (KFull.read_context (Ast.Env.vdef label nested_singleton_sort_carrier
        (Ast.tSort (Sort.super Sort.type0)) :: kernel_singleton_context))
      Relevant (KFull.read 2 (Ast.mkApps
        (Ast.tLambda label (Ast.tSort (Sort.super Sort.type0)) (Ast.tRel 0)) [Ast.tRel 0]))
      ↦ exposed)
      by (apply KSubst.reduce_head_execution; coupled_plain_reduction).
    destruct seen as [ready equals].
    eapply bounded. unfold partial_lt.
    cbn [KConv.kernel_step KConv.expose_in_kernel o_lift orec_bind].
    lazymatch goal with
    | |- @orec_lt ?Q ?B ?step ?request _ (o_grd ?P ?next) =>
      refine (@guard_lt Q B step request P next ready _ _)
    end.
    rewrite (equals ready).
    lazymatch goal with
    | |- @orec_lt ?Q ?B ?step ?request _ ?tree =>
      let tree := eval hnf in tree in
      lazymatch tree with o_rec ?query ?next =>
        exact (@top_lt Q B step request query next)
      end
    end.
Qed.

(** The right motive reads the changed definition. In the source the read
    reaches the outer sort by ordinary reduction. In the selected telescope
    the same read executes the nested singleton guard before reaching it. *)
Example changed_telescope_guard_reaches_a_shared_sort :
  let prefix := KFull.read_context kernel_singleton_context in
  let fields body := [TemplateBasicAst.map_decl (KFull.read 1)
    (Ast.Env.vdef label body (Ast.tSort (Sort.super Sort.type0)))] in
  let input := KFull.read 2 (Ast.mkApps
    (Ast.tLambda label (Ast.tSort (Sort.super Sort.type0)) (Ast.tRel 0)) [Ast.tRel 0]) in
  let head := KFull.read 1 ty in
  let reached body := KConv.exposure_reaches_shared_head direct_env template_exact_universes
    (fun _ => true) prefix (fields body) input head in
  reached ty /\ reached nested_singleton_sort_carrier.
Proof.
  cbv zeta. split.
  - exists (KFull.read 2 (Ast.mkApps
      (Ast.tLambda label (Ast.tSort (Sort.super Sort.type0)) (Ast.tRel 0)) [Ast.tRel 0])).
    split; [apply KConv.singleton_prefix_refl|].
    apply KSubst.reduce_head_execution. coupled_plain_reduction.
  - exists (KFull.read 2 ty). split.
    + lazymatch goal with |- _ _ _ _ ?ctx _ _ =>
        let prepared := eval vm_compute in
          (KSubst.prepare_singleton_request direct_env template_exact_universes ctx Relevant
            (KFull.read 2 (Ast.lift0 1 nested_singleton_sort_carrier))) in
        lazymatch prepared with Some ?computed =>
          eapply KConv.singleton_prefix_advance with (plan := computed) (exposed := KFull.read 2 (Ast.lift0 1 nested_singleton_sort_carrier))
        end
      end.
      * apply KSubst.reduce_head_execution. coupled_plain_reduction.
      * reflexivity.
      * unfold KConv.run_coupled_sorted. enter_coupled_graph; coupled_graph.
      * reflexivity.
      * apply KConv.singleton_prefix_refl.
    + apply KSubst.reduce_head_execution. coupled_plain_reduction.
Qed.

Local Lemma shared_head_at_ordinary_stop (prefix fields : KFull.context) input head stop :
  KSubst.reduce_head direct_env template_exact_universes (fun _ => true)
    (List.app fields prefix) Relevant input ↦ stop ->
  KSubst.prepare_singleton_request direct_env template_exact_universes
    (List.app fields prefix) Relevant stop = None ->
  KConv.exposure_reaches_shared_head direct_env template_exact_universes (fun _ => true)
    prefix fields input head -> KFull.weaken (List.length prefix) (List.length fields) head = stop.
Proof.
  intros seen unavailable [last [steps final]].
  destruct steps as [input|input exposed plan next last ordinary prepared accepted advanced tail].
  - destruct seen as [defined fixed]. exact (eq_trans (eq_sym (proj2 final defined)) (fixed defined)).
  - destruct ordinary as [defined fixed].
    assert (same : exposed = stop) by exact (eq_trans (eq_sym (fixed defined)) (proj2 seen defined)).
    now rewrite same, unavailable in prepared.
Qed.

(** The two stored products compare equal, but weak-head exposure retains
    the beta-redex inside one codomain. A shared outer head is unavailable. *)
Example convertible_stored_products_have_distinct_outer_heads :
  let beta := Ast.mkApps (Ast.tLambda label (Ast.tSort (Sort.super Sort.type0)) (Ast.tRel 0)) [ty] in
  let product body := Ast.tProd label ty body in
  let fields body := KFull.read_context [Ast.Env.vdef label (product body) (Ast.tSort (Sort.super Sort.type0))] in
  let reached body head := KConv.exposure_reaches_shared_head direct_env template_exact_universes (fun _ => true)
    [] (fields body) (KFull.read 1 (Ast.tRel 0)) head in
  KConv.run_coupled_sorted direct_env template_exact_universes (fun _ => true) []
    (KFull.read 0 (product ty)) (KFull.read 0 (product beta)) ↦ Some true /\
  ~ exists head, reached ty head /\ reached beta head.
Proof.
  cbv zeta. split.
  - unfold KConv.run_coupled_sorted. enter_coupled_graph; coupled_graph.
  - intros [head [one two]].
    eapply shared_head_at_ordinary_stop in one.
    2: { apply KSubst.reduce_head_execution. coupled_plain_reduction. }
    2: { reflexivity. }
    eapply shared_head_at_ordinary_stop in two.
    2: { apply KSubst.reduce_head_execution. coupled_plain_reduction. }
    2: { reflexivity. }
    pose proof (distinct := eq_trans (eq_sym one) two). discriminate distinct.
Qed.

Example kernel_coupled_comparison_replays_the_nested_singleton_guard :
  KConv.run_coupled direct_env template_exact_universes (fun _ => false)
    (KFull.read_context nested_singleton_sort_locals)
    (KFull.read 3 (Ast.tRel 0)) (KFull.read 3 (Ast.tRel 1)) ↦ Some false.
Proof.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_record_eta_replays_a_stopped_local_with_a_singleton_carrier :
  let declarations := List.app unit_eta_env direct_env in
  let carrier := nested_singleton_type_case direct_true ty (Ast.tRel 0) unit_eta_type in
  let locals := KFull.read_context (Ast.Env.vass label carrier :: kernel_singleton_context) in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    locals (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tConstruct direct_wrapper 0 []))
    ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_sorted_comparison_skips_the_nested_singleton_carrier :
  KConv.run_coupled_sorted direct_env template_exact_universes (fun _ => false)
    (KFull.read_context nested_singleton_sort_locals)
    (KFull.read 3 (Ast.tRel 0)) (KFull.read 3 (Ast.tRel 1)) ↦ Some false.
Proof.
  unfold KConv.run_coupled_sorted.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_sorted_product_compares_under_a_sorted_binder :
  KConv.run_coupled_sorted direct_env template_exact_universes (fun _ => false)
    (KFull.read_context nested_singleton_sort_locals)
    (KFull.read 3 (Ast.tProd label ty (Ast.tRel 1)))
    (KFull.read 3 (Ast.tProd label ty (Ast.tRel 2))) ↦ Some false.
Proof.
  unfold KConv.run_coupled_sorted.
  enter_coupled_graph.
  coupled_graph_using ltac:(fun request =>
    lazymatch request with
    | KConv.comparison_request _ => fail "Expected only sorted comparisons and exposures"
    | _ => idtac
    end).
Qed.

(** The right product and both of its domains reduce before the checker can
    enter their binders. The final comparison reads the outer type variable. *)
Example sorted_dependent_products_compare_under_two_convertible_binders :
  let beta T x := Ast.mkApps (Ast.tLambda label T (Ast.tRel 0)) [x] in
  let universe := Ast.tSort (Sort.super Sort.type0) in
  let left := Ast.tProd label ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)) in
  let right body := beta universe
    (Ast.tProd label (beta universe (beta universe ty))
      (Ast.tProd label (beta ty (beta ty (Ast.tRel 0))) body)) in
  let check body := KConv.run_coupled_sorted direct_env template_exact_universes
    (fun _ => true) [] (KFull.read 0 left) (KFull.read 0 (right body)) in
  check (beta ty (beta ty (Ast.tRel 1))) ↦ Some true /\ check ty ↦ Some false.
Proof.
  cbv zeta. split; unfold KConv.run_coupled_sorted; enter_coupled_graph;
    coupled_graph_using ltac:(fun request =>
      lazymatch request with
      | KConv.comparison_request _ => fail "Expected a sorted product child"
      | _ => idtac
      end).
Qed.

(** The neutral head and the first argument agree before the worker requests
    the second argument comparison. *)
Example neutral_application_reaches_its_second_argument_comparison :
  let beta x := Ast.tApp (Ast.tLambda label direct_B (Ast.tRel 0)) [x] in
  let domain := Ast.tProd label direct_B (Ast.tProd label direct_B direct_B) in
  let locals := KFull.read_context [Ast.Env.vass label domain] in
  let lhs := Ast.mkApps (Ast.tRel 0) [direct_true; direct_true] in
  let rhs := Ast.mkApps (Ast.tRel 0) [beta (beta direct_true); direct_false] in
  let child := KConv.comparison_request
    (KConv.compare locals (KFull.read 1 direct_true) (KFull.read 1 direct_false)) in
  let parent := KConv.comparison_request
    (KConv.compare_neutral locals (KFull.read 1 lhs) (KFull.read 1 rhs)) in
  partial_lt (KConv.kernel_step direct_env template_exact_universes (fun _ => true))
    child parent.
Proof.
  cbv zeta. unfold partial_lt.
  repeat lazymatch goal with
  | |- @orec_lt ?Q ?B ?step ?q ?child ?tree =>
    let tree := eval hnf in tree in
    lazymatch tree with o_rec ?req ?next =>
      first [exact (@top_lt Q B step q req next)
            |eapply (@rec_lt Q B step q req next); [unfold graph; coupled_graph|]]
    end
  end.
Qed.

(** After the unequal domains agree, the sorted codomain comparison runs
    under the left binder. Comparing the indices there issues a value call. *)
Example sorted_product_reaches_a_value_comparison_of_indices :
  let beta T x := Ast.mkApps (Ast.tLambda label T (Ast.tRel 0)) [x] in
  let family x := Ast.mkApps (Ast.tInd direct_proof []) [x] in
  let x := Ast.tRel 0 in let y := beta direct_B (beta direct_B x) in
  let locals := KFull.read_context [Ast.Env.vass label direct_B] in
  let indexed := KConv.sorted_comparison_request locals
    (KFull.read 1 (family x)) (KFull.read 1 (family y)) in
  let product := KConv.sorted_comparison_request []
    (KFull.read 0 (Ast.tProd label direct_B (family x)))
    (KFull.read 0 (Ast.tProd label (beta ty (beta ty direct_B)) (family y))) in
  let value := KConv.comparison_request (KConv.compare locals (KFull.read 1 x) (KFull.read 1 y)) in
  let child := partial_lt (KConv.kernel_step direct_env template_exact_universes (fun _ => true)) in
  child indexed product /\ child value indexed.
Proof.
  cbv zeta. split; unfold partial_lt;
    repeat lazymatch goal with
    | |- @orec_lt ?Q ?B ?step ?q ?child ?tree =>
      let tree := eval hnf in tree in
      lazymatch tree with o_rec ?req ?next =>
        first [exact (@top_lt Q B step q req next)
              |eapply (@rec_lt Q B step q req next); [unfold graph; coupled_graph|]]
      end
    end.
Qed.

Example reference_leaf_compares_indices_under_a_product_binder :
  let beta T x := Ast.tApp (Ast.tLambda label T (Ast.tRel 0)) [x] in
  let family x := Ast.mkApps (Ast.tInd direct_proof []) [x] in
  let product x := Ast.tProd label direct_B (family x) in
  let lhs := product (Ast.tRel 0) in
  let check rhs := RefLeaves.sorted direct_env template_exact_universes
    (RefLeaves.reference_leaf direct_env template_exact_universes) []
    (KFull.read 0 lhs) (KFull.read 0 (product (beta direct_B (beta direct_B rhs)))) in
  check (Ast.tRel 0) ↦ Some true /\ check direct_false ↦ Some false.
Proof.
  cbv zeta. split; unfold RefLeaves.sorted, RefLeaves.run;
    apply NS.short_run_cached_request_spec;
    enter_coupled_graph; coupled_graph_using ltac:(fun request =>
      lazymatch request with KConv.comparison_request _ => fail | _ => idtac end).
Qed.

Example kernel_coupled_comparison_exposes_cases_behind_carrier_aliases :
  let branches := [ln_case_branch direct_true; ln_case_branch direct_true] in
  let inner := TemplateDirectDeclarationTests.declaration_test_kn "inner_case_alias"%bs in
  let outer := TemplateDirectDeclarationTests.declaration_test_kn "outer_case_alias"%bs in
  let inner_body := TemplateDirectDeclarationTests.declaration_test_constant direct_B
    (Some (ln_case branches)) in
  let outer_body := TemplateDirectDeclarationTests.declaration_test_constant direct_B
    (Some (Ast.tCase ln_case_info ln_case_predicate (Ast.tConst inner []) branches)) in
  let argument := Ast.tConst outer [] in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let function := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
    TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
    TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [function] 0) [argument] in
  let locals := [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
    Ast.Env.vass label unit_eta_type] in
  let declarations := ((outer, Ast.Env.ConstantDecl outer_body) ::
    (inner, Ast.Env.ConstantDecl inner_body) :: unit_eta_env ++ direct_parameterized_env)%list in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context locals)
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_cases_behind_local_carrier_aliases :
  let branches := [ln_case_branch direct_true; ln_case_branch direct_true] in
  let inner := ln_case branches in
  let outer := Ast.tCase ln_case_info ln_case_predicate (Ast.tRel 0) branches in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let function := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
    TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
    TemplateBasicAst.rarg := 0 |} in
  let carrier index := Ast.tApp (Ast.tFix [function] 0) [Ast.tRel index] in
  let locals := [Ast.Env.vass label (carrier 2); Ast.Env.vass label (carrier 1);
    Ast.Env.vass label unit_eta_type; Ast.Env.vdef label outer direct_B;
    Ast.Env.vdef label inner direct_B] in
  KConv.run_coupled (unit_eta_env ++ direct_parameterized_env)%list template_exact_universes
    (fun _ => true) (KFull.read_context locals)
    (KFull.read 5 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 5 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_cofix_projection_in_a_carrier :
  let stream :=
    {| TemplateBasicAst.dname := label;
       TemplateBasicAst.dtype := direct_S;
       TemplateBasicAst.dbody := Ast.mkApps (Ast.tConstruct direct_stream 0 [])
         [ln_case [ln_case_branch direct_true; ln_case_branch direct_true]; Ast.tRel 0];
       TemplateBasicAst.rarg := 0 |} in
  let argument := Ast.tProj (mkProjection direct_stream 0 0) (Ast.tCoFix [stream] 0) in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let function := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
    TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
    TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [function] 0) [argument] in
  let locals := [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
    Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled (unit_eta_env ++ direct_env)%list template_exact_universes (fun _ => true)
    (KFull.read_context locals)
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_successive_carrier_cases :
  let declarations := (unit_eta_env ++ direct_parameterized_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let inner := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (Ast.tProj direct_parameterized_projection (direct_parameterized_box direct_B direct_true))
    [ln_case_branch product; ln_case_branch product] in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    direct_true [ln_case_branch inner; ln_case_branch inner] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_case_with_a_projected_receiver :
  let declarations := (unit_eta_env ++ direct_parameterized_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (Ast.tProj direct_parameterized_projection (direct_parameterized_box direct_B direct_true))
    [ln_case_branch product; ln_case_branch product] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_case_revealed_by_carrier_beta :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let boolean_branches := [ln_case_branch direct_true; ln_case_branch direct_true] in
  let nested_receiver := Ast.tCase ln_case_info ln_case_predicate
    (ln_case boolean_branches) boolean_branches in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (Ast.mkApps (Ast.tLambda label direct_B nested_receiver) [direct_true])
    [ln_case_branch product; ln_case_branch product] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_constructor_case_carrier :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (Ast.mkApps (Ast.tLambda label direct_B (Ast.tRel 0)) [direct_true])
    [ln_case_branch product; ln_case_branch product] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_nested_case_carrier :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (ln_case [ln_case_branch direct_true; ln_case_branch direct_true])
    [ln_case_branch product; ln_case_branch product] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_nested_case_behind_an_alias :
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (ln_case [ln_case_branch direct_true; ln_case_branch direct_true])
    [ln_case_branch product; ln_case_branch product] in
  let name := TemplateDirectDeclarationTests.declaration_test_kn "nested_case_carrier"%bs in
  let alias := TemplateDirectDeclarationTests.declaration_test_constant ty (Some carrier) in
  let declarations := ((name, Ast.Env.ConstantDecl alias) ::
    unit_eta_env ++ firstn 1 direct_env)%list in
  let carrier := Ast.tConst name [] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_composes_carrier_head_reductions :
  let mkname := TemplateDirectDeclarationTests.declaration_test_kn in
  let mkconstant := TemplateDirectDeclarationTests.declaration_test_constant ty in
  let base := mkname "composed_carrier_base"%bs in
  let alias := mkname "composed_carrier_alias"%bs in
  let definitions :=
    [(alias, Ast.Env.ConstantDecl (mkconstant
      (Some (Ast.tLetIn label (Ast.tConst base []) ty (Ast.tRel 0)))));
     (base, Ast.Env.ConstantDecl (mkconstant
      (Some (Ast.tProd label unit_eta_type unit_eta_type))))] in
  let carrier := Ast.mkApps (Ast.tLambda label ty (Ast.tRel 2)) [unit_eta_type] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type; Ast.Env.vdef label (Ast.tConst alias []) ty] in
  KConv.run_coupled (definitions ++ unit_eta_env)%list template_exact_universes (fun _ => true)
    locals (KFull.read 4 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 4 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_substituted_carrier_head :
  let carrier := Ast.mkApps
    (Ast.tLambda label ty
      (Ast.mkApps (Ast.tLambda label ty (Ast.tRel 0))
        [Ast.mkApps
          (Ast.tLambda label ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)))
          [Ast.tRel 0]]))
    [unit_eta_type] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier; Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled unit_eta_env template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_let_after_carrier_beta :
  let carrier := Ast.mkApps
    (Ast.tLambda label ty
      (Ast.tLetIn label (Ast.tRel 0) ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1))))
    [unit_eta_type] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier; Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled unit_eta_env template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reads_a_chain_of_carrier_lets :
  let carrier := Ast.tLetIn label unit_eta_type ty
    (Ast.tLetIn label (Ast.tRel 0) ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1))) in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier; Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled unit_eta_env template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_follows_a_chain_of_local_carriers :
  let carrier := Ast.tProd label unit_eta_type unit_eta_type in
  let locals := KFull.read_context
    [Ast.Env.vass label (Ast.tRel 1); Ast.Env.vass label (Ast.tRel 0);
     Ast.Env.vdef label (Ast.tRel 0) ty; Ast.Env.vdef label carrier ty] in
  KConv.run_coupled unit_eta_env template_exact_universes (fun _ => false)
    locals (KFull.read 4 (Ast.tRel 0)) (KFull.read 4 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reads_a_beta_carrier :
  let carrier := Ast.mkApps
    (Ast.tLambda label ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1))) [unit_eta_type] in
  let locals := KFull.read_context [Ast.Env.vass label carrier; Ast.Env.vass label carrier] in
  KConv.run_coupled unit_eta_env template_exact_universes (fun _ => false)
    locals (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_specializes_a_dependent_record_carrier :
  let name := TemplateDirectDeclarationTests.declaration_test_kn "opaque_family"%bs in
  let opaque := TemplateDirectDeclarationTests.declaration_test_constant
    (Ast.tProd label ty (Ast.tRel 0)) None in
  let declarations := (name, Ast.Env.ConstantDecl opaque) :: unit_eta_env in
  let ctx := [Ast.Env.vass label (Ast.tProd label unit_eta_type ty)] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    (KFull.read_context ctx)
    (KFull.read 1 (Ast.mkApps (Ast.tRel 0) [Ast.mkApps (Ast.tConst name []) [unit_eta_type]]))
    (KFull.read 1 (Ast.mkApps (Ast.tRel 0) [Ast.tConstruct direct_wrapper 0 []])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reduces_array_elements :
  let u := Universe.make LevelExpr.type1 in
  let domain := Ast.tSort (Sort.super Sort.type0) in
  let element := Ast.mkApps (Ast.tLambda label domain (Ast.tRel 0)) [ty] in
  KConv.run_coupled [] template_exact_universes (fun _ => false) []
    (KFull.read 0 (Ast.tArray u [element] ty domain))
    (KFull.read 0 (Ast.tArray u [ty] ty domain)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reduces_an_inductive_argument :
  let argument := Ast.mkApps (Ast.tLambda label ty (Ast.tRel 0)) [direct_B] in
  KConv.run_coupled direct_parameterized_env template_exact_universes (fun _ => false) []
    (KFull.read 0 (direct_parameterized_type argument))
    (KFull.read 0 (direct_parameterized_type direct_B)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reduces_a_constructor_field :
  let box field := Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 [])
    [direct_B; field] in
  let field := Ast.mkApps (Ast.tLambda label direct_B (Ast.tRel 0)) [direct_true] in
  KConv.run_coupled direct_parameterized_case_env template_exact_universes
    (fun _ => false) [] (KFull.read 0 (box field)) (KFull.read 0 (box direct_true))
    ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_rejects_an_applied_constructor_against_a_local :
  let carrier := Ast.mkApps (Ast.tInd direct_parameterized_variant []) [direct_B] in
  let constructor := Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 [])
    [direct_B; direct_true] in
  let locals := KFull.read_context [Ast.Env.vass label carrier] in
  KConv.run_coupled direct_parameterized_case_env template_exact_universes
    (fun _ => false) locals (KFull.read 1 constructor) (KFull.read 1 (Ast.tRel 0))
    ↦ Some false.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example generic_comparison_reaches_eta_bodies_under_the_selected_binder :
  forall delayed : bool,
  let product := Ast.tProd label ty ty in
  let carrier := if delayed then Ast.tLetIn label ty (Ast.tSort (Sort.super Sort.type0))
    product else product in
  let locals := KFull.read_context [Ast.Env.vass label carrier; Ast.Env.vass label carrier] in
  let selected := KFull.read_context
    [Ast.Env.vass label ty; Ast.Env.vass label carrier; Ast.Env.vass label carrier] in
  let body index := KFull.read 3 (Ast.mkApps (Ast.tRel (S index)) [Ast.tRel 0]) in
  partial_lt (KConv.kernel_step direct_env template_exact_universes (fun _ => false))
    (KConv.comparison_request (KConv.compare selected (body 0) (body 1)))
    (KConv.comparison_request
      (KConv.compare locals (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)))).
Proof.
  intros []; cbv zeta; unfold partial_lt;
    repeat lazymatch goal with
    | |- @orec_lt ?Q ?B ?step ?q ?child ?tree =>
      let tree := eval hnf in tree in
      lazymatch tree with o_rec ?req ?next =>
        first [exact (@top_lt Q B step q req next)
              |eapply (@rec_lt Q B step q req next); [unfold graph; coupled_graph|]]
      end
    end.
Qed.

Example kernel_coupled_comparison_reaches_record_eta_under_a_function_binder :
  let carrier := Ast.tProd label ty unit_eta_type in
  let ctx := [Ast.Env.vass label carrier; Ast.Env.vass label carrier] in
  KConv.run_coupled unit_eta_env template_exact_universes (fun _ => false)
    (KFull.read_context ctx) (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_record_carrier_alias :
  let name := TemplateDirectDeclarationTests.declaration_test_kn "unit_alias"%bs in
  let alias := TemplateDirectDeclarationTests.declaration_test_constant ty (Some unit_eta_type) in
  let declarations := (name, Ast.Env.ConstantDecl alias) :: unit_eta_env in
  let ctx := [Ast.Env.vass label (Ast.tConst name [])] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context ctx) (KFull.read 1 (Ast.tRel 0))
    (KFull.read 1 (Ast.tConstruct direct_wrapper 0 [])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_function_carrier_alias :
  let name := TemplateDirectDeclarationTests.declaration_test_kn "function_alias"%bs in
  let base_name := TemplateDirectDeclarationTests.declaration_test_kn "function_base"%bs in
  let carrier := Ast.tLetIn label unit_eta_type ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)) in
  let base := TemplateDirectDeclarationTests.declaration_test_constant ty (Some carrier) in
  let alias := TemplateDirectDeclarationTests.declaration_test_constant ty (Some (Ast.tConst base_name [])) in
  let declarations := (name, Ast.Env.ConstantDecl alias) ::
    (base_name, Ast.Env.ConstantDecl base) :: unit_eta_env in
  let ctx := [Ast.Env.vass label (Ast.tConst name []); Ast.Env.vass label (Ast.tConst name [])] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context ctx) (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_checks_branches_of_a_stuck_case :
  let declarations := firstn 1 direct_env in
  let locals := KFull.read_context [Ast.Env.vass label direct_B] in
  let branch_redex := Ast.mkApps (Ast.tLambda label direct_B (Ast.tRel 0)) [direct_true] in
  let subject value := Ast.tCase ln_case_info ln_case_predicate (Ast.tRel 0)
    [ln_case_branch value; ln_case_branch direct_false] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false) locals
    (KFull.read 1 (subject branch_redex)) (KFull.read 1 (subject direct_true)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_case_comparison_replays_a_definition_from_the_left_branch_telescope :
  let ind := mkInd (MPfile [], "BranchDefinition"%bs) 0 in
  let parameters := [Ast.Env.vass label ty] in
  let fields := [Ast.Env.vdef label (Ast.tRel 0) ty] in
  let constructor := heads_ctor fields []
    (Ast.tProd label ty (Ast.tLetIn label (Ast.tRel 0) ty (Ast.tApp (Ast.tRel 2) [Ast.tRel 1]))) in
  let declarations :=
    (ind.(inductive_mind), heads_decl ind parameters [] [constructor]) :: direct_env in
  let ctx := [Ast.Env.vass label (Ast.tApp (Ast.tInd ind []) [direct_B])] in
  let info := {| ci_ind := ind; ci_npar := 1; ci_relevance := Relevant |} in
  let subject param body :=
    Ast.tCase info
      {| Ast.puinst := []; Ast.pparams := [param]; Ast.pcontext := [label];
         Ast.preturn := ty; Ast.pinvert := Some [] |}
      (Ast.tRel 0) [{| Ast.bcontext := [label]; Ast.bbody := body |}] in
  let alternate := Ast.tLetIn label direct_B ty (Ast.tRel 0) in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    (KFull.read_context ctx) (KFull.read 1 (subject direct_B direct_B))
    (KFull.read 1 (subject alternate (Ast.tRel 0))) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Local Definition selected_branch_guard (definition domain branch : Ast.term) : Prop :=
  let ind := mkInd (MPfile [], "BranchDefinition"%bs) 0 in
  let fields := [Ast.Env.vass label ty; Ast.Env.vdef label definition domain;
                 Ast.Env.vdef label (Ast.tRel 0) ty] in
  let constructor := heads_ctor fields []
    (Ast.tProd label ty (Ast.tLetIn label (Ast.tRel 0) ty
      (Ast.tLetIn label definition domain (Ast.tProd label ty (Ast.tApp (Ast.tRel 4) [Ast.tRel 3]))))) in
  let declarations :=
    (ind.(inductive_mind), heads_decl ind [Ast.Env.vass label ty] [] [constructor]) :: direct_env in
  let guarded := nested_singleton_type_case direct_true ty (Ast.tRel 0) direct_B in
  let ctx := Ast.Env.vass label (Ast.tApp (Ast.tInd ind []) [guarded]) :: kernel_singleton_context in
  let info := {| ci_ind := ind; ci_npar := 1; ci_relevance := Relevant |} in
  let subject param body := Ast.tCase info
    {| Ast.puinst := []; Ast.pparams := [param]; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (Ast.tRel 0) [{| Ast.bcontext := [label; label; label]; Ast.bbody := body |}] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context ctx) (KFull.read 2 (subject (Ast.lift0 1 guarded) direct_B))
    (KFull.read 2 (subject direct_B branch)) ↦ Some true /\
  match TemplateConversion.template_inductive declarations ind with
  | Some (md, _) =>
      match KSubst.case_fields 2 ind [] md constructor
        [KFull.syntax (KFull.read 2 (Ast.lift0 1 guarded))] [label; label; label] with
      | Some selected =>
          let locals := KSubst.extend_telescope 2 selected (KFull.read_context ctx) in
          let reached := KFull.read 5 (Ast.lift0 4 guarded) in
          KSubst.reduce_head declarations template_exact_universes (fun _ => true) locals Relevant
            (KFull.open_binders 2 3 (KFull.encode branch)) ↦ reached /\
          match KSubst.prepare_singleton_request declarations template_exact_universes locals Relevant reached with
          | Some request => KConv.run_coupled_sorted declarations template_exact_universes (fun _ => true)
              request.(KSubst.singleton_locals) request.(KSubst.singleton_left)
              request.(KSubst.singleton_right) ↦ Some true
          | None => False
          end
      | None => False
      end
  | None => False
  end.

Local Ltac check_selected_branch_guard :=
  unfold selected_branch_guard; cbv zeta; split;
  [ unfold KConv.run_coupled; enter_coupled_graph; coupled_graph
  | split;
    [ apply KSubst.reduce_head_execution; coupled_plain_reduction
    | lazymatch goal with
      | |- match ?query with Some _ => _ | None => _ end =>
          let request := eval vm_compute in query in change query with request
      end; unfold KConv.run_coupled_sorted; enter_coupled_graph; coupled_graph ] ].

Example kernel_branch_function_reduction_reaches_a_guard_through_two_definitions :
  let identity := Ast.tLambda label ty (Ast.tRel 0) in
  let branch := Ast.mkApps (Ast.tLetIn label identity (Ast.tProd label ty ty) (Ast.tRel 0))
    [Ast.tLetIn label (Ast.tRel 1) ty (Ast.tRel 0)] in
  selected_branch_guard (Ast.tRel 0) ty branch.
Proof. check_selected_branch_guard. Qed.

Example kernel_branch_unfolds_a_stored_function_before_reaching_the_guard :
  selected_branch_guard (Ast.tLambda label ty (Ast.tRel 1)) (Ast.tProd label ty ty)
    (Ast.mkApps (Ast.tRel 1) [direct_B]).
Proof. check_selected_branch_guard. Qed.

Example kernel_case_definition_replay_can_change_the_head_and_require_a_guard :
  let beta value := Ast.mkApps (Ast.tLambda label ty (Ast.tRel 0)) [value] in
  let short := Ast.tProd label direct_B direct_B in
  let long := Ast.tProd label (beta direct_B) direct_B in
  let guarded := nested_singleton_type_case direct_true ty (Ast.tRel 0) long in
  let ctx body := KFull.read_context (Ast.Env.vdef label body ty :: kernel_singleton_context) in
  let input := KFull.read 2 (beta (Ast.tRel 0)) in
  let expose body := KConv.expose_coupled direct_env template_exact_universes
    (fun _ => true) (ctx body) Relevant input in
  (expose short ↦ KFull.read 2 short) /\
  (expose guarded ↦ KFull.read 2 long) /\
  KSubst.prepare_singleton_request direct_env template_exact_universes (ctx guarded) Relevant
    (KFull.read 2 (Ast.lift0 1 guarded)) <> None /\ short <> long /\
  KConv.run_coupled_sorted direct_env template_exact_universes (fun _ => true) (ctx guarded)
    input (KFull.read 2 short) ↦ Some true.
Proof.
  cbv zeta. split; [|split; [|split; [|split]]].
  - unfold KConv.expose_coupled. enter_coupled_graph; coupled_graph.
  - unfold KConv.expose_coupled. enter_coupled_graph; coupled_graph.
  - discriminate.
  - discriminate.
  - unfold KConv.run_coupled_sorted. enter_coupled_graph; coupled_graph.
Qed.

Example kernel_case_comparison_replays_a_definition_from_the_left_predicate_telescope :
  let ind := mkInd (MPfile [], "PredicateDefinition"%bs) 0 in
  let parameters := [Ast.Env.vass label ty] in
  let index_type := Ast.tLetIn label ty (Ast.tSort (Sort.super Sort.type0)) (Ast.tRel 0) in
  let indices := [Ast.Env.vdef label (Ast.tRel 0) index_type] in
  let constructor := heads_ctor [] []
    (Ast.tProd label ty (Ast.tApp (Ast.tRel 1) [Ast.tRel 0])) in
  let declarations :=
    (ind.(inductive_mind), heads_decl ind parameters indices [constructor]) :: direct_env in
  let guarded := nested_singleton_type_case direct_true ty (Ast.tRel 0) direct_B in
  let ctx :=
    Ast.Env.vass label (Ast.tApp (Ast.tInd ind []) [guarded]) :: kernel_singleton_context in
  let info := {| ci_ind := ind; ci_npar := 1; ci_relevance := Relevant |} in
  let subject param motive :=
    Ast.tCase info
      {| Ast.puinst := []; Ast.pparams := [param]; Ast.pcontext := [label; label];
         Ast.preturn := motive; Ast.pinvert := Some [] |}
      (Ast.tRel 0) [{| Ast.bcontext := []; Ast.bbody := direct_true |}] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    (KFull.read_context ctx) (KFull.read 2 (subject (Ast.lift0 1 guarded) direct_B))
    (KFull.read 2 (subject direct_B (Ast.tRel 1))) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_case_comparison_unfolds_a_stored_function_in_the_left_predicate_telescope :
  let ind := mkInd (MPfile [], "PredicateDefinition"%bs) 0 in
  let parameters := [Ast.Env.vass label ty] in
  let index_type := Ast.tLetIn label ty (Ast.tSort (Sort.super Sort.type0)) (Ast.tRel 0) in
  let indices := [Ast.Env.vdef label (Ast.tLambda label ty (Ast.tRel 1)) (Ast.tProd label ty ty);
                  Ast.Env.vdef label (Ast.tRel 0) index_type] in
  let constructor := heads_ctor [] []
    (Ast.tProd label ty (Ast.tApp (Ast.tRel 1) [Ast.tRel 0])) in
  let declarations :=
    (ind.(inductive_mind), heads_decl ind parameters indices [constructor]) :: direct_env in
  let guarded := nested_singleton_type_case direct_true ty (Ast.tRel 0) direct_B in
  let ctx :=
    Ast.Env.vass label (Ast.tApp (Ast.tInd ind []) [guarded]) :: kernel_singleton_context in
  let info := {| ci_ind := ind; ci_npar := 1; ci_relevance := Relevant |} in
  let subject param motive body :=
    Ast.tCase info
      {| Ast.puinst := []; Ast.pparams := [param]; Ast.pcontext := [label; label; label];
         Ast.preturn := motive; Ast.pinvert := Some [] |}
      (Ast.tRel 0) [{| Ast.bcontext := []; Ast.bbody := body |}] in
  let compare lhs rhs := KConv.run_coupled declarations template_exact_universes (fun _ => false)
    (KFull.read_context ctx) (KFull.read 2 lhs) (KFull.read 2 rhs) in
  let function_at index := Ast.mkApps (Ast.tRel index) [direct_B] in
  (compare (subject (Ast.lift0 1 guarded) direct_B direct_true)
    (subject direct_B (function_at 1) direct_true) ↦ Some true) /\
  match TemplateConversion.template_inductive declarations ind with
  | Some (md, id) =>
      let p := {| Ast.puinst := []; Ast.pparams := [KFull.syntax (KFull.read 2 (Ast.lift0 1 guarded))];
                  Ast.pcontext := [label; label; label]; Ast.preturn := direct_B; Ast.pinvert := Some [] |} in
      match KSubst.case_predicate 2 info md id p with
      | Some fields =>
          let locals := KSubst.extend_telescope 2 fields (KFull.read_context ctx) in
          let under := KSubst.extend_telescope 5 [Ast.Env.vass label direct_B] locals in
          KSubst.reduce_head declarations template_exact_universes (fun _ => false) under Relevant
            (KFull.open_binders 2 4 (KFull.encode (function_at 2))) ↦
            KFull.read 6 (Ast.lift0 5 guarded)
      | None => False end
  | None => False end.
Proof.
  cbv zeta. split.
  - unfold KConv.run_coupled. enter_coupled_graph; coupled_graph.
  - apply KSubst.reduce_head_execution; coupled_plain_reduction.
Qed.

Module RepeatedMotiveSelection.

(** The first predicate selection opens the comparison of two local
    relatives. Their carrier reaches a singleton with product guards.
    Comparing the domains of those products opens a second predicate
    telescope, where the right motive reads the selected definition. *)
Local Definition selection_family := mkInd (MPfile [], "NestedSelection"%bs) 0.
Local Definition higher := Ast.tSort (Sort.super Sort.type0).
Local Definition selection_declarations :=
  let ctor := heads_ctor [] [] (Ast.tProd label higher (Ast.tApp (Ast.tRel 1) [Ast.tRel 0])) in
  (selection_family.(inductive_mind),
   heads_decl selection_family [Ast.Env.vass label higher]
     [Ast.Env.vdef label (Ast.tRel 0) higher] [ctor]) ::
  List.rev (List.filter (fun entry =>
    orb (eq_kername (fst entry) direct_proof.(inductive_mind))
      (eq_kername (fst entry) direct_bool.(inductive_mind))) direct_env).
Local Definition selection_info :=
  {| ci_ind := selection_family; ci_npar := 1; ci_relevance := Relevant |}.
Local Definition selection_beta x :=
  Ast.tApp (Ast.tLambda label higher (Ast.tRel 0)) [x].
Local Definition selection_predicate parameter motive : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := [parameter]; Ast.pcontext := [label; label];
     Ast.preturn := motive; Ast.pinvert := Some [] |}.
Local Definition selection_case parameter motive :=
  Ast.tCase selection_info (selection_predicate parameter motive) (Ast.tRel 0)
    [ln_case_branch direct_B].
Local Definition selection_left := selection_case ty ty.
Local Definition selection_right := selection_case (selection_beta (selection_beta ty)) (Ast.tRel 1).
Local Definition selection_product domain := Ast.tProd label domain higher.
Local Definition selection_base :=
  [Ast.Env.vass label selection_left;
   Ast.Env.vass label (Ast.tApp (Ast.tInd selection_family []) [ty]);
   Ast.Env.vass irrelevant_label (Ast.tApp (Ast.tInd direct_proof []) [direct_false])].
Local Definition selection_carrier :=
  let family := Ast.tCase
    {| ci_ind := direct_bool; ci_npar := 0; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := Ast.tSort (Sort.super (Sort.super Sort.type0)); Ast.pinvert := Some [] |}
    (Ast.tRel 1)
    [ln_case_branch (selection_product (Ast.lift0 3 selection_left));
     ln_case_branch (selection_product (Ast.lift0 3 selection_right))] in
  let fn := Ast.tLambda label (Ast.lift0 1 selection_right) ty in
  Ast.tApp (nested_singleton_type_case direct_false family (Ast.tRel 2) fn) [Ast.tRel 0].
Local Definition selection_context :=
  KFull.read_context
    (Ast.Env.vass label (Ast.lift0 1 selection_carrier) ::
     Ast.Env.vass label selection_carrier ::
     List.app selection_base [Ast.Env.vass label (Ast.tProd label ty (Ast.tRel 0))]).
Local Definition first_case parameter motive witness :=
  Ast.tCase selection_info (selection_predicate parameter motive) (Ast.tRel 3)
    [ln_case_branch (Ast.tApp (Ast.tRel 5) [witness])].
Local Definition first_left := first_case ty (Ast.tRel 2) (Ast.tRel 0).
Local Definition first_right :=
  first_case (selection_beta (selection_beta ty)) (Ast.tRel 3) (Ast.tRel 1).
Local Definition first_fields parameter motive :=
  match TemplateConversion.template_inductive selection_declarations selection_family with
  | Some (md, id) => KSubst.case_predicate 6 selection_info md id
      (selection_predicate (KFull.syntax (KFull.read 6 parameter)) motive)
  | None => None
  end.
Local Definition first_selected := first_fields ty (Ast.tRel 2).
Local Definition first_original :=
  first_fields (selection_beta (selection_beta ty)) (Ast.tRel 3).
Local Definition first_context selection :=
  match selection with
  | Some fields => KSubst.extend_telescope 6 fields selection_context
  | None => selection_context
  end.
Local Definition selected_context := first_context first_selected.
Local Definition selection_input := KFull.read 8 (Ast.lift0 4 selection_carrier).
Local Definition selection_before_beta :=
  KFull.read 8 (selection_beta (Ast.lift0 4 selection_carrier)).
Local Definition selection_guard :=
  KSubst.prepare_singleton_request selection_declarations template_exact_universes
    selected_context Relevant selection_input.

Local Ltac selection_edge :=
  unfold partial_lt;
  repeat lazymatch goal with
    | |- @orec_lt ?Q ?B ?step ?parent ?child ?tree =>
      let tree := eval hnf in tree in
      lazymatch tree with o_rec ?query ?next =>
        first [exact (@top_lt Q B step parent query next)
              |eapply (@rec_lt Q B step parent query next); [unfold graph; coupled_graph|]]
      end
  end.

Local Definition selection_wrapping_function :=
  Ast.tLambda label direct_B (Ast.lift0 1 (Ast.lift0 4 selection_carrier)).

Local Definition selection_before_singleton :=
  KFull.read 8 (Ast.tApp
    (nested_singleton_type_case direct_false
      (Ast.tProd label direct_B higher) (Ast.tRel 6) selection_wrapping_function)
    [direct_true]).

Local Definition selection_after_singleton :=
  KFull.read 8 (Ast.tApp selection_wrapping_function [direct_true]).

Local Lemma selection_accepts_wrapping_guard :
  KConv.singleton_prefix selection_declarations template_exact_universes
    (fun _ => true) selected_context selection_before_singleton selection_after_singleton.
Proof.
  let prepared := eval vm_compute in
    (KSubst.prepare_singleton_request selection_declarations template_exact_universes
      selected_context Relevant selection_before_singleton) in
  lazymatch prepared with
  | Some ?computed =>
    eapply KConv.singleton_prefix_advance with (exposed := selection_before_singleton) (plan := computed)
  end.
  - apply KSubst.reduce_head_execution. apply KSubst.head_stable. vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold KConv.run_coupled_sorted. enter_coupled_graph; coupled_graph.
  - vm_compute. reflexivity.
  - apply KConv.singleton_prefix_refl.
Qed.

Local Lemma selection_reaches_input_after_wrapping_guard :
  clos_refl_trans KFull.term
    (fun t u => KSubst.head_step selection_declarations template_exact_universes
      (fun _ => true) selected_context Relevant t = Some u)
    selection_after_singleton selection_input.
Proof. apply rt_step. vm_compute. reflexivity. Qed.

Local Lemma selection_guard_descends_after_wrapping_guard :
  let step := KConv.kernel_step selection_declarations template_exact_universes (fun _ => true) in
  forall child,
    partial_lt step child (KConv.exposure_request selected_context Relevant selection_input) ->
    clos_trans KConv.kernel_request (partial_lt step) child
      (KConv.exposure_request selected_context Relevant selection_before_singleton).
Proof.
  intros step child reached.
  apply (KConv.singleton_prefix_exposure_descendants selection_declarations template_exact_universes
    (fun _ => true) selected_context selection_before_singleton selection_after_singleton child
    selection_accepts_wrapping_guard).
  apply t_step.
  exact (proj2 (KConv.exposure_children_after_ordinary_prefix selection_declarations
    template_exact_universes (fun _ => true) selected_context
    selection_after_singleton selection_input child
    selection_reaches_input_after_wrapping_guard) reached).
Qed.

Example carrier_guard_reaches_a_second_selected_case_motive :
  let child := partial_lt (KConv.kernel_step selection_declarations
    template_exact_universes (fun _ => true)) in
  let initial := KConv.comparison_request (KConv.compare_neutral selection_context
    (KFull.read 6 first_left) (KFull.read 6 first_right)) in
  let parent := KConv.comparison_request (KConv.compare selected_context
    (KFull.read 8 (Ast.tRel 2)) (KFull.read 8 (Ast.tRel 3))) in
  let exposure := KConv.exposure_request selected_context Relevant selection_input in
  let prefixed := KConv.exposure_request selected_context Relevant selection_before_beta in
  let domain := KConv.sorted_comparison_request selected_context
    (KFull.read 8 (Ast.lift0 5 selection_left))
    (KFull.read 8 (Ast.lift0 5 selection_right)) in
  let predicate parameter motive :=
    selection_predicate (KFull.syntax (KFull.read 8 parameter)) motive in
  match selection_guard, TemplateConversion.template_inductive selection_declarations selection_family with
  | Some request, Some (md, id) =>
    match KSubst.case_predicate 8 selection_info md id (predicate ty ty),
          KSubst.case_predicate 8 selection_info md id
            (predicate (selection_beta (selection_beta ty)) (Ast.tRel 1)) with
    | Some selected, Some original =>
      let under := KSubst.extend_telescope 8 selected selected_context in
      let x := KFull.open_binders 8 2 (KFull.encode ty) in
      let y := KFull.open_binders 8 2 (KFull.encode (Ast.tRel 1)) in
      let motive := KConv.comparison_request (KConv.compare under x y) in
      let guard := KConv.sorted_comparison_request request.(KSubst.singleton_locals)
        request.(KSubst.singleton_left) request.(KSubst.singleton_right) in
      KSubst.head_context selected_context <>
        KSubst.head_context (first_context first_original) /\
      child parent initial /\
      KSubst.head_context under <>
        KSubst.head_context (KSubst.extend_telescope 8 original selected_context) /\
      KSubst.reduce_head selection_declarations template_exact_universes (fun _ => true)
        under Relevant y ↦ x /\
      child exposure parent /\ child guard exposure /\ child guard prefixed /\
      clos_trans KConv.kernel_request child guard
        (KConv.exposure_request selected_context Relevant selection_before_singleton) /\
      child domain guard /\ child motive domain
    | _, _ => False
    end
  | _, _ => False
  end.
Proof.
  cbv zeta.
  let plan := eval vm_compute in selection_guard in change selection_guard with plan.
  let found := eval vm_compute in
    (TemplateConversion.template_inductive selection_declarations selection_family) in
  change (TemplateConversion.template_inductive selection_declarations selection_family) with found.
  cbv iota zeta.
  repeat lazymatch goal with
    | |- context[KSubst.case_predicate ?n ?ci ?md ?id ?p] =>
      let computed := eval vm_compute in (KSubst.case_predicate n ci md id p) in
      change (KSubst.case_predicate n ci md id p) with computed; cbv iota zeta
  end.
  split; [vm_compute; discriminate|].
  split; [selection_edge|].
  split; [vm_compute; discriminate|].
  split; [apply KSubst.reduce_head_execution; coupled_plain_reduction|].
  split; [selection_edge|].
  lazymatch goal with
  | |- ?immediate /\ _ => assert (reached : immediate)
  end.
  { unfold partial_lt.
    lazymatch goal with
    | |- @orec_lt ?Q ?B ?step ?parent ?child _ =>
      apply (proj2 (KConv.lift_bind_edges selection_declarations template_exact_universes
        (fun _ => true) parent child
        (KSubst.reduce_head selection_declarations template_exact_universes
          (fun _ => true) selected_context Relevant selection_input)
        (KConv.after_ordinary selection_declarations template_exact_universes selected_context)))
    end.
    exists selection_input. split; [apply KSubst.reduce_head_execution; coupled_plain_reduction|].
    lazymatch goal with
    | |- @orec_lt ?Q ?B ?step ?parent _ ?tree =>
      let tree := eval hnf in tree in
      lazymatch tree with o_rec ?query ?next => exact (@top_lt Q B step parent query next) end
    end. }
  split; [exact reached|].
  split.
  - assert (prefix : clos_refl_trans KFull.term
        (fun t u => KSubst.head_step selection_declarations template_exact_universes
          (fun _ => true) selected_context Relevant t = Some u)
        selection_before_beta selection_input).
    { apply rt_step. vm_compute. reflexivity. }
    exact (proj2 (KConv.exposure_children_after_ordinary_prefix selection_declarations
      template_exact_universes (fun _ => true) selected_context
      selection_before_beta selection_input _ prefix) reached).
  - split; [now apply selection_guard_descends_after_wrapping_guard|].
    split; selection_edge.
Qed.

From Stdlib Require Import List PeanoNat.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalComplete PCUICNormalInjectivity PCUICNormalCoreSize PCUICNormalForms.
Import TypingCertificates.

Section EndpointSizes.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Local Lemma type_core_size_at_atom Γ A W n s :
  deep_type Σ Γ A n s ->
  whred Σ Γ A W -> whnf Σ Γ W ->
  (match W with tRel _ | tSort _ => True | _ => False end) ->
  nf_core_size n = 1.
Proof.
  intros cert red stop atom.
  depelim cert. depelim cert1.
  assert (W = A') as -> by (exact (whnf_reduct_unique wfΣ hNorm hInj red stop cert1_1 cert1_2)).
  destruct A'; cbn in atom; try contradiction.
  - depelim cert2.
    pose proof (normal_derivation_neutral_rel_form _ cert2_2) as shape.
    cbn [neutral_rel_form_property] in shape. now rewrite shape.
  - depelim cert2; try reflexivity.
    exfalso. eapply deep_whne_not_sort; eassumption.
Qed.

Local Lemma sorted_value_core_size_at_atom Γ A W n T nT r s :
  deep_normal Σ Γ A n T nT r ->
  Σ ⨾ Γ ⊢ A : tSort s ->
  whred Σ Γ A W -> whnf Σ Γ W ->
  (match W with tRel _ | tSort _ => True | _ => False end) ->
  nf_core_size n = 1.
Proof.
  intros cert typed red stopped atom.
  destruct (deep_normal_typed_at_sort wfΣ hNorm hInj cert typed) as [s' cert'].
  exact (type_core_size_at_atom Γ A W n s' cert' red stopped atom).
Qed.
(** The core-size test depends only on the two stopped relative operands
    of the first comparison and the two sort endpoints of the next. *)
Lemma relative_and_sort_selections_have_equal_core_size Γ Δ i j X Y
    nl nr ml mr A B nA nB sa sb si sj sx sy u v :
  deep_normal Σ Γ (tRel i) nl A nA sa ->
  deep_normal Σ Γ (tRel j) nr B nB sb ->
  typing Σ Γ (tRel i) (tSort si) ->
  typing Σ Γ (tRel j) (tSort sj) ->
  option_map decl_body (nth_error Γ i) = Some None ->
  option_map decl_body (nth_error Γ j) = Some None ->
  deep_type Σ Δ X ml sx -> deep_type Σ Δ Y mr sy ->
  whred Σ Δ X (tSort u) -> whred Σ Δ Y (tSort v) ->
  Nat.max (nf_core_size ml) (nf_core_size mr) =
  Nat.max (nf_core_size nl) (nf_core_size nr).
Proof.
  intros cl cr tl tr di dj dl dr rl rr.
  assert (hl : nf_core_size nl = 1).
  { eapply (sorted_value_core_size_at_atom _ _ (tRel i)); try eassumption.
    - apply dn_red_refl.
    - apply dn_whnf_ne, dn_whne_rel, di.
    - exact I. }
  assert (hr : nf_core_size nr = 1).
  { eapply (sorted_value_core_size_at_atom _ _ (tRel j)); try eassumption.
    - apply dn_red_refl.
    - apply dn_whnf_ne, dn_whne_rel, dj.
    - exact I. }
  assert (kl : nf_core_size ml = 1).
  { eapply (type_core_size_at_atom _ _ (tSort u)); try eassumption.
    - apply dn_whnf_sort.
    - exact I. }
  assert (kr : nf_core_size mr = 1).
  { eapply (type_core_size_at_atom _ _ (tSort v)); try eassumption.
    - apply dn_whnf_sort.
    - exact I. }
  now rewrite hl, hr, kl, kr.
Qed.
End EndpointSizes.

End RepeatedMotiveSelection.

(** The left guard reaches a second singleton before exposing its product.
    The outer singleton then returns a constant function, so beta reduction
    erases the entire application and exposes a sort. *)
Example advancing_singleton_application_exposes_a_sort :
  let base := [Ast.Env.vass irrelevant_label (Ast.mkApps (Ast.tInd direct_proof []) [direct_true])] in
  let locals := KFull.read_context base in
  let carrier := Ast.tProd label direct_B (Ast.tSort (Sort.super Sort.type0)) in
  let fn := Ast.tLambda label direct_B ty in
  let top := Ast.tSort (Sort.super (Sort.super Sort.type0)) in
  let motive := nested_singleton_type_case (Ast.tRel 1) top (Ast.tRel 0) carrier in
  let inner := KFull.read 1 (nested_singleton_type_case direct_true top (Ast.tRel 0) carrier) in
  let receiver := nested_singleton_type_case direct_true motive (Ast.tRel 0) fn in
  let input := KFull.read 1 (Ast.mkApps receiver [direct_true]) in
  let reduct := KFull.read 1 (Ast.mkApps fn [direct_true]) in
  match KSubst.prepare_singleton_request direct_env template_exact_universes locals Relevant input with
  | Some request =>
    KSubst.reduce_head direct_env template_exact_universes (fun _ => true)
      request.(KSubst.singleton_locals) Relevant request.(KSubst.singleton_left) ↦ inner /\
    KConv.expose_coupled direct_env template_exact_universes (fun _ => true)
      request.(KSubst.singleton_locals) Relevant request.(KSubst.singleton_left) ↦ KFull.read 1 carrier /\
    (~ KConv.guard_has_ordinary_verdict direct_env template_exact_universes (fun _ => true) request) /\
    KConv.run_coupled_sorted direct_env template_exact_universes (fun _ => true)
      request.(KSubst.singleton_locals) request.(KSubst.singleton_left)
      request.(KSubst.singleton_right) ↦ Some true /\
    KSubst.contract_singleton_in_head direct_env template_exact_universes
      (KConv.run_coupled_sorted direct_env template_exact_universes (fun _ => true))
      locals Relevant input ↦ Some reduct /\
    KConv.expose_coupled direct_env template_exact_universes (fun _ => true) locals Relevant input ↦
      KFull.read 1 ty /\
    partial_lt (KConv.kernel_step direct_env template_exact_universes (fun _ => true))
      (KConv.exposure_request locals Relevant reduct)
      (KConv.exposure_request locals Relevant input)
  | None => False end.
Proof.
  cbv zeta.
  lazymatch goal with |- match ?query with Some _ => _ | None => _ end =>
    let prepared := eval vm_compute in query in change query with prepared
  end. cbv iota.
  lazymatch goal with |- ?observation /\ _ =>
    assert (left_reduces : observation) by (apply KSubst.reduce_head_execution; coupled_plain_reduction)
  end. split; [exact left_reduces|].
  split; [unfold KConv.expose_coupled; enter_coupled_graph; coupled_graph|]. split.
  { intros [equal | (l & h & [ready lhs] & rhs & finished & rest)]; [discriminate|].
    rewrite <- (eq_trans (eq_sym ((proj2 left_reduces) ready)) (lhs ready)) in finished.
    discriminate. }
  lazymatch goal with |- ?verdict /\ _ =>
    assert (accepts : verdict) by (unfold KConv.run_coupled_sorted; enter_coupled_graph; coupled_graph)
  end. split; [exact accepts|].
  lazymatch goal with |- ?step /\ _ => assert (contract : step)
  end.
  { apply KSubst.prepare_singleton_request_observes.
    lazymatch goal with |- KSubst.execute_singleton_request _ ?plan ↦ _ =>
      let prepared := eval vm_compute in plan in change plan with prepared
    end. cbn [KSubst.execute_singleton_request].
    eapply hasdef_bind; [exact accepts|apply hasdef_ret]. }
  split; [exact contract|]. split.
  - eapply KConv.expose_coupled_advance.
    + apply KSubst.reduce_head_execution. coupled_plain_reduction.
    + exact contract.
    + eapply KConv.expose_coupled_stop.
      * apply KSubst.reduce_head_execution. coupled_plain_reduction.
      * apply KSubst.prepare_singleton_request_observes. apply hasdef_ret.
  - lazymatch goal with
    | |- partial_lt _ _ (KConv.exposure_request ?locals Relevant ?input) =>
      let prepared := eval vm_compute in
        (KSubst.prepare_singleton_request direct_env template_exact_universes locals Relevant input) in
      lazymatch prepared with
      | Some ?computed =>
        eapply KConv.singleton_advance_exposure_child with (exposed := input) (plan := computed)
      end
    end.
    + apply KSubst.reduce_head_execution. coupled_plain_reduction.
    + vm_compute. reflexivity.
    + exact accepts.
    + vm_compute. reflexivity.
Qed.

(** The right motive ignores the changed definition. Beta reduction exposes a
    singleton at the root; testing its false index against the constructor's
    true index compares a sort with Bool and leaves the case stationary. *)
Example selected_motive_rejects_a_root_guard_without_unfolding_a_local :
  let ind := mkInd (MPfile [], "MotiveGuard"%bs) 0 in
  let bool_info := {| ci_ind := direct_bool; ci_npar := 0; ci_relevance := Relevant |} in
  let family := Ast.tCase bool_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := Ast.tSort (Sort.super Sort.type0); Ast.pinvert := Some [] |}
    (Ast.tRel 1) [ln_case_branch ty; ln_case_branch direct_B] in
  let guarded := nested_singleton_type_case direct_false family (Ast.tRel 0) direct_true in
  let base := [Ast.Env.vass irrelevant_label (Ast.mkApps (Ast.tInd direct_proof []) [direct_false])] in
  let parameters := [Ast.Env.vass label ty] in
  let indices := [Ast.Env.vdef label (Ast.tRel 0) ty] in
  let constructor := heads_ctor [] [] (Ast.tProd label ty (Ast.tApp (Ast.tRel 1) [Ast.tRel 0])) in
  let declarations := (ind.(inductive_mind), heads_decl ind parameters indices [constructor]) :: direct_env in
  let info := {| ci_ind := ind; ci_npar := 1; ci_relevance := Relevant |} in
  let predicate param := {| Ast.puinst := []; Ast.pparams := [param];
    Ast.pcontext := [label; label]; Ast.preturn := ty; Ast.pinvert := Some [] |} in
  let beta := Ast.mkApps (Ast.tLambda label ty (Ast.tRel 0)) [direct_B] in
  match TemplateConversion.template_inductive declarations ind with
  | Some (md, id) =>
    match KSubst.case_predicate 1 info md id (predicate direct_B),
          KSubst.case_predicate 1 info md id (predicate beta) with
    | Some selected, Some original =>
      let locals := KSubst.extend_telescope 1 selected (KFull.read_context base) in
      let input := Ast.mkApps (Ast.tLambda label ty (Ast.lift0 1 (Ast.lift0 2 guarded))) [direct_B] in
      let reached := KFull.read 3 (Ast.lift0 2 guarded) in
      selected <> original /\
      KSubst.reduce_head declarations template_exact_universes (fun _ => true) locals Relevant
        (KFull.read 3 input) ↦ reached /\
      match KSubst.prepare_singleton_request declarations template_exact_universes locals Relevant reached with
      | Some request => KConv.run_coupled_sorted declarations template_exact_universes (fun _ => true)
          request.(KSubst.singleton_locals) request.(KSubst.singleton_left)
          request.(KSubst.singleton_right) ↦ Some false /\
          KConv.expose_coupled declarations template_exact_universes (fun _ => true) locals Relevant
            (KFull.read 3 input) ↦ reached
      | None => False end
    | _, _ => False end
  | None => False end.
Proof.
  cbv zeta. split; [discriminate|].
  lazymatch goal with |- ?prefix /\ _ =>
    assert (ordinary : prefix) by (apply KSubst.reduce_head_execution; coupled_plain_reduction)
  end. split; [exact ordinary|].
  lazymatch goal with
    | |- match ?query with Some _ => _ | None => _ end =>
      let request := eval vm_compute in query in change query with request
    end. cbv iota.
  lazymatch goal with |- ?verdict /\ _ =>
    assert (rejects : verdict) by (unfold KConv.run_coupled_sorted; enter_coupled_graph; coupled_graph)
  end. split; [exact rejects|].
  eapply KConv.expose_coupled_stop; [exact ordinary|].
  apply KSubst.prepare_singleton_request_observes.
  lazymatch goal with |- KSubst.execute_singleton_request _ ?plan ↦ _ =>
    let prepared := eval vm_compute in plan in change plan with prepared
  end. cbn [KSubst.execute_singleton_request].
  eapply hasdef_bind; [exact rejects|apply hasdef_ret].
Qed.

Example kernel_coupled_comparison_checks_an_applied_stuck_case :
  let predicate :=
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ln_boolean_function; Ast.pinvert := Some [] |} in
  let identity := Ast.tLambda label direct_B (Ast.tRel 0) in
  let redex := Ast.tApp (Ast.tLambda label ln_boolean_function (Ast.tRel 0)) [identity] in
  let apply_case branch := Ast.tApp
    (Ast.tCase ln_case_info predicate (Ast.tRel 0)
      [ln_case_branch branch; ln_case_branch identity]) [direct_true] in
  let locals := KFull.read_context [Ast.Env.vass label direct_B] in
  KConv.run_coupled direct_env template_exact_universes (fun _ => true)
    locals (KFull.read 1 (apply_case redex)) (KFull.read 1 (apply_case identity)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reads_the_motive_of_a_stuck_case :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let locals := KFull.read_context [Ast.Env.vass label direct_B; Ast.Env.vass label direct_B] in
  let unit_value := Ast.tConstruct direct_wrapper 0 [] in
  let subject receiver := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := unit_eta_type; Ast.pinvert := Some [] |}
    receiver [ln_case_branch unit_value; ln_case_branch unit_value] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false) locals
    (KFull.read 2 (subject (Ast.tRel 0))) (KFull.read 2 (subject (Ast.tRel 1))) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reads_a_dependent_projection_carrier :
  let declarations := (unit_eta_env ++ firstn 1 direct_parameterized_env)%list in
  let carrier := direct_parameterized_type unit_eta_type in
  let locals := KFull.read_context [Ast.Env.vass label carrier; Ast.Env.vass label carrier] in
  let field n := Ast.tProj direct_parameterized_projection (Ast.tRel n) in
  KConv.run_coupled declarations template_exact_universes (fun _ => false) locals
    (KFull.read 2 (field 0)) (KFull.read 2 (field 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_projection_carrier_alias :
  let name := TemplateDirectDeclarationTests.declaration_test_kn "record_alias"%bs in
  let alias := TemplateDirectDeclarationTests.declaration_test_constant ty
    (Some (direct_parameterized_type unit_eta_type)) in
  let declarations := ((name, Ast.Env.ConstantDecl alias) ::
    unit_eta_env ++ firstn 1 direct_parameterized_env)%list in
  let carrier := Ast.tConst name [] in
  let locals := KFull.read_context [Ast.Env.vass label carrier; Ast.Env.vass label carrier] in
  let field n := Ast.tProj direct_parameterized_projection (Ast.tRel n) in
  KConv.run_coupled declarations template_exact_universes (fun _ => true) locals
    (KFull.read 2 (field 0)) (KFull.read 2 (field 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_accepts_irrelevant_locals_before_exposure :
  let carrier := Ast.mkApps (Ast.tInd direct_proof []) [direct_true] in
  let locals := KFull.read_context
    [Ast.Env.vass irrelevant_label carrier; Ast.Env.vass irrelevant_label carrier] in
  KConv.run_coupled direct_env template_exact_universes (fun _ => true) locals
    (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; constructor.
Qed.

Example kernel_coupled_comparison_accepts_renamed_product_binders_before_exposure :
  KConv.run_coupled [] template_exact_universes (fun _ => false)
    [] (KFull.read 0 (Ast.tProd label ty ty))
    (KFull.read 0 (Ast.tProd renamed_label ty ty)) ↦ Some true.
Proof.
  unfold KConv.run_coupled.
  enter_coupled_graph; constructor.
Qed.

Example kernel_coupled_comparison_accepts_renamed_products_after_exposure :
  let locals := KFull.read_context
    [Ast.Env.vdef label (Ast.tProd label ty ty) ty;
     Ast.Env.vdef label (Ast.tProd renamed_label ty ty) ty] in
  KConv.run_coupled [] template_exact_universes (fun _ => false) locals
    (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph.
  do 2 (lazymatch goal with
    | |- @orec_graph ?Q ?B ?step ?q ?tree _ =>
      let tree := eval hnf in tree in
      lazymatch tree with
      | o_rec ?request ?next =>
        eapply (@rec_graph Q B step q request next); [coupled_graph|]
      end
    end).
  constructor.
Qed.

Example kernel_coupled_comparison_rejects_a_sort_product_mismatch :
  KConv.run_coupled [] template_exact_universes (fun _ => false)
    [] (KFull.read 0 ty) (KFull.read 0 (Ast.tProd label ty ty)) ↦ Some false.
Proof.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_head_step_does_not_reduce_an_irrelevant_case_receiver :
  let info := {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Irrelevant |} in
  let proof := Ast.tLetIn irrelevant_label (Ast.tConstruct direct_proof 0 [])
    (Ast.mkApps (Ast.tInd direct_proof []) [direct_true]) (Ast.tRel 0) in
  let subject := Ast.tCase info ln_case_predicate proof [ln_case_branch direct_true] in
  KSubst.contract_step direct_env template_exact_universes (fun _ => false) [] 1 Relevant
    (KFull.read 0 subject) = None.
Proof. reflexivity. Qed.

Example kernel_readback_distinguishes_a_bound_index_and_a_free_name :
  KFull.syntax (KFull.read 2 (Ast.tLambda label (Ast.tRel 0) (Ast.tRel 0))) =
    Ast.tLambda label (Ast.tRel 2) (Ast.tRel 0).
Proof. reflexivity. Qed.

Example kernel_readback_roundtrips_a_recursive_call :
  KFull.close 1 (KFull.read 1 (Ast.tFix [ln_recursive_call] 0)) =
    Ast.tFix [ln_recursive_call] 0.
Proof. reflexivity. Qed.

Local Definition complete_infer guard raw Γ :=
  TemplateLNComplete.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance guard raw Γ.

Example complete_inference_declines_a_dangling_index :
  complete_infer (fun _ _ _ => false) (Ast.tRel 1) [local_type] ↦ None.
Proof. apply hasdef_ret. Qed.

Example complete_inference_declines_a_nested_application_head :
  complete_infer (fun _ _ _ => false)
    (Ast.tApp (Ast.tApp identity [direct_B]) [direct_true]) [] ↦ None.
Proof. apply hasdef_ret. Qed.

Local Definition complete_identity : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := label;
     TemplateBasicAst.dtype := Ast.tProd label ty ty;
     TemplateBasicAst.dbody := identity;
     TemplateBasicAst.rarg := 0 |}.

Example complete_inference_checks_guard_in_the_original_context :
  complete_infer
    (fun kind Γ block =>
       negb kind &&
       match Γ, block with
       | [decl], [definition] =>
         Nat.eqb (TemplateBasicAst.rarg definition) 0 &&
         match TemplateBasicAst.decl_body decl with Some _ => true | None => false end
       | _, _ => false
       end)%bool
    (Ast.tFix [complete_identity] 0) [local_def] ↦ Some (Ast.tProd label ty ty).
Proof.
  unfold complete_infer, complete_identity, identity, ty.
  rewrite TemplateLNComplete.infer_agrees.
  Timeout 20 ln_case_fixture.
Qed.

Example complete_inference_rejects_a_guard_decline :
  complete_infer (fun _ _ _ => false)
    (Ast.tFix [complete_identity] 0) [local_def] ↦ None.
Proof.
  unfold complete_infer, complete_identity, identity, ty.
  rewrite TemplateLNComplete.infer_agrees.
  Timeout 20 ln_case_fixture.
Qed.

Local Ltac observe_encoded_typing :=
  first [ solve [apply hasdef_ret]
        | progress cbn [KTyping.share_ln_inference]; observe_encoded_typing
        | progress unfold KTyping.cumulative; cbn beta iota; observe_encoded_typing
        | progress cbn [RefLeaves.head RefLeaves.cumulative]; observe_encoded_typing
        | solve [unfold RefLeaves.run;
                 apply NS.short_run_cached_request_spec; enter_coupled_graph; coupled_graph]
        | solve [unfold KConv.expose_cached, KConv.share_ln_exposure; apply KConv.run_cached_request_spec;
                 enter_coupled_graph; coupled_graph]
        | solve [apply KConv.run_cached_sorted_cumul_spec; unfold KConv.run_coupled_sorted_cumul;
                 enter_coupled_graph; coupled_graph]
        | solve [apply KConv.run_cached_cumul_spec; unfold KConv.run_coupled_cumul;
                 enter_coupled_graph; coupled_graph]
        | solve [unfold NS.run_short_cumul; enter_coupled_graph; coupled_graph]
        | solve [unfold NS.run_short_sorted_cumul, NS.share_ln_cumul; cbn beta; enter_coupled_graph; coupled_graph]
        | eapply hasdef_bind;
          [observe_encoded_typing | cbn beta iota zeta; observe_encoded_typing] ].

Local Definition ln_arity_test_guard : direct_staged_guard := fun _ _ _ _ _ _ _ => false.
Local Definition ln_arity_test_params := List.app arity_test_let arity_test_param.
Local Definition ln_arity_test_block :=
  arity_test_block ln_arity_test_params 1 [arity_test_canonical ln_arity_test_params arity_test_index].
Local Definition ln_arity_test_env := direct_prefix TemplateDirectDeclarationTests.declaration_test_univs
  MetaRocq.Common.Environment.Retroknowledge.empty [(TemplateDirectDeclarationTests.declaration_test_kn (Ast.Env.ind_name (arity_test_canonical [] [])), Ast.Env.InductiveDecl ln_arity_test_block)].

Example ln_checks_a_dependent_inductive_arity_with_a_local_definition :
  TemplateLNEnvironment.check_environment_complete true ln_arity_test_guard ln_arity_test_env
  ↦ Some ln_arity_test_env.
Proof.
  unfold TemplateLNEnvironment.check_environment_complete,
    TemplateLNEnvironment.check_environment_with_ln_arities,
    TemplateLNEnvironment.check_environment_encoded,
    TemplateLNEnvironment.TemplateLNEnvironment.check_environment_using.
  replace (ssrbool.is_left
    (PCUICEnvUniverses.on_global_univs_dec (Ast.Env.universes ln_arity_test_env))) with true by reflexivity.
  unfold TemplateLNEnvironment.TemplateLNEnvironment.check_declarations_using, ln_arity_test_env.
  cbn [direct_prefix Ast.Env.universes Ast.Env.retroknowledge Ast.Env.declarations].
  observe_encoded_typing.
Qed.

Local Definition kernel_infer_fixture raw_context subject :=
  KTyping.infer direct_env template_exact_universes (fun _ => false) (fun _ => true)
    (fun _ _ => true) (fun _ _ _ => false)
    (KFull.read_context raw_context) (KFull.read (length raw_context) subject).

Example kernel_typing_reabstracts_a_dependent_identity_type :
  kernel_infer_fixture []
    (Ast.tLambda label (Ast.tSort Sort.type0)
      (Ast.tLambda label (Ast.tRel 0) (Ast.tRel 0))) ↦
    Some (KFull.read 0 (Ast.tProd label (Ast.tSort Sort.type0)
      (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)))).
Proof.
  unfold kernel_infer_fixture, KTyping.infer; rewrite ?KTyping.infer_with_policy_exact.
  cbn [length KFull.read_context KFull.syntax KFull.read KFull.read_at
    KFull.map_free_shared TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at].
  unfold KTyping.infer_lambda, KTyping.infer_sort, KTyping.bind_some.
  observe_encoded_typing.
Qed.

Example kernel_typing_validates_a_constant_instance :
  KTyping.infer (global_identity Relevant) template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => false) (fun _ _ _ => false) []
    (KFull.read 0 (Ast.tConst global_key [])) ↦ None.
Proof. apply hasdef_ret. Qed.

Example kernel_typing_checks_the_declared_natural_family :
  KTyping.infer tr_declarations template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => true) (fun _ _ _ => false) []
    (KFull.read 0 (Ast.tNat ln_test_nat (NatLit.of_N 42%N))) ↦
  Some (KFull.read 0 (Ast.tInd ln_test_nat [])).
Proof. apply hasdef_ret. Qed.

Local Definition kernel_declaration_fixture relevance :=
  KTyping.check_declaration direct_env template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => true) (fun _ _ _ => false) [] relevance
    (KFull.read 0 (Ast.tSort (Sort.super Sort.type0)))
    (Some (KFull.read 0 (Ast.tSort Sort.type0))).

Local Ltac observe_kernel_declaration :=
  unfold kernel_declaration_fixture, KTyping.check_declaration, KTyping.check_declaration_with_policy, KTyping.check_declaration_from_inference,
    KTyping.infer, KTyping.infer_sort, KTyping.check, KTyping.bind_some; rewrite ?KTyping.infer_with_policy_exact;
  cbn [length KFull.read_at KFull.read KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at];
  observe_encoded_typing.

Example kernel_typing_checks_a_declaration_body :
  kernel_declaration_fixture Relevant ↦ Some (Sort.super (Sort.super Sort.type0)).
Proof. observe_kernel_declaration. Qed.

Example kernel_typing_rejects_a_declaration_relevance_mismatch :
  kernel_declaration_fixture Irrelevant ↦ None.
Proof. observe_kernel_declaration. Qed.

Example kernel_typing_instantiates_an_encoded_projection :
  let locals := [TemplateBasicAst.mkdecl label None (direct_parameterized_type direct_B)] in
  KTyping.infer direct_parameterized_env template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => true) (fun _ _ _ => false) (KFull.read_context locals)
    (KFull.read 1 (Ast.tProj direct_parameterized_projection (Ast.tRel 0))) ↦
  Some (KFull.read 1 direct_B).
Proof.
  cbv zeta.
  unfold KTyping.infer; rewrite ?KTyping.infer_with_policy_exact.
  cbn [length KFull.read_context KFull.read KFull.read_at KFull.syntax
    KFull.map_free_shared TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step
    KTyping.infer_at].
  unfold KTyping.infer_projection, KTyping.bind_some.
  observe_encoded_typing.
Qed.

Module EncodedPrimitiveFixture.
Import MetaRocq.Common.Environment.Retroknowledge.
Local Definition declared := global_identity Relevant.
Local Definition registered :=
  {| retro_int63 := Some global_key; retro_float64 := None; retro_string := None;
     retro_array := Some global_key; retro_quot := None; retro_quot_mk := None;
     retro_eq := None |}.
Local Definition universes :=
  template_environment_universes UnivConstraintSet.empty registered (template_summary_of declared).
Local Definition infer := KTyping.infer declared universes
  (fun _ => false) (fun _ => true) (fun _ _ => true) (fun _ _ _ => false) [].

Example kernel_typing_reads_the_registered_scalar_type :
  infer (KFull.read 0 (Ast.tInt 0%uint63)) ↦
  Some (KFull.read 0 (Ast.tConst global_key [])).
Proof. apply hasdef_ret. Qed.

Example kernel_typing_checks_the_default_and_elements_of_an_array :
  let u := Universe.succ (Universe.make LevelExpr.type1) in
  infer (KFull.read 0
    (Ast.tArray u [Ast.tSort Sort.type0] (Ast.tSort Sort.type0) (Ast.tSort Sort.type1))) ↦
  Some (KFull.read 0 (Ast.tApp (Ast.tConst global_key [u]) [Ast.tSort Sort.type1])).
Proof.
  cbv zeta.
  unfold infer, KTyping.infer; rewrite ?KTyping.infer_with_policy_exact.
  cbn [length KFull.read KFull.read_at KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at].
  unfold KTyping.infer_array, KTyping.check, KTyping.bind_some.
  observe_encoded_typing.
Qed.
End EncodedPrimitiveFixture.

Local Definition kernel_infer_record_fixture :=
  KTyping.infer direct_parameterized_env template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => true) (fun _ _ _ => false) [].

Local Ltac observe_kernel_global :=
  unfold kernel_infer_record_fixture, direct_parameterized_box,
    direct_parameterized_type, direct_B, direct_true;
  rewrite KTyping.infer_exact;
  cbn [length KFull.read KFull.read_at KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at];
  unfold KTyping.infer_spine, KTyping.infer_inductive, KTyping.infer_constructor;
  cbn beta iota zeta;
  unfold KTyping.check, KTyping.bind_some;
  observe_encoded_typing.

Example kernel_typing_checks_a_saturated_inductive :
  kernel_infer_record_fixture (KFull.read 0 (direct_parameterized_type direct_B)) ↦
  Some (KFull.read 0 (Ast.tSort (subst_instance_sort [] Sort.type0))).
Proof. observe_kernel_global. Qed.

Example kernel_typing_instantiates_a_saturated_constructor_type :
  kernel_infer_record_fixture (KFull.read 0 (direct_parameterized_box direct_B direct_true)) ↦
  Some (KFull.read 0 (direct_parameterized_type direct_B)).
Proof. observe_kernel_global. Qed.

Local Definition kernel_fix_typing_fixture guard :=
  KTyping.infer direct_env template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => true) guard
    (KFull.read_context [local_def]) (KFull.read 1 (Ast.tFix [complete_identity] 0)).

Local Ltac observe_kernel_fix_typing :=
  unfold kernel_fix_typing_fixture, complete_identity, identity, ty, KTyping.infer; rewrite ?KTyping.infer_with_policy_exact;
  cbn [length KFull.read_context KFull.read KFull.read_at KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at];
  unfold KTyping.infer_recursive, KTyping.infer_product, KTyping.infer_lambda,
    KTyping.infer_sort, KTyping.check, KTyping.bind_some;
  observe_encoded_typing.

Example kernel_typing_checks_a_fixpoint_with_the_original_guard :
  kernel_fix_typing_fixture (fun kind locals block =>
    andb (negb kind)
      (match locals, block with
       | [decl], [definition] =>
         andb (Nat.eqb (TemplateBasicAst.rarg definition) 0)
           (match TemplateBasicAst.decl_body decl with Some _ => true | None => false end)
       | _, _ => false
       end)) ↦ Some (KFull.read 1 (Ast.tProd label ty ty)).
Proof. observe_kernel_fix_typing. Qed.

Example kernel_typing_rejects_a_recursive_guard_decline :
  kernel_fix_typing_fixture (fun _ _ _ => false) ↦ None.
Proof. observe_kernel_fix_typing. Qed.

Local Definition kernel_bool_case_for_typing indices :=
  Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
      Ast.preturn := direct_B; Ast.pinvert := indices |}
    direct_true [ln_case_branch direct_true; ln_case_branch direct_true].

Example kernel_typing_checks_a_case_with_its_motive_and_branches :
  kernel_infer_fixture [] (kernel_bool_case_for_typing (Some [])) ↦
    Some (KFull.read 0
      (Ast.mkApps (Ast.tLambda label direct_B direct_B) [direct_true])).
Proof.
  unfold kernel_infer_fixture, kernel_bool_case_for_typing, ln_case_branch, KTyping.infer; rewrite ?KTyping.infer_with_policy_exact.
  cbn [length KFull.read_context KFull.read_at KFull.read KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at].
  unfold KTyping.infer_case, KTyping.check_case_branches,
    KTyping.infer_sort, KTyping.check, KTyping.bind_some.
  observe_encoded_typing.
Qed.

Example kernel_typing_checks_the_nested_singleton_carrier :
  KTyping.check_term direct_env template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => true) (fun _ _ _ => false)
    (KFull.read_context kernel_singleton_context)
    (KFull.read 1 nested_singleton_sort_carrier)
    (KFull.read 1 (Ast.tSort (Sort.super Sort.type0))) ↦ Some tt.
Proof.
  unfold nested_singleton_sort_carrier, nested_singleton_type_case, ty,
    KTyping.check_term, KTyping.check_term_with_policy, KTyping.infer, KTyping.check; rewrite ?KTyping.infer_with_policy_exact.
  cbn [length KFull.read_context KFull.read KFull.read_at KFull.syntax
    KFull.map_free_shared TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step
    KTyping.infer_at].
  unfold KTyping.infer_case, KTyping.check_case_branches,
    KTyping.infer_sort, KTyping.check, KTyping.bind_some.
  observe_encoded_typing.
Qed.

Example kernel_typing_declines_a_case_without_inversion_indices :
  kernel_infer_fixture [] (kernel_bool_case_for_typing None) ↦ None.
Proof. apply hasdef_ret. Qed.

Local Definition kernel_cast_fixture declarations guard raw :=
  KTyping.infer_original declarations template_exact_universes (fun _ => true)
    (fun _ => true) (fun _ _ => true) guard [] raw.

Local Ltac observe_kernel_cast :=
  unfold kernel_cast_fixture, KTyping.infer_original, KTyping.infer_original_with_policy;
  cbn [KTyping.infer_casts TemplateContract.cast_free TemplateContract.term_forall
    TemplateDirectCheckEliminations.direct_cast_view];
  unfold KTyping.infer, KTyping.infer_lambda, KTyping.infer_product,
    KTyping.infer_sort, KTyping.check, KTyping.bind_some; rewrite ?KTyping.infer_with_policy_exact;
  cbn [TemplateDirectCheckApplication.direct_saturated KTyping.apply_arguments];
  unfold KTyping.apply_argument, KTyping.check, KTyping.bind_some;
  cbn [length KFull.read_at KFull.read KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at];
  observe_encoded_typing.

Example kernel_typing_validates_a_cast_and_its_target :
  let expected := Ast.tSort (Sort.super Sort.type0) in
  let target := Ast.tCast expected Cast (Ast.tSort (Sort.super (Sort.super Sort.type0))) in
  kernel_cast_fixture [] (fun _ _ _ => false) (Ast.tCast ty Cast target) ↦ Some (KFull.read 0 expected).
Proof. cbv zeta. observe_kernel_cast. Qed.

Example kernel_typing_rejects_an_incompatible_cast_target :
  kernel_cast_fixture [] (fun _ _ _ => false) (Ast.tCast ty Cast (Ast.tSort Sort.sProp)) ↦ None.
Proof. observe_kernel_cast. Qed.

Example kernel_typing_checks_a_cast_beneath_a_binder :
  kernel_cast_fixture [] (fun _ _ _ => false) (Ast.tLambda label ty (Ast.tCast (Ast.tRel 0) Cast ty)) ↦
    Some (KFull.read 0 (Ast.tProd label ty ty)).
Proof. observe_kernel_cast. Qed.

Example kernel_typing_checks_a_cast_in_a_spine_argument :
  let domain := Ast.tSort (Sort.super Sort.type0) in
  kernel_cast_fixture [] (fun _ _ _ => false)
    (Ast.tApp (Ast.tLambda label domain (Ast.tRel 0)) [Ast.tCast ty Cast domain]) ↦
    Some (KFull.read 0 domain).
Proof. cbv zeta. observe_kernel_cast. Qed.

Example kernel_typing_rejects_an_incompatible_cast_in_a_spine_argument :
  let domain := Ast.tSort (Sort.super Sort.type0) in
  kernel_cast_fixture [] (fun _ _ _ => false)
    (Ast.tApp (Ast.tLambda label domain (Ast.tRel 0))
      [Ast.tCast ty Cast (Ast.tSort Sort.sProp)]) ↦ None.
Proof. cbv zeta. observe_kernel_cast. Qed.

Example kernel_typing_casts_recursive_bodies_before_calling_the_guard :
  let definition :=
    {| TemplateBasicAst.dname := label; TemplateBasicAst.dtype := Ast.tProd label ty ty;
       TemplateBasicAst.dbody := Ast.tLambda label ty (Ast.tCast (Ast.tRel 0) Cast ty);
       TemplateBasicAst.rarg := 0 |} in
  kernel_cast_fixture [] (fun is_cofix locals block =>
    match is_cofix, locals, block with
    | false, [], [def] => TemplateSyntaxEquality.eqb_template_term (TemplateBasicAst.dbody def) (Ast.tLambda label ty (Ast.tRel 0))
    | _, _, _ => false
    end) (Ast.tFix [definition] 0) ↦ Some (KFull.read 0 (Ast.tProd label ty ty)).
Proof.
  cbv zeta.
  unfold kernel_cast_fixture, KTyping.infer_original, KTyping.infer_original_with_policy.
  cbn [KTyping.infer_casts TemplateContract.cast_free TemplateContract.term_forall
    TemplateDirectCheckEliminations.direct_cast_view].
  unfold KTyping.infer_recursive, KTyping.infer, KTyping.infer_product, KTyping.infer_lambda,
    KTyping.infer_sort, KTyping.check, KTyping.bind_some; rewrite ?KTyping.infer_with_policy_exact.
  cbn [length KFull.read_at KFull.read KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at].
  observe_encoded_typing.
Qed.

Example encoded_constant_checks_the_original_casts_and_returns_the_view :
  let declared_type := Ast.tSort (Sort.super Sort.type0) in
  let upper := Ast.tSort (Sort.super (Sort.super Sort.type0)) in
  let constant := TemplateDirectDeclarationTests.declaration_test_constant in
  TemplateLNConstantCheck.check_encoded_view [] template_exact_universes
    (fun _ => true) (fun _ _ => true) (fun _ _ _ => false)
    MetaRocq.Common.Environment.Retroknowledge.empty
    (TemplateDirectDeclarationTests.declaration_test_kn "cast"%bs)
    (constant (Ast.tCast declared_type Cast upper) (Some (Ast.tCast ty Cast declared_type))) ↦
    Some (constant declared_type (Some ty)).
Proof.
  cbv zeta.
  unfold TemplateLNConstantCheck.check_encoded_view,
    TemplateDirectDeclarationTests.declaration_test_constant,
    KTyping.check_declaration_with_casts, KTyping.check_cast_declaration_with_policy, KTyping.check_declaration_from_inference,
    KTyping.infer_original, KTyping.infer_original_with_policy.
  cbn [Ast.Env.cst_type Ast.Env.cst_body Ast.Env.cst_relevance Ast.Env.cst_quot option_map
    KTyping.infer_casts TemplateContract.cast_free TemplateContract.term_forall
    direct_constant_view TemplateDirectCheckEliminations.direct_cast_view].
  unfold KTyping.infer, KTyping.infer_sort, KTyping.check, KTyping.bind_some; rewrite ?KTyping.infer_with_policy_exact.
  cbn [length KFull.read_at KFull.read KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at].
  observe_encoded_typing.
Qed.

Local Definition quotient_type :=
  TemplateDirectQuotTests.quot_test_constant Environment.QuotType.

Local Definition cast_quotient sort :=
  {| Ast.Env.cst_type := Ast.tCast quotient_type.(Ast.Env.cst_type) Cast (Ast.tSort sort);
     Ast.Env.cst_body := quotient_type.(Ast.Env.cst_body);
     Ast.Env.cst_universes := quotient_type.(Ast.Env.cst_universes);
     Ast.Env.cst_relevance := quotient_type.(Ast.Env.cst_relevance);
     Ast.Env.cst_quot := quotient_type.(Ast.Env.cst_quot);
     Ast.Env.cst_height := quotient_type.(Ast.Env.cst_height);
     Ast.Env.cst_abbrev := quotient_type.(Ast.Env.cst_abbrev);
     Ast.Env.cst_opaque := quotient_type.(Ast.Env.cst_opaque) |}.

Local Ltac observe_encoded_quotient :=
  unfold cast_quotient, quotient_type;
  unfold TemplateLNConstantCheck.check_encoded_view, TemplateDirectQuotTests.quot_test_constant;
  cbn [Ast.Env.cst_type Ast.Env.cst_body Ast.Env.cst_relevance Ast.Env.cst_quot option_map
    TemplateContract.cast_free TemplateContract.term_forall andb];
  lazymatch goal with
  | |- p_bind (match ?schema with Some _ => _ | None => _ end) _ ↦ _ =>
      let checked := eval vm_compute in schema in
      replace schema with checked by (vm_compute; reflexivity)
  end;
  unfold KTyping.check_declaration_with_casts, KTyping.check_cast_declaration_with_policy, KTyping.check_declaration_from_inference,
    KTyping.infer_original, KTyping.infer_original_with_policy;
  cbn [KTyping.infer_casts TemplateContract.cast_free TemplateContract.term_forall
    TemplateDirectCheckEliminations.direct_cast_view];
  unfold KTyping.infer, KTyping.infer_sort, KTyping.check, KTyping.bind_some, KTyping.infer_product; rewrite ?KTyping.infer_with_policy_exact;
  cbn [length KFull.read_at KFull.read KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at];
  observe_encoded_typing.

Example encoded_quotient_validates_an_original_cast :
  let sort := PCUICQuotSchemaTyping.quot_sort TemplateDirectQuotTests.quot_kn
    TemplateDirectQuotTests.quot_mk_kn TemplateDirectQuotTests.eq_kn Environment.QuotType in
  TemplateLNConstantCheck.check_encoded_view TemplateDirectQuotTests.quot_test_inductives
    template_exact_universes (fun _ => true) (fun _ _ => true) (fun _ _ _ => false)
    TemplateDirectQuotTests.quot_test_retro TemplateDirectQuotTests.quot_kn
    (cast_quotient sort) ↦ Some quotient_type.
Proof. cbv zeta. observe_encoded_quotient. Qed.

Example encoded_quotient_rejects_an_incompatible_cast :
  TemplateLNConstantCheck.check_encoded_view TemplateDirectQuotTests.quot_test_inductives
    template_exact_universes (fun _ => true) (fun _ _ => true) (fun _ _ _ => false)
    TemplateDirectQuotTests.quot_test_retro TemplateDirectQuotTests.quot_kn
    (cast_quotient Sort.sProp) ↦ None.
Proof. observe_encoded_quotient. Qed.

Example staged_quotient_schema_accepts_after_cast_erasure :
  TemplateLNConstantCheck.check_staged_complete TemplateDirectQuotTests.quot_test_inductives
    template_exact_universes (fun _ => true) (fun _ _ => true) (fun _ _ _ => false)
    TemplateDirectQuotTests.quot_test_retro TemplateDirectQuotTests.quot_kn
    (cast_quotient Sort.sProp) ↦ Some quotient_type.
Proof.
  unfold TemplateLNConstantCheck.check_staged_complete, TemplateLNComplete.constant,
    cast_quotient, quotient_type, TemplateDirectQuotTests.quot_test_constant.
  cbn [Ast.Env.cst_quot].
  lazymatch goal with
  | |- p_bind (p_ret ?schema) _ ↦ _ =>
      let checked := eval vm_compute in schema in
      replace schema with checked by (vm_compute; reflexivity)
  end.
  eapply hasdef_bind; apply hasdef_ret.
Qed.

Example incompatible_quotient_cast_refutes_unrestricted_acceptance_transfer :
  ~ TemplateLNEnvironment.encoded_constant_acceptance
    [(TemplateDirectQuotTests.quot_kn, Ast.Env.ConstantDecl (cast_quotient Sort.sProp))].
Proof.
  intro transfer.
  destruct (transfer TemplateDirectQuotTests.quot_test_inductives template_exact_universes
    (fun _ => true) (fun _ _ => true) (fun _ _ _ => false)
    TemplateDirectQuotTests.quot_test_retro TemplateDirectQuotTests.quot_kn
    (cast_quotient Sort.sProp) quotient_type (or_introl eq_refl)
    staged_quotient_schema_accepts_after_cast_erasure) as [result observed].
  pose proof (TemplateDirectCheck.direct_hasdef_unique _ _ _
    encoded_quotient_rejects_an_incompatible_cast observed) as impossible.
  discriminate impossible.
Qed.

(** A relative variable can expose to different products in convertible
    definition contexts. Weak-head replay must allow different endpoints. *)
Module ConvertibleDefinitionContexts.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst
  PCUICWfUniverses PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification
  PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
Import ListNotations.
Import PCUICEnvironment.
Local Open Scope pcuic.
Local Definition binder := mkBindAnn nAnon Relevant.
Local Definition body_sort := tSort Sort.type0.
Local Definition body_type := tSort (Sort.super Sort.type0).
Local Definition domain_sort := Sort.super (Sort.super Sort.type0).
Local Definition long_value := tLetIn binder domain_sort body_sort body_type body_sort body_type.

Local Definition short_head := tProd binder (Sort.super Sort.type0) domain_sort body_sort body_type.
Local Definition long_head := tProd binder (Sort.super Sort.type0) domain_sort long_value body_type.
Local Definition head_sort := Sort.sort_of_product (Sort.super Sort.type0) domain_sort.
Local Definition head_type := tSort head_sort.
Local Definition storage_sort := Sort.super head_sort.
Local Definition short_context := [vdef binder storage_sort short_head head_type].
Local Definition long_context := [vdef binder storage_sort long_head head_type].

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.

Local Lemma value_typed Γ : wf_local Σ Γ -> typing Σ Γ body_sort body_type.
Proof. intro w. exact (type_Sort Σ Γ _ w (wf_sort_type0 Σ)). Qed.

Local Lemma domain_typed Γ : wf_local Σ Γ -> typing Σ Γ body_type (tSort domain_sort).
Proof. intro w. exact (type_Sort Σ Γ _ w (wf_sort_super (wf_sort_type0 Σ))). Qed.

Local Lemma body_declaration Γ : wf_local Σ Γ ->
  lift_typing0 (typing Σ Γ) (Judge (Some body_sort) body_type (Some domain_sort) (Some Relevant)).
Proof.
  intro w. split; [now apply value_typed|].
  exists domain_sort. split; [now apply domain_typed|].
  constructor. split; reflexivity.
Qed.

Local Lemma under_definition Γ : wf_local Σ Γ ->
  wf_local Σ (Γ ,, vdef binder domain_sort body_sort body_type).
Proof.
  intro w. apply wf_local_of_wf_local_c, (localenv_c_def (s' := domain_sort)).
  - constructor. split; reflexivity.
  - now apply value_typed.
  - now apply domain_typed.
  - now apply wf_local_c_of_wf_local.
Qed.

Local Lemma bodies_convertible Γ : wf_local Σ Γ ->
    convSpec0 typing Σ Γ long_value body_sort body_type.
Proof.
  intro w.
  change (convSpec0 typing Σ Γ long_value (subst0 [body_sort] body_sort) (subst0 [body_sort] body_type)).
  unfold long_value. eapply conv_zeta with (sB := domain_sort).
  - exact (body_declaration Γ w).
  - now apply value_typed, under_definition.
  - now apply domain_typed, under_definition.
Qed.

Local Lemma long_value_typed Γ : wf_local Σ Γ -> typing Σ Γ long_value body_type.
Proof.
  intro w.
  change (typing Σ Γ long_value (subst0 [body_sort] body_type)).
  unfold long_value. eapply type_LetIn.
  - exact (body_declaration Γ w).
  - now apply domain_typed, under_definition.
  - now apply value_typed, under_definition.
Qed.

Local Lemma product_binder Γ A : typing Σ Γ A body_type ->
  lift_typing0 (typing Σ Γ) (j_vass_s binder A (Sort.super Sort.type0)).
Proof.
  intro h. split; [exact tt|].
  exists (Sort.super Sort.type0). split; [exact h|].
  constructor. split; reflexivity.
Qed.

Local Lemma product_context Γ A : wf_local Σ Γ -> typing Σ Γ A body_type ->
  wf_local Σ (Γ ,, vass binder (Sort.super Sort.type0) A).
Proof.
  intros w h. apply wf_local_of_wf_local_c, (localenv_c_abs (s' := Sort.super Sort.type0)).
  - constructor. split; reflexivity.
  - exact h.
  - now apply wf_local_c_of_wf_local.
Qed.

Local Lemma product_heads_convertible :
  convSpec0 typing Σ [] long_head short_head head_type.
Proof.
  unfold long_head, short_head, head_type, head_sort.
  apply conv_Prod.
  - reflexivity.
  - apply eq_sort_refl.
  - apply wf_sort_super, wf_sort_type0.
  - apply eq_sort_refl.
  - apply wf_sort_super, wf_sort_super, wf_sort_type0.
  - apply product_binder, long_value_typed. constructor.
  - apply bodies_convertible. constructor.
  - apply conv_Sort.
    + apply product_context; [constructor|apply long_value_typed; constructor].
    + apply wf_sort_super, wf_sort_type0.
    + apply wf_sort_super, wf_sort_type0.
    + apply eq_sort_refl.
Qed.

Local Lemma head_sort_wf : wf_sort Σ head_sort.
Proof. apply wf_sort_product; repeat apply wf_sort_super; apply wf_sort_type0. Qed.

Local Lemma head_type_typed : typing Σ [] head_type (tSort storage_sort).
Proof. apply type_Sort; [constructor|exact head_sort_wf]. Qed.

Local Lemma short_head_typed : typing Σ [] short_head head_type.
Proof.
  apply type_Prod.
  - apply product_binder, value_typed. constructor.
  - apply domain_typed, product_context; [constructor|apply value_typed; constructor].
Qed.

Lemma convertible_product_contexts : conv_ctx Σ long_context short_context.
Proof.
  constructor.
  - apply conv_ctx_refl. constructor.
  - apply all_decls_alpha_vdef.
    + reflexivity.
    + apply eq_sort_refl.
    + exact (product_heads_convertible, short_head_typed).
    + split; [|exact head_type_typed].
      apply conv_Sort; [constructor|exact head_sort_wf|exact head_sort_wf|apply eq_sort_refl].
Qed.
End Typing.

Module Exposure := KConv.RankedExposure.
Section Observations.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison)
  (foreign : forall q, partial (template_response q)).
Local Notation step := (Exposure.oracle_body declarations universes foreign).

Local Lemma short_context_head :
  graph step (request_whnf (trans_local short_context) (Ast.tRel 0))
    (Some (trans short_head)).
Proof.
  apply orec_returns_graph.
  change (orec_returns step (TemplatePartial.call_whnf (trans_local short_context) (trans short_head))
    (Some (trans short_head))).
  econstructor; [apply orec_returns_graph; constructor | constructor].
Qed.

Local Lemma long_context_head :
  graph step (request_whnf (trans_local long_context) (Ast.tRel 0))
    (Some (trans long_head)).
Proof.
  apply orec_returns_graph.
  change (orec_returns step (TemplatePartial.call_whnf (trans_local long_context) (trans long_head))
    (Some (trans long_head))).
  econstructor; [apply orec_returns_graph; constructor | constructor].
Qed.

Lemma convertible_product_contexts_do_not_share_a_weak_head answer :
  graph step (request_whnf (trans_local short_context) (Ast.tRel 0)) answer ->
  graph step (request_whnf (trans_local long_context) (Ast.tRel 0)) answer ->
  False.
Proof.
  intros short long.
  pose proof (graph_functional _ _ _ _ short_context_head short) as e1.
  pose proof (graph_functional _ _ _ _ long_context_head long) as e2.
  discriminate (eq_trans e1 (eq_sym e2)).
Qed.
End Observations.

Section EncodedObservations.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison).

Local Definition observe_in Γ :=
  KConv.expose_coupled declarations universes (fun _ => true)
    (KFull.read_context (trans_local Γ)) Relevant (KFull.read 1 (Ast.tRel 0)).

Local Lemma short_context_exposed :
  observe_in short_context ↦ KFull.read 1 (trans short_head).
Proof.
  unfold observe_in. eapply KConv.expose_coupled_stop.
  - apply KSubst.reduce_head_execution.
    eapply KSubst.head_advance; [reflexivity|]. apply KSubst.head_stable. reflexivity.
  - apply hasdef_ret.
Qed.

Local Lemma long_context_exposed :
  observe_in long_context ↦ KFull.read 1 (trans long_head).
Proof.
  unfold observe_in. eapply KConv.expose_coupled_stop.
  - apply KSubst.reduce_head_execution.
    eapply KSubst.head_advance; [reflexivity|]. apply KSubst.head_stable. reflexivity.
  - apply hasdef_ret.
Qed.

Lemma convertible_product_contexts_have_different_ln_endpoints endpoint :
  observe_in short_context ↦ endpoint -> observe_in long_context ↦ endpoint -> False.
Proof.
  intros short long.
  destruct short as [readyS short], short_context_exposed as [readyS' short'].
  destruct long as [readyL long], long_context_exposed as [readyL' long'].
  pose proof (eq_trans (eq_sym (short' readyS')) (short readyS')) as short_eq.
  pose proof (eq_trans (eq_sym (long' readyL')) (long readyL')) as long_eq.
  discriminate (eq_trans short_eq (eq_sym long_eq)).
Qed.
End EncodedObservations.
End ConvertibleDefinitionContexts.

Module GuardDefinitionSuffix.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
Import PCUICAst.

Section GuardSuffixRegression.
  Context (Γ : context) (na : aname) (s : sort).
  Let T := tSort s.
  Let decl := vdef na (Sort.super (Sort.super s)) T (tSort (Sort.super s)).
  Let base := decl :: Γ.
  (** The left operand reads the oldest of three definitions. Exactly the
      two more recent declarations may be deleted by the guard replay. *)
  Example guard_replay_keeps_the_referenced_definition Δ L R :
    KConv.guard_definition_suffix (decl :: decl :: base) (tRel 2) (tSort s) Δ L R ->
    KConv.guard_needs_last_definition Δ L R ->
    Δ = base /\ L = tRel 0 /\ R = tSort s.
  Proof.
    intros path. remember (decl :: decl :: base) as start eqn:e in path.
    remember (tRel 2) as lhs eqn:l in path. remember (tSort s) as rhs eqn:r in path.
    destruct path as [G X Y|G binder u body A X Y Δ L R path]; subst.
    - cbn [KConv.guard_needs_last_definition]. intros [bad|bad]; exfalso; apply bad; reflexivity.
    - inversion e; subst. destruct X; cbn in l; try discriminate l.
      injection l as l. simpl in l. subst. destruct Y; cbn in r; try discriminate r.
      injection r as r. subst.
      remember (decl :: base) as mid eqn:e2 in path.
      remember (tRel 1) as lhs eqn:l2 in path. remember (tSort s) as rhs eqn:r2 in path.
      destruct path as [G X Y|G binder u body A X Y Δ L R path]; subst.
      + cbn [KConv.guard_needs_last_definition]. intros [bad|bad]; exfalso; apply bad; reflexivity.
      + inversion e2; subst. destruct X; cbn in l2; try discriminate l2.
        injection l2 as ix. simpl in ix. subst. destruct Y; cbn in r2; try discriminate r2.
        injection r2 as sx. subst.
        remember base as last eqn:e3 in path. remember (tRel 0) as lhs eqn:l3 in path.
        remember (tSort s) as rhs eqn:r3 in path.
        destruct path as [G X Y|G binder u body A X Y Δ L R path]; subst.
        * intros _. repeat split.
        * destruct X; discriminate l3.
  Qed.
End GuardSuffixRegression.
End GuardDefinitionSuffix.

Module RejectedSingletonReceiver.
From Stdlib Require Import Lia PeanoNat.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICNormalCoreSize PCUICNormalComparisonInduction.
From MetaRocq.UntypedSafeChecker Require UntypedCompleteness.
From MetaRocq.Utils Require Import MRProd.
Import PCUICEnvironment TypingCertificates.
Local Open Scope pcuic.
Section Descent.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hNorm : DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

(** A stopped irrelevant case keeps both tested forms in its neutral form.
    Recover the bound for the certificates of the actual guard request; its
    case-data witness may differ from the one inside the neutral certificate. *)
Local Lemma stopped_case_guard_core_bound Γ ci p c brs n T s
    (neutral : TypingCertificates.deep_neutral Σ Γ (tCase ci p c brs) n T s)
    (d : TypingCertificates.irrelevant_case_data Σ Γ ci p c brs) nl nr
    (left : TypingCertificates.deep_type Σ (TypingCertificates.ic_context d)
      (TypingCertificates.ic_left d) nl d.(TypingCertificates.ic_sort))
    (right : TypingCertificates.deep_type Σ (TypingCertificates.ic_context d)
      (TypingCertificates.ic_right d) nr d.(TypingCertificates.ic_sort)) :
  Nat.max (nf_core_size nl) (nf_core_size nr) < nf_core_size n.
Proof.
  destruct (PCUICNormalComplete.normal_derivation_neutral_case_irrel wfΣ _ neutral d)
    as (pars & ctx & ret & bs & scr & l & h & ->).
  destruct (PCUICNormalSound.normal_derivation_neutral_case_irrel_inv neutral)
    as (ci' & p' & c' & brs' & recorded & ni & ps & same & _ & _ & _ & _ & _ &
      savedL & savedR & _).
  injection same as <- <- <- <-.
  rewrite (PCUICNormalComplete.ic_context_unique wfΣ recorded d),
    (PCUICNormalComplete.ic_left_unique wfΣ recorded d) in savedL.
  rewrite (PCUICNormalComplete.ic_context_unique wfΣ recorded d),
    (PCUICNormalComplete.ic_right_unique wfΣ recorded d) in savedR.
  assert (weight : forall Δ X a b u v, TypingCertificates.deep_type Σ Δ X a u ->
      TypingCertificates.deep_type Σ Δ X b v -> nf_core_size a = nf_core_size b).
  { intros Δ X a b u v first second.
    pose proof (typed := TypingCertificates.deep_type_has_type Σ _ _ _ _ first).
    destruct (PCUICNormalComparisonInduction.joint_comparison_induction wfΣ hNorm hInj hComparison
      (S (PCUICNormalRenaming.nf_size a))) as [types _].
    exact (UntypedCompleteness.normal_form_eqb_size _ _ _ (types _ (Nat.lt_succ_diag_r _)
      _ _ _ _ _ _ _ _ (normal_ctx_bridge_refl (typing_wf_local typed)) first second
      (conv_Refl _ _ _ _ _ typed))). }
  rewrite (weight _ _ _ _ _ _ left savedL), (weight _ _ _ _ _ _ right savedR).
  cbn [nf_core_size]. lia.
Qed.

(** A stopped application retains the function's neutral form. If the
    function is a rejected singleton, its actual guard operands are smaller
    than the application even when the singleton has a product carrier. *)
Example stopped_application_guard_core_bound Γ na sA sB A B ci p c brs a
    rel u v f dom cod arg T s
    (application : TypingCertificates.deep_neutral Σ Γ
      (tApp na sA sB A B (tCase ci p c brs) a)
      (nfApp rel u v f dom cod arg) T s)
    (d : TypingCertificates.irrelevant_case_data Σ Γ ci p c brs) nl nr
    (left : TypingCertificates.deep_type Σ (TypingCertificates.ic_context d)
      (TypingCertificates.ic_left d) nl d.(TypingCertificates.ic_sort))
    (right : TypingCertificates.deep_type Σ (TypingCertificates.ic_context d)
      (TypingCertificates.ic_right d) nr d.(TypingCertificates.ic_sort)) :
  Nat.max (nf_core_size nl) (nf_core_size nr) < nf_core_size (nfApp rel u v f dom cod arg).
Proof.
  destruct (PCUICNormalSound.normal_derivation_neutral_app_inv application)
    as (binder & domain & range & receiver & argument & sort & carrier &
      same & _ & _ & _ & neutral & _).
  injection same as <- <- <- <- <- <- <-.
  pose proof (smaller := stopped_case_guard_core_bound Γ ci p c brs f carrier sort
    neutral d nl nr left right).
  cbn [nf_core_size]. lia.
Qed.
(** If beta erases the frame and leaves a sort, its one-node form
    cannot pay for the product carrier of the reached singleton. *)
Example application_guard_exceeds_a_sort Γ na sa sb A B ci p c brs a
    U
    (d : TypingCertificates.irrelevant_case_data Σ Γ ci p c brs) l
    (left : TypingCertificates.deep_type Σ (TypingCertificates.ic_context d)
      (TypingCertificates.ic_left d) l d.(TypingCertificates.ic_sort)) :
  typing Σ Γ (tApp na sa sb A B (tCase ci p c brs) a) U ->
  3 <= nf_core_size l.
Proof.
  intro typed. destruct (PCUICNormalSound.inversion_App_parts typed) as [valid [sorted [typedF _]]].
  destruct (PCUICNormalComparisonInduction.comparison_type_normalization wfΣ hNorm
    (PCUICProductChains.vass_s_sorted valid)) as [dom dA].
  destruct (PCUICNormalComparisonInduction.comparison_type_normalization wfΣ hNorm sorted) as [cod dB].
  pose proof (prod_typed := type_Prod Σ Γ na A B sa sb valid
    (TypingCertificates.deep_type_has_type Σ _ _ _ _ dB)).
  pose (code := TypingCertificates.dn_type_prod Σ _ _ _ _ _ _ _ _ _ prod_typed
    (PCUICNormalForms.normal_sort_eqb_refl Σ _) dA dB).
  pose (stationary := TypingCertificates.dn_red_type Σ _ _ _ _ prod_typed
    (TypingCertificates.dn_red_refl Σ _ _)
    (TypingCertificates.dn_whnf_prod Σ _ _ _ _ _ _) (PCUICChainCollapse.conv_refl_sort prod_typed)).
  pose proof (weight := KConv.singleton_guard_carrier_core_size wfΣ hInj hNorm hComparison Γ ci p c brs _ _ _ d l
    (TypingCertificates.dn_type_red Σ _ _ _ _ _ stationary code) left typedF).
  cbn [nf_core_size] in weight |- *.
  pose proof (UntypedCompleteness.nf_core_size_pos dom).
  pose proof (UntypedCompleteness.nf_core_size_pos cod). lia.
Qed.

(** The resulting sort and its carrier both have core size one. The
    singleton in function position still compares a product carrier. *)
Lemma framed_guard_exceeds_value_and_carrier_core_size Γ na sa sb A B ci p c brs a
    n T nT r u v
    (d : irrelevant_case_data Σ Γ ci p c brs) l
    (left : deep_type Σ (ic_context d) (ic_left d) l d.(ic_sort))
    (value : deep_normal Σ Γ (tApp na sa sb A B (tCase ci p c brs) a) n T nT r) :
  typing Σ Γ (tApp na sa sb A B (tCase ci p c brs) a) (tSort u) ->
  whred Σ Γ (tApp na sa sb A B (tCase ci p c brs) a) (tSort v) ->
  nf_core_size n + nf_core_size nT < nf_core_size l.
Proof.
  intros typed red.
  pose proof (small_value := RepeatedMotiveSelection.sorted_value_core_size_at_atom
    wfΣ hNorm hInj _ _ _ _ _ _ _ _ value typed red (dn_whnf_sort Σ Γ v) I).
  destruct (KConv.sorted_value_carrier_form wfΣ hInj hNorm hComparison
    _ _ _ _ _ _ _ value typed) as [s shape].
  assert (strip_size : forall form, nf_core_size (nf_strip_up form) = nf_core_size form).
  { fix IH 1. intros []; try reflexivity.
    match goal with
    | |- nf_core_size (nf_strip_up (nfUp _ _ ?body)) = _ => exact (IH body)
    end. }
  assert (small_carrier : nf_core_size nT = 1).
  { rewrite <- (strip_size nT), shape. reflexivity. }
  pose proof (large_guard := application_guard_exceeds_a_sort Γ na sa sb A B ci p c brs a
    (tSort u) d l left typed).
  lia.
Qed.

End Descent.
End RejectedSingletonReceiver.

Module SortedNeutralRebuild.
From Stdlib Require Import Lia.
From Equations.Prop Require Import DepElim.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.
Import PCUICEnvironment TypingCertificates TemplateConversionHeadRanks.TemplateConversionRank.
Local Open Scope pcuic.
Section Cost.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {Σ : global_env_ext}.
Lemma type_certificate_room Γ t n r
    (right : deep_type Σ Γ t n r) :
  5 <= certified_derivation_size _ right.
Proof.
  depelim right. depelim right1.
  change (5 <= S (S (certified_derivation_size _ right1_1 + certified_derivation_size _ right1_2) +
    certified_derivation_size _ right2)).
  pose proof (certified_derivation_size_positive _ right1_1).
  pose proof (certified_derivation_size_positive _ right1_2).
  pose proof (certified_derivation_size_positive _ right2). lia.
Qed.

(* Reusing the same neutral and carrier certificates in both requests
   isolates the cost of the second copy of the stopping witness. *)
Example neutral_sort_rebuild_cost Γ x h u v inferred n m w
    (sort_typed : typing Σ Γ (tSort u) (tSort v))
    (typed : typing Σ Γ x (tSort u)) (head_typed : typing Σ Γ h (tSort u))
    (rv : whred Σ Γ x h) (stopped : whnf Σ Γ h)
    (conversion : convSpec0 typing Σ Γ x h (tSort u))
    (neutral_stop : whne Σ Γ h)
    (neutral : deep_neutral Σ Γ h n inferred w)
    (carrier : deep_type Σ Γ inferred m w)
    sort_eq sort_conv other records same_value same_type rel nonproof rank left :
  let sort_red := dn_red_type Σ Γ (tSort u) (tSort u) v sort_typed
    (dn_red_refl Σ Γ _) (dn_whnf_sort Σ Γ _) sort_conv in
  let value := dn_normal_red Σ Γ x h (tSort u) (tSort u) n (nfSort u) v sort_red
    (dn_red_term Σ Γ x h (tSort u) v sort_typed typed rv stopped conversion)
    (dn_normal_neutral Σ Γ h (tSort u) n (nfSort u) v inferred m w
      head_typed (dn_type_sort Σ Γ u v sort_typed sort_eq) other records neutral carrier same_value rel) nonproof in
  let rebuilt := dn_type_red Σ Γ x h n u
    (dn_red_type Σ Γ x h u typed rv stopped conversion)
    (dn_type_neutral Σ Γ h n u inferred m w head_typed neutral_stop neutral carrier same_type) in
  rank + left + certified_derivation_size _ rebuilt < rank + left + certified_derivation_size _ value <->
    certified_derivation_size _ neutral_stop < 4.
Proof.
  change (rank + left + S (S (certified_derivation_size _ rv + certified_derivation_size _ stopped) +
    S (certified_derivation_size _ neutral_stop + certified_derivation_size _ neutral +
       certified_derivation_size _ carrier)) <
    rank + left + S (3 + S (certified_derivation_size _ rv + certified_derivation_size _ stopped) +
      S (1 + certified_derivation_size _ neutral + certified_derivation_size _ carrier))
    <-> certified_derivation_size _ neutral_stop < 4). lia.
Qed.
(* A rejected singleton guard carries three positive certificates in its stop. *)
Example rejected_singleton_stop_cost Γ ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) nl nr nparams
    (lhs : deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort))
    (rhs : deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort))
    rejected params :
  12 <= certified_derivation_size _
    (dn_whne_case_irrel Σ Γ ci p c brs d nl nr nparams lhs rhs rejected params).
Proof.
  change (12 <= S (certified_derivation_size _ lhs + certified_derivation_size _ rhs +
    certified_derivation_size _ params)).
  pose proof (type_certificate_room _ _ _ _ lhs).
  pose proof (type_certificate_room _ _ _ _ rhs).
  pose proof (certified_derivation_size_positive _ params). lia.
Qed.
End Cost.
End SortedNeutralRebuild.

Module StoredFunctionBranch.
From MetaRocq.UntypedSafeChecker Require UntypedNeutralCompleteness.
From Stdlib Require Import Lia PeanoNat.
From Equations.Prop Require Import DepElim.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder TemplateConversionHeadRanks TemplateConversionComparisonRanks.
Import PCUICEnvironment TypingCertificates TemplateConversionHeadRanks.TemplateConversionRank.
Local Open Scope pcuic.
Section Decrease.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ)
  (hNorm : DeepNormalizationIn Σ).

Local Lemma relevant_value_room Γ b n T nT r
    (right : deep_normal Σ Γ b n T nT r) (relevant : Sort.is_sprop r = false) :
  5 <= certified_derivation_size _ right.
Proof.
  depelim right; try discriminate relevant. depelim right2.
  change (5 <= S (certified_derivation_size _ right1 +
    S (certified_derivation_size _ right2_1 + certified_derivation_size _ right2_2) +
    certified_derivation_size _ right3)).
  pose proof (certified_derivation_size_positive _ right1).
  pose proof (certified_derivation_size_positive _ right2_1).
  pose proof (certified_derivation_size_positive _ right2_2).
  pose proof (certified_derivation_size_positive _ right3). lia.
Qed.

Local Lemma stored_function_first_step Γ na sa sb A B i arg u
    (step : whred1 Σ Γ (tApp na sa sb A B (tRel i) arg) u) :
  certified_derivation_size _ step = 2.
Proof.
  unfold whred1 in step. depelim step.
  all: try solve [match goal with
    | e : _ = mkApps _ _ |- _ =>
      pose proof (f_equal PCUICAstUtils.head e) as impossible;
      rewrite PCUICAstUtils.head_mkApps in impossible; discriminate impossible
    end].
  change (S (certified_derivation_size _ step) = 2).
  rewrite (TemplateConversionComparisonRanks.TemplateConversionCertificateRenameSize.any_rel_step_size i _ step).
  reflexivity.
Qed.

Local Lemma stored_function_beta_step Γ na sa sb A B nb sc sd C D rhs arg u
    (step : whred1 Σ Γ (tApp na sa sb A B (tLambda nb sc sd C D rhs) arg) u) :
  certified_derivation_size _ step = 1.
Proof.
  unfold whred1 in step. depelim step; try reflexivity.
  all: try solve [match goal with
    | e : _ = mkApps _ _ |- _ =>
      pose proof (f_equal PCUICAstUtils.head e) as impossible;
      rewrite PCUICAstUtils.head_mkApps in impossible; discriminate impossible
    end].
  exfalso. apply (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj (dn_whnf_lambda Σ Γ nb sc sd C D rhs) step).
Qed.

(* The function unfolding and beta step cost three and two nodes respectively.
   The trace identifies the same selected variable for either kind of case child. *)
Local Lemma stored_function_selected_index Λ fields j function i na sa sb A B arg nb sc sd C D rhs room
    (found : option_map decl_body (List.nth_error (Λ ,,, fields) j) = Some (Some function))
    (lambda : lift0 (S j) function = tLambda nb sc sd C D rhs)
    (result : subst10 arg rhs = tRel i)
    (selected : KConv.selected_case_definition fields (tRel i) = true) (enough_room : 5 <= room)
    (head : template_head_task (Σ := Σ) (Λ ,,, fields) (tApp na sa sb A B (tRel j) arg)) :
  KConv.retained_case_definition_index (head_task_red head) fields room = Some i.
Proof.
  destruct head as [u red stopped]. cbn [head_task_red].
  pose (first := dn_step_app Σ (Λ ,,, fields) na sa sb A B _ _ arg (dn_rel Σ _ j function found)).
  unfold whred in red. depelim red.
  - exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj stopped first).
  - pose proof (same := PCUICNormalComplete.weak_head_step_unique wfΣ hNorm hInj _ _ _ _ red1 first).
    pose proof (first_size := stored_function_first_step _ _ _ _ _ _ _ _ _ red1).
    cbn [KConv.retained_case_definition_index KConv.selected_case_definition]. rewrite first_size.
    assert (fits1 : (Nat.leb 3 room) = true) by (apply Nat.leb_le; lia).
    rewrite fits1.
    subst u0. clear first red1 first_size. revert red2. rewrite lambda. intros red2.
    pose (second := dn_beta Σ (Λ ,,, fields) na sa sb A B nb sc sd C D rhs arg).
    depelim red2.
    + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj stopped second).
    + pose proof (same := PCUICNormalComplete.weak_head_step_unique wfΣ hNorm hInj _ _ _ _ red2_1 second).
      pose proof (second_size := stored_function_beta_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ red2_1).
      cbn [KConv.retained_case_definition_index KConv.selected_case_definition]. rewrite second_size.
      assert (fits2 : (Nat.leb 2 (room - 3)) = true) by (apply Nat.leb_le; lia).
      rewrite fits2.
      rewrite result in same. subst u0. depelim red2_2; cbn [KConv.retained_case_definition_index]; rewrite selected; reflexivity.
Qed.

(* Any stopped target trace follows the stored function unfolding and beta
   reduction. The original branch certificate pays for both steps. *)
Example stored_function_branch_discharges_the_definition_residual Λ fields j function i na sa sb A B arg nb sc sd C D rhs
    sourceR n T nT r
    (right : deep_normal Σ sourceR (tApp na sa sb A B (tRel j) arg) n T nT r)
    (relevant : Sort.is_sprop r = false)
    (found : option_map decl_body (List.nth_error (Λ ,,, fields) j) = Some (Some function))
    (lambda : lift0 (S j) function = tLambda nb sc sd C D rhs)
    (result : subst10 arg rhs = tRel i)
    (selected : KConv.selected_case_definition fields (tRel i) = true) :
  ~ KConv.ranked_case_definition_value_pending (Σ := Σ) Λ fields
      (tApp na sa sb A B (tRel j) arg) r (certified_derivation_size _ right).
Proof.
  intros [[head failed] _].
  pose proof (hit := stored_function_selected_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    found lambda result selected (relevant_value_room _ _ _ _ _ _ right relevant) head).
  congruence.
Qed.

Example stored_function_motive_discharges_the_definition_residual Λ fields j function i na sa sb A B arg nb sc sd C D rhs
    sourceR n r (right : deep_type Σ sourceR (tApp na sa sb A B (tRel j) arg) n r)
    (found : option_map decl_body (List.nth_error (Λ ,,, fields) j) = Some (Some function))
    (lambda : lift0 (S j) function = tLambda nb sc sd C D rhs)
    (result : subst10 arg rhs = tRel i)
    name level u carrier_type body end_term
    (lookup : List.nth_error fields i = Some (vdef name level body carrier_type))
    (sorts : whred Σ (skipn (S i) (Λ ,,, fields)) carrier_type (tSort u))
    (reduces : whred Σ (skipn (S i) (Λ ,,, fields)) body end_term)
    (stops : whnf Σ (skipn (S i) (Λ ,,, fields)) end_term)
    (canonical : UntypedNeutralCompleteness.neutral_shape end_term = false)
    (relevant : Sort.is_sprop level = false) :
  ~ KConv.ranked_case_definition_motive_pending (Σ := Σ) Λ fields
      (tApp na sa sb A B (tRel j) arg) (certified_derivation_size _ right).
Proof.
  intros [_ [head pending]].
  assert (selected : KConv.selected_case_definition fields (tRel i) = true).
  { cbn [KConv.selected_case_definition]. rewrite lookup. cbn. now rewrite relevant. }
  pose proof (hit := stored_function_selected_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    found lambda result selected (SortedNeutralRebuild.type_certificate_room _ _ _ _ right) head).
  destruct (pending i _ _ hit lookup eq_refl ltac:(cbn; intro same; rewrite same in relevant; discriminate))
    as [(nf & carrier & stored & unrankable)].
  cbn in stored. depelim stored; try discriminate relevant.
  depelim stored1.
  pose proof (same := PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
    stored1_1 stored1_2 sorts (dn_whnf_sort Σ _ u)). subst A'.
  depelim stored2.
  pose proof (same := PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
    stored2_1 stored2_2 reduces stops). subst end_term.
  depelim stored3; try discriminate unrankable; try (destruct nA; discriminate unrankable).
  pose proof (shape := UntypedNeutralCompleteness.whne_shape _ _
    (PCUICNormalComplete.normal_derivation_neutral_whne _ stored3_2)). congruence.
Qed.

Local Lemma same_domain_has_no_motive_residual Λ fields X Y room :
  KConv.case_motive_path_pending (Σ := Σ) Λ fields X Y room -> X <> Y.
Proof.
  intro path. induction path; intro same.
  - subst. contradiction.
  - injection same. congruence.
  - injection same. congruence.
Qed.

Example stored_function_product_motive_discharges_the_codomain_residual Λ fields binder domain_sort domain
    sB sD X room j function i na sa sb A B arg nb sc sd C D rhs name level u carrier_type body end_term
    (extended := vass binder domain_sort domain :: fields)
    (tail := skipn (S i) (Λ ,,, extended))
    (found : option_map decl_body (List.nth_error (Λ ,,, extended) j) = Some (Some function))
    (lambda : lift0 (S j) function = tLambda nb sc sd C D rhs)
    (result : subst10 arg rhs = tRel i)
    (lookup : List.nth_error extended i =
      Some (vdef name level body carrier_type))
    (sorts : whred Σ tail carrier_type (tSort u))
    (reduces : whred Σ tail body end_term)
    (stops : whnf Σ tail end_term)
    (canonical : UntypedNeutralCompleteness.neutral_shape end_term = false)
    (relevant : Sort.is_sprop level = false) :
  ~ KConv.case_motive_path_pending (Σ := Σ) Λ fields
    (tProd binder domain_sort sB domain X)
    (tProd binder domain_sort sD domain (tApp na sa sb A B (tRel j) arg)) room.
Proof.
  intro path. depelim path.
  - discriminate.
  - exact (same_domain_has_no_motive_residual _ _ _ _ _ path eq_refl).
  - depelim path.
    eapply (stored_function_motive_discharges_the_definition_residual Λ
      extended j function i na sa sb A B arg
      nb sc sd C D rhs _ _ _ right found lambda result name level u carrier_type body end_term
      lookup sorts reduces stops canonical relevant).
    assumption.
Qed.
End Decrease.
End StoredFunctionBranch.

Module UnusedDefinitionReplay.
Import TemplateDeltaFreeTotality.
Module Ranked := TemplateLNKernelConversion.TemplateLNKernelConversion.RankedExposure.
Module Ref := Ranked.ReferenceHeadContexts.

Section ReachedRequests.
Context {Q : Type} {B : Q -> Type}
  (step : forall q, orec Q B (B q)).

Local Lemma reached_request_last child root :
  clos_refl_trans Q (partial_lt step) child root <->
  child = root \/ exists called,
    partial_lt step called root /\ clos_refl_trans Q (partial_lt step) child called.
Proof.
  split.
  - intro path. apply Operators_Properties.clos_rt_rtn1 in path.
    destruct path as [|called root edge earlier].
    + now left.
    + right. exists called. split; [exact edge|].
      now apply Operators_Properties.clos_rtn1_rt.
  - intros [->|(called & edge & earlier)].
    + apply rt_refl.
    + eapply rt_trans; [exact earlier|now apply rt_step].
Qed.

End ReachedRequests.

Definition level := Ast.tSort Sort.type0.
Definition other_level := Ast.tSort (Sort.super Sort.type0).
Definition local body := TemplateBasicAst.mkdecl
  {| binder_name := nAnon; binder_relevance := Relevant |} (Some body) other_level.
Definition source := [local level; local level].
Definition delayed_level := Ast.tLetIn
  {| binder_name := nAnon; binder_relevance := Relevant |} level other_level (Ast.tRel 0).
Definition target := [local delayed_level; local level].
Local Abbreviation universes := template_exact_universes.
Definition foreign (q : template_request) : partial (template_response q) :=
  match q as r return partial (template_response r) with
  | request_compare _ _ _ _ _ => p_ret None
  | _ => Partial.undefined
  end.
Local Abbreviation step := (Ranked.oracle_body [] universes foreign).
Local Abbreviation at_root := (request_whnf source (Ast.tRel 1)).
Local Abbreviation at_sort := (request_whnf source level).

Lemma unreachable_unused_definition :
  Ref.raw_head_context source <> Ref.raw_head_context target /\
  Ref.reached_relative_reads_agree [] universes foreign source target (Ast.tRel 1).
Proof.
  split; [discriminate|].
  intros i path.
  apply (reached_request_last step) in path as [equal|(called & edge & earlier)].
  - inversion equal. reflexivity.
  - change (@orec_lt _ _ step at_root called (o_rec at_sort o_ret)) in edge.
    destruct (@orec_lt_rec_inv _ _ step at_root at_sort called o_ret edge) as [<-|(? & _ & impossible)].
    + apply (reached_request_last step) in earlier as [impossible|(? & impossible & _)].
      * discriminate.
      * change (@orec_lt _ _ step at_sort x (o_ret (Some level))) in impossible.
        exfalso. exact (orec_lt_ret_inv step impossible).
    + exfalso. exact (orec_lt_ret_inv step impossible).
Qed.

Lemma replay_reads_past_an_unused_definition :
  graph step (request_whnf target (Ast.tRel 1)) (Some level).
Proof.
  refine (Ref.oracle_head_context_on_reached_reads [] universes foreign foreign
    source target (Ast.tRel 1) (Some level) (proj2 unreachable_unused_definition) _ _).
  - intros fields A s lhs rhs verdict returned.
    change (orec_graph step (o_lift (foreign
      (request_compare (fields ++ target)%list A s lhs rhs))) verdict).
    change (orec_graph step (o_lift (foreign
      (request_compare (fields ++ source)%list A s lhs rhs))) verdict) in returned.
    unfold foreign, o_lift in returned |- *.
    destruct (orec_graph_guard_inv step returned) as [ready observed].
    apply orec_graph_ret_inv in observed as <-.
    apply grd_graph with (h := ready).
    apply ret_graph.
  - change (@orec_graph _ _ step at_root (o_rec at_sort o_ret) (Some level)).
    apply (@rec_graph _ _ step at_root at_sort o_ret (Some level) (Some level)).
    + change (@orec_graph _ _ step at_sort (o_ret (Some level)) (Some level)).
      exact (@ret_graph _ _ step at_sort (Some level)).
    + exact (@ret_graph _ _ step at_root (Some level)).
Qed.
End UnusedDefinitionReplay.

Module BatchedBetaReplay.
From MetaRocq.PCUIC Require PCUICAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
Module P := PCUICAst.
Module Readback := TemplateLNKernelReadback.

Local Definition sort := P.tSort Sort.type0.
Local Definition binder := mkBindAnn nAnon Relevant.
Local Definition identity := P.tLambda binder Sort.type0 Sort.type0 sort sort (P.tRel 0).
Local Definition apply_term f a := P.tApp binder Sort.type0 Sort.type0 sort sort f a.
Local Definition nested :=
  apply_term
    (apply_term (P.tLambda binder Sort.type0 Sort.type0 sort sort identity) sort)
    sort.
Local Definition intermediate := apply_term identity sort.
Local Definition quote t := Readback.read 0 (PCUICToTemplate.trans t).

Example replay_across_a_batched_beta_step :
  KSubst.head_step [] template_exact_universes allow [] Relevant (quote nested) =
    Some (quote sort) /\
  KConv.ordinary_heads_agree [] template_exact_universes allow []
    (quote nested) (quote intermediate).
Proof.
  split.
  - reflexivity.
  - apply (KConv.ordinary_after_syntactic_prefix [] template_exact_universes allow []
      0 nested intermediate 3).
    refine (KConv.syntactic_head_step nested intermediate intermediate 2 0 eq_refl _).
    apply KConv.syntactic_head_refl.
Qed.
End BatchedBetaReplay.

Module ChangedCarrierContinuation.
Module K := TemplateLNKernelReadback.
Local Definition binder := mkBindAnn nAnon Relevant.
Local Definition level := Ast.tSort Sort.type0.
Local Definition delayed := Ast.tLetIn binder level level level.
Local Definition carrier codomain := Ast.tProd binder level codomain.
Local Definition context codomain :=
  K.read_context [Ast.Env.vdef binder (carrier codomain) level].
Local Definition unfold_all (_ : kername) := true.
Local Definition step := KConv.kernel_step [] template_exact_universes unfold_all.
Local Definition read := K.read 1.
Local Definition input := read (Ast.tRel 0).
Local Definition infer_application codomain :=
  KConv.apply_carrier_argument (context codomain) (o_ret (Some input)) (K.syntax (read level)).

Local Lemma inferred_application_carrier codomain :
  let expected := KConv.carrier_codomain (read level) (read (carrier codomain)) in
  KSubst.head_step [] template_exact_universes unfold_all (context codomain)
    Relevant input = Some (read (carrier codomain)) ->
  KSubst.prepare_singleton_request [] template_exact_universes (context codomain)
    Relevant (read (carrier codomain)) = None ->
  orec_returns step (infer_application codomain) expected.
Proof.
  cbn zeta. intros reduced no_guard.
  assert (exposed : KConv.expose_coupled [] template_exact_universes unfold_all (context codomain)
    Relevant input ↦ read (carrier codomain)).
  { apply KConv.expose_coupled_stop.
    - apply KSubst.reduce_head_execution. eapply KSubst.head_advance.
      + exact reduced.
      + apply KSubst.head_stable. destruct codomain; reflexivity.
    - apply KSubst.prepare_singleton_request_observes. rewrite no_guard. apply hasdef_ret. }
  cbn [infer_application KConv.apply_carrier_argument orec_bind].
  eapply returns_call with (value := read (carrier codomain)).
  - apply computational_pfix_graph_iff. exact exposed.
  - apply returns_ret.
Qed.

Example inference_uses_the_selected_product_codomain :
  orec_returns step (infer_application level) (Some (read level)) /\
  orec_returns step (infer_application delayed) (Some (read delayed)).
Proof.
  split;
    eapply inferred_application_carrier; reflexivity.
Qed.
End ChangedCarrierContinuation.

Module SubstitutionCertificateGrowth.
From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICCumulativitySpec PCUICWfUniverses PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalCertificate
  PCUICNormalCoreSize PCUICChainCollapse PCUICNormalInjectivity.
From MetaRocq.Utils Require Import MRProd.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder.
From MetaRocq.SafeChecker Require TemplateConversionHeadRanks.
Module Rank := TemplateConversionHeadRanks.TemplateConversionRank.
Import ListNotations TypingCertificates.

Section TypedProducts.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {Σ : global_env_ext}.
Context (valid : wf_sort Σ Sort.sProp).

Definition prop_name := mkBindAnn nAnon Relevant.
Definition prop_decl := vass prop_name (Sort.super Sort.sProp) (tSort Sort.sProp).

Inductive product_tree :=
| leaf
| fork (domain codomain : product_tree).

Fixpoint product_term (tree : product_tree) (index : nat) : term :=
  match tree with
  | leaf => tRel index
  | fork domain codomain =>
      tProd (mkBindAnn nAnon Relevant) Sort.sProp Sort.sProp
        (product_term domain index) (product_term codomain (S index))
  end.

Fixpoint product_normal (tree : product_tree) (index : nat) : normal_form :=
  match tree with
  | leaf => nfRel index
  | fork domain codomain =>
      nfProd Relevant Sort.sProp Sort.sProp
        (product_normal domain index) (product_normal codomain (S index))
  end.

Local Lemma sorted_binder Γ T
  (typed : typing Σ Γ T (tSort Sort.sProp)) :
  lift_typing typing Σ Γ (j_vass_s prop_name T Sort.sProp).
Proof.
  split; [exact tt|]. exists Sort.sProp. split; [exact typed|].
  constructor. split; reflexivity.
Qed.

Local Lemma stationary_type Γ T n s (typed : typing Σ Γ T (tSort s))
  (stopped : whnf Σ Γ T)
  (endpoint : certified_derivation Σ (nj_type_whnf Γ T n s)) :
  deep_type Σ Γ T n s.
Proof.
  eapply dn_type_red; [|exact endpoint].
  eapply dn_red_type; [exact typed|apply dn_red_refl|exact stopped|].
  apply conv_refl_sort. exact typed.
Defined.

Local Lemma certified_product_tree Γ tree index
  (formed : wf_local Σ Γ) (lookup : nth_error Γ index = Some prop_decl) :
  typing Σ Γ (product_term tree index) (tSort Sort.sProp) *
  { cert : deep_type Σ Γ (product_term tree index) (product_normal tree index) Sort.sProp &
    certified_derivation_size _ cert <= 16 * nf_core_size (product_normal tree index) }.

Proof.
  induction tree as [|domain ihD codomain ihC] in Γ, index, formed, lookup |- *.
  - cbn [product_term product_normal].
    pose proof (typed := type_Rel Σ Γ index prop_decl formed lookup).
    change (typing Σ Γ (tRel index) (tSort Sort.sProp)) in typed.
    assert (no_body : option_map decl_body (nth_error Γ index) = Some None).
    { rewrite lookup. reflexivity. }
    pose (stopped := dn_whne_rel Σ Γ index no_body).
    pose proof (sort_typed := type_Sort Σ Γ Sort.sProp formed valid).
    split; [exact typed|].
    unshelve eexists.
    { apply (stationary_type _ _ _ _ typed).
    + apply dn_whnf_ne. exact stopped.
    + eapply dn_type_neutral with
        (A' := tSort Sort.sProp) (nA' := nfSort Sort.sProp) (S := Sort.super Sort.sProp).
      * exact typed.
      * exact stopped.
      * change (certified_derivation Σ
          (nj_neutral Γ (tRel index) (nfRel index) (lift0 (S index) prop_decl.(decl_type))
            (Sort.super Sort.sProp))).
        apply dn_neutral_rel; [exact lookup|exact stopped|exact sort_typed|].
        apply normal_sort_eqb_refl.
      * apply (stationary_type _ _ _ _ sort_typed).
        -- apply dn_whnf_sort.
        -- apply dn_type_sort; [exact sort_typed|apply normal_sort_eqb_refl].
      * apply normal_type_el_eqb_refl. }
    change (14 <= 16). lia.
  - cbn [product_term product_normal].
    destruct (ihD Γ index formed lookup) as [typedD [certD sizeD]].
    pose proof (binder := sorted_binder Γ _ typedD).
    assert (under : wf_local Σ (Γ ,, vass prop_name Sort.sProp (product_term domain index))).
    { apply (All_local_env_snoc formed). exact binder. }
    destruct (ihC _ (S index) under lookup) as [typedC [certC sizeC]].
    pose proof (typed := type_Prod Σ Γ _ _ _ _ _ binder typedC).
    split; [exact typed|].
    unshelve eexists.
    { apply (stationary_type _ _ _ _ typed).
      - apply dn_whnf_prod.
      - apply dn_type_prod; [exact typed|apply normal_sort_eqb_refl|exact certD|exact certC]. }
    change (5 + certified_derivation_size _ certD + certified_derivation_size _ certC <=
      16 * S (nf_core_size (product_normal domain index) + nf_core_size (product_normal codomain (S index)))).
    lia.
Qed.

Fixpoint graft (tree argument : product_tree) : product_tree :=
  match tree with
  | leaf => argument
  | fork domain codomain => fork (graft domain argument) (graft codomain argument)
  end.

Fixpoint repeated_product (n : nat) : product_tree :=
  match n with
  | 0 => leaf
  | S k => fork leaf (repeated_product k)
  end.

Local Lemma lift_product_term tree n cutoff index :
  cutoff <= index ->
  lift n cutoff (product_term tree index) = product_term tree (n + index).
Proof.
  induction tree as [|domain ihD codomain ihC] in cutoff, index |- *; intros within.
  - cbn [product_term lift].
    rewrite (proj2 (Nat.leb_le _ _) within). reflexivity.
  - cbn [product_term lift]. rewrite ihD by exact within.
    rewrite ihC by lia. now rewrite Nat.add_succ_r.
Qed.

Local Lemma subst_product_term tree argument depth index :
  subst [product_term argument index] depth (product_term tree depth) =
  product_term (graft tree argument) (depth + index).
Proof.
  induction tree as [|domain ihD codomain ihC] in depth |- *.
  - cbn [product_term graft subst]. rewrite Nat.leb_refl, Nat.sub_diag.
    cbn [nth_error]. apply lift_product_term. apply Nat.le_0_l.
  - cbn [product_term graft subst]. now rewrite ihD, ihC.
Qed.

Local Lemma repeated_product_core n index :
  nf_core_size (product_normal (repeated_product n) index) = 1 + 2 * n.
Proof.
  induction n in index |- *; cbn [repeated_product product_normal nf_core_size].
  - reflexivity.
  - rewrite IHn. lia.
Qed.

Local Lemma substituted_product_core m n index :
  nf_core_size (product_normal (graft (repeated_product m) (repeated_product n)) index)
    = 1 + 2 * (m + n + m * n).
Proof.
  induction m in index |- *; cbn [repeated_product graft product_normal nf_core_size].
  - rewrite repeated_product_core. lia.
  - rewrite IHm, repeated_product_core. nia.
Qed.

Local Lemma extend_prop Γ (formed : wf_local Σ Γ) :
  wf_local Σ (Γ ,, prop_decl).
Proof.
  apply (All_local_env_snoc formed).
  split; [exact tt|]. exists (Sort.super Sort.sProp).
  split; [exact (type_Sort Σ Γ Sort.sProp formed valid)|].
  constructor. split; reflexivity.
Qed.

Context {gcc : GuardCheckerCorrect} (wfΣ : wf Σ)
  (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

Local Lemma product_tree_certificate_lower Γ tree index n s
  (cert : deep_type Σ Γ (product_term tree index) n s) :
  nf_core_size (product_normal tree index) <= certified_derivation_size _ cert.
Proof.
  induction tree as [|domain ihD codomain ihC] in Γ, index, n, s, cert |- *.
  - change (0 < certified_derivation_size _ cert).
    exact (Rank.certified_derivation_size_positive _ cert).
  - change (deep_type Σ Γ (tProd prop_name Sort.sProp Sort.sProp
      (product_term domain index) (product_term codomain (S index))) n s) in cert.
    destruct (KConv.ranked_case_product_components wfΣ hInj hNorm Γ _ _ _ _ _ n s cert)
      as (nD & nC & certD & certC & room).
    pose proof (ihD _ _ _ _ certD) as sizeD.
    pose proof (ihC _ _ _ _ certC) as sizeC.
    change (S (nf_core_size (product_normal domain index) + nf_core_size (product_normal codomain (S index)))
      <= certified_derivation_size _ cert).
    lia.
Qed.

(* Substitution duplicates the argument under each product occurrence even
   when both operands are already normal. *)
Lemma instantiated_product_exceeds_affine_certificate_bound Γ
  (formed : wf_local Σ Γ) fixed codomain_weight argument_weight :
  let base := Γ ,, prop_decl in
  let extended := base ,, prop_decl in
  { B : term & { a : term & { nB : normal_form & { na : normal_form &
  { codomain : deep_type Σ extended B nB Sort.sProp &
  { argument : deep_type Σ base a na Sort.sProp &
    ({ n : normal_form & deep_type Σ base (subst10 a B) n Sort.sProp }) *
    (forall n s (target : deep_type Σ base (subst10 a B) n s),
      fixed + codomain_weight * certified_derivation_size _ codomain +
        argument_weight * certified_derivation_size _ argument <
      certified_derivation_size _ target) } } } } } }.
Proof.
  cbn zeta.
  pose (size := S (fixed + 16 * (codomain_weight + argument_weight))).
  pose (tree := repeated_product size).
  destruct (certified_product_tree _ tree 0 (extend_prop _ formed) eq_refl)
    as [_ [argument argument_size]].
  destruct (certified_product_tree _ tree 0 (extend_prop _ (extend_prop _ formed)) eq_refl)
    as [_ [codomain codomain_size]].
  exists (product_term tree 0), (product_term tree 0), (product_normal tree 0), (product_normal tree 0).
  exists codomain, argument.
  assert (substituted : subst10 (product_term tree 0) (product_term tree 0) =
    product_term (graft tree tree) 0).
  { exact (subst_product_term tree tree 0 0). }
  rewrite substituted. split.
  - destruct (certified_product_tree _ (graft tree tree) 0 (extend_prop _ formed) eq_refl)
      as [_ [instantiated _]].
    eexists. exact instantiated.
  - intros n s target.
    pose proof (product_tree_certificate_lower _ (graft tree tree) _ _ _ target) as lower.
    pose proof (Nat.mul_le_mono_l _ _ codomain_weight codomain_size) as upperB.
    pose proof (Nat.mul_le_mono_l _ _ argument_weight argument_size) as upperArg.
    eapply Nat.lt_le_trans; [|exact lower].
    unfold tree in upperB, upperArg |- *.
    rewrite repeated_product_core in upperB, upperArg.
    rewrite substituted_product_core.
    unfold size in *. nia.
Qed.

End TypedProducts.
End SubstitutionCertificateGrowth.

Module SubstitutedGuardOrigin.

Local Definition proof_at index :=
  Ast.Env.vass irrelevant_label (Ast.mkApps (Ast.tInd direct_proof []) [index]).

Local Definition source_context :=
  KFull.read_context [proof_at (Ast.tRel 0); Ast.Env.vass label direct_B].

Local Definition target_context := KFull.read_context [proof_at direct_true].

Local Definition guard_product := Ast.tProd label direct_B (Ast.tSort (Sort.super Sort.type0)).

Local Definition source_term :=
  let motive := nested_singleton_type_case (Ast.tRel 1)
    (Ast.tSort (Sort.super (Sort.super Sort.type0))) (Ast.tRel 0) guard_product in
  let receiver := nested_singleton_type_case (Ast.tRel 1) motive (Ast.tRel 0)
    (Ast.tLambda label direct_B ty) in
  Ast.mkApps receiver [direct_true].

Local Definition target_term := Ast.subst [direct_true] 1 source_term.

Local Definition prepare locals term :=
  KSubst.prepare_singleton_request direct_env template_exact_universes locals Relevant term.

Local Definition step := KConv.kernel_step direct_env template_exact_universes (fun _ => true).

Local Definition sorted_guard (request : KSubst.singleton_request) :=
  KConv.sorted_comparison_request request.(KSubst.singleton_locals)
    request.(KSubst.singleton_left) request.(KSubst.singleton_right).

Local Definition closed_operand (request : KSubst.singleton_request) operand :=
  KFull.close (length request.(KSubst.singleton_locals)) (operand request).

Example substituting_an_index_changes_the_prepared_guard :
  match prepare source_context (KFull.read 2 source_term),
    prepare target_context (KFull.read 1 target_term) with
  | Some original, Some instantiated =>
    closed_operand original KSubst.singleton_left <>
      closed_operand instantiated KSubst.singleton_left /\
    KConv.instantiate_guard_origin (Some ([direct_true], 1))
      (closed_operand original KSubst.singleton_left) =
      closed_operand instantiated KSubst.singleton_left /\
    KConv.instantiate_guard_origin (Some ([direct_true], 1))
      (closed_operand original KSubst.singleton_right) =
      closed_operand instantiated KSubst.singleton_right /\
    prepare target_context (KFull.read 1 direct_true) = None /\
    partial_lt step (sorted_guard instantiated)
      (KConv.exposure_request target_context Relevant (KFull.read 1 target_term)) /\
    ~ KConv.guard_has_ordinary_verdict direct_env template_exact_universes (fun _ => true) instantiated
  | _, _ => False
  end.
Proof.
  let original := eval vm_compute in (prepare source_context (KFull.read 2 source_term)) in
  change (prepare source_context (KFull.read 2 source_term)) with original.
  let instantiated := eval vm_compute in (prepare target_context (KFull.read 1 target_term)) in
  change (prepare target_context (KFull.read 1 target_term)) with instantiated.
  cbv iota.
  split; [vm_compute; discriminate|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split.
  { unfold partial_lt, step, sorted_guard.
    lazymatch goal with
    | |- @orec_lt ?Q ?B ?body ?parent ?child _ =>
      apply (proj2 (KConv.lift_bind_edges direct_env template_exact_universes
        (fun _ => true) parent child
        (KSubst.reduce_head direct_env template_exact_universes (fun _ => true)
          target_context Relevant (KFull.read 1 target_term))
        (KConv.after_ordinary direct_env template_exact_universes target_context)))
    end.
    exists (KFull.read 1 target_term).
    split; [apply KSubst.reduce_head_execution; coupled_plain_reduction|].
    constructor. }
  lazymatch goal with |- ~ KConv.guard_has_ordinary_verdict _ _ _ ?plan =>
    assert (left_reduces :
      KSubst.reduce_head direct_env template_exact_universes (fun _ => true)
        plan.(KSubst.singleton_locals) Relevant plan.(KSubst.singleton_left) ↦
      KFull.read 1 (nested_singleton_type_case direct_true
        (Ast.tSort (Sort.super (Sort.super Sort.type0))) (Ast.tRel 0) guard_product))
      by (apply KSubst.reduce_head_execution; coupled_plain_reduction)
  end.
  intros [equal | (l & h & [ready lhs] & rhs & finished & rest)]; [discriminate|].
  rewrite <- (eq_trans (eq_sym ((proj2 left_reduces) ready)) (lhs ready)) in finished.
  discriminate.
Qed.

End SubstitutedGuardOrigin.
