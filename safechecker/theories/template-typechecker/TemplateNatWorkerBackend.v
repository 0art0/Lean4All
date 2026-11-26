From MetaRocq.SafeChecker Require Import TemplateNatZeroHead.
From MetaRocq.SafeChecker Require Import TemplateNatCharacterBooleanHeadProposal TemplateNatCharacterArithmetic.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanHeadProposal TemplateNatBooleanEvaluator TemplateNatLocalBooleanHeadProposal TemplateNatClosedCertificate.
(* Distributed under the terms of the MIT license. *)
(** Arithmetic proposals are validated against the frozen reference backend.
    The executable driver carries no mathematical assumptions; its refinement
    is established separately from the completed environment's ordinary laws. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast TemplateBasicAst TemplateSyntaxSummary.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversionPartial.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateCertifiedStrategy TemplateDirectCheck TemplateDirectDeclarationCheck
 TemplateNatArithmeticEvaluator.
From Partial Require Import Partial Util.

From MetaRocq.SafeChecker Require Import TemplateNatArithmeticBackend TemplateNatBooleanBackend TemplateNatWorkerEvaluator TemplateNatBooleanHeadProposal.
Definition arithmetic_worker_is_call expression :=
 match expression with worker_successor _ _ => true | worker_numeric expression => arithmetic_character_term (arithmetic_expression_raw expression) | worker_open_projection _ _ _ _ _ => true | worker_projection_conversion _ _ | worker_small_projection _ _ _ | worker_addition _ _ _ => true | worker_quotient _ _ _ _ | worker_remainder _ _ _ | worker_bits _ _ _ _ | worker_gcd _ _ _ | worker_shift_right _ _ _ => true end.
Definition arithmetic_worker_compare_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_compare context A s context' B r lhs rhs =>
   if eqb_template_term lhs rhs then p_ret (Some (Some true)) else
   if arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
      eqb_template_term A B then
    match A with
    | Ast.tInd ind [] =>
      match arithmetic_worker_reify_with declarations lhs, arithmetic_worker_reify_with declarations rhs with
      | Some left_expression, Some right_expression =>
        if arithmetic_worker_is_call left_expression || arithmetic_worker_is_call right_expression then
         direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context)
          (fun _ =>
         direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance left_expression)
          (fun '(i,a) =>
         direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance right_expression)
          (fun '(j,b) =>
           if eqb i ind && eqb j ind then p_ret (Some (Some (NatLit.eqb a b))) else p_ret None)))
        else p_ret None
      | _, _ => p_ret None
      end
    | _ => p_ret None
    end
   else p_ret None
 | _ => p_ret None
 end.

(** Pure selection keeps non-arithmetic requests on the exact original body,
    without allocating or forcing a partial proposal. Selection is advisory;
    a selected proposal must still pass all semantic validation. *)
Definition arithmetic_worker_terms_selected declarations lhs rhs :=
   match arithmetic_worker_reify lhs, arithmetic_worker_reify rhs with
   | Some lhs, Some rhs => (arithmetic_worker_is_call lhs || arithmetic_worker_is_call rhs) && arithmetic_worker_scalar_candidates_ready declarations lhs && arithmetic_worker_scalar_candidates_ready declarations rhs
   | _, _ => false
   end.
Definition arithmetic_worker_request_selected declarations (q : template_split_request) :=
 match q with
 | split_compare _ _ _ _ _ _ lhs rhs => arithmetic_worker_terms_selected declarations lhs rhs
 | _ => false
 end.


Definition arithmetic_numeric_worker_proposal declarations universes valid_sort valid_instance q :=
 p_bind (arithmetic_combined_proposal declarations universes valid_sort valid_instance q)
  (fun result => match result with Some answer => p_ret (Some answer)
   | None => arithmetic_worker_compare_proposal declarations universes valid_sort valid_instance q end).
Definition arithmetic_remaining_proposal declarations universes valid_sort valid_instance q :=
 p_bind (arithmetic_boolean_head_proposal declarations universes valid_sort valid_instance q)
  (fun result => match result with Some answer => p_ret (Some answer)
   | None => arithmetic_numeric_worker_proposal declarations universes valid_sort valid_instance q end).
Definition arithmetic_global_proposal declarations universes valid_sort valid_instance q :=
 p_bind (arithmetic_character_boolean_head_proposal declarations universes valid_sort valid_instance q)
  (fun result => match result with Some answer => p_ret (Some answer)
   | None => arithmetic_remaining_proposal declarations universes valid_sort valid_instance q end).
(** No extra partial-computation wrapper for unrelated requests. *)
Definition arithmetic_local_boolean_request q :=
 match q with split_local (request_whnf _ raw) => arithmetic_local_boolean_surface raw
 | _ => false end.
(** Preserve existing proposals; a declined WHNF may try a checked local-data candidate. *)
Definition arithmetic_nonzero_proposal declarations universes valid_sort valid_instance q :=
 if arithmetic_local_boolean_request q then
 p_bind (arithmetic_global_proposal declarations universes valid_sort valid_instance q)
  (fun result => match result with Some answer => p_ret (Some answer)
   | None => arithmetic_local_boolean_head_proposal declarations universes valid_sort valid_instance q end)
 else arithmetic_global_proposal declarations universes valid_sort valid_instance q.

(** A zero head is an exact reference WHNF, not a replacement of lazy positive
    constructor fields. A declined validation resumes the unchanged proposals. *)
Definition arithmetic_all_proposal declarations universes valid_sort valid_instance q :=
 if arithmetic_zero_head_selected q then
 p_bind (arithmetic_zero_head_proposal declarations universes valid_sort valid_instance q)
  (fun result => match result with Some answer => p_ret (Some answer)
   | None => arithmetic_nonzero_proposal declarations universes valid_sort valid_instance q end)
 else arithmetic_nonzero_proposal declarations universes valid_sort valid_instance q.
(** Only schedules certified head execution; the proposal still has to prove
    its answer against the unchanged reference body. *)
Fixpoint arithmetic_string_head_term (raw : Ast.term) : bool :=
 match raw with
 | Ast.tConst (MPfile path,_) _ =>
    eqb path ["LeanDirectStringChars"] || eqb path ["LeanDirectStringLiterals"]
 | Ast.tApp f args => arithmetic_string_head_term f || existsb arithmetic_string_head_term args
 | Ast.tProj _ value => arithmetic_string_head_term value
 | Ast.tLetIn _ value ty body => arithmetic_string_head_term value ||
    arithmetic_string_head_term ty || arithmetic_string_head_term body
 | _ => false end.
Definition arithmetic_string_head_selected q :=
 match q with
 | split_local (request_whnf _ raw) => arithmetic_string_head_term raw
 | _ => false end.
Definition arithmetic_character_decision_hint (key : kername) :=
 arithmetic_character_hint key ||
 String.prefix "[""Char"",""toNat""]@" key.2 ||
 String.prefix "[""decide""]@" key.2 ||
 String.prefix "[""Decidable"",""decide""]@" key.2.
Fixpoint arithmetic_character_demand (raw : Ast.term) : bool :=
 match raw with
 | Ast.tConst key _ => arithmetic_character_decision_hint key
 | Ast.tApp function arguments => arithmetic_character_demand function || existsb arithmetic_character_demand arguments
 | Ast.tProj _ value => arithmetic_character_demand value
 | _ => false end.
Definition arithmetic_character_demand_selected q :=
 match q with split_local (request_whnf _ raw) => arithmetic_character_demand raw | _ => false end.
(** Keep the certified executor in charge when a demanded computation contains
    compact arithmetic data. Independent lazy-delta speculation can otherwise
    unfold recursive arithmetic before a nested head gets its native proposal.
    Selection supplies no answer: proposals still refine the reference graph,
    and declined proposals execute the unchanged reference body. *)
Definition arithmetic_compact_constant declarations (raw : Ast.term) : bool :=
 match raw with
 | Ast.tConst key _ => match template_lookup declarations key with
     | Some (Ast.Env.ConstantDecl cb) => match cb.(Ast.Env.cst_relevance) with
       | Relevant => match arithmetic_size_candidate declarations raw with
           Some _ => true | None => false end
       | _ => false end
     | _ => false end
 | _ => false end.
Definition arithmetic_compact_demand_reference declarations :=
 syntax_demand_reference (arithmetic_compact_constant declarations).
(** Literal presence is a positive syntax observation. Absence of both literals
    and constant candidates is a negative one; possible aliases still execute
    the original environment-dependent walk. Both shortcuts are exact. *)
Definition arithmetic_compact_demand declarations :=
 syntax_demand_fast (arithmetic_compact_constant declarations).
Lemma arithmetic_compact_demand_exact declarations raw :
 arithmetic_compact_demand declarations raw = arithmetic_compact_demand_reference declarations raw.
Proof. apply syntax_demand_fast_exact. Qed.
Definition arithmetic_compact_demand_selected declarations q :=
 match q with
 | split_local (request_whnf _ raw) => arithmetic_compact_demand declarations raw
 | _ => false end.
(** A bounded *scheduling estimate*, never a conversion result. The retained
    reducer is cheaper than revalidating a local context for a handful of tiny
    arithmetic operations. Unknown scalar computations and worker/byte recipes
    keep their existing certified path. Every operand, intermediate value and
    expression cost must fit the bound, so a small final result cannot hide an
    expensive power or shift. Hints only decline acceleration; all actual
    typing, carrier, context and operation checks are unchanged. *)
Definition arithmetic_small_estimate value cost :=
 if NatLit.leb value (NatLit.of_N 16%N) && Nat.leb cost 16
 then Some (value,cost) else None.
Fixpoint arithmetic_small_expression expression : option (NatLit.natlit * nat) :=
 match expression with
 | arithmetic_literal _ value | arithmetic_checked_literal _ value _ =>
   arithmetic_small_estimate value 1
 | arithmetic_size_literal _ => None
 | arithmetic_addition _ a b | arithmetic_multiplication _ a b |
   arithmetic_power _ a b | arithmetic_subtraction _ a b |
   arithmetic_shift_left _ a b =>
   match arithmetic_small_expression a, arithmetic_small_expression b with
   | Some (x,cx), Some (y,cy) =>
     let operation := match expression with
       | arithmetic_addition _ _ _ => NatLit.NatAdd
       | arithmetic_multiplication _ _ _ => NatLit.NatMul
       | arithmetic_power _ _ _ => NatLit.NatPow
       | arithmetic_subtraction _ _ _ => NatLit.NatSub
       | _ => NatLit.NatShiftLeft end in
     match NatLit.nat_op_checked operation x y with
     | Some (NatLit.RNat value) => arithmetic_small_estimate value (S (cx + cy))
     | _ => None end
   | _, _ => None end
 end.
Definition arithmetic_small_expression_hint expression :=
 match arithmetic_small_expression expression with Some _ => true | None => false end.
(** Inspect the head before scanning operands: unrelated records, proof
    terms and workers must not pay for this scheduling estimate. *)
Definition arithmetic_small_surface raw :=
 match raw with
 | Ast.tNat _ _ | Ast.tConstruct _ _ [] => true
 | Ast.tApp function _ =>
   arithmetic_addition_hint function || arithmetic_multiplication_hint function ||
   arithmetic_power_hint function || arithmetic_subtraction_hint function ||
   arithmetic_shift_left_hint function || arithmetic_numeral_hint function ||
   match arithmetic_boolean_hint function with Some _ => true | None => false end
 | _ => false end.
Definition arithmetic_small_term_hint raw :=
 if negb (arithmetic_small_surface raw) then false else
 if arithmetic_character_demand raw || arithmetic_string_head_term raw then false else
 match arithmetic_reify raw with
 | Some expression => arithmetic_small_expression_hint expression
 | None => match arithmetic_boolean_reify raw with
   | Some (arithmetic_boolean_comparison _ _ a b) =>
     arithmetic_small_expression_hint a && arithmetic_small_expression_hint b
   | _ => false end
 end.
Definition arithmetic_small_request_hint (q : template_split_request) :=
 match q with
 | split_local (request_whnf _ raw) => arithmetic_small_term_hint raw
 | split_compare _ _ _ _ _ _ lhs rhs =>
   arithmetic_small_term_hint lhs && arithmetic_small_term_hint rhs
 | _ => false end.
(** Expose a constructor projection before attempting a typed arithmetic
    probe. Re-inferring an already exposed dependent record can otherwise
    recompute large bounds in its proof fields. This only declines a
    proposal; the ordinary projection reduction remains authoritative. *)
Fixpoint arithmetic_projection_redex (raw : Ast.term) : bool :=
 match raw with
 | Ast.tProj projection value =>
   match AstUtils.decompose_app value with
   | (Ast.tConstruct _ _ _,args) =>
      match nth_error args (projection.(proj_npars) + projection.(proj_arg)) with
      | Some _ => true | None => false end
   | _ => arithmetic_projection_redex value end
 | _ => false end.
(** Byte-sized bounds are cheap to infer and have checked open modulo
    recipes. Keep those proposals before ordinary reduction; larger exposed
    records still reduce before inference of their dependent bounds. These
    bounds are scheduling hints, never arithmetic evidence. *)
Definition arithmetic_small_bound_hint raw :=
 match arithmetic_scalar_numeral raw with
 | Some (_,n) => NatLit.leb n (NatLit.of_N 256%N)
 | None =>
   let '(head,args) := AstUtils.decompose_app raw in
   if arithmetic_power_hint head then
     match List.rev args with
     | exponent::base::_ =>
       match arithmetic_scalar_numeral base, arithmetic_scalar_numeral exponent with
       | Some (_,a),Some (_,e) => NatLit.eqb a (NatLit.of_N 2%N) &&
           NatLit.leb e (NatLit.of_N 8%N)
       | _,_ => false end
     | _ => false end
   else false end.
Fixpoint arithmetic_small_projection_redex raw :=
 match raw with
 | Ast.tProj _ value =>
   match AstUtils.decompose_app value with
   | (Ast.tConstruct _ _ _,bound::_) => arithmetic_small_bound_hint bound
   | _ => arithmetic_small_projection_redex value end
 | _ => false end.
(** An incidental literal in an exposed record must not select independent
    eager execution. Dedicated character, string and arithmetic recognizers
    retain their original routing. *)
Definition arithmetic_projection_before_arithmetic raw :=
 arithmetic_projection_redex raw && negb (arithmetic_small_projection_redex raw).
Definition arithmetic_projection_request_hint (q : template_split_request) :=
 match q with
 | split_local (request_whnf _ raw) => arithmetic_projection_before_arithmetic raw
 | _ => false end.
(** Retain arithmetic-aware recursion beneath scalar Fin projections. General
    record projections must keep argument-first conversion: eagerly executing
    them can unfold unrelated rational computations because of incidental
    literals in their fields. Names here only select the existing certified
    executor; the proposal selector and its large-bound guard stay unchanged. *)
Fixpoint arithmetic_fin_projection_hint (raw : Ast.term) : bool :=
 match raw with
 | Ast.tProj projection value =>
   let name := projection.(proj_ind).(inductive_mind).2 in
   eqb name "Fin" || String.prefix "Fin@" name ||
   String.prefix "[""Fin""]@" name || arithmetic_fin_projection_hint value
 | _ => false end.
Definition arithmetic_scalar_projection_request_hint (q : template_split_request) :=
 match q with
 | split_local (request_whnf _ raw) =>
   arithmetic_projection_before_arithmetic raw && arithmetic_fin_projection_hint raw
 | _ => false end.
(** Open modular expressions need lazy function-head comparison before WHNF:
    unfolding the modulus can otherwise evaluate an unrelated closed UInt32
    subtraction before exposing the same function on the other side. This
    only changes routing, not the proposals or their semantic validators. *)
Definition arithmetic_open_modular_request (q : template_split_request) :=
 match q with
 | split_local (request_whnf _ raw) =>
   match fst (AstUtils.decompose_app raw) with
   | Ast.tConst name _ =>
     (String.prefix "[""HMod"",""hMod""]@" name.2 ||
      String.prefix "[""UInt32"",""toNat""]@" name.2) && negb (Ast.closedn 0 raw)
   | _ => false end
 | _ => false end.
Definition arithmetic_execution_selected selected q :=
 negb (arithmetic_open_modular_request q) &&
 (selected q || arithmetic_scalar_projection_request_hint q).
Definition arithmetic_all_selected declarations q :=
 arithmetic_zero_head_selected q ||
 if arithmetic_small_request_hint q then false else
 (negb (arithmetic_projection_request_hint q) && arithmetic_compact_demand_selected declarations q) || arithmetic_character_demand_selected q ||
 arithmetic_character_boolean_head_selected declarations q || arithmetic_string_head_selected q ||
 arithmetic_boolean_head_selected declarations q || arithmetic_combined_request_selected declarations q ||
 arithmetic_worker_request_selected declarations q.
Definition arithmetic_all_terms_selected declarations lhs rhs :=
 if arithmetic_small_term_hint lhs && arithmetic_small_term_hint rhs then false else
 if arithmetic_projection_before_arithmetic lhs ||
    arithmetic_projection_before_arithmetic rhs then false
 else arithmetic_combined_terms_selected declarations lhs rhs || arithmetic_worker_terms_selected declarations lhs rhs.
Definition arithmetic_worker_frozen_driver declarations universes valid_sort valid_instance :
 template_split_driver declarations universes :=
 template_reselect_driver declarations universes
 (template_shortcut_driver declarations universes (template_completed_backend declarations universes)
  (arithmetic_all_proposal declarations universes valid_sort valid_instance)
   (arithmetic_all_selected declarations) (arithmetic_all_terms_selected declarations))
 (arithmetic_execution_selected (arithmetic_all_selected declarations)).

(** Acyclic: closed candidates execute the preceding, certified backend. *)
Definition arithmetic_checked_proposal declarations universes valid_sort valid_instance q :=
 if arithmetic_certificate_request declarations q then
 p_bind (arithmetic_all_proposal declarations universes valid_sort valid_instance q) (fun result =>
  match result with Some _ => p_ret result | None =>
   arithmetic_closed_certificate declarations universes valid_sort valid_instance
    (arithmetic_worker_frozen_driver declarations universes valid_sort valid_instance) q end)
 else arithmetic_all_proposal declarations universes valid_sort valid_instance q.
Definition arithmetic_checked_selected declarations q :=
 arithmetic_all_selected declarations q || arithmetic_certificate_request declarations q.
Definition arithmetic_worker_driver declarations universes valid_sort valid_instance :
 template_split_driver declarations universes :=
 template_reselect_driver declarations universes
 (template_shortcut_driver declarations universes (template_completed_backend declarations universes)
  (arithmetic_checked_proposal declarations universes valid_sort valid_instance)
   (arithmetic_checked_selected declarations) (arithmetic_all_terms_selected declarations))
 (arithmetic_execution_selected (arithmetic_checked_selected declarations)).
