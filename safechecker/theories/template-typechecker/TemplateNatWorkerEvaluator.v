From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateNatCharacterArithmetic.
From MetaRocq.SafeChecker Require Import TemplateNatAdditionFrameValidation.
(* Distributed under the terms of the MIT license. *)
(** Worker calls are evaluated only after checking an actual public-entry
    certificate. The original numeric evaluator remains the leaf evaluator. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes NatArithmeticBits.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Ast.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateNatWorkerConversion TemplateConversionFoundations TemplateConversion TemplateDirectCheck
 TemplateConversionVerdicts TemplateNatWorkerEquation TemplateNatCheckedNumeral TemplateNatArithmeticValidation TemplateNatArithmeticEvaluator TemplateNatWorkerEntryRegistration TemplateNatWorkerCandidates TemplateNatShiftRightValidation TemplateNatModWrapperRegistration TemplateNatGcdCandidates TemplateNatGcdEntryRegistration TemplateNatBitCandidates TemplateNatBitEntryRegistration.
From Partial Require Import Partial Util.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Inductive arithmetic_worker_expression :=
| worker_numeric (expression : arithmetic_expression)
| worker_open_projection (body : Ast.term) (argument : arithmetic_worker_expression)
    (reference : Ast.term) (alternative : arithmetic_worker_expression) (raw : Ast.term)
| worker_projection_conversion (operand : arithmetic_worker_expression) (raw : Ast.term)
| worker_addition (function : Ast.term) (lhs rhs : arithmetic_worker_expression)
| worker_small_projection (body : Ast.term) (operand : arithmetic_worker_expression) (raw : Ast.term)
| worker_quotient (quotient : bool) (function : Ast.term)
    (lhs rhs : arithmetic_worker_expression)
| worker_remainder (function : Ast.term) (lhs rhs : arithmetic_worker_expression)
| worker_gcd (function : Ast.term) (lhs rhs : arithmetic_worker_expression)
| worker_bits (operation : bit_operation) (function : Ast.term) (lhs rhs : arithmetic_worker_expression)
| worker_shift_right (function : Ast.term) (lhs rhs : arithmetic_worker_expression)
| worker_successor (family : inductive) (operand : arithmetic_worker_expression).
Fixpoint arithmetic_worker_scalar_candidates_ready declarations expression :=
 match expression with
 | worker_numeric expression => arithmetic_scalar_candidates_ready declarations expression
 | worker_open_projection _ a _ b _ =>
   arithmetic_worker_scalar_candidates_ready declarations a && arithmetic_worker_scalar_candidates_ready declarations b
 | worker_projection_conversion a _ | worker_small_projection _ a _ | worker_successor _ a =>
   arithmetic_worker_scalar_candidates_ready declarations a
 | worker_addition _ a b | worker_quotient _ _ a b | worker_remainder _ a b
 | worker_gcd _ a b | worker_bits _ _ a b | worker_shift_right _ a b =>
   arithmetic_worker_scalar_candidates_ready declarations a && arithmetic_worker_scalar_candidates_ready declarations b
 end.
Fixpoint arithmetic_worker_expression_raw expression :=
 match expression with
 | worker_successor family operand => Ast.mkApps (Ast.tConstruct family 1 []) [arithmetic_worker_expression_raw operand]
 | worker_numeric expression => arithmetic_expression_raw expression
 | worker_open_projection _ _ _ _ raw | worker_small_projection _ _ raw | worker_projection_conversion _ raw => raw
 | worker_addition function lhs rhs | worker_quotient _ function lhs rhs | worker_remainder function lhs rhs | worker_gcd function lhs rhs | worker_bits _ function lhs rhs | worker_shift_right function lhs rhs =>
   arithmetic_raw_call function (arithmetic_worker_expression_raw lhs) (arithmetic_worker_expression_raw rhs)
 end.
Definition arithmetic_worker_hint function : option bool :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ =>
   if String.prefix "[""Nat"",""div""]@" key.2 || String.prefix "Nat.div@" key.2 || String.prefix "[""HDiv"",""hDiv""]@" key.2 ||
      String.prefix "[""Div"",""div""]@" key.2 || String.prefix "HDiv.hDiv@" key.2 || String.prefix "Div.div@" key.2
   then Some true else
   if String.prefix "[""Nat"",""modCore""]@" key.2 || String.prefix "Nat.modCore@" key.2
   then Some false else None
 | _ => None end.
Definition arithmetic_worker_shift_right_hint function :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ => String.prefix "[""Nat"",""shiftRight""]@" key.2 ||
   String.prefix "Nat.shiftRight@" key.2 || String.prefix "[""HShiftRight"",""hShiftRight""]@" key.2
 | _ => false end.
Definition arithmetic_worker_mod_hint function :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ => String.prefix "[""Nat"",""mod""]@" key.2 ||
   String.prefix "Nat.mod@" key.2 || String.prefix "[""HMod"",""hMod""]@" key.2 ||
   String.prefix "[""Mod"",""mod""]@" key.2
 | _ => false end.
Definition arithmetic_worker_gcd_hint function :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ => String.prefix "[""Nat"",""gcd""]@" key.2 || String.prefix "Nat.gcd@" key.2
 | _ => false end.
Definition arithmetic_bit_native_operation operation :=
 match operation with bit_and => NatLit.NatLand | bit_or => NatLit.NatLor | bit_xor => NatLit.NatXor end.
Definition arithmetic_worker_bits_hint function : option bit_operation :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ =>
  if String.prefix "[""Nat"",""land""]@" key.2 || String.prefix "Nat.land@" key.2 ||
     String.prefix "[""HAnd"",""hAnd""]@" key.2 || String.prefix "[""AndOp"",""and""]@" key.2 then Some bit_and else
  if String.prefix "[""Nat"",""lor""]@" key.2 || String.prefix "Nat.lor@" key.2 ||
     String.prefix "[""HOr"",""hOr""]@" key.2 || String.prefix "[""OrOp"",""or""]@" key.2 then Some bit_or else
  if String.prefix "[""Nat"",""xor""]@" key.2 || String.prefix "Nat.xor@" key.2 ||
     String.prefix "[""HXor"",""hXor""]@" key.2 || String.prefix "[""XorOp"",""xor""]@" key.2 then Some bit_xor else None
 | _ => None end.
Definition arithmetic_worker_byte_hint function :=
 match function with
 | Ast.tConst key _ => String.prefix "[""UInt8"",""ofNat""]@" key.2 ||
   String.prefix "[""BitVec"",""ofNat""]@" key.2 ||
   String.prefix "[""Fin"",""Internal"",""ofNat""]@" key.2
 | _ => false end.
Definition arithmetic_worker_projection_hint function :=
 match function with
 | Ast.tConst key _ => arithmetic_scalar_projection_hint key ||
   String.prefix "[""UInt8"",""toNat""]@" key.2 ||
   existsb (fun prefix => String.prefix prefix key.2)
     ["[""UInt8"",""toBitVec""]@";"[""UInt32"",""toBitVec""]@";"[""BitVec"",""toFin""]@"]
 | _ => false end.
(** Preserve dedicated worker parsing when a new scalar operand occurs inside
    an arithmetic expression. A numeric candidate must not hide a nested
    division, remainder or bit operation. *)
Fixpoint arithmetic_worker_has_scalar_operand expression :=
 match expression with
 | arithmetic_size_literal raw =>
   match arithmetic_byte_constant raw with
   | Some _ => false
   | None => match raw with Ast.tApp _ _ => true | _ => false end end
 | arithmetic_addition _ lhs rhs | arithmetic_multiplication _ lhs rhs |
   arithmetic_power _ lhs rhs | arithmetic_subtraction _ lhs rhs |
   arithmetic_shift_left _ lhs rhs =>
   arithmetic_worker_has_scalar_operand lhs || arithmetic_worker_has_scalar_operand rhs
 | _ => false
 end.
Fixpoint arithmetic_worker_parse raw :=
 let dedicated (_ : unit) := match raw with
   | Ast.tProj projection value =>
     match arithmetic_worker_parse value with
     | Some (worker_small_projection body operand _) =>
       Some (worker_small_projection (Ast.tProj projection body) operand raw)
     | Some (worker_projection_conversion operand _) =>
       Some (worker_projection_conversion operand raw)
     | _ => None end
   | Ast.tApp function arguments =>
     if arithmetic_worker_byte_hint function then
       let parsed := map (fun argument => (argument,arithmetic_worker_parse argument)) arguments in
       match List.rev parsed with
       | (_,Some operand)::prefix =>
         let prefix := map (fun argument => TemplateSyntaxSharing.shared_lift 1 0 (fst argument)) (List.rev prefix) in
         Some (worker_small_projection (Ast.mkApps (TemplateSyntaxSharing.shared_lift 1 0 function) (prefix++[Ast.tRel 0])) operand raw)
       | _ => None end
     else if arithmetic_worker_projection_hint function then
       let parsed := map (fun argument => (argument,arithmetic_worker_parse argument)) arguments in
       match List.rev parsed with
       | (_,Some (worker_small_projection body operand _))::prefix =>
         let prefix := map (fun argument => TemplateSyntaxSharing.shared_lift 1 0 (fst argument)) (List.rev prefix) in
         Some (worker_small_projection (Ast.mkApps (TemplateSyntaxSharing.shared_lift 1 0 function) (prefix++[body])) operand raw)
       | (_,Some (worker_projection_conversion operand _))::_ =>
         Some (worker_projection_conversion operand raw)
       | _ => None end
     else match function with
     | Ast.tConstruct family 1 [] =>
       match arguments with
       | [operand] => option_map (worker_successor family) (arithmetic_worker_parse operand)
       | _ => None end
     | Ast.tConstruct _ _ _ =>
       let parsed := map arithmetic_worker_parse arguments in
       match find (fun parsed => match parsed with Some _ => true | _ => false end) (List.rev parsed) with
       | Some (Some (worker_projection_conversion operand _)) => Some (worker_projection_conversion operand raw)
       | Some (Some operand) => Some (worker_projection_conversion operand raw)
       | _ => None end
     | _ =>
     match (if arithmetic_addition_hint function then Some worker_addition else if arithmetic_worker_shift_right_hint function then Some worker_shift_right else
        if arithmetic_worker_mod_hint function then Some worker_remainder else
        if arithmetic_worker_gcd_hint function then Some worker_gcd else
        match arithmetic_worker_bits_hint function with Some operation => Some (worker_bits operation) | None =>
        match arithmetic_worker_hint function with Some quotient => Some (worker_quotient quotient) | None => None end end) with
     | Some construct =>
       let parsed := map (fun argument => (argument,arithmetic_worker_parse argument)) arguments in
       match List.rev parsed with
       | (_,Some rhs) :: (_,Some lhs) :: prefix =>
         Some (construct (Ast.mkApps function (map fst (List.rev prefix))) lhs rhs)
       | _ => None end
     | None => None end end
   | _ => None end
 in let parsed := match arithmetic_character_parse raw with
 | Some expression =>
   if arithmetic_worker_has_scalar_operand expression then
     match dedicated tt with Some worker => Some worker
     | None => Some (worker_numeric expression) end
   else Some (worker_numeric expression)
 | None => dedicated tt
 end
 in match parsed with
 | Some expression => Some expression
 | None => match arithmetic_computed_scalar_candidate [] raw with
   | Some _ => if Ast.closedn 0 raw then Some (worker_numeric (arithmetic_size_literal raw)) else None
   | None => None end
 end.

Fixpoint arithmetic_worker_projection_value raw :=
 match raw with
 | Ast.tProj projection value =>
   let value' := arithmetic_worker_projection_value value in
   match value' with
   | Ast.tApp (Ast.tConstruct _ _ _) args =>
     match nth_error args (projection.(proj_npars) + projection.(proj_arg)) with
     | Some selected => selected | None => Ast.tProj projection value' end
   | _ => Ast.tProj projection value' end
 | _ => raw end.
Definition arithmetic_worker_reify raw :=
 let candidate := arithmetic_worker_projection_value raw in
 if eqb_template_term candidate raw then
   match arithmetic_worker_parse raw with
   | Some expression => if eqb_template_term (arithmetic_worker_expression_raw expression) raw
      then Some expression else None
   | None => None end
 else match arithmetic_worker_parse candidate with
   | Some expression => Some (worker_projection_conversion expression raw)
   | None => None end.
Lemma arithmetic_worker_reify_exact raw expression :
 arithmetic_worker_reify raw = Some expression -> arithmetic_worker_expression_raw expression = raw.
Proof.
 unfold arithmetic_worker_reify;destruct eqb_template_term.
 - destruct arithmetic_worker_parse;[|discriminate]. destruct eqb_template_term eqn:equal;[|discriminate].
   intros [= <-];destruct (eqb_template_term_spec (arithmetic_worker_expression_raw a) raw);
     [assumption|discriminate equal].
 - destruct arithmetic_worker_parse;[|discriminate]. intros [= <-];reflexivity.
Qed.
(** Candidate construction exposes only the fixed record-wrapper spine.
    Every proposed open equation is independently checked below. *)
Definition arithmetic_worker_data_apply function argument :=
 match function with Ast.tLambda _ _ body => TemplateSyntaxSharing.shared_subst [argument] 0 body
 | _ => Ast.mkApps function [argument] end.
Definition arithmetic_worker_record_head declarations raw :=
 let '(head,arguments) := AstUtils.decompose_app raw in
 match head with
 | Ast.tConst key u => match template_lookup declarations key with
   | Some (Ast.Env.ConstantDecl cb) =>
     if match cb.(Ast.Env.cst_relevance) with Relevant => true | _ => false end then
       match cb.(Ast.Env.cst_body) with
       | Some body => List.fold_left arithmetic_worker_data_apply arguments (subst_instance u body)
       | None => raw end
     else raw
   | _ => raw end
 | _ => raw end.
(** Walk only data wrappers. Declaration-list recursion bounds alias expansion;
    proof constants remain opaque. The resulting equation is still checked. *)
Definition arithmetic_worker_wrapper_step (key : kername)
    (cb : Ast.Env.constant_body) raw :=
 let fix walk raw :=
  match raw with
  | Ast.tConst name u =>
    if eqb name key then match cb.(Ast.Env.cst_body) with
      | Some body => subst_instance u body | None => raw end else raw
  | Ast.tApp function arguments =>
    let arguments := map walk arguments in
    match function with
    | Ast.tConst name u =>
      if eqb name key then match cb.(Ast.Env.cst_body) with
        | Some body => List.fold_left arithmetic_worker_data_apply arguments
            (subst_instance u body)
        | None => Ast.mkApps function arguments end
      else Ast.mkApps function arguments
    | _ => Ast.mkApps (walk function) arguments end
  | Ast.tProj projection value =>
    let value := walk value in
    match AstUtils.decompose_app value with
    | (Ast.tConstruct _ _ _,arguments) =>
      match nth_error arguments (projection.(proj_npars)+projection.(proj_arg)) with
      | Some result => result | None => Ast.tProj projection value end
    | _ => Ast.tProj projection value end
  | _ => raw end in walk raw.
Fixpoint arithmetic_worker_open_record_projection declarations raw :=
 match declarations with
 | [] => raw
 | (key,Ast.Env.ConstantDecl cb)::tail =>
   let wrapper := arithmetic_worker_projection_hint (Ast.tConst key []) ||
      arithmetic_worker_byte_hint (Ast.tConst key []) ||
      existsb (fun prefix => String.prefix prefix (snd key))
        ["[""UInt8"",""toBitVec""]@";"[""UInt32"",""toBitVec""]@";
         "[""BitVec"",""toFin""]@"] in
   let relevant := match cb.(Ast.Env.cst_relevance) with Relevant => true | _ => false end in
   arithmetic_worker_open_record_projection tail
     (if wrapper && relevant then arithmetic_worker_wrapper_step key cb raw else raw)
 | _::tail => arithmetic_worker_open_record_projection tail raw end.
(** Abstract only the proposed data argument. Both reconstruction equalities and
    the resulting open equation are independently checked before evaluation. *)
Fixpoint arithmetic_worker_abstract_argument argument raw :=
 if eqb_template_term raw argument then Ast.tRel 0 else
 match raw with
 | Ast.tApp function arguments => Ast.mkApps
     (arithmetic_worker_abstract_argument argument function)
     (map (arithmetic_worker_abstract_argument argument) arguments)
 | Ast.tProj projection value => Ast.tProj projection
     (arithmetic_worker_abstract_argument argument value)
 | _ => TemplateSyntaxSharing.shared_lift 1 0 raw end.
(** Unfolding a named wrapper can introduce a projection after its constructor
    was already exposed. Finish these structural reductions before proposing
    the open equation; the equation checker remains the authority. *)
Fixpoint arithmetic_worker_record_reduce (raw : Ast.term) : Ast.term :=
 match raw with
 | Ast.tApp function arguments => Ast.mkApps (arithmetic_worker_record_reduce function)
     (map arithmetic_worker_record_reduce arguments)
 | Ast.tProj projection value =>
   let value := arithmetic_worker_record_reduce value in
   match AstUtils.decompose_app value with
   | (Ast.tConstruct _ _ _, arguments) =>
     match nth_error arguments (projection.(proj_npars)+projection.(proj_arg)) with
     | Some result => result | None => Ast.tProj projection value end
   | _ => Ast.tProj projection value end
 | _ => raw end.
(** A successor around a worker result occurs in [Nat.decLt]. Reuse the
    checked open-equation recipe for [S x = Nat.add x 1], rather than
    treating the constructor as a projection which preserves [x]. The
    discovered addition is independently validated when the recipe runs. *)
Fixpoint arithmetic_worker_successor_addition (declarations : Ast.Env.global_declarations) :=
 match declarations with
 | [] => None
 | (key,Ast.Env.ConstantDecl _)::tail =>
   if String.prefix "[""Nat"",""add""]@" key.2 then Some (Ast.tConst key [])
   else arithmetic_worker_successor_addition tail
 | _::tail => arithmetic_worker_successor_addition tail end.
Definition arithmetic_worker_projection_candidate declarations expression :=
 match expression with
 | worker_projection_conversion argument (Ast.tApp (Ast.tConstruct ind 1 []) [_] as raw) =>
   match arithmetic_worker_successor_addition declarations with
   | Some addition =>
     let one := Ast.tNat ind (NatLit.of_N 1%N) in
     worker_open_projection (Ast.tApp (Ast.tConstruct ind 1 []) [Ast.tRel 0]) argument
       (Ast.mkApps addition [Ast.tRel 0;one])
       (worker_addition addition argument (worker_numeric (arithmetic_literal ind (NatLit.of_N 1%N)))) raw
   | None => expression end
 | worker_small_projection body argument raw =>
   let reference := arithmetic_worker_record_reduce
     (arithmetic_worker_open_record_projection declarations
       (arithmetic_worker_record_head declarations body)) in
   let '(function,arguments) := AstUtils.decompose_app reference in
   match List.rev arguments with
   | bound::Ast.tRel 0::prefix =>
     let function := Ast.mkApps function (List.rev prefix) in
     if arithmetic_worker_mod_hint function then
       match arithmetic_reify bound with
       | Some bound_expression => worker_open_projection body argument reference
          (worker_remainder function argument (worker_numeric bound_expression)) raw
       | None => expression end
     else expression
   | _ => expression end
 | worker_projection_conversion (worker_remainder function argument bound) raw =>
   let alternative := worker_remainder function argument bound in
   let source := arithmetic_worker_expression_raw argument in
   worker_open_projection (arithmetic_worker_abstract_argument source raw)
     argument (arithmetic_worker_abstract_argument source
       (arithmetic_worker_expression_raw alternative)) alternative raw
 | _ => expression end.
(** Expose relevant named getters by inspecting their actual projection-shaped
    bodies, not their names. Only the existing syntax is traversed; proposed
    results are checked against the original term by the conversion validator. *)
Fixpoint arithmetic_worker_projection_body (raw : Ast.term) : bool :=
 match raw with
 | Ast.tLambda _ _ body => arithmetic_worker_projection_body body
 | Ast.tProj _ _ => true
 | _ => false end.
Fixpoint arithmetic_worker_expose_projectors declarations (raw : Ast.term) : Ast.term :=
 match raw with
 | Ast.tApp function arguments =>
   let function := arithmetic_worker_expose_projectors declarations function in
   let arguments := map (arithmetic_worker_expose_projectors declarations) arguments in
   match function with
   | Ast.tConst key u => match template_lookup declarations key with
     | Some (Ast.Env.ConstantDecl cb) =>
       match cb.(Ast.Env.cst_relevance), cb.(Ast.Env.cst_body) with
       | Relevant, Some body =>
         if arithmetic_worker_projection_body body then
           List.fold_left arithmetic_worker_data_apply arguments (subst_instance u body)
         else Ast.mkApps function arguments
       | _, _ => Ast.mkApps function arguments end
     | _ => Ast.mkApps function arguments end
   | _ => Ast.mkApps function arguments end
 | Ast.tProj projection value => Ast.tProj projection
     (arithmetic_worker_expose_projectors declarations value)
 | _ => raw end.
(** Preserve existing checked getter recipes. Expose a generic projection
    definition only when structural preprocessing cannot already be parsed. *)
Definition arithmetic_worker_prepare declarations raw :=
 let structural := arithmetic_worker_record_reduce raw in
 match arithmetic_worker_reify structural with
 | Some _ => structural
 | None => arithmetic_worker_record_reduce
     (arithmetic_worker_expose_projectors declarations raw) end.
Definition arithmetic_worker_reify_with declarations raw :=
 (** Reduce exposed record fields throughout the operand before parsing it.
     In particular [S (snd (a,n))] must retain its successor, rather than be
     mistaken for a projection which preserves [n]. The outer conversion
     witness checks this structural preprocessing against the original term. *)
 let reduced := arithmetic_worker_prepare declarations raw in
 match arithmetic_worker_reify reduced with
 | Some expression => let result := arithmetic_worker_projection_candidate declarations expression in
   let result := if eqb_template_term reduced raw then result
     else worker_projection_conversion result raw in
   if eqb_template_term (arithmetic_worker_expression_raw result) raw then Some result else None
 | None => None end.
Lemma arithmetic_worker_reify_with_exact declarations raw expression :
 arithmetic_worker_reify_with declarations raw = Some expression ->
 arithmetic_worker_expression_raw expression = raw.
Proof.
 unfold arithmetic_worker_reify_with;destruct arithmetic_worker_reify;[|discriminate].
 destruct (eqb_template_term (arithmetic_worker_prepare declarations raw) raw).
 2: { cbn [arithmetic_worker_expression_raw].
      destruct (eqb_template_term raw raw);[intros [= <-];reflexivity|discriminate]. }
 destruct eqb_template_term eqn:equal;[|discriminate]. intros [= <-].
 destruct (eqb_template_term_spec (arithmetic_worker_expression_raw
   (arithmetic_worker_projection_candidate declarations a)) raw);[assumption|discriminate equal].
Qed.
Definition arithmetic_worker_boolean_family (ind : inductive) :=
 mkInd (ind.(inductive_mind).1,"[""Bool""]@0") 0.
Definition arithmetic_worker_division_function (ind : inductive) :=
 Ast.tConst (ind.(inductive_mind).1,"[""Nat"",""div""]@0") [].
Definition arithmetic_worker_modcore_function (ind : inductive) :=
 Ast.tConst (ind.(inductive_mind).1,"[""Nat"",""modCore""]@0") [].
Fixpoint arithmetic_worker_evaluate declarations universes valid_sort valid_instance expression
 : partial (option (inductive * NatLit.natlit)) :=
 match expression with
 | worker_successor family operand =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance operand)
    (fun '(ind,n) => p_ret (if arithmetic_same_family family ind
       then Some (family,NatLit.succ n) else None))
 | worker_numeric expression => arithmetic_character_evaluate declarations universes valid_sort valid_instance expression
 | worker_open_projection body argument reference alternative raw =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance argument)
    (fun '(i,_) =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance alternative)
    (fun '(j,value) =>
    if arithmetic_same_family i j &&
       eqb_template_term (TemplateSyntaxSharing.shared_subst [arithmetic_worker_expression_raw argument] 0 body) raw &&
       eqb_template_term (TemplateSyntaxSharing.shared_subst [arithmetic_worker_expression_raw argument] 0 reference)
         (arithmetic_worker_expression_raw alternative) then
    direct_bind (arithmetic_worker_equation_check declarations universes valid_sort valid_instance i
      [Ast.Env.vass arithmetic_raw_binder (Ast.tInd i [])] body reference)
      (fun _ => p_ret (Some (i,value))) else p_ret None))
 | worker_projection_conversion operand raw =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance operand)
   (fun '(ind,n) =>
     direct_bind (arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind []
       raw (arithmetic_worker_expression_raw operand)) (fun _ => p_ret (Some (ind,n))))
 | worker_addition function lhs rhs =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance lhs)
    (fun '(ind,a) =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance rhs)
    (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
    direct_bind (arithmetic_validate_addition_frame declarations universes valid_sort valid_instance ind function)
     (fun _ => p_ret (match NatLit.nat_op_checked NatLit.NatAdd a b with
       | Some (NatLit.RNat result) => Some (ind,result) | _ => None end))
   else p_ret None))
 | worker_small_projection body operand raw =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance operand)
   (fun '(ind,n) =>
     if N.ltb (NatLit.to_N n) 256 &&
       eqb_template_term (TemplateSyntaxSharing.shared_subst [arithmetic_worker_expression_raw operand] 0 body) raw then
       direct_bind (arithmetic_numeral_term_check declarations universes valid_sort valid_instance ind
         [Ast.Env.vass arithmetic_raw_binder (Ast.tInd ind [])] body) (fun _ =>
       direct_bind (arithmetic_checked_numeral declarations universes valid_sort valid_instance ind
         (TemplateSyntaxSharing.shared_subst [Ast.tNat ind n] 0 body) n) (fun _ => p_ret (Some (ind,n))))
     else p_ret None)
 | worker_quotient quotient function lhs rhs =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance lhs) (fun '(ind,a) =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance rhs) (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
     let boolean := arithmetic_worker_boolean_family ind in
     match template_boolean_literal_type declarations boolean with
     | None => p_ret None
     | Some _ =>
       direct_bind (arithmetic_worker_entry_check declarations universes valid_sort valid_instance ind boolean
         (arithmetic_worker_entry_candidate_in declarations ind boolean function quotient)) (fun _ =>
       match NatLit.nat_op_checked (if quotient then NatLit.NatDiv else NatLit.NatMod) a b with
       | Some (NatLit.RNat value) => p_ret (Some (ind,value))
       | _ => p_ret None end)
     end
   else p_ret None))
 | worker_remainder function lhs rhs =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance lhs) (fun '(ind,a) =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance rhs) (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
     let boolean := arithmetic_worker_boolean_family ind in
     match template_boolean_literal_type declarations boolean with
     | None => p_ret None
     | Some _ =>
       direct_bind (arithmetic_mod_check declarations universes valid_sort valid_instance ind boolean
         (arithmetic_worker_entry_candidate_in declarations ind boolean (arithmetic_worker_modcore_function ind) false) function) (fun _ =>
       match NatLit.nat_op_checked NatLit.NatMod a b with
       | Some (NatLit.RNat value) => p_ret (Some (ind,value))
       | _ => p_ret None end)
     end
   else p_ret None))
 | worker_gcd function lhs rhs =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance lhs) (fun '(ind,a) =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance rhs) (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
     let boolean := arithmetic_worker_boolean_family ind in
     match template_boolean_literal_type declarations boolean with
     | None => p_ret None
     | Some _ =>
       match arithmetic_gcd_entry_candidate declarations ind boolean function with
       | None => p_ret None
       | Some entry => direct_bind (arithmetic_gcd_entry_check declarations universes valid_sort valid_instance ind boolean entry) (fun _ =>
       match NatLit.nat_op_checked NatLit.NatGcd a b with
       | Some (NatLit.RNat value) => p_ret (Some (ind,value))
       | _ => p_ret None end)
       end
     end
   else p_ret None))
 | worker_bits operation function lhs rhs =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance lhs) (fun '(ind,a) =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance rhs) (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
     let boolean := arithmetic_worker_boolean_family ind in
     match template_boolean_literal_type declarations boolean with
     | None => p_ret None
     | Some _ =>
       match arithmetic_bit_entry_candidate declarations ind boolean operation function with
       | None => p_ret None
       | Some entry => direct_bind (arithmetic_bit_entry_check declarations universes valid_sort valid_instance ind boolean entry) (fun _ =>
       match NatLit.nat_op_checked (arithmetic_bit_native_operation operation) a b with
       | Some (NatLit.RNat value) => p_ret (Some (ind,value))
       | _ => p_ret None end)
       end
     end
   else p_ret None))
 | worker_shift_right function lhs rhs =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance lhs) (fun '(ind,a) =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance rhs) (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
    let boolean := arithmetic_worker_boolean_family ind in
    match template_boolean_literal_type declarations boolean with
    | None => p_ret None
    | Some _ => direct_bind (arithmetic_validate_shift_right declarations universes valid_sort valid_instance
       ind boolean (arithmetic_worker_division_function ind) function) (fun _ =>
       match NatLit.nat_op_checked NatLit.NatShiftRight a b with
       | Some (NatLit.RNat value) => p_ret (Some (ind,value)) | _ => p_ret None end)
    end else p_ret None))
 end.

From MetaRocq.Common Require Import config NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICAnnotatedCumulTyping PCUICNatLiteralInversion PCUICNatLiteralTyping
 PCUICNatLiteralSyntax PCUICNatLiteralShape PCUICNatArithmetic PCUICNatShiftRight PCUICClosedTyp
 PCUICWeakeningTyp PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatWorkerEntryResult TemplateNatModWrapperResult TemplateNatGcdEntryNumerical TemplateNatBitEntryNumerical.
From MetaRocq.PCUIC Require Import PCUICConversionChain PCUICSubstCongr PCUICSubslet PCUICSubstitution.
Local Open Scope type_scope.
Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance (sorts : forall s,valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u,valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).
Definition arithmetic_worker_value_correct expression ind value :=
 ∥ ∑ source, (typing Σ [] source (tInd ind [] []) *
   (trans source = arithmetic_worker_expression_raw expression)) *
   convSpec0 typing Σ [] source (tNat ind value) (tInd ind [] []) ∥.
Theorem arithmetic_worker_evaluate_sound expression : forall ind value,
 arithmetic_worker_evaluate declarations (template_universes Σ) valid_sort valid_instance expression
   ↦ Some (ind,value) -> arithmetic_worker_value_correct expression ind value.
Proof.
 induction expression as [expression|body argument iha reference alternative ihalt raw|operand iho raw|function lhs ihl rhs ihr|body operand iho raw|quotient function lhs ihl rhs ihr|function lhs ihl rhs ihr|function lhs ihl rhs ihr|operation function lhs ihl rhs ihr|function lhs ihl rhs ihr|family operand iho];intros ind value evaluated;
   cbn [arithmetic_worker_evaluate TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.syntax_equal] in evaluated;
   try unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal in evaluated.
 - exact (arithmetic_character_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances expression ind value evaluated).
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i n]|] [run_arg rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[j answer]|] [run_alt rest2]];
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_same_family_spec i j) as [same|different];[subst j|].
   2:{ apply arithmetic_validation_return_inv in rest2;discriminate. }
   try rewrite arithmetic_same_family_refl in rest2;cbn in rest2.
   destruct (eqb_template_term (Ast.subst [arithmetic_worker_expression_raw argument] 0 body) raw) eqn:left_same;
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (eqb_template_term (Ast.subst [arithmetic_worker_expression_raw argument] 0 reference)
     (arithmetic_worker_expression_raw alternative)) eqn:right_same;
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[unit|] [run_eq returned]];
     [destruct unit|apply arithmetic_validation_return_inv in returned;discriminate].
   apply arithmetic_validation_return_inv in returned;injection returned as <- <-.
   destruct (iha i n run_arg) as [[source [[typed erased] converted]]].
   destruct (ihalt i answer run_alt) as [[result [[result_typed result_erased] result_converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i n) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   set (context := [vass arithmetic_binder Sort.type1 (literal_nat_type key)]).
   assert (local : wf_local Σ context) by exact (arithmetic_context view found [] localenv_nil).
   change (arithmetic_worker_equation_check declarations (template_universes Σ) valid_sort valid_instance
     (mkInd key 0) (trans_local context) body reference ↦ Some tt) in run_eq.
   destruct (arithmetic_worker_equation_check_sound_in_context wfΣ hInj hHeads hNorm hComparison
     translated valid_sort valid_instance sorts instances view found context body reference local run_eq)
     as [[certificate pinned]].
   pose proof (arithmetic_worker_certificate_at_context (Σ := Σ) (key := key)
     (trans_local context) body reference certificate pinned) as equation.
   assert (arguments : subslet Σ [] [source] context).
   { unfold context;constructor;[constructor|exact typed]. }
   assert (point : arithmetic_worker_conversion Σ [] key
     (Ast.subst [trans source] 0 body) (Ast.subst [trans source] 0 reference)).
   { eapply (arithmetic_worker_conversion_substitution (Γ := context) (key := key) wfΣ [] [source] body reference);
       [exact localenv_nil|exact arguments|exact equation]. }
   rewrite erased in point.
   destruct (eqb_template_term_spec (Ast.subst [arithmetic_worker_expression_raw argument] 0 body) raw)
     as [left_exact|different];[|discriminate left_same].
   destruct (eqb_template_term_spec (Ast.subst [arithmetic_worker_expression_raw argument] 0 reference)
     (arithmetic_worker_expression_raw alternative)) as [right_exact|different];[|discriminate right_same].
   rewrite left_exact,right_exact in point.
   destruct point as [[left right point_conversion left_erased right_erased]].
   assert (same : trans right = trans result)
     by now rewrite right_erased,result_erased.
   destruct (template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison same
     (conv_typing wfΣ _ _ _ _ point_conversion).2 result_typed
     (chain_nil _ _ _)) as [bridge].
   apply sq;exists left;split.
   + split;[exact (conv_typing wfΣ _ _ _ _ point_conversion).1|
     exact left_erased].
   + eapply conv_Trans;[constructor|exact point_conversion|].
     eapply conv_Trans;[constructor|exact bridge|exact result_converted].
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i n]|] [run_operand rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[unit|] [run_equation returned]];
     [destruct unit|apply arithmetic_validation_return_inv in returned;discriminate].
   apply arithmetic_validation_return_inv in returned;injection returned as <- <-.
   destruct (iho i n run_operand) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i n) (tInd i [] [])
      (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   destruct (arithmetic_worker_equation_check_sound_in_context wfΣ hInj hHeads hNorm hComparison
     translated valid_sort valid_instance sorts instances view found [] raw
     (arithmetic_worker_expression_raw operand) localenv_nil run_equation)
     as [[certificate pinned]].
   destruct certificate as [context left right local erased_context left_typed right_typed
     left_erased right_erased equation];cbn in pinned;subst context.
   assert (same : trans right = trans source) by now rewrite right_erased,erased.
   destruct (template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
     same right_typed typed (chain_nil _ _ _)) as [bridge].
   apply sq;exists left;split;[split;assumption|].
   eapply conv_Trans;[constructor|exact equation|].
   eapply conv_Trans;[constructor|exact bridge|exact converted].
 - unfold direct_bind in evaluated.
   apply arithmetic_validation_bind_inv in evaluated.
   destruct evaluated as [[[i a]|] [left_run rest]];
    [|apply arithmetic_validation_return_inv in rest; discriminate rest].
   apply arithmetic_validation_bind_inv in rest.
   destruct rest as [[[j b]|] [right_run rest]];
    [|apply arithmetic_validation_return_inv in rest; discriminate rest].
   destruct (arithmetic_same_family_spec i j) as [same|different]; [subst j|].
   2: { apply arithmetic_validation_return_inv in rest. discriminate rest. }
   apply arithmetic_validation_bind_inv in rest.
   destruct rest as [[checked|] [validated rest]];
    [|apply arithmetic_validation_return_inv in rest; discriminate rest].
   destruct checked.
   destruct (NatLit.nat_op_checked NatLit.NatAdd a b) as [[result|result]|] eqn:calculated;
    apply arithmetic_validation_return_inv in rest; try discriminate rest.
   injection rest as <- <-.
   pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as calculated_exact.
   cbn [NatLit.nat_op_eval] in calculated_exact. injection calculated_exact as ->.
   destruct (ihl _ _ left_run) as [[tl [[typedl erasedl] convertedl]]].
   destruct (ihr _ _ right_run) as [[tr [[typedr erasedr] convertedr]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] []) (conv_typing wfΣ _ _ _ _ convertedl).2)
      as [md [[view found] member]].
   destruct i as [key index]; cbn in member; subst index.
   destruct (arithmetic_addition_frame_sound wfΣ hInj hHeads hNorm hComparison
     translated view found valid_sort valid_instance sorts instances
     function validated) as [[f [[typedf erasedf] laws]]].
   apply sq. exists (arithmetic_call key f tl tr). split.
   + split.
     * eapply arithmetic_call_typing; eassumption.
     * rewrite arithmetic_call_erasure, erasedf, erasedl, erasedr. reflexivity.
   + eapply conv_Trans; [constructor| |].
     * eapply arithmetic_call_congruence; eassumption.
     * exact (arithmetic_addition_conversion wfΣ view found [] f localenv_nil
          (arithmetic_open_addition_instances wfΣ view found f typedf laws [] localenv_nil) a b).
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i n]|] [run_operand rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (N.ltb (NatLit.to_N n) 256 &&
     eqb_template_term (Ast.subst [arithmetic_worker_expression_raw operand] 0 body) raw)
       eqn:chosen;[|apply arithmetic_validation_return_inv in rest;discriminate].
   apply Bool.andb_true_iff in chosen;destruct chosen as [_ same].
   destruct (eqb_template_term_spec (Ast.subst [arithmetic_worker_expression_raw operand] 0 body) raw)
     as [erased_body_instance|bad];[|discriminate same].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[body_unit|] [body_checked rest2]];
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[point_unit|] [point_checked rest3]];
     [destruct point_unit|apply arithmetic_validation_return_inv in rest3;discriminate].
   apply arithmetic_validation_return_inv in rest3;injection rest3 as <- <-.
   destruct (iho i n run_operand) as [[source [[typed erased] converted]]].
   pose proof (conv_typing wfΣ _ _ _ _ converted).2 as number_typed.
   destruct (literal_typed_metadata Σ [] (tNat i n) (tInd i [] []) number_typed)
     as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   destruct (arithmetic_numeral_term_accepted wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found
     [vass arithmetic_binder Sort.type1 (literal_nat_type key)] body body_unit
     (arithmetic_context view found [] localenv_nil) body_checked)
     as [[source_body [body_typed body_erased]]].
   destruct (arithmetic_checked_numeral_sound wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances (mkInd key 0)
     (Ast.subst [Ast.tNat (mkInd key 0) n] 0 body) n point_checked)
     as [[point [[point_typed point_erased] point_converted]]].
   assert (related : conv_subslet (Σ := Σ) [] [source] [tNat (mkInd key 0) n]
      [vass arithmetic_binder Sort.type1 (literal_nat_type key)]).
   { eapply conv_subslet_ass;[apply conv_subslet_refl;constructor|exact typed|exact number_typed|exact converted]. }
   pose proof (typing_subst_congr_list (wfΣ := wfΣ) localenv_nil related body_typed) as subject_converted.
   change (convSpec0 typing Σ [] (subst0 [source] source_body)
     (subst0 [tNat (mkInd key 0) n] source_body) (literal_nat_type key)) in subject_converted.
   pose proof (conv_typing wfΣ _ _ _ _ subject_converted) as [subject_typed middle_typed].
   assert (middle_erased : trans (subst0 [tNat (mkInd key 0) n] source_body) = trans point).
   { unfold subst0. rewrite TemplateConversionTranslation.trans_subst,body_erased,point_erased;reflexivity. }
   destruct (template_erasure_structural_coherence wfΣ hInj hHeads hNorm hComparison
     middle_erased middle_typed point_typed (chain_nil _ _ _)) as [bridge].
   apply sq. exists (subst0 [source] source_body);split.
   + split;[exact subject_typed|]. unfold subst0.
     rewrite TemplateConversionTranslation.trans_subst,body_erased.
     cbn [map];rewrite erased;exact erased_body_instance.
   + eapply conv_Trans;[constructor|exact subject_converted|].
     eapply conv_Trans;[constructor|exact bridge|exact point_converted].
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i a]|] [run_left rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[j b]|] [run_right rest2]];
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_same_family_spec i j);[subst j|].
   2:{ apply arithmetic_validation_return_inv in rest2;discriminate. }
   destruct template_boolean_literal_type as [boolean_type|] eqn:boolean_checked;
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[checked|] [registered rest3]];
     [destruct checked|apply arithmetic_validation_return_inv in rest3;discriminate].
   destruct (NatLit.nat_op_checked (if quotient then NatLit.NatDiv else NatLit.NatMod) a b)
     as [[computed|bit]|] eqn:calculated;
     apply arithmetic_validation_return_inv in rest3;try discriminate.
   injection rest3 as <- <-.
   destruct (ihl _ _ run_left) as [[left [[left_typed left_erased] left_converted]]].
   destruct (ihr _ _ run_right) as [[right [[right_typed right_erased] right_converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ left_converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked,registered.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_worker_entry_check_sound wfΣ hInj hHeads hNorm hComparison translated
     view found bview bfound valid_sort valid_instance sorts instances _ registered) as [certificate].
   set (entry := arithmetic_worker_entry_candidate_in declarations (mkInd key 0)
     (mkInd (key.1,"[""Bool""]@0") 0) function quotient) in certificate.
   pose proof (arithmetic_worker_entry_call_correct wfΣ hInj hHeads hNorm hComparison
     view found bview bfound entry certificate [] (NatLit.to_N a) (NatLit.to_N b) localenv_nil) as numeric.
   change (∥ convSpec0 typing Σ []
     (arithmetic_call key (entry_source_function _ _ _ _ certificate)
       (tNat (mkInd key 0) (NatLit.of_N (NatLit.to_N a)))
       (tNat (mkInd key 0) (NatLit.of_N (NatLit.to_N b))))
     (tNat (mkInd key 0) (NatLit.of_N
       (if quotient then (NatLit.to_N a / NatLit.to_N b)%N else (NatLit.to_N a mod NatLit.to_N b)%N)))
     (literal_nat_type key) ∥) in numeric.
   rewrite !NatLit.of_N_to_N in numeric.
   assert (computed_value : computed = NatLit.of_N
     (if quotient then (NatLit.to_N a / NatLit.to_N b)%N else (NatLit.to_N a mod NatLit.to_N b)%N)).
   { pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as exact_value.
     destruct quotient;cbn [NatLit.nat_op_eval NatLit.div NatLit.modulo] in exact_value |- *;
       now injection exact_value. }
   rewrite computed_value;destruct numeric as [numeric].
   apply sq;exists (arithmetic_call key (entry_source_function _ _ _ _ certificate) left right);split.
   + split.
     * eapply (arithmetic_call_typing view found);[exact (entry_function_typed _ _ _ _ certificate)|exact left_typed|exact right_typed].
     * rewrite arithmetic_call_erasure,(entry_function_erased _ _ _ _ certificate),left_erased,right_erased;reflexivity.
   + eapply conv_Trans;[constructor| |].
     * eapply (arithmetic_call_congruence wfΣ view found);[exact (entry_function_typed _ _ _ _ certificate)|exact left_converted|exact right_converted].
     * exact numeric.
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i a]|] [run_left rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[j b]|] [run_right rest2]];
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_same_family_spec i j);[subst j|].
   2:{ apply arithmetic_validation_return_inv in rest2;discriminate. }
   destruct template_boolean_literal_type as [boolean_type|] eqn:boolean_checked;
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[checked|] [registered rest3]];
     [destruct checked|apply arithmetic_validation_return_inv in rest3;discriminate].
   destruct (NatLit.nat_op_checked NatLit.NatMod a b)
     as [[computed|bit]|] eqn:calculated;
     apply arithmetic_validation_return_inv in rest3;try discriminate.
   injection rest3 as <- <-.
   destruct (ihl _ _ run_left) as [[left [[left_typed left_erased] left_converted]]].
   destruct (ihr _ _ run_right) as [[right [[right_typed right_erased] right_converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ left_converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked,registered.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_mod_check_sound wfΣ hInj hHeads hNorm hComparison translated
     view found bview bfound valid_sort valid_instance sorts instances _ _ registered) as [certificate].
   set (entry := arithmetic_worker_entry_candidate_in declarations (mkInd key 0)
     (mkInd (key.1,"[""Bool""]@0") 0) (arithmetic_worker_modcore_function (mkInd key 0)) false) in certificate.
   pose proof (arithmetic_mod_call_correct wfΣ hInj hHeads hNorm hComparison
     view found bview bfound entry function certificate (NatLit.to_N a) (NatLit.to_N b) eq_refl) as numeric.
   rewrite !NatLit.of_N_to_N in numeric.
   assert (computed_value : computed = NatLit.of_N
     (NatLit.to_N a mod NatLit.to_N b)%N).
   { pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as exact_value.
     cbn [NatLit.nat_op_eval NatLit.modulo] in exact_value |- *;
       now injection exact_value. }
   rewrite computed_value;destruct numeric as [numeric].
   apply sq;exists (arithmetic_call key (mod_source_function _ _ _ _ _ certificate) left right);split.
   + split.
     * eapply (arithmetic_call_typing view found);[exact (mod_function_typed _ _ _ _ _ certificate)|exact left_typed|exact right_typed].
     * rewrite arithmetic_call_erasure,(mod_function_erased _ _ _ _ _ certificate),left_erased,right_erased;reflexivity.
   + eapply conv_Trans;[constructor| |].
     * eapply (arithmetic_call_congruence wfΣ view found);[exact (mod_function_typed _ _ _ _ _ certificate)|exact left_converted|exact right_converted].
     * exact numeric.
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i a]|] [run_left rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[j b]|] [run_right rest2]];
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_same_family_spec i j);[subst j|].
   2:{ apply arithmetic_validation_return_inv in rest2;discriminate. }
   destruct template_boolean_literal_type as [boolean_type|] eqn:boolean_checked;
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_gcd_entry_candidate declarations i (arithmetic_worker_boolean_family i) function)
     as [entry|] eqn:candidate;[|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[checked|] [registered rest3]];
     [destruct checked|apply arithmetic_validation_return_inv in rest3;discriminate].
   destruct (NatLit.nat_op_checked NatLit.NatGcd a b)
     as [[computed|bit]|] eqn:calculated;
     apply arithmetic_validation_return_inv in rest3;try discriminate.
   injection rest3 as <- <-.
   destruct (ihl _ _ run_left) as [[left [[left_typed left_erased] left_converted]]].
   destruct (ihr _ _ run_right) as [[right [[right_typed right_erased] right_converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ left_converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked,registered.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_gcd_entry_check_sound wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found bview bfound entry registered) as [certificate].
   pose proof (arithmetic_gcd_entry_call_correct wfΣ hInj hHeads hNorm hComparison
     view found bview bfound entry certificate [] localenv_nil (NatLit.to_N a) (NatLit.to_N b)) as numeric.
   rewrite !NatLit.of_N_to_N in numeric.
   assert (computed_value : computed = NatLit.of_N
     (N.gcd (NatLit.to_N a) (NatLit.to_N b))).
   { pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as exact_value.
     cbn [NatLit.nat_op_eval NatLit.gcd] in exact_value |- *;
       now injection exact_value. }
   rewrite computed_value;destruct numeric as [numeric].
   apply sq;exists (arithmetic_call key (gcd_entry_source_function _ _ _ _ certificate) left right);split.
   + split.
     * eapply (arithmetic_call_typing view found);[exact (gcd_entry_function_typed _ _ _ _ certificate)|exact left_typed|exact right_typed].
     * rewrite arithmetic_call_erasure,(gcd_entry_function_erased _ _ _ _ certificate),(arithmetic_gcd_entry_candidate_function _ _ _ _ _ candidate),left_erased,right_erased;reflexivity.
   + eapply conv_Trans;[constructor| |].
     * eapply (arithmetic_call_congruence wfΣ view found);[exact (gcd_entry_function_typed _ _ _ _ certificate)|exact left_converted|exact right_converted].
     * exact numeric.
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i a]|] [run_left rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[j b]|] [run_right rest2]];
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_same_family_spec i j);[subst j|].
   2:{ apply arithmetic_validation_return_inv in rest2;discriminate. }
   destruct template_boolean_literal_type as [boolean_type|] eqn:boolean_checked;
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_bit_entry_candidate declarations i (arithmetic_worker_boolean_family i) operation function)
     as [entry|] eqn:candidate;[|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[checked|] [registered rest3]];
     [destruct checked|apply arithmetic_validation_return_inv in rest3;discriminate].
   destruct (NatLit.nat_op_checked (arithmetic_bit_native_operation operation) a b)
     as [[computed|bit]|] eqn:calculated;
     apply arithmetic_validation_return_inv in rest3;try discriminate.
   injection rest3 as <- <-.
   destruct (ihl _ _ run_left) as [[left [[left_typed left_erased] left_converted]]].
   destruct (ihr _ _ run_right) as [[right [[right_typed right_erased] right_converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ left_converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked,registered.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_bit_entry_check_sound wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found bview bfound entry registered) as [certificate].
   pose proof (arithmetic_bit_entry_call_correct wfΣ hInj hHeads hNorm hComparison
     view found bview bfound entry certificate [] localenv_nil (NatLit.to_N a) (NatLit.to_N b)) as numeric.
   rewrite (arithmetic_bit_entry_candidate_operation _ _ _ _ _ _ candidate), !NatLit.of_N_to_N in numeric.
   assert (computed_value : computed = NatLit.of_N
     (bit_result operation (NatLit.to_N a) (NatLit.to_N b))).
   { pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as exact_value.
     destruct operation;cbn [arithmetic_bit_native_operation NatLit.nat_op_eval NatLit.land NatLit.lor NatLit.lxor bit_result] in exact_value |- *;
       now injection exact_value. }
   rewrite computed_value;destruct numeric as [numeric].
   apply sq;exists (arithmetic_call key (bit_entry_source_function _ _ _ _ certificate) left right);split.
   + split.
     * eapply (arithmetic_call_typing view found);[exact (bit_entry_function_typed _ _ _ _ certificate)|exact left_typed|exact right_typed].
     * rewrite arithmetic_call_erasure,(bit_entry_function_erased _ _ _ _ certificate),(arithmetic_bit_entry_candidate_function _ _ _ _ _ _ candidate),left_erased,right_erased;reflexivity.
   + eapply conv_Trans;[constructor| |].
     * eapply (arithmetic_call_congruence wfΣ view found);[exact (bit_entry_function_typed _ _ _ _ certificate)|exact left_converted|exact right_converted].
     * exact numeric.
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i a]|] [run_left rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[j b]|] [run_right rest2]];
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_same_family_spec i j);[subst j|].
   2:{ apply arithmetic_validation_return_inv in rest2;discriminate. }
   destruct template_boolean_literal_type as [boolean_type|] eqn:boolean_checked;
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[checked|] [registered rest3]];
     [destruct checked|apply arithmetic_validation_return_inv in rest3;discriminate].
   destruct (NatLit.nat_op_checked NatLit.NatShiftRight a b)
     as [[computed|bit]|] eqn:calculated;
     apply arithmetic_validation_return_inv in rest3;try discriminate.
   injection rest3 as <- <-.
   destruct (ihl _ _ run_left) as [[left [[left_typed left_erased] left_converted]]].
   destruct (ihr _ _ run_right) as [[right [[right_typed right_erased] right_converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ left_converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked,registered.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].

   destruct (arithmetic_shift_right_validation_sound wfΣ hInj hHeads hNorm hComparison translated
     view found bview bfound valid_sort valid_instance sorts instances _ _ registered)
      as [[certificate [function_source [[typed_function erased_function] laws]]]].
   assert (division_correct : forall aa bb,
     ∥ convSpec0 typing Σ [] (arithmetic_call key (entry_source_function _ _ _ _ certificate)
       (tNat (mkInd key 0) aa) (tNat (mkInd key 0) bb))
       (tNat (mkInd key 0) (NatLit.div aa bb)) (literal_nat_type key) ∥).
   { intros aa bb.
     pose proof (arithmetic_worker_entry_call_correct wfΣ hInj hHeads hNorm hComparison view found
       bview bfound _ certificate [] (NatLit.to_N aa) (NatLit.to_N bb) localenv_nil) as correct.
     change (∥ convSpec0 typing Σ [] (arithmetic_call key (entry_source_function _ _ _ _ certificate)
       (tNat (mkInd key 0) (NatLit.of_N (NatLit.to_N aa)))
       (tNat (mkInd key 0) (NatLit.of_N (NatLit.to_N bb))))
       (tNat (mkInd key 0) (NatLit.div aa bb)) (literal_nat_type key) ∥) in correct.
     now rewrite !NatLit.of_N_to_N in correct. }
   destruct (arithmetic_shift_right_conversion wfΣ view found [] _ function_source localenv_nil
      (entry_function_typed _ _ _ _ certificate) division_correct
      (arithmetic_open_shift_right_instances wfΣ view found _ function_source
        (entry_function_typed _ _ _ _ certificate) typed_function laws [] localenv_nil) a b) as [numeric].
   pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as exact_value.
   cbn [NatLit.nat_op_eval] in exact_value;injection exact_value as ->.
   apply sq;exists (arithmetic_call key function_source left right);split.
   + split.
     * eapply (arithmetic_call_typing view found);eassumption.
     * rewrite arithmetic_call_erasure,erased_function,left_erased,right_erased;reflexivity.
   + eapply conv_Trans;[constructor| |].
     * eapply (arithmetic_call_congruence wfΣ view found);eassumption.
     * exact numeric.

 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i n]|] [run rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_same_family_spec family i) as [same|different];
     [subst i|apply arithmetic_validation_return_inv in rest;discriminate].
   apply arithmetic_validation_return_inv in rest. injection rest as <- <-.
   destruct (iho _ _ run) as [[source [[typed erased] converted]]].
   pose proof (conv_typing wfΣ _ _ _ _ converted).2 as number_typed.
   destruct (literal_typed_metadata Σ [] (tNat family n) (tInd family [] []) number_typed)
     as [md [[view found] index]].
   destruct family as [key index0];cbn in index;subst index0.
   pose proof (literal_rule_conversion wfΣ [] key md view (NatLit.succ n) localenv_nil found) as exposed.
   unfold nat_literal_view in exposed. rewrite NatLit.pred_view_succ in exposed.
   apply sq. exists (literal_nat_next key source). split.
   + split.
     * exact (literal_rule_next_typing wfΣ [] key md view source localenv_nil found typed).
     * change (Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 []) [trans source] =
         Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 []) [arithmetic_worker_expression_raw operand]).
       now rewrite erased.
   + eapply conv_Trans;[constructor| |].
     * exact (arithmetic_successor_congruence wfΣ view found [] _ _ converted).
     * exact (conv_Sym _ _ _ _ _ _ exposed).
Qed.
Lemma arithmetic_worker_evaluate_total expression :
 exists result,arithmetic_worker_evaluate declarations (template_universes Σ)
   valid_sort valid_instance expression ↦ result.
Proof.
 induction expression as [expression|body argument iha reference alternative ihalt raw|operand iho raw|function lhs ihl rhs ihr|body operand iho raw|quotient function lhs ihl rhs ihr|function lhs ihl rhs ihr|function lhs ihl rhs ihr|operation function lhs ihl rhs ihr|function lhs ihl rhs ihr|family operand iho].
 - exact (arithmetic_character_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances expression).
 - cbn [arithmetic_worker_evaluate TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.syntax_equal].
   try unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
   destruct iha as [[[i n]|] run_arg];[|exists None;now apply direct_bind_none].
   destruct ihalt as [[[j answer]|] run_alt].
   2:{exists None;eapply direct_bind_some;[exact run_arg|now apply direct_bind_none]. }
   destruct (arithmetic_same_family i j) eqn:family.
   2:{exists None;eapply direct_bind_some;[exact run_arg|].
      eapply direct_bind_some;[exact run_alt|];cbv beta iota zeta;
      rewrite family;apply hasdef_ret. }
   assert (same : i = j).
   { destruct (arithmetic_same_family_spec i j);[assumption|discriminate family]. }
   subst j.
   destruct (eqb_template_term (Ast.subst [arithmetic_worker_expression_raw argument] 0 body) raw &&
     eqb_template_term (Ast.subst [arithmetic_worker_expression_raw argument] 0 reference)
      (arithmetic_worker_expression_raw alternative)) eqn:chosen.
   2:{exists None;eapply direct_bind_some;[exact run_arg|].
      eapply direct_bind_some;[exact run_alt|];cbv beta iota zeta;
      rewrite arithmetic_same_family_refl;cbn;rewrite chosen;apply hasdef_ret. }
   destruct (arithmetic_worker_evaluate_sound argument i n run_arg) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i n) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   destruct (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison translated
      valid_sort valid_instance sorts instances view found
      [Ast.Env.vass arithmetic_raw_binder (Ast.tInd (mkInd key 0) [])] body reference)
      as [result run_eq].
   destruct result as [unit|].
   + eexists;eapply direct_bind_some;[exact run_arg|]. eapply direct_bind_some;[exact run_alt|].
     cbv beta iota zeta;rewrite arithmetic_same_family_refl;cbn;rewrite chosen.
     eapply direct_bind_some;[exact run_eq|apply hasdef_ret].
   + exists None;eapply direct_bind_some;[exact run_arg|]. eapply direct_bind_some;[exact run_alt|].
     cbv beta iota zeta;rewrite arithmetic_same_family_refl;cbn;rewrite chosen;now apply direct_bind_none.
 - cbn [arithmetic_worker_evaluate TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.syntax_equal].
   try unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
   destruct iho as [[[i n]|] run_operand];[|exists None;now apply direct_bind_none].
   destruct (arithmetic_worker_evaluate_sound operand i n run_operand) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i n) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   destruct (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found [] raw
     (arithmetic_worker_expression_raw operand)) as [checked run].
   destruct checked as [unit|].
   + eexists;eapply direct_bind_some;[exact run_operand|]. eapply direct_bind_some;[exact run|apply hasdef_ret].
   + exists None;eapply direct_bind_some;[exact run_operand|]. now apply direct_bind_none.
 - cbn [arithmetic_worker_evaluate TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.syntax_equal].
   try unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal. destruct ihl as [left_result runleft]. destruct left_result as [[ind a]|].
   2: { exists None. now apply direct_bind_none. }
   destruct ihr as [right_result runright]. destruct right_result as [[ind' b]|].
   2: { exists None. eapply direct_bind_some; [exact runleft|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec ind ind') as [same|different].
   2: { exists None. eapply direct_bind_some; [exact runleft|].
       eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. destruct (arithmetic_same_family_spec ind ind'); [contradiction|apply hasdef_ret]. }
   subst ind'.
   destruct (arithmetic_worker_evaluate_sound lhs ind a runleft) as [[t [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat ind a) (tInd ind [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct ind as [key member_index]; cbn in member; subst member_index.
   destruct (arithmetic_addition_frame_total wfΣ hInj hHeads hNorm hComparison
     translated view found valid_sort valid_instance sorts instances function) as [checked runchecked].
   destruct checked as [[]|].
   + eexists. eapply direct_bind_some; [exact runleft|].
     eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. rewrite arithmetic_same_family_refl.
     eapply direct_bind_some; [exact runchecked|apply hasdef_ret].
   + exists None. eapply direct_bind_some; [exact runleft|].
     eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. rewrite arithmetic_same_family_refl. now apply direct_bind_none.
 - cbn [arithmetic_worker_evaluate TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.syntax_equal].
   try unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
   destruct iho as [[[i n]|] run_operand];[|exists None;now apply direct_bind_none].
   destruct (N.ltb (NatLit.to_N n) 256 &&
     eqb_template_term (Ast.subst [arithmetic_worker_expression_raw operand] 0 body) raw) eqn:chosen.
   2:{ exists None;eapply direct_bind_some;[exact run_operand|];cbv beta iota zeta;rewrite chosen;apply hasdef_ret. }
   destruct (arithmetic_worker_evaluate_sound operand i n run_operand) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i n) (tInd i [] []) (conv_typing wfΣ _ _ _ _ converted).2)
     as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   destruct (arithmetic_numeral_term_check_correct wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found
     [vass arithmetic_binder Sort.type1 (literal_nat_type key)] body
     (arithmetic_context view found [] localenv_nil)) as [checked [run_body correctness]].
   destruct checked as [unit|].
   2:{ exists None;eapply direct_bind_some;[exact run_operand|];cbv beta iota zeta;rewrite chosen;now apply direct_bind_none. }
   destruct (arithmetic_checked_numeral_total wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances (mkInd key 0)
     (Ast.subst [Ast.tNat (mkInd key 0) n] 0 body) n) as [point run_point].
   destruct point as [unit'|].
   + eexists;eapply direct_bind_some;[exact run_operand|];cbv beta iota zeta;rewrite chosen.
     eapply direct_bind_some;[exact run_body|]. eapply direct_bind_some;[exact run_point|apply hasdef_ret].
   + exists None;eapply direct_bind_some;[exact run_operand|];cbv beta iota zeta;rewrite chosen.
     eapply direct_bind_some;[exact run_body|]. now apply direct_bind_none.
 - cbn [arithmetic_worker_evaluate TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.syntax_equal].
   try unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
   destruct ihl as [[[i a]|] run_left];
     [|exists None;now apply direct_bind_none].
   destruct ihr as [[[j b]|] run_right].
   2:{ exists None;eapply direct_bind_some;[exact run_left|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec i j) as [same|different].
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;destruct (arithmetic_same_family_spec i j);[congruence|apply hasdef_ret]. }
   subst j.
   destruct (template_boolean_literal_type declarations (arithmetic_worker_boolean_family i))
     as [boolean_type|] eqn:boolean_checked.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl,boolean_checked;apply hasdef_ret. }
   destruct (arithmetic_worker_evaluate_sound lhs i a run_left) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_worker_entry_check_total wfΣ hInj hHeads hNorm hComparison translated
     view found bview bfound valid_sort valid_instance sorts instances
      (arithmetic_worker_entry_candidate_in declarations (mkInd key 0) (arithmetic_worker_boolean_family (mkInd key 0)) function quotient))
     as [result registered].
   exists (match result with
     | None => None
     | Some _ => match NatLit.nat_op_checked (if quotient then NatLit.NatDiv else NatLit.NatMod) a b with
       | Some (NatLit.RNat value) => Some (mkInd key 0,value) | _ => None end end).
   eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
   cbv beta iota zeta;rewrite arithmetic_same_family_refl.
   unfold arithmetic_worker_boolean_family;rewrite boolean_checked.
   destruct result as [checked|];[|now apply direct_bind_none].
   eapply direct_bind_some;[exact registered|].
   destruct NatLit.nat_op_checked as [[value|bit]|];apply hasdef_ret.
 - cbn [arithmetic_worker_evaluate TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.syntax_equal].
   try unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
   destruct ihl as [[[i a]|] run_left];
     [|exists None;now apply direct_bind_none].
   destruct ihr as [[[j b]|] run_right].
   2:{ exists None;eapply direct_bind_some;[exact run_left|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec i j) as [same|different].
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;destruct (arithmetic_same_family_spec i j);[congruence|apply hasdef_ret]. }
   subst j.
   destruct (template_boolean_literal_type declarations (arithmetic_worker_boolean_family i))
     as [boolean_type|] eqn:boolean_checked.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl,boolean_checked;apply hasdef_ret. }
   destruct (arithmetic_worker_evaluate_sound lhs i a run_left) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_mod_check_total wfΣ hInj hHeads hNorm hComparison translated
     view found bview bfound valid_sort valid_instance sorts instances
      (arithmetic_worker_entry_candidate_in declarations (mkInd key 0) (arithmetic_worker_boolean_family (mkInd key 0))
        (arithmetic_worker_modcore_function (mkInd key 0)) false) function)
     as [result registered].
   exists (match result with
     | None => None
     | Some _ => match NatLit.nat_op_checked NatLit.NatMod a b with
       | Some (NatLit.RNat value) => Some (mkInd key 0,value) | _ => None end end).
   eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
   cbv beta iota zeta;rewrite arithmetic_same_family_refl.
   unfold arithmetic_worker_boolean_family;rewrite boolean_checked.
   destruct result as [checked|];[|now apply direct_bind_none].
   eapply direct_bind_some;[exact registered|].
   destruct NatLit.nat_op_checked as [[value|bit]|];apply hasdef_ret.
 - cbn [arithmetic_worker_evaluate TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.syntax_equal].
   try unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
   destruct ihl as [[[i a]|] run_left];
     [|exists None;now apply direct_bind_none].
   destruct ihr as [[[j b]|] run_right].
   2:{ exists None;eapply direct_bind_some;[exact run_left|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec i j) as [same|different].
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;destruct (arithmetic_same_family_spec i j);[congruence|apply hasdef_ret]. }
   subst j.
   destruct (template_boolean_literal_type declarations (arithmetic_worker_boolean_family i))
     as [boolean_type|] eqn:boolean_checked.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl,boolean_checked;apply hasdef_ret. }
   destruct (arithmetic_worker_evaluate_sound lhs i a run_left) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_gcd_entry_candidate declarations (mkInd key 0)
      (arithmetic_worker_boolean_family (mkInd key 0)) function) as [entry|] eqn:candidate.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl.
       unfold arithmetic_worker_boolean_family in candidate |- *;rewrite boolean_checked,candidate;apply hasdef_ret. }
   destruct (arithmetic_gcd_entry_check_total wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found bview bfound entry) as [result registered].
   exists (match result with
     | None => None
     | Some _ => match NatLit.nat_op_checked NatLit.NatGcd a b with
       | Some (NatLit.RNat value) => Some (mkInd key 0,value) | _ => None end end).
   eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
   cbv beta iota zeta;rewrite arithmetic_same_family_refl.
   unfold arithmetic_worker_boolean_family in candidate |- *;rewrite boolean_checked,candidate.
   destruct result as [checked|];[|now apply direct_bind_none].
   eapply direct_bind_some;[exact registered|].
   destruct NatLit.nat_op_checked as [[value|bit]|];apply hasdef_ret.
 - cbn [arithmetic_worker_evaluate TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.syntax_equal].
   try unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
   destruct ihl as [[[i a]|] run_left];
     [|exists None;now apply direct_bind_none].
   destruct ihr as [[[j b]|] run_right].
   2:{ exists None;eapply direct_bind_some;[exact run_left|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec i j) as [same|different].
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;destruct (arithmetic_same_family_spec i j);[congruence|apply hasdef_ret]. }
   subst j.
   destruct (template_boolean_literal_type declarations (arithmetic_worker_boolean_family i))
     as [boolean_type|] eqn:boolean_checked.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl,boolean_checked;apply hasdef_ret. }
   destruct (arithmetic_worker_evaluate_sound lhs i a run_left) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_bit_entry_candidate declarations (mkInd key 0)
      (arithmetic_worker_boolean_family (mkInd key 0)) operation function) as [entry|] eqn:candidate.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl.
       unfold arithmetic_worker_boolean_family in candidate |- *;rewrite boolean_checked,candidate;apply hasdef_ret. }
   destruct (arithmetic_bit_entry_check_total wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found bview bfound entry) as [result registered].
   exists (match result with
     | None => None
     | Some _ => match NatLit.nat_op_checked (arithmetic_bit_native_operation operation) a b with
       | Some (NatLit.RNat value) => Some (mkInd key 0,value) | _ => None end end).
   eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
   cbv beta iota zeta;rewrite arithmetic_same_family_refl.
   unfold arithmetic_worker_boolean_family in candidate |- *;rewrite boolean_checked,candidate.
   destruct result as [checked|];[|now apply direct_bind_none].
   eapply direct_bind_some;[exact registered|].
   destruct NatLit.nat_op_checked as [[value|bit]|];apply hasdef_ret.
 - cbn [arithmetic_worker_evaluate TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.syntax_equal].
   try unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
   destruct ihl as [[[i a]|] run_left];
     [|exists None;now apply direct_bind_none].
   destruct ihr as [[[j b]|] run_right].
   2:{ exists None;eapply direct_bind_some;[exact run_left|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec i j) as [same|different].
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;destruct (arithmetic_same_family_spec i j);[congruence|apply hasdef_ret]. }
   subst j.
   destruct (template_boolean_literal_type declarations (arithmetic_worker_boolean_family i))
     as [boolean_type|] eqn:boolean_checked.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl,boolean_checked;apply hasdef_ret. }
   destruct (arithmetic_worker_evaluate_sound lhs i a run_left) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].

   destruct (arithmetic_shift_right_validation_total wfΣ hInj hHeads hNorm hComparison translated
     view found bview bfound valid_sort valid_instance sorts instances
      (arithmetic_worker_division_function (mkInd key 0)) function) as [result registered].
   exists (match result with None => None | Some _ =>
     match NatLit.nat_op_checked NatLit.NatShiftRight a b with
       | Some (NatLit.RNat value) => Some (mkInd key 0,value) | _ => None end end).
   eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
   cbv beta iota zeta;rewrite arithmetic_same_family_refl.
   unfold arithmetic_worker_boolean_family;rewrite boolean_checked.
   destruct result as [checked|];[|now apply direct_bind_none].
   eapply direct_bind_some;[exact registered|].
   destruct NatLit.nat_op_checked as [[value|bit]|];apply hasdef_ret.

 - destruct iho as [result observed]. destruct result as [[family' n]|].
   + exists (if arithmetic_same_family family family' then Some (family,NatLit.succ n) else None).
     unfold direct_bind;eapply direct_bind_some;[exact observed|apply hasdef_ret].
   + exists None. unfold direct_bind;now apply direct_bind_none.
Qed.
Lemma arithmetic_worker_value_in_context expression ind value :
 arithmetic_worker_value_correct expression ind value -> forall Γ,wf_local Σ Γ ->
 ∥ ∑ source, ((Σ ⨾ Γ ⊢ source : tInd ind [] []) *
   (trans source = arithmetic_worker_expression_raw expression)) *
   (Σ ⨾ Γ ⊢ source ≡ tNat ind value : tInd ind [] []) ∥.
Proof.
 intros [[source [[typed erased] converted]]] Γ local.
 pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
 assert (extended : wf_local Σ ([] ,,, Γ)) by (rewrite app_context_nil_l;exact local).
 pose proof (weakening (gcc := gcc) Σ [] Γ source (tInd ind [] []) wfΣ extended typed) as typed_here.
 rewrite app_context_nil_l,(lift_closed _ 0 source closed) in typed_here.
 cbn [lift0 lift] in typed_here.
 pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := []) (Γ' := []) (Γ'' := Γ)
    extended eq_refl converted) as converted_here.
 rewrite !app_context_nil_l in converted_here;cbn [app_context] in converted_here.
 rewrite (lift_closed _ 0 source closed) in converted_here;cbn [lift0 lift map] in converted_here.
 apply sq;exists source;exact ((typed_here,erased),converted_here).
Qed.
End Soundness.
