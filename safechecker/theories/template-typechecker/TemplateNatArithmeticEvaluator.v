From MetaRocq.SafeChecker Require Import TemplateNatAdditionFrameValidation.
From MetaRocq.SafeChecker Require Import TemplateConversion.
(* Distributed under the terms of the MIT license. *)
(** Reification is structural in the input syntax. Operation-name hints only
    choose a law validator; they never authorize computation by themselves. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Ast.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateNatCheckedNumeral TemplateNatArithmeticValidation TemplateNatMultiplicationValidation TemplateNatPowerValidation TemplateNatPredecessorValidation TemplateNatSubtractionValidation TemplateNatShiftLeftValidation TemplateDirectCheck.
From Partial Require Import Partial Util.

Inductive arithmetic_expression :=
| arithmetic_literal (ind : inductive) (value : NatLit.natlit)
| arithmetic_checked_literal (ind : inductive) (value : NatLit.natlit) (raw : Ast.term)
| arithmetic_size_literal (raw : Ast.term)
| arithmetic_addition (function : Ast.term) (lhs rhs : arithmetic_expression)
| arithmetic_multiplication (function : Ast.term) (lhs rhs : arithmetic_expression)
| arithmetic_power (function : Ast.term) (lhs rhs : arithmetic_expression)
| arithmetic_subtraction (function : Ast.term) (lhs rhs : arithmetic_expression)
| arithmetic_shift_left (function : Ast.term) (lhs rhs : arithmetic_expression).
Fixpoint arithmetic_expression_raw expression : Ast.term :=
 match expression with
 | arithmetic_literal ind value => Ast.tNat ind value
 | arithmetic_checked_literal _ _ raw => raw
 | arithmetic_size_literal raw => raw
 | arithmetic_addition function lhs rhs | arithmetic_multiplication function lhs rhs | arithmetic_power function lhs rhs | arithmetic_subtraction function lhs rhs | arithmetic_shift_left function lhs rhs =>
   arithmetic_raw_call function (arithmetic_expression_raw lhs) (arithmetic_expression_raw rhs)
 end.
Definition arithmetic_addition_hint function : bool :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ =>
   String.prefix "Nat.add@" key.2 || String.prefix "HAdd.hAdd@" key.2 ||
   String.prefix "Add.add@" key.2 || eqb key.2 "Nat.add" ||
   String.prefix "[""Nat"",""add""]@" key.2 ||
   String.prefix "[""HAdd"",""hAdd""]@" key.2 ||
   String.prefix "[""Add"",""add""]@" key.2
 | _ => false
 end.
Definition arithmetic_multiplication_hint function : bool :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ =>
   String.prefix "Nat.mul@" key.2 || eqb key.2 "Nat.mul" ||
   String.prefix "HMul.hMul@" key.2 || String.prefix "Mul.mul@" key.2 ||
   String.prefix "[""Nat"",""mul""]@" key.2 ||
   String.prefix "[""HMul"",""hMul""]@" key.2 ||
   String.prefix "[""Mul"",""mul""]@" key.2
 | _ => false
 end.
Definition arithmetic_power_hint function : bool :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ =>
   String.prefix "Nat.pow@" key.2 || eqb key.2 "Nat.pow" ||
   String.prefix "HPow.hPow@" key.2 || String.prefix "Pow.pow@" key.2 ||
   String.prefix "[""Nat"",""pow""]@" key.2 ||
   String.prefix "[""HPow"",""hPow""]@" key.2 ||
   String.prefix "[""Pow"",""pow""]@" key.2
 | _ => false
 end.
Definition arithmetic_subtraction_hint function : bool :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ =>
   String.prefix "Nat.sub@" key.2 || eqb key.2 "Nat.sub" ||
   String.prefix "HSub.hSub@" key.2 || String.prefix "Sub.sub@" key.2 ||
   String.prefix "[""Nat"",""sub""]@" key.2 ||
   String.prefix "[""HSub"",""hSub""]@" key.2 ||
   String.prefix "[""Sub"",""sub""]@" key.2
 | _ => false
 end.
Definition arithmetic_shift_left_hint function : bool :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ => String.prefix "Nat.shiftLeft@" key.2 || eqb key.2 "Nat.shiftLeft" ||
   String.prefix "HShiftLeft.hShiftLeft@" key.2 || String.prefix "ShiftLeft.shiftLeft@" key.2 ||
   String.prefix "[""Nat"",""shiftLeft""]@" key.2 ||
   String.prefix "[""HShiftLeft"",""hShiftLeft""]@" key.2 ||
   String.prefix "[""ShiftLeft"",""shiftLeft""]@" key.2
 | _ => false end.

(** A name is only a dependency candidate. Its type and open equations are
    independently checked before using it as addition. *)
Fixpoint arithmetic_addition_dependency_reference (declarations : Ast.Env.global_declarations) : option Ast.term :=
 match declarations with
 | [] => None
 | (key,Ast.Env.ConstantDecl _) :: rest =>
   if String.prefix "Nat.add@" key.2 || eqb key.2 "Nat.add" ||
      String.prefix "[""Nat"",""add""]@" key.2
   then Some (Ast.tConst key []) else arithmetic_addition_dependency_reference rest
 | _ :: rest => arithmetic_addition_dependency_reference rest
 end.
Fixpoint arithmetic_multiplication_dependency_reference (declarations : Ast.Env.global_declarations) : option Ast.term :=
 match declarations with
 | [] => None
 | (key,Ast.Env.ConstantDecl _) :: rest =>
   if String.prefix "Nat.mul@" key.2 || eqb key.2 "Nat.mul" ||
      String.prefix "[""Nat"",""mul""]@" key.2
   then Some (Ast.tConst key []) else arithmetic_multiplication_dependency_reference rest
 | _ :: rest => arithmetic_multiplication_dependency_reference rest
 end.
Fixpoint arithmetic_predecessor_dependency_reference (declarations : Ast.Env.global_declarations) : option Ast.term :=
 match declarations with
 | [] => None
 | (key,Ast.Env.ConstantDecl _) :: rest =>
   if String.prefix "Nat.pred@" key.2 || eqb key.2 "Nat.pred" ||
      String.prefix "[""Nat"",""pred""]@" key.2
   then Some (Ast.tConst key []) else arithmetic_predecessor_dependency_reference rest
 | _ :: rest => arithmetic_predecessor_dependency_reference rest
 end.

(** Validation may consult these candidates many times for the same
    environment. Each sharing hook is tied to one scan and its exact
    result, including absence. Type and equation checks still run. *)
Definition arithmetic_addition_dependency_shared
  (declarations : Ast.Env.global_declarations)
  (compute : unit -> option Ast.term)
  (_ : forall u, compute u = arithmetic_addition_dependency_reference declarations) :=
  compute tt.
Definition arithmetic_addition_dependency declarations :=
  arithmetic_addition_dependency_shared declarations
    (fun _ => arithmetic_addition_dependency_reference declarations) (fun _ => eq_refl).

Definition arithmetic_multiplication_dependency_shared
  (declarations : Ast.Env.global_declarations)
  (compute : unit -> option Ast.term)
  (_ : forall u, compute u = arithmetic_multiplication_dependency_reference declarations) :=
  compute tt.
Definition arithmetic_multiplication_dependency declarations :=
  arithmetic_multiplication_dependency_shared declarations
    (fun _ => arithmetic_multiplication_dependency_reference declarations) (fun _ => eq_refl).

Definition arithmetic_predecessor_dependency_shared
  (declarations : Ast.Env.global_declarations)
  (compute : unit -> option Ast.term)
  (_ : forall u, compute u = arithmetic_predecessor_dependency_reference declarations) :=
  compute tt.
Definition arithmetic_predecessor_dependency declarations :=
  arithmetic_predecessor_dependency_shared declarations
    (fun _ => arithmetic_predecessor_dependency_reference declarations) (fun _ => eq_refl).

Definition arithmetic_numeral_hint function :=
 match function with
 | Ast.tConst key _ => String.prefix "OfNat.ofNat@" key.2 ||
   String.prefix "[""OfNat"",""ofNat""]@" key.2
 | _ => false end.
Fixpoint arithmetic_scalar_numeral raw : option (inductive * NatLit.natlit) :=
 match raw with
 | Ast.tNat ind value => Some (ind,value)
 | Ast.tConstruct ind 0 [] => Some (ind,NatLit.of_N 0%N)
 | Ast.tApp (Ast.tConstruct ind 1 []) [value] =>
   match arithmetic_scalar_numeral value with
   | Some (other,n) => if eqb ind other then Some (ind,NatLit.succ n) else None
   | None => None end
 | Ast.tApp function [_;Ast.tNat ind value;_] =>
   if arithmetic_numeral_hint function then Some (ind,value) else None
 | _ => None end.
(** Follow transparent data aliases in declaration order. This only proposes
    a compact value; [arithmetic_checked_numeral] checks the original constant's
    actual Nat type and conversion. Proof constants remain opaque. *)
Fixpoint arithmetic_numeral_alias_body declarations raw :=
 match raw, declarations with
 | Ast.tConst key u, (name,Ast.Env.ConstantDecl cb)::tail =>
   let next := if eqb key name then
     match cb.(Ast.Env.cst_relevance), cb.(Ast.Env.cst_body) with
     | Relevant,Some body => subst_instance u body
     | _,_ => raw end else raw in
   arithmetic_numeral_alias_body tail next
 | Ast.tConst _ _, _::tail => arithmetic_numeral_alias_body tail raw
 | _,_ => raw end.
Fixpoint arithmetic_byte_constant (raw : Ast.term) : option kername :=
 match raw with
 | Ast.tProj _ value => arithmetic_byte_constant value
 | Ast.tApp (Ast.tConst function_key _) arguments =>
   if existsb (fun prefix => String.prefix prefix function_key.2)
     ["[""Char"",""toNat""]@";"[""Char"",""val""]@";"[""UInt32"",""toNat""]@";
      "[""BitVec"",""toNat""]@";"[""Fin"",""val""]@"] then
     match find (fun candidate => match candidate with Some _ => true | None => false end)
       (List.rev (map arithmetic_byte_constant arguments)) with
     | Some candidate => candidate | None => None end
   else None
 | Ast.tConst key _ => match fst key with
   | MPfile [module] => if String.eqb module "LeanDirectStringBytes" ||
       String.eqb module "LeanDirectStringChars" then Some key else None
   | _ => None end
 | _ => None end.
Definition arithmetic_byte_constant_value declarations key :=
 match template_lookup declarations key with
 | Some (Ast.Env.ConstantDecl cb) => match cb.(Ast.Env.cst_body) with
   | Some (Ast.tApp _ [Ast.tApp _ [_;Ast.tApp _ [_;Ast.tNat ind n;_]]]) => Some (ind,n)
   | Some (Ast.tApp _ [Ast.tNat ind n;_]) => Some (ind,n)
   | _ => None end
 | _ => None end.

(** These observations only propose values. In particular, the monomial
    decoder does not establish the semantics of the named function or its
    constructors: [arithmetic_checked_numeral] checks the original term. *)
Definition arithmetic_monomial_code_hint (key : kername) :=
 String.prefix "[""Lean"",""Grind"",""CommRing"",""Mon"",""code_k""]@" key.2.
Definition arithmetic_candidate_binary operation lhs rhs :=
 match NatLit.nat_op_checked operation lhs rhs with
 | Some (NatLit.RNat value) => Some value | _ => None end.
Fixpoint arithmetic_monomial_code_candidate ind base raw : option NatLit.natlit :=
 match raw with
 | Ast.tConstruct _ 0 [] => Some (NatLit.of_N 0%N)
 | Ast.tApp (Ast.tConstruct _ 1 [])
     [Ast.tApp (Ast.tConstruct _ 0 []) [variable;power];tail] =>
   match arithmetic_scalar_numeral variable, arithmetic_scalar_numeral power,
     arithmetic_monomial_code_candidate ind base tail with
   | Some (i,x),Some (j,k),Some rest =>
     if eqb ind i && eqb ind j then
       match arithmetic_candidate_binary NatLit.NatPow base x with
       | Some value => match arithmetic_candidate_binary NatLit.NatMul k value with
         | Some value => arithmetic_candidate_binary NatLit.NatAdd value rest
         | None => None end
       | None => None end
     else None
   | _,_,_ => None end
 | _ => None end.
(** Read-only value proposals. Every result is checked against the original
    Nat term by the existing numeral checker; hints establish no equations. *)
Definition arithmetic_scalar_head_hint part (key : kername) :=
 String.prefix part key.2.
Fixpoint arithmetic_integer_magnitude_candidate
 (scalar : Ast.term -> option (inductive * NatLit.natlit)) raw :=
 match raw with
 | Ast.tApp (Ast.tConstruct _ 0 []) [n] => scalar n
 | Ast.tApp (Ast.tConstruct _ 1 []) [n] =>
   match scalar n with Some (ind,n) =>
    option_map (fun value => (ind,value))
     (arithmetic_candidate_binary NatLit.NatAdd n (NatLit.of_N 1%N))
   | None => None end
 | Ast.tApp (Ast.tConst key _) arguments =>
   match arguments with
   | [_;n;_] => if arithmetic_numeral_hint (Ast.tConst key []) then scalar n
     else if arithmetic_scalar_head_hint "[""Neg"",""neg""]@" key
     then arithmetic_integer_magnitude_candidate scalar n else None
   | [value;exponent] =>
     if arithmetic_scalar_head_hint "[""Int"",""pow_k""]@" key then
      match arithmetic_integer_magnitude_candidate scalar value, scalar exponent with
      | Some (ind,value),Some (_,n) => option_map (fun value => (ind,value))
          (arithmetic_candidate_binary NatLit.NatPow value n)
      | _,_ => None end
     else None
   | _ => None end
 | _ => None end.
Fixpoint arithmetic_monomial_degree_candidate variable raw :=
 match raw with
 | Ast.tConstruct _ 0 [] => Some (NatLit.of_N 0%N)
 | Ast.tApp (Ast.tConstruct _ 1 [])
     [Ast.tApp (Ast.tConstruct _ 0 []) [x;k];tail] =>
   match arithmetic_scalar_numeral x, arithmetic_scalar_numeral k with
   | Some (_,x),Some (_,k) => if NatLit.eqb x variable then Some k
      else arithmetic_monomial_degree_candidate variable tail
   | _,_ => None end
 | _ => None end.
(** Observe wrapper syntax without reducing either its body or its arguments.
    Keeping argument observations separate also avoids evaluating proof terms. *)
Fixpoint arithmetic_candidate_projection observations body arguments :=
 match arguments with
 | [] => match body with
   | Ast.tRel index => match nth_error observations index with
     | Some value => value | None => None end
   | _ => arithmetic_scalar_numeral body end
 | argument :: tail => match body with
   | Ast.tLambda _ _ body =>
     arithmetic_candidate_projection (argument :: observations) body tail
   | _ => None end
 end.
(** The selected field only nominates a value. Numeral checking validates
    the type and conversion of the original projection application. *)
Definition arithmetic_constructor_field (p : projection) raw :=
 match raw with
 | Ast.tApp (Ast.tConstruct ind 0 _) arguments =>
   if eqb ind p.(proj_ind) then
     match nth_error arguments (p.(proj_npars) + p.(proj_arg)) with
     | Some field => arithmetic_scalar_numeral field
     | None => None end
   else None
 | _ => None
 end.

Fixpoint arithmetic_computed_scalar_candidate declarations raw : option (inductive * NatLit.natlit) :=
 match arithmetic_scalar_numeral raw with
 | Some value => Some value
 | None => match raw with
 | Ast.tApp (Ast.tConst key instance) arguments =>
   if arithmetic_scalar_head_hint "[""Int"",""natAbs_k""]@" key ||
      arithmetic_scalar_head_hint "[""Int"",""natAbs""]@" key then
    match arguments with
    | [value] => arithmetic_integer_magnitude_candidate
        (arithmetic_computed_scalar_candidate declarations) value
    | _ => None end
   else if arithmetic_scalar_head_hint "[""Lean"",""Grind"",""CommRing"",""Mon"",""degreeOf_k""]@" key then
    match arguments with
    | [monomial;variable] => match arithmetic_scalar_numeral variable with
      | Some (ind,n) => option_map (fun value => (ind,value))
          (arithmetic_monomial_degree_candidate n monomial)
      | None => None end
    | _ => None end
   else if arithmetic_monomial_code_hint key then
     match arguments with
     | [base;monomial] => match arithmetic_scalar_numeral base with
       | Some (ind,value) => match arithmetic_monomial_code_candidate ind value monomial with
         | Some code => Some (ind,code) | None => None end
       | None => None end
     | _ => None end
   else match template_lookup declarations key with
   | Some (Ast.Env.ConstantDecl cb) => match cb.(Ast.Env.cst_relevance),cb.(Ast.Env.cst_body) with
     | Relevant,Some body =>
       match body, arguments with
       | Ast.tLambda _ _ (Ast.tProj p (Ast.tRel 0)), [arg] =>
         arithmetic_constructor_field p arg
       | _, _ => arithmetic_candidate_projection [] body
           (map (arithmetic_computed_scalar_candidate declarations) arguments)
       end
     | _,_ => None end
   | _ => None end
 | _ => None end
 end.

Definition arithmetic_size_candidate_reference declarations raw :=
 match arithmetic_byte_constant raw with
 | Some key => arithmetic_byte_constant_value declarations key
 | None => match raw with
 | Ast.tConst key u =>
   match template_lookup declarations key with
   | Some (Ast.Env.ConstantDecl cb) =>
     match cb.(Ast.Env.cst_relevance), cb.(Ast.Env.cst_body) with
     | Relevant, Some body =>
       match arithmetic_numeral_alias_body declarations (subst_instance u body) with
       | Ast.tNat ind n => Some (ind,n)
       | Ast.tApp f [_;Ast.tNat ind n;_] =>
         if arithmetic_numeral_hint f then Some (ind,n) else None
       | _ => None end
     | _, _ => None end
   | _ => None end
 | _ => arithmetic_computed_scalar_candidate declarations raw end end.

(** Share only an observation of this exact reference function. Runtime keys
    include the immutable declaration prefix and the constant's instance.
    This proposes a value, never the typing/conversion certificate. *)
(** New application observations must produce a candidate before they can
    change native selection. Legacy scalar aliases retain their earlier path. *)
Fixpoint arithmetic_scalar_candidates_ready declarations expression :=
 match expression with
 | arithmetic_literal _ _ | arithmetic_checked_literal _ _ _ => true
 | arithmetic_size_literal (Ast.tConst _ _) => true
 | arithmetic_size_literal raw =>
   match arithmetic_byte_constant raw with
   | Some _ => true
   | None => match arithmetic_computed_scalar_candidate declarations raw with
     | Some (ind,_) => match template_nat_literal_type declarations ind with
       | Some _ => true | None => false end
     | None => false end
   end
 | arithmetic_addition _ a b | arithmetic_multiplication _ a b
 | arithmetic_power _ a b | arithmetic_subtraction _ a b
 | arithmetic_shift_left _ a b =>
   arithmetic_scalar_candidates_ready declarations a && arithmetic_scalar_candidates_ready declarations b
 end.

Definition arithmetic_size_candidate_shared
  (declarations : Ast.Env.global_declarations) (raw : Ast.term)
  (compute : unit -> option (inductive * NatLit.natlit))
  (_ : forall u, compute u = arithmetic_size_candidate_reference declarations raw) :=
  compute tt.
Definition arithmetic_size_candidate declarations raw :=
  arithmetic_size_candidate_shared declarations raw
    (fun _ => arithmetic_size_candidate_reference declarations raw) (fun _ => eq_refl).
Lemma arithmetic_size_candidate_exact declarations raw :
  arithmetic_size_candidate declarations raw =
  arithmetic_size_candidate_reference declarations raw.
Proof. reflexivity. Qed.

(** Projection candidates are independently checked as Nat and against the
    proposed literal. In particular, the character constructor name is advisory. *)
Definition arithmetic_scalar_constructor_hint (key : kername) :=
 String.prefix "[""Char"",""ofNatAux""]@" (snd key).
Definition arithmetic_scalar_projection_hint (key : kername) :=
 existsb (fun prefix => String.prefix prefix (snd key))
 ["[""UInt32"",""toNat""]@";"[""BitVec"",""toNat""]@";
  "[""Char"",""val""]@";"[""Fin"",""val""]@"].
Fixpoint arithmetic_scalar_candidate (raw : Ast.term) : option (inductive * NatLit.natlit) :=
 match raw with
 | Ast.tProj _ value => arithmetic_scalar_candidate value
 | Ast.tConstruct ind 0 [] => Some (ind,NatLit.of_N 0%N)
 | Ast.tApp (Ast.tConstruct ind 1 []) [value] =>
   (* [Nat.decLt] compares [S n] with its bound. Keep this compact
      candidate visible to the checked Boolean evaluator; inference and
      frozen conversion below still validate the actual constructor. *)
   match arithmetic_scalar_numeral value with
   | Some (other,n) => if eqb ind other then Some (ind,NatLit.succ n) else None
   | None => None end
 | Ast.tApp (Ast.tConst key _) arguments =>
   if arithmetic_scalar_constructor_hint key then
     match arguments with [value;_] => arithmetic_scalar_numeral value | _ => None end
   else if arithmetic_scalar_projection_hint key then
     match find (fun candidate => match candidate with Some _ => true | None => false end)
       (List.rev (map arithmetic_scalar_candidate arguments)) with
     | Some candidate => candidate | None => None end
   else None
 | _ => None end.

Fixpoint arithmetic_parse_operand_mode (candidate : Ast.term -> option (inductive * NatLit.natlit))
 (operand : bool) (raw : Ast.term) {struct raw} : option arithmetic_expression :=
 match arithmetic_byte_constant raw with
 | Some _ => Some (arithmetic_size_literal raw)
 | None => match candidate raw with
 | Some (ind,value) => Some (arithmetic_checked_literal ind value raw)
 | None => match raw with
 | Ast.tNat ind value => Some (arithmetic_literal ind value)
 (** A transparent numeral alias need not have a distinguished name. This is
     only a candidate: its actual relevant body, Nat type and conversion to
     the compact numeral are checked by [arithmetic_checked_numeral]. *)
 | Ast.tConst _ _ => Some (arithmetic_size_literal raw)
 | Ast.tApp function args =>
   if arithmetic_numeral_hint function then
     match args with
     | [_;Ast.tNat ind value;_] => Some (arithmetic_checked_literal ind value raw)
     | _ => None end
   else if arithmetic_addition_hint function || arithmetic_multiplication_hint function ||
      arithmetic_power_hint function || arithmetic_subtraction_hint function || arithmetic_shift_left_hint function then
   let arguments := map (fun arg => (arg,arithmetic_parse_operand_mode candidate true arg)) args in
   match rev arguments with
   | (_,Some rhs) :: (_,Some lhs) :: parameters =>
     let prefix := Ast.mkApps function (map fst (rev parameters)) in
     if arithmetic_addition_hint prefix then
       Some (arithmetic_addition prefix lhs rhs)
     else if arithmetic_multiplication_hint prefix then Some (arithmetic_multiplication prefix lhs rhs)
     else if arithmetic_power_hint prefix then Some (arithmetic_power prefix lhs rhs)
     else if arithmetic_subtraction_hint prefix then Some (arithmetic_subtraction prefix lhs rhs)
     else if arithmetic_shift_left_hint prefix then Some (arithmetic_shift_left prefix lhs rhs) else None
   | _ => None
   end else if operand && Ast.closedn 0 raw then Some (arithmetic_size_literal raw) else None
 | _ => None
 end end end.

(** Unknown scalar applications are operands, not replacement recipes for
    division, bitwise operations or other independently checked worker heads. *)
Definition arithmetic_parse_with candidate := arithmetic_parse_operand_mode candidate false.
Definition arithmetic_parse := arithmetic_parse_with arithmetic_scalar_candidate.
Definition arithmetic_reify raw :=
 match arithmetic_parse raw with
 | Some expression =>
   if eqb_template_term (arithmetic_expression_raw expression) raw then Some expression else None
 | None => None
 end.
Lemma arithmetic_reify_exact raw expression :
 arithmetic_reify raw = Some expression -> arithmetic_expression_raw expression = raw.
Proof.
 unfold arithmetic_reify. destruct arithmetic_parse; [|discriminate].
 destruct eqb_template_term eqn:same; [|discriminate].
 intros [= <-]. destruct (eqb_template_term_spec (arithmetic_expression_raw a) raw) as [equal|different]; [exact equal|discriminate same].
Qed.

Definition arithmetic_same_family (i j : inductive) := @ReflectEq.eqb _ reflect_eq_inductive i j.
Lemma arithmetic_same_family_spec i j : reflectProp (i = j) (arithmetic_same_family i j).
Proof. exact (@eqb_spec _ reflect_eq_inductive i j). Qed.
Lemma arithmetic_same_family_refl i : arithmetic_same_family i i = true.
Proof. exact (@eqb_refl _ reflect_eq_inductive i). Qed.

Fixpoint arithmetic_evaluate_with declarations universes valid_sort valid_instance (numeral_check : inductive -> Ast.term -> NatLit.natlit -> partial (option unit)) expression :
 partial (option (inductive * NatLit.natlit)) :=
 match expression with
 | arithmetic_literal ind value =>
   p_ret (match template_nat_literal_type declarations ind with
    | Some _ => Some (ind,value) | None => None end)
 | arithmetic_checked_literal ind value raw =>
   direct_bind (numeral_check ind raw value)
     (fun _ => p_ret (Some (ind,value)))
 | arithmetic_size_literal raw =>
   match arithmetic_size_candidate declarations raw with
   | Some (ind,n) => direct_bind
     (numeral_check ind raw n)
     (fun _ => p_ret (Some (ind,n)))
   | None => p_ret None end
 | arithmetic_addition function lhs rhs =>
   direct_bind (arithmetic_evaluate_with declarations universes valid_sort valid_instance numeral_check lhs)
    (fun '(ind,a) =>
   direct_bind (arithmetic_evaluate_with declarations universes valid_sort valid_instance numeral_check rhs)
    (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
    direct_bind (arithmetic_validate_addition_frame declarations universes valid_sort valid_instance ind function)
     (fun _ => p_ret (match NatLit.nat_op_checked NatLit.NatAdd a b with
       | Some (NatLit.RNat result) => Some (ind,result) | _ => None end))
   else p_ret None))
 | arithmetic_multiplication function lhs rhs =>
   match arithmetic_addition_dependency declarations with
   | None => p_ret None
   | Some addition =>
   direct_bind (arithmetic_evaluate_with declarations universes valid_sort valid_instance numeral_check lhs)
    (fun '(ind,a) =>
   direct_bind (arithmetic_evaluate_with declarations universes valid_sort valid_instance numeral_check rhs)
    (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
    direct_bind (arithmetic_validate_multiplication declarations universes valid_sort valid_instance ind addition function)
     (fun _ => p_ret (match NatLit.nat_op_checked NatLit.NatMul a b with
       | Some (NatLit.RNat result) => Some (ind,result) | _ => None end))
   else p_ret None))
   end
 | arithmetic_power function lhs rhs =>
   match arithmetic_addition_dependency declarations, arithmetic_multiplication_dependency declarations with
   | Some addition, Some multiplication =>
   direct_bind (arithmetic_evaluate_with declarations universes valid_sort valid_instance numeral_check lhs)
    (fun '(ind,a) =>
   direct_bind (arithmetic_evaluate_with declarations universes valid_sort valid_instance numeral_check rhs)
    (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
    direct_bind (arithmetic_validate_power declarations universes valid_sort valid_instance ind addition multiplication function)
     (fun _ => p_ret (match NatLit.nat_op_checked NatLit.NatPow a b with
       | Some (NatLit.RNat result) => Some (ind,result) | _ => None end))
   else p_ret None))
   | _, _ => p_ret None
   end
 | arithmetic_subtraction function lhs rhs =>
   match arithmetic_predecessor_dependency declarations with
   | None => p_ret None
   | Some predecessor => direct_bind (arithmetic_evaluate_with declarations universes valid_sort valid_instance numeral_check lhs)
    (fun '(ind,a) =>
   direct_bind (arithmetic_evaluate_with declarations universes valid_sort valid_instance numeral_check rhs)
    (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
    direct_bind (arithmetic_validate_subtraction declarations universes valid_sort valid_instance ind predecessor function)
     (fun _ => p_ret (match NatLit.nat_op_checked NatLit.NatSub a b with
       | Some (NatLit.RNat result) => Some (ind,result) | _ => None end))
   else p_ret None))
   end

 | arithmetic_shift_left function lhs rhs =>
   match arithmetic_addition_dependency declarations, arithmetic_multiplication_dependency declarations with
   | Some addition, Some multiplication =>
   direct_bind (arithmetic_evaluate_with declarations universes valid_sort valid_instance numeral_check lhs)
    (fun '(ind,a) =>
   direct_bind (arithmetic_evaluate_with declarations universes valid_sort valid_instance numeral_check rhs)
    (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
    direct_bind (arithmetic_validate_shift_left declarations universes valid_sort valid_instance ind addition multiplication function)
     (fun _ => p_ret (match NatLit.nat_op_checked NatLit.NatShiftLeft a b with
       | Some (NatLit.RNat result) => Some (ind,result) | _ => None end))
   else p_ret None))
   | _, _ => p_ret None
   end
 end.

Definition arithmetic_evaluate declarations universes valid_sort valid_instance expression :=
 arithmetic_evaluate_with declarations universes valid_sort valid_instance
  (arithmetic_checked_numeral declarations universes valid_sort valid_instance) expression.

From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICNatArithmetic PCUICNatMultiplication PCUICNatPower PCUICNatShiftLeft PCUICNatSubtraction PCUICNatLiteralShape PCUICNatLiteralInversion PCUICNatLiteralSyntax
 PCUICPrimitiveFree PCUICClosedTyp PCUICAnnotatedCumulTyping PCUICWeakeningTyp PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionSimulations.
Local Open Scope type_scope.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Variable numeral_check : inductive -> Ast.term -> NatLit.natlit -> partial (option unit).
Hypothesis numeral_sound : forall ind raw value, numeral_check ind raw value ↦ Some tt ->
 ∥ ∑ source, (typing Σ [] source (tInd ind [] []) * (trans source = raw)) *
   convSpec0 typing Σ [] source (tNat ind value) (tInd ind [] []) ∥.
Hypothesis numeral_total : forall ind raw value, exists result, numeral_check ind raw value ↦ result.

Definition arithmetic_value_correct expression ind value :=
 ∥ ∑ t, (typing Σ [] t (tInd ind [] []) * (trans t = arithmetic_expression_raw expression)) *
   convSpec0 typing Σ [] t (tNat ind value) (tInd ind [] []) ∥.

Theorem arithmetic_evaluate_with_sound expression : forall ind value,
 arithmetic_evaluate_with declarations (template_universes Σ) valid_sort valid_instance numeral_check expression
    ↦ Some (ind,value) -> arithmetic_value_correct expression ind value.
Proof.
 induction expression as [i n|i n raw|raw|function lhs ihl rhs ihr|function lhs ihl rhs ihr|function lhs ihl rhs ihr|function lhs ihl rhs ihr|function lhs ihl rhs ihr]; intros ind value evaluated;
  cbn [arithmetic_evaluate_with] in evaluated.
 - destruct template_nat_literal_type eqn:accepted;
    apply arithmetic_validation_return_inv in evaluated; [|discriminate evaluated].
   injection evaluated as <- <-.
   destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations [] i n t translated
     localenv_nil accepted) as [[typed erased]].
   apply sq. exists (tNat i n). split; [now split|now apply conv_Refl].
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[checked|] [validated rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct checked. apply arithmetic_validation_return_inv in rest. injection rest as <- <-.
   exact (numeral_sound i raw n validated).
 - destruct (arithmetic_size_candidate declarations raw) as [[i n]|] eqn:candidate;
     [|apply arithmetic_validation_return_inv in evaluated;discriminate].
   unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[checked|] [validated rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct checked. apply arithmetic_validation_return_inv in rest. injection rest as <- <-.
   exact (numeral_sound i raw n validated).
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
 - destruct (arithmetic_addition_dependency declarations) as [addition|];
    [|apply arithmetic_validation_return_inv in evaluated; discriminate evaluated].
   unfold direct_bind in evaluated.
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
   destruct (NatLit.nat_op_checked NatLit.NatMul a b) as [[result|result]|] eqn:calculated;
    apply arithmetic_validation_return_inv in rest; try discriminate rest.
   injection rest as <- <-.
   pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as calculated_exact.
   cbn [NatLit.nat_op_eval] in calculated_exact. injection calculated_exact as ->.
   destruct (ihl _ _ left_run) as [[tl [[typedl erasedl] convertedl]]].
   destruct (ihr _ _ right_run) as [[tr [[typedr erasedr] convertedr]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] []) (conv_typing wfΣ _ _ _ _ convertedl).2)
      as [md [[view found] member]].
   destruct i as [key index]; cbn in member; subst index.
   destruct (arithmetic_multiplication_validation_sound wfΣ hInj hHeads hNorm hComparison
     translated view found valid_sort valid_instance sorts instances
     addition function validated) as [[g [f [[[typedg erasedg] addition_laws] [[typedf erasedf] laws]]]]].
   apply sq. exists (arithmetic_call key f tl tr). split.
   + split.
     * eapply arithmetic_call_typing; eassumption.
     * rewrite arithmetic_call_erasure, erasedf, erasedl, erasedr. reflexivity.
   + eapply conv_Trans; [constructor| |].
     * eapply arithmetic_call_congruence; eassumption.
     * exact (arithmetic_multiplication_conversion wfΣ view found [] g f localenv_nil typedg
         (arithmetic_open_addition_instances wfΣ view found g typedg addition_laws [] localenv_nil)
         (arithmetic_open_multiplication_instances wfΣ view found g f typedg typedf laws [] localenv_nil) a b).
 - destruct (arithmetic_addition_dependency declarations) as [addition|];
    [|apply arithmetic_validation_return_inv in evaluated; discriminate evaluated].
   destruct (arithmetic_multiplication_dependency declarations) as [multiplication|];
    [|apply arithmetic_validation_return_inv in evaluated; discriminate evaluated].
   unfold direct_bind in evaluated.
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
   destruct (NatLit.nat_op_checked NatLit.NatPow a b) as [[result|result]|] eqn:calculated;
    apply arithmetic_validation_return_inv in rest; try discriminate rest.
   injection rest as <- <-.
   pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as calculated_exact.
   cbn [NatLit.nat_op_eval] in calculated_exact. injection calculated_exact as ->.
   destruct (ihl _ _ left_run) as [[tl [[typedl erasedl] convertedl]]].
   destruct (ihr _ _ right_run) as [[tr [[typedr erasedr] convertedr]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] []) (conv_typing wfΣ _ _ _ _ convertedl).2)
      as [md [[view found] member]].
   destruct i as [key index]; cbn in member; subst index.
   destruct (arithmetic_power_validation_sound wfΣ hInj hHeads hNorm hComparison
     translated view found valid_sort valid_instance sorts instances
     addition multiplication function validated) as [[g [m [f [[[[typedg erasedg] addition_laws] [[typedm erasedm] multiplication_laws]] [[typedf erasedf] laws]]]]]].
   apply sq. exists (arithmetic_call key f tl tr). split.
   + split.
     * eapply arithmetic_call_typing; eassumption.
     * rewrite arithmetic_call_erasure, erasedf, erasedl, erasedr. reflexivity.
   + eapply conv_Trans; [constructor| |].
     * eapply arithmetic_call_congruence; eassumption.
     * exact (arithmetic_power_conversion wfΣ view found [] m f localenv_nil typedm
         (arithmetic_multiplication_conversion wfΣ view found [] g m localenv_nil typedg
           (arithmetic_open_addition_instances wfΣ view found g typedg addition_laws [] localenv_nil)
           (arithmetic_open_multiplication_instances wfΣ view found g m typedg typedm multiplication_laws [] localenv_nil))
         (arithmetic_open_power_instances wfΣ view found m f typedm typedf laws [] localenv_nil) a b).
 - destruct (arithmetic_predecessor_dependency declarations) as [raw_predecessor|];
    [|apply arithmetic_validation_return_inv in evaluated; discriminate evaluated].
   unfold direct_bind in evaluated.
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
   destruct (NatLit.nat_op_checked NatLit.NatSub a b) as [[result|result]|] eqn:calculated;
    apply arithmetic_validation_return_inv in rest; try discriminate rest.
   injection rest as <- <-.
   pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as calculated_exact.
   cbn [NatLit.nat_op_eval] in calculated_exact. injection calculated_exact as ->.
   destruct (ihl _ _ left_run) as [[tl [[typedl erasedl] convertedl]]].
   destruct (ihr _ _ right_run) as [[tr [[typedr erasedr] convertedr]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] []) (conv_typing wfΣ _ _ _ _ convertedl).2)
      as [md [[view found] member]].
   destruct i as [key index]; cbn in member; subst index.
   destruct (arithmetic_subtraction_validation_sound wfΣ hInj hHeads hNorm hComparison
     translated view found valid_sort valid_instance sorts instances
     raw_predecessor function validated) as [[g [f [[[typedg erasedg] predecessor_laws] [[typedf erasedf] laws]]]]].
   apply sq. exists (arithmetic_call key f tl tr). split.
   + split.
     * eapply arithmetic_call_typing; eassumption.
     * rewrite arithmetic_call_erasure, erasedf, erasedl, erasedr. reflexivity.
   + eapply conv_Trans; [constructor| |].
     * eapply arithmetic_call_congruence; eassumption.
     * exact (arithmetic_subtraction_conversion wfΣ view found [] g f localenv_nil typedg
         (arithmetic_predecessor_conversion wfΣ view found g typedg predecessor_laws [] localenv_nil)
         (arithmetic_open_subtraction_instances wfΣ view found g f typedg typedf laws [] localenv_nil) a b).
 - destruct (arithmetic_addition_dependency declarations) as [addition|];
    [|apply arithmetic_validation_return_inv in evaluated; discriminate evaluated].
   destruct (arithmetic_multiplication_dependency declarations) as [multiplication|];
    [|apply arithmetic_validation_return_inv in evaluated; discriminate evaluated].
   unfold direct_bind in evaluated.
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
   destruct (NatLit.nat_op_checked NatLit.NatShiftLeft a b) as [[result|result]|] eqn:calculated;
    apply arithmetic_validation_return_inv in rest; try discriminate rest.
   injection rest as <- <-.
   pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as calculated_exact.
   cbn [NatLit.nat_op_eval] in calculated_exact. injection calculated_exact as ->.
   destruct (ihl _ _ left_run) as [[tl [[typedl erasedl] convertedl]]].
   destruct (ihr _ _ right_run) as [[tr [[typedr erasedr] convertedr]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] []) (conv_typing wfΣ _ _ _ _ convertedl).2)
      as [md [[view found] member]].
   destruct i as [key index]; cbn in member; subst index.
   destruct (arithmetic_shift_left_validation_sound wfΣ hInj hHeads hNorm hComparison
     translated view found valid_sort valid_instance sorts instances
     addition multiplication function validated) as [[g [m [f [[[[typedg erasedg] addition_laws] [[typedm erasedm] multiplication_laws]] [[typedf erasedf] laws]]]]]].
   apply sq. exists (arithmetic_call key f tl tr). split.
   + split.
     * eapply arithmetic_call_typing; eassumption.
     * rewrite arithmetic_call_erasure, erasedf, erasedl, erasedr. reflexivity.
   + eapply conv_Trans; [constructor| |].
     * eapply arithmetic_call_congruence; eassumption.
     * exact (arithmetic_shift_left_conversion wfΣ view found [] m f localenv_nil typedf
         (arithmetic_multiplication_conversion wfΣ view found [] g m localenv_nil typedg
           (arithmetic_open_addition_instances wfΣ view found g typedg addition_laws [] localenv_nil)
           (arithmetic_open_multiplication_instances wfΣ view found g m typedg typedm multiplication_laws [] localenv_nil))
         (arithmetic_open_shift_left_instances wfΣ view found m f typedm typedf laws [] localenv_nil) a b).
Qed.
Lemma arithmetic_value_in_context expression ind value Γ :
 arithmetic_value_correct expression ind value -> wf_local Σ Γ ->
 ∥ ∑ t, ((Σ ⨾ Γ ⊢ t : tInd ind [] []) * (trans t = arithmetic_expression_raw expression)) *
   (Σ ⨾ Γ ⊢ t ≡ tNat ind value : tInd ind [] []) ∥.
Proof.
 intros [[t [[typed erased] converted]]] local.
 pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
 assert (extended : wf_local Σ ([] ,,, Γ)) by (now rewrite app_context_nil_l).
 pose proof (weakening (gcc := gcc) Σ [] Γ t (tInd ind [] []) wfΣ extended typed) as typed'.
 rewrite app_context_nil_l, (lift_closed _ 0 t closed) in typed'.
 cbn [lift0 lift] in typed'.
 pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := []) (Γ' := []) (Γ'' := Γ)
    extended eq_refl converted) as converted'.
 rewrite !app_context_nil_l in converted'.
 cbn [app_context] in converted'.
 rewrite (lift_closed _ 0 t closed) in converted'. cbn [lift0 lift] in converted'.
 apply sq. exists t. now split; [split|].
Qed.

Lemma arithmetic_evaluate_with_total expression :
 exists result, arithmetic_evaluate_with declarations (template_universes Σ) valid_sort valid_instance numeral_check expression ↦ result.
Proof.
 induction expression as [ind n|ind n raw|raw|function lhs [left_result runleft] rhs [right_result runright]|function lhs [left_result runleft] rhs [right_result runright]|function lhs [left_result runleft] rhs [right_result runright]|function lhs [left_result runleft] rhs [right_result runright]|function lhs [left_result runleft] rhs [right_result runright]].
 - eexists. apply hasdef_ret.
 - cbn [arithmetic_evaluate_with].
   destruct (numeral_total ind raw n) as [[ok|] run].
   + eexists. eapply direct_bind_some;[exact run|apply hasdef_ret].
   + exists None. now apply direct_bind_none.
 - cbn [arithmetic_evaluate_with].
   destruct (arithmetic_size_candidate declarations raw) as [[ind n]|];
     [|eexists;apply hasdef_ret].
   destruct (numeral_total ind raw n) as [[ok|] run].
   + eexists. eapply direct_bind_some;[exact run|apply hasdef_ret].
   + exists None. now apply direct_bind_none.
 - cbn [arithmetic_evaluate_with]. destruct left_result as [[ind a]|].
   2: { exists None. now apply direct_bind_none. }
   destruct right_result as [[ind' b]|].
   2: { exists None. eapply direct_bind_some; [exact runleft|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec ind ind') as [same|different].
   2: { exists None. eapply direct_bind_some; [exact runleft|].
       eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. destruct (arithmetic_same_family_spec ind ind'); [contradiction|apply hasdef_ret]. }
   subst ind'.
   destruct (arithmetic_evaluate_with_sound lhs ind a runleft) as [[t [[typed erased] converted]]].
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
 - cbn [arithmetic_evaluate_with]. destruct (arithmetic_addition_dependency declarations) as [addition|].
   2: { exists None. apply hasdef_ret. } destruct left_result as [[ind a]|].
   2: { exists None. now apply direct_bind_none. }
   destruct right_result as [[ind' b]|].
   2: { exists None. eapply direct_bind_some; [exact runleft|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec ind ind') as [same|different].
   2: { exists None. eapply direct_bind_some; [exact runleft|].
       eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. destruct (arithmetic_same_family_spec ind ind'); [contradiction|apply hasdef_ret]. }
   subst ind'.
   destruct (arithmetic_evaluate_with_sound lhs ind a runleft) as [[t [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat ind a) (tInd ind [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct ind as [key member_index]; cbn in member; subst member_index.
   destruct (arithmetic_multiplication_validation_total wfΣ hInj hHeads hNorm hComparison
     translated view found valid_sort valid_instance sorts instances addition function) as [checked runchecked].
   destruct checked as [[]|].
   + eexists. eapply direct_bind_some; [exact runleft|].
     eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. rewrite arithmetic_same_family_refl.
     eapply direct_bind_some; [exact runchecked|apply hasdef_ret].
   + exists None. eapply direct_bind_some; [exact runleft|].
     eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. rewrite arithmetic_same_family_refl. now apply direct_bind_none.
 - cbn [arithmetic_evaluate_with]. destruct (arithmetic_addition_dependency declarations) as [addition|].
   2: { exists None. apply hasdef_ret. }
   destruct (arithmetic_multiplication_dependency declarations) as [multiplication|].
   2: { exists None. apply hasdef_ret. } destruct left_result as [[ind a]|].
   2: { exists None. now apply direct_bind_none. }
   destruct right_result as [[ind' b]|].
   2: { exists None. eapply direct_bind_some; [exact runleft|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec ind ind') as [same|different].
   2: { exists None. eapply direct_bind_some; [exact runleft|].
       eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. destruct (arithmetic_same_family_spec ind ind'); [contradiction|apply hasdef_ret]. }
   subst ind'.
   destruct (arithmetic_evaluate_with_sound lhs ind a runleft) as [[t [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat ind a) (tInd ind [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct ind as [key member_index]; cbn in member; subst member_index.
   destruct (arithmetic_power_validation_total wfΣ hInj hHeads hNorm hComparison
     translated view found valid_sort valid_instance sorts instances addition multiplication function) as [checked runchecked].
   destruct checked as [[]|].
   + eexists. eapply direct_bind_some; [exact runleft|].
     eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. rewrite arithmetic_same_family_refl.
     eapply direct_bind_some; [exact runchecked|apply hasdef_ret].
   + exists None. eapply direct_bind_some; [exact runleft|].
     eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. rewrite arithmetic_same_family_refl. now apply direct_bind_none.
 - destruct (arithmetic_predecessor_dependency declarations) as [raw_predecessor|] eqn:dependency.
   2: { cbn [arithmetic_evaluate_with]. rewrite dependency. eexists; apply hasdef_ret. }
   cbn [arithmetic_evaluate_with]. rewrite dependency. destruct left_result as [[ind a]|].
   2: { exists None. now apply direct_bind_none. }
   destruct right_result as [[ind' b]|].
   2: { exists None. eapply direct_bind_some; [exact runleft|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec ind ind') as [same|different].
   2: { exists None. eapply direct_bind_some; [exact runleft|].
       eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. destruct (arithmetic_same_family_spec ind ind'); [contradiction|apply hasdef_ret]. }
   subst ind'.
   destruct (arithmetic_evaluate_with_sound lhs ind a runleft) as [[t [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat ind a) (tInd ind [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct ind as [key member_index]; cbn in member; subst member_index.
   destruct (arithmetic_subtraction_validation_total wfΣ hInj hHeads hNorm hComparison
     translated view found valid_sort valid_instance sorts instances raw_predecessor function) as [checked runchecked].
   destruct checked as [[]|].
   + eexists. eapply direct_bind_some; [exact runleft|].
     eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. rewrite arithmetic_same_family_refl.
     eapply direct_bind_some; [exact runchecked|apply hasdef_ret].
   + exists None. eapply direct_bind_some; [exact runleft|].
     eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. rewrite arithmetic_same_family_refl. now apply direct_bind_none.
 - cbn [arithmetic_evaluate_with]. destruct (arithmetic_addition_dependency declarations) as [addition|].
   2: { exists None. apply hasdef_ret. }
   destruct (arithmetic_multiplication_dependency declarations) as [multiplication|].
   2: { exists None. apply hasdef_ret. } destruct left_result as [[ind a]|].
   2: { exists None. now apply direct_bind_none. }
   destruct right_result as [[ind' b]|].
   2: { exists None. eapply direct_bind_some; [exact runleft|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec ind ind') as [same|different].
   2: { exists None. eapply direct_bind_some; [exact runleft|].
       eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. destruct (arithmetic_same_family_spec ind ind'); [contradiction|apply hasdef_ret]. }
   subst ind'.
   destruct (arithmetic_evaluate_with_sound lhs ind a runleft) as [[t [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat ind a) (tInd ind [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct ind as [key member_index]; cbn in member; subst member_index.
   destruct (arithmetic_shift_left_validation_total wfΣ hInj hHeads hNorm hComparison
     translated view found valid_sort valid_instance sorts instances addition multiplication function) as [checked runchecked].
   destruct checked as [[]|].
   + eexists. eapply direct_bind_some; [exact runleft|].
     eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. rewrite arithmetic_same_family_refl.
     eapply direct_bind_some; [exact runchecked|apply hasdef_ret].
   + exists None. eapply direct_bind_some; [exact runleft|].
     eapply direct_bind_some; [exact runright|]. cbv beta iota zeta. rewrite arithmetic_same_family_refl. now apply direct_bind_none.
Qed.

End Soundness.

Section DefaultEvaluator.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Theorem arithmetic_evaluate_sound expression : forall ind value,
 arithmetic_evaluate declarations (template_universes Σ) valid_sort valid_instance expression
    ↦ Some (ind,value) -> arithmetic_value_correct (Σ := Σ) expression ind value.
Proof.
 intros. eapply (arithmetic_evaluate_with_sound wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances); eauto.
 intros; eapply arithmetic_checked_numeral_sound; eauto.
Qed.
Lemma arithmetic_evaluate_total expression : exists result,
 arithmetic_evaluate declarations (template_universes Σ) valid_sort valid_instance expression ↦ result.
Proof.
 eapply (arithmetic_evaluate_with_total wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances); eauto.
 - intros; eapply arithmetic_checked_numeral_sound; eauto.
 - intros; eapply arithmetic_checked_numeral_total; eauto.
Qed.
End DefaultEvaluator.
