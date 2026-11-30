(* Distributed under the terms of the MIT license. *)
(** Primitive UTF-8 payloads are elaborated through the imported Lean character
    and string interface. The result is an ordinary term checked by the public
    kernel, rather than assigning Lean's inductive String the primitive type.
    No new datatype, primitive registration or extraction override is introduced.
    General Lean read-back of string literals is outside [lean_admissible]. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanStringPrimitive LeanStringBridge LeanStringComparison LeanStringConstruct.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.

(** Keep cache references visible through ordinary transparent aliases. Looking
    up the translated body in the existing symbol map avoids scanning the
    growing kernel environment for every constant. *)
Definition primitive_string_cached_reference state raw :=
 match raw with
 | Ast.tConst key [] =>
   match KernameMap.find key state.(st_globals) with
   | Some (Env.ConstantDecl body) =>
     match body.(Env.cst_relevance), body.(Env.cst_universes), body.(Env.cst_body) with
     | Relevant, universes, Some (Ast.tConst ((MPfile path, _) as target) []) =>
       let closed := match universes with
         | Monomorphic_ctx => true
         | Polymorphic_ctx ([],constraints) => UnivConstraintSet.is_empty constraints
         | _ => false end in
       if closed && (eqb path ["LeanDirectStringLiterals"] || eqb path ["LeanDirectStringChars"])
       then Ast.tConst target [] else raw
     | _, _, _ => raw end
   | _ => raw end
 | _ => raw end.

Definition primitive_string_step syms (base : forall c, orec call cret (cret c))
 (c : call) : orec call cret (cret c) :=
 match c as c0 return orec call cret (cret c0) with
 | CTranslate state env (XStr source) =>
   match LeanStringPrimitive.primitive_payload source with
   | None => mdecline "string literal exceeds primitive-string capacity"
   | Some payload => match LeanStringPrimitive.decode payload with
     | None => mreject "string literal is not canonical UTF-8"
     | Some points =>
       let key := (MPfile ["LeanDirectStringLiterals"], source) in
       if KernameMap.mem key state.(st_globals) then
         mret (Ast.tConst key [],state)
       else
         mlet translated := primitive_string_construct syms state points in
         let '(value,state) := translated in
         mlet value_type := infer state.(st_globals) [] value in
         mlet certified := certify_primitive_string state source payload value in
         let '(checked,state) := certified in
         let declaration := {| Env.cst_type := value_type;
           Env.cst_body := Some checked; Env.cst_universes := Monomorphic_ctx;
           Env.cst_relevance := Relevant; Env.cst_quot := None;
           Env.cst_height := definition_height state (Some checked); Env.cst_abbrev := false; Env.cst_opaque := false  |} in
         mret (Ast.tConst key [],push state key (Env.ConstantDecl declaration))
       end
   end
 | CTranslate state env (XConst name levels) =>
   mlet translated := base (CTranslate state env (XConst name levels)) in
   let '(value,state) := translated in
   mret (primitive_string_cached_reference state value,state)
 | c0 => base c0
 end.

Fixpoint expression_has_string (e : xexpr) : bool :=
 match e with
 | XStr _ => true
 | XApp f a | XLam _ f a | XPi _ f a => expression_has_string f || expression_has_string a
 | XLet _ a v b => expression_has_string a || expression_has_string v || expression_has_string b
 | XProj _ _ c => expression_has_string c
 | _ => false end.
Definition declaration_has_string (d : xdecl) : bool :=
 match d with
 | XDConst c => expression_has_string (xc_type c) ||
   match xc_body c with Some b => expression_has_string b | None => false end
 | XDInd i => expression_has_string (xi_type i) ||
   existsb (fun c => expression_has_string (xk_type c)) (xi_ctors i) ||
   existsb (fun r => expression_has_string (xrec_type r) ||
     existsb (fun rule => expression_has_string (xru_rhs rule)) (xrec_rules r)) (xi_recs i)
 | XDQuot _ => false (* Quotient primitives use their canonical declared interface. *)
 end.
Definition declarations_have_strings ds := existsb declaration_has_string ds.
Definition string_import_step ds (base : forall c, orec call cret (cret c)) :=
 if declarations_have_strings ds then primitive_string_step (symbol_table ds) (string_comparison_step (symbol_table ds) base) else base.

Lemma string_import_step_ordinary ds base : declarations_have_strings ds = false ->
 string_import_step ds base = base.
Proof. unfold string_import_step;intros ->;reflexivity. Qed.
