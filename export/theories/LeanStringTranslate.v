(* Distributed under the terms of the MIT license. *)
(** A Lean string literal becomes the verified string literal node
    [tStr names payload expansion] (TO_REVIEW 168). The payload is the list
    of Unicode scalar values; the expansion is Lean's
    [String.ofList [Char.ofNat c1; ...]], read from the imported [String.ofList]
    and [Char.ofNat] signatures. No helper constant is emitted. General Lean
    read-back of string literals is outside [lean_admissible]. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames StringLit.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanStringPrimitive LeanStringComparison.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.

(** The registration of a literal: [String.ofList : List Char -> String]
    and [Char.ofNat : Nat -> Char], with monomorphic [String], [Char] and
    [Nat]. *)
Definition string_literal_names syms state : M (string_names * istate) :=
 mlet referenced := reference syms state [NStr "String";NStr "ofList"] [] in
 let '(of_list,state) := referenced in
 mlet referenced := reference syms state [NStr "Char";NStr "ofNat"] [] in
 let '(of_nat,state) := referenced in
 mlet list_signature := infer state.(st_globals) [] of_list in
 mlet list_signature := whnf state.(st_globals) list_signature in
 mlet char_signature := infer state.(st_globals) [] of_nat in
 mlet char_signature := whnf state.(st_globals) char_signature in
 match of_list, of_nat, list_signature, char_signature with
 | Ast.tConst of_list_name [], Ast.tConst of_nat_name [],
   Ast.tProd _ domain (Ast.tInd string_ind []), Ast.tProd _ (Ast.tInd nat_ind []) (Ast.tInd char_ind []) =>
   match AstUtils.decompose_app domain with
   | (Ast.tInd list_ind u,[Ast.tInd char_ind' []]) =>
     if eqb char_ind char_ind' && Nat.eqb nat_ind.(inductive_ind) 0 then
       mret ({| sn_string := string_ind; sn_char := char_ind; sn_list := list_ind;
         sn_list_univ := u; sn_nat := nat_ind.(inductive_mind);
         sn_of_list := of_list_name; sn_of_nat := of_nat_name |},state)
     else mdecline "string literal registration"
   | _ => mdecline "string character-list domain" end
 | _, _, _, _ => mdecline "string literal registration" end.

Definition make_string_literal (names : string_names) (payload : string_payload) : Ast.term :=
  Ast.tStr names payload (Ast.string_expansion names payload).

Definition primitive_string_step syms (base : forall c, orec call cret (cret c))
 (c : call) : orec call cret (cret c) :=
 match c as c0 return orec call cret (cret c0) with
 | CTranslate state env (XStr source) =>
   match LeanStringPrimitive.primitive_payload source with
   | None => mdecline "string literal exceeds primitive-string capacity"
   | Some payload => match LeanStringPrimitive.literal_payload payload with
     | None => mreject "string literal is not canonical UTF-8"
     | Some p =>
       mlet registered := string_literal_names syms state in
       let '(names,state) := registered in
       mret (make_string_literal names p,state)
     end
   end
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
