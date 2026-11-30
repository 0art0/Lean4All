From MetaRocq.Template Require Import TemplateSyntaxSharing.
(** Closed scalar witnesses and ordinary constructor terms for primitive-string
    payloads. Every emitted witness and value is checked by the public kernel. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import Universes BasicAst NatLit.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate
  LeanStringPrimitive LeanStringBridge LeanStringComparison.
Import ListNotations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope bs_scope.
Local Open Scope ires_scope.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition scalar_atomic syms st proposition : M (term * istate) :=
 mlet result := comparison_term_proof syms st proposition in
 match result with Some result => mret result
 | None => mdecline "unsupported scalar comparison" end.
Definition scalar_conjunction syms st proposition : M (term * istate) :=
 mlet head := whnf st.(st_globals) proposition in
 match AstUtils.decompose_app head with
 | (tInd i u,[a;b]) =>
   mlet pa := scalar_atomic syms st a in
   let '(pa,st) := pa in
   mlet pb := scalar_atomic syms st b in
   let '(pb,st) := pb in
   mret (Ast.mkApps (tConstruct i 0 u) [a;b;pa;pb],st)
 | _ => mdecline "unsupported scalar conjunction" end.
Definition scalar_validity syms st n proposition : M (term * istate) :=
 mlet head := whnf st.(st_globals) proposition in
 match AstUtils.decompose_app head with
 | (tInd i u,[a;b]) =>
   if (n <? 55296)%N then
     mlet pa := scalar_atomic syms st a in
     let '(pa,st) := pa in
     mret (Ast.mkApps (tConstruct i 0 u) [a;b;pa],st)
   else
     mlet pb := scalar_conjunction syms st b in
     let '(pb,st) := pb in
     mret (Ast.mkApps (tConstruct i 1 u) [a;b;pb],st)
 | _ => mdecline "unsupported scalar validity type" end.

Definition primitive_string_character syms st n : M (term * istate) :=
 mlet referenced := reference syms st [NStr "Char";NStr "ofNatAux"] [] in
 let '(constructor,st) := referenced in
 mlet signature := infer st.(st_globals) [] constructor in
 mlet signature := whnf st.(st_globals) signature in
 match signature with
 | tProd _ (tInd nat_ind []) tail =>
   let number := tNat nat_ind (NatLit.of_N n) in
   mlet tail := whnf st.(st_globals) (TemplateSyntaxSharing.shared_subst [number] 0 tail) in
   match tail with
   | tProd _ proposition _ =>
     let key := (MPfile ["LeanDirectStringScalars"], string_of_N n) in
     mlet st := (if KernameMap.mem key st.(st_globals) then mret st else
       mlet generated := scalar_validity syms st n proposition in
       let '(proof,st) := generated in
       mlet proof := annotate st.(st_globals) [] proof in
       mlet proposition := annotate st.(st_globals) [] proposition in
       mret (push st key (Env.ConstantDecl {| Env.cst_type := proposition;
         Env.cst_body := Some proof; Env.cst_universes := Monomorphic_ctx;
         Env.cst_relevance := Irrelevant; Env.cst_quot := None;
         Env.cst_height := definition_height st (Some proof); Env.cst_abbrev := false; Env.cst_opaque := false  |}))) in
     let value_key := (MPfile ["LeanDirectStringChars"],string_of_N n) in
     mlet st := (if KernameMap.mem value_key st.(st_globals) then mret st else
       mlet value := annotate st.(st_globals) [] (Ast.mkApps constructor [number;tConst key []]) in
       mlet domain := infer st.(st_globals) [] value in
       mret (push st value_key (Env.ConstantDecl {|Env.cst_type:=domain;
         Env.cst_body:=Some value;Env.cst_universes:=Monomorphic_ctx;
         Env.cst_relevance:=Relevant;Env.cst_quot:=None;
         Env.cst_height:=definition_height st (Some value); Env.cst_abbrev := false; Env.cst_opaque := false |}))) in
     mret (tConst value_key [],st)
   | _ => mdecline "scalar constructor proof argument" end
 | _ => mdecline "scalar constructor number argument" end.
Fixpoint primitive_string_characters syms st points : M (list term * istate) :=
 match points with
 | [] => mret ([],st)
 | point::rest =>
   mlet first := primitive_string_character syms st point in
   let '(first,st) := first in
   mlet remaining := primitive_string_characters syms st rest in
   let '(remaining,st) := remaining in
   mret (first::remaining,st)
 end.
Definition primitive_string_construct syms st points : M (term * istate) :=
 mlet referenced := reference syms st [NStr "String";NStr "ofList"] [] in
 let '(constructor,st) := referenced in
 mlet signature := infer st.(st_globals) [] constructor in
 mlet signature := whnf st.(st_globals) signature in
 match signature with
 | tProd _ domain _ => match AstUtils.decompose_app domain with
   | (tInd list_ind u,[character_type]) =>
     mlet characters := primitive_string_characters syms st points in
     let '(characters,st) := characters in
     let contents := List.fold_right (fun character rest =>
       Ast.mkApps (tConstruct list_ind 1 u) [character_type;character;rest])
       (Ast.mkApps (tConstruct list_ind 0 u) [character_type]) characters in
     mret (Ast.mkApps constructor [contents],st)
   | _ => mdecline "string character-list domain" end
 | _ => mdecline "string constructor signature" end.
