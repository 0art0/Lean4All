(* Distributed under the terms of the MIT license. *)
(** Untrusted syntax for the record-shaped Lean Decidable.  Its Boolean data
    field is preserved exactly; the reflected proposition is independently
    checked by the existing frame and open-worker-equation validators. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateNatArithmeticValidation.

Definition arithmetic_record_decision_frame (ind boolean : inductive) : Ast.term :=
 let named := fun name => (ind.(inductive_mind).1,name) in
 let constant := fun name => Ast.tConst (named name) [] in
 let family := fun name => Ast.tInd (mkInd (named name) 0) [] in
 let nat := Ast.tInd ind [] in
 let bool := Ast.tInd boolean [] in
 let relevant := arithmetic_raw_binder in
 let irrelevant := {| binder_name := nAnon; binder_relevance := Irrelevant |} in
 let false_bit := Ast.tConstruct boolean 0 [] in
 let true_bit := Ast.tConstruct boolean 1 [] in
 let eq := mkInd (named "[""Eq""]@0") 0 in
 let u := [Universe.make LevelExpr.type1] in
 let equal := fun a b => Ast.mkApps (Ast.tInd eq u) [bool;a;b] in
 let refl := fun a => Ast.mkApps (Ast.tConstruct eq 0 u) [bool;a] in
 let not := fun P => Ast.mkApps (constant "[""Not""]@0") [P] in
 let implies := fun P Q => Ast.tProd irrelevant P (TemplateSyntaxSharing.shared_lift0 1 Q) in
 let bool_case := fun relevance result value no yes =>
   Ast.tCase {| ci_ind := boolean; ci_npar := 0; ci_relevance := relevance |}
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [relevant];
       Ast.preturn := result; Ast.pinvert := Some [] |} value
    [{| Ast.bcontext := []; Ast.bbody := no |};
     {| Ast.bcontext := []; Ast.bbody := yes |}] in
 (** No imported equality-decision instance is needed to prove false <> true.
     The motive of equality elimination is a checked Bool-to-proposition case. *)
 let false_ne_true := Ast.tLambda irrelevant (equal false_bit true_bit)
   (Ast.tCase {| ci_ind := eq; ci_npar := 2; ci_relevance := Irrelevant |}
    {| Ast.puinst := u; Ast.pparams := [bool;false_bit];
       Ast.pcontext := [irrelevant;relevant];
       Ast.preturn := bool_case Relevant (Ast.tSort Sort.sSProp) (Ast.tRel 1)
         (equal false_bit false_bit) (family "[""False""]@0");
       Ast.pinvert := Some [true_bit] |} (Ast.tRel 0)
    [{| Ast.bcontext := []; Ast.bbody := refl false_bit |}]) in
 let reflects := fun b P => Ast.mkApps (constant "[""Bool"",""Reflects""]@0") [b;P] in
 (** Closed function: forall P b, (b=true -> P) -> (b<>true -> ~P)
     -> b.Reflects P.  Only this proof, never the Boolean field, uses a case. *)
 let reflection := Ast.tLambda relevant (Ast.tSort Sort.sSProp)
   (Ast.tLambda relevant bool
    (bool_case Irrelevant
      (Ast.tProd irrelevant (implies (equal (Ast.tRel 0) true_bit) (Ast.tRel 2))
       (Ast.tProd irrelevant
         (implies (not (equal (Ast.tRel 1) true_bit)) (not (Ast.tRel 3)))
         (reflects (Ast.tRel 2) (Ast.tRel 4))))
      (Ast.tRel 0)
      (Ast.tLambda irrelevant (implies (equal false_bit true_bit) (Ast.tRel 1))
       (Ast.tLambda irrelevant (implies (not (equal false_bit true_bit)) (not (Ast.tRel 2)))
        (Ast.mkApps (Ast.tRel 0) [false_ne_true])))
      (Ast.tLambda irrelevant (implies (equal true_bit true_bit) (Ast.tRel 1))
       (Ast.tLambda irrelevant (implies (not (equal true_bit true_bit)) (not (Ast.tRel 2)))
        (Ast.mkApps (Ast.tRel 1) [refl true_bit]))))) in
 let proposition := Ast.tRel 5 in
 let bit := Ast.tRel 4 in
 let proof := Ast.mkApps reflection [proposition;bit;Ast.tRel 3;Ast.tRel 2] in
 let decision := Ast.mkApps (Ast.tConstruct (mkInd (named "[""Decidable""]@0") 0) 0 [])
   [proposition;bit;proof] in
 Ast.mkApps (Ast.tConst (named "[""dite""]@0") u)
   [nat;proposition;decision;Ast.tRel 1;Ast.tRel 0].
