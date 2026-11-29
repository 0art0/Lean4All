(* Distributed under the terms of the MIT license. *)
(** Syntax candidates for Lean's actual division workers. Names only select
    candidates: the complete entry validator checks every type and equation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNatArithmeticValidation
 TemplateNatWorkerRegistration TemplateNatWorkerEntryRegistration TemplateNatDecisionFrame TemplateConversion.

Definition arithmetic_worker_entry_candidate (ind boolean : inductive)
 (function : Ast.term) (quotient : bool) : arithmetic_worker_entry_input :=
 let named := fun name => (ind.(inductive_mind).1,name) in
 let constant := fun name => Ast.tConst (named name) [] in
 let family := fun name => Ast.tInd (mkInd (named name) 0) [] in
 let nat := Ast.tInd ind [] in
 let bool := Ast.tInd boolean [] in
 let relevant := arithmetic_raw_binder in
 let irrelevant := {| binder_name := nAnon; binder_relevance := Irrelevant |} in
 let true_bit := Ast.tConstruct boolean 1 [] in
 let not := fun P => Ast.mkApps (constant "[""Not""]@0") [P] in
 let equal := fun bit => Ast.mkApps
   (Ast.tInd (mkInd (named "[""Eq""]@0") 0) [Universe.make LevelExpr.type1]) [bool;bit;true_bit] in
 let decide := fun P => Ast.mkApps (family "[""Decidable""]@0") [P] in
 let choose := fun result P test yes no => Ast.mkApps
   (Ast.tConst (named "[""dite""]@0") [Universe.make LevelExpr.type1]) [result;P;test;yes;no] in
 let proposition := Ast.tRel 5 in
 let bit := Ast.tRel 4 in
 let decision := choose (decide proposition) (equal bit)
   (Ast.mkApps (constant "[""instDecidableEqBool""]@0") [bit;true_bit])
   (Ast.tLambda irrelevant (equal bit)
     (Ast.mkApps (Ast.tConstruct (mkInd (named "[""Decidable""]@0") 0) 1 [])
       [Ast.tRel 6;Ast.mkApps (Ast.tRel 4) [Ast.tRel 0]]))
   (Ast.tLambda irrelevant (not (equal bit))
     (Ast.mkApps (Ast.tConstruct (mkInd (named "[""Decidable""]@0") 0) 0 [])
       [Ast.tRel 6;Ast.mkApps (Ast.tRel 3) [Ast.tRel 0]])) in
 {| entry_registration :=
   {| registration_quotient := quotient;
      registration_bound := constant "[""Nat"",""lt""]@0";
      registration_worker := constant (if quotient then "[""Nat"",""div"",""go""]@0" else "[""Nat"",""modCore"",""go""]@0");
      registration_order := Ast.tLambda relevant nat (Ast.tLambda relevant nat
        (Ast.mkApps (family "[""Nat"",""le""]@0") [Ast.tRel 1;Ast.tRel 0]));
      registration_predecessor := constant "[""Nat"",""pred""]@0";
      registration_subtract := constant "[""Nat"",""sub""]@0";
      registration_mapper := constant "[""Nat"",""div_rec_fuel_lemma""]@0";
      registration_comparison := constant "[""Nat"",""ble""]@0";
      registration_negate := Ast.tLambda relevant (Ast.tSort Sort.sSProp) (not (Ast.tRel 0));
      registration_positive := Ast.tLambda relevant bool (equal (Ast.tRel 0));
      registration_negative := Ast.tLambda relevant bool (not (equal (Ast.tRel 0)));
      registration_frame := choose nat proposition decision (Ast.tRel 1) (Ast.tRel 0);
      registration_map_yes := constant "[""Nat"",""le_of_ble_eq_true""]@0";
      registration_map_no := constant "[""Nat"",""not_le_of_not_ble_eq_true""]@0" |};
    entry_initial_map := constant "[""Nat"",""lt_succ_self""]@0";
    entry_function := function |}.

(** Declaration shape selects a proposal only.  Every type and equation of the
    resulting candidate still goes through the ordinary entry certificate. *)
Definition arithmetic_worker_entry_candidate_in declarations (ind boolean : inductive)
 (function : Ast.term) (quotient : bool) : arithmetic_worker_entry_input :=
 let legacy := arithmetic_worker_entry_candidate ind boolean function quotient in
 let r := legacy.(entry_registration) in
 let record_decision :=
   match template_lookup declarations (ind.(inductive_mind).1,"[""Decidable""]@0") with
   | Some (Ast.Env.InductiveDecl md) =>
     match md.(Ast.Env.ind_bodies) with
     | [body] => Nat.eqb (List.length body.(Ast.Env.ind_ctors)) 1
     | _ => false end
   | _ => false end in
 {| entry_registration :=
   {| registration_quotient := r.(registration_quotient);
      registration_bound := r.(registration_bound);
      registration_worker := r.(registration_worker);
      registration_order := r.(registration_order);
      registration_predecessor := r.(registration_predecessor);
      registration_subtract := r.(registration_subtract);
      registration_mapper := r.(registration_mapper);
      registration_comparison := r.(registration_comparison);
      registration_negate := r.(registration_negate);
      registration_positive := r.(registration_positive);
      registration_negative := r.(registration_negative);
      registration_frame := if record_decision then arithmetic_record_decision_frame ind boolean
                            else r.(registration_frame);
      registration_map_yes := r.(registration_map_yes);
      registration_map_no := r.(registration_map_no) |};
    entry_initial_map := legacy.(entry_initial_map); entry_function := function |}.
