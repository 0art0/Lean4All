(** The Template direct kernel checker on the specialised [Prop] copies of
    template inductives (see [TemplateQuoteTemplateTests]).

    Quoted Rocq [Prop] lives in the checker's [Prop] flavour: [wf_sort]
    accepts [sProp] exactly when [use_sprop] is [false], so these runs use
    [direct_global_declaration false] and [direct_inductive false]. Each
    declaration is quoted on its own and checked in the environment of the
    declarations it depends on: the copies [wrap@Prop], [prod@Prop]
    (monomorphic) and [tm2@Prop] (one polymorphic [Irrelevant] level left), and
    matches on lowered occurrences into [Prop] and into [Set]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductive TemplateDirectKernelEnvironment TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectConstructorCheck TemplateConstructorReadback TemplateStaged TemplateConversion TemplateConversionTwoContexts TemplateConversionBackend TemplateDirectPositivity TemplateDirectCheck TemplateDirectDeclarationTests TemplateDirectInductiveTests TemplateConversionTestFixtures.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateDirectQuotTests.
From Partial Require Import Util Partial.

Set Default Goal Selector "!".

#[universes(template)] Inductive wrap (A : Type) : Type := mkw : A -> wrap A.
#[universes(template)] Inductive tm2 (A B : Type) : Type := mkt2 : A -> tm2 A B.
Definition unwrap_true (x : wrap True) : True := match x with mkw a => a end.
Definition wrap_true_nat (x : wrap True) : nat := match x with mkw _ => 0 end.
Definition fst_true (p : True * True) : True := match p with (a, _) => a end.

Definition here name : kername := (MPfile ["TemplateQuoteTemplatePropTests"; "SafeChecker"; "MetaRocq"], name).
Definition corelib file name : kername := (MPfile [file; "Init"; "Corelib"], name).

Fixpoint decl_and_before (kn : kername) (l : Ast.Env.global_declarations)
  : option (Ast.Env.global_decl × Ast.Env.global_declarations) :=
  match l with
  | [] => None
  | (k, d) :: l => if eqb k kn then Some (d, l) else decl_and_before kn l
  end.

Definition dummy_decl : Ast.Env.global_decl :=
  Ast.Env.InductiveDecl (Ast.Env.Build_mutual_inductive_body Finite 0 0 [] [] Monomorphic_ctx None).
Definition prop_worker := direct_inductive false inductive_test_guard.

MetaRocq Quote Recursively Definition q_wrap_true := (wrap True).
Definition wrap_true_kn := here "wrap@Prop".
Definition wrap_true_univs := Ast.Env.universes (fst q_wrap_true).
Definition wrap_true_retro := Ast.Env.retroknowledge (fst q_wrap_true).
Definition wrap_true_split := Eval vm_compute in decl_and_before wrap_true_kn (Ast.Env.declarations (fst q_wrap_true)).
Definition wrap_true_decl := Eval vm_compute in option_get dummy_decl (option_map fst wrap_true_split).
Definition wrap_true_before := Eval vm_compute in option_get [] (option_map snd wrap_true_split).
Example wrap_true_found : match wrap_true_split with Some _ => true | None => false end = true.
Proof. reflexivity. Qed.
Example wrap_true_accepted :
  direct_global_declaration false quot_test_guard prop_worker wrap_true_univs wrap_true_retro
    wrap_true_before wrap_true_kn wrap_true_decl ↦ Some wrap_true_decl.
Proof. quot_step. Qed.

MetaRocq Quote Recursively Definition q_prod_true := (prod True True).
Definition prod_true_kn := corelib "Datatypes" "prod@Prop".
Definition prod_true_univs := Ast.Env.universes (fst q_prod_true).
Definition prod_true_retro := Ast.Env.retroknowledge (fst q_prod_true).
Definition prod_true_split := Eval vm_compute in decl_and_before prod_true_kn (Ast.Env.declarations (fst q_prod_true)).
Definition prod_true_decl := Eval vm_compute in option_get dummy_decl (option_map fst prod_true_split).
Definition prod_true_before := Eval vm_compute in option_get [] (option_map snd prod_true_split).
Example prod_true_found : match prod_true_split with Some _ => true | None => false end = true.
Proof. reflexivity. Qed.
Example prod_true_accepted :
  direct_global_declaration false quot_test_guard prop_worker prod_true_univs prod_true_retro
    prod_true_before prod_true_kn prod_true_decl ↦ Some prod_true_decl.
Proof. quot_step. Qed.

MetaRocq Quote Recursively Definition q_tm2_true := (tm2 True nat).
Definition tm2_true_kn := here "tm2@Prop".
Definition tm2_true_univs := Ast.Env.universes (fst q_tm2_true).
Definition tm2_true_retro := Ast.Env.retroknowledge (fst q_tm2_true).
Definition tm2_true_split := Eval vm_compute in decl_and_before tm2_true_kn (Ast.Env.declarations (fst q_tm2_true)).
Definition tm2_true_decl := Eval vm_compute in option_get dummy_decl (option_map fst tm2_true_split).
Definition tm2_true_before := Eval vm_compute in option_get [] (option_map snd tm2_true_split).
Example tm2_true_found : match tm2_true_split with Some _ => true | None => false end = true.
Proof. reflexivity. Qed.
Example tm2_true_accepted :
  direct_global_declaration false quot_test_guard prop_worker tm2_true_univs tm2_true_retro
    tm2_true_before tm2_true_kn tm2_true_decl ↦ Some tm2_true_decl.
Proof. quot_step. Qed.

MetaRocq Quote Recursively Definition q_unwrap_true := unwrap_true.
Definition unwrap_true_kn := here "unwrap_true".
Definition unwrap_true_univs := Ast.Env.universes (fst q_unwrap_true).
Definition unwrap_true_retro := Ast.Env.retroknowledge (fst q_unwrap_true).
Definition unwrap_true_split := Eval vm_compute in decl_and_before unwrap_true_kn (Ast.Env.declarations (fst q_unwrap_true)).
Definition unwrap_true_decl := Eval vm_compute in option_get dummy_decl (option_map fst unwrap_true_split).
Definition unwrap_true_before := Eval vm_compute in option_get [] (option_map snd unwrap_true_split).
Example unwrap_true_found : match unwrap_true_split with Some _ => true | None => false end = true.
Proof. reflexivity. Qed.
Example unwrap_true_accepted :
  direct_global_declaration false quot_test_guard prop_worker unwrap_true_univs unwrap_true_retro
    unwrap_true_before unwrap_true_kn unwrap_true_decl ↦ Some unwrap_true_decl.
Proof. quot_step. Qed.

MetaRocq Quote Recursively Definition q_wrap_true_nat := wrap_true_nat.
Definition wrap_true_nat_kn := here "wrap_true_nat".
Definition wrap_true_nat_univs := Ast.Env.universes (fst q_wrap_true_nat).
Definition wrap_true_nat_retro := Ast.Env.retroknowledge (fst q_wrap_true_nat).
Definition wrap_true_nat_split := Eval vm_compute in decl_and_before wrap_true_nat_kn (Ast.Env.declarations (fst q_wrap_true_nat)).
Definition wrap_true_nat_decl := Eval vm_compute in option_get dummy_decl (option_map fst wrap_true_nat_split).
Definition wrap_true_nat_before := Eval vm_compute in option_get [] (option_map snd wrap_true_nat_split).
Example wrap_true_nat_found : match wrap_true_nat_split with Some _ => true | None => false end = true.
Proof. reflexivity. Qed.
Example wrap_true_nat_accepted :
  direct_global_declaration false quot_test_guard prop_worker wrap_true_nat_univs wrap_true_nat_retro
    wrap_true_nat_before wrap_true_nat_kn wrap_true_nat_decl ↦ Some wrap_true_nat_decl.
Proof. quot_step. Qed.

MetaRocq Quote Recursively Definition q_fst_true := fst_true.
Definition fst_true_kn := here "fst_true".
Definition fst_true_univs := Ast.Env.universes (fst q_fst_true).
Definition fst_true_retro := Ast.Env.retroknowledge (fst q_fst_true).
Definition fst_true_split := Eval vm_compute in decl_and_before fst_true_kn (Ast.Env.declarations (fst q_fst_true)).
Definition fst_true_decl := Eval vm_compute in option_get dummy_decl (option_map fst fst_true_split).
Definition fst_true_before := Eval vm_compute in option_get [] (option_map snd fst_true_split).
Example fst_true_found : match fst_true_split with Some _ => true | None => false end = true.
Proof. reflexivity. Qed.
Example fst_true_accepted :
  direct_global_declaration false quot_test_guard prop_worker fst_true_univs fst_true_retro
    fst_true_before fst_true_kn fst_true_decl ↦ Some fst_true_decl.
Proof. quot_step. Qed.
