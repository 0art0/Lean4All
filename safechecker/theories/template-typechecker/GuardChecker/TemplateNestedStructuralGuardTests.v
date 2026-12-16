(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuardTests.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateNestedStructuralGuard TemplateDirectListGuard TemplateLeanGuard.
Import ListNotations.

Local Definition run defs :=
  match trans_global_decls g_env.(declarations) with
  | Some ds => nested_structural_fix_guard (stage_completed ds)
      (map template_erased_definition defs)
  | None => false
  end.

Example accepts_successor_field : run structural = true.
Proof. vm_compute. reflexivity. Qed.

Example rejects_unverified_functional_field : run functional = false.
Proof. vm_compute. reflexivity. Qed.

Example rejects_nondecreasing_or_unsaturated_calls :
  forallb (fun defs => negb (run defs))
    [on_itself; on_bigger; on_scrutinee; on_outer; unapplied; under_applied; no_lambda]
    = true.
Proof. vm_compute. reflexivity. Qed.

Example arity_does_not_authorize_forcing :
  let ctx := [FunctionalField 1 [0]] in
  descends 0 (observe (stage_completed []) ctx (Ast.tRel 0)) = false /\
  descends 0 (observe (stage_completed []) ctx (Ast.tApp (Ast.tRel 0) [Ast.tRel 1])) = false /\
  descends 0 (observe (stage_completed []) ctx (Ast.tApp (Ast.tRel 0) [Ast.tRel 1; Ast.tRel 2])) = false.
Proof. repeat split; reflexivity. Qed.

(* In the successor branch the helper receives either its field or the
   original scrutinee. In the helper body, index 4 is the outer fixpoint
   and index 1 is the helper itself. *)
Local Definition nested_helper_call helper_argument callee :=
  let helper := tFix (fix1 0 (lam (app (tRel callee) (tRel 0)))) 0 in
  fix1 0 (lam (case_nat (tRel 0) (app helper (tRel helper_argument)))).

Example nested_helper_inherits_strict_argument :
  run (nested_helper_call 0 4) = true.
Proof. vm_compute. reflexivity. Qed.

Example nested_helper_cannot_treat_outer_scrutinee_as_strict :
  run (nested_helper_call 1 4) = false.
Proof. vm_compute. reflexivity. Qed.

Example nested_helper_checks_descent_from_its_own_argument :
  run (nested_helper_call 0 1) = false.
Proof. vm_compute. reflexivity. Qed.

(** Guard-only fixtures. As in [g_env], annotations are dummy values.
    The existing [vec] test block supplies a nullary and a binary constructor.
    The authorized callback must get exactly the first field of the latter. *)
From MetaRocq.Common Require Import BasicAst Universes Kernames.

Module FoldTests.
Local Definition dummy := Ast.tSort g_sort.
Local Definition lambda := Ast.tLambda g_name dummy.

(** At depth one, index zero is local and index one may be recursive.
    A rule which ignores its argument must never hide a recursive reference. *)
Example expose_local_rule_only :
  let local := Ast.tApp (lambda (Ast.tRel 0)) [Ast.tRel 0] in
  let outer := Ast.tApp (lambda dummy) [Ast.tRel 1] in
  let typed := Ast.tApp (Ast.tLambda g_name (Ast.tRel 1) dummy) [Ast.tRel 0] in
  let nested := Ast.tApp (lambda dummy) [Ast.tApp (Ast.tRel 1) [Ast.tRel 0]] in
  LeanGuard.rule 1 local = Ast.tRel 0 /\
  LeanGuard.rule 1 outer = outer /\
  LeanGuard.rule 1 typed = typed /\
  LeanGuard.rule 1 nested = nested.
Proof. repeat split; reflexivity. Qed.

Local Definition fold (head : nat) :=
  let step := Ast.tApp (Ast.tRel 3)
    [Ast.tRel head; Ast.tRel 0;
      Ast.tApp (Ast.tRel 7) [Ast.tRel 6; Ast.tRel 5; Ast.tRel 4; Ast.tRel 3; Ast.tRel 0]] in
  let body := Ast.tCase
    {| ci_ind := mkInd vec_kn 0; ci_npar := 1; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := [dummy]; Ast.pcontext := [g_name];
       Ast.preturn := dummy; Ast.pinvert := None |} (Ast.tRel 0)
    [{| Ast.bcontext := []; Ast.bbody := Ast.tRel 2 |};
     {| Ast.bcontext := [g_name; g_name]; Ast.bbody := step |}] in
  Ast.tFix [{| TemplateBasicAst.dname := g_name; TemplateBasicAst.dtype := dummy;
      TemplateBasicAst.rarg := 4;
      TemplateBasicAst.dbody := lambda (lambda (lambda (lambda (lambda body)))) |}] 0.

Local Definition declaration head := Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := dummy; Ast.Env.cst_body := Some (fold head);
       Ast.Env.cst_relevance := Relevant; Ast.Env.cst_height := 1;
       Ast.Env.cst_opaque := false; Ast.Env.cst_quot := None;
       Ast.Env.cst_abbrev := false; Ast.Env.cst_universes := Monomorphic_ctx |}.

Local Definition try_fold (enabled : bool) (head arg : nat) :=
  let c := declaration head in
  let step := lambda (lambda (lambda (Ast.tApp (Ast.tRel 4) [Ast.tRel arg]))) in
  match trans_global_decls g_env.(declarations) with
  | Some ds =>
    check_nested_using enabled (stage_completed ((ivec_kn, c) :: ds)) 1
      [Subterm [0] []; Recursive 0 0] []
      (Ast.tApp (Ast.tConst ivec_kn []) [dummy; dummy; dummy; step; Ast.tRel 0])
  | None => false
  end.

Example only_verified_head_descends :
  try_fold true 1 2 = true /\ try_fold false 1 2 = false /\
  try_fold true 1 0 = false /\ try_fold true 1 1 = false /\
  try_fold true 1 3 = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Same constant name, changed callback input. *)
Example changed_eliminator_rejected : try_fold true 0 2 = false.
Proof. vm_compute. reflexivity. Qed.
Example no_functional_or_missing_fields :
  list_fields [Subterm [] [0]; FunctionalField 1 [0]] = Unknown /\
  list_fields [Unknown; Subterm [] [0]] = Unknown /\
  list_fields [Subterm [] [0]; Unknown] = Unknown.
Proof. repeat split; reflexivity. Qed.

(** The outer case binds one field, passed through a beta redex to the
    list eliminator. The callback sees IH, tail, head, lambda argument,
    field and major before the block. *)
Local Definition member arg callee :=
  let call := Ast.tApp (Ast.tRel callee) [Ast.tRel arg] in
  let step := lambda (lambda (lambda call)) in
  let elim := Ast.tApp (Ast.tConst ivec_kn []) [dummy;dummy;dummy;step;Ast.tRel 0] in
  let branch := Ast.tApp (lambda elim) [Ast.tRel 0] in
  let body := Ast.tCase
    {| ci_ind := mkInd nat_kn 0; ci_npar := 0; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [g_name];
       Ast.preturn := dummy; Ast.pinvert := None |} (Ast.tRel 0)
    [{| Ast.bcontext := []; Ast.bbody := dummy |};
     {| Ast.bcontext := [g_name]; Ast.bbody := branch |}] in
  {| TemplateBasicAst.dname := g_name;
     TemplateBasicAst.dtype := Ast.tProd g_name (Ast.tInd (mkInd nat_kn 0) []) dummy;
     TemplateBasicAst.rarg := 0; TemplateBasicAst.dbody := lambda body |}.

Local Definition direct head defs :=
  match trans_global_decls g_env.(declarations) with
  | Some ds => DirectList.guard 0 (stage_completed ((ivec_kn, declaration head) :: ds)) defs
  | None => false
  end.

Example direct_list_callbacks :
  direct 1 [member 2 6] = true /\
  direct 1 [member 2 6; member 2 7] = true /\
  direct 1 [member 2 6; member 0 7] = false /\
  direct 1 [member 2 7] = false /\
  direct 0 [member 2 6] = false /\
  direct 1 [member 0 6] = false /\
  direct 1 [member 1 6] = false /\
  direct 1 [member 5 6] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** In a second case, the field is at index zero, the outer major at
    three, and the block begins at four. No fold is present. *)
Local Definition split_field subject branch :=
  Ast.tCase
    {| ci_ind := mkInd nat_kn 0; ci_npar := 0; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [g_name];
       Ast.preturn := dummy; Ast.pinvert := None |} subject
    [{| Ast.bcontext := []; Ast.bbody := dummy |};
     {| Ast.bcontext := [g_name]; Ast.bbody := branch |}].

Local Definition case_member arg callee :=
  let call := Ast.tApp (Ast.tRel callee) [Ast.tRel arg] in
  let inner := lambda (split_field (Ast.tRel 0) call) in
  let outer := split_field (Ast.tRel 0) (Ast.tApp inner [Ast.tRel 0]) in
  {| TemplateBasicAst.dname := g_name;
     TemplateBasicAst.dtype := Ast.tProd g_name (Ast.tInd (mkInd nat_kn 0) []) dummy;
     TemplateBasicAst.rarg := 0; TemplateBasicAst.dbody := lambda outer |}.

Example case_path_requires_descent :
  direct 1 [] = false /\
  direct 1 [case_member 0 4] = true /\
  direct 1 [case_member 3 4] = false /\
  direct 1 [case_member 0 5] = false /\
  direct 1 [case_member 0 4; case_member 3 5] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example case_path_without_fold :
  match trans_global_decls g_env.(declarations) with
  | Some ds => list_guard_route 0 (stage_completed ds) false [case_member 0 4]
  | None => Rejected
  end = CasePath.
Proof. vm_compute. reflexivity. Qed.
(** In the helper branch, the inner major is at index one, the helper
    at two, the original major at four and the enclosing function at
    five. In particular index one can be smaller than the original
    major while still being an invalid argument to the helper itself. *)
Local Definition unary body :=
  {| TemplateBasicAst.dname := g_name;
     TemplateBasicAst.dtype := Ast.tProd g_name (Ast.tInd (mkInd nat_kn 0) []) dummy;
     TemplateBasicAst.rarg := 0; TemplateBasicAst.dbody := lambda body |}.

Local Definition local_fix incoming inner outer :=
  let call n i := Ast.tApp (Ast.tRel n) [Ast.tRel i] in
  let branch := Ast.tApp (Ast.tRel 0) [call 2 inner; call 5 outer] in
  let d := unary (split_field (Ast.tRel 0) branch) in
  unary (split_field (Ast.tRel 0) (Ast.tApp (Ast.tFix [d] 0) [Ast.tRel incoming])).

Example local_and_enclosing_majors :
  direct 1 [local_fix 0 0 1] = true /\
  direct 1 [local_fix 0 1 1] = false /\
  direct 1 [local_fix 1 0 1] = false /\
  direct 1 [local_fix 0 0 4] = false /\
  direct 1 [local_fix 1 0 0] = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example enclosing_reference_requires_a_binder :
  match trans_global_decls g_env.(declarations) with
  | Some ds =>
    DirectList.guard 1 (stage_completed ds) [case_member 0 5] = true /\
    DirectList.guard 1 (stage_completed ds) [case_member 0 6] = false /\
    DirectList.guard 1 (stage_completed ds) [case_member 3 4] = false
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The argument of the unapplied lambda has unknown provenance. A bare
    function receives no descent privilege, even at its exact arity. *)
Local Definition under_lambda actual :=
  DirectList.scan 0 (stage_completed []) [0] true [FunctionalField 1 [0]] []
    (lambda (Ast.tApp (Ast.tRel 2) [actual])).

Example raw_function_rejected :
  under_lambda (Ast.tApp (Ast.tRel 1) [Ast.tRel 0]) = false /\
  under_lambda (Ast.tRel 0) = false /\
  under_lambda (Ast.tRel 1) = false /\
  under_lambda (Ast.tApp (Ast.tRel 1) []) = false /\
  under_lambda (Ast.tApp (Ast.tRel 1) [Ast.tRel 0; Ast.tRel 0]) = false /\
  under_lambda (Ast.tApp (Ast.tRel 1) [Ast.tRel 2]) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The original direct checker still handles this recursive function. *)
Example functional_requires_original_guard :
  direct 1 (map template_erased_definition functional) = false.
Proof. vm_compute. reflexivity. Qed.
(** A nested auxiliary may itself start with an authenticated fold. *)
Local Definition fold_member arg :=
  let step := lambda (lambda (lambda (Ast.tApp (Ast.tRel 4) [Ast.tRel arg]))) in
  unary (Ast.tApp (Ast.tConst ivec_kn []) [dummy;dummy;dummy;step;Ast.tRel 0]).

Example major_fold :
  direct 1 [fold_member 2] = true /\
  direct 0 [fold_member 2] = false /\
  direct 1 [fold_member 0] = false /\
  direct 1 [fold_member 1] = false /\
  direct 1 [fold_member 3] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.
End FoldTests.
