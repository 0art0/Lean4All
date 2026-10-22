(* Distributed under the terms of the MIT license. *)
(** Finite runs of the one-context conversion, observed to a bounded depth. *)
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTestFixtures.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
Module E := Ast.Env.

Definition run Γ t u :=
 observe (Untyped.step [] template_exact_universes) 200 (untyped_conv Γ t u).
Definition anon := mkBindAnn nAnon Relevant.
Definition type0 := tSort Sort.type0.

(** [A : Type, a : A, b : A]. *)
Definition Γ_ab := [E.vass anon (tRel 1); E.vass anon (tRel 0); E.vass anon type0].
(** [P : SProp, p : P, q : P]. *)
Definition Γ_pq := [E.vass (mkBindAnn nAnon Irrelevant) (tRel 1);
  E.vass (mkBindAnn nAnon Irrelevant) (tRel 0); E.vass anon (tSort sSProp)].
(** [f : Type -> Type]. *)
Definition Γ_f := [E.vass anon (tProd anon type0 type0)].

Example distinct_variables : run Γ_ab (tRel 0) (tRel 1) = Some (Some false).
Proof. vm_compute. reflexivity. Qed.

Example proofs_are_irrelevant : run Γ_pq (tRel 0) (tRel 1) = Some (Some true).
Proof. vm_compute. reflexivity. Qed.

Example beta : run Γ_ab (tApp (tLambda anon (tRel 2) (tRel 0)) [tRel 1]) (tRel 1)
  = Some (Some true).
Proof. vm_compute. reflexivity. Qed.

Example function_eta :
  run Γ_f (tRel 0) (tLambda anon type0 (tApp (tRel 1) [tRel 0])) = Some (Some true).
Proof. vm_compute. reflexivity. Qed.

(** * Record eta, through the projection fixtures of the direct checker. *)
From MetaRocq.SafeChecker Require Import TemplateDirectCheckHeadTests TemplateDirectCheckProjectionTests.
Local Open Scope string_scope.

Definition run_in Σ Γ t u :=
 observe (Untyped.step Σ template_exact_universes) 200 (untyped_conv Γ t u).

(** [DirectPack] has two fields; [x : DirectPack]. *)
Definition pack_mk x := tApp (tConstruct projection_pack 0 [])
  [tProj projection_first x; tProj projection_second x].

Example record_eta :
  run_in projection_declarations projection_context (tRel 0) (pack_mk (tRel 0)) = Some (Some true).
Proof. vm_compute. reflexivity. Qed.

Example record_eta_symmetric :
  run_in projection_declarations projection_context (pack_mk (tRel 0)) (tRel 0) = Some (Some true).
Proof. vm_compute. reflexivity. Qed.

(** Two distinct variables of a record type with fields are distinct. *)
Definition two_packs := Ast.Env.vass heads_name (tInd projection_pack []) :: projection_context.
Example record_fields_differ :
  run_in projection_declarations two_packs (tRel 0) (tRel 1) = Some (Some false).
Proof. vm_compute. reflexivity. Qed.

(** [DirectUnit] has one constructor and no field: every two inhabitants
    are convertible, with nothing to descend into. *)
Definition two_units := [Ast.Env.vass heads_name (tInd heads_unit []);
  Ast.Env.vass heads_name (tInd heads_unit [])].
Example unit_like :
  run_in heads_declarations two_units (tRel 0) (tRel 1) = Some (Some true).
Proof. vm_compute. reflexivity. Qed.

(** * Congruence on matches and fixpoints. *)
Definition box_case (brs : list (branch term)) :=
  tCase {| ci_ind := heads_box; ci_npar := 1; ci_relevance := Relevant |}
    {| puinst := []; pparams := [type0]; pcontext := [heads_name];
       preturn := type0; pinvert := Some [] |} (tRel 0) brs.
Definition box_context := [Ast.Env.vass heads_name (tApp (tInd heads_box []) [type0])].
Example case_congruence :
  run_in heads_declarations box_context
    (box_case [{| bcontext := [heads_name]; bbody := tRel 0 |}])
    (box_case [{| bcontext := [heads_name]; bbody := tApp (tLambda heads_name type0 (tRel 0)) [tRel 0] |}])
  = Some (Some true).
Proof. vm_compute. reflexivity. Qed.
Example case_branches_differ :
  run_in heads_declarations box_context
    (box_case [{| bcontext := [heads_name]; bbody := tRel 0 |}])
    (box_case [{| bcontext := [heads_name]; bbody := type0 |}])
  = Some (Some false).
Proof. vm_compute. reflexivity. Qed.

Definition id_fix body := tFix [{| dname := heads_name; dtype := tProd heads_name type0 type0;
  dbody := body; rarg := 0 |}] 0.
Example fix_congruence :
  run_in heads_declarations [] (id_fix (tLambda heads_name type0 (tRel 0)))
    (id_fix (tLambda heads_name type0 (tApp (tLambda heads_name type0 (tRel 0)) [tRel 0])))
  = Some (Some true).
Proof. vm_compute. reflexivity. Qed.
