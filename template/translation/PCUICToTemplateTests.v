(* Distributed under the terms of the MIT license. *)
(** Regression examples for annotation erasure and application flattening. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Stdlib Require Import Uint63 ssreflect.

Section Erasure.
Context (kn : kername) (ind : inductive) (pr : projection).
Definition na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition ina : aname := {| binder_name := nNamed "p"; binder_relevance := Irrelevant |}.
Definition A := P.tSort Sort.type0.
Definition B := P.tSort sSProp.
Definition U := [Universe.succ (Universe.make LevelExpr.set)].
Definition app f a := P.tApp na Sort.type0 sProp A B f a.

Example nested_applications_flatten :
  trans (app (app (P.tRel 0) (P.tRel 1)) (P.tRel 2)) =
  T.tApp (T.tRel 0) [T.tRel 1; T.tRel 2].
Proof. reflexivity. Qed.

Example applied_constructor_and_outer_application :
  trans (app (P.tConstruct ind 2 U [P.tRel 0; A]) (P.tRel 1)) =
  T.tApp (T.tConstruct ind 2 U) [T.tRel 0; T.tSort Sort.type0; T.tRel 1].
Proof. reflexivity. Qed.

Example zero_argument_constructor_is_bare :
  trans (P.tConstruct ind 0 [] []) = T.tConstruct ind 0 [].
Proof. reflexivity. Qed.

Example applied_inductive :
  trans (P.tInd ind U [A; P.tRel 0]) =
  T.tApp (T.tInd ind U) [T.tSort Sort.type0; T.tRel 0].
Proof. reflexivity. Qed.

Example lambda_discards_result_type_and_sorts :
  trans (P.tLambda na sSProp sProp A B (P.tRel 0)) =
  T.tLambda na (T.tSort Sort.type0) (T.tRel 0).
Proof. reflexivity. Qed.

Example product_keeps_both_types :
  trans (P.tProd ina sProp sSProp A B) =
  T.tProd ina (T.tSort Sort.type0) (T.tSort sSProp).
Proof. reflexivity. Qed.

Example let_discards_result_type :
  trans (P.tLetIn na sSProp (P.tRel 2) A (P.tRel 0) B) =
  T.tLetIn na (T.tRel 2) (T.tSort Sort.type0) (T.tRel 0).
Proof. reflexivity. Qed.

Example irrelevant_binder_and_proof_term_are_retained :
  trans (P.tLambda ina sSProp sSProp B B (P.tRel 0)) =
  T.tLambda ina (T.tSort sSProp) (T.tRel 0).
Proof. reflexivity. Qed.

Definition pred : P.predicate P.term :=
  {| P.puinst := U; P.pparams := [A]; P.pindices := [P.tRel 3]; P.psort := sSProp;
     P.pcontext := [PE.vass ina sSProp B; PE.vdef na sProp (P.tRel 0) A];
     P.preturn := P.tRel 1 |}.
Definition br : P.branch P.term :=
  {| P.bcontext := [PE.vdef ina sSProp (P.tRel 0) B; PE.vass na sProp A];
     P.bbody := app (P.tRel 0) (P.tRel 1) |}.
Definition ci := {| ci_ind := ind; ci_npar := 1; ci_relevance := Irrelevant |}.

Example case_keeps_order_relevance_and_binder_count :
  trans (P.tCase ci pred (P.tRel 4) [br]) =
  T.tCase ci
    {| T.puinst := U; T.pparams := [T.tSort Sort.type0];
       T.pcontext := [ina; na]; T.preturn := T.tRel 1; T.pinvert := Some [T.tRel 3] |}
    (T.tRel 4)
    [{| T.bcontext := [ina; na]; T.bbody := T.tApp (T.tRel 0) [T.tRel 1] |}].
Proof. reflexivity. Qed.

Example projection_discards_instance_parameters_and_sort :
  trans (P.tProj pr U [A; B] sSProp (P.tInd ind U [A])) =
  T.tProj pr (T.tApp (T.tInd ind U) [T.tSort Sort.type0]).
Proof. reflexivity. Qed.

Definition fd : BasicAst.def sort P.term :=
  {| BasicAst.dname := na; BasicAst.dtype := A;
     BasicAst.dbody := app (P.tRel 0) (P.tRel 1);
     BasicAst.rarg := 1; BasicAst.dsort := sSProp |}.
Definition tfd : TB.def T.term :=
  {| TB.dname := na; TB.dtype := T.tSort Sort.type0;
     TB.dbody := T.tApp (T.tRel 0) [T.tRel 1]; TB.rarg := 1 |}.

Example fixpoint_preserves_recursive_argument :
  trans (P.tFix [fd] 0) = T.tFix [tfd] 0.
Proof. reflexivity. Qed.
Example cofixpoint_preserves_body : trans (P.tCoFix [fd] 0) = T.tCoFix [tfd] 0.
Proof. reflexivity. Qed.

Example primitive_integer_is_preserved :
  trans (P.tInt (Uint63.of_Z 7)) = T.tInt (Uint63.of_Z 7).
Proof. reflexivity. Qed.

Definition arr := {| array_universe := Universe.succ (Universe.make LevelExpr.set);
                    array_type := A; array_default := P.tRel 0;
                    array_value := [app (P.tRel 0) (P.tRel 1)] |}.
Example array_preserves_universe_and_translates_all_elements :
  trans (P.tPrim (prim_array arr)) =
  T.tArray (Universe.succ (Universe.make LevelExpr.set))
    [T.tApp (T.tRel 0) [T.tRel 1]] (T.tRel 0) (T.tSort Sort.type0).
Proof. reflexivity. Qed.

Example local_let_discards_sort :
  trans_local [PE.vdef ina sSProp (P.tRel 0) B] = [TE.vdef ina (T.tRel 0) (T.tSort sSProp)].
Proof. reflexivity. Qed.

Definition cb : PE.constant_body :=
  {| PE.cst_type := A; PE.cst_body := Some (P.tLambda ina sSProp sProp B B (P.tRel 0));
     PE.cst_universes := Monomorphic_ctx; PE.cst_relevance := Irrelevant;
     PE.cst_quot := None ; PE.cst_height := 0; PE.cst_abbrev := false; PE.cst_opaque := false  |}.
Definition env : PE.global_env :=
  {| PE.universes := ContextSet.empty; PE.declarations := [(kn, PE.ConstantDecl cb)];
     PE.retroknowledge := Retroknowledge.empty |}.

Example program_translates_constant_type_body_and_relevance :
  trans_program (env, P.tConst kn U) =
  Some ({| TE.universes := ContextSet.empty;
      TE.declarations := [(kn, TE.ConstantDecl
        {| TE.cst_type := T.tSort Sort.type0;
           TE.cst_body := Some (T.tLambda ina (T.tSort sSProp) (T.tRel 0));
           TE.cst_universes := Monomorphic_ctx; TE.cst_relevance := Irrelevant;
           TE.cst_quot := None ; TE.cst_height := 0; TE.cst_abbrev := false; TE.cst_opaque := false  |})];
      TE.retroknowledge := Retroknowledge.empty |}, T.tConst kn U).
Proof. reflexivity. Qed.

Example case_lifting_keeps_predicate_and_branch_binding_depths :
  trans (P.lift 2 0 (P.tCase ci pred (P.tRel 4) [br])) =
  T.lift 2 0 (trans (P.tCase ci pred (P.tRel 4) [br])).
Proof. reflexivity. Qed.
(** Mutual arities are stored in reverse order, below existing binders. *)
Example mutual_block_arity_order :
  abstract_inductive_block kn 2 0 U (T.tInd (mkInd kn 0) U) = T.tRel 1 /\
  abstract_inductive_block kn 2 0 U (T.tInd (mkInd kn 1) U) = T.tRel 0.
Proof. cbn. rw ?ReflectEq.eqb_refl. split; reflexivity. Qed.

Example block_reference_under_product :
  abstract_inductive_block kn 2 0 U
    (T.tProd na (T.tSort Sort.type0) (T.tApp (T.tInd (mkInd kn 0) U) [T.tRel 0])) =
  T.tProd na (T.tSort Sort.type0) (T.tApp (T.tRel 2) [T.tRel 0]).
Proof. cbn. rw ?ReflectEq.eqb_refl. reflexivity. Qed.

Example block_insertion_preserves_bound_and_shifts_free_variables :
  abstract_inductive_block kn 2 1 U (T.tApp (T.tRel 3) [T.tRel 0]) =
  T.tApp (T.tRel 5) [T.tRel 0].
Proof. reflexivity. Qed.

Definition constructor : PE.constructor_body :=
  {| PE.cstr_name := "c"; PE.cstr_args := [PE.vass na Sort.type0 A];
     PE.cstr_indices := [P.tRel 0]; PE.cstr_arity := 1;
     PE.cstr_type := P.tProd na Sort.type0 Sort.type0 A
       (P.tInd (mkInd kn 0) U [P.tRel 0]) |}.

Example constructor_declaration_binds_its_result_inductive :
  trans_constructor_body kn 1 0 U constructor =
  {| TE.cstr_name := "c"; TE.cstr_args := [TE.vass na (T.tSort Sort.type0)];
     TE.cstr_indices := [T.tRel 0]; TE.cstr_arity := 1;
     TE.cstr_type := T.tProd na (T.tSort Sort.type0) (T.tApp (T.tRel 1) [T.tRel 0]) |}.
Proof. unfold trans_constructor_body, constructor. cbn. rw ?ReflectEq.eqb_refl. reflexivity. Qed.

Example constructor_argument_context_counts_parameters_and_earlier_arguments :
  abstract_block_context kn 2 1 U
    [TE.vass na (T.tApp (T.tInd (mkInd kn 0) U) [T.tRel 1; T.tRel 0]);
     TE.vass ina (T.tApp (T.tInd (mkInd kn 1) U) [T.tRel 0])] =
    [TE.vass na (T.tApp (T.tRel 3) [T.tRel 1; T.tRel 0]);
     TE.vass ina (T.tApp (T.tRel 1) [T.tRel 0])].
Proof. unfold abstract_block_context, TB.map_decl, TE.vass. cbn. rw ?ReflectEq.eqb_refl. reflexivity. Qed.

Definition ib : PE.one_inductive_body :=
  {| PE.ind_name := "I"; PE.ind_indices := []; PE.ind_sort := Sort.type0;
     PE.ind_type := A; PE.ind_type_sort := Sort.type1; PE.ind_kelim := Some IntoAny;
     PE.ind_ctors := [constructor]; PE.ind_projs := []; PE.ind_relevance := Relevant |}.
Definition mb : PE.mutual_inductive_body :=
  {| PE.ind_finite := Finite; PE.ind_npars := 0; PE.ind_npars_rec := 0; PE.ind_params := [];
     PE.ind_bodies := [ib]; PE.ind_universes := Monomorphic_ctx; PE.ind_variance := None |}.

Example global_inductive_retains_other_universe_instances :
  match trans_global_decls [(kn, PE.InductiveDecl mb)] with
  | Some [(_, TE.InductiveDecl d)] =>
    List.map (fun b => List.map TE.cstr_type b.(TE.ind_ctors)) d.(TE.ind_bodies)
  | _ => []
  end = [[T.tProd na (T.tSort Sort.type0)
    (T.tApp (T.tInd (mkInd kn 0) U) [T.tRel 0])]].
Proof.
  unfold trans_global_decls, trans_global_decl, trans_minductive_body,
    trans_one_ind_body, trans_constructor_body, mb, ib, constructor.
  cbn. rw ?ReflectEq.eqb_refl. unfold U. reflexivity. Qed.
Example temporary_arity_is_not_a_template_declaration :
  trans_one_ind_body kn 1 0 U (PE.arities_body ib) = None.
Proof. reflexivity. Qed.

Example temporary_block_is_not_a_template_environment :
  trans_global_decls [(kn, PE.InductiveDecl (PE.arities_decl mb))] = None.
Proof. reflexivity. Qed.
End Erasure.
