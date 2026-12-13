(* Distributed under the terms of the MIT license. *)
(** Run 255, T3/T4: blocks nested through containers, checked by
    booleans.  The environments [list; rose] and [list; ALE-copy; Tk] have
    a model from [on_global_decls] alone ([env_model_wf_nested]), with no
    hand-supplied shape data.  The fixtures are copied from
    [ModelFamTests] and [ModelBlockNTests]. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape PositivityShape SupportedSpec SupportedDec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SetModel Require Import PositivityInst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedShape.

Module ModelNestedShapeTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShape.ModelNestedShape Z C.
Import L.
Set Default Goal Selector "!".

(** ** Fixtures *)
Definition bn (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.

Definition list_kn : kername := (MPfile ["SetModelR247"], "list").
Definition list_ind : inductive := mkInd list_kn 0.
Definition list_tA : term := tSort Sort.type1.
Definition list_nil : constructor_body :=
  {| cstr_name := "nil"; cstr_args := []; cstr_indices := []; cstr_type := list_tA; cstr_arity := 0 |}.
Definition list_cons : constructor_body :=
  {| cstr_name := "cons";
     cstr_args := [vass (bn "l") Sort.type1 (tInd list_ind [] [tRel 1]); vass (bn "a") Sort.type1 (tRel 0)];
     cstr_indices := []; cstr_type := list_tA; cstr_arity := 2 |}.
Definition list_body : one_inductive_body :=
  {| ind_name := "list"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tProd (bn "A") (Sort.super Sort.type1) (Sort.super Sort.type1) list_tA list_tA;
     ind_type_sort := Sort.super (Sort.super Sort.type1); ind_kelim := Some IntoAny;
     ind_ctors := [list_nil; list_cons]; ind_projs := []; ind_relevance := Relevant |}.
Definition list_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass (bn "A") (Sort.super Sort.type1) list_tA];
     ind_bodies := [list_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition rose_kn : kername := (MPfile ["SetModelR247"], "rose").
Definition rose_ind : inductive := mkInd rose_kn 0.
Definition rose_node : constructor_body :=
  {| cstr_name := "node";
     cstr_args := [vass (bn "ts") Sort.type0 (tInd list_ind [] [tInd rose_ind [] []]);
                   vass (bn "x") Sort.type0 (tRel 0);
                   vass (bn "A") (Sort.super Sort.type0) (tSort Sort.type0)];
     cstr_indices := []; cstr_type := tSort Sort.type1; cstr_arity := 3 |}.
Definition rose_body : one_inductive_body :=
  {| ind_name := "rose"; ind_indices := []; ind_sort := Sort.type1;
     ind_type := tSort Sort.type1; ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [rose_node]; ind_projs := [];
     ind_relevance := Relevant |}.
Definition rose_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [rose_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition ale_kn : kername := (MPfile ["SetModelR251"], "ALE").
Definition ale_ind : inductive := mkInd ale_kn 0.
Definition ale_Pty : term :=
  tProd (bn "Γ") Sort.type1 (Sort.super Sort.type1) (tInd list_ind [] [tRel 0])
    (tProd (bn "x") Sort.type1 (Sort.super Sort.type1) (tRel 1) (tSort Sort.type1)).
Definition ale_nil : constructor_body :=
  {| cstr_name := "ale_nil"; cstr_args := []; cstr_indices := [tConstruct list_ind 0 [] [tRel 1]];
     cstr_type := tSort Sort.type1; cstr_arity := 0 |}.
Definition ale_papp : term :=
  tApp (bn "x") Sort.type1 (Sort.super Sort.type1) (tRel 4) (tSort Sort.type1)
    (tApp (bn "Γ") Sort.type1 (Sort.super Sort.type1) (tInd list_ind [] [tRel 4])
       (tProd (bn "x") Sort.type1 (Sort.super Sort.type1) (tRel 5) (tSort Sort.type1)) (tRel 3) (tRel 2))
    (tRel 1).
Definition ale_cons : constructor_body :=
  {| cstr_name := "ale_cons";
     cstr_args := [vass (bn "p") Sort.type1 ale_papp;
                   vass (bn "r") Sort.type1 (tInd ale_ind [] [tRel 3; tRel 2; tRel 1]);
                   vass (bn "a") Sort.type1 (tRel 2);
                   vass (bn "Γ") Sort.type1 (tInd list_ind [] [tRel 1])];
     cstr_indices := [tConstruct list_ind 1 [] [tRel 5; tRel 2; tRel 3]];
     cstr_type := tSort Sort.type1; cstr_arity := 4 |}.
Definition ale_body : one_inductive_body :=
  {| ind_name := "ALE"; ind_indices := [vass (bn "l") Sort.type1 (tInd list_ind [] [tRel 1])];
     ind_sort := Sort.type1;
     ind_type := tProd (bn "A") (Sort.super Sort.type1) (Sort.super Sort.type1) list_tA
                   (tProd (bn "P") (Sort.super Sort.type1) (Sort.super Sort.type1) ale_Pty
                      (tProd (bn "l") Sort.type1 (Sort.super Sort.type1) (tInd list_ind [] [tRel 1]) (tSort Sort.type1)));
     ind_type_sort := Sort.super (Sort.super Sort.type1);
     ind_kelim := Some IntoAny; ind_ctors := [ale_nil; ale_cons]; ind_projs := []; ind_relevance := Relevant |}.
Definition ale_dP : context_decl := vass (bn "P") (Sort.super Sort.type1) ale_Pty.
Definition ale_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2;
     ind_params := [ale_dP; vass (bn "A") (Sort.super Sort.type1) list_tA];
     ind_bodies := [ale_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.


Definition tk_kn : kername := (MPfile ["SetModelR251"], "Tk").
Definition tk_ind : inductive := mkInd tk_kn 0.
Definition tk_lT : term := tInd list_ind [] [tSort Sort.type0].
Definition tk_lam : term :=
  tLambda (bn "Γ'") Sort.type1 (Sort.super Sort.type1) tk_lT
    (tProd (bn "x") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1))
    (tLambda (bn "j") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1)
       (tInd tk_ind [] [tRel 1; tRel 0])).
Definition tk_fld : term := tInd ale_ind [] [tSort Sort.type0; tk_lam; tRel 1].
Definition tk_c : constructor_body :=
  {| cstr_name := "c";
     cstr_args := [vass (bn "r") Sort.type1 (tInd tk_ind [] [tRel 2; tRel 1]); vass (bn "a") Sort.type1 tk_fld;
                   vass (bn "t") (Sort.super Sort.type0) (tSort Sort.type0); vass (bn "Γ") Sort.type1 tk_lT];
     cstr_indices := [tRel 3; tRel 2]; cstr_type := tSort Sort.type1; cstr_arity := 4 |}.
Definition tk_body : one_inductive_body :=
  {| ind_name := "Tk"; ind_indices := [vass (bn "t") (Sort.super Sort.type0) (tSort Sort.type0); vass (bn "Γ") Sort.type1 tk_lT];
     ind_sort := Sort.type1;
     ind_type := tProd (bn "Γ") Sort.type1 (Sort.super Sort.type1) tk_lT
                   (tProd (bn "t") (Sort.super Sort.type0) (Sort.super Sort.type1) (tSort Sort.type0) (tSort Sort.type1));
     ind_type_sort := Sort.super Sort.type1;
     ind_kelim := Some IntoAny; ind_ctors := [tk_c]; ind_projs := []; ind_relevance := Relevant |}.
Definition tk_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [tk_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.


Definition env_lr : global_declarations :=
  [(rose_kn, InductiveDecl rose_mdecl); (list_kn, InductiveDecl list_mdecl)].
Definition env_lat : global_declarations :=
  [(tk_kn, InductiveDecl tk_mdecl); (ale_kn, InductiveDecl ale_mdecl); (list_kn, InductiveDecl list_mdecl)].

(** The registered containers: [list] at its parameter, [ALE] at its
    predicate [P] (position 1, a family over [Γ : list A] and [x : A]). *)
Lemma env_lat_cs : map (fun c => (c.(ce_kn), c.(ce_p1), c.(ce_nq))) (cs_of env_lat) =
  [(ale_kn, 1, 0); (list_kn, 0, 0)].
Proof. vm_compute. reflexivity. Qed.

(** ** T3: the nested shapes, by computation *)

Lemma lr_cont : cont_okb env_lr.
Proof. vm_compute. reflexivity. Qed.
Lemma lat_cont : cont_okb env_lat.
Proof. vm_compute. reflexivity. Qed.

Lemma rose_shape_auto {cf : checker_flags} univs retro :
  GMB.nested_shape (g:=genv_of [(list_kn, InductiveDecl list_mdecl)]) univs retro rose_kn rose_mdecl
    [(list_kn, InductiveDecl list_mdecl)].
Proof. apply (nested_shape_auto univs retro _ _ _ lr_cont). vm_compute. reflexivity. Qed.

Lemma tk_shape_auto {cf : checker_flags} univs retro :
  GMB.nested_shape (g:=genv_of (tl env_lat)) univs retro tk_kn tk_mdecl (tl env_lat).
Proof. apply (nested_shape_auto univs retro _ _ _ lat_cont). vm_compute. reflexivity. Qed.

(** ** T4 milestone: the models, from [on_global_decls] alone *)

Definition r_univs : ContextSet.t := ContextSet.empty.

Lemma r_univs_ok {cf : checker_flags} : on_global_univs r_univs.
Proof.
  split; [|split].
  - intros c hc. cbn in hc. apply UnivConstraintSet.empty_spec in hc. destruct hc.
  - intros l hl. cbn in hl. unfold global_levels in hl. apply LevelSet.union_spec in hl.
    destruct hl as [hl|hl]; [cbn in hl; apply LevelSet.empty_spec in hl; destruct hl|].
    apply LevelSet.singleton_spec in hl. subst l. reflexivity.
  - exists {| valuation_mono := fun _ => 1%positive; valuation_poly := fun _ => 0 |}.
    intros c hc. apply UnivConstraintSet.empty_spec in hc. destruct hc.
Qed.

Theorem list_rose_env_model_auto {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} :
  on_global_decls (lift_typing typing) r_univs Retroknowledge.empty env_lr ->
  env_model (mk_global_env r_univs env_lr Retroknowledge.empty).
Proof.
  intros hdecls.
  exact (env_model_wf_nested (fun _ _ => False) r_univs Retroknowledge.empty env_lr eq_refl
    (fun _ _ _ _ _ _ hf _ => match hf with end) r_univs_ok hdecls lr_cont
    ltac:(vm_compute; reflexivity) I).
Qed.

Theorem list_ale_tk_env_model_auto {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} :
  on_global_decls (lift_typing typing) r_univs Retroknowledge.empty env_lat ->
  env_model (mk_global_env r_univs env_lat Retroknowledge.empty).
Proof.
  intros hdecls.
  exact (env_model_wf_nested (fun _ _ => False) r_univs Retroknowledge.empty env_lat eq_refl
    (fun _ _ _ _ _ _ hf _ => match hf with end) r_univs_ok hdecls lat_cont
    ltac:(vm_compute; reflexivity) I).
Qed.

(** The same at the production criterion of PCUIC. *)
Section Pcuic.
#[local] Instance pcuic_pc {cf : checker_flags} {gc : GuardChecker} : PositivityCriterion := pcuic_positivity_criterion.

Theorem list_ale_tk_env_model_pcuic {cf : checker_flags} {gc : GuardChecker}
  {gcc : GuardCheckerCorrect} {gsh : GuardShape} :
  on_global_decls (lift_typing typing) r_univs Retroknowledge.empty env_lat ->
  env_model (mk_global_env r_univs env_lat Retroknowledge.empty).
Proof. exact list_ale_tk_env_model_auto. Qed.

Theorem list_rose_env_model_pcuic {cf : checker_flags} {gc : GuardChecker}
  {gcc : GuardCheckerCorrect} {gsh : GuardShape} :
  on_global_decls (lift_typing typing) r_univs Retroknowledge.empty env_lr ->
  env_model (mk_global_env r_univs env_lr Retroknowledge.empty).
Proof. exact list_rose_env_model_auto. Qed.
End Pcuic.


End ModelNestedShapeTests.
