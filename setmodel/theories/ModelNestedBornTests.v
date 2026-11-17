(* Distributed under the terms of the MIT license. *)
(** Run 56 (decision F, stage 1) and run 57 (stage 2, capture telescopes): tests of the closed key enumeration and of
    the compiler arm of [NestedMvpBorn.v] (not read by any gate yet).

    - Rose over Box ([nmc_rose_copy_rejected] of [NestedMvpCompileTests.v]):
      [Tree = leaf | node (Rose Tree)], [Rose A = leaf A | node (Box (Rose A))].
      The copy of [Rose Tree] has the field [Box (Rose Tree)]: a key born in a
      copy.  Its argument [Rose Tree] is the parent key itself, so it is
      shared: the born key is [Box] at the reference to the Rose copy.  The
      old compile has an invalid copy, the compile over the closed list has
      valid copies.
    - Copies of copies: [Tree2 = t (Rose2 Tree2)], [Rose2 A = r (Rose A)]:
      three keys (Rose2, Rose born in the Rose2 copy, Box born in the Rose
      copy), valid copies.
    - Refused: the Rose2 environment with [Box] and [Rose] declared NEWER
      than [Rose2] (ill-ordered): the single newest-first walk opens Rose2
      last, the born key [Rose] is never opened, the closure check fails.
      (Ordering alone is not a refusal: when an unopened key adds nothing,
      e.g. Box over Rose in the wrong order, the list is closed.)
    - Regression: ListTree (no born field): the closed list is [mvp_keys],
      the compiled block is literally [mvp_compile]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualSyntaxTests NestedMutualDeclarations
  NestedMutualDeclarationsTests NestedMutualBoxTests NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedRepeatedSpecializationTests NestedMvpCompileTests NestedMvpBorn.

Local Open Scope bs_scope.
#[local] Instance r56_hxf : mvp_hxf := @mvp_hkcusxwnoplcitbdergya_on config.prop_checker_flags.

Definition r56_E1 := nrs_env.1.(declarations).

(** [Rose2 A = r (Rose A)], [Tree2 = t (Rose2 Tree2)] *)
Definition r56_rose2_name : kername := (MPfile [], "Rose2").
Definition r56_rose2_view :=
 {| nbv_name := "Rose2"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("r", ncv_argument nm_name Sort.type0 Sort.type0
       (nfv_constant (tInd nrs_rose [] [tRel 0])) (ncv_result [tRel 1]))] |}.
Definition r56_rose2_block := nested_declaration_block r56_rose2_name Monomorphic_ctx [nmd_parameter] [r56_rose2_view] [].
Definition r56_E2 := (r56_rose2_name, InductiveDecl r56_rose2_block) :: r56_E1.
Definition r56_tree2_view :=
 {| nbv_name := "Tree2"; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant;
    nbv_constructors := [("t", ncv_argument nm_name Sort.type0 Sort.type0
      (nfv_constant (tInd (mkInd r56_rose2_name 0) [] [nrs_tree])) (ncv_result []))] |}.
Definition r56_tree2_block := nested_declaration_block nm_source Monomorphic_ctx [] [r56_tree2_view] [].

(** Ill-ordered: Box and Rose declared newer than Rose2. *)
Definition r56_Ebad := [(nm_target, InductiveDecl nmd_parameter_block); (nrs_rose_name, InductiveDecl nrs_rose_block);
  (r56_rose2_name, InductiveDecl r56_rose2_block)].

Definition r56_line (E : global_declarations) (md : mutual_inductive_body) :=
  let T := mvp_btab_born E nm_source nmb_target md in
  (#|mvp_keys E nm_source nmb_target md|, #|T|, mvp_born_closedb E nmb_target md T,
   mvp_copies_validb_in nm_source nmb_target (mvp_compile E nm_source nmb_target md)
     #|mvp_originals E nm_source nmb_target md| (mvp_npars md) (mvp_copies E nm_source nmb_target md),
   mvp_copies_validb_in nm_source nmb_target (mvp_compile_born E nm_source nmb_target md)
     #|mvp_originals E nm_source nmb_target md| (mvp_npars md) (mvp_copies_born E nm_source nmb_target md)).

(** ** Run 57 (stage 2): born keys with capture telescopes

    Containers (all over the parameter [A : Type0]):
    - [Pair2 (A : Type0) (n : nat) := p : A -> Pair2 A n];
    - [Sing (A : Type0) (a : A) := s : Sing A a];
    - [App (F : nat -> Type0) := a : F O -> App F].
    Wrappers, each nested once in a source tree [Tree := node (W Tree)]:
    - [W2 A := w (n : nat) (Box (Pair2 A n))]: the born [Pair2 Tree n]
      mentions the earlier field [n] of the copy constructor: [n : nat] is
      captured; the reference to its copy then mentions [n], so the born
      [Box] captures [n] as well (keys W2, Pair2, Box);
    - [W4 A := w (n : nat) (App (fun m : nat => Pair2 A n))]: the earlier
      field [n] is mentioned under the lambda binder [m] ([tRel 1] there):
      the born [App] captures [n]; its copy field [F O] reduces to the
      occurrence [Pair2 Tree n] (keys W4, App, Pair2);
    - refused neighbour [W3 A := w (x : A) (Sing A x)]: the candidate
      [Sing Tree x] mentions the earlier field [x] whose type is the target
      ([Tree]); such a capture is not representable ([mvp_born_capty]), no
      key is born and the old (invalid) copy field stays. *)
Definition r57_pair2_name : kername := (MPfile [], "Pair2").
Definition r57_sing_name : kername := (MPfile [], "Sing").
Definition r57_app_name : kername := (MPfile [], "App").
Definition r57_view name ctors :=
 {| nbv_name := name; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant; nbv_constructors := ctors |}.
Definition r57_nat_param := {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := nmc_nat |}.
Definition r57_pair2_block := nested_declaration_block r57_pair2_name Monomorphic_ctx [nmd_parameter; r57_nat_param]
  [r57_view "Pair2" [("p", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant (tRel 1)) (ncv_result [tRel 3; tRel 2]))]] [].
Definition r57_sing_block := nested_declaration_block r57_sing_name Monomorphic_ctx
  [nmd_parameter; {| nb_name := nm_name; nb_sort := Sort.type0; nb_type := tRel 0 |}]
  [r57_view "Sing" [("s", ncv_result [tRel 1; tRel 0])]] [].
Definition r57_app_block := nested_declaration_block r57_app_name Monomorphic_ctx
  [{| nb_name := nm_name; nb_sort := Sort.type1; nb_type := tProd nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) |}]
  [r57_view "App" [("a", ncv_argument nm_name Sort.type0 Sort.type0
     (nfv_constant (tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (tRel 0) (tConstruct (mkInd nmc_nat_name 0) 0 [] []))) (ncv_result [tRel 1]))]] [].
Definition r57_wrap (name : kername) (fld1 : term) (fld2 : term) :=
  nested_declaration_block name Monomorphic_ctx [nmd_parameter]
  [r57_view "W" [("w", ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant fld1)
     (ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant fld2) (ncv_result [tRel 2])))]] [].
Definition r57_w2_name : kername := (MPfile [], "W2").
Definition r57_w3_name : kername := (MPfile [], "W3").
Definition r57_w4_name : kername := (MPfile [], "W4").
Definition r57_w2_block := r57_wrap r57_w2_name nmc_nat
  (tInd nrs_box [] [tInd (mkInd r57_pair2_name 0) [] [tRel 1; tRel 0]]).
Definition r57_w3_block := r57_wrap r57_w3_name (tRel 0) (tInd (mkInd r57_sing_name 0) [] [tRel 1; tRel 0]).
Definition r57_w4_block := r57_wrap r57_w4_name nmc_nat
  (tInd (mkInd r57_app_name 0) [] [tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (tInd (mkInd r57_pair2_name 0) [] [tRel 2; tRel 1])]).
Definition r57_E := [(r57_w2_name, InductiveDecl r57_w2_block); (r57_w3_name, InductiveDecl r57_w3_block);
  (r57_w4_name, InductiveDecl r57_w4_block); (r57_app_name, InductiveDecl r57_app_block);
  (r57_sing_name, InductiveDecl r57_sing_block); (r57_pair2_name, InductiveDecl r57_pair2_block);
  (nmc_nat_name, InductiveDecl nmc_nat_block); (nm_target, InductiveDecl nmd_parameter_block)].
Definition r57_tree (W : kername) := nested_declaration_block nm_source Monomorphic_ctx []
  [r57_view "Tree" [("node", ncv_argument nm_name Sort.type0 Sort.type0
     (nfv_constant (tInd (mkInd W 0) [] [nrs_tree])) (ncv_result []))]] [].
(** Per wrapper: the [r56_line], the born keys with the lengths of their
    capture telescopes. *)
Definition r57_line (W : kername) :=
  (r56_line r57_E (r57_tree W),
   map (fun e : mvp_key * list nested_binder => (e.1.1.1.2, #|e.2|))
     (mvp_btab_born r57_E nm_source nmb_target (r57_tree W))).

Definition r56_expected :=
  ([(1, 2, true, false, true); (1, 3, true, false, true); (1, 2, false, false, false)],
   (nmc_list_env, true)).

Example r56_born_keys :
  (map (fun x => r56_line x.1 x.2) [(r56_E1, nrs_tree_block); (r56_E2, r56_tree2_block); (r56_Ebad, r56_tree2_block)],
   (nmc_list_env,
    (mvp_keys_born nmc_list_env nm_source nmb_target nmc_listtree_block == mvp_keys nmc_list_env nm_source nmb_target nmc_listtree_block) &&
    (mvp_compile_born nmc_list_env nm_source nmb_target nmc_listtree_block == mvp_compile nmc_list_env nm_source nmb_target nmc_listtree_block)))
  = r56_expected.
Proof. vm_cast_no_check (@eq_refl _ r56_expected). Qed.

(** W2: Pair2 and Box born with the capture [n], valid born copies.  W4:
    App born with the capture [n] seen under the lambda; its copy field
    [F O] is the beta-redex [(fun m => Pair2 Tree n) O], which the fixed
    field reduction ([mvp_fix_red], beta only towards the target) does not
    open: no further key, the born copies stay invalid (refused downstream).
    W3: nothing born, closed, invalid copies (refused). *)
Definition r57_expected :=
  [(1, 3, true, false, true, [("W2", 0); ("Pair2", 1); ("nested_mutual", 1)]);
   (1, 2, true, false, false, [("W4", 0); ("App", 1)]);
   (1, 1, true, false, false, [("W3", 0)])].

Example r57_born_captures : map r57_line [r57_w2_name; r57_w4_name; r57_w3_name] = r57_expected.
Proof. vm_cast_no_check (@eq_refl _ r57_expected). Qed.
