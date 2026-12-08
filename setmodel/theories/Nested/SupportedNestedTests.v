(* Distributed under the terms of the MIT license. *)
(** Regressions for [only_supported_nestedb].  The declarations are
    syntactic fixtures (constructor types are placeholders), only their
    support is decided here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SupportedDec SupportedNestedSpec SupportedNestedDec
 NestedMutualSyntaxTests NestedRepeatedSpecializationTests.

Definition snt_list_name : kername := (MPfile [], "snt_list").
Definition snt_rose_name : kername := (MPfile [], "snt_rose").
Definition snt_list := mkInd snt_list_name 0.
Definition snt_rose := mkInd snt_rose_name 0.
Definition snt_A := vass nm_name Sort.type1 (tSort Sort.type0).

Definition snt_ctor name args indices :=
  {| cstr_name := name; cstr_args := args; cstr_indices := indices;
     cstr_type := tSort Sort.type0; cstr_arity := #|args| |}.

Definition snt_body name indices ctors :=
  {| ind_name := name; ind_indices := indices; ind_sort := Sort.type0;
     ind_type := tSort Sort.type0; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := ctors; ind_projs := []; ind_relevance := Relevant |}.

Definition snt_block npars params bodies :=
  {| ind_finite := Finite; ind_npars := npars; ind_npars_rec := npars; ind_params := params;
     ind_bodies := bodies; ind_universes := Monomorphic_ctx; ind_variance := None |}.

(** [list A := nil | cons (x : A) (xs : list A)] (arguments innermost first). *)
Definition snt_list_block := snt_block 1 [snt_A]
  [snt_body "list" [] [snt_ctor "nil" [] [];
     snt_ctor "cons" [vass nm_name Sort.type0 (tInd snt_list [] [tRel 1]);
                      vass nm_name Sort.type0 (tRel 0)] []]].

(** [rose := node (l : list rose)]. *)
Definition snt_rose_block := snt_block 0 []
  [snt_body "rose" [] [snt_ctor "node"
     [vass nm_name Sort.type0 (tInd snt_list [] [tInd snt_rose [] []])] []]].

Definition snt_env decls : global_env := mk_global_env ContextSet.empty decls Retroknowledge.empty.

Definition snt_rose_env := snt_env
  [(snt_rose_name, InductiveDecl snt_rose_block); (snt_list_name, InductiveDecl snt_list_block)].

Example snt_rose_supported : only_supported_nestedb snt_rose_env = true.
Proof. vm_compute. reflexivity. Qed.

(** The nested block is not plain-supported. *)
Example snt_rose_not_plain : only_supportedb snt_rose_env = false.
Proof. vm_compute. reflexivity. Qed.

(** The container must be declared before the block. *)
Example snt_rose_wrong_order : only_supported_nestedb (snt_env
  [(snt_list_name, InductiveDecl snt_list_block); (snt_rose_name, InductiveDecl snt_rose_block)]) = false.
Proof. vm_compute. reflexivity. Qed.

(** Rose (nested through Box), then Tree nested through Rose. *)
Definition snt_tree_env := snt_env ((nm_source, InductiveDecl nrs_tree_block) :: nrs_env.1.(declarations)).

Example snt_box_rose_supported : only_supported_nestedb nrs_env.1 = true.
Proof. vm_compute. reflexivity. Qed.

Example snt_tree_supported : only_supported_nestedb snt_tree_env = true.
Proof. vm_compute. reflexivity. Qed.

(** An indexed container: [vec A : nat -> Type] stood for by one index. *)
Definition snt_vec_name : kername := (MPfile [], "snt_vec").
Definition snt_vec_block := snt_block 1 [snt_A]
  [snt_body "vec" [vass nm_name Sort.type0 (tSort Sort.type0)] [snt_ctor "vnil" [] [tSort Sort.type0]]].
Definition snt_vrose_block := snt_block 0 []
  [snt_body "vrose" [] [snt_ctor "node"
     [vass nm_name Sort.type0 (tInd (mkInd snt_vec_name 0) [] [tInd (mkInd snt_rose_name 0) [] []; tSort Sort.type0])] []]].

Example snt_indexed_rejected : only_supported_nestedb (snt_env
  [(snt_rose_name, InductiveDecl snt_vrose_block); (snt_vec_name, InductiveDecl snt_vec_block)]) = false.
Proof. vm_compute. reflexivity. Qed.

(** A container with a dependent field: [dep A := mk (x : A) (y : x = x)],
    the second field standing for any type mentioning the first. *)
Definition snt_dep_name : kername := (MPfile [], "snt_dep").
Definition snt_dep_block := snt_block 1 [snt_A]
  [snt_body "dep" [] [snt_ctor "mk"
     [vass nm_name Sort.type0 (tInd snt_list [] [tRel 0]); vass nm_name Sort.type0 (tRel 0)] []]].
Definition snt_drose_block := snt_block 0 []
  [snt_body "drose" [] [snt_ctor "node"
     [vass nm_name Sort.type0 (tInd (mkInd snt_dep_name 0) [] [tInd (mkInd snt_rose_name 0) [] []])] []]].

Example snt_dependent_rejected : only_supported_nestedb (snt_env
  [(snt_rose_name, InductiveDecl snt_drose_block); (snt_dep_name, InductiveDecl snt_dep_block);
   (snt_list_name, InductiveDecl snt_list_block)]) = false.
Proof. vm_compute. reflexivity. Qed.

(** The same block without the dependency is accepted. *)
Definition snt_nodep_block := snt_block 1 [snt_A]
  [snt_body "dep" [] [snt_ctor "mk"
     [vass nm_name Sort.type0 (tInd snt_list [] [tRel 1]); vass nm_name Sort.type0 (tRel 0)] []]].
Example snt_nondependent_supported : only_supported_nestedb (snt_env
  [(snt_rose_name, InductiveDecl snt_drose_block); (snt_dep_name, InductiveDecl snt_nodep_block);
   (snt_list_name, InductiveDecl snt_list_block)]) = true.
Proof. vm_compute. reflexivity. Qed.

(** A parametric block: [orose A := node (l : list (list A)) (r : list (orose A))]. *)
Definition snt_param_rose_block := snt_block 1 [snt_A]
  [snt_body "rose" [] [snt_ctor "node"
     [vass nm_name Sort.type0 (tInd snt_list [] [tInd snt_rose [] [tRel 1]]);
      vass nm_name Sort.type0 (tInd snt_list [] [tInd snt_list [] [tRel 0]])] []]].
Example snt_param_rose_supported : only_supported_nestedb (snt_env
  [(snt_rose_name, InductiveDecl snt_param_rose_block); (snt_list_name, InductiveDecl snt_list_block)]) = true.
Proof. vm_compute. reflexivity. Qed.

(** [pair A B := mk (x : A) (y : B)] as a container with a capture. *)
Definition snt_pair_name : kername := (MPfile [], "snt_pair").
Definition snt_pair_block := snt_block 2 [snt_A; snt_A]
  [snt_body "pair" [] [snt_ctor "mk" [vass nm_name Sort.type0 (tRel 1); vass nm_name Sort.type0 (tRel 1)] []]].
Definition snt_capture_rose_block capture := snt_block 1 [snt_A]
  [snt_body "rose" [] [snt_ctor "node"
     [vass nm_name Sort.type0 (tInd (mkInd snt_pair_name 0) [] [tInd snt_rose [] [tRel 0]; capture])] []]].
Definition snt_capture_env capture := snt_env
  [(snt_rose_name, InductiveDecl (snt_capture_rose_block capture)); (snt_pair_name, InductiveDecl snt_pair_block)].

(** A closed capture is accepted, one mentioning a variable is not (yet). *)
Example snt_closed_capture_supported : only_supported_nestedb (snt_capture_env (tSort Sort.type0)) = true.
Proof. vm_compute. reflexivity. Qed.
Example snt_open_capture_rejected : only_supported_nestedb (snt_capture_env (tRel 0)) = false.
Proof. vm_compute. reflexivity. Qed.

(** A block in [Prop] is not [nested_supported]. *)
Definition snt_prop_rose_block := snt_block 0 []
  [{| ind_name := "rose"; ind_indices := []; ind_sort := sProp;
      ind_type := tSort sProp; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
      ind_ctors := [snt_ctor "node" [vass nm_name Sort.type0 (tInd snt_list [] [tInd snt_rose [] []])] []];
      ind_projs := []; ind_relevance := Relevant |}].
Example snt_prop_rejected : only_supported_nestedb (snt_env
  [(snt_rose_name, InductiveDecl snt_prop_rose_block); (snt_list_name, InductiveDecl snt_list_block)]) = false.
Proof. vm_compute. reflexivity. Qed.

(** Faithful annotations (R2).  [frose A := node (l : list (frose (F A)))]
    where the direct parameter is an application whose domain cache is
    [cache]: a closed cache is accepted, a cache reading the parameter (junk
    the skeleton does not read) is rejected by [nested_annotations_faithful]. *)
Definition snt_faithful_rose_block cache := snt_block 1 [snt_A]
  [snt_body "rose" [] [snt_ctor "node"
     [vass nm_name Sort.type0 (tInd snt_list []
        [tInd snt_rose [] [tApp nm_name Sort.type0 Sort.type0 cache (tSort Sort.type0)
                             (tConst snt_list_name []) (tRel 0)]])] []]].
Definition snt_faithful_env cache := snt_env
  [(snt_rose_name, InductiveDecl (snt_faithful_rose_block cache)); (snt_list_name, InductiveDecl snt_list_block)].
(** Since R3 ([nested_rigid_sources]) the application is rejected whatever
    its cache: no application may occur in a supported nested block. *)
Example snt_faithful_rigid_rejected : only_supported_nestedb (snt_faithful_env (tSort Sort.type0)) = false.
Proof. vm_compute. reflexivity. Qed.
Example snt_unfaithful_rejected : only_supported_nestedb (snt_faithful_env (tRel 0)) = false.
Proof. vm_compute. reflexivity. Qed.

(** Rigid sources (R3).  A container whose constructor field is a constant is
    not a rigid container, so a block nested in it is rejected; so is a block
    nested in a container that itself mentions such an inductive
    (hereditary check). *)
Definition snt_cst_name : kername := (MPfile [], "snt_cst").
Definition snt_clist_block := snt_block 1 [snt_A]
  [snt_body "list" [] [snt_ctor "nil" [] [];
     snt_ctor "cons" [vass nm_name Sort.type0 (tInd snt_list [] [tRel 1]);
                      vass nm_name Sort.type0 (tConst snt_cst_name [])] []]].
Definition snt_cst_decl : global_decl :=
  ConstantDecl {| cst_type := tSort Sort.type0; cst_body := Some (tSort Sort.type0);
                  cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}.
Example snt_constant_container_rejected : only_supported_nestedb (snt_env
  [(snt_rose_name, InductiveDecl snt_rose_block); (snt_list_name, InductiveDecl snt_clist_block);
   (snt_cst_name, snt_cst_decl)]) = false.
Proof. vm_compute. reflexivity. Qed.

Definition snt_wrap_name : kername := (MPfile [], "snt_wrap").
Definition snt_wrap := mkInd snt_wrap_name 0.
(** [wrap A := mk (x : list A)] over the constant-field list. *)
Definition snt_wrap_block := snt_block 1 [snt_A]
  [snt_body "wrap" [] [snt_ctor "mk" [vass nm_name Sort.type0 (tInd snt_list [] [tRel 0])] []]].
Definition snt_wrose_block := snt_block 0 []
  [snt_body "rose" [] [snt_ctor "node"
     [vass nm_name Sort.type0 (tInd snt_wrap [] [tInd snt_rose [] []])] []]].
Definition snt_wrap_env lst := snt_env
  [(snt_rose_name, InductiveDecl snt_wrose_block); (snt_wrap_name, InductiveDecl snt_wrap_block);
   (snt_list_name, InductiveDecl lst); (snt_cst_name, snt_cst_decl)].
Example snt_hereditary_rigid_supported : only_supported_nestedb (snt_wrap_env snt_list_block) = true.
Proof. vm_compute. reflexivity. Qed.
Example snt_hereditary_rigid_rejected : only_supported_nestedb (snt_wrap_env snt_clist_block) = false.
Proof. vm_compute. reflexivity. Qed.
