(* Distributed under the terms of the MIT license. *)

(** * PCUICPositivityCheckTests *)

(** * The positivity checker computes

    Three constructor types for a one-body block with no parameters and no
    indices: the block itself, an argument that does not mention the block
    followed by the block, and an argument in which the block stands to the
    LEFT of an arrow.  The first two are accepted and the third is rejected,
    which is what strict positivity means. The last examples need the
    reduction positivity performs, as in Lean and Rocq: an argument type is
    reduced when its syntax alone does not settle the question. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySpec.
From MetaRocq.PCUIC Require PCUICConstructorType.
From MetaRocq.SafeChecker Require TemplateAnnotationSearch PCUICSafeConversion TemplateBidirectional.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalCertificate PCUICDeepNormal PCUICDeepNormalDeterminism.
From MetaRocq.PCUIC Require PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine PCUICWfUniverses.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From Equations.Prop Require DepElim.

Definition test_kn : kername := (MPfile ["Positivity"], "blk").

Definition test_anon : aname :=
  {| binder_name := nAnon; binder_relevance := Relevant |}.

Definition test_body : one_inductive_body :=
  {| ind_name := "blk";
     ind_indices := [];
     ind_sort := Sort.type0;
     ind_type := tSort Sort.type0;
     ind_type_sort := Sort.type1;
     ind_kelim := Some IntoAny;
     ind_ctors := [];
     ind_projs := [];
     ind_relevance := Relevant |}.

Definition test_mdecl : mutual_inductive_body :=
  {| ind_finite := Finite;
     ind_npars := 0; ind_npars_rec := 0;
     ind_params := [];
     ind_bodies := [test_body];
     ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

(** The block itself, as the conclusion asks for it. *)
Definition test_self : term :=
  tInd (mkInd test_kn 0) (abstract_ind_instance test_mdecl) [].

(** Two transparent constants: the identity on [Type0], and a constant
    function that discards its argument. *)
Definition test_id_kn : kername := (MPfile ["Positivity"], "Rid").
Definition test_discard_kn : kername := (MPfile ["Positivity"], "K").

Definition test_type_function (body : term) : constant_body :=
  {| cst_type := tProd test_anon Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0);
     cst_body := Some (tLambda test_anon Sort.type1 Sort.type1
       (tSort Sort.type0) (tSort Sort.type0) body);
     cst_universes := Monomorphic_ctx;
     cst_relevance := Relevant;
     cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}.

(** [c ty], for one of the two constants. *)
Definition test_apply (c : kername) (ty : term) : term :=
  tApp test_anon Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
    (tConst c []) ty.

(** A fixpoint on a constructor whose body is the block: unfolding it
    exposes the block, as in conversion only when its recursive argument is
    relevant, which the binder of its declared type says. *)
Definition test_binder (r : relevance) : aname :=
  {| binder_name := nAnon; binder_relevance := r |}.

Definition test_fix (r : relevance) : mfixpoint :=
  [{| dname := test_anon;
      dtype := tProd (test_binder r) Sort.type0 Sort.type1 (tSort Sort.type0) (tSort Sort.type0);
      dbody := tLambda (test_binder r) Sort.type0 Sort.type1
        (tSort Sort.type0) (tSort Sort.type0) test_self;
      rarg := 0;
      dsort := Sort.type1 |}].

Definition test_fix_on_constructor (r : relevance) : term :=
  tApp (test_binder r) Sort.type0 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
    (tFix (test_fix r) 0)
    (tConstruct (mkInd (MPfile ["Positivity"], "other") 0) 0 [] []).

(** * PCUICPositivityAnnotationsTests *)

(** Positivity transport with recursive local definitions and rebuilt indices. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICNestedPositivitySpec.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Module RecursiveDefinition.
Definition source_value := tProd test_anon Sort.type0 Sort.type0
  (tSort Sort.type0) test_self.
Definition target_value := tProd test_anon Sort.type1 Sort.type1
  (tSort Sort.type0) test_self.
Definition source := tLetIn test_anon Sort.type1 source_value (tSort Sort.type0)
  (tProd test_anon Sort.type0 Sort.type0 (tRel 0) test_self) (tSort Sort.type0).
Definition target := tLetIn test_anon Sort.type0 target_value (tSort Sort.type0)
  (tProd test_anon Sort.type1 Sort.type1 (tRel 0) test_self) test_self.
End RecursiveDefinition.

Module RecoveredIndices.
Definition source_index := tApp test_anon Sort.type0 Sort.type0
  (tSort Sort.type0) (tSort Sort.type0) (tRel 0) (tRel 1).
Definition target_index := tApp test_anon Sort.type1 Sort.type1
  test_self test_self (tRel 0) (tRel 1).
Definition source := tProd test_anon Sort.type0 Sort.type0 (tSort Sort.type0)
  (tProd test_anon Sort.type0 Sort.type0 (tSort Sort.type0)
    (tInd (mkInd test_kn 0) (abstract_ind_instance test_mdecl) [source_index])).
Definition target := tProd test_anon Sort.type1 Sort.type1 (tSort Sort.type0)
  (tProd test_anon Sort.type1 Sort.type1 (tSort Sort.type0)
    (tInd (mkInd test_kn 0) (abstract_ind_instance test_mdecl) [target_index])).
End RecoveredIndices.

(** * PCUICPositivityRecoveryTests *)

(** Positive telescopes with let-bound occurrences in application caches. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalCertificate PCUICDeepNormal PCUICDeepNormalDeterminism.
Import PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine PCUICWfUniverses.
Import PCUICConstructorType TemplateAnnotationSearch PCUICSafeConversion TemplateBidirectional PCUICNestedPositivitySpec.
Import PCUICToTemplate.
Import DepElim.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Derive Signature for positive_cstr_arg.

Module LetCodomain.
Definition level1 := Sort.super Sort.type0.
Definition kn : kername := (MPfile ["PositivityRecovery"], "I").
Definition na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition body : one_inductive_body :=
  {| ind_name := "I"; ind_indices := []; ind_sort := level1;
     ind_type := tSort level1; ind_type_sort := (Sort.super level1);
     ind_kelim := Some IntoAny; ind_ctors := []; ind_projs := [];
     ind_relevance := Relevant |}.
Definition block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition self := tInd (mkInd kn 0) (abstract_ind_instance block) [].

(** [let z : Type₁ := I in Type₀] reduces to [Type₀]. Positivity
    permits this occurrence of [I], since the value of [z] is unused. *)
Definition codomain := tLetIn na (Sort.super level1) self (tSort level1)
  (tSort Sort.type0) (tSort level1).
Definition function_type := tProd na level1 level1 (tSort Sort.type0) codomain.
Definition fields application :=
  [vass na Sort.type0 application;
   vass na level1 function_type;
   vass na level1 (tSort Sort.type0)].
End LetCodomain.

Module NestedLetCodomain.
Definition codomain := tProd LetCodomain.na LetCodomain.level1 LetCodomain.level1
  (tSort Sort.type0) LetCodomain.codomain.
Definition function_type := tProd LetCodomain.na LetCodomain.level1 LetCodomain.level1
  (tSort Sort.type0) codomain.
End NestedLetCodomain.

Module LetDomain.
Import LetCodomain.
Definition function_type := tProd na level1 level1 codomain (tSort Sort.type0).
Definition value := tLambda na level1 level1 (tSort Sort.type0)
  (tSort Sort.type0) (tRel 0).
Definition application domain := tApp na level1 level1 domain
  (tSort Sort.type0) (tRel 1) (tRel 0).
Definition fields application :=
  [vass na Sort.type0 application;
   vass na level1 (tSort Sort.type0);
   vdef na level1 value function_type].
End LetDomain.
