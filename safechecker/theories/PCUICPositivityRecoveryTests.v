(* Distributed under the terms of the MIT license. *)
(** Positive telescopes with let-bound occurrences in application caches. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICNormalCertificate PCUICDeepNormal PCUICDeepNormalDeterminism.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec PCUICAnnotatedTypingBoundary
  PCUICAnnotatedSpine PCUICWfUniverses.
From MetaRocq.SafeChecker Require Import  PCUICConstructorType
  PCUICCacheArguments TemplateAnnotationSearch PCUICSafeConversion TemplateBidirectional PCUICPositivityPreservation.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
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
