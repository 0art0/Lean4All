(* Distributed under the terms of the MIT license. *)
(** The original constructor metadata of a relevant indexed singleton.
    Its unindexed family is shared, while its result guard retains the index. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedMutualSyntax
 NestedMutualDeclarations ModelNestedSourceIndexGuard.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Module SourceIndexDeclaration.
Inductive singleton (A : Set) : A -> Set := point : forall x, singleton A x.
End SourceIndexDeclaration.
Definition guard_name : aname := mkBindAnn nAnon Relevant.
Definition guard_kn : kername := (MPfile ["SourceIndexGuard"],"singleton").
Definition guard_parameter := {| nb_name := guard_name; nb_sort := Sort.type1; nb_type := tSort Sort.type0 |}.
Definition guard_index := {| nb_name := guard_name; nb_sort := Sort.type0; nb_type := tRel 0 |}.
Definition guard_constructor := ncv_argument guard_name Sort.type0 Sort.type0
 (nfv_constant (tRel 0)) (ncv_result [tRel 1;tRel 0]).
Definition guard_view := {| nbv_name := "singleton"; nbv_captures := []; nbv_indices := [guard_index];
 nbv_sort := Sort.type0; nbv_elimination := IntoAny; nbv_relevance := Relevant;
 nbv_constructors := [("point",guard_constructor)] |}.
Definition guard_block := nested_declaration_block guard_kn Monomorphic_ctx [guard_parameter] [guard_view] [].
Definition guard_body := nested_declaration_body guard_kn [] 1 [guard_parameter] 0 guard_view.
Definition guard_ctor := nested_declaration_constructor guard_kn [] 1 [guard_parameter] 0 Sort.type0 ("point",guard_constructor).
Module ModelNestedSourceIndexGuardTests (Import Z : IZFU).
Include ModelNestedSourceIndexGuard.ModelNestedSourceIndexGuard Z.
Import L.
Lemma singleton_guard g v A i x :
 source_result_guard g guard_block guard_body [] v [A;i] (ctor_val guard_body 0 [x]) ↔ x ≡ i.
Proof.
 pose proof (source_result_guard_fields g guard_block guard_body [] v [A;i] 0 guard_ctor [x]
   (ctor_val guard_body 0 [x]) eq_refl eq_refl (eqS_refl _) (eqS_refl _)) as result.
 change (source_result_guard g guard_block guard_body [] v [A;i] (ctor_val guard_body 0 [x]) ↔ [x] ≡ [i]) in result.
 split; intro h.
 - exact (fequal (fun l => hd ∅ l) (fstS result h)).
 - exact (sndS result (fequal (fun z => [z]) h)).
Qed.
Lemma singleton_member g v A x : x ∈ A ->
 ctor_val guard_body 0 [x] ∈ ind_sem g guard_block guard_body [] v [A;x].
Proof.
 intro present.
 change (ctor_sem guard_block guard_body 0 [] v ([A]++[x]) ∈
   ind_sem g guard_block guard_body [] v ([A]++[x])).
 apply ind_sem_intro; [reflexivity|]. cbn. split; [reflexivity|].
 split; [split; [exact present|exact ttS]|reflexivity].
Qed.
Lemma singleton_unindexed_shared g v A i x : x ∈ A ->
 ctor_val guard_body 0 [x] ∈ source_unindexed_family g guard_block guard_body [] v [A;i].
Proof.
 intro present.
 exact (fstS (fstS (source_index_guard_factorization g guard_block guard_body [] v [A;x]
   (ctor_val guard_body 0 [x]) eq_refl) (singleton_member g v A x present))).
Qed.
Theorem singleton_wrong_index_rejected g v A i x : (x ≡ i -> FalseS) ->
 ctor_val guard_body 0 [x] ∈ ind_sem g guard_block guard_body [] v [A;i] -> FalseS.
Proof.
 intros different member.
 have checked := sndS (fstS (source_index_guard_factorization g guard_block guard_body [] v [A;i]
   (ctor_val guard_body 0 [x]) eq_refl) member).
 exact (different (fstS (singleton_guard g v A i x) checked)).
Qed.
End ModelNestedSourceIndexGuardTests.
