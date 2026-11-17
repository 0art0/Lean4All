(* Distributed under the terms of the MIT license. *)
(** Source typing checks for the ordinary bodies in the valid fixture. The
    dangling-body routing fixture is deliberately excluded. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.UntypedSafeChecker Require Import UntypedNestedArgumentFixtures.
Import PCUICToTemplate.
Module NestedArgumentSourceChecks.
Module N := NestedArgumentFixture.
Module P := PCUICAst.
Definition s1 := Sort.super Sort.type0.
Definition s2 := Sort.super s1.
Definition callback := P.tProd N.na s1 s2 (P.tSort Sort.type0) (P.tSort s1).
Definition callback_sort := Sort.sort_of_product s1 s2.
Definition fbody := P.tLambda N.na s2 s2 (P.tSort s1) (P.tSort s1) (P.tSort Sort.type0).
Definition ftype := P.tProd N.na s2 s2 (P.tSort s1) (P.tSort s1).
Definition hbody := P.tLambda N.na callback_sort s2 callback (P.tSort s1) (P.tSort Sort.type0).
Definition htype := P.tProd N.na callback_sort s2 callback (P.tSort s1).
Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 (Σ : PCUICEnvironment.global_env_ext).
Lemma sort_judgment Γ s (local : wf_local Σ Γ) (valid : wf_sort Σ s) :
 lift_typing typing Σ Γ (j_vass_s N.na (P.tSort s) (Sort.super s)).
Proof.
 refine (tt, (Sort.super s; (type_Sort _ _ _ local valid, box (conj eq_refl _)))).
 apply relevance_super.
Qed.
Lemma callback_typed Γ (local : wf_local Σ Γ) : typing Σ Γ callback (P.tSort callback_sort).
Proof.
 apply type_Prod.
 - exact (sort_judgment Γ Sort.type0 local (wf_sort_type0 Σ)).
 - apply type_Sort; [|apply wf_sort_super; apply wf_sort_type0].
   apply wf_local_c_of_wf_local, localenv_cons_abs; [exact local|].
   exact (sort_judgment Γ Sort.type0 local (wf_sort_type0 Σ)).
Qed.
Lemma fbody_typed Γ (local : wf_local Σ Γ) : typing Σ Γ fbody ftype.
Proof.
 pose proof (sort_judgment Γ s1 local (wf_sort_super (wf_sort_type0 Σ))) as domain.
 pose proof (localenv_cons_abs local domain) as extended.
 apply type_Lambda; [exact domain| |]; apply type_Sort;
 first [exact extended|apply wf_sort_type0|apply wf_sort_super; apply wf_sort_type0].
Qed.
Lemma hbody_typed Γ (local : wf_local Σ Γ) : typing Σ Γ hbody htype.
Proof.
 assert (domain : lift_typing typing Σ Γ (j_vass_s N.na callback callback_sort)).
 { split; [exact tt|]. exists callback_sort. split; [exact (callback_typed Γ local)|].
   constructor; split; reflexivity. }
 pose proof (localenv_cons_abs local domain) as extended.
 apply type_Lambda; [exact domain| |]; apply type_Sort;
 first [exact extended|apply wf_sort_type0|apply wf_sort_super; apply wf_sort_type0].
Qed.
End Typing.
Example fbody_erases_to_valid_fixture : trans fbody = Ast.tLambda N.na N.universe N.value.
Proof. reflexivity. Qed.
Example hbody_erases_to_valid_fixture : trans hbody = Ast.tLambda N.na N.callback N.value.
Proof. reflexivity. Qed.
Example source_types_erase_to_declared_types :
 trans ftype = Ast.tProd N.na N.universe N.universe /\
 trans htype = Ast.tProd N.na N.callback N.universe.
Proof. split; reflexivity. Qed.
End NestedArgumentSourceChecks.
