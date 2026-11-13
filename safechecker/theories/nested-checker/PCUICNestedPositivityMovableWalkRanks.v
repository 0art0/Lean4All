(* Distributed under the terms of the MIT license. *)
(** Positivity ranks along a movable telescope. The budget retains the
    ranks of preceding sort arguments, which supply the domain annotations
    omitted by the encoded family arguments. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICContextSubst PCUICTelescopeType PCUICCtxInst
  PCUICUnivSubst PCUICEraseAnnotations.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalCertificate
  PCUICNormalSound PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICChainCollapse PCUICIndMovable.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionNodeWalk
  PCUICNestedPositivityCoreSize PCUICNestedPositivityMovableRanks.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module NW := PCUICSafeConversionNodeWalk.

Section Walk.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Definition nested_positive_args_transport Γ args Ξ Ξ' n (e : Ξ = Ξ')
 (normal : C.deep_args Σ Γ args Ξ n) : C.deep_args Σ Γ args Ξ' n :=
 match e with eq_refl => normal end.

Lemma nested_positive_movable_walk Γ u :
 forall tel pre s cost args n,
 movable_tel pre tel = true ->
 nested_positive_precover (Σ := Σ) Γ pre s cost ->
 C.deep_args Σ Γ args (subst_telescope s 0 tel@[u]) n ->
 All (fun arg => ∑ na A nA sa,
   C.deep_normal Σ Γ arg na A nA sa ×
   nested_positive_size na < cost + nested_positive_size (el_args u tel n)) args.
Proof.
 induction tel as [|d tel iter]; intros pre s cost args n movable covered normal.
 - cbn in normal. unfold C.deep_args in normal. depelim normal. constructor.
 - destruct (NW.movable_cons_inv movable) as [[nolet hm] tailMovable].
   replace (subst_instance u ((d :: tel) : context))
     with (subst_instance u d :: subst_instance u tel) in normal by reflexivity.
   rewrite subst_telescope_cons in normal.
   destruct d as [dna [db|] dty ds]; cbn in *; [discriminate nolet|].
   unfold C.deep_args in normal. depelim normal.
   pose proof (nested_positive_args_transport _ _ _ _ _
     (subst_telescope_cons_subst 0 s a _) normal3) as tail.
   pose proof (headBound := nested_positive_entry_rank wfΣ hInj hNorm hComparison
     Γ u pre s cost dty a na' nA (subst_instance_sort u ds) hm covered normal2).
   pose proof (covered' := nested_positive_entry_advance wfΣ hInj hNorm
     Γ u pre s cost dty a na' nA (subst_instance_sort u ds) hm covered normal2).
   pose proof (rest := iter (erase_annotations dty :: pre) (a :: s)
     (1 + cost + nested_positive_size (el_arg u dty na'))%nat _ _
     tailMovable covered' tail).
   constructor.
   + exists na', (subst0 s dty@[u]), nA, (subst_instance_sort u ds).
     split; [exact normal2|]. cbn [el_args nested_positive_size]. lia.
   + eapply All_impl; [exact rest|].
     intros arg [na [A [nA' [sa [cert smaller]]]]].
     exists na, A, nA', sa. split; [exact cert|].
     cbn [el_args nested_positive_size]. lia.
Qed.

Lemma nested_positive_ind_args_bounds Γ ind u args md id v nargs
 (declared : declared_inductive Σ ind md id)
 (variance : ind_var ind md id = Some v)
 (normal : C.deep_args Σ Γ args (List.rev (ind_telescope md id u)) nargs) :
 All (fun arg => ∑ na A nA sa,
   C.deep_normal Σ Γ arg na A nA sa ×
   nested_positive_size na <
     nested_positive_size (nfIndV ind (subst_instance_sort u id.(ind_sort))
       (masked_instance v u) (el_args u (ind_declared_telescope md id) nargs))) args.
Proof.
 assert (telescope : List.rev (ind_telescope md id u) =
   subst_telescope [] 0 (ind_declared_telescope md id)@[u]).
 { rewrite PCUICCtxInst.subst_telescope_empty.
   unfold ind_telescope, ind_declared_telescope.
   apply PCUICUnivSubst.rev_subst_instance. }
 pose proof (nested_positive_args_transport _ _ _ _ _ telescope normal) as normal'.
 assert (movable : movable_tel [] (ind_declared_telescope md id) = true).
 { apply (ind_movable_tel ind).
   exact (PCUICChainCollapse.ind_var_movable _ _ _ _ variance).1. }
 assert (covered : nested_positive_precover (Σ := Σ) Γ [] [] 0).
 { intros j l e. destruct j; discriminate e. }
 pose proof (bounds := nested_positive_movable_walk Γ u
   (ind_declared_telescope md id) [] [] 0 args nargs movable covered normal').
 eapply All_impl; [exact bounds|].
 intros arg [na [A [nA [sa [cert smaller]]]]].
 exists na, A, nA, sa. split; [exact cert|].
 cbn [nested_positive_size] in *. lia.
Qed.
End Walk.
