(* Distributed under the terms of the MIT license. *)
(** The original box source typing is extracted from its checked declaration;
    the symbolic box need not be a declaration in that environment. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedAbstraction
 NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests NestedGenericHeadCapturesTests.
Definition nab_constructor := nested_declaration_constructor nm_target [] 1 [nmd_parameter] 0
 Sort.type0 ("box",nmd_parameter_constructor).
Definition nab_source := nested_constructor_source nm_target nmd_parameter_block ngh_body nab_constructor.
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition nab_abstract : abstract_nested_constructor ngh_env (mkInd nm_target 0) ngh_self [] 1
 [tRel 0] [nested_binder_decl nmd_parameter] nab_source ngh_abstracted.
Proof.
 change (abstract_nested_constructor ngh_env (mkInd nm_target 0) ngh_self [] 1 [tRel 0]
   [nested_binder_decl nmd_parameter]
   (tProd nm_name Sort.type0 Sort.type0 (tRel 0) (tInd (mkInd nm_target 0) [] [tRel 1])) ngh_abstracted).
 apply anc_product; [apply anc_closed; reflexivity|]. apply anc_recursive; repeat constructor; try (eexists; split; [apply up_reduct_red, pos_red_refl|apply up_of_refl]).
Defined.
Lemma nab_declared : declared_constructor ngh_env.1 (mkInd nm_target 0,0)
 nmd_parameter_block ngh_body nab_constructor.
Proof. split; [split; [now left|reflexivity]|reflexivity]. Qed.
Context {gcc : GuardCheckerCorrect} (wfenv : wf ngh_env.1).
Lemma nab_source_typed : ∑ T, typing ngh_env [nested_binder_decl nmd_parameter] nab_source T.
Proof.
 exact (nested_declared_constructor_source_typed (Σ:=ngh_env) (wfΣ:=wfenv)
   nm_target nmd_parameter_block ngh_body nab_constructor 0 nab_declared).
Qed.
End Source.
Module ModelNestedAbstractionTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedAbstraction.ModelNestedAbstraction Z NC.
Import L.
Section Checked.
Context {cf : checker_flags} (wfenv : wf ngh_env.1) (modeled : env_model ngh_env.1)
 (injectivity : DeepTypeCtorInjStatement ngh_env) (heads : DeclarativeNeutralInjectivity ngh_env)
 {normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn ngh_env}.
Example nab_checked_box v E : satisfies v (global_ext_constraints ngh_env) ->
 sat_ctx (genv_of ngh_env.1.(declarations)) v E [nested_binder_decl nmd_parameter] ->
 interp (genv_of ngh_env.1.(declarations)) v E nab_source ≡
 interp (nested_marker_env (genv_of ngh_env.1.(declarations)) ngh_self (mkInd nm_target 0) [] [tRel 0] E)
   v E ngh_abstracted.
Proof.
 destruct (nab_source_typed wfenv) as [T typed].
 apply (nested_modeled_abstraction ngh_env wfenv modeled injectivity heads
   (mkInd nm_target 0) ngh_self [] 1 [tRel 0] _ nab_source ngh_abstracted T).
 - repeat constructor; discriminate.
 - exact nab_abstract.
 - exact typed.
Qed.
End Checked.
End ModelNestedAbstractionTests.
