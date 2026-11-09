(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedInstantiation ModelNestedAbstractionTests
 NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests NestedGenericHeadCapturesTests.
Module ModelNestedInstantiationTests (Import Z : IZFU).
Module NC := NoChoice Z.
Include ModelNestedInstantiation.ModelNestedInstantiation Z NC.
Import L.
Set Default Goal Selector "!".
Section Checked.
Context {cf : checker_flags} (wfenv : wf ngh_env.1) (modeled : env_model ngh_env.1)
 (injectivity : DeepTypeCtorInjStatement ngh_env) (heads : DeclarativeNeutralInjectivity ngh_env)
 {normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn ngh_env}.
Example nmi_checked_box v E : satisfies v (global_ext_constraints ngh_env) ->
 sat_ctx (genv_of ngh_env.1.(declarations)) v
   (subst_env (genv_of ngh_env.1.(declarations)) v [tRel 0] 0 E)
   (subst_instance [] [nested_binder_decl nmd_parameter]) ->
 interp (genv_of ngh_env.1.(declarations)) v E (nested_constructor_instance [] [tRel 0] nab_source) ≡
 interp (nested_marker_env (genv_of ngh_env.1.(declarations)) ngh_self (mkInd nm_target 0) [] [tRel 0]
   (subst_env (genv_of ngh_env.1.(declarations)) v [tRel 0] 0 E)) v E
   (nested_constructor_instance [] [tRel 0] ngh_abstracted).
Proof.
 destruct (nab_source_typed wfenv) as [T typed].
 apply (nested_declared_abstraction_instantiated (Σ:=ngh_env) wfenv injectivity heads _
   (sound_in ngh_env.1 ngh_env.2 ngh_env.1 modeled wfenv eq_refl).2
   nm_target (InductiveDecl nmd_parameter_block) (mkInd nm_target 0) ngh_self [] 1
   [tRel 0] [nested_binder_decl nmd_parameter] nab_source ngh_abstracted T [] [tRel 0]).
 - reflexivity.
 - constructor.
 - repeat constructor; discriminate.
 - exact nab_abstract.
 - exact typed.
 - repeat constructor.
Qed.
End Checked.
End ModelNestedInstantiationTests.
