(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedPositivityHelperDomainTests *)

(** SProp uniformity boundary without a permissive guard or divergent term.
    Two variables of the same SProp type are convertible, but the selected
    reduction relation does not identify them. The executable helper and its
    recursive-head abstraction caller reject the nonuniform argument.
    Substituting proof-irrelevant conversion for uniformity would therefore
    change the current criterion. All typing results hold for any guard. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivityReflection
 PCUICNestedPositivitySpec TemplateConversionFoundations
  TemplateConversionEnvironmentModel.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence PCUICToTemplate.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityChecker.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
From MetaRocq.PCUIC Require PCUICWfUniverses PCUICUniformParameters PCUICUniformParametersTests.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.SafeChecker Require TemplateNestedPositivityTypedChecker PCUICNestedPositivityAbstraction TemplateConversionTestFixtures TemplateConversionTwoContexts TemplateConversion TemplateDeclarationUniformity.
From MetaRocq.Template Require AstUtils TemplateBasicAst.
From Stdlib Require Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
Section ProofVariables.
Context {gc:GuardChecker}.
Let Σ:global_env_ext:=empty_ext {|universes:=ContextSet.empty;declarations:=[];retroknowledge:=Retroknowledge.empty|}.
Definition proof_type_name:aname:={|binder_name:=nAnon;binder_relevance:=Relevant|}.
Definition proof_value_name:aname:={|binder_name:=nAnon;binder_relevance:=Irrelevant|}.
Definition proof_type_decl:=vass proof_type_name (Sort.super sSProp)(tSort sSProp).
Definition proof_first_decl:=vass proof_value_name sSProp(tRel 0).
Definition proof_second_decl:=vass proof_value_name sSProp(tRel 1).
Definition proof_variables_context:context:=[proof_second_decl;proof_first_decl;proof_type_decl].
Lemma proof_type_context:wf_local Σ[proof_type_decl].
Proof.
 constructor;[constructor|]. split;[exact tt|]. exists(Sort.super sSProp). split.
 - apply type_Sort;[constructor|reflexivity].
 - constructor;split;reflexivity.
Qed.
Lemma proof_first_context:wf_local Σ[proof_first_decl;proof_type_decl].
Proof.
 constructor;[exact proof_type_context|]. split;[exact tt|]. exists sSProp. split.
 - change(typing Σ[proof_type_decl](tRel 0)(lift0 1(tSort sSProp))).
   apply type_Rel with(decl:=proof_type_decl);[exact proof_type_context|reflexivity].
 - constructor;split;reflexivity.
Qed.
Lemma proof_variables_local:wf_local Σ proof_variables_context.
Proof.
 constructor;[exact proof_first_context|]. split;[exact tt|]. exists sSProp. split.
 - change(typing Σ[proof_first_decl;proof_type_decl](tRel 1)(lift0 2(tSort sSProp))).
   apply type_Rel with(decl:=proof_type_decl);[exact proof_first_context|reflexivity].
 - constructor;split;reflexivity.
Qed.
Lemma proof_variables_sorted:Σ ⨾ proof_variables_context ⊢ tRel 2 : tSort sSProp.
Proof.
 change(typing Σ proof_variables_context(tRel 2)(lift0 3(tSort sSProp))).
 apply type_Rel with(decl:=proof_type_decl);[exact proof_variables_local|reflexivity].
Qed.
Lemma proof_variables_first:Σ ⨾ proof_variables_context ⊢ tRel 1 : tRel 2.
Proof.
 change(typing Σ proof_variables_context(tRel 1)(lift0 2(tRel 0))).
 apply type_Rel with(decl:=proof_first_decl);[exact proof_variables_local|reflexivity].
Qed.
Lemma proof_variables_second:Σ ⨾ proof_variables_context ⊢ tRel 0 : tRel 2.
Proof.
 change(typing Σ proof_variables_context(tRel 0)(lift0 1(tRel 1))).
 apply type_Rel with(decl:=proof_second_decl);[exact proof_variables_local|reflexivity].
Qed.
End ProofVariables.

(** * PCUICNestedPositivityProofCertificateTests *)

(** Boundary test for proof-erasing normalization certificates. A permissive
    guard satisfies every existing guard transport law and accepts a proof
    fixpoint that calls itself on its unchanged relevant argument. Typing,
    the erased normal certificate, and the two-step selected-reduction cycle
    are all constructed below, without assuming global normalization.

    This is not a counterexample to [direct_kernel_assumptions]: no witness of
    that global contract is claimed. The corrected Type/SProp declaration
    environment is proved well formed below.
    It rules out obtaining proof-body accessibility from the per-term normal
    certificate and [GuardCheckerCorrect] alone. The raw reducer exhibits the
    same cycle. No production guard or checker behavior is changed. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction PCUICWfUniverses.
Import PCUICNormalCertificate.
Import PCUICToTemplate.
Import TemplateDirectPositivity TemplateNestedPositivityChecker PartialFixpoint.
Import Util Partial PFix.

Import ssreflect ssrbool.
Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Module NestedSPropCycle.
#[local] Existing Instance sprop_checker_flags.
#[local] Instance loop_guard : GuardChecker := {|PCUICGuard.guard:=fun _ _ _ _=>True; PCUICGuard.guard_obligations:=fun _ _=>[]|}.
#[local] Instance loop_guard_correct : GuardCheckerCorrect.
Proof. constructor;constructor;intros;try exact I;first [reflexivity|constructor]. Qed.
Definition cycle_name : aname := {|binder_name:=nAnon;binder_relevance:=Relevant|}.
Definition cycle_irrelevant_name : aname := {|binder_name:=nAnon;binder_relevance:=Irrelevant|}.
Definition cycle_N : inductive := mkInd (MPfile [],"CycleInput") 0.
Definition cycle_P : inductive := mkInd (MPfile [],"CycleProof") 0.
Definition cycle_B := tInd cycle_N [] [].
Definition cycle_U := tInd cycle_P [] [].
Definition cycle_value := tConstruct cycle_N 0 [] [].
Definition cycle_ctor ind : constructor_body :=
 {|cstr_name:="unit";cstr_args:=[];cstr_indices:=[];cstr_type:=tInd ind [] [];cstr_arity:=0|}.
Definition cycle_body ind (s:sort) rel : one_inductive_body :=
 {|ind_name:=ind.(inductive_mind).2;ind_indices:=[];ind_sort:=s;
   ind_type:=tSort s;ind_type_sort:=Sort.super s;ind_kelim:=Some IntoAny;
   ind_ctors:=match s with sType _ => [cycle_ctor ind;
   {|cstr_name:="other";cstr_args:=[];cstr_indices:=[];cstr_type:=tInd ind [] [];cstr_arity:=0|}]
   | _=>[cycle_ctor ind]end;ind_projs:=[];ind_relevance:=rel|}.
Definition cycle_block body : mutual_inductive_body :=
 {|ind_finite:=Finite;ind_npars:=0; ind_npars_rec := 0;ind_params:=[];ind_bodies:=[body];
   ind_universes:=Monomorphic_ctx;ind_variance:=None|}.
Definition cycle_N_body := cycle_body cycle_N Sort.type0 Relevant.
Definition cycle_P_body := cycle_body cycle_P sSProp Irrelevant.
Definition cycle_env : global_env_ext := empty_ext
 {|universes:=ContextSet.empty;declarations:=[(cycle_P.(inductive_mind),InductiveDecl(cycle_block cycle_P_body));
    (cycle_N.(inductive_mind),InductiveDecl(cycle_block cycle_N_body))];retroknowledge:=Retroknowledge.empty|}.
Definition loop_type := tProd cycle_name Sort.type0 sSProp cycle_B cycle_U.
Definition loop_body := tLambda cycle_name Sort.type0 sSProp cycle_B cycle_U
 (tApp cycle_name Sort.type0 sSProp cycle_B cycle_U (tRel 1)(tRel 0)).
Definition loop_def : BasicAst.def sort term := {|dname:=cycle_irrelevant_name;dtype:=loop_type;dsort:=sSProp;dbody:=loop_body;rarg:=0|}.
Definition loop_fix := tFix [loop_def] 0.
Definition loop_term := tApp cycle_name Sort.type0 sSProp cycle_B cycle_U loop_fix cycle_value.
Definition loop_unfolded := tApp cycle_name Sort.type0 sSProp cycle_B cycle_U
 (tLambda cycle_name Sort.type0 sSProp cycle_B cycle_U
   (tApp cycle_name Sort.type0 sSProp cycle_B cycle_U loop_fix(tRel 0)))cycle_value.
Lemma loop_fix_step Σ Γ : positivity_step Σ Γ loop_term loop_unfolded.
Proof.
 change(positivity_step Σ Γ
   (mkApps loop_fix [mk_app_annot cycle_name Sort.type0 sSProp cycle_B cycle_U cycle_value])
   (mkApps (tLambda cycle_name Sort.type0 sSProp cycle_B cycle_U
   (tApp cycle_name Sort.type0 sSProp cycle_B cycle_U loop_fix(tRel 0))) [mk_app_annot cycle_name Sort.type0 sSProp cycle_B cycle_U cycle_value])).
 eapply pos_fix;reflexivity.
Qed.
Lemma loop_beta_step Σ Γ : positivity_step Σ Γ loop_unfolded loop_term.
Proof. change(positivity_step Σ Γ loop_unfolded
 ((tApp cycle_name Sort.type0 sSProp cycle_B cycle_U loop_fix(tRel 0)){0:=cycle_value})).
 apply pos_beta.
Qed.
Lemma loop_inaccessible Σ Γ : ~Acc(fun next source=>∥positivity_step Σ Γ source next∥)loop_term.
Proof.
 unfold not. fix descend 1. intros [next].
 destruct(next loop_unfolded(sq(loop_fix_step Σ Γ)))as[back].
 exact(descend(back loop_term(sq(loop_beta_step Σ Γ)))).
Qed.
Module C:=TypingCertificates.
(** Reuse the same typing witness with any guard accepting this one block. *)
Section TypedCycle.
Context {cycle_guard:GuardChecker}.
Lemma loop_B Γ (local:wf_local cycle_env Γ):
 cycle_env ⨾ Γ ⊢ cycle_B : tSort Sort.type0.
Proof.
 replace Sort.type0 with (subst_instance [] Sort.type0) by
   (apply closedu_subst_instance_univ;reflexivity).
 eapply type_Ind with(u:=[])(mdecl:=cycle_block cycle_N_body)(idecl:=cycle_N_body).
 - exact local.
 - split;[right;left;reflexivity|reflexivity].
 - repeat split;constructor.
 - constructor.
Qed.
Lemma loop_P Γ (local:wf_local cycle_env Γ):
 cycle_env ⨾ Γ ⊢ cycle_U : tSort sSProp.
Proof.
 eapply type_Ind with(u:=[])(mdecl:=cycle_block cycle_P_body)(idecl:=cycle_P_body).
 - exact local.
 - split;[left;reflexivity|reflexivity].
 - repeat split;constructor.
 - constructor.
Qed.
Lemma loop_B_judgment Γ (local:wf_local cycle_env Γ):
 lift_typing typing cycle_env Γ(j_vass_s cycle_name cycle_B Sort.type0).
Proof. split;[exact tt|]. exists Sort.type0. split;[exact(loop_B _ local)|]. constructor;split;reflexivity. Qed.
Lemma loop_B_local Γ (local:wf_local cycle_env Γ):
 wf_local cycle_env(Γ,,vass cycle_name Sort.type0 cycle_B).
Proof. constructor;[exact local|exact(loop_B_judgment _ local)]. Qed.
Lemma loop_type_typed Γ (local:wf_local cycle_env Γ):
 cycle_env ⨾ Γ ⊢ loop_type : tSort sSProp.
Proof. apply type_Prod;[exact(loop_B_judgment _ local)|exact(loop_P _ (loop_B_local _ local))]. Qed.
Lemma loop_type_judgment Γ (local:wf_local cycle_env Γ):
 lift_typing typing cycle_env Γ(j_vass_s cycle_irrelevant_name loop_type sSProp).
Proof. split;[exact tt|]. exists sSProp. split;[exact(loop_type_typed _ local)|]. constructor;split;reflexivity. Qed.
Lemma loop_fix_local : wf_local cycle_env(fix_context [loop_def]).
Proof. change(wf_local cycle_env [vass cycle_irrelevant_name sSProp loop_type]).
 constructor;[constructor|exact(loop_type_judgment _ localenv_nil)]. Qed.
Lemma loop_body_typed : cycle_env ⨾ fix_context [loop_def] ⊢ loop_body : loop_type.
Proof.
 apply type_Lambda.
 - exact(loop_B_judgment _ loop_fix_local).
 - exact(loop_P _ (loop_B_local _ loop_fix_local)).
 - change(typing cycle_env (fix_context [loop_def],,vass cycle_name Sort.type0 cycle_B)
    (tApp cycle_name Sort.type0 sSProp cycle_B cycle_U (tRel 1)(tRel 0)) (cycle_U{0:=tRel 0})). apply type_App.
   + exact(loop_B_judgment _ (loop_B_local _ loop_fix_local)).
   + exact(loop_P _ (loop_B_local _ (loop_B_local _ loop_fix_local))).
   + change(typing cycle_env (fix_context [loop_def],,vass cycle_name Sort.type0 cycle_B) (tRel 1)(lift0 2 loop_type)).
     apply type_Rel with(decl:=vass cycle_irrelevant_name sSProp loop_type).
     * exact(loop_B_local _ loop_fix_local).
     * reflexivity.
   + change(typing cycle_env (fix_context [loop_def],,vass cycle_name Sort.type0 cycle_B) (tRel 0)(lift0 1 cycle_B)).
     apply type_Rel with(decl:=vass cycle_name Sort.type0 cycle_B).
     * exact(loop_B_local _ loop_fix_local).
     * reflexivity.
Qed.
Context (accepted:PCUICGuard.guard Fix cycle_env [] [loop_def])
 (obligations:guard_obligations cycle_env [loop_def]=[]).
Lemma loop_fix_typed : cycle_env ⨾ [] ⊢ loop_fix : loop_type.
Proof.
 apply type_Fix with(decl:=loop_def).
 - constructor.
 - exact accepted.
 - reflexivity.
 - apply All_def_type_c_of. constructor;[exact(loop_type_judgment _ localenv_nil)|constructor].
 - apply All_def_body_c_of. constructor;[|constructor]. split;[exact loop_body_typed|]. exists sSProp.
   split;[exact(loop_type_typed _ loop_fix_local)|]. constructor;split;[exact I|reflexivity].
 - reflexivity.
 - rw obligations. constructor.
Qed.
Lemma loop_value_typed : cycle_env ⨾ [] ⊢ cycle_value : cycle_B.
Proof.
 apply type_Construct with(mdecl:=cycle_block cycle_N_body)(idecl:=cycle_N_body)(cdecl:=cycle_ctor cycle_N).
 - constructor.
 - split;[split;[right;left;reflexivity|reflexivity]|reflexivity].
 - repeat split;constructor.
 - constructor.
Qed.
Lemma loop_typed : cycle_env ⨾ [] ⊢ loop_term : cycle_U.
Proof.
 change(typing cycle_env [] loop_term(cycle_U{0:=cycle_value})). apply type_App.
 - exact(loop_B_judgment _ localenv_nil).
 - exact(loop_P _ (loop_B_local _ localenv_nil)).
 - exact loop_fix_typed.
 - exact loop_value_typed.
Qed.
Definition loop_P_normal := nfInd cycle_P (normal_instance []) nfNil.
Lemma loop_P_normalized : C.deep_type cycle_env [] cycle_U loop_P_normal sSProp.
Proof.
 eapply C.dn_type_red with(A':=cycle_U).
 - apply C.dn_red_type.
   + exact(loop_P _ localenv_nil).
   + apply C.dn_red_refl.
   + apply C.dn_whnf_ind.
   + apply conv_Refl. exact(loop_P _ localenv_nil).
 - apply C.dn_type_ind with(mdecl:=cycle_block cycle_P_body)(idecl:=cycle_P_body).
   + split;[left;reflexivity|reflexivity].
   + unfold ind_var. destruct (ind_movable cycle_P (cycle_block cycle_P_body) cycle_P_body);reflexivity.
   + exact(loop_P _ localenv_nil).
   + reflexivity.
   + constructor.
Qed.
Theorem loop_normalized : C.deep_normal cycle_env [] loop_term(nfProof loop_P_normal)
 cycle_U loop_P_normal sSProp.
Proof. apply C.dn_normal_proof;[exact loop_typed|exact loop_P_normalized]. Qed.

End TypedCycle.

Lemma loop_raw_fix_step declarations :
 direct_positivity_reduct declarations (trans loop_term)=Some(trans loop_unfolded).
Proof. reflexivity. Qed.
Lemma loop_raw_beta_step declarations :
 direct_positivity_reduct declarations (trans loop_unfolded)=Some(trans loop_term).
Proof. reflexivity. Qed.

(** A term-normal certificate and the guard transport laws alone do not imply
    selected head-reduction accessibility for SProp proofs. *)
Theorem proof_certificate_without_accessibility :
 (cycle_env ⨾ [] ⊢ loop_term : cycle_U) *
 (C.deep_normal cycle_env [] loop_term(nfProof loop_P_normal)cycle_U loop_P_normal sSProp *
 (~Acc(fun next source=>∥positivity_step cycle_env [] source next∥)loop_term)).
Proof. exact(loop_typed I eq_refl,(loop_normalized I eq_refl,loop_inaccessible _ _)). Qed.

(** The concrete partial uniformity worker has no result on this input,
    including [false]. This is stronger than failure to prove accessibility. *)
Section UniformCycle.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(u:Instance.t)(arities:list nat).
Definition uniform_cycle_request q : Prop :=
 q=nt_uniform [trans loop_term] [Ast.tRel 0] \/
 q=nt_uniform [trans loop_unfolded] [Ast.tRel 0].
End UniformCycle.

Section Environment.
Context {cycle_guard:GuardChecker}.
Lemma empty_universes : on_global_univs ContextSet.empty.
Proof.
 repeat split.
 - intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
 - intros x member. unfold global_levels in member. cbn in member.
   apply LevelSet.singleton_spec in member. subst x. reflexivity.
 - exists {|valuation_mono:=fun _=>xH;valuation_poly:=fun _=>0|}.
   intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
Qed.
Lemma empty_udecl : on_udecl ContextSet.empty Monomorphic_ctx.
Proof.
 repeat split.
 - intros x member. exfalso. now apply LevelSet.empty_spec in member.
 - intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
 - exists {|valuation_mono:=fun _=>xH;valuation_poly:=fun _=>0|}.
   intros x member. apply UnivConstraintSet.union_spec in member.
   destruct member as[member|member];exfalso;now apply UnivConstraintSet.empty_spec in member.
Qed.
Lemma cycle_constructor_wf Σ kn s rel cname
 (closed:closedu_sort 0 s=true)(relevance:isSortRel s rel):
 on_constructor (lift_typing typing) Σ kn
 (cycle_block(cycle_body(mkInd kn 0)s rel)) 0
 (cycle_body(mkInd kn 0)s rel) []
 {|cstr_name:=cname;cstr_args:=[];cstr_indices:=[];
   cstr_type:=tInd(mkInd kn 0)[][];cstr_arity:=0|} [].
Proof.
 constructor.
 - reflexivity.
 - reflexivity.
 - split;[exact tt|]. exists s. split;[|constructor;split;[exact I|exact relevance]].
   assert(typed:typing
     (arities_env Σ kn (cycle_block(cycle_body(mkInd kn 0)s rel))) []
     (tInd(mkInd kn 0)[][])(tSort(subst_instance [] s))).
   { eapply type_Ind with(u:=[])
    (mdecl:=arities_decl(cycle_block(cycle_body(mkInd kn 0)s rel)))
    (idecl:=arities_body(cycle_body(mkInd kn 0)s rel)).
   + constructor.
   + split;[left;reflexivity|reflexivity].
   + repeat split;constructor.
   + constructor. }
   change(typing (arities_env Σ kn (cycle_block(cycle_body(mkInd kn 0)s rel))) [] (tInd(mkInd kn 0)[][]) (tSort(subst_instance_sort [] s))) in typed.
   rw (closedu_subst_instance_univ [] s closed) in typed. exact typed.
 - reflexivity.
 - constructor.
 - exact I.
Qed.
Lemma cycle_N_body_wf Σ kn :
 on_ind_body (lift_typing typing) Σ kn
 (cycle_block(cycle_body(mkInd kn 0)Sort.type0 Relevant)) 0
 (cycle_body(mkInd kn 0)Sort.type0 Relevant).
Proof.
 refine {|ind_cunivs:=[[];[]]|}.
 - reflexivity.
 - reflexivity.
 - split;[exact tt|]. exists(Sort.super Sort.type0).
   split;[apply type_Sort;[constructor|apply wf_sort_type0]|]. constructor;split;[exact I|reflexivity].
 - constructor;[apply cycle_constructor_wf;reflexivity|].
   constructor;[apply cycle_constructor_wf;reflexivity|constructor].
 - exact tt.
 - split;[constructor;left;reflexivity|]. constructor. repeat constructor.
 - reflexivity.
Qed.
Lemma cycle_P_body_wf Σ kn :
 on_ind_body (lift_typing typing) Σ kn
 (cycle_block(cycle_body(mkInd kn 0)sSProp Irrelevant)) 0
 (cycle_body(mkInd kn 0)sSProp Irrelevant).
Proof.
 refine {|ind_cunivs:=[[]]|}.
 - reflexivity.
 - reflexivity.
 - split;[exact tt|]. exists(Sort.super sSProp).
   split;[apply type_Sort;[constructor|reflexivity]|]. constructor;split;[exact I|reflexivity].
 - constructor;[apply cycle_constructor_wf;reflexivity|constructor].
 - exact tt.
 - split;[constructor;left;reflexivity|]. constructor. intros k d impossible. destruct k;discriminate.
 - reflexivity.
Qed.
Lemma cycle_N_wf Σ :
 on_inductive (lift_typing typing) Σ cycle_N.(inductive_mind)(cycle_block cycle_N_body).
Proof.
 refine {| onInductives := _; onParams := _; onNpars := _;
   onVariance := _; onNparsRec := _; on_inductive_positive := _ |}.
 - constructor; [apply cycle_N_body_wf|constructor].
 - constructor.
 - reflexivity.
 - vm_compute; reflexivity.
 - cbn. lia.
 - right.
   repeat first [apply Alli_cons | apply Alli_nil | apply All_cons | apply All_nil].
   all: apply cpc_outer_conclusion; constructor.
Qed.
Lemma cycle_P_wf Σ :
 on_inductive (lift_typing typing) Σ cycle_P.(inductive_mind)(cycle_block cycle_P_body).
Proof.
 refine {| onInductives := _; onParams := _; onNpars := _;
   onVariance := _; onNparsRec := _; on_inductive_positive := _ |}.
 - constructor; [apply cycle_P_body_wf|constructor].
 - constructor.
 - reflexivity.
 - vm_compute; reflexivity.
 - cbn. lia.
 - right.
   repeat first [apply Alli_cons | apply Alli_nil | apply All_cons | apply All_nil].
   all: apply cpc_outer_conclusion; constructor.
Qed.
Lemma cycle_env_wf : wf cycle_env.
Proof.
 split;[exact (box empty_universes)|].
 constructor.
 - constructor.
   + constructor.
   + constructor;[constructor|exact empty_udecl|apply cycle_N_wf].
 - constructor.
   + constructor;[discriminate|constructor].
   + exact empty_udecl.
   + apply cycle_P_wf.
Qed.

End Environment.
End NestedSPropCycle.

(** * TemplateNestedPositivityTypedUniformTests *)

(** Executable proof-irrelevant uniformity regressions. Inference must compare
    proposition types, but must not unfold either proof value. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuard.
Import PCUICToTemplate.
Import TemplateNestedPositivityTypedChecker PCUICNestedPositivityAbstraction TemplateConversionTestFixtures TemplateConversionTwoContexts TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Definition typed_uniform_test_universes:template_universe_comparison:={|
 template_sort_compare:=fun s r=>Some(eqb s r);
 template_sort_leq:=fun s r=>Some(eqb s r);
 template_instance_compare:=fun u v=>Some(eqb u v);
 template_instance_mask:=fun _=>None;
 template_retroknowledge:=MetaRocq.Common.Environment.Retroknowledge.empty;
 template_quot_names:=[]|}.
Ltac uniform_join :=
 unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
 unfold graph; apply orec_returns_graph; cbn [template_join_step];
 repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _);
   apply template_split_graph_value; solve_partial_graph|]; cbv beta iota);
 cbn; constructor.
Ltac uniform_infer :=
 unfold infer_template_conversion_with;
 repeat (eapply hasdef_bind;[first[apply template_split_graph_value;solve_partial_graph|uniform_join]|];cbv beta iota);
 first[apply hasdef_ret|apply template_split_graph_value;solve_partial_graph].
Lemma proof_variables_typed_uniform:
 nested_typed_uniform_with(nested_reference_reader (template_split_run [] typed_uniform_test_universes))
 (trans_local proof_variables_context)[Ast.tRel 0][Ast.tRel 1] ↦ Some true.
Proof.
 cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - uniform_infer.
 - apply hasdef_ret.
Qed.

Definition distinct_proof_types_context:PCUICAst.PCUICEnvironment.context:=
 [vass proof_value_name sSProp(tRel 1);vass proof_value_name sSProp(tRel 1);
  proof_type_decl;proof_type_decl].
Lemma different_proof_types_rejected:
 nested_typed_uniform_with(nested_reference_reader (template_split_run [] typed_uniform_test_universes))
 (trans_local distinct_proof_types_context)[Ast.tRel 0][Ast.tRel 1] ↦ Some false.
Proof.
 cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - uniform_infer.
 - apply hasdef_ret.
Qed.
Lemma unknown_proof_rejected:
 nested_typed_uniform_with(nested_reference_reader (template_split_run [] typed_uniform_test_universes))
 (trans_local proof_variables_context)[Ast.tRel 100][Ast.tRel 1] ↦ None.
Proof.
 cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - unfold infer_template_conversion_with.
   eapply hasdef_bind;[apply template_split_graph_value;solve_partial_graph|apply hasdef_ret].
 - apply hasdef_ret.
Qed.

Module LoopUniform.
Import NestedSPropCycle.
Definition loop_declarations:=
 match trans_global_decls cycle_env.1.(PCUICEnvironment.declarations)with
 | Some ds=>ds|None=>[]end.
Definition loop_proof_context:Ast.Env.context:=
 [{|TemplateBasicAst.decl_name:=cycle_irrelevant_name;TemplateBasicAst.decl_body:=None;TemplateBasicAst.decl_type:=trans cycle_U|}].
Lemma looping_proof_typed_uniform:
 nested_typed_uniform_with(nested_reference_reader (template_split_run loop_declarations typed_uniform_test_universes))
 loop_proof_context[trans loop_term][Ast.tRel 0] ↦ Some true.
Proof.
 cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - uniform_infer.
 - apply hasdef_ret.
Qed.
Lemma looping_proof_classified:
 nested_source_sort_with(template_split_run loop_declarations typed_uniform_test_universes)
 loop_proof_context(trans loop_term) ↦ Some sSProp.
Proof.
 unfold nested_source_sort_with. eapply hasdef_bind.
 - apply template_split_graph_value;solve_partial_graph.
 - apply template_split_graph_value;solve_partial_graph.
Qed.
Definition unused_owner:inductive:=mkInd(MPfile [],"UniformOwner")0.
Definition unused_marker:inductive:=mkInd(MPfile [],"UniformMarker")0.
Lemma looping_proof_abstraction_opaque:
 nested_typed_abstraction loop_declarations
 (nested_reference_reader (template_split_run loop_declarations typed_uniform_test_universes))
 unused_owner unused_marker [] 1 loop_proof_context [Ast.tRel 0](trans loop_term) ↦ Some(trans loop_term).
Proof.
 exact(nested_typed_abstraction_proof_leaf loop_declarations
   (nested_reference_reader (template_split_run loop_declarations typed_uniform_test_universes))
   unused_owner unused_marker [] 1 loop_proof_context [Ast.tRel 0](trans loop_term)
   looping_proof_classified).
Qed.
End LoopUniform.

(** The annotated specification accepts the same distinct proof variables as
    the executable typed helper. This result holds for every guard. *)
Section AnnotatedProofUniformity.
Context {gc:GuardChecker}.
#[local] Existing Instance sprop_checker_flags.
Example proof_variables_annotated_uniform {pc : PositivityCriterion} {pst : PositivityStable}:
 nested_typed_uniform_parameters
  (empty_ext {|universes:=ContextSet.empty;declarations:=[];retroknowledge:=Retroknowledge.empty|})
  proof_variables_context[tRel 0][tRel 1].
Proof.
 eapply nested_uniform_proof_parameter;
 [exact proof_variables_second|exact proof_variables_first|exact proof_variables_sorted].
Qed.
End AnnotatedProofUniformity.

(** * TemplateNestedPositivityTypedCandidatesTests *)

(** Candidate fallback and recursive-head uniformity must keep proofs opaque,
    including after the preferred field check rejects its result. *)
Import utils.
Import BasicAst Universes.
Import PCUICToTemplate.
Import TemplateNestedPositivityTypedChecker TemplateNestedPositivityChecker TemplateConversionFoundations TemplateConversion TemplateConversionTwoContexts TemplateConversionTestFixtures PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Module ProofFallback.
Import LoopUniform.
Definition rejected_body(_:unit):orec unit(fun _=>bool)bool:=
 nested_typed_candidate_preferred loop_declarations
 (nested_reference_reader (template_split_run loop_declarations typed_uniform_test_universes))
 unused_owner unused_marker [] 1 loop_proof_context[Ast.tRel 0]
 (trans TemplateNestedPositivityTests.NestedSPropCycle.loop_term)(fun _=>o_ret false).
Lemma rejected_proof_fallback_terminates:computational_pfix rejected_body tt ↦ false.
Proof.
 apply(proj1(@computational_pfix_graph_iff unit(fun _=>bool)rejected_body tt false)),orec_returns_graph.
 unfold rejected_body. apply nested_typed_proof_fallback_rejects.
 - exact looping_proof_classified.
 - constructor.
Qed.
End ProofFallback.

Module RecursiveProofUniformity.
Definition owner:=mkInd(MPfile [],"ProofUniformContainer")0.
Definition marker:=mkInd(MPfile [],"ProofUniformMarker")0.
Definition params:=trans_local[proof_first_decl;proof_type_decl].
Definition body:Ast.Env.one_inductive_body:={|
 Ast.Env.ind_name:="ProofUniformContainer";
 Ast.Env.ind_indices:=[];Ast.Env.ind_sort:=Sort.type0;
 Ast.Env.ind_type:=Ast.tProd proof_type_name(Ast.tSort sSProp)
   (Ast.tProd proof_value_name(Ast.tRel 0)(Ast.tSort Sort.type0));
 Ast.Env.ind_kelim:=IntoAny;
 Ast.Env.ind_ctors:=[];Ast.Env.ind_projs:=[];Ast.Env.ind_relevance:=Relevant|}.
Definition block:Ast.Env.mutual_inductive_body:={|
 Ast.Env.ind_finite:=Finite;Ast.Env.ind_npars:=2; Ast.Env.ind_npars_rec := 2;Ast.Env.ind_params:=params;
 Ast.Env.ind_bodies:=[body];Ast.Env.ind_universes:=Monomorphic_ctx;Ast.Env.ind_variance:=None|}.
Definition declarations:Ast.Env.global_declarations:=[(owner.(inductive_mind),Ast.Env.InductiveDecl block)].
Definition run:=nested_reference_reader (template_split_run declarations typed_uniform_test_universes).
Definition context:=trans_local proof_variables_context.
Definition formal:=[Ast.tRel 2;Ast.tRel 1].
Definition source:=Ast.mkApps(Ast.tInd owner [])[Ast.tRel 2;Ast.tRel 0].
Definition result:=Ast.tInd marker [].
Lemma source_classified:nested_source_sort_with run context source ↦ Some(Sort.super(subst_instance_sort [] Sort.type0)).
Proof.
 unfold nested_source_sort_with. eapply hasdef_bind.
 - apply template_split_graph_value;solve_partial_graph.
 - apply template_split_graph_value;solve_partial_graph.
Qed.
Lemma proof_prefix_uniform:nested_typed_uniform_with run context[Ast.tRel 2;Ast.tRel 0]formal ↦ Some true.
Proof.
 unfold formal. cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - uniform_infer.
 - eapply hasdef_bind.
   + uniform_infer.
   + apply hasdef_ret.
Qed.
Lemma recursive_proof_abstracted:
 nested_typed_abstraction declarations run owner marker [] 2 context formal source ↦ Some result.
Proof.
 apply(proj1(computational_pfix_graph_iff _ _ _)),orec_returns_graph.
 cbn[nested_typed_abstraction_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact source_classified.
 - change(orec_returns(nested_typed_abstraction_body declarations run owner marker [] 2)
   (orec_bind(o_lift(nested_typed_uniform_with run context[Ast.tRel 2;Ast.tRel 0]formal))
     (fun uniform=>o_ret(match uniform with Some true=>Some result|_=>None end)))(Some result)).
   eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact proof_prefix_uniform|constructor].
Qed.
Lemma recursive_proof_candidates:
 nested_typed_candidates declarations run owner marker [] 2 context formal source ↦ [result].
Proof.
 apply(proj1(computational_pfix_graph_iff _ _ _)),orec_returns_graph.
 cbn[nested_typed_candidate_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact source_classified.
 - change(orec_returns(nested_typed_candidate_body declarations run owner marker [] 2)
   (orec_bind(orec_bind(o_lift(nested_typed_uniform_with run context[Ast.tRel 2;Ast.tRel 0]formal))
     (fun uniform=>o_ret(match uniform with Some true=>[result]|_=>[]end)))(fun results=>o_ret results))[result]).
   eapply orec_returns_bind.
   + eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact proof_prefix_uniform|constructor].
   + constructor.
Qed.
Lemma recursive_proof_specification:
 ∥nested_typed_raw_abstraction declarations run owner marker [] 2 context formal source result∥.
Proof. apply nested_typed_abstraction_sound. exact recursive_proof_abstracted. Qed.
End RecursiveProofUniformity.

(** * TemplateDeclarationUniformityTests *)

(** Executable checks of mutual-member bounds and proof-irrelevant parameters. *)
Import utils.
Import BasicAst Universes.
Import PCUICAst.
Import PCUICToTemplate.
Import TemplateDeclarationUniformity TemplateNestedPositivityTypedChecker TemplateNestedPositivityChecker TemplateConversion TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionTestFixtures PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Module MutualSource.
Definition kn := (MPfile [], "UniformMutual").
Definition owner := mkInd kn 0.
Definition marker := mkInd (MPfile [], "UniformMarker") 0.
Definition arity : Ast.Env.one_inductive_body :=
 {| Ast.Env.ind_name := "member"; Ast.Env.ind_indices := [];
    Ast.Env.ind_sort := Sort.type0; Ast.Env.ind_type := Ast.tSort Sort.type0;
    Ast.Env.ind_kelim := IntoAny; Ast.Env.ind_ctors := []; Ast.Env.ind_projs := [];
    Ast.Env.ind_relevance := Relevant |}.
Definition block : Ast.Env.mutual_inductive_body :=
 {| Ast.Env.ind_finite := Finite; Ast.Env.ind_npars := 0; Ast.Env.ind_npars_rec := 0;
    Ast.Env.ind_params := []; Ast.Env.ind_bodies := [arity; arity];
    Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Definition declarations : Ast.Env.global_declarations := [(kn, Ast.Env.InductiveDecl block)].
Definition run := nested_reference_reader (template_split_run declarations typed_uniform_test_universes).
Definition source := Ast.tInd (mkInd kn 1) [].
Definition result := Ast.tInd marker [].
Lemma classified : nested_source_sort_with run [] source ↦ Some (Sort.super (subst_instance_sort [] Sort.type0)).
Proof.
 unfold nested_source_sort_with. eapply hasdef_bind.
 - apply template_split_graph_value; solve_partial_graph.
 - apply template_split_graph_value; solve_partial_graph.
Qed.
Lemma second_member_accepted :
 declaration_uniform_abstraction declarations run owner marker [] 2 0 [] [] source ↦ Some result.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)), orec_returns_graph.
 cbn [declaration_uniform_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact classified.
 - change (orec_returns (declaration_uniform_body declarations run owner marker [] 2 0)
     (orec_bind (o_lift (nested_typed_uniform_with run [] [] []))
      (fun uniform => o_ret (match uniform with Some true => Some result | _ => None end))) (Some result)).
   eapply orec_returns_bind.
   + apply nested_candidate_lift_returns, hasdef_ret.
   + constructor.
Qed.
Lemma member_outside_block_rejected :
 declaration_uniform_abstraction declarations run owner marker [] 1 0 [] [] source ↦ None.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)), orec_returns_graph.
 cbn [declaration_uniform_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact classified.
 - change (orec_returns (declaration_uniform_body declarations run owner marker [] 1 0) (o_ret (None : option Ast.term)) (None : option Ast.term)).
   constructor.
Qed.
End MutualSource.

Module ProofParameters.
Import RecursiveProofUniformity.
Lemma proof_parameter_values_remain_opaque :
 declaration_uniform_abstraction declarations run owner marker [] 1 2 context formal source ↦ Some result.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)), orec_returns_graph.
 cbn [declaration_uniform_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact source_classified.
 - change (orec_returns (declaration_uniform_body declarations run owner marker [] 1 2)
     (orec_bind (o_lift (nested_typed_uniform_with run context [Ast.tRel 2; Ast.tRel 0] formal))
      (fun uniform => o_ret (match uniform with Some true => Some result | _ => None end))) (Some result)).
   eapply orec_returns_bind.
   + apply nested_candidate_lift_returns. exact proof_prefix_uniform.
   + constructor.
Qed.
End ProofParameters.

(** * UniformPrefixSelectionTests *)

Import utils.
Import PCUICUniformParameters PCUICUniformParametersTests.
Import TemplateDeclarationUniformity.
Import Util Partial.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Section NonuniformSuffix.
  Context (Σ : global_env_ext).
  Definition changed_partial_check n : partial bool :=
    p_ret (match changed_prefix_check Σ n with Some _ => true | None => false end).

  Lemma changed_partial_check_sound n :
    changed_partial_check n ↦ true -> ∥ changed_prefix_certificate Σ n ∥.
  Proof.
    unfold changed_partial_check. intro checked.
    apply uniform_return_observation in checked.
    destruct (changed_prefix_check Σ n) as [cert|]; [now apply sq | discriminate].
  Qed.

  Lemma changed_partial_check_rejection n : n <= 2 ->
    changed_partial_check n ↦ false -> changed_prefix_certificate Σ n -> False.
  Proof.
    intros bounded checked cert. unfold changed_partial_check in checked.
    apply uniform_return_observation in checked.
    destruct (changed_prefix_check Σ n) eqn:observation; [discriminate |].
    eapply changed_prefix_check_complete; eassumption.
  Qed.

  Example partial_selector_retains_uniform_parameter :
    uniform_prefix_select changed_partial_check 2 ↦ Some 1.
  Proof.
    cbn [uniform_prefix_select].
    eapply hasdef_bind with (w := false); [apply hasdef_ret |].
    eapply hasdef_bind with (w := true); [apply hasdef_ret | apply hasdef_ret].
  Qed.

  Example partial_selected_count_is_maximal n : n <= 2 ->
    changed_prefix_certificate Σ n -> n <= 1.
  Proof.
    destruct (uniform_prefix_select_maximal changed_partial_check
      (changed_prefix_certificate Σ) 2 1
      (fun m _ => changed_partial_check_sound m) changed_partial_check_rejection
      partial_selector_retains_uniform_parameter) as [_ [_ largest]].
    exact (largest n).
  Qed.
End NonuniformSuffix.

(** Lack of a completed check must not silently become a smaller count. *)
Definition incomplete_prefix_check n : partial bool :=
  match n with 2 => undefined | _ => p_ret true end.

Example smaller_check_is_defined : incomplete_prefix_check 1 ↦ true.
Proof. apply hasdef_ret. Qed.

Example undefined_larger_check_remains_undefined result :
  uniform_prefix_select incomplete_prefix_check 2 ↦ result -> False.
Proof.
  intro execution. cbn [uniform_prefix_select] in execution.
  destruct (uniform_bind_observation _ _ _ execution) as [answer [[impossible _] _]].
  exact impossible.
Qed.
