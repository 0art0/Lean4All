(* Distributed under the terms of the MIT license. *)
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
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity PartialFixpoint.
From Partial Require Import Util Partial PFix.

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Module NestedSPropCycle.
#[local] Existing Instance sprop_checker_flags.
#[local] Instance loop_guard : GuardChecker := {|PCUICGuard.guard:=fun _ _ _ _=>True; PCUICGuard.guard_obligations:=fun _ _=>[]|}.
#[local] Instance loop_guard_correct : GuardCheckerCorrect.
Proof. constructor;constructor;intros;try exact I;reflexivity. Qed.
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
 typing cycle_env Γ cycle_B(tSort Sort.type0).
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
 typing cycle_env Γ cycle_U(tSort sSProp).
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
 typing cycle_env Γ loop_type(tSort sSProp).
Proof. apply type_Prod;[exact(loop_B_judgment _ local)|exact(loop_P _ (loop_B_local _ local))]. Qed.
Lemma loop_type_judgment Γ (local:wf_local cycle_env Γ):
 lift_typing typing cycle_env Γ(j_vass_s cycle_irrelevant_name loop_type sSProp).
Proof. split;[exact tt|]. exists sSProp. split;[exact(loop_type_typed _ local)|]. constructor;split;reflexivity. Qed.
Lemma loop_fix_local : wf_local cycle_env(fix_context [loop_def]).
Proof. change(wf_local cycle_env [vass cycle_irrelevant_name sSProp loop_type]).
 constructor;[constructor|exact(loop_type_judgment _ localenv_nil)]. Qed.
Lemma loop_body_typed : typing cycle_env(fix_context [loop_def])loop_body loop_type.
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
Lemma loop_fix_typed : typing cycle_env [] loop_fix loop_type.
Proof.
 apply type_Fix with(decl:=loop_def).
 - constructor.
 - exact accepted.
 - reflexivity.
 - constructor;[exact(loop_type_judgment _ localenv_nil)|constructor].
 - constructor;[|constructor]. split;[exact loop_body_typed|]. exists sSProp.
   split;[exact(loop_type_typed _ loop_fix_local)|]. constructor;split;[exact I|reflexivity].
 - reflexivity.
 - rw obligations. constructor.
Qed.
Lemma loop_value_typed : typing cycle_env [] cycle_value cycle_B.
Proof.
 apply type_Construct with(mdecl:=cycle_block cycle_N_body)(idecl:=cycle_N_body)(cdecl:=cycle_ctor cycle_N).
 - constructor.
 - split;[split;[right;left;reflexivity|reflexivity]|reflexivity].
 - repeat split;constructor.
 - constructor.
Qed.
Lemma loop_typed : typing cycle_env [] loop_term cycle_U.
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
   + apply cumul_Refl. exact(loop_P _ localenv_nil).
 - apply C.dn_type_ind with(mdecl:=cycle_block cycle_P_body)(idecl:=cycle_P_body).
   + split;[left;reflexivity|reflexivity].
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
 typing cycle_env [] loop_term cycle_U *
 (C.deep_normal cycle_env [] loop_term(nfProof loop_P_normal)cycle_U loop_P_normal sSProp *
 (~Acc(fun next source=>∥positivity_step cycle_env [] source next∥)loop_term)).
Proof. exact(loop_typed I eq_refl,(loop_normalized I eq_refl,loop_inaccessible _ _)). Qed.

(** The concrete partial uniformity worker has no result on this input,
    including [false]. This is stronger than failure to prove accessibility. *)
Section UniformCycle.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(u:Instance.t)(arities:list nat).
Let worker:=nested_template_body declarations kn u arities.
Definition uniform_cycle_request q : Prop :=
 q=nt_uniform [trans loop_term] [Ast.tRel 0] \/
 q=nt_uniform [trans loop_unfolded] [Ast.tRel 0].
Lemma uniform_cycle_invariant :
 funind worker uniform_cycle_request (fun q (_:nested_template_response q)=>False).
Proof.
 intros q [same | same]; subst q.
 - change(uniform_cycle_request(nt_uniform [trans loop_unfolded] [Ast.tRel 0]) /\
     (forall result:bool,False->False)).
   split;[right;reflexivity|intros result impossible;exact impossible].
 - change(uniform_cycle_request(nt_uniform [trans loop_term] [Ast.tRel 0]) /\
     (forall result:bool,False->False)).
   split;[left;reflexivity|intros result impossible;exact impossible].
Qed.
Theorem uniform_cycle_no_result result :
 ~graph worker (nt_uniform [trans loop_term] [Ast.tRel 0]) result.
Proof.
 intro execution.
 exact(funind_graph worker uniform_cycle_request
   (fun q (_:nested_template_response q)=>False) _ _
   uniform_cycle_invariant (or_introl eq_refl) execution).
Qed.
Theorem uniform_cycle_undefined :
 ~defined(template_nested_positivity declarations kn u arities
   (nt_uniform [trans loop_term] [Ast.tRel 0])).
Proof.
 intro execution. eapply uniform_cycle_no_result.
 exact(computational_pfix_graph _ _ execution).
Qed.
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
 - change(comparison_positive_constructor (cumulSpec0 typing) Σ kn
    (cycle_block(cycle_body(mkInd kn 0)s rel)) 0 []
    (tInd(mkInd kn 0)(abstract_ind_instance(cycle_block(cycle_body(mkInd kn 0)s rel)))[])).
   constructor. constructor.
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
   onVariance := _; onNparsRec := _ |}.
 - constructor; [apply cycle_N_body_wf|constructor].
 - constructor.
 - reflexivity.
 - vm_compute; reflexivity.
 - cbn. lia.
Qed.
Lemma cycle_P_wf Σ :
 on_inductive (lift_typing typing) Σ cycle_P.(inductive_mind)(cycle_block cycle_P_body).
Proof.
 refine {| onInductives := _; onParams := _; onNpars := _;
   onVariance := _; onNparsRec := _ |}.
 - constructor; [apply cycle_P_body_wf|constructor].
 - constructor.
 - reflexivity.
 - vm_compute; reflexivity.
 - cbn. lia.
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
