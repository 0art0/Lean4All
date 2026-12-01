(* Distributed under the terms of the MIT license. *)
(** * Progress of guarded weak-head reduction *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICSize
 PCUICCases PCUICGlobalEnv PCUICEquality PCUICWfUniverses PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
 PCUICNormalComplete PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICConversionCongruence.
From Stdlib Require Import Arith.Peano_dec Lia.
Section StepProgress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Lemma guard_position_under_application Γ na sa sb A B f a q
 (position : retained_guard_position (Σ := Σ) Γ f q) :
 retained_guard_position (Σ := Σ) Γ (tApp na sa sb A B f a) q.
Proof.
 destruct (PCUICNormalSyntax.isFixApp f) eqn:fixHead.
 2: { eapply rgp_app; eassumption. }
 unfold PCUICNormalSyntax.isFixApp, head in fixHead.
 destruct (decompose_app f) as [h args] eqn:spine. destruct h; try discriminate.
 destruct (retained_guard_position_fix Γ f q position mfix idx args spine)
   as [narg [fn [arg [Targ [unfolded [selected [typed inner]]]]]]].
 eapply (rgp_fix Γ (tApp na sa sb A B f a) mfix idx (args ++ [mk_app_annot na sa sb A B a]) narg fn arg Targ q);
   [|exact unfolded| |exact typed|exact inner].
 - change (decompose_app (mkApp (mk_app_annot na sa sb A B a) f) = (tFix mfix idx, args ++ [mk_app_annot na sa sb A B a])).
   rewrite decompose_app_mkApp. unfold head, arguments. now rewrite spine.
 - rewrite nth_error_app1; [exact selected|exact (nth_error_Some_length selected)].
Qed.
Lemma singleton_step_progress (guards : typed_view_attempt (Σ := Σ))
 {Γ ci p c brs T v} (typed : ∥ Σ ⨾ Γ ⊢ tCase ci p c brs : T ∥)
 (step : TypingCertificates.whred1 Σ Γ (tCase ci p c brs) v)
 (data : TypingCertificates.irrelevant_case_data Σ Γ ci p c brs)
 (coverage : neutral_guard_queries_total guards Γ (tCase ci p c brs)) :
 guarded_case_head_step_using wfΣ hInj hNorm hComparison guards Γ (tCase ci p c brs) T typed <> None.
Proof.
 unfold guarded_case_head_step_using.
 destruct (singleton_case_dec ci p brs) as [d|] eqn:recognized.
 2: { exfalso. exact (singleton_case_dec_total wfΣ data recognized). }
 destruct (bool_dec (constructor_fields_are_proofs (sc_cdecl ci p brs d)) true) as [fields|data_fields].
 2: { exfalso.
   assert (no : constructor_fields_are_proofs (sc_cdecl ci p brs d) = true ->
     ∥ convSpec0 typing Σ (singleton_guard_context Γ d)
       (singleton_guard_left d c) (singleton_guard_right d) (tSort p.(psort)) ∥ -> False).
   { intros impossible _. contradiction. }
   pose proof (singleton_stuck_certificate wfΣ hInj hNorm hComparison d typed no) as [neutral].
   destruct wfΣ as [w], hNorm as [norm], hInj as [inj].
   exact (PCUICNormalComplete.deep_whnf_nostep w norm inj (TypingCertificates.dn_whnf_ne Σ Γ _ neutral) step). }
 eapply boolean_check_progress; [exact fields|intro field_check].
 destruct (singleton_guard_typing wfΣ d typed) as [[left right] sorted].
 destruct (guards _ _ _ _ _ left right sorted) as [[equal|error no]|] eqn:compared.
 - discriminate.
 - exfalso. pose proof (singleton_stuck_certificate wfΣ hInj hNorm hComparison d typed (fun _ => no)) as [neutral].
   destruct wfΣ as [w], hNorm as [norm], hInj as [inj].
   exact (PCUICNormalComplete.deep_whnf_nostep w norm inj (TypingCertificates.dn_whnf_ne Σ Γ _ neutral) step).
 - exfalso. exact (coverage _ _ _ _ (rgp_here Γ ci p c brs) d left right sorted compared).
Qed.
Lemma direct_beta_progress Γ na sa sb A B na' sa' sb' A' B' b a :
 direct_head_step (Σ := Σ) Γ (tApp na sa sb A B (tLambda na' sa' sb' A' B' b) a) <> None.
Proof. discriminate. Qed.
Lemma direct_zeta_progress Γ na sB b B t T :
 direct_head_step (Σ := Σ) Γ (tLetIn na sB b B t T) <> None.
Proof. discriminate. Qed.
Lemma direct_rel_progress Γ i body
 (found : option_map decl_body (nth_error Γ i) = Some (Some body)) :
 direct_head_step (Σ := Σ) Γ (tRel i) <> None.
Proof.
 destruct (nth_error Γ i) as [[na [b|] A sd]|] eqn:lookup in found; cbn in found; try discriminate.
 cbn [direct_head_step].
 eapply option_check_progress; [exact lookup|intro looked]. discriminate.
Qed.
Lemma direct_delta_progress Γ k inst decl body
 (declared : declared_constant Σ k decl) (body_eq : decl.(cst_body) = Some body) :
 direct_head_step (Σ := Σ) Γ (tConst k inst) <> None.
Proof.
 assert (found : lookup_env Σ k = Some (ConstantDecl decl)).
 { destruct wfΣ as [w]. unshelve eapply declared_constant_to_gen in declared; tea. }
 cbn [direct_head_step].
 eapply option_check_progress; [exact found|intro lookup].
 destruct decl as [ty b univs rel]. cbn in *. subst b. discriminate.
Qed.
Lemma direct_iota_progress Γ ci k inst args p brs br md id
 (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
 (selected : nth_error brs k = Some br)
 (lengths : #|args| = ci.(ci_npar) + context_assumptions br.(bcontext))
 (instances : PCUICDeepNormal.iota_instance_eqb Σ ci.(ci_ind) md id inst p.(puinst) = true) :
 direct_eliminator_step (Σ := Σ) Γ (tCase ci p (tConstruct ci.(ci_ind) k inst args) brs) <> None.
Proof.
 cbn [direct_eliminator_step].
 destruct (Classes.eq_dec ci.(ci_ind) ci.(ci_ind)) as [same|no]; [|contradiction].
 eapply option_pair_check_progress; [eapply head_declared_inductive_lookup; [exact wfΣ|exact declared]|intro lookup].
 destruct id as [name indices sort ty typeSort kelim ctors projs rel]. cbn in *. subst rel.
 eapply option_check_progress; [exact selected|intro branch].
 destruct (Nat.eq_dec #|args| (ci.(ci_npar) + context_assumptions br.(bcontext))) as [arity|no]; [|contradiction].
 eapply boolean_check_progress; [exact instances|intro instanceCheck]. discriminate.
Qed.
Lemma direct_projection_progress Γ pr inst pars s args inst' arg
 (selected : nth_error args (pr.(proj_npars) + pr.(proj_arg)) = Some arg)
 (instances : normal_form_eqb Σ (normal_instance inst) (normal_instance inst') = true) :
 direct_eliminator_step (Σ := Σ) Γ (tProj pr inst pars s (tConstruct pr.(proj_ind) 0 inst' args)) <> None.
Proof.
 cbn [direct_eliminator_step].
 destruct (Classes.eq_dec pr.(proj_ind) pr.(proj_ind)) as [same|no]; [|contradiction].
 eapply option_check_progress; [exact selected|intro field].
 eapply boolean_check_progress; [exact instances|intro instanceCheck]. discriminate.
Qed.
Lemma cofix_projection_progress Γ pr inst pars s ds idx args narg fn
 (unfolding : unfold_cofix ds idx = Some (narg,fn)) :
 cofix_projection_step (Σ := Σ) Γ pr inst pars s (mkApps (tCoFix ds idx) args) <> None.
Proof.
 unfold cofix_projection_step.
 eapply (pair_check_progress _ _ (tCoFix ds idx) args); [apply decompose_app_mkApps; reflexivity|intro spine].
 eapply option_pair_check_progress; [exact unfolding|intro unfolded]. discriminate.
Qed.
Lemma lift_case_step_progress Γ ci p brs t u md id
 (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
 (step : PCUICDeepNormal.normal_derivation Σ (PCUICDeepNormal.nj_step Γ t u)) :
 lift_eliminator_frame_step Γ (ShallowCase ci p brs) step <> None.
Proof.
 cbn [lift_eliminator_frame_step].
 eapply option_pair_check_progress; [eapply head_declared_inductive_lookup; [exact wfΣ|exact declared]|intro lookup].
 destruct id as [name indices sort ty typeSort kelim ctors projs rel]. cbn in *. subst rel. discriminate.
Qed.
Lemma fix_computational_progress Γ t ds idx args narg fn a
 (later : forall u, size u < size t -> computational_head_step_result (Σ := Σ) Γ u)
 (spine : decompose_app t = (tFix ds idx,args))
 (unfolding : unfold_fix ds idx = Some (narg,fn))
 (selected : nth_error args narg = Some a) (relevant : isSortRel a.(aa_sdom) Relevant)
 (later_progress : forall lower, is_constructor narg (map aa_arg args) = false -> later a.(aa_arg) lower <> None) :
 fix_computational_step Γ t later <> None.
Proof.
 unfold fix_computational_step.
 eapply (pair_check_progress _ _ (tFix ds idx) args); [exact spine|intro sameSpine].
 eapply option_pair_check_progress; [exact unfolding|intro unfolded].
 eapply option_check_progress; [exact selected|intro argument].
 destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Relevant) as [rel|no]; [|contradiction].
 apply boolean_cases_progress; intro constructorCheck; [discriminate|].
 destruct (later a.(aa_arg) _) as [[a' step]|] eqn:computed; [discriminate|].
 exfalso. eapply later_progress; eassumption.
Qed.
Lemma guarded_fix_argument_progress Γ t ds idx args narg fn a
 (later : forall u, size u < size t -> guarded_search_result (Σ := Σ) Γ u)
 (spine : decompose_app t = (tFix ds idx,args))
 (unfolding : unfold_fix ds idx = Some (narg,fn))
 (selected : nth_error args narg = Some a) (relevant : isSortRel a.(aa_sdom) Relevant)
 (later_progress : forall lower U typed, later a.(aa_arg) lower U typed <> None)
 T (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥) :
 guarded_fix_argument_step wfΣ Γ t later T typed <> None.
Proof.
 unfold guarded_fix_argument_step.
 eapply (pair_check_progress _ _ (tFix ds idx) args); [exact spine|intro sameSpine].
 eapply option_pair_check_progress; [exact unfolding|intro unfolded].
 eapply option_check_progress; [exact selected|intro argument].
 destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Relevant) as [rel|no]; [|contradiction].
 destruct (later a.(aa_arg) _ _ _) as [[a' [step judgement]]|] eqn:computed; [discriminate|].
 exfalso. eapply later_progress; exact computed.
Qed.

Lemma declared_lookup_constant {c decl} :
 declared_constant Σ c decl -> lookup_constant Σ c = Some decl.
Proof.
 intro d. destruct wfΣ as [w]. unshelve eapply declared_constant_to_gen in d; tea.
 unfold lookup_constant, lookup_constant_gen. rewrite d. reflexivity.
Qed.
Lemma quot_mk_spine_view_progress mk u' decl' m1 m2 m3
 (lookup : lookup_constant Σ mk = Some decl') (kind : decl'.(cst_quot) = Some QuotMk) :
 quot_mk_spine_view (Σ := Σ) (tConst mk u') [m1; m2; m3] <> None.
Proof.
 unfold quot_mk_spine_view. cbn.
 eapply option_check_progress; [exact lookup|intro found].
 eapply option_check_progress; [exact kind|intro foundKind]. cbn. discriminate.
Qed.
Lemma quot_mk_spine_view_blocked h margs
 (blocked : quot_mk_spineb Σ (mkApps h margs) = false) (ordinary : isApp h = false) :
 quot_mk_spine_view (Σ := Σ) h margs = None.
Proof.
 destruct (quot_mk_spine_view h margs) as [(mk & u' & decl' & m1 & m2 & m3 & lookup & kind & eh & em)|];
   [exfalso|reflexivity].
 subst h margs. unfold quot_mk_spineb in blocked.
 rewrite decompose_app_mkApps in blocked; [|reflexivity].
 unfold quot_kind_of in blocked. rewrite lookup, kind in blocked. discriminate blocked.
Qed.
Lemma quot_lift_computational_progress Γ t lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 na sA sB A B
 (later : forall v, size v < size t -> computational_head_step_result (Σ := Σ) Γ v)
 (shape : t = mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
 (lookup : lookup_constant Σ lift = Some decl) (kind : decl.(cst_quot) = Some QuotLift)
 (lookup' : lookup_constant Σ mk = Some decl') (kind' : decl'.(cst_quot) = Some QuotMk)
 (mkSpine : n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3])
 (relevant : isSortRel n6.(aa_sdom) Relevant)
 (relevant3 : Sort.is_propositional m3.(aa_scod) = false)
 (domain : quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B)) :
 quot_computational_step Γ t later <> None.
Proof.
 unfold quot_computational_step.
 eapply (pair_check_progress _ _ (tConst lift u) [n1; n2; n3; n4; n5; n6]);
   [rewrite shape; apply decompose_app_mkApps; reflexivity|intro sameSpine].
 eapply option_check_progress; [exact lookup|intro found]. eapply option_check_progress; [exact kind|intro foundKind]. cbn.
 destruct (Classes.eq_dec (relevance_of_sort n6.(aa_sdom)) Relevant) as [rel|no]; [|contradiction].
 destruct (quot_mk_spine_view (decompose_app n6.(aa_arg)).1 (decompose_app n6.(aa_arg)).2)
   as [(mk0 & u0 & decl0 & p1 & p2 & p3 & lookup0 & kind0 & eh & em)|] eqn:view.
 2:{ exfalso. rewrite mkSpine, decompose_app_mkApps in view; [|reflexivity]. cbn in view.
     exact (quot_mk_spine_view_progress mk u' decl' m1 m2 m3 lookup' kind' view). }
 assert (same3 : p3 = m3).
 { pose proof em as em'. rewrite mkSpine, decompose_app_mkApps in em'; [|reflexivity].
   cbn in em'. congruence. }
 destruct (Bool.bool_dec (Sort.is_propositional p3.(aa_scod)) false) as [rel3|no3];
   [|exfalso; apply no3; rewrite same3; exact relevant3].
 eapply option_check_progress; [exact domain|intro foundDomain]. cbn. discriminate.
Qed.
Lemma quot_ind_computational_progress Γ t ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 na sA sB A B
 (later : forall v, size v < size t -> computational_head_step_result (Σ := Σ) Γ v)
 (shape : t = mkApps (tConst ind u) [n1; n2; n3; n4; n5])
 (lookup : lookup_constant Σ ind = Some decl) (kind : decl.(cst_quot) = Some QuotInd)
 (lookup' : lookup_constant Σ mk = Some decl') (kind' : decl'.(cst_quot) = Some QuotMk)
 (mkSpine : n5.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3])
 (principal : principal_annotsb decl'.(cst_type)@[u'] [m1; m2; m3] = true)
 (relevant : isSortRel n5.(aa_sdom) Relevant)
 (domain : quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B)) :
 quot_computational_step Γ t later <> None.
Proof.
 unfold quot_computational_step.
 eapply (pair_check_progress _ _ (tConst ind u) [n1; n2; n3; n4; n5]);
   [rewrite shape; apply decompose_app_mkApps; reflexivity|intro sameSpine].
 eapply option_check_progress; [exact lookup|intro found]. eapply option_check_progress; [exact kind|intro foundKind]. cbn.
 destruct (Classes.eq_dec (relevance_of_sort n5.(aa_sdom)) Relevant) as [rel|no]; [|contradiction].
 destruct (quot_mk_spine_view (decompose_app n5.(aa_arg)).1 (decompose_app n5.(aa_arg)).2)
   as [(mk0 & u0 & decl0 & p1 & p2 & p3 & lookup0 & kind0 & eh & em)|] eqn:view.
 2:{ exfalso. rewrite mkSpine, decompose_app_mkApps in view; [|reflexivity]. cbn in view.
     exact (quot_mk_spine_view_progress mk u' decl' m1 m2 m3 lookup' kind' view). }
 eapply option_check_progress; [exact domain|intro foundDomain]. cbn.
 assert (heads : (decompose_app n5.(aa_arg)).1 = tConst mk u' /\ (decompose_app n5.(aa_arg)).2 = [m1; m2; m3]).
 { rewrite mkSpine, decompose_app_mkApps by reflexivity. split; reflexivity. }
 destruct heads as [h1 h2].
 assert (e12 : tConst mk0 u0 = tConst mk u') by congruence.
 assert (e35 : [p1; p2; p3] = [m1; m2; m3]) by congruence.
 injection e12 as e1 e2. injection e35 as e3 e4 e5. subst mk0 u0 p1 p2 p3.
 assert (decl0 = decl') as -> by congruence.
 eapply boolean_true_check_progress; [exact principal|intro principal']. cbn. discriminate.
Qed.
Lemma quot_lift_argument_progress Γ t lift u decl n1 n2 n3 n4 n5 n6
 (later : forall v, size v < size t -> computational_head_step_result (Σ := Σ) Γ v)
 (shape : t = mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
 (lookup : lookup_constant Σ lift = Some decl) (kind : decl.(cst_quot) = Some QuotLift)
 (relevant : isSortRel n6.(aa_sdom) Relevant)
 (blocked : quot_mk_spineb Σ n6.(aa_arg) = false)
 (later_progress : forall lower, later n6.(aa_arg) lower <> None) :
 quot_computational_step Γ t later <> None.
Proof.
 unfold quot_computational_step.
 eapply (pair_check_progress _ _ (tConst lift u) [n1; n2; n3; n4; n5; n6]);
   [rewrite shape; apply decompose_app_mkApps; reflexivity|intro sameSpine].
 eapply option_check_progress; [exact lookup|intro found]. eapply option_check_progress; [exact kind|intro foundKind]. cbn.
 destruct (Classes.eq_dec (relevance_of_sort n6.(aa_sdom)) Relevant) as [rel|no]; [|contradiction].
 assert (none : quot_mk_spine_view (Σ := Σ) (decompose_app n6.(aa_arg)).1 (decompose_app n6.(aa_arg)).2 = None).
 { pose proof (mkApps_decompose_app n6.(aa_arg)) as split. rewrite split in blocked.
   apply quot_mk_spine_view_blocked; [exact blocked|].
   destruct (decompose_app n6.(aa_arg)) eqn:spine. cbn. eapply decompose_app_notApp; exact spine. }
 rewrite none.
 destruct (later n6.(aa_arg) _) as [[a' step]|] eqn:computed; [discriminate|].
 exfalso. eapply later_progress; exact computed.
Qed.
Lemma quot_ind_argument_progress Γ t ind u decl n1 n2 n3 n4 n5
 (later : forall v, size v < size t -> computational_head_step_result (Σ := Σ) Γ v)
 (shape : t = mkApps (tConst ind u) [n1; n2; n3; n4; n5])
 (lookup : lookup_constant Σ ind = Some decl) (kind : decl.(cst_quot) = Some QuotInd)
 (relevant : isSortRel n5.(aa_sdom) Relevant)
 (blocked : quot_mk_spineb Σ n5.(aa_arg) = false)
 (later_progress : forall lower, later n5.(aa_arg) lower <> None) :
 quot_computational_step Γ t later <> None.
Proof.
 unfold quot_computational_step.
 eapply (pair_check_progress _ _ (tConst ind u) [n1; n2; n3; n4; n5]);
   [rewrite shape; apply decompose_app_mkApps; reflexivity|intro sameSpine].
 eapply option_check_progress; [exact lookup|intro found]. eapply option_check_progress; [exact kind|intro foundKind]. cbn.
 destruct (Classes.eq_dec (relevance_of_sort n5.(aa_sdom)) Relevant) as [rel|no]; [|contradiction].
 assert (none : quot_mk_spine_view (Σ := Σ) (decompose_app n5.(aa_arg)).1 (decompose_app n5.(aa_arg)).2 = None).
 { pose proof (mkApps_decompose_app n5.(aa_arg)) as split. rewrite split in blocked.
   apply quot_mk_spine_view_blocked; [exact blocked|].
   destruct (decompose_app n5.(aa_arg)) eqn:spine. cbn. eapply decompose_app_notApp; exact spine. }
 rewrite none.
 destruct (later n5.(aa_arg) _) as [[a' step]|] eqn:computed; [discriminate|].
 exfalso. eapply later_progress; exact computed.
Qed.
Lemma guarded_quot_lift_argument_progress Γ t lift u decl n1 n2 n3 n4 n5 n6
 (later : forall v, size v < size t -> guarded_search_result (Σ := Σ) Γ v)
 (shape : t = mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
 (lookup : lookup_constant Σ lift = Some decl) (kind : decl.(cst_quot) = Some QuotLift)
 (relevant : isSortRel n6.(aa_sdom) Relevant)
 (later_progress : forall lower U typed, later n6.(aa_arg) lower U typed <> None)
 T (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥) :
 guarded_quot_argument_step wfΣ Γ t later T typed <> None.
Proof.
 unfold guarded_quot_argument_step.
 eapply (pair_check_progress _ _ (tConst lift u) [n1; n2; n3; n4; n5; n6]);
   [rewrite shape; apply decompose_app_mkApps; reflexivity|intro sameSpine].
 eapply option_check_progress; [exact lookup|intro found]. eapply option_check_progress; [exact kind|intro foundKind]. cbn.
 destruct (Classes.eq_dec (relevance_of_sort n6.(aa_sdom)) Relevant) as [rel|no]; [|contradiction].
 destruct (later n6.(aa_arg) _ _ _) as [[a' [step judgement]]|] eqn:computed; [discriminate|].
 exfalso. eapply later_progress; exact computed.
Qed.
Lemma guarded_quot_ind_argument_progress Γ t ind u decl n1 n2 n3 n4 n5
 (later : forall v, size v < size t -> guarded_search_result (Σ := Σ) Γ v)
 (shape : t = mkApps (tConst ind u) [n1; n2; n3; n4; n5])
 (lookup : lookup_constant Σ ind = Some decl) (kind : decl.(cst_quot) = Some QuotInd)
 (relevant : isSortRel n5.(aa_sdom) Relevant)
 (later_progress : forall lower U typed, later n5.(aa_arg) lower U typed <> None)
 T (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥) :
 guarded_quot_argument_step wfΣ Γ t later T typed <> None.
Proof.
 unfold guarded_quot_argument_step.
 eapply (pair_check_progress _ _ (tConst ind u) [n1; n2; n3; n4; n5]);
   [rewrite shape; apply decompose_app_mkApps; reflexivity|intro sameSpine].
 eapply option_check_progress; [exact lookup|intro found]. eapply option_check_progress; [exact kind|intro foundKind]. cbn.
 destruct (Classes.eq_dec (relevance_of_sort n5.(aa_sdom)) Relevant) as [rel|no]; [|contradiction].
 destruct (later n5.(aa_arg) _ _ _) as [[a' [step judgement]]|] eqn:computed; [discriminate|].
 exfalso. eapply later_progress; exact computed.
Qed.

Lemma ordinary_body_direct Γ t later (known : direct_head_step (Σ := Σ) Γ t <> None) :
 recursive_computational_head_body (Σ := Σ) Γ t later <> None.
Proof. unfold recursive_computational_head_body. destruct (direct_head_step Γ t) as [[u step]|]; [discriminate|contradiction]. Qed.
Lemma ordinary_body_eliminator Γ t later (known : direct_eliminator_step (Σ := Σ) Γ t <> None) :
 recursive_computational_head_body (Σ := Σ) Γ t later <> None.
Proof.
 unfold recursive_computational_head_body. destruct (direct_head_step Γ t) as [[u step]|]; [discriminate|].
 destruct (direct_eliminator_step Γ t) as [[u step]|]; [discriminate|contradiction].
Qed.
Lemma ordinary_body_fix Γ t later (known : fix_computational_step (Σ := Σ) Γ t later <> None) :
 recursive_computational_head_body (Σ := Σ) Γ t later <> None.
Proof.
 unfold recursive_computational_head_body. destruct (direct_head_step Γ t) as [[u step]|]; [discriminate|].
 destruct (direct_eliminator_step Γ t) as [[u step]|]; [discriminate|].
 destruct (fix_computational_step Γ t later); [discriminate|contradiction].
Qed.
Lemma ordinary_body_quot Γ t later (known : quot_computational_step (Σ := Σ) Γ t later <> None) :
 recursive_computational_head_body (Σ := Σ) Γ t later <> None.
Proof.
 unfold recursive_computational_head_body. destruct (direct_head_step Γ t) as [[u step]|]; [discriminate|].
 destruct (direct_eliminator_step Γ t) as [[u step]|]; [discriminate|].
 destruct (fix_computational_step Γ t later); [discriminate|].
 destruct (quot_computational_step Γ t later); [discriminate|contradiction].
Qed.
Local Ltac ordinary_prefix :=
 unfold recursive_computational_head_body;
 match goal with |- context [direct_head_step ?g ?t] => destruct (direct_head_step g t) as [[u step]|]; [discriminate|] end;
 match goal with |- context [direct_eliminator_step ?g ?t] => destruct (direct_eliminator_step g t) as [[u step]|]; [discriminate|] end;
 match goal with |- context [fix_computational_step ?g ?t ?later] => destruct (fix_computational_step g t later) as [step|]; [discriminate|] end;
 match goal with |- context [quot_computational_step ?g ?t ?later] => destruct (quot_computational_step g t later) as [step|]; [discriminate|] end.
Lemma ordinary_body_app Γ na sa sb A B f a later
 (known : forall lower, later f lower <> None) :
 recursive_computational_head_body (Σ := Σ) Γ (tApp na sa sb A B f a) later <> None.
Proof.
 ordinary_prefix.
 destruct (later f _) as [[u step]|] eqn:computed; [discriminate|].
 exfalso. eapply known; exact computed.
Qed.
Lemma ordinary_body_step_upA Γ T s' f later
 (known : forall lower, later f lower <> None) :
 recursive_computational_head_body (Σ := Σ) Γ (tUpA T s' f) later <> None.
Proof.
 ordinary_prefix. cbv beta iota zeta.
 destruct (later f _) as [[u step]|] eqn:computed; [discriminate|].
 exfalso. eapply known; exact computed.
Qed.
Lemma ordinary_body_case Γ ci p c brs md id later
 (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
 (known : forall lower, later c lower <> None) :
 recursive_computational_head_body (Σ := Σ) Γ (tCase ci p c brs) later <> None.
Proof.
 ordinary_prefix. destruct (later c _) as [[u step]|] eqn:computed.
 2: { exfalso. eapply known; exact computed. }
 destruct (lift_eliminator_frame_step Γ (ShallowCase ci p brs) step) eqn:lifted; [discriminate|].
 exfalso. eapply lift_case_step_progress; eassumption.
Qed.
Lemma ordinary_body_proj Γ pr inst pars s c later
 (known : forall lower, later c lower <> None) :
 recursive_computational_head_body (Σ := Σ) Γ (tProj pr inst pars s c) later <> None.
Proof.
 ordinary_prefix. destruct (cofix_projection_step Γ pr inst pars s c) as [step|]; [discriminate|].
 destruct (later c _) as [[u step]|] eqn:computed; [discriminate|].
 exfalso. eapply known; exact computed.
Qed.
Lemma ordinary_body_cofix Γ pr inst pars s ds idx args narg fn later
 (unfolding : unfold_cofix ds idx = Some (narg,fn)) :
 recursive_computational_head_body (Σ := Σ) Γ (tProj pr inst pars s (mkApps (tCoFix ds idx) args)) later <> None.
Proof.
 ordinary_prefix. destruct (cofix_projection_step Γ pr inst pars s (mkApps (tCoFix ds idx) args)) as [step|] eqn:computed; [discriminate|].
 exfalso. eapply cofix_projection_progress; eassumption.
Qed.
Lemma dependent_if_true {X : Type} (b : bool) (e : b = true) (yes : b = true -> option X) (no : b = false -> option X)
 (h : yes e <> None) : (if b as r return b = r -> option X then yes else no) eq_refl <> None.
Proof. subst b. exact h. Qed.
Lemma dependent_if_false {X : Type} (b : bool) (e : b = false) (yes : b = true -> option X) (no : b = false -> option X)
 (h : no e <> None) : (if b as r return b = r -> option X then yes else no) eq_refl <> None.
Proof. subst b. exact h. Qed.
Lemma dependent_if_none {X : Type} (b : bool) (yes : b = true -> option X) (no : b = false -> option X)
 (hy : forall e, yes e = None) (hn : forall e, no e = None) :
 (if b as r return b = r -> option X then yes else no) eq_refl = None.
Proof. destruct b; auto. Qed.
Local Ltac decide_sort_check e :=
 first [apply (dependent_if_true _ e)|apply (dependent_if_false _ e)]; cbv beta iota zeta.
Lemma ordinary_body_up_refl Γ c c' X later (e : normal_sort_eqb Σ c c' = true) :
 recursive_computational_head_body (Σ := Σ) Γ (tUp c c' X) later <> None.
Proof. ordinary_prefix. cbv beta iota zeta. decide_sort_check e. discriminate. Qed.
Lemma ordinary_body_up_up Γ s s' s'' A later (e : normal_sort_eqb Σ s' s'' = false) :
 recursive_computational_head_body (Σ := Σ) Γ (tUp s' s'' (tUp s s' A)) later <> None.
Proof.
 ordinary_prefix. cbv beta iota zeta. decide_sort_check e. cbv beta iota zeta.
 destruct (Classes.eq_dec s' s') as [same|]; [|congruence].
 rewrite (Eqdep_dec.UIP_dec Classes.eq_dec same eq_refl). discriminate.
Qed.
Lemma ordinary_body_up_prod Γ s s' na sA sB A B later (e : normal_sort_eqb Σ s s' = false)
 (p : normal_sort_eqb Σ s (Sort.sort_of_product sA sB) = true) :
 recursive_computational_head_body (Σ := Σ) Γ (tUp s s' (tProd na sA sB A B)) later <> None.
Proof. ordinary_prefix. cbv beta iota zeta. decide_sort_check e. cbv beta iota zeta. decide_sort_check p. discriminate. Qed.
Lemma ordinary_body_step_up Γ c c' X later (e : normal_sort_eqb Σ c c' = false)
 (shape : match X with tUp _ _ _ | tProd _ _ _ _ _ => False | _ => True end)
 (known : forall lower, later X lower <> None) :
 recursive_computational_head_body (Σ := Σ) Γ (tUp c c' X) later <> None.
Proof.
 ordinary_prefix. cbv beta iota zeta. decide_sort_check e.
 destruct X; try contradiction; cbv beta iota zeta;
 (destruct (later _ _) as [[next nstep]|] eqn:computed; [discriminate|exfalso; eapply known; exact computed]).
Qed.
Lemma guarded_body_singleton guards Γ t later T typed
 (known : guarded_case_head_step_using wfΣ hInj hNorm hComparison guards Γ t T typed <> None) :
 guarded_head_search_body_using wfΣ hInj hHeads hNorm hComparison guards Γ t later T typed <> None.
Proof.
 unfold guarded_head_search_body_using.
 destruct (guarded_case_head_step_using wfΣ hInj hNorm hComparison guards Γ t T typed); [discriminate|contradiction].
Qed.
Lemma guarded_body_fix guards Γ t later T typed
 (known : guarded_fix_argument_step wfΣ Γ t later T typed <> None) :
 guarded_head_search_body_using wfΣ hInj hHeads hNorm hComparison guards Γ t later T typed <> None.
Proof.
 unfold guarded_head_search_body_using.
 destruct (guarded_case_head_step_using wfΣ hInj hNorm hComparison guards Γ t T typed); [discriminate|].
 destruct (guarded_fix_argument_step wfΣ Γ t later T typed); [discriminate|contradiction].
Qed.
Lemma guarded_body_quot guards Γ t later T typed
 (known : guarded_quot_argument_step wfΣ Γ t later T typed <> None) :
 guarded_head_search_body_using wfΣ hInj hHeads hNorm hComparison guards Γ t later T typed <> None.
Proof.
 unfold guarded_head_search_body_using.
 destruct (guarded_case_head_step_using wfΣ hInj hNorm hComparison guards Γ t T typed); [discriminate|].
 destruct (guarded_fix_argument_step wfΣ Γ t later T typed); [discriminate|].
 destruct (guarded_quot_argument_step wfΣ Γ t later T typed); [discriminate|contradiction].
Qed.
Local Ltac guarded_prefix :=
 unfold guarded_head_search_body_using;
 match goal with |- context [guarded_case_head_step_using ?w ?inj ?norm ?comp ?guards ?g ?t ?a ?typed] =>
   destruct (guarded_case_head_step_using w inj norm comp guards g t a typed) as [step|]; [discriminate|] end;
 match goal with |- context [guarded_fix_argument_step ?w ?g ?t ?later ?a ?typed] =>
   destruct (guarded_fix_argument_step w g t later a typed) as [step|]; [discriminate|] end;
 match goal with |- context [guarded_quot_argument_step ?w ?g ?t ?later ?a ?typed] =>
   destruct (guarded_quot_argument_step w g t later a typed) as [step|]; [discriminate|] end.
Lemma guarded_body_app guards Γ na sa sb A B f a later T typed
 (known : forall lower U typedU, later f lower U typedU <> None) :
 guarded_head_search_body_using wfΣ hInj hHeads hNorm hComparison guards Γ (tApp na sa sb A B f a) later T typed <> None.
Proof.
 guarded_prefix. cbv beta iota zeta.
 destruct (later f _ _ _) as [[u [step judgement]]|] eqn:computed; [discriminate|].
 exfalso. eapply known; exact computed.
Qed.
(* The lazy push of an applied arity lift (notes 94 and 96): it fires as soon
   as the guard answers certify the lifted function as a weak head normal
   form. *)
Lemma guarded_body_upA_push guards Γ na sA sB A B na' sA' sB' A' B' s s' f a later T typed
 (hc : arity_concl B' = Some s)
 (known : forall U (typedU : ∥ Σ ⨾ Γ ⊢ f : U ∥),
   guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards Γ f typedU <> None) :
 guarded_head_search_body_using wfΣ hInj hHeads hNorm hComparison guards Γ
   (tApp na sA sB A B (tUpA (tProd na' sA' sB' A' B') s' f) a) later T typed <> None.
Proof.
 guarded_prefix. cbv beta iota zeta.
 destruct (later _ _ _ _) as [[u [step judgement]]|] eqn:computed; [discriminate|].
 cbv beta iota zeta delta [guarded_upA_push].
 destruct (arity_concl_view B') as [[s0 hc0]|] eqn:view;
   [|exfalso; exact (arity_concl_view_total _ _ hc view)].
 destruct (guarded_whnf_head_using _ _ _ _ _ _ _ _ _) as [head|] eqn:certified; [discriminate|].
 exfalso. eapply known; exact certified.
Qed.
Lemma guarded_body_upA guards Γ A0 s' f later T typed
 (known : forall lower U typedU, later f lower U typedU <> None) :
 guarded_head_search_body_using wfΣ hInj hHeads hNorm hComparison guards Γ (tUpA A0 s' f) later T typed <> None.
Proof.
 guarded_prefix. cbv beta iota zeta. unfold guarded_upA_search.
 destruct (later f _ _ _) as [[u [step judgement]]|] eqn:computed; [discriminate|].
 exfalso. eapply known; exact computed.
Qed.
Lemma guarded_body_proj guards Γ pr inst pars s c later T typed
 (known : forall lower U typedU, later c lower U typedU <> None) :
 guarded_head_search_body_using wfΣ hInj hHeads hNorm hComparison guards Γ (tProj pr inst pars s c) later T typed <> None.
Proof.
 guarded_prefix. cbv beta iota zeta.
 destruct (later c _ _ _) as [[u [step judgement]]|] eqn:computed; [discriminate|].
 exfalso. eapply known; exact computed.
Qed.
Lemma guarded_body_case guards Γ ci p c brs md id later T typed
 (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
 (known : forall lower U typedU, later c lower U typedU <> None) :
 guarded_head_search_body_using wfΣ hInj hHeads hNorm hComparison guards Γ (tCase ci p c brs) later T typed <> None.
Proof.
 guarded_prefix. cbv beta iota zeta.
 assert (allowed : head_frame_allows_step (Σ := Σ) (ShallowCase ci p brs) = true).
 { unfold head_frame_allows_step. rewrite (head_declared_inductive_lookup wfΣ _ _ _ declared), relevant. reflexivity. }
 rewrite allowed.
 destruct (later c _ _ _) as [[u [step judgement]]|] eqn:computed.
 2: { exfalso. eapply known; exact computed. }
 lazymatch goal with |- option_map ?f ?input <> None =>
   enough (input <> None) as lifted by (destruct input; [discriminate|contradiction])
 end.
 cbn [lift_guarded_head_step].
 eapply option_pair_check_progress; [exact (head_declared_inductive_lookup wfΣ _ _ _ declared)|intro lookup].
 destruct id as [name indices sort ty typeSort kelim ctors projs rel]. cbn in *. subst rel. discriminate.
Qed.

Lemma guarded_body_up guards Γ c c' X later T typed (e : normal_sort_eqb Σ c c' = false)
 (shape : match X with tUp _ _ _ => False | _ => True end)
 (known : forall lower U typedU, later X lower U typedU <> None) :
 guarded_head_search_body_using wfΣ hInj hHeads hNorm hComparison guards Γ (tUp c c' X) later T typed <> None.
Proof.
 guarded_prefix. cbv beta iota zeta. decide_sort_check e.
 destruct X; try contradiction; cbv beta iota zeta;
 (destruct (later _ _ _ _) as [[next [nstep judgement]]|] eqn:computed; [discriminate|exfalso; eapply known; exact computed]).
Qed.

Lemma fix_guard_coverage (guards : typed_view_attempt (Σ := Σ)) Γ t ds idx args narg fn a Targ
 (spine : decompose_app t = (tFix ds idx,args))
 (unfolding : unfold_fix ds idx = Some (narg,fn)) (selected : nth_error args narg = Some a)
 (argument : ∥ (Σ ⨾ Γ ⊢ a.(aa_arg) : Targ) * is_relevant typing Σ Γ Targ ∥)
 (coverage : neutral_guard_queries_total guards Γ t) : neutral_guard_queries_total guards Γ a.(aa_arg).
Proof.
 eapply neutral_guard_queries_lower; [|exact coverage].
 intros q position. eapply rgp_fix; eassumption.
Qed.
Lemma quot_lift_guard_coverage (guards : typed_view_attempt (Σ := Σ)) Γ lift u decl n1 n2 n3 n4 n5 n6 Targ
 (declared : declared_constant Σ lift decl) (kind : decl.(cst_quot) = Some QuotLift)
 (argument : ∥ (Σ ⨾ Γ ⊢ n6.(aa_arg) : Targ) * is_relevant typing Σ Γ Targ ∥)
 (coverage : neutral_guard_queries_total guards Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])) :
 neutral_guard_queries_total guards Γ n6.(aa_arg).
Proof.
 eapply neutral_guard_queries_lower; [|exact coverage]. intros q position.
 change (retained_guard_position (Σ := Σ) Γ (tApp n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod)
   (mkApps (tConst lift u) [n1; n2; n3; n4; n5]) n6.(aa_arg)) q).
 eapply rgp_quot; [exact (quot_eliminator_headb_lift_sq wfΣ declared kind)|exact argument|exact position].
Qed.
Lemma quot_ind_guard_coverage (guards : typed_view_attempt (Σ := Σ)) Γ ind u decl n1 n2 n3 n4 n5 Targ
 (declared : declared_constant Σ ind decl) (kind : decl.(cst_quot) = Some QuotInd)
 (argument : ∥ (Σ ⨾ Γ ⊢ n5.(aa_arg) : Targ) * is_relevant typing Σ Γ Targ ∥)
 (coverage : neutral_guard_queries_total guards Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5])) :
 neutral_guard_queries_total guards Γ n5.(aa_arg).
Proof.
 eapply neutral_guard_queries_lower; [|exact coverage]. intros q position.
 change (retained_guard_position (Σ := Σ) Γ (tApp n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod)
   (mkApps (tConst ind u) [n1; n2; n3; n4]) n5.(aa_arg)) q).
 eapply rgp_quot; [exact (quot_eliminator_headb_ind_sq wfΣ declared kind)|exact argument|exact position].
Qed.
Local Ltac lookup_from_declared :=
 lazymatch goal with |- lookup_constant _ ?c = Some _ =>
   lazymatch goal with d : declared_constant _ c _ |- _ => exact (declared_lookup_constant d) end end.
Local Ltac matched_argument_relevant :=
 lazymatch goal with
 | argument : typing Σ ?G ?a ?A, sorted : typing Σ ?G ?A (tSort ?s), hq : typing Σ ?G ?a ?Tq,
   hrel : is_relevant typing Σ ?G ?Tq |- isSortRel ?s Relevant =>
     exact (nonsprop_relevant s (relevant_argument_nonproof wfΣ hInj hNorm G a A s Tq argument sorted hq hrel))
 end.

Lemma ordinary_body_nat Γ ind value later :
 recursive_computational_head_body (Σ := Σ) Γ (tNat ind value) later <> None.
Proof. ordinary_prefix. discriminate. Qed.

Lemma ordinary_body_str Γ n p e later :
 recursive_computational_head_body (Σ := Σ) Γ (tStr n p e) later <> None.
Proof. ordinary_prefix. discriminate. Qed.

Lemma head_step_body_progress (guards : typed_view_attempt (Σ := Σ)) Γ t
 (ordinary : forall u, size u < size t -> computational_head_step_result (Σ := Σ) Γ u)
 (guarded : forall u, size u < size t -> guarded_search_result (Σ := Σ) Γ u)
 (later_progress : forall u lowerOrd lowerGuard U typedU v,
   TypingCertificates.whred1 Σ Γ u v -> neutral_guard_queries_total guards Γ u ->
   ordinary u lowerOrd = None -> guarded u lowerGuard U typedU <> None)
 T (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥) v (step : TypingCertificates.whred1 Σ Γ t v)
 (coverage : neutral_guard_queries_total guards Γ t)
 (ordinaryNone : recursive_computational_head_body (Σ := Σ) Γ t ordinary = None) :
 guarded_head_search_body_using wfΣ hInj hHeads hNorm hComparison guards Γ t guarded T typed <> None.
Proof.
 unfold TypingCertificates.whred1 in step. depelim step.
 - exfalso. eapply ordinary_body_direct; [apply direct_beta_progress|exact ordinaryNone].
 - exfalso. eapply ordinary_body_direct; [apply direct_zeta_progress|exact ordinaryNone].
 - exfalso. eapply ordinary_body_direct; [eapply direct_rel_progress; eassumption|exact ordinaryNone].
 - exfalso. eapply ordinary_body_direct; [eapply direct_delta_progress; eassumption|exact ordinaryNone].
 - exfalso. eapply ordinary_body_eliminator; [eapply direct_iota_progress; try eassumption|exact ordinaryNone].
   erewrite <- (node_instance_eqb_declared wfΣ); [|eassumption].
   eapply (constructor_instance_at_family wfΣ hInj hNorm); eassumption.
 - apply guarded_body_singleton. eapply singleton_step_progress; [|eassumption|exact coverage].
   econstructor; eassumption.
 - exfalso. eapply ordinary_body_cofix; eassumption.
 - exfalso. eapply ordinary_body_eliminator; [eapply direct_projection_progress; eassumption|exact ordinaryNone].
 - assert (relevant : isSortRel a.(aa_sdom) Relevant).
   { eapply (annotated_relevant_argument wfΣ hInj hNorm); [reflexivity|eassumption|eassumption|eassumption|eassumption]. }
   exfalso. eapply ordinary_body_fix; [|exact ordinaryNone].
   eapply fix_computational_progress;
     [apply decompose_app_mkApps; reflexivity|eassumption|eassumption|exact relevant|].
   intros lower impossible. congruence.
 - assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
   { rewrite <- e0, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
   assert (relevant : isSortRel a.(aa_sdom) Relevant).
   { destruct typed as [source]. eapply (annotated_relevant_argument wfΣ hInj hNorm);
       [reflexivity|exact source|exact selected|eassumption|eassumption]. }
   assert (smaller : size a.(aa_arg) < size (mkApps (tFix mfix idx) (pre ++ a :: suffix))).
   { rewrite size_mkApps. pose proof (nth_error_size (annot_size size) selected). unfold annot_size in *. lia. }
   destruct (ordinary a.(aa_arg) smaller) as [[arg' reduction]|] eqn:ordinaryArg.
   + exfalso. eapply ordinary_body_fix; [|exact ordinaryNone].
     eapply fix_computational_progress;
       [apply decompose_app_mkApps; reflexivity|eassumption|exact selected|exact relevant|].
     intros lower constructorCheck. rewrite (Peano_dec.le_unique _ _ lower smaller). rewrite ordinaryArg. discriminate.
   + apply guarded_body_fix. eapply guarded_fix_argument_progress;
       [apply decompose_app_mkApps; reflexivity|eassumption|exact selected|exact relevant|].
     intros lower U typedU. eapply later_progress; [exact step| |exact ordinaryArg].
     eapply fix_guard_coverage;
       [apply decompose_app_mkApps; reflexivity|eassumption|exact selected| |exact coverage].
     constructor. split; [|eassumption]. eassumption.
 - exfalso. eapply ordinary_body_quot; [|exact ordinaryNone].
   destruct typed as [source].
   destruct (ComputationalSoundness.annotated_mkApps_argument source (n := 5) (a := n6) eq_refl) as [argument sorted].
   eapply quot_lift_computational_progress;
     [reflexivity|lookup_from_declared|eassumption| | |eassumption
     |matched_argument_relevant|eassumption|eassumption]; [lookup_from_declared|eassumption].
 - destruct typed as [source].
   destruct (ComputationalSoundness.annotated_mkApps_argument source (n := 5) (a := n6) eq_refl) as [argument sorted].
   assert (relevant : isSortRel n6.(aa_sdom) Relevant) by matched_argument_relevant.
   assert (smaller : size n6.(aa_arg) < size (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])).
   { rewrite size_mkApps. cbn. unfold annot_size. lia. }
   destruct (ordinary n6.(aa_arg) smaller) as [[arg' reduction]|] eqn:ordinaryArg.
   + exfalso. eapply ordinary_body_quot; [|exact ordinaryNone].
     eapply quot_lift_argument_progress;
       [reflexivity|lookup_from_declared|eassumption|exact relevant|exact (quot_mk_spine_no_step wfΣ _ _ _ step)|].
     intros lower. rewrite (Peano_dec.le_unique _ _ lower smaller), ordinaryArg. discriminate.
   + apply guarded_body_quot. eapply guarded_quot_lift_argument_progress;
       [reflexivity|lookup_from_declared|eassumption|exact relevant|].
     intros lower U typedU. eapply later_progress; [exact step| |exact ordinaryArg].
     eapply quot_lift_guard_coverage; [eassumption|eassumption| |exact coverage].
     constructor. split; [|eassumption]. eassumption.
 - exfalso. eapply ordinary_body_quot; [|exact ordinaryNone].
   destruct typed as [source].
   destruct (ComputationalSoundness.annotated_mkApps_argument source (n := 4) (a := n5) eq_refl) as [argument sorted].
   eapply quot_ind_computational_progress;
     [reflexivity|lookup_from_declared|eassumption| | |eassumption|eassumption
     |matched_argument_relevant|eassumption]; [lookup_from_declared|eassumption].
 - destruct typed as [source].
   destruct (ComputationalSoundness.annotated_mkApps_argument source (n := 4) (a := n5) eq_refl) as [argument sorted].
   assert (relevant : isSortRel n5.(aa_sdom) Relevant) by matched_argument_relevant.
   assert (smaller : size n5.(aa_arg) < size (mkApps (tConst ind u) [n1; n2; n3; n4; n5])).
   { rewrite size_mkApps. cbn. unfold annot_size. lia. }
   destruct (ordinary n5.(aa_arg) smaller) as [[arg' reduction]|] eqn:ordinaryArg.
   + exfalso. eapply ordinary_body_quot; [|exact ordinaryNone].
     eapply quot_ind_argument_progress;
       [reflexivity|lookup_from_declared|eassumption|exact relevant|exact (quot_mk_spine_no_step wfΣ _ _ _ step)|].
     intros lower. rewrite (Peano_dec.le_unique _ _ lower smaller), ordinaryArg. discriminate.
   + apply guarded_body_quot. eapply guarded_quot_ind_argument_progress;
       [reflexivity|lookup_from_declared|eassumption|exact relevant|].
     intros lower U typedU. eapply later_progress; [exact step| |exact ordinaryArg].
     eapply quot_ind_guard_coverage; [eassumption|eassumption| |exact coverage].
     constructor. split; [|eassumption]. eassumption.
 - assert (smaller : size f < size (tApp na sA sB A B f a)) by (cbn; lia).
   destruct (ordinary f smaller) as [[nextHead reduction]|] eqn:ordinaryHead.
   + exfalso. eapply ordinary_body_app; [|exact ordinaryNone].
     intros lower. rewrite (Peano_dec.le_unique _ _ lower smaller), ordinaryHead. discriminate.
   + apply guarded_body_app. intros lower U typedU. eapply later_progress; [exact step| |exact ordinaryHead].
     eapply neutral_guard_queries_lower; [|exact coverage]. intros q position. apply guard_position_under_application; assumption.
 - assert (smaller : size c < size (tCase ci p c brs)) by (cbn; lia).
   destruct (ordinary c smaller) as [[nextHead reduction]|] eqn:ordinaryHead.
   + exfalso. eapply ordinary_body_case; [eassumption|eassumption| |exact ordinaryNone].
     intros lower. rewrite (Peano_dec.le_unique _ _ lower smaller), ordinaryHead. discriminate.
   + eapply guarded_body_case; [eassumption|eassumption|].
     intros lower U typedU. eapply later_progress; [exact step| |exact ordinaryHead].
     eapply neutral_guard_queries_lower; [|exact coverage]. intros q position. eapply rgp_case; eassumption.
 - assert (smaller : size c < size (tProj p u pars s c)) by (cbn; lia).
   destruct (ordinary c smaller) as [[nextHead reduction]|] eqn:ordinaryHead.
   + exfalso. eapply ordinary_body_proj; [|exact ordinaryNone].
     intros lower. rewrite (Peano_dec.le_unique _ _ lower smaller), ordinaryHead. discriminate.
   + apply guarded_body_proj. intros lower U typedU. eapply later_progress; [exact step| |exact ordinaryHead].
     eapply neutral_guard_queries_lower; [|exact coverage]. intros q position. now apply rgp_proj.
 - exfalso. eapply ordinary_body_up_refl; eassumption.
 - exfalso. eapply ordinary_body_up_up; eassumption.
 - exfalso. eapply ordinary_body_up_prod; eassumption.
 - assert (smaller : size A < size (tUp s s' A)) by (cbn; lia).
   assert (shape : match A with tUp _ _ _ | tProd _ _ _ _ _ => False | _ => True end).
   { destruct A; try exact I; try assumption. depelim step; match goal with H : tProd _ _ _ _ _ = mkApps _ _ |- _ => symmetry in H; apply PCUICNormalSound.mkApps_eq_prod in H; discriminate H end. }
   destruct (ordinary A smaller) as [[nextHead reduction]|] eqn:ordinaryHead.
   + exfalso. eapply ordinary_body_step_up; [eassumption|exact shape| |exact ordinaryNone].
     intros lower. rewrite (Peano_dec.le_unique _ _ lower smaller), ordinaryHead. discriminate.
   + eapply guarded_body_up; [eassumption|destruct A; try exact I; contradiction|].
     intros lower U typedU. eapply later_progress; [exact step| |exact ordinaryHead].
     eapply neutral_guard_queries_lower; [|exact coverage]. intros q position.
     eapply rgp_up; [eassumption| |exact position]. destruct A; try reflexivity; contradiction.
 - (* an applied arity lift pushes once its function is a value, which the
      guard answers certify (notes 94 and 96) *)
   eapply guarded_body_upA_push; [eassumption|]. intros U typedU.
   eapply guarded_whnf_head_total; [|eassumption].
   eapply neutral_guard_queries_lower; [|exact coverage]. intros q position.
   eapply rgp_app; [reflexivity|]. now apply rgp_upA.
 - (* under an arity lift *)
   assert (smaller : size f < size (tUpA T0 s' f)) by (cbn; lia).
   destruct (ordinary f smaller) as [[nextHead reduction]|] eqn:ordinaryHead.
   + exfalso. eapply ordinary_body_step_upA; [|exact ordinaryNone].
     intros lower. rewrite (Peano_dec.le_unique _ _ lower smaller), ordinaryHead. discriminate.
   + apply guarded_body_upA. intros lower U typedU. eapply later_progress; [exact step| |exact ordinaryHead].
     eapply neutral_guard_queries_lower; [|exact coverage]. intros q position. now apply rgp_upA.
 - exfalso. eapply ordinary_body_nat;exact ordinaryNone.
 - exfalso. eapply ordinary_body_str;exact ordinaryNone.
Qed.

Lemma head_step_fix_progress Γ t (accessible : Acc (ltof term size) t) :
 forall (guards : typed_view_attempt (Σ := Σ)) T (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥) v,
 TypingCertificates.whred1 Σ Γ t v -> neutral_guard_queries_total guards Γ t ->
 @Fix_F term (ltof term size) (computational_head_step_result (Σ := Σ) Γ)
   (recursive_computational_head_body Γ) t accessible = None ->
 @Fix_F term (ltof term size) (guarded_search_result (Σ := Σ) Γ)
   (guarded_head_search_body_using wfΣ hInj hHeads hNorm hComparison guards Γ) t accessible T typed <> None.
Proof.
 revert t accessible. fix IH 2. intros t [accessible] guards T typed v step coverage ordinaryNone.
 cbn [Fix_F] in ordinaryNone |- *.
 eapply head_step_body_progress; [|exact step|exact coverage|exact ordinaryNone].
 intros u lowerOrd lowerGuard U typedU target reduction guardU failed.
 rewrite (Peano_dec.le_unique _ _ lowerOrd lowerGuard) in failed.
 exact (IH u (accessible u lowerGuard) guards U typedU target reduction guardU failed).
Qed.
Local Opaque Acc_intro_generator.
Theorem guarded_head_step_progress (guards : typed_view_attempt (Σ := Σ)) Γ t T
 (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥) v (step : TypingCertificates.whred1 Σ Γ t v)
 (coverage : neutral_guard_queries_total guards Γ t) :
 guarded_head_step_using wfΣ hInj hHeads hNorm hComparison guards Γ t T typed <> None.
Proof.
 unfold guarded_head_step_using.
 destruct (view_head_step wfΣ hInj hHeads hNorm hComparison t typed) as [result|] eqn:ordinary; [discriminate|].
 unfold view_head_step in ordinary.
 destruct (recursive_computational_head_step (Σ := Σ) Γ t) as [[u reduction]|] eqn:computed; [discriminate ordinary|].
 unfold guarded_head_search_using.
 unfold recursive_computational_head_step in computed.
 unfold Init.Wf.Fix in computed |- *.
 exact (head_step_fix_progress Γ t
   (Acc_intro_generator 1000 (well_founded_ltof term size) t) guards T typed v step coverage computed).
Qed.
Theorem guarded_head_failure_whnf (guards : typed_view_attempt (Σ := Σ)) Γ t T s
 (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥) (sorted : ∥ Σ ⨾ Γ ⊢ T : tSort s ∥)
 (nonproof : Sort.is_sprop s = false) (coverage : neutral_guard_queries_total guards Γ t)
 (failed : guarded_head_step_using wfΣ hInj hHeads hNorm hComparison guards Γ t T typed = None) :
 ∥ TypingCertificates.whnf Σ Γ t ∥.
Proof.
 pose proof hNorm as [normalizes]. pose proof typed as [source]. pose proof sorted as [sourceType].
 destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ normalizes Γ t T s source sourceType)
   as [nT [n normal]].
 destruct (certified_deep_normal_head normal nonproof) as [u [red head]].
 unfold TypingCertificates.whred in red. depelim red.
 - exact (sq head).
 - exfalso. eapply guarded_head_step_progress; [eassumption|exact coverage|exact failed].
Qed.
Lemma pair_match_property {A B X : Type} (pair : A * B)
 (next : forall a b, pair = (a,b) -> X) (P : X -> Prop)
 (known : forall a b e, P (next a b e)) :
 P ((match pair as actual return pair = actual -> X with (a,b) => next a b end) eq_refl).
Proof. destruct pair. apply known. Qed.
Lemma option_match_property {A X : Type} (test : option A)
 (yes : forall a, test = Some a -> X) (no : test = None -> X) (P : X -> Prop)
 (known : forall a e, P (yes a e)) (absent : forall e, P (no e)) :
 P ((match test as actual return test = actual -> X with Some a => yes a | None => no end) eq_refl).
Proof. destruct test; [apply known|apply absent]. Qed.
Lemma boolean_match_property {X : Type} (test : bool)
 (yes : test = true -> X) (no : test = false -> X) (P : X -> Prop)
 (known : forall e, P (yes e)) (absent : forall e, P (no e)) :
 P ((if test as actual return test = actual -> X then yes else no) eq_refl).
Proof. destruct test; [apply known|apply absent]. Qed.
Lemma guarded_case_empty Γ t T typed :
 guarded_case_head_step_using wfΣ hInj hNorm hComparison empty_guards Γ t T typed = None.
Proof.
 destruct t; cbn [guarded_case_head_step_using]; try reflexivity.
 destruct (singleton_case_dec _ _ _) as [d|]; [|reflexivity].
 eapply boolean_match_property; [intro fields|reflexivity].
 destruct (singleton_guard_typing wfΣ d typed) as [[left right] sorted]. reflexivity.
Qed.
Lemma guarded_fix_empty Γ t later
 (later_empty : forall u lower T typed, later u lower T typed = None)
 T typed : guarded_fix_argument_step wfΣ Γ t later T typed = None.
Proof.
 unfold guarded_fix_argument_step. eapply pair_match_property. intros h args spine.
 destruct h; try reflexivity.
 eapply option_match_property; [|reflexivity]. intros [narg fn] unfolding.
 eapply option_match_property; [|reflexivity]. intros a selected.
 destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Relevant); [|reflexivity].
 cbv beta iota zeta. rewrite later_empty. reflexivity.
Qed.
Lemma guarded_quot_empty Γ t later
 (later_empty : forall u lower T typed, later u lower T typed = None)
 T typed : guarded_quot_argument_step wfΣ Γ t later T typed = None.
Proof.
 unfold guarded_quot_argument_step. eapply pair_match_property. intros h args spine.
 destruct h; try reflexivity.
 eapply option_match_property; [|reflexivity]. intros decl lookup.
 eapply option_match_property; [|reflexivity]. intros kind found.
 destruct kind; try reflexivity.
 all: repeat (destruct args as [|? args]; try reflexivity).
 all: destruct (Classes.eq_dec _ _); [|reflexivity].
 all: cbv beta iota zeta; rewrite later_empty; reflexivity.
Qed.

Lemma certified_head_no_step_whnf Γ t T s
 (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥) (sorted : ∥ Σ ⨾ Γ ⊢ T : tSort s ∥)
 (nonproof : Sort.is_sprop s = false)
 (stuck : forall v, TypingCertificates.whred1 Σ Γ t v -> False) :
 ∥ TypingCertificates.whnf Σ Γ t ∥.
Proof.
 pose proof hNorm as [normalizes]. pose proof typed as [source]. pose proof sorted as [sourceType].
 destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ normalizes Γ t T s source sourceType)
   as [nT [n normal]].
 destruct (certified_deep_normal_head normal nonproof) as [u [red head]].
 unfold TypingCertificates.whred in red. depelim red.
 - exact (sq head).
 - exfalso. eapply stuck; eassumption.
Qed.
Lemma guarded_search_failure_whnf guards Γ t T s
 (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥) (sorted : ∥ Σ ⨾ Γ ⊢ T : tSort s ∥)
 (nonproof : Sort.is_sprop s = false) (coverage : neutral_guard_queries_total guards Γ t)
 (ordinary : view_head_step wfΣ hInj hHeads hNorm hComparison t typed = None)
 (search : guarded_head_search_using wfΣ hInj hHeads hNorm hComparison guards Γ t T typed = None) :
 ∥ TypingCertificates.whnf Σ Γ t ∥.
Proof.
 eapply guarded_head_failure_whnf; [exact sorted|exact nonproof|exact coverage|].
 unfold guarded_head_step_using. now rewrite ordinary.
Qed.
(* The guard-free search is the ordinary search followed by the guarded search
   with no guard answer: the latter still pushes an applied arity lift whose
   function is a guard-free weak head normal form (notes 94 and 96). *)
Lemma guard_free_step_ordinary Γ t T (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥)
 (failed : guarded_head_step_using wfΣ hInj hHeads hNorm hComparison empty_guards Γ t T typed = None) :
 view_head_step wfΣ hInj hHeads hNorm hComparison t typed = None.
Proof.
 unfold guarded_head_step_using in failed.
 destruct (view_head_step wfΣ hInj hHeads hNorm hComparison t typed); [discriminate failed|reflexivity].
Qed.
Lemma guard_free_head_failure_whnf Γ t T s
 (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥) (sorted : ∥ Σ ⨾ Γ ⊢ T : tSort s ∥)
 (nonproof : Sort.is_sprop s = false)
 (failed : guarded_head_step_using wfΣ hInj hHeads hNorm hComparison empty_guards Γ t T typed = None)
 (absent : ~ has_singleton_guard (Σ := Σ) Γ t) : ∥ TypingCertificates.whnf Σ Γ t ∥.
Proof.
 eapply (guarded_head_failure_whnf empty_guards); [exact sorted|exact nonproof| |exact failed].
 apply neutral_guard_queries_absent. exact absent.
Qed.
Lemma bilateral_ordinary_failure Γ t T (typed : ∥ Σ ⨾ Γ ⊢ t : T ∥)
 (failed : bilateral_ordinary_head_step wfΣ hInj hHeads hNorm hComparison t typed = None) :
 ∥ TypingCertificates.whnf Σ Γ t ∥ \/
 guarded_head_step_using wfΣ hInj hHeads hNorm hComparison empty_guards Γ t T typed = None.
Proof.
 unfold bilateral_ordinary_head_step in failed.
 destruct (retained_whnf_head wfΣ hInj hHeads hNorm hComparison Γ t typed) as [head|]; [now left|now right].
Qed.
Lemma inspect_origin_left_stopped (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (later_total : forall child lower, later child lower <> None)
 (ordinary : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥ \/
  guarded_head_step_using wfΣ hInj hHeads hNorm hComparison empty_guards parent.(origin_request).(problem_context)
    parent.(origin_request).(problem_left) _ parent.(origin_request).(problem_left_typed) = None) :
 match try_inspect_origin_left_guard wfΣ hInj hHeads hNorm hComparison otherwise parent later supported nonproof with
 | Some (inl _) => True
 | _ => ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥
 end.
Proof.
 destruct ordinary as [already|ordinary].
 { destruct (try_inspect_origin_left_guard _ _ _ _ _ _ _ _ _) as [[step|cache]|]; [exact I|exact already|exact already]. }
 unfold try_inspect_origin_left_guard.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [found|] eqn:located.
 2: { eapply guard_free_head_failure_whnf; [exact parent.(origin_request).(problem_type_sorted)|exact nonproof|exact ordinary|].
   intro guard. eapply (find_retained_guard_query_total wfΣ hInj hNorm); eassumption. }
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (later child lower) as [result|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | lazymatch goal with |- context [guarded_head_search_using ?w ?inj ?heads ?norm ?comp ?guards ?g ?t ?a ?typed] =>
     let step := fresh "step" in let computed := fresh "computed" in
     destruct (guarded_head_search_using w inj heads norm comp guards g t a typed) as [step|] eqn:computed end
 | progress cbn [option_map]
 ]); try exact I.
 all: eapply guarded_search_failure_whnf; [exact parent.(origin_request).(problem_type_sorted)|exact nonproof
    |apply cached_discovered_guard_complete|exact (guard_free_step_ordinary _ _ _ _ ordinary)|eassumption].
Qed.
Lemma inspect_origin_right_stopped (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (later_total : forall child lower, later child lower <> None)
 (ordinary : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥ \/
  guarded_head_step_using wfΣ hInj hHeads hNorm hComparison empty_guards parent.(request_origin).(origin_context)
    parent.(origin_request).(problem_right) _ parent.(request_origin).(origin_right_typed) = None) :
 match try_inspect_origin_right_guard wfΣ hInj hHeads hNorm hComparison otherwise parent later supported nonproof with
 | Some (inl _) => True
 | _ => ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥
 end.
Proof.
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite (origin_relevance wfΣ hInj hNorm parent.(request_origin)). exact nonproof. }
 destruct ordinary as [already|ordinary].
 { destruct (try_inspect_origin_right_guard _ _ _ _ _ _ _ _ _) as [[step|cache]|]; [exact I|exact already|exact already]. }
 unfold try_inspect_origin_right_guard.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [found|] eqn:located.
 2: { eapply guard_free_head_failure_whnf; [exact parent.(request_origin).(origin_type_sorted)|exact own_nonproof|exact ordinary|].
   intro guard. eapply (find_retained_guard_query_total wfΣ hInj hNorm); eassumption. }
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (later child lower) as [result|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | lazymatch goal with |- context [guarded_head_search_using ?w ?inj ?heads ?norm ?comp ?guards ?g ?t ?a ?typed] =>
     let step := fresh "step" in let computed := fresh "computed" in
     destruct (guarded_head_search_using w inj heads norm comp guards g t a typed) as [step|] eqn:computed end
 | progress cbn [option_map]
 ]); try exact I.
 all: eapply guarded_search_failure_whnf; [exact parent.(request_origin).(origin_type_sorted)|exact own_nonproof
    |apply cached_discovered_guard_complete|exact (guard_free_step_ordinary _ _ _ _ ordinary)|eassumption].
Qed.

Lemma origin_cached_type_steps_stopped (guards : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ)) value nonproof supported
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (failed : try_origin_type_steps_cached wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None) :
 guarded_head_step_using wfΣ hInj hHeads hNorm hComparison guards parent.(origin_request).(problem_context)
  parent.(origin_request).(problem_type) (tSort parent.(origin_request).(problem_sort)) parent.(origin_request).(problem_type_sorted) = None /\
 guarded_head_step_using wfΣ hInj hHeads hNorm hComparison guards parent.(request_origin).(origin_context)
  parent.(request_origin).(origin_type) (tSort parent.(request_origin).(origin_sort)) parent.(request_origin).(origin_type_sorted) = None.
Proof.
 unfold try_origin_type_steps_cached in failed.
 destruct (guarded_head_step_using _ _ _ _ _ _ _ _ _) as [[A [step judgement]]|] eqn:leftStep.
 - exfalso. cbv beta iota zeta in failed.
   lazymatch type of failed with context [later ?child ?lower] =>
     destruct (later child lower) as [answer|] eqn:computed; [|exact (later_total child lower computed)]
   end.
   cbn [option_map] in failed. destruct (retained_value_decision _ _ answer); discriminate failed.
 - destruct (guarded_head_step_using wfΣ hInj hHeads hNorm hComparison guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) (tSort parent.(request_origin).(origin_sort)) parent.(request_origin).(origin_type_sorted)) as [[A [step judgement]]|] eqn:rightStep.
   + exfalso. cbv beta iota zeta in failed.
     lazymatch type of failed with context [later ?child ?lower] =>
       destruct (later child lower) as [answer|] eqn:computed; [|exact (later_total child lower computed)]
     end. discriminate failed.
   + split; reflexivity.
Qed.
Lemma sorted_sort {Γ A s} (typed : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 ∥ Σ ⨾ Γ ⊢ tSort s : tSort (Sort.super s) ∥.
Proof.
 destruct typed as [typed], wfΣ as [w]. apply sq.
 exact (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort w typed)).
Qed.
Lemma successor_sort_nonproof s : Sort.is_sprop (Sort.super s) = false.
Proof. destruct s; reflexivity. Qed.
Lemma origin_cached_type_heads (guards : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ)) value nonproof supported
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (coverage : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (ownCoverage : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type))
 (failed : try_origin_type_steps_cached wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None) :
 ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥ /\
 ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥.
Proof.
 destruct (origin_cached_type_steps_stopped guards parent value nonproof supported later later_total failed) as [left right].
 split.
 - eapply (guarded_head_failure_whnf guards _ _ _ _ parent.(origin_request).(problem_type_sorted)
     (sorted_sort parent.(origin_request).(problem_type_sorted)));
     [apply successor_sort_nonproof|exact coverage|exact left].
 - eapply (guarded_head_failure_whnf guards _ _ _ _ parent.(request_origin).(origin_type_sorted)
     (sorted_sort parent.(request_origin).(origin_type_sorted)));
     [apply successor_sort_nonproof|exact ownCoverage|exact right].
Qed.

Lemma projection_constructor_guard_absent Γ pr inst pars s ind k inst' args :
 ~ has_singleton_guard (Σ := Σ) Γ (tProj pr inst pars s (tConstruct ind k inst' args)).
Proof.
 intros [q [position singleton]].
 pose proof (guard_position_proj _ _ _ _ _ _ _ position) as inner.
 inversion inner; cbn in *; discriminate.
Qed.
Lemma projection_constructor_step_progress Γ pr inst pars s ind k inst' args A sa
 (typed : ∥ Σ ⨾ Γ ⊢ tProj pr inst pars s (tConstruct ind k inst' args) : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort sa ∥) (nonproof : Sort.is_sprop sa = false) :
 guarded_head_step_using wfΣ hInj hHeads hNorm hComparison empty_guards _ _ _ typed <> None.
Proof.
 intro failed.
 pose proof (guard_free_head_failure_whnf _ _ _ _ typed sorted nonproof failed
   (projection_constructor_guard_absent Γ pr inst pars s ind k inst' args)) as [head].
 unfold TypingCertificates.whnf in head. depelim head. depelim head.
 match goal with neutral : TypingCertificates.certified_derivation Σ (TypingCertificates.nj_whne _ (tConstruct _ _ _ _)) |- _ =>
   pose proof (PCUICNormalComplete.whne_not_value_former _ _ neutral) as impossible;
   discriminate impossible
 end.
 all: match goal with
 | same : _ = mkApps (tFix _ _) _ |- _ =>
     pose proof (f_equal decompose_app same) as impossible
 | same : _ = mkApps (tCoFix _ _) _ |- _ =>
     pose proof (f_equal decompose_app same) as impossible
 end.
 all: rewrite decompose_app_mkApps in impossible by reflexivity; cbn in impossible; discriminate impossible.
Qed.

Lemma origin_type_head_agreement (parent : origin_view_problem (Σ := Σ))
 (head : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownHead : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (core : lift_core parent.(origin_request).(problem_type) = parent.(origin_request).(problem_type))
 (ownCore : lift_core parent.(request_origin).(origin_type) = parent.(request_origin).(origin_type)) :
 ∥ deep_type_ctor_agree Σ parent.(origin_request).(problem_context)  parent.(origin_request).(problem_type) parent.(request_origin).(origin_type) ∥.
Proof.
 assert (ownSortedSort : ∥ typing Σ parent.(request_origin).(origin_context)
   (tSort parent.(request_origin).(origin_sort)) (tSort (Sort.super parent.(request_origin).(origin_sort))) ∥).
 { pose proof parent.(request_origin).(origin_type_sorted) as [sorted]. destruct wfΣ as [w]. apply sq.
   exact (type_Sort Σ _ _ (typing_wf_local sorted) (typing_wf_sort w sorted)). }
 assert (contexts : ∥ EC.ctx_moves (Σ := Σ) parent.(request_origin).(origin_context) parent.(origin_request).(problem_context) ∥).
 { pose proof parent.(request_origin).(origin_contexts) as [contexts].
   exact (sq (EC.ctx_moves_sym contexts)). }
 assert (ownCommon : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(request_origin).(origin_type) ∥).
 { eapply (positive_whnf_context_conversion wfΣ hInj hHeads hNorm hComparison);
     [exact parent.(request_origin).(origin_type_sorted)|exact ownSortedSort|exact ownHead
     |constructor; apply dpt_sort|apply successor_sort_nonproof
     |exact contexts|exact (typing_context parent.(origin_request).(problem_right_typed))]. }
 pose proof (origin_sorted_common wfΣ parent.(request_origin)) as [ownSorted].
 pose proof (origin_assigned_type_chain wfΣ parent.(request_origin)) as [chained].
 pose proof parent.(origin_request).(problem_type_sorted) as [sorted].
 destruct head as [head], ownCommon as [ownCommon], hInj as [inj], hNorm as [norm], wfΣ as [w]. apply sq.
 exact (chain_ctor_agree w norm inj sorted ownSorted head ownCommon core ownCore chained).
Qed.

Lemma typed_stable_normal Γ t A s
 (typed : ∥ Σ ⨾ Γ ⊢ t : A ∥) (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥)
 (nonproof : Sort.is_sprop s = false)
 (type_head : ∥ TypingCertificates.whnf Σ Γ A ∥) (head : ∥ TypingCertificates.whnf Σ Γ t ∥) :
 ∥ ∑ n nA, TypingCertificates.deep_normal_whnf Σ Γ t n A nA s ∥.
Proof.
 pose proof hNorm as [norm]. pose proof typed as [source]. pose proof sorted as [sourceType].
 destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ norm Γ t A s source sourceType)
   as [nA [n normal]].
 destruct (retained_value_head wfΣ hInj hHeads hNorm hComparison Γ t t A s n nA normal nonproof
   type_head (sq (TypingCertificates.dn_red_refl Σ Γ t)) head) as [endpoint below].
 exact (sq (existT _ n (existT _ nA endpoint))).
Qed.

Lemma try_compare_origin_left_step_total (parent : origin_view_problem (Σ := Σ))
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) u
    (step : ∥ C.whred1 Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) u ∥)
    (judgement : ∥ (Σ ⨾ parent.(origin_request).(problem_context) ⊢ u : parent.(origin_request).(problem_type)) *
      (Σ ⨾ parent.(origin_request).(problem_context) ⊢
        parent.(origin_request).(problem_left) ≡ u : parent.(origin_request).(problem_type)) ∥)
 (later_total : forall child lower, later child lower <> None) :
 try_compare_origin_left_step wfΣ hInj hNorm parent later value nonproof supported u step judgement <> None.
Proof.
 unfold try_compare_origin_left_step. cbv beta iota zeta.
 lazymatch goal with |- context [later ?child ?lower] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (later child lower) as [answer|] eqn:computed;
   [|exfalso; exact (later_total child lower computed)]
 end.
 cbn [option_map].
 lazymatch goal with |- context [retained_value_decision ?q ?value ?answer] =>
   destruct (retained_value_decision q value answer); discriminate
 end.
Qed.

Lemma try_compare_origin_right_step_total (parent : origin_view_problem (Σ := Σ))
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) u
    (step : ∥ C.whred1 Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) u ∥)
    (judgement : ∥ (Σ ⨾ parent.(request_origin).(origin_context) ⊢ u : parent.(request_origin).(origin_type)) *
      (Σ ⨾ parent.(request_origin).(origin_context) ⊢
        parent.(origin_request).(problem_right) ≡ u : parent.(request_origin).(origin_type)) ∥)
 (later_total : forall child lower, later child lower <> None) :
 try_compare_origin_right_step wfΣ hInj hNorm parent later value nonproof supported u step judgement <> None.
Proof.
 unfold try_compare_origin_right_step. cbv beta iota zeta.
 lazymatch goal with |- context [later ?child ?lower] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (later child lower) as [answer|] eqn:computed;
   [|exfalso; exact (later_total child lower computed)]
 end.
 cbn [option_map].
 lazymatch goal with |- context [retained_value_decision ?q ?value ?answer] =>
   destruct (retained_value_decision q value answer); discriminate
 end.
Qed.


End StepProgress.
