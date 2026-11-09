(* Distributed under the terms of the MIT license. *)
(** Candidate-independent observations for source arguments that do not
    mention the block being defined.  Recursive occurrences are handled by
    the separate monotonicity construction. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICCtxInst PCUICGuardSpecification PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv PCUICNormalSound.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorObservations
 ModelPCUICLemmas NestedExpansionNumbering NestedGenericCompilation NestedGenericCopyCaptures NestedGenericMaterialCaptures NestedUnaryObservations.
Module ModelNestedCandidateObservations (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedConstructorObservations.ModelNestedConstructorObservations Z C.
Import L.
Set Default Goal Selector "!".
Section Candidates.
Context {cf : checker_flags} {gc : GuardChecker}
 (univs : ContextSet.t) (retro : Retroknowledge.t) (owner : kername)
 (md : mutual_inductive_body) (rest : global_declarations) (φ : universes_decl).
Let base := mk_global_env univs rest retro.
Let Σ := (base,φ).
Context (modeled : env_model base) (fresh : fresh_global owner rest)
 copy (observation : generic_source_observation Σ owner md copy).
Lemma nested_candidate_closed_term X Y v E t :
 no_ind_occ owner t -> interp (gAr rest owner md X) v E t ≡ interp (gAr rest owner md Y) v E t.
Proof.
 intro absent. eapply interp_genv_noocc; [| |exact absent].
 - intros. reflexivity.
 - apply gV_agree.
Qed.
Lemma nested_candidate_closed_arguments X Y v E :
 All (no_ind_occ owner) copy.(nncopy_arguments) ->
 generic_constructor_arguments copy (gAr rest owner md X) v E ≡
 generic_constructor_arguments copy (gAr rest owner md Y) v E.
Proof.
 intro absent. unfold generic_constructor_arguments.
 induction absent as [|t ts present tail IH]; cbn; [reflexivity|].
 exact (fequal2 (fun x xs => x :: xs) (nested_candidate_closed_term X Y v E t present) IH).
Qed.
Theorem nested_candidate_closed_observations X Y v E :
 All (no_ind_occ owner) copy.(nncopy_arguments) ->
 compiled_constructor_index Σ owner md copy observation (gAr rest owner md X) v E ≡
 compiled_constructor_index Σ owner md copy observation (gAr rest owner md Y) v E.
Proof.
 intro absent. apply compiled_constructor_index_prefix_agreement; [exact modeled| | |].
 - exact (gV_agree_rest' univs retro owner md (arities_decl md) rest X fresh).
 - exact (gV_agree_rest' univs retro owner md (arities_decl md) rest Y fresh).
 - exact (nested_candidate_closed_arguments X Y v E absent).
Qed.
(** Bounds remain available when the actual parameters are interpreted in a
    recursive candidate: the old container agrees with the modeled prefix,
    even if those parameter values themselves depend on the candidate. *)
Theorem nested_candidate_observation_index_bounded X v E :
 satisfies (subst_instance_valuation copy.(nncopy_instance) v)
   (global_ext_constraints (base,(gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_universes))) ->
 Sort.is_propositional (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort) = false ->
 tsat (genv_of rest) (subst_instance_valuation copy.(nncopy_instance) v)
   (ptel (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))) junk
   (firstn (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars)
     (generic_constructor_arguments copy (gAr rest owner md X) v E)) ->
 Constructors.observed_constructor_index_valid (gso_constructor_count _ _ _ _ observation)
   (lvl (subst_instance_valuation copy.(nncopy_instance) v)
     (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort))
   (compiled_constructor_index Σ owner md copy observation (gAr rest owner md X) v E).
Proof.
 intros universes informative parameters k bounded.
 set (origin := gso_origin _ _ _ _ observation).
 set (arguments := generic_constructor_arguments copy (gAr rest owner md X) v E).
 pose proof (ind_agree_closed _ _ _ (subst_instance_valuation copy.(nncopy_instance) v)
   (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   (gV_agree_rest' univs retro owner md (arities_decl md) rest X fresh)
   (em_closed _ modeled _ _ _ (gco_declared _ _ _ _ origin))) as agreement.
 assert (same : constructor_observation_index (genv_of rest)
   (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) copy.(nncopy_instance) v arguments ≡
   compiled_constructor_index Σ owner md copy observation (gAr rest owner md X) v E).
 { unfold compiled_constructor_index, generic_constructor_index.
   exact (constructor_observation_index_agree _ _ _ _ _ _ _ _ _ agreement). }
 refine (transpS (fun index => dnth k index ∈ 𝕍 _) same _).
 eapply (modeled_constructor_observation_lookup_small base copy.(nncopy_ind)
   (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) copy.(nncopy_instance) v arguments k); try eassumption.
 - exact (gco_declared _ _ _ _ origin).
 - assert (count : #|firstn (gco_block _ _ _ _ origin).(ind_npars) arguments| =
                  (gco_block _ _ _ _ origin).(ind_npars)).
   { apply firstn_length_le. unfold arguments. apply generic_constructor_arguments_enough. }
   rw count. exact (gco_parameters _ _ _ _ origin).
 - rw -(gso_count_source _ _ _ _ observation). exact bounded.
Qed.

(** The typed source application supplies its own parameter-instantiation
    judgment, including the split between parameters and indices. *)
Lemma nested_candidate_application_parameters Γ T :
 let stage := (mk_global_env univs ((owner,InductiveDecl (arities_decl md)) :: rest) retro,φ) in
 wf stage.1 ->
 typing stage Γ (tInd copy.(nncopy_ind) copy.(nncopy_instance) copy.(nncopy_arguments)) T ->
 consistent_instance_ext stage (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_universes)
   copy.(nncopy_instance) ×
 ctx_inst (typing stage) Γ (firstn (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars)
   copy.(nncopy_arguments))
   (List.rev (subst_instance copy.(nncopy_instance)
     (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_params))).
Proof.
 cbn zeta. intros valid typed.
 set (origin := gso_origin _ _ _ _ observation).
 assert (declared : declared_inductive (mk_global_env univs ((owner,InductiveDecl (arities_decl md)) :: rest) retro) copy.(nncopy_ind)
   (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)).
 { destruct (gco_declared _ _ _ _ origin) as [present lookup].
   split; [right; exact present|exact lookup]. }
 destruct (typing_ind_args typed copy.(nncopy_ind) copy.(nncopy_instance) copy.(nncopy_arguments) eq_refl)
   as [block [body [found [consistent arguments]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (wfΣ:=valid) declared)
   (declared_inductive_to_gen (wfΣ:=valid) found)) as [same_block same_body].
 subst block body. split; [exact consistent|].
 unfold ind_telescope, app_context in arguments.
 rw subst_instance_app List.rev_app_distr in arguments.
 pose proof (ctx_inst_app_inv arguments).π1 as parameters.
 rw context_assumptions_rev context_assumptions_subst_instance in parameters.
 rw (gco_parameters _ _ _ _ origin).
 exact parameters.
Qed.

Lemma nested_candidate_application_universes {gcc : GuardCheckerCorrect} Γ T v :
 let stage := (mk_global_env univs ((owner,InductiveDecl (arities_decl md)) :: rest) retro,φ) in
 wf stage.1 ->
 typing stage Γ (tInd copy.(nncopy_ind) copy.(nncopy_instance) copy.(nncopy_arguments)) T ->
 satisfies v (global_ext_constraints stage) ->
 satisfies (subst_instance_valuation copy.(nncopy_instance) v)
   (global_ext_constraints (base,(gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_universes))).
Proof.
 cbn zeta. intros valid typed universes.
 destruct (nested_candidate_application_parameters Γ T valid typed) as [instance _].
 set (origin := gso_origin _ _ _ _ observation).
 pose proof (em_udecl base modeled copy.(nncopy_ind).(inductive_mind) _
   (declared_inductive_minductive' (gco_declared _ _ _ _ origin))) as hud.
 change (satisfies (subst_instance_valuation copy.(nncopy_instance) v)
   (global_ext_constraints (mk_global_env univs ((owner,InductiveDecl (arities_decl md)) :: rest) retro,
     (gco_block _ _ _ _ origin).(ind_universes)))).
 eapply satisfies_subst_instance; [|exact universes].
 eapply (@consistent_instance_valid_constraints (@pcuic_positivity_criterion cf gc)
   (@PCUICWeakeningEnvTyp.comparison_positivity_stable cf gc gcc) cf gc _); [|exact instance].
 split; [exact valid|].
 destruct (gco_block _ _ _ _ origin).(ind_universes) as [|ctx];
   [intros x hx; cbn in hx; ucsets|].
 now apply on_udecl_on_udecl_prop.
Qed.

(** Typed actual parameters supply the semantic fit used for the candidate
    bound, including parameter definitions and arbitrary local contexts. *)
Theorem nested_candidate_typed_parameters_fit X Γ v E :
 let stage := (mk_global_env univs ((owner,InductiveDecl (arities_decl md)) :: rest) retro,φ) in
 let g := gAr rest owner md X in
 (forall Δ t T, typing stage Δ t T -> Pty stage g Δ t T) ->
 genv_ok g -> satisfies v (global_ext_constraints stage) -> sat_ctx g v E Γ ->
 ctx_inst (typing stage) Γ (firstn (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars)
   copy.(nncopy_arguments))
   (List.rev (subst_instance copy.(nncopy_instance)
     (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_params))) ->
 tsat (genv_of rest) (subst_instance_valuation copy.(nncopy_instance) v)
   (ptel (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))) junk
   (firstn (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars)
     (generic_constructor_arguments copy g v E)).
Proof.
 cbn zeta. intros sound good universes environment typed.
 set (origin := gso_origin _ _ _ _ observation).
 set (block := gco_block _ _ _ _ origin).
 set (actual := firstn block.(ind_npars) copy.(nncopy_arguments)).
 set (g := gAr rest owner md X).
 assert (values_fit : tsat g v (List.rev (subst_instance copy.(nncopy_instance) block.(ind_params))) E
    (map (interp g v E) actual)).
 { apply (ctx_inst_tsat g v (fun env => sat_ctx g v env Γ) Γ actual _); [|exact environment].
   eapply ctx_inst_impl; [exact typed|]. intros t T type_t.
   destruct (sound _ _ _ type_t) as [_ [meaning]]. constructor.
   intros env env_sat. exact (meaning v env universes env_sat). }
 pose proof (fstS (fstS (tsat_subst_instance g v copy.(nncopy_instance) block.(ind_params)
   E _ good)) values_fit) as instantiated.
 pose proof (em_closed _ modeled _ _ _ (gco_declared _ _ _ _ origin)) as closed.
 assert (scope : tclosed (fun _ => true) 0 (ptel block)).
 { eapply tclosed_impl; [intros; reflexivity|exact (ic_params _ _ _ closed)]. }
 pose proof (fstS (fstS (tclosed_sem g (subst_instance_valuation copy.(nncopy_instance) v)
   (fun _ => true) 0 (ptel block) E junk _ scope
   (fun i bound => match Nat.nlt_0_r i bound with end))) instantiated) as fitted.
 pose proof (ind_agree_closed _ _ _ (subst_instance_valuation copy.(nncopy_instance) v)
   block (gco_body _ _ _ _ origin)
   (gV_agree_rest' univs retro owner md (arities_decl md) rest X fresh) closed) as agreement.
 unfold generic_constructor_arguments. rw firstn_map.
 change (tsat (genv_of rest) (subst_instance_valuation copy.(nncopy_instance) v)
   (ptel block) junk (map (interp g v E) actual)).
 eapply tsat_agree; [exact (fstS (ind_agree_sym _ _ _ _ _ _ agreement))| |exact fitted].
 intro i; reflexivity.
Qed.

(** The ordinary parameter-fit judgment may be checked in the candidate
    interpretation itself; agreement of the older container transports it to
    the modeled prefix. *)
Theorem nested_candidate_observation_index_bounded_by_fit X v E :
 satisfies (subst_instance_valuation copy.(nncopy_instance) v)
   (global_ext_constraints (base,(gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_universes))) ->
 Sort.is_propositional (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort) = false ->
 pars_fit (gAr rest owner md X) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (subst_instance_valuation copy.(nncopy_instance) v)
   (generic_constructor_arguments copy (gAr rest owner md X) v E) ->
 Constructors.observed_constructor_index_valid (gso_constructor_count _ _ _ _ observation)
   (lvl (subst_instance_valuation copy.(nncopy_instance) v)
     (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort))
   (compiled_constructor_index Σ owner md copy observation (gAr rest owner md X) v E).
Proof.
 intros universes informative fit.
 apply nested_candidate_observation_index_bounded; try assumption.
 pose proof (ind_agree_closed _ _ _ (subst_instance_valuation copy.(nncopy_instance) v)
   (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation))
   (gV_agree_rest' univs retro owner md (arities_decl md) rest X fresh)
   (em_closed _ modeled _ _ _ (gco_declared _ _ _ _ (gso_origin _ _ _ _ observation)))) as agreement.
 eapply tsat_agree; [exact (fstS (ind_agree_sym _ _ _ _ _ _ agreement))| |exact (sndS fit)].
 intro i. reflexivity.
Qed.

Theorem nested_candidate_auxiliary_realization X v E :
 satisfies (subst_instance_valuation copy.(nncopy_instance) v)
   (global_ext_constraints (base,(gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_universes))) ->
 Sort.is_propositional (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort) = false ->
 tsat (genv_of rest) (subst_instance_valuation copy.(nncopy_instance) v)
   (ptel (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))) junk
   (firstn (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars)
     (generic_constructor_arguments copy (gAr rest owner md X) v E)) ->
 ind_sem (gAr rest owner md X) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (generic_constructor_arguments copy (gAr rest owner md X) v E) ≡
 Constructors.observed_constructor_family (gso_constructor_count _ _ _ _ observation)
   (lvl (subst_instance_valuation copy.(nncopy_instance) v)
     (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort))
   (compiled_constructor_index Σ owner md copy observation (gAr rest owner md X) v E).
Proof.
 intros universes informative parameters.
 apply compiled_constructor_auxiliary_realization; [exact informative|].
 exact (nested_candidate_observation_index_bounded X v E universes informative parameters).
Qed.

Theorem nested_candidate_typed_auxiliary_realization X Γ v E :
 let stage := (mk_global_env univs ((owner,InductiveDecl (arities_decl md)) :: rest) retro,φ) in
 let g := gAr rest owner md X in
 (forall Δ t T, typing stage Δ t T -> Pty stage g Δ t T) ->
 genv_ok g -> satisfies v (global_ext_constraints stage) -> sat_ctx g v E Γ ->
 ctx_inst (typing stage) Γ (firstn (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars)
   copy.(nncopy_arguments))
   (List.rev (subst_instance copy.(nncopy_instance)
     (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_params))) ->
 satisfies (subst_instance_valuation copy.(nncopy_instance) v)
   (global_ext_constraints (base,(gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_universes))) ->
 Sort.is_propositional (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort) = false ->
 ind_sem g (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (generic_constructor_arguments copy g v E) ≡
 Constructors.observed_constructor_family (gso_constructor_count _ _ _ _ observation)
   (lvl (subst_instance_valuation copy.(nncopy_instance) v)
     (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort))
   (compiled_constructor_index Σ owner md copy observation g v E).
Proof.
 cbn zeta. intros sound good universes environment typed source_universes informative.
 apply nested_candidate_auxiliary_realization; [exact source_universes|exact informative|].
 exact (nested_candidate_typed_parameters_fit X Γ v E sound good universes environment typed).
Qed.

Theorem nested_candidate_application_auxiliary_realization {gcc : GuardCheckerCorrect} X Γ T v E :
 let stage := (mk_global_env univs ((owner,InductiveDecl (arities_decl md)) :: rest) retro,φ) in
 let g := gAr rest owner md X in
 (forall Δ t T, typing stage Δ t T -> Pty stage g Δ t T) ->
 genv_ok g -> satisfies v (global_ext_constraints stage) -> sat_ctx g v E Γ ->
 wf stage.1 ->
 typing stage Γ (tInd copy.(nncopy_ind) copy.(nncopy_instance) copy.(nncopy_arguments)) T ->
 Sort.is_propositional (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort) = false ->
 ind_sem g (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (generic_constructor_arguments copy g v E) ≡
 Constructors.observed_constructor_family (gso_constructor_count _ _ _ _ observation)
   (lvl (subst_instance_valuation copy.(nncopy_instance) v)
     (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort))
   (compiled_constructor_index Σ owner md copy observation g v E).
Proof.
 cbn zeta. intros sound good universes environment valid typed informative.
 destruct (nested_candidate_application_parameters Γ T valid typed) as [_ parameters].
 eapply nested_candidate_typed_auxiliary_realization; try eassumption.
 exact (nested_candidate_application_universes Γ T v valid typed universes).
Qed.

(** Projection leaves can ignore recursive parameters they do not observe. *)
Theorem nested_candidate_projection_index X Y v E
 (view : unary_observation_view (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)))
 p pu parameters sort i :
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 Sort.is_propositional sort = false ->
 Forall (fun d : context_decl => d.(decl_body) = None)
   (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_params) ->
 i < (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars) ->
 no_ind_occ owner
   (nth i (List.rev (firstn (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars)
      copy.(nncopy_arguments))) (tRel 0)) ->
 nested_generic_observation_index Σ owner md copy (gso_origin _ _ _ _ observation) view
   (gAr rest owner md X) v E ≡
 nested_generic_observation_index Σ owner md copy (gso_origin _ _ _ _ observation) view
   (gAr rest owner md Y) v E.
Proof.
 intros shape informative assumptions bound absent.
 refine (trans (nested_generic_projection_index_argument Σ owner md copy
   (gso_origin _ _ _ _ observation) view (gAr rest owner md X) v E
   p pu parameters sort i shape informative assumptions bound) _).
 refine (trans (fequal (fun x => dnth p.(proj_arg) (psnd x))
   (nested_candidate_closed_term X Y v E _ absent)) _).
 exact (sym (nested_generic_projection_index_argument Σ owner md copy
   (gso_origin _ _ _ _ observation) view (gAr rest owner md Y) v E
   p pu parameters sort i shape informative assumptions bound)).
Qed.

Corollary nested_candidate_projection_source X Y v E
 (view : unary_observation_view (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)))
 p pu parameters sort i :
 generic_material_leaf_observation Σ owner md copy (gso_origin _ _ _ _ observation) = Some view ->
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 Sort.is_propositional sort = false ->
 Forall (fun d : context_decl => d.(decl_body) = None)
   (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_params) ->
 i < (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars) ->
 no_ind_occ owner
   (nth i (List.rev (firstn (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars)
      copy.(nncopy_arguments))) (tRel 0)) ->
 ind_sem (gAr rest owner md X) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (nested_generic_observation_parameters Σ owner md copy (gso_origin _ _ _ _ observation)
     (gAr rest owner md X) v E) ≡
 ind_sem (gAr rest owner md Y) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (nested_generic_observation_parameters Σ owner md copy (gso_origin _ _ _ _ observation)
     (gAr rest owner md Y) v E).
Proof.
 intros computed shape informative assumptions bound absent.
 exact (nested_generic_leaf_source_factorization Σ owner md copy
   (gso_origin _ _ _ _ observation) view (gAr rest owner md X) v E
   (gAr rest owner md Y) v E computed
   (nested_candidate_projection_index X Y v E view p pu parameters sort i
     shape informative assumptions bound absent)).
Qed.

(** A single bounded auxiliary fibre realizes both candidate-dependent sources. *)
Theorem nested_candidate_projection_shared_auxiliary X Y v E n
 (view : unary_observation_view (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)))
 p pu parameters sort i :
 generic_material_leaf_observation Σ owner md copy (gso_origin _ _ _ _ observation) = Some view ->
 uov_type _ view = tProj p pu parameters sort (tRel i) ->
 Sort.is_propositional sort = false ->
 Forall (fun d : context_decl => d.(decl_body) = None)
   (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_params) ->
 i < (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars) ->
 no_ind_occ owner
   (nth i (List.rev (firstn (gco_block _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_npars)
      copy.(nncopy_arguments))) (tRel 0)) ->
 nested_generic_observation_index Σ owner md copy (gso_origin _ _ _ _ observation) view
   (gAr rest owner md X) v E ∈ 𝕍 n ->
 let aux := Observed.observed_family n
   (nested_generic_observation_index Σ owner md copy (gso_origin _ _ _ _ observation) view
      (gAr rest owner md X) v E) in
 ind_sem (gAr rest owner md X) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (nested_generic_observation_parameters Σ owner md copy (gso_origin _ _ _ _ observation)
     (gAr rest owner md X) v E) ≡ aux ∧
 ind_sem (gAr rest owner md Y) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (nested_generic_observation_parameters Σ owner md copy (gso_origin _ _ _ _ observation)
     (gAr rest owner md Y) v E) ≡ aux.
Proof.
 intros computed shape informative assumptions bound absent small. cbn. split.
 - exact (nested_generic_leaf_auxiliary_realization Σ owner md copy
     (gso_origin _ _ _ _ observation) view (gAr rest owner md X) v E n computed small).
 - exact (trans (sym (nested_candidate_projection_source X Y v E view p pu parameters
     sort i computed shape informative assumptions bound absent))
     (nested_generic_leaf_auxiliary_realization Σ owner md copy
       (gso_origin _ _ _ _ observation) view (gAr rest owner md X) v E n computed small)).
Qed.

Corollary nested_candidate_closed_source X Y v E :
 Sort.is_propositional (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort) = false ->
 All (no_ind_occ owner) copy.(nncopy_arguments) ->
 ind_sem (gAr rest owner md X) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (generic_constructor_arguments copy (gAr rest owner md X) v E) ≡
 ind_sem (gAr rest owner md Y) (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (generic_constructor_arguments copy (gAr rest owner md Y) v E).
Proof.
 intros informative absent. apply generic_constructor_source_factorization; [exact informative|].
 exact (nested_candidate_closed_observations X Y v E absent).
Qed.
Corollary nested_candidate_closed_auxiliary X Y v E n :
 All (no_ind_occ owner) copy.(nncopy_arguments) ->
 Constructors.observed_constructor_family (gso_constructor_count _ _ _ _ observation) n
   (compiled_constructor_index Σ owner md copy observation (gAr rest owner md X) v E) ≡
 Constructors.observed_constructor_family (gso_constructor_count _ _ _ _ observation) n
   (compiled_constructor_index Σ owner md copy observation (gAr rest owner md Y) v E).
Proof. intro absent. apply fequal. now apply nested_candidate_closed_observations. Qed.
End Candidates.
Section CheckedUnitObservations.
Context {cf : checker_flags}
 (univs : ContextSet.t) (retro : Retroknowledge.t) (owner : kername)
 (md : mutual_inductive_body) (rest : global_declarations) (φ : universes_decl).
Let base := mk_global_env univs rest retro.
Let stage := (mk_global_env univs ((owner,InductiveDecl (arities_decl md)) :: rest) retro,φ).
Let g := gAr rest owner md nested_unit_family.
Context (wfbase : wf base) (fresh : fresh_global owner rest) (modeled : env_model base)
 (legal : on_udecl univs md.(ind_universes))
 (checked : on_inductive (lift_typing typing) (base,md.(ind_universes)) owner md)
 copy (observation : generic_source_observation (base,φ) owner md copy).
Theorem nested_checked_unit_application_auxiliary Γ T v E :
 satisfies v (global_ext_constraints stage) -> sat_ctx g v E Γ ->
 typing stage Γ (tInd copy.(nncopy_ind) copy.(nncopy_instance) copy.(nncopy_arguments)) T ->
 Sort.is_propositional (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort) = false ->
 ind_sem g (gco_block _ _ _ _ (gso_origin _ _ _ _ observation))
   (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)) copy.(nncopy_instance) v
   (generic_constructor_arguments copy g v E) ≡
 Constructors.observed_constructor_family (gso_constructor_count _ _ _ _ observation)
   (lvl (subst_instance_valuation copy.(nncopy_instance) v)
     (gco_body _ _ _ _ (gso_origin _ _ _ _ observation)).(ind_sort))
   (compiled_constructor_index (base,φ) owner md copy observation g v E).
Proof.
 intros universes assignment typed informative.
 pose proof (nested_checked_arity_stage univs retro owner md rest wfbase fresh modeled legal checked) as stage_valid.
 pose proof (nested_checked_unit_arity_sound univs retro owner md rest wfbase fresh modeled legal checked φ) as sound.
 assert (good : genv_ok g).
 { exact (gV_ok _ owner md (block_base_ok _ owner _ (genv_of_ok rest))
      nested_unit_family nested_unit_family_invariant). }
 eapply (nested_candidate_application_auxiliary_realization univs retro owner md rest φ
   modeled fresh copy observation nested_unit_family Γ T v E); try eassumption.
 all: try exact sound.1; try exact stage_valid.1.
Qed.
End CheckedUnitObservations.
End ModelNestedCandidateObservations.
