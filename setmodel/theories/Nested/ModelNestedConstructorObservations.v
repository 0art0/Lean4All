(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect MetaRocq.Utils.utils MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory.
Require MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Nested.ModelNestedFibres.

(* ---- run 212: merged from ModelNestedObservedConstructors.v ---- *)
Module ModelNestedObservedConstructors.
(** Finite constructor signatures over observed, dependent telescope domains.
    An index stores one bounded set of encoded assignments per constructor.
    Each fibre keeps the original tag/assignment representation. *)
Import Stdlib.ssr.ssreflect.
Import MetaRocq.Utils.utils.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Nested.ModelNestedFibres.
Module ModelNestedObservedConstructors (Import Z : IZFU).
Include ModelNestedFibres.ModelNestedFibres Z.
Import L.
Set Default Goal Selector "!".
Definition observed_constructor_data index c := dnth c index.
Definition observed_constructor_domain (_ : ZFSet) (_ _ : nat) (_ : ZFSet) := ∅.
Definition observed_constructor_child (_ : ZFSet) (_ _ : nat) (_ _ : ZFSet) := ∅.
Definition observed_constructor_value (_ : ZFSet) c encoded (_ : nat -> ZFSet -> ZFSet) := ⟨tag c;encoded⟩.
Definition observed_constructor_index_valid C n index : SProp := forall c, c < C -> dnth c index ∈ 𝕍 n.
Lemma observed_constructor_value_small C n index c encoded h :
 observed_constructor_index_valid C n index -> c < C -> encoded ∈ observed_constructor_data index c ->
 (forall p d, p < 0 -> d ∈ observed_constructor_domain index c p encoded -> h p d ∈ 𝕍 n) ->
 observed_constructor_value index c encoded h ∈ 𝕍 n.
Proof.
 intros valid bounded member _. apply setMkPair_sorting; [apply tag_in_univ|].
 exact (ZFuniv_trans _ _ _ member (valid _ bounded)).
Qed.
Definition observed_constructor_family C n := nested_fibre_set C 0 observed_constructor_data
 observed_constructor_domain observed_constructor_child observed_constructor_value
 (observed_constructor_index_valid C n) n.
Theorem observed_constructor_family_small C n index : observed_constructor_index_valid C n index ->
 observed_constructor_family C n index ∈ 𝕍 n.
Proof.
 intro valid. unfold observed_constructor_family.
 refine (nested_fibre_set_small C 0 observed_constructor_data observed_constructor_domain
   observed_constructor_child observed_constructor_value (observed_constructor_index_valid C n) n
   _ _ _ _ (observed_constructor_value_small C n) _ index valid).
 - intros i c p nr d hi hc hp. lia.
 - intros i c hi hc. exact (hi c hc).
 - intros i c p nr hi hc hp. lia.
 - intros; reflexivity.
 - intros i c c' nr nr' h h' hi hc hc' hn hn' hh hh' equal.
   pose proof (pair_inj _ _ _ _ equal) as [tags tuples].
   split; [exact (tag_inj _ _ tags)|]. split; [exact tuples|]. intros p d hp. lia.
Qed.
Theorem observed_constructor_family_values C n index x :
 x ∈ observed_constructor_family C n index ↔ observed_constructor_index_valid C n index ∧
 exS nat (fun c => ltS c C ∧ (∃ encoded ∈ dnth c index, x ≡ ⟨tag c;encoded⟩)).
Proof.
 split; intro member.
 - apply (fstS (nested_fibre_set_equation C 0 observed_constructor_data observed_constructor_domain
     observed_constructor_child observed_constructor_value (observed_constructor_index_valid C n) n
     (observed_constructor_value_small C n) index x)) in member.
   destruct member as [valid [c [bounded [encoded [present [h [children value]]]]]]].
   split; [exact valid|]. exists c. split; [exact bounded|]. exists encoded. split; assumption.
 - apply (sndS (nested_fibre_set_equation C 0 observed_constructor_data observed_constructor_domain
     observed_constructor_child observed_constructor_value (observed_constructor_index_valid C n) n
     (observed_constructor_value_small C n) index x)).
   destruct member as [valid [c [bounded [encoded [present value]]]]].
   split; [exact valid|]. exists c. split; [exact bounded|]. exists encoded. split; [exact present|].
   exists (fun _ _ => ∅). split; [intros p d hp; lia|exact value].
Qed.
(** Changing observations covariantly changes the auxiliary family covariantly. *)
Theorem observed_constructor_family_mono C n left right :
 observed_constructor_index_valid C n left -> observed_constructor_index_valid C n right ->
 (forall k, k < C -> dnth k left ⊂ dnth k right) ->
 observed_constructor_family C n left ⊂ observed_constructor_family C n right.
Proof.
 intros hl hr included x member.
 apply (fstS (observed_constructor_family_values _ _ _ _)) in member.
 apply (sndS (observed_constructor_family_values _ _ _ _)).
 destruct member as [_ [k [bounded [encoded [present equal]]]]].
 split; [exact hr|]. exists k. split; [exact bounded|]. exists encoded. split; [|exact equal].
 exact (included k (ltS_lt _ _ bounded) _ present).
Qed.
Theorem observed_constructor_introduction C n index c encoded :
 observed_constructor_index_valid C n index -> c < C -> encoded ∈ dnth c index ->
 ⟨tag c;encoded⟩ ∈ observed_constructor_family C n index.
Proof.
 intros valid bounded member. apply (sndS (observed_constructor_family_values C n index _)).
 split; [exact valid|]. exists c. split; [now apply lt_ltS|]. exists encoded. split; [exact member|reflexivity].
Qed.
Theorem observed_constructor_elimination C n index (B : ZFSet -> ZFSet) branch :
 (forall c encoded, c < C -> encoded ∈ dnth c index -> branch c encoded ∈ B ⟨tag c;encoded⟩) ->
 forall value, value ∈ observed_constructor_family C n index ->
 exS nat (fun c => ltS c C ∧ branch c (psnd value) ∈ B value).
Proof.
 intros step value member. apply (fstS (observed_constructor_family_values _ _ _ _)) in member.
 destruct member as [_ [c [bounded [encoded [present equal]]]]].
 exists c. split; [exact bounded|].
 refine (transpS (fun value => branch c (psnd value) ∈ B value) (sym equal) _).
 exact (transpS (fun result => branch c result ∈ B ⟨tag c;encoded⟩)
   (sym (psnd_pair _ _)) (step _ _ (ltS_lt _ _ bounded) present)).
Qed.
End ModelNestedObservedConstructors.
End ModelNestedObservedConstructors.

(* ---- run 212: host file ModelNestedConstructorObservations.v ---- *)
(** Finite auxiliary constructor signatures derived from source observations.
    Result-index filtering and dependent telescopes are retained in each
    observation. Independence of these indices from a recursive candidate is
    a separate obligation of a coupled recursive encoding. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICGuardSpecification PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelPCUICLemmas ModelNestedTypedReduction NestedGenericCopyCaptures NestedExpansionNumbering NestedGenericCompilation.
Import ModelNestedConstructorObservations.ModelNestedObservedConstructors.
Module ModelNestedConstructorObservations (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTypedReduction.ModelNestedTypedReduction Z C.
Module Constructors := ModelNestedObservedConstructors.ModelNestedObservedConstructors Z.
Import L.
Set Default Goal Selector "!".
(** A finite source declaration and its observed signature have exactly the
    same values. This is per interpretation; candidate independence is not
    inferred from equality at a single interpretation. *)
Theorem constructor_observation_auxiliary_realization g md body u v args n :
 Sort.is_propositional body.(ind_sort) = false -> md.(ind_npars) <= #|args| ->
 Constructors.observed_constructor_index_valid #|body.(ind_ctors)| n
   (constructor_observation_index g md body u v args) ->
 ind_sem g md body u v args ≡
 Constructors.observed_constructor_family #|body.(ind_ctors)| n
   (constructor_observation_index g md body u v args).
Proof.
 intros informative enough valid. apply ZFext; intros x member.
 - apply (sndS (Constructors.observed_constructor_family_values _ _ _ _)). split; [exact valid|].
   apply (fstS (constructor_observations_source_values g md body u v args x informative enough)) in member.
   destruct member as [k [bounded [encoded [present equal]]]].
   exists k. split; [exact bounded|]. exists encoded. split; [|exact equal].
   exact (transpS (fun data => encoded ∈ data)
     (sym (constructor_observation_lookup g md body u v args k (Constructors.ltS_lt _ _ bounded))) present).
 - apply (fstS (Constructors.observed_constructor_family_values _ _ _ _)) in member.
   apply (sndS (constructor_observations_source_values g md body u v args x informative enough)).
   destruct member as [_ [k [bounded [encoded [present equal]]]]].
   exists k. split; [exact bounded|]. exists encoded. split; [|exact equal].
   exact (transpS (fun data => encoded ∈ data)
     (constructor_observation_lookup g md body u v args k (Constructors.ltS_lt _ _ bounded)) present).
Qed.
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body)
 copy (origin : generic_copy_origin Σ owner md copy).
Definition generic_constructor_arguments g v E := map (interp g v E) copy.(nncopy_arguments).
Definition generic_constructor_index g v E :=
 constructor_observation_index g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments g v E).
Lemma generic_constructor_arguments_enough g v E :
 (gco_block _ _ _ _ origin).(ind_npars) <= #|generic_constructor_arguments g v E|.
Proof. unfold generic_constructor_arguments. rw length_map. exact (gco_enough _ _ _ _ origin). Qed.
Theorem generic_constructor_source_values g v E x :
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 x ∈ ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments g v E) ↔
 exS nat (fun k => Constructors.ltS k #|(gco_body _ _ _ _ origin).(ind_ctors)| ∧
   (∃ encoded ∈ dnth k (generic_constructor_index g v E), x ≡ ⟨tag k;encoded⟩)).
Proof.
 intro informative. split; intro member.
 - apply (fstS (constructor_observations_source_values g _ _ _ _ _ _ informative
     (generic_constructor_arguments_enough g v E))) in member.
   destruct member as [k [bounded [encoded [present equal]]]].
   exists k. split; [exact bounded|]. exists encoded. split; [|exact equal].
   exact (transpS (fun data => encoded ∈ data)
     (sym (constructor_observation_lookup g _ _ _ _ _ k (Constructors.ltS_lt _ _ bounded))) present).
 - apply (sndS (constructor_observations_source_values g _ _ _ _ _ _ informative
     (generic_constructor_arguments_enough g v E))).
   destruct member as [k [bounded [encoded [present equal]]]].
   exists k. split; [exact bounded|]. exists encoded. split; [|exact equal].
   exact (transpS (fun data => encoded ∈ data)
     (constructor_observation_lookup g _ _ _ _ _ k (Constructors.ltS_lt _ _ bounded)) present).
Qed.
(** Once field observations are known to grow, the source constructor
    interpretation grows as well. Proving growth from positivity remains a
    separate step of the recursive encoding. *)
Theorem generic_constructor_source_mono g v E g' v' E' :
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 (forall k, k < #|(gco_body _ _ _ _ origin).(ind_ctors)| ->
   dnth k (generic_constructor_index g v E) ⊂ dnth k (generic_constructor_index g' v' E')) ->
 ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments g v E) ⊂
 ind_sem g' (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v' (generic_constructor_arguments g' v' E').
Proof.
 intros informative included x member.
 apply (fstS (generic_constructor_source_values g v E x informative)) in member.
 apply (sndS (generic_constructor_source_values g' v' E' x informative)).
 destruct member as [k [bounded [encoded [present equal]]]].
 exists k. split; [exact bounded|]. exists encoded. split; [|exact equal].
 exact (included k (Constructors.ltS_lt _ _ bounded) _ present).
Qed.
Theorem generic_constructor_source_factorization g v E g' v' E' :
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 generic_constructor_index g v E ≡ generic_constructor_index g' v' E' ->
 ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments g v E) ≡
 ind_sem g' (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v' (generic_constructor_arguments g' v' E').
Proof.
 intros informative same. apply ZFext.
 - apply generic_constructor_source_mono; [exact informative|].
   intros k _ x member. exact (transpS (fun data => x ∈ dnth k data) same member).
 - apply generic_constructor_source_mono; [exact informative|].
   intros k _ x member. exact (transpS (fun data => x ∈ dnth k data) (sym same) member).
Qed.
Theorem generic_constructor_auxiliary_realization g v E n :
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 Constructors.observed_constructor_index_valid #|(gco_body _ _ _ _ origin).(ind_ctors)| n
   (generic_constructor_index g v E) ->
 ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments g v E) ≡
 Constructors.observed_constructor_family #|(gco_body _ _ _ _ origin).(ind_ctors)| n
   (generic_constructor_index g v E).
Proof.
 intros informative valid. apply constructor_observation_auxiliary_realization; try assumption.
 apply generic_constructor_arguments_enough.
Qed.
(** Case selection uses exactly the source constructor tag. *)
Theorem generic_constructor_source_case g v E branches value :
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 #|branches| = #|(gco_body _ _ _ _ origin).(ind_ctors)| ->
 value ∈ ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments g v E) ->
 exS nat (fun k => Constructors.ltS k #|(gco_body _ _ _ _ origin).(ind_ctors)| ∧
   case_sel value branches ≡ nth k branches ∅).
Proof.
 intros informative count member.
 apply (fstS (generic_constructor_source_values g v E value informative)) in member.
 destruct member as [k [bounded [encoded [present same]]]].
 exists k. split; [exact bounded|].
 refine (transpS (fun value => case_sel value branches ≡ nth k branches ∅) (sym same) _).
 apply case_sel_ctor. rw count. exact (Constructors.ltS_lt _ _ bounded).
Qed.
(** The dependent branch result is transported along the unchanged encoding. *)
Theorem generic_constructor_source_elimination g v E n (B : ZFSet -> ZFSet) branch :
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 Constructors.observed_constructor_index_valid #|(gco_body _ _ _ _ origin).(ind_ctors)| n
   (generic_constructor_index g v E) ->
 (forall k encoded, k < #|(gco_body _ _ _ _ origin).(ind_ctors)| ->
   encoded ∈ dnth k (generic_constructor_index g v E) -> branch k encoded ∈ B ⟨tag k;encoded⟩) ->
 forall value, value ∈ ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments g v E) ->
 exS nat (fun k => Constructors.ltS k #|(gco_body _ _ _ _ origin).(ind_ctors)| ∧
   branch k (psnd value) ∈ B value).
Proof.
 intros informative valid step value member.
 apply (Constructors.observed_constructor_elimination
   #|(gco_body _ _ _ _ origin).(ind_ctors)| n (generic_constructor_index g v E) B branch step value).
 exact (transpS (fun family => value ∈ family)
   (generic_constructor_auxiliary_realization g v E n informative valid) member).
Qed.
Theorem generic_constructor_index_bounded v E :
 env_model Σ.1 ->
 satisfies (subst_instance_valuation copy.(nncopy_instance) v)
   (global_ext_constraints (Σ.1,(gco_block _ _ _ _ origin).(ind_universes))) ->
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 tsat (genv_of Σ.1.(declarations)) (subst_instance_valuation copy.(nncopy_instance) v)
   (ptel (gco_block _ _ _ _ origin)) junk
   (firstn (gco_block _ _ _ _ origin).(ind_npars)
     (generic_constructor_arguments (genv_of Σ.1.(declarations)) v E)) ->
 Constructors.observed_constructor_index_valid #|(gco_body _ _ _ _ origin).(ind_ctors)|
   (lvl (subst_instance_valuation copy.(nncopy_instance) v) (gco_body _ _ _ _ origin).(ind_sort))
   (generic_constructor_index (genv_of Σ.1.(declarations)) v E).
Proof.
 intros modeled universes informative parameters k bounded.
 unfold generic_constructor_index.
 eapply modeled_constructor_observation_lookup_small; try eassumption.
 - exact (gco_declared _ _ _ _ origin).
 - assert (count : #|firstn (gco_block _ _ _ _ origin).(ind_npars)
       (generic_constructor_arguments (genv_of Σ.1.(declarations)) v E)| =
       (gco_block _ _ _ _ origin).(ind_npars)).
   { apply firstn_length_le. apply generic_constructor_arguments_enough. }
   rw count. exact (gco_parameters _ _ _ _ origin).
Qed.
Theorem generic_constructor_source_small v E :
 env_model Σ.1 ->
 satisfies (subst_instance_valuation copy.(nncopy_instance) v)
   (global_ext_constraints (Σ.1,(gco_block _ _ _ _ origin).(ind_universes))) ->
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 tsat (genv_of Σ.1.(declarations)) (subst_instance_valuation copy.(nncopy_instance) v)
   (ptel (gco_block _ _ _ _ origin)) junk
   (firstn (gco_block _ _ _ _ origin).(ind_npars)
     (generic_constructor_arguments (genv_of Σ.1.(declarations)) v E)) ->
 ind_sem (genv_of Σ.1.(declarations)) (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments (genv_of Σ.1.(declarations)) v E) ∈
   𝕍 (lvl (subst_instance_valuation copy.(nncopy_instance) v) (gco_body _ _ _ _ origin).(ind_sort)).
Proof.
 intros modeled universes informative parameters.
 pose proof (generic_constructor_index_bounded v E modeled universes informative parameters) as valid.
 exact (transpS (fun family => family ∈ 𝕍 (lvl (subst_instance_valuation copy.(nncopy_instance) v)
   (gco_body _ _ _ _ origin).(ind_sort)))
   (sym (generic_constructor_auxiliary_realization _ v E _ informative valid))
   (Constructors.observed_constructor_family_small _ _ _ valid)).
Qed.
End Source.
(** The compiler pass supplies one such descriptor per numbered copy. *)
Section CompiledSource.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body)
 copy (observation : generic_source_observation Σ owner md copy).
Let origin := gso_origin _ _ _ _ observation.
Definition compiled_constructor_index g v E := generic_constructor_index Σ owner md copy origin g v E.
Theorem compiled_constructor_source_values g v E x :
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 x ∈ ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments copy g v E) ↔
 exS nat (fun k => Constructors.ltS k (gso_constructor_count _ _ _ _ observation) ∧
   (∃ encoded ∈ dnth k (compiled_constructor_index g v E), x ≡ ⟨tag k;encoded⟩)).
Proof.
 intro informative. unfold compiled_constructor_index.
 rw (gso_count_source _ _ _ _ observation).
 exact (generic_constructor_source_values Σ owner md copy origin g v E x informative).
Qed.
Theorem compiled_constructor_auxiliary_realization g v E n :
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 Constructors.observed_constructor_index_valid (gso_constructor_count _ _ _ _ observation) n
   (compiled_constructor_index g v E) ->
 ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments copy g v E) ≡
 Constructors.observed_constructor_family (gso_constructor_count _ _ _ _ observation) n
   (compiled_constructor_index g v E).
Proof.
 intros informative valid. unfold compiled_constructor_index in *.
 rw (gso_count_source _ _ _ _ observation) in valid |- *.
 exact (generic_constructor_auxiliary_realization Σ owner md copy origin g v E n informative valid).
Qed.
Theorem compiled_constructor_index_bounded v E :
 env_model Σ.1 ->
 satisfies (subst_instance_valuation copy.(nncopy_instance) v)
   (global_ext_constraints (Σ.1,(gco_block _ _ _ _ origin).(ind_universes))) ->
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 tsat (genv_of Σ.1.(declarations)) (subst_instance_valuation copy.(nncopy_instance) v)
   (ptel (gco_block _ _ _ _ origin)) junk
   (firstn (gco_block _ _ _ _ origin).(ind_npars)
     (generic_constructor_arguments copy (genv_of Σ.1.(declarations)) v E)) ->
 Constructors.observed_constructor_index_valid (gso_constructor_count _ _ _ _ observation)
   (lvl (subst_instance_valuation copy.(nncopy_instance) v) (gco_body _ _ _ _ origin).(ind_sort))
   (compiled_constructor_index (genv_of Σ.1.(declarations)) v E).
Proof.
 intros modeled universes informative parameters. unfold compiled_constructor_index.
 rw (gso_count_source _ _ _ _ observation).
 exact (generic_constructor_index_bounded Σ owner md copy origin v E modeled universes informative parameters).
Qed.
(** The source prefix determines the observations whenever the actual
    parameter values agree, even if the two ambient interpretations differ. *)
Theorem compiled_constructor_index_prefix_agreement g1 g2 v E1 E2 :
 env_model Σ.1 ->
 genv_agree (declared_name Σ.1) (genv_of Σ.1.(declarations)) g1 ->
 genv_agree (declared_name Σ.1) (genv_of Σ.1.(declarations)) g2 ->
 generic_constructor_arguments copy g1 v E1 ≡ generic_constructor_arguments copy g2 v E2 ->
 compiled_constructor_index g1 v E1 ≡ compiled_constructor_index g2 v E2.
Proof.
 intros modeled first second arguments.
 pose proof (ind_agree_closed _ _ _ (subst_instance_valuation copy.(nncopy_instance) v)
   (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   (genv_agree_trans _ _ _ _ (genv_agree_sym _ _ _ first) second)
   (em_closed _ modeled _ _ _ (gco_declared _ _ _ _ origin))) as agreement.
 unfold compiled_constructor_index, generic_constructor_index.
 refine (trans (constructor_observation_index_agree _ _ _ _ _ _ _ _ _ agreement) _).
 exact (fequal (constructor_observation_index g2 (gco_block _ _ _ _ origin)
   (gco_body _ _ _ _ origin) copy.(nncopy_instance) v) arguments).
Qed.
(** Completed empty blocks are covered by [ind_informative], as are blocks
    with constructors. Unfinished arities require a separate interpretation. *)
Theorem compiled_modeled_informative_source_realization {gcc : GuardCheckerCorrect} v E :
 wf Σ -> env_model Σ.1 ->
 consistent_instance_ext Σ (gco_block _ _ _ _ origin).(ind_universes) copy.(nncopy_instance) ->
 satisfies v (global_ext_constraints Σ) ->
 pars_fit (genv_of Σ.1.(declarations)) (gco_block _ _ _ _ origin)
   (subst_instance_valuation copy.(nncopy_instance) v)
   (generic_constructor_arguments copy (genv_of Σ.1.(declarations)) v E) ->
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 ind_informative (gco_body _ _ _ _ origin) ->
 (genv_of Σ.1.(declarations)).(g_ind) copy.(nncopy_ind) copy.(nncopy_instance) v
   (generic_constructor_arguments copy (genv_of Σ.1.(declarations)) v E) ≡
 Constructors.observed_constructor_family (gso_constructor_count _ _ _ _ observation)
   (lvl (subst_instance_valuation copy.(nncopy_instance) v) (gco_body _ _ _ _ origin).(ind_sort))
   (compiled_constructor_index (genv_of Σ.1.(declarations)) v E).
Proof.
 intros wfΣ modeled instance universes parameters sort_info informative.
 pose proof (gco_declared _ _ _ _ origin) as declared.
 assert (instance_universes : satisfies (subst_instance_valuation copy.(nncopy_instance) v)
   (global_ext_constraints (Σ.1,(gco_block _ _ _ _ origin).(ind_universes)))).
 { pose proof (em_udecl Σ.1 modeled copy.(nncopy_ind).(inductive_mind)
     _ (declared_inductive_minductive' declared)) as hud.
   eapply satisfies_subst_instance; [|exact universes].
   eapply (@consistent_instance_valid_constraints (@pcuic_positivity_criterion cf gc) (@PCUICWeakeningEnvTyp.comparison_positivity_stable cf gc gcc) cf gc Σ.1); [|exact instance].
   split; [exact wfΣ|].
   destruct (gco_block _ _ _ _ origin).(ind_universes) as [|ctx];
     [intros x hx; cbn in hx; ucsets|].
   now apply on_udecl_on_udecl_prop. }
 pose proof (compiled_constructor_index_bounded v E modeled instance_universes sort_info (sndS parameters)) as valid.
 destruct (em_ind Σ.1 modeled Σ.2 copy.(nncopy_ind) _ _ copy.(nncopy_instance) v _
   declared informative instance universes parameters) as [source].
 exact (trans source (compiled_constructor_auxiliary_realization _ v E _ sort_info valid)).
Qed.
Corollary compiled_modeled_source_realization {gcc : GuardCheckerCorrect} v E :
 wf Σ -> env_model Σ.1 ->
 consistent_instance_ext Σ (gco_block _ _ _ _ origin).(ind_universes) copy.(nncopy_instance) ->
 satisfies v (global_ext_constraints Σ) ->
 pars_fit (genv_of Σ.1.(declarations)) (gco_block _ _ _ _ origin)
   (subst_instance_valuation copy.(nncopy_instance) v)
   (generic_constructor_arguments copy (genv_of Σ.1.(declarations)) v E) ->
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 0 < gso_constructor_count _ _ _ _ observation ->
 (genv_of Σ.1.(declarations)).(g_ind) copy.(nncopy_ind) copy.(nncopy_instance) v
   (generic_constructor_arguments copy (genv_of Σ.1.(declarations)) v E) ≡
 Constructors.observed_constructor_family (gso_constructor_count _ _ _ _ observation)
   (lvl (subst_instance_valuation copy.(nncopy_instance) v) (gco_body _ _ _ _ origin).(ind_sort))
   (compiled_constructor_index (genv_of Σ.1.(declarations)) v E).
Proof.
 intros wfΣ modeled instance universes parameters sort_info nonempty.
 apply (compiled_modeled_informative_source_realization v E wfΣ modeled instance universes parameters sort_info).
 left. intro empty. pose proof (gso_count_source _ _ _ _ observation) as count.
 rw empty in count. cbn in count. lia.
Qed.

End CompiledSource.
End ModelNestedConstructorObservations.
