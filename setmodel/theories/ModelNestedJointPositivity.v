(* Distributed under the terms of the MIT license. *)
(** Simultaneous positivity for a finite collection of named recursive heads.
    Retained data are scoped over a common prefix; no active head may be
    smuggled into such data merely because it differs from the main owner.
    This relation is semantic input for observed copies, not a completeness
    claim about the owner-relative generic expansion. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelNestedConstructorObservation
 NestedPositivityExpansion NestedGenericActiveRefinement.
Module ModelNestedJointPositivity (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedConstructorObservation.ModelNestedConstructorObservation Z C.
Import L.
Set Default Goal Selector "!".
Section Shapes.
Context (prefix : kername -> bool) (heads : list nesting_head).
Inductive joint_positive : nat -> term -> Type :=
| jp_data k t : wfm prefix k t -> joint_positive k t
| jp_head k ind u args : In (ind,u) heads -> All (wfm prefix k) args ->
    joint_positive k (tInd ind u args)
| jp_product k na sa sb A B : wfm prefix k A -> joint_positive (S k) B ->
    joint_positive k (tProd na sa sb A B)
| jp_let k na s b A B T : joint_positive k (subst [b] 0 B) ->
    joint_positive k (tLetIn na s b A B T).

Lemma joint_positive_mono g g' : genv_agree prefix g g' ->
 (forall ind u, In (ind,u) heads -> forall v args,
   g.(g_ind) ind u v args ⊂ g'.(g_ind) ind u v args) ->
 forall k t, joint_positive k t -> forall v E,
 interp g v E t ⊂ interp g' v E t.
Proof.
 intros agree grows k t checked. induction checked as
 [k t retained|k ind u args active retained|k na sa sb A B retained checked IH|
 k na s b A B T checked IH]; intros v E x member.
 - exact (transpS (fun A => x ∈ A) (interp_genv g g' v k t E prefix retained agree) member).
 - cbn in member |- *. apply (grows ind u active v _).
   refine (transpS (fun args => x ∈ g_ind g ind u v args) _ member).
   apply map_eqS. eapply All_impl; [exact retained|]. intros a scoped. constructor.
   exact (interp_genv g g' v k a E prefix scoped agree).
 - have domain := interp_genv g g' v k A E prefix retained agree.
   cbn in member |- *. destruct (Sort.is_propositional sb).
   + apply ZFincomp in member. destruct member as [one values]. apply ZFincomp. split; [exact one|].
     intros a ha. apply (IH v (scons a E)).
     exact (values a (transpS (fun A => a ∈ A) (sym domain) ha)).
   + apply ZFincomp in member. destruct member as [function values]. apply ZFincomp. split.
     * exact (transpS (fun A => x ∈ A ⇒ 𝕍 _) domain function).
     * intros a ha. have source := transpS (fun A => a ∈ A) (sym domain) ha.
       refine (transpS (fun A => setAppArr A (𝕍 _) x a ∈ _) domain _).
       exact (IH v (scons a E) _ (values a source)).
 - cbn in member |- *.
   refine (transpS (fun A => x ∈ A) (interp_subst0 _ _ _ _ _) _).
   apply (IH v E). exact (transpS (fun A => x ∈ A) (sym (interp_subst0 _ _ _ _ _)) member).
Qed.

(** Dependent constructor fields are compared at the same original values.
    Index equations are separate, candidate-independent guards. *)
Inductive joint_telescope : nat -> context -> Type :=
| jt_nil k : joint_telescope k []
| jt_assumption k na s A rest : joint_positive k A -> joint_telescope (S k) rest ->
    joint_telescope k (vass na s A :: rest)
| jt_definition k na s b A rest : wfm prefix k b -> joint_telescope (S k) rest ->
    joint_telescope k (vdef na s b A :: rest).
Lemma joint_telescope_mono g g' : genv_agree prefix g g' ->
 (forall ind u, In (ind,u) heads -> forall v args,
   g.(g_ind) ind u v args ⊂ g'.(g_ind) ind u v args) ->
 forall k T, joint_telescope k T -> forall v E values,
 tsat g v T E values -> tsat g' v T E values.
Proof.
 intros agree grows k T checked. induction checked as [k|k na s A rest positive tail IH|k na s b A rest retained tail IH]; intros v E values accepted; cbn in accepted |- *.
 - exact accepted.
 - destruct accepted as [head accepted_tail]. split.
   + exact (joint_positive_mono g g' agree grows _ _ positive v E _ head).
   + eapply IH. exact accepted_tail.
 - have same := interp_genv g g' v k b E prefix retained agree.
   eapply IH in accepted.
   refine (transpS (fun E => tsat g' v rest E values) _ accepted).
   exact (fequal (fun value => scons value E) same).
Qed.
(** Unlike interpretation of a function type, constructor observation retains
    the supplied fields and the exact conclusion arguments. *)
Inductive joint_constructor : nat -> term -> Type :=
| jc_result k ind u args : All (wfm prefix k) args ->
    joint_constructor k (tInd ind u args)
| jc_field k na sa sb A B : joint_positive k A -> joint_constructor (S k) B ->
    joint_constructor k (tProd na sa sb A B)
| jc_let k na s b A B T : wfm prefix k b -> joint_constructor (S k) B ->
    joint_constructor k (tLetIn na s b A B T).
Lemma joint_constructor_observation_mono g g' : genv_agree prefix g g' ->
 (forall ind u, In (ind,u) heads -> forall v args,
   g.(g_ind) ind u v args ⊂ g'.(g_ind) ind u v args) ->
 forall k t, joint_constructor k t -> forall v E values result,
 nested_constructor_observation g v E t values result ->
 nested_constructor_observation g' v E t values result.
Proof.
 intros agree grows k t checked. induction checked as
 [k ind u args retained|k na sa sb A B positive tail IH|k na s b A B T retained tail IH];
 intros v E values result accepted; cbn in accepted |- *.
 - destruct accepted as [empty indices]. split; [exact empty|].
   refine (trans _ indices). apply sym. apply map_eqS.
   eapply All_impl; [exact retained|]. intros a scoped. constructor.
   exact (interp_genv g g' v k a E prefix scoped agree).
 - destruct values as [|x values]; [exact accepted|].
   destruct accepted as [member remaining]. split.
   + exact (joint_positive_mono g g' agree grows _ _ positive v E _ member).
   + exact (IH v (scons x E) values result remaining).
 - have same := interp_genv g g' v k b E prefix retained agree.
   have tail_observed := IH v (scons (interp g v E b) E) values result accepted.
   eapply (nested_observation_environment g' v B _ _ values result);
     [apply scons_ext; [exact same|intro i; reflexivity]|exact tail_observed].
Qed.
(** This finite check reconstructs the shape evidence; it is not a new
    acceptance condition. Completeness for arbitrary generated sources must
    be derived from their original container provenance. *)
Fixpoint joint_positive_check k t : bool :=
 if wfm prefix k t then true else
 match t with
 | tInd ind u args => active_headb heads ind u && forallb (wfm prefix k) args
 | tProd _ _ _ A B => wfm prefix k A && joint_positive_check (S k) B
 | _ => false
 end.
Lemma joint_positive_check_sound t : forall k,
 joint_positive_check k t -> joint_positive k t.
Proof.
 induction t; intros depth accepted; cbv beta iota zeta delta [joint_positive_check] in accepted;
 match type of accepted with context [if ?condition then _ else _] => destruct condition eqn:retained end;
 try (apply jp_data; exact retained); try discriminate.
 - apply andb_prop in accepted as [domain body]. apply jp_product; [exact domain|now apply IHt2].
 - apply andb_prop in accepted as [head arguments].
   apply jp_head; [now apply active_headb_spec|now apply forallb_All].
Qed.
Fixpoint joint_constructor_check k t : bool :=
 match t with
 | tInd _ _ args => forallb (wfm prefix k) args
 | tProd _ _ _ A B => joint_positive_check k A && joint_constructor_check (S k) B
 | tLetIn _ _ b _ B _ => wfm prefix k b && joint_constructor_check (S k) B
 | _ => false
 end.
Lemma joint_constructor_check_sound t : forall k,
 joint_constructor_check k t -> joint_constructor k t.
Proof.
 induction t; intros depth accepted; cbn in accepted; try discriminate.
 - apply andb_prop in accepted as [field rest]. apply jc_field.
   + now apply joint_positive_check_sound.
   + now apply IHt2.
 - apply andb_prop in accepted as [body rest]. apply jc_let; [exact body|now apply IHt3].
 - apply jc_result. now apply forallb_All.
Qed.
Lemma joint_sources_check_sound k sources : forallb (joint_constructor_check k) sources ->
 All (joint_constructor k) sources.
Proof.
 intro accepted. apply forallb_All in accepted. eapply All_impl; [exact accepted|].
 intros source checked. now apply joint_constructor_check_sound.
Qed.
Definition joint_observed_values g v E (sources : list term) result x : SProp :=
 exS nat (fun k => exS (list ZFSet) (fun fields =>
   x ≡ ⟨tag k; enc fields⟩ ∧
   match nth_error sources k with
   | Some source => nested_constructor_observation g v E source fields result
   | None => FalseS
   end)).
Lemma joint_observed_values_mono g g' sources k : genv_agree prefix g g' ->
 (forall ind u, In (ind,u) heads -> forall v args,
   g.(g_ind) ind u v args ⊂ g'.(g_ind) ind u v args) ->
 All (joint_constructor k) sources -> forall v E result x,
 joint_observed_values g v E sources result x -> joint_observed_values g' v E sources result x.
Proof.
 intros agree grows checked v E result x [index [fields [value observed]]].
 exists index, fields. split; [exact value|].
 destruct (nth_error sources index) as [source|] eqn:found; [|exact observed].
 eapply joint_constructor_observation_mono; [exact agree|exact grows| |exact observed].
 exact (All_nth_error _ _ _ _ _ checked found).
Qed.
Lemma joint_checked_values_mono g g' sources k : genv_agree prefix g g' ->
 (forall ind u, In (ind,u) heads -> forall v args,
   g.(g_ind) ind u v args ⊂ g'.(g_ind) ind u v args) ->
 forallb (joint_constructor_check k) sources -> forall v E result x,
 joint_observed_values g v E sources result x -> joint_observed_values g' v E sources result x.
Proof.
 intros agree grows computed. apply (joint_observed_values_mono g g' sources k);
 [exact agree|exact grows|now apply joint_sources_check_sound].
Qed.
End Shapes.

(** Use the same field and result-index observations as [ctor_fits]. Parameters
    are already interpreted by [penv], including parameter definitions. *)
Definition joint_constructor_source ind u body cd :=
 it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (tInd ind u cd.(cstr_indices)).
Section ConstructorMembership.
Context (prefix : kername -> bool) (heads : list nesting_head)
 (g g' : genv) (agree : genv_agree prefix g g')
 (grows : forall ind u, In (ind,u) heads -> forall v args,
   g.(g_ind) ind u v args ⊂ g'.(g_ind) ind u v args)
 (md : mutual_inductive_body) (parameters : tclosed prefix 0 (ptel md)).
Lemma joint_constructor_fits_mono body ind u k cd :
 nth_error body.(ind_ctors) k = Some cd ->
 joint_constructor prefix heads #|md.(ind_params)| (joint_constructor_source ind u body cd) ->
 forall v pv indices fields,
 ctor_fits g v md body pv indices k fields ->
 ctor_fits g' v md body pv indices k fields.
Proof.
 intros found positive v pv indices fields fits.
 apply (fstS (nested_observation_ctor_fits g' v md body k cd ind u pv fields indices found)).
 eapply nested_observation_environment.
 - apply penv_agree. exact (tagree_tclosed prefix g g' v 0 _ agree parameters).
 - eapply joint_constructor_observation_mono; [exact agree|exact grows|exact positive|].
   exact (sndS (nested_observation_ctor_fits g v md body k cd ind u pv fields indices found) fits).
Qed.
Theorem joint_ind_sem_mono body ind u :
 All (fun cd => joint_constructor prefix heads #|md.(ind_params)|
   (joint_constructor_source ind u body cd)) body.(ind_ctors) ->
 forall v args, ind_sem_v g md body v args ⊂ ind_sem_v g' md body v args.
Proof.
 intros constructors v args x member. apply in_ind_sem_v in member. apply in_ind_sem_v.
 destruct member as [k [fields [value fits]]]. exists k, fields. split; [exact value|].
 destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found.
 - eapply joint_constructor_fits_mono; [exact found| |exact fits].
   exact (All_nth_error _ _ _ _ _ constructors found).
 - unfold ctor_fits in fits. rw found in fits. destruct fits.
Qed.
End ConstructorMembership.

(** In a compiled mutual block all recursive heads share the target name.
    A source-shape certificate now discharges the actual block operator's
    monotonicity premise, without a separate plain-positivity premise. *)
Theorem joint_block_monotone g0 kn md heads
 (parameters : tclosed (fun c => negb (kn == c)) 0 (ptel md))
 (constructors : forall j body, nth_error md.(ind_bodies) j = Some body ->
   All (fun cd => joint_constructor (fun c => negb (kn == c)) heads #|md.(ind_params)|
     (joint_constructor_source (mkInd kn j) (abstract_ind_instance md) body cd)) body.(ind_ctors)) :
 forall R S, vfam_le R S -> vfam_le (blockΨ g0 kn md R) (blockΨ g0 kn md S).
Proof.
 intros R S below w j args x. unfold blockΨ.
 destruct (nth_error md.(ind_bodies) j) as [body|] eqn:found; [|exact (fun bad => bad)].
 intros [enough [fitted [member projections]]]. split; [exact enough|]. split.
 - eapply tsat_agree; [|intros; reflexivity|exact fitted].
   exact (tagree_tclosed _ _ _ w 0 _ (gV_agree g0 kn md R S) parameters).
 - split; [|exact projections].
   eapply joint_ind_sem_mono; [exact (gV_agree g0 kn md R S)| |exact parameters|
     exact (constructors j body found)|exact member].
   intros ind u _ v actual. cbn. destruct (inductive_mind ind == kn).
   + apply fib_mono. apply below.
   + intros y present. exact present.
Qed.
End ModelNestedJointPositivity.
