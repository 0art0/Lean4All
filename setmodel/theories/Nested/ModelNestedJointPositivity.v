(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.SetModel.Nested.NestedCompositionalOpening.
Require MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering.
Require MetaRocq.SetModel.Nested.NestedNumberedCompilation MetaRocq.SetModel.Nested.NestedCapturePruning.
Require MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedGenericHeadCaptures.
Require MetaRocq.SetModel.Nested.NestedCapturePruning Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Require MetaRocq.SetModel.SetTheory MetaRocq.SetModel.SetLogic.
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

(* ---- run 212: merged from NestedCatalogCompilation.v ---- *)
Module NestedCatalogCompilation.
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedCompositionalOpening MetaRocq.SetModel.Nested.NestedCompositionalOpening.NestedCompositionalShape MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedNumberedCompilation MetaRocq.SetModel.Nested.NestedCapturePruning MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadTranslation MetaRocq.SetModel.Nested.NestedCapturePruning.NestedHeadCaptureSupport MetaRocq.SetModel.Nested.NestedGenericHeadCaptures MetaRocq.SetModel.Nested.NestedGenericHeadCaptures.NestedLexicalHeadBindings.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Definition nullary_numbered_field f := nullary_expanded_field (nested_numbered_field_erase f).
Definition nullary_numbered_constructor c := nullary_expanded_constructor (nested_numbered_constructor_erase c).
Lemma nullary_numbering_field bindings next source numbered :
 nested_field_numbering bindings next source numbered -> nullary_expanded_field source -> nullary_numbered_field numbered.
Proof. intros numbering shape. unfold nullary_numbered_field. now rw (proj1 nested_numbering_erases _ _ _ _ numbering). Qed.
Lemma nullary_numbering_constructor bindings next source numbered :
 nested_constructor_numbering bindings next source numbered -> nullary_expanded_constructor source -> nullary_numbered_constructor numbered.
Proof. intros numbering shape. unfold nullary_numbered_constructor. now rw (proj1 (proj2 nested_numbering_erases) _ _ _ _ numbering). Qed.
Definition nullary_head t := match t with tInd _ _ [] => true | _ => false end.
Fixpoint nullary_constructor t :=
 match t with tProd _ _ _ A B => nullary_head A && nullary_constructor B | _ => nullary_head t end.
Lemma nullary_head_constructor t : nullary_head t -> nullary_constructor t.
Proof. destruct t; cbn; try discriminate; auto. Qed.
Definition empty_head_prefixes (bindings : nested_head_bindings) := forallb (fun entry => entry.2.(nht_prefix) == []) bindings.
Lemma empty_head_lookup bindings ind u target : empty_head_prefixes bindings ->
 nested_head_lookup bindings ind u = Some target -> target.(nht_prefix) = [].
Proof.
 induction bindings as [|[head value] rest IH]; cbn; [discriminate|].
 move=> /andP [first tail]. destruct (eqb (ind,u) head).
 - intro found. inversion found; subst. now apply eqb_eq.
 - now apply IH.
Qed.
Lemma empty_head_prefixes_lift bindings n : empty_head_prefixes bindings -> empty_head_prefixes (nested_lift_head_bindings n bindings).
Proof.
 induction bindings as [|[head value] rest IH]; cbn; [reflexivity|].
 move=> /andP [first tail]. apply eqb_eq in first. cbn in first.
 cbn [nested_lift_head_target]. rw first. cbn. exact (IH tail).
Qed.
Lemma nullary_compile_head bindings ind u : empty_head_prefixes bindings ->
 nullary_head (nested_compile_term bindings (tInd ind u [])).
Proof.
 intro empty. unfold nested_compile_term. cbn [nested_translate_heads]. unfold nested_lift_head_translation.
 destruct (nested_head_lookup bindings ind u) as [target|] eqn:found; cbn; [|reflexivity].
 rw (empty_head_lookup _ _ _ _ empty found). reflexivity.
Qed.
Definition nullary_call_table table := forall id call, nested_call_lookup id table = Some call ->
 ncall_uniform call = 1 /\ ncall_mask call = [].
Lemma nullary_compile_field target u originals table bindings f t :
 nullary_numbered_field f -> empty_head_prefixes bindings -> nullary_call_table table ->
 nested_compile_numbered_field target u originals table bindings f = Some t -> nullary_head t.
Proof.
 destruct f; cbn; try discriminate.
 - intro shape. apply eqb_eq in shape. subst args. intros empty calls emitted. inversion emitted; reflexivity.
 - intro shape. apply eqb_eq in shape. subst args. intros empty calls emitted. inversion emitted; subst. now apply nullary_compile_head.
 - move=> /andP [arity children] empty calls.
   destruct (nested_call_lookup copy table) as [call|] eqn:found; [|discriminate].
   destruct (calls _ _ found) as [uniform mask]. rw uniform mask.
   apply eqb_eq in arity. destruct args as [|arg [|extra args]]; cbn in arity; try discriminate.
   intro emitted. inversion emitted; reflexivity.
Qed.
Lemma nullary_compile_constructor target u originals table c :
 nullary_numbered_constructor c -> nullary_call_table table -> forall bindings result ui t,
 empty_head_prefixes bindings ->
 nested_compile_numbered_constructor target u originals table bindings result ui c = Some t -> nullary_constructor t.
Proof.
 induction c as [args|na sA sB A B IH]; cbn.
 - intro shape. apply eqb_eq in shape. subst args. intros calls bindings result ui t empty emitted.
   inversion emitted; subst. apply nullary_head_constructor. now apply nullary_compile_head.
 - move=> /andP [field rest] calls bindings result ui t empty.
   destruct (nested_compile_numbered_field target u originals table bindings A) as [a|] eqn:field_emitted; [|discriminate].
   destruct (nested_compile_numbered_constructor target u originals table (nested_lift_head_bindings 1 bindings) result ui B) as [b|] eqn:rest_emitted; [|discriminate].
   intro emitted. inversion emitted; subst. cbn. apply andb_true_intro. split.
   + eapply nullary_compile_field; eassumption.
   + eapply IH; [exact rest|exact calls|now apply empty_head_prefixes_lift|exact rest_emitted].
Qed.

Lemma nullary_compile_constructors target u originals table cs :
 forallb nullary_numbered_constructor cs -> nullary_call_table table -> forall bindings result ui output,
 empty_head_prefixes bindings ->
 nested_compile_numbered_constructors target u originals table bindings result ui cs = Some output ->
 forallb nullary_constructor output.
Proof.
 induction cs as [|c cs IH]; cbn.
 - intros shape calls bindings result ui output empty emitted. inversion emitted; reflexivity.
 - move=> /andP [first rest] calls bindings result ui output empty.
   destruct (nested_compile_numbered_constructor target u originals table bindings result ui c) as [a|] eqn:first_emitted; [|discriminate].
   destruct (nested_compile_numbered_constructors target u originals table bindings result ui cs) as [others|] eqn:rest_emitted; [|discriminate].
   intro emitted. inversion emitted; subst. cbn. apply andb_true_intro. split.
   + eapply nullary_compile_constructor; eassumption.
   + eapply IH; eassumption.
Qed.

Definition nullary_copy_shape (entry : nat * nested_numbered_copy) :=
 forallb nullary_numbered_constructor entry.2.(nncopy_constructors).
Fixpoint nullary_field_inventory f (shape : nullary_numbered_field f) {struct f} :
 forallb nullary_copy_shape (nested_numbered_field_copies f)
with nullary_constructor_inventory c (shape : nullary_numbered_constructor c) {struct c} :
 forallb nullary_copy_shape (nested_numbered_constructor_copies c).
Proof.
 - destruct f; cbn in shape |- *; try discriminate; try reflexivity.
   move/andP: shape=> [arity children]. rw forallb_map in children.
   apply andb_true_intro. split; [exact children|].
   induction constructors as [|c cs IH]; cbn in *; [reflexivity|].
   move/andP: children=> [first rest]. rw forallb_app.
   apply andb_true_intro. split; [now apply nullary_constructor_inventory|now apply IH].
 - destruct c; cbn in shape |- *; [reflexivity|].
   move/andP: shape=> [field rest]. rw forallb_app. apply andb_true_intro. split.
   + now apply nullary_field_inventory.
   + now apply nullary_constructor_inventory.
Defined.
Definition nullary_copy_calls entries : nested_call_table :=
 map (fun entry : nat * nested_numbered_copy => (entry.1,{|ncall_uniform:=1;ncall_mask:=[]|})) entries.
Lemma nullary_copy_calls_valid entries : nullary_call_table (nullary_copy_calls entries).
Proof.
 induction entries as [|[key value] entries IH]; intros id call; cbn; [discriminate|].
 destruct (Nat.eqb id key); [intro found; inversion found; auto|apply IH].
Qed.
Lemma empty_copy_bindings target u entries : empty_head_prefixes
 (map (fun entry : nat * nested_numbered_copy => ((entry.2.(nncopy_marker),entry.2.(nncopy_instance)),
   {|nht_inductive:=mkInd target entry.1;nht_instance:=u;nht_prefix:=[]|})) entries).
Proof. induction entries; cbn; [reflexivity|exact IHentries]. Qed.
Definition nullary_compiled_sources (outputs : list (option (list term))) :=
 flat_map (fun output => match output with Some sources => sources | None => [] end) outputs.
Lemma nullary_compiled_sources_shape outputs :
 forallb (fun output => match output with Some sources => forallb nullary_constructor sources | None => false end) outputs ->
 forallb nullary_constructor (nullary_compiled_sources outputs).
Proof.
 induction outputs as [|[sources|] outputs IH]; cbn; [reflexivity| |discriminate].
 move=> /andP [first rest]. rw forallb_app first (IH rest). reflexivity.
Qed.
End NestedCatalogCompilation.

(* ---- run 212: merged from ModelNestedCatalogCompilation.v ---- *)
Module ModelNestedCatalogCompilation.
(** Derive joint covariance from the catalog's structural compilation theorem,
    without asking a second positivity checker to certify emitted syntax. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetTheory MetaRocq.SetModel.SetLogic ModelNestedJointPositivity.NestedCatalogCompilation MetaRocq.SetModel.Nested.NestedCompositionalOpening MetaRocq.SetModel.Nested.NestedCompositionalOpening.NestedCompositionalShape MetaRocq.SetModel.Nested.NestedExpansionNumbering MetaRocq.SetModel.Nested.NestedNumberedCompilation.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Definition nullary_head_references t := match t with tInd ind u _ => [(ind,u)] | _ => [] end.
Fixpoint nullary_constructor_references t :=
 match t with tProd _ _ _ A B => nullary_head_references A ++ nullary_constructor_references B | _ => [] end.
Definition nullary_source_references sources := flat_map nullary_constructor_references sources.
Lemma nullary_references_telescope Γ : forall s t t', nullary_constructor_references t = nullary_constructor_references t' ->
 nullary_constructor_references (it_mkProd_or_LetIn Γ s t) = nullary_constructor_references (it_mkProd_or_LetIn Γ s t').
Proof.
 induction Γ as [|[na body A sa] Γ IH]; intros s t t' same; [exact same|].
 change (nullary_constructor_references (it_mkProd_or_LetIn Γ
   (sort_of_prod_or_LetIn {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=sa|} s)
   (mkProd_or_LetIn {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=sa|} s t)) =
   nullary_constructor_references (it_mkProd_or_LetIn Γ
   (sort_of_prod_or_LetIn {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=sa|} s)
   (mkProd_or_LetIn {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=sa|} s t'))).
 apply IH. destruct body; cbn; [reflexivity|now rw same].
Qed.
Definition nullary_body_references body := flat_map (fun cd =>
 nullary_constructor_references (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (tRel 0))) body.(ind_ctors).
Definition nullary_block_references md := flat_map nullary_body_references md.(ind_bodies).
Lemma members_All {A} {P : A -> Type} (xs : list A) : (forall x, In x xs -> P x) -> All P xs.
Proof. induction xs as [|x xs IH]; intro covered; constructor; [apply covered; now left|apply IH; intros y inside; apply covered; now right]. Qed.
Module ModelNestedCatalogCompilation (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedJointPositivity Z C.
Import L.
Lemma nullary_head_joint prefix heads t : nullary_head t -> incl (nullary_head_references t) heads ->
 forall k, joint_positive prefix heads k t.
Proof.
 destruct t; cbn; try discriminate. destruct args; [|discriminate].
 intros shape covered k. apply jp_head; [apply covered; now left|constructor].
Qed.
Lemma nullary_constructor_joint prefix heads t : nullary_constructor t ->
 incl (nullary_constructor_references t) heads -> forall k, joint_constructor prefix heads k t.
Proof.
 induction t; cbn; try discriminate.
 - move=> /andP [field rest] covered k. apply jc_field.
   + apply nullary_head_joint; [exact field|]. intros h inside. apply covered. apply in_or_app. now left.
   + apply IHt2; [exact rest|]. intros h inside. apply covered. apply in_or_app. now right.
 - destruct args; [|discriminate]. intros shape covered k. apply jc_result. constructor.
Qed.
Lemma nullary_sources_joint prefix sources k : forallb nullary_constructor sources ->
 All (joint_constructor prefix (nullary_source_references sources) k) sources.
Proof.
 intro shapes.
 assert (build : forall remaining, (forall source, In source remaining -> joint_constructor prefix (nullary_source_references sources) k source) ->
   All (joint_constructor prefix (nullary_source_references sources) k) remaining).
 { induction remaining as [|source rest IH]; intro covered; constructor.
   - apply covered. now left.
   - apply IH. intros t inside. apply covered. now right. }
 apply build. intros source inside. apply nullary_constructor_joint.
 - exact ((proj1 (forallb_forall _ _) shapes) source inside).
 - intros head member. unfold nullary_source_references. apply in_flat_map. exists source. now split.
Qed.
Theorem nullary_sources_covariant prefix sources g g' :
 forallb nullary_constructor sources -> genv_agree prefix g g' ->
 (forall ind u, In (ind,u) (nullary_source_references sources) -> forall v args,
    g.(g_ind) ind u v args ⊂ g'.(g_ind) ind u v args) ->
 forall v E result x, joint_observed_values g v E sources result x -> joint_observed_values g' v E sources result x.
Proof.
 intros shapes agree growth. apply (joint_observed_values_mono prefix (nullary_source_references sources) g g' sources 0);
 [exact agree|exact growth|now apply nullary_sources_joint].
Qed.
Theorem numbered_nullary_constructor_joint prefix target u originals table bindings numbering_bindings next source numbered result ui emitted k :
 nested_constructor_numbering numbering_bindings next source numbered -> nullary_expanded_constructor source ->
 empty_head_prefixes bindings -> nullary_call_table table ->
 nested_compile_numbered_constructor target u originals table bindings result ui numbered = Some emitted ->
 joint_constructor prefix (nullary_constructor_references emitted) k emitted.
Proof.
 intros numbering shape empty calls compilation. apply nullary_constructor_joint; [|intros x inside; exact inside].
 eapply nullary_compile_constructor; [eapply nullary_numbering_constructor; eassumption|exact calls|exact empty|exact compilation].
Qed.
Theorem numbered_nullary_observations_covariant prefix target u originals table bindings numbering_bindings next source numbered result ui emitted g g' :
 nested_constructor_numbering numbering_bindings next source numbered -> nullary_expanded_constructor source ->
 empty_head_prefixes bindings -> nullary_call_table table ->
 nested_compile_numbered_constructor target u originals table bindings result ui numbered = Some emitted ->
 genv_agree prefix g g' ->
 (forall ind v, In (ind,v) (nullary_constructor_references emitted) -> forall w args,
    g.(g_ind) ind v w args ⊂ g'.(g_ind) ind v w args) ->
 forall w E values indices, nested_constructor_observation g w E emitted values indices ->
 nested_constructor_observation g' w E emitted values indices.
Proof.
 intros numbering shape empty calls compilation agree growth.
 eapply (joint_constructor_observation_mono prefix (nullary_constructor_references emitted) g g' agree growth 0 emitted).
 eapply numbered_nullary_constructor_joint; eassumption.
Qed.
Theorem nullary_block_operator_monotone g0 kn md
 (parameters : tclosed (fun c => negb (kn == c)) 0 (ptel md))
 (shapes : forall j body, nth_error md.(ind_bodies) j = Some body ->
   forallb (fun cd => nullary_constructor (joint_constructor_source (mkInd kn j) (abstract_ind_instance md) body cd)) body.(ind_ctors)) :
 forall R S, vfam_le R S -> vfam_le (blockΨ g0 kn md R) (blockΨ g0 kn md S).
Proof.
 apply (joint_block_monotone g0 kn md (nullary_block_references md) parameters).
 intros j body found. apply members_All. intros cd inside. apply nullary_constructor_joint.
 - exact ((proj1 (forallb_forall _ _) (shapes j body found)) cd inside).
 - intros head present. unfold nullary_block_references. apply in_flat_map. exists body. split.
   + now apply (nth_error_In _ j).
   + unfold nullary_body_references. apply in_flat_map. exists cd. split; [exact inside|].
     unfold joint_constructor_source in present.
     rw (nullary_references_telescope cd.(cstr_args) body.(ind_sort)
       (tInd (mkInd kn j) (abstract_ind_instance md) cd.(cstr_indices)) (tRel 0) eq_refl) in present.
     exact present.
Qed.
End ModelNestedCatalogCompilation.
End ModelNestedCatalogCompilation.
