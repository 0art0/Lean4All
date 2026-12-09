(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICCtxInst MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.SetModel.Nested.NestedFamilyArity.
Require MetaRocq.SetModel.Nested.NestedCompiledConclusion MetaRocq.SetModel.Nested.NestedCompiledArity.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
(** Turn emitted product spines into constructor records. Captures are explicit
    constructor arguments and indices here; there are no shared block parameters.
    Stored product sorts are recomputed. Typing and interpretation preservation
    of that reannotation are separate obligations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCompiledArity NestedCompiledConclusion
 NestedNumberedCompilation NestedGenericCopyCaptures.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Fixpoint nested_spine_fields (t : term) : context :=
 match t with
 | tProd na sA _ A B => nested_spine_fields B ++ [vass na sA A]
 | _ => []
 end.
Definition nested_spine_canonical s t :=
 it_mkProd_or_LetIn (nested_spine_fields t) s (nested_spine_conclusion t).
Fixpoint nested_spine_annotations s t : Prop :=
 match t with
 | tProd _ _ sB _ B =>
     sB = it_sort_of_prod (nested_spine_fields B) s /\ nested_spine_annotations s B
 | _ => True
 end.
Lemma nested_spine_fields_assumptions t : All (fun d => d.(decl_body) = None) (nested_spine_fields t).
Proof.
 induction t using term_forall_list_ind; cbn; try constructor.
 apply All_app_inv; [assumption|repeat constructor].
Qed.
Lemma nested_spine_field_count ind u prefix t : nested_result_spine ind u prefix t ->
 context_assumptions (nested_spine_fields t) = nested_telescope_arity t.
Proof. induction 1; cbn; [reflexivity|]. rw context_assumptions_app IHX. cbn. lia. Qed.
Lemma nested_spine_canonical_agrees ind u prefix t s :
 nested_result_spine ind u prefix t -> nested_spine_annotations s t -> nested_spine_canonical s t = t.
Proof.
 intro spine. induction spine; cbn [nested_spine_annotations]; intro annotations.
 - reflexivity.
 - destruct annotations as [sorts rest]. unfold nested_spine_canonical in *.
   cbn [nested_spine_fields nested_spine_conclusion]. rw it_mkProd_or_LetIn_app.
   cbn. rw (IHspine rest) -sorts. reflexivity.
Qed.
Record nested_recorded_constructor := {
 nrecord_family : inductive;
 nrecord_instance : Instance.t;
 nrecord_body : constructor_body
}.
Definition nested_record_constructor name captures s t : option nested_recorded_constructor :=
 match nested_spine_conclusion t with
 | tInd ind u args =>
   let fields := nested_spine_fields t ++ captures in
   Some {| nrecord_family := ind; nrecord_instance := u;
     nrecord_body := {| cstr_name := name; cstr_args := fields; cstr_indices := args;
       cstr_arity := context_assumptions fields;
       cstr_type := it_mkProd_or_LetIn fields s (tInd ind u args) |} |}
 | _ => None
 end.
Lemma nested_record_constructor_total ind u prefix t name captures s : nested_result_spine ind u prefix t ->
 isSome (nested_record_constructor name captures s t).
Proof.
 intro spine. destruct (nested_result_spine_conclusion _ _ _ _ spine) as [args conclusion].
 unfold nested_record_constructor. rw conclusion. reflexivity.
Qed.
Lemma nested_record_constructor_shape name captures s t output :
 nested_record_constructor name captures s t = Some output ->
 (nrecord_body output).(cstr_name) = name /\
 (nrecord_body output).(cstr_args) = nested_spine_fields t ++ captures /\
 (nrecord_body output).(cstr_arity) = context_assumptions (nrecord_body output).(cstr_args) /\
 (nrecord_body output).(cstr_type) =
   it_mkProd_or_LetIn (nrecord_body output).(cstr_args) s
     (tInd output.(nrecord_family) output.(nrecord_instance) (nrecord_body output).(cstr_indices)).
Proof.
 unfold nested_record_constructor. destruct (nested_spine_conclusion t); try discriminate.
 inversion 1; subst. repeat split; reflexivity.
Qed.
Lemma nested_record_constructor_family ind u prefix t name captures s output :
 nested_result_spine ind u prefix t -> nested_record_constructor name captures s t = Some output ->
 output.(nrecord_family) = ind /\ output.(nrecord_instance) = u.
Proof.
 intro spine. destruct (nested_result_spine_conclusion _ _ _ _ spine) as [args conclusion].
 unfold nested_record_constructor. rw conclusion. inversion 1; subst. split; reflexivity.
Qed.
Lemma nested_record_constructor_unchanged ind u prefix t name captures s output :
 nested_result_spine ind u prefix t -> nested_spine_annotations s t ->
 nested_record_constructor name captures s t = Some output ->
 (nrecord_body output).(cstr_type) =
 it_mkProd_or_LetIn captures (it_sort_of_prod (nested_spine_fields t) s) t.
Proof.
 intros spine annotations recorded.
 pose proof (nested_spine_canonical_agrees _ _ _ _ _ spine annotations) as canonical.
 unfold nested_record_constructor in recorded.
 destruct (nested_spine_conclusion t) eqn:conclusion; try discriminate.
 inversion recorded; subst. cbn. rw it_mkProd_or_LetIn_app.
 unfold nested_spine_canonical in canonical. rw conclusion in canonical. now rw canonical.
Qed.
Lemma nested_record_constructor_reconstruction name captures s t output kn md result :
 nested_record_constructor name captures s t = Some output ->
 md.(ind_params) = [] -> output.(nrecord_family) = mkInd kn result ->
 output.(nrecord_instance) = abstract_ind_instance md ->
 (nrecord_body output).(cstr_type) =
 it_mkProd_or_LetIn (nrecord_body output).(cstr_args) s (cstr_concl kn md result (nrecord_body output)).
Proof.
 intros recorded parameters family instance.
 destruct (nested_record_constructor_shape _ _ _ _ _ recorded) as [_ [_ [_ shape]]].
 rw shape family instance. unfold cstr_concl. rw parameters. reflexivity.
Qed.

Fixpoint nested_record_constructors captures s (sources : list constructor_body) ts :=
 match sources,ts with
 | [],[] => Some []
 | source::sources,t::ts =>
   match nested_record_constructor source.(cstr_name) captures s t,
     nested_record_constructors captures s sources ts with
   | Some first,Some rest => Some (first::rest)
   | _,_ => None
   end
 | _,_ => None
 end.
Lemma nested_record_constructors_total ind u prefix captures s sources ts :
 #|sources| = #|ts| -> All (nested_result_spine ind u prefix) ts ->
 isSome (nested_record_constructors captures s sources ts).
Proof.
 intro lengths. intro spines. induction spines in sources,lengths |- *;
   destruct sources; cbn in *; try discriminate; [reflexivity|].
 pose proof (nested_record_constructor_total _ _ _ _ c.(cstr_name) captures s p) as first.
 pose proof (IHspines sources ltac:(congruence)) as rest.
 destruct (nested_record_constructor _ _ _ _); destruct (nested_record_constructors _ _ _ _);
   cbn in *; assumption || reflexivity.
Qed.
Lemma nested_record_constructors_provenance captures s sources ts output :
 nested_record_constructors captures s sources ts = Some output ->
 All2 (fun source result => source.(cstr_name) = (nrecord_body result).(cstr_name)) sources output ×
 All2 (fun t result => nested_record_constructor (nrecord_body result).(cstr_name) captures s t = Some result) ts output.
Proof.
 induction sources as [|source sources IH] in ts,output |- *; destruct ts; cbn; try discriminate.
 - inversion 1; subst. split; constructor.
 - destruct (nested_record_constructor _ _ _ _) eqn:first; [|discriminate].
   destruct (nested_record_constructors _ _ _ _) eqn:rest; [|discriminate].
   inversion 1; subst. destruct (IH _ _ rest) as [names records].
   destruct (nested_record_constructor_shape _ _ _ _ _ first) as [name _].
   split; constructor; auto. now rw name.
Qed.

From MetaRocq.PCUIC Require Import PCUICUnivSubst.
From MetaRocq.SetModel Require Import NestedExpansionNumbering NestedGenericLexicalCaptures.
Record nested_recorded_copy := {
 nrecords_id : nat;
 nrecords_erased_prefix : nat;
 nrecords_captures : context;
 nrecords_constructors : list nested_recorded_constructor;
 nrecords_capture_supported : bool
}.
Definition nested_record_copy Σ owner md copy (origin : generic_copy_origin Σ owner md copy) emitted :=
 match nested_record_constructors emitted.(ncompiled_captures)
   (subst_instance_sort copy.(nncopy_instance) (gco_body _ _ _ _ origin).(ind_sort))
   (gco_body _ _ _ _ origin).(ind_ctors) emitted.(ncompiled_constructors) with
 | Some ctors => Some {| nrecords_id := emitted.(ncompiled_id);
   nrecords_erased_prefix := emitted.(ncompiled_erased_prefix);
   nrecords_captures := emitted.(ncompiled_captures);
   nrecords_constructors := ctors;
   nrecords_capture_supported := emitted.(ncompiled_capture_supported) |}
 | None => None
 end.
Section EmitRecords.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Lemma nested_record_emitted_copy_total table entry plan emitted :
 nested_emit_copy Σ owner target md u protected table entry plan = Some emitted ->
 isSome (nested_record_copy Σ owner md entry.2 plan.π1 emitted).
Proof.
 intro computed.
 pose proof (nested_emit_copy_field_counts Σ owner target md u protected table entry plan emitted computed) as arities.
 pose proof (nested_emit_copy_result_spines Σ owner target md u protected table entry plan emitted computed) as spines.
 pose proof (nested_record_constructors_total _ _ _ emitted.(ncompiled_captures)
   (subst_instance_sort entry.2.(nncopy_instance) (gco_body _ _ _ _ plan.π1).(ind_sort))
   _ _ (All2_length arities) spines) as ready.
 unfold nested_record_copy. destruct (nested_record_constructors _ _ _ _); exact ready.
Qed.
Definition nested_emit_recorded_copy table entry plan :=
 match nested_emit_copy Σ owner target md u protected table entry plan with
 | Some emitted => nested_record_copy Σ owner md entry.2 plan.π1 emitted
 | None => None
 end.
Lemma nested_emit_recorded_copy_total table entry plan :
 nested_calls_cover table (nested_numbered_constructors_copies entry.2.(nncopy_constructors)) ->
 isSome (nested_emit_recorded_copy table entry plan).
Proof.
 intro covered. pose proof (nested_emit_copy_total Σ owner target md u protected table entry plan covered) as ready.
 unfold nested_emit_recorded_copy. destruct (nested_emit_copy _ _ _ _ _ _ _ _ _) eqn:computed; [|exact ready].
 now apply (nested_record_emitted_copy_total _ _ _ _ computed).
Qed.
Fixpoint nested_emit_recorded_copies table entries
 (plans : All (generic_lexical_copy_plan Σ owner target md u protected) entries) :=
 match plans with
 | All_nil => Some []
 | @All_cons _ _ entry entries plan plans =>
   match nested_emit_recorded_copy table entry plan, nested_emit_recorded_copies table entries plans with
   | Some first,Some rest => Some (first::rest)
   | _,_ => None
   end
 end.
Lemma nested_emit_recorded_copies_total table entries plans :
 All (nested_descendant_calls table) entries -> isSome (nested_emit_recorded_copies table entries plans).
Proof.
 induction plans as [|entry entries plan plans IH]; intro covered; cbn; [reflexivity|].
 inversion covered; subst.
 pose proof (nested_emit_recorded_copy_total table entry plan ltac:(assumption)) as first.
 specialize (IH ltac:(assumption)).
 destruct (nested_emit_recorded_copy _ _ _); destruct (nested_emit_recorded_copies _ _ _);
   cbn in *; assumption || reflexivity.
Qed.
Definition nested_emit_recorded_forest cs plans :=
 nested_emit_recorded_copies
  (nested_calls_of_plans Σ owner target md u protected (nested_numbered_constructors_copies cs) plans)
  (nested_numbered_constructors_copies cs) plans.
Theorem nested_emit_recorded_forest_total cs plans : isSome (nested_emit_recorded_forest cs plans).
Proof.
 unfold nested_emit_recorded_forest. apply nested_emit_recorded_copies_total, nested_forest_descendant_calls,
 nested_calls_keys_cover, nested_calls_of_plans_keys.
Qed.
End EmitRecords.

Definition nested_record_copy_agrees emitted recorded :=
 recorded.(nrecords_id) = emitted.(ncompiled_id) /\
 recorded.(nrecords_erased_prefix) = emitted.(ncompiled_erased_prefix) /\
 recorded.(nrecords_captures) = emitted.(ncompiled_captures) /\
 recorded.(nrecords_capture_supported) = emitted.(ncompiled_capture_supported) /\
 #|recorded.(nrecords_constructors)| = #|emitted.(ncompiled_constructors)|.
Lemma nested_record_copy_metadata Σ owner md copy origin emitted recorded :
 nested_record_copy Σ owner md copy origin emitted = Some recorded -> nested_record_copy_agrees emitted recorded.
Proof.
 unfold nested_record_copy. destruct (nested_record_constructors _ _ _ _) eqn:computed; [|discriminate].
 inversion 1; subst. unfold nested_record_copy_agrees. cbn. repeat split; try reflexivity.
 destruct (nested_record_constructors_provenance _ _ _ _ _ computed) as [_ records].
 symmetry. exact (All2_length records).
Qed.
Lemma nested_record_copy_records Σ owner md copy origin emitted recorded :
 nested_record_copy Σ owner md copy origin emitted = Some recorded ->
 All2 (fun t record => nested_record_constructor (nrecord_body record).(cstr_name)
   emitted.(ncompiled_captures)
   (subst_instance_sort copy.(nncopy_instance) (gco_body _ _ _ _ origin).(ind_sort)) t = Some record)
   emitted.(ncompiled_constructors) recorded.(nrecords_constructors).
Proof.
 unfold nested_record_copy. destruct (nested_record_constructors _ _ _ _) eqn:computed; [|discriminate].
 inversion 1; subst. exact (nested_record_constructors_provenance _ _ _ _ _ computed).2.
Qed.
Lemma nested_emit_recorded_copies_metadata {cf : checker_flags} {gc : GuardChecker}
 Σ owner target md u protected table entries plans emitted recorded :
 nested_emit_copies Σ owner target md u protected table entries plans = Some emitted ->
 nested_emit_recorded_copies Σ owner target md u protected table entries plans = Some recorded ->
 All2 nested_record_copy_agrees emitted recorded.
Proof.
 induction plans as [|entry entries plan plans IH] in emitted,recorded |- *; cbn.
 - intros same1 same2. inversion same1; inversion same2; subst. constructor.
 - unfold nested_emit_recorded_copy.
   destruct (nested_emit_copy _ _ _ _ _ _ _ _ _) eqn:first; [|discriminate].
   destruct (nested_emit_copies _ _ _ _ _ _ _ _ _) eqn:tail; [|discriminate].
   intro same1. inversion same1; subst.
   destruct (nested_record_copy _ _ _ _ _ _) eqn:record_first; [|discriminate].
   destruct (nested_emit_recorded_copies _ _ _ _ _ _ _ _ _) eqn:record_tail; [|discriminate].
   intro same2. inversion same2; subst. constructor.
   + eapply nested_record_copy_metadata; exact record_first.
   + eapply IH; reflexivity.
Qed.

Lemma nested_record_copy_families Σ owner md copy origin emitted recorded ind u prefix :
 nested_record_copy Σ owner md copy origin emitted = Some recorded ->
 All (nested_result_spine ind u prefix) emitted.(ncompiled_constructors) ->
 All (fun record => record.(nrecord_family) = ind /\ record.(nrecord_instance) = u)
   recorded.(nrecords_constructors).
Proof.
 intros computed spines. pose proof (nested_record_copy_records _ _ _ _ _ _ _ computed) as records.
 pose proof (All2_All_mix_left spines records) as mixed.
 clear -mixed. induction mixed as [|x y xs ys pair pairs IH]; constructor; [|assumption].
 destruct pair as [spine record]. eapply nested_record_constructor_family; eassumption.
Qed.

Lemma nested_constructor_telescope_annotations ind u args s Γ :
 All (fun d => d.(decl_body) = None) Γ ->
 nested_spine_fields (it_mkProd_or_LetIn Γ s (tInd ind u args)) = Γ /\
 nested_spine_annotations s (it_mkProd_or_LetIn Γ s (tInd ind u args)).
Proof.
 induction Γ using rev_ind; intro assumptions; [split; reflexivity|].
 apply All_app in assumptions. destruct assumptions as [rest last]. inversion last; subst.
 destruct x as [na [b|] A sA]; cbn in *; try discriminate.
 rw it_mkProd_or_LetIn_app. cbn.
 destruct (IHΓ rest) as [fields annotations]. rw fields. split; [reflexivity|].
 split; [reflexivity|exact annotations].
Qed.
Lemma nested_record_constructor_annotations name captures s t output :
 All (fun d => d.(decl_body) = None) captures ->
 nested_record_constructor name captures s t = Some output ->
 nested_spine_annotations s (nrecord_body output).(cstr_type).
Proof.
 intros assumptions computed. destruct (nested_record_constructor_shape _ _ _ _ _ computed)
   as [_ [fields [_ shape]]]. rw shape.
 assert (ready : All (fun d => d.(decl_body) = None) (nrecord_body output).(cstr_args)).
 { rw fields. apply All_app_inv; [apply nested_spine_fields_assumptions|exact assumptions]. }
 exact (proj2 (nested_constructor_telescope_annotations _ _ _ _ _ ready)).
Qed.

Lemma nested_record_constructor_arity ind u prefix t name captures s output :
 nested_result_spine ind u prefix t -> nested_record_constructor name captures s t = Some output ->
 (nrecord_body output).(cstr_arity) = nested_telescope_arity (it_mkProd_or_LetIn captures s t).
Proof.
 intros spine computed. destruct (nested_record_constructor_shape _ _ _ _ _ computed)
   as [_ [fields [arity _]]].
 rw arity fields context_assumptions_app (nested_spine_field_count _ _ _ _ spine) nested_arity_products. lia.
Qed.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
Theorem nested_recorded_copy_declared_arities {cf : checker_flags} {gc : GuardChecker}
 {gcc : GuardCheckerCorrect} (Σ : global_env_ext) (wfΣ : wf Σ) owner target md u protected table entry plan emitted recorded :
 nested_emit_copy Σ owner target md u protected table entry plan = Some emitted ->
 nested_record_copy Σ owner md entry.2 plan.π1 emitted = Some recorded ->
 All2 (fun source result => (nrecord_body result).(cstr_arity) =
   recorded.(nrecords_erased_prefix) + source.(cstr_arity))
   (gco_body _ _ _ _ plan.π1).(ind_ctors) recorded.(nrecords_constructors).
Proof.
 intros computed reified.
 pose proof (nested_record_copy_metadata _ _ _ _ _ _ _ reified) as [_ [prefix _]]. rw prefix.
 pose (s := subst_instance_sort entry.2.(nncopy_instance) (gco_body _ _ _ _ plan.π1).(ind_sort)).
 pose proof (nested_emit_copy_declared_arities Σ wfΣ owner target md u protected table entry plan emitted s computed) as counts.
 pose proof (nested_record_copy_records _ _ _ _ _ _ _ reified) as records.
 pose proof (nested_emit_copy_result_spines Σ owner target md u protected table entry plan emitted computed) as spines.
 pose proof (All2_All_mix_left spines records) as mixed.
 eapply All2_All2_All2; [exact counts|exact mixed|].
 intros source t result count [spine record].
 rw (nested_record_constructor_arity _ _ _ _ _ _ _ _ spine record).
 exact count.
Qed.

(* ---- run 212: merged from NestedSharedParameters.v ---- *)
Module NestedSharedParameters.
(** Restore shared parameters when assembling constructor and family records.
    Moving a type parameter into constructor fields can violate predicative
    universe bounds. This pass removes a certified common outer telescope from
    field/index metadata, while preserving the complete arity/constructor terms.
    The common-context and uniform-result premises are explicit: arbitrary
    capture plans need not contain all shared parameters. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICCtxInst.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedFamilyArity MetaRocq.SetModel.Nested.NestedCompiledConclusion MetaRocq.SetModel.Nested.NestedCompiledArity.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Set Default Goal Selector "!".
Definition nested_drop_shared_context (params Γ : context) := firstn (#|Γ| - #|params|) Γ.
Lemma nested_drop_shared_context_app params Δ :
 nested_drop_shared_context params (Δ ++ params) = Δ.
Proof.
 unfold nested_drop_shared_context. rw length_app Nat.add_sub firstn_app firstn_all Nat.sub_diag.
 cbn. now rw app_nil_r.
Qed.
Definition nested_restore_constructor_parameters params (ctor : constructor_body) :=
 let fields := nested_drop_shared_context params ctor.(cstr_args) in
 {| cstr_name := ctor.(cstr_name); cstr_args := fields;
    cstr_indices := skipn (context_assumptions params) ctor.(cstr_indices);
    cstr_arity := context_assumptions fields; cstr_type := ctor.(cstr_type) |}.
Lemma nested_restore_constructor_metadata params ctor fields indices :
 ctor.(cstr_args) = fields ++ params ->
 ctor.(cstr_indices) = to_extended_list_k params #|fields| ++ indices ->
 let restored := nested_restore_constructor_parameters params ctor in
 restored.(cstr_name) = ctor.(cstr_name) /\ restored.(cstr_type) = ctor.(cstr_type) /\
 restored.(cstr_args) = fields /\ restored.(cstr_indices) = indices /\
 restored.(cstr_arity) = context_assumptions fields.
Proof.
 intros args result. cbn zeta. unfold nested_restore_constructor_parameters.
 rw args nested_drop_shared_context_app result.
 rw -(to_extended_list_k_length params #|fields|) skipn_all_app.
 repeat split; reflexivity.
Qed.
Theorem nested_restore_constructor_reconstruction kn md family s ctor fields indices :
 ctor.(cstr_args) = fields ++ md.(ind_params) ->
 ctor.(cstr_indices) = to_extended_list_k md.(ind_params) #|fields| ++ indices ->
 ctor.(cstr_type) = it_mkProd_or_LetIn ctor.(cstr_args) s
   (tInd (mkInd kn family) (abstract_ind_instance md) ctor.(cstr_indices)) ->
 let restored := nested_restore_constructor_parameters md.(ind_params) ctor in
 restored.(cstr_type) = it_mkProd_or_LetIn md.(ind_params) (it_sort_of_prod restored.(cstr_args) s)
   (it_mkProd_or_LetIn restored.(cstr_args) s (cstr_concl kn md family restored)).
Proof.
 intros args result shape. cbn zeta.
 destruct (nested_restore_constructor_metadata _ _ _ _ args result) as [_ [same [fields_ok [indices_ok _]]]].
 rw same shape args result it_mkProd_or_LetIn_app.
 unfold cstr_concl. rw fields_ok indices_ok. reflexivity.
Qed.
Definition nested_shared_family params (source : one_inductive_body) (arity : nested_family_arity)
 (ctors : list nested_recorded_constructor) :=
 {| ind_name := source.(ind_name);
    ind_indices := nested_drop_shared_context params arity.(nfamily_indices);
    ind_sort := arity.(nfamily_sort); ind_type := arity.(nfamily_type);
    ind_type_sort := arity.(nfamily_type_sort); ind_kelim := source.(ind_kelim);
    ind_ctors := map (fun ctor => nested_restore_constructor_parameters params ctor.(nrecord_body)) ctors;
    ind_projs := []; ind_relevance := source.(ind_relevance) |}.
Lemma nested_shared_family_arity params source indices s ctors :
 let body := nested_shared_family params source (nested_make_family_arity (indices ++ params) s) ctors in
 body.(ind_indices) = indices /\
 body.(ind_type) = it_mkProd_or_LetIn params (it_sort_of_prod indices (Sort.super s))
   (it_mkProd_or_LetIn indices (Sort.super s) (tSort s)) /\
 body.(ind_type_sort) = it_sort_of_prod params (it_sort_of_prod indices (Sort.super s)).
Proof.
 cbn [nested_shared_family nested_make_family_arity ind_indices ind_type ind_type_sort nfamily_indices nfamily_sort nfamily_type nfamily_type_sort].
 rw nested_drop_shared_context_app it_mkProd_or_LetIn_app it_sort_of_prod_app. repeat split; reflexivity.
Qed.
Definition nested_shared_block finite universes params bodies :=
 {| ind_finite := finite; ind_npars := context_assumptions params; ind_npars_rec := context_assumptions params; ind_params := params;
    ind_bodies := bodies; ind_universes := universes; ind_variance := None |}.
Lemma nested_shared_block_parameters finite universes params bodies :
 (nested_shared_block finite universes params bodies).(ind_params) = params /\
 (nested_shared_block finite universes params bodies).(ind_npars) = context_assumptions params.
Proof. split; reflexivity. Qed.

(** The existing copy-result invariant supplies uniformity automatically when
    its capture context has the shared parameters as its outer segment. *)
Theorem nested_record_capture_parameter_layout params locals ind u name s t output :
 All (fun d => d.(decl_body) = None) (locals ++ params) ->
 nested_result_spine ind u (map tRel (List.rev (seq 0 #|locals ++ params|))) t ->
 nested_record_constructor name (locals ++ params) s t = Some output ->
 exists fields indices,
 (nrecord_body output).(cstr_args) = fields ++ params /\
 (nrecord_body output).(cstr_indices) = to_extended_list_k params #|fields| ++ indices.
Proof.
 intros assumptions spine recorded.
 destruct (nested_capture_uniform_conclusion _ _ _ _ assumptions spine) as [suffix conclusion].
 assert (field_count : #|nested_spine_fields t| = nested_telescope_arity t).
 { rw -(nested_spine_field_count _ _ _ _ spine).
   symmetry. apply nested_assumptions_count, nested_spine_fields_assumptions. }
 unfold nested_record_constructor in recorded. rw conclusion in recorded.
 inversion recorded; subst output. cbn [nrecord_body cstr_args cstr_indices].
 exists (nested_spine_fields t ++ locals), (to_extended_list_k locals (nested_telescope_arity t) ++ suffix).
 split; [now rw app_assoc|].
 rw (to_extended_list_k_app_ctx params locals (nested_telescope_arity t)).
 rw length_app field_count app_assoc.
 now replace (#|locals| + nested_telescope_arity t) with (nested_telescope_arity t + #|locals|) by lia.
Qed.
End NestedSharedParameters.
