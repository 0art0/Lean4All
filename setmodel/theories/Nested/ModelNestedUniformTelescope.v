(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICUnivSubst MetaRocq.PCUIC.PCUICCaseInstantiation.
Require MetaRocq.PCUIC.PCUICContextSubst MetaRocq.PCUIC.Syntax.PCUICClosed.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.Nested.NestedUniformInstantiation Stdlib.ssr.ssreflect.

(* ---- run 212: merged from NestedUniformTelescope.v ---- *)
Module NestedUniformTelescope.
(** Partial parameter instantiation beneath constructor fields. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICUnivSubst MetaRocq.PCUIC.PCUICCaseInstantiation MetaRocq.PCUIC.PCUICContextSubst MetaRocq.PCUIC.Syntax.PCUICClosed.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.Nested.NestedUniformInstantiation.
Import Stdlib.ssr.ssreflect.
Set Default Goal Selector "!".

Definition nested_uniform_fields u nrec actual (fields : context) :=
 subst_context (List.rev (firstn nrec actual)) #|skipn nrec actual|
   (subst_instance u fields).
Definition nested_uniform_result u nrec actual k t :=
 subst (List.rev (firstn nrec actual)) (k + #|skipn nrec actual|) (subst_instance u t).

Lemma nested_uniform_fields_complete u nrec actual fields :
 subst_context (List.rev (skipn nrec actual)) 0 (nested_uniform_fields u nrec actual fields) =
 subst_context (List.rev actual) 0 fields@[u].
Proof.
 unfold nested_uniform_fields. rw -(List.length_rev (skipn nrec actual)).
 rw -subst_app_context -List.rev_app_distr firstn_skipn. reflexivity.
Qed.
Lemma nested_uniform_result_complete u nrec actual k t :
 subst (List.rev (skipn nrec actual)) k (nested_uniform_result u nrec actual k t) =
 subst (List.rev actual) k t@[u].
Proof.
 unfold nested_uniform_result. rw -(List.length_rev (skipn nrec actual)).
 rw -subst_app_simpl -List.rev_app_distr firstn_skipn. reflexivity.
Qed.
Lemma nested_uniform_fields_length u nrec actual fields :
 #|nested_uniform_fields u nrec actual fields| = #|fields|.
Proof. unfold nested_uniform_fields. now rw subst_context_length subst_instance_length. Qed.
Lemma nested_uniform_fields_assumptions u nrec actual fields :
 context_assumptions (nested_uniform_fields u nrec actual fields) = context_assumptions fields.
Proof.
 unfold nested_uniform_fields.
 now rw context_assumptions_subst_context context_assumptions_subst_instance.
Qed.

Lemma nested_uniform_parameter_substitution params actual :
 #|actual| = context_assumptions params ->
 context_subst (smash_context [] params) actual (List.rev actual).
Proof.
 intro count. apply context_subst_assumption_context.
 - apply assumption_context_smash_nil.
 - now rw smash_context_length count.
Qed.
End NestedUniformTelescope.

(* ---- run 212: host file ModelNestedUniformTelescope.v ---- *)
(** Filling the residual parameters preserves constructor field satisfaction,
    result-index matching, and values. Both sides use the same interpretation;
    correspondence of original container heads with specialized heads is separate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICUnivSubst PCUICLiftSubst PCUICContextSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelInductive NestedFixedPoint.
Import MetaRocq.SetModel.Nested.NestedFixedPoint.NestedFixedPointTransport.
Import ModelNestedUniformTelescope.NestedUniformTelescope.
From Stdlib Require Import ssreflect.
Module ModelNestedUniformTelescope (Import Z : IZFU).
Include ModelInductive.ModelInductive Z.
Import L.
Set Default Goal Selector "!".

Lemma nested_result_substitution g v s fields E bs t :
 interp g v (tenv g v (List.rev (subst_context s 0 fields)) E bs)
   (subst s #|fields| t) ≡
 interp g v (tenv g v (List.rev fields) (subst_env g v s 0 E) bs) t.
Proof.
 pose proof (sem_shift_subst g v s 0 E #|fields| t
   (tenv g v (List.rev (subst_context s 0 fields)) E bs)
   (tenv g v (List.rev fields) (subst_env g v s 0 E) bs)) as commute.
 rw Nat.add_0_r in commute. apply commute.
 - intros i hi. exact (tenv_subst_context g v s 0 fields E bs i hi).
 - intro i. pose proof (tenv_shift g v (List.rev (subst_context s 0 fields)) E bs i) as shifted.
   now rw List.length_rev subst_context_length in shifted.
 - intro i. pose proof (tenv_shift g v (List.rev fields) (subst_env g v s 0 E) bs i) as shifted.
   now rw List.length_rev in shifted.
Qed.

Lemma nested_uniform_fields_satisfaction g v u nrec actual fields E bs :
 tsat g v (List.rev (subst_context (List.rev actual) 0 fields@[u])) E bs ↔
 tsat g v (List.rev (nested_uniform_fields u nrec actual fields))
   (subst_env g v (List.rev (skipn nrec actual)) 0 E) bs.
Proof.
 rw -(nested_uniform_fields_complete u nrec actual fields). apply tsat_subst_context.
Qed.

Lemma nested_uniform_result_interpretation g v u nrec actual fields E bs t :
 interp g v (tenv g v (List.rev (subst_context (List.rev actual) 0 fields@[u])) E bs)
   (subst (List.rev actual) #|fields| t@[u]) ≡
 interp g v (tenv g v (List.rev (nested_uniform_fields u nrec actual fields))
   (subst_env g v (List.rev (skipn nrec actual)) 0 E) bs)
   (nested_uniform_result u nrec actual #|fields| t).
Proof.
 rw -(nested_uniform_fields_complete u nrec actual fields)
   -(nested_uniform_result_complete u nrec actual #|fields| t).
 rw -(nested_uniform_fields_length u nrec actual fields).
 apply nested_result_substitution.
Qed.

Definition nested_actual_fits g v u actual fields indices E bs wanted : SProp :=
 #|bs| ≡ context_assumptions fields ∧
 tsat g v (List.rev (subst_context (List.rev actual) 0 fields@[u])) E bs ∧
 map (fun t => interp g v (tenv g v
   (List.rev (subst_context (List.rev actual) 0 fields@[u])) E bs)
   (subst (List.rev actual) #|fields| t@[u])) indices ≡ wanted.
Definition nested_generic_fits g v u nrec actual fields indices E bs wanted : SProp :=
 #|bs| ≡ context_assumptions fields ∧
 tsat g v (List.rev (nested_uniform_fields u nrec actual fields))
   (subst_env g v (List.rev (skipn nrec actual)) 0 E) bs ∧
 map (fun t => interp g v (tenv g v (List.rev (nested_uniform_fields u nrec actual fields))
   (subst_env g v (List.rev (skipn nrec actual)) 0 E) bs)
   (nested_uniform_result u nrec actual #|fields| t)) indices ≡ wanted.

Theorem nested_uniform_constructor_fits g v u nrec actual fields indices E bs wanted :
 nested_actual_fits g v u actual fields indices E bs wanted ↔
 nested_generic_fits g v u nrec actual fields indices E bs wanted.
Proof.
 assert (same : map (fun t => interp g v (tenv g v
   (List.rev (subst_context (List.rev actual) 0 (subst_instance u fields))) E bs)
   (subst (List.rev actual) #|fields| (subst_instance u t))) indices ≡
   map (fun t => interp g v (tenv g v (List.rev (nested_uniform_fields u nrec actual fields))
   (subst_env g v (List.rev (skipn nrec actual)) 0 E) bs)
   (nested_uniform_result u nrec actual #|fields| t)) indices).
 { induction indices as [|t indices IH]; cbn; [reflexivity|].
   apply fequal2; [apply nested_uniform_result_interpretation|exact IH]. }
 split; intros [count [fields_ready result]].
 - split; [exact count|]. split.
   + exact (fstS (nested_uniform_fields_satisfaction g v u nrec actual fields E bs) fields_ready).
   + exact (trans (sym same) result).
 - split; [exact count|]. split.
   + exact (sndS (nested_uniform_fields_satisfaction g v u nrec actual fields E bs) fields_ready).
   + exact (trans same result).
Qed.
(** The source telescope with parameters supplied through its environment. *)
Definition nested_bound_fits g v u fields indices E bs wanted : SProp :=
 #|bs| ≡ context_assumptions fields ∧ tsat g v (List.rev fields@[u]) E bs ∧
 map (fun t => interp g v (tenv g v (List.rev fields@[u]) E bs)
   t@[u]) indices ≡ wanted.

Lemma nested_actual_bound_fits g v u actual fields indices E bs wanted :
 nested_actual_fits g v u actual fields indices E bs wanted ↔
 nested_bound_fits g v u fields indices (subst_env g v (List.rev actual) 0 E) bs wanted.
Proof.
 pose proof (nested_uniform_constructor_fits g v u 0 actual fields indices E bs wanted) as same.
 unfold nested_generic_fits, nested_uniform_fields, nested_uniform_result in same.
 cbn [firstn skipn List.rev] in same. rw subst0_context in same.
 assert (results : map (fun t => interp g v (tenv g v (List.rev (subst_instance u fields))
   (subst_env g v (List.rev actual) 0 E) bs)
   (subst [] (#|fields| + #|actual|) (subst_instance u t))) indices =
   map (fun t => interp g v (tenv g v (List.rev (subst_instance u fields))
   (subst_env g v (List.rev actual) 0 E) bs) (subst_instance u t)) indices).
 { apply map_ext. intro t. now rw subst_empty. }
 rw results in same. exact same.
Qed.
Lemma nested_bound_fits_ext g v u fields indices E E' bs wanted :
 (forall i, E i ≡ E' i) ->
 nested_bound_fits g v u fields indices E bs wanted ->
 nested_bound_fits g v u fields indices E' bs wanted.
Proof.
 intros same [count [ready result]]. split; [exact count|]. split.
 - exact (tsat_ext g v _ E E' bs same ready).
 - refine (trans _ result). clear result. induction indices as [|t indices IH]; cbn; [reflexivity|].
   apply fequal2; [|exact IH]. apply interp_ext. intro i.
   apply sym. exact (tenv_ext g v _ E E' bs same i).
Qed.
Lemma nested_parameter_environment g v parameters actual E :
 context_subst parameters actual (List.rev actual) -> forall i,
 subst_env g v (List.rev actual) 0 E i ≡
 tenv g v (List.rev parameters) E (map (interp g v E) actual) i.
Proof.
 intros substituted i. refine (trans _ (context_subst_env g v parameters actual _ substituted E i)).
 unfold subst_env, ctx_env. cbn. rw Nat.sub_0_r.
 destruct (Nat.ltb_spec i #|List.rev actual|) as [inside|outside]; [|reflexivity].
 rw (nth_indep _ _ (interp g v E (tRel 0))); [rw length_map; exact inside|]. rw map_nth.
 apply interp_ext. intros n. reflexivity.
Qed.
Theorem nested_uniform_source_constructor_fits g v u nrec parameters actual fields indices E bs wanted :
 context_subst parameters actual (List.rev actual) ->
 nested_bound_fits g v u fields indices
   (tenv g v (List.rev parameters) E (map (interp g v E) actual)) bs wanted ↔
 nested_generic_fits g v u nrec actual fields indices E bs wanted.
Proof.
 intro substituted. split; intro fits.
 - apply (fstS (nested_uniform_constructor_fits g v u nrec actual fields indices E bs wanted)).
   apply (sndS (nested_actual_bound_fits g v u actual fields indices E bs wanted)).
   eapply nested_bound_fits_ext; [|exact fits]. intro i. apply sym.
   exact (nested_parameter_environment g v parameters actual E substituted i).
 - eapply nested_bound_fits_ext.
   + exact (nested_parameter_environment g v parameters actual E substituted).
   + apply (fstS (nested_actual_bound_fits g v u actual fields indices E bs wanted)).
     exact (sndS (nested_uniform_constructor_fits g v u nrec actual fields indices E bs wanted) fits).
Qed.

Definition nested_parameterized_constructor g v u parameters actual (constructors : list constructor_body) E wanted (value : nat -> list ZFSet -> ZFSet) (x : ZFSet) : SProp :=
 exS nat (fun k => match nth_error constructors k with
 | Some cd => exS (list ZFSet) (fun bs =>
   nested_bound_fits g v u cd.(cstr_args) cd.(cstr_indices)
     (tenv g v (List.rev parameters) E (map (interp g v E) actual)) bs wanted ∧ x ≡ value k bs)
 | None => FalseS end).
Definition nested_generic_constructor g v u nrec actual (constructors : list constructor_body) E wanted (value : nat -> list ZFSet -> ZFSet) (x : ZFSet) : SProp :=
 exS nat (fun k => match nth_error constructors k with
 | Some cd => exS (list ZFSet) (fun bs =>
   nested_generic_fits g v u nrec actual cd.(cstr_args) cd.(cstr_indices) E bs wanted ∧ x ≡ value k bs)
 | None => FalseS end).

Theorem nested_uniform_constructor_operator g v u nrec parameters actual constructors E wanted value x :
 context_subst parameters actual (List.rev actual) ->
 nested_parameterized_constructor g v u parameters actual constructors E wanted value x ↔
 nested_generic_constructor g v u nrec actual constructors E wanted value x.
Proof.
 intro substituted. split.
 - intros [k fits]. exists k. destruct (nth_error constructors k) as [cd|]; [|exact fits].
   destruct fits as [bs [fits same]]. exists bs. split; [|exact same].
   exact (fstS (nested_uniform_source_constructor_fits g v u nrec parameters actual
     cd.(cstr_args) cd.(cstr_indices) E bs wanted substituted) fits).
 - intros [k fits]. exists k. destruct (nth_error constructors k) as [cd|]; [|exact fits].
   destruct fits as [bs [fits same]]. exists bs. split; [|exact same].
   exact (sndS (nested_uniform_source_constructor_fits g v u nrec parameters actual
     cd.(cstr_args) cd.(cstr_indices) E bs wanted substituted) fits).
Qed.
Theorem nested_uniform_smashed_constructor_operator g v u nrec params actual constructors E wanted value x :
 #|actual| = context_assumptions params ->
 nested_parameterized_constructor g v u (smash_context [] params) actual constructors E wanted value x ↔
 nested_generic_constructor g v u nrec actual constructors E wanted value x.
Proof.
 intro count. apply nested_uniform_constructor_operator.
 exact (nested_uniform_parameter_substitution params actual count).
Qed.

(** The model's existing constructor predicate, at the source valuation. *)
Definition nested_valued_fits g v fields indices E bs wanted : SProp :=
 #|bs| ≡ context_assumptions fields ∧ tsat g v (List.rev fields) E bs ∧
 map (interp g v (tenv g v (List.rev fields) E bs)) indices ≡ wanted.
Lemma nested_bound_fits_instance g v u fields indices E bs wanted : genv_ok g ->
 nested_bound_fits g v u fields indices E bs wanted ↔
 nested_valued_fits g (subst_instance_valuation u v) fields indices E bs wanted.
Proof.
 intro good.
 pose proof (tsat_subst_instance g v u fields E bs good) as [sat env].
 assert (values : map (fun t => interp g v (tenv g v (List.rev (subst_instance u fields)) E bs)
   (subst_instance u t)) indices ≡
   map (interp g (subst_instance_valuation u v) (tenv g (subst_instance_valuation u v)
     (List.rev fields) E bs)) indices).
 { induction indices as [|t indices IH]; cbn; [reflexivity|]. apply fequal2; [|exact IH].
   refine (trans (interp_subst_instance g v u t _ good) _). apply interp_ext. exact env. }
 split.
 - intros [count [ready result]]. split; [exact count|].
   split; [exact (fstS sat ready)|exact (trans (sym values) result)].
 - intros [count [ready result]]. split; [exact count|].
   split; [exact (sndS sat ready)|exact (trans values result)].
Qed.
Lemma nested_valued_fits_bounded g v fields indices k E E' bs wanted :
 tclosed (fun _ => true) k (List.rev fields) ->
 All (wfm (fun _ => true) (#|fields| + k)) indices ->
 (forall i, i < k -> E i ≡ E' i) ->
 nested_valued_fits g v fields indices E bs wanted ↔
 nested_valued_fits g v fields indices E' bs wanted.
Proof.
 intros scoped results same.
 pose proof (tclosed_sem g v (fun _ => true) k (List.rev fields) E E' bs scoped same) as [sat env].
 assert (values : map (interp g v (tenv g v (List.rev fields) E bs)) indices ≡
   map (interp g v (tenv g v (List.rev fields) E' bs)) indices).
 { induction results as [|t indices ready rest IH]; cbn; [reflexivity|].
   apply fequal2; [|exact IH]. apply (interp_closed g v (#|fields| + k) t _ _ (fun _ => true) ready).
   intros i hi. apply env. now rw List.length_rev. }
 split.
 - intros [count [ready result]]. split; [exact count|].
   split; [exact (fstS sat ready)|exact (trans (sym values) result)].
 - intros [count [ready result]]. split; [exact count|].
   split; [exact (sndS sat ready)|exact (trans values result)].
Qed.

Theorem nested_uniform_model_constructor_fits g v u nrec md body k cd actual E bs wanted :
 genv_ok g -> nth_error body.(ind_ctors) k = Some cd ->
 context_subst md.(ind_params)@[u] actual (List.rev actual) ->
 tclosed (fun _ => true) 0 (List.rev md.(ind_params)) ->
 tclosed (fun _ => true) #|md.(ind_params)| (List.rev cd.(cstr_args)) ->
 All (wfm (fun _ => true) (#|cd.(cstr_args)| + #|md.(ind_params)|)) cd.(cstr_indices) ->
 ctor_fits g (subst_instance_valuation u v) md body (map (interp g v E) actual) wanted k bs ↔
 nested_generic_fits g v u nrec actual cd.(cstr_args) cd.(cstr_indices) E bs wanted.
Proof.
 intros good declared substituted params_scoped fields_scoped indices_scoped.
 set (pv := map (interp g v E) actual).
 set (w := subst_instance_valuation u v).
 set (ambient := tenv g v (List.rev (subst_instance u md.(ind_params))) E pv).
 assert (agreement : forall i, i < #|md.(ind_params)| -> ambient i ≡ penv g w md pv i).
 { intros i hi. refine (trans (sndS (tsat_subst_instance g v u md.(ind_params) E pv good) i) _).
   apply (sndS (tclosed_sem g w (fun _ => true) 0 (List.rev md.(ind_params)) E junk pv
     params_scoped (fun j hj => match Nat.nlt_0_r j hj with end))).
   now rw List.length_rev Nat.add_0_r. }
 pose proof (nested_uniform_source_constructor_fits g v u nrec (subst_instance u md.(ind_params)) actual
   cd.(cstr_args) cd.(cstr_indices) E bs wanted substituted) as generic.
 pose proof (nested_bound_fits_instance g v u cd.(cstr_args) cd.(cstr_indices) ambient bs wanted good) as instance.
 pose proof (nested_valued_fits_bounded g w cd.(cstr_args) cd.(cstr_indices) #|md.(ind_params)|
   ambient (penv g w md pv) bs wanted fields_scoped indices_scoped agreement) as source.
 unfold ctor_fits. rw declared. change
   (nested_valued_fits g w cd.(cstr_args) cd.(cstr_indices) (penv g w md pv) bs wanted ↔
    nested_generic_fits g v u nrec actual cd.(cstr_args) cd.(cstr_indices) E bs wanted).
 split; intro ready.
 - exact (fstS generic (sndS instance (sndS source ready))).
 - exact (fstS source (fstS instance (sndS generic ready))).
Qed.

Section ContainerSemantics.
Context (g : genv) (v : valuation) (u : Instance.t) (nrec : nat)
 (md : mutual_inductive_body) (body : one_inductive_body) (actual : list term) (E : nat -> ZFSet)
 (good : genv_ok g)
 (substituted : context_subst (subst_instance u md.(ind_params)) actual (List.rev actual))
 (params_scoped : tclosed (fun _ => true) 0 (List.rev md.(ind_params)))
 (fields_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   tclosed (fun _ => true) #|md.(ind_params)| (List.rev cd.(cstr_args)))
 (indices_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   All (wfm (fun _ => true) (#|cd.(cstr_args)| + #|md.(ind_params)|)) cd.(cstr_indices)).
Theorem nested_uniform_model_constructors wanted x :
 is_ctor_val g (subst_instance_valuation u v) md body (map (interp g v E) actual) wanted x ↔
 nested_generic_constructor g v u nrec actual body.(ind_ctors) E wanted (ctor_val body) x.
Proof.
 split.
 - intros [k [bs [same fits]]]. exists k.
   destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found.
   + exists bs. split; [|exact same].
     exact (fstS (nested_uniform_model_constructor_fits g v u nrec md body k cd actual E bs wanted
       good found substituted params_scoped (fields_scoped k cd found) (indices_scoped k cd found)) fits).
   + unfold ctor_fits in fits. rw found in fits. destruct fits.
 - intros [k fits]. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|destruct fits].
   destruct fits as [bs [fits same]]. exists k, bs. split; [exact same|].
   exact (sndS (nested_uniform_model_constructor_fits g v u nrec md body k cd actual E bs wanted
       good found substituted params_scoped (fields_scoped k cd found) (indices_scoped k cd found)) fits).
Qed.
Theorem nested_uniform_container_membership wanted x : #|actual| = md.(ind_npars) ->
 x ∈ ind_sem g md body u v (map (interp g v E) actual ++ wanted) ↔
 nested_generic_constructor g v u nrec actual body.(ind_ctors) E wanted (ctor_val body) x.
Proof.
 intro count. assert (values_count : #|map (interp g v E) actual| = md.(ind_npars))
   by (now rw length_map).
 split.
 - intro member. apply (fstS (nested_uniform_model_constructors wanted x)).
   exact (ind_sem_elim g md body u v _ wanted x values_count member).
 - intro member. destruct (sndS (nested_uniform_model_constructors wanted x) member)
     as [k [bs [same fits]]].
   pose proof (ind_sem_intro g md body k u v _ wanted bs values_count fits) as node.
   unfold ctor_sem in node. rw -values_count skipn_all_app in node.
   exact (transpS (fun y => y ∈ ind_sem g md body u v (map (interp g v E) actual ++ wanted)) (sym same) node).
Qed.
End ContainerSemantics.

Section FixedPoint.
Context {I : Set} (interpret : nested_pred (I * ZFSet)%type -> genv)
 (v : valuation) (u : Instance.t) (nrec : I -> nat)
 (parameters : I -> context) (actual : I -> list term)
 (constructors : I -> list constructor_body) (E : I -> nat -> ZFSet)
 (wanted : I -> list ZFSet) (value : I -> nat -> list ZFSet -> ZFSet)
 (substituted : forall i, context_subst (parameters i) (actual i) (List.rev (actual i))).
Definition nested_parameterized_operator Q (ix : I * ZFSet) : SProp :=
 nested_parameterized_constructor (interpret Q) v u (parameters ix.1) (actual ix.1)
   (constructors ix.1) (E ix.1) (wanted ix.1) (value ix.1) ix.2.
Definition nested_generic_operator Q (ix : I * ZFSet) : SProp :=
 nested_generic_constructor (interpret Q) v u (nrec ix.1) (actual ix.1)
   (constructors ix.1) (E ix.1) (wanted ix.1) (value ix.1) ix.2.
Theorem nested_uniform_least_fixed_point ix :
 nested_lfp nested_parameterized_operator ix ↔ nested_lfp nested_generic_operator ix.
Proof.
 apply nested_lfp_correspondence. intros Q [i x].
 exact (nested_uniform_constructor_operator (interpret Q) v u (nrec i) (parameters i) (actual i)
   (constructors i) (E i) (wanted i) (value i) x (substituted i)).
Qed.
End FixedPoint.
Section ModelFixedPoint.
Context {I : Set} (interpret : nested_pred (I * ZFSet)%type -> genv)
 (v : valuation) (u : Instance.t) (nrec : nat)
 (md : mutual_inductive_body) (body : one_inductive_body)
 (actual : I -> list term) (E : I -> nat -> ZFSet) (wanted : I -> list ZFSet)
 (good : forall Q, genv_ok (interpret Q))
 (substituted : forall i, context_subst (subst_instance u md.(ind_params)) (actual i) (List.rev (actual i)))
 (count : forall i, #|actual i| = md.(ind_npars))
 (params_scoped : tclosed (fun _ => true) 0 (List.rev md.(ind_params)))
 (fields_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   tclosed (fun _ => true) #|md.(ind_params)| (List.rev cd.(cstr_args)))
 (indices_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   All (wfm (fun _ => true) (#|cd.(cstr_args)| + #|md.(ind_params)|)) cd.(cstr_indices)).
Definition nested_existing_container_operator Q (ix : I * ZFSet) : SProp :=
 ix.2 ∈ ind_sem (interpret Q) md body u v
   (map (interp (interpret Q) v (E ix.1)) (actual ix.1) ++ wanted ix.1).
Definition nested_generic_container_operator Q (ix : I * ZFSet) : SProp :=
 nested_generic_constructor (interpret Q) v u nrec (actual ix.1) body.(ind_ctors)
   (E ix.1) (wanted ix.1) (ctor_val body) ix.2.
Theorem nested_uniform_existing_container_lfp ix :
 nested_lfp nested_existing_container_operator ix ↔ nested_lfp nested_generic_container_operator ix.
Proof.
 apply nested_lfp_correspondence. intros Q [i x].
 exact (nested_uniform_container_membership (interpret Q) v u nrec md body (actual i) (E i)
   (good Q) (substituted i) params_scoped fields_scoped indices_scoped (wanted i) x (count i)).
Qed.
End ModelFixedPoint.
End ModelNestedUniformTelescope.
