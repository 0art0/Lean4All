(* Distributed under the terms of the MIT license. *)
(** Generic opening agrees with original parameter definitions, not only with
    an assumption-only or already smashed parameter context. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICUnivSubst PCUICLiftSubst PCUICContextSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedUniformTelescope NestedParameterLetInstantiation NestedFixedPoint.
Import MetaRocq.SetModel.Nested.NestedFixedPoint.NestedFixedPointTransport.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedUniformTelescope.NestedUniformTelescope.
From Stdlib Require Import ssreflect.
Module ModelNestedParameterLets (Import Z : IZFU).
Include ModelNestedUniformTelescope.ModelNestedUniformTelescope Z.
Import L.
Set Default Goal Selector "!".
Definition nested_parameter_lets_fits g v u nrec params actual fields indices E bs wanted :=
 nested_generic_fits g v u nrec actual (expand_lets_ctx params fields)
   (map (expand_lets_k params #|fields|) indices) E bs wanted.

Lemma nested_substitution_parameter_environment g v params actual s E :
 context_subst params actual s -> forall i,
 subst_env g v s 0 E i ≡ tenv g v (List.rev params) E (map (interp g v E) actual) i.
Proof.
 intros substituted i. refine (trans _ (context_subst_env g v params actual s substituted E i)).
 unfold subst_env, ctx_env. cbn. rw Nat.sub_0_r.
 destruct (Nat.ltb_spec i #|s|) as [inside|outside]; [|reflexivity].
 rw (nth_indep _ _ (interp g v E (tRel 0))); [rw length_map; exact inside|]. rw map_nth.
 apply interp_ext. intros n. reflexivity.
Qed.

Lemma nested_expanded_actual_fits g v u params actual s fields indices E bs wanted :
 context_subst params@[u] actual s ->
 nested_actual_fits g v u actual (expand_lets_ctx params fields)
   (map (expand_lets_k params #|fields|) indices) E bs wanted ↔
 nested_bound_fits g v u fields indices (subst_env g v s 0 E) bs wanted.
Proof.
 intro substituted. unfold nested_actual_fits, nested_bound_fits.
 rw context_assumptions_expand_lets_ctx expand_lets_ctx_length
   -(nested_parameter_lets_fields u params actual s fields substituted) map_map.
 pose proof (tsat_subst_context g v s 0 (subst_instance u fields) E bs) as sat.
 assert (values : map (fun t => interp g v
   (tenv g v (List.rev (subst_context s 0 (subst_instance u fields))) E bs)
   (subst (List.rev actual) #|fields| (subst_instance u (expand_lets_k params #|fields| t)))) indices ≡
   map (fun t => interp g v (tenv g v (List.rev (subst_instance u fields)) (subst_env g v s 0 E) bs)
     (subst_instance u t)) indices).
 { induction indices as [|t indices IH]; cbn; [reflexivity|]. apply fequal2; [|exact IH].
   rw -(nested_parameter_lets_result u params actual s #|fields| t substituted).
   rw -(subst_instance_length u fields). apply nested_result_substitution. }
 split.
 - intros [count [ready result]]. split; [exact count|].
   split; [exact (fstS sat ready)|exact (trans (sym values) result)].
 - intros [count [ready result]]. split; [exact count|].
   split; [exact (sndS sat ready)|exact (trans values result)].
Qed.

Theorem nested_parameter_lets_source_fits g v u nrec params actual s fields indices E bs wanted :
 context_subst params@[u] actual s ->
 nested_bound_fits g v u fields indices
   (tenv g v (List.rev params@[u]) E (map (interp g v E) actual)) bs wanted ↔
 nested_parameter_lets_fits g v u nrec params actual fields indices E bs wanted.
Proof.
 intro substituted.
 pose proof (nested_expanded_actual_fits g v u params actual s fields indices E bs wanted substituted) as expanded.
 pose proof (nested_uniform_constructor_fits g v u nrec actual (expand_lets_ctx params fields)
   (map (expand_lets_k params #|fields|) indices) E bs wanted) as generic.
 pose proof (nested_substitution_parameter_environment g v (subst_instance u params) actual s E substituted) as env.
 split; intro fits.
 - apply (fstS generic), (sndS expanded). eapply nested_bound_fits_ext; [|exact fits].
   intro i. exact (sym (env i)).
 - eapply nested_bound_fits_ext; [exact env|]. exact (fstS expanded (sndS generic fits)).
Qed.
Definition nested_parameter_lets_constructor g v u nrec params actual
 (constructors : list constructor_body) E wanted (value : nat -> list ZFSet -> ZFSet) (x : ZFSet) : SProp :=
 exS nat (fun k => match nth_error constructors k with
 | Some cd => exS (list ZFSet) (fun bs =>
   nested_parameter_lets_fits g v u nrec params actual cd.(cstr_args) cd.(cstr_indices) E bs wanted ∧
   x ≡ value k bs)
 | None => FalseS end).

Theorem nested_parameter_lets_model_fits g v u nrec md body k cd actual s E bs wanted :
 genv_ok g -> nth_error body.(ind_ctors) k = Some cd ->
 context_subst md.(ind_params)@[u] actual s ->
 tclosed (fun _ => true) 0 (List.rev md.(ind_params)) ->
 tclosed (fun _ => true) #|md.(ind_params)| (List.rev cd.(cstr_args)) ->
 All (wfm (fun _ => true) (#|cd.(cstr_args)| + #|md.(ind_params)|)) cd.(cstr_indices) ->
 ctor_fits g (subst_instance_valuation u v) md body (map (interp g v E) actual) wanted k bs ↔
 nested_parameter_lets_fits g v u nrec md.(ind_params) actual cd.(cstr_args) cd.(cstr_indices) E bs wanted.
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
 pose proof (nested_parameter_lets_source_fits g v u nrec md.(ind_params) actual s
   cd.(cstr_args) cd.(cstr_indices) E bs wanted substituted) as generic.
 pose proof (nested_bound_fits_instance g v u cd.(cstr_args) cd.(cstr_indices) ambient bs wanted good) as instance.
 pose proof (nested_valued_fits_bounded g w cd.(cstr_args) cd.(cstr_indices) #|md.(ind_params)|
   ambient (penv g w md pv) bs wanted fields_scoped indices_scoped agreement) as source.
 unfold ctor_fits. rw declared. change
   (nested_valued_fits g w cd.(cstr_args) cd.(cstr_indices) (penv g w md pv) bs wanted ↔
    nested_parameter_lets_fits g v u nrec md.(ind_params) actual cd.(cstr_args) cd.(cstr_indices) E bs wanted).
 split; intro ready.
 - exact (fstS generic (sndS instance (sndS source ready))).
 - exact (fstS source (fstS instance (sndS generic ready))).
Qed.

Section ContainerSemantics.
Context (g : genv) (v : valuation) (u : Instance.t) (nrec : nat)
 (md : mutual_inductive_body) (body : one_inductive_body) (actual s : list term) (E : nat -> ZFSet)
 (good : genv_ok g)
 (substituted : context_subst (subst_instance u md.(ind_params)) actual s)
 (params_scoped : tclosed (fun _ => true) 0 (List.rev md.(ind_params)))
 (fields_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   tclosed (fun _ => true) #|md.(ind_params)| (List.rev cd.(cstr_args)))
 (indices_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   All (wfm (fun _ => true) (#|cd.(cstr_args)| + #|md.(ind_params)|)) cd.(cstr_indices)).
Theorem nested_parameter_lets_model_constructors wanted x :
 is_ctor_val g (subst_instance_valuation u v) md body (map (interp g v E) actual) wanted x ↔
 nested_parameter_lets_constructor g v u nrec md.(ind_params) actual body.(ind_ctors) E wanted (ctor_val body) x.
Proof.
 split.
 - intros [k [bs [same fits]]]. exists k.
   destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found.
   + exists bs. split; [|exact same].
     exact (fstS (nested_parameter_lets_model_fits g v u nrec md body k cd actual s E bs wanted
       good found substituted params_scoped (fields_scoped k cd found) (indices_scoped k cd found)) fits).
   + unfold ctor_fits in fits. rw found in fits. destruct fits.
 - intros [k fits]. destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|destruct fits].
   destruct fits as [bs [fits same]]. exists k, bs. split; [exact same|].
   exact (sndS (nested_parameter_lets_model_fits g v u nrec md body k cd actual s E bs wanted
       good found substituted params_scoped (fields_scoped k cd found) (indices_scoped k cd found)) fits).
Qed.
Theorem nested_parameter_lets_container_membership wanted x : #|actual| = md.(ind_npars) ->
 x ∈ ind_sem g md body u v (map (interp g v E) actual ++ wanted) ↔
 nested_parameter_lets_constructor g v u nrec md.(ind_params) actual body.(ind_ctors) E wanted (ctor_val body) x.
Proof.
 intro count. assert (values_count : #|map (interp g v E) actual| = md.(ind_npars))
   by (now rw length_map).
 split.
 - intro member. apply (fstS (nested_parameter_lets_model_constructors wanted x)).
   exact (ind_sem_elim g md body u v _ wanted x values_count member).
 - intro member. destruct (sndS (nested_parameter_lets_model_constructors wanted x) member)
     as [k [bs [same fits]]].
   pose proof (ind_sem_intro g md body k u v _ wanted bs values_count fits) as node.
   unfold ctor_sem in node. rw -values_count skipn_all_app in node.
   exact (transpS (fun y => y ∈ ind_sem g md body u v (map (interp g v E) actual ++ wanted)) (sym same) node).
Qed.
End ContainerSemantics.

Theorem nested_parameter_lets_computed_membership g v u nrec md body actual E wanted x :
 genv_ok g -> md.(ind_npars) = context_assumptions md.(ind_params) ->
 #|actual| = md.(ind_npars) ->
 tclosed (fun _ => true) 0 (List.rev md.(ind_params)) ->
 (forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   tclosed (fun _ => true) #|md.(ind_params)| (List.rev cd.(cstr_args))) ->
 (forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   All (wfm (fun _ => true) (#|cd.(cstr_args)| + #|md.(ind_params)|)) cd.(cstr_indices)) ->
 x ∈ ind_sem g md body u v (map (interp g v E) actual ++ wanted) ↔
 nested_parameter_lets_constructor g v u nrec md.(ind_params) actual body.(ind_ctors) E wanted (ctor_val body) x.
Proof.
 intros good parameters count params_scoped fields_scoped indices_scoped.
 assert (substituted : context_subst (subst_instance u md.(ind_params)) actual
   (mk_ctx_subst (subst_instance u md.(ind_params)) actual)).
 { apply mk_ctx_subst_spec. now rw context_assumptions_subst_instance -parameters count. }
 exact (nested_parameter_lets_container_membership g v u nrec md body actual
   (mk_ctx_subst (subst_instance u md.(ind_params)) actual) E good substituted params_scoped fields_scoped indices_scoped
   wanted x count).
Qed.


Section ModelFixedPoint.
Context {I : Set} (interpret : nested_pred (I * ZFSet)%type -> genv)
 (v : valuation) (u : Instance.t) (nrec : nat)
 (md : mutual_inductive_body) (body : one_inductive_body)
 (actual : I -> list term) (E : I -> nat -> ZFSet) (wanted : I -> list ZFSet)
 (good : forall Q, genv_ok (interpret Q))
 (parameters : md.(ind_npars) = context_assumptions md.(ind_params))
 (count : forall i, #|actual i| = md.(ind_npars))
 (params_scoped : tclosed (fun _ => true) 0 (List.rev md.(ind_params)))
 (fields_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   tclosed (fun _ => true) #|md.(ind_params)| (List.rev cd.(cstr_args)))
 (indices_scoped : forall k cd, nth_error body.(ind_ctors) k = Some cd ->
   All (wfm (fun _ => true) (#|cd.(cstr_args)| + #|md.(ind_params)|)) cd.(cstr_indices)).
Definition nested_parameter_lets_existing_operator Q (ix : I * ZFSet) : SProp :=
 ix.2 ∈ ind_sem (interpret Q) md body u v
   (map (interp (interpret Q) v (E ix.1)) (actual ix.1) ++ wanted ix.1).
Definition nested_parameter_lets_generic_operator Q (ix : I * ZFSet) : SProp :=
 nested_parameter_lets_constructor (interpret Q) v u nrec md.(ind_params) (actual ix.1) body.(ind_ctors)
   (E ix.1) (wanted ix.1) (ctor_val body) ix.2.
Theorem nested_parameter_lets_container_lfp ix :
 nested_lfp nested_parameter_lets_existing_operator ix ↔ nested_lfp nested_parameter_lets_generic_operator ix.
Proof.
 apply nested_lfp_correspondence. intros Q [i x].
 exact (nested_parameter_lets_computed_membership (interpret Q) v u nrec md body (actual i) (E i)
   (wanted i) x (good Q) parameters (count i) params_scoped fields_scoped indices_scoped).
Qed.
End ModelFixedPoint.
End ModelNestedParameterLets.
