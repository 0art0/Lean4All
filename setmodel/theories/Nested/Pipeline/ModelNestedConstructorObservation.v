(* Distributed under the terms of the MIT license. *)
(** Constructor observations expose field satisfaction and result arguments.
    This is finer than equality of interpreted product types. *)
From Stdlib Require Import ssreflect Logic.StrictProp.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICPositivityReduction PCUICCtxInst PCUICCaseInstantiation PCUICClosed PCUICContextSubst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedTypedReduction NestedParameterLetInstantiation.
Import MetaRocq.SetModel.Nested.Pipeline.ModelNestedTypedReduction.ModelNestedAbstraction.
Module ModelNestedConstructorObservation (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedAbstraction.ModelNestedAbstraction Z C.
Import L.
Set Default Goal Selector "!".
Fixpoint nested_constructor_observation (g : genv) v E t (values result : list ZFSet) : SProp :=
 match t with
 | tProd _ _ _ A B =>
   match values with
   | [] => FalseS
   | x :: xs => x ∈ interp g v E A ∧ nested_constructor_observation g v (scons x E) B xs result
   end
 | tLetIn _ _ b _ B _ => nested_constructor_observation g v (scons (interp g v E b) E) B values result
 | tInd _ _ args => values ≡ [] ∧ map (interp g v E) args ≡ result
 | _ => FalseS
 end.
Lemma nested_observation_environment g v t E E' values result :
 (forall i, E i ≡ E' i) ->
 nested_constructor_observation g v E t values result ->
 nested_constructor_observation g v E' t values result.
Proof.
 revert t E E' values. fix traverse 1. intros t E E' values.
 destruct t; cbn; try (intros _ bad; exact bad).
 - intros same. destruct values as [|x xs]; cbn; [exact (fun bad => bad)|].
   intros [value rest]. split.
   + exact (transpS (fun a => x ∈ a) (interp_ext _ _ _ _ _ same) value).
   + eapply (traverse t2); [apply scons_ext; [reflexivity|exact same]|exact rest].
 - intro same. apply (traverse t3), scons_ext; [apply interp_ext|]; exact same.
 - intros same [empty indices]. split; [exact empty|]. refine (trans _ indices).
   clear indices empty. induction args; cbn; [reflexivity|]. apply fequal2; [|exact IHargs].
   apply sym, interp_ext, same.
Qed.
Theorem nested_observation_telescope g v T s ind u args E values result :
 nested_constructor_observation g v E (it_mkProd_or_LetIn (List.rev T) s (tInd ind u args)) values result ↔
 (#|values| ≡ context_assumptions T ∧ tsat g v T E values ∧
   map (interp g v (tenv g v T E values)) args ≡ result).
Proof.
 induction T as [|[na [b|] A sA] T IH] in E,values |- *; cbn [List.rev];
   try rw it_mkProd_or_LetIn_app; cbn [it_mkProd_or_LetIn mkProd_or_LetIn];
   cbn [nested_constructor_observation context_assumptions tsat tenv].
 - split.
   + intros [empty indices]. split; [exact (fequal (@List.length ZFSet) empty)|]. split; [exact ttS|exact indices].
   + intros [count [_ indices]]. split; [|exact indices]. destruct values; [reflexivity|].
     destruct (transpS (fun n => match n with 0 => TrueS | S _ => FalseS end) (sym count) ttS).
 - exact (IH _ _).
 - destruct values as [|x xs]; cbn [List.length hd tl].
   + split; [intros bad; destruct bad|]. intros [count _]. exact (transpS (fun n => match n with 0 => TrueS | S _ => FalseS end) count ttS).
   + split.
     * intros [value rest]. destruct (fstS (IH _ _) rest) as [count [sat indices]].
       split; [exact (fequal S count)|]. split; [split; assumption|exact indices].
     * intros [count [[value sat] indices]]. split; [exact value|]. apply (sndS (IH _ _)).
       split; [exact (fequal Nat.pred count)|]. split; assumption.
Qed.
Theorem nested_observation_ctor_fits g v md body k cd ind u pv values result :
 nth_error body.(ind_ctors) k = Some cd ->
 nested_constructor_observation g v (penv g v md pv)
   (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (tInd ind u cd.(cstr_indices))) values result ↔
 ctor_fits g v md body pv result k values.
Proof.
 intro found. unfold ctor_fits. rw found. unfold ctel, cindices.
 pose proof (nested_observation_telescope g v (List.rev cd.(cstr_args)) body.(ind_sort)
   ind u cd.(cstr_indices) (penv g v md pv) values result) as same.
 rw List.rev_involutive context_assumptions_rev in same. exact same.
Qed.
Lemma nested_subst_environment_scons g v s k E x i :
 subst_env g v s (S k) (scons x E) i ≡ scons x (subst_env g v s k E) i.
Proof.
 destruct i as [|i]; unfold subst_env; cbn; [reflexivity|].
 change ((if i <? k then E i else if i-k <? #|s| then interp g v (fun n => E (k+n)) (nth (i-k) s (tRel 0)) else scons x E (S i - #|s|)) ≡
   (if i <? k then E i else if i-k <? #|s| then interp g v (fun n => E (k+n)) (nth (i-k) s (tRel 0)) else E (i - #|s|))).
 destruct (i <? k) eqn:before; [reflexivity|].
 destruct (i-k <? #|s|) eqn:inside; [reflexivity|].
 apply Nat.ltb_ge in before. apply Nat.ltb_ge in inside.
 replace (S i - #|s|) with (S (i - #|s|)) by lia. reflexivity.
Qed.
Lemma nested_substituted_arguments g v s k E args :
 map (interp g v E) (map (subst s k) args) ≡ map (interp g v (subst_env g v s k E)) args.
Proof. induction args; cbn; [reflexivity|]. apply fequal2; [apply interp_subst|exact IHargs]. Qed.
Theorem nested_observation_substitution g v ind t : nested_constructor_telescope ind t ->
 forall s k E values result,
 nested_constructor_observation g v E (subst s k t) values result ↔
 nested_constructor_observation g v (subst_env g v s k E) t values result.
Proof.
 intro shape. induction shape; intros s0 k E values result; cbn.
 - split; intros [empty indices]; split; [exact empty| |exact empty|].
   + exact (trans (sym (nested_substituted_arguments g v s0 k E args)) indices).
   + exact (trans (nested_substituted_arguments g v s0 k E args) indices).
 - destruct values as [|x xs]; cbn; [split; exact (fun bad => bad)|].
   split; intros [value rest]; split.
   + exact (transpS (fun a => x ∈ a) (interp_subst g v s0 k A E) value).
   + apply (nested_observation_environment g v B _ _ xs result
       (nested_subst_environment_scons g v s0 k E x)).
     exact (fstS (IHshape s0 (S k) (scons x E) xs result) rest).
   + exact (transpS (fun a => x ∈ a) (sym (interp_subst g v s0 k A E)) value).
   + apply (sndS (IHshape s0 (S k) (scons x E) xs result)).
     apply (nested_observation_environment g v B _ _ xs result
       (fun i => sym (nested_subst_environment_scons g v s0 k E x i))). exact rest.
 - assert (same : forall i,
     subst_env g v s0 (S k) (scons (interp g v E (subst s0 k b)) E) i ≡
     scons (interp g v (subst_env g v s0 k E) b) (subst_env g v s0 k E) i).
   { intro i. refine (trans (nested_subst_environment_scons g v s0 k E _ i) _).
     apply scons_ext; [apply interp_subst|intros; reflexivity]. }
   split; intro rest.
   + apply (nested_observation_environment g v B _ _ values result same).
     exact (fstS (IHshape s0 (S k) _ values result) rest).
   + apply (sndS (IHshape s0 (S k) _ values result)).
     apply (nested_observation_environment g v B _ _ values result (fun i => sym (same i))). exact rest.
Qed.
Lemma nested_observation_interpretation g g' v :
 (forall t E, interp g v E t ≡ interp g' v E t) ->
 forall t E values result, nested_constructor_observation g v E t values result ->
 nested_constructor_observation g' v E t values result.
Proof.
 intro same. fix traverse 1. intros t E values result. destruct t; cbn; try (intro bad; exact bad).
 - destruct values as [|x xs]; cbn; [exact (fun bad => bad)|]. intros [value rest]. split.
   + exact (transpS (fun a => x ∈ a) (same t1 E) value).
   + exact (traverse t2 _ _ _ rest).
 - intro rest. apply (nested_observation_environment g' v t3 _ _ values result
     (scons_ext _ _ _ _ (same t1 E) (fun _ => eqS_refl _))).
   exact (traverse t3 _ _ _ rest).
 - intros [empty indices]. split; [exact empty|]. refine (trans _ indices).
   clear indices empty. induction args; cbn; [reflexivity|]. apply fequal2; [apply sym, same|exact IHargs].
Qed.
Lemma nested_single_substitution_environment g v b E i :
 subst_env g v [b] 0 E i ≡ scons (interp g v E b) E i.
Proof. destruct i; unfold subst_env; cbn; [reflexivity|]. rw Nat.sub_0_r.
 rw (proj2 (Nat.ltb_ge (S i) 0) ltac:(lia)) (proj2 (Nat.ltb_ge (S i) 1) ltac:(lia)).
 replace (S i - 1) with i by lia. reflexivity. Qed.
Lemma nested_observation_step Σ Γ ind t r :
 nested_constructor_telescope ind t -> positivity_step Σ Γ t r ->
 forall g v E values result, nested_constructor_observation g v E t values result ↔
 nested_constructor_observation g v E r values result.
Proof.
 intros shape step g v E values result. destruct shape.
 - destruct (step_shape Σ Γ _ _ step).
 - destruct (step_shape Σ Γ _ _ step).
 - rw (let_step_inv _ _ _ _ _ _ _ _ _ step). cbn [nested_constructor_observation].
   pose proof (nested_observation_substitution g v ind B shape [b] 0 E values result) as same.
   split; intro ready.
   + apply (sndS same). apply (nested_observation_environment g v B _ _ values result
       (fun i => sym (nested_single_substitution_environment g v b E i))). exact ready.
   + apply (nested_observation_environment g v B _ _ values result
       (nested_single_substitution_environment g v b E)). exact (fstS same ready).
Qed.
Theorem nested_observation_reduction Σ Γ ind t r :
 positivity_reduction Σ Γ t r -> nested_constructor_telescope ind t ->
 forall g v E values result, nested_constructor_observation g v E t values result ↔
 nested_constructor_observation g v E r values result.
Proof.
 intros reduced. induction reduced as [t|t middle target step chain IH]; intros shape g v E values result.
 - split; exact (fun ready => ready).
 - pose proof (nested_observation_step Σ Γ ind _ _ shape step g v E values result) as first.
   pose proof (IH (nested_constructor_telescope_step Σ Γ ind _ _ shape step) g v E values result) as rest.
   split; intro ready.
   + exact (fstS rest (fstS first ready)).
   + exact (sndS first (sndS rest ready)).
Qed.
Lemma nested_constructor_parameters_interpreted g v md cd pv values :
 #|pv| = context_assumptions md.(ind_params) ->
 map (interp g v (tenv g v (List.rev cd.(cstr_args)) (penv g v md pv) values))
   (to_extended_list_k md.(ind_params) #|cd.(cstr_args)|) ≡ pv.
Proof.
 intro count. pose proof (to_extended_list_k_lift #|cd.(cstr_args)| 0 md.(ind_params)) as lifted.
 rw Nat.add_0_r in lifted. rw lifted map_map.
 refine (trans (b:=map (interp g v (fun i => tenv g v (List.rev cd.(cstr_args)) (penv g v md pv) values
   (#|cd.(cstr_args)| + i))) (to_extended_list md.(ind_params))) _ _).
 - apply map_eqS, All_refl. intro t. constructor. apply interp_lift0.
 - apply (to_extended_list_sem g v v md.(ind_params) junk pv); [exact count|].
   intros i bound. unfold penv. rw -(List.length_rev cd.(cstr_args)). apply tenv_shift.
Qed.
Theorem nested_observation_source_fits g v md body k cd kn i pv values indices :
 nth_error body.(ind_ctors) k = Some cd -> #|pv| = context_assumptions md.(ind_params) ->
 nested_constructor_observation g v (penv g v md pv)
   (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md i cd)) values (pv ++ indices) ↔
 ctor_fits g v md body pv indices k values.
Proof.
 intros found count. unfold cstr_concl.
 pose proof (nested_observation_telescope g v (List.rev cd.(cstr_args)) body.(ind_sort)
   (mkInd kn i) (abstract_ind_instance md)
   (to_extended_list_k md.(ind_params) #|cd.(cstr_args)| ++ cd.(cstr_indices))
   (penv g v md pv) values (pv ++ indices)) as telescope.
 rw List.rev_involutive context_assumptions_rev in telescope.
 unfold ctor_fits. rw found. unfold ctel, cindices.
 assert (arguments : map (interp g v (tenv g v (List.rev cd.(cstr_args)) (penv g v md pv) values))
   (to_extended_list_k md.(ind_params) #|cd.(cstr_args)| ++ cd.(cstr_indices)) ≡
   pv ++ map (interp g v (tenv g v (List.rev cd.(cstr_args)) (penv g v md pv) values)) cd.(cstr_indices)).
 { rw map_app. apply fequal2; [apply nested_constructor_parameters_interpreted, count|reflexivity]. }
 split; intro ready.
 - destruct (fstS telescope ready) as [arity [sat result]]. split; [exact arity|]. split; [exact sat|].
   pose proof (fequal (skipn #|pv|) (trans (sym arguments) result)) as suffix.
   now rw !skipn_all_app in suffix.
 - destruct ready as [arity [sat result]]. apply (sndS telescope). split; [exact arity|]. split; [exact sat|].
   exact (trans arguments (fequal2 (@List.app ZFSet) (eqS_refl _) result)).
Qed.
Lemma nested_observation_bounded g v P : forall t k E E' values result,
 wfm P k t -> (forall i, i < k -> E i ≡ E' i) ->
 nested_constructor_observation g v E t values result ->
 nested_constructor_observation g v E' t values result.
Proof.
 fix traverse 1. intros t k E E' values result scoped same observed.
 destruct t; cbn in observed |- *; try exact observed.
 - destruct (andb_prop _ _ scoped) as [domain body].
   destruct values as [|x xs]; [exact observed|]. destruct observed as [value rest]. split.
   + exact (transpS (fun a => x ∈ a) (interp_closed g v k t1 E E' P domain same) value).
   + eapply (traverse t2 (S k)); [exact body| |exact rest].
     intros [|i] bound; cbn; [reflexivity|apply same; lia].
 - destruct (andb_prop _ _ scoped) as [prefix_scope ignored].
   destruct (andb_prop _ _ prefix_scope) as [value_type_scope body].
   destruct (andb_prop _ _ value_type_scope) as [value ignored'].
   eapply (traverse t3 (S k)); [exact body| |exact observed].
   intros [|i] bound; cbn; [exact (interp_closed g v k t1 E E' P value same)|apply same; lia].
 - destruct (andb_prop _ _ scoped) as [name arguments].
   destruct observed as [empty indices]. split; [exact empty|]. refine (trans _ indices).
   apply forallb_All in arguments. apply sym, map_eqS. eapply All_impl; [exact arguments|].
   intros a ready. constructor. exact (interp_closed g v k a E E' P ready same).
Qed.
Lemma nested_instance_arguments g v u E args : genv_ok g ->
 map (interp g v E) (map (subst_instance u) args) ≡
 map (interp g (subst_instance_valuation u v) E) args.
Proof. intro good. induction args; cbn; [reflexivity|]. apply fequal2; [apply interp_subst_instance, good|exact IHargs]. Qed.
Theorem nested_observation_instance g v u ind t : genv_ok g -> nested_constructor_telescope ind t ->
 forall E values result,
 nested_constructor_observation g v E t@[u] values result ↔
 nested_constructor_observation g (subst_instance_valuation u v) E t values result.
Proof.
 intros good shape. induction shape; intros E values result; cbn.
 - split; intros [empty indices]; split; [exact empty| |exact empty|].
   + exact (trans (sym (nested_instance_arguments g v u E args good)) indices).
   + exact (trans (nested_instance_arguments g v u E args good) indices).
 - destruct values as [|x xs]; cbn; [split; exact (fun bad => bad)|].
   split; intros [value rest]; split.
   + exact (transpS (fun a => x ∈ a) (interp_subst_instance g v u A E good) value).
   + exact (fstS (IHshape _ _ _) rest).
   + exact (transpS (fun a => x ∈ a) (sym (interp_subst_instance g v u A E good)) value).
   + exact (sndS (IHshape _ _ _) rest).
 - assert (same : forall i, scons (interp g v E (subst_instance u b)) E i ≡
      scons (interp g (subst_instance_valuation u v) E b) E i)
     by (apply scons_ext; [apply interp_subst_instance, good|intros; reflexivity]).
   split; intro rest.
   + apply (nested_observation_environment _ _ B _ _ values result same). exact (fstS (IHshape _ _ _) rest).
   + apply (sndS (IHshape _ _ _)).
     exact (nested_observation_environment _ _ B _ _ values result (fun i => sym (same i)) rest).
Qed.
Theorem nested_observation_instantiated_source g v u md body kn k cd actual substitution E values indices :
 genv_ok g -> nth_error body.(ind_ctors) k = Some cd ->
 context_subst md.(ind_params)@[u] actual substitution ->
 tclosed (fun _ => true) 0 (List.rev md.(ind_params)) ->
 wfm (fun _ => true) #|md.(ind_params)|
   (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)) ->
 nested_constructor_observation g v E
   (nested_constructor_instance u actual (nested_constructor_source kn md body cd))
   values (map (interp g v E) actual ++ indices) ↔
 ctor_fits g (subst_instance_valuation u v) md body (map (interp g v E) actual) indices k values.
Proof.
 intros good found substituted params_scoped source_scoped.
 set (raw := it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl kn md 0 cd)).
 assert (shape : nested_constructor_telescope (mkInd kn 0) raw)
   by (apply nested_constructor_telescope_products; constructor).
 assert (count : #|map (interp g v E) actual| = context_assumptions md.(ind_params)).
 { rw length_map (context_subst_length2 substituted) context_assumptions_subst_instance. reflexivity. }
 assert (agreement : forall i, i < #|md.(ind_params)| ->
   subst_env g v substitution 0 E i ≡ penv g (subst_instance_valuation u v) md (map (interp g v E) actual) i).
 { intros i hi. unfold subst_env. cbn. rw (proj2 (Nat.ltb_ge i 0) (Nat.le_0_l i)) Nat.sub_0_r.
   rw (proj2 (Nat.ltb_lt i #|substitution|) ltac:(rw -(context_subst_length substituted) subst_instance_length; exact hi)).
   refine (trans (context_subst_tenv g v _ _ _ substituted E i ltac:(rw subst_instance_length; exact hi)) _).
   refine (trans (sndS (tsat_subst_instance g v u md.(ind_params) E _ good) i) _).
   apply (sndS (tclosed_sem g (subst_instance_valuation u v) (fun _ => true) 0
     (List.rev md.(ind_params)) E junk _ params_scoped (fun j hj => match Nat.nlt_0_r j hj with end))).
   now rw List.length_rev Nat.add_0_r. }
 unfold nested_constructor_instance, nested_constructor_source.
 rw -(nested_parameter_lets_result u md.(ind_params) actual substitution 0 raw substituted).
 pose proof (nested_observation_substitution g v (mkInd kn 0) (subst_instance u raw)
   (nested_constructor_telescope_instance (mkInd kn 0) raw u shape) substitution 0 E values
   (map (interp g v E) actual ++ indices)) as subs.
 pose proof (nested_observation_instance g v u (mkInd kn 0) raw good shape
   (subst_env g v substitution 0 E) values (map (interp g v E) actual ++ indices)) as inst.
 pose proof (nested_observation_source_fits g (subst_instance_valuation u v) md body k cd kn 0
   (map (interp g v E) actual) values indices found count) as fits.
 split; intro ready.
 - apply (fstS fits). eapply nested_observation_bounded; [exact source_scoped|exact agreement|].
   exact (fstS inst (fstS subs ready)).
 - apply (sndS subs), (sndS inst). eapply nested_observation_bounded; [exact source_scoped| |exact (sndS fits ready)].
   intros i hi. exact (sym (agreement i hi)).
Qed.
Lemma nested_actual_parameters_interpreted g v Δ actual E :
 assumption_context Δ -> #|actual| = #|Δ| ->
 map (interp g v (subst_env g v (List.rev actual) 0 E)) (to_extended_list Δ) ≡
 map (interp g v E) actual.
Proof.
 intros assumptions count. apply (to_extended_list_sem g v v Δ E).
 - rw length_map (assumption_context_assumptions Δ assumptions). exact count.
 - intros i bound. refine (trans (b:=nth i (List.rev (map (interp g v E) actual)) ∅) _ _).
   + unfold subst_env. cbn. rw (proj2 (Nat.ltb_ge i 0) (Nat.le_0_l i)) Nat.sub_0_r.
     rw (proj2 (Nat.ltb_lt i #|List.rev actual|) ltac:(rw List.length_rev count; exact bound)).
     rw -List.map_rev (nth_indep _ _ (interp g v E (tRel 0))); [rw length_map List.length_rev count; exact bound|].
     rw map_nth. apply interp_ext. intros; reflexivity.
   + apply sym, tenv_assumption_context; [exact assumptions|now rw length_map|exact bound].
Qed.
Lemma nested_actual_uniform_prefix g v u params actual E nrec :
 #|actual| = context_assumptions params ->
 map (interp g v (subst_env g v (List.rev actual) 0 E))
   (map (subst_instance u) (firstn nrec (to_extended_list (smash_context [] params)))) ≡
 firstn nrec (map (interp g v E) actual).
Proof.
 intro count. rw -firstn_map to_extended_list_k_subst_instance -firstn_map.
 apply fequal. apply nested_actual_parameters_interpreted; [apply assumption_context_smash_nil|].
 rw smash_context_length. cbn. exact count.
Qed.
End ModelNestedConstructorObservation.
