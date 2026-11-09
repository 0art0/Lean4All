(* Distributed under the terms of the MIT license. *)
(** * Typing of the compiled original constructors (route (b), step (b2))

    [ncc_typed] for the original constructors of [mvp_compile]: the
    parameter variables instantiate a closed assumption telescope
    ([ctx_inst_rels], [ctx_inst_params]); leading fields are transported
    from the source [on_cargs]; trailing occurrence fields and the result
    are typed by [type_Ind]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosed PCUICClosedTyp PCUICCtxInst PCUICInductiveRenaming
  PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICUnivSubstitutionConv
  PCUICUnivSubstitutionTyp PCUICCompletion PCUICWeakeningTyp PCUICSubstitution PCUICSubslet PCUICInductiveRenamingFacts.
From MetaRocq.SafeChecker Require Import PCUICAbstractUniverseIdentity.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.PCUIC Require PCUICTelescopeWf.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpTarget NestedMvpTyping NestedMutualSyntax
  ModelPCUICLemmas NestedMvpInfer.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** ** The identity instantiation of a parameter telescope *)

Lemma subst_rel_lift_shift T n p :
  subst [tRel n] p (lift (S n) (S p) T) = lift n p T.
Proof.
  induction T using term_forall_list_ind in n, p |- *; intros; [|try solve [cbn; autorewrite with map; f_equal; auto; solve_all]..].
  all: try solve [cbn; autorewrite with map; f_equal; auto; solve_all; unfold shiftf; rw ?Nat.add_succ_r; eauto].
  destruct (le_lt_dec (S p) n0).
  - rw (lift_rel_ge n n0 p); [lia|]. rw (lift_rel_ge (S n) n0 (S p)); [lia|].
    rw subst_rel_gt; [cbn; lia|]. f_equal. cbn. lia.
  - destruct (le_lt_dec p n0).
    + assert (n0 = p) by lia. subst.
      rw (lift_rel_lt (S n) p (S p)); [lia|].
      rw (subst_rel_eq _ p 0 (tRel n)); [reflexivity|lia|].
      rw (lift_rel_ge p n 0); [lia|].
      rw (lift_rel_ge n p p); [lia|]. f_equal; lia.
    + rw (lift_rel_lt (S n) n0 (S p)); [lia|]. rw (lift_rel_lt n n0 p); [lia|].
      rw subst_rel_lt //.
Qed.

Lemma subst_context_rel_lift_shift Δ n :
  subst_context [tRel n] 0 (lift_context (S n) 1 Δ) = lift_context n 0 Δ.
Proof.
  rw /subst_context /lift_context fold_context_k_compose.
  apply fold_context_k_ext. intros k t. rw Nat.add_0_r. replace (k + 1) with (S k) by lia.
  apply subst_rel_lift_shift.
Qed.

Lemma assumption_context_snoc Δ d :
  assumption_context (Δ ++ [d]) -> assumption_context Δ /\ decl_body d = None.
Proof.
  induction Δ as [|d' Δ IH]; cbn; intros h; inversion h; subst.
  - split; [constructor|reflexivity].
  - destruct (IH H0). split; [constructor|]; auto.
Qed.

Section Rels.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Lemma ctx_inst_rels Γ0 Δ Ξ :
  assumption_context Δ -> wf_local Σ (Γ0 ,,, Δ ,,, Ξ) ->
  ctx_inst (typing Σ) (Γ0 ,,, Δ ,,, Ξ) (to_extended_list_k Δ #|Ξ|)
    (List.rev (lift_context (#|Δ| + #|Ξ|) 0 Δ)).
Proof.
  revert Γ0; induction Δ as [|d Δ IH] using rev_ind; intros Γ0 ha hw.
  - constructor.
  - destruct (assumption_context_snoc _ _ ha) as [ha' hd].
    destruct d as [na [b|] T s]; cbn in hd; [discriminate|].
    change (Δ ++ [vass na s T]) with (Δ ++ [vass na s T]).
    assert (eΓ : Γ0 ,,, (Δ ++ [vass na s T]) = (Γ0 ,, vass na s T) ,,, Δ).
    { rw /app_context -app_assoc //. }
    rw eΓ in hw |- *.
    rw /to_extended_list_k -/(app_context [vass na s T] Δ).
    rw -/(to_extended_list_k _ _) to_extended_list_k_app_ctx /=.
    change (Δ ++ [vass na s T]) with ([vass na s T] ,,, Δ).
    rw lift_context_app List.rev_app_distr /= length_app /=.
    rw /lift_decl /map_decl /=.
    constructor.
    + have e : lift (#|Δ| + 1 + #|Ξ|) 0 T = lift0 (S (#|Ξ| + #|Δ|)) T by f_equal; lia.
      rw e. replace (#|Δ| + #|Ξ|) with (#|Ξ| + #|Δ|) by lia.
      eapply (type_Rel _ _ _ (vass na s T)); [exact hw|].
      rw /app_context nth_error_app_ge; [lia|].
      rw nth_error_app_ge; [lia|]. now replace (#|Ξ| + #|Δ| - #|Ξ| - #|Δ|) with 0 by lia.
    + rw subst_telescope_subst_context.
      replace (#|Δ| + 1 + #|Ξ|) with (S (#|Δ| + #|Ξ|)) by lia.
      replace (#|Ξ| + #|Δ|) with (#|Δ| + #|Ξ|) by lia.
      rw subst_context_rel_lift_shift. exact (IH _ ha' hw).
Qed.

(** Closed assumption parameters, instantiated by their own variables. *)
Lemma ctx_inst_params Δ Ξ :
  assumption_context Δ -> closed_ctx Δ -> wf_local Σ (Δ ,,, Ξ) ->
  ctx_inst (typing Σ) (Δ ,,, Ξ) (to_extended_list_k Δ #|Ξ|) (List.rev Δ).
Proof.
  intros ha hc hw.
  pose proof (ctx_inst_rels [] Δ Ξ ha) as h. rw app_context_nil_l in h.
  rw closed_ctx_lift in h; [exact hc|]. exact (h hw).
Qed.
End Rels.

(** ** Generic helpers *)

Lemma All2_nth_sig {A B} (R : A -> B -> Type) l l' n x : nth_error l n = Some x -> All2 R l l' ->
  ∑ y, (nth_error l' n = Some y) × R x y.
Proof.
  intros hn h. induction h as [|a b l l' r h IH] in n, hn |- *; [destruct n; discriminate|].
  destruct n as [|n]; cbn in hn |- *; [injection hn as <-; now exists b|exact (IH _ hn)].
Qed.

Lemma sorts_local_ctx_nth (P : global_env_ext -> context -> judgment -> Type) Σ Γ Δ us :
  sorts_local_ctx P Σ Γ Δ us -> forall Ξ1 d Ξ2, List.rev Δ = Ξ1 ++ d :: Ξ2 -> d.(decl_body) = None ->
  P Σ (Γ ,,, List.rev Ξ1) (TypUnivRel d.(decl_type) d.(decl_sort) d.(decl_name).(binder_relevance)).
Proof.
  induction Δ as [|d0 Δ IH] in us |- *; intros h Ξ1 d Ξ2 e hb.
  - cbn in e. destruct Ξ1; discriminate.
  - cbn in e. destruct Ξ2 as [|x Ξ2 _] using rev_ind.
    + apply app_inj_tail in e as [e1 <-]. subst Ξ1. rewrite List.rev_involutive.
      destruct d0 as [na [b0|] t s]; cbn in hb; [discriminate|]. destruct us as [|u0 us]; [destruct h|].
      exact h.2.1.
    + rewrite app_comm_cons app_assoc in e. apply app_inj_tail in e as [e1 <-].
      destruct d0 as [na [b0|] t s].
      * exact (IH _ h.1 _ _ _ e1 hb).
      * destruct us as [|u0 us]; [destruct h|]. exact (IH _ h.1 _ _ _ e1 hb).
Qed.

Lemma assumption_fields_none A : forallb is_assumption A -> forall d, In d A -> d.(decl_body) = None.
Proof.
  induction A as [|d0 A IH]; cbn; [easy|]. move/andP => [h0 h] d [<-|hin]; [|exact (IH h d hin)].
  move: h0. rewrite /is_assumption. destruct (decl_body d0); [discriminate|reflexivity].
Qed.

Lemma nondep_fields_assumption n A : nondep_fields n A -> forall d, In d A -> d.(decl_body) = None.
Proof.
  induction A as [|d0 A IH] in n |- *; cbn; [easy|].
  destruct (decl_body d0) eqn:e; [discriminate|]. move/andP => [_ h] d [<-|hin]; [exact e|].
  exact (IH _ h d hin).
Qed.

Lemma repeat_order_prefix {A} (g : A -> bool) n m Ξ1 d Ξ2 :
  map g (Ξ1 ++ d :: Ξ2) = repeat false n ++ repeat true m -> g d = false ->
  forall e, In e Ξ1 -> g e = false.
Proof.
  induction Ξ1 as [|x Ξ1 IH] in n |- *; [easy|]. intros h hd e hin.
  destruct n as [|n]; cbn in h.
  - exfalso. have hin' : In (g d) (repeat true m). { rewrite -h. right. apply in_map_iff. exists d. split; [reflexivity|]. apply in_or_app. right. now left. }
    apply repeat_spec in hin'. congruence.
  - injection h as hx h. destruct hin as [<-|hin]; [exact hx|]. exact (IH _ h hd e hin).
Qed.

Lemma mvp_occ_sorts_nth Σ kn target g q Ξ1 d Ξ2 ind k :
  mvp_occ_sorts_okb Σ kn target g q (Ξ1 ++ d :: Ξ2) ->
  mvp_occurrence Σ kn target g (q + #|Ξ1|) d.(decl_type) = Some (ind, k) ->
  ∑ cmd bc, (mvp_container Σ k = Some cmd) × (nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc) ×
    (subst_instance k.1.2 bc.(ind_sort) = d.(decl_sort)).
Proof.
  induction Ξ1 as [|x Ξ1 IH] in q |- *; cbn.
  - rewrite Nat.add_0_r => /andP [h _] ho. rewrite ho in h.
    destruct (mvp_container Σ k) as [cmd|] eqn:e1; [|discriminate].
    destruct (nth_error (ind_bodies cmd) (inductive_ind ind)) as [bc|] eqn:e2; [|discriminate].
    exists cmd, bc. split; [reflexivity|split; [exact e2|]]. now apply/eqb_spec.
  - move/andP => [_ h] ho. apply (IH (S q) h). now rewrite Nat.add_succ_comm.
Qed.

Lemma lift_typing_retype {cf : checker_flags} {gc : GuardChecker} (Σ1 Σ2 : global_env_ext) Γ1 Γ2 T T' s r :
  lift_typing typing Σ1 Γ1 (TypUnivRel T s r) -> Σ2 ;;; Γ2 |- T' : tSort s ->
  lift_typing typing Σ2 Γ2 (TypUnivRel T' s r).
Proof.
  intros [_ [s' [_ hb]]] ht. split; [exact tt|]. cbn in hb. destruct hb as [[e hr]]. subst s'.
  exists s. split; [exact ht|]. now constructor.
Qed.

Lemma lift_typing_retype_inst {cf : checker_flags} {gc : GuardChecker} (Σ1 Σ2 : global_env_ext) Γ1 Γ2 T T' s r (u : Instance.t) :
  lift_typing typing Σ1 Γ1 (TypUnivRel T s r) -> Σ2 ;;; Γ2 |- T' : tSort s@[u] ->
  lift_typing typing Σ2 Γ2 (TypUnivRel T' s@[u] r).
Proof.
  intros [_ [s' [_ hb]]] ht. split; [exact tt|]. cbn in hb. destruct hb as [[e hr]]. subst s'.
  exists s@[u]. split; [exact ht|]. constructor. split; [reflexivity|]. destruct s; exact hr.
Qed.

Lemma mvp_inst_sorts_rev u (T : context) : List.rev (mvp_inst_sorts u T) = mvp_inst_sorts u (List.rev T).
Proof. rewrite /mvp_inst_sorts map_rev. reflexivity. Qed.

(** ** Monomorphic transport (for the containers of copies) *)

Section Mono.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.

Lemma mono_wf_ext_wk Σ0 : wf Σ0 -> wf_ext_wk (Σ0, Monomorphic_ctx).
Proof. intros w. split; [exact w|]. intros c hc. cbn in hc. now apply UnivConstraintSet.empty_spec in hc. Qed.

(** Monomorphic typing holds under any universe declaration. *)
Lemma mono_typing_transfer Σ0 φ Γ t T : wf Σ0 ->
  (Σ0, Monomorphic_ctx) ;;; Γ |- t : T -> (Σ0, φ) ;;; Γ |- t : T.
Proof.
  intros w h0. have wk := mono_wf_ext_wk Σ0 w.
  have h1 := typing_subst_instance' Σ0 φ Γ t T [] Monomorphic_ctx wk h0 eq_refl.
  specialize (h1 pst gcc).
  have hu : wf_universes (Σ0, Monomorphic_ctx) t && wf_universes (Σ0, Monomorphic_ctx) T
    by exact (typing_wf_universes (Σ := (Σ0, Monomorphic_ctx)) w h0).
  apply andb_and in hu as [hut huT].
  have hG := @abstract_typed_context_identity _ _ _ pst gcc (Σ0, Monomorphic_ctx) Γ wk (typing_wf_local h0).
  have e1 := abstract_term_identity _ t wk hut. have e2 := abstract_term_identity _ T wk huT.
  cbn in hG, e1, e2. rw hG e1 e2 in h1. exact h1.
Qed.

(** A monomorphic declared block's staged typing holds in the full
    environment, under any universe declaration. *)
Lemma mono_complete_typing Σ0 φ C cmd Γ t T : wf Σ0 -> declared_minductive Σ0 C cmd ->
  cmd.(ind_bodies) <> [] ->
  arities_env (Σ0, Monomorphic_ctx) C cmd ;;; Γ |- t : T -> (Σ0, φ) ;;; Γ |- t : T.
Proof.
  intros w hd hne ht.
  exact (mono_typing_transfer Σ0 φ Γ t T w (typing_complete (Σ := (Σ0, Monomorphic_ctx)) w hd hne ht)).
Qed.

(** G2: a polymorphic declared block's staged typing, read at a consistent
    instance, holds in the full environment. *)
Lemma poly_complete_typing Σ0 φ C cmd Γ t T u : wf Σ0 -> declared_minductive Σ0 C cmd ->
  cmd.(ind_bodies) <> [] -> consistent_instance_ext (Σ0, φ) cmd.(ind_universes) u ->
  arities_env (Σ0, cmd.(ind_universes)) C cmd ;;; Γ |- t : T -> (Σ0, φ) ;;; Γ@[u] |- t@[u] : T@[u].
Proof.
  intros w hd hne hu ht.
  have h := typing_complete (Σ := (Σ0, cmd.(ind_universes))) w hd hne ht.
  exact (typing_subst_instance_decl (Σ0, φ) Γ t T C (InductiveDecl cmd) u w (declared_minductive_to_gen (wfΣ := w) hd) (h pst gcc) hu).
Qed.

(** Closed assumption arguments of sort type form a substitution. *)
Lemma subslet_sorts Σ Γ (l : list term) (ps : context) :
  All2 (fun a p => p.(decl_body) = None × ∑ s, p.(decl_type) = tSort s × Σ ;;; Γ |- a : tSort s) l ps ->
  subslet Σ Γ l ps.
Proof.
  induction 1 as [|a p l ps [hb [s [hp ha]]] _ IH]; [constructor|].
  destruct p as [na [bd|] ty sp]; cbn in hb, hp; [discriminate|]. subst ty.
  constructor; [exact IH|]. exact ha.
Qed.
End Mono.

(** ** The source and target environments *)

Section Env.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).

Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let mt := mvp_compile Σ0.(declarations) kn target md.
Let Σs := arities_env Σ kn md.
Let Σt := arities_env Σ target mt.
Let sw := mvp_swap kn target.
Local Notation rn := (nested_map_names sw).

Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_okb Σ0.(declarations) kn target md).

Lemma mvp_wf_source : wf Σs.1.
Proof.
  destruct Σ0 as [u d r] eqn:e0. destruct wfΣ0 as [hu hd].
  exact (wf_arities_env (unbox hu) hd fkn hud onI).
Qed.

Lemma lookup_env_fresh k : fresh_global k Σ0.(declarations) -> lookup_env Σ0 k = None.
Proof.
  intros h. apply lookup_global_None. intros hin. apply in_map_iff in hin as [[k' d] [e hin]].
  cbn in e. subst k'. eapply Forall_forall in h; [|exact hin]. cbn in h. now apply h.
Qed.

Lemma mvp_swap_fixes : fixes_names Σ0 sw.
Proof.
  intros k hk. rewrite /sw /mvp_swap.
  destruct (eqb_spec k kn) as [->|]; [now rewrite lookup_env_fresh in hk|].
  destruct (eqb_spec k target) as [->|]; [now rewrite lookup_env_fresh in hk|]. reflexivity.
Qed.

Lemma mvp_params_wf : wf_local Σ md.(ind_params).
Proof. exact (onParams onI). Qed.

Lemma mvp_params_closed : closed_ctx md.(ind_params).
Proof. exact (closed_wf_local (Σ := Σ) wfΣ0 mvp_params_wf). Qed.

Lemma mvp_params_fixed : map_context rn md.(ind_params) = md.(ind_params).
Proof. exact (env_prop_wf_local fixed_env_prop Σ wfΣ0 _ mvp_params_wf sw mvp_swap_fixes). Qed.

Lemma mvp_params_assumption : assumption_context md.(ind_params).
Proof.
  move: hpa. clear. induction (ind_params md) as [|[na [b|] T s] Δ IH]; cbn; [constructor|discriminate|].
  intros h. constructor. now apply IH.
Qed.

Lemma mvp_params_context : nested_binders_context (mvp_params md) = md.(ind_params).
Proof.
  rewrite /nested_binders_context /mvp_params map_rev List.rev_involutive map_map.
  move: hpa. clear. induction (ind_params md) as [|[na [b|] T s] Δ IH]; cbn; [reflexivity|discriminate|].
  intros h. now rewrite IH.
Qed.
Lemma mvp_block : md.(ind_finite) = Finite /\ md.(ind_variance) = None /\
  md.(ind_npars_rec) = #|md.(ind_params)|.
Proof. exact (proj1 (mvp_block_okb_spec md) hblk). Qed.

Lemma mvp_rename_fixes : fixes_names Σ0 (mvp_rename kn target).
Proof.
  intros k hk. rewrite /mvp_rename.
  destruct (eqb_spec k kn) as [->|]; [now rewrite lookup_env_fresh in hk|reflexivity].
Qed.

(** G4: the index telescope of a source body is well formed after the
    parameters, so it is fixed by both renamings. *)
Lemma mvp_indices_wf i b : nth_error md.(ind_bodies) i = Some b -> wf_local Σ (md.(ind_params) ,,, b.(ind_indices)).
Proof.
  intros hb. pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives onI) hb) as ob.
  destruct (onArity ob) as [_ [s' [ht _]]]. rewrite (ind_arity_eq ob) in ht.
  have [T1 h1] := PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σ) (wfΣ := wfΣ0) _ [] _ _ _ ht.
  have h2 := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (Σ := Σ) (wfΣ := wfΣ0) _ _ _ _ _ h1.
  by rewrite app_context_nil_l in h2.
Qed.

Lemma mvp_app_eq_len {A} (l1 l2 m1 m2 : list A) : #|l1| = #|l2| -> l1 ++ m1 = l2 ++ m2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH] in l2 |- *; destruct l2 as [|y l2]; cbn; try discriminate; [reflexivity|].
  intros hl e. injection e as -> e. f_equal. apply IH; [lia|exact e].
Qed.

Lemma mvp_indices_fixed_by f i b : fixes_names Σ0 f -> nth_error md.(ind_bodies) i = Some b ->
  map_context (nested_map_names f) b.(ind_indices) = b.(ind_indices).
Proof.
  intros hf hb. have h := env_prop_wf_local fixed_env_prop Σ wfΣ0 _ (mvp_indices_wf _ _ hb) f hf.
  rewrite /app_context /map_context map_app in h.
  refine (mvp_app_eq_len _ _ _ _ _ h). now rewrite length_map.
Qed.

Lemma mvp_indices_fixed i b : nth_error md.(ind_bodies) i = Some b -> map_context rn b.(ind_indices) = b.(ind_indices).
Proof. exact (mvp_indices_fixed_by sw i b mvp_swap_fixes). Qed.

(** The compiled original carries the (renamed, hence unchanged) source
    index telescope. *)
Lemma mvp_original_body_indices i b : nth_error md.(ind_bodies) i = Some b ->
  nested_body_indices (mvp_original_body Σ0.(declarations) kn target md b) = b.(ind_indices).
Proof.
  intros hb. have ha := mvp_indexed_okb_assumptions _ _ _ _ hidx b (nth_error_In _ _ hb).
  rewrite -(mvp_indices_fixed_by _ _ _ mvp_rename_fixes hb).
  rewrite /nested_body_indices /= /mvp_original_indices /nested_binders_context map_rev List.rev_involutive map_map.
  move: ha. clear. induction (ind_indices b) as [|[na [bd|] T s] Δ IH]; cbn; [reflexivity|discriminate|].
  intros h. now rewrite IH.
Qed.

Lemma mvp_npars_eq : md.(ind_npars) = #|md.(ind_params)|.
Proof.
  pose proof (onNparsRec onI). pose proof (onNpars onI).
  pose proof (context_assumptions_length_bound md.(ind_params)). pose proof mvp_block. lia.
Qed.

Lemma mvp_source_body i b : nth_error md.(ind_bodies) i = Some b ->
  on_ind_body (lift_typing typing) Σ kn md i b.
Proof. intros hb. exact (Alli_nth_error _ _ _ _ _ _ (onInductives onI) hb). Qed.

Lemma mvp_rename_arities : rename_mib_agree sw (arities_decl md) (arities_decl mt).
Proof.
  destruct mvp_block as (hf & hv & hr).
  split; cbn [arities_decl ind_finite ind_npars ind_npars_rec ind_params ind_universes ind_variance ind_bodies
    mt mvp_compile nested_declaration_block].
  - now rewrite hf.
  - rewrite /mvp_params List.length_rev length_map. now rewrite mvp_npars_eq.
  - rewrite /mvp_params List.length_rev length_map. now rewrite hr.
  - rewrite mvp_params_context. exact (eq_sym mvp_params_fixed).
  - reflexivity.
  - now rewrite hv.
  - intros i b. rewrite nth_error_map. destruct (nth_error (ind_bodies md) i) as [b0|] eqn:hb; [|discriminate].
    intros [= <-]. rewrite nth_error_map.
    have hc := mvp_compile_original_body (declarations Σ0) kn target md _ _ hb.
    cbn [mvp_compile nested_declaration_block ind_bodies] in hc. rewrite hc. cbn [option_map].
    pose proof (mvp_source_body _ _ hb) as ob. have hfx := mvp_indices_fixed _ _ hb.
    have hbi := mvp_original_body_indices _ _ hb.
    rewrite /arities_body /rename_oib. f_equal. f_equal.
    + transitivity (ind_indices b0); [exact hbi|exact (eq_sym hfx)].
    + rewrite nested_declaration_body_arity (ind_arity_eq ob) hbi.
      rewrite !rn_it_mkProd_or_LetIn mvp_params_context hfx.
      cbn. f_equal. exact (eq_sym mvp_params_fixed).
    + rewrite nested_declaration_body_sort (ind_type_sort_eq ob) hbi.
      rewrite mvp_params_context. reflexivity.
Qed.
Lemma mvp_swap_kn : sw kn = target.
Proof. by rewrite /sw /mvp_swap eqb_refl. Qed.

Lemma mvp_swap_to_target k : sw k = target -> k = kn.
Proof. intros h. apply (mvp_swap_injective kn target). fold sw. now rewrite h mvp_swap_kn. Qed.

Lemma mvp_lookup_target : lookup_env Σ0 target = None.
Proof. exact (lookup_env_fresh _ ftg). Qed.

Lemma mvp_rename_base : rename_agree sw Σ0 Σ0.
Proof.
  apply fresh_rename_agree; [exact wfΣ0|]. intros k hk. rewrite /sw /mvp_swap in hk.
  destruct (eqb_spec k kn) as [e|]; [subst k; exact (lookup_env_fresh _ fkn)|].
  destruct (eqb_spec k target) as [e|]; [subst k; exact mvp_lookup_target|congruence].
Qed.

Lemma mvp_agree : rename_agree sw Σs.1 Σt.1.
Proof.
  exact (rename_agree_arities_env sw Σ Σ0 kn target md mt mvp_rename_base mvp_swap_kn mvp_lookup_target
    mvp_rename_arities).
Qed.

Lemma mvp_prefix_agree : forall k m m', lookup_env Σs.1 k = Some (InductiveDecl m) ->
  lookup_env Σt.1 (sw k) = Some (InductiveDecl m') -> uniform_prefix (sw k) m' = uniform_prefix k m.
Proof.
  apply (prefix_agree_arities_env sw Σ0 Σ0 kn target md mt).
  - apply prefix_agree_on_fixed. intros k m h. split; [|exact h].
    apply mvp_swap_fixes. now rewrite h.
  - exact mvp_swap_kn.
  - exact mvp_swap_to_target.
  - exact (rma_npars _ _ _ mvp_rename_arities).
Qed.

Lemma mvp_rec_agree : rename_rec_agree sw Σs.1 Σt.1.
Proof.
  apply (rename_rec_agree_arities sw Σ0 kn target md mt mvp_swap_fixes mvp_swap_kn mvp_swap_to_target).
  - intros hb. rewrite /mt /mvp_compile /nested_declaration_block /= /mvp_originals /mvp_copies /mvp_keys hb.
    reflexivity.
  - exact (rma_finite _ _ _ mvp_rename_arities).
Qed.

Lemma mvp_fresh_target : NoDup (map fst Σt.1.(declarations)).
Proof.
  cbn. constructor.
  - intros hin. apply in_map_iff in hin as [[k' d] [e hin]]. cbn in e. subst k'.
    eapply Forall_forall in ftg; [|exact hin]. now apply ftg.
  - exact (NoDup_on_global_decls _ _ _ _ wfΣ0.2).
Qed.

Lemma mvp_typing_swap Γ t T : Σs ;;; Γ |- t : T -> Σt ;;; nested_map_context sw Γ |- rn t : rn T.
Proof.
  exact (typing_rename_inductives sw Σs.1 univs Σt.1 mvp_agree (mvp_swap_injective kn target)
    mvp_prefix_agree mvp_rec_agree mvp_fresh_target Γ t T).
Qed.

Lemma mvp_lift_typing_swap Γ j : lift_typing typing Σs Γ j ->
  lift_typing typing Σt (nested_map_context sw Γ) (judgment_map rn j).
Proof.
  intros h. apply (lt_rn sw Σs.1 univs Σt.1).
  eapply lift_typing_impl; [exact h|]. intros t T ht. exact (ht, mvp_typing_swap _ _ _ ht).
Qed.

Lemma mvp_wf_local_swap Γ : wf_local Σs Γ -> wf_local Σt (nested_map_context sw Γ).
Proof.
  exact (wf_local_rename_inductives sw Σs.1 univs Σt.1 mvp_agree (mvp_swap_injective kn target)
    mvp_prefix_agree mvp_rec_agree mvp_fresh_target Γ).
Qed.
(** *** Universes: the abstract instance acts as the identity *)

Local Notation uabs := (abstract_ind_instance mt).

Lemma mvp_wf_ext_wk : wf_ext_wk Σ.
Proof.
  split; [exact wfΣ0|]. cbn. move: hud. rewrite /univs. case: (ind_universes md) => [|ctx] h.
  - intros x hx. cbn in hx. now apply UnivConstraintSet.empty_spec in hx.
  - exact (on_udecl_on_udecl_prop Σ0 ctx h).
Qed.

Lemma mvp_sort_id s : wf_sort Σ s -> s@[uabs] = s.
Proof. intros h. exact (abstract_sort_identity Σ s mvp_wf_ext_wk h). Qed.

Lemma mvp_params_inst : subst_instance uabs md.(ind_params) = md.(ind_params).
Proof. exact (abstract_typed_context_identity Σ _ mvp_wf_ext_wk mvp_params_wf). Qed.

Lemma mvp_consistent : consistent_instance_ext Σt mt.(ind_universes) uabs.
Proof. exact (abstract_instance_consistent Σ mvp_wf_ext_wk). Qed.

Lemma mvp_target_declared j b : nth_error mt.(ind_bodies) j = Some b ->
  declared_inductive Σt (mkInd target j) (arities_decl mt) (arities_body b).
Proof.
  intros h. split.
  - rewrite /declared_minductive /lookup_env /=. now left.
  - cbn. rewrite nth_error_map h. reflexivity.
Qed.

Lemma mvp_params_len : #|mvp_params md| = #|md.(ind_params)|.
Proof. by rewrite /mvp_params List.length_rev length_map. Qed.

Lemma mvp_type_ind Ξ j b : nth_error mt.(ind_bodies) j = Some b -> b.(ind_indices) = [] ->
  wf_sort Σ b.(ind_sort) -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
  Σt ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ|) : tSort b.(ind_sort).
Proof.
  intros hb hi hs hw.
  have hci : ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) (mvp_params_at #|md.(ind_params)| #|Ξ|)
    (List.rev (ind_telescope (arities_decl mt) (arities_body b) uabs)).
  { rewrite /ind_telescope. cbn [arities_decl arities_body ind_params ind_indices].
    rewrite hi. change (ind_params mt) with (nested_binders_context (mvp_params md)).
    rewrite mvp_params_context /app_context app_nil_l mvp_params_inst.
    have e := nested_binders_extended (mvp_params md) #|Ξ|. rewrite mvp_params_context mvp_params_len in e.
    rewrite -e. exact (ctx_inst_params Σt _ _ mvp_params_assumption mvp_params_closed hw). }
  have ht := type_Ind Σt _ (mkInd target j) uabs _ _ _ hw (mvp_target_declared _ _ hb) mvp_consistent hci.
  change (ind_sort (arities_body b)) with (ind_sort b) in ht. now rewrite mvp_sort_id in ht.
Qed.

Lemma mvp_wf_sort_source Γ T s : Σs ;;; Γ |- T : tSort s -> wf_sort Σ s.
Proof. intros h. exact (typing_wf_sort mvp_wf_source h). Qed.

Lemma mvp_fixes_target_kn : fixes_names Σs.1 (fun k => if k == target then kn else k).
Proof.
  intros k hk. destruct (eqb_spec k target) as [e|]; [|reflexivity]. subst k. exfalso. apply hk.
  rewrite /lookup_env /=. destruct (eqb_spec target kn) as [e|_]; [congruence|].
  exact mvp_lookup_target.
Qed.

Lemma mvp_field_rename Γ t s : Σs ;;; Γ |- t : tSort s ->
  nested_map_names (mvp_rename kn target) t = rn t.
Proof.
  intros h. symmetry. apply mvp_swap_rename.
  exact (proj1 (typing_fixed Σs Γ t (tSort s) _ mvp_wf_source h mvp_fixes_target_kn)).
Qed.

Lemma mvp_params_app Ξ : nested_map_context sw (md.(ind_params) ,,, Ξ) = md.(ind_params) ,,, nested_map_context sw Ξ.
Proof.
  rewrite /app_context /nested_map_context /map_context map_app. f_equal. exact mvp_params_fixed.
Qed.
Lemma mvp_body_sort_wf i b : nth_error md.(ind_bodies) i = Some b -> wf_sort Σ b.(ind_sort).
Proof.
  intros hb. pose proof (mvp_source_body _ _ hb) as ob.
  destruct (onArity ob) as [_ [s' [ht _]]].
  have hu : is_true (wf_universes Σ (ind_type b)) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ) wfΣ0 ht))).
  rewrite (ind_arity_eq ob) in hu. destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu)) as [_ hu'].
  clear hu. rename hu' into hu.
  have [_ hu'] := andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu). cbn in hu'.
  now apply/wf_sort_reflect.
Qed.

Lemma mvp_params_wf_target : wf_local Σt md.(ind_params).
Proof.
  have h := PCUICWeakeningEnvTyp.weaken_wf_local Σ Σs.1 _ wfΣ0 (nested_arities_extends Σ kn md) mvp_wf_source mvp_params_wf.
  have h' := mvp_wf_local_swap _ (h gcc). rewrite /nested_map_context mvp_params_fixed in h'. exact h'.
Qed.

Local Notation D := Σ0.(declarations).
Local Notation o := #|mvp_originals D kn target md|.

Lemma mvp_params_wf_src : wf_local Σs md.(ind_params).
Proof.
  exact (PCUICWeakeningEnvTyp.weaken_wf_local Σ Σs.1 _ wfΣ0 (nested_arities_extends Σ kn md) mvp_wf_source mvp_params_wf).
Qed.

Lemma mvp_src_oki_sound ud u : mvp_src_oki md ud u -> consistent_instance_ext Σs ud u.
Proof.
  rewrite /mvp_src_oki. exact (mvp_mono_inst_sound Σs ud u).
Qed.

(** *** G4: typing facts of the source constructor conclusion *)

Lemma mvp_concl_typed i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  Σs ;;; md.(ind_params) ,,, c.(cstr_args) |- cstr_concl kn md i c : tSort b.(ind_sort).
Proof.
  intros hb hj.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  destruct (on_ctype oc) as [_ [s' [ht _]]]. rewrite (cstr_eq oc) in ht.
  have [T1 h1] := PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σs) (wfΣ := mvp_wf_source) _ [] _ _ _ ht.
  have [T2 h2] := PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σs) (wfΣ := mvp_wf_source) _ _ _ _ _ h1.
  rewrite app_context_nil_l in h2. rewrite /cstr_concl in h2 |- *.
  destruct (PCUICAlphaAdmissible.inversion_tInd h2) as (mdecl & idecl & hw & hd & hcons & hci).
  have hd' : declared_inductive Σs (mkInd kn i) (arities_decl md) (arities_body b).
  { split; [rewrite /declared_minductive /=; now left|]. cbn. rewrite nth_error_map hb. reflexivity. }
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := mvp_wf_source) hd') (declared_inductive_to_gen (wfΣ := mvp_wf_source) hd)) as [-> ->].
  have ht' := type_Ind Σs _ (mkInd kn i) _ _ _ _ hw hd' hcons hci.
  change (ind_sort (arities_body b)) with (ind_sort b) in ht'.
  change (abstract_ind_instance md) with uabs in ht' |- *.
  rewrite (mvp_sort_id _ (mvp_body_sort_wf _ _ hb)) in ht'. exact ht'.
Qed.

Lemma mvp_app_eq_len_r {A} (l1 l2 m1 m2 : list A) : #|l1| = #|l2| -> l1 ++ m1 = l2 ++ m2 -> m1 = m2.
Proof. intros hl e. have e1 := mvp_app_eq_len _ _ _ _ hl e. subst l2. exact (app_inv_head _ _ _ e). Qed.

Lemma mvp_cindices_rename i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  map (nested_map_names (mvp_rename kn target)) c.(cstr_indices) = map rn c.(cstr_indices).
Proof.
  intros hb hj. have h := mvp_field_rename _ _ _ (mvp_concl_typed _ _ _ _ hb hj).
  unfold cstr_concl in h. cbn [nested_map_names] in h.
  have h' := f_equal (fun t => match t with tInd _ _ a => a | _ => [] end) h.
  cbn beta iota in h'. rewrite !map_app in h'.
  refine (mvp_app_eq_len_r _ _ _ _ _ h'). now rewrite !length_map.
Qed.

Lemma mvp_args_rename i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  forall d, In d (List.rev c.(cstr_args)) -> nested_map_names (mvp_rename kn target) d.(decl_type) = rn d.(decl_type).
Proof.
  intros hb hj d hd.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  have hcI := nth_error_In _ _ hj. have hbI := nth_error_In _ _ hb.
  move: hsrc => /forallb_forall /(_ b hbI) /andP [_ /forallb_forall /(_ c hcI) /andP [hnd _]].
  have hbody := assumption_fields_none _ hnd.
  destruct (in_split _ _ hd) as (Ξ1 & Ξ2 & e).
  have hT := sorts_local_ctx_nth _ _ _ _ _ (on_cargs oc) Ξ1 d Ξ2 e (hbody d hd).
  destruct hT as [_ [s' [hty _]]]. exact (mvp_field_rename _ _ _ hty).
Qed.

(** Before the first genuine occurrence, the compiled fields are the
    swapped source fields. *)
Lemma mvp_leading_fields (A : context) g res q :
  (forall d, In d A -> nested_map_names (mvp_rename kn target) d.(decl_type) = rn d.(decl_type)) ->
  q + #|A| <= g ->
  nested_constructor_fields target uabs o (mvp_fields (mvp_original_field D kn target md g) q A res) =
  map (fun d => vass d.(decl_name) d.(decl_sort) (rn d.(decl_type))) A.
Proof.
  induction A as [|d A IH] in q |- *; intros hr hle; cbn [mvp_fields nested_constructor_fields map]; [reflexivity|].
  f_equal.
  - destruct (mvp_occurrence D kn target g q d.(decl_type)) as [ik|] eqn:ho.
    + exfalso. have [_ h] := mvp_occurrence_some _ _ _ _ _ _ _ ho. cbn in hle. lia.
    + rewrite /mvp_original_field ho. change (abstract_ind_instance mt) with (mvp_instance md).
      rewrite mvp_view_of_term_target. f_equal. apply hr. now left.
  - apply IH; [intros d' hd'; apply hr; now right|cbn in hle; lia].
Qed.

Lemma mvp_assumption_swap (Γ : context) : (forall d, In d Γ -> d.(decl_body) = None) ->
  map (fun d => vass d.(decl_name) d.(decl_sort) (rn d.(decl_type))) Γ = nested_map_context sw Γ.
Proof.
  induction Γ as [|[na [bd|] T sd] Γ IH]; cbn; intros h; [reflexivity| |].
  - now specialize (h _ (or_introl eq_refl)).
  - f_equal. apply IH. intros d hd. apply h. now right.
Qed.

(** For a constructor without genuine occurrence, the compiled field
    context is the swapped source field context. *)
Lemma mvp_original_fields_swap i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  #|c.(cstr_args)| <= mvp_first_occ D kn (List.rev c.(cstr_args)) ->
  List.rev (nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2) =
  nested_map_context sw c.(cstr_args).
Proof.
  intros hb hj hle. cbn [snd mvp_original_constructor].
  rewrite (mvp_leading_fields _ _ _ _ (mvp_args_rename _ _ _ _ hb hj)); [rewrite List.length_rev; cbn; lia|].
  rewrite map_rev List.rev_involutive. apply mvp_assumption_swap.
  have hcI := nth_error_In _ _ hj. have hbI := nth_error_In _ _ hb.
  move: hsrc => /forallb_forall /(_ b hbI) /andP [_ /forallb_forall /(_ c hcI) /andP [hnd _]].
  intros d hd. apply (assumption_fields_none _ hnd). now apply (in_rev (cstr_args c)) in hd.
Qed.

(** The indices of an original constructor ([ncc_indices]). *)
Lemma mvp_original_ncc_indices i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, List.rev (nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2))
    (skipn #|md.(ind_params)| (nested_constructor_result (mvp_original_constructor D kn target md c).2))
    (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| 0
      b.(ind_indices))).
Proof.
  intros hb hj.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  have hci := on_cindices oc.
  have eres : skipn #|md.(ind_params)| (nested_constructor_result (mvp_original_constructor D kn target md c).2) =
    map rn c.(cstr_indices).
  { cbn [snd mvp_original_constructor]. rewrite mvp_fields_result.
    rewrite skipn_all_app_eq; [by rewrite mvp_params_at_length|]. exact (mvp_cindices_rename _ _ _ _ hb hj). }
  rewrite eres.
  have [_ [_ hor]] := mvp_indexed_okb_spec _ _ _ _ hidx b (nth_error_In _ _ hb).
  destruct (ind_indices b) as [|d0 ids] eqn:hi.
  - cbn. cbn in hci. have hl := ctx_inst_length (cf := config.default_checker_flags) hci. cbn in hl.
    destruct (cstr_indices c); [apply ctx_inst_nil|discriminate].
  - have hle : #|cstr_args c| <= mvp_first_occ D kn (List.rev (cstr_args c)).
    { destruct hor as [h|h]; [discriminate|exact (h c (nth_error_In _ _ hj))]. }
    rewrite -hi. rewrite -hi in hci.
    have ef := mvp_original_fields_swap _ _ _ _ hb hj hle.
    have elen : #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| = #|cstr_args c|.
    { rewrite -List.length_rev ef /nested_map_context. apply map_context_length. }
    rewrite ef elen.
    rewrite -(mvp_indices_fixed _ _ hb) -rn_lift_context -map_rev.
    change (map (map_decl rn) ?Γ) with (map_context rn Γ). rewrite -/(nested_map_context sw _).
    rewrite -mvp_params_app.
    refine (rename_ctx_inst sw (fun Γ t T => lift_typing typing Σs Γ (TermTyp t T))
      (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) _ _ _ _ _ hci).
    intros t T h. exact (mvp_lift_typing_swap _ _ h).
Qed.

(** *** The fields of an original constructor *)

Lemma mvp_fields_typed (wfΣt : wf Σt.1) (A : context) (g : nat) (res : nat -> list term) (ri : nat) (s : sort)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σs (md.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> g <= #|Ξ1| ->
     mvp_occurrence D kn target g #|Ξ1| d.(decl_type) = None -> mvp_late_fieldb D kn md #|Ξ1| d)
  (hkey : forall Ξ1 d Ξ2 ind k, A = Ξ1 ++ d :: Ξ2 ->
     mvp_occurrence D kn target g #|Ξ1| d.(decl_type) = Some (ind, k) -> In k (mvp_keys D kn target md))
  (hsort : mvp_occ_sorts_okb D kn target g 0 A)
  (hres : forall Ξ, #|Ξ| = #|A| -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
     (#|A| <= g -> Ξ = nested_map_context sw (List.rev A)) ->
     nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξ) (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  (#|Ξ1| <= g -> Ξc = nested_map_context sw (List.rev Ξ1)) ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξc)
    (mvp_fields (mvp_original_field D kn target md g) #|Ξ1| T res).
Proof.
  induction T as [|d T IH]; intros Ξ1 Ξc eA hl hw hinv; cbn [mvp_fields].
  - rewrite app_nil_r in eA. subst A. apply hres; [exact hl|exact hw|exact hinv].
  - have hT' := hT Ξ1 d T eA.
    have hbd : d.(decl_body) = None. { apply hbody. rewrite eA. apply in_or_app. right. now left. }
    have hd' : A = (Ξ1 ++ [d]) ++ T by rewrite eA -app_assoc.
    have el : S #|Ξ1| = #|Ξ1 ++ [d]| by rewrite length_app /=; lia.
    pose proof hT' as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    destruct (mvp_occurrence D kn target g #|Ξ1| d.(decl_type)) as [[ind k]|] eqn:ho.
    + have ef : mvp_original_field D kn target md g #|Ξ1| d.(decl_type) =
        nfv_container ind k.1.2 k.2 (mvp_params_at (mvp_npars md) #|Ξ1|) [] (mvp_base D kn target md k + inductive_ind ind)
        by rewrite /mvp_original_field ho.
      destruct (mvp_occ_sorts_nth D kn target g 0 Ξ1 d T ind k ltac:(rewrite -eA; exact hsort) ho)
        as (cmd & bc & hcm & hbc & hs).
      have hk := hkey Ξ1 d T ind k eA ho.
      have hcb := mvp_compile_body D kn target md k cmd _ bc hk hcm hbc.
      set (j := #|ind_bodies md| + (mvp_base D kn target md k + inductive_ind ind)) in hcb.
      have hty' : Σt ;;; md.(ind_params) ,,, Ξc |- tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξc|) :
        tSort d.(decl_sort).
      { rewrite -hs. apply (mvp_type_ind Ξc j _ hcb); [reflexivity| |exact hw].
        cbn. rewrite hs. exact (mvp_wf_sort_source _ _ _ hty). }
      have eft : nested_field_target target uabs o (nfv_container ind k.1.2 k.2 (mvp_params_at (mvp_npars md) #|Ξ1|) []
        (mvp_base D kn target md k + inductive_ind ind)) = tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξc|).
      { cbn. rewrite app_nil_r hl /j /mvp_originals length_map. reflexivity. }
      have hlt := lift_typing_retype _ _ _ _ _ _ _ _ hT' hty'.
      rewrite ef. econstructor.
      * rewrite eft. exact hlt.
      * rewrite eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rewrite length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- intros h. exfalso. have [_ hle] := mvp_occurrence_some _ _ _ _ _ _ _ ho.
           rewrite length_app /= in h. lia.
    + have ef : mvp_original_field D kn target md g #|Ξ1| d.(decl_type) =
        mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) d.(decl_type))
        by rewrite /mvp_original_field ho.
      have eft : nested_field_target target uabs o
        (mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) d.(decl_type))) = rn d.(decl_type).
      { change (abstract_ind_instance mt) with (mvp_instance md). rewrite mvp_view_of_term_target.
        exact (mvp_field_rename _ _ _ hty). }
      have hlt : lift_typing typing Σt (md.(ind_params) ,,, Ξc) (j_vass_s d.(decl_name) (rn d.(decl_type)) d.(decl_sort)).
      { destruct (le_lt_dec g #|Ξ1|) as [hge|hgt]; cycle 1.
        - (* leading field: transported from the source [on_cargs] *)
          have eΞ := hinv ltac:(lia).
          have h := mvp_lift_typing_swap _ _ hT'. rewrite mvp_params_app -eΞ in h.
          cbn [judgment_map option_map j_term j_typ j_univ j_rel] in h. exact h.
        - (* late field: inferred in the parameters alone, then weakened *)
          move: (hlate Ξ1 d T eA hge ho). rewrite /mvp_late_fieldb. intros hlf. destruct (andb_prop _ _ hlf) as [el' hc].
          apply eqb_eq in el'.
          set T' := mvp_lower #|Ξ1| d.(decl_type) in el' hc.
          have hu : wf_universes Σs T'.
          { have h := proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source hty)).
            rewrite -el' wf_universes_lift in h. exact (h _ _). }
          have hs := mvp_check_sound _ _ Σs (fun k => mvp_ext_lookup_spec Σ kn md k) mvp_src_oki_sound
            _ _ _ hc mvp_params_wf_src hu.
          have h5 := mvp_typing_swap _ _ _ hs. rewrite /nested_map_context mvp_params_fixed in h5. cbn in h5.
          have h6 := weakening Σt md.(ind_params) Ξc _ _ wfΣt hw h5. cbn in h6.
          rewrite -el' nested_map_names_lift -hl.
          eapply lift_typing_retype; [exact hT'|]. apply h6. all: try exact _. all: try exact wfΣt. }
      rewrite ef. econstructor.
      * rewrite eft. exact hlt.
      * rewrite eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rewrite length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- intros hle. rewrite length_app /= in hle. have eΞ := hinv ltac:(lia).
           rewrite eΞ List.rev_app_distr /nested_map_context /map_context /=. f_equal.
           destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|reflexivity].
Qed.
(** *** [ncc_typed] for an original constructor *)

Theorem mvp_original_ncc_typed (wfΣt : wf Σt.1) (hord : mvp_order_okb D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  i b j c :
  nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o i b.(ind_sort) (nested_binders_context (mvp_params md))
    (mvp_original_constructor D kn target md c).2.
Proof.
  intros hb hj.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  have hcargs := on_cargs oc.
  move: hsrc => /forallb_forall /(_ b hbI) /andP [_ /forallb_forall /(_ c hcI) /andP [hnd _]].
  have hbody := assumption_fields_none _ hnd.
  rewrite mvp_params_context. cbn [snd mvp_original_constructor].
  change (md.(ind_params)) with (md.(ind_params) ,,, []).
  refine (mvp_fields_typed wfΣt (List.rev c.(cstr_args)) (mvp_first_occ D kn (List.rev c.(cstr_args))) _ i b.(ind_sort)
    _ _ _ _ _ _ (List.rev c.(cstr_args)) [] []
    eq_refl eq_refl _ _).
  - exact hbody.
  - intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rewrite e.
    apply in_or_app. right. now left.
  - intros Ξ1 d Ξ2 eA hle hn.
    apply (mvp_late_okb_spec D kn target md (proj1 (andb_prop _ _ hord)) b c hbI hcI #|Ξ1| d); [|exact hle|exact hn].
    rewrite eA nth_error_app2 // Nat.sub_diag. reflexivity.
  - intros Ξ1 d Ξ2 ind k eA ho. apply (mvp_keys_complete D kn target md b c #|Ξ1| d ind k hbI hcI); [|exact ho].
    rewrite eA nth_error_app2 // Nat.sub_diag. reflexivity.
  - move: hsorts => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI). exact.
  - intros Ξ hl hw hinv. have hc := mvp_compile_original_body D kn target md _ _ hb.
    have [_ [_ hor]] := mvp_indexed_okb_spec _ _ _ _ hidx b hbI.
    destruct (ind_indices b) as [|d0 ids] eqn:hi0.
    + (* index-free body: [type_Ind] on the parameters *)
      have hi : ind_indices b = [] by exact hi0.
      destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu' [_ oc']].
      have hl0 := ctx_inst_length (cf := config.default_checker_flags) (on_cindices oc'). rewrite hi /= in hl0.
      destruct (cstr_indices c); [|discriminate]. rewrite app_nil_r. constructor.
      rewrite -hl. apply (mvp_type_ind Ξ i _ hc); [| exact (mvp_body_sort_wf _ _ hb) |exact hw].
      transitivity (ind_indices b); [exact (mvp_original_body_indices _ _ hb)|exact hi].
    + (* indexed body, no genuine occurrence: swap the source conclusion *)
      have hle : #|cstr_args c| <= mvp_first_occ D kn (List.rev (cstr_args c)).
      { destruct hor as [h|h]; [discriminate|exact (h c hcI)]. }
      rewrite List.length_rev in hl.
      have eΞ := hinv ltac:(rewrite List.length_rev; exact hle). rewrite List.rev_involutive in eΞ. subst Ξ.
      constructor.
      have ht := mvp_typing_swap _ _ _ (mvp_concl_typed _ _ _ _ hb hj).
      rewrite mvp_params_app in ht. unfold cstr_concl in ht. cbn [nested_map_names] in ht. rewrite map_app in ht.
      change (nested_map_inductive sw (mkInd kn i)) with (mkInd (sw kn) i) in ht. rewrite mvp_swap_kn in ht.
      rewrite List.length_rev (mvp_cindices_rename _ _ _ _ hb hj).
      have e := nested_binders_extended (mvp_params md) #|cstr_args c|. rewrite mvp_params_context mvp_params_len in e.
      have hpars : map rn (mvp_params_at #|md.(ind_params)| #|cstr_args c|) = mvp_params_at #|md.(ind_params)| #|cstr_args c|.
      { rewrite /mvp_params_at map_map. reflexivity. }
      rewrite e hpars in ht. exact ht.
  - exact mvp_params_wf_target.
  - reflexivity.
Qed.
Lemma mvp_type_ind_src Ξ j b : nth_error md.(ind_bodies) j = Some b -> b.(ind_indices) = [] ->
  wf_local Σs (md.(ind_params) ,,, Ξ) ->
  Σs ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ|) : tSort b.(ind_sort).
Proof.
  intros hb hi hw.
  have hci : ctx_inst (typing Σs) (md.(ind_params) ,,, Ξ) (mvp_params_at #|md.(ind_params)| #|Ξ|)
    (List.rev (ind_telescope (arities_decl md) (arities_body b) uabs)).
  { rw /ind_telescope. cbn [arities_decl arities_body ind_params ind_indices].
    rw hi /app_context app_nil_l mvp_params_inst.
    have e := nested_binders_extended (mvp_params md) #|Ξ|. rw mvp_params_context mvp_params_len in e.
    rw -e. exact (ctx_inst_params Σs _ _ mvp_params_assumption mvp_params_closed hw). }
  have hd : declared_inductive Σs (mkInd kn j) (arities_decl md) (arities_body b).
  { split; [rw /declared_minductive /=; now left|]. cbn. rw nth_error_map hb. reflexivity. }
  have hc : consistent_instance_ext Σs (arities_decl md).(ind_universes) uabs
    by exact (abstract_instance_consistent Σ mvp_wf_ext_wk).
  have ht := type_Ind Σs _ (mkInd kn j) uabs _ _ _ hw hd hc hci.
  change (ind_sort (arities_body b)) with (ind_sort b) in ht. rw (mvp_sort_id _ (mvp_body_sort_wf _ _ hb)) in ht. exact ht.
Qed.

(** *** The copy constructors (step (b3)) *)

(** G2: the universe instance of a key is consistent: it is the instance of
    a typed occurrence of the container in a source field. *)
Lemma mvp_key_consistent k cmd : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  consistent_instance_ext Σ cmd.(ind_universes) k.1.2.
Proof.
  intros hk hcm.
  destruct (mvp_keys_inv D kn target md k hk) as (b & c & Ξ1 & d & Ξ2 & ind & args & hb & hc & e & hd & hm & hne).
  destruct (In_nth_error _ _ hb) as [i hi]. destruct (In_nth_error _ _ hc) as [j hj].
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hi))) as [cu [_ oc]].
  move: (hsrc) => /forallb_forall /(_ b hb) /andP [_ /forallb_forall /(_ c hc) /andP [hnd _]].
  have hbody := assumption_fields_none _ hnd.
  have hbd : d.(decl_body) = None by apply hbody; rewrite e; apply in_or_app; right; now left.
  destruct (sorts_local_ctx_nth _ _ _ _ _ (on_cargs oc) Ξ1 d Ξ2 e hbd) as [_ [s [hty _]]].
  cbn in hty. rewrite hd in hty.
  destruct (PCUICAlphaAdmissible.inversion_tInd hty) as [mdecl [idecl [_ [[hdm _] [hu _]]]]].
  have e' : mdecl = cmd.
  { move: hdm hcm. rewrite /declared_minductive /mvp_container /lookup_env /= hm.
    move=> [h|h] hl; [injection h as eh _; now elim hne|].
    have h' : declared_minductive Σ0 k.1.1 mdecl by exact h.
    move: (declared_minductive_to_gen (wfΣ := wfΣ0) h'). rewrite /declared_minductive_gen /lookup_env.
    move: hl. destruct (lookup_global D k.1.1) as [[|cc]|] eqn:e0 => //; intros [= ->] [= ->]. reflexivity. }
  subst mdecl. exact hu.
Qed.

Section Copy.
Context (k : mvp_key) (cmd : mutual_inductive_body)
  (hk : In k (mvp_keys D kn target md)) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_okb target md k cmd = true).
Let C := k.1.1.
Let ui := k.1.2.
Let Σc := arities_env (Σ0, cmd.(ind_universes)) C cmd.

Lemma copy_declared : declared_minductive Σ0 C cmd.
Proof.
  have h := hcm. unfold declared_minductive, C. unfold mvp_container in h. apply lookup_global_Some_if_In.
  destruct (lookup_global (declarations Σ0) k.1.1) as [[]|]; congruence.
Qed.

Lemma copy_container : nested_container cmd #|k.2|.
Proof.
  destruct (mvp_keys_ok D kn target md hsrc k hk) as [[cmd' [e h]] _]. rewrite hcm in e.
  injection e as <-. exact h.
Qed.

Lemma copy_onI : on_inductive (lift_typing typing) (Σ0, cmd.(ind_universes)) C cmd.
Proof. exact (on_declared_minductive wfΣ0 copy_declared). Qed.

Lemma copy_params_closed : closed_ctx cmd.(ind_params).
Proof. exact (closed_wf_local (Σ := (Σ0, cmd.(ind_universes))) wfΣ0 (onParams copy_onI)). Qed.

(** G2: the container's staged typing, read at the occurrence instance. *)
Lemma copy_inst_typing Γ t T : cmd.(ind_bodies) <> [] -> Σc ;;; Γ |- t : T -> Σ ;;; Γ@[ui] |- t@[ui] : T@[ui].
Proof. intros hne ht. exact (@poly_complete_typing _ _ _ pst gcc Σ0 univs C cmd Γ t T ui wfΣ0 copy_declared hne hcons ht). Qed.

Lemma copy_swap_target : sw target = kn.
Proof. rw /sw /mvp_swap. case: eqb_spec => [h|_]; [congruence|]. now rw eqb_refl. Qed.

Lemma copy_params_src : wf_local Σs md.(ind_params).
Proof.
  exact (PCUICWeakeningEnvTyp.weaken_wf_local Σ Σs.1 _ wfΣ0 (nested_arities_extends Σ kn md) mvp_wf_source mvp_params_wf).
Qed.

Lemma copy_arg_src a p : mvp_arg_okb target md ui a p = true ->
  rn (rn a) = a ×
  (p.(decl_type)@[ui] = tSort (match p.(decl_type)@[ui] with tSort s => s | _ => Sort.type0 end) ×
  Σs ;;; md.(ind_params) |- rn a : tSort (match p.(decl_type)@[ui] with tSort s => s | _ => Sort.type0 end)).
Proof.
  destruct a; try discriminate. destruct ind as [m j]. rw /mvp_arg_okb /=.
  destruct (m == target) eqn:e1; [|discriminate]. apply eqb_eq in e1. subst m.
  match goal with |- context [?x == mvp_instance md] => destruct (x == mvp_instance md) eqn:e2 end; [|discriminate].
  apply eqb_eq in e2. subst.
  destruct (args == _) eqn:e3; [|discriminate]. apply eqb_eq in e3. subst args. cbn.
  destruct (nth_error md.(ind_bodies) j) as [b|] eqn:hb; [|discriminate].
  move=> /andP [e ehi]. apply eqb_eq in e. rw e.
  have hbi : b.(ind_indices) = [] by destruct (ind_indices b).
  have hpars : map rn (mvp_params_at #|md.(ind_params)| 0) = mvp_params_at #|md.(ind_params)| 0.
  { rw /mvp_params_at map_map. reflexivity. }
  rw /nested_map_inductive /= copy_swap_target hpars mvp_swap_kn hpars.
  split; [reflexivity|split; [reflexivity|]].
  change (mvp_instance md) with uabs.
  change md.(ind_params) with (md.(ind_params) ,,, []).
  exact (mvp_type_ind_src [] j b hb hbi copy_params_src).
Qed.

Lemma copy_args_all : All2 (fun a p => mvp_arg_okb target md ui a p = true × is_assumption p) (List.rev k.2) cmd.(ind_params).
Proof.
  have hass : All (fun d => is_assumption d) cmd.(ind_params).
  { move: copy_container. rw /nested_container => /andP [/andP [_ h] _]. exact (forallb_All _ _ h). }
  have h := All2_rev _ _ _ _ _ (forallb2_All2 hargs). rw List.rev_involutive in h.
  exact (All2_All_mix_right hass h).
Qed.

Lemma copy_args_inv : map rn (map rn (List.rev k.2)) = List.rev k.2.
Proof.
  rw map_map. have h := copy_args_all. induction h as [|a p l ps [ha _] _ IH]; [reflexivity|].
  cbn. rw IH (copy_arg_src a p ha).1. reflexivity.
Qed.

Lemma copy_subslet_src : subslet Σs md.(ind_params) (map rn (List.rev k.2)) cmd.(ind_params)@[ui].
Proof.
  apply subslet_sorts. apply All2_map_left. rw /subst_instance /subst_instance_context /map_context_su.
  apply All2_map_right. apply (All2_impl copy_args_all). intros a p [ha hp].
  destruct (copy_arg_src a p ha) as [_ [e ht]]. split.
  - destruct p as [na [bd|] ty s]; easy.
  - eexists. split; [exact e|exact ht].
Qed.

Lemma copy_lead Ξ T s :
  Σ ;;; cmd.(ind_params)@[ui] ,,, Ξ |- T : tSort s ->
  Σt ;;; md.(ind_params) ,,, subst_context (List.rev k.2) 0 Ξ |- subst (List.rev k.2) #|Ξ| T : tSort s.
Proof.
  intros h1.
  have [hTf _] := typing_fixed Σ _ _ _ sw wfΣ0 h1 mvp_swap_fixes.
  have hwl := typing_wf_local h1.
  have hΓf := env_prop_wf_local fixed_env_prop Σ wfΣ0 _ hwl sw mvp_swap_fixes.
  have hcl := closed_wf_local (Σ := Σ) wfΣ0 hwl.
  have hTcl := subject_closed (Σ := Σ) (wfΣ := wfΣ0) h1.
  have h2 : Σs ;;; [] ,,, (cmd.(ind_params)@[ui] ,,, Ξ) |- T : tSort s.
  { rw app_context_nil_l. exact (weakening_env_typing Σ _ _ _ h1 Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have hw : wf_local Σs ([] ,,, md.(ind_params)) by rw app_context_nil_l; exact copy_params_src.
  have h3 := weakening_typing (gcc := gcc) (wfΣ := mvp_wf_source) hw h2.
  rw (closed_ctx_lift _ _ _ hcl) (lift_closed _ _ _ hTcl) /= app_context_nil_l app_context_assoc in h3.
  have h4 := substitution (gcc := gcc) (wfΣ := mvp_wf_source) (Γ := md.(ind_params)) (Γ' := cmd.(ind_params)@[ui]) (Δ := Ξ) copy_subslet_src h3.
  specialize (h4 pst). cbn in h4. have h5 := mvp_typing_swap _ _ _ h4.
  rw mvp_params_app /nested_map_context nested_map_names_subst_context nested_map_names_subst copy_args_inv hTf in h5.
  move: hΓf. rw /app_context /map_context map_app => hΓf.
  destruct (app_inj_length_l _ _ _ _ hΓf (length_map _ _)) as [hΞ _].
  rw /map_context in h5. rw hΞ in h5. exact h5.
Qed.

(** G1 x G2: a container typing in the container's own universe context
    ([Σu]), read at the key instance. Late container fields are checked
    there by [mvp_check] (their raw types may mention the container's
    abstract universe variables) and then instantiated. *)
Let Σu : global_env_ext := (Σ0, cmd.(ind_universes)).

Lemma copy_univ_typing Γ t T : cmd.(ind_bodies) <> [] -> Σc ;;; Γ |- t : T -> Σu ;;; Γ |- t : T.
Proof. intros hne ht. exact (typing_complete (Σ := Σu) wfΣ0 copy_declared hne ht). Qed.

Lemma copy_univ_inst Γ t T : Σu ;;; Γ |- t : T -> Σ ;;; Γ@[ui] |- t@[ui] : T@[ui].
Proof.
  intros ht.
  exact (typing_subst_instance_decl Σ Γ t T C (InductiveDecl cmd) ui wfΣ0
    (declared_minductive_to_gen (wfΣ := wfΣ0) copy_declared) ht hcons).
Qed.


Local Notation cls q t := (mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q t).

Lemma copy_classify_fixed q t : no_ind_occ C t -> cls q t = mk_fixed.
Proof.
  intros h. rw /mvp_classify.
  have hu : forall d t, no_ind_occ C t ->
    mvp_uniform_rec C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) d t = None.
  { intros d' [] ht; try reflexivity. cbn in ht |- *. destruct (inductive_mind _ == C) eqn:e; [|reflexivity].
    apply eqb_eq in e. rw e eqb_refl in ht. discriminate. }
  rw hu //. destruct t; try reflexivity. destruct (Sort.is_propositional _); [reflexivity|].
  cbn in h. move/andP: h => [_ h]. rw hu //.
Qed.

Lemma prod_dom_rel {Σ' : global_env_ext} {Γ na s1 s2 A B T} :
  Σ' ;;; Γ |- tProd na s1 s2 A B : T -> isSortRel s1 na.(binder_relevance).
Proof.
  intros h. remember (tProd na s1 s2 A B) as t eqn:et. induction h; try discriminate; [|eauto|eauto|eauto].
  injection et as -> -> -> -> ->.
  clear X. destruct l as [_ [s' [_ [[e r]]]]].
  cbn in e, r. subst s'. exact r.
Qed.

Lemma copy_classify_pi_shape q t na s1 s2 X b : cls q t = mk_pi na s1 s2 X b -> ∑ B, t = tProd na s1 s2 X B.
Proof.
  rw /mvp_classify. destruct mvp_uniform_rec; [discriminate|].
  destruct t as [| | | | |na' s1' s2' X' B| | | | | | | | | | |]; try discriminate.
  destruct Sort.is_propositional; [discriminate|]. destruct mvp_uniform_rec; [|discriminate].
  intros [= <- <- <- <- _]. now exists B.
Qed.

Lemma copy_late_typed (wfΣt : wf Σt.1) Ξc T s :
  mvp_copy_late_termb D cmd #|Ξc| T s -> wf_universes Σu T -> wf_local Σu cmd.(ind_params) ->
  wf_local Σt (md.(ind_params) ,,, Ξc) ->
  Σt ;;; md.(ind_params) ,,, Ξc |- subst (List.rev k.2) #|Ξc| T@[ui] : tSort s@[ui].
Proof.
  intros hl8 hu0 hwp hw. rw /mvp_copy_late_termb in hl8.
  destruct (andb_prop _ _ hl8) as [el' hc]. apply eqb_eq in el'.
  set (T' := mvp_lower #|Ξc| T) in el', hc.
  have hu : is_true (wf_universes Σu T') by rewrite -el' wf_universes_lift in hu0; exact hu0.
  have hs := mvp_check_sound (lookup_global D) mvp_mono_inst Σu (fun _ => eq_refl) (mvp_mono_inst_sound Σu)
    _ _ _ hc hwp hu.
  have hi := copy_univ_inst _ _ _ hs. cbn [subst_instance subst_instance_constr] in hi.
  change (cmd.(ind_params)@[ui]) with (cmd.(ind_params)@[ui] ,,, []) in hi.
  have h2 := copy_lead [] _ _ hi. cbn in h2.
  have h3 := weakening Σt md.(ind_params) Ξc _ _ wfΣt hw h2. cbn in h3.
  rewrite -el' PCUICUnivSubst.subst_instance_lift.
  rewrite -(commut_lift_subst_rec T'@[ui] (List.rev k.2) #|Ξc| 0 0); [lia|]. exact (h3 _).
Qed.

Lemma copy_body_shape b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  bc.(ind_indices) = [] /\ forall c, In c bc.(ind_ctors) -> c.(cstr_indices) = [] /\ nondep_fields 0 (List.rev c.(cstr_args)).
Proof.
  intros hb. move: copy_container. rw /nested_container => /andP [_ /forallb_forall /(_ bc (nth_error_In _ _ hb))].
  move=> /andP [/andP [hi _] hc]. split; [by destruct ind_indices|].
  intros c hcI. move: hc => /forallb_forall /(_ c hcI) /andP [hci hnd]. split; [by destruct cstr_indices|exact hnd].
Qed.

Lemma copy_body_sort_wf b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc -> wf_sort Σ bc.(ind_sort)@[ui].
Proof.
  intros hb. pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb) as ob.
  destruct (onArity ob) as [_ [s' [ht0 _]]].
  have ht := typing_subst_instance_decl Σ [] (ind_type bc) (tSort s') C (InductiveDecl cmd) ui wfΣ0 (declared_minductive_to_gen (wfΣ := wfΣ0) copy_declared) ht0 hcons.
  specialize (ht pst gcc).
  have hu : is_true (wf_universes Σ (ind_type bc)@[ui]) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ) wfΣ0 ht))).
  rw (ind_arity_eq ob) !PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn in hu. destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu)) as [_ hu'].
  clear hu. rename hu' into hu.
  rw (proj1 (copy_body_shape _ _ hb)) in hu. cbn in hu.
  now apply/wf_sort_reflect.
Qed.

Lemma copy_fields_typed (wfΣt : wf Σt.1) (A : context) (res : nat -> list term) (ri : nat) (s : sort)
  (hne : cmd.(ind_bodies) <> [])
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     forallb (fun e => no_ind_occ C e.(decl_type)) Ξ1 = false -> mvp_copy_late_fieldb D cmd #|Ξ1| d)
  (hrec : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) = false ->
     (∑ b cb, (cls #|Ξ1| d.(decl_type) = mk_rec b) × ((nth_error cmd.(ind_bodies) b = Some cb) ×
       (cb.(ind_sort) = d.(decl_sort)))) +
     (∑ na s1 s2 X b cb, (cls #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b) × (nth_error cmd.(ind_bodies) b = Some cb) ×
       (cb.(ind_sort) = s2) × (Sort.sort_of_product s1 s2 = d.(decl_sort)) × mvp_copy_late_termb D cmd #|Ξ1| X s1))
  (hres : forall Ξ, #|Ξ| = #|A| -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
     nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξ) (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  ((forall e, In e Ξ1 -> no_ind_occ C e.(decl_type)) -> Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev Ξ1))) ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξc)
    (mvp_fields (mvp_copy_field D kn target md C cmd k) #|Ξ1| (mvp_inst_sorts ui T) res).
Proof.
  induction T as [|d T IH]; intros Ξ1 Ξc eA hl hw hinv; cbn [mvp_fields mvp_inst_sorts map].
  - rw app_nil_r in eA. subst A. apply hres; [exact hl|exact hw].
  - change (map _ T) with (mvp_inst_sorts ui T). cbn [decl_name decl_sort decl_type].
    have hT' := hT Ξ1 d T eA.
    have hbd : d.(decl_body) = None. { apply hbody. rw eA. apply in_or_app. right. now left. }
    have hd' : A = (Ξ1 ++ [d]) ++ T by rw eA -app_assoc.
    have el : S #|Ξ1| = #|Ξ1 ++ [d]| by rw length_app /=; lia.
    pose proof hT' as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    have htyi := copy_inst_typing _ _ _ hne hty.
    rw subst_instance_app_ctx in htyi. cbn [subst_instance subst_instance_constr] in htyi.
    destruct (no_ind_occ C d.(decl_type)) eqn:hno.
    + have ef : mvp_copy_field D kn target md C cmd k #|Ξ1| d.(decl_type) =
        mvp_view_of_term target (mvp_instance md) (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui])
        by rw /mvp_copy_field copy_classify_fixed.
      have hty' : Σt ;;; md.(ind_params) ,,, Ξc |- subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui] : tSort d.(decl_sort)@[ui].
      { destruct (forallb (fun e => no_ind_occ C e.(decl_type)) Ξ1) eqn:hall.
        - have eΞ := hinv (fun e he => proj1 (forallb_forall _ _) hall e he).
          have h := copy_lead (subst_instance ui (List.rev Ξ1)) _ _ htyi.
          rw ?subst_instance_length ?List.length_rev ?length_rev -eΞ in h. exact h.
        - (* G1 late field, typed in the container's universe context, then instantiated (G2) *)
          have hl8 := hlate Ξ1 d T eA hno hall.
          have h1 := copy_univ_typing _ _ _ hne hty.
          have hu : is_true (wf_universes Σu d.(decl_type))
            by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 h1))).
          have hwp : wf_local Σu cmd.(ind_params) by exact (wf_local_app_l _ _ _ (typing_wf_local h1)).
          rewrite -hl in hl8.
          have h := copy_late_typed wfΣt Ξc d.(decl_type) d.(decl_sort) hl8 hu hwp hw.
          rewrite hl in h. exact h. }
      have eft : nested_field_target target uabs o
        (mvp_view_of_term target (mvp_instance md) (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui])) =
        subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui].
      { change (abstract_ind_instance mt) with (mvp_instance md). apply mvp_view_of_term_target. }
      have hlt := lift_typing_retype_inst _ _ _ _ _ _ _ _ ui hT' hty'.
      rw ef. econstructor.
      * rw eft. exact hlt.
      * rw eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rw length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- intros hall. have eΞ := hinv (fun e he => hall e ltac:(apply in_or_app; now left)).
           rw eΞ List.rev_app_distr /=. change (d :: List.rev Ξ1) with (List.rev Ξ1 ,, d).
           change (subst_instance ui (List.rev Ξ1 ,, d))
             with (subst_instance ui (List.rev Ξ1) ,, map_decl_su (subst_instance ui) (subst_instance ui) d).
           rw subst_context_snoc0 subst_instance_length List.length_rev. f_equal.
           destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|reflexivity].
    + destruct (hrec Ξ1 d T eA hno) as [(b & cb & hcl & hcb & hs)|(na & s1 & s2 & X & b & cb & hcl & hcb & hs2 & hsp & hlX)];
        cycle 1.
      { (* a recursive field [forall x : X, C ...] *)
        destruct (copy_classify_pi_shape _ _ _ _ _ _ _ hcl) as [B eB].
        have ef : mvp_copy_field D kn target md C cmd k #|Ξ1| d.(decl_type) =
          nfv_product na s1@[ui] s2@[ui] (subst (List.rev k.2) #|Ξ1| X@[ui])
            (nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (S #|Ξ1|)) [] (mvp_base D kn target md k + b))
          by rw /mvp_copy_field hcl.
        have hcb' := mvp_compile_body D kn target md k cmd _ cb hk hcm hcb.
        set (j := #|ind_bodies md| + (mvp_base D kn target md k + b)) in hcb'.
        have h1 := copy_univ_typing _ _ _ hne hty.
        have hwp : wf_local Σu cmd.(ind_params) by exact (wf_local_app_l _ _ _ (typing_wf_local h1)).
        have hu : is_true (wf_universes Σu d.(decl_type)) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 h1))).
        rewrite eB in hu. cbn in hu. destruct (andb_prop _ _ hu) as [hus1 hu1]; destruct (andb_prop _ _ hu1) as [hus2 hu2]; destruct (andb_prop _ _ hu2) as [huX huB].
        rewrite -hl in hlX.
        have hX := copy_late_typed wfΣt Ξc X s1 hlX huX hwp hw. rewrite hl in hX.
        have hr : isSortRel s1@[ui] na.(binder_relevance) by rewrite eB in htyi; exact (prod_dom_rel htyi).
        set (X' := subst (List.rev k.2) #|Ξ1| X@[ui]) in ef, hX |- *.
        have hlX' : lift_typing typing Σt (md.(ind_params) ,,, Ξc) (j_vass_s na X' s1@[ui]).
        { split; [exact tt|]. exists s1@[ui]. split; [exact hX|]. constructor. split; [reflexivity|exact hr]. }
        have hw' : wf_local Σt (md.(ind_params) ,,, (vass na s1@[ui] X' :: Ξc)) by apply localenv_cons_abs; [exact hw|exact hlX'].
        have hwf2 : wf_sort Σ s2@[ui] by rw -hs2; exact (copy_body_sort_wf _ _ hcb).
        have hB : Σt ;;; md.(ind_params) ,,, (vass na s1@[ui] X' :: Ξc) |-
          tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|vass na s1@[ui] X' :: Ξc|) : tSort s2@[ui].
        { rw -hs2. apply (mvp_type_ind _ j _ hcb'); [reflexivity| |exact hw']. cbn. rw hs2. exact hwf2. }
        have hty' : Σt ;;; md.(ind_params) ,,, Ξc |-
          tProd na s1@[ui] s2@[ui] X' (tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (S #|Ξc|))) : tSort d.(decl_sort)@[ui].
        { rw -hsp. rewrite (PCUICUnivSubst.product_subst_instance ui s1 s2 : (Sort.sort_of_product s1 s2)@[ui] = Sort.sort_of_product s1@[ui] s2@[ui]).
          apply type_Prod; [exact hlX'|exact hB]. }
        have eft : nested_field_target target uabs o (nfv_product na s1@[ui] s2@[ui] X'
          (nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (S #|Ξ1|)) [] (mvp_base D kn target md k + b))) =
          tProd na s1@[ui] s2@[ui] X' (tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (S #|Ξc|))).
        { cbn. rw app_nil_r hl /j /mvp_originals length_map. reflexivity. }
        have hlt := lift_typing_retype_inst _ _ _ _ _ _ _ _ ui hT' hty'.
        rw ef. econstructor.
        * rw eft. exact hlt.
        * rw eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
          -- exact hd'.
          -- cbn. rw length_app /=. lia.
          -- apply localenv_cons_abs; [exact hw|exact hlt].
          -- intros h. exfalso. have := h d ltac:(apply in_or_app; right; now left). now rw hno. }
      have ef : mvp_copy_field D kn target md C cmd k #|Ξ1| d.(decl_type) =
        nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) #|Ξ1|) [] (mvp_base D kn target md k + b)
        by rw /mvp_copy_field hcl.
      have hcb' := mvp_compile_body D kn target md k cmd _ cb hk hcm hcb.
      set (j := #|ind_bodies md| + (mvp_base D kn target md k + b)) in hcb'.
      have hwf : wf_sort Σ d.(decl_sort)@[ui].
      { apply (mvp_wf_sort_source (cmd.(ind_params)@[ui] ,,, subst_instance ui (List.rev Ξ1)) d.(decl_type)@[ui]).
        exact (weakening_env_typing Σ _ _ _ htyi Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
      have hty' : Σt ;;; md.(ind_params) ,,, Ξc |- tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξc|) :
        tSort d.(decl_sort)@[ui].
      { rw -hs. apply (mvp_type_ind Ξc j _ hcb'); [reflexivity| |exact hw]. cbn. rw hs. exact hwf. }
      have eft : nested_field_target target uabs o (nfv_container (mkInd C b) k.1.2 k.2
        (mvp_params_at (mvp_npars md) #|Ξ1|) [] (mvp_base D kn target md k + b)) =
        tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξc|).
      { cbn. rw app_nil_r hl /j /mvp_originals length_map. reflexivity. }
      have hlt := lift_typing_retype_inst _ _ _ _ _ _ _ _ ui hT' hty'.
      rw ef. econstructor.
      * rw eft. exact hlt.
      * rw eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rw length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- intros h. exfalso. have := h d ltac:(apply in_or_app; right; now left). now rw hno.
Qed.


Theorem copy_ncc_typed (wfΣt : wf Σt.1) (hrf : mvp_ctors_allb cmd (mvp_rec_fields_okb C cmd 0) = true)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_copy_orderb D C cmd = true)
  b0 bc j c : nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (mvp_base D kn target md k + b0)) bc.(ind_sort)@[ui]
    (nested_binders_context (mvp_params md)) (mvp_copy_constructor D kn target md C cmd k c).2.
Proof.
  intros hb hj.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hne : cmd.(ind_bodies) <> [] by intros e; rw e nth_error_nil in hb; discriminate.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb)))
    as [cu [_ oc]].
  have hcargs := on_cargs oc.
  destruct (proj2 (copy_body_shape _ _ hb) c hcI) as [hnil hnd].
  have hbody := nondep_fields_assumption _ _ hnd.
  rw mvp_params_context. cbn [snd mvp_copy_constructor]. rw mvp_inst_sorts_rev.
  change (md.(ind_params)) with (md.(ind_params) ,,, []).
  refine (copy_fields_typed wfΣt (List.rev c.(cstr_args)) _ _ bc.(ind_sort)@[ui] hne _ _ _ _ _ (List.rev c.(cstr_args)) [] []
    eq_refl eq_refl _ _).
  - exact hbody.
  - intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rw e.
    apply in_or_app. right. now left.
  - intros Ξ1 d Ξ2 eA hd hf. exact (mvp_copy_orderb_spec D C cmd hro bc c hbI hcI Ξ1 d Ξ2 eA hd hf).
  - intros Ξ1 d Ξ2 eA hd.
    have hn : nth_error (List.rev c.(cstr_args)) #|Ξ1| = Some d by rw eA nth_error_app2 // Nat.sub_diag.
    destruct (cls #|Ξ1| d.(decl_type)) as [b|na s1 s2 X b| ] eqn:hcl.
    + left. destruct (nth_error cmd.(ind_bodies) b) as [cb|] eqn:hcb.
      * exists b, cb. split; [reflexivity|split; [exact hcb|]].
        destruct (proj1 (mvp_rec_sorts_okb_spec C cmd 0 _) (proj1 (mvp_ctors_allb_spec cmd _) hrs bc c hbI hcI) _ d b hn hcl)
          as [cb' [e1 e2]]. congruence.
      * exfalso.
        destruct (proj1 (mvp_rec_sorts_okb_spec C cmd 0 _) (proj1 (mvp_ctors_allb_spec cmd _) hrs bc c hbI hcI) _ d b hn hcl)
          as [cb' [e1 e2]]. congruence.
    + right. have hpi := mvp_copy_orderb_pi D C cmd hro bc c hbI hcI Ξ1 d Ξ2 na s1 s2 X b eA hcl.
      destruct (nth_error cmd.(ind_bodies) b) as [cb|] eqn:hcb.
      * destruct hpi as [hlX hex].
        have [e1 e2] : cb.(ind_sort) = s2 /\ Sort.sort_of_product s1 s2 = d.(decl_sort).
        { destruct hex as (cb' & hcb' & e1 & e2). injection hcb' as ->. now split. }
        exists na, s1, s2, X, b, cb. exact (eq_refl, (hcb, (e1, (e2, hlX)))).
      * exfalso. destruct hpi as [_ hex]. destruct hex as (cb' & hcb' & _). congruence.
    + exfalso.
      destruct (proj1 (mvp_rec_fields_okb_spec C cmd 0 _) (proj1 (mvp_ctors_allb_spec cmd _) hrf bc c hbI hcI) _ d hn)
        as [h|h]; [congruence|]. cbn in h. congruence.
  - intros Ξ hl hw. constructor.
    have hc := mvp_compile_body D kn target md k cmd _ bc hk hcm hb.
    rw -hl. apply (mvp_type_ind Ξ _ _ hc); [reflexivity| exact (copy_body_sort_wf _ _ hb) |exact hw].
  - exact mvp_params_wf_target.
  - intros _. reflexivity.
Qed.

End Copy.

(** *** [ncc_typed] for a copy constructor, from the checked restrictions *)

Theorem mvp_copy_ncc_typed (wfΣt : wf Σt.1) (hord : mvp_order_okb D kn target md) (hcopy : mvp_copy_okb D kn target md)
  k cmd b0 bc j c : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (mvp_base D kn target md k + b0)) bc.(ind_sort)@[k.1.2]
    (nested_binders_context (mvp_params md)) (mvp_copy_constructor D kn target md k.1.1 cmd k c).2.
Proof.
  intros hk hcm hb hj.
  destruct (proj1 (mvp_copy_okb_spec D kn target md) hcopy k cmd hk hcm) as (_ & hargs & hrf & hrs).
  have hmono := mvp_key_consistent k cmd hk hcm.
  have hro := proj1 (mvp_containers_orderb_spec D kn target md) (proj2 (andb_prop _ _ hord)) k cmd hk hcm.
  exact (copy_ncc_typed k cmd hk hcm hmono (proj2 (mvp_args_okb_spec target md k cmd) hargs) wfΣt hrf hrs hro b0 bc j c hb hj).
Qed.
End Env.
