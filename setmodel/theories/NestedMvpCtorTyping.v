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
  PCUICGuardSpecification PCUICWeakeningEnvTyp PCUICWfUniverses PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICAbstractUniverseIdentity.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpTarget NestedMvpTyping NestedMutualSyntax
  ModelPCUICLemmas.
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

Lemma mvp_occ_sorts_nth Σ kn target q Ξ1 d Ξ2 ind k :
  mvp_occ_sorts_okb Σ kn target q (Ξ1 ++ d :: Ξ2) ->
  mvp_occurrence Σ kn target (q + #|Ξ1|) d.(decl_type) = Some (ind, k) ->
  ∑ cmd bc, (mvp_container Σ k = Some cmd) × (nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc) ×
    (bc.(ind_sort) = d.(decl_sort)).
Proof.
  induction Ξ1 as [|x Ξ1 IH] in q |- *; cbn.
  - rewrite Nat.add_0_r => /andP [h _] ho. rewrite ho in h.
    destruct (mvp_container Σ k) as [cmd|] eqn:e1; [|discriminate].
    destruct (nth_error (ind_bodies cmd) (inductive_ind ind)) as [bc|] eqn:e2; [|discriminate].
    exists cmd, bc. split; [reflexivity|split; [exact e2|]]. now apply/eqb_spec.
  - move/andP => [_ h] ho. apply (IH (S q) h). now rewrite Nat.add_succ_comm.
Qed.

Lemma mvp_occurrence_none Σ kn target q t : mvp_occurrence Σ kn target q t = None -> nested_occ Σ kn t = false.
Proof.
  rewrite /mvp_occurrence. destruct (nested_occ Σ kn t) eqn:e; [|easy].
  destruct t; cbn in e |- *; discriminate.
Qed.

Lemma mvp_occurrence_some Σ kn target q t ik : mvp_occurrence Σ kn target q t = Some ik -> nested_occ Σ kn t = true.
Proof. rewrite /mvp_occurrence. now destruct (nested_occ Σ kn t). Qed.

Lemma lift_typing_retype {cf : checker_flags} {gc : GuardChecker} (Σ1 Σ2 : global_env_ext) Γ1 Γ2 T T' s r :
  lift_typing typing Σ1 Γ1 (TypUnivRel T s r) -> Σ2 ;;; Γ2 |- T' : tSort s ->
  lift_typing typing Σ2 Γ2 (TypUnivRel T' s r).
Proof.
  intros [_ [s' [_ hb]]] ht. split; [exact tt|]. cbn in hb. destruct hb as [[e hr]]. subst s'.
  exists s. split; [exact ht|]. now constructor.
Qed.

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
  (hpa : forallb is_assumption md.(ind_params)).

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
  md.(ind_npars_rec) = #|md.(ind_params)| /\ (forall b, In b md.(ind_bodies) -> b.(ind_indices) = []).
Proof. exact (proj1 (mvp_block_okb_spec md) hblk). Qed.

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
  destruct mvp_block as (hf & hv & hr & hi).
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
    pose proof (mvp_source_body _ _ hb) as ob. have h0 := hi b0 (nth_error_In _ _ hb).
    rewrite /arities_body /rename_oib. f_equal. f_equal.
    + cbn. now rewrite h0.
    + rewrite nested_declaration_body_arity (ind_arity_eq ob) h0 rn_it_mkProd_or_LetIn mvp_params_context.
      cbn. f_equal. exact (eq_sym mvp_params_fixed).
    + rewrite nested_declaration_body_sort (ind_type_sort_eq ob) h0 mvp_params_context. reflexivity.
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
  rewrite (proj2 (proj2 (proj2 mvp_block)) b (nth_error_In _ _ hb)) in hu. cbn in hu.
  now apply/wf_sort_reflect.
Qed.

Lemma mvp_params_wf_target : wf_local Σt md.(ind_params).
Proof.
  have h := weaken_wf_local Σ Σs.1 _ wfΣ0 (nested_arities_extends Σ kn md) mvp_wf_source mvp_params_wf.
  have h' := mvp_wf_local_swap _ (h gcc). rewrite /nested_map_context mvp_params_fixed in h'. exact h'.
Qed.

Local Notation D := Σ0.(declarations).
Local Notation o := #|mvp_originals D kn target md|.

(** *** The fields of an original constructor *)

Lemma mvp_fields_typed (A : context) (res : nat -> list term) (ri : nat) (s : sort)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σs (md.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hord : forall Ξ1 d Ξ2 e, A = Ξ1 ++ d :: Ξ2 -> nested_occ D kn d.(decl_type) = false -> In e Ξ1 ->
     nested_occ D kn e.(decl_type) = false)
  (hkey : forall Ξ1 d Ξ2 ind k, A = Ξ1 ++ d :: Ξ2 ->
     mvp_occurrence D kn target #|Ξ1| d.(decl_type) = Some (ind, k) -> In k (mvp_keys D kn target md))
  (hsort : mvp_occ_sorts_okb D kn target 0 A)
  (hres : forall Ξ, #|Ξ| = #|A| -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
     nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξ) (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  ((forall e, In e Ξ1 -> nested_occ D kn e.(decl_type) = false) -> Ξc = nested_map_context sw (List.rev Ξ1)) ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξc)
    (mvp_fields (mvp_original_field D kn target md) #|Ξ1| T res).
Proof.
  induction T as [|d T IH]; intros Ξ1 Ξc eA hl hw hinv; cbn [mvp_fields].
  - rewrite app_nil_r in eA. subst A. apply hres; [exact hl|exact hw].
  - have hT' := hT Ξ1 d T eA.
    have hbd : d.(decl_body) = None. { apply hbody. rewrite eA. apply in_or_app. right. now left. }
    have hd' : A = (Ξ1 ++ [d]) ++ T by rewrite eA -app_assoc.
    have el : S #|Ξ1| = #|Ξ1 ++ [d]| by rewrite length_app /=; lia.
    pose proof hT' as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    destruct (mvp_occurrence D kn target #|Ξ1| d.(decl_type)) as [[ind k]|] eqn:ho.
    + have ef : mvp_original_field D kn target md #|Ξ1| d.(decl_type) =
        nfv_container ind k.1.2 k.2 (mvp_params_at (mvp_npars md) #|Ξ1|) [] (mvp_base D kn target md k + inductive_ind ind)
        by rewrite /mvp_original_field ho.
      destruct (mvp_occ_sorts_nth D kn target 0 Ξ1 d T ind k ltac:(rewrite -eA; exact hsort) ho)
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
        -- intros h. exfalso. have := h d ltac:(apply in_or_app; right; now left).
           now rewrite (mvp_occurrence_some _ _ _ _ _ _ ho).
    + have hno := mvp_occurrence_none _ _ _ _ _ ho.
      have eΞ := hinv (fun e => hord Ξ1 d T e eA hno).
      have ef : mvp_original_field D kn target md #|Ξ1| d.(decl_type) =
        mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) d.(decl_type))
        by rewrite /mvp_original_field ho.
      have eft : nested_field_target target uabs o
        (mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) d.(decl_type))) = rn d.(decl_type).
      { change (abstract_ind_instance mt) with (mvp_instance md). rewrite mvp_view_of_term_target.
        exact (mvp_field_rename _ _ _ hty). }
      have hlt := mvp_lift_typing_swap _ _ hT'. rewrite mvp_params_app -eΞ in hlt.
      cbn [judgment_map option_map j_term j_typ j_univ j_rel] in hlt.
      rewrite ef. econstructor.
      * rewrite eft. exact hlt.
      * rewrite eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rewrite length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- intros _. rewrite eΞ List.rev_app_distr /nested_map_context /map_context /=. f_equal.
           destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|reflexivity].
Qed.
(** *** [ncc_typed] for an original constructor *)

Theorem mvp_original_ncc_typed (hord : mvp_order_okb D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  i b j c :
  nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o i b.(ind_sort) (nested_binders_context (mvp_params md))
    (mvp_original_constructor D kn target md c).2.
Proof.
  intros hb hj.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  have hcargs := on_cargs oc.
  move: hsrc => /forallb_forall /(_ b hbI) /andP [_ /forallb_forall /(_ c hcI) /andP [/andP [hnil hnd] _]].
  have hbody := nondep_fields_assumption _ _ hnd.
  rewrite mvp_params_context. cbn [snd mvp_original_constructor].
  change (md.(ind_params)) with (md.(ind_params) ,,, []).
  refine (mvp_fields_typed (List.rev c.(cstr_args)) _ i b.(ind_sort) _ _ _ _ _ _ (List.rev c.(cstr_args)) [] []
    eq_refl eq_refl _ _).
  - exact hbody.
  - intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rewrite e.
    apply in_or_app. right. now left.
  - intros Ξ1 d Ξ2 e eA hd.
    destruct (proj1 (mvp_occ_orderb_spec D kn md) (proj1 (andb_prop _ _ hord)) b c hbI hcI) as (n & m & hfl).
    apply (repeat_order_prefix (fun d => nested_occ D kn d.(decl_type)) n m Ξ1 d Ξ2).
    + rewrite -eA. exact hfl.
    + exact hd.
  - intros Ξ1 d Ξ2 ind k eA ho. apply (mvp_keys_complete D kn target md b c #|Ξ1| d ind k hbI hcI); [|exact ho].
    rewrite eA nth_error_app2 // Nat.sub_diag. reflexivity.
  - move: hsorts => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI). exact.
  - intros Ξ hl hw. destruct (cstr_indices c); [|discriminate]. rewrite app_nil_r. constructor.
    have hc := mvp_compile_original_body D kn target md _ _ hb.
    rewrite -hl. apply (mvp_type_ind Ξ i _ hc); [reflexivity| exact (mvp_body_sort_wf _ _ hb) |exact hw].
  - exact mvp_params_wf_target.
  - reflexivity.
Qed.
End Env.
