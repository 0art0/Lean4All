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
From MetaRocq.PCUIC Require Import PCUICAbstractUniverseIdentity.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.PCUIC Require PCUICTelescopeWf.
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICInstConv.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpTarget NestedMvpTyping NestedMutualSyntax
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer.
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

(** G5: a term judgment (with the sort of its type) carried along a map of
    typings that sends sorts to sorts. *)
Lemma lift_TermTyp_map {cf : checker_flags} {gc : GuardChecker} (Σ1 Σ2 : global_env_ext) Γ1 Γ2 (f : term -> term) t T :
  (forall a A, Σ1 ;;; Γ1 |- a : A -> Σ2 ;;; Γ2 |- f a : f A) ->
  (forall s, ∑ s', f (tSort s) = tSort s') ->
  lift_typing typing Σ1 Γ1 (TermTyp t T) -> lift_typing typing Σ2 Γ2 (TermTyp (f t) (f T)).
Proof.
  intros hf hs [ht [s [hT hb]]]. split; [exact (hf _ _ ht)|].
  destruct (hs s) as [s' e]. exists s'. split; [rewrite -e; exact (hf _ _ hT)|].
  constructor. cbn. split; exact I.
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

(** G5: substituting the identity parameter instance below [i] binders is
    a lift of the free variables (used to read [mvp_index_tele]). *)
Lemma mvp_params_at_nth n d j : j < n -> nth_error (List.rev (mvp_params_at n d)) j = Some (tRel (d + j)).
Proof.
  intros hj. have hl : #|mvp_params_at n d| = n by rewrite /mvp_params_at length_map length_seq.
  rewrite (nth_error_rev (List.rev _) j); [rewrite List.length_rev; Lia.lia|].
  rewrite List.rev_involutive List.length_rev hl /mvp_params_at nth_error_map nth_error_seq.
  destruct (Nat.ltb_spec (n - S j) n) as [h|h]; [|Lia.lia]. cbn. f_equal. f_equal. Lia.lia.
Qed.

Lemma subst_params_at_lift n d i t : closedn (i + n) t ->
  subst (List.rev (mvp_params_at n d)) i t = lift d i t.
Proof.
  intros hc. rewrite PCUICSigmaCalculus.subst_inst_aux PCUICSigmaCalculus.lift_rename PCUICSigmaCalculus.rename_inst.
  apply (PCUICInstConv.inst_ext_closed _ _ (i + n)); [|exact hc].
  intros x hx. rewrite /PCUICSigmaCalculus.up /PCUICSigmaCalculus.ren /PCUICSigmaCalculus.lift_renaming.
  destruct (Nat.leb_spec i x) as [h|h]; [|reflexivity].
  rewrite /PCUICSigmaCalculus.subst_fn mvp_params_at_nth; [Lia.lia|]. cbn. f_equal. Lia.lia.
Qed.

(** G5: the index context of a copy is the container's index context under
    the key universe instance and the key parameter substitution. *)
Lemma mvp_copy_indices_context (k : mvp_key) b :
  (forall d, In d b.(ind_indices) -> d.(decl_body) = None) ->
  nested_binders_context (mvp_copy_indices k b) = subst_context (List.rev k.2) 0 (subst_instance k.1.2 b.(ind_indices)).
Proof.
  rewrite /nested_binders_context /mvp_copy_indices.
  induction (ind_indices b) as [|[na [bd|] T s] I IH]; intros ha; [reflexivity| |].
  { by have := ha _ (or_introl eq_refl). }
  cbn [List.rev]. rewrite mapi_app map_app List.rev_app_distr IH; [intros d hd; exact (ha d (or_intror hd))|].
  cbn. rewrite subst_context_snoc. rewrite List.length_rev Nat.add_0_r Nat.add_0_r.
  f_equal. rewrite /subst_decl /map_decl /nested_binder_decl /mvp_copy_index_binder /vass. cbn.
  now rewrite length_map.
Qed.

Lemma closed_ctx_subst s k (ctx : context) : closedn_ctx k ctx -> subst_context s k ctx = ctx.
Proof.
  induction ctx as [|d ctx IH] in k |- *; [reflexivity|].
  rewrite closedn_ctx_cons subst_context_snoc. move/andP => [hc hd].
  rewrite (IH _ hc). f_equal.
  destruct d as [na [b|] T s']; rewrite /subst_decl /map_decl; cbn in *;
    rewrite /test_decl in hd; cbn in hd.
  - move/andP: hd => [hb hT]. rewrite !subst_closedn //; rewrite Nat.add_comm //.
  - rewrite subst_closedn //; rewrite Nat.add_comm //.
Qed.

(** G5: the [i]-th entry of a closed context read as a telescope is closed
    under [i] binders. *)
Lemma closedn_ctx_rev_nth (I : context) i d : closedn_ctx 0 I -> nth_error (List.rev I) i = Some d ->
  closed_decl i d.
Proof.
  induction I as [|d' I IH] in i |- *; [now destruct i|].
  rewrite closedn_ctx_cons => /andP [hI hd]. cbn [List.rev].
  destruct (Nat.ltb_spec i #|List.rev I|) as [h|h].
  - rewrite nth_error_app1 //. exact (IH i hI).
  - rewrite nth_error_app2 //. destruct (i - #|List.rev I|) as [|m] eqn:e; cbn; [|now destruct m].
    intros [= <-]. rewrite List.length_rev in h e. have -> : i = #|I| by Lia.lia.
    exact hd.
Qed.

Lemma closed_tele_subst s (J : context) : closedn_ctx 0 J -> subst_telescope s 0 (List.rev J) = List.rev J.
Proof.
  intros hcl. rewrite /subst_telescope. apply nth_error_ext. intros i. rewrite nth_error_mapi.
  destruct (nth_error (List.rev J) i) as [d|] eqn:e; [|reflexivity]. cbn. f_equal.
  have hc := closedn_ctx_rev_nth _ _ _ hcl e.
  destruct d as [na [b|] T s']; rewrite /map_decl /test_decl /= in hc |- *.
  - move/andP: hc => [hb hT]. rewrite !subst_closedn //; rewrite Nat.add_0_r //.
  - rewrite subst_closedn //; rewrite Nat.add_0_r //.
Qed.

Lemma ctx_inst_forallb (P : context -> term -> term -> Type) Γ ts Δ (f : term -> bool) :
  (forall t T, P Γ t T -> f t) -> ctx_inst P Γ ts Δ -> forallb f ts.
Proof. intros hf ci. induction ci; cbn; [reflexivity| |exact IHci]. now rewrite (hf _ _ t0) IHci. Qed.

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
  - reflexivity.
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

(** Indexed version: the index arguments instantiate the (universe-instantiated)
    index telescope after the parameters. *)
Lemma mvp_type_iind Ξ j b idx : nth_error mt.(ind_bodies) j = Some b ->
  wf_sort Σ b.(ind_sort) -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
  ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) idx
    (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|Ξ|)) 0 (List.rev (subst_instance uabs b.(ind_indices)))) ->
  Σt ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ| ++ idx) : tSort b.(ind_sort).
Proof.
  intros hb hs hw hix.
  have hpar : ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) (mvp_params_at #|md.(ind_params)| #|Ξ|)
    (List.rev (subst_instance uabs md.(ind_params))).
  { rewrite mvp_params_inst.
    have e := nested_binders_extended (mvp_params md) #|Ξ|. rewrite mvp_params_context mvp_params_len in e.
    rewrite -e. exact (ctx_inst_params Σt _ _ mvp_params_assumption mvp_params_closed hw). }
  have hci : ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) (mvp_params_at #|md.(ind_params)| #|Ξ| ++ idx)
    (List.rev (ind_telescope (arities_decl mt) (arities_body b) uabs)).
  { rewrite /ind_telescope. cbn [arities_decl arities_body ind_params ind_indices].
    change (ind_params mt) with (nested_binders_context (mvp_params md)).
    rewrite mvp_params_context subst_instance_app_ctx /app_context List.rev_app_distr.
    apply ctx_inst_join; [exact hpar|exact hix|].
    rewrite mvp_params_inst. exact (assumption_context_rev_In _ mvp_params_assumption). }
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

(** G5 stage 2: the prefix form of the field context invariant. *)
Lemma mvp_prefix_eq (Ξc Ξ1 : context) g : #|Ξc| = #|Ξ1| -> #|Ξ1| <= g ->
  (∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g Ξ1))) -> Ξc = nested_map_context sw (List.rev Ξ1).
Proof.
  intros hl hle [Ξr e]. have ef : firstn g Ξ1 = Ξ1 by apply List.firstn_all2; lia.
  rewrite ef in e. subst Ξc. destruct Ξr as [|x Ξr]; [reflexivity|]. exfalso.
  rewrite length_app /nested_map_context /map_context length_map List.length_rev /= in hl. lia.
Qed.

Lemma mvp_prefix_firstn {X} (Ξ1 T : list X) g : g <= #|Ξ1| -> firstn g (Ξ1 ++ T) = firstn g Ξ1.
Proof. intros hle. rewrite List.firstn_app. have -> : g - #|Ξ1| = 0 by lia. now rewrite List.firstn_O app_nil_r. Qed.

Lemma mvp_prefix_cons (Ξc Ξ1 : context) d g x : g <= #|Ξ1| ->
  (∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g Ξ1))) ->
  ∑ Ξr, x :: Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g (Ξ1 ++ [d]))).
Proof. intros hle [Ξr e]. exists (x :: Ξr). rewrite mvp_prefix_firstn // e. reflexivity. Qed.

Lemma mvp_fields_typed (wfΣt : wf Σt.1) (A : context) (g : nat) (res : nat -> list term) (ri : nat) (s : sort)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σs (md.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> g <= #|Ξ1| ->
     mvp_occurrence D kn target g #|Ξ1| d.(decl_type) = None -> mvp_late_fieldb D kn md #|Ξ1| d)
  (hkey : forall Ξ1 d Ξ2 ind k, A = Ξ1 ++ d :: Ξ2 ->
     mvp_occurrence D kn target g #|Ξ1| d.(decl_type) = Some (ind, k) -> In k (mvp_keys D kn target md))
  (hsort : mvp_occ_sorts_okb D kn target g 0 A)
  (hocc : forall Ξ1 d Ξ2 ind k Ξc, A = Ξ1 ++ d :: Ξ2 ->
     mvp_occurrence D kn target g #|Ξ1| d.(decl_type) = Some (ind, k) -> #|Ξc| = #|Ξ1| ->
     wf_local Σt (md.(ind_params) ,,, Ξc) ->
     (∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A))) ->
     Σt ;;; md.(ind_params) ,,, Ξc |- nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| d.(decl_type)) :
       tSort d.(decl_sort))
  (hres : forall Ξ, #|Ξ| = #|A| -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
     (#|A| <= g -> Ξ = nested_map_context sw (List.rev A)) ->
     nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξ) (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  (∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g Ξ1))) ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξc)
    (mvp_fields (mvp_original_field D kn target md g) #|Ξ1| T res).
Proof.
  induction T as [|d T IH]; intros Ξ1 Ξc eA hl hw hinv; cbn [mvp_fields].
  - rewrite app_nil_r in eA. subst A. apply hres; [exact hl|exact hw|intros hle; exact (mvp_prefix_eq _ _ _ hl hle hinv)].
  - have hT' := hT Ξ1 d T eA.
    have hbd : d.(decl_body) = None. { apply hbody. rewrite eA. apply in_or_app. right. now left. }
    have hd' : A = (Ξ1 ++ [d]) ++ T by rewrite eA -app_assoc.
    have el : S #|Ξ1| = #|Ξ1 ++ [d]| by rewrite length_app /=; lia.
    pose proof hT' as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    destruct (mvp_occurrence D kn target g #|Ξ1| d.(decl_type)) as [[ind k]|] eqn:ho.
    + have [_ hle] := mvp_occurrence_some _ _ _ _ _ _ _ ho.
      have hpre : ∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A))
        by rewrite eA mvp_prefix_firstn //.
      have hty' := hocc Ξ1 d T ind k Ξc eA ho hl hw hpre.
      have hlt := lift_typing_retype _ _ _ _ _ _ _ _ hT' hty'.
      econstructor.
      * exact hlt.
      * rewrite el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rewrite length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- exact (mvp_prefix_cons _ _ _ _ _ hle hinv).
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
          have eΞ := mvp_prefix_eq Ξc Ξ1 g hl ltac:(lia) hinv.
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
        -- destruct (le_lt_dec g #|Ξ1|) as [hge|hgt]; [exact (mvp_prefix_cons _ _ _ _ _ hge hinv)|].
           exists []. have eΞ := mvp_prefix_eq Ξc Ξ1 g hl ltac:(lia) hinv.
           have ef1 : firstn g (Ξ1 ++ [d]) = Ξ1 ++ [d] by apply List.firstn_all2; rewrite length_app /=; lia.
           rewrite ef1 eΞ List.rev_app_distr /nested_map_context /map_context /=. f_equal.
           destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|reflexivity].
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

Lemma copy_icontainer : mvp_icontainer cmd /\ cmd.(ind_npars) = #|k.2|.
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
  { move: (proj1 copy_icontainer). rw /mvp_icontainer => /andP [/andP [_ h] _]. exact (forallb_All _ _ h). }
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

Lemma copy_lead_term Ξ t T :
  Σ ;;; cmd.(ind_params)@[ui] ,,, Ξ |- t : T ->
  Σt ;;; md.(ind_params) ,,, subst_context (List.rev k.2) 0 Ξ |- subst (List.rev k.2) #|Ξ| t : subst (List.rev k.2) #|Ξ| T.
Proof.
  intros h1.
  have [htf hTf] := typing_fixed Σ _ _ _ sw wfΣ0 h1 mvp_swap_fixes.
  have hwl := typing_wf_local h1.
  have hΓf := env_prop_wf_local fixed_env_prop Σ wfΣ0 _ hwl sw mvp_swap_fixes.
  have hcl := closed_wf_local (Σ := Σ) wfΣ0 hwl.
  have htcl := subject_closed (Σ := Σ) (wfΣ := wfΣ0) h1.
  have hTcl := type_closed (Σ := Σ) (wfΣ := wfΣ0) h1.
  have h2 : Σs ;;; [] ,,, (cmd.(ind_params)@[ui] ,,, Ξ) |- t : T.
  { rw app_context_nil_l. exact (weakening_env_typing Σ _ _ _ h1 Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have hw : wf_local Σs ([] ,,, md.(ind_params)) by rw app_context_nil_l; exact copy_params_src.
  have h3 := weakening_typing (gcc := gcc) (wfΣ := mvp_wf_source) hw h2.
  rw (closed_ctx_lift _ _ _ hcl) (lift_closed _ _ _ htcl) (lift_closed _ _ _ hTcl) /= app_context_nil_l app_context_assoc in h3.
  have h4 := substitution (gcc := gcc) (wfΣ := mvp_wf_source) (Γ := md.(ind_params)) (Γ' := cmd.(ind_params)@[ui]) (Δ := Ξ) copy_subslet_src h3.
  specialize (h4 pst). cbn in h4. have h5 := mvp_typing_swap _ _ _ h4.
  rw mvp_params_app /nested_map_context nested_map_names_subst_context !nested_map_names_subst copy_args_inv htf hTf in h5.
  move: hΓf. rw /app_context /map_context map_app => hΓf.
  destruct (app_inj_length_l _ _ _ _ hΓf (length_map _ _)) as [hΞ _].
  rw /map_context in h5. rw hΞ in h5. exact h5.
Qed.

Lemma copy_lead Ξ T s :
  Σ ;;; cmd.(ind_params)@[ui] ,,, Ξ |- T : tSort s ->
  Σt ;;; md.(ind_params) ,,, subst_context (List.rev k.2) 0 Ξ |- subst (List.rev k.2) #|Ξ| T : tSort s.
Proof. intros h. exact (copy_lead_term Ξ T (tSort s) h). Qed.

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


(** G5: copy index restriction.  The container's index context is checked
    alone ([mvp_ctx_check] in the empty context, so it cannot mention the
    container parameters); the copy's index context is then the container's
    under [ui] and is well formed after the target parameters. *)
Lemma copy_indices_wf b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_ctx_check (lookup_global D) mvp_mono_inst [] bc.(ind_indices) ->
  (nested_binders_context (mvp_copy_indices k bc) = subst_instance ui bc.(ind_indices)) ×
  wf_local Σ (md.(ind_params) ,,, nested_binders_context (mvp_copy_indices k bc)).
Proof.
  intros hb hc.
  pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb) as ob.
  destruct (onArity ob) as [_ [s' [ht0 _]]].
  have hu : is_true (wf_universes Σu (ind_type bc)) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 ht0))).
  rewrite (ind_arity_eq ob) in hu.
  destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu)) as [_ hu'].
  destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu')) as [hI _].
  have hI' : forallb (fun d => wf_universes Σu d.(decl_type)) bc.(ind_indices).
  { move: hI. rewrite /wf_ctx_universes. apply forallb_impl. intros d _.
    rewrite /wf_decl_universes /on_decl_universes. move/and3P => [_ h _]. exact h. }
  have hw := mvp_ctx_check_sound (lookup_global D) mvp_mono_inst Σu (fun _ => eq_refl) (mvp_mono_inst_sound Σu)
    [] _ hc localenv_nil hI'.
  rewrite app_context_nil_l in hw.
  have hcl : closedn_ctx 0 bc.(ind_indices) by exact (closed_wf_local (Σ := Σu) wfΣ0 (hw gc)).
  have e : nested_binders_context (mvp_copy_indices k bc) = subst_instance ui bc.(ind_indices).
  { rewrite mvp_copy_indices_context; [exact (mvp_ctx_check_assumptions _ _ _ _ hc)|].
    apply closed_ctx_subst. now rewrite closedn_subst_instance_context. }
  split; [exact e|]. rewrite e.
  have hwi : wf_local Σ (subst_instance ui bc.(ind_indices)).
  { exact (wf_local_subst_instance_decl Σ bc.(ind_indices) C (InductiveDecl cmd) ui wfΣ0
      (declared_minductive_to_gen (wfΣ := wfΣ0) copy_declared) (hw gc) hcons). }
  have h : wf_local Σ ([] ,,, md.(ind_params) ,,, lift_context #|md.(ind_params)| 0 (subst_instance ui bc.(ind_indices))).
  { apply (weakening_wf_local (Σ := Σ) (wfΣ := wfΣ0)); [rewrite app_context_nil_l; exact hwi|rewrite app_context_nil_l; exact mvp_params_wf]. }
  rewrite app_context_nil_l closed_ctx_lift in h; [now rewrite closedn_subst_instance_context|exact h].
Qed.

(** G5: an index instance checked in the container ([mvp_inst_check_sound],
    in [Σu]) read in the target, under the key universe instance and the
    key parameter substitution. *)
Lemma copy_lead_inst Ξ ts Δ :
  (forall d, In d Δ -> d.(decl_body) = None) ->
  ctx_inst (fun Γ t T => lift_typing typing Σu Γ (TermTyp t T)) (cmd.(ind_params) ,,, Ξ) ts Δ ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) (md.(ind_params) ,,, subst_context (List.rev k.2) 0 Ξ@[ui])
    (map (fun t => subst (List.rev k.2) #|Ξ| t@[ui]) ts)
    (mapi (fun i => map_decl (fun t => subst (List.rev k.2) (#|Ξ| + i) t@[ui])) Δ).
Proof.
  intros ha ci.
  have e : (fun t => subst (List.rev k.2) #|Ξ| t@[ui]) = (fun t => subst (List.rev k.2) (#|Ξ| + 0) t@[ui])
    by rw Nat.add_0_r.
  rw e.
  refine (ctx_inst_transport _ _ _ _ (fun n t => subst (List.rev k.2) (#|Ξ| + n) t@[ui]) _ _ ts Δ _ (tele_mapped_mapi _ _ ha) ci).
  - intros t0 T0 hj. refine (lift_TermTyp_map _ _ _ _ (fun t => subst (List.rev k.2) (#|Ξ| + 0) t@[ui]) _ _ _ _ hj).
    + intros a A ht. have hi := copy_univ_inst _ _ _ ht.
      rw subst_instance_app_ctx in hi. have h := copy_lead_term _ _ _ hi.
      rw subst_instance_length in h; rw Nat.add_0_r. exact h.
    + intros s. exists s@[ui]. reflexivity.
  - intros t0 n T0. rw !PCUICUnivSubst.subst_instance_subst /=.
    rw Nat.add_comm (Nat.add_comm _ (S n)) distr_subst_rec /= Nat.add_0_r. do 3 f_equal. lia.
Qed.

Lemma ctx_inst_weaken_ctx (Γ Ξ : context) ts Δ : wf Σt.1 -> wf_local Σt (Γ ,,, Ξ) ->
  (forall d, In d Δ -> d.(decl_body) = None) ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) Γ ts Δ ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) (Γ ,,, Ξ) (map (lift0 #|Ξ|) ts) (mapi (fun i => map_decl (lift #|Ξ| i)) Δ).
Proof.
  intros wfΣt hw ha ci.
  refine (ctx_inst_transport _ _ _ _ (fun n t => lift #|Ξ| n t) _ _ ts Δ _ (tele_mapped_mapi _ _ ha) ci).
  - intros t0 T0 hj. refine (lift_TermTyp_map _ _ _ _ (fun t => lift #|Ξ| 0 t) _ _ _ _ hj).
    + intros a A ht. exact (weakening Σt Γ Ξ a A wfΣt hw ht).
    + intros s. exists s. reflexivity.
  - intros t0 n T0. have := distr_lift_subst_rec T0 [t0] #|Ξ| n 0. rw !Nat.add_0_r /=.
    intros ->. f_equal. f_equal. lia.
Qed.

(** G5: the facts the copy index restriction gives about a container body. *)
Lemma copy_indices_facts b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_ctx_check (lookup_global D) mvp_mono_inst [] bc.(ind_indices) ->
  closedn_ctx 0 bc.(ind_indices) × (forallb (fun d => wf_universes Σu d.(decl_type)) bc.(ind_indices)) ×
  wf_local Σ (subst_instance ui bc.(ind_indices)).
Proof.
  intros hb hc.
  pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb) as ob.
  destruct (onArity ob) as [_ [s' [ht0 _]]].
  have hu : is_true (wf_universes Σu (ind_type bc)) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 ht0))).
  rewrite (ind_arity_eq ob) in hu.
  destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu)) as [_ hu'].
  destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu')) as [hI _].
  have hI' : forallb (fun d => wf_universes Σu d.(decl_type)) bc.(ind_indices).
  { move: hI. rewrite /wf_ctx_universes. apply forallb_impl. intros d _.
    rewrite /wf_decl_universes /on_decl_universes. move/and3P => [_ h _]. exact h. }
  have hw := mvp_ctx_check_sound (lookup_global D) mvp_mono_inst Σu (fun _ => eq_refl) (mvp_mono_inst_sound Σu)
    [] _ hc localenv_nil hI'.
  rewrite app_context_nil_l in hw.
  have hcl : closedn_ctx 0 bc.(ind_indices) by exact (closed_wf_local (Σ := Σu) wfΣ0 (hw gc)).
  split; [exact hcl|split; [exact hI'|]].
  exact (wf_local_subst_instance_decl Σ bc.(ind_indices) C (InductiveDecl cmd) ui wfΣ0
      (declared_minductive_to_gen (wfΣ := wfΣ0) copy_declared) (hw gc) hcons).
Qed.

(** G5: the index telescope of a compiled copy, after the target parameters
    (any [mvp_params_at]), is the container's under [ui]. *)
Lemma copy_target_tele b0 bc n d : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_ctx_check (lookup_global D) mvp_mono_inst [] bc.(ind_indices) ->
  subst_telescope (List.rev (mvp_params_at n d)) 0
    (List.rev (subst_instance uabs (nested_binders_context ([] ++ mvp_copy_indices k bc)))) =
  List.rev (subst_instance ui bc.(ind_indices)).
Proof.
  intros hb hc. destruct (copy_indices_facts _ _ hb hc) as (hcl & _ & hwi).
  rewrite app_nil_l (fst (copy_indices_wf _ _ hb hc)).
  rewrite (abstract_typed_context_identity Σ _ mvp_wf_ext_wk hwi).
  apply closed_tele_subst. now rewrite closedn_subst_instance_context.
Qed.

(** G5: index arguments checked by the leading-field restriction
    ([mvp_lead_instb], in [params ,,, Λ] after lowering [Ξ'] later fields)
    instantiate the copy's index telescope in the target, after
    [Ξ' ++ Λ] read under the key. *)
Lemma copy_index_inst (wfΣt : wf Σt.1) (Λ Ξ' : context) idx b0 bc :
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_ctx_check (lookup_global D) mvp_mono_inst [] bc.(ind_indices) ->
  mvp_lead_instb D (cmd.(ind_params) ,,, Λ) #|Ξ'| idx (mvp_index_tele #|Λ| bc) ->
  wf_local Σu (cmd.(ind_params) ,,, Λ) ->
  forallb (wf_universes Σu) idx ->
  wf_local Σt (md.(ind_params) ,,, (Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ))) ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, (Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)))
    (map (fun t => subst (List.rev k.2) (#|Λ| + #|Ξ'|) (subst_instance ui t)) idx)
    (List.rev (subst_instance ui bc.(ind_indices))).
Proof.
  intros hb hc hl hwl hu hw.
  destruct (copy_indices_facts _ _ hb hc) as (hcl & huI & _).
  have ha : forall d, In d (List.rev bc.(ind_indices)) -> d.(decl_body) = None.
  { intros d hd. apply (mvp_ctx_check_assumptions _ _ _ _ hc). now apply in_rev. }
  move: hl. rewrite /mvp_lead_instb /mvp_index_tele closed_ctx_lift // => /andP [hlow hck].
  have hlow' : forall t, In t idx -> lift0 #|Ξ'| (mvp_lower #|Ξ'| t) = t.
  { intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hlow t ht). }
  have hu' : forallb (wf_universes Σu) (map (mvp_lower #|Ξ'|) idx).
  { rewrite forallb_map. apply forallb_forall. intros t ht.
    have := proj1 (forallb_forall _ _) hu t ht. rewrite -{1}(hlow' t ht) wf_universes_lift //. }
  have huΔ : forallb (fun d => wf_universes Σu d.(decl_type)) (List.rev bc.(ind_indices)) by rewrite forallb_rev.
  have ci := mvp_inst_check_sound (lookup_global D) mvp_mono_inst Σu (fun _ => eq_refl) (mvp_mono_inst_sound Σu) _ _ _ hck hwl hu' huΔ.
  have ci1 := copy_lead_inst Λ _ _ ha ci.
  have hw1 : wf_local Σt (md.(ind_params) ,,, subst_context (List.rev k.2) 0 (subst_instance ui Λ) ,,, Ξ')
    by move: hw; rewrite /app_context app_assoc.
  have ha1 : forall d, In d (mapi (fun i => map_decl (fun t => subst (List.rev k.2) (#|Λ| + i) t@[ui])) (List.rev bc.(ind_indices))) ->
    d.(decl_body) = None.
  { intros d hd. apply In_nth_error in hd as [i hi]. rewrite nth_error_mapi in hi.
    destruct (nth_error (List.rev bc.(ind_indices)) i) as [e|] eqn:he; cbn in hi; [|discriminate]. injection hi as <-. cbn. now rewrite (ha e (nth_error_In _ _ he)). }
  have ci2 := ctx_inst_weaken_ctx _ Ξ' _ _ wfΣt hw1 ha1 ci1.
  rewrite {1}/app_context -app_assoc.
  have e : map (lift0 #|Ξ'|) (map (fun t => subst (List.rev k.2) #|Λ| t@[ui]) (map (mvp_lower #|Ξ'|) idx)) =
    map (fun t => subst (List.rev k.2) (#|Λ| + #|Ξ'|) t@[ui]) idx.
  { rewrite !map_map. apply map_ext_in. intros t ht.
    rewrite commut_lift_subst_rec; [lia|]. rewrite -PCUICUnivSubst.subst_instance_lift (hlow' t ht). reflexivity. }
  rewrite e in ci2.
  rewrite -[map (fun t => _) idx]map_id.
  refine (ctx_inst_transport _ _ _ _ (fun _ t => t) (fun t T h => h) (fun _ _ _ => eq_refl) _ _ _ _ ci2).
  have er : List.rev (subst_instance ui bc.(ind_indices)) =
    map (map_decl_su (subst_instance ui) (subst_instance ui)) (List.rev bc.(ind_indices)) by rewrite -map_rev.
  rewrite er. split; [rewrite !mapi_length length_map //|].
  intros i d d' hd hd'. rewrite !nth_error_mapi in hd. rewrite nth_error_map in hd'.
  destruct (nth_error (List.rev bc.(ind_indices)) i) as [e0|] eqn:he; cbn in hd, hd'; [|discriminate].
  injection hd as <-. injection hd' as <-.
  have hb0 := ha e0 (nth_error_In _ _ he).
  have hce := closedn_ctx_rev_nth _ _ _ hcl he. rewrite /test_decl hb0 /= in hce.
  destruct e0 as [na bd T s']; cbn in hb0 |- *. subst bd. split; [reflexivity|split; [reflexivity|]].
  rewrite subst_closedn; [rewrite closedn_subst_instance; eapply closed_upwards; [exact hce|lia]|].
  rewrite lift_closed //. now rewrite closedn_subst_instance.
Qed.


(** G5 stage 2: the universes of the declaration types of a well-formed context. *)
Lemma wf_local_decl_universes (Σ' : global_env_ext) (wfΣ' : wf Σ'.1) Γ : wf_local Σ' Γ ->
  forallb (fun d => wf_universes Σ' d.(decl_type)) Γ.
Proof.
  induction 1; cbn; [reflexivity| |].
  all: rewrite IHX andb_true_r; destruct t0 as [_ [s' [h _]]]; cbn in h;
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ') wfΣ' h))).
Qed.

(** G5 stage 2: index arguments of an original occurrence checked by
    [mvp_orig_instb] (in the source arities environment, in
    [params ,,, Γ0] after lowering the [Ξr] later fields) instantiate the
    container's index telescope under [ui] in the target, after
    [Ξr ++ Γ0] renamed. *)
Lemma orig_index_inst (wfΣt : wf Σt.1) (Γ0 Ξr : context) idx b0 bc :
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_ctx_check (lookup_global D) mvp_mono_inst [] bc.(ind_indices) ->
  forallb (mvp_lower_okb #|Ξr|) idx ->
  mvp_inst_check (mvp_ext_lookup D kn md) (mvp_src_oki md) (md.(ind_params) ,,, Γ0)
    (map (mvp_lower #|Ξr|) idx) (List.rev (subst_instance ui bc.(ind_indices))) ->
  wf_local Σs (md.(ind_params) ,,, Γ0) ->
  forallb (wf_universes Σs) idx ->
  wf_local Σt (md.(ind_params) ,,, (Ξr ++ nested_map_context sw Γ0)) ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, (Ξr ++ nested_map_context sw Γ0)) (map rn idx) (List.rev (subst_instance ui bc.(ind_indices))).
Proof.
  intros hb hc hlow hck hwl hu hw.
  destruct (copy_indices_facts _ _ hb hc) as (hcl & _ & hwi).
  have hcl' : closedn_ctx 0 (subst_instance ui bc.(ind_indices)) by rewrite closedn_subst_instance_context.
  have ha : forall d, In d (List.rev (subst_instance ui bc.(ind_indices))) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. rewrite /subst_instance /subst_instance_context /map_context in hd.
    apply in_map_iff in hd as [d0 [<- hd0]]. cbn. now rewrite (mvp_ctx_check_assumptions _ _ _ _ hc d0 hd0). }
  have hlow' : forall t, In t idx -> lift0 #|Ξr| (mvp_lower #|Ξr| t) = t.
  { intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hlow t ht). }
  have hu' : forallb (wf_universes Σs) (map (mvp_lower #|Ξr|) idx).
  { rewrite forallb_map. apply forallb_forall. intros t ht.
    have := proj1 (forallb_forall _ _) hu t ht. rewrite -{1}(hlow' t ht) wf_universes_lift //. }
  have hwis : wf_local Σs (subst_instance ui bc.(ind_indices))
    by exact (weakening_env_wf_local Σ _ hwi Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)).
  have huΔ : forallb (fun d => wf_universes Σs d.(decl_type)) (List.rev (subst_instance ui bc.(ind_indices)))
    by rewrite forallb_rev; exact (wf_local_decl_universes Σs mvp_wf_source _ hwis).
  have ci := mvp_inst_check_sound _ _ Σs (fun k => mvp_ext_lookup_spec Σ kn md k) mvp_src_oki_sound _ _ _ hck hwl hu' huΔ.
  have ci1 := rename_ctx_inst sw (fun Γ t T => lift_typing typing Σs Γ (TermTyp t T))
      (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) _ (nested_map_context sw (md.(ind_params) ,,, Γ0)) _ _
      (fun t T h => mvp_lift_typing_swap _ _ h) ci.
  have hfix : map_context rn (subst_instance ui bc.(ind_indices)) = subst_instance ui bc.(ind_indices)
    by exact (env_prop_wf_local fixed_env_prop Σ wfΣ0 _ hwi sw mvp_swap_fixes).
  rewrite mvp_params_app in ci1.
  change (nested_map_context sw (List.rev ?Γ)) with (map (map_decl rn) (List.rev Γ)) in ci1.
  rewrite map_rev in ci1. change (map (map_decl rn) (subst_instance ui bc.(ind_indices))) with (map_context rn (subst_instance ui bc.(ind_indices))) in ci1. rewrite hfix in ci1.
  have hw1 : wf_local Σt (md.(ind_params) ,,, nested_map_context sw Γ0 ,,, Ξr)
    by move: hw; rewrite /app_context app_assoc.
  have ci2 := ctx_inst_weaken_ctx _ Ξr _ _ wfΣt hw1 ha ci1.
  rewrite {1}/app_context -app_assoc.
  have e : map (lift0 #|Ξr|) (map rn (map (mvp_lower #|Ξr|) idx)) = map rn idx.
  { rewrite !map_map. apply map_ext_in. intros t ht. rewrite -nested_map_names_lift (hlow' t ht). reflexivity. }
  rewrite e in ci2.
  rewrite -[map rn idx]map_id.
  refine (ctx_inst_transport _ _ _ _ (fun _ t => t) (fun t T h => h) (fun _ _ _ => eq_refl) _ _ _ _ ci2).
  split; [rewrite !mapi_length //|].
  intros i d d' hd hd'. rewrite nth_error_mapi hd' in hd. cbn in hd. injection hd as <-.
  have hb0 := ha d' (nth_error_In _ _ hd').
  have hce := closedn_ctx_rev_nth _ _ _ hcl' hd'. rewrite /test_decl hb0 /= in hce.
  destruct d' as [na bd T s']; cbn in hb0 |- *. subst bd. split; [reflexivity|split; [reflexivity|]].
  rewrite lift_closed //.
Qed.

(** G5 stage 2: the target field of a genuine original occurrence of [k] is
    typed at its source sort. *)
Lemma orig_occ_typed (wfΣt : wf Σt.1) (A : context) g Ξ1 d Ξ2 ind bc Ξc Ξr :
  A = Ξ1 ++ d :: Ξ2 ->
  Σs ;;; md.(ind_params) ,,, List.rev Ξ1 |- d.(decl_type) : tSort d.(decl_sort) ->
  mvp_occurrence D kn target g #|Ξ1| d.(decl_type) = Some (ind, k) ->
  nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc -> subst_instance k.1.2 bc.(ind_sort) = d.(decl_sort) ->
  mvp_ctx_check (lookup_global D) mvp_mono_inst [] bc.(ind_indices) ->
  mvp_orig_instb D kn md (md.(ind_params) ,,, List.rev (firstn g A)) (#|Ξ1| - g) d.(decl_type) ->
  #|Ξc| = #|Ξ1| -> Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A)) -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  Σt ;;; md.(ind_params) ,,, Ξc |- nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| d.(decl_type)) :
    tSort d.(decl_sort).
Proof.
  intros eA hty ho hbc hs hc hinst hl eΞ hw.
  have [hio hle] := mvp_occurrence_some _ _ _ _ _ _ _ ho.
  have hcb := mvp_compile_body D kn target md k cmd _ bc hk hcm hbc.
  set (j := #|ind_bodies md| + (mvp_base D kn target md k + inductive_ind ind)) in hcb.
  have hlr : #|Ξr| = #|Ξ1| - g.
  { move: hl. rewrite eΞ length_app /nested_map_context /map_context length_map List.length_rev List.length_firstn eA length_app /=. lia. }
  have ef : firstn g A = firstn g Ξ1 by rewrite eA mvp_prefix_firstn.
  have hwΓ0 : wf_local Σs (md.(ind_params) ,,, List.rev (firstn g A)).
  { have hwl := typing_wf_local hty. rewrite ef. rewrite -{1}(firstn_skipn g Ξ1) List.rev_app_distr in hwl.
    rewrite /app_context -app_assoc in hwl. exact (wf_local_app_l _ (_ ++ _) _ hwl). }
  destruct d as [na bd ty sd]; cbn in hty, ho, hs, hinst |- *.
  pose proof ho as ho0.
  rewrite /mvp_occurrence hio (proj2 (Nat.leb_le _ _) hle) in ho. cbn in ho.
  destruct ty as [| | | | | | | | | | ind' u args| | | | | | | | literal_family literal_payload ]; try discriminate.
  injection ho as -> ek.
  have hlk : lookup_global D (inductive_mind ind) = Some (InductiveDecl cmd).
  { move: hcm. rewrite /mvp_container -ek /=. destruct (lookup_global D (inductive_mind ind)) as [[c0|cc]|] => //. now intros [= ->]. }
  have enp : mvp_ind_npars D ind args = cmd.(ind_npars) by rewrite /mvp_ind_npars hlk.
  have eu : u = ui by rewrite /ui -ek.
  move: hinst. rewrite /mvp_orig_instb hlk hbc eu => /andP [hlow hck].
  have hu : forallb (wf_universes Σs) (skipn cmd.(ind_npars) args).
  { have := proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source hty)).
    rewrite -{1}(firstn_skipn cmd.(ind_npars) args) /wf_universes /= forallb_app => h0.
    specialize (h0 _ _). move: (proj2 (andb_prop _ _ h0)) => h1. exact (proj2 (andb_prop _ _ h1)). }
  have e2 : map (nested_map_names (mvp_rename kn target)) args = map rn args.
  { have e := mvp_field_rename _ _ _ hty. cbn in e. injection e; auto. }
  have eft : nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| (tInd ind u args)) =
    tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξc| ++ map rn (skipn cmd.(ind_npars) args)).
  { rewrite /mvp_original_field ho0 /mvp_occ_indices enp map_skipn e2 -map_skipn.
    cbn. rewrite hl /j /mvp_originals length_map. reflexivity. }
  rewrite -eu eft -hs. apply (mvp_type_iind Ξc j _ _ hcb); [cbn; rewrite hs; exact (mvp_wf_sort_source _ _ _ hty)|exact hw|].
  match goal with |- ctx_inst _ _ _ ?D => replace D with (List.rev (subst_instance ui bc.(ind_indices))) end;
    [|rewrite -(copy_target_tele _ _ #|md.(ind_params)| #|Ξc| hbc hc); reflexivity].
  rewrite -hlr in hlow hck. rewrite eΞ in hw |- *.
  refine (ctx_inst_impl _ _ _ _ _ (orig_index_inst wfΣt _ Ξr _ _ bc hbc hc hlow hck hwΓ0 hu hw) (fun t T h => unlift_TermTyp h)).
Qed.
Local Notation cls q t := (mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t).

Lemma copy_classify_fixed q t : no_ind_occ C t -> cls q t = mk_fixed.
Proof.
  intros h. rw /mvp_classify.
  have hu : forall d t, no_ind_occ C t ->
    mvp_uniform_rec C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) d t = None.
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

Lemma copy_classify_pi_shape q t na s1 s2 X b idx : cls q t = mk_pi na s1 s2 X b idx -> ∑ B, t = tProd na s1 s2 X B.
Proof.
  rw /mvp_classify. destruct mvp_uniform_rec as [[]|]; [discriminate|].
  destruct t as [| | | | |na' s1' s2' X' B| | | | | | | | | | | | | literal_family literal_payload ]; try discriminate.
  destruct Sort.is_propositional; [discriminate|]. destruct mvp_uniform_rec as [[]|]; [|discriminate].
  intros [= <- <- <- <- _ _]. now exists B.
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

(** G5: the body facts of an indexed container ([mvp_icontainer]). *)
Lemma copy_body_ishape bc : In bc cmd.(ind_bodies) ->
  Sort.is_propositional bc.(ind_sort) = false /\ forall c, In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args).
Proof.
  intros hb. move: (proj1 copy_icontainer). rw /mvp_icontainer => /andP [_ /forallb_forall /(_ bc hb)].
  move=> /andP [hp hc]. split; [by destruct Sort.is_propositional|].
  intros c hcI. exact (proj1 (forallb_forall _ _) hc c hcI).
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
  destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu)) as [_ hu']. cbn in hu'.
  now apply/wf_sort_reflect.
Qed.

(** G5: wf of the leading-field context from a later field's context. *)
Lemma copy_lead_wf (A : context) Ξ1 T : A = Ξ1 ++ T -> mvp_lead C A <= #|Ξ1| ->
  wf_local Σu (cmd.(ind_params) ,,, List.rev Ξ1) ->
  wf_local Σu (cmd.(ind_params) ,,, List.rev (firstn (mvp_lead C A) A)).
Proof.
  intros eA hg hw. set (g := mvp_lead C A) in hg |- *. clearbody g.
  have e1 : firstn g A = firstn g Ξ1.
  { rewrite eA List.firstn_app. have -> : g - #|Ξ1| = 0 by lia. now rewrite List.firstn_O app_nil_r. }
  rewrite e1. rewrite -{1}(firstn_skipn g Ξ1) List.rev_app_distr in hw.
  rewrite /app_context -app_assoc in hw. exact (wf_local_app_l _ (_ ++ _) _ hw).
Qed.

Lemma copy_fields_typed (wfΣt : wf Σt.1) (A : context) (res : nat -> list term) (ri : nat) (s : sort)
  (hne : cmd.(ind_bodies) <> [])
  (hcix : forall b cb, nth_error cmd.(ind_bodies) b = Some cb ->
     mvp_ctx_check (lookup_global D) mvp_mono_inst [] cb.(ind_indices))
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     forallb (fun e => no_ind_occ C e.(decl_type)) Ξ1 = false -> mvp_copy_late_fieldb D cmd #|Ξ1| d)
  (hrec : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) = false ->
     (∑ b idx cb, (cls #|Ξ1| d.(decl_type) = mk_rec b idx) × ((nth_error cmd.(ind_bodies) b = Some cb) ×
       ((cb.(ind_sort) = d.(decl_sort)) ×
        mvp_lead_instb D (cmd.(ind_params) ,,, List.rev (firstn (mvp_lead C A) A)) (#|Ξ1| - mvp_lead C A) idx
          (mvp_index_tele (mvp_lead C A) cb)))) +
     (∑ na s1 s2 X b idx cb, (cls #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b idx) × (nth_error cmd.(ind_bodies) b = Some cb) ×
       (cb.(ind_sort) = s2) × (Sort.sort_of_product s1 s2 = d.(decl_sort)) × mvp_copy_late_termb D cmd #|Ξ1| X s1 ×
       mvp_lead_instb D (cmd.(ind_params) ,,, List.rev (firstn (mvp_lead C A) A)) (S (#|Ξ1| - mvp_lead C A)) idx
          (mvp_index_tele (mvp_lead C A) cb)))
  (hres : forall Ξ', #|Ξ'| = #|A| - mvp_lead C A ->
     wf_local Σt (md.(ind_params) ,,, (Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (mvp_lead C A) A))))) ->
     nested_constructor_typed Σt target uabs o ri s
       (md.(ind_params) ,,, (Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (mvp_lead C A) A)))))
       (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  (#|Ξ1| <= mvp_lead C A -> Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev Ξ1))) ->
  (mvp_lead C A <= #|Ξ1| -> ∑ Ξ', Ξc = Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (mvp_lead C A) A)))) ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξc)
    (mvp_fields (mvp_copy_field D kn target md C cmd k) #|Ξ1| (mvp_inst_sorts ui T) res).
Proof.
  set (g := mvp_lead C A). set (Λ := List.rev (firstn g A)).
  have hgA : g <= #|A| by exact (mvp_lead_le C A).
  have hlΛ : #|Λ| = g by rewrite /Λ List.length_rev List.firstn_length_le //.
  have hlSΛ : #|subst_context (List.rev k.2) 0 (subst_instance ui Λ)| = g
    by rewrite subst_context_length subst_instance_length hlΛ.
  induction T as [|d T IH]; intros Ξ1 Ξc eA hl hw hinv1 hinv2; cbn [mvp_fields mvp_inst_sorts map].
  - rw app_nil_r in eA. subst A. destruct (hinv2 hgA) as [Ξ' ->].
    apply hres; [|exact hw]. rewrite length_app hlSΛ in hl. lia.
  - change (map _ T) with (mvp_inst_sorts ui T). cbn [decl_name decl_sort decl_type].
    have hT' := hT Ξ1 d T eA.
    have hbd : d.(decl_body) = None. { apply hbody. rw eA. apply in_or_app. right. now left. }
    have hd' : A = (Ξ1 ++ [d]) ++ T by rw eA -app_assoc.
    have el : S #|Ξ1| = #|Ξ1 ++ [d]| by rw length_app /=; lia.
    have hnth : nth_error A #|Ξ1| = Some d by rw eA nth_error_app2 // Nat.sub_diag.
    pose proof hT' as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    have htyi := copy_inst_typing _ _ _ hne hty.
    rw subst_instance_app_ctx in htyi. cbn [subst_instance subst_instance_constr] in htyi.
    (* the invariants after the field, whatever its target [t] *)
    have hsnoc : forall t, #|Ξ1| < g -> t = subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui] ->
      vass d.(decl_name) d.(decl_sort)@[ui] t :: Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (Ξ1 ++ [d]))).
    { intros t hq ->. rw (hinv1 ltac:(lia)) List.rev_app_distr /=. change (d :: List.rev Ξ1) with (List.rev Ξ1 ,, d).
      change (subst_instance ui (List.rev Ξ1 ,, d))
        with (subst_instance ui (List.rev Ξ1) ,, map_decl_su (subst_instance ui) (subst_instance ui) d).
      rw subst_context_snoc0 subst_instance_length List.length_rev. f_equal.
      destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|reflexivity]. }
    have hinv1' : forall t, (#|Ξ1| < g -> t = subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) ->
      #|Ξ1 ++ [d]| <= g -> vass d.(decl_name) d.(decl_sort)@[ui] t :: Ξc =
        subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (Ξ1 ++ [d]))).
    { intros t ht h. rewrite length_app /= in h. apply hsnoc; [lia|apply ht; lia]. }
    have hinv2' : forall t, (#|Ξ1| < g -> t = subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) ->
      g <= #|Ξ1 ++ [d]| -> ∑ Ξ', vass d.(decl_name) d.(decl_sort)@[ui] t :: Ξc =
        Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ).
    { intros t ht h. rewrite length_app /= in h.
      destruct (le_lt_dec g #|Ξ1|) as [hg|hg].
      - destruct (hinv2 hg) as [Ξ' eΞ]. exists (vass d.(decl_name) d.(decl_sort)@[ui] t :: Ξ'). now rw eΞ.
      - exists []. rewrite app_nil_l /Λ. have eg : g = #|Ξ1 ++ [d]| by rewrite length_app /=; lia.
        rewrite eg hd' List.firstn_app Nat.sub_diag List.firstn_O app_nil_r List.firstn_all.
        apply hsnoc; [lia|apply ht; lia]. }
    destruct (no_ind_occ C d.(decl_type)) eqn:hno.
    + have ef : mvp_copy_field D kn target md C cmd k #|Ξ1| d.(decl_type) =
        mvp_view_of_term target (mvp_instance md) (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui])
        by rw /mvp_copy_field copy_classify_fixed.
      have hty' : Σt ;;; md.(ind_params) ,,, Ξc |- subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui] : tSort d.(decl_sort)@[ui].
      { destruct (forallb (fun e => no_ind_occ C e.(decl_type)) Ξ1) eqn:hall.
        - have eΞ := hinv1 (eq_ind_r (fun A => #|Ξ1| <= mvp_lead C A)
            (mvp_lead_prefix C Ξ1 (d :: T) (fun e he => proj1 (forallb_forall _ _) hall e he)) eA).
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
        -- apply hinv1'. intros _. reflexivity.
        -- apply hinv2'. intros _. reflexivity.
    + have hq : g <= #|Ξ1|.
      { destruct (Nat.leb_spec g #|Ξ1|) as [h|h]; [exact h|].
        have := mvp_lead_spec C A _ _ hnth h. now rw hno. }
      destruct (hinv2 hq) as [Ξ' eΞ].
      have hlΞ' : #|Ξ'| = #|Ξ1| - g by rewrite -hl eΞ length_app hlSΛ; lia.
      have h1 := copy_univ_typing _ _ _ hne hty.
      have hwp : wf_local Σu cmd.(ind_params) by exact (wf_local_app_l _ _ _ (typing_wf_local h1)).
      have hwΛ : wf_local Σu (cmd.(ind_params) ,,, Λ) by exact (copy_lead_wf A Ξ1 (d :: T) eA hq (typing_wf_local h1)).
      have hu : is_true (wf_universes Σu d.(decl_type)) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 h1))).
      destruct (hrec Ξ1 d T eA hno) as [(b & idx & cb & hcl & hcb & hs & hli)|(na & s1 & s2 & X & b & idx & cb & hcl & hcb & hs2 & hsp & hlX & hli)];
        cycle 1.
      { (* a recursive field [forall x : X, C ... idx] *)
        destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ _ _ hcl) as [eB _].
        have ef : mvp_copy_field D kn target md C cmd k #|Ξ1| d.(decl_type) =
          nfv_product na s1@[ui] s2@[ui] (subst (List.rev k.2) #|Ξ1| X@[ui])
            (nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (S #|Ξ1|))
              (map (fun t => subst (List.rev k.2) (S #|Ξ1|) t@[ui]) idx) (mvp_base D kn target md k + b))
          by rw /mvp_copy_field hcl.
        have hcb' := mvp_compile_body D kn target md k cmd _ cb hk hcm hcb.
        set (j := #|ind_bodies md| + (mvp_base D kn target md k + b)) in hcb'.
        rewrite eB in hu. cbn in hu. destruct (andb_prop _ _ hu) as [hus1 hu1]; destruct (andb_prop _ _ hu1) as [hus2 hu2]; destruct (andb_prop _ _ hu2) as [huX huB].
        have huidx : forallb (wf_universes Σu) idx.
        { move: huB. rewrite /wf_universes /= forallb_app => /andP [_ /andP [_ h]]. exact h. }
        rewrite -hl in hlX.
        have hX := copy_late_typed wfΣt Ξc X s1 hlX huX hwp hw. rewrite hl in hX.
        have hr : isSortRel s1@[ui] na.(binder_relevance) by rewrite eB in htyi; exact (prod_dom_rel htyi).
        set (X' := subst (List.rev k.2) #|Ξ1| X@[ui]) in ef, hX |- *.
        have hlX' : lift_typing typing Σt (md.(ind_params) ,,, Ξc) (j_vass_s na X' s1@[ui]).
        { split; [exact tt|]. exists s1@[ui]. split; [exact hX|]. constructor. split; [reflexivity|exact hr]. }
        have hw' : wf_local Σt (md.(ind_params) ,,, (vass na s1@[ui] X' :: Ξc)) by apply localenv_cons_abs; [exact hw|exact hlX'].
        have hwf2 : wf_sort Σ s2@[ui] by rw -hs2; exact (copy_body_sort_wf _ _ hcb).
        set (idx' := map (fun t => subst (List.rev k.2) (S #|Ξ1|) t@[ui]) idx) in ef |- *.
        have hB : Σt ;;; md.(ind_params) ,,, (vass na s1@[ui] X' :: Ξc) |-
          tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|vass na s1@[ui] X' :: Ξc| ++ idx') : tSort s2@[ui].
        { rw -hs2. apply (mvp_type_iind _ j _ idx' hcb'); [cbn; rw hs2; exact hwf2|exact hw'|].
          match goal with |- ctx_inst _ _ _ ?D => replace D with (List.rev (subst_instance ui cb.(ind_indices))) end;
            [|rewrite -(copy_target_tele _ _ #|md.(ind_params)| #|vass na s1@[ui] X' :: Ξc| hcb (hcix _ _ hcb)); reflexivity].
          move: hw'. rewrite eΞ => hw'.
          have e1 : #|Λ| + #|vass na s1@[ui] X' :: Ξ'| = S #|Ξ1| by cbn; lia.
          rewrite /idx' -e1.
          refine (ctx_inst_impl _ _ _ _ _ (copy_index_inst wfΣt Λ (vass na s1@[ui] X' :: Ξ') idx b cb hcb (hcix _ _ hcb) _ hwΛ huidx hw') (fun t T h => unlift_TermTyp h)).
          cbn [length]. rewrite hlΞ' hlΛ. exact hli. }
        have hty' : Σt ;;; md.(ind_params) ,,, Ξc |-
          tProd na s1@[ui] s2@[ui] X' (tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (S #|Ξc|) ++ idx')) : tSort d.(decl_sort)@[ui].
        { rw -hsp. rewrite (PCUICUnivSubst.product_subst_instance ui s1 s2 : (Sort.sort_of_product s1 s2)@[ui] = Sort.sort_of_product s1@[ui] s2@[ui]).
          apply type_Prod; [exact hlX'|exact hB]. }
        have eft : nested_field_target target uabs o (nfv_product na s1@[ui] s2@[ui] X'
          (nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (S #|Ξ1|)) idx' (mvp_base D kn target md k + b))) =
          tProd na s1@[ui] s2@[ui] X' (tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (S #|Ξc|) ++ idx')).
        { cbn. rw hl /j /mvp_originals length_map. reflexivity. }
        have hlt := lift_typing_retype_inst _ _ _ _ _ _ _ _ ui hT' hty'.
        rw ef. econstructor.
        * rw eft. exact hlt.
        * rw eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
          -- exact hd'.
          -- cbn. rw length_app /=. lia.
          -- apply localenv_cons_abs; [exact hw|exact hlt].
          -- apply hinv1'. lia.
          -- apply hinv2'. lia. }
      destruct (mvp_classify_rec _ _ _ _ _ _ _ _ hcl) as [eT _].
      set (idx' := map (fun t => subst (List.rev k.2) #|Ξ1| t@[ui]) idx).
      have ef : mvp_copy_field D kn target md C cmd k #|Ξ1| d.(decl_type) =
        nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) #|Ξ1|) idx' (mvp_base D kn target md k + b)
        by rw /mvp_copy_field hcl.
      have hcb' := mvp_compile_body D kn target md k cmd _ cb hk hcm hcb.
      set (j := #|ind_bodies md| + (mvp_base D kn target md k + b)) in hcb'.
      have huidx : forallb (wf_universes Σu) idx.
      { move: hu. rewrite eT /wf_universes /= forallb_app => /andP [_ /andP [_ h]]. exact h. }
      have hwf : wf_sort Σ d.(decl_sort)@[ui].
      { apply (mvp_wf_sort_source (cmd.(ind_params)@[ui] ,,, subst_instance ui (List.rev Ξ1)) d.(decl_type)@[ui]).
        exact (weakening_env_typing Σ _ _ _ htyi Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
      have hty' : Σt ;;; md.(ind_params) ,,, Ξc |- tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξc| ++ idx') :
        tSort d.(decl_sort)@[ui].
      { rw -hs. apply (mvp_type_iind Ξc j _ idx' hcb'); [cbn; rw hs; exact hwf|exact hw|].
        match goal with |- ctx_inst _ _ _ ?D => replace D with (List.rev (subst_instance ui cb.(ind_indices))) end;
          [|rewrite -(copy_target_tele _ _ #|md.(ind_params)| #|Ξc| hcb (hcix _ _ hcb)); reflexivity].
        move: hw. rewrite eΞ => hw'.
        have e1 : #|Λ| + #|Ξ'| = #|Ξ1| by lia.
        rewrite /idx' -e1.
        refine (ctx_inst_impl _ _ _ _ _ (copy_index_inst wfΣt Λ Ξ' idx b cb hcb (hcix _ _ hcb) _ hwΛ huidx hw') (fun t T h => unlift_TermTyp h)).
        rewrite hlΞ' hlΛ. exact hli. }
      have eft : nested_field_target target uabs o (nfv_container (mkInd C b) k.1.2 k.2
        (mvp_params_at (mvp_npars md) #|Ξ1|) idx' (mvp_base D kn target md k + b)) =
        tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξc| ++ idx').
      { cbn. rw hl /j /mvp_originals length_map. reflexivity. }
      have hlt := lift_typing_retype_inst _ _ _ _ _ _ _ _ ui hT' hty'.
      rw ef. econstructor.
      * rw eft. exact hlt.
      * rw eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rw length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- apply hinv1'. lia.
        -- apply hinv2'. lia.
Qed.


(** G5: the parameter and field contexts of a container constructor are
    well formed in the container's universe context. *)
Lemma copy_params_wf : cmd.(ind_bodies) <> [] -> wf_local Σu cmd.(ind_params).
Proof.
  intros hne. eapply All_local_env_impl; [exact (onParams copy_onI)|]. intros Γ j hj.
  exact hj.
Qed.

Lemma copy_args_wf (A : context) (hne : cmd.(ind_bodies) <> [])
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort))) :
  forall Ξ1 T, A = Ξ1 ++ T -> wf_local Σu (cmd.(ind_params) ,,, List.rev Ξ1).
Proof.
  induction Ξ1 as [|d Ξ1 IH] using rev_ind; intros T eA; [exact (copy_params_wf hne)|].
  have eA' : A = Ξ1 ++ d :: T by rewrite eA -app_assoc.
  have hw := IH _ eA'. have hd := hT _ _ _ eA'.
  have hbd : d.(decl_body) = None by apply hbody; rewrite eA'; apply in_or_app; right; now left.
  rewrite List.rev_app_distr. destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|].
  apply localenv_cons_abs; [exact hw|]. eapply lift_typing_impl; [exact hd|].
  intros t T' ht. exact (copy_univ_typing _ _ _ hne ht).
Qed.

Theorem copy_ncc_typed (wfΣt : wf Σt.1) (hrf : mvp_ctors_allb cmd (mvp_rec_fields_okb C cmd 0) = true)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_copy_orderb D C cmd = true)
  (hlead : mvp_copy_lead_okb D C cmd) (hcix : mvp_copy_indices_okb D cmd)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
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
  have hbody : forall d, In d (List.rev c.(cstr_args)) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. have := proj1 (forallb_forall _ _) (hassum bc c hbI hcI) d hd.
    destruct d as [na [bd|] ty sd]; cbn; [discriminate|reflexivity]. }
  have hcixb := mvp_copy_indices_okb_spec D cmd hcix.
  destruct (mvp_copy_lead_okb_spec D C cmd hlead bc c hbI hcI) as [hlf hlr].
  have hT : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)).
  { intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rw e.
    apply in_or_app. right. now left. }
  rw mvp_params_context. cbn [snd mvp_copy_constructor]. rw mvp_inst_sorts_rev.
  change (md.(ind_params)) with (md.(ind_params) ,,, []).
  refine (copy_fields_typed wfΣt (List.rev c.(cstr_args)) _ _ bc.(ind_sort)@[ui] hne hcixb _ hT _ _ _ (List.rev c.(cstr_args)) [] []
    eq_refl eq_refl _ _ _).
  - exact hbody.
  - intros Ξ1 d Ξ2 eA hd hf. exact (mvp_copy_orderb_spec D C cmd hro bc c hbI hcI Ξ1 d Ξ2 eA hd hf).
  - intros Ξ1 d Ξ2 eA hd.
    have hn : nth_error (List.rev c.(cstr_args)) #|Ξ1| = Some d by rw eA nth_error_app2 // Nat.sub_diag.
    have hlfd := hlf Ξ1 d Ξ2 eA.
    destruct (cls #|Ξ1| d.(decl_type)) as [b idx|na s1 s2 X b idx| ] eqn:hcl.
    + left. destruct (nth_error cmd.(ind_bodies) b) as [cb|] eqn:hcb.
      * exists b, idx, cb. split; [reflexivity|split; [exact hcb|split]].
        -- destruct (proj1 (mvp_rec_sorts_okb_spec C cmd 0 _) (proj1 (mvp_ctors_allb_spec cmd _) hrs bc c hbI hcI) _ d b idx hn hcl)
             as [cb' [e1 e2]]. congruence.
        -- exact (mvp_lead_fieldb_rec D C cmd _ _ _ _ _ _ _ hlfd hcl hcb).
      * exfalso.
        destruct (proj1 (mvp_rec_sorts_okb_spec C cmd 0 _) (proj1 (mvp_ctors_allb_spec cmd _) hrs bc c hbI hcI) _ d b idx hn hcl)
          as [cb' [e1 e2]]. congruence.
    + right. have hpi := mvp_copy_orderb_pi D C cmd hro bc c hbI hcI Ξ1 d Ξ2 na s1 s2 X b idx eA hcl.
      destruct (nth_error cmd.(ind_bodies) b) as [cb|] eqn:hcb.
      * destruct hpi as [hlX hex].
        have [e1 e2] : cb.(ind_sort) = s2 /\ Sort.sort_of_product s1 s2 = d.(decl_sort).
        { destruct hex as (cb' & hcb' & e1 & e2). injection hcb' as ->. now split. }
        exists na, s1, s2, X, b, idx, cb.
        exact (eq_refl, (hcb, (e1, (e2, (hlX, mvp_lead_fieldb_pi D C cmd _ _ _ _ _ _ _ _ _ _ _ hlfd hcl hcb))))).
      * exfalso. destruct hpi as [_ hex]. destruct hex as (cb' & hcb' & _). congruence.
    + exfalso.
      destruct (proj1 (mvp_rec_fields_okb_spec C cmd 0 _) (proj1 (mvp_ctors_allb_spec cmd _) hrf bc c hbI hcI) _ d hn)
        as [h|h]; [congruence|]. cbn in h. congruence.
  - intros Ξ' hl hw. constructor.
    set (A := List.rev c.(cstr_args)) in *. set (g := mvp_lead C A) in *. set (Λ := List.rev (firstn g A)) in *.
    have hgA : g <= #|A| by exact (mvp_lead_le C A).
    have hlΛ : #|Λ| = g by rewrite /Λ List.length_rev List.firstn_length_le //.
    have hc := mvp_compile_body D kn target md k cmd _ bc hk hcm hb.
    have e1 : #|A| = #|Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)|
      by rewrite length_app subst_context_length subst_instance_length hlΛ; lia.
    rewrite e1. apply (mvp_type_iind _ _ _ _ hc); [exact (copy_body_sort_wf _ _ hb)|exact hw|].
    match goal with |- ctx_inst _ _ _ ?D => replace D with (List.rev (subst_instance ui bc.(ind_indices))) end;
      [|symmetry; exact (copy_target_tele _ _ _ _ hb (hcixb _ _ hb))].
    have e2 : #|Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)| = #|Λ| + #|Ξ'|
      by rewrite length_app subst_context_length subst_instance_length; lia.
    rewrite /mvp_copy_cindices e2.
    have hwA := copy_args_wf A hne hbody hT A [] (eq_sym (app_nil_r A)).
    have hwΛ := copy_lead_wf A A [] (eq_sym (app_nil_r A)) hgA hwA.
    have hu : forallb (wf_universes Σu) c.(cstr_indices).
    { refine (ctx_inst_forallb _ _ _ _ _ _ (on_cindices oc)). intros t T ht.
      exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 (copy_univ_typing _ _ _ hne (unlift_TermTyp ht))))). }
    refine (ctx_inst_impl _ _ _ _ _ (copy_index_inst wfΣt Λ Ξ' _ b0 bc hb (hcixb _ _ hb) _ hwΛ hu hw) (fun t T h => unlift_TermTyp h)).
    rewrite hl hlΛ. exact hlr.
  - exact mvp_params_wf_target.
  - intros _. reflexivity.
  - intros h. exists []. cbn in h. have -> : mvp_lead C (List.rev c.(cstr_args)) = 0 by lia.
    reflexivity.
Qed.

Lemma copy_fields_length f q L res' :
  #|nested_constructor_fields target uabs o (mvp_fields f q L res')| = #|L|.
Proof. induction L in q |- *; cbn; [reflexivity|]. now rewrite IHL. Qed.

(** G5: the context reached by a typed constructor view is well formed. *)
Lemma copy_nct_wf ri s Γ view : nested_constructor_typed Σt target uabs o ri s Γ view -> wf_local Σt Γ ->
  wf_local Σt (Γ ,,, List.rev (nested_constructor_fields target uabs o view)).
Proof.
  induction 1 as [Γ0 args hr|Γ0 na sA sB field rest hA hrest IH]; intros hw; cbn [nested_constructor_fields List.rev]; [exact hw|].
  rewrite /app_context -app_assoc. exact (IH (localenv_cons_abs hw hA)).
Qed.

(** G5: the leading (block-free) fields of a copy constructor are the
    container fields under the key. *)
Lemma copy_fields_lead res' q T n :
  (forall i d, i < n -> nth_error T i = Some d -> no_ind_occ C d.(decl_type)) ->
  firstn n (nested_constructor_fields target uabs o
    (mvp_fields (mvp_copy_field D kn target md C cmd k) q (mvp_inst_sorts ui T) res')) =
  mapi_rec (fun i d => vass d.(decl_name) d.(decl_sort)@[ui] (subst (List.rev k.2) i d.(decl_type)@[ui])) (firstn n T) q.
Proof.
  induction T as [|d T IH] in q, n |- *; intros h; [by destruct n|].
  destruct n as [|n]; [reflexivity|].
  cbn [mvp_inst_sorts map mvp_fields nested_constructor_fields firstn mapi_rec decl_name decl_sort decl_type].
  f_equal.
  - rewrite /mvp_copy_field copy_classify_fixed; [exact (h 0 d ltac:(lia) eq_refl)|].
    change (abstract_ind_instance mt) with (mvp_instance md). rewrite mvp_view_of_term_target. reflexivity.
  - apply IH. intros i d' hi hd'. exact (h (S i) d' ltac:(lia) hd').
Qed.

Lemma copy_rev_mapi_vass (L : context) : (forall d, In d L -> d.(decl_body) = None) ->
  List.rev (mapi_rec (fun i d => vass d.(decl_name) d.(decl_sort)@[ui] (subst (List.rev k.2) i d.(decl_type)@[ui])) L 0) =
  subst_context (List.rev k.2) 0 (subst_instance ui (List.rev L)).
Proof.
  induction L as [|d L IH] using rev_ind; intros hb; [reflexivity|].
  rewrite mapi_rec_app List.rev_app_distr IH; [intros e he; apply hb; apply in_or_app; now left|].
  rewrite List.rev_app_distr /= Nat.add_0_r.
  change (subst_instance ui (d :: List.rev L))
    with (subst_instance ui (List.rev L) ,, map_decl_su (subst_instance ui) (subst_instance ui) d).
  rewrite subst_context_snoc0 subst_instance_length List.length_rev. f_equal.
  have hbd : d.(decl_body) = None by apply hb; apply in_or_app; right; now left.
  destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|reflexivity].
Qed.

(** G5: [ncc_indices] for a copy constructor: its indices instantiate the
    copy's index telescope after all its fields. *)
Theorem copy_ncc_indices (wfΣt : wf Σt.1) (hrf : mvp_ctors_allb cmd (mvp_rec_fields_okb C cmd 0) = true)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_copy_orderb D C cmd = true)
  (hlead : mvp_copy_lead_okb D C cmd) (hcix : mvp_copy_indices_okb D cmd)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c : nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs o (mvp_copy_constructor D kn target md C cmd k c).2))
     (skipn #|mvp_params md| (nested_constructor_result (mvp_copy_constructor D kn target md C cmd k c).2))
     (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_copy_constructor D kn target md C cmd k c).2| 0
       (nested_body_indices (mvp_copy_body D kn target md C cmd k bc)))).
Proof.
  intros hb hj.
  have hnct := copy_ncc_typed wfΣt hrf hrs hro hlead hcix hassum b0 bc j c hb hj.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hne : cmd.(ind_bodies) <> [] by intros e; rw e nth_error_nil in hb; discriminate.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb)))
    as [cu [_ oc]].
  have hcargs := on_cargs oc.
  have hbody : forall d, In d (List.rev c.(cstr_args)) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. have := proj1 (forallb_forall _ _) (hassum bc c hbI hcI) d hd.
    destruct d as [na [bd|] ty sd]; cbn; [discriminate|reflexivity]. }
  have hcixb := mvp_copy_indices_okb_spec D cmd hcix.
  destruct (mvp_copy_lead_okb_spec D C cmd hlead bc c hbI hcI) as [_ hlr].
  have hT : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)).
  { intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rw e.
    apply in_or_app. right. now left. }
  have hwF := copy_nct_wf _ _ _ _ hnct ltac:(rewrite mvp_params_context; exact mvp_params_wf_target).
  move: hwF. rewrite mvp_params_context. cbn [snd mvp_copy_constructor]. rewrite mvp_inst_sorts_rev mvp_fields_result.
  set (A := List.rev c.(cstr_args)) in *. set (g := mvp_lead C A) in *. set (Λ := List.rev (firstn g A)) in *.
  set (F := nested_constructor_fields _ _ _ _).
  intros hwF.
  have hgA : g <= #|A| by exact (mvp_lead_le C A).
  have hlΛ : #|Λ| = g by rewrite /Λ List.length_rev List.firstn_length_le //.
  have hlF : #|F| = #|A| by rewrite /F copy_fields_length /mvp_inst_sorts length_map.
  have eF : List.rev F = List.rev (skipn g F) ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ).
  { rewrite -{1}(firstn_skipn g F) List.rev_app_distr. f_equal. rewrite /F copy_fields_lead.
    - intros i d hi hd. exact (mvp_lead_spec C A i d hd hi).
    - apply copy_rev_mapi_vass. intros d hd. apply hbody. rewrite -(List.firstn_skipn g A). apply in_or_app. now left. }
  destruct (copy_indices_facts _ _ hb (hcixb _ _ hb)) as (hcl & _ & hwi).
  have eI : lift_context #|F| 0 (nested_body_indices (mvp_copy_body D kn target md C cmd k bc)) = subst_instance ui bc.(ind_indices).
  { rewrite /nested_body_indices /= (fst (copy_indices_wf _ _ hb (hcixb _ _ hb))).
    apply closed_ctx_lift. now rewrite closedn_subst_instance_context. }
  rewrite eI.
  rewrite skipn_all_app_eq; [by rewrite mvp_params_at_length mvp_params_length|].
  rewrite /mvp_copy_cindices /mvp_inst_sorts length_map /= -/A.
  rewrite eF. rewrite eF in hwF.
  have hlS : #|List.rev (skipn g F)| = #|A| - g by rewrite List.length_rev length_skipn hlF.
  have e1 : #|A| = #|Λ| + #|List.rev (skipn g F)| by rewrite hlS hlΛ; lia.
  rewrite e1.
  have hwA := copy_args_wf A hne hbody hT A [] (eq_sym (app_nil_r A)).
  have hwΛ := copy_lead_wf A A [] (eq_sym (app_nil_r A)) hgA hwA.
  have hu : forallb (wf_universes Σu) c.(cstr_indices).
  { refine (ctx_inst_forallb _ _ _ _ _ _ (on_cindices oc)). intros t T ht.
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 (copy_univ_typing _ _ _ hne (unlift_TermTyp ht))))). }
  refine (copy_index_inst wfΣt Λ _ _ b0 bc hb (hcixb _ _ hb) _ hwΛ hu hwF).
  rewrite hlS hlΛ. exact hlr.
Qed.

End Copy.

(** *** [ncc_typed] for an original constructor *)

Theorem mvp_original_ncc_typed (wfΣt : wf Σt.1) (hord : mvp_order_okb D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  (hcopy : mvp_copy_okb D kn target md)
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
    _ _ _ _ _ _ _ (List.rev c.(cstr_args)) [] []
    eq_refl eq_refl _ _).
  - exact hbody.
  - intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rewrite e.
    apply in_or_app. right. now left.
  - intros Ξ1 d Ξ2 eA hle hn.
    apply (mvp_late_okb_spec D kn target md (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ hord)))) b c hbI hcI #|Ξ1| d); [|exact hle|exact hn].
    rewrite eA nth_error_app2 // Nat.sub_diag. reflexivity.
  - intros Ξ1 d Ξ2 ind k eA ho. apply (mvp_keys_complete D kn target md b c #|Ξ1| d ind k hbI hcI); [|exact ho].
    rewrite eA nth_error_app2 // Nat.sub_diag. reflexivity.
  - move: hsorts => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI). exact.
  - intros Ξ1 d Ξ2 ind k Ξc eA ho hl hw [Ξr eΞ].
    have hn : nth_error (List.rev c.(cstr_args)) #|Ξ1| = Some d by rewrite eA nth_error_app2 // Nat.sub_diag.
    have hk := mvp_keys_complete D kn target md b c #|Ξ1| d ind k hbI hcI hn ho.
    have hsort1 : mvp_occ_sorts_okb D kn target (mvp_first_occ D kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))
      by move: hsorts => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI).
    destruct (mvp_occ_sorts_nth D kn target _ 0 Ξ1 d Ξ2 ind k ltac:(rewrite -eA; exact hsort1) ho)
      as (cmd & bc & hcm & hbc & hs).
    have hcons := mvp_key_consistent k cmd hk hcm.
    destruct (proj1 (proj1 (mvp_copy_okb_spec D kn target md) hcopy) k cmd hk hcm) as (_ & hargs & _ & _ & _ & hcix).
    have hcixb := mvp_copy_indices_okb_spec D cmd hcix _ _ hbc.
    have hbd : d.(decl_body) = None. { apply hbody. rewrite eA. apply in_or_app. right. now left. }
    pose proof (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 eA hbd) as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    have hinst := mvp_orig_lead_okb_spec D kn target md (proj2 (andb_prop _ _ hord)) b c hbI hcI #|Ξ1| d (ind, k) hn ho.
    exact (orig_occ_typed k cmd hk hcm hcons wfΣt _ _ Ξ1 d Ξ2 ind bc Ξc Ξr eA hty ho hbc hs hcixb hinst hl eΞ hw).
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
  - exists []. rewrite List.firstn_nil. reflexivity.
Qed.

(** *** [ncc_typed] for a copy constructor, from the checked restrictions *)

(** The hypotheses of the copy constructor lemmas, from the decidable checks. *)
Lemma mvp_copy_hyps (hord : mvp_order_okb D kn target md) (hcopy : mvp_copy_okb D kn target md)
  k cmd : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0) /\ mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) /\
  mvp_copy_orderb D k.1.1 cmd /\ mvp_copy_lead_okb D k.1.1 cmd /\ mvp_copy_indices_okb D cmd /\
  (forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args)) /\
  mvp_args_okb target md k cmd.
Proof.
  intros hk hcm.
  destruct (proj1 (proj1 (mvp_copy_okb_spec D kn target md) hcopy) k cmd hk hcm) as (_ & hargs & hrf & hrs & hlead & hcix).
  have hro := proj1 (mvp_containers_orderb_spec D kn target md) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ hord)))) k cmd hk hcm.
  have hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args).
  { intros bc' c' hbc hc'. exact (proj2 (copy_body_ishape k cmd hk hcm bc' hbc) c' hc'). }
  repeat split; try assumption. now apply (mvp_args_okb_spec target md k cmd).
Qed.

Theorem mvp_copy_ncc_typed (wfΣt : wf Σt.1) (hord : mvp_order_okb D kn target md) (hcopy : mvp_copy_okb D kn target md)
  k cmd b0 bc j c : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (mvp_base D kn target md k + b0)) bc.(ind_sort)@[k.1.2]
    (nested_binders_context (mvp_params md)) (mvp_copy_constructor D kn target md k.1.1 cmd k c).2.
Proof.
  intros hk hcm hb hj.
  destruct (mvp_copy_hyps hord hcopy k cmd hk hcm) as (hrf & hrs & hro & hlead & hcix & hassum & hargs).
  have hmono := mvp_key_consistent k cmd hk hcm.
  exact (copy_ncc_typed k cmd hk hcm hmono hargs wfΣt hrf hrs hro hlead hcix hassum b0 bc j c hb hj).
Qed.

Theorem mvp_copy_ncc_indices (wfΣt : wf Σt.1) (hord : mvp_order_okb D kn target md) (hcopy : mvp_copy_okb D kn target md)
  k cmd b0 bc j c : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs o (mvp_copy_constructor D kn target md k.1.1 cmd k c).2))
     (skipn #|mvp_params md| (nested_constructor_result (mvp_copy_constructor D kn target md k.1.1 cmd k c).2))
     (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_copy_constructor D kn target md k.1.1 cmd k c).2| 0
       (nested_body_indices (mvp_copy_body D kn target md k.1.1 cmd k bc)))).
Proof.
  intros hk hcm hb hj.
  destruct (mvp_copy_hyps hord hcopy k cmd hk hcm) as (hrf & hrs & hro & hlead & hcix & hassum & hargs).
  have hmono := mvp_key_consistent k cmd hk hcm.
  exact (copy_ncc_indices k cmd hk hcm hmono hargs wfΣt hrf hrs hro hlead hcix hassum b0 bc j c hb hj).
Qed.
End Env.
