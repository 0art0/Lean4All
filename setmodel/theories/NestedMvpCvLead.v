(* Distributed under the terms of the MIT license. *)
(** * E1 step 3: the copy-side and occurrence telescopes up to conversion

    The checks of [NestedMvpILead.v] (index context of a container, index
    instances of the container's own constructors) compare inferred and
    expected types syntactically.  This file restates them over the
    inference up to conversion [mvp_infer_cv] / [mvp_inst_check_cvi] of
    [NestedMvpConv.v], for an arbitrary oracle [cv]:

    - [mvp_ctx_check_cv] is [mvp_ctx_check_app] with [mvp_infer_cv];
    - the lead checks are restated over an abstract instance check [ic]
      ([mvp_lead_instb_g], [mvp_lead_fieldb_g], [mvp_copy_lead_gb],
      [mvp_lead_ctorb_at_g]); at [ic := mvp_lead_ic true Σ] they ARE the
      checks of [NestedMvpILead.v] (by computation), and they are monotone
      in [ic];
    - [mvp_copy_ix_cvb] is [old || new] for the index context of a copy.

    Nothing of [NestedMvpILead.v] changes: the closed gate reads the same
    definitions as before. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv.
Set Default Goal Selector "!".
Section WithOrc1.
Context {orc : mvp_orc}.


(** ** Contexts checked up to conversion *)
Section CtxCv.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool).

Section Def.
Context (cv : context -> Sort.t -> term -> term -> bool).

Fixpoint mvp_ctx_check_cv (Γ : context) (Δ : context) : bool :=
  match Δ with
  | [] => true
  | d :: Δ =>
    mvp_ctx_check_cv Γ Δ &&
    match d.(decl_body), mvp_infer_cv lk oki cv (Γ ,,, Δ) d.(decl_type) with
    | None, Some (tSort s) => (s == d.(decl_sort)) && (relevance_of_sort s == d.(decl_name).(binder_relevance))
    | _, _ => false
    end
  end.

Lemma mvp_ctx_check_cv_assumptions Γ Δ : mvp_ctx_check_cv Γ Δ -> forall d, In d Δ -> d.(decl_body) = None.
Proof.
  induction Δ as [|d' Δ IH]; cbn; [easy|]. move=> /andP [h hd] d [<-|hin]; [|exact (IH h d hin)].
  by destruct decl_body.
Qed.

(** Everything the syntactic check accepts is accepted. *)
Lemma mvp_ctx_check_cv_of_app Γ Δ : mvp_ctx_check_app lk oki Γ Δ -> mvp_ctx_check_cv Γ Δ.
Proof.
  induction Δ as [|d Δ IH]; cbn; [easy|]. move=> /andP [h hd]. rewrite (IH h). cbn.
  destruct decl_body; [discriminate|].
  destruct (mvp_infer_app lk oki (Γ ,,, Δ) (decl_type d)) as [T|] eqn:e; [|discriminate].
  now rewrite (mvp_infer_cv_of_app lk oki cv _ _ _ e).
Qed.
End Def.

Lemma mvp_ctx_check_cv_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Γ Δ :
  mvp_ctx_check_cv cv1 Γ Δ -> mvp_ctx_check_cv cv2 Γ Δ.
Proof.
  induction Δ as [|d Δ IH]; cbn; [easy|]. move=> /andP [h hd]. rewrite (IH h). cbn.
  destruct decl_body; [discriminate|].
  destruct (mvp_infer_cv lk oki cv1 (Γ ,,, Δ) (decl_type d)) as [T|] eqn:e; [|discriminate].
  now rewrite (mvp_infer_cv_mono lk oki cv1 cv2 hcv _ _ _ e).
Qed.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Theorem mvp_ctx_check_cv_sound cv (hcv : mvp_cv_sound Σ cv) Γ Δ : mvp_ctx_check_cv cv Γ Δ -> wf_local Σ Γ ->
  forallb (fun d => wf_universes Σ d.(decl_type)) Δ -> wf_local Σ (Γ ,,, Δ).
Proof.
  induction Δ as [|[na [b|] T s] Δ IH]; cbn; [easy| |].
  { move=> /andP [_ h]. discriminate. }
  move=> /andP [h hd] hw /andP [huT huΔ].
  destruct mvp_infer_cv as [[]|] eqn:hT; try discriminate.
  move/andP: hd => [es er].
  have hw' := IH h hw huΔ.
  apply localenv_cons_abs; [exact hw'|].
  split; [exact tt|]. lazymatch type of hT with _ = Some (tSort ?s') => exists s' end.
  split; [exact (mvp_infer_cv_sound lk oki Σ wfΣ hlk hoki cv hcv T _ _ hT hw' huT)|].
  constructor. split; [cbn; symmetry; exact (eqb_eq _ _ es)|cbn; exact (eqb_eq _ _ er)].
Qed.
End Sound.
End CtxCv.

(** ** The lead checks over an abstract instance check *)
Section LeadG.
Context (ic : context -> list term -> context -> bool) (C : kername) (cmd : mutual_inductive_body).

Local Notation cls q t := (mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t).

Definition mvp_lead_instb_g (Γ : context) (q : nat) (ts : list term) (Δ : context) : bool :=
  forallb (mvp_lower_okb q) ts && ic Γ (map (mvp_lower q) ts) Δ.

Definition mvp_lead_fieldb_g (Γ : context) (g q : nat) (t : term) : bool :=
  match cls q t with
  | mk_rec b idx =>
    match nth_error cmd.(ind_bodies) b with
    | Some cb => mvp_lead_instb_g Γ (q - g) idx (mvp_index_tele g cb)
    | None => true
    end
  | mk_pi _ _ _ _ b idx =>
    match nth_error cmd.(ind_bodies) b with
    | Some cb => mvp_lead_instb_g Γ (S (q - g)) idx (mvp_index_tele g cb)
    | None => true
    end
  | mk_fixed => true
  end.

Fixpoint mvp_lead_fieldsb_g (Γ : context) (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T => mvp_lead_fieldb_g Γ g q d.(decl_type) && mvp_lead_fieldsb_g Γ g (S q) T
  end.

Definition mvp_copy_lead_ctorb_g (bc : one_inductive_body) (c : constructor_body) : bool :=
  let A := List.rev c.(cstr_args) in
  let g := mvp_lead C A in
  mvp_lead_fieldsb_g (mvp_lead_ctx C cmd c) g 0 A &&
  mvp_lead_instb_g (mvp_lead_ctx C cmd c) (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc).

Definition mvp_copy_lead_gb : bool :=
  forallb (fun bc => forallb (mvp_copy_lead_ctorb_g bc) bc.(ind_ctors)) cmd.(ind_bodies).

Lemma mvp_lead_fieldsb_g_spec Γ g T : forall q, mvp_lead_fieldsb_g Γ g q T ->
  forall Ξ1 d Ξ2, T = Ξ1 ++ d :: Ξ2 -> mvp_lead_fieldb_g Γ g (q + #|Ξ1|) d.(decl_type).
Proof.
  induction T as [|d' T IH]; intros q h Ξ1 d Ξ2 e; [now destruct Ξ1|].
  cbn in h. move/andP: h => [hd hT]. destruct Ξ1 as [|d1 Ξ1]; cbn in e; injection e as e1 e2.
  - subst d'. now rewrite Nat.add_0_r.
  - rewrite /= -Nat.add_succ_comm. exact (IH _ hT _ _ _ e2).
Qed.

Lemma mvp_lead_fieldb_g_rec Γ g q t b idx cb : mvp_lead_fieldb_g Γ g q t -> cls q t = mk_rec b idx ->
  nth_error cmd.(ind_bodies) b = Some cb -> mvp_lead_instb_g Γ (q - g) idx (mvp_index_tele g cb).
Proof. rewrite /mvp_lead_fieldb_g. intros h e hb. now rewrite e hb in h. Qed.

Lemma mvp_lead_fieldb_g_pi Γ g q t na s1 s2 X b idx cb : mvp_lead_fieldb_g Γ g q t -> cls q t = mk_pi na s1 s2 X b idx ->
  nth_error cmd.(ind_bodies) b = Some cb -> mvp_lead_instb_g Γ (S (q - g)) idx (mvp_index_tele g cb).
Proof. rewrite /mvp_lead_fieldb_g. intros h e hb. now rewrite e hb in h. Qed.

Theorem mvp_copy_lead_gb_spec : mvp_copy_lead_gb ->
  forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  let A := List.rev c.(cstr_args) in let g := mvp_lead C A in
  (forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> mvp_lead_fieldb_g (mvp_lead_ctx C cmd c) g #|Ξ1| d.(decl_type)) /\
  mvp_lead_instb_g (mvp_lead_ctx C cmd c) (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc).
Proof.
  intros h bc c hb hc. move: h => /forallb_forall /(_ bc hb) /forallb_forall /(_ c hc) /andP [hf hr].
  split; [|exact hr]. intros Ξ1 d Ξ2 e. exact (mvp_lead_fieldsb_g_spec _ _ _ 0 hf _ _ _ e).
Qed.

Definition mvp_lead_ctorb_at_g (g : nat) (bc : one_inductive_body) (c : constructor_body) : bool :=
  let A := List.rev c.(cstr_args) in
  let Γ := cmd.(ind_params) ,,, List.rev (firstn g A) in
  mvp_lead_fieldsb_g Γ g 0 A && mvp_lead_instb_g Γ (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc).

Lemma mvp_lead_ctorb_at_g_spec g bc c : mvp_lead_ctorb_at_g g bc c ->
  let A := List.rev c.(cstr_args) in
  let Γ := cmd.(ind_params) ,,, List.rev (firstn g A) in
  (forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> mvp_lead_fieldb_g Γ g #|Ξ1| d.(decl_type)) /\
  mvp_lead_instb_g Γ (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc).
Proof.
  move/andP => [hf hr]. split; [|exact hr].
  intros Ξ1 d Ξ2 e. exact (mvp_lead_fieldsb_g_spec _ _ _ 0 hf _ _ _ e).
Qed.

(** Index-free containers satisfy the restriction. *)
Context (hnil : forall Γ, ic Γ [] []).

Lemma mvp_lead_instb_g_nil Γ q : mvp_lead_instb_g Γ q [] [].
Proof. rewrite /mvp_lead_instb_g. exact (hnil Γ). Qed.

Lemma mvp_lead_fieldb_g_free Γ g q t : mvp_index_free cmd ->
  (forall cb, In cb cmd.(ind_bodies) -> cb.(ind_indices) = []) -> mvp_lead_fieldb_g Γ g q t.
Proof.
  intros hfree hind. rewrite /mvp_lead_fieldb_g.
  destruct (cls q t) as [b idx|na s1 s2 X b idx|] eqn:e; [| |reflexivity].
  - have [_ ->] := mvp_classify_rec_free _ _ _ _ _ _ _ _ hfree e.
    destruct nth_error as [cb|] eqn:hb; [|reflexivity].
    rewrite /mvp_index_tele (hind cb (nth_error_In _ _ hb)). apply mvp_lead_instb_g_nil.
  - have [_ [_ ->]] := mvp_classify_pi_free _ _ _ _ _ _ _ _ _ _ _ _ hfree e.
    destruct nth_error as [cb|] eqn:hb; [|reflexivity].
    rewrite /mvp_index_tele (hind cb (nth_error_In _ _ hb)). apply mvp_lead_instb_g_nil.
Qed.
End LeadG.

(** Monotonicity in the instance check. *)
Section LeadMono.
Context (ic1 ic2 : context -> list term -> context -> bool)
  (hic : forall Γ ts Δ, ic1 Γ ts Δ -> ic2 Γ ts Δ) (C : kername) (cmd : mutual_inductive_body).

Lemma mvp_lead_instb_g_mono Γ q ts Δ : mvp_lead_instb_g ic1 Γ q ts Δ -> mvp_lead_instb_g ic2 Γ q ts Δ.
Proof. rewrite /mvp_lead_instb_g. move=> /andP [-> h] /=. exact (hic _ _ _ h). Qed.

Lemma mvp_lead_fieldb_g_mono Γ g q t : mvp_lead_fieldb_g ic1 C cmd Γ g q t -> mvp_lead_fieldb_g ic2 C cmd Γ g q t.
Proof.
  rewrite /mvp_lead_fieldb_g. destruct mvp_classify as [b idx|na s1 s2 X b idx|]; [| |easy];
    (destruct nth_error; [apply mvp_lead_instb_g_mono|easy]).
Qed.

Lemma mvp_lead_fieldsb_g_mono Γ g T : forall q,
  mvp_lead_fieldsb_g ic1 C cmd Γ g q T -> mvp_lead_fieldsb_g ic2 C cmd Γ g q T.
Proof.
  induction T as [|d T IH]; intros q; [easy|]. cbn. move=> /andP [h1 h2].
  by rewrite (mvp_lead_fieldb_g_mono _ _ _ _ h1) (IH _ h2).
Qed.

Lemma mvp_lead_ctorb_at_g_mono g bc c : mvp_lead_ctorb_at_g ic1 C cmd g bc c -> mvp_lead_ctorb_at_g ic2 C cmd g bc c.
Proof.
  rewrite /mvp_lead_ctorb_at_g. move=> /andP [h1 h2].
  by rewrite (mvp_lead_fieldsb_g_mono _ _ _ _ h1) (mvp_lead_instb_g_mono _ _ _ _ h2).
Qed.

Lemma mvp_copy_lead_gb_mono : mvp_copy_lead_gb ic1 C cmd -> mvp_copy_lead_gb ic2 C cmd.
Proof.
  rewrite /mvp_copy_lead_gb. apply forallb_impl => bc _. apply forallb_impl => c _.
  exact (mvp_lead_ctorb_at_g_mono _ bc c).
Qed.
End LeadMono.

(** At the application-aware instance check these are the checks of
    [NestedMvpILead.v]. *)
Lemma mvp_lead_instb_g_app Σ Γ q ts Δ : mvp_lead_instb_g (mvp_lead_ic true Σ) Γ q ts Δ = mvp_lead_instb true Σ Γ q ts Δ.
Proof. reflexivity. Qed.

Lemma mvp_lead_fieldb_g_app Σ C cmd Γ g q t :
  mvp_lead_fieldb_g (mvp_lead_ic true Σ) C cmd Γ g q t = mvp_lead_fieldb true Σ C cmd Γ g q t.
Proof. reflexivity. Qed.

Lemma mvp_lead_ctorb_at_g_app Σ C cmd g bc c :
  mvp_lead_ctorb_at_g (mvp_lead_ic true Σ) C cmd g bc c = mvp_lead_ctorb_at true Σ C cmd g bc c.
Proof. reflexivity. Qed.

Lemma mvp_copy_lead_gb_app Σ C cmd : mvp_copy_lead_gb (mvp_lead_ic true Σ) C cmd = mvp_copy_lead_okb true Σ C cmd.
Proof. reflexivity. Qed.

(** ** The instance check up to conversion, and the copy-side oracle *)
Definition mvp_lead_cvic (cv : context -> Sort.t -> term -> term -> bool) (Σ : global_declarations)
  : context -> list term -> context -> bool :=
  mvp_inst_check_cvi (lookup_global Σ) mvp_poly_inst cv.

Lemma mvp_lead_cvic_of_app cv Σ Γ ts Δ : mvp_lead_ic true Σ Γ ts Δ -> mvp_lead_cvic cv Σ Γ ts Δ.
Proof.
  intros h. apply mvp_inst_check_cvi_of_cv. exact (mvp_inst_check_cv_of_app _ _ cv _ _ _ h).
Qed.

Lemma mvp_lead_cvic_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ Γ ts Δ :
  mvp_lead_cvic cv1 Σ Γ ts Δ -> mvp_lead_cvic cv2 Σ Γ ts Δ.
Proof. exact (mvp_inst_check_cvi_mono _ _ cv1 cv2 hcv Γ ts Δ). Qed.

Lemma mvp_lead_cvic_nil cv Σ Γ : mvp_lead_cvic cv Σ Γ [] [].
Proof. reflexivity. Qed.

(** The oracle of the copy-side checks: the same generator as the gate's
    ([mvp_gate_cv]), in the environment without the block. *)
Definition mvp_copy_cv (Σ : global_declarations) : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_ext (lookup_global Σ) mvp_poly_inst Σ.

(** The lead restriction of a container, up to conversion. *)
Definition mvp_copy_lead_cvb (cv : context -> Sort.t -> term -> term -> bool) (Σ : global_declarations)
  (C : kername) (cmd : mutual_inductive_body) : bool :=
  mvp_copy_lead_gb (mvp_lead_cvic cv Σ) C cmd.

Lemma mvp_copy_lead_cvb_of_app cv Σ C cmd : mvp_copy_lead_okb true Σ C cmd -> mvp_copy_lead_cvb cv Σ C cmd.
Proof.
  rewrite -mvp_copy_lead_gb_app. apply mvp_copy_lead_gb_mono. intros Γ ts Δ. apply mvp_lead_cvic_of_app.
Qed.

Lemma mvp_copy_lead_cvb_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ C cmd :
  mvp_copy_lead_cvb cv1 Σ C cmd -> mvp_copy_lead_cvb cv2 Σ C cmd.
Proof. apply mvp_copy_lead_gb_mono. intros Γ ts Δ. apply (mvp_lead_cvic_mono cv1 cv2 hcv). Qed.

Lemma mvp_lead_ctorb_at_cv_of_app cv Σ C cmd g bc c :
  mvp_lead_ctorb_at true Σ C cmd g bc c -> mvp_lead_ctorb_at_g (mvp_lead_cvic cv Σ) C cmd g bc c.
Proof.
  rewrite -mvp_lead_ctorb_at_g_app. apply mvp_lead_ctorb_at_g_mono. intros Γ ts Δ. apply mvp_lead_cvic_of_app.
Qed.

(** ** The index context of a copy, up to conversion

    [old || new]: the former check [mvp_copy_ixb], or the container's own
    index context checked up to conversion, or the instantiated one. *)
Definition mvp_copy_ix_cvb (cv : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t)
  (Σ : global_declarations) (k : mvp_key) (bc : one_inductive_body) : bool :=
  mvp_copy_ixb ue Σ k bc ||
  mvp_ctx_check_cv (lookup_global Σ) mvp_poly_inst cv [] bc.(ind_indices) ||
  (mvp_ctx_check_cv (lookup_global Σ) mvp_poly_inst cv [] (mvp_key_indices k bc) &&
   forallb (fun d => mvp_ufreeb ue d.(decl_type)) (mvp_key_indices k bc)).

Definition mvp_copy_indices_cvb (cv : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t)
  (Σ : global_declarations) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (mvp_copy_ix_cvb cv ue Σ k) cmd.(ind_bodies).

Lemma mvp_copy_indices_cvb_spec cv ue Σ k cmd : mvp_copy_indices_cvb cv ue Σ k cmd ->
  forall b0 bc, nth_error cmd.(ind_bodies) b0 = Some bc -> mvp_copy_ix_cvb cv ue Σ k bc.
Proof. move=> /forallb_forall h b0 bc hb. exact (h bc (nth_error_In _ _ hb)). Qed.

Lemma mvp_copy_ix_cvb_of_ixb cv ue Σ k bc : mvp_copy_ixb ue Σ k bc -> mvp_copy_ix_cvb cv ue Σ k bc.
Proof. rewrite /mvp_copy_ix_cvb. by move=> ->. Qed.

Lemma mvp_copy_indices_cvb_of_keyb cv ue Σ k cmd : mvp_copy_indices_keyb ue Σ k cmd -> mvp_copy_indices_cvb cv ue Σ k cmd.
Proof.
  rewrite /mvp_copy_indices_keyb /mvp_copy_indices_cvb. apply forallb_impl => bc _. apply mvp_copy_ix_cvb_of_ixb.
Qed.

Lemma mvp_copy_ix_cvb_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) ue Σ k bc :
  mvp_copy_ix_cvb cv1 ue Σ k bc -> mvp_copy_ix_cvb cv2 ue Σ k bc.
Proof.
  rewrite /mvp_copy_ix_cvb. move=> /orP [/orP [->|h]|/andP [h ->]] //.
  - by rewrite (mvp_ctx_check_cv_mono _ _ cv1 cv2 hcv _ _ h) orb_true_r.
  - by rewrite (mvp_ctx_check_cv_mono _ _ cv1 cv2 hcv _ _ h) !orb_true_r.
Qed.

Lemma mvp_copy_indices_cvb_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) ue Σ k cmd :
  mvp_copy_indices_cvb cv1 ue Σ k cmd -> mvp_copy_indices_cvb cv2 ue Σ k cmd.
Proof.
  rewrite /mvp_copy_indices_cvb. apply forallb_impl => bc _. apply (mvp_copy_ix_cvb_mono cv1 cv2 hcv).
Qed.

(** Run 32 (N4): the index context of a copy, with the lift-aware level
    test.  [mvp_copy_ix_wb w] is [mvp_copy_ix_cvb], and when the switch [w]
    is set (the callers pass [mvp_wx]) one more alternative: the
    instantiated index context [mvp_key_indices k bc] checked up to
    conversion as in the third alternative of [mvp_copy_ix_cvb], its types
    passing the level test with the lift and application cases
    ([mvp_levels_wb], against the levels [L] of the mode) instead of
    [mvp_ufreeb].  Example: the index [list (Up (def term))] of the
    container [All] at a lifted parameter. *)
Definition mvp_copy_ix_wb (w : bool) (cv : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t)
  (Σ : global_declarations) (k : mvp_key) (bc : one_inductive_body) : bool :=
  if mvp_copy_ix_cvb cv ue Σ k bc then true
  else if w then
    match ue with
    | Some L =>
      if forallb (fun d => mvp_levels_wb L d.(decl_type)) (mvp_key_indices k bc)
      then mvp_ctx_check_cv (lookup_global Σ) mvp_poly_inst cv [] (mvp_key_indices k bc)
      else false
    | None => false
    end
  else false.

Definition mvp_copy_indices_wb (w : bool) (cv : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t)
  (Σ : global_declarations) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (mvp_copy_ix_wb w cv ue Σ k) cmd.(ind_bodies).

Lemma mvp_copy_ix_wb_off cv ue Σ k bc : mvp_copy_ix_wb false cv ue Σ k bc = mvp_copy_ix_cvb cv ue Σ k bc.
Proof. rewrite /mvp_copy_ix_wb. destruct (mvp_copy_ix_cvb cv ue Σ k bc); reflexivity. Qed.

Lemma mvp_copy_indices_wb_off cv ue Σ k cmd :
  mvp_copy_indices_wb false cv ue Σ k cmd = mvp_copy_indices_cvb cv ue Σ k cmd.
Proof.
  rewrite /mvp_copy_indices_wb /mvp_copy_indices_cvb. apply forallb_ext. intros bc. apply mvp_copy_ix_wb_off.
Qed.

Lemma mvp_copy_ix_wb_of_cvb w cv ue Σ k bc : mvp_copy_ix_cvb cv ue Σ k bc -> mvp_copy_ix_wb w cv ue Σ k bc.
Proof. rewrite /mvp_copy_ix_wb. intros ->. reflexivity. Qed.

Lemma mvp_copy_indices_wb_of_cvb w cv ue Σ k cmd :
  mvp_copy_indices_cvb cv ue Σ k cmd -> mvp_copy_indices_wb w cv ue Σ k cmd.
Proof.
  rewrite /mvp_copy_indices_wb /mvp_copy_indices_cvb. apply forallb_impl => bc _. apply mvp_copy_ix_wb_of_cvb.
Qed.

Lemma mvp_copy_indices_wb_spec w cv ue Σ k cmd : mvp_copy_indices_wb w cv ue Σ k cmd ->
  forall b0 bc, nth_error cmd.(ind_bodies) b0 = Some bc -> mvp_copy_ix_wb w cv ue Σ k bc.
Proof. move=> /forallb_forall h b0 bc hb. exact (h bc (nth_error_In _ _ hb)). Qed.

(** The two ways [mvp_copy_ix_wb] holds. *)
Lemma mvp_copy_ix_wb_inv w cv ue Σ k bc : mvp_copy_ix_wb w cv ue Σ k bc ->
  (mvp_copy_ix_cvb cv ue Σ k bc = true) +
  (∑ L, (ue = Some L) × (mvp_copy_ix_cvb cv ue Σ k bc = false) ×
        (forallb (fun d => mvp_levels_wb L d.(decl_type)) (mvp_key_indices k bc) = true) ×
        (mvp_ctx_check_cv (lookup_global Σ) mvp_poly_inst cv [] (mvp_key_indices k bc) = true)).
Proof.
  rewrite /mvp_copy_ix_wb. destruct (mvp_copy_ix_cvb cv ue Σ k bc) eqn:e; [intros _; left; reflexivity|].
  destruct w; [|discriminate]. destruct ue as [L|]; [|discriminate].
  destruct (forallb _ _) eqn:hl; [|discriminate]. intros hc. right. exists L. repeat split; assumption.
Qed.

End WithOrc1.
