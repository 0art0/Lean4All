(* Distributed under the terms of the MIT license. *)
(** * Leading-field restriction for indexed container copies (milestone G5, phase 4)

    A copy of an indexed container (for instance [vec A n] or [All P l])
    carries indices: the result indices of its constructors and the indices
    of its recursive fields.  As in G1 ([mvp_copy_late_termb]), these are
    typed by a syntax-directed re-check rather than by strengthening.

    Restriction (decidable, [mvp_copy_lead_okb]): in every constructor of
    the container, the indices of every recursive field and the result
    indices mention only the parameters and the leading fields, that is the
    fields before the first field mentioning the container itself.  After
    lowering away the non-leading fields they are accepted by
    [mvp_inst_check] in the context [params ,,, leading fields] against the
    index telescope of the body.  [vec] and [All] satisfy it.  Domains of
    function fields and late non-recursive fields keep the G1 rule (typed in
    the parameter context).

    [mvp_inst_check_sound] turns the check into the [ctx_inst] premise used
    by the target typing ([ncc_indices]); [mvp_copy_lead_okb_spec] gives the
    per-field reading, and [mvp_copy_lead_okb_of_free] shows that every old
    (index-free) container satisfies it, so the old verdicts are kept. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer.
Set Default Goal Selector "!".
Section WithOrc1.
Context {orc : mvp_orc}.


(** ** Checking an instance of a telescope *)

Section Inst.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool).

(** [mvp_inst_check Γ ts Δ]: every [t_i] is inferred to have exactly the
    (substituted) type of the [i]-th assumption of [Δ], and that type is
    inferred to be a sort.  [Δ] is in [ctx_inst] order (outermost first). *)
Fixpoint mvp_inst_check (Γ : context) (ts : list term) (Δ : context) : bool :=
  match ts, Δ with
  | [], [] => true
  | t :: ts, d :: Δ =>
    match d.(decl_body), mvp_infer lk oki Γ d.(decl_type) with
    | None, Some (tSort _) => mvp_check lk oki Γ t d.(decl_type) && mvp_inst_check Γ ts (subst_telescope [t] 0 Δ)
    | _, _ => false
    end
  | _, _ => false
  end.

Lemma mvp_inst_check_length Γ ts Δ : mvp_inst_check Γ ts Δ -> #|ts| = #|Δ|.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|]. destruct mvp_infer as [[]|]; try discriminate.
  move/andP=> [_ h]. rewrite (IH _ h) /subst_telescope mapi_length //.
Qed.

(** Every term of a checked instance is checked against some type. *)
Lemma mvp_inst_check_forall (P : term -> Prop) Γ ts Δ :
  (forall t T, mvp_check lk oki Γ t T -> P t) -> mvp_inst_check Γ ts Δ -> Forall P ts.
Proof.
  intros hP. induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|]. destruct mvp_infer as [[]|]; try discriminate.
  move/andP=> [h1 h2]. constructor; [exact (hP _ _ h1)|exact (IH _ h2)].
Qed.

Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> consistent_instance_ext Σ ud u).

Theorem mvp_inst_check_sound Γ ts Δ : mvp_inst_check Γ ts Δ -> wf_local Σ Γ ->
  forallb (wf_universes Σ) ts -> forallb (fun d => wf_universes Σ d.(decl_type)) Δ ->
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|[na [b|] T s] Δ]; cbn; try easy.
  { intros. constructor. }
  destruct mvp_infer as [[]|] eqn:hT; try discriminate.
  move=> /andP [hc hr] hw /andP [hut huts] /andP [huT huΔ].
  constructor.
  - split; [exact (mvp_check_sound lk oki Σ hlk hoki Γ t T hc hw hut)|].
    lazymatch type of hT with _ = Some (tSort ?s') => exists s' end. split; [exact (mvp_infer_sound lk oki Σ hlk hoki T Γ _ hT hw huT)|]. constructor. now split.
  - apply IH; [exact hr|exact hw|exact huts|].
    rewrite /subst_telescope. apply forallb_forall. intros d hd.
    apply In_nth_error in hd as [i hi]. rewrite nth_error_mapi in hi.
    destruct (nth_error Δ i) as [d'|] eqn:hd'; [|discriminate]. injection hi as <-.
    cbn [decl_type map_decl]. rewrite -/(wf_universes _ _) wf_universes_subst; [now constructor|].
    move/forallb_forall: huΔ. apply. exact (nth_error_In _ _ hd').
Qed.

(** [mvp_ctx_check Γ Δ]: the assumptions of [Δ] (context order, innermost
    first) are inferred to have their declared sorts, with matching
    relevance; sound for [wf_local] (G5: the index context of a container
    body, checked alone, so that it does not mention the parameters). *)
Fixpoint mvp_ctx_check (Γ : context) (Δ : context) : bool :=
  match Δ with
  | [] => true
  | d :: Δ =>
    mvp_ctx_check Γ Δ &&
    match d.(decl_body), mvp_infer lk oki (Γ ,,, Δ) d.(decl_type) with
    | None, Some (tSort s) => (s == d.(decl_sort)) && (relevance_of_sort s == d.(decl_name).(binder_relevance))
    | _, _ => false
    end
  end.

Lemma mvp_ctx_check_assumptions Γ Δ : mvp_ctx_check Γ Δ -> forall d, In d Δ -> d.(decl_body) = None.
Proof.
  induction Δ as [|d' Δ IH]; cbn; [easy|]. move=> /andP [h hd] d [<-|hin]; [|exact (IH h d hin)].
  by destruct decl_body.
Qed.

Theorem mvp_ctx_check_sound Γ Δ : mvp_ctx_check Γ Δ -> wf_local Σ Γ ->
  forallb (fun d => wf_universes Σ d.(decl_type)) Δ -> wf_local Σ (Γ ,,, Δ).
Proof.
  induction Δ as [|[na [b|] T s] Δ IH]; cbn; [easy| |].
  { move=> /andP [_ h]. discriminate. }
  move=> /andP [h hd] hw /andP [huT huΔ].
  destruct mvp_infer as [[]|] eqn:hT; try discriminate.
  move/andP: hd => [es er].
  have hw' := IH h hw huΔ.
  apply localenv_cons_abs; [exact hw'|].
  split; [exact tt|]. lazymatch type of hT with _ = Some (tSort ?s') => exists s' end.
  split; [exact (mvp_infer_sound lk oki Σ hlk hoki T _ _ hT hw' huT)|].
  constructor. split; [cbn; symmetry; exact (eqb_eq _ _ es)|cbn; exact (eqb_eq _ _ er)].
Qed.
End Inst.

(** ** G7d: the same checks with [mvp_infer_app]

    [mvp_inst_check_app] and [mvp_ctx_check_app] are [mvp_inst_check] and
    [mvp_ctx_check] over the application-aware inference; their soundness
    takes the instance oracle of [mvp_infer_app_sound]. *)
Section InstApp.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool).

Fixpoint mvp_inst_check_app (Γ : context) (ts : list term) (Δ : context) : bool :=
  match ts, Δ with
  | [], [] => true
  | t :: ts, d :: Δ =>
    match d.(decl_body), mvp_infer_app lk oki Γ d.(decl_type) with
    | None, Some (tSort _) => mvp_check_app lk oki Γ t d.(decl_type) && mvp_inst_check_app Γ ts (subst_telescope [t] 0 Δ)
    | _, _ => false
    end
  | _, _ => false
  end.

Lemma mvp_inst_check_app_length Γ ts Δ : mvp_inst_check_app Γ ts Δ -> #|ts| = #|Δ|.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|]. destruct mvp_infer_app as [[]|]; try discriminate.
  move/andP=> [_ h]. rewrite (IH _ h) /subst_telescope mapi_length //.
Qed.

Lemma mvp_inst_check_app_forall (P : term -> Prop) Γ ts Δ :
  (forall t T, mvp_check_app lk oki Γ t T -> P t) -> mvp_inst_check_app Γ ts Δ -> Forall P ts.
Proof.
  intros hP. induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|]. destruct mvp_infer_app as [[]|]; try discriminate.
  move/andP=> [h1 h2]. constructor; [exact (hP _ _ h1)|exact (IH _ h2)].
Qed.

(** The application-aware checks extend the plain ones, for a larger oracle. *)
Lemma mvp_inst_check_app_of (oki0 : universes_decl -> Instance.t -> bool)
  (hoki0 : forall ud u, oki0 ud u -> oki ud u) Γ ts Δ :
  mvp_inst_check lk oki0 Γ ts Δ -> mvp_inst_check_app Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|]. destruct (mvp_infer lk oki0 Γ (decl_type d)) as [T|] eqn:e; [|discriminate].
  rewrite (mvp_infer_app_of_infer lk oki oki0 hoki0 _ _ _ e). destruct T; try discriminate.
  move/andP=> [h1 h2]. rewrite (mvp_check_app_of_check lk oki oki0 hoki0 _ _ _ h1). exact (IH _ h2).
Qed.

Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Theorem mvp_inst_check_app_sound Γ ts Δ : mvp_inst_check_app Γ ts Δ -> wf_local Σ Γ ->
  forallb (wf_universes Σ) ts -> forallb (fun d => wf_universes Σ d.(decl_type)) Δ ->
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|[na [b|] T s] Δ]; cbn; try easy.
  { intros. constructor. }
  destruct mvp_infer_app as [[]|] eqn:hT; try discriminate.
  move=> /andP [hc hr] hw /andP [hut huts] /andP [huT huΔ].
  constructor.
  - split; [exact (mvp_check_app_sound lk oki Σ hlk hoki Γ t T hc hw hut)|].
    lazymatch type of hT with _ = Some (tSort ?s') => exists s' end. split; [exact (mvp_infer_app_sound lk oki Σ hlk hoki T Γ _ hT hw huT)|]. constructor. now split.
  - apply IH; [exact hr|exact hw|exact huts|].
    rewrite /subst_telescope. apply forallb_forall. intros d hd.
    apply In_nth_error in hd as [i hi]. rewrite nth_error_mapi in hi.
    destruct (nth_error Δ i) as [d'|] eqn:hd'; [|discriminate]. injection hi as <-.
    cbn [decl_type map_decl]. rewrite -/(wf_universes _ _) wf_universes_subst; [now constructor|].
    move/forallb_forall: huΔ. apply. exact (nth_error_In _ _ hd').
Qed.

Fixpoint mvp_ctx_check_app (Γ : context) (Δ : context) : bool :=
  match Δ with
  | [] => true
  | d :: Δ =>
    mvp_ctx_check_app Γ Δ &&
    match d.(decl_body), mvp_infer_app lk oki (Γ ,,, Δ) d.(decl_type) with
    | None, Some (tSort s) => (s == d.(decl_sort)) && (relevance_of_sort s == d.(decl_name).(binder_relevance))
    | _, _ => false
    end
  end.

Lemma mvp_ctx_check_app_assumptions Γ Δ : mvp_ctx_check_app Γ Δ -> forall d, In d Δ -> d.(decl_body) = None.
Proof.
  induction Δ as [|d' Δ IH]; cbn; [easy|]. move=> /andP [h hd] d [<-|hin]; [|exact (IH h d hin)].
  by destruct decl_body.
Qed.

Lemma mvp_ctx_check_app_of (oki0 : universes_decl -> Instance.t -> bool)
  (hoki0 : forall ud u, oki0 ud u -> oki ud u) Γ Δ :
  mvp_ctx_check lk oki0 Γ Δ -> mvp_ctx_check_app Γ Δ.
Proof.
  induction Δ as [|d Δ IH]; cbn; [easy|]. move=> /andP [h hd]. rewrite (IH h). cbn.
  destruct decl_body; [discriminate|]. destruct (mvp_infer lk oki0 (Γ ,,, Δ) (decl_type d)) as [T|] eqn:e; [|discriminate].
  now rewrite (mvp_infer_app_of_infer lk oki oki0 hoki0 _ _ _ e).
Qed.

Theorem mvp_ctx_check_app_sound Γ Δ : mvp_ctx_check_app Γ Δ -> wf_local Σ Γ ->
  forallb (fun d => wf_universes Σ d.(decl_type)) Δ -> wf_local Σ (Γ ,,, Δ).
Proof.
  induction Δ as [|[na [b|] T s] Δ IH]; cbn; [easy| |].
  { move=> /andP [_ h]. discriminate. }
  move=> /andP [h hd] hw /andP [huT huΔ].
  destruct mvp_infer_app as [[]|] eqn:hT; try discriminate.
  move/andP: hd => [es er].
  have hw' := IH h hw huΔ.
  apply localenv_cons_abs; [exact hw'|].
  split; [exact tt|]. lazymatch type of hT with _ = Some (tSort ?s') => exists s' end.
  split; [exact (mvp_infer_app_sound lk oki Σ hlk hoki T _ _ hT hw' huT)|].
  constructor. split; [cbn; symmetry; exact (eqb_eq _ _ es)|cbn; exact (eqb_eq _ _ er)].
Qed.
End InstApp.

(** ** The leading-field restriction *)

(** Number of leading fields (outermost first) not mentioning [C]. *)
Fixpoint mvp_lead (C : kername) (A : context) : nat :=
  match A with
  | [] => 0
  | d :: A => if no_ind_occ C d.(decl_type) then S (mvp_lead C A) else 0
  end.

Lemma mvp_lead_le C A : mvp_lead C A <= #|A|.
Proof. induction A as [|d A IH]; cbn; [lia|]. destruct no_ind_occ; lia. Qed.

Lemma mvp_lead_spec C A : forall q d, nth_error A q = Some d -> q < mvp_lead C A -> no_ind_occ C d.(decl_type).
Proof.
  induction A as [|d' A IH]; intros [|q] d hd; cbn in *; try discriminate.
  - injection hd as <-. destruct no_ind_occ; [easy|lia].
  - destruct no_ind_occ; [|lia]. intros h. apply (IH q d hd). lia.
Qed.

Lemma mvp_lead_stop C A d : nth_error A (mvp_lead C A) = Some d -> no_ind_occ C d.(decl_type) = false.
Proof.
  induction A as [|d' A IH]; cbn; [discriminate|].
  destruct (no_ind_occ C d'.(decl_type)) eqn:e; cbn; [exact IH|]. now intros [= <-].
Qed.

(** A prefix of fixed fields lies within the leading fields. *)
Lemma mvp_lead_prefix C Ξ1 T : (forall e, In e Ξ1 -> no_ind_occ C e.(decl_type)) -> #|Ξ1| <= mvp_lead C (Ξ1 ++ T).
Proof.
  induction Ξ1 as [|e Ξ1 IH]; intros h; cbn; [lia|].
  rewrite (h e (or_introl eq_refl)). have := IH (fun e' he => h e' (or_intror he)). lia.
Qed.

(** [t] does not mention its [q] innermost variables: it is the lift of its lowering. *)
Definition mvp_lower_okb (q : nat) (t : term) : bool := lift0 q (mvp_lower q t) == t.

(** The index telescope of a body read in [params ,,, g leading fields], in [ctx_inst] order. *)
Definition mvp_index_tele (g : nat) (b : one_inductive_body) : context :=
  List.rev (lift_context g 0 b.(ind_indices)).

(** G7d-2: the section is parameterised by [app].  With [app = false] the
    index instances are checked by [mvp_inst_check] with the oracle
    [mvp_mono_inst], exactly as before (the closed gate); with [app = true]
    by the application-aware [mvp_inst_check_app] with [mvp_poly_inst] (the
    capture gate).  [false] implies [true] ([mvp_copy_lead_okb_app]). *)
Section Lead.
Context (app : bool) (Σ : global_declarations) (C : kername) (cmd : mutual_inductive_body).

Definition mvp_lead_ic (Γ : context) (ts : list term) (Δ : context) : bool :=
  if app then mvp_inst_check_app (lookup_global Σ) mvp_poly_inst Γ ts Δ
  else mvp_inst_check (lookup_global Σ) mvp_mono_inst Γ ts Δ.

Local Notation cls q t := (mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t).

(** Terms [ts] at [q] non-leading fields above [Γ = params ,,, leading fields]:
    they avoid the [q] innermost variables and their lowerings instantiate [Δ]. *)
Definition mvp_lead_instb (Γ : context) (q : nat) (ts : list term) (Δ : context) : bool :=
  forallb (mvp_lower_okb q) ts && mvp_lead_ic Γ (map (mvp_lower q) ts) Δ.

Definition mvp_lead_fieldb (Γ : context) (g q : nat) (t : term) : bool :=
  match cls q t with
  | mk_rec b idx =>
    match nth_error cmd.(ind_bodies) b with
    | Some cb => mvp_lead_instb Γ (q - g) idx (mvp_index_tele g cb)
    | None => true
    end
  | mk_pi _ _ _ _ b idx =>
    match nth_error cmd.(ind_bodies) b with
    | Some cb => mvp_lead_instb Γ (S (q - g)) idx (mvp_index_tele g cb)
    | None => true
    end
  | mk_fixed => true
  end.

Fixpoint mvp_lead_fieldsb (Γ : context) (g q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T => mvp_lead_fieldb Γ g q d.(decl_type) && mvp_lead_fieldsb Γ g (S q) T
  end.

Definition mvp_lead_ctx (c : constructor_body) : context :=
  let A := List.rev c.(cstr_args) in
  cmd.(ind_params) ,,, List.rev (firstn (mvp_lead C A) A).

Definition mvp_copy_lead_ctorb (bc : one_inductive_body) (c : constructor_body) : bool :=
  let A := List.rev c.(cstr_args) in
  let g := mvp_lead C A in
  mvp_lead_fieldsb (mvp_lead_ctx c) g 0 A &&
  mvp_lead_instb (mvp_lead_ctx c) (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc).

(** The restriction for a container [cmd] used at a key. *)
Definition mvp_copy_lead_okb : bool :=
  forallb (fun bc => forallb (mvp_copy_lead_ctorb bc) bc.(ind_ctors)) cmd.(ind_bodies).

(** *** Spec *)

Lemma mvp_lead_fieldsb_spec Γ g T : forall q, mvp_lead_fieldsb Γ g q T ->
  forall Ξ1 d Ξ2, T = Ξ1 ++ d :: Ξ2 -> mvp_lead_fieldb Γ g (q + #|Ξ1|) d.(decl_type).
Proof.
  induction T as [|d' T IH]; intros q h Ξ1 d Ξ2 e; [now destruct Ξ1|].
  cbn in h. move/andP: h => [hd hT]. destruct Ξ1 as [|d1 Ξ1]; cbn in e; injection e as e1 e2.
  - subst d'. now rewrite Nat.add_0_r.
  - rewrite /= -Nat.add_succ_comm. exact (IH _ hT _ _ _ e2).
Qed.

Lemma mvp_lead_fieldb_rec Γ g q t b idx cb : mvp_lead_fieldb Γ g q t -> cls q t = mk_rec b idx ->
  nth_error cmd.(ind_bodies) b = Some cb -> mvp_lead_instb Γ (q - g) idx (mvp_index_tele g cb).
Proof. rewrite /mvp_lead_fieldb. intros h e hb. now rewrite e hb in h. Qed.

Lemma mvp_lead_fieldb_pi Γ g q t na s1 s2 X b idx cb : mvp_lead_fieldb Γ g q t -> cls q t = mk_pi na s1 s2 X b idx ->
  nth_error cmd.(ind_bodies) b = Some cb -> mvp_lead_instb Γ (S (q - g)) idx (mvp_index_tele g cb).
Proof. rewrite /mvp_lead_fieldb. intros h e hb. now rewrite e hb in h. Qed.

(** Per-field and per-result reading of the restriction. *)
Theorem mvp_copy_lead_okb_spec : mvp_copy_lead_okb ->
  forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  let A := List.rev c.(cstr_args) in let g := mvp_lead C A in
  (forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> mvp_lead_fieldb (mvp_lead_ctx c) g #|Ξ1| d.(decl_type)) /\
  mvp_lead_instb (mvp_lead_ctx c) (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc).
Proof.
  intros h bc c hb hc. move: h => /forallb_forall /(_ bc hb) /forallb_forall /(_ c hc) /andP [hf hr].
  split; [|exact hr]. intros Ξ1 d Ξ2 e. exact (mvp_lead_fieldsb_spec _ _ _ 0 hf _ _ _ e).
Qed.

(** *** The same check at an arbitrary lead length (G7c-2b)

    [mvp_copy_lead_ctorb] is the instance [g := mvp_lead C A].  Lambda keys cut the
    leading fields earlier (at the first β-field), so their gate asks the check at
    that shorter length. *)
Definition mvp_lead_ctorb_at (g : nat) (bc : one_inductive_body) (c : constructor_body) : bool :=
  let A := List.rev c.(cstr_args) in
  let Γ := cmd.(ind_params) ,,, List.rev (firstn g A) in
  mvp_lead_fieldsb Γ g 0 A && mvp_lead_instb Γ (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc).

Lemma mvp_lead_ctorb_at_lead bc c :
  mvp_lead_ctorb_at (mvp_lead C (List.rev c.(cstr_args))) bc c = mvp_copy_lead_ctorb bc c.
Proof. reflexivity. Qed.

Lemma mvp_lead_ctorb_at_spec g bc c : mvp_lead_ctorb_at g bc c ->
  let A := List.rev c.(cstr_args) in
  let Γ := cmd.(ind_params) ,,, List.rev (firstn g A) in
  (forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> mvp_lead_fieldb Γ g #|Ξ1| d.(decl_type)) /\
  mvp_lead_instb Γ (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc).
Proof.
  move/andP => [hf hr]. split; [|exact hr].
  intros Ξ1 d Ξ2 e. exact (mvp_lead_fieldsb_spec _ _ _ 0 hf _ _ _ e).
Qed.

(** *** Index-free containers satisfy the restriction *)

Lemma mvp_lead_instb_nil Γ q : mvp_lead_instb Γ q [] [].
Proof. rewrite /mvp_lead_instb /mvp_lead_ic. by case: app. Qed.

Lemma mvp_lead_fieldb_free Γ g q t : mvp_index_free cmd ->
  (forall cb, In cb cmd.(ind_bodies) -> cb.(ind_indices) = []) -> mvp_lead_fieldb Γ g q t.
Proof.
  intros hfree hind. rewrite /mvp_lead_fieldb.
  destruct (cls q t) as [b idx|na s1 s2 X b idx|] eqn:e; [| |reflexivity].
  - have [_ ->] := mvp_classify_rec_free _ _ _ _ _ _ _ _ hfree e.
    destruct nth_error as [cb|] eqn:hb; [|reflexivity].
    rewrite /mvp_index_tele (hind cb (nth_error_In _ _ hb)). apply mvp_lead_instb_nil.
  - have [_ [_ ->]] := mvp_classify_pi_free _ _ _ _ _ _ _ _ _ _ _ _ hfree e.
    destruct nth_error as [cb|] eqn:hb; [|reflexivity].
    rewrite /mvp_index_tele (hind cb (nth_error_In _ _ hb)). apply mvp_lead_instb_nil.
Qed.

Theorem mvp_copy_lead_okb_of_free :
  (forall cb, In cb cmd.(ind_bodies) -> cb.(ind_indices) = [] /\ forall c, In c cb.(ind_ctors) -> c.(cstr_indices) = []) ->
  mvp_copy_lead_okb.
Proof.
  intros h. have hfree : mvp_index_free cmd.
  { apply mvp_index_free_of. apply forallb_forall. intros cb hcb. now rewrite (proj1 (h cb hcb)). }
  have hind : forall cb, In cb cmd.(ind_bodies) -> cb.(ind_indices) = [] by intros cb hcb; exact (proj1 (h cb hcb)).
  apply forallb_forall. intros bc hbc. apply forallb_forall. intros c hc.
  rewrite /mvp_copy_lead_ctorb (proj2 (h bc hbc) c hc) /mvp_index_tele (hind bc hbc).
  change (List.rev (lift_context (mvp_lead C (List.rev (cstr_args c))) 0 [])) with (@nil context_decl).
  rewrite mvp_lead_instb_nil andb_true_r.
  generalize (mvp_lead_ctx c) (mvp_lead C (List.rev (cstr_args c))) 0.
  induction (List.rev (cstr_args c)) as [|d A IH]; intros Γ g q; [reflexivity|].
  cbn. rewrite IH andb_true_r. exact (mvp_lead_fieldb_free _ _ _ _ hfree hind).
Qed.
End Lead.

(** G7d-2: the mono form of the lead checks implies the application-aware one. *)
Lemma mvp_lead_instb_app Σ Γ q ts Δ : mvp_lead_instb false Σ Γ q ts Δ -> mvp_lead_instb true Σ Γ q ts Δ.
Proof.
  rewrite /mvp_lead_instb /mvp_lead_ic. move=> /andP [-> h] /=.
  exact (mvp_inst_check_app_of _ _ _ (fun ud u h => mvp_poly_inst_of_mono ud u h) _ _ _ h).
Qed.

Lemma mvp_lead_fieldb_app Σ C cmd Γ g q t : mvp_lead_fieldb false Σ C cmd Γ g q t -> mvp_lead_fieldb true Σ C cmd Γ g q t.
Proof.
  rewrite /mvp_lead_fieldb. destruct mvp_classify as [b idx|na s1 s2 X b idx|]; [| |easy];
    (destruct nth_error; [apply mvp_lead_instb_app|easy]).
Qed.

Lemma mvp_lead_fieldsb_app Σ C cmd Γ g T : forall q,
  mvp_lead_fieldsb false Σ C cmd Γ g q T -> mvp_lead_fieldsb true Σ C cmd Γ g q T.
Proof.
  induction T as [|d T IH]; intros q; [easy|]. cbn. move=> /andP [h1 h2].
  by rewrite (mvp_lead_fieldb_app _ _ _ _ _ _ _ h1) (IH _ h2).
Qed.

Lemma mvp_lead_ctorb_at_app Σ C cmd g bc c : mvp_lead_ctorb_at false Σ C cmd g bc c -> mvp_lead_ctorb_at true Σ C cmd g bc c.
Proof.
  rewrite /mvp_lead_ctorb_at. move=> /andP [h1 h2].
  by rewrite (mvp_lead_fieldsb_app _ _ _ _ _ _ _ h1) (mvp_lead_instb_app _ _ _ _ _ h2).
Qed.

Lemma mvp_copy_lead_okb_app Σ C cmd : mvp_copy_lead_okb false Σ C cmd -> mvp_copy_lead_okb true Σ C cmd.
Proof.
  rewrite /mvp_copy_lead_okb. apply forallb_impl => bc _. apply forallb_impl => c _.
  exact (mvp_lead_ctorb_at_app Σ C cmd _ bc c).
Qed.

(** ** Copy index restriction (G5, decidable)

    Every body's index context is checked alone, in the empty context: its
    types mention neither the container parameters nor anything outside the
    monomorphic environment.  The copy arity, typed in the target's
    environment without the block, would otherwise mention the block through
    the key arguments ([copy_indices_wf]). *)
Definition mvp_copy_indices_okb (Σ : global_declarations) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => mvp_ctx_check (lookup_global Σ) mvp_mono_inst [] bc.(ind_indices)) cmd.(ind_bodies).

Lemma mvp_copy_indices_okb_spec Σ cmd : mvp_copy_indices_okb Σ cmd ->
  forall b0 bc, nth_error cmd.(ind_bodies) b0 = Some bc -> mvp_ctx_check (lookup_global Σ) mvp_mono_inst [] bc.(ind_indices).
Proof. move=> /forallb_forall h b0 bc hb. exact (h bc (nth_error_In _ _ hb)). Qed.

Lemma mvp_copy_indices_okb_of_free Σ cmd : (forall bc, In bc cmd.(ind_bodies) -> bc.(ind_indices) = []) ->
  mvp_copy_indices_okb Σ cmd.
Proof. intros h. apply forallb_forall. intros bc hb. now rewrite (h bc hb). Qed.

(** G7d-2: the same restriction read by the application-aware inference with
    constraint-free polymorphic instances (capture gate); implied by
    [mvp_copy_indices_okb]. *)
Definition mvp_copy_indices_capb (Σ : global_declarations) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => mvp_ctx_check_app (lookup_global Σ) mvp_poly_inst [] bc.(ind_indices)) cmd.(ind_bodies).

Lemma mvp_copy_indices_capb_spec Σ cmd : mvp_copy_indices_capb Σ cmd ->
  forall b0 bc, nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_ctx_check_app (lookup_global Σ) mvp_poly_inst [] bc.(ind_indices).
Proof. move=> /forallb_forall h b0 bc hb. exact (h bc (nth_error_In _ _ hb)). Qed.

Lemma mvp_copy_indices_capb_of_okb Σ cmd : mvp_copy_indices_okb Σ cmd -> mvp_copy_indices_capb Σ cmd.
Proof.
  rewrite /mvp_copy_indices_okb /mvp_copy_indices_capb. apply forallb_impl => bc _ h.
  exact (mvp_ctx_check_app_of _ _ _ (fun ud u h => mvp_poly_inst_of_mono ud u h) _ _ h).
Qed.

(** ** Item 6: index contexts over the container parameters (scoped)

    The index context [I] of a container body may mention the container
    parameters (for instance [All (A : Type) (P : A -> Type) : list A -> Type]).
    The index context of a copy is [I] under the key universe instance and
    the key parameter substitution ([mvp_key_indices]; this is what the
    compiler has always produced, [mvp_copy_indices]).  The scoped
    restriction: that instantiated context is checked alone, in the EMPTY
    context and in the environment without the block.  So it is closed: an
    index type may mention a container parameter only when the key
    instantiates that parameter by a closed term that names neither the
    block nor a captured field.

    [mvp_copy_ixb] is [old || new] for one body: the former check (the
    uninstantiated [I] is closed and well formed) or the check of the
    instantiated context, whose universes are tested in the mode [ue] of
    the key. *)
Definition mvp_key_indices (k : mvp_key) (bc : one_inductive_body) : context :=
  subst_context (List.rev k.2) 0 (subst_instance k.1.2 bc.(ind_indices)).

Definition mvp_copy_ixb (ue : option LevelSet.t) (Σ : global_declarations) (k : mvp_key) (bc : one_inductive_body) : bool :=
  mvp_ctx_check_app (lookup_global Σ) mvp_poly_inst [] bc.(ind_indices) ||
  (mvp_ctx_check_app (lookup_global Σ) mvp_poly_inst [] (mvp_key_indices k bc) &&
   forallb (fun d => mvp_ufreeb ue d.(decl_type)) (mvp_key_indices k bc)).

Definition mvp_copy_indices_keyb (ue : option LevelSet.t) (Σ : global_declarations) (k : mvp_key)
  (cmd : mutual_inductive_body) : bool :=
  forallb (mvp_copy_ixb ue Σ k) cmd.(ind_bodies).

Lemma mvp_copy_indices_keyb_spec ue Σ k cmd : mvp_copy_indices_keyb ue Σ k cmd ->
  forall b0 bc, nth_error cmd.(ind_bodies) b0 = Some bc -> mvp_copy_ixb ue Σ k bc.
Proof. move=> /forallb_forall h b0 bc hb. exact (h bc (nth_error_In _ _ hb)). Qed.

(** No key accepted by the former check is rejected. *)
Lemma mvp_copy_indices_keyb_of_capb ue Σ k cmd : mvp_copy_indices_capb Σ cmd -> mvp_copy_indices_keyb ue Σ k cmd.
Proof. rewrite /mvp_copy_indices_capb /mvp_copy_indices_keyb. apply forallb_impl => bc _ h. by rewrite /mvp_copy_ixb h. Qed.

(** The index telescope an original occurrence of the key [k] at the
    instance [u] is checked against: the container's own when its index
    context passes the former check (it is then closed, and the two
    telescopes coincide), the instantiated one otherwise. *)
Definition mvp_occ_index_tele (Σ : global_declarations) (k : mvp_key) (u : Instance.t) (bc : one_inductive_body) : context :=
  List.rev (if mvp_ctx_check_app (lookup_global Σ) mvp_poly_inst [] bc.(ind_indices)
            then subst_instance u bc.(ind_indices) else mvp_key_indices k bc).

End WithOrc1.
