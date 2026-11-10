(** * Fresh names do not occur in a well-formed environment

    A renaming of global inductives [f] that fixes every name declared in a
    well-formed environment [Σ] fixes every term typed in [Σ], every context
    well formed in [Σ], and every declaration of [Σ] ([fixed_env_rename_agree]):
    [rename_agree f Σ Σ].  Instantiated with a renaming that only moves names
    fresh for [Σ], this is the statement that a fresh name occurs in no
    declaration of [Σ].  The proof is an induction on typing ([typing_ind_env])
    mirroring [typecheck_closed]; the case contexts of a match are fixed
    because they are equal, up to binder names, to the contexts its
    declaration computes.

    The file is generic (no set model content) and could move to [pcuic]. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICEquality PCUICTyping PCUICInductiveRenaming PCUICInductiveRenamingFacts.

Set Default Goal Selector "!".

Section Commute.
Context (f : kername -> kername).
Local Notation rn := (nested_map_names f).
Local Notation rnc := (map_context (nested_map_names f)).

Lemma rn_lift_context n k (Γ : context) : rnc (lift_context n k Γ) = lift_context n k (rnc Γ).
Proof.
  rewrite !lift_context_alt map_context_length.
  unfold map_context. rewrite map_mapi mapi_map. apply mapi_ext.
  intros i [na [b|] A s]; unfold lift_decl, map_decl; cbn; now rewrite !nested_map_names_lift.
Qed.

Lemma rn_subst_telescope s k (Γ : context) : rnc (subst_telescope s k Γ) = subst_telescope (map rn s) k (rnc Γ).
Proof.
  unfold subst_telescope, map_context. rewrite map_mapi mapi_map. apply mapi_ext.
  intros i [na [b|] A s']; unfold map_decl; cbn; now rewrite !nested_map_names_subst.
Qed.

Lemma rn_smash_context (Γ Δ : context) : rnc (smash_context Γ Δ) = smash_context (rnc Γ) (rnc Δ).
Proof.
  induction Δ as [|[na [b|] A s] Δ IH] in Γ |- *; [reflexivity| |].
  - change (rnc (smash_context (subst_context [b] 0 Γ) Δ) = smash_context (subst_context [rn b] 0 (rnc Γ)) (rnc Δ)).
    now rewrite IH nested_map_names_subst_context.
  - change (rnc (smash_context (Γ ++ [vass na s A]) Δ) = smash_context (rnc Γ ++ [vass na s (rn A)]) (rnc Δ)).
    rewrite IH. unfold map_context. now rewrite map_app.
Qed.

Lemma rn_expand_lets_k_ctx Γ k Δ : rnc (expand_lets_k_ctx Γ k Δ) = expand_lets_k_ctx (rnc Γ) k (rnc Δ).
Proof.
  unfold expand_lets_k_ctx. rewrite nested_map_names_subst_context rn_lift_context nested_map_names_extended_subst.
  now rewrite context_assumptions_map map_context_length.
Qed.

Lemma rn_reln l p (Γ : context) : map rn l = l -> map rn (reln l p Γ) = reln l p Γ.
Proof.
  induction Γ as [|[na [b|] A s] Γ IH] in l, p |- *; cbn; intros h; [exact h| |]; apply IH; [exact h|].
  cbn. now rewrite h.
Qed.

Lemma rn_to_extended_list_k Γ k : map rn (to_extended_list_k Γ k) = to_extended_list_k Γ k.
Proof. now apply rn_reln. Qed.

Lemma rn_it_sort_of_prod Γ s : it_sort_of_prod (rnc Γ) s = it_sort_of_prod Γ s.
Proof.
  unfold it_sort_of_prod. induction Γ as [|[na [b|] A s'] Γ IH] in s |- *; cbn; [reflexivity| |]; apply IH.
Qed.

Lemma rn_it_mkProd_or_LetIn Γ s t : rn (it_mkProd_or_LetIn Γ s t) = it_mkProd_or_LetIn (rnc Γ) s (rn t).
Proof.
  unfold it_mkProd_or_LetIn. induction Γ as [|[na [b|] A s'] Γ IH] in s, t |- *; cbn; [reflexivity| |]; apply IH.
Qed.
End Commute.

Lemma it_mkProd_or_LetIn_inj Γ Γ' s s' t t' : #|Γ| = #|Γ'| ->
  it_mkProd_or_LetIn Γ s t = it_mkProd_or_LetIn Γ' s' t' -> Γ = Γ' /\ t = t'.
Proof.
  unfold it_mkProd_or_LetIn.
  induction Γ as [|d Γ IH] in Γ', s, s', t, t' |- *; destruct Γ' as [|d' Γ']; cbn; try discriminate; [now intros _ ->|].
  intros [= hl] e. destruct (IH _ _ _ _ _ hl e) as [-> e'].
  destruct d as [na [b|] A sd], d' as [na' [b'|] A' sd']; cbn in e'; try discriminate; injection e'; intros; subst; auto.
Qed.

(** ** Renamings fixing the declared names *)

Definition fixes_names (Σ : global_env) (f : kername -> kername) :=
  forall k, lookup_env Σ k <> None -> f k = k.

Lemma fixes_names_add Σ f kn d : fixes_names Σ f -> f kn = kn -> fixes_names (add_global_decl Σ (kn, d)) f.
Proof.
  intros h hkn k. unfold lookup_env, add_global_decl. cbn.
  destruct (eqb_spec k kn) as [->|ne]; [now intros|]. apply h.
Qed.

Lemma In_lookup_global decls k d : In (k, d) decls -> lookup_global decls k <> None.
Proof.
  induction decls as [|[k' d'] decls IH]; cbn; [now intros []|].
  intros [e|hin]; destruct (eqb_spec k k'); try discriminate; [injection e; congruence|].
  now apply IH.
Qed.

Lemma fixes_names_In Σ f k d : fixes_names Σ f -> In (k, d) Σ.(declarations) -> f k = k.
Proof. intros h hin. apply h. exact (In_lookup_global _ _ _ hin). Qed.

Lemma lookup_global_In decls k d : lookup_global decls k = Some d -> In (k, d) decls.
Proof.
  induction decls as [|[k' d'] decls IH]; cbn; [discriminate|].
  destruct (eqb_spec k k') as [->|]; [intros [= ->]; now left|intros h; right; now apply IH].
Qed.

Lemma fixes_names_lookup Σ f k d : fixes_names Σ f -> lookup_env Σ k = Some d -> f k = k.
Proof. intros h e. apply h. now rewrite e. Qed.

Lemma rn_projs f ind npars u params sorts k :
  f (inductive_mind ind) = inductive_mind ind -> map (nested_map_names f) params = params ->
  map (nested_map_names f) (projs ind npars u params sorts k) = projs ind npars u params sorts k.
Proof.
  intros hi hp. induction k as [|k IH]; cbn; [reflexivity|].
  rewrite IH hp. unfold nested_map_inductive. rewrite hi. now destruct ind.
Qed.

(** The judgment predicate of the induction. *)
Definition fixed_judgment (Σ : global_env) (j : judgment) :=
  forall f, fixes_names Σ f -> lift_wf_term (fun t => nested_map_names f t = t) j.

Lemma All_local_env_fixed (Q : context -> judgment -> Type) Σ Γ f :
  (forall Γ j, Q Γ j -> fixed_judgment Σ j) -> All_local_env Q Γ -> fixes_names Σ f ->
  map_context (nested_map_names f) Γ = Γ.
Proof.
  intros hq all hf. induction all as [|Γ na s t all IH hj|Γ na s b t all IH hj]; [reflexivity| |].
  - destruct (hq _ _ hj f hf) as [_ ht]. cbn in ht.
    change (map_context (nested_map_names f) Γ ,, vass na s (nested_map_names f t) = Γ ,, vass na s t).
    now rewrite IH ht.
  - destruct (hq _ _ hj f hf) as [hb ht]. cbn in hb, ht.
    change (map_context (nested_map_names f) Γ ,, vdef na s (nested_map_names f b) (nested_map_names f t) = Γ ,, vdef na s b t).
    now rewrite IH hb ht.
Qed.

(** ** Declarations are fixed *)

Section Declarations.
Context `{cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.
Local Notation Pj := (fun (Σ : global_env_ext) (_ : context) j => fixed_judgment Σ.1 j).

Lemma it_mkProd_fixed f Γ s t (hΓ : #|Γ| = #|Γ|) :
  nested_map_names f (it_mkProd_or_LetIn Γ s t) = it_mkProd_or_LetIn Γ s t ->
  map_context (nested_map_names f) Γ = Γ /\ nested_map_names f t = t.
Proof.
  rewrite rn_it_mkProd_or_LetIn. apply it_mkProd_or_LetIn_inj. now rewrite map_context_length.
Qed.

Lemma on_constructor_fixed (Σ : global_env_ext) kn m i b indices c cu f :
  map_context (nested_map_names f) m.(ind_params) = m.(ind_params) ->
  fixes_names Σ.1 f -> f kn = kn ->
  on_constructor Pj Σ kn m i b indices c cu -> rename_cstr f c = c.
Proof.
  intros hpar hf hkn h.
  have hf' : fixes_names (arities_env Σ kn m).1 f by apply fixes_names_add.
  destruct (on_ctype h f hf') as [_ hty]. cbn in hty.
  have e := cstr_eq h. rewrite e in hty.
  destruct (it_mkProd_fixed _ _ _ _ eq_refl hty) as [_ hin].
  destruct (it_mkProd_fixed _ _ _ _ eq_refl hin) as [hargs hc].
  unfold cstr_concl in hc. apply (f_equal (fun t => match t with tInd _ _ a => a | _ => [] end)) in hc. cbn in hc.
  rewrite map_app rn_to_extended_list_k in hc. apply app_inv_head in hc.
  destruct c as [cn ca ci ct car]. unfold rename_cstr. cbn in *.
  rewrite hargs hc. rewrite -e in hty. now rewrite hty.
Qed.

Lemma on_ind_body_fixed (Σ : global_env_ext) kn m i b f :
  map_context (nested_map_names f) m.(ind_params) = m.(ind_params) ->
  fixes_names Σ.1 f -> f kn = kn ->
  on_ind_body Pj Σ kn m i b -> rename_oib f b = b.
Proof.
  intros hpar hf hkn h.
  destruct (onArity h f hf) as [_ hty]. cbn in hty.
  have e := ind_arity_eq h. rewrite e in hty.
  destruct (it_mkProd_fixed _ _ _ _ eq_refl hty) as [_ hin].
  destruct (it_mkProd_fixed _ _ _ _ eq_refl hin) as [hind _].
  have hctors : map (rename_cstr f) b.(ind_ctors) = b.(ind_ctors).
  { have := onConstructors h. clear -hpar hf hkn. induction 1; cbn; [reflexivity|].
    f_equal; [|assumption]. eapply on_constructor_fixed; eassumption. }
  have hprojs : map (rename_proj f) b.(ind_projs) = b.(ind_projs).
  { have := onProjections h.
    destruct (ind_projs b) as [|p ps] eqn:hps; [reflexivity|].
    destruct (ind_ctors b) as [|o [|o' os]] eqn:hcs; try contradiction.
    intros hp. destruct hp as [_ _ _ _ _ hpall]. move: hpall.
    have ho : rename_cstr f o = o by (cbn in hctors; injection hctors).
    have hsm : map_context (nested_map_names f) (smash_context [] (cstr_args o ++ ind_params m)) =
               smash_context [] (cstr_args o ++ ind_params m).
    { rewrite rn_smash_context. unfold map_context. rewrite map_app.
      change (map (map_decl (nested_map_names f)) (cstr_args o)) with (cstr_args (rename_cstr f o)).
      rewrite ho. fold (map_context (nested_map_names f) (ind_params m)). now rewrite hpar. }
    rewrite -hps. clear hps hcs. intros a.
    enough (H : forall l k, Alli (fun k p => Box (on_projection m b kn i o k p)) k l -> map (rename_proj f) l = l)
      by exact (H _ _ a).
    clear a p ps. intros l k a. induction a as [|k p l [hb] a IH]; [reflexivity|]. cbn. rewrite IH. f_equal.
    unfold on_projection in hb.
    destruct nth_error as [d|] eqn:hd; [|contradiction].
    have hd' : map_decl (nested_map_names f) d = d.
    { have := nth_error_map (map_decl (nested_map_names f)) (context_assumptions (cstr_args o) - S k)
        (smash_context [] (cstr_args o ++ ind_params m)).
      change (map (map_decl (nested_map_names f)) ?x) with (map_context (nested_map_names f) x).
      rewrite hsm hd. cbn. now intros [= <-]. }
    destruct hb as [_ hpt _ _].
    destruct p as [pn pr pt ps]. unfold rename_proj. cbn in *. f_equal.
    rewrite hpt nested_map_names_subst nested_map_names_lift rn_projs //.
    - apply rn_to_extended_list_k.
    - f_equal. f_equal. destruct d as [dn db dt ds]. unfold map_decl in hd'. cbn in *.
      now injection hd'. }
  destruct b as [bn bi bs bt bts bk bc bp br]. unfold rename_oib. cbn in *.
  rewrite hind hctors hprojs. rewrite -e in hty. now rewrite hty.
Qed.

Lemma on_inductive_fixed (Σ : global_env_ext) kn m f :
  fixes_names Σ.1 f -> f kn = kn -> on_inductive Pj Σ kn m -> rename_mib_agree f m m.
Proof.
  intros hf hkn h.
  have hpar : map_context (nested_map_names f) m.(ind_params) = m.(ind_params).
  { eapply All_local_env_fixed; [|exact (onParams h)|exact hf]. now intros Γ j hj. }
  constructor; try reflexivity; [symmetry; exact hpar|].
  intros i b hb. rewrite hb. f_equal. symmetry.
  have := onInductives h. intros a. eapply Alli_nth_error in a; [|exact hb].
  eapply on_ind_body_fixed; eassumption.
Qed.

Lemma on_global_decls_fixed univs retro decls f :
  on_global_decls Pj univs retro decls ->
  (forall k, lookup_global decls k <> None -> f k = k) ->
  (forall k d, In (k, ConstantDecl d) decls -> rename_cst f d = d) *
  (forall k m, In (k, InductiveDecl m) decls -> rename_mib_agree f m m).
Proof.
  induction 1 as [|decls kn d all IH data]; intros hf; [split; intros ? ? []|].
  have hkn : f kn = kn by (apply hf; cbn; rewrite eqb_refl; discriminate).
  have hf0 : forall k, lookup_global decls k <> None -> f k = k.
  { intros k hk. apply hf. cbn. destruct (eqb_spec k kn); [discriminate|exact hk]. }
  destruct (IH hf0) as [IHc IHi].
  destruct data as [hfresh hud hu hd].
  have hfd : fixes_names (mk_global_env univs decls retro, universes_decl_of_decl d).1 f by exact hf0.
  split.
  - intros k cd [e|hin]; [|exact (IHc _ _ hin)].
    injection e as -> ->. destruct hd as [hj _]. destruct (hj f hfd) as [hb ht].
    destruct cd as [ty [bo|] u r q]; unfold rename_cst, map_constant_body; cbn in *; congruence.
  - intros k m [e|hin]; [|exact (IHi _ _ hin)].
    injection e as -> ->. eapply on_inductive_fixed; eassumption.
Qed.

Lemma on_global_env_fixed (Σ : global_env) f :
  on_global_env Pj Σ -> fixes_names Σ f ->
  (forall k d, In (k, ConstantDecl d) Σ.(declarations) -> rename_cst f d = d) *
  (forall k m, In (k, InductiveDecl m) Σ.(declarations) -> rename_mib_agree f m m).
Proof. intros [_ h] hf. exact (on_global_decls_fixed _ _ _ f h hf). Qed.
End Declarations.

(** ** Typed terms are fixed *)

Lemma nth_error_fixed {A} (g : A -> A) l n x : map g l = l -> nth_error l n = Some x -> g x = x.
Proof. intros h e. have := nth_error_map g n l. rewrite h e. cbn. now intros [= <-]. Qed.

Lemma Forall_fixed_map {A} (g : A -> A) l : Forall (fun t => g t = t) l -> map g l = l.
Proof. induction 1; cbn; congruence. Qed.

Lemma eq_context_upto_names_fixed f (Γ Δ : context) : eq_context_upto_names Γ Δ ->
  map_context (nested_map_names f) Δ = Δ -> map_context (nested_map_names f) Γ = Γ.
Proof.
  unfold map_context. induction 1 as [|d d' Γ Δ e a IH]; cbn; [reflexivity|].
  intros h. injection h as hd hΔ. rewrite IH //. f_equal.
  destruct e; unfold map_decl, vass, vdef in *; cbn in *; injection hd; intros; congruence.
Qed.

Section Typing.
Context `{cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.
Local Notation rn f := (nested_map_names f).

Definition fixedP (Σ : global_env_ext) (Γ : context) (t T : term) :=
  forall f, fixes_names Σ.1 f -> (nested_map_names f t = t) * (nested_map_names f T = T).
Definition fixedPΓ (Σ : global_env_ext) (Γ : context) :=
  forall f, fixes_names Σ.1 f -> map_context (nested_map_names f) Γ = Γ.
Local Notation Pj := (fun (Σ : global_env_ext) (_ : context) j => fixed_judgment Σ.1 j).

Lemma ctx_inst_fixed Σ Γ args Δ f : ctx_inst (Prop_conj typing fixedP Σ) Γ args Δ -> fixes_names Σ.1 f ->
  Forall (fun t => nested_map_names f t = t) args.
Proof.
  intros c hf. induction c as [|na s t i inst Δ hi c IH|na s b t inst Δ c IH]; [constructor| |assumption].
  constructor; [exact (fst (snd hi f hf))|exact IH].
Qed.

Lemma declared_inductive_fixed (Σ : global_env) f ind m idecl :
  on_global_env Pj Σ -> fixes_names Σ f -> declared_inductive Σ ind m idecl ->
  rename_mib_agree f m m /\ rename_oib f idecl = idecl /\ f (inductive_mind ind) = inductive_mind ind.
Proof.
  intros hg hf [hm hi]. have ha := snd (on_global_env_fixed _ f hg hf) _ _ hm.
  split; [exact ha|split; [|exact (fixes_names_In _ _ _ _ hf hm)]].
  pose proof (rma_bodies _ _ _ ha _ _ hi) as e. rewrite hi in e. injection e as e. exact (eq_sym e).
Qed.

Lemma fix_fixed Σ Γ types mfix f : fixes_names Σ f ->
  All (on_def_type (fun _ j => fixed_judgment Σ j) Γ) mfix ->
  All (on_def_body (fun _ j => fixed_judgment Σ j) types Γ) mfix ->
  map (map_def (nested_map_names f) (nested_map_names f)) mfix = mfix.
Proof.
  intros hf. induction mfix as [|d l IH]; intros ht hb; [reflexivity|].
  inversion ht as [|? ? hd ht']; inversion hb as [|? ? hbd hb']; subst.
  cbn. rewrite IH //. f_equal.
  destruct (hd f hf) as [_ hty]. destruct (hbd f hf) as [hbo _].
  destruct d as [na ty bo ra sd]; unfold map_def; cbn in *; congruence.
Qed.

Lemma ind_predicate_context_fixed f ind m idecl :
  f (inductive_mind ind) = inductive_mind ind ->
  map_context (nested_map_names f) m.(ind_params) = m.(ind_params) ->
  map_context (nested_map_names f) idecl.(ind_indices) = idecl.(ind_indices) ->
  map_context (nested_map_names f) (ind_predicate_context ind m idecl) = ind_predicate_context ind m idecl.
Proof.
  intros hk hp hi. unfold ind_predicate_context.
  have hx : map_context (nested_map_names f) (expand_lets_ctx (ind_params m) (ind_indices idecl)) =
            expand_lets_ctx (ind_params m) (ind_indices idecl).
  { unfold expand_lets_ctx. now rewrite rn_expand_lets_k_ctx hp hi. }
  change (map_context (nested_map_names f) (?d :: ?Γ)) with (map_decl (nested_map_names f) d :: map_context (nested_map_names f) Γ).
  rewrite hx. f_equal. unfold map_decl. cbn. f_equal.
  unfold nested_map_inductive. rewrite hk. destruct ind. f_equal.
  apply rn_to_extended_list_k.
Qed.

Theorem fixed_env_prop : env_prop fixedP Pj fixedPΓ.
Proof.
  apply typing_ind_env.
  - (* judgments *)
    intros Σ wfΣ Γ [tm ty u r] (htm & s & (_ & hty) & _) f hf. split; cbn in *.
    + destruct tm; cbn in *; [exact (fst (snd htm f hf))|exact tt].
    + exact (fst (hty f hf)).
  - (* contexts *)
    intros Σ wfΣ Γ wfΓ _ all f hf. eapply All_local_env_fixed; [|exact all|exact hf]. now intros.
  - (* Rel *)
    intros Σ wfΣ Γ wfΓ n decl hn hΓ f hf. split; [reflexivity|].
    rewrite nested_map_names_lift. f_equal.
    have e := nth_error_fixed (map_decl (nested_map_names f)) Γ n decl (hΓ f hf) hn.
    apply (f_equal decl_type) in e. exact e.
  - (* Sort *)
    intros. split; reflexivity.
  - (* Prod *)
    intros Σ wfΣ Γ wfΓ na t b s1 s2 hΓ _ hj _ hb f hf. destruct (hj f hf) as [_ ht]. cbn in ht.
    split; cbn; [now rewrite ht (fst (hb f hf))|reflexivity].
  - (* Lambda *)
    intros Σ wfΣ Γ wfΓ na t b bty s1 s2 hΓ _ hj _ hbty _ hb f hf. destruct (hj f hf) as [_ ht]. cbn in ht.
    split; cbn; now rewrite ht (fst (hbty f hf)) ?(fst (hb f hf)).
  - (* LetIn *)
    intros Σ wfΣ Γ wfΓ na b bty b' b'ty s s' hΓ _ hj _ hty _ hb f hf. destruct (hj f hf) as [hbo ht]. cbn in hbo, ht.
    split; cbn; [now rewrite hbo ht (fst (hty f hf)) (fst (hb f hf))|].
    rewrite nested_map_names_subst. cbn. now rewrite hbo (fst (hty f hf)).
  - (* App *)
    intros Σ wfΣ Γ wfΓ t na A B sA sB u hΓ _ hj _ hB _ ht _ hu f hf. destruct (hj f hf) as [_ hA]. cbn in hA.
    split; cbn; [now rewrite hA (fst (hB f hf)) (fst (ht f hf)) (fst (hu f hf))|].
    rewrite nested_map_names_subst. cbn. now rewrite (fst (hB f hf)) (fst (hu f hf)).
  - (* Const *)
    intros Σ wfΣ Γ wfΓ cst u decl hglob hΓ hdecl _ f hf. split; [reflexivity|].
    rewrite nested_map_names_instance. f_equal.
    have e := fst (on_global_env_fixed _ f hglob hf) _ _ hdecl.
    apply (f_equal cst_type) in e. exact e.
  - (* Ind *)
    intros Σ wfΣ Γ wfΓ ind u args mdecl idecl isdecl hglob hΓ _ hargs f hf. split; [|reflexivity].
    destruct (declared_inductive_fixed _ f _ _ _ hglob hf isdecl) as (_ & _ & hk).
    cbn. rewrite (Forall_fixed_map _ _ (ctx_inst_fixed _ _ _ _ f hargs hf)).
    unfold nested_map_inductive. rewrite hk. now destruct ind.
  - (* Construct *)
    intros Σ wfΣ Γ wfΓ ind i u args mdecl idecl cdecl isdecl hglob hΓ _ hargs f hf.
    destruct isdecl as [hdi hc].
    destruct (declared_inductive_fixed _ f _ _ _ hglob hf hdi) as (ha & hb & hk).
    have hpar : map_context (nested_map_names f) (ind_params mdecl) = ind_params mdecl := eq_sym (rma_params _ _ _ ha).
    have hcs := f_equal ind_ctors hb. cbn in hcs.
    have hcd := nth_error_fixed _ _ _ _ hcs hc.
    have hca := f_equal cstr_args hcd. have hci := f_equal cstr_indices hcd. cbn in hca, hci.
    change (nested_map_context f ?x) with (map_context (nested_map_names f) x) in hca.
    have ha' := Forall_fixed_map _ _ (ctx_inst_fixed _ _ _ _ f hargs hf).
    split.
    + cbn. rewrite ha'. unfold nested_map_inductive. rewrite hk. now destruct ind.
    + unfold cstr_node_type, cstr_node_indices. cbn.
      unfold nested_map_inductive. rewrite hk. destruct ind as [mind ii]. cbn in *. f_equal.
      rewrite map_app -firstn_map ha'. f_equal.
      rewrite map_map.
      transitivity (map (fun t => subst0 (List.rev args) (expand_lets (cstr_telescope {| inductive_mind := mind; inductive_ind := ii |} mdecl cdecl u) t))
        (map (nested_map_names f) (subst_instance u (cstr_indices cdecl)))).
      * rewrite map_map. apply map_ext. intros t.
        rewrite nested_map_names_subst nested_map_names_expand_lets map_rev ha'. f_equal. f_equal.
        unfold cstr_telescope, app_context, map_context. rewrite map_app.
        fold (map_context (nested_map_names f) (subst_instance u (ind_params mdecl))).
        fold (map_context (nested_map_names f) (subst_instance u (cstr_args cdecl))).
        now rewrite !nested_map_names_instance_context hpar hca.
      * f_equal. change (subst_instance u (cstr_indices cdecl)) with (map (subst_instance u) (cstr_indices cdecl)).
        rewrite map_map. rewrite -{2}hci map_map. apply map_ext. intros t. apply nested_map_names_instance.
  - (* Case *)
    intros Σ wfΣ Γ wfΓ ci p c brs indices ps mdecl idecl isdecl hglob hΓ hnpar hpctx predctx hwfp hcons hwfl
      pret hpret hΓp hallow hrel hparams hcty hc hcof ptm hwfb hbrs heta hpind hpsort hctyp hct f hf.
    split; [|exact (fst (hct f hf))].
    destruct (declared_inductive_fixed _ f _ _ _ hglob hf isdecl) as (ha & hb & hk).
    have hpar : map_context (nested_map_names f) (ind_params mdecl) = ind_params mdecl := eq_sym (rma_params _ _ _ ha).
    have hcs := f_equal ind_ctors hb. have hind := f_equal ind_indices hb. cbn in hcs, hind.
    have hpi := ctx_inst_fixed _ _ _ _ f hparams hf. apply Forall_app in hpi as [hpp hpi].
    have hbr : map (fun b => {| bcontext := map (map_decl (nested_map_names f)) b.(bcontext);
                               bbody := nested_map_names f b.(bbody) |}) brs = brs.
    { clear hwfb. move: hcs hbrs. generalize (ind_ctors idecl) 0. intros l n hcs' hbrs'.
      induction hbrs' as [|n cdecl br l brs' [hbc [_ [[_ hbb] _]]] _ IH]; [reflexivity|].
      cbn in hcs'. injection hcs' as hcd hcs'. cbn. rewrite (IH hcs'). f_equal.
      destruct br as [bctx bbo]. cbn in *. f_equal; [|exact (fst (hbb f hf))].
      eapply eq_context_upto_names_fixed; [exact hbc|].
      unfold cstr_branch_context, expand_lets_ctx. rewrite rn_expand_lets_k_ctx hpar.
      have hca := f_equal cstr_args hcd. cbn in hca.
      change (nested_map_context f ?x) with (map_context (nested_map_names f) x) in hca. now rewrite hca. }
    cbn. rewrite hbr (fst (hc f hf)) (fst (hpret f hf)).
    have hpc : map (map_decl (nested_map_names f)) (pcontext p) = pcontext p.
    { eapply eq_context_upto_names_fixed; [exact hpctx|]. apply ind_predicate_context_fixed; assumption. }
    destruct p as [pp pi psr pu pctx pr]; cbn in *. subst pi.
    rewrite (Forall_fixed_map _ _ hpp) (Forall_fixed_map _ _ hpi) hpc.
    destruct ci as [[cm cii] cn cr]. unfold nested_map_inductive. cbn in *. now rewrite hk.
  - (* Proj *)
    intros Σ wfΣ Γ wfΓ p c u mdecl idecl cdecl pdecl isdecl args s hglob hΓ hcons hcty hc hlen hargs hsty hs hcmp f hf.
    split; [|exact (fst (hs f hf))].
    destruct isdecl as [[hdi _] _].
    destruct (declared_inductive_fixed _ f _ _ _ hglob hf hdi) as (_ & _ & hk).
    cbn. rewrite (Forall_fixed_map _ _ (ctx_inst_fixed _ _ _ _ f hargs hf)) (fst (hc f hf)).
    destruct p as [[pm pi] pn pa]. unfold nested_map_inductive. cbn in *. now rewrite hk.
  - (* Fix *)
    intros Σ wfΣ Γ wfΓ mfix n decl types hg hn hΓ' _ htys _ hbods _ _ _ f hf.
    have hm := fix_fixed _ _ _ _ f hf htys hbods.
    split; [cbn; now rewrite hm|].
    have e := nth_error_fixed _ _ _ _ hm hn. apply (f_equal dtype) in e. exact e.
  - (* CoFix *)
    intros Σ wfΣ Γ wfΓ mfix n decl types hg hn hΓ' _ htys _ hbods _ f hf.
    have hm := fix_fixed _ _ _ _ f hf htys hbods.
    split; [cbn; now rewrite hm|].
    have e := nth_error_fixed _ _ _ _ hm hn. apply (f_equal dtype) in e. exact e.
  - (* Prim *)
    intros Σ wfΣ Γ wfΓ p prim_ty cdecl hΓ _ _ _ _ hp f hf.
    destruct hp as [i|fl|st|a wfl hty hdef hvalue]; try (split; reflexivity).
    have hv : map (nested_map_names f) (array_value a) = array_value a.
    { apply Forall_fixed_map. induction hvalue as [|x l hx _ IH]; [apply Forall_nil|apply Forall_cons; [exact (fst (hx f hf))|exact IH]]. }
    split.
    + cbn. f_equal. destruct a as [au av ad aty]. cbn in *.
      rewrite /map_array_model /=. now rewrite hv (fst (hdef f hf)) (fst (hty f hf)).
    + rewrite prim_type_equation_4. cbn. now rewrite (fst (hty f hf)).
  - (*  *)
    intros Σ wfΣ Γ wfΓ t A B s hΓ _ ht _ hB _ f hf. split; [exact (fst (ht f hf))|exact (fst (hB f hf))].
  - (* Up *)
    intros Σ wfΣ Γ wfΓ A s s' hΓ _ hA _ _ f hf. split; cbn; [now rewrite (fst (hA f hf))|reflexivity].
  - (* Raise *)
    intros Σ wfΣ Γ wfΓ t A s s' hΓ _ ht _ hA _ _ f hf.
    split; [exact (fst (ht f hf))|cbn; now rewrite (fst (hA f hf))].
  - (* Lower *)
    intros Σ wfΣ Γ wfΓ t A s s' hΓ _ ht _ hA _ _ f hf. split; [exact (fst (ht f hf))|exact (fst (hA f hf))].
  - (* UpA *)
    intros Σ wfΣ Γ wfΓ na sA sB A B s s' sT sU t hΓ _ ht _ hT _ _ _ _ _ hU f hf.
    split; [|exact (fst (hU f hf))].
    have eT := fst (hT f hf). cbn in eT |- *. now rewrite eT (fst (ht f hf)).
  - (* Nat *)
    intros Σ wfΣ Γ wfΓ key value md view hglob hΓ found f hf.
    have declared : In (key, InductiveDecl md) Σ.1.(declarations).
    { apply declared_minductive_from_gen. exact found. }
    have fixed := fixes_names_In _ _ _ _ hf declared.
    split; cbn; unfold nested_map_inductive; cbn; now rewrite fixed.

Qed.
End Typing.

(** ** Corollaries *)

Section Corollaries.
Context `{cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.

(** A renaming fixing every declared name fixes every well-typed term and its
    type. *)
Theorem typing_fixed (Σ : global_env_ext) Γ t T f : wf Σ.1 -> Σ ;;; Γ |- t : T ->
  fixes_names Σ.1 f -> nested_map_names f t = t /\ nested_map_names f T = T.
Proof.
  intros wfΣ ht hf. destruct (env_prop_typing fixed_env_prop _ wfΣ _ _ _ ht f hf). now split.
Qed.

(** ... and the declarations of a well-formed environment: the environment
    is its own renaming. *)
Theorem fixed_env_rename_agree (Σ : global_env) f : wf Σ -> fixes_names Σ f ->
  rename_agree f Σ Σ.
Proof.
  intros wfΣ hf.
  destruct (on_global_env_fixed Σ f (env_prop_sigma fixed_env_prop Σ wfΣ) hf) as [hc hi].
  constructor.
  - apply incl_cs_refl.
  - apply Retroknowledge.extends_refl.
  - intros c d hin. now rewrite (hc _ _ hin).
  - intros c d e. now rewrite (hc _ _ (lookup_global_In _ _ _ e)).
  - intros k m hin. exists m. rewrite (fixes_names_In _ _ _ _ hf hin). split; [exact hin|].
    exact (hi _ _ hin).
  - intros k m e. exists m. rewrite (fixes_names_lookup _ _ _ _ hf e). split; [exact e|].
    exact (hi _ _ (lookup_global_In _ _ _ e)).
Qed.

(** The freshness corollary: renaming names that are fresh for a well-formed
    environment (here: any [f] moving only undeclared names) leaves the
    environment, its typed terms and their types unchanged; in particular a
    fresh name occurs in no declaration of the environment. *)
Corollary fresh_rename_agree (Σ : global_env) f :
  wf Σ -> (forall k, f k <> k -> lookup_env Σ k = None) -> rename_agree f Σ Σ.
Proof.
  intros wfΣ h. apply fixed_env_rename_agree; [exact wfΣ|].
  intros k hk. destruct (eqb_spec (f k) k) as [e|ne]; [exact e|]. now apply h in ne.
Qed.

End Corollaries.
