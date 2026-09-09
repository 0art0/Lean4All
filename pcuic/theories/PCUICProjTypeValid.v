(* Distributed under the terms of the MIT license. *)

(** * The stored type of a projection is a type.

    [PCUICValidityProj.v] reduces validity at [type_Proj] to two facts and
    proves everything above them.  This file closes the first of the two,
    [hProjType], which is upstream's [PCUICInductives.declared_projection_type]:

      [isType (Σ.1, ind_universes mdecl)
              (projection_context_gen p.(proj_ind) mdecl idecl) pdecl.(proj_type)]

    Upstream proves it by [PCUICInductives.declared_projections], a strong
    induction on the projection index that rebuilds the argument context of the
    record's single constructor one projection at a time.  That file, and the
    files it rests on ([PCUICSpine.v], [PCUICArities.v], [PCUICContexts.v]),
    are not in this branch's build: they belong to the untyped conversion
    stack this branch replaces.  Everything they contribute that this argument
    actually needs is reproved here, from the typed system:

    - sections 1 and 2, the syntax of [smash_context] and [extended_subst],
      and the well formedness of a smashed context;
    - section 3, the [subslet] for [extended_subst] and the [spine_subst] that
      exhibits a smashed context as an instance of the context it smashes;
    - section 5, the declaration invariants, read off [on_declared_projection];
    - sections 6 to 8, the induction itself.

    ** The residue

    Two facts about the ABSTRACT INSTANCE of a declaration are assumed, in
    section 4, as [hAbstractCons] and [hAbstractId].  Both are upstream lemmas
    of [Conversion/PCUICUnivSubstitutionConv.v]
    ([consistent_instance_ext_abstract_instance] and
    [typed_subst_abstract_instance]); the versions on this branch stop short of
    them, and both go through machinery about universes and about the typing
    judgement that has nothing to do with projections.  They are stated here
    tied to a [declared_minductive], which is the only shape this file uses
    them in.  See section 4 for the record of what was tried against them.

    Nothing is admitted and this file declares no axiom. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICInduction
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv
     PCUICContextSubst PCUICSigmaCalculus PCUICClosed PCUICClosedConv PCUICClosedTyp
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWeakeningConv PCUICWeakeningTyp
     PCUICSubslet PCUICSubstitution PCUICInstConv PCUICOnFreeVars
     PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp
     PCUICWfUniverses PCUICCasePredicate PCUICValidityCase PCUICValidityCtor
     PCUICValidityProj.

From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * 1. Syntax: [smash_context], [extended_subst] and [to_extended_list]     *)
(*                                                                            *)
(*  All of this section is upstream's, from [PCUICContexts.v],                 *)
(*  [Conversion/PCUICWeakeningConv.v], [PCUICSpine.v] and                      *)
(*  [PCUICInductives.v], repeated here because none of those files is in this  *)
(*  build.  Nothing in it mentions typing.                                     *)
(* ========================================================================== *)

(** [Conversion/PCUICWeakeningConv.smash_context_lift]. *)
Lemma smash_context_lift Δ k n Γ :
  smash_context (lift_context n (k + #|Γ|) Δ) (lift_context n k Γ) =
  lift_context n k (smash_context Δ Γ).
Proof.
  revert Δ. induction Γ as [|[na [b|] ty]]; intros Δ; simpl; auto.
  - now rewrite Nat.add_0_r.
  - rewrite -IHΓ.
    rewrite lift_context_snoc /=. f_equal.
    rewrite !subst_context_alt !lift_context_alt !mapi_compose.
    apply mapi_ext=> n' x.
    destruct x as [na' [b'|] ty']; simpl.
    * rewrite !mapi_length /lift_decl /subst_decl /= /map_decl /=; f_equal.
      + f_equal. rewrite Nat.add_0_r distr_lift_subst_rec /=.
        lia_f_equal.
      + rewrite Nat.add_0_r distr_lift_subst_rec; simpl. lia_f_equal.
    * rewrite !mapi_length /lift_decl /subst_decl /= /map_decl /=; f_equal.
      rewrite Nat.add_0_r distr_lift_subst_rec /=.
      repeat (lia || f_equal).
  - rewrite -IHΓ.
    rewrite lift_context_snoc /= // /lift_decl /subst_decl /map_decl /=.
    f_equal.
    rewrite lift_context_app. simpl.
    rewrite /app_context; lia_f_equal.
    rewrite /lift_context // /fold_context_k /= /map_decl /=.
    now lia_f_equal.
Qed.

(** [PCUICContexts.reln_app]. *)
Lemma reln_app acc Γ Δ k : reln acc k (Γ ++ Δ) =
  reln (reln acc k Γ) (#|Γ| + k) Δ.
Proof.
  induction Γ in acc, Δ, k |- *; simpl; auto.
  destruct a as [na [b|] ty]. rewrite IHΓ. f_equal. lia.
  simpl. rewrite IHΓ. f_equal. lia.
Qed.

(** [PCUICContexts.map_subst_app_decomp]. *)
Lemma map_subst_app_decomp (l l' : list term) (k : nat) (ts : list term) :
  map (subst (l ++ l') k) ts = map (fun x => subst l' k (subst (map (lift0 #|l'|) l) k x)) ts.
Proof.
  apply map_ext. apply subst_app_decomp.
Qed.

(** [PCUICContexts.map_reln_ext]. *)
Lemma map_reln_ext (f g : term -> term) k Γ :
  (forall n, n < #|Γ| -> f (tRel (k + n)) = g (tRel (k + n))) ->
  map f (reln [] k Γ) = map g (reln [] k Γ).
Proof.
  intros Hf.
  induction Γ as [|[? [] ?] ?] in k, Hf |- *; simpl; auto.
  - rewrite reln_acc map_app. simpl.
    rewrite map_app /=. rewrite IHΓ //.
    intros. simpl in Hf. specialize (Hf (S n)).
    forward Hf. lia. rewrite -Nat.add_assoc. apply Hf.
  - rewrite reln_acc map_app. simpl.
    rewrite map_app /= IHΓ //.
    intros. simpl in Hf. specialize (Hf (S n)).
    forward Hf. lia. rewrite -Nat.add_assoc. apply Hf.
    f_equal. f_equal. specialize (Hf 0). simpl in Hf.
    forward Hf by lia. now rewrite Nat.add_0_r in Hf.
Qed.

(** [PCUICContexts.extended_subst_to_extended_list_k]. *)
Lemma extended_subst_to_extended_list_k Γ k :
  (map (subst (extended_subst Γ 0) k) (to_extended_list_k Γ k)) =
  to_extended_list_k (smash_context [] Γ) k.
Proof.
  unfold to_extended_list_k.
  induction Γ in k |- *. simpl. reflexivity.
  destruct a as [? [] ?]; simpl.
  - rewrite smash_context_acc //.
    rewrite reln_app. autorewrite with len. simpl.
    rewrite -IHΓ //. rewrite Nat.add_1_r.
    rewrite (reln_lift 1).
    clear.
    rewrite (map_subst_app_decomp [_]).
    rewrite -map_map_compose. f_equal.
    simpl.
    generalize (lift0 #|extended_subst Γ 0|
      (subst0 (extended_subst Γ 0) (lift (context_assumptions Γ) #|Γ| t))).
    intros t0.
    change 1 with #|[t0]|.
    generalize [t0]. clear.
    intros l. generalize (Nat.le_refl k).
    generalize k at 1 3.
    induction Γ as [|[? [] ?] ?] in k, l |- *; simpl. reflexivity.
    simpl. intros k0 le0. apply IHΓ. lia.
    intros k0 lek0. rewrite reln_acc map_app. simpl.
    rewrite map_app. simpl.
    elim: leb_spec_Set => Hle. f_equal. apply IHΓ. lia.
    f_equal. elim: nth_error_spec => [x Hx Hl|Hl]. lia.
    f_equal. lia. lia.
  - rewrite smash_context_acc //.
    simpl.
    rewrite reln_acc map_app.
    rewrite (reln_acc [_] _ (smash_context [] Γ)).
    simpl. rewrite Nat.leb_refl Nat.sub_diag /=. f_equal.
    rewrite -IHΓ //.
    2:{ do 2 f_equal; lia. }
    apply map_reln_ext => n Hn.
    rewrite lift_extended_subst //.
    replace (k + 1 + n) with (S (k + n)) by lia.
    simpl.
    elim: leb_spec_Set => Hle; [|lia].
    elim: leb_spec_Set => Hle'; [|lia].
    replace (S (k + n) - k) with (S n) by lia.
    replace (S (k + n) - (k + 1)) with n by lia.
    simpl.
    rewrite nth_error_map.
    elim: nth_error_spec => [x Hx Hlen|Hlen].
    simpl. rewrite simpl_lift; try lia. f_equal. simpl.
    autorewrite with len in Hlen. lia.
Qed.

(** [PCUICContexts.assumption_context_fold]. *)
Lemma assumption_context_fold f Γ :
  assumption_context Γ -> assumption_context (fold_context_k f Γ).
Proof.
  induction 1; simpl. constructor. rewrite fold_context_k_snoc0.
  now constructor.
Qed.

(** [PCUICContexts.smash_context_app_expand]. *)
Lemma smash_context_app_expand Γ Δ Δ' :
  smash_context Γ (Δ ,,, Δ') =
  smash_context [] Δ ,,, expand_lets_ctx Δ (smash_context Γ Δ').
Proof.
  rewrite smash_context_app smash_context_acc.
  rewrite /expand_lets_k_ctx /app_context. f_equal.
Qed.

(** [PCUICContexts.expand_lets_smash_context]. *)
Lemma expand_lets_smash_context Γ Δ Δ' :
  expand_lets_ctx Γ (smash_context Δ Δ') =
  smash_context (expand_lets_k_ctx Γ #|Δ'| Δ) (expand_lets_ctx Γ Δ').
Proof.
  rewrite /expand_lets_ctx /expand_lets_k_ctx.
  rewrite -smash_context_lift -smash_context_subst /=; len.
Qed.

(** [PCUICInductives.subst_context_lift_context_cancel]. *)
Lemma subst_context_lift_context_cancel s k n Γ :
  n = #|s| ->
  subst_context s k (lift_context n k Γ) = Γ.
Proof.
  intros ->.
  induction Γ as [|[na [b|] ty] Γ']; auto;
    rewrite !lift_context_snoc !subst_context_snoc /= /subst_decl /map_decl /snoc /=; simpl; f_equal;
    auto; f_equal; len;
    rewrite -(Nat.add_0_r #|s|) simpl_subst_rec /= // ?lift0_id //; lia.
Qed.

(** [PCUICSpine.subst_context_lift_context_comm]. *)
Lemma subst_context_lift_context_comm (Γ : context) n k k' s :
  k' = k + n ->
  subst_context s k' (lift_context n k Γ) =
  lift_context n k (subst_context s k Γ).
Proof.
  intros ->; induction Γ as [|[? [] ?] ?] in |- *; auto;
    rewrite !lift_context_snoc !subst_context_snoc !lift_context_snoc /=
      /subst_decl /lift_decl /map_decl /=.
  - rewrite IHΓ //. f_equal. f_equal. f_equal; len.
    rewrite commut_lift_subst_rec. lia. lia_f_equal.
    len.
    rewrite commut_lift_subst_rec. lia. lia_f_equal.
  - f_equal. apply IHΓ => //.
    f_equal; len. rewrite commut_lift_subst_rec //; try lia.
    lia_f_equal.
Qed.

(** [PCUICSpine.subst_lift1] and [PCUICSpine.map_subst_lift1].  Upstream's
    proof goes through [PCUICParallelReduction.subst_skipn'], a file this
    branch does not have; this one is [subst_app_decomp] plus
    [simpl_subst_k]. *)
Lemma subst_lift1 x s t : subst0 (x :: s) (lift0 1 t) = subst0 s t.
Proof.
  change (x :: s) with ([x] ++ s).
  rewrite subst_app_decomp /=.
  now rewrite (simpl_subst_k [_] _ 0 1).
Qed.

Lemma map_subst_lift1 x s l : map (subst0 (x :: s) ∘ lift0 1) l = map (subst0 s) l.
Proof.
  apply map_ext => t. apply subst_lift1.
Qed.

(** [PCUICSpine.map_subst_extended_subst_lift_to_extended_list_k]. *)
Lemma map_subst_extended_subst_lift_to_extended_list_k Γ :
  map (subst0 (extended_subst Γ 0)) (map (lift (context_assumptions Γ) #|Γ|)
    (to_extended_list Γ)) = to_extended_list (smash_context [] Γ).
Proof.
  induction Γ as [|[na [b|] ty] ?]; cbn; auto.
  rewrite (reln_lift 1).
  rewrite -[reln [] 0 (smash_context [] Γ)]IHΓ.
  rewrite !map_map_compose. apply map_ext => x.
  rewrite -Nat.add_1_r -(permute_lift _ _ _ 1). lia.
  rewrite (subst_app_decomp [_]).
  rewrite simpl_subst_k /= //.
  rewrite reln_acc (reln_lift 1) map_app /=.
  rewrite smash_context_acc /= (reln_acc [tRel 0]) (reln_lift 1) map_app /=.
  f_equal.
  rewrite -[reln [] 0 (smash_context [] Γ)]IHΓ.
  rewrite !map_map_compose. apply map_ext => x.
  rewrite -(Nat.add_1_r #|Γ|) -(permute_lift _ _ _ 1). lia.
  rewrite (subst_app_decomp [_]).
  rewrite simpl_subst_k /= //.
  rewrite lift_extended_subst.
  rewrite distr_lift_subst. f_equal.
  autorewrite with len. rewrite simpl_lift; lia_f_equal.
Qed.

(** [PCUICInductives.subst_context_extended_subst_expand]. *)
Lemma subst_context_extended_subst_expand Γ Δ :
  closedn_ctx #|Γ| Δ ->
  subst_context (extended_subst Γ 0) 0 Δ =
  expand_lets_ctx Γ Δ.
Proof.
  intros.
  rewrite /expand_lets_ctx /expand_lets_k_ctx.
  rewrite closed_ctx_lift //.
Qed.

(** [PCUICInductives.projs_subst_above]. *)
Lemma projs_subst_above s (n : nat) ind npars k : n > 0 ->
  map (subst s n) (projs ind npars k) = projs ind npars k.
Proof.
  induction k; simpl; auto. intros.
  f_equal; auto. elim: Nat.leb_spec => //; lia.
Qed.

(** [PCUICInductives.subst_id]: substituting the reversed de Bruijn indices of
    an assumption context into a term closed at that length does nothing. *)
Lemma subst_id s Γ t :
  closedn #|s| t ->
  assumption_context Γ ->
  s = List.rev (to_extended_list Γ) ->
  subst s 0 t = t.
Proof.
  intros cl ass eq.
  autorewrite with sigma.
  rewrite -{2}(subst_ids t).
  eapply inst_ext_closed; eauto.
  intros.
  unfold ids, subst_consn. simpl.
  destruct (snd (nth_error_Some' s x) H). rewrite e.
  subst s.
  rewrite /to_extended_list /to_extended_list_k in e.
  rewrite List.length_rev in cl, H. autorewrite with len in *.
  rewrite reln_alt_eq in e.
  rewrite app_nil_r List.rev_involutive in e.
  clear -ass e. revert e.
  rewrite -{2}(Nat.add_0_r x).
  generalize 0.
  induction Γ in x, ass, x0 |- * => n.
  - simpl in *. rewrite nth_error_nil => //.
  - depelim ass; simpl.
    destruct x; simpl in *; try congruence.
    move=> e; specialize (IHΓ ass); simpl in e.
    specialize (IHΓ _ _ _ e). subst x0. f_equal. lia.
Qed.

(** A declaration of an assumption context has no body. *)
Lemma nth_error_assumption_context Γ n d :
  assumption_context Γ -> nth_error Γ n = Some d -> decl_body d = None.
Proof.
  induction Γ in n, d |- *; destruct n; simpl; try congruence.
  - intros ass [= <-]. now depelim ass.
  - intros ass hn. depelim ass. now eapply IHΓ.
Qed.

(* ========================================================================== *)
(** * 2. Smashing a context preserves well formedness                         *)
(*                                                                            *)
(*  Upstream's [PCUICContexts.v], section [WfEnv].  A let-in of the context is *)
(*  substituted into what stands under it, which is [substitution] with a      *)
(*  one-entry [subslet].                                                       *)
(* ========================================================================== *)

Section WfSmash.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma wf_local_rel_smash_context_gen {Γ Δ Δ'} :
  wf_local Σ (Δ' ,,, Γ) ->
  wf_local_rel Σ (Δ' ,,, Γ) Δ ->
  wf_local_rel Σ Δ' (smash_context Δ Γ).
Proof using wfΣ.
  induction Γ in Δ |- *; simpl; auto.
  intros wfΓ wfΔ. depelim wfΓ; simpl.
  - apply IHΓ; auto. eapply All_local_env_app; auto.
    + constructor; auto; constructor.
    + eapply All_local_env_impl; eauto. simpl; intros.
      now rewrite app_context_assoc.
  - apply IHΓ; auto.
    apply All_local_env_fold, All_local_env_impl with (1 := wfΔ).
    intros Γ' j X.
    apply lift_typing_f_impl with (1 := X) => // ?? HT.
    rewrite Nat.add_0_r.
    eapply (substitution (Γ':=[vdef na b t]) (s := [b])) in HT; eauto.
    rewrite -{1}(subst_empty 0 b).
    repeat constructor.
    rewrite !subst_empty.
    now eapply unlift_TermTyp.
Qed.

Lemma wf_local_rel_smash_context {Γ Δ} :
  wf_local Σ (Δ ,,, Γ) ->
  wf_local_rel Σ Δ (smash_context [] Γ).
Proof using wfΣ.
  intros. eapply wf_local_rel_smash_context_gen; eauto. constructor.
Qed.

Lemma wf_local_smash_end Γ Δ :
  wf_local Σ (Γ ,,, Δ) -> wf_local Σ (Γ ,,, smash_context [] Δ).
Proof using wfΣ.
  intros wf.
  apply All_local_env_app.
  - now apply All_local_env_app_inv in wf.
  - eapply wf_local_rel_smash_context; auto.
Qed.

Lemma wf_local_rel_empty Γ : wf_local_rel Σ [] Γ <~> wf_local Σ Γ.
Proof using Type.
  split.
  - intros h. eapply (All_local_env_impl _ _ _ h). pcuicfo.
    red in X |- *. now rewrite app_context_nil_l in X.
  - intros h. eapply (All_local_env_impl _ _ _ h). pcuicfo.
    red in X |- *. now rewrite app_context_nil_l.
Qed.

Lemma wf_local_smash_context {Γ} :
  wf_local Σ Γ -> wf_local Σ (smash_context [] Γ).
Proof using wfΣ.
  intros; apply wf_local_rel_empty. eapply wf_local_rel_smash_context.
  rewrite ?app_context_nil_l; eauto.
Qed.

End WfSmash.

(* ========================================================================== *)
(** * 3. The substitution a smashed context provides                          *)
(*                                                                            *)
(*  [extended_subst Δ 0] instantiates [Δ] in [smash_context [] Δ]: the         *)
(*  assumptions go to their own de Bruijn indices and the definitions to their *)
(*  bodies.  Upstream's [PCUICContexts.v] and [PCUICInductives.v].             *)
(* ========================================================================== *)

(** [PCUICContexts.subslet_lift]. *)
Lemma subslet_lift {cf} {Σ : global_env_ext} {wfΣ : wf Σ} (Γ Δ : context) s Δ' :
  wf_local Σ (Γ ,,, Δ) ->
  subslet Σ Γ s Δ' ->
  subslet Σ (Γ ,,, Δ) (map (lift0 #|Δ|) s) (lift_context #|Δ| 0 Δ').
Proof.
  move=> wfl.
  induction 1; rewrite ?lift_context_snoc /=; try constructor; auto.
  - simpl.
    rewrite -(subslet_length X).
    rewrite -distr_lift_subst. apply weakening; eauto.
  - rewrite -(subslet_length X).
    rewrite distr_lift_subst. constructor; auto.
    rewrite - !distr_lift_subst. apply weakening; eauto.
Qed.

(** [PCUICContexts.subslet_extended_subst]. *)
Lemma subslet_extended_subst {cf} {Σ : global_env_ext} {wfΣ : wf Σ} Γ Δ :
  wf_local Σ (Γ ,,, Δ) ->
  subslet Σ (Γ ,,, smash_context [] Δ)
    (extended_subst Δ 0)
    (lift_context (context_assumptions Δ) 0 Δ).
Proof.
  move=> wfΔ.
  eapply All_local_env_app_inv in wfΔ as [wfΓ wfΔ].
  induction Δ as [|[na [d|] ?] ?] in wfΔ |- *; simpl; try constructor.
  * depelim wfΔ. repeat red in l, l0.
    specialize (IHΔ wfΔ).
    rewrite lift_context_snoc /lift_decl /= /map_decl /=.
    len.
    constructor => //.
    apply unlift_TermTyp in l.
    eapply (weakening_typing (Γ'' := smash_context [] Δ)) in l.
    len in l. simpl in l. simpl.
    2:{ eapply wf_local_smash_end; pcuic. }
    eapply (substitution (Δ := [])) in l; tea.
  * rewrite smash_context_acc. simpl.
    rewrite /map_decl /= /map_decl /=. simpl.
    depelim wfΔ.
    specialize (IHΔ wfΔ).
    rewrite lift_context_snoc /lift_decl /= /map_decl /=.
    assert (wf_local Σ (Γ ,,, smash_context [] Δ)).
    { eapply wf_local_smash_end. now eapply All_local_env_app. }
    assert (wf_local Σ (Γ ,,, smash_context [] Δ ,, mkdecl na None
        (subst0 (extended_subst Δ 0) (lift (context_assumptions Δ) #|Δ| decl_type)))).
    { simpl. constructor; tas.
      eapply lift_typing_f_impl with (f := fun t => _ (_ t)) (1 := l) => // ?? Hs.
      eapply (weakening_typing (Γ'' := smash_context [] Δ)) in Hs; tas.
      len in Hs.
      now eapply (substitution (Δ := [])) in Hs. }
    constructor.
    - rewrite (lift_extended_subst _ 1).
      rewrite -(lift_context_lift_context 1 _).
      eapply (subslet_lift _ [_]); eauto.
    - eapply meta_conv.
      + econstructor; tas. reflexivity.
      + simpl. rewrite (lift_extended_subst _ 1).
        rewrite distr_lift_subst. f_equal. len.
        now rewrite simpl_lift; try lia.
Qed.

(** [reln_lift] at the one instance used below, with the sum computed so that
    ssreflect's keyed rewriting can find it. *)
Lemma reln_lift1 (G : context) : reln [] 1 G = map (lift0 1) (reln [] 0 G).
Proof. exact (reln_lift 1 0 G). Qed.

(** [PCUICInductives.context_subst_to_extended_list_k]. *)
Lemma context_subst_to_extended_list_k {cf} {Σ : global_env_ext} {wfΣ : wf Σ} Δ :
  wf_local Σ Δ ->
  context_subst Δ
    (map (subst0 (extended_subst Δ 0)) (to_extended_list_k Δ 0))
    (extended_subst Δ 0).
Proof.
  move=> wfΔ.
  generalize 0 at 1 4.
  induction Δ as [|[na [d|] ?] ?] in wfΔ |- *; simpl; auto;
  depelim wfΔ.
  * apply unlift_TermTyp in l.
    intros n. rewrite extended_subst_length. rewrite lift_closed. 1: fvs.
    rewrite /to_extended_list_k /= reln_lift1.
    rewrite map_map_compose map_subst_lift1.
    constructor. apply IHΔ; auto.
  * intros n.
    rewrite /to_extended_list_k /= (reln_acc [tRel 0] 1 Δ) map_app /=.
    constructor.
    rewrite reln_lift1 map_map_compose map_subst_lift1.
    apply IHΔ; auto.
Qed.

(** [PCUICInductives.subslet_extended_subst], the form without the lifting:
    the extended substitution instantiates the context itself, in its own
    smashing.  Upstream's closedness side conditions are discharged here by
    [subject_closed] and [closed_wf_local] rather than by the [fvs] hint
    database, which on this branch does not see through [lift_typing]. *)
Lemma subslet_extended_subst_nil {cf} {Σ : global_env_ext} {wfΣ : wf Σ} Δ :
  wf_local Σ Δ ->
  subslet Σ (smash_context [] Δ) (extended_subst Δ 0) Δ.
Proof.
  move=> wfΔ.
  induction Δ as [|[na [d|] ?] ?] in wfΔ |- *; simpl; auto; depelim wfΔ.
  - constructor.
  - (* a definition: it goes to its own body, substituted *)
    specialize (IHΔ wfΔ).
    apply unlift_TermTyp in l.
    assert (cl : closedn #|Δ| d) by exact (subject_closed l).
    rewrite extended_subst_length (lift_closed _ _ _ cl).
    constructor; [exact IHΔ|].
    eapply (weaken_ctx (smash_context [] Δ)) in l;
      [|apply wf_local_smash_context; assumption].
    exact (substitution (Δ := []) IHΔ l).
  - (* an assumption: it goes to its own de Bruijn index in the smashing *)
    specialize (IHΔ wfΔ).
    assert (cl : closedn #|Δ| decl_type).
    { destruct l as (_ & s & hs & _). exact (subject_closed hs). }
    assert (clΔ : closed_ctx Δ) by exact (closed_wf_local wfΣ wfΔ).
    rewrite smash_context_acc /= /map_decl /= (lift_closed _ _ _ cl).
    assert (wfsm : wf_local Σ (smash_context [] Δ)) by now apply wf_local_smash_context.
    assert (hty : lift_typing typing Σ (smash_context [] Δ)
                    (j_vass na (subst0 (extended_subst Δ 0) decl_type))).
    { apply lift_sorting_it_impl_gen with l => // Hs.
      eapply (weaken_ctx (smash_context [] Δ)) in Hs; [|assumption].
      exact (substitution (Δ := []) IHΔ Hs). }
    rewrite (lift_extended_subst Δ 1).
    constructor.
    + pose proof (subslet_lift (Σ := Σ) (smash_context [] Δ)
                    [vass na (subst0 (extended_subst Δ 0) decl_type)]
                    (extended_subst Δ 0) Δ
                    ltac:(constructor; assumption) IHΔ) as h.
      rewrite (closed_ctx_lift 1 0 Δ clΔ) in h. exact h.
    + eapply refine_type.
      * econstructor; [constructor; eassumption|reflexivity].
      * cbn. rewrite distr_lift_subst. f_equal.
        rewrite lift_closed //. now len.
Qed.

(** [PCUICInductives.spine_subst_smash_inv]: the smashed context is an instance
    of the context it smashes, at [extended_subst].  [spine_subst] is the
    record of PCUICValidityCase.v. *)
Lemma spine_subst_smash_inv {cf} {Σ : global_env_ext} {wfΣ : wf Σ} (Δ : context) :
  wf_local Σ Δ ->
  spine_subst (Σ := Σ) (smash_context [] Δ)
    (to_extended_list (smash_context [] Δ)) (extended_subst Δ 0) Δ.
Proof.
  move=> wfΔ.
  split.
  - eapply wf_local_smash_context; auto.
  - eapply (PCUICWeakeningTyp.weaken_wf_local (Δ := Δ)); auto.
    apply wf_local_smash_context; auto.
  - rewrite /to_extended_list -extended_subst_to_extended_list_k.
    exact (context_subst_to_extended_list_k (wfΣ := wfΣ) Δ wfΔ).
  - now apply subslet_extended_subst_nil.
Qed.

(* ========================================================================== *)
(** * 4. The abstract instance of a declaration: THE RESIDUE                  *)
(*                                                                            *)
(*  Everything below rests on two facts about the ABSTRACT INSTANCE of a       *)
(*  mutual inductive declaration, in the environment that declaration's own    *)
(*  universes make.  Both are upstream lemmas of                               *)
(*  Conversion/PCUICUnivSubstitutionConv.v; neither survives on this branch,   *)
(*  and neither can be rebuilt here.                                          *)
(* ========================================================================== *)

(** The abstract instance of a declaration, as an [Instance.t].  The invariant
    [on_proj_type] of common/theories/EnvironmentTyping.v writes it exactly
    this way, and so does [projection_context_gen] of PCUICValidityProj.v. *)
Definition uabs (mdecl : mutual_inductive_body) : Instance.t :=
  Instance.of_level_instance (abstract_instance mdecl.(ind_universes)).

(** [subst_instance] on a context is a plain map, so it commutes with a snoc.
    PCUICValidityProj.v has the [vass] instance; the induction below needs the
    general one. *)
Lemma subst_instance_context_snoc u (G : context) d :
  (G ,, d)@[u] = G@[u] ,, map_decl (subst_instance u) d.
Proof. reflexivity. Qed.

(** [PCUICSubstitution.wf_arities_context]: the arities context of a declared
    mutual inductive is well formed in the declaration's own environment. *)
Lemma wf_arities_context {cf} {Σ : global_env_ext} {wfΣ : wf Σ} {mind mdecl} :
  declared_minductive Σ mind mdecl ->
  wf_local (Σ.1, ind_universes mdecl) (arities_context mdecl.(ind_bodies)).
Proof.
  intros Hdecl.
  pose proof (on_declared_minductive wfΣ Hdecl) as oi.
  apply onInductives in oi.
  unfold arities_context.
  revert oi.
  induction (ind_bodies mdecl) using rev_ind; [constructor|].
  intros Ha.
  rewrite rev_map_app.
  simpl. apply Alli_app in Ha as [Hl Hx].
  inv Hx. clear X0.
  apply onArity in X as (_ & s & Hs & _ & Her).
  specialize (IHl Hl).
  econstructor; eauto.
  fold (arities_context l) in *.
  cbn in Her.
  repeat (eexists; cbn; tea).
  now eapply weaken_ctx in Hs.
Qed.

Section AbstractInstance.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** RESIDUE 1, upstream's
    [PCUICUnivSubstitutionConv.consistent_instance_ext_abstract_instance]:
    the abstract instance of a declaration is a consistent instance of that
    declaration's own universe context, in the environment extended by it.

    Upstream proves it from [wf_global_ext], by unfolding the abstract instance
    into [unfold #|univs| Level.lvar] and checking the three components of
    [consistent_instance] against [on_udecl_prop].  It is pure universe
    manipulation and mentions no term; the branch's
    Conversion/PCUICUnivSubstitutionConv.v keeps [subst_instance_id_mdecl] and
    [declared_inductive_wf_global_ext] but stops before this one, and that file
    is not mine to extend.

    Refutation attempted and failed: [mdecl] is not free here, it is the
    declaration a [declared_minductive] names, so the statement cannot be
    instantiated at a declaration that is not in [Σ]; and for a monomorphic
    declaration it is already provable ([abstract_instance Monomorphic_ctx] is
    empty and [consistent_instance] then only asks for length zero), so it is
    not vacuous either.  It is upstream's lemma verbatim, with the
    [Instance.of_level_instance] coercion this branch's [Instance.t] needs. *)
Context (hAbstractCons : forall mind mdecl,
  declared_minductive Σ mind mdecl ->
  consistent_instance_ext (Σ.1, ind_universes mdecl) (ind_universes mdecl)
    (uabs mdecl)).

(** RESIDUE 2, upstream's
    [PCUICUnivSubstitutionConv.typed_subst_abstract_instance]: in that same
    environment the abstract instance acts as the identity on anything typed.

    Upstream proves it by [subst_abstract_instance_id], an [env_prop] induction
    over the whole typing judgement whose universe steps go through
    [subst_abs_universe] and [consistent_instance_ext_subst_abs]; the branch has
    neither, and the induction would have to be redone for this branch's
    conversion rules.

    Refutation attempted and failed: as above, [mdecl] is pinned by a
    [declared_minductive], and the conclusion speaks only of terms that the
    hypothesis has already typed in [(Σ.1, ind_universes mdecl)], so no term is
    universally quantified without occurring in a premise.  Taking [Γ], [t],
    [T] free of the declaration does not make it false: a term typed in that
    environment can only mention levels of [global_ext_levels], and the
    abstract instance is by construction the identity on those. *)
Context (hAbstractId : forall mind mdecl,
  declared_minductive Σ mind mdecl ->
  forall Γ t T, (Σ.1, ind_universes mdecl) ;;; Γ |- t : T ->
    (t@[uabs mdecl] = t) × (T@[uabs mdecl] = T)).

(** ** What the two residues give

    Everything below is proved. *)

(** The abstract instance is the identity on a well formed context of the
    declaration's own environment.  [wf_local] is [All_local_env] of
    [lift_typing], so this is one induction over the context, reading a typing
    off each declaration. *)
Lemma abstract_instance_id_ctx {mind mdecl} (decl : declared_minductive Σ mind mdecl) Γ :
  wf_local (Σ.1, ind_universes mdecl) Γ ->
  Γ@[uabs mdecl] = Γ.
Proof using hAbstractId.
  induction 1 as [|Γ na j wfΓ ih hj|Γ na b t wfΓ ih hj]; [reflexivity| |].
  - rewrite subst_instance_context_snoc ih. f_equal.
    rewrite /map_decl /=.
    destruct hj as (_ & s & hs & _). cbn in hs.
    now rewrite (fst (hAbstractId _ _ decl _ _ _ hs)).
  - rewrite subst_instance_context_snoc ih. f_equal.
    rewrite /map_decl /=.
    destruct hj as (hb & s & hs & _). cbn in hb, hs.
    rewrite (fst (hAbstractId _ _ decl _ _ _ hb)).
    now rewrite (fst (hAbstractId _ _ decl _ _ _ hs)).
Qed.

(** [PCUICUnivSubstitutionTyp.subst_instance_ind_type_id]: the abstract
    instance is the identity on a declared inductive's arity, which [onArity]
    types in the declaration's own environment. *)
Lemma subst_instance_ind_type_id {ind mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  idecl.(ind_type)@[uabs mdecl] = idecl.(ind_type).
Proof using wfΣ hAbstractId.
  intros decli.
  destruct (on_declared_inductive decli) as [_ oib].
  destruct (onArity oib) as (_ & s & hs & _). cbn in hs.
  exact (fst (hAbstractId _ _ (proj1 decli) _ _ _ hs)).
Qed.

(** [PCUICArities.subslet_inds_gen] at the abstract instance: the inductive
    definitions themselves substitute for the arities context.  The branch's
    [PCUICValidityCtor.subslet_inds_gen] produces the instantiated arities
    context, and the instantiation is undone by [abstract_instance_id_ctx]. *)
Lemma subslet_inds_abs {ind mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  subslet (Σ.1, ind_universes mdecl) []
    (inds (inductive_mind ind) (uabs mdecl) (ind_bodies mdecl))
    (arities_context (ind_bodies mdecl)).
Proof using wfΣ hAbstractCons hAbstractId.
  intros decli.
  pose proof (proj1 decli) as declm.
  assert (wfar : wf_local (Σ.1, ind_universes mdecl) (arities_context (ind_bodies mdecl)))
    by exact (wf_arities_context declm).
  pose proof (subslet_inds (Σ := (Σ.1, ind_universes mdecl)) (wfΣ := wfΣ)
                (ind := ind) (u := uabs mdecl) (mdecl := mdecl) (idecl := idecl)
                decli (hAbstractCons _ _ declm)) as hsub.
  rewrite (abstract_instance_id_ctx declm _ wfar) in hsub.
  exact hsub.
Qed.

End AbstractInstance.

(* ========================================================================== *)
(** * 5. The context a projection type is stored in is well formed            *)
(*                                                                            *)
(*  [projection_context_gen] of PCUICValidityProj.v: the smashed parameters,   *)
(*  extended by a value of the record type at the abstract instance.  Only the *)
(*  second entry has content, and it is [type_Ind] followed by the spine of    *)
(*  the parameters, which [spine_subst_smash_inv] of section 3 supplies.       *)
(* ========================================================================== *)

Section ProjContext.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hAbstractCons : forall mind mdecl,
  declared_minductive Σ mind mdecl ->
  consistent_instance_ext (Σ.1, ind_universes mdecl) (ind_universes mdecl)
    (uabs mdecl)).
Context (hAbstractId : forall mind mdecl,
  declared_minductive Σ mind mdecl ->
  forall Γ t T, (Σ.1, ind_universes mdecl) ;;; Γ |- t : T ->
    (t@[uabs mdecl] = t) × (T@[uabs mdecl] = T)).

(** [PCUICInductives.on_inductive_sort]: the sort a declared inductive's arity
    ends at is well formed.  Read off [onArity] through the syntactic
    [wf_universes] of PCUICWfUniverses.v. *)
Lemma on_inductive_sort {ind mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  wf_sort (Σ.1, ind_universes mdecl) (ind_sort idecl).
Proof using wfΣ.
  intros decli.
  destruct (on_declared_inductive decli) as [_ oib].
  pose proof (onArity oib) as ar.
  rewrite oib.(ind_arity_eq) in ar.
  destruct ar as (_ & s & ar & _). cbn in ar.
  eapply typing_wf_universes in ar; auto.
  move/andP: ar => [] har _.
  rewrite !wf_universes_it_mkProd_or_LetIn in har.
  move/and3P: har => [] _ _ har.
  cbn in har. now move/wf_sort_reflect: har.
Qed.

(** [PCUICInductives.wf_projection_context_gen]. *)
Lemma wf_projection_context_gen {ind mdecl idecl cdecl} :
  declared_inductive Σ ind mdecl idecl ->
  on_projections mdecl (inductive_mind ind) (inductive_ind ind)
    idecl (ind_indices idecl) cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (projection_context_gen ind mdecl idecl).
Proof using wfΣ hAbstractCons hAbstractId.
  intros decli onps.
  destruct (on_declared_inductive decli) as [onmib oib].
  assert (wfpars : wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl))
    by exact (onParams onmib).
  assert (wfsm : wf_local (Σ.1, ind_universes mdecl)
                   (smash_context [] (ind_params mdecl)))
    by now apply wf_local_smash_context.
  (* the record type, at the abstract instance, applied to the smashed
     parameters *)
  assert (hind : (Σ.1, ind_universes mdecl) ;;;
            smash_context [] (ind_params mdecl)
            |- mkApps (tInd ind (uabs mdecl))
                 (to_extended_list (smash_context [] (ind_params mdecl)))
               : tSort (ind_sort idecl)).
  { eapply type_arity_spine.
    - eapply (type_Ind _ _ ind (uabs mdecl) mdecl idecl); tea.
      exact (hAbstractCons _ _ (proj1 decli)).
    - rewrite (subst_instance_ind_type_id hAbstractId decli).
      rewrite oib.(ind_arity_eq).
      (* a record has no indices *)
      pose proof (on_projs_noidx _ _ _ _ _ _ onps) as hidx.
      destruct (ind_indices idecl); [|discriminate hidx]. cbn.
      eapply arity_spine_it_mkProd_or_LetIn_sort.
      + exact (on_inductive_sort decli).
      + exact (spine_subst_smash_inv (ind_params mdecl) wfpars). }
  rewrite /projection_context_gen.
  constructor; [exact wfsm|].
  eapply has_sort_isTypeRel; [|exact hind].
  exact (ind_relevance_compat oib).
Qed.

End ProjContext.

(* ========================================================================== *)
(** * 6. The argument context of the first [k] projections                    *)
(*                                                                            *)
(*  [PCUICInductives.projection_arg_ctx]: the last [k] arguments of the        *)
(*  record's constructor, with the inductive definitions substituted for the   *)
(*  arities, weakened past the record value, and with the parameters smashed.  *)
(*  It is the context the substitution [projs ind npars k] fills.              *)
(* ========================================================================== *)

Section ProjArgCtx.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hAbstractCons : forall mind mdecl,
  declared_minductive Σ mind mdecl ->
  consistent_instance_ext (Σ.1, ind_universes mdecl) (ind_universes mdecl)
    (uabs mdecl)).
Context (hAbstractId : forall mind mdecl,
  declared_minductive Σ mind mdecl ->
  forall Γ t T, (Σ.1, ind_universes mdecl) ;;; Γ |- t : T ->
    (t@[uabs mdecl] = t) × (T@[uabs mdecl] = T)).

(** [PCUICInductives.declared_constructor_wf_pars_args]: the parameters
    followed by the constructor's arguments, with the inductive definitions
    substituted for the arities, are well formed. *)
Lemma declared_constructor_wf_pars_args {ind i mdecl idecl cdecl} :
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl)
    (ind_params mdecl ,,,
     subst_context (inds (inductive_mind ind) (uabs mdecl) (ind_bodies mdecl))
       #|ind_params mdecl| (cstr_args cdecl)).
Proof using wfΣ hAbstractCons hAbstractId.
  intros onc.
  epose proof (on_declared_constructor onc) as [[onmib oib] [cs [_ o]]].
  eapply on_cargs in o.
  eapply sorts_local_ctx_All_local_env in o.
  2:{ eapply PCUICWeakeningTyp.weaken_wf_local.
      - exact (wf_arities_context (proj1 (proj1 onc))).
      - now eapply onParams in onmib. }
  rewrite -app_context_assoc -[_ ,,, _]app_context_nil_l app_context_assoc in o.
  eapply (substitution_wf_local (Γ := [])) in o.
  2:exact (subslet_inds_abs hAbstractCons hAbstractId (proj1 onc)).
  rewrite app_context_nil_l in o.
  rewrite subst_context_app in o.
  rewrite closed_ctx_subst in o.
  1: exact (declared_inductive_closed_params (proj1 onc)).
  now rewrite Nat.add_0_r in o.
Qed.

(** [PCUICInductives.projection_arg_ctx]. *)
Definition projection_arg_ctx (ind : inductive) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) (k : nat) : context :=
  let indsubst := inds (inductive_mind ind) (uabs mdecl) mdecl.(ind_bodies) in
  subst_context (extended_subst (ind_params mdecl) 0) 1
    (lift_context 1 0
       (subst_context indsubst #|ind_params mdecl|
          (skipn (context_assumptions (cstr_args cdecl) - k)
             (smash_context [] (cstr_args cdecl))))).

(** [PCUICInductives.wf_projection_arg_ctx]. *)
Lemma wf_projection_arg_ctx {ind mdecl idecl cdecl} :
  declared_constructor Σ (ind, 0) mdecl idecl cdecl ->
  on_projections mdecl (inductive_mind ind) (inductive_ind ind)
    idecl (ind_indices idecl) cdecl ->
  forall k,
  wf_local (Σ.1, ind_universes mdecl)
    (projection_context_gen ind mdecl idecl ,,, projection_arg_ctx ind mdecl cdecl k).
Proof using wfΣ hAbstractCons hAbstractId.
  intros declc onps k.
  assert (clargs : closedn_ctx #|ind_params mdecl|
     (subst_context (inds (inductive_mind ind) (uabs mdecl) (ind_bodies mdecl))
        #|ind_params mdecl| (cstr_args cdecl))).
  { pose proof (declared_constructor_wf_pars_args declc) as wfpa.
    eapply (closed_wf_local (Σ := (Σ.1, ind_universes mdecl)) wfΣ) in wfpa.
    rewrite closedn_ctx_app in wfpa.
    now move/andP: wfpa => [] _. }
  rewrite /projection_arg_ctx.
  rewrite subst_context_lift_context_comm //.
  rewrite /projection_context_gen.
  eapply (weakening_wf_local (Γ'' := [_])).
  2:{ eapply (wf_projection_context_gen hAbstractCons hAbstractId);
      [exact (proj1 declc)|exact onps]. }
  rewrite - !skipn_subst_context.
  eapply All_local_env_app_skipn.
  rewrite -(smash_context_subst []) /=.
  rewrite -(smash_context_subst []) /=.
  rewrite subst_context_nil.
  rewrite subst_context_extended_subst_expand //.
  rewrite -(expand_lets_smash_context _ []).
  rewrite -smash_context_app_expand.
  eapply wf_local_smash_context.
  exact (declared_constructor_wf_pars_args declc).
Qed.

End ProjArgCtx.

(* ========================================================================== *)
(** * 7. The three shapes a projection type can be written in                 *)
(*                                                                            *)
(*  Upstream's [projection_type], [projection_type'] and                       *)
(*  [projection_decls_type].  The last is the shape the [on_proj_type]         *)
(*  invariant stores, over a declaration of the FULLY smashed context          *)
(*  [smash_context [] (cstr_args ++ ind_params)]; the first is the same over a *)
(*  declaration of [smash_context [] cstr_args], with the parameter smashing   *)
(*  written out; the second is that one with the substitutions commuted into   *)
(*  the order the induction produces them.                                     *)
(* ========================================================================== *)

Definition projection_type (mdecl : mutual_inductive_body) (ind : inductive)
    (k : nat) (ty : term) : term :=
  let indsubst := inds (inductive_mind ind) (uabs mdecl) (ind_bodies mdecl) in
  let projsubst := projs ind (ind_npars mdecl) k in
  subst indsubst (S (ind_npars mdecl))
    (subst0 projsubst (lift 1 k
      (subst (extended_subst (ind_params mdecl) 0) k
        (lift (context_assumptions (ind_params mdecl)) (k + #|ind_params mdecl|)
          ty)))).

Definition projection_type' (mdecl : mutual_inductive_body) (ind : inductive)
    (k : nat) (ty : term) : term :=
  let indsubst := inds (inductive_mind ind) (uabs mdecl) (ind_bodies mdecl) in
  let projsubst := projs ind (ind_npars mdecl) k in
  subst0 projsubst
    (subst (extended_subst (ind_params mdecl) 0) (S k)
      (lift 1 k (subst indsubst (k + #|ind_params mdecl|) ty))).

Definition projection_decls_type (mdecl : mutual_inductive_body) (ind : inductive)
    (k : nat) (ty : term) : term :=
  let indsubst := inds (inductive_mind ind) (uabs mdecl) (ind_bodies mdecl) in
  let projsubst := projs ind (ind_npars mdecl) k in
  subst indsubst (S (ind_npars mdecl)) (subst0 projsubst (lift 1 k ty)).

(** [PCUICInductives.on_projections_decl]: every smashed constructor argument
    has a projection. *)
Lemma on_projections_decl {cf} {mdecl ind idecl cdecl} :
  on_projections mdecl (inductive_mind ind) (inductive_ind ind) idecl
    (ind_indices idecl) cdecl ->
  Alli (fun i _ =>
    ∑ pdecl, nth_error (ind_projs idecl)
               (context_assumptions (cstr_args cdecl) - S i) = Some pdecl)
    0 (smash_context [] cdecl.(cstr_args)).
Proof.
  intros X.
  destruct X as [_ _ _ on_projs_all _].
  eapply forall_nth_error_Alli.
  intros i x hx.
  pose proof (snd (nth_error_Some' (ind_projs idecl)
                     (context_assumptions (cstr_args cdecl) - S i))) as h.
  apply h. eapply nth_error_Some_length in hx.
  autorewrite with len in hx. simpl in hx. lia.
Qed.

(** [PCUICInductives.wf_subslet]. *)
Record wf_subslet {cf} (Σ : global_env_ext) Γ s Δ := {
  wf_subslet_ctx : wf_local Σ (Γ ,,, Δ);
  wf_subslet_subslet :> subslet Σ Γ s Δ }.

(** Strong induction on a natural number, in [Type].  Upstream reaches the same
    induction through the [Subterm.rec_wf_rel] tactic of Equations. *)
Lemma nat_strong_rect (P : nat -> Type) :
  (forall n, (forall m, m < n -> P m) -> P n) -> forall n, P n.
Proof.
  intros h n.
  assert (forall m, m < S n -> P m) as h'; [|apply h'; lia].
  induction n as [|n ih].
  - intros m hm. assert (m = 0) as -> by lia. apply h. intros ? ?. lia.
  - intros m hm.
    destruct (Nat.eq_dec m (S n)) as [->|hne]; [|apply ih; lia].
    apply h. intros p hp. apply ih. lia.
Qed.

(* ========================================================================== *)
(** * 8. Two syntactic facts about the stored shape                           *)
(* ========================================================================== *)

(** [nth_error_lift_context_eq] of Syntax/PCUICLiftSubst.v is stated with the
    lifting amount as the length of a context; this is the same with the
    amount free. *)
Lemma nth_error_lift_context_eq' n k (G : context) v :
  nth_error (lift_context n k G) v =
  option_map (lift_decl n (#|G| - S v + k)) (nth_error G v).
Proof.
  induction G in v |- *.
  - simpl. unfold lift_context, fold_context_k; simpl. now rewrite nth_error_nil.
  - simpl. destruct v; rewrite lift_context_snoc.
    + simpl. repeat f_equal; lia.
    + simpl. rewrite IHG; simpl in *. reflexivity.
Qed.

(** [inductive] is a record whose eta is not definitional, and the
    [on_proj_type] invariant rebuilds the inductive from its two fields. *)
Lemma inductive_eta (ind : inductive) :
  {| inductive_mind := inductive_mind ind; inductive_ind := inductive_ind ind |} = ind.
Proof. now destruct ind. Qed.

(** The declaration [on_projection] looks up, in the FULLY smashed context of
    arguments and parameters, is the corresponding declaration of the smashed
    arguments, with the parameters smashed into it.  This is what turns the
    stored [proj_type] into [projection_type] over a smashed argument. *)
Lemma nth_error_smash_args_params {mdecl cdecl idx decl} :
  idx < context_assumptions (cstr_args cdecl) ->
  nth_error (smash_context [] (cstr_args cdecl)) idx = Some decl ->
  nth_error (smash_context [] (cstr_args cdecl ++ ind_params mdecl)) idx =
  Some (subst_decl (extended_subst (ind_params mdecl) 0)
          (context_assumptions (cstr_args cdecl) - S idx)
          (lift_decl (context_assumptions (ind_params mdecl))
             (context_assumptions (cstr_args cdecl) - S idx + #|ind_params mdecl|)
             decl)).
Proof.
  intros hidx hnth.
  rewrite smash_context_app smash_context_acc.
  rewrite nth_error_app_lt.
  { len. }
  rewrite nth_error_subst_context nth_error_lift_context_eq' hnth /=.
  rewrite lift_context_length smash_context_length /= Nat.add_0_r.
  reflexivity.
Qed.

(** [projection_type] and [projection_type'] are the same term: the two
    substitutions commute past each other, the [inds] substitution having
    nothing to do above the parameters and the extended substitution being
    closed at the number of parameters.  This is upstream's computation inside
    [declared_projections]. *)
Lemma projection_type_eq {mdecl ind i ty} :
  closed_ctx (ind_params mdecl) ->
  context_assumptions (ind_params mdecl) = ind_npars mdecl ->
  closedn (i + #|ind_params mdecl| + #|ind_bodies mdecl|) ty ->
  projection_type mdecl ind i ty = projection_type' mdecl ind i ty.
Proof.
  intros clpars parslen clty.
  rewrite /projection_type /projection_type' /=.
  rewrite distr_subst.
  rewrite projs_subst_above; [lia|].
  rewrite projs_length.
  f_equal.
  replace (i + S (ind_npars mdecl)) with (i + ind_npars mdecl + 1) by lia.
  rewrite -(commut_lift_subst_rec _ _ 1 (i + ind_npars mdecl) i); [lia|].
  replace (S i) with (i + 1) by lia.
  rewrite -(commut_lift_subst_rec _ _ 1 i i); [lia|].
  f_equal.
  rewrite distr_subst_rec.
  rewrite map_subst_closedn.
  { rewrite -parslen. now apply closedn_extended_subst. }
  f_equal. len.
  rewrite parslen.
  rewrite -(commut_lift_subst_rec _ _ (ind_npars mdecl)
              (i + #|ind_params mdecl|) (i + #|ind_params mdecl|)); [lia|].
  rewrite lift_closed //.
  rewrite -[X in closedn X _](Nat.add_0_l (i + #|ind_params mdecl|)).
  apply closedn_subst.
  - apply closed_inds.
  - rewrite inds_length Nat.add_0_l. exact clty.
Qed.
(* ========================================================================== *)
(** * 9. The induction                                                        *)
(*                                                                            *)
(*  Upstream's [PCUICInductives.declared_projections], with the substitution   *)
(*  lemma [declared_projections_subslet_ind] it is interleaved with.  The      *)
(*  induction is on the projection index and it is strong: typing the [k]-th   *)
(*  projection's stored type needs the substitution [projs ind npars k], and   *)
(*  the [j]-th entry of that substitution is [tTproj] at the [j]-th            *)
(*  projection, which [type_Proj] types only once that projection's own stored *)
(*  type is known to be a type.                                                *)
(* ========================================================================== *)

Section DeclaredProjections.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hAbstractCons : forall mind mdecl,
  declared_minductive Σ mind mdecl ->
  consistent_instance_ext (Σ.1, ind_universes mdecl) (ind_universes mdecl)
    (uabs mdecl)).
Context (hAbstractId : forall mind mdecl,
  declared_minductive Σ mind mdecl ->
  forall Γ t T, (Σ.1, ind_universes mdecl) ;;; Γ |- t : T ->
    (t@[uabs mdecl] = t) × (T@[uabs mdecl] = T)).

(** What the induction proves at one projection index: the stored type is a
    type, and it comes from a specific smashed constructor argument, in the
    two interchangeable shapes of section 7. *)
Definition proj_ok (ind : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) (cdecl : constructor_body)
    (i : nat) (pdecl : projection_body) : Type :=
  isType (Σ.1, ind_universes mdecl) (projection_context_gen ind mdecl idecl)
    pdecl.(proj_type)
  × ∑ decl,
      [× nth_error (smash_context [] (cstr_args cdecl))
           (context_assumptions (cstr_args cdecl) - S i) = Some decl,
         isType (Σ.1, ind_universes mdecl)
           (arities_context (ind_bodies mdecl) ,,, ind_params mdecl ,,,
            skipn (context_assumptions (cstr_args cdecl) - i)
              (smash_context [] (cstr_args cdecl))) (decl_type decl),
         wf_local (Σ.1, ind_universes mdecl)
           (arities_context (ind_bodies mdecl) ,,, ind_params mdecl ,,,
            smash_context [] (cstr_args cdecl)),
         projection_type mdecl ind i (decl_type decl) = pdecl.(proj_type) &
         projection_type mdecl ind i (decl_type decl) =
           projection_type' mdecl ind i (decl_type decl)].

(** Upstream's [PCUICInductives.declared_projections_subslet_ind]: given the
    conclusion for every SMALLER projection index, the first [i] projections
    form a substitution for the last [i] smashed constructor arguments. *)
Lemma declared_projections_subslet_ind {ind mdecl idecl} :
  forall (decli : declared_inductive Σ ind mdecl idecl) cdecl,
  ind_ctors idecl = [cdecl] ->
  Alli (fun i _ => ∑ pdecl, nth_error (ind_projs idecl)
          (context_assumptions (cstr_args cdecl) - S i) = Some pdecl)
       0 (smash_context [] (cstr_args cdecl)) ->
  forall i,
  (forall i0, i0 < i -> forall x, nth_error (ind_projs idecl) i0 = Some x ->
      proj_ok ind mdecl idecl cdecl i0 x) ->
  on_projections mdecl (inductive_mind ind) (inductive_ind ind) idecl
    (ind_indices idecl) cdecl ->
  i <= context_assumptions (cstr_args cdecl) ->
  context_assumptions (ind_params mdecl) = ind_npars mdecl ->
  #|ind_projs idecl| = context_assumptions (cstr_args cdecl) ->
  wf_subslet (Σ.1, ind_universes mdecl)
    (projection_context_gen ind mdecl idecl)
    (projs ind (ind_npars mdecl) i)
    (projection_arg_ctx ind mdecl cdecl i).
Proof using wfΣ hAbstractCons hAbstractId.
  intros decli cdecl hctors alli i IH onps hile hnpars hprojslen.
  assert (declc : declared_constructor Σ (ind, 0) mdecl idecl cdecl).
  { split; [exact decli|]. now rewrite hctors. }
  split.
  { eapply (wf_projection_arg_ctx hAbstractCons hAbstractId); tea. }
  rewrite /projection_arg_ctx.
  revert IH hile.
  induction i as [|i IHi]; intros IH hile.
  - assert (hsk : skipn (context_assumptions (cstr_args cdecl) - 0)
                    (smash_context [] (cstr_args cdecl)) = []).
    { apply skipn_all2. len; lia. }
    rewrite hsk /=. constructor.
  - forward IHi. { intros i0 hi0. apply IH. lia. }
    forward IHi by lia. simpl in IHi.
    destruct (skipn (context_assumptions (cstr_args cdecl) - S i)
      (smash_context [] (cstr_args cdecl))) as [|c0 rest] eqn:eqargs.
    { exfalso. apply (f_equal (@length _)) in eqargs.
      autorewrite with len in eqargs.
      rewrite length_skipn in eqargs.
      autorewrite with len in eqargs. simpl in eqargs. lia. }
    rewrite subst_context_snoc lift_context_snoc subst_context_snoc.
    simpl.
    destruct c0 as [na0 [b0|] ty0].
    * exfalso.
      pose proof (assumption_context_smash_nil (cstr_args cdecl)) as hass.
      eapply assumption_context_skipn in hass.
      rewrite -> eqargs in hass. inv hass.
    * apply skipn_eq_cons in eqargs as [Hnth eqargs].
      constructor.
      + replace (S (context_assumptions (cstr_args cdecl) - S i))
          with (context_assumptions (cstr_args cdecl) - i) in eqargs by lia.
        rewrite eqargs in IHi. cbn.
        apply IHi.
      + rewrite /lift_decl /=; len.
        assert (hrest : #|rest| = i).
        { apply (f_equal (@length _)) in eqargs.
          rewrite length_skipn in eqargs. len in eqargs. }
        rewrite hrest.
        destruct (nth_error_alli Hnth alli) as [pdecl Hnth'].
        cbn in Hnth'.
        replace (context_assumptions (cstr_args cdecl) -
                 S (context_assumptions (cstr_args cdecl) - S i)) with i in Hnth' by lia.
        destruct (IH i ltac:(lia) pdecl Hnth')
          as [isTy [decl [nthdecl _ _ eqpdecl ptyeq]]].
        rewrite nthdecl in Hnth. noconf Hnth. cbn in eqpdecl, ptyeq.
        rewrite Nat.add_1_r -ptyeq eqpdecl.
        destruct isTy as (_ & sp & hsp & _). cbn in hsp.
        eapply meta_conv.
        { eapply (type_Proj _ _ {| proj_ind := ind; proj_npars := ind_npars mdecl;
                                   proj_arg := i |}
                    (tRel 0) (uabs mdecl) mdecl idecl cdecl pdecl
                    (map (lift0 1) (to_extended_list (smash_context [] (ind_params mdecl))))).
          - split; [exact declc|]. split; [exact Hnth'|reflexivity].
          - eapply meta_conv.
            + econstructor; [exact (typing_wf_local hsp)|cbn; reflexivity].
            + cbn. rewrite lift_mkApps. cbn. reflexivity.
          - len. }
        { rewrite (fst (hAbstractId _ _ (proj1 decli) _ _ _ hsp)).
          eapply (subst_id _ (projection_context_gen ind mdecl idecl)).
          - eapply closed_upwards; [exact (subject_closed hsp)|].
            rewrite /projection_context_gen /= List.length_rev length_map.
            rewrite /to_extended_list to_extended_list_k_length.
            rewrite !context_assumptions_smash_context !smash_context_length /=. lia.
          - rewrite /projection_context_gen. constructor.
            apply assumption_context_smash_nil.
          - rewrite /projection_context_gen /to_extended_list /to_extended_list_k /=.
            rewrite (reln_acc [tRel 0] 1 (smash_context [] (ind_params mdecl))).
            rewrite reln_lift1 rev_app_distr /=. reflexivity. }
Qed.

(** [nth_error] exposes the head of a [skipn]. *)
Lemma skipn_nth_error_cons {A} (l : list A) k x :
  nth_error l k = Some x -> skipn k l = x :: skipn (S k) l.
Proof.
  induction l in k |- *; destruct k; cbn; try discriminate.
  - now intros [= ->].
  - intros h. now apply IHl.
Qed.

(** Upstream's [PCUICInductives.declared_projections]. *)
Lemma declared_projections {ind mdecl idecl cdecl} :
  declared_inductive Σ ind mdecl idecl ->
  ind_ctors idecl = [cdecl] ->
  on_projections mdecl (inductive_mind ind) (inductive_ind ind) idecl
    (ind_indices idecl) cdecl ->
  Alli (proj_ok ind mdecl idecl cdecl) 0 (ind_projs idecl).
Proof using wfΣ hAbstractCons hAbstractId.
  intros decli hctors onps.
  assert (declc : declared_constructor Σ (ind, 0) mdecl idecl cdecl).
  { split; [exact decli|]. now rewrite hctors. }
  destruct (on_declared_inductive decli) as [onmib oib].
  assert (hnpars : context_assumptions (ind_params mdecl) = ind_npars mdecl)
    by exact (onNpars onmib).
  assert (hprojslen : #|ind_projs idecl| = context_assumptions (cstr_args cdecl))
    by exact (on_projs_all _ _ _ _ _ _ onps).
  assert (clpars : closed_ctx (ind_params mdecl))
    by exact (declared_inductive_closed_params decli).
  (* the constructor's arguments, smashed, over the arities and parameters *)
  assert (wfS : wf_local (Σ.1, ind_universes mdecl)
     (arities_context (ind_bodies mdecl) ,,, ind_params mdecl ,,,
      smash_context [] (cstr_args cdecl))).
  { epose proof (on_declared_constructor declc) as [[_ _] [cs [_ o]]].
    eapply on_cargs in o.
    eapply sorts_local_ctx_All_local_env in o.
    2:{ eapply PCUICWeakeningTyp.weaken_wf_local.
        - exact (wf_arities_context (proj1 decli)).
        - now eapply onParams in onmib. }
    now eapply wf_local_smash_end. }
  eapply forall_nth_error_Alli.
  apply (nat_strong_rect (fun i => forall x, nth_error (ind_projs idecl) i = Some x ->
            proj_ok ind mdecl idecl cdecl (0 + i) x)).
  intros i IH pdecl hpdecl. cbn [Nat.add].
  assert (hilt : i < context_assumptions (cstr_args cdecl)).
  { rewrite -hprojslen. now eapply nth_error_Some_length. }
  destruct (nth_error (smash_context [] (cstr_args cdecl))
              (context_assumptions (cstr_args cdecl) - S i)) as [decl|] eqn:hdecl.
  2:{ exfalso. apply nth_error_None in hdecl.
      rewrite smash_context_length /= in hdecl. lia. }
  assert (hdb : decl_body decl = None).
  { eapply nth_error_assumption_context; [|exact hdecl].
    apply assumption_context_smash_nil. }
  assert (hsk : skipn (context_assumptions (cstr_args cdecl) - S i)
                  (smash_context [] (cstr_args cdecl))
              = decl :: skipn (context_assumptions (cstr_args cdecl) - i)
                  (smash_context [] (cstr_args cdecl))).
  { rewrite (skipn_nth_error_cons _ _ _ hdecl). do 2 f_equal. lia. }
  assert (hB : isType (Σ.1, ind_universes mdecl)
       (arities_context (ind_bodies mdecl) ,,, ind_params mdecl ,,,
        skipn (context_assumptions (cstr_args cdecl) - i)
          (smash_context [] (cstr_args cdecl))) (decl_type decl)).
  { pose proof (All_local_env_app_skipn
                  (context_assumptions (cstr_args cdecl) - S i) wfS) as h.
    rewrite hsk in h.
    apply All_local_env_tip in h as [_ hj].
    destruct decl as [na [b|] ty]; [discriminate hdb|].
    destruct hj as (_ & sd & hsd & _). cbn in hsd.
    now eapply has_sort_isType. }
  pose proof (nth_error_alli hpdecl (on_projs _ _ _ _ _ _ onps)) as onp.
  cbn [Nat.add] in onp.
  red in onp.
  assert (hidxlt : context_assumptions (cstr_args cdecl) - S i
                   < context_assumptions (cstr_args cdecl)) by lia.
  rewrite (nth_error_smash_args_params (mdecl := mdecl) hidxlt hdecl) in onp.
  replace (context_assumptions (cstr_args cdecl) -
           S (context_assumptions (cstr_args cdecl) - S i)) with i in onp by lia.
  destruct onp as [_ onpty _]. cbn in onpty.
  rewrite /subst_decl /lift_decl /map_decl /= inductive_eta in onpty.
  assert (hD : projection_type mdecl ind i (decl_type decl) = pdecl.(proj_type)).
  { rewrite /projection_type /=. symmetry. exact onpty. }
  assert (clty : closedn (i + #|ind_params mdecl| + #|ind_bodies mdecl|)
                   (decl_type decl)).
  { eapply closed_upwards; [exact (isType_closed hB)|].
    rewrite !app_context_length length_skipn arities_context_length
            smash_context_length /=. lia. }
  assert (hE : projection_type mdecl ind i (decl_type decl)
             = projection_type' mdecl ind i (decl_type decl))
    by exact (projection_type_eq clpars hnpars clty).
  pose proof hB as hBc. destruct hBc as (_ & sB & hsB & _). cbn in hsB.
  assert (hsB' : (Σ.1, ind_universes mdecl) ;;;
      [] ,,, arities_context (ind_bodies mdecl) ,,,
      (ind_params mdecl ,,, skipn (context_assumptions (cstr_args cdecl) - i)
                              (smash_context [] (cstr_args cdecl)))
      |- decl_type decl : tSort sB).
  { rewrite app_context_nil_l app_context_assoc. exact hsB. }
  eapply (substitution (Γ := []) (Γ' := arities_context (ind_bodies mdecl))
            (subslet_inds_abs hAbstractCons hAbstractId decli)) in hsB'.
  rewrite app_context_nil_l subst_context_app (closed_ctx_subst _ 0 _ clpars) in hsB'.
  rewrite Nat.add_0_r in hsB'.
  assert (hlenD : #|ind_params mdecl ,,,
                    skipn (context_assumptions (cstr_args cdecl) - i)
                      (smash_context [] (cstr_args cdecl))|
                  = i + #|ind_params mdecl|).
  { rewrite app_context_length length_skipn smash_context_length /=. lia. }
  rewrite hlenD in hsB'. cbn in hsB'.
  assert (wfP : wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl))
    by exact (onParams onmib).
  eapply (weaken_ctx (smash_context [] (ind_params mdecl))) in hsB';
    [|now apply wf_local_smash_context].
  rewrite app_context_assoc in hsB'.
  eapply (substitution (Γ := smash_context [] (ind_params mdecl))
            (Γ' := ind_params mdecl)
            (subslet_extended_subst_nil _ wfP)) in hsB'.
  assert (hlenY : #|subst_context
                      (inds (inductive_mind ind) (uabs mdecl) (ind_bodies mdecl))
                      #|ind_params mdecl|
                      (skipn (context_assumptions (cstr_args cdecl) - i)
                         (smash_context [] (cstr_args cdecl)))| = i).
  { rewrite subst_context_length length_skipn smash_context_length /=. lia. }
  rewrite hlenY in hsB'. cbn in hsB'.
  eapply (weakening_typing
            (Γ'' := [vass {| binder_name := nNamed (ind_name idecl);
                             binder_relevance := ind_relevance idecl |}
                       (mkApps (tInd ind (uabs mdecl))
                          (to_extended_list (smash_context [] (ind_params mdecl))))])) in hsB'.
  2:{ exact (wf_projection_context_gen hAbstractCons hAbstractId decli onps). }
  assert (hlenY2 : #|subst_context (extended_subst (ind_params mdecl) 0) 0
                      (subst_context
                         (inds (inductive_mind ind) (uabs mdecl) (ind_bodies mdecl))
                         #|ind_params mdecl|
                         (skipn (context_assumptions (cstr_args cdecl) - i)
                            (smash_context [] (cstr_args cdecl))))| = i).
  { rewrite !subst_context_length length_skipn smash_context_length /=. lia. }
  rewrite hlenY2 in hsB'. cbn [length] in hsB'.
  rewrite -(subst_context_lift_context_comm _ 1 0 1
              (extended_subst (ind_params mdecl) 0) eq_refl) in hsB'.
  rewrite (commut_lift_subst_rec _ _ 1 i i (Nat.le_refl i)) Nat.add_1_r in hsB'.
  cbn in hsB'.
  assert (hF : isType (Σ.1, ind_universes mdecl)
            (projection_context_gen ind mdecl idecl) (proj_type pdecl)).
  { rewrite -hD hE /projection_type' /=.
    eapply (isType_subst (Δ := projection_arg_ctx ind mdecl cdecl i)).
    - exact (declared_projections_subslet_ind decli cdecl hctors
               (on_projections_decl onps) i IH onps ltac:(lia) hnpars hprojslen).
    - now eapply has_sort_isType. }
  split; [exact hF|].
  exists decl. constructor; [exact hdecl|exact hB|exact wfS|exact hD|exact hE].
Qed.

(** Upstream's [PCUICInductives.declared_projection_type], which is
    [hProjType] of PCUICValidityProj.v. *)
Theorem declared_projection_type {pr mdecl idecl cdecl pdecl} :
  declared_projection Σ pr mdecl idecl cdecl pdecl ->
  isType (Σ.1, ind_universes mdecl)
    (projection_context_gen pr.(proj_ind) mdecl idecl) pdecl.(proj_type).
Proof using wfΣ hAbstractCons hAbstractId.
  intros isdecl.
  destruct (on_declared_projection isdecl) as [[_ hctors] [[[_ onps] _] _]].
  pose proof (declared_projections (proj1 (proj1 isdecl)) hctors onps) as h.
  pose proof (nth_error_alli (proj1 (proj2 isdecl)) h) as hok.
  exact (fst hok).
Qed.

End DeclaredProjections.

(* ========================================================================== *)
(** * 10. The statement PCUICValidityProj.v and PCUICValidityFull.v assume    *)
(*                                                                            *)
(*  [hProjType] of PCUICValidityProj.v and [vg_proj_type] of                   *)
(*  PCUICValidityFull.v, verbatim, from the two abstract-instance residues of  *)
(*  section 4 and nothing else.                                               *)
(* ========================================================================== *)

Theorem projection_type_valid {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  (hAbstractCons : forall mind mdecl,
     declared_minductive Σ mind mdecl ->
     consistent_instance_ext (Σ.1, ind_universes mdecl) (ind_universes mdecl)
       (uabs mdecl))
  (hAbstractId : forall mind mdecl,
     declared_minductive Σ mind mdecl ->
     forall Γ t T, (Σ.1, ind_universes mdecl) ;;; Γ |- t : T ->
       (t@[uabs mdecl] = t) × (T@[uabs mdecl] = T)) :
  forall (pr : projection) mdecl idecl cdecl pdecl,
    declared_projection Σ pr mdecl idecl cdecl pdecl ->
    isType (Σ.1, ind_universes mdecl)
      (projection_context_gen pr.(proj_ind) mdecl idecl) pdecl.(proj_type).
Proof.
  intros pr mdecl idecl cdecl pdecl isdecl.
  exact (declared_projection_type hAbstractCons hAbstractId isdecl).
Qed.

