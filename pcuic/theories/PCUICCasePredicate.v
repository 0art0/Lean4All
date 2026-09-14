(* Distributed under the terms of the MIT license. *)

(** * The case predicate spine.

    [PCUICValidityCase.v] proves validity for [type_Case] modulo exactly one
    named hypothesis, [case_predicate_spine_subst].  This file discharges it:
    the lemma of section 8 has that type on the nose, so it plugs straight in
    and nothing is left assumed.

    The hypothesis is the passage from the [ctx_inst] premise of [type_Case],

      [ctx_inst (typing Σ) Γ (p.(pparams) ++ indices)
         (List.rev (subst_instance p.(puinst)
                      (ind_params mdecl ,,, ind_indices idecl)))]

    which instantiates the parameter-and-index context of the DECLARATION, to
    a [spine_subst] for the CASE PREDICATE context

      [predctx = case_predicate_context ci.(ci_ind) mdecl idecl p].

    Upstream that is [ctx_inst_spine_subst], [spine_subst_smash],
    [spine_subst_smash_app_inv] and [arity_spine_case_predicate], spread over
    [PCUICSpine.v] and [PCUICInductives.v], neither of which is in
    [pcuic/_RocqProject.in] on this branch.  The route taken here is shorter
    than upstream's, because [PCUICValidityCase.v] already turns a
    [spine_subst] on the UNSMASHED predicate context into the arity spine it
    needs: no [smash_context] detour is required, and the only smashed context
    that appears is the one [ind_predicate_context] itself mentions.

    The four steps, and where they live:

    1. [predctx] is [inst_case_context] of [ind_predicate_context] up to
       binder names.  [Typing/PCUICRenameTyp.case_predicate_context_eq] gives
       the equality with [inst_case_predicate_context p], and the [conv_pctx]
       field of [case_side_conditions] gives the alpha step from there.
       Section 5 says that [ctx_inst], [context_subst] and [to_extended_list]
       ignore binder names, so the alpha difference costs nothing;
       [subslet] is already covered by [PCUICSubslet.subslet_eq_context_alpha]
       and the two [wf_local] fields of [spine_subst] are read off the
       [wf_pctx] field directly, so no [wf_local] alpha transport (which would
       need [typing_alpha], i.e. a theorem downstream of renaming) is used.

    2. That context is the [as] binder on top of
       [subst_context (List.rev pparams) 0 (expand_lets_ctx params indices)@[u]]
       (section 7).

    3. The [ctx_inst] splits into a parameter half and an index half
       ([ctx_inst_app_split], section 4).  The parameter half is used only for
       the substitution it produces, never for its typing content, so the
       [wf_local] of the parameter context is never needed.  Pushing that
       substitution through [expand_lets_ctx] is
       [PCUICSigmaCalculus.subst_context_map_subst_expand_lets] composed with
       [PCUICContextSubst.context_subst_subst_extended_subst].  The index half
       then yields the [spine_subst] for the index context, by the port of
       [PCUICSpine.ctx_inst_spine_subst] in section 4.

    4. The [as] binder is an assumption whose type, once the parameter and
       index substitutions are applied, is exactly the type of the scrutinee
       (section 6): its [to_extended_list] spine over
       [smash_context [] params ,,, expand_lets_ctx params indices] becomes
       [pparams ++ indices].  So the scrutinee extends the index spine to a
       spine for the whole predicate context.

    Sections 1 to 4 are generic and would belong in [PCUICSpine.v] and
    [PCUICContexts.v]; they are repeated here because those files are not in
    the build.  Nothing in this file is admitted, it declares no axiom, and it
    assumes no [Context] hypothesis: the only axioms it inherits are the
    branch's usual [guard_checking] ones. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICTyping
     PCUICCumulativitySpec PCUICContextSubst PCUICSigmaCalculus
     PCUICSubslet PCUICSubstitution
     PCUICWeakeningEnv PCUICWeakeningEnvTyp
     PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp
     PCUICRenameTyp PCUICValidityCase.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Set Default Goal Selector "!".

(* ========================================================================== *)
(** * 1. [to_extended_list] of an appended context                            *)
(* ========================================================================== *)

(** [reln_alt] is the head-first reading of [to_extended_list_k]; both lemmas
    below are immediate on it and transported to [to_extended_list_k] by
    [reln_alt_eq].  Upstream they are [to_extended_list_k_app] and (a special
    case of) [reln_lift], both in files that are not in this build. *)
Lemma reln_acc acc k (Γ : context) : reln acc k Γ = reln [] k Γ ++ acc.
Proof.
  induction Γ as [|d Γ ih] in acc, k |- *; cbn; [reflexivity|].
  destruct d as [na [b|] ty].
  - now rewrite ih.
  - rewrite ih [reln [_] _ _]ih. now rewrite -app_assoc.
Qed.

Lemma reln_alt_app k (Δ Γ : context) :
  reln_alt k (Δ ++ Γ) = reln_alt k Δ ++ reln_alt (#|Δ| + k) Γ.
Proof.
  induction Δ as [|d Δ ih] in k |- *; cbn; [reflexivity|].
  destruct d as [na [b|] ty]; cbn;
    rewrite ih; (replace (#|Δ| + (k + 1)) with (S #|Δ| + k) by lia); reflexivity.
Qed.

Lemma reln_alt_lift n k (Γ : context) :
  reln_alt (n + k) Γ = map (lift0 n) (reln_alt k Γ).
Proof.
  induction Γ as [|d Γ ih] in k |- *; cbn; [reflexivity|].
  destruct d as [na [b|] ty]; cbn.
  - rewrite -(ih (k + 1)). f_equal. lia.
  - rewrite -(ih (k + 1)). cbn. f_equal. f_equal. lia.
Qed.

Lemma to_extended_list_k_app_ctx (Γ Δ : context) k :
  to_extended_list_k (Γ ,,, Δ) k =
  to_extended_list_k Γ (#|Δ| + k) ++ to_extended_list_k Δ k.
Proof.
  rewrite /app_context /to_extended_list_k !reln_alt_eq !app_nil_r.
  now rewrite reln_alt_app rev_app_distr.
Qed.

Lemma reln_lift n k (Γ : context) :
  reln [] (n + k) Γ = map (lift0 n) (reln [] k Γ).
Proof.
  rewrite !reln_alt_eq !app_nil_r.
  now rewrite reln_alt_lift map_rev.
Qed.

Lemma to_extended_list_k_lift n k (Γ : context) :
  to_extended_list_k Γ (n + k) = map (lift0 n) (to_extended_list_k Γ k).
Proof. apply reln_lift. Qed.

(* ========================================================================== *)
(** * 2. [context_subst] against [to_extended_list]                           *)
(* ========================================================================== *)

(** Upstream's [PCUICSpine.spine_subst_subst_to_extended_list_k], which uses
    only the [context_subst] field of the [spine_subst] record, so it is
    stated on [context_subst] directly. *)
Lemma context_subst_subst_to_extended_list_k {Δ args s} :
  context_subst Δ args s ->
  map (subst0 s) (to_extended_list_k Δ 0) = args.
Proof.
  intros sub.
  rewrite /to_extended_list_k.
  rewrite -(map_lift0 args).
  generalize 0 at 1 2 3.
  induction sub; simpl; auto.
  - intros n.
    rewrite reln_acc !map_app /=.
    rewrite Nat.leb_refl Nat.sub_diag /=.
    f_equal. rewrite -IHsub.
    rewrite reln_lift (reln_lift 1) -{4}(Nat.add_0_r n) (reln_lift n 0).
    rewrite !map_map_compose. apply map_ext.
    intros x. rewrite (subst_app_decomp [a] s). f_equal. simpl.
    rewrite -(commut_lift_subst_rec _ _ _ 0) //.
    rewrite simpl_subst_k //.
  - intros n.
    rewrite -IHsub.
    rewrite reln_lift (reln_lift 1) -{4}(Nat.add_0_r n) (reln_lift n 0).
    rewrite !map_map_compose. apply map_ext.
    intros x. rewrite (subst_app_decomp [subst0 s b] s). f_equal. simpl.
    rewrite -(commut_lift_subst_rec _ _ _ 0) //.
    rewrite simpl_subst_k //.
Qed.

(** An assumption context is instantiated by any list of the right length, and
    the substitution is the reversed list. *)
(** [assumption_context] is a [Prop], so it cannot be eliminated into the
    [Type]-valued [context_subst]; these two projections extract what is
    needed as separate [Prop] facts first. *)
Lemma assumption_context_hd d (Δ : context) :
  assumption_context (d :: Δ) -> decl_body d = None.
Proof. inversion 1; reflexivity. Qed.

Lemma assumption_context_tl d (Δ : context) :
  assumption_context (d :: Δ) -> assumption_context Δ.
Proof. now inversion 1. Qed.

Lemma context_subst_assumption_context (Δ : context) args :
  assumption_context Δ -> #|Δ| = #|args| ->
  context_subst Δ args (List.rev args).
Proof.
  induction Δ as [|d Δ ih] in args |- *; intros ass hlen.
  - destruct args; [constructor|cbn in hlen; discriminate].
  - pose proof (assumption_context_hd _ _ ass) as hb.
    pose proof (assumption_context_tl _ _ ass) as ass'.
    destruct args as [|a args] using rev_ind; [cbn in hlen; lia|].
    rewrite rev_app_distr /=.
    destruct d as [na [b|] ty]; cbn in hb; [discriminate|].
    constructor. apply ih; [assumption|].
    cbn in hlen. rewrite length_app /= in hlen. lia.
Qed.

(* ========================================================================== *)
(** * 3. Telescopes                                                           *)
(* ========================================================================== *)

(** All of section 3 and 4 is upstream's [PCUICSpine.v], repeated verbatim
    (only the [Proof using] annotations change): that file is not in
    [pcuic/_RocqProject.in] on this branch because its later half is written
    against the untyped conversion, but the [ctx_inst] fragment reproduced here
    depends on nothing beyond [PCUICSubstitution.v]. *)

Lemma subst_telescope_length s k Γ : #|subst_telescope s k Γ| = #|Γ|.
Proof. now rewrite /subst_telescope mapi_length. Qed.

Lemma subst_telescope_empty k Δ : subst_telescope [] k Δ = Δ.
Proof.
  unfold subst_telescope, mapi. generalize 0. induction Δ; simpl; auto.
  intros.
  destruct a as [na [b|] ty]; unfold map_decl at 1; simpl; rewrite !subst_empty.
  - f_equal. apply IHΔ.
  - f_equal. apply IHΔ.
Qed.

Lemma subst_telescope_app s k Γ Δ :
  subst_telescope s k (Γ ++ Δ) =
  subst_telescope s k Γ ++ subst_telescope s (#|Γ| + k) Δ.
Proof.
  rewrite /subst_telescope /mapi.
  rewrite mapi_rec_app. f_equal. rewrite mapi_rec_add.
  apply mapi_rec_ext. intros. destruct x as [na [b|] ty]; simpl; f_equal; f_equal; lia.
Qed.

Lemma context_assumptions_subst_telescope s k Δ :
  context_assumptions (subst_telescope s k Δ) = context_assumptions Δ.
Proof.
  rewrite /subst_telescope /mapi. generalize 0.
  induction Δ; simpl; auto.
  destruct a as [na [b|] ty]; simpl; [now intros; apply IHΔ|].
  intros. specialize (IHΔ (S n)). lia.
Qed.

Lemma subst_app_telescope s s' k Γ :
  subst_telescope (s ++ s') k Γ = subst_telescope s k (subst_telescope s' (#|s| + k) Γ).
Proof.
  rewrite /subst_telescope /mapi.
  rewrite mapi_rec_compose.
  apply mapi_rec_ext. intros. destruct x as [na [b|] ty]; simpl; unfold map_decl; simpl; f_equal.
  - rewrite subst_app_simpl. f_equal; f_equal. f_equal. lia.
  - rewrite subst_app_simpl. f_equal; f_equal. lia.
  - rewrite subst_app_simpl. f_equal; f_equal. lia.
Qed.

Lemma make_context_subst_length Γ args acc sub :
  make_context_subst Γ args acc = Some sub -> #|sub| = #|Γ| + #|acc|.
Proof.
  induction Γ in args, acc, sub |- *; simpl.
  - destruct args; try discriminate. now intros [= ->].
  - destruct a as [? [b|] ty] => /=.
    + intros H. specialize (IHΓ _ _ _ H). simpl in IHΓ. lia.
    + destruct args; try discriminate.
      intros H. specialize (IHΓ _ _ _ H). simpl in IHΓ. lia.
Qed.

Lemma make_context_subst_tele s s' Δ inst sub :
  make_context_subst (subst_telescope s' #|s| Δ) inst s = Some sub ->
  make_context_subst Δ inst (s ++ s') = Some (sub ++ s').
Proof.
  induction Δ in s, s', sub, inst |- *.
  - simpl. destruct inst; try discriminate.
    intros [= ->]. reflexivity.
  - rewrite subst_telescope_cons.
    destruct a as [na [b|] ty]; simpl in *.
    + intros. specialize (IHΔ _ _ _ _ H).
      now rewrite -subst_app_simpl in IHΔ.
    + destruct inst; [discriminate|].
      intros. now specialize (IHΔ _ _ _ _ H).
Qed.

Lemma subst_telescope_subst_context s k Γ :
  subst_telescope s k (List.rev Γ) = List.rev (subst_context s k Γ).
Proof.
  rewrite /subst_telescope subst_context_alt.
  rewrite rev_mapi. apply mapi_rec_ext.
  intros n [na [b|] ty] le le'; rewrite /= /subst_decl /map_decl /=;
  rewrite List.length_rev Nat.add_0_r in le'.
  - f_equal; [f_equal; f_equal; lia|f_equal; lia].
  - f_equal; f_equal; lia.
Qed.

(* ========================================================================== *)
(** * 4. The substitution a [ctx_inst] carries                                *)
(* ========================================================================== *)

Fixpoint ctx_inst_sub {cf : checker_flags} {Σ Γ Δ args}
  (c : ctx_inst (typing Σ) Γ args Δ) {struct c} : list term :=
  match c return _ with
  | ctx_inst_nil => []
  | ctx_inst_ass na t i inst Δ P c => ctx_inst_sub c ++ [i]
  | ctx_inst_def na b t inst Δ c => ctx_inst_sub c ++ [b]
  end.

Section CtxInst.
Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma ctx_inst_sub_spec {Γ Δ args} (c : ctx_inst (typing Σ) Γ args Δ) :
  make_context_subst Δ args [] = Some (ctx_inst_sub c).
Proof using Type.
  induction c; simpl; auto.
  - now apply (make_context_subst_tele [] [i]) in IHc.
  - apply (make_context_subst_tele [] [b]) in IHc.
    now rewrite subst_empty.
Qed.

Lemma ctx_inst_subst_length {Γ} {Δ : context} {args} (c : ctx_inst (typing Σ) Γ args Δ) :
  #|ctx_inst_sub c| = #|Δ|.
Proof using Type.
  induction c; simpl; auto; try lia;
  rewrite length_app IHc subst_telescope_length /=; lia.
Qed.

Lemma ctx_inst_app_inv {Γ} {Δ : context} {Δ' args}
  (c : ctx_inst (typing Σ) Γ args (Δ ++ Δ')) :
  ∑ (dom : ctx_inst (typing Σ) Γ (firstn (context_assumptions Δ) args) Δ),
    ctx_inst (typing Σ) Γ (skipn (context_assumptions Δ) args)
             (subst_telescope (ctx_inst_sub dom) 0 Δ').
Proof using Type.
  revert args Δ' c.
  induction Δ using ctx_length_ind; intros.
  - simpl. unshelve eexists; [constructor|].
    simpl. rewrite ?skipn_0. now rewrite subst_telescope_empty.
  - depelim c; simpl.
    + specialize (X (subst_telescope [i] 0 Γ0) ltac:(now rewrite /subst_telescope mapi_length)).
      rewrite subst_telescope_app in c.
      specialize (X _ _ c).
      rewrite context_assumptions_subst_telescope in X.
      destruct X as [dom codom].
      unshelve eexists; [constructor; auto|]. simpl.
      pose proof (ctx_inst_sub_spec dom) as Hsub.
      simpl in *. rewrite Nat.add_0_r in codom. rewrite ?skipn_S.
      rewrite subst_app_telescope.
      apply make_context_subst_length in Hsub.
      rewrite subst_telescope_length Nat.add_0_r in Hsub.
      now rewrite Hsub Nat.add_0_r.
    + specialize (X (subst_telescope [b] 0 Γ0) ltac:(now rewrite /subst_telescope mapi_length)).
      rewrite subst_telescope_app in c.
      specialize (X _ _ c).
      rewrite context_assumptions_subst_telescope in X.
      destruct X as [dom codom].
      unshelve eexists; [constructor; auto|]. simpl.
      pose proof (ctx_inst_sub_spec dom) as Hsub.
      simpl in *. rewrite Nat.add_0_r in codom.
      rewrite subst_app_telescope.
      apply make_context_subst_length in Hsub.
      rewrite subst_telescope_length Nat.add_0_r in Hsub.
      now rewrite Hsub Nat.add_0_r.
Qed.

(** The form the parameters/indices split of [type_Case] needs: the two halves
    of the telescope are instantiated by the two halves of the argument list,
    and only the substitution the first half produces is kept (the derivation
    itself is not needed downstream, and keeping it would make the second half
    depend on it). *)
Lemma ctx_inst_app_split {Γ} {Δ Δ' : context} {args args'} :
  context_assumptions Δ = #|args| ->
  ctx_inst (typing Σ) Γ (args ++ args') (Δ ++ Δ') ->
  ∑ s, (make_context_subst Δ args [] = Some s) ×
       ctx_inst (typing Σ) Γ args' (subst_telescope s 0 Δ').
Proof using Type.
  intros ha c.
  assert (e1 : firstn (context_assumptions Δ) (args ++ args') = args).
  { rewrite ha firstn_app firstn_all Nat.sub_diag /=. now rewrite app_nil_r. }
  assert (e2 : skipn (context_assumptions Δ) (args ++ args') = args').
  { now rewrite ha skipn_app skipn_all Nat.sub_diag /=. }
  destruct (ctx_inst_app_inv c) as [dom codom].
  pose proof (ctx_inst_sub_spec dom) as hdom.
  exists (ctx_inst_sub dom).
  set (s := ctx_inst_sub dom) in *. clearbody s.
  rewrite e1 in hdom. rewrite e2 in codom.
  now split.
Qed.

Set Default Goal Selector "1".

Lemma ctx_inst_sub_eq {Γ} {Δ : context} {Δ' args args'}
  (c : ctx_inst (typing Σ) Γ args Δ) (d : ctx_inst (typing Σ) Γ args' Δ') :
  args' = args -> Δ = Δ' -> ctx_inst_sub c = ctx_inst_sub d.
Proof using Type.
  intros -> ->. induction c; depelim d; auto; simpl in *; now rewrite (IHc d).
Qed.

Lemma ctx_inst_app_sub {Γ} {Δ : context} {Δ' args}
  (c : ctx_inst (typing Σ) Γ args (Δ ++ Δ')) :
  let (dom, codom) := ctx_inst_app_inv c in
  ctx_inst_sub c = ctx_inst_sub codom ++ ctx_inst_sub dom.
Proof using Type.
  destruct (ctx_inst_app_inv c).
  induction Δ using ctx_length_ind in Δ', c, x, args, c0 |- *. simpl in *. depelim x. simpl in *.
  rewrite app_nil_r; apply ctx_inst_sub_eq. now rewrite ?skipn_0.
  now rewrite subst_telescope_empty.
  simpl in *. destruct d as [na [b|] ty]; simpl in *.
  depelim c; simpl in *.
  depelim x; simpl in *.
  injection H0. discriminate. injection H0. discriminate.
  specialize (H (subst_telescope [b] 0 Γ0) ltac:(now rewrite /subst_telescope mapi_length)).
  revert c. rewrite subst_telescope_app.
  intros c.
  specialize (H  _ _ c). simpl in *.
  revert H. rewrite context_assumptions_subst_telescope.
  intros.
  specialize (H x).
  revert c0. rewrite subst_app_telescope.
  rewrite (ctx_inst_subst_length x) subst_telescope_length.
  intros c1.
  now rewrite (H c1) app_assoc.

  depelim c; depelim x; simpl in *.
  specialize (H (subst_telescope [i] 0 Γ0) ltac:(now rewrite /subst_telescope mapi_length)).
  revert c. rewrite subst_telescope_app. intros c.
  specialize (H _ _ c). simpl in *.
  revert H. rewrite context_assumptions_subst_telescope.
  intros.
  specialize (H x).
  revert c0. rewrite subst_app_telescope.
  rewrite (ctx_inst_subst_length x) subst_telescope_length.
  intros c1.
  now rewrite (H c1) app_assoc.
Qed.

Lemma ctx_inst_def {Γ args na b t} (c : ctx_inst (typing Σ) Γ args [vdef na b t]) :
  ((args = []) * (ctx_inst_sub c = [b]))%type.
Proof using Type.
  depelim c; simpl in c. depelim c; simpl in *. constructor; simpl in *; auto.
Qed.

Lemma ctx_inst_ass {Γ args na t} (c : ctx_inst (typing Σ) Γ args [vass na t]) :
  ∑ i, ((args = [i]) * (typing Σ Γ i t) * (ctx_inst_sub c = [i]))%type.
Proof using Type.
  depelim c; simpl in *.
  depelim c. exists i; constructor; auto.
Qed.

(** Upstream's [PCUICSpine.ctx_inst_spine_subst], split into its
    [context_subst] half (which is purely syntactic) and its [subslet] half
    (which is where the [wf_local] premise is consumed, by [substitution] at
    each let-binder). *)
Lemma ctx_inst_context_subst {Γ Δ args} (ci : ctx_inst (typing Σ) Γ args (List.rev Δ)) :
  context_subst Δ args (ctx_inst_sub ci).
Proof using Type.
  pose proof (ctx_inst_sub_spec ci) as msub.
  eapply make_context_subst_spec in msub.
  now rewrite List.rev_involutive in msub.
Qed.

Lemma ctx_inst_subslet {Γ Δ args} :
  wf_local Σ (Γ ,,, Δ) ->
  forall ci : ctx_inst (typing Σ) Γ args (List.rev Δ),
  subslet Σ Γ (ctx_inst_sub ci) Δ.
Proof using wfΣ.
  intros wfΔ ci.
  pose proof (ctx_inst_context_subst ci) as msub.
  move: ci msub.
  induction Δ in wfΔ, args |- *.
  simpl. intros ci. depelim ci. constructor.
  intros. simpl in ci.
  pose proof (ctx_inst_app_sub ci).
  destruct (ctx_inst_app_inv ci). rewrite H in msub |- *.
  clear ci H.
  simpl in c.
  apply (@context_subst_app [a]) in msub.
  simpl in msub.
  destruct a as [na [b|] ty]; simpl in *.
  - pose proof (ctx_inst_def c) as [Hargs Hinst].
    rewrite Hinst in msub |- *. simpl in *.
    destruct msub as [subl subr].
    rewrite ?skipn_S ?skipn_0 in subr.
    generalize dependent x. rewrite context_assumptions_rev.
    intros.
    depelim wfΔ.
    specialize (IHΔ _ wfΔ _ subr). constructor; auto.
    apply unlift_TermTyp in l.
    eapply (substitution (Δ := [])); eauto.
  - pose proof (ctx_inst_ass c) as [i [[Hargs Hty] Hinst]].
    rewrite Hinst in msub |- *. simpl in *.
    destruct msub as [subl subr].
    rewrite ?skipn_S ?skipn_0 in subr subl.
    generalize dependent x. rewrite context_assumptions_rev.
    intros.
    depelim wfΔ.
    specialize (IHΔ _ wfΔ _ subr). constructor; auto.
Qed.

Set Default Goal Selector "!".

Lemma ctx_inst_spine_subst {Γ Δ args} :
  wf_local Σ (Γ ,,, Δ) ->
  ctx_inst (typing Σ) Γ args (List.rev Δ) ->
  ∑ s, spine_subst (Σ := Σ) Γ args s Δ.
Proof using wfΣ.
  intros wfΔ ci.
  exists (ctx_inst_sub ci).
  pose proof wfΔ as wfΓ.
  apply All_local_env_app_inv in wfΓ as [wfΓ _].
  econstructor;
    [exact wfΓ|exact wfΔ|exact (ctx_inst_context_subst ci)
    |exact (ctx_inst_subslet wfΔ ci)].
Qed.

End CtxInst.

(* ========================================================================== *)
(** * 5. Binder names are irrelevant to [ctx_inst] and [context_subst]        *)
(* ========================================================================== *)

(** [case_predicate_context] takes its binder names from [p.(pcontext)] and its
    types from the declaration, so it is only alpha-equal to the context the
    [ctx_inst] premise of [type_Case] speaks about.  Neither [ctx_inst] nor
    [context_subst] nor [to_extended_list] looks at a binder name, so the two
    can be exchanged freely; this section says so.  ([subslet] already has
    [PCUICSubslet.subslet_eq_context_alpha].) *)

Lemma eq_decl_upto_names_body {d d'} :
  eq_decl_upto_names d d' -> decl_body d = decl_body d'.
Proof. now destruct 1. Qed.

Lemma eq_decl_upto_names_type {d d'} :
  eq_decl_upto_names d d' -> decl_type d = decl_type d'.
Proof. now destruct 1. Qed.

(** Inversion of [eq_context_upto_names] on a cons, without [depelim] naming
    the pieces. *)
Lemma eq_context_upto_names_cons_r {Δ : context} {d Δ'} :
  eq_context_upto_names Δ (d :: Δ') ->
  ∑ d0 Δ0, ((Δ = d0 :: Δ0) × eq_decl_upto_names d0 d × eq_context_upto_names Δ0 Δ')%type.
Proof.
  intro h. depelim h.
  eexists; eexists; split; [reflexivity|]. split; assumption.
Qed.

Lemma eq_context_upto_names_subst_telescope s k {Δ Δ'} :
  eq_context_upto_names Δ Δ' ->
  eq_context_upto_names (subst_telescope s k Δ) (subst_telescope s k Δ').
Proof.
  induction 1 as [|d d' Δ0 Δ0' r h ih] in k |- *; [constructor|].
  rewrite !subst_telescope_cons.
  constructor; [|apply ih].
  destruct r; cbn; now constructor.
Qed.

Lemma eq_context_upto_names_to_extended_list_k {Δ Δ'} k :
  eq_context_upto_names Δ Δ' ->
  to_extended_list_k Δ k = to_extended_list_k Δ' k.
Proof.
  intro h. rewrite /to_extended_list_k !reln_alt_eq.
  f_equal. f_equal.
  induction h as [|d d' Δ0 Δ0' r hr ih] in k |- *; [reflexivity|].
  destruct r; cbn.
  - f_equal. apply ih.
  - apply ih.
Qed.

Section Alpha.
Context {cf : checker_flags}.
Context {Σ : global_env_ext}.

Lemma ctx_inst_alpha {Γ args Δ Δ'} :
  eq_context_upto_names Δ Δ' ->
  ctx_inst (typing Σ) Γ args Δ ->
  ctx_inst (typing Σ) Γ args Δ'.
Proof using Type.
  intros e c. induction c in Δ', e |- *; depelim e;
    try match goal with H : eq_decl_upto_names _ _ |- _ => depelim H end.
  - constructor.
  - constructor; [assumption|].
    apply IHc. now apply eq_context_upto_names_subst_telescope.
  - constructor.
    apply IHc. now apply eq_context_upto_names_subst_telescope.
Qed.

Lemma context_subst_alpha {Δ Δ' args s} :
  eq_context_upto_names Δ Δ' ->
  context_subst Δ args s ->
  context_subst Δ' args s.
Proof using Type.
  intros e c. induction c in Δ', e |- *; depelim e;
    try match goal with H : eq_decl_upto_names _ _ |- _ => depelim H end.
  - constructor.
  - constructor. now apply IHc.
  - constructor. now apply IHc.
Qed.

End Alpha.

(* ========================================================================== *)
(** * 6. The type of the [as] binder of the case predicate                    *)
(* ========================================================================== *)

(** A smashed context is an assumption context. *)
Lemma assumption_context_subst_ctx s k G :
  assumption_context G -> assumption_context (subst_context s k G).
Proof.
  induction 1 as [|na t G ass ih].
  - constructor.
  - rewrite subst_context_snoc. cbn. now constructor.
Qed.

Lemma assumption_context_app_vass G na t :
  assumption_context G -> assumption_context (G ++ [vass na t]).
Proof. induction 1; cbn; now repeat constructor. Qed.

Lemma assumption_context_smash_gen G D :
  assumption_context G -> assumption_context (smash_context G D).
Proof.
  induction D as [|[na [b|] ty] D ih] in G |- *; cbn; auto.
  - intro ass. apply ih. now apply assumption_context_subst_ctx.
  - intro ass. apply ih. now apply assumption_context_app_vass.
Qed.

Lemma assumption_context_smash_nil D : assumption_context (smash_context [] D).
Proof. apply assumption_context_smash_gen. constructor. Qed.

(** De Bruijn indices below the cut are untouched by a substitution. *)
Lemma map_subst_to_extended_list_k_lt s (Δ : context) k k' :
  #|Δ| + k <= k' ->
  map (subst s k') (to_extended_list_k Δ k) = to_extended_list_k Δ k.
Proof.
  intro hk.
  pose proof (to_extended_list_k_spec Δ k) as h.
  revert h. generalize (to_extended_list_k Δ k) as l.
  induction l as [|x l ih]; cbn; [reflexivity|].
  intro h. depelim h. destruct H as [n [-> [h1 h2]]].
  rewrite subst_rel_lt; [lia|]. f_equal. now apply ih.
Qed.

(** The type of the [as] binder of [ind_predicate_context] is the inductive
    applied to the [to_extended_list] of the smashed parameters and of the
    expanded index context.  Substituting the parameter instance for the first
    half and the index instance for the second returns the type of the
    scrutinee.  Upstream this computation is buried inside
    [PCUICInductives.arity_spine_case_predicate]. *)
Lemma case_predicate_head_subst {ind u pars indices sind} {Δpar Δidx : context} :
  context_assumptions Δpar = #|pars| ->
  context_subst (subst_context (List.rev pars) 0 (subst_instance u Δidx)) indices sind ->
  subst0 sind
    (subst (List.rev pars) #|Δidx|
       (mkApps (tInd ind u) (to_extended_list (smash_context [] Δpar ,,, Δidx))))
  = mkApps (tInd ind u) (pars ++ indices).
Proof.
  intros hpars csidx.
  pose proof (context_subst_length csidx) as hlen.
  rewrite subst_context_length subst_instance_length in hlen.
  rewrite subst_mkApps /= subst_mkApps /=.
  f_equal.
  rewrite /to_extended_list to_extended_list_k_app_ctx.
  rewrite to_extended_list_k_lift !map_app. f_equal.
  - (* the parameters *)
    transitivity (map (subst0 (List.rev pars)) (to_extended_list_k (smash_context [] Δpar) 0)).
    + rewrite !map_map_compose. apply map_ext => x.
      rewrite -(commut_lift_subst_rec _ _ _ 0 0) //=.
      exact (simpl_subst_k sind _ 0 #|Δidx| hlen).
    + exact (context_subst_subst_to_extended_list_k
               (context_subst_assumption_context (smash_context [] Δpar) pars
                  (assumption_context_smash_nil Δpar)
                  (eq_trans (smash_context_length [] Δpar) hpars))).
  - (* the indices *)
    rewrite (map_subst_to_extended_list_k_lt _ _ 0 #|Δidx|); [lia|].
    rewrite -(context_subst_subst_to_extended_list_k csidx).
    now rewrite to_extended_list_k_subst
      PCUICLiftSubst.map_subst_instance_to_extended_list_k.
Qed.

(* ========================================================================== *)
(** * 7. The case predicate context, split in two                             *)
(* ========================================================================== *)

(** [inst_case_context] of [ind_predicate_context] is the instantiated index
    context with the [as] binder on top; this is just unfolding, but the
    substitution level of the [as] binder has to be computed. *)
Lemma inst_case_ind_predicate_context (ind : inductive) mdecl idecl pars u :
  inst_case_context pars u (ind_predicate_context ind mdecl idecl) =
  vass {| binder_name := nNamed (ind_name idecl);
          binder_relevance := ind_relevance idecl |}
       (subst (List.rev pars) #|expand_lets_ctx (ind_params mdecl) (ind_indices idecl)|
          (subst_instance u
             (mkApps (tInd ind (abstract_instance (ind_universes mdecl)))
                (to_extended_list
                   (smash_context [] (ind_params mdecl)
                    ,,, expand_lets_ctx (ind_params mdecl) (ind_indices idecl))))))
  :: subst_context (List.rev pars) 0
       (subst_instance u (expand_lets_ctx (ind_params mdecl) (ind_indices idecl))).
Proof.
  rewrite /inst_case_context /ind_predicate_context /=.
  rewrite subst_context_snoc /snoc /subst_decl /map_decl /=.
  now rewrite subst_instance_length Nat.add_0_r.
Qed.

(* ========================================================================== *)
(** * 8. The hypothesis of [PCUICValidityCase.v], discharged                  *)
(* ========================================================================== *)

Section CasePredicate.
Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The strengthened form: besides the substitution, the SPLIT of the predicate
    context into its index block and the scrutinee's declaration, and the
    identity that makes that declaration's type, under the index substitution,
    the type the ambient judgement gives the scrutinee.  A consumer that has to
    put a CONVERSION at that entry needs the identity, since the entry's type is
    the index of the conversion the relation prescribes; the [spine_subst] alone
    only records that the scrutinee is typed there. *)
Lemma case_predicate_spine_subst_split {Γ ci p c indices ps mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                       mdecl idecl indices predctx ->
  Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  ∑ (na : aname) (ty : term) (Δidx : context) (sind : list term),
    (predctx = Δidx ,, vass na ty)
    × context_subst Δidx indices sind
    × subslet Σ Γ sind Δidx
    × eq_context_upto_names Δidx
        (subst_context (List.rev p.(pparams)) 0
           (subst_instance p.(puinst)
              (expand_lets_ctx (ind_params mdecl) (ind_indices idecl))))
    × (subst0 sind ty
       = mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)).
Proof using wfΣ.
  intros predctx.
  intros wfΓ isdecl hside hc.
  destruct hside as [eqnpars wfpred cu wfpctx convpctx allowelim elimrel indinst notcofin].
  pose proof wfpctx as wfpctx0.
  (* the declaration has as many parameters as the predicate carries *)
  assert (hnp : context_assumptions (ind_params mdecl) = #|p.(pparams)|).
  { rewrite (onNpars (on_declared_inductive isdecl).1). symmetry. exact (proj1 wfpred). }
  (* [predctx] is the instantiated [ind_predicate_context] up to binder names *)
  assert (halpha : eq_context_upto_names predctx
    (inst_case_context p.(pparams) p.(puinst)
       (ind_predicate_context ci.(ci_ind) mdecl idecl))).
  { unfold predctx. rewrite (case_predicate_context_eq convpctx).
    unfold inst_case_predicate_context.
    now apply inst_case_context_alpha. }
  rewrite inst_case_ind_predicate_context in halpha.
  clearbody predctx.
  apply eq_context_upto_names_cons_r in halpha as [D [Δidx [-> [hD hidx]]]].
  (* [D] is the [as] binder: an assumption, at the type of the scrutinee *)
  pose proof (eq_decl_upto_names_body hD) as hDb.
  pose proof (eq_decl_upto_names_type hD) as hDt.
  destruct D as [na [b|] ty]; cbn in hDb, hDt; [discriminate|]. subst ty.
  (* the index part of the predicate context is well formed *)
  apply All_local_env_tip in wfpctx as [wfΓΔ _].
  (* split the [ctx_inst] premise into its parameter and index halves *)
  rewrite subst_instance_app_ctx /app_context rev_app_distr in indinst.
  assert (hca : context_assumptions
                  (List.rev (subst_instance p.(puinst) (ind_params mdecl)))
                = #|p.(pparams)|).
  { rewrite context_assumptions_rev -hnp. len. }
  destruct (ctx_inst_app_split hca indinst) as [sparams [hsub codom]].
  apply make_context_subst_spec in hsub. rewrite List.rev_involutive in hsub.
  rewrite subst_telescope_subst_context in codom.
  (* push the parameter substitution through [expand_lets_ctx] *)
  assert (hcapars : context_assumptions (subst_instance p.(puinst) (ind_params mdecl))
                    = #|List.rev p.(pparams)|).
  { rewrite List.length_rev -hnp. len. }
  assert (heq : subst_context sparams 0 (subst_instance p.(puinst) (ind_indices idecl)) =
    subst_context (List.rev p.(pparams)) 0
      (subst_instance p.(puinst)
         (expand_lets_ctx (ind_params mdecl) (ind_indices idecl)))).
  { rewrite (context_subst_subst_extended_subst _ _ _ hsub).
    rewrite (subst_context_map_subst_expand_lets _ _ _ hcapars).
    now rewrite subst_instance_expand_lets_ctx. }
  rewrite heq in codom.
  (* transport to the binder names of [predctx] and read off the index spine *)
  assert (hidx' : eq_context_upto_names
    (subst_context (List.rev p.(pparams)) 0
       (subst_instance p.(puinst)
          (expand_lets_ctx (ind_params mdecl) (ind_indices idecl)))) Δidx)
    by (now symmetry).
  apply (ctx_inst_alpha (All2_rev _ _ _ _ _ hidx')) in codom.
  destruct (ctx_inst_spine_subst wfΓΔ codom) as [sind spind].
  destruct spind as [_ _ csind subind].
  (* the type of the [as] binder, under the index substitution *)
  assert (hty : subst0 sind
    (subst (List.rev p.(pparams))
       #|expand_lets_ctx (ind_params mdecl) (ind_indices idecl)|
       (subst_instance p.(puinst)
          (mkApps (tInd ci.(ci_ind) (abstract_instance (ind_universes mdecl)))
             (to_extended_list
                (smash_context [] (ind_params mdecl)
                 ,,, expand_lets_ctx (ind_params mdecl) (ind_indices idecl))))))
    = mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)).
  { rewrite subst_instance_mkApps /to_extended_list
      PCUICUnivSubst.map_subst_instance_to_extended_list_k.
    cbn [subst_instance subst_instance_constr].
    (* [subst_instance_id_mdecl] is stated with the class projection, which the
       [cbn] above has already unfolded, so it is folded back by hand. *)
    assert (huid : subst_instance_instance p.(puinst)
              (Instance.of_level_instance (abstract_instance (ind_universes mdecl)))
              = p.(puinst))
      by exact (subst_instance_id_mdecl Σ p.(puinst) mdecl cu).
    rewrite huid.
    apply case_predicate_head_subst; [exact hnp|].
    eapply context_subst_alpha; [exact hidx|exact csind]. }
  refine (na; (_; (Δidx; (sind; _)))).
  split; [reflexivity|]. split; [exact csind|]. split; [exact subind|].
  split; [exact hidx|]. exact hty.
Qed.

Lemma case_predicate_spine_subst : @CaseSpineStatement cf Σ.
Proof using wfΣ.
  intros Γ ci p c indices ps mdecl idecl predctx wfΓ isdecl hside hc.
  pose proof (hside0 := hside).
  destruct hside0 as [_ _ _ wfpctx _ _ _ _ _].
  destruct (case_predicate_spine_subst_split wfΓ isdecl hside hc)
    as (na & ty & Δidx & sind & epred & hcs & hsub & _ & hty).
  assert (h : spine_subst (Σ := Σ) Γ (indices ++ [c]) (c :: sind)
                (Δidx ,, vass na ty)).
  { econstructor.
    - exact wfΓ.
    - rewrite -epred. exact wfpctx.
    - now constructor.
    - constructor; [exact hsub|]. cbn. now rewrite hty. }
  exists (c :: sind). rewrite -epred in h. exact h.
Qed.

End CasePredicate.
