(* Distributed under the terms of the MIT license. *)
(** * The normalizing pass at a chosen replay flag (run 34, item 1)

    [NestedMvpNormPass.mvp_norm_block] replays the certificates of its table
    with [mvp_nred] at the global instance [mvp_nfl_off]: the steps
    [nc_iirr], [nc_upab] and [nc_upind] of run 33 are refused.  This file
    gives the pass a second family, [mvp_norm_decl_g] ... [mvp_norm_block_g],
    with the SAME text and the flag instance as an EXPLICIT first argument,
    and the lemmas of [NestedMvpNormPass] for it:
    - [mvp_norm_block_g_off] (and the three lemmas before it): the run 23
      pass is the [mvp_nfl_off] instance, by [reflexivity].  The old
      constants, their texts and their lemmas are untouched; no constant an
      older gate text mentions gains an argument;
    - [mvp_norm_g_on_inductive]: the result is a well formed block at the
      trivial positivity criterion;
    - [mvp_norm_g_fields]: every field is convertible to its normalized
      counterpart in the environment of the normalized block;
    - [mvp_norm_nb_block_g], [mvp_norm_args_assumptions_g]: the shape facts
      [ModelNestedNormBlock.nb_env_model_cons_tele] asks.

    One generalisation over [NestedMvpNormPass]: the INPUT block is well
    formed at an ARBITRARY stable positivity criterion [pc0] (the proofs
    never read the positivity of the input).  The gate arm of run 34 uses
    this at [mvp_triv_pc], to normalize the output of the zeta pass
    ([NestedMvpZetaTyping.mvp_zeta_on_inductive] concludes at [mvp_triv_pc]).

    Soundness of a replay is [NestedMvpNorm.mvp_nred_sound], which is
    generic in the flag instance. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICPositivityDefault PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC Require PCUICEquality PCUICAlphaAdmissible PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.PCUIC Require PCUICTelescopeType.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require SupportedNestedSpec.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock.
Set Default Goal Selector "!".

(** ** The pass, the flag instance explicit *)
Section PassG.
Context (nfl : mvp_nfl) (lk : kername -> option global_decl) (ncs : list (term × mvp_nc)) (kn : kername).

Definition mvp_norm_decl_g (d : context_decl) : option context_decl :=
  match d.(decl_body) with
  | Some _ => None
  | None =>
    match mvp_nred (nfl := nfl) lk (mvp_ncert ncs d.(decl_type)) d.(decl_type) with
    | Some t' => if (t' == d.(decl_type)) || mvp_nonrecb kn d.(decl_type)
                 then Some (vass d.(decl_name) d.(decl_sort) t') else None
    | None => None
    end
  end.

Definition mvp_norm_ctor_g (md : mutual_inductive_body) (i : nat) (b : one_inductive_body)
  (c : constructor_body) : option constructor_body :=
  match mvp_omap mvp_norm_decl_g c.(cstr_args) with
  | Some args' =>
    Some {| cstr_name := c.(cstr_name); cstr_args := args'; cstr_indices := c.(cstr_indices);
            cstr_type := mvp_ctor_type kn md i b args' c.(cstr_indices); cstr_arity := c.(cstr_arity) |}
  | None => None
  end.

Definition mvp_norm_body_g (md : mutual_inductive_body) (i : nat) (b : one_inductive_body) :
  option one_inductive_body :=
  match b.(ind_projs), mvp_omap (mvp_norm_ctor_g md i b) b.(ind_ctors) with
  | [], Some cs' =>
    Some {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
            ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
            ind_ctors := cs'; ind_projs := []; ind_relevance := b.(ind_relevance) |}
  | _, _ => None
  end.

Definition mvp_norm_block_g (md : mutual_inductive_body) : option mutual_inductive_body :=
  match mvp_omapi (mvp_norm_body_g md) 0 md.(ind_bodies) with
  | Some bs' =>
    let md' := {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars);
                  ind_npars_rec := md.(ind_npars_rec); ind_params := md.(ind_params);
                  ind_bodies := bs'; ind_universes := md.(ind_universes);
                  ind_variance := md.(ind_variance) |} in
    if forallb SupportedNestedSpec.is_assumption md.(ind_params) && pcuic_inductive_variance_ok kn md'
    then Some md' else None
  | None => None
  end.

End PassG.

(** The run 23 pass is the [mvp_nfl_off] instance. *)
Lemma mvp_norm_decl_g_off lk ncs kn d : mvp_norm_decl lk ncs kn d = mvp_norm_decl_g mvp_nfl_off lk ncs kn d.
Proof. reflexivity. Qed.

Lemma mvp_norm_ctor_g_off lk ncs kn md i b c : mvp_norm_ctor lk ncs kn md i b c = mvp_norm_ctor_g mvp_nfl_off lk ncs kn md i b c.
Proof. reflexivity. Qed.

Lemma mvp_norm_body_g_off lk ncs kn md i b : mvp_norm_body lk ncs kn md i b = mvp_norm_body_g mvp_nfl_off lk ncs kn md i b.
Proof. reflexivity. Qed.

Lemma mvp_norm_block_g_off lk ncs kn md : mvp_norm_block lk ncs kn md = mvp_norm_block_g mvp_nfl_off lk ncs kn md.
Proof. reflexivity. Qed.

(** ** What the pass does to one declaration *)
Lemma mvp_norm_decl_g_inv nfl lk ncs kn d d' : mvp_norm_decl_g nfl lk ncs kn d = Some d' ->
  { t' : term | mvp_nred (nfl := nfl) lk (mvp_ncert ncs d.(decl_type)) d.(decl_type) = Some t' /\
      d = vass d.(decl_name) d.(decl_sort) d.(decl_type) /\ d' = vass d.(decl_name) d.(decl_sort) t' /\
      (t' = d.(decl_type) \/ mvp_nonrecb kn d.(decl_type)) }.
Proof.
  unfold mvp_norm_decl_g. destruct d as [na [b|] ty s]; cbn; [discriminate|].
  destruct (mvp_nred (nfl := nfl) lk (mvp_ncert ncs ty) ty) as [t'|]; [|discriminate].
  destruct ((t' == ty) || mvp_nonrecb kn ty) eqn:e; [|discriminate]. intros [= <-].
  exists t'. split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
  move: e. case: eqb_spec => [e' _|_ e]; [left; exact e'|right; exact e].
Qed.

(** ** Conversion of telescopes *)
Section ConvG.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (nfl : mvp_nfl) (lk : kername -> option global_decl) (ncs : list (term × mvp_nc)) (kn : kername).
Context (Σ : global_env_ext) (wfΣ : wf Σ) (hlk : forall k, lk k = lookup_env Σ.1 k).

Lemma mvp_norm_args_g_nconv Γ Δ Δ' : mvp_omap (mvp_norm_decl_g nfl lk ncs kn) Δ = Some Δ' -> nconv_ctx Σ Γ Δ Δ'.
Proof.
  intros h. apply mvp_omap_All2 in h. induction h as [|d d' Δ Δ' hd h ih]; [constructor|].
  destruct (mvp_norm_decl_g_inv nfl _ _ _ _ _ hd) as [t' [hr [e1 [e2 _]]]]. rewrite e1 e2.
  constructor; [exact ih|]. intros ht. exact (mvp_nred_sound (nfl := nfl) lk Σ wfΣ (mvp_lk_weak lk _ hlk) _ _ _ _ _ ht hr).
Qed.
End ConvG.

Lemma mvp_norm_body_g_inv nfl lk ncs kn md i b b' : mvp_norm_body_g nfl lk ncs kn md i b = Some b' ->
  { cs' | mvp_omap (mvp_norm_ctor_g nfl lk ncs kn md i b) b.(ind_ctors) = Some cs' /\ b.(ind_projs) = [] /\
    b' = {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
            ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
            ind_ctors := cs'; ind_projs := []; ind_relevance := b.(ind_relevance) |} }.
Proof.
  unfold mvp_norm_body_g. destruct (ind_projs b) eqn:hp; [|discriminate].
  destruct (mvp_omap _ (ind_ctors b)) as [cs'|] eqn:hc; [|discriminate]. intros [= <-].
  exists cs'. repeat split.
Qed.

Lemma mvp_norm_block_g_inv nfl lk ncs kn md md' : mvp_norm_block_g nfl lk ncs kn md = Some md' ->
  [/\ md'.(ind_finite) = md.(ind_finite), md'.(ind_npars) = md.(ind_npars),
      md'.(ind_npars_rec) = md.(ind_npars_rec) & md'.(ind_params) = md.(ind_params)] /\
  [/\ md'.(ind_universes) = md.(ind_universes), md'.(ind_variance) = md.(ind_variance),
      mvp_omapi (mvp_norm_body_g nfl lk ncs kn md) 0 md.(ind_bodies) = Some md'.(ind_bodies),
      forallb SupportedNestedSpec.is_assumption md.(ind_params) = true &
      pcuic_inductive_variance_ok kn md' = true].
Proof.
  unfold mvp_norm_block_g. destruct (mvp_omapi _ 0 (ind_bodies md)) as [bs'|] eqn:hb; [|discriminate].
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:hc; [|discriminate] end.
  intros [= <-]. move/andP: hc => [hpa hv]. cbn. now repeat split.
Qed.

Lemma mvp_norm_g_arities nfl lk ncs kn md md' : mvp_norm_block_g nfl lk ncs kn md = Some md' ->
  arities_decl md' = arities_decl md.
Proof.
  intros h. destruct (mvp_norm_block_g_inv nfl _ _ _ _ _ h) as [[e1 e2 e3 e4] [e5 e6 e7 _ _]].
  unfold arities_decl. rewrite e1 e2 e3 e4 e5. f_equal.
  refine (mvp_omapi_map _ arities_body arities_body _ _ _ _ e7).
  intros i x y hy. destruct (mvp_norm_body_g_inv nfl _ _ _ _ _ _ _ hy) as [cs' [_ [_ ->]]]. reflexivity.
Qed.
(** The input block is well formed at [pc0]; the output at [mvp_triv_pc]. *)
Section OnIndG.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc0 : PositivityCriterion} {pst0 : PositivityStable}.
Context (nfl : mvp_nfl) (lk : kername -> option global_decl) (ncs : list (term × mvp_nc)) (kn : kername).
Context (Σ : global_env_ext) (md md' : mutual_inductive_body).
Let Σa := arities_env Σ kn md.
Context (wfa : wf Σa.1) (hlk : forall k, lk k = lookup_env Σa.1 k).
Context (hpa : forallb SupportedNestedSpec.is_assumption md.(ind_params))
  (hpar : ind_params md' = ind_params md) (huni : ind_universes md' = ind_universes md)
  (har : arities_decl md' = arities_decl md).

Lemma mvp_norm_g_on_constructor i b b' c c' cu :
  ind_sort b' = ind_sort b -> ind_relevance b' = ind_relevance b ->
  on_constructor (lift_typing typing) Σ kn md i b b.(ind_indices) c cu ->
  mvp_norm_ctor_g nfl lk ncs kn md i b c = Some c' ->
  on_constructor (pc := mvp_triv_pc) (lift_typing typing) Σ kn md' i b' b.(ind_indices) c' cu.
Proof.
  intros hs hr oc. unfold mvp_norm_ctor_g.
  destruct (mvp_omap _ (cstr_args c)) as [args'|] eqn:ha; [|discriminate]. intros [= <-].
  pose proof (hn := mvp_norm_args_g_nconv nfl lk ncs kn Σa wfa hlk (ind_params md) _ _ ha).
  pose proof (hlen := nconv_ctx_length _ _ _ _ hn).
  destruct (on_ctype oc) as [_ [s' [ht hrel]]]. cbn in ht.
  rewrite (cstr_eq oc) in ht.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σa) (wfΣ := wfa) _ [] _ _ _ ht) as [T1 h1].
  pose proof (hw := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (Σ := Σa) (wfΣ := wfa) _ _ _ _ _ h1).
  rewrite app_context_nil_l in hw.
  destruct (nconv_wf Σa wfa _ _ _ hn hw) as [hw' hcc].
  assert (ear : arities_env Σ kn md' = Σa) by (unfold Σa, arities_env; now rewrite har).
  constructor; cbn.
  - rewrite -(cstr_args_length oc). exact (nconv_ctx_assumptions _ _ _ _ hn).
  - rewrite hpar hs. unfold mvp_ctor_type, cstr_concl, abstract_ind_instance. cbn. rewrite hpar huni. reflexivity.
  - rewrite ear hr. split; [exact tt|]. exists s'. split; [|exact hrel]. cbn.
    refine (snd (conv_typing wfa _ _ _ _ _)).
    unfold mvp_ctor_type. rewrite (nconv_it_sort _ _ _ _ hn).
    refine (nconv_it_mkProd Σa wfa [] _ _ (nconv_ctx_refl Σa [] _ hpa) _ _ _ _ ht _).
    intros Tb hb. rewrite app_context_nil_l in hb |- *.
    refine (nconv_it_mkProd Σa wfa _ _ _ hn _ _ _ _ hb _).
    intros Tc hc. rewrite hlen. exact (mvp_nc_refl Σa hc).
  - rewrite ear hpar. exact (nconv_sorts Σa wfa _ _ _ hn _ hw (on_cargs oc)).
  - rewrite ear hpar hlen. refine (mvp_ctx_inst_map _ _ _ _ _ _ (on_cindices oc) _).
    intros t T [ht0 [s0 [hT hb]]]. cbn in ht0, hT.
    split; [|exists s0; split; [|exact hb]]; cbn.
    + exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfa) hcc hw' ht0).
    + exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfa) hcc hw' hT).
  - exact tt.
  - exact I.
Qed.

Lemma mvp_norm_g_cover k cs cs' i b :
  All2 (fun c c' => mvp_norm_ctor_g nfl lk ncs kn md i b c = Some c') cs cs' ->
  check_sprop_elimination k cs -> check_sprop_elimination k cs'.
Proof.
  intros h. unfold check_sprop_elimination. destruct k as [[]|]; auto.
  all: destruct h as [|c c' cs cs' hc h]; auto; destruct h; auto.
  all: unfold mvp_norm_ctor_g in hc; destruct (mvp_omap _ (cstr_args c)) as [args'|] eqn:ha; [|discriminate];
    injection hc as <-; apply mvp_omap_All2 in ha.
  all: intros hcov n d' hn hb hrel; cbn in hn |- *.
  all: destruct (All2_nth_error_Some_r _ _ ha hn) as [d [hd hdd]].
  all: destruct (mvp_norm_decl_g_inv nfl _ _ _ _ _ hdd) as [t' [_ [e1 [e2 _]]]].
  all: refine (hcov n d hd _ _); [rewrite e1; reflexivity|rewrite e2 in hrel; exact hrel].
Qed.

Lemma mvp_norm_g_on_body i b b' :
  on_ind_body (lift_typing typing) Σ kn md i b -> mvp_norm_body_g nfl lk ncs kn md i b = Some b' ->
  on_ind_body (pc := mvp_triv_pc) (lift_typing typing) Σ kn md' i b'.
Proof.
  intros ob hb. destruct (mvp_norm_body_g_inv nfl _ _ _ _ _ _ _ hb) as [cs' [hc [hp ->]]].
  apply mvp_omap_All2 in hc.
  refine (@Build_on_ind_body _ _ _ _ _ _ _ _ _ _ (ind_cunivs ob) _ _ _ _); cbn.
  - rewrite hpar. exact (ind_arity_eq ob).
  - rewrite hpar. exact (ind_type_sort_eq ob).
  - exact (onArity ob).
  - refine (mvp_All2_compose _ _ _ _ _ _ hc (onConstructors ob) _).
    intros c c' cu hcc oc. refine (mvp_norm_g_on_constructor i b _ c c' cu _ _ oc hcc); reflexivity.
  - exact tt.
  - destruct (ind_sorts ob) as [h1 [h2]]. split; [exact h1|]. constructor.
    destruct (Sort.to_family (ind_sort b)); [|exact h2|exact h2].
    exact (mvp_norm_g_cover _ _ _ _ _ hc h2).
  - exact (ind_relevance_compat ob).
Qed.

End OnIndG.

Theorem mvp_norm_g_on_inductive {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc0 : PositivityCriterion} {pst0 : PositivityStable} nfl lk ncs kn (Σ : global_env_ext) md md' :
  wf (arities_env Σ kn md).1 -> (forall k, lk k = lookup_env (arities_env Σ kn md).1 k) ->
  on_inductive (lift_typing typing) Σ kn md -> mvp_norm_block_g nfl lk ncs kn md = Some md' ->
  on_inductive (pc := mvp_triv_pc) (lift_typing typing) Σ kn md'.
Proof.
  intros wfa hlk oi h. pose proof (har := mvp_norm_g_arities nfl _ _ _ _ _ h).
  destruct (mvp_norm_block_g_inv nfl _ _ _ _ _ h) as [[e1 e2 e3 e4] [e5 e6 e7 hpa hv]].
  constructor.
  - apply forall_nth_error_Alli. intros i b' hb'. cbn.
    destruct (mvp_omapi_nth_rev _ _ _ _ e7 _ _ hb') as [b [hb hbb]]. cbn in hbb.
    exact (mvp_norm_g_on_body nfl lk ncs kn Σ md md' wfa hlk hpa e4 e5 har i b b'
             (Alli_nth_error _ _ _ _ _ _ (onInductives oi) hb) hbb).
  - rewrite e4. exact (onParams oi).
  - rewrite e4 e2. exact (onNpars oi).
  - exact hv.
  - rewrite e3 e2. exact (onNparsRec oi).
Qed.
(** ** The field conversions, in the environment of the normalized block

    [NestedMvpNormPass.mvp_norm_fields] at the flag instance [nfl] and for an
    input block that is well formed at [pc0]: what [pc0] has to provide is
    the well-formedness of the environment of the block's ARITIES ([wfa]).
    [wft] is the base environment at the trivial criterion
    ([wf_production_transfer]). *)
Section BlockG.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc0 : PositivityCriterion} {pst0 : PositivityStable}.
Context (nfl : mvp_nfl) (univs : ContextSet.t) (retro : Retroknowledge.t) (rest : global_declarations) (kn : kername)
  (md md' : mutual_inductive_body) (ncs : list (term × mvp_nc)).
Let Σr := mk_global_env univs rest retro.
Let φ := md.(ind_universes).
Let Σn : global_env := mk_global_env univs ((kn, InductiveDecl md') :: rest) retro.
Context (wft : wf (positivity_criterion := mvp_triv_pc) Σr)
  (fkn : fresh_global kn rest) (hud : on_udecl univs φ)
  (wfa : wf (arities_env (Σr, φ) kn md).1)
  (oi : on_inductive (lift_typing typing) (Σr, φ) kn md)
  (hn : mvp_norm_block_g nfl (mvp_norm_lk rest kn md) ncs kn md = Some md')
  (ne : md.(ind_bodies) <> []).

Lemma mvp_norm_g_oi : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σr, φ) kn md'.
Proof. exact (mvp_norm_g_on_inductive nfl _ ncs kn (Σr, φ) md md' wfa (fun _ => eq_refl) oi hn). Qed.

Lemma mvp_norm_g_wf : wf (positivity_criterion := mvp_triv_pc) Σn.
Proof.
  split; [exact wft.1|]. cbn. constructor; [exact wft.2|].
  destruct (mvp_norm_block_g_inv nfl _ _ _ _ _ hn) as [_ [e5 _ _ _ _]].
  refine (Build_on_global_decls_data _ _ _ _ _ _ fkn _ _); cbn.
  - rewrite e5. exact hud.
  - rewrite e5. exact mvp_norm_g_oi.
Qed.

Lemma mvp_norm_g_conv_up Γ t u A : convSpec0 typing (arities_env (Σr, φ) kn md) Γ t u A ->
  convSpec0 typing (Σn, φ) Γ t u A.
Proof.
  intros h.
  refine (PCUICCompletion.conv_complete (positivity_stable := mvp_triv_pst) (Σ := (Σn, φ)) (kn := kn) (md := md')
            mvp_norm_g_wf (or_introl eq_refl) _ _).
  - destruct (mvp_norm_block_g_inv nfl _ _ _ _ _ hn) as [_ [_ _ e7 _ _]].
    intros e. rewrite e in e7. destruct (mvp_omapi_nth _ _ _ _ e7) as [hl _].
    apply ne. destruct (ind_bodies md); [reflexivity|discriminate].
  - refine (weakening_env_convSpec0_lookup _ _ _ _ _ h _ _).
    unfold arities_env. cbn. rewrite (mvp_norm_g_arities nfl _ _ _ _ _ hn).
    apply (lookup_agree_add Σr Σn). exact (mvp_lookup_agree_fresh Σr kn (InductiveDecl md') fkn).
Qed.

(** Every field of the declared block is convertible to its counterpart of
    the normalized block, in the context of the DECLARED fields before it. *)
Theorem mvp_norm_g_fields i b b' k c c' :
  nth_error md.(ind_bodies) i = Some b -> nth_error md'.(ind_bodies) i = Some b' ->
  nth_error b.(ind_ctors) k = Some c -> nth_error b'.(ind_ctors) k = Some c' ->
  tconv_ctx (Σn, φ) md.(ind_params) c.(cstr_args) c'.(cstr_args).
Proof.
  intros hb hb' hc hc'.
  destruct (mvp_norm_block_g_inv nfl _ _ _ _ _ hn) as [_ [_ _ e7 hpa _]].
  destruct (mvp_omapi_nth_rev _ _ _ _ e7 _ _ hb') as [b0 [hb0 hbb]]. cbn in hbb.
  assert (b0 = b) by congruence. subst b0.
  destruct (mvp_norm_body_g_inv nfl _ _ _ _ _ _ _ hbb) as [cs' [hcs [_ eb']]]. subst b'. cbn in hc'.
  apply mvp_omap_All2 in hcs.
  destruct (All2_nth_error_Some_r _ _ hcs hc') as [c0 [hc0 hcc]].
  assert (c0 = c) by congruence. subst c0.
  unfold mvp_norm_ctor_g in hcc. destruct (mvp_omap _ (cstr_args c)) as [args'|] eqn:ha; [|discriminate].
  injection hcc as <-. cbn.
  pose proof (ob := Alli_nth_error _ _ _ _ _ _ (onInductives oi) hb).
  destruct (All2_nth_error_Some _ _ (onConstructors ob) hc) as [cu [_ oc]].
  destruct (on_ctype oc) as [_ [s' [ht _]]]. cbn in ht. rewrite (cstr_eq oc) in ht.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body (wfΣ := wfa) _ [] _ _ _ ht) as [T1 h1].
  pose proof (hw := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (wfΣ := wfa) _ _ _ _ _ h1).
  rewrite app_context_nil_l in hw.
  refine (tconv_ctx_map _ _ _ _ _ mvp_norm_g_conv_up _).
  refine (nconv_tconv _ _ _ _ _ hw).
  exact (mvp_norm_args_g_nconv nfl _ ncs kn _ wfa (fun _ => eq_refl) _ _ _ ha).
Qed.

End BlockG.
(** ** The shape facts of [ModelNestedNormBlock] *)
Lemma mvp_norm_nb_block_g nfl lk ncs kn md md' : mvp_norm_block_g nfl lk ncs kn md = Some md' -> nb_block kn md md'.
Proof.
  intros hn. destruct (mvp_norm_block_g_inv _ _ _ _ _ _ hn) as [[_ e2 _ e4] [e5 _ e7 _ _]].
  split; [exact e4|exact e2|exact e5|].
  eapply Forall2_impl; [exact (mvp_omapi_Forall2 _ _ _ _ e7)|].
  intros b b' [i hb]. destruct (mvp_norm_body_g_inv _ _ _ _ _ _ _ _ hb) as [cs' [hcs [hp ->]]].
  split; cbn; try reflexivity; [exact hp|].
  eapply Forall2_impl; [exact (mvp_omap_Forall2 _ _ _ hcs)|].
  intros c c'. unfold mvp_norm_ctor_g.
  destruct (mvp_omap _ (cstr_args c)) as [args'|] eqn:ha; [|discriminate]. intros [= <-].
  split; cbn; [reflexivity|].
  eapply Forall2_impl; [exact (mvp_omap_Forall2 _ _ _ ha)|].
  intros d d' hd. destruct (mvp_norm_decl_g_inv _ _ _ _ _ _ hd) as [t' [_ [ed [ed' hnr]]]].
  split.
  - rewrite ed ed'. reflexivity.
  - destruct hnr as [->|hnr]; [left; rewrite ed'; exact (eq_sym ed)|right; exact (mvp_nonrecb_nb _ _ hnr)].
Qed.

Lemma mvp_norm_args_assumptions_g nfl lk ncs kn md md' : mvp_norm_block_g nfl lk ncs kn md = Some md' ->
  forall i b k c, nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
  Forall (fun d => d.(decl_body) = None) c.(cstr_args).
Proof.
  intros hn i b k c hb hc. destruct (mvp_norm_block_g_inv _ _ _ _ _ _ hn) as [_ [_ _ e7 _ _]].
  destruct (proj2 (mvp_omapi_nth _ _ _ _ e7) _ _ hb) as [b' [_ hbb]].
  destruct (mvp_norm_body_g_inv _ _ _ _ _ _ _ _ hbb) as [cs' [hcs _]].
  destruct (All2_nth_error_Some _ _ (mvp_omap_All2 _ _ _ hcs) hc) as [c' [_ hcc]].
  move: hcc. unfold mvp_norm_ctor_g.
  destruct (mvp_omap _ (cstr_args c)) as [args'|] eqn:ha; [|discriminate]. intros _.
  have h2 := mvp_omap_Forall2 _ _ _ ha. clear -h2.
  induction h2 as [|d d' l l' hd _ IH]; constructor; [|exact IH].
  destruct (mvp_norm_decl_g_inv _ _ _ _ _ _ hd) as [t' [_ [ed _]]]. now rewrite ed.
Qed.
