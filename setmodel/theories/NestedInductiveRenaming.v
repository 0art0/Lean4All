(* Distributed under the terms of the MIT license. *)
(** * Renaming global inductives: the environment side (M3 item 1, partial)

    A renaming [f : kername -> kername] acts on terms by [nested_map_names f]
    (inductive names in [tInd]/[tConstruct]/[tCase]/[tProj]; block indices,
    constants, universes and variables unchanged).  [rename_agree Σ Σ'] says
    that [Σ'] declares, at [f kn], the renaming of every inductive [Σ]
    declares at [kn] (up to extra bodies), every constant of [Σ] renamed, and
    has at least [Σ]'s universes and retroknowledge.

    Proved here: the universe judgements transfer
    ([rename_consistent_instance], [rename_wf_sort]); declarations transfer
    ([rename_declared_constant/_inductive/_constructor]); the telescopes the
    typing rules read off a declaration commute with renaming
    ([rename_ind_telescope], [rename_cstr_telescope], [rename_cstr_node_type],
    [rename_fix_context], [rename_subst_telescope]); [ctx_inst] transfers
    along any judgement that commutes with renaming ([rename_ctx_inst]); and agreement extends to the staged environments of
    two blocks ([rename_agree_add], [rename_agree_arities_env]).

    Not proved: the typing transport itself (see NESTED_MODEL_HANDOFF.md, M3
    entry, "Round 3", for the precise list of missing pieces). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICCumulSize PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICUnivSubst.
From MetaRocq.PCUIC Require Export PCUICInductiveRenaming PCUICInductiveRenamingFacts.
From MetaRocq.SafeChecker Require Export PCUICNestedRenamingCases.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax PCUICNestedPositivityTransport.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Rename.
Context (f : kername -> kername).
Local Notation rn := (nested_map_names f).
(** The renaming and the agreement relations now live in pcuic
    ([PCUICInductiveRenaming]); inside this section they are used at [f]. *)
Local Notation rename_context := (nested_map_context f).
Local Notation rename_cstr := (PCUICInductiveRenaming.rename_cstr f).
Local Notation rename_proj := (PCUICInductiveRenaming.rename_proj f).
Local Notation rename_oib := (PCUICInductiveRenaming.rename_oib f).
Local Notation rename_cst := (PCUICInductiveRenaming.rename_cst f).
Local Notation rename_mib_agree := (PCUICInductiveRenaming.rename_mib_agree f).
Local Notation rename_agree := (PCUICInductiveRenaming.rename_agree f).
Local Notation rma_finite := (PCUICInductiveRenaming.rma_finite f).
Local Notation rma_npars := (PCUICInductiveRenaming.rma_npars f).
Local Notation rma_npars_rec := (PCUICInductiveRenaming.rma_npars_rec f).
Local Notation rma_params := (PCUICInductiveRenaming.rma_params f).
Local Notation rma_universes := (PCUICInductiveRenaming.rma_universes f).
Local Notation rma_variance := (PCUICInductiveRenaming.rma_variance f).
Local Notation rma_bodies := (PCUICInductiveRenaming.rma_bodies f).
Local Notation ra_universes := (PCUICInductiveRenaming.ra_universes f).
Local Notation ra_retro := (PCUICInductiveRenaming.ra_retro f).
Local Notation ra_constant := (PCUICInductiveRenaming.ra_constant f).
Local Notation ra_lookup_constant := (PCUICInductiveRenaming.ra_lookup_constant f).
Local Notation ra_inductive := (PCUICInductiveRenaming.ra_inductive f).
Local Notation ra_lookup_inductive := (PCUICInductiveRenaming.ra_lookup_inductive f).

(** The universe part of [Σ'] seen through [Σ]'s declarations: lookup agreement
    holds, and the universe-only judgements of [lookup_agree] apply. *)
Definition rename_universe_view (Σ Σ' : global_env) : global_env :=
  {| universes := Σ'.(universes); declarations := Σ.(declarations);
     retroknowledge := Σ'.(retroknowledge) |}.

Lemma rename_universe_view_agree Σ Σ' : rename_agree Σ Σ' ->
  lookup_agree Σ (rename_universe_view Σ Σ').
Proof.
  intros []. split; cbn; auto.
Qed.

Lemma rename_consistent_instance {cf : checker_flags} Σ Σ' φ ctrs u : rename_agree Σ Σ' ->
  consistent_instance_ext (Σ, φ) ctrs u -> consistent_instance_ext (Σ', φ) ctrs u.
Proof.
  intros h c. exact (lookup_agree_consistent_instance (Σ' := rename_universe_view Σ Σ') φ ctrs u
    (rename_universe_view_agree _ _ h) c).
Qed.

Lemma rename_wf_sort {cf : checker_flags} (Σ : global_env_ext) Σ' s : rename_agree Σ.1 Σ' ->
  wf_sort Σ s -> wf_sort (Σ', Σ.2) s.
Proof.
  intros h c. exact (lookup_agree_wf_sort (rename_universe_view Σ.1 Σ') s
    (rename_universe_view_agree _ _ h) c).
Qed.

Lemma rename_declared_constant Σ Σ' c d : rename_agree Σ Σ' ->
  declared_constant Σ c d -> declared_constant Σ' c (rename_cst d).
Proof. intros h. apply h. Qed.

Lemma rename_declared_inductive Σ Σ' ind m b : rename_agree Σ Σ' ->
  declared_inductive Σ ind m b -> exists m',
  declared_inductive Σ' (nested_map_inductive f ind) m' (rename_oib b) /\ rename_mib_agree m m'.
Proof.
  intros h [hm hb]. destruct (ra_inductive _ _ h _ _ hm) as [m' [hm' agree]].
  exists m'. split; [split; [exact hm'|]|exact agree].
  cbn. now apply agree.
Qed.

Lemma rename_declared_constructor Σ Σ' ind k m b c : rename_agree Σ Σ' ->
  declared_constructor Σ (ind, k) m b c -> exists m',
  declared_constructor Σ' (nested_map_inductive f ind, k) m' (rename_oib b) (rename_cstr c) /\
  rename_mib_agree m m'.
Proof.
  intros h [hi hc]. destruct (rename_declared_inductive _ _ _ _ _ h hi) as [m' [hi' agree]].
  exists m'. split; [split; [exact hi'|]|exact agree].
  cbn. now rewrite nth_error_map hc.
Qed.

(** ** The telescopes typing reads off a declaration commute with renaming *)
Lemma rename_ind_telescope m m' b u : rename_mib_agree m m' ->
  rename_context (ind_telescope m b u) = ind_telescope m' (rename_oib b) u.
Proof.
  intros agree. rewrite /ind_telescope /nested_map_context nested_map_names_instance_context.
  rewrite (rma_params _ _ agree) /=. f_equal. apply rename_context_app.
Qed.

Lemma rename_ind_movable m m' b : rename_mib_agree m m' ->
  ind_movable m' (rename_oib b) = ind_movable m b.
Proof.
  intros agree. rewrite /ind_movable (rma_params _ _ agree) /=.
  rewrite -(movable_tel_rename f [] (List.rev (ind_params m ,,, ind_indices b))).
  rewrite /nested_map_context /map_context /app_context -map_app map_rev //.
Qed.

Lemma rename_cstr_telescope ind m m' c u : rename_mib_agree m m' ->
  rename_context (cstr_telescope ind m c u) = cstr_telescope (nested_map_inductive f ind) m' (rename_cstr c) u.
Proof.
  intros agree. rewrite /cstr_telescope rename_context_app /nested_map_context.
  rewrite !nested_map_names_instance_context (rma_params _ _ agree) //.
Qed.

Lemma rename_cstr_node_type ind m m' c u args : rename_mib_agree m m' ->
  rn (cstr_node_type ind m c u args) =
  cstr_node_type (nested_map_inductive f ind) m' (rename_cstr c) u (map rn args).
Proof.
  intros agree. rewrite /cstr_node_type /=. f_equal.
  rewrite map_app (rma_params _ _ agree) rename_context_assumptions -firstn_map. f_equal.
  rewrite /cstr_node_indices !map_map /=. apply map_ext => t.
  rewrite (nested_map_names_subst f) map_rev (nested_map_names_expand_lets f).
  rewrite -/(rename_context _) (rename_cstr_telescope ind m m' c u agree).
  rewrite (nested_map_names_instance f) //.
Qed.


Lemma rename_fix_context mfix :
  fix_context (map (nested_map_def f) mfix) = rename_context (fix_context mfix).
Proof.
  rewrite /fix_context /nested_map_context /map_context map_rev mapi_map map_mapi. f_equal.
  apply mapi_ext => i d. rewrite /map_decl /= (nested_map_names_lift f) //.
Qed.

(** ** Telescope instantiation commutes with renaming *)
Lemma rename_subst_telescope s k Δ :
  rename_context (subst_telescope s k Δ) = subst_telescope (map rn s) k (rename_context Δ).
Proof.
  rewrite /nested_map_context /subst_telescope /map_context map_mapi mapi_map.
  apply mapi_ext => i d. rewrite /map_decl /=. f_equal.
  - destruct (decl_body d) => //=. now rewrite (nested_map_names_subst f).
  - now rewrite (nested_map_names_subst f).
Qed.

Lemma rename_ctx_inst (P P' : context -> term -> term -> Type) Γ Γ' args Δ :
  (forall t T, P Γ t T -> P' Γ' (rn t) (rn T)) ->
  ctx_inst P Γ args Δ -> ctx_inst P' Γ' (map rn args) (rename_context Δ).
Proof.
  intros hP c. induction c; cbn.
  - constructor.
  - constructor; [now apply hP|]. rewrite -(rename_subst_telescope [i]). exact IHc.
  - constructor. rewrite -(rename_subst_telescope [b]). exact IHc.
Qed.


(** ** Agreement extends to the staged environments of two blocks *)
Lemma rename_agree_add Σ Σ' src tgt m m' :
  rename_agree Σ Σ' -> f src = tgt -> lookup_env Σ' tgt = None -> rename_mib_agree m m' ->
  rename_agree (add_global_decl Σ (src, InductiveDecl m)) (add_global_decl Σ' (tgt, InductiveDecl m')).
Proof.
  intros h hf fresh agree. destruct h as [hu hr hc hlc hi hli]. split; cbn; auto.
  - intros c d [e|i]; [discriminate|]. right; auto.
  - intros c d. rewrite /lookup_env /=. case: eqb_spec => [->|ne] //.
    intros l. pose proof (hlc _ _ l) as l'. rewrite /lookup_env in l'.
    case: eqb_spec => [e|_] //. subst c. rewrite /lookup_env in fresh. congruence.
  - intros kn d [e|i].
    + injection e as -> ->. exists m'. split; [left; now rewrite hf|exact agree].
    + destruct (hi _ _ i) as [m'' [i' a]]. exists m''. split; [right; exact i'|exact a].
  - intros kn d. rewrite /lookup_env /=. case: eqb_spec => [->|ne].
    + intros [= <-]. exists m'. rewrite hf eqb_refl. split; [reflexivity|exact agree].
    + intros l. destruct (hli _ _ l) as [m'' [l' a]]. exists m''. split; [|exact a].
      rewrite /lookup_env in l' fresh. case: eqb_spec => [e|_] //. congruence.
Qed.

Lemma rename_agree_arities_env (Σ : global_env_ext) Σ' src tgt m m' :
  rename_agree Σ.1 Σ' -> f src = tgt -> lookup_env Σ' tgt = None ->
  rename_mib_agree (arities_decl m) (arities_decl m') ->
  rename_agree (arities_env Σ src m).1 (arities_env (Σ', Σ.2) tgt m').1.
Proof. intros; now apply rename_agree_add. Qed.
End Rename.

(** Compatibility name: the renaming of a context. *)
Notation rename_context := nested_map_context (only parsing).
