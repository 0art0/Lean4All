(** Completeness half of TemplateDirectDeclarationCheck, kept apart from its soundness half (TO_REVIEW note 53). *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICConversionBoundary
  PCUICWfUniverses PCUICQuotSchemaTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionTwoContexts.
From MetaRocq.PCUIC.Conversion Require Import PCUICFixArgumentRelevance.
From Partial Require Import Util Partial.
From MetaRocq.PCUIC Require PCUICGlobalEnv.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.SafeChecker Require Import TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
Local Instance declaration_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
Local Instance declaration_backend : template_split_backend declarations universes := settings.(direct_complete_backend).
Local Abbreviation valid_sort := settings.(direct_complete_sort).
Local Abbreviation valid_instance := settings.(direct_complete_instance).
Local Abbreviation guard := settings.(direct_complete_guard).

Lemma direct_declaration_complete Γ relevance A b s
    (typed : lift_typing typing Σ Γ (Judge b A (Some s) (Some relevance))) :
  exists r, direct_declaration declarations universes valid_sort valid_instance guard
    (trans_local Γ) relevance (trans A) (option_map trans b) ↦ Some r /\ leq_sort Σ r s.
Proof.
  destruct typed as [typedb [sa [typedA [[equal rel]]]]]. cbn in equal, rel. subst sa.
  pose proof (readyA := template_direct_infer_terms_complete settings typedA).
  destruct (direct_sort_accepts settings.(direct_complete_environment) settings.(direct_complete_injectivity) (direct_complete_heads settings)
    settings.(direct_complete_normalization) settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ _ _ typedA readyA.2) as [r [sorted [smaller _]]].
  exists r. split; [|exact smaller]. unfold direct_declaration.
  eapply direct_bind_some; [exact sorted|].
  rw (leq_relevance_eq smaller) rel eqb_refl.
  destruct b as [b|]; [|apply hasdef_ret]. cbn [option_map]. rw readyA.1.
  eapply direct_bind_some; [|apply hasdef_ret].
  exact (direct_ready_at_accepted settings _ _ _ (template_direct_terms_ready settings typedb) _ _ typedb typedA).
Qed.

Lemma direct_context_complete Γ Δ (typed : wf_local Σ (Γ ,,, Δ)) :
  direct_context_view declarations valid_instance (trans_local Δ) = trans_local Δ /\
  exists ss, direct_context declarations universes valid_sort valid_instance guard
    (trans_local Γ) (trans_local Δ) ↦ Some ss.
Proof.
  induction Δ as [|[na b A s] Δ ih].
  - split; [reflexivity|exists []; apply hasdef_ret].
  - destruct (All_local_env_tip typed) as [tail decl].
    destruct (ih tail) as [erased [ss computed]].
    destruct (direct_declaration_complete _ _ _ _ _ decl) as [r [checked same]].
    pose proof decl as decl0. destruct decl0 as [typedb [sa [typedA [[equal rel]]]]].
    cbn in equal, rel. subst sa.
    pose proof (viewA := direct_cast_view_typed_erasure settings typedA).
    assert (viewb : option_map (direct_cast_view declarations valid_instance) (option_map trans b) = option_map trans b).
    { destruct b as [b|]; [|reflexivity]. cbn [option_map].
      now rw (direct_cast_view_typed_erasure settings typedb). }
    split.
    + change (TemplateBasicAst.map_decl (direct_cast_view declarations valid_instance)
        (trans_decl {| decl_name := na; decl_body := b; decl_type := A; decl_sort := s |}) ::
        direct_context_view declarations valid_instance (trans_local Δ) =
        trans_decl {| decl_name := na; decl_body := b; decl_type := A; decl_sort := s |} :: trans_local Δ).
      rw erased. unfold TemplateBasicAst.map_decl, trans_decl. cbn. now rw viewA viewb.
    + exists (r :: ss). cbn [trans_local map direct_context].
      eapply direct_bind_some; [exact computed|]. rw erased -map_app.
      eapply direct_bind_some; [exact checked|apply hasdef_ret].
Qed.

(** Completeness of the quotient checks: each clause of [on_quot_decl] makes
    its boolean true, the Template declarations being the translation of the
    PCUIC ones ([forward]). *)
Definition direct_forward_translation :=
  forall kn d, lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some d ->
    exists raw, trans_global_decl kn d = Some raw /\ template_lookup declarations kn = Some raw.

Lemma direct_quot_name_complete (forward : direct_forward_translation) name k :
  quot_name_kind Σ.1 name k -> direct_quot_name declarations name k = true.
Proof.
  unfold quot_name_kind, direct_quot_name. destruct name as [c|]; [|intros []].
  destruct (lookup_env Σ.1 c) as [[cd|md]|] eqn:look; [|intros []|intros []].
  intros h. destruct (forward _ _ look) as [raw [erased found]].
  cbn in erased. injection erased as <-. rw found. cbn [Ast.Env.cst_quot trans_constant_body].
  rw h. apply eqb_refl.
Qed.

Lemma direct_eq_shape_complete (forward : direct_forward_translation) name :
  quot_eq_shape Σ.1 name -> direct_eq_shape declarations name = true.
Proof.
  unfold quot_eq_shape, direct_eq_shape. destruct name as [e|]; [|intros []].
  destruct (lookup_env Σ.1 e) as [[cd|md]|] eqn:look; [intros []| |intros []].
  intros [huniv [hnpars h]]. destruct (forward _ _ look) as [raw [erased found]].
  cbn in erased. unfold trans_minductive_body, trans_one_ind_body in erased.
  destruct md.(ind_bodies) as [|pb [|pb' rest]] eqn:hbodies; try (exact (False_ind _ h)).
  destruct h as [hsort [hctors [hdecls htypes]]].
  cbn in erased. destruct pb.(ind_kelim) as [kelim|]; cbn in erased; [|discriminate].
  injection erased as <-. rw found.
  cbn [Ast.Env.ind_universes Ast.Env.ind_npars Ast.Env.ind_bodies Ast.Env.ind_sort
    Ast.Env.ind_ctors Ast.Env.ind_indices Ast.Env.ind_params].
  have hpars : 0 < #|md.(ind_params)| := quot_eq_params_nonempty settings.(direct_complete_environment) e md look hnpars.
  rw (proj2 (PCUICEnvironment.quot_universesb_spec _ _) huniv) hnpars hsort eqb_refl.
  have hc : forall u, match map (trans_constructor_body e 1 #|md.(ind_params)| u) pb.(ind_ctors) with
    | [c] =>
      match c.(Ast.Env.cstr_args), c.(Ast.Env.cstr_indices) with
      | [], [i] => eqb i (Ast.tRel 0)
      | _, _ => false
      end
    | _ => false
    end = true.
  { intros u. move: hctors. destruct pb.(ind_ctors) as [|c [|c' cs]] => //.
    intros [hargs hidx]. cbn. rw hargs hidx. cbn.
    move: hpars. case: #|md.(ind_params)| => [|n] hp; [lia|cbn; apply eqb_refl]. }
  rw hc.
  unfold app_context in hdecls, htypes. unfold trans_local. rw -map_app.
  destruct (pb.(ind_indices) ++ md.(ind_params)) as [|p0 [|p1 [|p2 [|p3 rest]]]];
    cbn [map] in hdecls, htypes |- *; try discriminate.
  injection hdecls as hb0 hb1 hb2. injection htypes as ht0 ht1 ht2.
  cbn [TemplateBasicAst.decl_body TemplateBasicAst.decl_type trans_decl].
  rw hb0 hb1 hb2 ht0 ht1 ht2. cbn [option_map direct_no_body trans]. now rw !eqb_refl.
Qed.

Lemma direct_quot_names_complete (forward : direct_forward_translation) kn k :
  quot_names_kinds Σ.1 kn k -> direct_quot_names declarations Σ.1.(retroknowledge) kn k = true.
Proof.
  unfold quot_names_kinds, direct_quot_names. destruct k.
  - intros h. rw h. apply eqb_refl.
  - intros [h1 h2]. rw h1 (direct_quot_name_complete forward _ _ h2). now rw eqb_refl.
  - intros [h1 [h2 h3]].
    now rw (direct_quot_name_complete forward _ _ h1) (direct_quot_name_complete forward _ _ h2)
      (direct_eq_shape_complete forward _ h3).
  - intros [h1 h2].
    now rw (direct_quot_name_complete forward _ _ h1) (direct_quot_name_complete forward _ _ h2).
Qed.

Local Abbreviation lu := (Universe.make (LevelExpr.make (Level.lvar 0))).
Local Abbreviation lv := (Universe.make (LevelExpr.make (Level.lvar 1))).

Lemma direct_quot_sorts_complete k :
  wf_sort Σ sSProp -> wf_sort Σ (sType lu) -> (k = QuotLift -> wf_sort Σ (sType lv)) ->
  direct_quot_sorts valid_sort k = true.
Proof.
  intros h1 h2 h3. unfold direct_quot_sorts.
  rw (proj2 (settings.(direct_complete_sorts) _) h1) (proj2 (settings.(direct_complete_sorts) _) h2).
  destruct k; try reflexivity. now rw (proj2 (settings.(direct_complete_sorts) _) (h3 eq_refl)).
Qed.

Lemma direct_constant_declaration_complete (forward : direct_forward_translation) kn d
    (typed : on_constant_decl (lift_typing typing) Σ kn d) :
  direct_constant_view declarations valid_instance (trans_constant_body d) = trans_constant_body d /\
  exists s, direct_constant_declaration declarations universes valid_sort valid_instance guard
    Σ.1.(retroknowledge) kn (trans_constant_body d) ↦ Some s.
Proof.
  destruct typed as [[body [s [sorted [[unused rel]]]]] [quot]].
  destruct d as [ty bd univs rl qt]. cbn in body, sorted, rel, quot.
  unfold direct_constant_declaration. cbn [Ast.Env.cst_quot trans_constant_body].
  split.
  { unfold direct_constant_view, trans_constant_body. cbn.
    rw (direct_cast_view_typed_erasure settings sorted).
    destruct bd as [b|]; [|reflexivity]. cbn [option_map].
    now rw (direct_cast_view_typed_erasure settings body). }
  destruct qt as [k|]; cbn [cst_quot].
  - destruct quot as [hbody [huniv [hschema hnames]]]. cbn in hbody. subst bd.
    unfold quot_schema in hschema.
    destruct (Retroknowledge.retro_quot _) as [q|] eqn:hrq; [|discriminate].
    destruct (Retroknowledge.retro_quot_mk _) as [m|] eqn:hrm; [|discriminate].
    destruct (Retroknowledge.retro_eq _) as [e|] eqn:hre; [|discriminate].
    injection hschema as hschema. subst ty.
    exists (quot_sort q m e k). unfold direct_quot_declaration. rw hrq hrm hre.
    have checks : direct_quot_checks declarations valid_sort valid_instance Σ.1.(retroknowledge) kn k q m e
      (trans_constant_body {| cst_type := quot_type q m e k; cst_body := None; cst_universes := univs;
        cst_relevance := rl; cst_quot := Some k ; cst_height := 0 |}) = true.
    { unfold direct_quot_checks, trans_constant_body.
      cbn [Ast.Env.cst_type Ast.Env.cst_body Ast.Env.cst_universes Ast.Env.cst_relevance option_map direct_no_body].
      have wfΣ := settings.(direct_complete_environment).
      destruct (proj1 (andb_true_iff _ _) (typing_wf_universes wfΣ sorted)) as [wfu _].
      destruct (quot_schema_wf_sorts _ _ _ _ wfu) as [hsP [hsu hsv]].
      have typedQ := quot_schema_typed wfΣ q m e hrq hrm hre k kn hsP hsu hsv hnames.
      have hrel := sort_relevance_unique wfΣ settings.(direct_complete_injectivity) settings.(direct_complete_normalization) sorted typedQ.
      rw (proj2 (PCUICEnvironment.quot_universesb_spec _ _) huniv).
      rw -hrel rel eqb_refl.
      rw (direct_quot_sorts_complete _ hsP hsu hsv) (direct_quot_names_complete forward _ _ hnames).
      now rw (direct_cast_view_typed_erasure settings sorted) eqb_refl. }
    lazymatch goal with
    | |- context [direct_quot_checks ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j] =>
      have -> : direct_quot_checks a b c d e f g h i j = true by exact checks
    end.
    apply hasdef_ret.
  - destruct (direct_declaration_complete [] rl ty bd s (body, (s; (sorted, (box (conj eq_refl rel))))))
      as [r [checked same]].
    exists r. exact checked.
Qed.
(** The checked constant is read back exactly: the term directed check
    accepts it, so the Cumul fallback is not reached. *)
Lemma direct_constant_check_complete (forward : direct_forward_translation) kn d
    (typed : on_constant_decl (lift_typing typing) Σ kn d) :
  direct_constant_check declarations universes valid_sort valid_instance guard
    Σ.1.(retroknowledge) kn (trans_constant_body d) ↦ Some (trans_constant_body d).
Proof.
  destruct (direct_constant_declaration_complete forward kn d typed) as [view [s computed]].
  unfold direct_constant_check. eapply hasdef_bind; [exact computed|]. cbn beta iota.
  rw view. apply hasdef_ret.
Qed.
End Completeness.
