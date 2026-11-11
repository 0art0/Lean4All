(* Distributed under the terms of the MIT license. *)
(** Exportability of the checked environment: the backend's whnf of an
    exportable term is exportable, so a Cumul plan crosses exportable
    domains, and the eta elaboration of a fallback constant body is
    exportable.  Hence every environment related to an exportable input by
    [kernel_env_rel] is exportable (note 74). *)
From Stdlib Require Import List Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionCumul.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateKernelView TemplateDirectDeclarationCheck TemplateDirectEnvCheck TemplateKernelViewExport.
From MetaRocq.Export Require Import ExportJsonTerm ExportJsonEnv TemplateContract.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Pure operations *)

Lemma kx_decompose_app t :
  exportable t -> exportable (decompose_app t).1 && forallb exportable (decompose_app t).2.
Proof.
  destruct t; cbn; intros h; rtoProp; try (now rewrite h); try easy.
Qed.

Lemma kx_forallb_firstn n l : forallb exportable l -> forallb exportable (firstn n l).
Proof. induction l in n |- *; destruct n; cbn; rtoProp; intuition. Qed.

Lemma kx_forallb_skipn n l : forallb exportable l -> forallb exportable (skipn n l).
Proof. induction l in n |- *; destruct n; cbn; rtoProp; intuition. Qed.

Lemma kx_recursive_subst b ds :
  forallb (fun d => exportable d.(dtype) && exportable d.(dbody)) ds ->
  forallb exportable (template_recursive_subst b ds).
Proof.
  unfold template_recursive_subst. intros h. induction (List.length ds); cbn; [reflexivity|].
  rewrite IHn andb_true_r. now destruct b.
Qed.

Lemma kx_unfold b ds idx rarg body :
  forallb (fun d => exportable d.(dtype) && exportable d.(dbody)) ds ->
  template_unfold b ds idx = Some (rarg, body) -> exportable body.
Proof.
  unfold template_unfold. intros h. destruct (nth_error ds idx) eqn:e; cbn; [|discriminate].
  intros [= _ <-]. apply exportable_subst; [now apply kx_recursive_subst|].
  pose proof (nth_error_forallb e h) as hd. cbn in hd. now rtoProp.
Qed.

Lemma kx_context_values_outer ctx values args vs rest :
  exportable_ctx ctx -> forallb exportable values -> forallb exportable args ->
  template_context_values_outer ctx values args = Some (vs, rest) -> forallb exportable vs.
Proof.
  induction ctx as [|[na [b|] A] ctx ih] in values, args |- *; cbn.
  - intros _ hv _ [= <- _]. exact hv.
  - unfold exportable_cdecl. cbn. intros hc hv ha. rtoProp. apply ih; auto. cbn.
    rewrite hv andb_true_r. now apply exportable_subst.
  - unfold exportable_cdecl. cbn. intros hc hv ha. rtoProp.
    destruct args as [|a args]; [discriminate|]. cbn in ha. rtoProp. apply ih; cbn; rtoProp; auto.
Qed.

Lemma kx_context_values ctx args vs :
  exportable_ctx ctx -> forallb exportable args ->
  template_context_values ctx args = Some vs -> forallb exportable vs.
Proof.
  unfold template_context_values. intros hc ha.
  destruct (template_context_values_outer _ _ _) as [[values rest]|] eqn:e; cbn; [|discriminate].
  destruct rest; [|discriminate]. intros [= <-].
  eapply kx_context_values_outer; [| |exact ha|exact e]; [now rewrite kx_ctx_rev|reflexivity].
Qed.

Lemma kx_ctx_subst_instance u Γ :
  exportable_ctx Γ -> exportable_ctx (map_context (subst_instance u) Γ).
Proof. apply kx_ctx_map. apply exportable_subst_instance. Qed.

Lemma kx_context_names names ctx ctx' :
  exportable_ctx ctx -> template_context_names names ctx = Some ctx' -> exportable_ctx ctx'.
Proof.
  induction names as [|n names ih] in ctx, ctx' |- *; destruct ctx as [|d ctx]; cbn; try discriminate.
  - now intros _ [= <-].
  - move=> /andP [hd hc]. destruct (template_context_names names ctx) eqn:e; cbn; [|discriminate].
    intros [= <-]. apply/andP; split; [exact hd|exact (ih _ _ hc e)].
Qed.

Lemma kx_fields_context ind inst md cd params names fields :
  exportable_ctx md.(Env.ind_params) -> exportable_cbody cd -> forallb exportable params ->
  template_fields_context ind inst md cd params names = Some fields -> exportable_ctx fields.
Proof.
  unfold template_fields_context, template_parameter_values. intros hpars hcd hparams.
  destruct (template_context_values _ params) as [values|] eqn:ev; cbn; [|discriminate].
  pose proof (kx_context_values _ _ _ (kx_ctx_subst_instance inst _ hpars) hparams ev) as hv.
  apply kx_context_names. apply kx_subst_context; [exact hv|].
  apply kx_subst_context; [apply kx_inductive_subst|]. apply kx_ctx_subst_instance.
  unfold exportable_cbody in hcd. now rtoProp.
Qed.

Lemma kx_extended_subst ctx n : exportable_ctx ctx -> forallb exportable (template_extended_subst ctx n).
Proof.
  induction ctx as [|[na [b|] A] ctx ih] in n |- *; intros h; [reflexivity| |];
    move: h => /andP [hd hc]; cbn [template_extended_subst decl_body forallb].
  - move: hd => /andP [hb _]. cbn in hb. pose proof (ih n hc) as hs.
    apply/andP; split; [|exact hs]. apply exportable_subst; [exact hs|]. now apply exportable_lift.
  - exact (ih _ hc).
Qed.

Lemma kx_expand_lets ctx t : exportable_ctx ctx -> exportable t -> exportable (template_expand_lets ctx t).
Proof.
  intros hc ht. unfold template_expand_lets. apply exportable_subst; [now apply kx_extended_subst|].
  now apply exportable_lift.
Qed.

Lemma kx_make_projections ci p c names count ctx :
  forallb exportable p.(pparams) ->
  match p.(pinvert) with None => true | Some l => forallb exportable l end ->
  exportable c -> exportable_ctx ctx ->
  forallb exportable (template_make_projections ci p c names count ctx).
Proof.
  intros hpar hinv hc. induction ctx as [|[na [b|] A] ctx ih]; intros h; [reflexivity| |];
    move: h => /andP [hd hctx]; cbn [template_make_projections decl_body forallb].
  - exact (ih hctx).
  - move: hd => /andP [_ hA]. cbn in hA. pose proof (ih hctx) as hs.
    apply/andP; split; [|exact hs]. cbn [exportable forallb pparams preturn pinvert bbody].
    rewrite hpar hinv hc. cbn. rewrite ?andb_true_r.
    apply exportable_lift, exportable_subst; [exact hs|]. now apply kx_expand_lets.
Qed.

Lemma kx_template_inductive declarations ind md id :
  forallb (fun kd => exportable_decl kd.2) declarations ->
  template_inductive declarations ind = Some (md, id) ->
  exportable_ctx md.(Env.ind_params) /\ exportable_ibody id.
Proof.
  intros hall. unfold template_inductive.
  destruct (template_lookup declarations (inductive_mind ind)) as [[c|m]|] eqn:look; cbn; try discriminate.
  pose proof (kx_template_lookup _ _ _ hall look) as hm. cbn in hm. move/andP: hm => [hpars hbodies].
  destruct (nth_error (Env.ind_bodies m) (inductive_ind ind)) as [b|] eqn:eb; cbn; [|discriminate].
  intros [= <- <-]. split; [exact hpars|]. eapply nth_error_forallb; eassumption.
Qed.

(** ** Trees of recursive calls whose answers satisfy a postcondition *)

Section OStep.
Context {A : Type} {B : A -> Type} (P : forall x, B x -> Prop).

Fixpoint ostep {C} (o : orec A B C) (Q : C -> Prop) : Prop :=
  match o with
  | o_ret v => Q v
  | o_grd _ k => forall h, ostep (k h) Q
  | o_rec x k => forall v, P x v -> ostep (k v) Q
  end.

Lemma ostep_bind {C D} (o : orec A B C) (d : C -> orec A B D) Q :
  ostep o (fun c => ostep (d c) Q) -> ostep (orec_bind o d) Q.
Proof. induction o; cbn; auto. Qed.

Lemma ostep_any {C} (o : orec A B C) (Q : C -> Prop) : (forall c, Q c) -> ostep o Q.
Proof. intros h. induction o; cbn; auto. Qed.

Lemma ostep_mono {C} (o : orec A B C) (Q Q' : C -> Prop) :
  (forall c, Q c -> Q' c) -> ostep o Q -> ostep o Q'.
Proof. intros h. induction o; cbn; auto. Qed.

Lemma ostep_ind_step a (o : orec A B (B a)) :
  ostep o (P a) -> orec_ind_step a (fun _ => True) P o.
Proof. induction o; cbn; auto. Qed.
End OStep.

(** ** The head normal form of an exportable term is exportable *)

Definition whnf_post (q : template_request) : template_response q -> Prop :=
  match q with
  | request_whnf Γ t => fun r => exportable_ctx Γ -> exportable t -> exportable_oterm r
  | _ => fun _ => True
  end.

Definition split_whnf_post (q : template_split_request) : template_split_response q -> Prop :=
  match q with
  | split_local q => whnf_post q
  | _ => fun _ => True
  end.

Lemma ostep_import {X} (tree : orec template_request template_response X) Q :
  ostep whnf_post tree Q -> ostep split_whnf_post (template_split_import tree) Q.
Proof.
  induction tree as [x|R k ih|q k ih]; cbn; auto.
  destruct q; cbn; intros h v hv; apply ih, h; first [exact hv|exact I].
Qed.

Import TemplatePartial.

Section Whnf.
Context (Σ : Env.global_declarations) (universes : template_universe_comparison)
  (hΣ : forallb (fun kd => exportable_decl kd.2) Σ).

Local Ltac os := cbn [action_bind lift_option orec_bind ostep exportable_oterm call_whnf].

Lemma os_call Γ t (Q : option term -> Prop) :
  exportable_ctx Γ -> exportable t -> (forall r, exportable_oterm r -> Q r) ->
  ostep whnf_post (call_whnf Γ t) Q.
Proof. intros hΓ ht hQ. cbn. intros v hv. exact (hQ v (hv hΓ ht)). Qed.

Lemma os_bind_call {Y} Γ t (k : term -> action Y) Q :
  exportable_ctx Γ -> exportable t -> Q None ->
  (forall u, exportable u -> ostep whnf_post (k u) Q) ->
  ostep whnf_post (action_bind (call_whnf Γ t) k) Q.
Proof.
  intros hΓ ht hN hk. cbn. intros [u|] hv; cbn; [|exact hN]. exact (hk u (hv hΓ ht)).
Qed.

Lemma kx_quot_mk_spine t m3 : exportable t -> p_quot_mk_spine Σ t = Some m3 -> exportable m3.
Proof.
  unfold p_quot_mk_spine. intros ht. pose proof (kx_decompose_app t ht) as hd.
  destruct (decompose_app t) as [head margs]. cbn in hd. move/andP: hd => [_ hargs].
  destruct head as [| | | | | | | | |mk ui| | | | | | | | | |]; try discriminate.
  destruct margs as [|? [|? [|m [|]]]]; try discriminate.
  destruct (template_lookup Σ mk) as [[cb|]|]; try discriminate.
  destruct (Env.cst_quot cb) as [[]|]; try discriminate. intros [= <-]. cbn in hargs. now rtoProp.
Qed.

Lemma os_quot Γ f cb inst args matched :
  exportable_ctx Γ -> exportable f -> forallb exportable args ->
  ostep whnf_post (p_quot_step Σ Γ f cb inst args matched) exportable_oterm.
Proof.
  intros hΓ hf hargs. unfold p_quot_step.
  destruct (nth_error args matched) as [arg|] eqn:ea; os; [|now apply kx_mkApps].
  destruct (template_quot_relevance cb inst matched) as [[]|]; os; try easy; [|now apply kx_mkApps].
  apply os_bind_call; [exact hΓ|exact (nth_error_forallb ea hargs)|easy|]. intros arg' harg'.
  destruct (p_quot_mk_spine Σ arg') as [m3|] eqn:em; destruct (nth_error args 3) as [fn|] eqn:efn; os.
  2-4: apply kx_mkApps; [exact hf|]; rewrite forallb_app /=; rtoProp; repeat split;
    try apply kx_forallb_firstn; try apply kx_forallb_skipn; assumption.
  apply os_call; [exact hΓ| |easy]. apply kx_mkApps; [exact (nth_error_forallb efn hargs)|].
  cbn. rewrite (kx_quot_mk_spine _ _ harg' em). now apply kx_forallb_skipn.
Qed.

Lemma os_application Γ f args :
  exportable_ctx Γ -> exportable f -> forallb exportable args ->
  ostep whnf_post (p_application_step Σ universes Γ f args) exportable_oterm.
Proof.
  intros hΓ hf hargs. unfold p_application_step.
  destruct f as [ |  |  |  |  |  | na ty body |  |  | kn inst |  |  |  |  | mfix idx |  |  |  |  | ]; os; try now apply kx_mkApps.
  - destruct args as [|a rest]; os; [now apply kx_mkApps|]. cbn in hf, hargs. rtoProp.
    apply os_call; [exact hΓ| |easy]. apply kx_mkApps; [|assumption].
    apply exportable_subst; cbn; rtoProp; auto.
  - destruct (template_quot_registered universes kn); os; [|now apply kx_mkApps].
    destruct (template_lookup Σ kn) as [[cb|]|]; os; try now apply kx_mkApps.
    destruct (Env.cst_quot cb) as [[]|]; os; try now apply kx_mkApps.
    all: now apply os_quot.
  - destruct (template_unfold false mfix idx) as [[rarg body]|] eqn:eu; os; [|easy].
    pose proof (kx_unfold _ _ _ _ _ hf eu) as hbody.
    destruct (nth_error args rarg) as [arg|] eqn:ea; os; [|now apply kx_mkApps].
    destruct (template_fix_relevance mfix idx) as [[]|]; os; try easy; [|now apply kx_mkApps].
    apply os_bind_call; [exact hΓ|exact (nth_error_forallb ea hargs)|easy|]. intros arg' harg'.
    assert (hargs' : forallb exportable (firstn rarg args ++ arg' :: skipn (S rarg) args)).
    { rewrite forallb_app /=; rtoProp; repeat split;
        try apply kx_forallb_firstn; try apply kx_forallb_skipn; assumption. }
    destruct (decompose_app arg') as [head ?]. destruct head; os; try now apply kx_mkApps.
    apply os_call; [exact hΓ| |easy]. now apply kx_mkApps.
Qed.

Lemma os_projection Γ pr c' :
  exportable_ctx Γ -> exportable c' ->
  ostep whnf_post (p_projection_step Γ pr c') exportable_oterm.
Proof.
  intros hΓ hc. unfold p_projection_step. pose proof (kx_decompose_app c' hc) as hd.
  destruct (decompose_app c') as [head args]. cbn in hd. move/andP: hd => [hh hargs].
  destruct head as [ |  |  |  |  |  |  |  |  |  |  | ind k u |  |  |  | mfix idx |  |  |  | ]; os; try exact hc.
  - destruct (eqb ind (proj_ind pr)); os; [|easy].
    destruct (nth_error args _) as [field|] eqn:ef; os; [|easy].
    apply os_call; [exact hΓ|exact (nth_error_forallb ef hargs)|easy].
  - destruct (template_unfold true mfix idx) as [[? body]|] eqn:eu; os; [|easy].
    apply os_call; [exact hΓ| |easy]. cbn. apply kx_mkApps; [|exact hargs].
    exact (kx_unfold _ _ _ _ _ hh eu).
Qed.

Lemma kx_branch_application_fields ci md id p cd k names fields bt :
  template_branch_application ci md id p cd k names = Some (fields, bt) ->
  template_fields_context ci.(ci_ind) p.(puinst) md cd p.(pparams) names = Some fields.
Proof.
  unfold template_branch_application.
  destruct (template_fields_context _ _ _ _ _ _) eqn:e; cbn; [|discriminate].
  destruct (template_parameter_values _ _ _); cbn; [|discriminate].
  destruct (template_motive _ _ _ _); cbn; [|discriminate]. now intros [= <- _].
Qed.

Lemma os_case Γ ci p c brs :
  exportable_ctx Γ -> exportable (tCase ci p c brs) ->
  ostep whnf_post (p_case_step Σ universes call_whnf sort_of compare Γ ci p c brs) exportable_oterm.
Proof.
  intros hΓ ht. pose proof ht as ht'. cbn in ht'. move: ht' => /andP [/andP [/andP [/andP [hpar hret] hinv] hc] hbrs].
  unfold p_case_step.
  destruct (template_inductive Σ (ci_ind ci)) as [[md id]|] eqn:ei; os; [|easy].
  destruct (kx_template_inductive _ _ _ _ hΣ ei) as [hparams hid].
  destruct (Env.ind_relevance id).
  - apply os_bind_call; [exact hΓ|exact hc|easy|]. intros c' hc'.
    pose proof (kx_decompose_app c' hc') as hd.
    destruct (decompose_app c') as [head args]. cbn in hd. move/andP: hd => [_ hargs].
    destruct head; os; try (cbn; rtoProp; now repeat split).
    destruct (eqb ind (ci_ind ci)); os; [|easy].
    destruct (template_instance_compare universes _ _) as [[]|]; os; try easy.
    destruct (nth_error brs _) as [br|] eqn:ebr; os; [|easy].
    destruct (nth_error (Env.ind_ctors id) _) as [cd|] eqn:ecd; os; [|easy].
    destruct (template_fields_context _ _ _ _ _ _) as [fields|] eqn:ef; os; [|easy].
    destruct (template_context_values fields _) as [values|] eqn:ev; os; [|easy].
    apply os_call; [exact hΓ| |easy]. apply exportable_subst.
    + eapply kx_context_values; [|apply kx_forallb_skipn; exact hargs|exact ev].
      eapply kx_fields_context; [exact hparams| |exact hpar|exact ef].
      unfold exportable_ibody in hid. rtoProp. eapply nth_error_forallb; eassumption.
    + exact (nth_error_forallb ebr hbrs).
  - destruct (Env.ind_ctors id) as [|cd [|]] eqn:ectors; os; try exact ht.
    destruct brs as [|br [|]]; os; try exact ht.
    destruct (Env.ind_kelim id); os; try exact ht.
    destruct (pinvert p) as [indices|] eqn:einv; os; [|easy].
    destruct (template_motive_application _ _ _ _ _ _); os; [|easy].
    destruct (template_branch_application _ _ _ _ _ _ _) as [[fields branchType]|] eqn:eb; os; [|easy].
    apply ostep_bind. apply ostep_any. intros [guard|]; os; [|easy].
    destruct (_ && guard); os; [|exact ht].
    unfold p_singleton_finish.
    assert (hfields : exportable_ctx fields).
    { eapply kx_fields_context; [exact hparams| |exact hpar|exact (kx_branch_application_fields _ _ _ _ _ _ _ _ _ eb)].
      unfold exportable_ibody in hid. rtoProp. rewrite ectors in H1. cbn in H1. now rtoProp. }
    destruct (template_context_values fields _) as [values|] eqn:ev; os; [|easy].
    destruct (eqb_template_term _ _); os; [exact ht|].
    apply os_call; [exact hΓ| |easy]. apply exportable_subst.
    + eapply kx_context_values; [exact hfields| |exact ev]. rewrite forallb_rev.
      apply kx_make_projections; [exact hpar| |exact hc|exact hfields].
      rewrite einv. move: hinv. now rewrite ?einv.
    + cbn in hbrs. now rtoProp.
Qed.

Lemma os_whnf_step Γ t :
  exportable_ctx Γ -> exportable t ->
  ostep whnf_post (whnf_step Σ universes Γ t) exportable_oterm.
Proof.
  intros hΓ ht. unfold whnf_step. destruct t; os; try exact ht; cbn in ht; try rtoProp.
  - (* tRel *)
    case ed: (nth_error _ _) => [d|].
    2:{ os; reflexivity. }
    pose proof (nth_error_forallb ed hΓ) as hd. unfold exportable_cdecl in hd.
    destruct (decl_body d) as [body|]; os; [|easy]. cbn in hd. rtoProp.
    apply os_call; [exact hΓ| |easy]. now apply exportable_lift.
  - apply os_call; [exact hΓ|assumption|easy].
  - apply os_call; [exact hΓ| |easy]. apply exportable_subst; cbn; rtoProp; auto.
  - apply os_bind_call; [exact hΓ|assumption|easy|]. intros f' hf'.
    pose proof (kx_decompose_app f' hf') as hd.
    destruct (decompose_app f') as [head prefix]. cbn in hd. move/andP: hd => [hh hp].
    apply os_application; [exact hΓ|exact hh|]. now rewrite forallb_app hp.
  - case el: (template_lookup _ _) => [d|]; os; [|easy].
    pose proof (kx_template_lookup _ _ _ hΣ el) as hd.
    destruct d as [cb|]; os; [|easy]. cbn in hd. move/andP: hd => [_ hb].
    move: hb. case: (Env.cst_body cb) => [body|] hb; os; [|easy].
    apply os_call; [exact hΓ| |easy]. now apply exportable_subst_instance.
  - apply os_case; [exact hΓ|]. cbn. rtoProp. now repeat split.
  - apply os_bind_call; [exact hΓ|assumption|easy|]. intros c' hc'. now apply os_projection.
Qed.
End Whnf.

Section Backend.
Context (Σ : Env.global_declarations) (universes : template_universe_comparison)
  `{backend : template_split_backend Σ universes}
  (hΣ : forallb (fun kd => exportable_decl kd.2) Σ).

Lemma backend_whnf_funind :
  funind (@template_split_body Σ universes backend) (fun _ => True) split_whnf_post.
Proof.
  intros q _. apply ostep_ind_step.
  destruct q as [q| | ]; try (apply ostep_any; intros; exact I).
  destruct q as [Γ t| | | |]; try (apply ostep_any; intros; exact I).
  rewrite (@template_split_body_step Σ universes backend (split_local (request_whnf Γ t)) eq_refl).
  cbn [TemplateSplit.step TemplatePartial.step split_whnf_post whnf_post].
  apply ostep_import.
  destruct (exportable_ctx Γ && exportable t) eqn:e.
  - move/andP: e => [hΓ ht]. eapply ostep_mono; [|exact (os_whnf_step Σ universes hΣ Γ t hΓ ht)].
    intros c hc _ _. exact hc.
  - apply ostep_any. intros c hΓ ht. now rewrite hΓ ht in e.
Qed.

Lemma backend_whnf_exportable Γ t u :
  exportable_ctx Γ -> exportable t ->
  template_backend_run Σ universes (split_local (request_whnf Γ t)) ↦ u ->
  exportable_oterm u.
Proof.
  intros hΓ ht run.
  apply computational_pfix_graph_iff in run.
  exact (funind_graph _ _ _ _ _ backend_whnf_funind I run hΓ ht).
Qed.
End Backend.

Fixpoint plan_exportable (p : template_cumul_plan) : bool :=
  match p with
  | cumul_prod _ D p' => exportable D && plan_exportable p'
  | _ => true
  end.

Definition cplan_ok (r : option (option template_cumul_plan)) : Prop :=
  match r with Some (Some p) => plan_exportable p | _ => True end.

Definition cumul_pre (q : template_cumul_request) : bool :=
  exportable_ctx (cumul_context q) && exportable (cumul_right q).

Definition cumul_post (q : template_cumul_request) (r : template_cumul_response q) : Prop :=
  cumul_pre q -> cplan_ok r.

Lemma cumul_heads_prods_inv HB HA na D B' na' D' A' :
  template_cumul_heads HB HA = cumul_heads_prods na D B' na' D' A' ->
  HB = tProd na D B' /\ HA = tProd na' D' A'.
Proof.
  destruct HB; try discriminate; destruct HA; try discriminate; cbn.
  intros [= -> -> -> -> -> ->]. split; reflexivity.
Qed.

Lemma plan_exportable_prod_plan na D p :
  exportable D -> plan_exportable p -> plan_exportable (cumul_prod_plan na D p).
Proof. intros hD hp. destruct p; cbn; [reflexivity|rewrite hD; reflexivity|cbn in hp; rewrite hD hp; reflexivity]. Qed.

Section CumulBackend.
Context (Σ : Env.global_declarations) (universes : template_universe_comparison)
  `{backend : template_split_backend Σ universes}
  (hΣ : forallb (fun kd => exportable_decl kd.2) Σ).

Let run := direct_cumul_run Σ universes.

Lemma run_whnf_value Γ t h :
  exportable_ctx Γ -> exportable t ->
  exportable_oterm (value (run (split_local (request_whnf Γ t))) h).
Proof.
  intros hΓ ht. eapply backend_whnf_exportable; [exact hΣ|exact hΓ|exact ht|].
  apply computational_pfix_graph_iff. apply computational_pfix_graph.
Qed.

Local Opaque direct_cumul_run.

Lemma cumul_funind :
  funind (template_cumul_step universes run) (fun _ => True) cumul_post.
Proof.
  intros [Γ B A] _. apply ostep_ind_step.
  destruct (cumul_pre (cumul_types Γ B A)) eqn:epre.
  2:{ apply ostep_any. intros c hc. now rewrite hc in epre. }
  eapply ostep_mono with (Q := cplan_ok); [now intros c hc _|].
  unfold cumul_pre in epre; cbn [cumul_context cumul_left cumul_right] in epre.
  move/andP: epre => [hΓ hA].
  cbn [template_cumul_step]. apply ostep_bind. unfold o_lift. cbn [ostep]. intros h1.
  destruct (value _ h1) as [HB|]; cbn [ostep]; [|exact I].
  apply ostep_bind. cbn [ostep]. intros h2.
  pose proof (run_whnf_value Γ A h2 hΓ hA) as e2.
  destruct (value _ h2) as [HA|]; cbn [ostep]; [|exact I].
  cbn [exportable_oterm] in e2.
  destruct (template_cumul_heads HB HA) eqn:eh.
  - destruct (template_sort_compare universes b a) as [[]|]; cbn; try exact I; try reflexivity.
    destruct (template_sort_leq universes b a) as [[]|]; cbn; try exact I; reflexivity.
  - destruct (cumul_heads_prods_inv _ _ _ _ _ _ _ _ eh) as [-> ->].
    cbn [exportable] in e2. move/andP: e2 => [hD' hA'].
    destruct (eqb _ _); cbn [ostep]; [|exact I].
    apply ostep_bind. cbn [ostep]. intros h3.
    destruct (value _ h3) as [[]|]; cbn [ostep]; try exact I.
    intros v hv. cbn [ostep].
    destruct v as [[p|]|]; cbn; try exact I.
    apply plan_exportable_prod_plan; [exact hD'|].
    apply (hv). unfold cumul_pre; cbn [cumul_context cumul_left cumul_right].
    rewrite hA' andb_true_r. unfold exportable_ctx in hΓ |- *. cbn [forallb].
    rewrite hΓ andb_true_r. cbn. now rewrite hD'.
  - apply ostep_bind. cbn [ostep]. intros h3.
    destruct (value _ h3) as [[]|]; cbn; first [exact I|reflexivity].
Qed.

Lemma cumul_policy_funind :
  funind (template_cumul_policy_step universes run true) (fun _ => True) cumul_post.
Proof.
 intros [Γ B A] _. cbn [template_cumul_policy_step orec_bind o_lift orec_ind_step].
 intros h. destruct (value _ h) as [[]|]; cbn [orec_ind_step].
 - intros _. reflexivity.
 - exact (cumul_funind _ I).
 - exact (cumul_funind _ I).
Qed.

Lemma backend_conv_plan_exportable Γ B A p :
  exportable_ctx Γ -> exportable A ->
  direct_backend_cumul Σ universes Γ B A ↦ Some (Some p) ->
  plan_exportable p.
Proof.
  intros hΓ hA hrun. unfold direct_backend_cumul, template_cumul_policy_with in hrun.
  pose proof (proj2 (computational_pfix_graph_iff (template_cumul_policy_step universes run true)
    (cumul_types Γ B A) (Some (Some p))) hrun) as g.
  refine (funind_graph _ _ _ _ _ cumul_policy_funind I g _).
  unfold cumul_pre; cbn [cumul_context cumul_left cumul_right]. now rewrite hΓ hA.
Qed.
End CumulBackend.

Lemma exportable_conv_elaborate p t :
  plan_exportable p -> exportable t -> exportable (template_cumul_elaborate p t).
Proof.
  induction p as [| |na D p ih] in t |- *; cbn [template_cumul_elaborate plan_exportable]; auto.
  move/andP => [hD hp] ht. cbn [exportable]. rewrite hD. cbn [andb]. apply ih; [exact hp|].
  apply kx_mkApps; [now apply exportable_lift|reflexivity].
Qed.

(** ** The related declarations are exportable *)

Lemma kernel_constant_eta_exportable univs retro decls c c' :
  forallb (fun kd => exportable_decl kd.2) decls ->
  exportable_decl (Env.ConstantDecl c) ->
  kernel_constant_eta univs retro decls c c' ->
  exportable_decl (Env.ConstantDecl c').
Proof.
  intros hdecls hc (b & B & plan & _ & hb & hrun & ->).
  pose proof (completed_backend_exportable decls hdecls) as hbk.
  cbn in hc |- *. rewrite hb in hc. cbn in hc. move/andP: hc => [hty hbody].
  apply/andP; split.
  - now apply direct_cast_view_exportable.
  - cbn. apply exportable_conv_elaborate; [|now apply direct_cast_view_exportable].
    refine (backend_conv_plan_exportable decls _ hdecls [] B _ plan eq_refl _ hrun).
    now apply direct_cast_view_exportable.
Qed.

Lemma kernel_decls_rel_exportable univs retro raws ds :
  kernel_decls_rel univs retro raws ds ->
  forallb (fun kd => exportable_decl kd.2) raws ->
  forallb (fun kd => exportable_decl kd.2) ds.
Proof.
  induction 1 as [|kn raw d raws ds rel ih hd]; cbn; [easy|].
  move=> /andP [hraw hraws]. pose proof (ih hraws) as hds. rewrite hds andb_true_r.
  destruct hd as [->|(c & c' & -> & _ & heta & ->)].
  - destruct raw as [c|m]; cbn [kernel_decl_view].
    + destruct (TemplateDirectEnvCheck.direct_registered_tags _ _); [|exact hraw].
      now apply kernel_constant_view_exportable.
    + now apply kernel_inductive_view_exportable.
  - eapply kernel_constant_eta_exportable; eassumption.
Qed.

Theorem kernel_env_rel_exportable raw Σt :
  kernel_env_rel raw Σt -> exportable_env raw = true -> exportable_env Σt = true.
Proof. intros (_ & _ & rel). exact (kernel_decls_rel_exportable _ _ _ _ rel). Qed.
