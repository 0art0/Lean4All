From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** * The checker's view keeps an environment exportable

    [kernel_env_view_exportable]: if every term of the input is
    exportable (in the sense of the JSON format, [ExportJsonEnv]), so is
    every term of [kernel_env_view] of it, the environment the checker
    returns ([TemplateKernelView.check_template_kernel_environment_view]).

    The view rebuilds terms only from the input's terms and a few
    structural operations: [Ast.subst_instance], [TemplateSyntaxSharing.shared_lift], [TemplateSyntaxSharing.shared_subst]
    (through [Ast.mkApps], which keeps the application shape the format
    requires, [TemplateContract.exportable_mkApps]), the eta-expansion of
    an inductive type or constructor over its telescope, and the
    abstraction and naming of a block's own references.  The telescopes
    come from the signatures and declarations the view looks up, so the
    invariant carried through the declarations, newest first, is that
    every declaration already viewed is exportable ([backend_exportable],
    [staged_exportable]).

    This replaces, for the round trip, the typing-based argument of
    [TemplateExportSupport.wf_trans_global_env_supported], which needs an
    environment without registered primitive types; this one is purely
    syntactic and holds whatever the retroknowledge. *)
From Stdlib Require Import List Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck TemplateDirectCheckApplication
  TemplateDirectCheckEliminations TemplateDirectDeclarationCheck TemplateIndCheck TemplateDirectConstructorCheck
  TemplateConstructorReadback TemplateStaged TemplateDirectConversionModel
  TemplateDirectArityCheck TemplateDirectInductive TemplateKernelView TemplateExportSupport
  TemplateKernelViewErase.
From MetaRocq.Template Require Import Ast.
From MetaRocq.PCUIC Require PCUICAstUtils.
From MetaRocq.Export Require Import ExportJsonTerm ExportJsonEnv TemplateContract.
From Stdlib Require Import ssreflect ssrbool.
Import ListNotations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Set Default Goal Selector "!".

Local Ltac solve_all := PCUICAstUtils.solve_all.

(** ** Structural operations on terms *)

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Lemma kx_isApp_lift n k t : isApp (lift n k t) = isApp t.
Proof. now destruct t. Qed.

Lemma kx_isApp_subst_instance u t : isApp (Ast.subst_instance_constr u t) = isApp t.
Proof. now destruct t. Qed.

Lemma kx_forallb_map (g : term -> bool) (h : term -> term) l :
  All (fun t => g t -> g (h t)) l -> forallb g l -> forallb g (map h l).
Proof.
  induction 1 as [|t l ht _ ih]; [reflexivity|]. cbn [forallb map]. move=> /andP [e1 e2].
  now rw (ht e1) (ih e2).
Qed.

Lemma kx_branches_map (h : branch term -> branch term) brs :
  All (fun b => exportable b.(bbody) -> exportable (h b).(bbody)) brs ->
  forallb (fun b => exportable b.(bbody)) brs ->
  forallb (fun b => exportable b.(bbody)) (map h brs).
Proof.
  induction 1 as [|b brs hb _ ih]; [reflexivity|]. cbn [forallb map]. move=> /andP [e1 e2].
  now rw (hb e1) (ih e2).
Qed.

Lemma kx_defs_map (h : def term -> def term) mfix :
  All (fun d => exportable d.(dtype) && exportable d.(dbody) ->
    exportable (h d).(dtype) && exportable (h d).(dbody)) mfix ->
  forallb (fun d => exportable d.(dtype) && exportable d.(dbody)) mfix ->
  forallb (fun d => exportable d.(dtype) && exportable d.(dbody)) (map h mfix).
Proof.
  induction 1 as [|d ds hd _ ih]; [reflexivity|]. cbn [forallb map]. move=> /andP [e1 e2].
  now rw (hd e1) (ih e2).
Qed.

Lemma kx_pinvert_map (g : term -> term) (o : option (list term)) :
  option_default (All (fun t => exportable t -> exportable (g t))) o unit ->
  match o with None => true | Some l => forallb exportable l end ->
  match option_map (map g) o with None => true | Some l => forallb exportable l end.
Proof. destruct o as [l|]; cbn; [|easy]. apply kx_forallb_map. Qed.

(** The application case of the three operations: the head becomes [f'],
    an exportable term, and the arguments stay exportable. *)
Lemma kx_mkApps f args : exportable f -> forallb exportable args -> exportable (mkApps f args).
Proof.
  intros hf hargs. rw exportable_mkApps; [now apply exportable_app_shaped|]. now rw hf hargs.
Qed.

Ltac kx_case :=
  match goal with
  | X : Ast.tCasePredProp _ _ _ |- _ => destruct X as [hpar [hret hinv]]
  end.

Lemma exportable_lift n k t : exportable t -> exportable (lift n k t).
Proof.
  induction t in k |- * using template_term_ind; cbn [lift exportable]; intros h; rtoProp; try easy.
  all: try solve [repeat split; eauto].
  - rw kx_isApp_lift is_nil_map. repeat split; eauto.
    eapply kx_forallb_map; [|eassumption]. solve_all.
  - kx_case. cbn. repeat split; eauto.
    + eapply kx_forallb_map; [|eassumption]. solve_all.
    + apply kx_pinvert_map; [|assumption]. destruct (pinvert p); cbn in *; [solve_all|exact tt].
    + apply kx_branches_map; [|assumption]. solve_all.
  - apply kx_defs_map; [|assumption]. solve_all; cbn in *; rtoProp; try split; eauto.
  - apply kx_defs_map; [|assumption]. solve_all; cbn in *; rtoProp; try split; eauto.
Qed.

Lemma exportable_subst s k t :
  forallb exportable s -> exportable t -> exportable (subst s k t).
Proof.
  intros hs. induction t in k |- * using template_term_ind; cbn [subst exportable]; intros h; rtoProp;
    try easy.
  all: try solve [repeat split; eauto].
  - destruct (Nat.leb k n); [|reflexivity].
    destruct (nth_error s (n - k)) eqn:e; [|reflexivity].
    apply exportable_lift. exact (nth_error_forallb e hs).
  - apply kx_mkApps; [eauto|]. eapply kx_forallb_map; [|eassumption]. solve_all.
  - kx_case. cbn. repeat split; eauto.
    + eapply kx_forallb_map; [|eassumption]. solve_all.
    + apply kx_pinvert_map; [|assumption]. destruct (pinvert p); cbn in *; [solve_all|exact tt].
    + apply kx_branches_map; [|assumption]. solve_all.
  - apply kx_defs_map; [|assumption]. solve_all; cbn in *; rtoProp; try split; eauto.
  - apply kx_defs_map; [|assumption]. solve_all; cbn in *; rtoProp; try split; eauto.
Qed.

Lemma exportable_subst_instance u t : exportable t -> exportable t@[u].
Proof.
  change (exportable t -> exportable (Ast.subst_instance_constr u t)).
  induction t using template_term_ind; cbn [subst_instance subst_instance_constr exportable];
    intros h; rtoProp; try easy.
  all: try solve [repeat split; eauto].
  - rw kx_isApp_subst_instance is_nil_map. repeat split; eauto.
    eapply kx_forallb_map; [|eassumption]. solve_all.
  - kx_case. cbn. repeat split; eauto.
    + eapply kx_forallb_map; [|eassumption]. solve_all.
    + apply kx_pinvert_map; [|assumption]. destruct (pinvert p); cbn in *; [solve_all|exact tt].
    + apply kx_branches_map; [|assumption]. solve_all.
  - apply kx_defs_map; [|assumption]. solve_all; cbn in *; rtoProp; try split; eauto.
  - apply kx_defs_map; [|assumption]. solve_all; cbn in *; rtoProp; try split; eauto.
Qed.

(** ** Contexts *)

Lemma kx_ctx_map (g : term -> term) Γ :
  (forall t, exportable t -> exportable (g t)) ->
  exportable_ctx Γ -> exportable_ctx (map (map_decl g) Γ).
Proof.
  intros hg. unfold exportable_ctx. apply kv_forallb_map_gen.
  intros [na [b|] A]; unfold exportable_cdecl, map_decl; cbn;
    [move=> /andP [h1 h2]; now rw (hg _ h1) (hg _ h2)|apply hg].
Qed.

Lemma kx_ctx_app Γ Δ : exportable_ctx (Γ ++ Δ) = exportable_ctx Γ && exportable_ctx Δ.
Proof. apply forallb_app. Qed.

Lemma kx_ctx_rev Γ : exportable_ctx (List.rev Γ) = exportable_ctx Γ.
Proof. unfold exportable_ctx. now rw forallb_rev. Qed.

Lemma kx_subst_context s k Γ :
  forallb exportable s -> exportable_ctx Γ -> exportable_ctx (template_subst_context s k Γ).
Proof.
  intros hs. induction Γ as [|[na [b|] A] Γ ih]; cbn; [easy| |];
    unfold exportable_cdecl, map_decl; cbn; intros h; rtoProp; repeat split; auto;
    now apply exportable_subst.
Qed.

Lemma kx_abstract Γ t : exportable_ctx Γ -> exportable t -> exportable (template_abstract Γ t).
Proof.
  induction Γ as [|[na [b|] A] Γ ih] in t |- *; cbn; [easy| |];
    unfold exportable_cdecl; cbn; intros h ht; rtoProp; apply ih; auto; cbn; rtoProp; auto.
Qed.

Lemma kx_products Γ t : exportable_ctx Γ -> exportable t -> exportable (template_products Γ t).
Proof.
  induction Γ as [|[na [b|] A] Γ ih] in t |- *; cbn; [easy| |];
    unfold exportable_cdecl; cbn; intros h ht; rtoProp; apply ih; auto; cbn; rtoProp; auto.
Qed.

Lemma kx_context_arguments Γ k : forallb exportable (template_context_arguments Γ k).
Proof.
  induction Γ as [|d Γ ih] in k |- *; cbn; [reflexivity|].
  destruct (decl_body d); [apply ih|]. rw forallb_app ih. reflexivity.
Qed.

Lemma kx_eta_head Γ h :
  exportable_ctx Γ -> isApp h = false -> exportable h ->
  exportable (template_abstract Γ (mkApps h (template_context_arguments Γ 0))).
Proof.
  intros hΓ happ hh. apply kx_abstract; [exact hΓ|]. apply kx_mkApps; [exact hh|].
  apply kx_context_arguments.
Qed.

Lemma kx_inductive_subst ind inst md : forallb exportable (template_inductive_subst ind inst md).
Proof.
  unfold template_inductive_subst, mapi. rw forallb_rev.
  generalize 0. induction (ind_bodies md) as [|b bs ih]; intros n; cbn; [reflexivity|]. apply ih.
Qed.

(** ** The view of a term

    The signatures the view looks up have exportable telescopes, and so
    have the inductive blocks of the declarations it reads constructors
    from. *)

Definition signature_exportable (s : template_mutual_signature * template_inductive_signature) : bool :=
  exportable_ctx s.1.(signature_params) && exportable_ctx s.2.(signature_indices).

Definition backend_exportable declarations `{signatures : direct_signature_backend declarations} : Prop :=
  (forall ind s, direct_signature_lookup ind = Some s -> signature_exportable s) /\
  forallb (fun kd => exportable_decl kd.2) declarations.

Lemma kx_template_lookup declarations kn d :
  forallb (fun kd => exportable_decl kd.2) declarations ->
  template_lookup declarations kn = Some d -> exportable_decl d.
Proof.
  induction declarations as [|[name d'] ds ih]; cbn; [discriminate|].
  move=> /andP [h1 h2]. destruct (eqb name kn); [|now apply ih]. now intros [= <-].
Qed.

Lemma kx_template_constructor declarations ind k md cd :
  forallb (fun kd => exportable_decl kd.2) declarations ->
  template_constructor declarations ind k = Some (md, cd) ->
  exportable_ctx md.(Env.ind_params) /\ exportable_cbody cd.
Proof.
  intros hall. unfold template_constructor, template_inductive.
  destruct (template_lookup declarations (inductive_mind ind)) as [[c|m]|] eqn:look; cbn; try discriminate.
  pose proof (kx_template_lookup _ _ _ hall look) as hm. cbn in hm. move/andP: hm => [hpars hbodies].
  destruct (nth_error (Env.ind_bodies m) (inductive_ind ind)) as [b|] eqn:eb; cbn; [|discriminate].
  destruct (nth_error (Env.ind_ctors b) k) as [c|] eqn:ec; cbn; [|discriminate].
  intros [= <- <-]. split; [exact hpars|].
  pose proof (nth_error_forallb eb hbodies) as hb. unfold exportable_ibody in hb. rtoProp.
  eapply nth_error_forallb; eassumption.
Qed.

Section View.
Context (declarations : Ast.Env.global_declarations) `{signatures : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool) (hbackend : backend_exportable declarations).

Lemma kx_global_view raw : exportable raw -> exportable (direct_global_view declarations valid_instance raw).
Proof.
  intros hraw. unfold direct_global_view, direct_global_head.
  destruct raw; try exact hraw.
  - destruct (direct_signature_lookup ind) as [[md id]|] eqn:look; [|exact hraw].
    destruct valid_instance; [|exact hraw]. unfold direct_signature_head, direct_signature_context. cbn.
    pose proof (proj1 hbackend _ _ look) as hs. unfold signature_exportable in hs. cbn in hs.
    apply kx_eta_head; [|reflexivity|reflexivity].
    apply kx_ctx_map; [apply exportable_subst_instance|]. rw kx_ctx_app andb_comm. exact hs.
  - destruct (template_constructor declarations ind idx) as [[md cd]|] eqn:look; [|exact hraw].
    destruct valid_instance; [|exact hraw]. unfold direct_constructor_head, template_constructor_telescope. cbn.
    destruct (kx_template_constructor _ _ _ _ _ (proj2 hbackend) look) as [hpars hcd].
    unfold exportable_cbody in hcd. rtoProp.
    apply kx_eta_head; [|reflexivity|reflexivity].
    rw rev_involutive kx_ctx_app. apply/andP; split.
    + apply kx_subst_context; [apply kx_inductive_subst|].
      apply kx_ctx_map; [apply exportable_subst_instance|assumption].
    + apply kx_ctx_map; [apply exportable_subst_instance|assumption].
Qed.

Lemma kx_global_checked_view raw :
  exportable raw -> exportable (direct_global_checked_view declarations valid_instance raw).
Proof.
  intros hraw. unfold direct_global_checked_view. destruct direct_saturated; [exact hraw|].
  now apply kx_global_view.
Qed.

Local Abbreviation view := (direct_cast_view declarations valid_instance).

Theorem direct_cast_view_exportable t : exportable t -> exportable (view t).
Proof.
  induction t using template_term_ind; intros h; cbn [direct_cast_view];
    try solve [exact h|now apply kx_global_checked_view]; cbn [exportable] in h |- *; rtoProp; try easy.
  all: try solve [repeat split; eauto].
  - destruct (isApp t) eqn:happ; [discriminate|].
    destruct args as [|a args]; [discriminate|].
    apply kx_mkApps.
    + destruct direct_saturated; eauto.
    + eapply kx_forallb_map; [|eassumption]. solve_all.
  - kx_case. cbn. repeat split; eauto.
    + eapply kx_forallb_map; [|eassumption]. solve_all.
    + apply kx_pinvert_map; [|assumption]. destruct (pinvert p); cbn in *; [solve_all|exact tt].
    + apply kx_branches_map; [|assumption]. solve_all.
  - apply kx_defs_map; [|assumption]. solve_all; cbn in *; rtoProp; try split; eauto.
  - apply kx_defs_map; [|assumption]. solve_all; cbn in *; rtoProp; try split; eauto.
Qed.

Lemma direct_context_view_exportable Γ :
  exportable_ctx Γ -> exportable_ctx (direct_context_view declarations valid_instance Γ).
Proof. apply kx_ctx_map, direct_cast_view_exportable. Qed.
End View.

(** ** The backends of the view *)

Definition staged_decl_exportable (d : template_staged_decl) : bool :=
  match d with
  | template_completed d => exportable_decl d
  | template_pending s => exportable_ctx s.(signature_params) &&
      forallb (fun b => exportable_ctx b.(signature_indices)) s.(signature_bodies)
  end.

Definition staged_exportable (ds : template_staged_declarations) : bool :=
  forallb (fun kd => staged_decl_exportable kd.2) (staged_entries ds).

Lemma kx_forallb_filter {A} (p q : A -> bool) l : forallb p l -> forallb p (filter q l).
Proof.
  induction l as [|a l ih]; cbn; [easy|]. move=> /andP [h1 h2].
  destruct (q a); cbn; rw ?h1; now apply ih.
Qed.

Lemma kx_staged_completed_view ds :
  staged_exportable ds -> forallb (fun kd => exportable_decl kd.2) (staged_completed_view ds).
Proof.
  unfold staged_exportable, staged_completed_view, template_equal_completed_view.
  generalize (staged_entries ds) as entries. clear ds. intro ds.
  induction ds as [|[kn [d|s]] ds ih]; cbn; [easy| |]; move=> /andP [h1 h2].
  - rw h1. now apply ih.
  - apply kx_forallb_filter. now apply ih.
Qed.

Lemma kx_staged_lookup ds kn d : staged_exportable ds -> staged_lookup ds kn = Some d -> staged_decl_exportable d.
Proof.
  unfold staged_exportable. rw staged_lookup_exact.
  generalize (staged_entries ds) as entries. clear ds. intro ds.
  induction ds as [|[name d'] ds ih]; cbn; [discriminate|].
  move=> /andP [h1 h2]. destruct (eqb kn name); [|now apply ih]. now intros [= <-].
Qed.

Lemma kx_staged_signature ds ind s :
  staged_exportable ds -> staged_signature ds ind = Some s -> signature_exportable s.
Proof.
  intros hds. rw staged_signature_exact. unfold staged_signature_reference.
  destruct (staged_lookup ds (inductive_mind ind)) as [d|] eqn:look; [|discriminate].
  pose proof (kx_staged_lookup _ _ _ hds look) as hd.
  assert (hsig : forall m, match d with
      | template_pending s => Some s
      | template_completed (Ast.Env.InductiveDecl d) => Some (completed_mutual_signature d)
      | _ => None end = Some m ->
      exportable_ctx m.(signature_params) &&
      forallb (fun b => exportable_ctx b.(signature_indices)) m.(signature_bodies)).
  { intros m. destruct d as [[c|md]|s']; cbn in hd |- *; try discriminate; intros [= <-]; [|exact hd].
    move/andP: hd => [hpars hbodies]. apply/andP; split; [exact hpars|]. cbn. rw forallb_map.
    eapply forallb_impl; [|exact hbodies]. intros b _ hb. unfold exportable_ibody in hb. now rtoProp. }
  destruct (match d with
      | template_pending s => Some s
      | template_completed (Ast.Env.InductiveDecl d) => Some (completed_mutual_signature d)
      | _ => None end) as [m|]; [|discriminate].
  move/andP: (hsig m eq_refl) => [hpars hbodies].
  destruct (nth_error (signature_bodies m) (inductive_ind ind)) as [b|] eqn:eb; cbn; [|discriminate].
  intros [= <-]. unfold signature_exportable. cbn. rw hpars. exact (nth_error_forallb eb hbodies).
Qed.

Lemma staged_backend_exportable ds :
  staged_exportable ds -> @backend_exportable (staged_completed_view ds) (staged_direct_signatures ds).
Proof.
  intros hds. split; [|now apply kx_staged_completed_view].
  intros ind s look. exact (kx_staged_signature ds ind s hds look).
Qed.

Lemma kx_stage_completed decls :
  forallb (fun kd => exportable_decl kd.2) decls -> staged_exportable (stage_completed decls).
Proof.
  unfold staged_exportable, stage_completed. cbn [staged_entries]. unfold stage_completed_reference.
  rw forallb_map. now cbn.
Qed.

Lemma completed_backend_exportable decls :
  forallb (fun kd => exportable_decl kd.2) decls ->
  @backend_exportable decls (completed_direct_signatures decls).
Proof.
  intros hdecls. split; [|exact hdecls].
  intros ind s look. rw completed_direct_signature_lookup in look.
  exact (kx_staged_signature _ ind s (kx_stage_completed _ hdecls) look).
Qed.

(** ** Declarations *)

Lemma kernel_constant_view_exportable univs decls c :
  forallb (fun kd => exportable_decl kd.2) decls ->
  exportable_decl (Ast.Env.ConstantDecl c) ->
  exportable_decl (Ast.Env.ConstantDecl (kernel_constant_view univs decls c)).
Proof.
  intros hdecls. pose proof (completed_backend_exportable decls hdecls) as hb.
  cbn. move=> /andP [hty hbody]. apply/andP; split.
  - now apply direct_cast_view_exportable.
  - destruct (Env.cst_body c); cbn in *; [|reflexivity]. now apply direct_cast_view_exportable.
Qed.

Lemma kx_abstract_constructor_exportable kn ninds npars u c :
  exportable_cbody c -> exportable_cbody (direct_abstract_constructor kn ninds npars u c).
Proof.
  unfold exportable_cbody, direct_abstract_constructor. cbn. intros h. rtoProp. repeat split.
  - now apply exportable_ctx_abstract.
  - rw forallb_map. eapply forallb_impl; [|eassumption]. intros. now apply abstract_inductive_block_supported.
  - now apply abstract_inductive_block_supported.
Qed.

Lemma kx_named_constructor_exportable ds vi c :
  staged_exportable ds -> exportable_cbody c -> exportable_cbody (kernel_named_constructor_view ds vi c).
Proof.
  intros hds. pose proof (staged_backend_exportable ds hds) as hb.
  unfold exportable_cbody, kernel_named_constructor_view, template_direct_staged_view. cbn. intros h.
  rtoProp. repeat split.
  - now apply direct_context_view_exportable.
  - rw forallb_map. eapply forallb_impl; [|eassumption]. intros. now apply direct_cast_view_exportable.
  - now apply direct_cast_view_exportable.
Qed.

Lemma kernel_constructor_view_exportable ds vi kn ninds npars u c :
  staged_exportable ds -> exportable_cbody c ->
  exportable_cbody (kernel_constructor_view ds vi kn ninds npars u c).
Proof.
  intros hds hc. apply kx_abstract_constructor_exportable, kx_named_constructor_exportable; [exact hds|].
  now apply kv_name_constructor_exportable.
Qed.

Lemma kernel_projection_metadata_exportable view kn N i u P params indices finite ctors raw :
  (forall t, exportable t -> exportable (view t)) ->
  forallb (fun p => exportable p.(Env.proj_type)) raw.(Env.ind_projs) ->
  forallb (fun p => exportable p.(Env.proj_type))
    (direct_projection_metadata view kn N i u P params indices finite ctors raw).(Env.ind_projs).
Proof.
  intros hview hraw. unfold direct_projection_metadata.
  destruct (direct_projections kn i P params indices (Some raw.(Env.ind_kelim)) finite
    (map (direct_name_constructor kn N #|params| u) ctors) raw.(Env.ind_projs)); [exact hraw|].
  change (forallb (fun p => exportable p.(Env.proj_type))
    (map (direct_projection_view view) raw.(Env.ind_projs))).
  rw forallb_map. eapply forallb_impl; [|exact hraw].
  intros p _ hp. cbn. now apply hview.
Qed.

Lemma kernel_bodies_view_exportable ds vi kn ninds npars u params count finite i sigs raws :
  staged_exportable ds ->
  forallb (fun s => exportable_ctx s.(signature_indices) && exportable s.(signature_type)) sigs ->
  forallb exportable_ibody raws ->
  forallb exportable_ibody (kernel_bodies_view ds vi kn ninds npars u params count finite i sigs raws).
Proof.
  intros hds. induction sigs as [|s sigs ih] in i, raws |- *; cbn; [easy|].
  move=> /andP [/andP [hidx hty] hsigs].
  destruct raws as [|r raws]; cbn; [easy|]. move=> /andP [hr hraws].
  rw ih // andb_true_r. unfold exportable_ibody, kernel_body_view in *. cbn.
  rtoProp. repeat split; [exact hidx|exact hty| |].
  - rw forallb_map. eapply forallb_impl; [|eassumption]. intros.
    now apply kernel_constructor_view_exportable.
  - eapply kernel_projection_metadata_exportable; [|eassumption].
    intros t ht. unfold template_direct_staged_view.
    exact (direct_cast_view_exportable _ _ (staged_backend_exportable ds hds) t ht).
Qed.

Lemma kernel_inductive_view_exportable univs decls kn m :
  forallb (fun kd => exportable_decl kd.2) decls ->
  exportable_decl (Ast.Env.InductiveDecl m) ->
  exportable_decl (Ast.Env.InductiveDecl (kernel_inductive_view univs decls kn m)).
Proof.
  intros hdecls. pose proof (completed_backend_exportable decls hdecls) as hb.
  cbn. move=> /andP [hpars hbodies].
  unfold kernel_inductive_view, direct_finished_block, kernel_signature_view, direct_arity_block. cbn.
  set (vi := kernel_instanceb _ _).
  set (params := direct_context_view decls vi (Env.ind_params m)).
  assert (hparams : exportable_ctx params) by now apply direct_context_view_exportable.
  apply/andP; split; [exact hparams|].
  assert (hidx : forall b, exportable_ibody b ->
    exportable_ctx (direct_context_view decls vi (Env.ind_indices b))).
  { intros b hib. unfold exportable_ibody in hib. rtoProp. now apply direct_context_view_exportable. }
  apply kernel_bodies_view_exportable; [|..|exact hbodies].
  - unfold stage_arities. cbn. apply/andP; split; [|now apply kx_stage_completed].
    apply/andP; split; [exact hparams|]. rw forallb_map. eapply forallb_impl; [|exact hbodies]. intros b _ hib.
    cbn. now apply hidx.
  - rw forallb_map. eapply forallb_impl; [|exact hbodies]. intros b _ hib. cbn.
    apply/andP; split; [now apply hidx|]. apply kx_products; [exact hparams|]. apply kx_products; [now apply hidx|reflexivity].
Qed.

Lemma kernel_decls_view_exportable univs retro decls :
  forallb (fun kd => exportable_decl kd.2) decls ->
  forallb (fun kd => exportable_decl kd.2) (kernel_decls_view univs retro decls).
Proof.
  induction decls as [|[kn d] decls ih]; cbn; [easy|]. move=> /andP [hd hdecls].
  pose proof (ih hdecls) as hview. rw hview andb_true_r.
  destruct d as [c|m]; cbn [kernel_decl_view].
  - (* a registered primitive type is kept as it is *)
    destruct (TemplateDirectEnvCheck.direct_registered_tags _ _); [|exact hd].
    now apply kernel_constant_view_exportable.
  - now apply kernel_inductive_view_exportable.
Qed.

Theorem kernel_env_view_exportable Σ :
  exportable_env Σ = true -> exportable_env (kernel_env_view Σ) = true.
Proof. apply kernel_decls_view_exportable. Qed.
