(* Distributed under the terms of the MIT license. *)
(** * The checked environment against the view of its input

    The checker returns an environment related to its input by
    [kernel_env_rel] (note 74): each declaration is the view of the input
    declaration, or, at an unregistered constant the term directed check
    rejects, the input constant with its body elaborated by a Cumul plan
    (note 69).  The view depends on the older declarations only through
    their inductive blocks ([kernel_decl_view_same]), which the fallback
    leaves unchanged.  Hence the checked environment is the view of its
    input but for the bodies of fallback constants, each an eta expansion
    ([template_eta_expansion]) of the viewed body
    ([kernel_env_rel_view]); the normal forms are related the same way
    ([norm_template_body_rel]). *)
From Stdlib Require Import List Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionCumul TemplateKernelView TemplateDirectDeclarationCheck TemplateDirectEnvCheck TemplateStaged TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations TemplateKernelViewExport TemplateExportSupport.
From MetaRocq.PCUIC Require PCUICAstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateDirectInductive.
Import ListNotations.
Ltac solve_all := PCUICAstUtils.solve_all.
Set Default Goal Selector "!".

Definition ind_of (o : option Env.global_decl) : option Env.mutual_inductive_body :=
  match o with Some (Env.InductiveDecl m) => Some m | _ => None end.

Definition same_inductives (ds ds' : Env.global_declarations) : Prop :=
  forall kn, ind_of (template_lookup ds kn) = ind_of (template_lookup ds' kn).

Lemma same_template_inductive ds ds' ind :
  same_inductives ds ds' -> template_inductive ds ind = template_inductive ds' ind.
Proof.
  intros h. specialize (h ind.(inductive_mind)). unfold template_inductive.
  destruct (template_lookup ds _) as [[c|m]|], (template_lookup ds' _) as [[c'|m']|];
    cbn in h |- *; try discriminate; try reflexivity. now injection h as ->.
Qed.

Lemma same_template_constructor ds ds' ind k :
  same_inductives ds ds' -> template_constructor ds ind k = template_constructor ds' ind k.
Proof. intros h. unfold template_constructor. now rewrite (same_template_inductive ds ds' ind h). Qed.

Section CastExt.
Context (d1 d2 : Env.global_declarations) (s1 : direct_signature_backend d1) (s2 : direct_signature_backend d2)
  (vi : universes_decl -> Instance.t -> bool)
  (hs : forall ind, @direct_signature_lookup d1 s1 ind = @direct_signature_lookup d2 s2 ind)
  (hc : forall ind k, template_constructor d1 ind k = template_constructor d2 ind k).

Lemma direct_saturated_ext f n : @direct_saturated d1 s1 f n = @direct_saturated d2 s2 f n.
Proof. destruct f; cbn; try reflexivity; [now rewrite hs|now rewrite hc]. Qed.

Lemma direct_global_checked_view_ext t :
  @direct_global_checked_view d1 s1 vi t = @direct_global_checked_view d2 s2 vi t.
Proof.
  unfold direct_global_checked_view. rewrite direct_saturated_ext.
  destruct direct_saturated; [reflexivity|]. unfold direct_global_view, direct_global_head.
  destruct t; try reflexivity; [now rewrite hs|now rewrite hc].
Qed.

Lemma direct_cast_view_ext t : @direct_cast_view d1 s1 vi t = @direct_cast_view d2 s2 vi t.
Proof.
  induction t using template_term_ind; cbn [direct_cast_view];
    try solve [reflexivity|apply direct_global_checked_view_ext|congruence].
  - destruct isApp; [reflexivity|]. destruct args; [reflexivity|].
    rewrite direct_saturated_ext. destruct direct_saturated.
    + f_equal. apply All_map_eq. solve_all.
    + f_equal; [assumption|]. apply All_map_eq. solve_all.
  - destruct X as (hpar & hret & hinv). f_equal.
    + destruct p as [par u ctx ret inv]; unfold map_predicate; cbn in *. f_equal.
      * apply All_map_eq. solve_all.
      * assumption.
      * destruct inv as [l|]; cbn in *; [|reflexivity]. f_equal. try (apply All_map_eq; solve_all).
    + assumption.
    + apply All_map_eq. solve_all; destruct x; unfold map_branch; cbn in *; f_equal; assumption.
  - f_equal. apply All_map_eq. solve_all; destruct x; unfold TemplateBasicAst.map_def; cbn in *; f_equal; assumption.
  - f_equal. apply All_map_eq. solve_all; destruct x; unfold TemplateBasicAst.map_def; cbn in *; f_equal; assumption.
  - f_equal; auto. apply All_map_eq. solve_all.
Qed.

Lemma direct_context_view_ext Γ :
  @direct_context_view d1 s1 vi Γ = @direct_context_view d2 s2 vi Γ.
Proof.
  unfold direct_context_view. apply map_ext. intros [na [b|] T]; unfold TemplateBasicAst.map_decl; cbn;
    now rewrite !direct_cast_view_ext.
Qed.
End CastExt.

Lemma completed_signatures_same ds ds' ind : same_inductives ds ds' ->
  @direct_signature_lookup ds (completed_direct_signatures ds) ind =
  @direct_signature_lookup ds' (completed_direct_signatures ds') ind.
Proof. intros h. cbn. now rewrite (same_template_inductive ds ds' ind h). Qed.

Lemma completed_cast_view_same ds ds' vi t : same_inductives ds ds' ->
  @direct_cast_view ds (completed_direct_signatures ds) vi t =
  @direct_cast_view ds' (completed_direct_signatures ds') vi t.
Proof.
  intros h. apply direct_cast_view_ext.
  - intros ind. now apply completed_signatures_same.
  - intros ind k. now apply same_template_constructor.
Qed.

Lemma completed_context_view_same ds ds' vi Γ : same_inductives ds ds' ->
  @direct_context_view ds (completed_direct_signatures ds) vi Γ =
  @direct_context_view ds' (completed_direct_signatures ds') vi Γ.
Proof.
  intros h. apply direct_context_view_ext.
  - intros ind. now apply completed_signatures_same.
  - intros ind k. now apply same_template_constructor.
Qed.

Lemma kernel_constant_view_same univs ds ds' c : same_inductives ds ds' ->
  kernel_constant_view univs ds c = kernel_constant_view univs ds' c.
Proof.
  intros h. unfold kernel_constant_view, direct_constant_view.
  rewrite (completed_cast_view_same ds ds' _ _ h).
  destruct (Env.cst_body c); cbn; [|reflexivity]. now rewrite (completed_cast_view_same ds ds' _ _ h).
Qed.

Lemma same_inductives_filter kn ds ds' : same_inductives ds ds' ->
  same_inductives (filter (fun kd => negb (eqb kn kd.1)) ds) (filter (fun kd => negb (eqb kn kd.1)) ds').
Proof. intros h k. rewrite !template_lookup_remove_name. destruct eqb; [reflexivity|apply h]. Qed.

Lemma stage_arities_view ds kn s :
  staged_completed_view (stage_arities ds kn s) = filter (fun kd => negb (eqb kn kd.1)) ds.
Proof. unfold stage_arities. cbn [staged_completed_view]. now rewrite staged_completed_view_completed. Qed.

Lemma stage_arities_signature_same ds ds' kn s ind : same_inductives ds ds' ->
  staged_signature (stage_arities ds kn s) ind = staged_signature (stage_arities ds' kn s) ind.
Proof.
  intros h. unfold stage_arities, staged_signature. cbn [staged_lookup].
  destruct eqb; [reflexivity|]. rewrite !staged_lookup_completed.
  specialize (h ind.(inductive_mind)).
  destruct (template_lookup ds _) as [[c|m]|], (template_lookup ds' _) as [[c'|m']|];
    cbn in h |- *; try discriminate; try reflexivity. now injection h as ->.
Qed.

Section StagedExt.
Context (S1 S2 : template_staged_declarations)
  (hs : forall ind, staged_signature S1 ind = staged_signature S2 ind)
  (hc : forall ind k, template_constructor (staged_completed_view S1) ind k =
    template_constructor (staged_completed_view S2) ind k).

Lemma staged_view_same vi t : template_direct_staged_view S1 vi t = template_direct_staged_view S2 vi t.
Proof. unfold template_direct_staged_view. now apply direct_cast_view_ext. Qed.

Lemma kernel_bodies_view_same vi kn ninds npars u params count finite i sigs raws :
  kernel_bodies_view S1 vi kn ninds npars u params count finite i sigs raws =
  kernel_bodies_view S2 vi kn ninds npars u params count finite i sigs raws.
Proof.
  induction sigs as [|s sigs ih] in i, raws |- *; destruct raws as [|r raws]; cbn; try reflexivity.
  rewrite ih. f_equal. unfold kernel_body_view.
  assert (hctors : map (kernel_constructor_view S1 vi kn ninds npars u) r.(Ast.Env.ind_ctors) =
    map (kernel_constructor_view S2 vi kn ninds npars u) r.(Ast.Env.ind_ctors)).
  { apply map_ext. intros c.
    unfold kernel_constructor_view, kernel_named_constructor_view. f_equal. f_equal.
    - apply direct_context_view_ext; assumption.
    - apply map_ext. intros; apply staged_view_same.
    - apply staged_view_same. }
  rewrite hctors. f_equal. unfold direct_projection_metadata.
  destruct direct_projections; [reflexivity|].
  erewrite (map_ext (direct_projection_view (template_direct_staged_view S1 vi))); [reflexivity|].
  intros p. unfold direct_projection_view. now rewrite staged_view_same.
Qed.
End StagedExt.

Lemma kernel_inductive_view_same univs ds ds' kn m : same_inductives ds ds' ->
  kernel_inductive_view univs ds kn m = kernel_inductive_view univs ds' kn m.
Proof.
  intros h. unfold kernel_inductive_view, kernel_signature_view.
  rewrite (completed_context_view_same ds ds' _ _ h).
  erewrite map_ext; [|intros b; now rewrite (completed_context_view_same ds ds' _ _ h)].
  f_equal. apply kernel_bodies_view_same.
  - intros ind. now apply stage_arities_signature_same.
  - intros ind k. rewrite !stage_arities_view. now apply same_template_constructor, same_inductives_filter.
Qed.

Lemma kernel_decl_view_same univs retro ds ds' kn d : same_inductives ds ds' ->
  kernel_decl_view univs retro ds kn d = kernel_decl_view univs retro ds' kn d.
Proof.
  intros h. destruct d as [c|m]; cbn [kernel_decl_view].
  - destruct direct_registered_tags; [|reflexivity]. now rewrite (kernel_constant_view_same univs ds ds' c h).
  - now rewrite (kernel_inductive_view_same univs ds ds' kn m h).
Qed.

(** ** The checked environment against the view *)

Definition cst_with_body (c : Env.constant_body) b : Env.constant_body :=
  {| Env.cst_type := c.(Env.cst_type); Env.cst_body := Some b;
     Env.cst_universes := c.(Env.cst_universes); Env.cst_relevance := c.(Env.cst_relevance);
     Env.cst_quot := c.(Env.cst_quot) ; Env.cst_height := c.(Env.cst_height) |}.

Definition decl_body_rel (R : term -> term -> Prop) (d d' : Env.global_decl) : Prop :=
  d = d' \/ exists c b b', d = Env.ConstantDecl c /\ c.(Env.cst_body) = Some b /\ R b b' /\
    d' = Env.ConstantDecl (cst_with_body c b').

Definition decls_body_rel R : Env.global_declarations -> Env.global_declarations -> Prop :=
  Forall2 (fun kd kd' => kd.1 = kd'.1 /\ decl_body_rel R kd.2 kd'.2).

Definition env_body_rel R (Σ Σ' : Env.global_env) : Prop :=
  Σ'.(Env.universes) = Σ.(Env.universes) /\ Σ'.(Env.retroknowledge) = Σ.(Env.retroknowledge) /\
  decls_body_rel R Σ.(Env.declarations) Σ'.(Env.declarations).

Definition eta_rel b b' : Prop := inhabited (template_eta_expansion b b').

Lemma decls_body_rel_same R ds ds' : decls_body_rel R ds ds' -> same_inductives ds ds'.
Proof.
  induction 1 as [|[k d] [k' d'] ds ds' [ek hd] _ ih]; intros kn; cbn [template_lookup]; [reflexivity|].
  cbn in ek. subst k'. destruct eqb; [|apply ih].
  cbn [fst snd] in hd. destruct hd as [<-|(c & b & b' & -> & _ & _ & ->)]; reflexivity.
Qed.

Lemma kernel_decls_rel_view univs retro raws ds :
  kernel_decls_rel univs retro raws ds -> decls_body_rel eta_rel (kernel_decls_view univs retro raws) ds.
Proof.
  induction 1 as [|kn raw d raws ds rel ih hd]; cbn [kernel_decls_view]; constructor; [|exact ih].
  split; [reflexivity|]. cbn [snd].
  pose proof (decls_body_rel_same _ _ _ ih) as same.
  rewrite (kernel_decl_view_same univs retro _ _ kn raw same).
  destruct hd as [->|(c & c' & -> & tags & (b & B & plan & _ & hb & _ & ->) & ->)]; [now left|].
  right. cbn [kernel_decl_view]. rewrite tags.
  eexists _, _, _. split; [reflexivity|]. split; [unfold kernel_constant_view, direct_constant_view; cbn; now rewrite hb|].
  split; [constructor; apply template_cumul_elaborate_expansion|reflexivity].
Qed.

Theorem kernel_env_rel_view raw Σt : kernel_env_rel raw Σt -> env_body_rel eta_rel (kernel_env_view raw) Σt.
Proof.
  intros (eu & er & rel). split; [exact eu|split; [exact er|]]. exact (kernel_decls_rel_view _ _ _ _ rel).
Qed.

(** The relation the normal forms of related environments are in. *)
Definition norm_rel (R : term -> term -> Prop) x y : Prop :=
  exists e e', R e e' /\ TemplateContract.norm_term e = x /\ TemplateContract.norm_term e' = y.

Lemma norm_template_body_rel R Σ Σ' : env_body_rel R Σ Σ' ->
  env_body_rel (norm_rel R) (TemplateContract.norm_template Σ) (TemplateContract.norm_template Σ').
Proof.
  intros (eu & er & rel). split; [cbn; now rewrite eu|split; [cbn; exact er|]].
  cbn [TemplateContract.norm_template ExportJsonEnv.canon_env TemplateContract.norm_env
    TemplateContract.map_env_terms Env.declarations].
  unfold decls_body_rel. apply Forall2_map. eapply Forall2_map, Forall2_impl; [exact rel|].
  intros [k d] [k' d'] [ek hd]. cbn in ek, hd |- *. split; [exact ek|].
  destruct hd as [<-|(c & b & b' & -> & hb & r & ->)]; [now left|right].
  cbn [TemplateContract.map_decl_terms ExportJsonEnv.canon_decl].
  eexists _, _, _. split; [reflexivity|]. split; [cbn; now rewrite hb|].
  split; [exists b, b'; split; [exact r|split; reflexivity]|reflexivity].
Qed.
