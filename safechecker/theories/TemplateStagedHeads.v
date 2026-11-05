(* Distributed under the terms of the MIT license. *)
(** Total inference of inductive heads through staged signatures. Pending
    blocks use the same named inductive nodes and universe instances as PCUIC;
    no completed declaration is fabricated for them. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionAgreements TemplateDirectCheckHeads TemplateBidirectional
  PCUICGlobalTelescopeClosure TemplateStagedEnvironment.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition staged_inductive_context inst md id : Ast.Env.context :=
  TemplateBasicAst.map_context (subst_instance inst) (id.(signature_indices) ++ md.(signature_params)).
Definition staged_inductive_head md id ind inst : Ast.term * Ast.term :=
  let Δ := staged_inductive_context inst md id in
  (template_abstract Δ (Ast.mkApps (Ast.tInd ind inst) (template_context_arguments Δ 0)),
   direct_abstract_type Δ (Ast.tSort (subst_instance inst id.(signature_sort)))).
Definition infer_staged_inductive_head ds
    (valid_instance : universes_decl -> Instance.t -> bool) ind inst : option (Ast.term * Ast.term) :=
  match staged_signature ds ind with
  | Some (md,id) => if valid_instance md.(signature_universes) inst
      then Some (staged_inductive_head md id ind inst) else None
  | None => None end.

Lemma staged_inductive_context_trans md id inst :
  staged_inductive_context inst (trans_mutual_signature md) (trans_inductive_signature id) =
    trans_local (ind_telescope md id inst).
Proof.
  unfold staged_inductive_context, ind_telescope.
  cbn [trans_mutual_signature trans_inductive_signature signature_indices signature_params].
  rw trans_local_subst_instance. unfold app_context, trans_local. now rw map_app.
Qed.
Lemma staged_inductive_head_trans md id ind inst s :
  staged_inductive_head (trans_mutual_signature md) (trans_inductive_signature id) ind inst =
    (trans (it_mkLambda_or_LetIn (ind_telescope md id inst) (tSort id.(ind_sort)@[inst]) s
      (tInd ind inst (to_extended_list (ind_telescope md id inst)))),
     trans (it_type_of_lambda_or_LetIn (ind_telescope md id inst)
       (tSort id.(ind_sort)@[inst], s)).1).
Proof.
  unfold staged_inductive_head. rw staged_inductive_context_trans.
  cbn [trans_inductive_signature signature_sort].
  rw template_context_arguments_trans trans_it_mkLambda_or_LetIn. f_equal.
  exact (direct_abstract_type_trans _ (tSort id.(ind_sort)@[inst]) s).
Qed.
Lemma staged_inductive_head_completed md id ind inst :
  staged_inductive_head (completed_mutual_signature md) (completed_inductive_signature id) ind inst =
    direct_inductive_head md id ind inst.
Proof.
  unfold staged_inductive_head, direct_inductive_head, staged_inductive_context, template_inductive_telescope.
  rw List.rev_involutive. reflexivity.
Qed.
Lemma infer_staged_inductive_head_completed ds valid ind inst :
  infer_staged_inductive_head (stage_completed ds) valid ind inst =
    direct_global_head ds valid (Ast.tInd ind inst).
Proof.
  unfold infer_staged_inductive_head, direct_global_head.
  rw -completed_direct_signature_lookup.
  destruct (@direct_signature_lookup ds (completed_direct_signatures ds) ind) as [[md id]|];
    [|reflexivity].
  destruct (valid md.(signature_universes) inst); reflexivity.
Qed.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : template_staged_declarations}
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) declarations)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Lemma staged_inductive_head_sound Γ ind inst md id
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  let result := staged_inductive_head (trans_mutual_signature md) (trans_inductive_signature id) ind inst in
  ∥ ∑ t A, typing Σ Γ t A * template_adaptation (Ast.tInd ind inst) (trans t) *
      (trans t = result.1) * (trans A = result.2) ∥.
Proof.
  pose (Δ := ind_telescope md id inst).
  pose proof (boundary := conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).
  pose proof (closed := conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil declared consistent).
  rw app_context_nil_l in closed.
  pose proof (args := ctx_inst_closed_self (wfΣ := wfΣ) closed.1 wfΓ).
  pose (s := Sort.super id.(ind_sort)@[inst]).
  rw (staged_inductive_head_trans _ _ _ _ s). cbn [fst snd].
  apply sq. eexists; eexists. repeat split; try reflexivity.
  - apply (type_annotated_lambda (wfΣ := wfΣ)).
    + eapply type_Ind; [exact boundary.1|exact declared|exact consistent|exact args].
    + apply type_Sort; exact boundary.1 || exact boundary.2.
  - apply adapt_ind_eta. exact (declared_inductive_telescope_closed wfΣ ind md id inst declared).
Qed.

Theorem infer_staged_inductive_head_sound Γ ind inst view A (wfΓ : wf_local Σ Γ) :
  infer_staged_inductive_head declarations valid_instance ind inst = Some (view,A) ->
  ∥ ∑ t T, typing Σ Γ t T * template_adaptation (Ast.tInd ind inst) (trans t) *
    (trans t = view) * (trans T = A) ∥.
Proof.
  unfold infer_staged_inductive_head.
  destruct (staged_signature declarations ind) as [[sm sb]|] eqn:found; [|discriminate].
  destruct (valid_instance sm.(signature_universes) inst) eqn:valid; [|discriminate].
  intro accepted. injection accepted as <- <-.
  destruct (staged_signature_lookup _ _ _ _ _ translated found)
    as [md [id [lookup [selected [-> ->]]]]].
  apply staged_inductive_head_sound; [exact wfΓ| |].
  - apply declared_inductive_from_gen. now split.
  - exact (proj1 (valid_instance_spec _ _) valid).
Qed.

Theorem infer_staged_inductive_head_complete ind inst md id
    (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  infer_staged_inductive_head declarations valid_instance ind inst =
    Some (staged_inductive_head (trans_mutual_signature md) (trans_inductive_signature id) ind inst).
Proof.
  pose proof (source := declared_inductive_to_gen (wfΣ := wfΣ) declared).
  unfold infer_staged_inductive_head.
  rw (staged_signature_translation _ _ _ _ _ translated (proj1 source) (proj2 source)).
  cbn [trans_mutual_signature signature_universes].
  now rw (proj2 (valid_instance_spec _ _) consistent).
Qed.
End Soundness.

Definition infer_staged_constructor_head ds
    (valid_instance : universes_decl -> Instance.t -> bool) ind k inst : option (Ast.term * Ast.term) :=
  match staged_constructor ds ind k with
  | Some (md,cd) => if valid_instance md.(Ast.Env.ind_universes) inst
      then Some (direct_constructor_head md cd ind k inst) else None
  | None => None end.
Definition infer_staged_constant ds
    (valid_instance : universes_decl -> Instance.t -> bool) kn inst : option Ast.term :=
  match staged_completed_lookup ds kn with
  | Some (Ast.Env.ConstantDecl cb) =>
      if valid_instance cb.(Ast.Env.cst_universes) inst then Some (subst_instance inst cb.(Ast.Env.cst_type)) else None
  | _ => None end.
Definition infer_staged_global_head ds valid raw : option (Ast.term * Ast.term) :=
  match raw with
  | Ast.tInd ind inst => infer_staged_inductive_head ds valid ind inst
  | Ast.tConstruct ind k inst => infer_staged_constructor_head ds valid ind k inst
  | Ast.tConst kn inst => option_map (fun A => (raw,A)) (infer_staged_constant ds valid kn inst)
  | _ => None end.

Lemma infer_staged_constructor_head_completed ds valid ind k inst :
  infer_staged_constructor_head (stage_completed ds) valid ind k inst =
    direct_global_head ds valid (Ast.tConstruct ind k inst).
Proof. unfold infer_staged_constructor_head, direct_global_head. now rw staged_constructor_agrees. Qed.
Lemma infer_staged_pending_constructor ds valid ind k inst s :
  staged_lookup ds ind.(inductive_mind) = Some (template_pending s) ->
  infer_staged_constructor_head ds valid ind k inst = None.
Proof. intro found. unfold infer_staged_constructor_head. now rw (staged_pending_no_constructor _ _ _ _ found). Qed.

Section GlobalSoundness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : template_staged_declarations}
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) declarations)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Theorem infer_staged_constructor_head_sound Γ ind k inst view A (wfΓ : wf_local Σ Γ) :
  infer_staged_constructor_head declarations valid_instance ind k inst = Some (view,A) ->
  ∥ ∑ t T, typing Σ Γ t T * template_adaptation (Ast.tConstruct ind k inst) (trans t) *
    (trans t = view) * (trans T = A) ∥.
Proof.
  unfold infer_staged_constructor_head.
  destruct (staged_constructor declarations ind k) as [[rm rc]|] eqn:found; [|discriminate].
  destruct (valid_instance rm.(Ast.Env.ind_universes) inst) eqn:valid; [|discriminate].
  intro accepted. injection accepted as <- <-.
  destruct (staged_constructor_lookup _ _ _ _ _ _ translated found)
    as [md [id [cd [lookup [selected [ctor [block <-]]]]]]].
  rw (direct_translated_universes _ _ _ block) in valid.
  apply (direct_constructor_head_sound wfΣ Γ ind k inst md id cd rm wfΓ); [| |exact block].
  - split; [apply declared_inductive_from_gen; now split|exact ctor].
  - exact (proj1 (valid_instance_spec _ _) valid).
Qed.

Theorem infer_staged_constant_sound Γ kn inst A (wfΓ : wf_local Σ Γ) :
  infer_staged_constant declarations valid_instance kn inst = Some A ->
  ∥ ∑ T, typing Σ Γ (tConst kn inst) T * (trans T = A) ∥.
Proof.
  unfold infer_staged_constant.
  destruct (staged_completed_lookup declarations kn) as [[rc|rm]|] eqn:found; try discriminate.
  destruct (valid_instance rc.(Ast.Env.cst_universes) inst) eqn:valid; [|discriminate].
  intro accepted. injection accepted as <-.
  destruct (staged_completed_lookup_translation _ _ _ _ translated found) as [d [source erased]].
  destruct d as [cb|md]; cbn [trans_global_decl] in erased.
  - injection erased as <-. cbn [trans_constant_body Ast.Env.cst_type Ast.Env.cst_universes] in *.
    apply sq. exists (subst_instance inst cb.(cst_type)). split; [|apply trans_subst_instance].
    apply type_Const; [exact wfΓ|apply declared_constant_from_gen; exact source|].
    exact (proj1 (valid_instance_spec _ _) valid).
  - destruct (trans_minductive_body _ _); discriminate.
Qed.

Theorem infer_staged_global_head_sound Γ raw view A (wfΓ : wf_local Σ Γ) :
  infer_staged_global_head declarations valid_instance raw = Some (view,A) ->
  ∥ ∑ t T, typing Σ Γ t T * template_adaptation raw (trans t) *
    (trans t = view) * (trans T = A) ∥.
Proof.
  destruct raw; cbn [infer_staged_global_head]; try discriminate.
  - match goal with |- context [infer_staged_constant _ _ ?name _] => rename name into kn end.
    destruct (infer_staged_constant declarations valid_instance kn u) as [T|] eqn:found; [|discriminate].
    intro accepted. injection accepted as <- <-.
    destruct (infer_staged_constant_sound Γ kn u T wfΓ found) as [[B [typed erased]]].
    apply sq. exists (tConst kn u), B. repeat split; try assumption; try reflexivity. apply adapt_refl.
  - exact (infer_staged_inductive_head_sound wfΣ translated valid_instance valid_instance_spec Γ ind u view A wfΓ).
  - exact (infer_staged_constructor_head_sound Γ ind idx u view A wfΓ).
Qed.
End GlobalSoundness.

Section GlobalCompleteness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : template_staged_declarations}
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) declarations)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Theorem infer_staged_constant_complete kn inst cb
    (declared : declared_constant Σ kn cb)
    (consistent : consistent_instance_ext Σ cb.(cst_universes) inst) :
  infer_staged_constant declarations valid_instance kn inst = Some (trans (subst_instance inst cb.(cst_type))).
Proof.
  unfold infer_staged_constant.
  rw (staged_constant_translation _ _ _ _ translated (declared_constant_to_gen (wfΣ := wfΣ) declared)).
  cbn [trans_constant_body Ast.Env.cst_universes Ast.Env.cst_type].
  rw (proj2 (valid_instance_spec _ _) consistent). now rw trans_subst_instance.
Qed.

Theorem infer_staged_constructor_head_complete ind k inst md id cd
    (declared : declared_constructor Σ (ind,k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  exists rmd, trans_minductive_body ind.(inductive_mind) md = Some rmd /\
    infer_staged_constructor_head declarations valid_instance ind k inst =
    Some (direct_constructor_head rmd
      (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) ind k inst).
Proof.
  destruct (declared_constructor_to_gen (wfΣ := wfΣ) declared) as [[lookup position] ctor].
  destruct (staged_constructor_translation _ _ _ _ _ _ _ translated lookup position ctor) as [rmd [block found]].
  exists rmd. split; [exact block|]. unfold infer_staged_constructor_head. rw found.
  rw (direct_translated_universes _ _ _ block) (proj2 (valid_instance_spec _ _) consistent). reflexivity.
Qed.
End GlobalCompleteness.

(** The constructor-checking stage obtains its translation witness directly
    from the completed prefix; it needs no translation of a completed version
    of the pending block. *)
Theorem infer_arities_global_head_sound {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    kn md raw valid_instance
    (wfstage : wf (arities_env Σ kn md))
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some raw)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext (arities_env Σ kn md) univs u)
    Γ term view A (wfΓ : wf_local (arities_env Σ kn md) Γ) :
  infer_staged_global_head (stage_arities raw kn (trans_mutual_signature md)) valid_instance term = Some (view,A) ->
  ∥ ∑ t T, typing (arities_env Σ kn md) Γ t T * template_adaptation term (trans t) *
    (trans t = view) * (trans T = A) ∥.
Proof.
  exact (infer_staged_global_head_sound wfstage (stage_arities_translation _ _ _ _ translated)
    valid_instance valid_instance_spec Γ term view A wfΓ).
Qed.
