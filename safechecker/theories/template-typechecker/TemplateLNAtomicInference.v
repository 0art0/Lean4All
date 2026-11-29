(* Distributed under the terms of the MIT license. *)
(** Syntax-directed inference for the atoms of the locally nameless fragment.
    Use the reference environment and universe checks for global metadata. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From Partial Require Import Partial PFix.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICGuardSpecification.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality
  TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNContexts
  TemplateLNTyping TemplateLNReconstruction TemplateLNReadback
  TemplateConversion TemplateConversionFoundations TemplateConversionPartial
  TemplateConversionTwoContexts TemplateDirectCheck TemplateDirectConversionModel.
From Stdlib Require Import List.
Import ListNotations.

Module TemplateLNAtomicInference.
Module L := TemplateLN.
Module C := TemplateLNContexts.
Module A := TemplateLNReconstruction.
Module R := TemplateLNReadback.

(** The reference head builder can eta-expand a declaration. Use its
    typing witness only when both the bare head and the reference reader's
    type agree exactly with the built view. *)
Definition read_head_type delta raw reference_type (view : Ast.term * Ast.term) :=
  if eqb_template_term raw (fst view) then
    if eqb_template_term reference_type (snd view)
    then R.read delta reference_type else None
  else None.

Definition infer declarations (valid_sort : sort -> bool)
  (valid_instance : universes_decl -> Instance.t -> bool)
  (delta : C.context) (raw : L.term) : option L.term :=
  match raw with
  | L.sort s => if valid_sort s then Some (L.sort (Sort.super s)) else None
  | L.fvar x => option_map (fun found => C.type (snd found)) (C.lookup x delta)
  | L.constant key instance =>
      match template_lookup declarations key with
      | Some (Ast.Env.ConstantDecl decl) =>
          if valid_instance decl.(Ast.Env.cst_universes) instance
          then R.read delta (Ast.subst_instance_constr instance decl.(Ast.Env.cst_type))
          else None
      | _ => None
      end
  | L.inductive_head ind instance =>
      match template_inductive declarations ind with
      | Some (block, decl) =>
          if valid_instance block.(Ast.Env.ind_universes) instance
          then read_head_type delta (Ast.tInd ind instance)
            (Ast.subst_instance_constr instance decl.(Ast.Env.ind_type))
            (direct_inductive_head block decl ind instance)
          else None
      | None => None
      end
  | L.constructor ind index instance =>
      match template_constructor declarations ind index with
      | Some (block, decl) =>
          if valid_instance block.(Ast.Env.ind_universes) instance
          then read_head_type delta (Ast.tConstruct ind index instance)
            (template_constructor_type ind instance block decl)
            (direct_constructor_head block decl ind index instance)
          else None
      | None => None
      end
  | L.numeral ind _ =>
      R.then_read (template_nat_literal_type declarations ind) (R.read delta)
  | _ => None
  end.

Definition infer_template declarations valid_sort valid_instance (Gamma : Ast.Env.context)
  (raw : Ast.term) : option Ast.term :=
  R.then_read (R.read_context Gamma) (fun delta =>
    R.then_read (R.read delta raw) (fun term =>
      option_map (L.close (C.assignment delta))
        (infer declarations valid_sort valid_instance delta term))).

(** A successful atomic result agrees with the reference reader even
    before using the typing theorem below. This permits the caller to keep
    the original inference protocol and resume it on any declined input. *)
Theorem infer_template_reference declarations universes valid_sort valid_instance Gamma raw result :
  infer_template declarations valid_sort valid_instance Gamma raw = Some result ->
  template_split_run declarations universes (split_local (request_infer Gamma raw))
    ↦ Some result.
Proof.
  unfold infer_template, R.then_read.
  destruct (R.read_context Gamma) as [delta|] eqn:context_read; [|discriminate].
  destruct (R.read delta raw) as [raw_ln|] eqn:term_read; [|discriminate].
  destruct (R.read_context_sound _ _ context_read) as [ordered <-].
  destruct (R.read_sound _ _ _ term_read) as [_ <-].
  destruct raw_ln as [i|x|s|key instance|i instance|i n instance|i n|
    na X Y|na X b|na v X b|f args|projection argument]; cbn [infer]; try discriminate.
  - destruct (C.lookup x delta) as [[n decl]|] eqn:found; [|discriminate].
    intros [= <-].
    destruct (C.lookup_position x delta n decl found) as [position _].
    destruct (C.lookup_older_tail x delta n decl ordered found) as [selected [valid _]].
    apply template_split_graph_value. unfold graph.
    cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.p_infer_step L.close L.close_at].
    change (C.assignment delta x = n) in position.
    rewrite Nat.add_0_l, position, selected.
    cbn [option_map]. rewrite TemplateSyntaxSharing.shared_lift_exact.
    pose proof (C.close_from_older_tail delta (S n) (C.type decl) ordered valid) as lifted.
    cbn [L.close] in lifted.
    rewrite lifted.
    constructor.
  - destruct (valid_sort s); [|discriminate].
    intros [= <-]. apply template_split_graph_value. constructor.
  - destruct (template_lookup declarations key) as [[decl|block]|] eqn:found;
      try discriminate.
    destruct (valid_instance decl.(Ast.Env.cst_universes) instance); [|discriminate].
    destruct (R.read delta
      (Ast.subst_instance_constr instance decl.(Ast.Env.cst_type))) as [A|] eqn:read_A;
      [|discriminate].
    intros [= <-]. destruct (R.read_sound _ _ _ read_A) as [_ erased].
    apply template_split_graph_value. unfold graph.
    cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.p_infer_step L.close L.close_at].
    rewrite found, erased. constructor.
  - destruct (template_inductive declarations i) as [[block decl]|] eqn:found; [|discriminate].
    destruct (valid_instance block.(Ast.Env.ind_universes) instance); [|discriminate].
    unfold read_head_type.
    destruct (eqb_template_term _ (fst (direct_inductive_head block decl i instance)));
      [|discriminate].
    destruct (eqb_template_term _ (snd (direct_inductive_head block decl i instance)));
      [|discriminate].
    destruct (R.read delta (Ast.subst_instance_constr instance decl.(Ast.Env.ind_type)))
      as [A|] eqn:read_A; [|discriminate].
    intros [= <-]. destruct (R.read_sound _ _ _ read_A) as [_ erased].
    apply template_split_graph_value. unfold graph.
    cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.p_infer_step L.close L.close_at].
    rewrite found, erased. constructor.
  - destruct (template_constructor declarations i n) as [[block decl]|] eqn:found; [|discriminate].
    destruct (valid_instance block.(Ast.Env.ind_universes) instance); [|discriminate].
    unfold read_head_type.
    destruct (eqb_template_term _ (fst (direct_constructor_head block decl i n instance)));
      [|discriminate].
    destruct (eqb_template_term _ (snd (direct_constructor_head block decl i n instance)));
      [|discriminate].
    destruct (R.read delta (template_constructor_type i instance block decl))
      as [A|] eqn:read_A; [|discriminate].
    intros [= <-]. destruct (R.read_sound _ _ _ read_A) as [_ erased].
    apply template_split_graph_value. unfold graph.
    cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.p_infer_step L.close L.close_at].
    rewrite found, erased. constructor.
  - unfold R.then_read.
    destruct (template_nat_literal_type declarations i) as [ty|] eqn:metadata; [|discriminate].
    destruct (R.read delta ty) as [A|] eqn:read_A; [|discriminate].
    intros [= <-]. destruct (R.read_sound _ _ _ read_A) as [_ erased].
    apply template_split_graph_value. unfold graph.
    cbn [TemplateSplit.step TemplatePartial.step TemplatePartial.p_infer_step L.close L.close_at].
    now rewrite metadata, erased; constructor.
Qed.

Definition run declarations universes valid_sort valid_instance q :
  partial (template_split_response q) :=
  match q with
  | split_local (request_infer Gamma raw) =>
      match infer_template declarations valid_sort valid_instance Gamma raw with
      | Some result => p_ret (Some result)
      | None => template_split_run declarations universes (split_local (request_infer Gamma raw))
      end
  | q => template_split_run declarations universes q
  end.

Lemma run_reference declarations universes valid_sort valid_instance q result :
  template_split_run declarations universes q ↦ result ->
  run declarations universes valid_sort valid_instance q ↦ result.
Proof.
  destruct q as [local| | ]; try exact id.
  destruct local; try exact id.
  cbn [run].
  destruct (infer_template declarations valid_sort valid_instance _ _) eqn:inferred;
    [|exact id].
  intro reference.
  pose proof (infer_template_reference _ universes _ _ _ _ _ inferred) as computed.
  pose proof (direct_hasdef_unique _ _ _ reference computed) as same.
  rewrite same.
  apply hasdef_ret.
Qed.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma)
  (hNorm : TypingCertificates.DeepNormalizationIn Sigma)
  (hInj : DeepTypeCtorInjStatement Sigma).
Context {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) =
    Some declarations).
Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool).
Context (sort_sound : forall s, valid_sort s = true -> wf_sort Sigma s)
  (instance_sound : forall u instance,
    valid_instance u instance = true -> consistent_instance_ext Sigma u instance).

Lemma read_head_type_sound delta raw reference_type view result :
  read_head_type delta raw reference_type view = Some result ->
  fst view = raw /\ snd view = L.close (C.assignment delta) result.
Proof.
  unfold read_head_type.
  destruct (eqb_template_term_spec raw (fst view)) as [head|]; [|discriminate].
  destruct (eqb_template_term_spec reference_type (snd view)) as [ty|]; [|discriminate].
  intro computed. destruct (R.read_sound _ _ _ computed) as [_ close_result].
  split; congruence.
Qed.

Theorem infer_sound delta Gamma raw result :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  infer declarations valid_sort valid_instance delta raw = Some result ->
  ∥ A.annotation Sigma delta Gamma raw result ∥.
Proof.
  intros realization.
  destruct raw as [i|x|s|key instance|i instance|i n instance|i n|
    na X Y|na X b|na v X b|f args|projection argument]; cbn [infer]; try discriminate.
  - destruct (C.lookup x delta) as [[position decl]|] eqn:found; [|discriminate].
    intros [= <-]. constructor.
    exact (A.variable_annotation Sigma delta Gamma x position decl realization found).
  - destruct (valid_sort s) eqn:sorted; [|discriminate].
    intros [= <-]. constructor.
    exact (A.sort_annotation Sigma delta Gamma s realization (sort_sound s sorted)).
  - destruct (template_lookup declarations key) as [[decl|block]|] eqn:found;
      try discriminate.
    destruct (valid_instance decl.(Ast.Env.cst_universes) instance) eqn:consistent;
      [|discriminate].
    intro read_type.
    destruct (snd (TemplateConversionFoundations.TemplateConversionEnvironment.template_constants_of_translation wfSigma translated) key decl found)
      as [source_decl [declared exact_decl]].
    subst decl.
    destruct (R.read_sound _ _ _ read_type) as [_ erased].
    constructor.
    eapply A.constant_annotation; [exact realization|exact declared| |].
    + exact (instance_sound _ _ consistent).
    + rewrite TemplateConversionFoundations.TemplateConversionTranslation.trans_subst_instance.
      symmetry. exact erased.
  - destruct (template_inductive declarations i) as [[block decl]|] eqn:found; [|discriminate].
    destruct (valid_instance block.(Ast.Env.ind_universes) instance) eqn:consistent;
      [|discriminate].
    intro read_type.
    destruct (read_head_type_sound _ _ _ _ _ read_type) as [head_type return_type].
    destruct (direct_inductive_lookup
      (completed_direct_environment_contract wfSigma declarations translated) _ _ _ found)
      as [md [id [[declared block_erased] decl_erased]]].
    pose proof (valid := instance_sound _ _ consistent).
    assert (source_instance : consistent_instance_ext Sigma md.(ind_universes) instance).
    { unfold trans_minductive_body in block_erased.
      destruct (map_option_out _); [injection block_erased as <-; exact valid|discriminate]. }
    destruct (direct_inductive_head_sound wfSigma Gamma i instance md id block decl
      (TemplateLNTyping.wellformed_context Sigma delta Gamma realization) declared source_instance block_erased decl_erased)
      as [[subject [carrier [[[typed adapted] erased_term] erased_type]]]].
    constructor. refine ({| A.annotated_term := subject; A.annotated_type := carrier;
      A.annotated_typing := typed; A.annotated_term_closes := _;
      A.annotated_type_closes := eq_trans erased_type return_type |} :
      A.annotation Sigma delta Gamma (L.inductive_head i instance) result).
    exact (eq_trans erased_term head_type).
  - destruct (template_constructor declarations i n) as [[block decl]|] eqn:found; [|discriminate].
    destruct (valid_instance block.(Ast.Env.ind_universes) instance) eqn:consistent;
      [|discriminate].
    intro read_type.
    destruct (read_head_type_sound _ _ _ _ _ read_type) as [head_type return_type].
    destruct (direct_constructor_lookup
      (completed_direct_environment_contract wfSigma declarations translated) _ _ _ _ found)
      as [md [id [cd [[declared block_erased] decl_erased]]]].
    pose proof (valid := instance_sound _ _ consistent).
    assert (source_instance : consistent_instance_ext Sigma md.(ind_universes) instance).
    { unfold trans_minductive_body in block_erased.
      destruct (map_option_out _); [injection block_erased as <-; exact valid|discriminate]. }
    destruct (direct_constructor_head_sound wfSigma Gamma i n instance md id cd block
      (TemplateLNTyping.wellformed_context Sigma delta Gamma realization) declared source_instance block_erased)
      as [[subject [carrier [[[typed adapted] erased_term] erased_type]]]].
    rewrite decl_erased in erased_term, erased_type.
    constructor. refine ({| A.annotated_term := subject; A.annotated_type := carrier;
      A.annotated_typing := typed; A.annotated_term_closes := _;
      A.annotated_type_closes := eq_trans erased_type return_type |} :
      A.annotation Sigma delta Gamma (L.constructor i n instance) result).
    exact (eq_trans erased_term head_type).
  - unfold R.then_read.
    destruct (template_nat_literal_type declarations i) as [ty|] eqn:metadata; [|discriminate].
    intro read_type. destruct (R.read_sound _ _ _ read_type) as [_ erased_type].
    destruct (template_nat_literal_type_sound Sigma wfSigma hNorm hInj declarations Gamma i n ty
      translated (TemplateLNTyping.wellformed_context Sigma delta Gamma realization) metadata) as [[typed erased]].
    constructor. refine ({| A.annotated_term := tNat i n; A.annotated_type := tInd i [] [];
      A.annotated_typing := typed; A.annotated_term_closes := _;
      A.annotated_type_closes := eq_trans erased (eq_sym erased_type) |} :
      A.annotation Sigma delta Gamma (L.numeral i n) result).
    reflexivity.
Qed.
Theorem infer_template_sound Gamma raw result :
  wf_local Sigma Gamma ->
  infer_template declarations valid_sort valid_instance (trans_local Gamma) raw = Some result ->
  ∥ { source : term & { carrier : term &
      (Sigma ⨾ Gamma ⊢ source : carrier) *
      (trans source = raw) * (trans carrier = result) }} ∥.
Proof.
  intros local.
  unfold infer_template, R.then_read.
  destruct (R.read_context (trans_local Gamma)) as [delta|] eqn:context_read;
    [|discriminate].
  destruct (R.read delta raw) as [raw_ln|] eqn:term_read; [|discriminate].
  destruct (infer declarations valid_sort valid_instance delta raw_ln) as [carrier_ln|]
    eqn:inferred; [|discriminate].
  intros [= <-].
  destruct (R.read_context_sound _ _ context_read) as [ordered context_exact].
  destruct (R.read_sound _ _ _ term_read) as [_ term_exact].
  assert (realization : TemplateLNTyping.realizes Sigma delta Gamma).
  { constructor; [exact ordered|symmetry; exact context_exact|exact local]. }
  destruct (infer_sound delta Gamma raw_ln carrier_ln realization inferred)
    as [[source carrier typed subject_exact carrier_exact]].
  constructor. exists source, carrier.
  exact ((typed, eq_trans subject_exact term_exact), carrier_exact).
Qed.
End Soundness.

End TemplateLNAtomicInference.
