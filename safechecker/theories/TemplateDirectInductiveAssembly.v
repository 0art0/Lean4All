From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
(* Distributed under the terms of the MIT license. *)
(** Proof-only completion of a pending signature. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICGlobalEnv PCUICUnivSubst PCUICNestedPositivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStagedEnvironment TemplateDirectInductiveCheck
  TemplateDirectBlockConstructors TemplateDirectBlockPositivity TemplateDirectProjectionFields
  PCUICTelescopeType PCUICPositivityPreservation TemplateDirectArityCheck
  TemplateDirectInductiveSorts TemplateConversionEnvironmentModel PartialFixpointGraph.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_source_finished_body m kn i (signature : one_inductive_body)
    (raw : Ast.Env.one_inductive_body) (cds : list constructor_body) : one_inductive_body :=
  {| ind_name := signature.(ind_name);
     ind_indices := signature.(ind_indices);
     ind_sort := signature.(ind_sort);
     ind_type := signature.(ind_type);
     ind_type_sort := signature.(ind_type_sort);
     ind_kelim := Some raw.(Ast.Env.ind_kelim);
     ind_ctors := cds;
     ind_projs := direct_source_projections m kn i cds raw.(Ast.Env.ind_projs);
     ind_relevance := signature.(ind_relevance) |}.
Definition direct_source_finished_block (signature : mutual_inductive_body)
    (bodies : list one_inductive_body) : mutual_inductive_body :=
  {| ind_finite := signature.(ind_finite);
     ind_npars := signature.(ind_npars); ind_npars_rec := signature.(ind_npars_rec);
     ind_params := signature.(ind_params);
     ind_bodies := bodies;
     ind_universes := signature.(ind_universes);
     ind_variance := signature.(ind_variance) |}.

Definition direct_same_signature (source target : one_inductive_body) : Prop :=
  arities_body source = arities_body target.

Lemma direct_finished_body_signature m kn i signature raw cds :
  direct_same_signature signature (direct_source_finished_body m kn i signature raw cds).
Proof. reflexivity. Qed.

Lemma direct_finished_block_arities signature bodies
  (same : All2 direct_same_signature signature.(ind_bodies) bodies) :
  arities_decl (direct_source_finished_block signature bodies) = arities_decl signature.
Proof.
  assert (map arities_body bodies = map arities_body signature.(ind_bodies)).
  { induction same; cbn; [reflexivity|]. now rw IHsame -r. }
  unfold arities_decl, direct_source_finished_block. cbn. now rw H.
Qed.

Lemma direct_finished_block_environment Σ kn signature bodies
  (same : All2 direct_same_signature signature.(ind_bodies) bodies) :
  arities_env Σ kn (direct_source_finished_block signature bodies) = arities_env Σ kn signature.
Proof. unfold arities_env. now rw (direct_finished_block_arities signature bodies same). Qed.

Lemma direct_same_signature_realargs source target
  (same : direct_same_signature source target) :
  ind_realargs source = ind_realargs target.
Proof.
  pose proof (f_equal ind_type same) as types.
  cbn in types. unfold ind_realargs. now rw types.
Qed.

Lemma direct_realargs_arity params indices s :
  (match destArity [] (ind_arity params indices s) with
   | Some (ctx, _) => #|smash_context [] ctx| | None => 0 end) =
  (context_assumptions params + context_assumptions indices)%nat.
Proof.
  unfold ind_arity. rw !destArity_it_mkProd_or_LetIn.
  cbn [destArity]. rw smash_context_length !context_assumptions_app. cbn.
  lia.
Qed.

Lemma direct_signature_realargs_trans {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md i body
  (formed : on_ind_body (lift_typing typing) Σ kn md i body) :
  direct_signature_realargs (trans_local md.(ind_params)) (trans_inductive_signature body) = ind_realargs body.
Proof.
  unfold direct_signature_realargs. cbn [trans_inductive_signature signature_indices].
  change (direct_context_assumptions (trans_local md.(ind_params)) +
    direct_context_assumptions (trans_local body.(ind_indices)) = ind_realargs body)%nat.
  rw !direct_context_assumptions_trans.
  unfold ind_realargs. rw (ind_arity_eq formed).
  symmetry. apply direct_realargs_arity.
Qed.

Lemma direct_finished_body_erasure m kn ninds i body raw cds datas
  (encoded : All2 (TemplateDirectInductiveSorts.direct_constructor_encoding kn ninds #|m.(ind_params)|
    (abstract_ind_instance m)) cds datas)
  (projections : map trans_projection_body (direct_source_projections m kn i cds raw.(Ast.Env.ind_projs)) = raw.(Ast.Env.ind_projs)) :
  trans_one_ind_body kn ninds #|m.(ind_params)| (abstract_ind_instance m)
    (direct_source_finished_body m kn i body raw cds) =
  Some (direct_finished_body (trans_inductive_signature body) raw datas).
Proof.
  assert (constructors : map (trans_constructor_body kn ninds #|m.(ind_params)| (abstract_ind_instance m)) cds =
    map TemplateDirectConstructorCheck.direct_constructor_checked datas).
  { clear projections. induction encoded as [|cd data cds datas [same sorts] tail ih]; cbn; [reflexivity|]. now rw same ih. }
  unfold trans_one_ind_body, direct_source_finished_body, direct_finished_body.
  cbn. now rw constructors projections.
Qed.

Lemma direct_arities_formation {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md
    (own : md.(ind_universes) = Σ.2) (formed : wf (arities_env Σ kn md)) :
  on_inductive (lift_typing typing) Σ kn (arities_decl md).
Proof.
  destruct Σ as [[univs decls retro] udecl]. cbn in own. subst udecl.
  destruct formed as [univsValid declsValid].
  cbn in declsValid. inversion declsValid; subst.
  match goal with valid : on_global_decls_data _ _ _ _ _ _ |- _ =>
    destruct valid as [fresh own valid declaration]; exact declaration end.
Qed.

Lemma direct_arities_signature_counts {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md
  (formed : on_inductive (lift_typing typing) Σ kn (arities_decl md)) :
  map (direct_signature_realargs (trans_local md.(ind_params)))
    (map trans_inductive_signature md.(ind_bodies)) = map ind_realargs md.(ind_bodies).
Proof.
  pose proof (onInductives formed) as bodies.
  cbn [arities_decl ind_bodies] in bodies.
  revert bodies. generalize 0. induction (ind_bodies md) as [|body rest ih]; intros i bodies; cbn; [reflexivity|].
  dependent destruction bodies. f_equal; [|now apply (ih (S i))].
  exact (direct_signature_realargs_trans Σ kn (arities_decl md) i (arities_body body) o).
Qed.

Lemma direct_constructor_signature_transport {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md i body target indices cd ss
    (same : direct_same_signature body target)
    (formed : on_constructor (lift_typing typing) Σ kn md i body indices cd ss) :
  on_constructor (lift_typing typing) Σ kn md i target indices cd ss.
Proof.
  destruct body, target. unfold direct_same_signature, arities_body in same.
  inversion same; subst. destruct formed. constructor; assumption.
Qed.

Lemma direct_finished_body_correct {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 (Σ:global_env_ext) kn md i body raw datas cds
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (encoded:All2 (direct_constructor_encoding kn #|md.(ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md)) cds datas)
 (constructors:on_constructors (lift_typing typing) Σ kn md i body body.(ind_indices) cds
   (map(fun cd=>assumption_sorts cd.(cstr_args)) cds))
 (readback:All2 (TemplateIndCheck.constructor_readback kn #|md.(ind_bodies)| md.(ind_params)
   (abstract_ind_instance md)) raw.(Ast.Env.ind_ctors) cds)
 (sorts:direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ
   (Some raw.(Ast.Env.ind_kelim)) datas md.(ind_finite) body.(ind_sort)=true)
 (projections:direct_block_projections kn #|md.(ind_bodies)| i (abstract_ind_instance md) md.(ind_npars)
   (trans_local md.(ind_params)) (trans_local body.(ind_indices)) (Some raw.(Ast.Env.ind_kelim))
   md.(ind_finite) datas raw.(Ast.Env.ind_projs)=true) :
 ∥ ∑ completed,
   direct_same_signature body completed *
   on_ind_body (lift_typing typing) Σ kn md i completed *
   (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) completed =
     Some(direct_finished_body (trans_inductive_signature body) raw datas)) *
   All2 (TemplateIndCheck.constructor_readback kn #|md.(ind_bodies)| md.(ind_params)
     (abstract_ind_instance md)) raw.(Ast.Env.ind_ctors) completed.(ind_ctors) ∥.
Proof.
  pose (completed := direct_source_finished_body md kn i body raw cds).
  destruct (direct_block_projections_sound md completed kn #|md.(ind_bodies)| i (abstract_ind_instance md)
    body.(ind_indices) datas raw.(Ast.Env.ind_projs) encoded eq_refl projections) as [[projected erased]].
  destruct (proj1 (direct_block_sorts_spec Σ kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)
    (Some raw.(Ast.Env.ind_kelim)) cds datas md.(ind_finite) body.(ind_sort) encoded) sorts) as [sorted].
  apply sq. exists completed. split; [split; [split; [reflexivity|]|]|].
  - econstructor 1 with (ind_cunivs := map (fun cd => assumption_sorts cd.(cstr_args)) cds).
    + exact (ind_arity_eq bodyValid).
    + exact (ind_type_sort_eq bodyValid).
    + exact (onArity bodyValid).
    + eapply All2_impl; [exact constructors|]. intros cd us valid.
      exact (direct_constructor_signature_transport Σ kn md i body completed body.(ind_indices) cd us eq_refl valid).
    + exact projected.
    + exact sorted.
    + exact (ind_relevance_compat bodyValid).
  - exact (direct_finished_body_erasure md kn #|md.(ind_bodies)| i body raw cds datas encoded erased).
  - exact readback.
Qed.

Section FinishBody.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) (kn : kername) (md : mutual_inductive_body)
  (wfAr : wf (arities_env Σ kn md)) (hInj : Property1 (arities_env Σ kn md)) (hHeads : DeclarativeNeutralInjectivity (arities_env Σ kn md))
  (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md))
  (ds : template_staged_declarations)
  (view : template_environment_view (arities_env Σ kn md) (staged_completed_view ds))
  (formed : on_inductive (lift_typing typing) Σ kn (arities_decl md)).

Lemma direct_finish_constructor_checks_correct i body raw datas
  (bodyValid : on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
  (evidence : All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
      (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raw.(Ast.Env.ind_ctors) datas) :
  exists result,
    direct_finish_constructor_checks ds Σ kn (trans_mutual_signature md) i
      (trans_inductive_signature body) raw datas ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ completed,
        direct_same_signature body completed *
        on_ind_body (lift_typing typing) Σ kn md i completed *
        (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) completed = Some checked) *
        All2 (TemplateIndCheck.constructor_readback kn #|md.(ind_bodies)| md.(ind_params)
          (abstract_ind_instance md)) raw.(Ast.Env.ind_ctors) completed.(ind_ctors) ∥
    end.
Proof.
  destruct (direct_constructor_evidence_list Σ kn md #|md.(ind_bodies)| i body _ _ wfAr
    (ind_relevance_compat bodyValid) evidence) as [cds [[[inputs encoded] constructors] readback]].
  destruct (direct_block_positivity_prefix Σ kn md #|md.(ind_bodies)| #|md.(ind_params)| i datas cds
    (staged_completed_view ds) wfAr hInj hHeads hNorm view inputs) as [positive [execution positiveSound]].
  unfold direct_finish_constructor_checks, direct_prepared_finish_constructor_checks, direct_prepared_finish_constructor_metadata.
  cbv beta iota zeta delta [TemplateDirectInductiveCheck.ninds TemplateDirectInductiveCheck.params TemplateDirectInductiveCheck.u
    TemplateDirectInductiveCheck.arities trans_mutual_signature trans_inductive_signature signature_bodies signature_params signature_universes
    signature_finite signature_npars signature_sort signature_indices].
  rw ?length_map ?trans_local_length (direct_arities_signature_counts Σ kn md formed).
  fold (abstract_ind_instance md).
  fold (direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ).
  destruct positive.
  2: { exists None. split; [eapply hasdef_bind; [exact execution|apply hasdef_ret]|exact I]. }
  destruct (direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ
    (Some raw.(Ast.Env.ind_kelim)) datas md.(ind_finite) body.(ind_sort)) eqn:sorts.
  2: { exists None. split; [eapply hasdef_bind; [exact execution|apply hasdef_ret]|exact I]. }
  destruct (direct_block_projections kn #|md.(ind_bodies)| i (abstract_ind_instance md) md.(ind_npars)
    (trans_local md.(ind_params)) (trans_local body.(ind_indices)) (Some raw.(Ast.Env.ind_kelim))
    md.(ind_finite) datas raw.(Ast.Env.ind_projs)) eqn:projections.
  2: { exists None. split; [eapply hasdef_bind; [exact execution|apply hasdef_ret]|exact I]. }
  exists (Some (direct_finished_body (trans_inductive_signature body) raw datas)).
  split; [eapply hasdef_bind; [exact execution|apply hasdef_ret]|].
  destruct (positiveSound eq_refl) as [positive].
  eapply direct_finished_body_correct; try eassumption. exact(constructors positive).
Qed.
End FinishBody.

Lemma direct_finished_constructor_transport {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md bodies
    (same : All2 direct_same_signature md.(ind_bodies) bodies) i body indices cd ss
    (formed : on_constructor (lift_typing typing) Σ kn md i body indices cd ss) :
  on_constructor (lift_typing typing) Σ kn (direct_source_finished_block md bodies) i body indices cd ss.
Proof.
  pose proof (env := direct_finished_block_environment Σ kn md bodies same).
  assert (arities : All2 (fun a b => ind_realargs a = ind_realargs b) md.(ind_bodies) bodies).
  { eapply All2_impl; [exact same|]. intros a b equal. now apply direct_same_signature_realargs. }
  destruct formed as [count shape typed args indicesTyped positive lets].
  constructor; cbn.
  - exact count.
  - exact shape.
  - now rw env.
  - now rw env.
  - now rw env.
  - exact (positive_constructor_complete Σ kn md (direct_source_finished_block md bodies) i _ eq_refl arities
      (eq_sym (direct_finished_block_arities md bodies same)) positive).
  - exact lets.
Qed.

Lemma direct_finished_projections_transport md bodies kn i body indices cd
    (formed : on_projections md kn i body indices cd) :
  on_projections (direct_source_finished_block md bodies) kn i body indices cd.
Proof.
  destruct formed as [record noidx elim finite count fields].
  constructor; [exact record|exact noidx|exact elim|exact finite|exact count|].
  eapply Alli_impl; [exact fields|]. intros k p [valid]. constructor.
  unfold on_projection in *. cbn.
  destruct (nth_error (smash_context [] (cstr_args cd ++ ind_params md))
    (context_assumptions (cstr_args cd) - S k)) as [decl|]; [|exact valid].
  destruct valid. constructor; assumption.
Qed.

Lemma direct_finished_body_transport {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md bodies
    (same : All2 direct_same_signature md.(ind_bodies) bodies) i body
    (formed : on_ind_body (lift_typing typing) Σ kn md i body) :
  on_ind_body (lift_typing typing) Σ kn (direct_source_finished_block md bodies) i body.
Proof.
  destruct formed as [arity sort typed ss constructors projections sorts relevant].
  econstructor 1 with (ind_cunivs := ss).
  - exact arity.
  - exact sort.
  - exact typed.
  - eapply All2_impl; [exact constructors|]. intros cd us valid.
    exact (direct_finished_constructor_transport Σ kn md bodies same i body body.(ind_indices) cd us valid).
  - destruct (ind_projs body); [exact tt|]. destruct (ind_ctors body) as [|cd [|cd' rest]];
      try exact projections.
    exact (direct_finished_projections_transport md bodies kn i body body.(ind_indices) cd projections).
  - exact sorts.
  - exact relevant.
Qed.

Lemma direct_finished_block_correct {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md bodies
    (same : All2 direct_same_signature md.(ind_bodies) bodies)
    (arities : on_inductive (lift_typing typing) Σ kn (arities_decl md))
    (formed : Alli (on_ind_body (lift_typing typing) Σ kn md) 0 bodies)
    (variance : pcuic_inductive_variance_ok kn (direct_source_finished_block md bodies) = true) :
  on_inductive (lift_typing typing) Σ kn (direct_source_finished_block md bodies).
Proof.
  constructor.
  - eapply Alli_impl; [exact formed|]. intros i body valid.
    exact (direct_finished_body_transport Σ kn md bodies same i body valid).
  - exact (onParams arities).
  - exact (onNpars arities).
  - exact variance.
  - exact (onNparsRec arities).
Qed.

Lemma direct_finished_block_erasure kn md bodies checked
    (same : All2 direct_same_signature md.(ind_bodies) bodies)
    (erased : All2 (fun source raw => trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) source = Some raw) bodies checked) :
  trans_minductive_body kn (direct_source_finished_block md bodies) =
    Some (direct_finished_block (trans_mutual_signature md) checked).
Proof.
  pose proof (count := All2_length same).
  assert (mapped : map_option_out (map (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md)) bodies) = Some checked).
  { clear same count. induction erased; cbn; [reflexivity|]. now rw r IHerased. }
  unfold trans_minductive_body, direct_source_finished_block. cbn. rw -count.
  fold (abstract_ind_instance md).
  rw mapped. reflexivity.
Qed.
