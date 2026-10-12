(* Distributed under the terms of the MIT license. *)
(** Completeness of the arities stage from PCUIC context typing. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICWfUniverses PCUICConversionBoundary PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateElaborationCompleteness TemplateFixpointCompleteness
  TemplateEnvUniverses TemplateEnvWalk TemplateEnvCheck TemplateContextCompleteness
  TemplateIndCheck.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma eventually_arity_map (P Q : nat -> Type)
    (source : eventually P) (f : forall fuel, P fuel -> Q fuel) : eventually Q.
Proof.
  destruct source as [bound complete]. exists bound.
  intros fuel enough. exact (f fuel (complete fuel enough)).
Qed.

Section Completeness.
Context {cf : checker_flags} {Σ : global_env_ext} (w : wf Σ)
  (inj : Property1 Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
  (comparison : DeclarativeComparisonInjectivity Σ) (budget head : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (rec_compat : annotation_recursive_compatibility (Σ := Σ)).

Theorem check_body_shape_complete params indices raw
    (read_indices : raw.(Ast.Env.ind_indices) = trans_local indices)
    (typed : wf_local Σ (params ,,, indices))
    (valid_sort : wf_sort Σ raw.(Ast.Env.ind_sort))
    (relevance : isSortRel raw.(Ast.Env.ind_sort) raw.(Ast.Env.ind_relevance)) :
  eventually (fun fuel => forall params', ∥ conv_ctx Σ params' params ∥ -> forall hp,
    {result : checked_body_shape (Σ := Σ) params' raw &
      (check_body_shape (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
        fuel params' hp raw = Some result) *
      ∥ conv_ctx Σ (params' ,,, result.(cb_indices)) (params ,,, indices) ∥}).
Proof.
  destruct raw as [name raw_indices s ty kelim ctors projs rel].
  cbn in read_indices. subst raw_indices.
  cbn in valid_sort, relevance.
  destruct (check_context_rel_complete w inj norm comparison budget head guards rec_compat
    (All_local_env_app_inv typed).2) as [bound complete].
  exists bound. intros fuel enough params' contexts hp.
  destruct (complete fuel enough params' contexts hp)
    as [[indices' hindices'] [found related]].
  unfold check_body_shape. cbn -[check_context_rel]. rw found.
  destruct (decide_reflected (wf_sort_reflect Σ (s := s)))
    as [yes_sort|no_sort]; [|contradiction].
  destruct (Classes.eq_dec (relevance_of_sort s) rel) as [yes_rel|no_rel]; [|contradiction].
  eexists. split; [reflexivity|exact related].
Qed.

Theorem check_arities_complete_with_agreement kn raw params indices rawb
    (same_universes : Σ.2 = raw.(Ast.Env.ind_universes))
    (fresh : fresh_global kn Σ.1.(declarations))
    (valid_universes : on_udecl Σ.1.(universes) raw.(Ast.Env.ind_universes))
    (read_params : raw.(Ast.Env.ind_params) = trans_local params)
    (npars : context_assumptions params = raw.(Ast.Env.ind_npars))
    (one_body : raw.(Ast.Env.ind_bodies) = [rawb])
    (read_indices : rawb.(Ast.Env.ind_indices) = trans_local indices)
    (typed : wf_local Σ (params ,,, indices))
    (valid_sort : wf_sort Σ rawb.(Ast.Env.ind_sort))
    (relevance : isSortRel rawb.(Ast.Env.ind_sort) rawb.(Ast.Env.ind_relevance)) :
  eventually (fun fuel =>
    {result : checked_arities (Σ := Σ) kn raw &
      (check_arities (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
        fuel kn raw = Some result) *
      (∥ conv_ctx Σ result.(ar_params) params ∥ *
       ((result.(ar_body) = rawb) *
        ∥ conv_ctx Σ (result.(ar_params) ,,, result.(ar_shape).(cb_indices))
          (params ,,, indices) ∥))}).
Proof.
  destruct raw as [finite raw_npars raw_params raw_bodies univs variance].
  cbn in read_params, one_body, same_universes, valid_universes, npars.
  subst raw_params raw_bodies raw_npars.
  destruct (check_context_complete w inj norm comparison budget head guards rec_compat
    (wf_local_app_l Σ params indices typed)) as [param_bound params_complete].
  destruct (check_body_shape_complete params indices rawb read_indices typed valid_sort relevance)
    as [body_bound body_complete].
  exists (Nat.max param_bound body_bound). intros fuel enough.
  destruct (params_complete fuel ltac:(lia)) as [[params' hparams'] [found_params contexts]].
  assert (new_npars : context_assumptions params' = context_assumptions params).
  { pose proof (read := map_squash snd hparams'). destruct read as [read0].
    symmetry. exact (context_readback_assumptions _ _ read0). }
  destruct (body_complete fuel ltac:(lia) params' contexts (map_squash fst hparams'))
    as [shape [found_shape related]].
  unfold check_arities.
  cbn -[Classes.eq_dec fresh_global_dec on_udecl_dec check_context check_body_shape].
  destruct (Classes.eq_dec Σ.2 univs) as [yes_univ|no_univ];
    [|contradiction].
  destruct (fresh_global_dec kn Σ.1.(declarations)) as [yes_fresh|no_fresh];
    [|contradiction].
  destruct (on_udecl_dec Σ.1.(universes) univs)
    as [yes_context|no_context]; [|contradiction].
  rw found_params.
  destruct (Classes.eq_dec (context_assumptions params') (context_assumptions params))
    as [yes_npars|no_npars]; [|contradiction].
  rw found_shape. eexists. split; [reflexivity|].
  split; [exact contexts|]. split; [reflexivity|exact related].
Qed.

Theorem check_arities_complete kn raw params indices rawb
    (same_universes : Σ.2 = raw.(Ast.Env.ind_universes))
    (fresh : fresh_global kn Σ.1.(declarations))
    (valid_universes : on_udecl Σ.1.(universes) raw.(Ast.Env.ind_universes))
    (read_params : raw.(Ast.Env.ind_params) = trans_local params)
    (npars : context_assumptions params = raw.(Ast.Env.ind_npars))
    (one_body : raw.(Ast.Env.ind_bodies) = [rawb])
    (read_indices : rawb.(Ast.Env.ind_indices) = trans_local indices)
    (typed : wf_local Σ (params ,,, indices))
    (valid_sort : wf_sort Σ rawb.(Ast.Env.ind_sort))
    (relevance : isSortRel rawb.(Ast.Env.ind_sort) rawb.(Ast.Env.ind_relevance)) :
  eventually (fun fuel =>
    {result : checked_arities (Σ := Σ) kn raw &
      check_arities (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
        fuel kn raw = Some result}).
Proof.
  destruct (check_arities_complete_with_agreement kn raw params indices rawb
    same_universes fresh valid_universes read_params npars one_body read_indices
    typed valid_sort relevance) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [result [found agreement]].
  exists result. exact found.
Qed.

Corollary check_arities_typed_complete_with_agreement kn m body kelim raw
    (typed : on_inductive (lift_typing typing) Σ kn m)
    (one_body : m.(ind_bodies) = [body])
    (completed : body.(ind_kelim) = Some kelim)
    (translated : trans_minductive_body kn m = Some raw)
    (same_universes : Σ.2 = m.(ind_universes))
    (fresh : fresh_global kn Σ.1.(declarations))
    (valid_universes : on_udecl Σ.1.(universes) m.(ind_universes)) :
  eventually (fun fuel =>
    {result : checked_arities (Σ := Σ) kn raw &
      (check_arities (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
        fuel kn raw = Some result) *
      (∥ conv_ctx Σ result.(ar_params) m.(ind_params) ∥ *
       ((body.(ind_sort) = result.(ar_body).(Ast.Env.ind_sort)) *
        ∥ conv_ctx Σ (result.(ar_params) ,,, result.(ar_shape).(cb_indices))
          (m.(ind_params) ,,, body.(ind_indices)) ∥))}).
Proof.
  pose proof (bodies := typed.(onInductives)). rw one_body in bodies.
  depelim bodies.
  rename o into body_typed.
  destruct body as [name indices s ty ts permission ctors projs rel].
  cbn in completed. subst permission.
  unfold trans_minductive_body in translated.
  rw one_body in translated. cbn [trans_one_ind_body] in translated.
  injection translated as translated. subst raw.
  pose proof (arity := body_typed.(onArity)).
  destruct arity as [unused [arity_sort [sorted conditions]]].
  rw body_typed.(ind_arity_eq) in sorted.
  destruct (it_mkProd_or_LetIn_body (wfΣ := w) _ _ _ _ _ sorted) as [T inner].
  rw app_context_nil_l in inner.
  pose proof (context_typed := it_mkProd_or_LetIn_wf_local (wfΣ := w) _ _ _ _ _ inner).
  destruct (it_mkProd_or_LetIn_body (wfΣ := w) _ _ _ _ _ inner) as [U sorted_body].
  match goal with
  | |- eventually (fun fuel => {result : checked_arities (Σ := Σ) kn ?raw & _}) =>
    pose (raw_stage := raw)
  end.
  eapply eventually_arity_map.
  { eapply (check_arities_complete_with_agreement kn raw_stage m.(ind_params) indices); cbn.
  - exact same_universes.
  - exact fresh.
  - exact valid_universes.
  - reflexivity.
  - exact typed.(onNpars).
  - reflexivity.
  - reflexivity.
  - exact context_typed.
  - exact (conv_boundary_Sort_wf sorted_body).
  - exact body_typed.(ind_relevance_compat). }
  intros fuel [result [found [parameters [same_body contexts]]]].
  exists result. split; [exact found|]. split; [exact parameters|].
  split; [now rw same_body|exact contexts].
Qed.
Corollary check_arities_typed_complete kn m body kelim raw
    (typed : on_inductive (lift_typing typing) Σ kn m)
    (one_body : m.(ind_bodies) = [body])
    (completed : body.(ind_kelim) = Some kelim)
    (translated : trans_minductive_body kn m = Some raw)
    (same_universes : Σ.2 = m.(ind_universes))
    (fresh : fresh_global kn Σ.1.(declarations))
    (valid_universes : on_udecl Σ.1.(universes) m.(ind_universes)) :
  eventually (fun fuel =>
    {result : checked_arities (Σ := Σ) kn raw &
      check_arities (sq w) (sq inj) (sq norm) (sq comparison) guards budget head
        fuel kn raw = Some result}).
Proof.
  destruct (check_arities_typed_complete_with_agreement kn m body kelim raw
    typed one_body completed translated same_universes fresh valid_universes)
    as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [result [found agreement]].
  exists result. exact found.
Qed.

End Completeness.
