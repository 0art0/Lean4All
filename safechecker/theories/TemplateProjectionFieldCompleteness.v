(* Distributed under the terms of the MIT license. *)
(** Projection metadata reconstructed from recovered constructor fields. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateEnvWalk
  TemplateIndCheck TemplateContextCompleteness PCUICIndProjCheck TemplateBlockReadback.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Fixpoint assumption_names (Γ : context) : list aname :=
  match Γ with
  | [] => []
  | d :: Γ => match d.(decl_body) with
    | Some _ => assumption_names Γ
    | None => d.(decl_name) :: assumption_names Γ
    end
  end.

Lemma assumption_names_app Γ Δ :
  assumption_names (Γ ++ Δ) = assumption_names Γ ++ assumption_names Δ.
Proof.
  induction Γ as [|[na [b|] A s] Γ ih]; cbn; now rw ?ih.
Qed.

Lemma substitution_preserves_context_names σ k Γ :
  map decl_name (subst_context σ k Γ) = map decl_name Γ.
Proof.
  induction Γ as [|d Γ ih]; [reflexivity|].
  rw subst_context_snoc. cbn. now rw ih.
Qed.

Lemma smash_context_names Γ Δ :
  map decl_name (smash_context Γ Δ) = map decl_name Γ ++ assumption_names Δ.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih] in Γ |- *; cbn.
  - now rw app_nil_r.
  - rw ih substitution_preserves_context_names. reflexivity.
  - rw ih map_app. cbn. now rw -app_assoc.
Qed.

Lemma context_readback_assumption_names Γ Γ'
    (read : context_adaptation template_adaptation (trans_local Γ) (trans_local Γ')) :
  assumption_names Γ = assumption_names Γ'.
Proof.
  unfold context_adaptation, trans_local in read.
  induction Γ as [|[na [b|] A s] Γ ih] in Γ', read |- *;
    destruct Γ' as [|[na' [b'|] A' s'] Γ']; depelim read; cbn in *;
    try (destruct d as [_ [bad _]]; contradiction); try reflexivity.
  - exact (ih _ read).
  - destruct d as [names [bodies types]]. cbn in names.
    now rw names (ih _ read).
Qed.

Lemma recovered_field_names params args params' args'
    (parameters : context_adaptation template_adaptation (trans_local params) (trans_local params'))
    (arguments : context_adaptation template_adaptation (trans_local args) (trans_local args')) :
  map decl_name (field_decls params args) = map decl_name (field_decls params' args').
Proof.
  unfold field_decls. rw !smash_context_names !assumption_names_app.
  now rw (context_readback_assumption_names _ _ parameters)
    (context_readback_assumption_names _ _ arguments).
Qed.

Lemma recovered_field_lookup params args params' args' k d
    (parameters : context_adaptation template_adaptation (trans_local params) (trans_local params'))
    (arguments : context_adaptation template_adaptation (trans_local args) (trans_local args'))
    (lookup : nth_error (field_decls params args) k = Some d) :
  {d' & (nth_error (field_decls params' args') k = Some d') *
    (d.(decl_name) = d'.(decl_name))}.
Proof.
  pose proof (names := recovered_field_names _ _ _ _ parameters arguments).
  pose proof (equal := f_equal (fun l => nth_error l k) names).
  rw !nth_error_map lookup in equal. cbn in equal.
  destruct (nth_error (field_decls params' args') k) as [d'|] eqn:found;
    cbn in equal; [|discriminate equal].
  exists d'. split; [reflexivity|now injection equal].
Qed.

Lemma mapi_indices {A B} (f : nat -> B) (xs : list A) k :
  mapi_rec (fun i _ => f i) xs k = map f (seq k #|xs|).
Proof. induction xs in k |- *; cbn; [reflexivity|now rw IHxs]. Qed.

Lemma generated_projection_sorts kn i u params args npars raws :
  map proj_sort (proj_bodies kn i u params args npars raws) =
  proj_sorts params args #|raws|.
Proof.
  unfold proj_bodies, proj_sorts. rw map_mapi.
  transitivity (mapi (fun k (_ : Ast.Env.projection_body) =>
    match nth_error (field_decls params args) (context_assumptions args - S k) with
    | Some d => d.(decl_sort) | None => Sort.type0 end) raws).
  - apply mapi_ext. intros k rp. unfold proj_body_of.
    destruct nth_error; reflexivity.
  - exact (mapi_indices _ raws 0).
Qed.

Section Metadata.
Context {cf : checker_flags} {gc : GuardChecker}.

Lemma checked_constructor_field_readback {Σ : global_env_ext}
    kn ninds i u (sourceparams : context) params indices s r cd
    (lengths : #|params| = #|sourceparams|)
    (checked : @checked_constructor cf gc Σ kn ninds i u params indices s r
      (trans_constructor_body kn ninds #|sourceparams| u cd)) :
  ∥ context_adaptation template_adaptation (trans_local cd.(cstr_args))
    (trans_local checked.(cc_args)) ∥.
Proof.
  destruct checked.(cc_read) as [[_ [_ [arguments _]]]].
  cbn [cstr_decl] in arguments.
  rw lengths (proj1 (translated_constructor_naming kn ninds #|sourceparams| u cd))
    in arguments.
  exact (sq arguments).
Qed.

Lemma checked_constructor_fields_readback {Σ : global_env_ext}
    kn ninds i u (sourceparams : context) params indices s r cds
    (lengths : #|params| = #|sourceparams|)
    (checked : All (@checked_constructor cf gc Σ kn ninds i u params indices s r)
      (map (trans_constructor_body kn ninds #|sourceparams| u) cds)) :
  ∥ All2 (fun cd cd' => context_adaptation template_adaptation
      (trans_local cd.(cstr_args)) (trans_local cd'.(cstr_args)))
    cds (cstrs_bodies (map (trans_constructor_body kn ninds #|sourceparams| u) cds)
      checked) ∥.
Proof.
  induction cds as [|cd cds ih] in checked |- *; cbn; [exact (sq All2_nil)|].
  destruct (checked_constructor_field_readback kn ninds i u sourceparams params
    indices s r cd lengths (All_hd checked)) as [head].
  destruct (ih (All_tl checked)) as [tail].
  apply sq. constructor; assumption.
Qed.

(** The only condition on the raw projection here is its field name. Types,
    sorts and relevance are reconstructed from the recovered field itself. *)
Theorem generated_projection_fields m body cd kn i raws
    (projections : body.(ind_projs) = proj_bodies kn i (abstract_ind_instance m)
      m.(ind_params) cd.(cstr_args) m.(ind_npars) raws)
    (names : forall k rp, nth_error raws k = Some rp ->
      {d & (nth_error (field_decls m.(ind_params) cd.(cstr_args))
        (context_assumptions cd.(cstr_args) - S k) = Some d) *
        (binder_name d.(decl_name) = nNamed rp.(Ast.Env.proj_name))}) :
  Alli (on_projection m body kn i cd) 0 body.(ind_projs).
Proof.
  rw projections. apply forall_nth_error_Alli. intros k p lookup.
  unfold proj_bodies in lookup. rw nth_error_mapi in lookup.
  destruct (nth_error raws k) as [rp|] eqn:raw_lookup; cbn in lookup;
    [|discriminate lookup]. injection lookup as <-.
  destruct (names k rp raw_lookup) as [d [field_lookup field_name]].
  unfold on_projection, field_decls in field_lookup |- *.
  rw field_lookup. unfold proj_body_of. rw field_lookup.
  constructor; cbn.
  - exact field_name.
  - rw projections generated_projection_sorts. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Theorem generated_projections_correct m body cd kn i indices raws
    (single_constructor : #|body.(ind_ctors)| = 1)
    (no_indices : #|indices| = 0)
    (elimination : body.(ind_kelim) = Some IntoAny)
    (finite : m.(ind_finite) = BiFinite)
    (count : #|raws| = context_assumptions cd.(cstr_args))
    (projections : body.(ind_projs) = proj_bodies kn i (abstract_ind_instance m)
      m.(ind_params) cd.(cstr_args) m.(ind_npars) raws)
    (names : forall k rp, nth_error raws k = Some rp ->
      {d & (nth_error (field_decls m.(ind_params) cd.(cstr_args))
        (context_assumptions cd.(cstr_args) - S k) = Some d) *
        (binder_name d.(decl_name) = nNamed rp.(Ast.Env.proj_name))}) :
  on_projections m kn i body indices cd.
Proof.
  constructor; try assumption.
  - rw projections /proj_bodies mapi_length. exact count.
  - exact (generated_projection_fields m body cd kn i raws projections names).
Qed.


Lemma recovered_projection_field_names m body cd kn i indices params' args'
    (source : on_projections m kn i body indices cd)
    (parameters : context_adaptation template_adaptation
      (trans_local m.(ind_params)) (trans_local params'))
    (arguments : context_adaptation template_adaptation
      (trans_local cd.(cstr_args)) (trans_local args')) :
  forall k rp, nth_error (map trans_projection_body body.(ind_projs)) k = Some rp ->
    {d & (nth_error (field_decls params' args')
      (context_assumptions args' - S k) = Some d) *
      (binder_name d.(decl_name) = nNamed rp.(Ast.Env.proj_name))}.
Proof.
  intros k rp lookup. rw nth_error_map in lookup.
  destruct (nth_error body.(ind_projs) k) as [p|] eqn:projection_lookup;
    cbn in lookup; [|discriminate lookup]. injection lookup as <-.
  pose proof (field := Alli_nth_error _ _ _ _ _ _ (on_projs _ _ _ _ _ _ source) projection_lookup).
  cbn in field. unfold on_projection in field.
  fold (field_decls m.(ind_params) cd.(cstr_args)) in field.
  destruct (nth_error (field_decls m.(ind_params) cd.(cstr_args))
    (context_assumptions cd.(cstr_args) - S k)) as [d|] eqn:field_lookup;
    [|contradiction].
  destruct (recovered_field_lookup _ _ _ _ _ _ parameters arguments field_lookup)
    as [d' [target_lookup names]].
  exists d'. split.
  - rw -(context_readback_assumptions _ _ arguments). exact target_lookup.
  - cbn. rw -names. exact (on_proj_name _ _ _ _ _ _ _ field).
Qed.

Lemma context_readback_length Γ Γ'
    (read : context_adaptation template_adaptation (trans_local Γ) (trans_local Γ')) :
  #|Γ| = #|Γ'|.
Proof.
  pose proof (lengths := All2_length read).
  unfold trans_local in lengths. now rw !length_map in lengths.
Qed.

(** The projection equations hold for the recovered annotations by
    construction; source typing is used for the record shape and field names. *)
Theorem recovered_record_projections m body cd kn i indices m' body' cd' indices'
    (source : on_projections m kn i body indices cd)
    (parameters : context_adaptation template_adaptation
      (trans_local m.(ind_params)) (trans_local m'.(ind_params)))
    (arguments : context_adaptation template_adaptation
      (trans_local cd.(cstr_args)) (trans_local cd'.(cstr_args)))
    (index_read : context_adaptation template_adaptation
      (trans_local indices) (trans_local indices'))
    (single_constructor : #|body'.(ind_ctors)| = 1)
    (permission : body'.(ind_kelim) = body.(ind_kelim))
    (finite : m'.(ind_finite) = m.(ind_finite))
    (projections : body'.(ind_projs) = proj_bodies kn i (abstract_ind_instance m')
      m'.(ind_params) cd'.(cstr_args) m'.(ind_npars)
      (map trans_projection_body body.(ind_projs))) :
  on_projections m' kn i body' indices' cd'.
Proof.
  eapply generated_projections_correct; [exact single_constructor| | | | |exact projections|].
  - rw -(context_readback_length _ _ index_read). exact (on_projs_noidx _ _ _ _ _ _ source).
  - rw permission. exact (on_projs_elim _ _ _ _ _ _ source).
  - rw finite. exact (on_projs_bifinite _ _ _ _ _ _ source).
  - rw length_map -(context_readback_assumptions _ _ arguments).
    exact (on_projs_all _ _ _ _ _ _ source).
  - exact (recovered_projection_field_names m body cd kn i indices _ _ source parameters arguments).
Qed.

Lemma projection_decision_complete m body cd kn i indices
    (typed : on_projections m kn i body indices cd) :
  {checked & on_projections_dec m kn i body indices cd = inl checked}.
Proof.
  destruct (on_projections_dec m kn i body indices cd) as [checked|failed] eqn:answer.
  - exists checked. reflexivity.
  - exfalso. exact (failed typed).
Qed.

(** Both projection passes accept the rebuilt record, including the empty
    projection case. No equality of source and recovered field types is used. *)
Theorem recovered_projection_pass m body kn indices m' body' indices'
    (source : match body.(ind_projs), body.(ind_ctors) return Type with
      | [], _ => True
      | _, [cd] => on_projections m kn 0 body indices cd
      | _, _ => False end)
    (parameters : context_adaptation template_adaptation
      (trans_local m.(ind_params)) (trans_local m'.(ind_params)))
    (arguments : All2 (fun cd cd' => context_adaptation template_adaptation
      (trans_local cd.(cstr_args)) (trans_local cd'.(cstr_args)))
      body.(ind_ctors) body'.(ind_ctors))
    (index_read : context_adaptation template_adaptation
      (trans_local indices) (trans_local indices'))
    (permission : body'.(ind_kelim) = body.(ind_kelim))
    (finite : m'.(ind_finite) = m.(ind_finite))
    (projections : body'.(ind_projs) = match body'.(ind_ctors) with
      | [cd] => proj_bodies kn 0 (abstract_ind_instance m') m'.(ind_params)
          cd.(cstr_args) m'.(ind_npars) (map trans_projection_body body.(ind_projs))
      | _ => [] end) :
  (exists result, proj_bodies_of kn (abstract_ind_instance m') m'.(ind_params)
    m'.(ind_npars) body'.(ind_ctors) (map trans_projection_body body.(ind_projs)) =
      Some result /\ result.π1 = body'.(ind_projs)) /\
  (exists accepted, on_projections_field_dec m' kn 0 body' indices' = inl accepted).
Proof.
  destruct body.(ind_projs) as [|p ps] eqn:source_projections.
  - assert (empty : body'.(ind_projs) = []).
    { rw projections. destruct body'.(ind_ctors) as [|cd [|cd' cds]]; reflexivity. }
    split.
    + eexists. split; [reflexivity|cbn; now rw empty].
    + unfold on_projections_field_dec. rw empty. eexists. reflexivity.
  - destruct body.(ind_ctors) as [|cd [|cd2 cds]] eqn:source_constructors;
      try contradiction.
    assert (shape : {cd' & (body'.(ind_ctors) = [cd']) *
      context_adaptation template_adaptation (trans_local cd.(cstr_args))
        (trans_local cd'.(cstr_args))}).
    { generalize arguments. destruct body'.(ind_ctors) as [|cd' cds'];
        intros read; depelim read. depelim read.
      exists cd'. split; [reflexivity|assumption]. }
    destruct shape as [cd' [target_constructors fields]].
    assert (typed : on_projections m' kn 0 body' indices' cd').
    { eapply recovered_record_projections; try eassumption.
      - now rw target_constructors.
      - rw projections target_constructors source_projections. reflexivity. }
    split.
    + unfold proj_bodies_of. rw target_constructors.
      eexists. split; [reflexivity|]. cbn.
      now rw projections target_constructors.
    + unfold on_projections_field_dec. rw projections target_constructors.
      cbn [proj_bodies mapi mapi_rec].
      destruct (on_projections_dec m' kn 0 body' indices' cd') as [accepted|failed].
      * eexists. reflexivity.
      * exfalso. exact (failed typed).
Qed.
End Metadata.
