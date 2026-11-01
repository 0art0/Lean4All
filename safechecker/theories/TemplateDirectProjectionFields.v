(** Projection metadata is computed from checked constructor fields.
    Hidden projection annotations are reconstructed only in proofs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateSyntaxEquality TemplateDirectArityCheck TemplateIndCheck
  TemplateProjectionFieldCompleteness TemplateDirectBlockConstructors
  TemplateDirectConstructorCheck TemplateDirectInductiveSorts.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Fixpoint direct_smash_context (acc ctx : Ast.Env.context) : Ast.Env.context :=
  match ctx with
  | [] => acc
  | d :: ctx => match d.(TemplateBasicAst.decl_body) with
    | Some b => direct_smash_context (template_subst_context [b] 0 acc) ctx
    | None => direct_smash_context (acc ++ [d]) ctx
    end
  end.

Lemma direct_smash_context_trans acc ctx :
  direct_smash_context (trans_local acc) (trans_local ctx) = trans_local (smash_context acc ctx).
Proof.
  induction ctx as [|[na [b|] A s] ctx ih] in acc |- *; cbn [trans_local map direct_smash_context smash_context].
  - reflexivity.
  - change (direct_smash_context (template_subst_context [trans b] 0 (trans_local acc))
      (trans_local ctx) = trans_local (smash_context (subst_context [b] 0 acc) ctx)).
    rw -(trans_subst_context [b] 0 acc). exact (ih _).
  - change (direct_smash_context (trans_local acc ++ [trans_decl (vass na s A)])
      (trans_local ctx) = trans_local (smash_context (acc ++ [vass na s A]) ctx)).
    specialize (ih (acc ++ [vass na s A])). unfold trans_local in *.
    rw map_app in ih. exact ih.
Qed.

Fixpoint direct_field_projections ind npars k : list Ast.term :=
  match k with
  | 0 => []
  | S k => Ast.tProj (mkProjection ind npars k) (Ast.tRel 0) :: direct_field_projections ind npars k
  end.

Lemma direct_field_projections_trans ind npars u params sorts k :
  direct_field_projections ind npars k = map trans (projs ind npars u params sorts k).
Proof. induction k; cbn; rw ?IHk; reflexivity. Qed.

Definition direct_projection_type kn i npars k (field : Ast.Env.context_decl) : Ast.term :=
  Ast.subst (direct_field_projections (mkInd kn i) npars k) 0
    (Ast.lift 1 k field.(TemplateBasicAst.decl_type)).

Definition direct_projection_field kn i npars params args k (raw : Ast.Env.projection_body) : bool :=
  match nth_error (direct_smash_context [] (args ++ params)) (template_assumptions args - S k) with
  | Some field =>
      eqb (binder_name field.(TemplateBasicAst.decl_name)) (nNamed raw.(Ast.Env.proj_name)) &&
      eqb field.(TemplateBasicAst.decl_name).(binder_relevance) raw.(Ast.Env.proj_relevance) &&
      eqb raw.(Ast.Env.proj_type) (direct_projection_type kn i npars k field)
  | None => false
  end.

Fixpoint direct_projection_fields kn i npars params args k (raws : list Ast.Env.projection_body) : bool :=
  match raws with
  | [] => true
  | raw :: rest => direct_projection_field kn i npars params args k raw &&
      direct_projection_fields kn i npars params args (S k) rest
  end.

Definition direct_projections kn i npars params (indices : Ast.Env.context) permission finite
    (ctors : list Ast.Env.constructor_body) (raws : list Ast.Env.projection_body) : bool :=
  match raws with
  | [] => true
  | _ => match ctors with
    | [cd] => eqb #|indices| 0 && eqb permission (Some IntoAny) && eqb finite BiFinite &&
        eqb #|raws| (template_assumptions cd.(Ast.Env.cstr_args)) &&
        direct_projection_fields kn i npars params cd.(Ast.Env.cstr_args) 0 raws
    | _ => false
    end
  end.

Lemma direct_projection_type_trans kn i npars k u params sorts d :
  direct_projection_type kn i npars k (trans_decl d) =
    trans (subst (projs (mkInd kn i) npars u params sorts k) 0 (lift 1 k d.(decl_type))).
Proof.
  unfold direct_projection_type. rw trans_subst trans_lift -direct_field_projections_trans.
  reflexivity.
Qed.

Lemma direct_projection_field_spec kn i npars params args k raw u sorts :
  direct_projection_field kn i npars (trans_local params) (trans_local args) k raw = true <->
  exists d, (nth_error (field_decls params args) (context_assumptions args - S k) = Some d) /\
    (binder_name d.(decl_name) = nNamed raw.(Ast.Env.proj_name)) /\
    (trans_projection_body (proj_body_of kn i u params args npars sorts k raw) = raw).
Proof.
  unfold direct_projection_field.
  pose proof (direct_context_assumptions_trans args) as count.
  change (template_assumptions (trans_local args) = context_assumptions args) in count.
  rw count.
  replace (trans_local args ++ trans_local params) with (trans_local (args ++ params))
    by (unfold trans_local; apply map_app).
  rw (direct_smash_context_trans [] (args ++ params)).
  unfold trans_local. rw nth_error_map.
  unfold proj_body_of, field_decls.
  destruct (nth_error (smash_context [] (args ++ params)) (context_assumptions args - S k))
    as [d|] eqn:field; cbn [option_map].
  - rw (direct_projection_type_trans kn i npars k u
      (to_extended_list_k (smash_context [] params) 1) sorts d).
    split.
    + intro accepted. apply andb_true_iff in accepted as [both ty].
      apply andb_true_iff in both as [name relevance].
      apply eqb_eq in name. apply eqb_eq in relevance. apply eqb_eq in ty.
      exists d. split; [reflexivity|]. split; [exact name|].
      destruct raw as [rn rr rt]. cbn in *. subst. reflexivity.
    + intros [d' [same [name erased]]]. injection same as <-.
      pose proof (f_equal Ast.Env.proj_relevance erased) as relevance.
      pose proof (f_equal Ast.Env.proj_type erased) as ty.
      cbn [trans_projection_body PE.proj_relevance PE.proj_type Ast.Env.proj_relevance Ast.Env.proj_type] in relevance, ty.
      change (((binder_name d.(decl_name) == nNamed raw.(Ast.Env.proj_name)) &&
        (d.(decl_name).(binder_relevance) == raw.(Ast.Env.proj_relevance))) &&
        (raw.(Ast.Env.proj_type) == trans (subst (projs (mkInd kn i) npars u
          (to_extended_list_k (smash_context [] params) 1) sorts k) 0 (lift 1 k d.(decl_type)))) = true).
      rw name -relevance -ty !eqb_refl. reflexivity.
  - split; [discriminate|intros [d [bad _]]; discriminate bad].
Qed.

Lemma direct_projection_fields_nth kn i npars params args raws k :
  direct_projection_fields kn i npars params args k raws = true <->
  forall j raw, nth_error raws j = Some raw ->
    direct_projection_field kn i npars params args (k + j) raw = true.
Proof.
  induction raws as [|raw raws ih] in k |- *.
  - split; [intros _ [|j] p bad; discriminate bad|reflexivity].
  - cbn [direct_projection_fields]. split.
    + intro checked. apply andb_true_iff in checked as [head tail].
      intros [|j] p found.
      * cbn in found. injection found as <-. now rw Nat.add_0_r.
      * cbn in found. rw Nat.add_succ_r. exact (proj1 (ih (S k)) tail j p found).
    + intro all. apply andb_true_iff. split.
      * specialize (all 0 raw eq_refl). now rw Nat.add_0_r in all.
      * apply (proj2 (ih (S k))). intros j p found.
        specialize (all (S j) p found). now rw Nat.add_succ_r in all.
Qed.

Lemma direct_projection_fields_erasure kn i npars params args raws u sorts k
    (checked : direct_projection_fields kn i npars (trans_local params) (trans_local args) k raws = true) :
  map trans_projection_body (mapi_rec (proj_body_of kn i u params args npars sorts) raws k) = raws.
Proof.
  induction raws as [|raw raws ih] in k, checked |- *; [reflexivity|].
  cbn [direct_projection_fields] in checked. apply andb_true_iff in checked as [head tail].
  destruct (proj1 (direct_projection_field_spec kn i npars params args k raw u sorts) head)
    as [d [field [name erased]]].
  cbn [mapi_rec map]. rw erased. f_equal. exact (ih _ tail).
Qed.

Lemma direct_projection_field_name kn i npars params args k raw
    (checked : direct_projection_field kn i npars (trans_local params) (trans_local args) k raw = true) :
  {d & (nth_error (field_decls params args) (context_assumptions args - S k) = Some d) *
    (binder_name d.(decl_name) = nNamed raw.(Ast.Env.proj_name))}.
Proof.
  destruct (nth_error (field_decls params args) (context_assumptions args - S k)) as [d|] eqn:field.
  - exists d. split; [reflexivity|].
    destruct (proj1 (direct_projection_field_spec kn i npars params args k raw [] []) checked)
      as [d' [found [name _]]]. rw field in found. injection found as <-. exact name.
  - exfalso.
    destruct (proj1 (direct_projection_field_spec kn i npars params args k raw [] []) checked)
      as [d' [found _]]. rw field in found. discriminate found.
Qed.

Lemma direct_projection_field_complete m body cd kn i k p
    (checked : on_projection m body kn i cd k p) :
  direct_projection_field kn i m.(ind_npars) (trans_local m.(ind_params))
    (trans_local cd.(cstr_args)) k (trans_projection_body p) = true.
Proof.
  apply (proj2 (direct_projection_field_spec kn i m.(ind_npars) m.(ind_params)
    cd.(cstr_args) k (trans_projection_body p) (abstract_ind_instance m) (map proj_sort body.(ind_projs)))).
  unfold on_projection in checked.
  destruct (nth_error (smash_context [] (cd.(cstr_args) ++ m.(ind_params)))
    (context_assumptions cd.(cstr_args) - S k)) as [d|] eqn:field; [|contradiction].
  destruct checked as [name ty sorted relevance].
  exists d. split; [exact field|]. split; [exact name|].
  unfold proj_body_of, field_decls. rw field. unfold trans_projection_body. cbn.
  rw -relevance ty. reflexivity.
Qed.

Definition direct_source_projections m kn i ctors raws : list projection_body :=
  match ctors with
  | [cd] => proj_bodies kn i (abstract_ind_instance m) m.(ind_params)
      cd.(cstr_args) m.(ind_npars) raws
  | _ => []
  end.

Lemma direct_projections_sound m body kn i indices raws
    (generated : body.(ind_projs) = direct_source_projections m kn i body.(ind_ctors) raws)
    (checked : direct_projections kn i m.(ind_npars) (trans_local m.(ind_params))
      (trans_local indices) body.(ind_kelim) m.(ind_finite)
      (map direct_named_constructor_erasure body.(ind_ctors)) raws = true) :
  ∥ (match body.(ind_projs), body.(ind_ctors) return Type with
      | [], _ => unit
      | _, [cd] => on_projections m kn i body indices cd
      | _, _ => Empty_set
      end) * (map trans_projection_body body.(ind_projs) = raws) ∥.
Proof.
  destruct raws as [|raw raws].
  - assert (empty : body.(ind_projs) = []).
    { rw generated. destruct body.(ind_ctors) as [|cd [|cd' cds]]; reflexivity. }
    apply sq. rw empty. split; [exact tt|reflexivity].
  - destruct body.(ind_ctors) as [|cd [|cd' cds]] eqn:ctors;
      cbn [map direct_projections] in checked; try discriminate checked.
    apply andb_true_iff in checked as [checks fields].
    apply andb_true_iff in checks as [checks count].
    apply andb_true_iff in checks as [checks finite].
    apply andb_true_iff in checks as [no_indices permission].
    apply eqb_eq in no_indices. apply eqb_eq in permission. apply eqb_eq in count.
    apply eqb_eq in finite.
    rw trans_local_length in no_indices.
    change (#|raw :: raws| = direct_context_assumptions (trans_local cd.(cstr_args))) in count.
    rw direct_context_assumptions_trans in count.
    cbn [direct_source_projections] in generated.
    pose proof (direct_projection_fields_erasure kn i m.(ind_npars) m.(ind_params)
      cd.(cstr_args) (raw :: raws) (abstract_ind_instance m)
      (proj_sorts m.(ind_params) cd.(cstr_args) #|raw :: raws|) 0 fields) as erased.
    change (map trans_projection_body (proj_bodies kn i (abstract_ind_instance m)
      m.(ind_params) cd.(cstr_args) m.(ind_npars) (raw :: raws)) = raw :: raws) in erased.
    assert (valid : on_projections m kn i body indices cd).
    { apply (generated_projections_correct m body cd kn i indices (raw :: raws));
        try assumption.
      - rw ctors. reflexivity.
      - intros k p found. apply (direct_projection_field_name kn i m.(ind_npars)
          m.(ind_params) cd.(cstr_args) k p).
        exact (proj1 (direct_projection_fields_nth kn i m.(ind_npars)
          (trans_local m.(ind_params)) (trans_local cd.(cstr_args)) (raw :: raws) 0) fields k p found). }
    apply sq. split.
    + destruct body.(ind_projs); [exact tt|exact valid].
    + rw generated. exact erased.
Qed.

Lemma direct_projections_complete m body kn i indices
    (checked : match body.(ind_projs), body.(ind_ctors) return Type with
      | [], _ => unit
      | _, [cd] => on_projections m kn i body indices cd
      | _, _ => Empty_set
      end) :
  direct_projections kn i m.(ind_npars) (trans_local m.(ind_params)) (trans_local indices)
    body.(ind_kelim) m.(ind_finite) (map direct_named_constructor_erasure body.(ind_ctors))
    (map trans_projection_body body.(ind_projs)) = true.
Proof.
  destruct body.(ind_projs) as [|p ps] eqn:projs; [reflexivity|].
  destruct body.(ind_ctors) as [|cd [|cd' cds]] eqn:ctors; try contradiction.
  destruct checked as [one no_indices permission finite count fields].
  cbn [map direct_projections].
  rw trans_local_length no_indices permission finite !eqb_refl.
  change ((#|map trans_projection_body (p :: ps)| == direct_context_assumptions (trans_local cd.(cstr_args))) &&
    direct_projection_fields kn i m.(ind_npars) (trans_local m.(ind_params))
      (trans_local cd.(cstr_args)) 0 (map trans_projection_body (p :: ps)) = true).
  rw length_map direct_context_assumptions_trans -count projs eqb_refl.
  cbn [andb]. apply (proj2 (direct_projection_fields_nth kn i m.(ind_npars)
    (trans_local m.(ind_params)) (trans_local cd.(cstr_args)) (map trans_projection_body (p :: ps)) 0)).
  intros k raw found. rw nth_error_map in found.
  destruct (nth_error (p :: ps) k) as [src|] eqn:position; cbn in found; [|discriminate found].
  injection found as <-. apply (direct_projection_field_complete m body cd kn i k src).
  rw projs in fields. exact (unbox (Alli_nth_error _ _ 0 _ k src fields position)).
Qed.

Definition direct_block_projections kn ninds i u npars params indices permission finite
    (datas : list direct_constructor_data) raws : bool :=
  direct_projections kn i npars params indices permission finite
    (map (fun data => direct_name_constructor kn ninds #|params| u data.(direct_constructor_checked)) datas) raws.

Lemma direct_block_projections_sound m body kn ninds i u indices datas raws
    (encoded : All2 (direct_constructor_encoding kn ninds #|m.(ind_params)| u) body.(ind_ctors) datas)
    (generated : body.(ind_projs) = direct_source_projections m kn i body.(ind_ctors) raws)
    (checked : direct_block_projections kn ninds i u m.(ind_npars) (trans_local m.(ind_params))
      (trans_local indices) body.(ind_kelim) m.(ind_finite) datas raws = true) :
  ∥ (match body.(ind_projs), body.(ind_ctors) return Type with
      | [], _ => unit
      | _, [cd] => on_projections m kn i body indices cd
      | _, _ => Empty_set
      end) * (map trans_projection_body body.(ind_projs) = raws) ∥.
Proof.
  unfold direct_block_projections in checked. rw trans_local_length in checked.
  rw (direct_constructor_names_trans kn ninds #|m.(ind_params)| u _ _ encoded) in checked.
  exact (direct_projections_sound m body kn i indices raws generated checked).
Qed.

Lemma direct_block_projections_complete m body kn ninds i u indices datas
    (encoded : All2 (direct_constructor_encoding kn ninds #|m.(ind_params)| u) body.(ind_ctors) datas)
    (checked : match body.(ind_projs), body.(ind_ctors) return Type with
      | [], _ => unit
      | _, [cd] => on_projections m kn i body indices cd
      | _, _ => Empty_set
      end) :
  direct_block_projections kn ninds i u m.(ind_npars) (trans_local m.(ind_params))
    (trans_local indices) body.(ind_kelim) m.(ind_finite) datas (map trans_projection_body body.(ind_projs)) = true.
Proof.
  unfold direct_block_projections. rw trans_local_length.
  rw (direct_constructor_names_trans kn ninds #|m.(ind_params)| u _ _ encoded).
  exact (direct_projections_complete m body kn i indices checked).
Qed.
