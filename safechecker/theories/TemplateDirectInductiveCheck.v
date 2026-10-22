(* Distributed under the terms of the MIT license. *)
(** The declaration pipeline stays on Template syntax. A pending entry stores
    signatures only; constructor checks cannot eliminate the pending block. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateStagedEnvironment TemplateDirectConstructorCheck TemplateDirectConversionModel TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectArityCheck
  TemplateStagedBlockConstructors TemplateDirectBlockPositivity
  TemplateDirectInductiveSorts TemplateDirectProjectionFields TemplateDirectEnvCheck.
From Partial Require Import Util Partial PFix.
Set Default Goal Selector "!".

(** Guard implementations receive the actual staged signatures. *)
Definition direct_staged_guard := ContextSet.t -> universes_decl -> Retroknowledge.t ->
  template_staged_declarations -> bool -> Ast.Env.context ->
  TemplateBasicAst.mfixpoint Ast.term -> bool.

Definition direct_finished_body (signature : template_inductive_signature)
    (raw : Ast.Env.one_inductive_body) (datas : list direct_constructor_data) : Ast.Env.one_inductive_body :=
  {| Ast.Env.ind_name := signature.(signature_name);
     Ast.Env.ind_indices := signature.(signature_indices);
     Ast.Env.ind_sort := signature.(signature_sort);
     Ast.Env.ind_type := signature.(signature_type);
     Ast.Env.ind_kelim := raw.(Ast.Env.ind_kelim);
     Ast.Env.ind_ctors := map direct_constructor_checked datas;
     Ast.Env.ind_projs := raw.(Ast.Env.ind_projs);
     Ast.Env.ind_relevance := signature.(signature_relevance) |}.

Definition direct_finished_block (signature : template_mutual_signature)
    (bodies : list Ast.Env.one_inductive_body) : Ast.Env.mutual_inductive_body :=
  {| Ast.Env.ind_finite := signature.(signature_finite);
     Ast.Env.ind_npars := signature.(signature_npars);
     Ast.Env.ind_params := signature.(signature_params);
     Ast.Env.ind_bodies := bodies;
     Ast.Env.ind_universes := signature.(signature_universes);
     Ast.Env.ind_variance := signature.(signature_variance) |}.

Definition direct_signature_realargs params (signature : template_inductive_signature) :=
  direct_context_assumptions params + direct_context_assumptions signature.(signature_indices).

Section Bodies.
Context (ds : template_staged_declarations) (levels : LevelSet.t) (constraints : UnivConstraintSet.t)
  (valid_sort : sort -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (kn : kername) (signature : template_mutual_signature).
Local Definition u := Instance.of_level_instance (abstract_instance signature.(signature_universes)).
Local Definition ninds := #|signature.(signature_bodies)|.
Local Definition params := signature.(signature_params).
Local Definition arities := map (direct_signature_realargs params) signature.(signature_bodies).

Definition direct_finish_constructor_checks i body raw datas : partial (option Ast.Env.one_inductive_body) :=
  p_bind (direct_block_positivity (staged_completed_view ds) kn ninds #|params| u arities i datas)
    (fun positive =>
      if positive &&
        direct_block_sorts kn ninds #|params| u constraints (Some raw.(Ast.Env.ind_kelim))
          datas signature.(signature_finite) body.(signature_sort) &&
        direct_block_projections kn ninds i u signature.(signature_npars) params
          body.(signature_indices) (Some raw.(Ast.Env.ind_kelim)) signature.(signature_finite)
          datas raw.(Ast.Env.ind_projs)
      then p_ret (Some (direct_finished_body body raw datas)) else p_ret None).

Definition direct_inductive_body i body raw : partial (option Ast.Env.one_inductive_body) :=
  direct_bind (staged_block_constructors ds levels constraints valid_sort guard kn ninds i u
    params body.(signature_indices) raw.(Ast.Env.ind_ctors))
    (direct_finish_constructor_checks i body raw).

Fixpoint direct_inductive_bodies i bodies raws : partial (option (list Ast.Env.one_inductive_body)) :=
  match bodies, raws with
  | [], [] => p_ret (Some [])
  | body :: rest, raw :: raws => direct_bind (direct_inductive_body i body raw) (fun checked =>
      direct_bind (direct_inductive_bodies (S i) rest raws) (fun tail => p_ret (Some (checked :: tail))))
  | _, _ => p_ret None
  end.
End Bodies.

Definition direct_inductive (sprop : bool) (guard : direct_staged_guard)
    (env : Ast.Env.global_env_ext) kn (raw : Ast.Env.mutual_inductive_body) :
    partial (option Ast.Env.mutual_inductive_body) :=
  let declarations := env.1.(Ast.Env.declarations) in
  let univs := env.1.(Ast.Env.universes) in
  let udecl := raw.(Ast.Env.ind_universes) in
  let levels := direct_ext_levels univs udecl in
  let constraints := direct_ext_constraints univs udecl in
  let valid_sort := direct_sortb sprop levels in
  let prefix := stage_completed declarations in
  let guarded := guard univs udecl env.1.(Ast.Env.retroknowledge) in
  direct_bind (direct_arities_worker declarations univs valid_sort (guarded prefix) kn raw)
    (fun signature =>
      let pending := stage_arities declarations kn signature in
      direct_bind (direct_inductive_bodies pending levels constraints valid_sort (guarded pending)
        kn signature 0 signature.(signature_bodies) raw.(Ast.Env.ind_bodies))
        (fun bodies => p_ret (Some (direct_finished_block signature bodies)))).

Definition direct_completed_guard (guard : direct_staged_guard) : direct_environment_guard :=
  fun env => guard env.1.(Ast.Env.universes) env.2 env.1.(Ast.Env.retroknowledge)
    (stage_completed env.1.(Ast.Env.declarations)).
