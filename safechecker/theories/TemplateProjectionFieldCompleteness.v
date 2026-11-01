(* Distributed under the terms of the MIT license. *)
(** Projection metadata reconstructed from recovered constructor fields. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateEnvWalk
  TemplateIndCheck  PCUICIndProjCheck TemplateBlockReadback.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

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

(** The only condition on the raw projection here is its field name. Types,
    sorts and relevance are reconstructed from the recovered field itself. *)
Theorem generated_projection_fields m body cd kn i raws
    (projections : body.(ind_projs) = proj_bodies kn i (abstract_ind_instance m)
      m.(ind_params) cd.(cstr_args) m.(ind_npars) raws)
    (names : forall k rp, nth_error raws k = Some rp ->
      {d & (nth_error (field_decls m.(ind_params) cd.(cstr_args))
        (context_assumptions cd.(cstr_args) - S k) = Some d) *
        (binder_name d.(decl_name) = nNamed rp.(Ast.Env.proj_name))}) :
  Alli (fun k p => Box (on_projection m body kn i cd k p)) 0 body.(ind_projs).
Proof.
  rw projections. apply forall_nth_error_Alli. intros k p lookup. constructor.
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
End Metadata.
