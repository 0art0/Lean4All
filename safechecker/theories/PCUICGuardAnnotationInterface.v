(* Distributed under the terms of the MIT license. *)
(** Additional obligations for a guard implementation that supports annotation
    recovery. No instance or axiom discharges these obligations automatically. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGuardCondition.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton PCUICRecursiveSkeleton.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition guard_constructor_skeleton (cd : constructor_body) : constructor_body :=
  {| cstr_name := cd.(cstr_name);
     cstr_args := recursive_skeleton_context cd.(cstr_args);
     cstr_indices := map annotation_skeleton cd.(cstr_indices);
     cstr_type := annotation_skeleton cd.(cstr_type);
     cstr_arity := cd.(cstr_arity) |}.

Definition guard_projection_skeleton (pd : projection_body) : projection_body :=
  {| proj_name := pd.(proj_name); proj_relevance := pd.(proj_relevance);
     proj_type := annotation_skeleton pd.(proj_type); proj_sort := Sort.type0 |}.

Definition guard_inductive_skeleton (body : one_inductive_body) : one_inductive_body :=
  {| ind_name := body.(ind_name);
     ind_indices := recursive_skeleton_context body.(ind_indices);
     ind_sort := body.(ind_sort); ind_type := annotation_skeleton body.(ind_type);
     ind_type_sort := Sort.type0; ind_kelim := body.(ind_kelim);
     ind_ctors := map guard_constructor_skeleton body.(ind_ctors);
     ind_projs := map guard_projection_skeleton body.(ind_projs);
     ind_relevance := body.(ind_relevance) |}.

Definition guard_block_skeleton (block : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := block.(ind_finite); ind_npars := block.(ind_npars);
     ind_params := recursive_skeleton_context block.(ind_params);
     ind_bodies := map guard_inductive_skeleton block.(ind_bodies);
     ind_universes := block.(ind_universes); ind_variance := block.(ind_variance) |}.

Definition guard_declaration_skeleton (decl : global_decl) : global_decl :=
  match decl with
  | ConstantDecl cb => ConstantDecl (map_constant_body annotation_skeleton cb)
  | InductiveDecl block => InductiveDecl (guard_block_skeleton block)
  end.

(** Every successful source lookup has a target answer with the same
    computational data. Target declarations may contain additional names. *)
Definition guard_annotation_lookup_agreement (Σ Σ' : global_env) : Prop :=
  forall kn decl, lookup_env Σ kn = Some decl ->
    exists decl', lookup_env Σ' kn = Some decl' /\
      guard_declaration_skeleton decl = guard_declaration_skeleton decl'.

(** Paired prefixes with equal names and declaration views provide the lookup
    relation required by the guard interface, regardless of universe caches. *)
Lemma guard_annotation_lookup_from_declarations Σ Σ'
    (paired : All2 (fun entry entry' =>
      entry.1 = entry'.1 /\
      guard_declaration_skeleton entry.2 = guard_declaration_skeleton entry'.2)
      Σ.(declarations) Σ'.(declarations)) :
  guard_annotation_lookup_agreement Σ Σ'.
Proof.
  unfold guard_annotation_lookup_agreement, lookup_env.
  induction paired as [|[name decl] [name' decl'] rest rest' same paired IH].
  - intros kn value found. discriminate.
  - destruct same as [names same]. cbn in names, same. subst name'.
    intros kn value found. cbn in found |- *.
    destruct (eq_kername kn name).
    + injection found as <-. exists decl'. split; [reflexivity|exact same].
    + exact (IH kn value found).
Qed.

Class GuardAnnotationInvariant {cf : checker_flags} : Prop := {
  guard_term_annotation_invariant kind Σ Γ ds out :
    map skeleton_def ds = map skeleton_def out ->
    guard kind Σ Γ ds -> guard kind Σ Γ out;
  guard_environment_annotation_invariant kind (Σ Σ' : global_env_ext) Γ ds :
    guard_annotation_lookup_agreement Σ.1 Σ'.1 ->
    guard kind Σ Γ ds -> guard kind Σ' Γ ds
}.

Section Transport.
Context {cf : checker_flags} {laws : GuardAnnotationInvariant}.

Lemma guard_annotation_checks kind Σ Γ Γ' ds out
    (contexts : conv_ctx Σ Γ' Γ)
    (same : map skeleton_def ds = map skeleton_def out)
    (guarded : guard kind Σ Γ ds)
    (wellformed : match kind with
      | Fix => wf_fixpoint Σ ds | CoFix => wf_cofixpoint Σ ds end) :
  guard kind Σ Γ' out *
    (match kind with Fix => wf_fixpoint Σ out | CoFix => wf_cofixpoint Σ out end).
Proof.
  split.
  - eapply guard_term_annotation_invariant; [exact same|].
    exact (guard_context_cumulativity kind Σ Γ Γ' ds (cumul_ctx_pb_undec (conv_ctx_cumul_ctx contexts)) guarded).
  - destruct kind.
    + now rw -(wf_fixpoint_same_skeleton Σ ds out same).
    + now rw -(wf_cofixpoint_same_skeleton Σ ds out same).
Qed.

Lemma guard_annotation_lookup_reflexive Σ : guard_annotation_lookup_agreement Σ Σ.
Proof. intros kn decl found. exists decl. split; [exact found|reflexivity]. Qed.

Lemma guard_annotation_lookup_transitive Σ Σ' Σ'' :
  guard_annotation_lookup_agreement Σ Σ' ->
  guard_annotation_lookup_agreement Σ' Σ'' ->
  guard_annotation_lookup_agreement Σ Σ''.
Proof.
  intros first second kn decl found.
  destruct (first kn decl found) as [middle [middle_found same]].
  destruct (second kn middle middle_found) as [last [last_found same']].
  exists last. split; [exact last_found|now transitivity (guard_declaration_skeleton middle)].
Qed.
End Transport.
