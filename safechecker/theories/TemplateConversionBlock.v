(* Distributed under the terms of the MIT license. *)
(** Restoring the mutual inductive references in translated constructors. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICInduction PCUICAstUtils.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateSyntaxEquality TemplateConversion
  TemplateConversionTranslation TemplateConversionContexts TemplateConversionEnvironment TemplateIndCheck TemplateBlockReadback.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Definition template_block_values {X : Type} kn u (bodies : list X) :=
  List.rev (mapi (fun i _ => Ast.tInd (mkInd kn i) u) bodies).

Lemma template_block_values_length {X : Type} kn u (bodies : list X) :
  #|template_block_values kn u bodies| = #|bodies|.
Proof. unfold template_block_values. now rw List.length_rev mapi_length. Qed.

Lemma template_block_values_nth {X : Type} kn u (bodies : list X) i :
  i < #|bodies| ->
  nth_error (template_block_values kn u bodies) i =
    Some (Ast.tInd (mkInd kn (#|bodies| - S i)) u).
Proof.
  intro bound. unfold template_block_values.
  assert (reversed_bound : i < #|List.rev (mapi (fun i _ => Ast.tInd (mkInd kn i) u) bodies)|).
  { now rw List.length_rev mapi_length. }
  rw (nth_error_rev _ i reversed_bound).
  rw rev_involutive List.length_rev mapi_length nth_error_mapi.
  destruct (nth_error bodies (#|bodies| - S i)) as [body|] eqn:selected; [reflexivity|].
  apply nth_error_None in selected. lia.
Qed.

Lemma template_subst_block_rel {X : Type} kn u (bodies : list X) k i :
  Ast.subst (template_block_values kn u bodies) k (Ast.tRel i) =
    name_inductive_block kn #|bodies| k u (Ast.tRel i).
Proof.
  cbn [Ast.subst name_inductive_block].
  destruct (Nat.leb_spec k i) as [lower|upper].
  - rw (proj2 (Nat.ltb_ge i k) lower).
    destruct (Nat.ltb_spec i (k + #|bodies|)) as [inside|outside].
    + rw (template_block_values_nth kn u bodies (i-k) ltac:(lia)). reflexivity.
    + assert (missing : nth_error (template_block_values kn u bodies) (i-k) = None).
      { apply nth_error_None. rw template_block_values_length. lia. }
      rw missing template_block_values_length. reflexivity.
  - rw (proj2 (Nat.ltb_lt i k) upper). reflexivity.
Qed.

Lemma template_subst_block {X : Type} kn u (bodies : list X) t k :
  Ast.subst (template_block_values kn u bodies) k t =
    name_inductive_block kn #|bodies| k u t.
Proof.
  induction t in k |- * using TemplateSyntaxEquality.term_forall_list_rect;
    cbn [Ast.subst name_inductive_block];
    unfold Ast.map_predicate, Ast.map_branch, TemplateBasicAst.map_def;
    cbn; autorewrite with map;
    unfold Ast.tCasePredProp, tCaseBrsType, tFixType in *; cbn in *;
    try (match goal with |- context [Ast.pinvert ?p] =>
      let o := fresh in set (o := Ast.pinvert p) in *; clearbody o; destruct o; cbn in * end);
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  apply template_subst_block_rel.
Qed.

Lemma template_name_block_instance kn count k u inst t :
  subst_instance inst (name_inductive_block kn count k u t) =
    name_inductive_block kn count k (subst_instance inst u) (subst_instance inst t).
Proof.
  induction t in k |- * using TemplateSyntaxEquality.term_forall_list_rect;
    cbn [subst_instance Ast.subst_instance_constr name_inductive_block];
    try rw template_subst_instance_mkApps;
    unfold Ast.map_predicate, Ast.map_branch, TemplateBasicAst.map_def;
    cbn; autorewrite with map;
    unfold Ast.tCasePredProp, tCaseBrsType, tFixType in *; cbn in *;
    try (match goal with |- context [Ast.pinvert ?p] =>
      let o := fresh in set (o := Ast.pinvert p) in *; clearbody o; destruct o; cbn in * end);
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  destruct (n <? k); [reflexivity|]. destruct (n <? k + count); reflexivity.
Qed.

Lemma template_translated_block_length kn md raw :
  trans_minductive_body kn md = Some raw ->
  #|raw.(Ast.Env.ind_bodies)| = #|md.(ind_bodies)|.
Proof.
  unfold trans_minductive_body.
  destruct (map_option_out _) as [bodies|] eqn:translated; [|discriminate].
  intro same. inversion same. cbn.
  pose proof (map_option_out_length _ _ translated) as lengths.
  rw length_map in lengths. symmetry. exact lengths.
Qed.

Lemma template_subst_context_alt values base ctx :
  template_subst_context values base ctx =
  mapi (fun i d => TemplateBasicAst.map_decl
    (Ast.subst values (base + (Nat.pred #|ctx| - i))) d) ctx.
Proof.
  induction ctx as [|d ctx ih]; [reflexivity|].
  rw mapi_cons. cbn [template_subst_context length Nat.pred Nat.sub].
  f_equal.
  - now rw Nat.add_comm.
  - rw ih. apply mapi_ext. intros i decl. f_equal. f_equal. lia.
Qed.

Lemma template_subst_block_context {X} kn inst (bodies : list X) base ctx :
  template_subst_context (template_block_values kn inst bodies) base ctx =
  name_block_context kn #|bodies| base inst ctx.
Proof.
  rw template_subst_context_alt. unfold name_block_context.
  apply mapi_ext. intros i [na [body|] A];
    unfold TemplateBasicAst.map_decl; cbn; now rw !template_subst_block.
Qed.

Lemma template_name_block_context_instance kn count base u inst ctx :
  TemplateBasicAst.map_context (subst_instance inst) (name_block_context kn count base u ctx) =
  name_block_context kn count base (subst_instance inst u)
    (TemplateBasicAst.map_context (subst_instance inst) ctx).
Proof.
  unfold name_block_context, TemplateBasicAst.map_context.
  rw map_mapi length_map mapi_map. apply mapi_ext.
  intros i [na [body|] A]; unfold TemplateBasicAst.map_decl; cbn;
    now rw !template_name_block_instance.
Qed.

(** Constructor fields contain abstract references to the mutual block.
    Restoring those references commutes with universe instantiation. *)
Theorem template_constructor_fields_restored {cf : checker_flags} {Σ : global_env_ext}
  ind inst md raw cd
  (translated : trans_minductive_body ind.(inductive_mind) md = Some raw)
  (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  template_subst_context (template_inductive_subst ind inst raw) #|md.(ind_params)|
    (TemplateBasicAst.map_context (subst_instance inst)
      (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd).(Ast.Env.cstr_args)) =
  trans_local (subst_instance inst cd.(cstr_args)).
Proof.
  unfold template_inductive_subst.
  fold (template_block_values ind.(inductive_mind) inst raw.(Ast.Env.ind_bodies)).
  rw template_subst_block_context (template_translated_block_length _ _ _ translated).
  pose proof (identity := subst_instance_id_mdecl Σ inst md consistent).
  rw -{1}identity -template_name_block_context_instance.
  destruct (translated_constructor_naming ind.(inductive_mind) #|md.(ind_bodies)|
    #|md.(ind_params)| (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) as [fields rest].
  rw fields.
  now rw trans_local_subst_instance.
Qed.

Theorem template_constructor_type_restored {cf : checker_flags} {Σ : global_env_ext}
  ind inst md raw cd
  (translated : trans_minductive_body ind.(inductive_mind) md = Some raw)
  (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  TemplateConversion.template_constructor_type ind inst raw
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) =
    trans (subst_instance inst cd.(cstr_type)).
Proof.
  unfold TemplateConversion.template_constructor_type, template_inductive_subst.
  change (Ast.subst (template_block_values ind.(inductive_mind) inst raw.(Ast.Env.ind_bodies)) 0
    (subst_instance inst (abstract_inductive_block ind.(inductive_mind) #|md.(ind_bodies)| 0
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) (trans cd.(cstr_type)))) =
    trans (subst_instance inst cd.(cstr_type))).
  rw template_subst_block (template_translated_block_length _ _ _ translated).
  pose proof (subst_instance_id_mdecl Σ inst md consistent) as identity.
  rw -{1}identity -template_name_block_instance.
  rw (name_abstract_trans _ _ _ cd.(cstr_type) 0).
  now rw trans_subst_instance.
Qed.

Section ConstructorReader.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Theorem template_infer_constructor_type universes n Γ ind k inst md id cd :
  declared_constructor Σ (ind,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  template_infer declarations universes (S n) (trans_local Γ) (Ast.tConstruct ind k inst) =
    Some (trans (subst_instance inst cd.(cstr_type))).
Proof.
  intros declared consistent.
  destruct (template_infer_bare_constructor wfΣ translated universes n Γ ind k inst md id cd declared)
    as [raw [block read]].
  rw (template_constructor_type_restored ind inst md raw cd block consistent) in read. exact read.
Qed.

Theorem template_infer_constructor_arguments universes n Γ ind k inst args md id cd :
  declared_constructor Σ (ind,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) inst ->
  template_infer declarations universes (S (S n)) (trans_local Γ) (trans (tConstruct ind k inst args)) =
    template_apply_type (template_whnf declarations universes (S n)) (trans_local Γ)
      (trans (subst_instance inst cd.(cstr_type))) (map trans args).
Proof.
  intros declared consistent.
  destruct (template_infer_constructor_spine wfΣ translated universes n Γ ind k inst args md id cd declared)
    as [raw [block read]].
  rw (template_constructor_type_restored ind inst md raw cd block consistent) in read. exact read.
Qed.
End ConstructorReader.
