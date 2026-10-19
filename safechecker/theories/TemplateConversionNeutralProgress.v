(* Distributed under the terms of the MIT license. *)
(** Neutral comparisons that follow projections make only structural
    recursive calls. Their progress does not require a type reader. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalSound.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionSpine
  TemplateMetadataCompleteness TemplateConversionCorrectness.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Fixpoint template_projection_chain (t : Ast.term) : Prop :=
  match t with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _ | Ast.tConstruct _ _ _ => True
  | Ast.tProj _ c => template_projection_chain c
  | _ => False
  end.

(** The neutral fallback also receives sorts and products. Only the
    scrutinees of projections are inspected before a head mismatch returns. *)
Fixpoint template_neutral_comparison_shape (t : Ast.term) : Prop :=
  match t with
  | Ast.tRel _ | Ast.tSort _ | Ast.tProd _ _ _ | Ast.tApp _ _
  | Ast.tConst _ _ | Ast.tInd _ _ | Ast.tConstruct _ _ _
  | Ast.tCase _ _ _ _ | Ast.tFix _ _ | Ast.tCoFix _ _ => True
  | Ast.tProj _ c => template_neutral_comparison_shape c
  | _ => False
  end.

Section RawProgress.
Context (declarations : Ast.Env.global_declarations) (constraints : UnivConstraintSet.t).
Local Abbreviation universes := (template_constraint_universes constraints).

Lemma template_neutral_projection_progress Γ p q c d :
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel Γ c d = Some answer) ->
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel Γ (Ast.tProj p c) (Ast.tProj q d) = Some answer).
Proof.
  intros [bound complete]. exists (S bound). intros [|fuel] enough; [lia|].
  cbn [template_compare_neutral].
  destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _);
    [exists true; reflexivity|].
  destruct (eqb p q); [exact (complete fuel ltac:(lia))|exists false; reflexivity].
Qed.

Lemma template_neutral_projection_mismatch_progress Γ p c u :
  template_neutral_comparison_shape u ->
  (match u with Ast.tProj _ _ => False | _ => True end) ->
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel Γ (Ast.tProj p c) u = Some answer).
Proof.
  intros shape other. destruct u; cbn [template_neutral_comparison_shape] in shape;
    try contradiction.
  all: exists 1; intros [|fuel] enough; [lia|]; cbn [template_compare_neutral];
    destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _);
    eexists; reflexivity.
Qed.

Theorem template_projection_chain_neutral_progress Γ : forall t u,
  template_projection_chain t -> template_neutral_comparison_shape u ->
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel Γ t u = Some answer).
Proof.
  fix walk 1. intros t u chain shape.
  destruct t; cbn [template_projection_chain] in chain; try contradiction.
  all: destruct u; cbn [template_neutral_comparison_shape] in shape; try contradiction.
  all: try solve [
    exists 1; intros [|fuel] enough; [lia|]; cbn [template_compare_neutral];
    destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _);
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    eexists; reflexivity].
  match goal with
  | chain : template_projection_chain ?c, shape : template_neutral_comparison_shape ?d |- _ =>
      destruct (walk c d chain shape) as [bound complete]
  end.
  exists (S bound). intros [|fuel] enough; [lia|].
  cbn [template_compare_neutral].
  destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _);
    [exists true; reflexivity|].
  destruct (eqb _ _); [exact (complete fuel ltac:(lia))|exists false; reflexivity].
Qed.
End RawProgress.

Lemma template_trans_not_projection t :
  (match t with tProj _ _ _ _ _ => False | _ => True end) ->
  match trans t with Ast.tProj _ _ => False | _ => True end.
Proof.
  destruct t; intro other; cbn [trans]; try exact I; try contradiction.
  - destruct (trans t3); exact I.
  - destruct args; exact I.
  - destruct args; exact I.
  - destruct prim as [tag value]. destruct value; exact I.
Qed.

Lemma template_trans_not_product t :
  (match t with tProd _ _ _ _ _ => False | _ => True end) ->
  match trans t with Ast.tProd _ _ _ => False | _ => True end.
Proof.
  destruct t; intro other; cbn [trans]; try exact I; try contradiction.
  - destruct (trans t3); exact I.
  - destruct args; exact I.
  - destruct args; exact I.
  - destruct prim as [tag value]. destruct value; exact I.
Qed.

Definition template_certified_neutral_shape_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_whne _ t | C.nj_type_whnf _ t _ _ | C.nj_neutral _ t _ _ _ =>
      template_neutral_comparison_shape (trans t)
  | _ => unit
  end.

Lemma template_neutral_shape_mkApps h args :
  template_neutral_comparison_shape h ->
  template_neutral_comparison_shape (Ast.mkApps h args).
Proof.
  intro shape. destruct args as [|a args]; [exact shape|].
  destruct h; exact I.
Qed.

Lemma template_certified_neutral_shape {cf : checker_flags} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_certified_neutral_shape_statement j.
Proof.
  induction cert; cbn [template_certified_neutral_shape_statement] in *; try exact tt.
  all: try exact I.
  all: try (cbn [trans]; apply template_neutral_shape_mkApps; first [exact IHcert | exact I]).
  all: try (rw trans_mkApps; apply template_neutral_shape_mkApps; exact I).
  all: first [exact IHcert | exact IHcert1 | exact IHcert4].
Qed.

Fixpoint template_projection_form (n : normal_form) : Prop :=
  match n with
  | nfRel _ | nfSort _ | nfConst _ _ => True
  | nfProj _ _ _ _ c => template_projection_form c
  | _ => False
  end.

Lemma template_projection_form_dec n : {template_projection_form n} + {~ template_projection_form n}.
Proof.
  revert n. fix decide 1. intro n. destruct n; cbn [template_projection_form];
    try (left; exact I); try (right; tauto).
  apply decide.
Defined.

Definition template_certified_projection_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_type_whnf _ t n _ | C.nj_neutral _ t n _ _ | C.nj_normal_whnf _ t n _ _ _ =>
      template_projection_form n -> template_projection_chain (trans t)
  | _ => unit
  end.

Lemma template_certified_projection {cf : checker_flags} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_certified_projection_statement j.
Proof.
  induction cert; cbn [template_certified_projection_statement] in *; try exact tt.
  all: intro chain; cbn [template_projection_form] in chain; try contradiction.
  all: first [exact I | apply IHcert1; exact chain | apply IHcert2; exact chain |
    apply IHcert4; exact chain].
Qed.

Definition template_type_without_eta {cf : checker_flags} (Σ : global_env_ext) (A : term) : Prop :=
  (match A with tProd _ _ _ _ _ => False | _ => True end) /\
  (forall i u args md id, A = tInd i u args -> declared_inductive Σ i md id -> eta_record id = false).

Definition template_projection_value_type_statement {cf : checker_flags} (Σ : global_env_ext)
  (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_normal_whnf Γ _ n A nA s => template_projection_form n ->
      (C.deep_type_whnf Σ Γ A nA s * template_type_without_eta Σ A)%type
  | _ => unit
  end.

Lemma template_projection_value_type {cf : checker_flags} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_projection_value_type_statement Σ j.
Proof.
  induction cert; cbn [template_projection_value_type_statement] in *; try exact tt.
  all: intro chain; cbn [template_projection_form] in chain; try contradiction.
  - split; [exact cert|]. split; [exact I|]. intros i u args md id impossible. discriminate impossible.
  - split; [exact cert1|]. split; assumption.
Qed.

Definition template_neutral_value_type_statement {cf : checker_flags} (Σ : global_env_ext)
  (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_normal_whnf Γ _ n A nA s => neutral_nf n = true ->
      (C.deep_type_whnf Σ Γ A nA s * template_type_without_eta Σ A)%type
  | _ => unit
  end.

Lemma template_neutral_value_type {cf : checker_flags} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_neutral_value_type_statement Σ j.
Proof.
  induction cert; cbn [template_neutral_value_type_statement] in *; try exact tt.
  all: intro neutral; cbn [neutral_nf] in neutral; try discriminate neutral.
  split; [exact cert1|]. split; assumption.
Qed.

Definition template_certified_value_shape_statement {cf : checker_flags} (Σ : global_env_ext)
  (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_normal_whnf _ t _ A _ _ =>
      template_type_without_eta Σ A -> template_neutral_comparison_shape (trans t)
  | _ => unit
  end.

Lemma template_certified_value_shape {cf : checker_flags} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_certified_value_shape_statement Σ j.
Proof.
  induction cert; cbn [template_certified_value_shape_statement] in *; try exact tt.
  all: intros [nonproduct nonrecord]; try exact I; try contradiction.
  all: try (cbn [trans]; apply template_neutral_shape_mkApps; exact I).
  all: try (rw trans_mkApps; apply template_neutral_shape_mkApps; exact I).
  - exfalso. pose proof (nonrecord ind u params mdecl idecl eq_refl (proj1 d)). congruence.
  - exact (template_certified_neutral_shape _ cert2).
Qed.

Definition template_neutral_type_head (t : Ast.term) : Prop :=
  match (AstUtils.decompose_app t).1 with
  | Ast.tRel _ | Ast.tConst _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tFix _ _ => True
  | _ => False
  end.

Definition template_source_neutral_type_head (t : term) : Prop :=
  match head t with
  | tRel _ | tConst _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ | tFix _ _ => True
  | _ => False
  end.

Lemma template_neutral_type_head_trans t :
  template_source_neutral_type_head t -> template_neutral_type_head (trans t).
Proof.
  unfold template_source_neutral_type_head, template_neutral_type_head, head.
  destruct (decompose_app t) as [h args] eqn:spine.
  rw (template_decompose_trans spine). cbn [fst].
  destruct h; cbn [template_origin_head] in *; tauto.
Qed.

Lemma template_certified_neutral_type_head_only {cf : checker_flags} {Σ : global_env_ext} Γ t :
  C.whne Σ Γ t -> template_neutral_type_head (trans t).
Proof.
  intro neutral. apply template_neutral_type_head_trans.
  change (match C.nj_whne Γ t with
    | C.nj_whne _ t => template_source_neutral_type_head t | _ => True end).
  induction neutral; cbn; try exact I.
  - change (template_source_neutral_type_head (mkApps f [mk_app_annot na sA sB A B a])).
    unfold template_source_neutral_type_head in *. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
Qed.

Lemma template_neutral_type_head_not_former t : template_neutral_type_head t ->
  match t with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end.
Proof. destruct t; cbn [template_neutral_type_head AstUtils.decompose_app]; intro shape; exact shape || exact I. Qed.

Theorem template_neutral_projection_form_progress {cf : checker_flags} {Σ : global_env_ext}
  declarations Γ t u n m A B s r
  (left : C.deep_neutral Σ Γ t n A s) (right : C.deep_neutral Σ Γ u m B r)
  (chain : template_projection_form n) :
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations (template_constraint_universes Σ) fuel
      (trans_local Γ) (trans t) (trans u) = Some answer).
Proof.
  exact (template_projection_chain_neutral_progress declarations Σ (trans_local Γ)
    (trans t) (trans u) (template_certified_projection _ left chain)
    (template_certified_neutral_shape _ right)).
Qed.
