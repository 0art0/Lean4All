(* Distributed under the terms of the MIT license. *)
(** Recover saturated annotated heads from erasure and an exact argument count,
    without assigning a typing declaration to symbolic marker heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySaturation.
From Stdlib Require Import Lia.
Local Open Scope type_scope.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionSimulations.
Import TemplateConversionSimulation.
Import TemplateConversionReduction TemplateConversionSpine.

(** Erasure forgets lifts, so the raw head and arguments are read through
    [template_origin_parts]; saturation bounds the arguments below the head
    by its signature count, and an exact count leaves no application. *)
Lemma nested_saturated_origin_inductive signature t ind u pre expected :
 nested_head_saturated signature t -> signature ind None = Some expected ->
 template_origin_parts t = (Ast.tInd ind u, pre) ->
 (expected <= #|pre|) * (#|pre| = expected -> (source_surface_core t = tInd ind u pre)).
Proof.
 revert pre. induction t; intros pre saturated signature_count parts;
  cbn [template_origin_parts nested_head_saturated source_surface_core trans] in *;
  try discriminate.
 all: try exact (IHt pre saturated signature_count parts).
 all: try (destruct (template_origin_parts t3) as [h pre'] eqn:inner;
   injection parts as -> <-; apply andb_true_iff in saturated as [saturated _];
   destruct (IHt3 pre' saturated signature_count eq_refl) as [bound _];
   rewrite length_app; cbn; split; [lia|intro; lia]).
 all: try (injection parts as -> -> <-; apply andb_true_iff in saturated as [count _];
   unfold nested_head_count in count; rewrite signature_count in count; apply Nat.eqb_eq in count;
   split; [lia|reflexivity]).
 all: match goal with |- context [tPrim ?q] => destruct q as [tag value]; destruct value; cbn in parts; discriminate end.
Qed.

Lemma nested_saturated_origin_constructor signature t ind c u pre expected :
 nested_head_saturated signature t -> signature ind (Some c) = Some expected ->
 template_origin_parts t = (Ast.tConstruct ind c u, pre) ->
 (expected <= #|pre|) * (#|pre| = expected -> (source_surface_core t = tConstruct ind c u pre)).
Proof.
 revert pre. induction t; intros pre saturated signature_count parts;
  cbn [template_origin_parts nested_head_saturated source_surface_core trans] in *;
  try discriminate.
 all: try exact (IHt pre saturated signature_count parts).
 all: try (destruct (template_origin_parts t3) as [h pre'] eqn:inner;
   injection parts as -> <-; apply andb_true_iff in saturated as [saturated _];
   destruct (IHt3 pre' saturated signature_count eq_refl) as [bound _];
   rewrite length_app; cbn; split; [lia|intro; lia]).
 all: try (injection parts as -> -> -> <-; apply andb_true_iff in saturated as [count _];
   unfold nested_head_count in count; rewrite signature_count in count; apply Nat.eqb_eq in count;
   split; [lia|reflexivity]).
 all: match goal with |- context [tPrim ?q] => destruct q as [tag value]; destruct value; cbn in parts; discriminate end.
Qed.

Lemma nested_origin_decompose t :
 AstUtils.decompose_app (trans t) =
 (fst (template_origin_parts t), map trans (snd (template_origin_parts t))).
Proof.
 destruct (template_origin_parts_spec t) as [head rebuilt]. rewrite rebuilt.
 apply AstUtils.decompose_app_mkApps. rewrite head. reflexivity.
Qed.

Lemma nested_saturated_inductive_readback signature t ind u rawargs expected :
 nested_head_saturated signature t -> signature ind None = Some expected -> #|rawargs|=expected ->
 AstUtils.decompose_app (trans t) = (Ast.tInd ind u,rawargs) ->
 ∑ args, (source_surface_core t=tInd ind u args) * (map trans args=rawargs).
Proof.
 intros saturated signature_count rawcount decomposed.
 rewrite nested_origin_decompose in decomposed.
 destruct (template_origin_parts t) as [h pre] eqn:parts. cbn in decomposed.
 injection decomposed as -> arguments. subst rawargs. rewrite length_map in rawcount.
 exists pre. split; [|reflexivity].
 exact (snd (nested_saturated_origin_inductive signature t ind u pre expected saturated signature_count parts) rawcount).
Qed.
Lemma nested_saturated_constructor_readback signature t ind c u rawargs expected :
 nested_head_saturated signature t -> signature ind (Some c) = Some expected -> #|rawargs|=expected ->
 AstUtils.decompose_app (trans t) = (Ast.tConstruct ind c u,rawargs) ->
 ∑ args, (source_surface_core t=tConstruct ind c u args) * (map trans args=rawargs).
Proof.
 intros saturated signature_count rawcount decomposed.
 rewrite nested_origin_decompose in decomposed.
 destruct (template_origin_parts t) as [h pre] eqn:parts. cbn in decomposed.
 injection decomposed as -> arguments. subst rawargs. rewrite length_map in rawcount.
 exists pre. split; [|reflexivity].
 exact (snd (nested_saturated_origin_constructor signature t ind c u pre expected saturated signature_count parts) rawcount).
Qed.
