(* Distributed under the terms of the MIT license. *)
(** Typing inversion and erased application-shape lemmas for direct checking. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICGlobalEnv
  PCUICEquality PCUICCtxInst PCUICConversionBoundary PCUICCases PCUICLiftSubst PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICSafeConversionView
  TemplateBidirectional TemplateAnnotationSearch TemplateAnnotationCompleteness
  TemplateMetadataCompleteness TemplateElaborationCompleteness
   TemplateGlobalApplicationCompleteness
  TemplateCaseCompleteness TemplateProjectionCompleteness TemplateFixpointCompleteness
   .
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma erased_application_shape t : application_shape (trans t).
Proof.
  revert t. fix ih 1. intro t. destruct t as [n|i|n args|s|S S' A|na sA sB A B|na sA sB A B b|
    na s b A body B|na sA sB A B f a|c u|ind u args|ind k u args|
    ci p c brs|pr u args s c|ds n|ds n|p];
    cbn [trans application_shape]; try exact tt.
  - exact (ih A).
  - pose proof (ih f) as shape.
    destruct (trans f); cbn [Ast.mkApps application_shape] in *;
      try (split; [reflexivity|cbn; lia]).
    destruct shape as [head arguments]. split; [exact head|].
    rw List.length_app. cbn. lia.
  - destruct (map trans args); cbn [Ast.mkApps application_shape];
      [exact tt|split; [reflexivity|cbn; lia]].
  - destruct (map trans args); cbn [Ast.mkApps application_shape];
      [exact tt|split; [reflexivity|cbn; lia]].
  - destruct p as [tag value]. destruct value; exact tt.
Qed.
