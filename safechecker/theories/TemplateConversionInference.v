(* Distributed under the terms of the MIT license. *)
(** Equations for the bare type reader on erased binders and recursive blocks.
    Premises describe smaller-budget calls, so these lemmas can be used by
    simulation induction without assuming exact source annotation recovery. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_apply_type_append head Γ A xs ys :
  template_apply_type head Γ A (xs ++ ys) =
  match template_apply_type head Γ A xs with
  | Some B => template_apply_type head Γ B ys
  | None => None
  end.
Proof.
  induction xs as [|a xs ih] in A |- *; [reflexivity|].
  cbn [app template_apply_type]. destruct (head Γ A) as [B|]; [|reflexivity].
  destruct B; try reflexivity. apply ih.
Qed.

Lemma template_apply_type_success_split head Γ A xs ys C :
  template_apply_type head Γ A (xs ++ ys) = Some C ->
  {B : Ast.term & (template_apply_type head Γ A xs = Some B) *
    (template_apply_type head Γ B ys = Some C)}.
Proof.
  rw template_apply_type_append.
  destruct (template_apply_type head Γ A xs) as [B|] eqn:prefix; [|discriminate].
  intro suffix. exists B. split; [reflexivity|exact suffix].
Qed.

Section Reader.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Local Abbreviation infer := (template_infer declarations universes).
Local Abbreviation head := (template_whnf declarations universes).
Local Abbreviation sort_of := (template_sort declarations universes).

(** Flattening preserves the intermediate inferred type. When the source
    already has an application spine its prefix is read at the same budget;
    all head exposures still use the smaller budget. *)
Lemma template_infer_append n Γ f args : args <> [] ->
  infer (S n) Γ (Ast.mkApps f args) =
  match (if Ast.isApp f then infer (S n) Γ f else infer n Γ f) with
  | Some A => template_apply_type (head n) Γ A args
  | None => None
  end.
Proof.
  intros nonempty. destruct args as [|a args]; [contradiction|].
  destruct f; try reflexivity.
  cbn [Ast.mkApps Ast.isApp].
  rw !template_infer_next /template_infer_step.
  cbn -[template_apply_type template_infer template_whnf].
  destruct (infer n Γ f); [apply template_apply_type_append|reflexivity].
Qed.

Lemma template_infer_trans_application n Γ na sA sB A B f a C
    na' sA' sB' A' B' :
  infer (if Ast.isApp (trans f) then S n else n) (trans_local Γ) (trans f) = Some (trans C) ->
  head n (trans_local Γ) (trans C) = Some (trans (tProd na' sA' sB' A' B')) ->
  infer (S n) (trans_local Γ) (trans (tApp na sA sB A B f a)) =
    Some (trans (subst0 [a] B')).
Proof.
  intros read exposed. change (infer (S n) (trans_local Γ)
    (Ast.mkApps (trans f) [trans a]) = Some (trans (subst0 [a] B'))).
  rw (template_infer_append n (trans_local Γ) (trans f) [trans a] ltac:(discriminate)).
  destruct (Ast.isApp (trans f)); rw read; cbn [template_apply_type];
    rw exposed; cbn; now rw trans_subst.
Qed.

Lemma template_infer_trans_sort n Γ s :
  infer (S n) (trans_local Γ) (trans (tSort s)) = Some (trans (tSort (Sort.super s))).
Proof. reflexivity. Qed.

Lemma template_infer_trans_lambda n Γ na sA sB A cached body C sC :
  infer n (trans_local (Γ ,, vass na sA A)) (trans body) = Some (trans C) ->
  infer (S n) (trans_local Γ) (trans (tLambda na sA sB A cached body)) =
    Some (trans (tProd na sA sC A C)).
Proof.
  intro found. rw trans_local_assumption in found.
  rw template_infer_next /template_infer_step /= found. reflexivity.
Qed.

Lemma template_infer_trans_let n Γ na sA a A body cached C :
  infer n (trans_local (Γ ,, vdef na sA a A)) (trans body) = Some (trans C) ->
  infer (S n) (trans_local Γ) (trans (tLetIn na sA a A body cached)) =
    Some (trans (subst0 [a] C)).
Proof.
  intro found. rw trans_local_definition in found.
  rw template_infer_next /template_infer_step /= found /= trans_subst. reflexivity.
Qed.

Lemma template_infer_trans_product n Γ na sA sB A B readA readB :
  sort_of n (trans_local Γ) (trans A) = Some readA ->
  sort_of n (trans_local (Γ ,, vass na sA A)) (trans B) = Some readB ->
  infer (S n) (trans_local Γ) (trans (tProd na sA sB A B)) =
    Some (trans (tSort (Sort.sort_of_product readA readB))).
Proof.
  intros domain codomain. rw trans_local_assumption in codomain.
  rw template_infer_next /template_infer_step /= domain codomain. reflexivity.
Qed.

Lemma template_infer_trans_fix n Γ ds idx d :
  nth_error ds idx = Some d ->
  infer (S n) (trans_local Γ) (trans (tFix ds idx)) = Some (trans d.(dtype)).
Proof.
  intro selected. rw template_infer_next /template_infer_step /= nth_error_map selected. reflexivity.
Qed.

Lemma template_infer_trans_cofix n Γ ds idx d :
  nth_error ds idx = Some d ->
  infer (S n) (trans_local Γ) (trans (tCoFix ds idx)) = Some (trans d.(dtype)).
Proof.
  intro selected. rw template_infer_next /template_infer_step /= nth_error_map selected. reflexivity.
Qed.

Lemma template_sort_from_inferred_sort n Γ A s :
  infer (S n) (trans_local Γ) (trans A) = Some (trans (tSort s)) ->
  sort_of (S (S n)) (trans_local Γ) (trans A) = Some s.
Proof. intro found. rw template_sort_next found. reflexivity. Qed.

Lemma template_whnf_trans_local_definition n Γ i d body :
  nth_error Γ i = Some d -> d.(decl_body) = Some body ->
  head (S n) (trans_local Γ) (trans (tRel i)) =
    head n (trans_local Γ) (trans (lift (S i) 0 body)).
Proof.
  intros found definition.
  change (match nth_error (trans_local Γ) i with
    | Some d => match d.(TemplateBasicAst.decl_body) with
      | Some b => head n (trans_local Γ) (Ast.lift (S i) 0 b)
      | None => Some (Ast.tRel i) end
    | None => None end = head n (trans_local Γ) (trans (lift (S i) 0 body))).
  rw /trans_local nth_error_map found /= /trans_decl /= definition /= trans_lift. reflexivity.
Qed.

Lemma template_whnf_trans_let n Γ na sA a A body cached :
  head (S n) (trans_local Γ) (trans (tLetIn na sA a A body cached)) =
    head n (trans_local Γ) (trans (subst0 [a] body)).
Proof. rw trans_subst. reflexivity. Qed.

Lemma template_whnf_trans_beta n Γ na sA sB A B body a :
  head (S (S n)) (trans_local Γ)
    (trans (tApp na sA sB A B (tLambda na sA sB A B body) a)) =
  head (S n) (trans_local Γ) (trans (subst0 [a] body)).
Proof. rw trans_subst. reflexivity. Qed.

(** The bound for a binder is obtained from the bound for its body. It is
    uniform for every larger fuel value, rather than a successful sample run. *)
Lemma template_infer_lambda_eventually Γ na sA sB A cached body C sC :
  eventually (fun n => infer n (trans_local (Γ ,, vass na sA A)) (trans body) = Some (trans C)) ->
  eventually (fun n => infer n (trans_local Γ) (trans (tLambda na sA sB A cached body)) =
    Some (trans (tProd na sA sC A C))).
Proof.
  intros [bound complete]. exists (S bound). intros [|n] enough; [lia|].
  apply template_infer_trans_lambda. apply complete. lia.
Qed.

Lemma template_infer_let_eventually Γ na sA a A body cached C :
  eventually (fun n => infer n (trans_local (Γ ,, vdef na sA a A)) (trans body) = Some (trans C)) ->
  eventually (fun n => infer n (trans_local Γ) (trans (tLetIn na sA a A body cached)) =
    Some (trans (subst0 [a] C))).
Proof.
  intros [bound complete]. exists (S bound). intros [|n] enough; [lia|].
  apply template_infer_trans_let. apply complete. lia.
Qed.

Lemma template_infer_product_eventually Γ na sA sB A B readA readB :
  eventually (fun n => sort_of n (trans_local Γ) (trans A) = Some readA) ->
  eventually (fun n => sort_of n (trans_local (Γ ,, vass na sA A)) (trans B) = Some readB) ->
  eventually (fun n => infer n (trans_local Γ) (trans (tProd na sA sB A B)) =
    Some (trans (tSort (Sort.sort_of_product readA readB)))).
Proof.
  intros domain codomain. destruct (eventually_pair _ _ domain codomain) as [bound complete].
  exists (S bound). intros [|n] enough; [lia|].
  destruct (complete n ltac:(lia)) as [left right]. now apply template_infer_trans_product.
Qed.

End Reader.
