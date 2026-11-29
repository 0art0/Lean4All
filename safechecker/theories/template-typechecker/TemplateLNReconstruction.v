(* Distributed under the terms of the MIT license. *)
(** Reconstruct the annotations of the binder fragment from checked
    subterms. A caller supplies the product view and its typing premises
    when checking an application. *)

From Stdlib Require Import List BinPos.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNClosing
  TemplateLNContexts TemplateLNTyping TemplateLNReadback TemplateConversionFoundations.
Import ListNotations.

Module TemplateLNReconstruction.
Module L := TemplateLN.
Module C := TemplateLNContexts.
Import TemplateLNTyping TemplateConversionFoundations.TemplateConversionTranslation.

Section Reconstruction.
Context {cf : checker_flags} {gc : GuardChecker} (Sigma : global_env_ext).

Record annotation (delta : C.context) (Gamma : context)
  (raw raw_type : L.term) : Type := Annotate {
  annotated_term : term;
  annotated_type : term;
  annotated_typing : Sigma ⨾ Gamma ⊢ annotated_term : annotated_type;
  annotated_term_closes : trans annotated_term = L.close (C.assignment delta) raw;
  annotated_type_closes : trans annotated_type = L.close (C.assignment delta) raw_type
}.

(** A view of a checked term at a specified annotated carrier. This pins the
    codomain of a lambda or let and the argument type at an application. *)
Record checked (delta : C.context) (Gamma : context)
  (raw : L.term) (A : term) : Type := Check {
  checked_term : term;
  checked_typing : Sigma ⨾ Gamma ⊢ checked_term : A;
  checked_closes : trans checked_term = L.close (C.assignment delta) raw
}.

(** Read a reference-checked binder block in an existing realization.
    The reference checker supplies the actual well-formed extended context. *)
Lemma realizes_read_extension delta Gamma Delta start last result :
  realizes Sigma delta Gamma -> C.above start delta ->
  wf_local Sigma (Delta ++ Gamma) ->
  TemplateLNReadback.read_extension start delta (trans_local Delta) = Some (last, result) ->
  realizes Sigma result (Delta ++ Gamma).
Proof.
  intros context fresh local read.
  assert (claims : C.ordered result /\
    trans_local (Delta ++ Gamma) = C.close_context result).
  { destruct (TemplateLNReadback.read_extension_sound _ _ _ _ _
      (ordered_context _ _ _ context) fresh read)
      as [_ [_ [_ [ordered [_ erased]]]]].
    split; [exact ordered|].
    rewrite <- (erased_context _ _ _ context) in erased.
    unfold trans_local in *. rewrite map_app. symmetry. exact erased. }
  exact {| ordered_context := proj1 claims; erased_context := proj2 claims;
    wellformed_context := local |}.
Qed.

Lemma annotation_at delta Gamma raw raw_type A :
  checked delta Gamma raw A ->
  trans A = L.close (C.assignment delta) raw_type ->
  annotation delta Gamma raw raw_type.
Proof.
  intros [t typed erased] erased_type.
  exact {| annotated_term := t; annotated_type := A; annotated_typing := typed;
    annotated_term_closes := erased; annotated_type_closes := erased_type |}.
Defined.

Lemma sort_annotation delta Gamma s :
  realizes Sigma delta Gamma -> wf_sort Sigma s ->
  annotation delta Gamma (L.sort s) (L.sort (Sort.super s)).
Proof.
  intros realization sorted.
  refine {| annotated_term := tSort s; annotated_type := tSort (Sort.super s);
    annotated_typing := type_Sort Sigma Gamma s (wellformed_context _ _ _ realization) sorted |};
    reflexivity.
Defined.

Lemma variable_annotation delta Gamma x n d :
  realizes Sigma delta Gamma -> C.lookup x delta = Some (n,d) ->
  annotation delta Gamma (L.fvar x) (C.type d).
Proof.
  intros realization found.
  destruct (free_variable_typing Sigma delta Gamma x n d realization found)
    as [decl [[selected typed] erased]].
  exact {| annotated_term := tRel n; annotated_type := lift0 (S n) decl.(decl_type);
    annotated_typing := typed; annotated_term_closes := erased;
    annotated_type_closes :=
      free_variable_declared_type Sigma delta Gamma x n d decl realization found selected |}.
Defined.

Lemma constant_annotation delta Gamma cst u decl raw_type :
  realizes Sigma delta Gamma -> declared_constant Sigma cst decl ->
  consistent_instance_ext Sigma decl.(cst_universes) u ->
  trans (subst_instance u decl.(cst_type)) = L.close (C.assignment delta) raw_type ->
  annotation delta Gamma (L.constant cst u) raw_type.
Proof.
  intros realization declared instance erased_type.
  eapply annotation_at; [|exact erased_type].
  refine {| checked_term := tConst cst u |}; [|reflexivity].
  eapply type_Const; try eassumption.
  exact (wellformed_context _ _ _ realization).
Defined.

Lemma opened_erasure delta x na value raw_domain body source :
  ~ In x (C.names delta) -> L.scoped 1 body -> L.fresh x body ->
  trans source =
    L.close (C.assignment (C.Decl x na value raw_domain :: delta))
      (L.instantiate [L.fvar x] body) ->
  trans source = L.close_at 1 (C.assignment delta) body.
Proof.
  intros _ scoped fresh erased. rewrite erased, C.assignment_cons. cbn [C.name].
  now apply TemplateLNClosing.close_open_fresh.
Qed.

Lemma product_annotation delta Gamma x na raw_domain raw_codomain A sA sB :
  lift_typing typing Sigma Gamma (j_vass_s na A sA) ->
  trans A = L.close (C.assignment delta) raw_domain ->
  ~ In x (C.names delta) ->
  L.scoped 1 raw_codomain -> L.fresh x raw_codomain ->
  checked (C.Decl x na None raw_domain :: delta) (Gamma ,, vass na sA A)
    (L.instantiate [L.fvar x] raw_codomain) (tSort sB) ->
  annotation delta Gamma (L.prod na raw_domain raw_codomain)
    (L.sort (Sort.sort_of_product sA sB)).
Proof.
  intros domain erasedA unused scoped fresh [B sortedB erasedB].
  pose proof (opened_erasure delta x na None raw_domain raw_codomain B unused scoped fresh erasedB)
    as closed_codomain.
  eapply annotation_at with (A := tSort (Sort.sort_of_product sA sB)); [|reflexivity].
  refine {| checked_term := tProd na sA sB A B;
    checked_typing := type_Prod Sigma Gamma na A B sA sB domain sortedB |}.
  cbn [trans L.close L.close_at]. congruence.
Defined.

Lemma lambda_annotation delta Gamma x na raw_domain raw_codomain body A B sA sB :
  lift_typing typing Sigma Gamma (j_vass_s na A sA) ->
  trans A = L.close (C.assignment delta) raw_domain ->
  ~ In x (C.names delta) ->
  L.scoped 1 raw_codomain -> L.fresh x raw_codomain ->
  L.scoped 1 body -> L.fresh x body ->
  Sigma ⨾ Gamma ,, vass na sA A ⊢ B : tSort sB ->
  trans B = L.close (C.assignment (C.Decl x na None raw_domain :: delta))
    (L.instantiate [L.fvar x] raw_codomain) ->
  checked (C.Decl x na None raw_domain :: delta) (Gamma ,, vass na sA A)
    (L.instantiate [L.fvar x] body) B ->
  annotation delta Gamma (L.lam na raw_domain body) (L.prod na raw_domain raw_codomain).
Proof.
  intros domain erasedA unused codomain_scoped codomain_fresh scoped fresh sortedB
    erasedB [b typed erasedb].
  pose proof (opened_erasure delta x na None raw_domain raw_codomain B unused
    codomain_scoped codomain_fresh erasedB) as closed_codomain.
  pose proof (opened_erasure delta x na None raw_domain body b unused scoped fresh erasedb)
    as closed_body.
  refine {| annotated_term := tLambda na sA sB A B b;
    annotated_type := tProd na sA sB A B;
    annotated_typing := type_Lambda Sigma Gamma na A b B sA sB domain sortedB typed |};
    cbn [trans L.close L.close_at]; congruence.
Defined.

Lemma let_annotation delta Gamma x na raw_value raw_domain raw_codomain body a A B sA sB :
  lift_typing typing Sigma Gamma
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  trans A = L.close (C.assignment delta) raw_domain ->
  trans a = L.close (C.assignment delta) raw_value ->
  L.locally_closed raw_value ->
  ~ In x (C.names delta) -> L.scoped 1 body -> L.fresh x body ->
  Sigma ⨾ Gamma ,, vdef na sA a A ⊢ B : tSort sB ->
  trans B = L.close_at 1 (C.assignment delta) raw_codomain ->
  checked (C.Decl x na (Some raw_value) raw_domain :: delta)
    (Gamma ,, vdef na sA a A) (L.instantiate [L.fvar x] body) B ->
  annotation delta Gamma (L.letin na raw_value raw_domain body)
    (L.instantiate [raw_value] raw_codomain).
Proof.
  intros definition erasedA eraseda value_closed unused scoped fresh sortedB erasedB
    [b typed erasedb].
  pose proof (opened_erasure delta x na (Some raw_value) raw_domain body b unused scoped fresh erasedb)
    as closed_body.
  refine {| annotated_term := tLetIn na sA a A b B;
    annotated_type := subst [a] 0 B;
    annotated_typing := type_LetIn Sigma Gamma na a A b B sA sB definition sortedB typed |}.
  - cbn [trans L.close L.close_at]. congruence.
  - rewrite trans_subst. cbn [map]. rewrite eraseda, erasedB.
    symmetry. now apply TemplateLNClosing.close_single_substitution.
Defined.

Lemma application_annotation delta Gamma f arg na A B sA sB raw_codomain :
  lift_typing typing Sigma Gamma (j_vass_s na A sA) ->
  Sigma ⨾ Gamma ,, vass na sA A ⊢ B : tSort sB ->
  trans B = L.close_at 1 (C.assignment delta) raw_codomain ->
  L.locally_closed arg ->
  checked delta Gamma f (tProd na sA sB A B) ->
  checked delta Gamma arg A ->
  annotation delta Gamma (L.app f [arg]) (L.instantiate [arg] raw_codomain).
Proof.
  intros domain codomain erasedB closed [head typed_head erased_head] [a typed_a erased_a].
  refine {| annotated_term := tApp na sA sB A B head a;
    annotated_type := subst [a] 0 B;
    annotated_typing := type_App Sigma Gamma head na A B sA sB a
      domain codomain typed_head typed_a |}.
  - cbn [trans L.close L.close_at map]. now rewrite erased_head, erased_a.
  - rewrite trans_subst. cbn [map]. rewrite erased_a, erasedB.
    symmetry. now apply TemplateLNClosing.close_single_substitution.
Defined.

(** Import the supported part of an annotated typing witness. Readback
    checks the closing of both the source and its carrier. *)
Definition read_annotation delta Gamma source A
  (typed : Sigma ⨾ Gamma ⊢ source : A) :
  option (sigT (fun raw : L.term => sigT (fun raw_type : L.term =>
    annotation delta Gamma raw raw_type))).
Proof.
  destruct (TemplateLNReadback.read delta (trans source)) as [raw|] eqn:source_read;
    [|exact None].
  destruct (TemplateLNReadback.read delta (trans A)) as [raw_type|] eqn:type_read;
    [|exact None].
  refine (Some (existT _ raw (existT _ raw_type
    {| annotated_term := source; annotated_type := A; annotated_typing := typed |}))).
  - symmetry. exact (proj2 (TemplateLNReadback.read_sound _ _ _ source_read)).
  - symmetry. exact (proj2 (TemplateLNReadback.read_sound _ _ _ type_read)).
Defined.

End Reconstruction.
End TemplateLNReconstruction.
