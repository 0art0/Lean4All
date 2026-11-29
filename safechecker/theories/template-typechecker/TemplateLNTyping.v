(* Distributed under the terms of the MIT license. *)
(** Typed realization is an explicit witness, never inferred from names or
    closing syntax. Declaration order and all PCUIC annotations are retained. *)
From Stdlib Require Import List Arith BinPos.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNContexts
  TemplateConversionFoundations.
Import ListNotations.

Module TemplateLNTyping.
Module L := TemplateLN.
Module C := TemplateLNContexts.
Module P := PCUICAst.
Import TemplateConversionFoundations.TemplateConversionTranslation.

Section TypedContexts.
Context {cf : checker_flags} {gc : GuardChecker}.
Context (Sigma : global_env_ext).

Record realizes (delta : C.context) (Gamma : context) : Type := Realizes {
  ordered_context : C.ordered delta;
  erased_context : trans_local Gamma = C.close_context delta;
  wellformed_context : wf_local Sigma Gamma
}.

Lemma realizes_empty : realizes [] [].
Proof. constructor; constructor. Qed.

Lemma realizes_assumption delta Gamma x na A sourceA s :
  realizes delta Gamma ->
  ~ In x (C.names delta) -> C.valid delta A ->
  trans sourceA = L.close (C.assignment delta) A ->
  Sigma ⨾ Gamma ⊢ sourceA : tSort s ->
  relevance_of_sort s = na.(binder_relevance) ->
  realizes (C.Decl x na None A :: delta) (vass na s sourceA :: Gamma).
Proof.
  intros [ordered erased local] unused valid source sorted relevance.
  constructor.
  - constructor; [exact ordered|exact unused|exact valid|exact I].
  - change (TemplateBasicAst.mkdecl na None (trans sourceA) :: trans_local Gamma =
      TemplateBasicAst.mkdecl na None (L.close (C.assignment delta) A) :: C.close_context delta).
    now rewrite source, erased.
  - apply (All_local_env_snoc local). cbn.
    refine (tt, (s; (sorted, box (conj eq_refl _)))). exact relevance.
Qed.

Lemma realizes_definition delta Gamma x na value A source_value sourceA s :
  realizes delta Gamma ->
  ~ In x (C.names delta) -> C.valid delta A -> C.valid delta value ->
  trans sourceA = L.close (C.assignment delta) A ->
  trans source_value = L.close (C.assignment delta) value ->
  Sigma ⨾ Gamma ⊢ sourceA : tSort s ->
  relevance_of_sort s = na.(binder_relevance) ->
  Sigma ⨾ Gamma ⊢ source_value : sourceA ->
  realizes (C.Decl x na (Some value) A :: delta) (vdef na s source_value sourceA :: Gamma).
Proof.
  intros [ordered erased local] unused validA valid_value sourceA_eq source_value_eq
    sorted relevance typed.
  constructor.
  - constructor; assumption.
  - change (TemplateBasicAst.mkdecl na (Some (trans source_value)) (trans sourceA) :: trans_local Gamma =
      TemplateBasicAst.mkdecl na (Some (L.close (C.assignment delta) value))
        (L.close (C.assignment delta) A) :: C.close_context delta).
    now rewrite sourceA_eq, source_value_eq, erased.
  - apply (All_local_env_snoc local). cbn.
    refine (typed, (s; (sorted, box (conj eq_refl _)))). exact relevance.
Qed.

(** Every successful LN lookup has an actual source declaration at precisely
    the same de Bruijn index, including its source sort/body annotations. *)
Lemma realizes_lookup delta Gamma x n d : realizes delta Gamma ->
  C.lookup x delta = Some (n,d) ->
  { decl : context_decl &
    (nth_error Gamma n = Some decl) *
    (BasicAst.decl_name decl = C.binder d) }%type.
Proof.
  intros realization selected.
  destruct (C.lookup_closed x delta n d selected) as [raw [found label]].
  rewrite <- (erased_context _ _ realization) in found.
  unfold trans_local in found. rewrite nth_error_map in found.
  destruct (nth_error Gamma n) as [decl|] eqn:actual; cbn in found; [|discriminate].
  inversion found; subst raw. exists decl. split; [reflexivity|exact label].
Qed.

Lemma free_variable_typing delta Gamma x n d : realizes delta Gamma ->
  C.lookup x delta = Some (n,d) ->
  { decl : context_decl &
    (nth_error Gamma n = Some decl) *
    (Sigma ⨾ Gamma ⊢ tRel n : lift0 (S n) decl.(decl_type)) *
    (trans (tRel n) = L.close (C.assignment delta) (L.fvar x)) }%type.
Proof.
  intros realization selected.
  destruct (realizes_lookup delta Gamma x n d realization selected) as [decl [found label]].
  exists decl. split; [split|].
  - exact found.
  - econstructor; [exact (wellformed_context _ _ realization)|exact found].
  - change (Ast.tRel n = Ast.tRel (C.position x delta)).
    destruct (C.lookup_position x delta n d selected) as [offset _]. now rewrite offset.
Qed.

(** Reading a local definition is the existing annotated delta rule; LN
    syntax or a cache lookup is never substituted for its typing premises. *)
Lemma free_definition_conversion delta Gamma x n d decl source_body :
  realizes delta Gamma -> C.lookup x delta = Some (n,d) ->
  nth_error Gamma n = Some decl -> decl.(decl_body) = Some source_body ->
  Sigma ⨾ Gamma ⊢ tRel n ≡ lift0 (S n) source_body : lift0 (S n) decl.(decl_type).
Proof.
  intros realization selected found defined.
  eapply conv_rel; [exact (wellformed_context _ _ realization)|exact found|exact defined].
Qed.


Lemma realizes_lookup_older_tail delta Gamma x n d decl :
  realizes delta Gamma -> C.lookup x delta = Some (n,d) ->
  nth_error Gamma n = Some decl ->
  trans_decl decl = C.close_declaration (skipn (S n) delta) d.
Proof.
  intros context selected found.
  destruct (C.lookup_older_tail x delta n d (ordered_context _ _ context) selected)
    as [expected _].
  rewrite <- (erased_context _ _ context) in expected.
  unfold trans_local in expected. rewrite nth_error_map, found in expected.
  change (Some (trans_decl decl) = Some (C.close_declaration (skipn (S n) delta) d)) in expected.
  exact (f_equal (fun c => match c with Some d => d | None => trans_decl decl end) expected).
Qed.

Lemma free_variable_declared_type delta Gamma x n d decl :
  realizes delta Gamma -> C.lookup x delta = Some (n,d) ->
  nth_error Gamma n = Some decl ->
  trans (lift0 (S n) decl.(decl_type)) = L.close (C.assignment delta) (C.type d).
Proof.
  intros context selected found.
  pose proof (realizes_lookup_older_tail delta Gamma x n d decl context selected found)
    as erased.
  apply (f_equal TemplateBasicAst.decl_type) in erased.
  change (trans decl.(decl_type) =
    L.close (C.assignment (skipn (S n) delta)) (C.type d)) in erased.
  destruct (C.lookup_older_tail x delta n d (ordered_context _ _ context) selected)
    as [_ [valid _]].
  rewrite trans_lift, erased. symmetry.
  now apply C.close_from_older_tail; [apply (ordered_context _ _ context)|].
Qed.

Lemma free_definition_stored_body delta Gamma x n d decl value :
  realizes delta Gamma -> C.lookup x delta = Some (n,d) ->
  nth_error Gamma n = Some decl -> C.body d = Some value ->
  { b : term & (decl.(decl_body) = Some b) *
    (trans (lift0 (S n) b) = L.close (C.assignment delta) value) }%type.
Proof.
  intros context selected found stored.
  pose proof (realizes_lookup_older_tail delta Gamma x n d decl context selected found)
    as erased.
  apply (f_equal TemplateBasicAst.decl_body) in erased.
  change (option_map trans decl.(decl_body) =
    option_map (L.close (C.assignment (skipn (S n) delta))) (C.body d)) in erased.
  rewrite stored in erased.
  destruct decl.(decl_body) as [b|] eqn:defined; [|discriminate].
  injection erased as erased. exists b. split; [reflexivity|].
  destruct (C.lookup_older_tail x delta n d (ordered_context _ _ context) selected)
    as [_ [_ valid]].
  rewrite stored in valid.
  rewrite trans_lift, erased. symmetry.
  now apply C.close_from_older_tail; [apply (ordered_context _ _ context)|].
Qed.

End TypedContexts.
End TemplateLNTyping.
