(* Distributed under the terms of the MIT license. *)
(** Positivity under replacement of a nonrecursive parameter telescope. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICLiftSubst PCUICClosed.
From MetaRocq.SafeChecker Require Import PCUICConstructorType
  PCUICPositivityPreservation PCUICPositivitySubstitution.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Keep the positions of assumptions and local definitions. Their types,
    values, names and sort annotations may change. *)
Definition same_context_definition_shape :=
  All2 (fun d d' : context_decl =>
    isSome d.(decl_body) = isSome d'.(decl_body)).

Lemma same_context_definition_shape_map Γ Γ'
    (shape : same_context_definition_shape Γ Γ') :
  map (fun d => isSome d.(decl_body)) Γ = map (fun d => isSome d.(decl_body)) Γ'.
Proof.
  induction shape as [|d d' Γ Γ' heads tail ih]; cbn; [reflexivity|]. now rw heads ih.
Qed.

Lemma same_context_definition_shape_from_map Γ Γ'
    (shape : map (fun d => isSome d.(decl_body)) Γ =
      map (fun d => isSome d.(decl_body)) Γ') :
  same_context_definition_shape Γ Γ'.
Proof.
  induction Γ as [|d Γ ih] in Γ', shape |- *;
    destruct Γ' as [|d' Γ']; cbn in shape; try discriminate.
  - constructor.
  - injection shape as heads tails. constructor; [exact heads|now apply ih].
Qed.

Lemma positive_constructor_context_length kn md i Γ t
    (positive : positive_cstr kn md i Γ t) Γ' (lengths : #|Γ| = #|Γ'|) :
  positive_cstr kn md i Γ' t.
Proof.
  eapply positive_constructor_block_transport; [reflexivity| |exact positive|exact lengths].
  apply All2_refl. intros. reflexivity.
Qed.

(** Closure and occurrence absence replace exact parameter-field agreement.
    Local definitions are opened using substitution reflection and contracted
    again after rebuilding the telescope. *)
Theorem positive_constructor_prefix_reannotation kn md i Δ Δ'
    (shape : same_context_definition_shape Δ Δ') :
  forall Γ Γ' s s' t, #|Γ| = #|Γ'| ->
    test_context (no_ind_occ kn) Δ -> test_context (no_ind_occ kn) Δ' ->
    closedn #|Γ| (it_mkProd_or_LetIn Δ s t) ->
    closedn #|Γ'| (it_mkProd_or_LetIn Δ' s' t) ->
    positive_cstr kn md i Γ (it_mkProd_or_LetIn Δ s t) ->
    positive_cstr kn md i Γ' (it_mkProd_or_LetIn Δ' s' t).
Proof.
  enough (complete : forall n Δ Δ', #|Δ| <= n -> same_context_definition_shape Δ Δ' ->
    forall Γ Γ' s s' t, #|Γ| = #|Γ'| ->
      test_context (no_ind_occ kn) Δ -> test_context (no_ind_occ kn) Δ' ->
      closedn #|Γ| (it_mkProd_or_LetIn Δ s t) ->
      closedn #|Γ'| (it_mkProd_or_LetIn Δ' s' t) ->
      positive_cstr kn md i Γ (it_mkProd_or_LetIn Δ s t) ->
      positive_cstr kn md i Γ' (it_mkProd_or_LetIn Δ' s' t)).
  { exact (complete #|Δ| Δ Δ' (Nat.le_refl _) shape). }
  clear Δ Δ' shape. intros n. induction n as [|n ih];
    intros Δ Δ' bound shape Γ Γ' s s' t lengths absent absent' closed closed' positive.
  - destruct Δ; [|cbn in bound; lia]. depelim shape.
    exact (positive_constructor_context_length _ _ _ _ _ positive _ lengths).
  - destruct Δ using rev_case.
    + depelim shape. exact (positive_constructor_context_length _ _ _ _ _ positive _ lengths).
    + destruct Δ' using rev_case.
      * pose proof (All2_length shape). rw length_app in H. cbn in H. lia.
      * pose proof (reversed := All2_rev _ _ _ _ _ shape).
        rw !List.rev_app_distr in reversed. cbn in reversed. depelim reversed.
        pose proof (tail := All2_rev _ _ _ _ _ reversed). rw !List.rev_involutive in tail.
        rw !it_mkProd_or_LetIn_app in positive, closed, closed' |- *.
        rw test_context_app in absent. rw test_context_app in absent'.
        move/andP: absent=> [fields absent]. move/andP: absent'=> [fields' absent'].
        destruct x as [na [b|] A sd], x0 as [na' [b'|] A' sd']; cbn in e; try discriminate;
          cbn in positive, closed, closed', fields, fields' |- *; depelim positive.
        -- move/andP: closed=> [/andP [/andP [value_closed _] body_closed] _].
           move/andP: closed'=> [/andP [/andP [value_closed' _] body_closed'] _].
           unfold test_decl in fields, fields'. cbn in fields, fields'.
           move/andP: fields=> [value_absent _].
           move/andP: fields'=> [value_absent' _].
           pose proof (opened := positive_constructor_substitution_reflect _ _ _ _ _ positive
             (Γ ,, vdef na sd b A) [b] 0 (it_mkProd_or_LetIn Δ s t)
             body_closed ltac:(cbn; lia) ltac:(cbn; now rw value_absent) eq_refl).
           pose proof (rebuilt := ih Δ Δ' ltac:(rw length_app in bound; cbn in bound; lia)
             tail (Γ ,, vdef na sd b A) (Γ' ,, vdef na' sd' b' A') s s' t
             ltac:(cbn; now rw lengths) absent absent' body_closed body_closed' opened).
           apply pos_let.
           exact (positive_constructor_substitution _ _ _ _ _ rebuilt Γ' [b'] 0 #|Γ'|
             ltac:(cbn; lia) ltac:(lia) ltac:(cbn; now rw value_closed' value_absent')).
        -- move/andP: closed=> [_ body_closed].
           move/andP: closed'=> [type_closed' body_closed'].
           unfold test_decl in fields'. cbn in fields'.
           rename fields' into type_absent'.
           apply pos_ass.
           ++ apply pos_arg_closed. unfold no_block_occ. now rw type_closed' type_absent'.
           ++ exact (ih Δ Δ' ltac:(rw length_app in bound; cbn in bound; lia)
                tail (Γ ,, vass na sd A) (Γ' ,, vass na' sd' A') s s' t
                ltac:(cbn; now rw lengths) absent absent' body_closed body_closed' positive).
Qed.

Lemma same_context_definition_shape_variables Γ Γ' k
    (shape : same_context_definition_shape Γ Γ') :
  to_extended_list_k Γ k = to_extended_list_k Γ' k.
Proof.
  unfold to_extended_list_k.
  generalize (@nil term). induction shape as [|d d' Γ Γ' bodies tail ih] in k |- *;
    intros acc; cbn; [reflexivity|].
  destruct d as [na [b|] A s], d' as [na' [b'|] A' s'];
    cbn in bodies; try discriminate; cbn; now rw ih.
Qed.

Theorem positive_canonical_parameter_reannotation kn md i params params' args indices s
    (shape : same_context_definition_shape params params')
    (source_absent : test_context (no_ind_occ kn) params)
    (target_absent : test_context (no_ind_occ kn) params')
    (target_closed : closed_ctx params')
    (source_closed : closedn 0
      (cstr_canonical (abstract_ind_instance md) kn i params args indices s))
    (positive : positive_cstr kn md i []
      (cstr_canonical (abstract_ind_instance md) kn i params args indices s)) :
  positive_cstr kn md i []
    (cstr_canonical (abstract_ind_instance md) kn i params' args indices s).
Proof.
  unfold cstr_canonical in source_closed, positive |- *.
  rw -(same_context_definition_shape_variables _ _ _ shape).
  assert (target_type_closed : closedn 0
    (it_mkProd_or_LetIn params' (it_sort_of_prod args s)
      (it_mkProd_or_LetIn args s
        (tInd (mkInd kn i) (abstract_ind_instance md)
          (to_extended_list_k params #|args| ++ indices))))).
  { rw closedn_it_mkProd_or_LetIn in source_closed. rw closedn_it_mkProd_or_LetIn.
    move/andP: source_closed=> [_ body_closed]. apply/andP; split; [exact target_closed|].
    now rw -(All2_length shape). }
  exact (positive_constructor_prefix_reannotation _ _ _ _ _ shape [] [] _ _ _ eq_refl
    source_absent target_absent source_closed target_type_closed positive).
Qed.
