(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool Lia Arith.Wf_nat.
From Equations.Prop Require Import DepElim.
From MetaRocq.Common Require Import BasicAst Universes Reflect.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionDeltaFreeWork.
From Partial Require Import Util PFix.
Import ListNotations.

(** Compare measured requests across changes to ambient binder names.
    The operand syntax, declaration types and bodies, and binder relevance
    all stay fixed. *)
Module CountedContextNames.
Module B := TemplateBasicAst.
Module E := Ast.Env.
Module TP := TemplatePartial.
Module TS := TemplateSplit.

Definition forget_context_names (Γ : E.context) : E.context :=
  map (fun d => B.mkdecl (map_binder_annot (fun _ => nAnon) d.(B.decl_name))
    d.(B.decl_body) d.(B.decl_type)) Γ.

Lemma forget_context_names_app Γ Δ fields :
  forget_context_names Γ = forget_context_names Δ ->
  forget_context_names (fields ++ Γ) = forget_context_names (fields ++ Δ).
Proof. unfold forget_context_names. rewrite !List.map_app. intro same. exact (f_equal (List.app _) same). Qed.

Lemma forget_context_names_lookup Γ Δ index {X} (f : option Ast.term -> Ast.term -> X) :
  forget_context_names Γ = forget_context_names Δ ->
  option_map (fun d => f d.(B.decl_body) d.(B.decl_type)) (nth_error Γ index) =
  option_map (fun d => f d.(B.decl_body) d.(B.decl_type)) (nth_error Δ index).
Proof.
  intro same.
  pose proof (selected := f_equal (fun ctx => nth_error ctx index) same).
  unfold forget_context_names in selected. rewrite !List.nth_error_map in selected.
  apply (f_equal (option_map (fun d => f d.(B.decl_body) d.(B.decl_type)))) in selected.
  cbv beta in selected.
  assert (unchanged : forall d : option (B.context_decl Ast.term),
    option_map (fun d => f d.(B.decl_body) d.(B.decl_type))
      (option_map (fun d => B.mkdecl (map_binder_annot (fun _ => nAnon) d.(B.decl_name))
        d.(B.decl_body) d.(B.decl_type)) d) =
    option_map (fun d => f d.(B.decl_body) d.(B.decl_type)) d).
  { intros [decl|]; reflexivity. }
  rewrite !unchanged in selected. exact selected.
Qed.

Definition forget_local_request q :=
  match q with
  | request_whnf Γ t => request_whnf (forget_context_names Γ) t
  | request_infer Γ t => request_infer (forget_context_names Γ) t
  | request_sort Γ t => request_sort (forget_context_names Γ) t
  | request_compare Γ A s t u => request_compare (forget_context_names Γ) A s t u
  | request_neutral Γ t u => request_neutral (forget_context_names Γ) t u
  end.

Definition forget_split_request q :=
  match q with
  | split_local q => split_local (forget_local_request q)
  | split_compare Γ A s Δ B r t u =>
      split_compare (forget_context_names Γ) A s (forget_context_names Δ) B r t u
  | split_neutral Γ Δ t u =>
      split_neutral (forget_context_names Γ) (forget_context_names Δ) t u
  end.

Definition move_response q q' (same : forget_split_request q = forget_split_request q') :
  template_split_response q -> template_split_response q'.
Proof.
  destruct q as [q| |], q' as [q'| |]; try destruct q; try destruct q';
    first [exact (fun x => x) | discriminate same].
Defined.

Lemma move_response_refl q (x : template_split_response q) :
  move_response q q eq_refl x = x.
Proof. destruct q as [q| |]; try destruct q; reflexivity. Qed.

(** Relate recursive computations one action at a time. Corresponding calls
    return the same value at request indices that differ only by context names. *)
Inductive actions_upto_context_names {X} :
    orec template_split_request template_split_response X ->
    orec template_split_request template_split_response X -> Prop :=
| context_names_return (x : X) : actions_upto_context_names (o_ret x) (o_ret x)
| context_names_guard (P : hProp) left right :
    (forall p, actions_upto_context_names (left p) (right p)) ->
    actions_upto_context_names (o_grd P left) (o_grd P right)
| context_names_request q q' left right
    (same : forget_split_request q = forget_split_request q') :
    (forall x, actions_upto_context_names (left x) (right (move_response q q' same x))) ->
    actions_upto_context_names (o_rec q left) (o_rec q' right).

Lemma actions_upto_context_names_refl {X} (action : orec template_split_request template_split_response X) :
  actions_upto_context_names action action.
Proof.
  induction action as [x | P next IH | q next IH].
  - constructor.
  - now constructor.
  - apply (context_names_request q q next next eq_refl).
    intro x. rewrite move_response_refl. apply IH.
Qed.

Lemma actions_upto_context_names_bind {X Y} left right
    (next next' : X -> orec template_split_request template_split_response Y) :
  actions_upto_context_names left right ->
  (forall x, actions_upto_context_names (next x) (next' x)) ->
  actions_upto_context_names (orec_bind left next) (orec_bind right next').
Proof.
  intros related continuations.
  induction related; cbn.
  - apply continuations.
  - now constructor.
  - eapply context_names_request with (same := same). assumption.
Qed.

Section Replay.
Import TemplateDeltaFreeWork.
Context (source target : forall q, template_split_response q -> nat -> Prop).

Lemma weighted_upto_context_names {X} (left right : orec template_split_request template_split_response X)
    result work :
  actions_upto_context_names left right ->
  weighted source left result work ->
  (forall q q' (same : forget_split_request q = forget_split_request q') value called,
      called < work -> source q value called -> target q' (move_response q q' same value) called) ->
  weighted target right result work.
Proof.
  intros related. induction related in result, work |- *.
  - now intro measured; depelim measured; constructor.
  - intros measured replay. depelim measured. econstructor.
    eapply H0; [exact measured|]. intros. eapply replay; [lia|eassumption].
  - intros measured replay. depelim measured.
    eapply weighted_call with (value := move_response _ _ same value) (called := called).
    + eapply replay; [lia|eassumption].
    + eapply H0; [exact measured|]. intros. eapply replay; [lia|eassumption].
Qed.
End Replay.

Lemma forget_context_names_cons Γ Δ d :
  forget_context_names Γ = forget_context_names Δ ->
  forget_context_names (d :: Γ) = forget_context_names (d :: Δ).
Proof. intro same. exact (f_equal (cons _) same). Qed.

Lemma split_bind_upto_context_names {X Y} left right (next next' : X -> TS.action Y) :
  actions_upto_context_names left right ->
  (forall x, actions_upto_context_names (next x) (next' x)) ->
  actions_upto_context_names (TS.bind left next) (TS.bind right next').
Proof.
  intros tree cont. apply actions_upto_context_names_bind; [exact tree|].
  intros [x|]; [apply cont|constructor].
Qed.

Lemma split_and_then_upto_context_names left right next next' :
  actions_upto_context_names left right ->
  (forall x, actions_upto_context_names (next x) (next' x)) ->
  actions_upto_context_names (TS.and_then left next) (TS.and_then right next').
Proof.
  intros tree cont. apply split_bind_upto_context_names; [exact tree|].
  intros []; [apply cont|constructor].
Qed.

Local Ltac solve_context_names :=
  first [assumption | reflexivity
        | apply forget_context_names_cons; assumption
        | apply forget_context_names_app; assumption].

Local Ltac split_request_names :=
  unfold TS.head, TS.infer, TS.sort_of, TS.types, TS.compare, TS.neutral;
  lazymatch goal with
  | |- actions_upto_context_names (o_rec ?q ?next) (o_rec ?q' ?next') =>
    let same := fresh "same_request" in
    assert (same : forget_split_request q = forget_split_request q') by
      (cbn [forget_split_request forget_local_request];
       first [solve_context_names | f_equal; try (f_equal; solve_context_names); solve_context_names]);
    apply (context_names_request q q' next next' same);
    intro response; cbn [move_response]; constructor
  end.

Local Ltac split_name_step :=
  first
   [ solve [apply actions_upto_context_names_refl]
   | solve [split_request_names]
   | progress (apply split_and_then_upto_context_names; [|intro])
   | progress (apply split_bind_upto_context_names; [|intro])
   | lazymatch goal with
     | |- actions_upto_context_names ?source _ =>
         lazymatch source with
         | context [match ?value with _ => _ end] => destruct value
         end
     end ].


Lemma split_arguments_names Γ Γ' Δ Δ' :
  forget_context_names Γ = forget_context_names Γ' ->
  forget_context_names Δ = forget_context_names Δ' ->
  forall xs ys A B,
    actions_upto_context_names (TS.arguments Γ Δ A B xs ys) (TS.arguments Γ' Δ' A B xs ys).
Proof.
  intros sameL sameR xs. induction xs as [|x xs IH]; intros [|y ys] A B;
    cbn [TS.arguments]; try constructor.
  apply split_bind_upto_context_names; [split_request_names|].
  intro lhs. apply split_bind_upto_context_names; [split_request_names|].
  intro rhs. destruct lhs; try (destruct rhs; constructor).
  destruct rhs; try constructor.
  destruct (ReflectEq.eqb _ _); [apply split_and_then_upto_context_names|constructor].
  - split_request_names.
  - intros []. apply IH.
Qed.

Lemma split_telescope_names Γ Γ' Δ Δ' :
  forget_context_names Γ = forget_context_names Γ' ->
  forget_context_names Δ = forget_context_names Δ' ->
  forall telescope telescope' xs ys values values',
    actions_upto_context_names (TS.telescope Γ Δ values values' telescope telescope' xs ys)
      (TS.telescope Γ' Δ' values values' telescope telescope' xs ys).
Proof.
  intros sameL sameR telescope.
  induction telescope as [|d telescope IH]; intros [|e telescope'] xs ys values values';
    cbn [TS.telescope]; try (destruct xs, ys; constructor); try constructor.
  destruct (ReflectEq.eqb _ _); [|constructor].
  destruct d.(B.decl_body), e.(B.decl_body); try constructor.
  - apply IH.
  - destruct xs as [|x xs], ys as [|y ys]; try constructor.
    apply split_and_then_upto_context_names; [split_request_names|intros []; apply IH].
Qed.

Lemma split_list_names {X} (check check' : X -> X -> TS.action bool) xs ys :
  (forall x y, actions_upto_context_names (check x y) (check' x y)) ->
  actions_upto_context_names (TS.compare_list check xs ys) (TS.compare_list check' xs ys).
Proof.
  intro checks. induction xs as [|x xs IH] in ys |- *; destruct ys;
    cbn [TS.compare_list]; try constructor.
  apply split_and_then_upto_context_names; [apply checks|intros []; apply IH].
Qed.

Lemma split_typed_names Γ Γ' Δ Δ' t u :
  forget_context_names Γ = forget_context_names Γ' ->
  forget_context_names Δ = forget_context_names Δ' ->
  actions_upto_context_names (TS.typed Γ Δ t u) (TS.typed Γ' Δ' t u).
Proof.
  intros sameL sameR. unfold TS.typed.
  destruct (template_partial_shortcut t u); repeat split_name_step.
Qed.

Lemma split_recursive_block_names Γ Γ' Δ Δ' ds es :
  forget_context_names Γ = forget_context_names Γ' ->
  forget_context_names Δ = forget_context_names Δ' ->
  actions_upto_context_names (TS.recursive_block Γ Δ ds es) (TS.recursive_block Γ' Δ' ds es).
Proof.
  intros sameL sameR. unfold TS.recursive_block.
  apply split_and_then_upto_context_names; [|intros []];
    apply split_list_names; intros l r; repeat split_name_step.
Qed.

Lemma split_case_names declarations universes Γ Γ' Δ Δ' ci p p' c c' brs brs' :
  forget_context_names Γ = forget_context_names Γ' ->
  forget_context_names Δ = forget_context_names Δ' ->
  actions_upto_context_names
    (TS.case_step declarations universes Γ Δ ci p p' c c' brs brs')
    (TS.case_step declarations universes Γ' Δ' ci p p' c c' brs brs').
Proof.
  intros sameL sameR. unfold TS.case_step.
  repeat first
    [ solve [apply split_telescope_names; assumption]
    | solve [apply split_typed_names; assumption]
    | solve [apply split_list_names; intros; apply split_typed_names; assumption]
    | split_name_step ].
  generalize 0%nat as index.
  revert brs'.
  induction brs as [|branch brs IH]; intros [|branch' brs'] index;
    repeat first [solve [apply IH] | split_name_step].
Qed.

Lemma split_neutral_names declarations universes Γ Γ' Δ Δ' t u :
  forget_context_names Γ = forget_context_names Γ' ->
  forget_context_names Δ = forget_context_names Δ' ->
  actions_upto_context_names (TS.neutral_step declarations universes Γ Δ t u)
    (TS.neutral_step declarations universes Γ' Δ' t u).
Proof.
  intros sameL sameR. unfold TS.neutral_step.
  destruct (template_partial_shortcut t u); [constructor|].
  destruct t, u; try solve [apply actions_upto_context_names_refl];
    repeat first
    [ solve [apply split_arguments_names; assumption]
    | solve [apply split_case_names; assumption]
    | solve [apply split_recursive_block_names; assumption]
    | progress (apply split_list_names; intros)
    | split_name_step ].
Qed.

Lemma split_record_names declarations universes Γ Γ' Δ Δ' ind inst args inst' args' t u :
  forget_context_names Γ = forget_context_names Γ' ->
  forget_context_names Δ = forget_context_names Δ' ->
  actions_upto_context_names
    (TS.record_step declarations universes Γ Δ ind inst args inst' args' t u)
    (TS.record_step declarations universes Γ' Δ' ind inst args inst' args' t u).
Proof.
  intros sameL sameR. unfold TS.record_step.
  repeat first [solve [apply split_telescope_names; assumption] | split_name_step].
Qed.

Local Definition split_compare_exposed declarations universes Γ Δ A B t u :=
  TS.bind (TS.head Γ t) (fun t' =>
  TS.bind (TS.head Δ u) (fun u' =>
  let '(h,args) := AstUtils.decompose_app A in
  let '(h',args') := AstUtils.decompose_app B in
  let is_record h := match h with
    | Ast.tInd ind _ => match template_inductive declarations ind with
      | Some (_,id) => template_eta_record id | None => false end
    | _ => false end in
  if is_record h || is_record h' then
    match h,h' with
    | Ast.tInd ind inst,Ast.tInd ind' inst' =>
      if ReflectEq.eqb ind ind' then TS.record_step declarations universes Γ Δ ind inst args inst' args' t' u'
      else TS.pure (Some false)
    | _,_ => TS.pure (Some false)
    end
  else
    match t',u' with
    | Ast.tSort x,Ast.tSort y => TS.pure (universes.(template_sort_compare) x y)
    | Ast.tProd na dom cod,Ast.tProd nb dom' cod' =>
      if ReflectEq.eqb na.(binder_relevance) nb.(binder_relevance) then
        TS.and_then (TS.types Γ Δ dom dom') (fun _ =>
          TS.types (E.vass na dom :: Γ) (E.vass nb dom' :: Δ) cod cod')
      else TS.pure (Some false)
    | _,_ => TS.neutral Γ Δ t' u'
    end)).

Lemma split_compare_exposed_names declarations universes Γ Γ' Δ Δ' A B t u :
  forget_context_names Γ = forget_context_names Γ' ->
  forget_context_names Δ = forget_context_names Δ' ->
  actions_upto_context_names (split_compare_exposed declarations universes Γ Δ A B t u)
    (split_compare_exposed declarations universes Γ' Δ' A B t u).
Proof.
  intros sameL sameR. unfold split_compare_exposed.
  apply split_bind_upto_context_names; [split_request_names|].
  intro t'. apply split_bind_upto_context_names; [split_request_names|].
  intro u'. destruct (AstUtils.decompose_app A) as [h args],
    (AstUtils.decompose_app B) as [h' args'].
  lazymatch goal with |- actions_upto_context_names (if ?record then _ else _) _ =>
    destruct record
  end.
  - destruct h, h'; try constructor.
    destruct (ReflectEq.eqb _ _); [apply split_record_names; assumption|constructor].
  - destruct t', u'; repeat split_name_step.
Qed.

Lemma split_compare_names declarations universes Γ Γ' Δ Δ' A s B r t u :
  forget_context_names Γ = forget_context_names Γ' ->
  forget_context_names Δ = forget_context_names Δ' ->
  actions_upto_context_names
    (TS.compare_step declarations universes Γ A s Δ B r t u)
    (TS.compare_step declarations universes Γ' A s Δ' B r t u).
Proof.
  intros sameL sameR. unfold TS.compare_step.
  destruct (template_partial_shortcut t u); [constructor|].
  destruct (Sort.is_sprop s && Sort.is_sprop r); [constructor|].
  destruct (template_native_disjoint t u); [constructor|].
  apply split_bind_upto_context_names; [split_request_names|].
  intro A'. apply split_bind_upto_context_names; [split_request_names|].
  intro B'. destruct A', B';
    try solve [constructor];
    try solve [apply split_compare_exposed_names; assumption].
  repeat split_name_step.
Qed.

Definition move_local_response q q' (same : forget_local_request q = forget_local_request q') :
  template_response q -> template_response q'.
Proof.
  destruct q, q'; first [exact (fun x => x) | discriminate same].
Defined.

Inductive local_actions_upto_names {X} :
    orec template_request template_response X ->
    orec template_request template_response X -> Prop :=
| context_local_return (x : X) : local_actions_upto_names (o_ret x) (o_ret x)
| context_local_guard (P : hProp) left right :
    (forall p, local_actions_upto_names (left p) (right p)) ->
    local_actions_upto_names (o_grd P left) (o_grd P right)
| context_local_request q q' left right
    (same : forget_local_request q = forget_local_request q') :
    (forall x, local_actions_upto_names (left x) (right (move_local_response q q' same x))) ->
    local_actions_upto_names (o_rec q left) (o_rec q' right).

Lemma local_actions_upto_names_refl {X} (action : orec template_request template_response X) :
  local_actions_upto_names action action.
Proof.
  induction action as [x | P next IH | q next IH].
  - constructor.
  - now constructor.
  - apply (context_local_request q q next next eq_refl).
    destruct q; apply IH.
Qed.

Lemma local_orec_bind_names {X Y} left right
    (next next' : X -> orec template_request template_response Y) :
  local_actions_upto_names left right ->
  (forall x, local_actions_upto_names (next x) (next' x)) ->
  local_actions_upto_names (orec_bind left next) (orec_bind right next').
Proof.
  intros related continuations.
  induction related; cbn.
  - apply continuations.
  - now constructor.
  - eapply context_local_request with (same := same). assumption.
Qed.

Lemma local_bind_names {X Y} left right (next next' : X -> TP.action Y) :
  local_actions_upto_names left right ->
  (forall x, local_actions_upto_names (next x) (next' x)) ->
  local_actions_upto_names (TP.action_bind left next) (TP.action_bind right next').
Proof.
  intros tree cont. apply local_orec_bind_names; [exact tree|].
  intros [x|]; [apply cont|constructor].
Qed.

Local Ltac local_request_names :=
  unfold TP.call_whnf, TP.infer, TP.sort_of, TP.p_compare_types, TP.compare;
  lazymatch goal with
  | |- local_actions_upto_names (o_rec ?q ?next) (o_rec ?q' ?next') =>
    let same := fresh "same_request" in
    assert (same : forget_local_request q = forget_local_request q') by
      (cbn [forget_local_request]; f_equal; solve_context_names);
    apply (context_local_request q q' next next' same);
    intro response; cbn [move_local_response]; constructor
  end.

Local Ltac local_name_step :=
  first
   [ solve [apply local_actions_upto_names_refl]
   | solve [local_request_names]
   | progress (apply local_bind_names; [|intro])
   | progress (apply local_orec_bind_names; [|intro])
   | lazymatch goal with
     | |- local_actions_upto_names ?source _ =>
         lazymatch source with
         | context [match ?value with _ => _ end] => destruct value
         end
     end ].

Lemma local_apply_type_names Γ Δ :
  forget_context_names Γ = forget_context_names Δ ->
  forall xs A,
    local_actions_upto_names (TP.p_apply_type TP.call_whnf Γ A xs)
      (TP.p_apply_type TP.call_whnf Δ A xs).
Proof.
  intros same xs. induction xs as [|x xs IH]; intro A; cbn [TP.p_apply_type].
  - constructor.
  - repeat first [solve [apply IH] | local_name_step].
Qed.

Lemma local_infer_names declarations universes Γ Δ t :
  forget_context_names Γ = forget_context_names Δ ->
  local_actions_upto_names (TP.p_infer_step declarations universes TP.call_whnf TP.sort_of TP.infer Γ t)
    (TP.p_infer_step declarations universes TP.call_whnf TP.sort_of TP.infer Δ t).
Proof.
  intros same. destruct t; cbn [TP.p_infer_step];
    try solve [apply local_actions_upto_names_refl].
  - pose proof (lookup := forget_context_names_lookup Γ Δ n
       (fun _ A => TemplateSyntaxSharing.shared_lift (S n) 0 A) same).
    unfold TP.lift_option. rewrite lookup. constructor.
  - repeat local_name_step.
  - unfold TP.action_map. repeat local_name_step.
  - unfold TP.action_map. repeat local_name_step.
  - repeat first [solve [apply local_apply_type_names; assumption] | local_name_step].
  - repeat local_name_step.
  - repeat local_name_step.
Qed.

Lemma local_import_names {X} (source target : orec template_request template_response X) :
  local_actions_upto_names source target ->
  actions_upto_context_names (template_split_import source) (template_split_import target).
Proof.
  intro related. induction related as [value|P source target related IH|q q' source target same related IH];
    cbn [template_split_import].
  - constructor.
  - now constructor.
  - destruct q, q'; try discriminate same;
      let erased := fresh "erased" in
      lazymatch goal with
      | |- actions_upto_context_names (o_rec ?p ?k) (o_rec ?p' ?k') =>
        assert (erased : forget_split_request p = forget_split_request p') by
          (cbn [forget_split_request forget_local_request] in same |- *;
           injection same; intros; congruence);
        apply (context_names_request p p' k k' erased);
        intro value; apply IH
      end.
Qed.

Lemma local_singleton_finish_names Γ Δ ci p c brs cd br fields :
  forget_context_names Γ = forget_context_names Δ ->
  local_actions_upto_names
    (TP.p_singleton_finish TP.call_whnf Γ ci p c brs cd br fields)
    (TP.p_singleton_finish TP.call_whnf Δ ci p c brs cd br fields).
Proof.
  intro same. unfold TP.p_singleton_finish. repeat local_name_step.
Qed.

Lemma local_case_names declarations universes Γ Δ ci p c brs :
  forget_context_names Γ = forget_context_names Δ ->
  local_actions_upto_names
    (TP.p_case_step declarations universes TP.call_whnf TP.sort_of TP.compare Γ ci p c brs)
    (TP.p_case_step declarations universes TP.call_whnf TP.sort_of TP.compare Δ ci p c brs).
Proof.
  intro same. unfold TP.p_case_step.
  repeat first [solve [apply local_singleton_finish_names; assumption] | local_name_step].
Qed.

Lemma local_quotient_names declarations Γ Δ f cb inst args matched :
  forget_context_names Γ = forget_context_names Δ ->
  local_actions_upto_names (TP.p_quot_step declarations Γ f cb inst args matched)
    (TP.p_quot_step declarations Δ f cb inst args matched).
Proof.
  intro same. unfold TP.p_quot_step. repeat local_name_step.
Qed.

Lemma local_application_names declarations universes Γ Δ f args :
  forget_context_names Γ = forget_context_names Δ ->
  local_actions_upto_names (TP.p_application_step declarations universes Γ f args)
    (TP.p_application_step declarations universes Δ f args).
Proof.
  intro same. unfold TP.p_application_step.
  destruct f; repeat first [solve [apply local_quotient_names; assumption] | local_name_step].
Qed.

Lemma local_projection_names Γ Δ projection receiver :
  forget_context_names Γ = forget_context_names Δ ->
  local_actions_upto_names (TP.p_projection_step Γ projection receiver)
    (TP.p_projection_step Δ projection receiver).
Proof.
  intro same. unfold TP.p_projection_step. repeat local_name_step.
Qed.

Lemma local_whnf_names declarations universes Γ Δ t :
  forget_context_names Γ = forget_context_names Δ ->
  local_actions_upto_names (TP.whnf_step declarations universes Γ t)
    (TP.whnf_step declarations universes Δ t).
Proof.
  intro same. destruct t; cbn [TP.whnf_step]; try solve [apply local_actions_upto_names_refl].
  { set (local := fun context d =>
      match d with
      | Some d => match B.decl_body d with
        | Some t => TP.call_whnf context (TemplateSyntaxSharing.shared_lift (S n) 0 t)
        | None => TP.lift_option (Some (Ast.tRel n))
        end
      | None => TP.lift_option None
      end).
    change (local_actions_upto_names (local Γ (nth_error Γ n)) (local Δ (nth_error Δ n))).
    assert (lookup : option_map B.decl_body (nth_error Γ n) = option_map B.decl_body (nth_error Δ n)).
    { exact (forget_context_names_lookup Γ Δ n (fun body _ => body) same). }
    destruct (nth_error Γ n), (nth_error Δ n); cbn in lookup; try discriminate.
    + injection lookup as same_body. unfold local. rewrite same_body.
      destruct (B.decl_body c0); [local_request_names|constructor].
    + constructor. }
  all: repeat first
    [ solve [apply local_application_names; assumption]
    | solve [apply local_case_names; assumption]
    | solve [apply local_projection_names; assumption]
    | local_name_step ].
Qed.

Lemma local_sort_names declarations universes Γ Δ A :
  forget_context_names Γ = forget_context_names Δ ->
  local_actions_upto_names (TP.step declarations universes (request_sort Γ A))
    (TP.step declarations universes (request_sort Δ A)).
Proof.
  intro same. cbn [TP.step]. repeat local_name_step.
Qed.


Lemma bind_ret_left_names {X} (source target : orec template_split_request template_split_response X) :
  actions_upto_context_names source target ->
  actions_upto_context_names (orec_bind source o_ret) target.
Proof.
  intro related. induction related; cbn.
  - constructor.
  - now constructor.
  - eapply context_names_request with (same := same). assumption.
Qed.

Lemma step_upto_context_names declarations universes q q'
    (same : forget_split_request q = forget_split_request q') :
  actions_upto_context_names
    (orec_bind (TS.step declarations universes q)
      (fun x => o_ret (move_response q q' same x)))
    (TS.step declarations universes q').
Proof.
  destruct q as [q| |], q' as [q'| |]; try destruct q; try destruct q';
    try discriminate same;
    cbn [forget_split_request forget_local_request] in same;
    injection same; intros; subst;
    cbn [TS.step move_response].
  all: try apply bind_ret_left_names.
  all: try solve [apply split_compare_names; assumption
          |apply split_neutral_names; assumption
          |apply local_import_names; apply local_whnf_names; assumption
          |apply local_import_names; apply local_infer_names; assumption].
  lazymatch goal with
  | available : forget_context_names ?Γ = forget_context_names ?Δ |-
      actions_upto_context_names
        (template_split_import (TP.step _ _ (request_sort ?Γ ?t)))
        (template_split_import (TP.step _ _ (request_sort ?Δ ?t))) =>
    exact (local_import_names _ _ (local_sort_names declarations universes Γ Δ t available))
  end.
Qed.

Import TemplateDeltaFreeWork.

Lemma weighted_map_result {Q : Type} {R : Q -> Type}
    (calls : forall q, R q -> nat -> Prop) {X Y} tree (f : X -> Y) value cost :
  weighted calls tree value cost ->
  weighted calls (orec_bind tree (fun x => o_ret (f x))) (f value) cost.
Proof. intro measured. induction measured; cbn; now econstructor. Qed.

Section Completed.
Import TemplateDeltaFreeWork.
Context (declarations : E.global_declarations) (universes : template_universe_comparison).
Local Abbreviation backend := (template_completed_backend declarations universes).
Local Abbreviation calls := (split_calls declarations universes backend).

(** The action relation preserves the exact count. Every recursive request is
    strictly smaller than the whole execution. *)
Local Lemma counted_request_context_names cost :
  forall q q' (same : forget_split_request q = forget_split_request q') value,
    calls q value cost -> calls q' (move_response q q' same value) cost.
Proof.
  induction cost using lt_wf_ind.
  intros q q' same value measured.
  apply weighted_execution.
  apply execution_weighted in measured.
  eapply weighted_upto_context_names.
  - exact (step_upto_context_names declarations universes q q' same).
  - exact (weighted_map_result calls _ _ _ _ measured).
  - intros. eapply H; eassumption.
Qed.

Lemma counted_type_call_context_names Γ Γ' Δ Δ' A s B r t u answer cost :
  forget_context_names Γ = forget_context_names Γ' ->
  forget_context_names Δ = forget_context_names Δ' ->
  calls (split_compare Γ A s Δ B r t u) answer cost ->
  calls (split_compare Γ' A s Δ' B r t u) answer cost.
Proof.
  intros sameL sameR measured.
  assert (same : forget_split_request (split_compare Γ A s Δ B r t u) =
    forget_split_request (split_compare Γ' A s Δ' B r t u)).
  { cbn [forget_split_request]. now rewrite sameL, sameR. }
  exact (counted_request_context_names cost _ _ same answer measured).
Qed.

End Completed.
End CountedContextNames.
