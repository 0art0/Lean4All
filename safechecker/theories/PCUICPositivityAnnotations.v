(* Distributed under the terms of the MIT license. *)
(** Positivity through reconstruction of erased annotations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed PCUICTyping PCUICUnivSubst.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation PCUICPositivityPrefix PCUICConstructorType.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition erased_context (Γ : context) : context :=
  map (fun d => vass d.(decl_name) Sort.type0 (tSort Sort.type0)) Γ.

(** Keep computational nodes and their binding structure, replacing caches
    with closed placeholders. Inductive applications retain their saturation. *)
Fixpoint annotation_skeleton (t : term) : term :=
  match t with
  | tRel n => tRel n
  | tVar n => tVar n
  | tEvar n args => tEvar n (map annotation_skeleton args)
  | tSort s => tSort s
  | tProd na _ _ A B => tProd na Sort.type0 Sort.type0 (annotation_skeleton A) (annotation_skeleton B)
  | tLambda na _ _ A _ b => tLambda na Sort.type0 Sort.type0 (annotation_skeleton A) (tSort Sort.type0) (annotation_skeleton b)
  | tLetIn na _ b A t _ => tLetIn na Sort.type0 (annotation_skeleton b) (annotation_skeleton A) (annotation_skeleton t) (tSort Sort.type0)
  | tApp _ _ _ _ _ f a => tApp {| binder_name := nAnon; binder_relevance := Relevant |} Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) (annotation_skeleton f) (annotation_skeleton a)
  | tConst c u => tConst c u
  | tInd ind u args => tInd ind u (map annotation_skeleton args)
  | tConstruct ind k u args => tConstruct ind k u (map annotation_skeleton args)
  | tCase ci p c brs => tCase ci
      {| puinst := p.(puinst); psort := Sort.type0;
         pparams := map annotation_skeleton p.(pparams); pindices := [];
         pcontext := erased_context p.(pcontext); preturn := annotation_skeleton p.(preturn) |}
      (annotation_skeleton c)
      (map (fun b => {| bcontext := erased_context b.(bcontext); bbody := annotation_skeleton b.(bbody) |}) brs)
  | tProj p _ _ _ c => tProj p Instance.empty [] Sort.type0 (annotation_skeleton c)
  | tFix ds i => tFix (map (map_def_su (fun _ => Sort.type0) annotation_skeleton annotation_skeleton) ds) i
  | tCoFix ds i => tCoFix (map (map_def_su (fun _ => Sort.type0) annotation_skeleton annotation_skeleton) ds) i
  | tPrim p => tPrim (map_prim annotation_skeleton p)
  end.

Lemma annotation_skeleton_occurrence kn t :
  no_ind_occ kn (annotation_skeleton t) = no_ind_occ kn t.
Proof.
  induction t using term_forall_list_ind; cbn in *; autorewrite with map;
    unfold test_def, map_def_su in *; cbn in *; solve_all; try easy;
    repeat progress (f_equal; solve_all).
Qed.

Lemma annotation_skeleton_lift t n k :
  annotation_skeleton (lift n k t) = lift n k (annotation_skeleton t).
Proof.
  induction t in n, k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.

Lemma annotation_skeleton_subst t σ k :
  annotation_skeleton (subst σ k t) = subst (map annotation_skeleton σ) k (annotation_skeleton t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; try (repeat progress (f_equal; solve_all)).
  destruct (Nat.leb k n); cbn; [|reflexivity].
  rw nth_error_map. destruct (nth_error σ (n - k)); cbn; [now rw annotation_skeleton_lift|reflexivity].
Qed.

Definition same_computational_annotations t t' := annotation_skeleton t = annotation_skeleton t'.

Lemma same_annotations_occurrence kn t t' (same : same_computational_annotations t t') :
  no_ind_occ kn t = no_ind_occ kn t'.
Proof. rw -(annotation_skeleton_occurrence kn t) -(annotation_skeleton_occurrence kn t'). exact (f_equal (no_ind_occ kn) same). Qed.

Lemma same_annotations_subst σ τ k t t'
    (values : map annotation_skeleton σ = map annotation_skeleton τ)
    (same : same_computational_annotations t t') :
  same_computational_annotations (subst σ k t) (subst τ k t').
Proof. unfold same_computational_annotations in *. now rw !annotation_skeleton_subst values same. Qed.

Lemma same_annotations_arguments kn Γ Γ' args args'
    (same : map annotation_skeleton args = map annotation_skeleton args')
    (closed : forallb (closedn #|Γ'|) args')
    (absent : All (no_block_occ kn Γ) args) :
  All (no_block_occ kn Γ') args'.
Proof.
  induction absent in args', same, closed |- *; destruct args'; cbn in same; try discriminate.
  - constructor.
  - injection same as head tail. cbn in closed. move/andP: closed=> [hc ht].
    constructor; [|now apply IHabsent].
    unfold no_block_occ in *. move/andP: p=> [_ ha]. apply/andP. split; [exact hc|].
    now rw -(same_annotations_occurrence kn _ _ head).
Qed.

Lemma same_annotations_block_absence kn Γ Γ' t t'
    (same : same_computational_annotations t t')
    (closed : closedn #|Γ'| t') (absent : no_block_occ kn Γ t) :
  no_block_occ kn Γ' t'.
Proof.
  unfold no_block_occ in *. move/andP: absent=> [_ occurrence].
  apply/andP; split; [exact closed|].
  now rw -(same_annotations_occurrence kn t t' same).
Qed.

(** Definition values need not be free of recursive occurrences: matching
    computational annotations is preserved when both values are substituted. *)
Theorem positive_argument_annotation_transport kn md Γ t
    (positive : positive_cstr_arg kn md Γ t) :
  forall Γ' t', same_computational_annotations t t' -> closedn #|Γ'| t' ->
    positive_cstr_arg kn md Γ' t'.
Proof.
  induction positive; intros Γ' t' same closed.
  - apply pos_arg_closed. exact (same_annotations_block_absence kn Γ Γ' ty t' same closed i).
  - destruct t'; cbn in same; try discriminate.
    unfold same_computational_annotations in same; cbn in same.
    injection same as names instances arguments. rw -names -instances.
    apply pos_arg_concl with (idecl := idecl).
    + pose proof (counts := f_equal (@List.length term) arguments).
      rw !length_map in counts. now rw -counts.
    + eapply same_annotations_arguments; [exact arguments|exact closed|exact a].
    + exact m.
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names values types bodies.
    apply pos_arg_let. apply IHpositive.
    + apply same_annotations_subst; [cbn; now rw values|exact bodies].
    + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] body] cache].
      apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names types bodies.
    cbn in closed. move/andP: closed=> [domain body].
    apply pos_arg_ass.
    + exact (same_annotations_block_absence kn Γ Γ' ty t'1 types domain i).
    + apply IHpositive; [exact bodies|exact body].
Qed.

Theorem positive_constructor_annotation_transport kn md i Γ t
    (positive : positive_cstr kn md i Γ t) :
  forall Γ' t', same_computational_annotations t t' -> closedn #|Γ'| t' ->
    positive_cstr kn md i Γ' t'.
Proof.
  induction positive; intros Γ' t' same closed.
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names instances arguments. rw -names -instances.
    apply pos_concl. eapply same_annotations_arguments; [exact arguments|exact closed|exact a].
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names values types bodies.
    apply pos_let. apply IHpositive.
    + apply same_annotations_subst; [cbn; now rw values|exact bodies].
    + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] body] cache].
      apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names types bodies.
    cbn in closed. move/andP: closed=> [domain body].
    apply pos_ass.
    + exact (positive_argument_annotation_transport kn md Γ ty p Γ' t'1 types domain).
    + apply IHpositive; [exact bodies|exact body].
Qed.

(** Unlike equality of declaration fields, this relation allows all hidden
    term annotations and declaration sorts to be reconstructed. *)
Definition same_annotation_fields :=
  All2 (fun d d' : context_decl =>
    (d.(decl_name) = d'.(decl_name)) *
    ((option_map annotation_skeleton d.(decl_body) = option_map annotation_skeleton d'.(decl_body)) *
     same_computational_annotations d.(decl_type) d'.(decl_type))).

Lemma same_annotation_fields_shape Δ Δ' (fields : same_annotation_fields Δ Δ') :
  same_context_definition_shape Δ Δ'.
Proof.
  eapply All2_impl; [exact fields|]. intros d d' [names [values types]].
  destruct d.(decl_body), d'.(decl_body); cbn in values |- *; easy.
Qed.

Lemma same_annotation_fields_refl Δ : same_annotation_fields Δ Δ.
Proof. apply All2_refl. intros d. repeat split; reflexivity. Qed.

Lemma same_annotation_telescope Δ Δ' (fields : same_annotation_fields Δ Δ') :
  forall s s' t t', same_computational_annotations t t' ->
    same_computational_annotations
      (it_mkProd_or_LetIn Δ s t) (it_mkProd_or_LetIn Δ' s' t').
Proof.
  induction fields as [|d d' Δ Δ' [names [values types]] fields ih]; intros s s' t t' same.
  - exact same.
  - rw !it_mkProd_or_LetIn_cons. apply ih.
    destruct d as [na [b|] A sd], d' as [na' [b'|] A' sd'];
      cbn in names, values, types; try discriminate;
      unfold same_computational_annotations in *; cbn; rw names types same;
      [injection values as values; now rw values|reflexivity].
Qed.

Lemma same_annotation_canonical u kn i params args params' args' values values' s s'
    (parameters : same_annotation_fields params params')
    (arguments : same_annotation_fields args args')
    (indices : map annotation_skeleton values = map annotation_skeleton values') :
  same_computational_annotations
    (cstr_canonical u kn i params args values s)
    (cstr_canonical u kn i params' args' values' s').
Proof.
  unfold cstr_canonical. apply same_annotation_telescope; [exact parameters|].
  apply same_annotation_telescope; [exact arguments|].
  unfold same_computational_annotations. cbn. rw !map_app.
  rw -(All2_length arguments)
    -(same_context_definition_shape_variables _ _ _ (same_annotation_fields_shape _ _ parameters)) indices.
  reflexivity.
Qed.

Theorem positive_canonical_annotation_transport kn source target i params args params' args'
    values values' s s'
    (universes : source.(ind_universes) = target.(ind_universes))
    (arities : All2 (fun b b' => ind_realargs b = ind_realargs b') source.(ind_bodies) target.(ind_bodies))
    (parameters : same_annotation_fields params params')
    (arguments : same_annotation_fields args args')
    (indices : map annotation_skeleton values = map annotation_skeleton values')
    (closed : closedn 0 (cstr_canonical (abstract_ind_instance target) kn i params' args' values' s'))
    (positive : positive_cstr kn source i []
      (cstr_canonical (abstract_ind_instance source) kn i params args values s)) :
  positive_cstr kn target i []
    (cstr_canonical (abstract_ind_instance target) kn i params' args' values' s').
Proof.
  pose proof (transported := positive_constructor_block_transport kn source target universes arities
    _ _ _ positive [] eq_refl).
  eapply positive_constructor_annotation_transport; [exact transported| |exact closed].
  assert (instance : abstract_ind_instance source = abstract_ind_instance target).
  { unfold abstract_ind_instance. now rw universes. }
  rw instance. exact (same_annotation_canonical _ _ _ _ _ _ _ _ _ _ _ parameters arguments indices).
Qed.
