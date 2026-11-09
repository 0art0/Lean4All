(* Distributed under the terms of the MIT license. *)
(** * Route (b1): an explicit compiler for MVP nested sources

    [mvp_compile Σ kn target md] compiles a nested source block [md] (named
    [kn], declared after [Σ]) into the mutual target block of
    [NestedMutualDeclarations.v], named [target]:

    - every source body becomes an original body; its fields are renamed
      [kn ↦ target];
    - every distinct nested occurrence [tInd (C,i) u args] of the source
      (the arguments lowered to the parameter context and renamed) gets one
      copy of every body of the container [C]; the occurrence becomes a
      reference to the copy of body [i];
    - a copy field is the container field with the container parameters
      replaced by the occurrence arguments ([subst (List.rev args) q]),
      recursive container references becoming copy references
      ([mvp_classify] mirrors [ModelNestedBlockRealization.classify_field]).

    No reduction, no typing: the compiler is a total function.  Its
    correctness with respect to the M5 certificate [nested_copy_certb] and
    [nested_mvp_targetb] is proved in [NestedMvpCompileCorrect.v]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMutualDeclarations.
From Stdlib Require Import ssreflect ssrbool.

(** The canonical parameter references at depth [depth] (as
    [ModelNestedContainerRealization.container_args]). *)
Definition mvp_params_at (n depth : nat) : list term := map (fun p => tRel (depth + (n - S p))) (seq 0 n).

(** Terms as field views: references to the original bodies of [target]
    become [nfv_recursive], products ending in such a reference become
    [nfv_product]; everything else is retained. *)
Fixpoint mvp_view_of_term (target : kername) (u : Instance.t) (t : term) : nested_field_view :=
  match t with
  | tInd ind ui args =>
    if (ind.(inductive_mind) == target) && (ui == u) then nfv_recursive ind.(inductive_ind) args
    else nfv_constant t
  | tProd na sA sB A B =>
    if no_ind_occ target A then
      match mvp_view_of_term target u B with
      | nfv_constant _ => nfv_constant t
      | v => nfv_product na sA sB A v
      end
    else nfv_constant t
  | _ => nfv_constant t
  end.

(** The view denotes the term back. *)
Lemma mvp_view_of_term_target target u originals t :
  nested_field_target target u originals (mvp_view_of_term target u t) = t.
Proof.
  induction t; cbn; try reflexivity.
  - destruct (no_ind_occ target t1); [|reflexivity].
    destruct (mvp_view_of_term target u t2) eqn:e; cbn; try reflexivity; now rewrite -IHt2.
  - destruct (eqb_spec (inductive_mind ind) target) as [e|]; cbn; [|reflexivity].
    destruct (eqb_spec ui u) as [->|]; cbn; [|reflexivity].
    destruct ind; cbn in *; now subst.
Qed.

(** Heads of a product spine name [target] only below index [o]. *)
Fixpoint mvp_spine_below (target : kername) (o : nat) (t : term) : bool :=
  match t with
  | tInd ind _ _ => negb (ind.(inductive_mind) == target) || (ind.(inductive_ind) <? o)
  | tProd _ _ _ _ B => mvp_spine_below target o B
  | _ => true
  end.

Lemma mvp_spine_below_lift target o n k t :
  mvp_spine_below target o (lift n k t) = mvp_spine_below target o t.
Proof.
  induction t in k |- *; cbn; try reflexivity.
  apply IHt2.
Qed.

Lemma mvp_spine_below_subst target o σ k t :
  forallb (mvp_spine_below target o) σ -> no_ind_occ target t ->
  mvp_spine_below target o (subst σ k t).
Proof.
  intros hσ. induction t in k |- *; cbn; try reflexivity.
  - intros _. destruct (Nat.leb k n); [|reflexivity].
    destruct (nth_error σ (n - k)) eqn:e; [|reflexivity].
    rewrite mvp_spine_below_lift. exact (proj1 (forallb_forall _ _) hσ _ (nth_error_In _ _ e)).
  - move/andP=> [_ h]. exact (IHt2 _ h).
  - move/andP=> [h _]. apply/orP; left.
    destruct (eqb_spec (inductive_mind ind) target) as [e|]; [|reflexivity].
    rewrite e eqb_refl in h. discriminate.
Qed.

(** Classification of a container field (mirrors [classify_field]). *)
Inductive mvp_field_kind := mk_rec (b : nat) | mk_pi (na : aname) (s1 s2 : sort) (X : term) (b : nat) | mk_fixed.

Definition mvp_uniform_rec (C : kername) (uv : Instance.t) (n depth : nat) (t : term) : option nat :=
  match t with
  | tInd ind ui args =>
    if (ind.(inductive_mind) == C) && (ui == uv) && (args == mvp_params_at n depth)
    then Some ind.(inductive_ind) else None
  | _ => None
  end.

Definition mvp_classify (C : kername) (uv : Instance.t) (n depth : nat) (t : term) : mvp_field_kind :=
  match mvp_uniform_rec C uv n depth t with
  | Some b => mk_rec b
  | None =>
    match t with
    | tProd na s1 s2 X B =>
      if Sort.is_propositional s2 then mk_fixed else
      match mvp_uniform_rec C uv n (S depth) B with
      | Some b => mk_pi na s1 s2 X b
      | None => mk_fixed
      end
    | _ => mk_fixed
    end
  end.

Section Compile.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_rename (k : kername) : kername := if k == kn then target else k.
Definition mvp_npars : nat := #|md.(ind_params)|.
Definition mvp_instance : Instance.t := Instance.of_level_instance (abstract_instance md.(ind_universes)).

(** Lowering a term of depth [q] (not mentioning the [q] innermost locals)
    to the parameter context. *)
Definition mvp_lower (q : nat) (t : term) : term := subst (repeat (tRel 0) q) 0 t.

(** An occurrence: container name, instance, arguments in the target
    parameter context. *)
Definition mvp_key : Type := kername * Instance.t * list term.

(** A genuine nested occurrence: a nested occurrence whose arguments
    mention the block (at least one direct argument).  A field whose type
    does not mention the block is a plain (fixed) field. *)
Definition mvp_genuine (t : term) : bool := nested_occ Σ kn t && negb (no_ind_occ kn t).

(** The position of the first genuine occurrence among the fields [T]
    (outermost first), [#|T|] if there is none. *)
Fixpoint mvp_first_occ (T : context) : nat :=
  match T with
  | [] => 0
  | d :: T => if mvp_genuine d.(decl_type) then 0 else S (mvp_first_occ T)
  end.

(** The field at position [q] of a constructor whose first genuine
    occurrence is at position [g] is compiled to a copy iff it is a nested
    occurrence at or after [g].  Block-free fields before [g] (such as
    [n : nat] or [l : list nat]) stay fixed fields.  Block-free nested
    occurrences after [g] are still copied: a fixed field after a copy
    field would have to be typed in the context of the compiled fields,
    which needs typing strengthening (see [mvp_occ_orderb]). *)
Definition mvp_occurrence (g q : nat) (t : term) : option (inductive * mvp_key) :=
  if nested_occ Σ kn t && (g <=? q) then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u, map (fun a => nested_map_names mvp_rename (mvp_lower q a)) args))
    | _ => None
    end
  else None.

Fixpoint mvp_field_keys (g q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => []
  | d :: T =>
    match mvp_occurrence g q d.(decl_type) with
    | Some (_, k) => k :: mvp_field_keys g (S q) T
    | None => mvp_field_keys g (S q) T
    end
  end.

(** The keys of the fields [T] of a constructor. *)
Definition mvp_ctor_keys (T : context) : list mvp_key := mvp_field_keys (mvp_first_occ T) 0 T.

Fixpoint mvp_dedup (l : list mvp_key) : list mvp_key :=
  match l with
  | [] => []
  | k :: l => k :: filter (fun k' => negb (k == k')) (mvp_dedup l)
  end.

Definition mvp_keys : list mvp_key :=
  mvp_dedup (concat (map (fun b => concat (map (fun c => mvp_ctor_keys (List.rev c.(cstr_args)))
    b.(ind_ctors))) md.(ind_bodies))).

Definition mvp_container (k : mvp_key) : option mutual_inductive_body :=
  match lookup_global Σ k.1.1 with Some (InductiveDecl c) => Some c | _ => None end.

Definition mvp_width (k : mvp_key) : nat :=
  match mvp_container k with Some c => #|c.(ind_bodies)| | None => 0 end.

(** The first copy of the occurrence [k] among the copies. *)
Fixpoint mvp_base_in (keys : list mvp_key) (k : mvp_key) : nat :=
  match keys with
  | [] => 0
  | k' :: keys => if k == k' then 0 else mvp_width k' + mvp_base_in keys k
  end.
Definition mvp_base (k : mvp_key) : nat := mvp_base_in mvp_keys k.

(** ** Fields *)

Definition mvp_original_field (g q : nat) (t : term) : nested_field_view :=
  match mvp_occurrence g q t with
  | Some (ind, k) =>
    nfv_container ind (k.1.2) k.2 (mvp_params_at mvp_npars q) [] (mvp_base k + ind.(inductive_ind))
  | None => mvp_view_of_term target mvp_instance (nested_map_names mvp_rename t)
  end.

Definition mvp_copy_field (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term)
  : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at mvp_npars d) [] (mvp_base k + b) in
  match mvp_classify C uv n q tc with
  | mk_rec b => ref b q
  | mk_pi na s1 s2 X b =>
    nfv_product na (subst_instance k.1.2 s1) (subst_instance k.1.2 s2)
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q))
  | mk_fixed => mvp_view_of_term target mvp_instance (subst (List.rev k.2) q (subst_instance k.1.2 tc))
  end.

(** G2: the fields of a copy are the container's fields read at the
    occurrence instance [k.1.2].  Classification reads the raw field (whose
    recursive references carry the container's abstract instance), the
    produced types and sorts are instantiated; [mvp_inst_sorts] instantiates
    only the sorts of a context, so that the raw types stay available to the
    classification in [mvp_fields]. *)
Definition mvp_inst_sorts (u : Instance.t) (T : context) : context :=
  map (fun d => {| decl_name := d.(decl_name); decl_body := d.(decl_body); decl_type := d.(decl_type);
                   decl_sort := subst_instance u d.(decl_sort) |}) T.

(** ** Constructors and bodies *)

Fixpoint mvp_fields (field : nat -> term -> nested_field_view) (q : nat) (T : context)
  (result : nat -> list term) : nested_constructor_view :=
  match T with
  | [] => ncv_result (result q)
  | d :: T => ncv_argument d.(decl_name) d.(decl_sort) Sort.type0 (field q d.(decl_type))
      (mvp_fields field (S q) T result)
  end.

Definition mvp_original_constructor (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_original_field (mvp_first_occ (List.rev c.(cstr_args)))) 0 (List.rev c.(cstr_args))
     (fun q => mvp_params_at mvp_npars q ++ map (nested_map_names mvp_rename) c.(cstr_indices))).

Definition mvp_elimination (b : one_inductive_body) : allowed_eliminations :=
  match b.(ind_kelim) with Some e => e | None => IntoAny end.

(** G4: the compiled originals keep the indices of the source bodies
    (renamed like the constructor results); the copies stay index-free. *)
Definition mvp_index_binder (d : context_decl) : nested_binder :=
  {| nb_name := d.(decl_name); nb_sort := d.(decl_sort); nb_type := nested_map_names mvp_rename d.(decl_type) |}.
Definition mvp_original_indices (b : one_inductive_body) : list nested_binder :=
  List.rev (map mvp_index_binder b.(ind_indices)).

Definition mvp_original_body (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := mvp_original_indices b; nbv_sort := b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map mvp_original_constructor b.(ind_ctors) |}.

Definition mvp_copy_constructor C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_copy_field C cmd k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))
     (mvp_params_at mvp_npars)).

Definition mvp_copy_body C cmd k (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := []; nbv_sort := subst_instance k.1.2 b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor C cmd k) b.(ind_ctors) |}.

Definition mvp_copies_of (k : mvp_key) : list nested_body_view :=
  match mvp_container k with
  | Some cmd => map (mvp_copy_body k.1.1 cmd k) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_param_binder (d : context_decl) : nested_binder :=
  {| nb_name := d.(decl_name); nb_sort := d.(decl_sort); nb_type := d.(decl_type) |}.
Definition mvp_params : list nested_binder := List.rev (map mvp_param_binder md.(ind_params)).
Definition mvp_originals : list nested_body_view := map mvp_original_body md.(ind_bodies).
Definition mvp_copies : list nested_body_view := concat (map mvp_copies_of mvp_keys).

Definition mvp_compile : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) mvp_params mvp_originals mvp_copies.

End Compile.
