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
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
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

(** Classification of a container field (mirrors [classify_field]; G5:
    mirrors [classify_ifield] of [ModelNestedIndexedRealization.v]).  A
    recursive reference [tInd (C,b) uv (params ++ idx)] carries its index
    arguments [idx]; it must have exactly [n + nth b ics 0] arguments, where
    [ics] lists the number of indices of every container body
    ([mvp_icounts]).  For an index-free container ([nth b ics 0 = 0]) this is
    the former classification, with [idx = []]. *)
Inductive mvp_field_kind :=
| mk_rec (b : nat) (idx : list term)
| mk_pi (na : aname) (s1 s2 : sort) (X : term) (b : nat) (idx : list term)
| mk_fixed.

Definition mvp_icounts (cmd : mutual_inductive_body) : list nat := map (fun b => #|b.(ind_indices)|) cmd.(ind_bodies).

Definition mvp_uniform_rec (C : kername) (uv : Instance.t) (n : nat) (ics : list nat) (depth : nat) (t : term)
  : option (nat * list term) :=
  match t with
  | tInd ind ui args =>
    if (ind.(inductive_mind) == C) && (ui == uv) && (firstn n args == mvp_params_at n depth) &&
       (#|args| == n + nth ind.(inductive_ind) ics 0)
    then Some (ind.(inductive_ind), skipn n args) else None
  | _ => None
  end.

Definition mvp_classify (C : kername) (uv : Instance.t) (n : nat) (ics : list nat) (depth : nat) (t : term)
  : mvp_field_kind :=
  match mvp_uniform_rec C uv n ics depth t with
  | Some (b, idx) => mk_rec b idx
  | None =>
    match t with
    | tProd na s1 s2 X B =>
      if Sort.is_propositional s2 then mk_fixed else
      match mvp_uniform_rec C uv n ics (S depth) B with
      | Some (b, idx) => mk_pi na s1 s2 X b idx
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
Definition mvp_genuine (t : term) : bool := mvp_iocc Σ kn t && negb (no_ind_occ kn t).

(** The position of the first genuine occurrence among the fields [T]
    (outermost first), [#|T|] if there is none. *)
Fixpoint mvp_first_occ (T : context) : nat :=
  match T with
  | [] => 0
  | d :: T => if mvp_genuine d.(decl_type) then 0 else S (mvp_first_occ T)
  end.

(** G5: the number of (uniform) parameters of the container of an
    occurrence; only these arguments form the key, the remaining ones are the
    occurrence's indices. *)
Definition mvp_ind_npars (ind : inductive) (args : list term) : nat :=
  match lookup_global Σ ind.(inductive_mind) with
  | Some (InductiveDecl c) => c.(ind_npars)
  | _ => #|args|
  end.

(** The field at position [q] of a constructor whose first genuine
    occurrence is at position [g] is compiled to a copy iff it is a nested
    occurrence at or after [g].  Block-free fields before [g] (such as
    [n : nat] or [l : list nat]) stay fixed fields.  Block-free nested
    occurrences after [g] are still copied: a fixed field after a copy
    field would have to be typed in the context of the compiled fields,
    which needs typing strengthening (see [mvp_occ_orderb]). *)
Definition mvp_occurrence (g q : nat) (t : term) : option (inductive * mvp_key) :=
  if mvp_iocc Σ kn t && (g <=? q) then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u,
        map (fun a => nested_map_names mvp_rename (mvp_lower q a)) (firstn (mvp_ind_npars ind args) args)))
    | _ => None
    end
  else None.

(** G5: the index arguments of an occurrence (renamed, at the field's own
    depth); empty for an index-free container. *)
Definition mvp_occ_indices (t : term) : list term :=
  match t with
  | tInd ind u args => map (nested_map_names mvp_rename) (skipn (mvp_ind_npars ind args) args)
  | _ => []
  end.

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
    nfv_container ind (k.1.2) k.2 (mvp_params_at mvp_npars q) (mvp_occ_indices t) (mvp_base k + ind.(inductive_ind))
  | None => mvp_view_of_term target mvp_instance (nested_map_names mvp_rename t)
  end.

Definition mvp_copy_field (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term)
  : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at mvp_npars d)
    (map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (mvp_base k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (subst_instance k.1.2 s2)
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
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

(** G5: the copy of a constructor of an indexed container has the container
    result indices under the key substitution (at the instance of the key). *)
Definition mvp_copy_cindices (k : mvp_key) (c : constructor_body) (q : nat) : list term :=
  map (fun t => subst (List.rev k.2) q (subst_instance k.1.2 t)) c.(cstr_indices).

Definition mvp_copy_constructor C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_copy_field C cmd k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))
     (fun q => mvp_params_at mvp_npars q ++ mvp_copy_cindices k c q)).

(** G5: the copy of an indexed container body has the container indices
    under the key substitution; the [i]-th index (outermost first) lies
    below [i] earlier indices. *)
Definition mvp_copy_index_binder (k : mvp_key) (i : nat) (d : context_decl) : nested_binder :=
  {| nb_name := d.(decl_name); nb_sort := subst_instance k.1.2 d.(decl_sort);
     nb_type := subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type)) |}.
Definition mvp_copy_indices (k : mvp_key) (b : one_inductive_body) : list nested_binder :=
  mapi (mvp_copy_index_binder k) (List.rev b.(ind_indices)).

Definition mvp_copy_body C cmd k (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := mvp_copy_indices k b;
     nbv_sort := subst_instance k.1.2 b.(ind_sort);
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

(** ** G5: index-free containers compile as before *)

Lemma mvp_ind_npars_occ Σ kn ind u args : nested_occ Σ kn (tInd ind u args) -> mvp_ind_npars Σ ind args = #|args|.
Proof.
  rewrite /mvp_ind_npars /nested_occ. move/andP => [_].
  destruct lookup_global as [[|c]|]; try reflexivity; try discriminate.
  destruct nth_error; [|discriminate]. move/andP => [hc _].
  move: hc. rewrite /nested_container. move/andP => [/andP [/andP [/andP [/Nat.eqb_eq -> _] _] _] _].
  reflexivity.
Qed.

Lemma mvp_occ_indices_occ Σ kn target t : nested_occ Σ kn t -> mvp_occ_indices Σ kn target t = [].
Proof.
  destruct t; try reflexivity. intros h. rewrite /mvp_occ_indices (mvp_ind_npars_occ _ _ _ _ _ h).
  now rewrite skipn_all.
Qed.

Lemma mvp_firstn_occ Σ kn ind u args : nested_occ Σ kn (tInd ind u args) ->
  firstn (mvp_ind_npars Σ ind args) args = args.
Proof. intros h. rewrite (mvp_ind_npars_occ _ _ _ _ _ h). apply firstn_all. Qed.

Lemma mvp_uniform_rec_spec C uv n ics d t b idx : mvp_uniform_rec C uv n ics d t = Some (b, idx) ->
  t = tInd (mkInd C b) uv (mvp_params_at n d ++ idx) /\ #|idx| = nth b ics 0.
Proof.
  destruct t; try discriminate. cbn.
  destruct (eqb_spec (inductive_mind ind) C) as [e1|]; cbn; [|discriminate].
  destruct (eqb_spec ui uv) as [->|]; cbn; [|discriminate].
  destruct (eqb_spec (firstn n args) (mvp_params_at n d)) as [e3|]; cbn; [|discriminate].
  destruct (eqb_spec #|args| (n + nth (inductive_ind ind) ics 0)) as [e4|]; cbn; [|discriminate].
  intros [= <- <-]. destruct ind; cbn in *; subst. rewrite -e3 firstn_skipn. split; [reflexivity|].
  rewrite length_skipn e4. have := f_equal (@length _) e3. rewrite length_firstn.
  unfold mvp_params_at. rewrite length_map length_seq. lia.
Qed.

Lemma mvp_uniform_rec_canonical C uv n ics d j : nth j ics 0 = 0 ->
  mvp_uniform_rec C uv n ics d (tInd (mkInd C j) uv (mvp_params_at n d)) = Some (j, []).
Proof.
  intros h. cbn. rewrite !eqb_refl h. cbn.
  have hl : #|mvp_params_at n d| = n by rewrite /mvp_params_at length_map length_seq.
  rewrite firstn_all2; [lia|]. rewrite eqb_refl hl Nat.add_0_r eqb_refl skipn_all2; [lia|]. reflexivity.
Qed.

Definition mvp_index_free (cmd : mutual_inductive_body) : Prop := forall b, nth b (mvp_icounts cmd) 0 = 0.

Lemma mvp_index_free_of cmd : forallb (fun b => is_nil b.(ind_indices)) cmd.(ind_bodies) -> mvp_index_free cmd.
Proof.
  rewrite /mvp_index_free /mvp_icounts. intros h b.
  destruct (nth_in_or_default b (map (fun b => #|ind_indices b|) (ind_bodies cmd)) 0) as [hin|e]; [|now rewrite e].
  apply in_map_iff in hin as [x [<- hx]]. move/forallb_forall: h => /(_ x hx). by destruct (ind_indices x).
Qed.

Lemma mvp_classify_rec C uv n ics d t b idx : mvp_classify C uv n ics d t = mk_rec b idx ->
  t = tInd (mkInd C b) uv (mvp_params_at n d ++ idx) /\ #|idx| = nth b ics 0.
Proof.
  unfold mvp_classify. destruct (mvp_uniform_rec C uv n ics d t) as [[b' idx']|] eqn:e.
  - intros [= <- <-]. now apply mvp_uniform_rec_spec.
  - destruct t; try discriminate. destruct Sort.is_propositional; [discriminate|].
    destruct (mvp_uniform_rec C uv n ics (S d) t2) as [[]|]; discriminate.
Qed.

Lemma mvp_classify_pi C uv n ics d t na s1 s2 X b idx : mvp_classify C uv n ics d t = mk_pi na s1 s2 X b idx ->
  t = tProd na s1 s2 X (tInd (mkInd C b) uv (mvp_params_at n (S d) ++ idx)) /\ Sort.is_propositional s2 = false /\
  #|idx| = nth b ics 0.
Proof.
  unfold mvp_classify. destruct (mvp_uniform_rec C uv n ics d t) as [[]|]; [discriminate|].
  destruct t; try discriminate. destruct Sort.is_propositional eqn:p; [discriminate|].
  destruct (mvp_uniform_rec C uv n ics (S d) t2) as [[b' idx']|] eqn:e; [|discriminate].
  intros [= <- <- <- <- <- <-]. destruct (mvp_uniform_rec_spec _ _ _ _ _ _ _ _ e) as [-> h].
  now split.
Qed.

Lemma mvp_classify_rec_free C uv n ics d t b idx : (forall b, nth b ics 0 = 0) -> mvp_classify C uv n ics d t = mk_rec b idx ->
  t = tInd (mkInd C b) uv (mvp_params_at n d) /\ idx = [].
Proof.
  intros hf h. destruct (mvp_classify_rec _ _ _ _ _ _ _ _ h) as [-> hl]. rewrite hf in hl.
  destruct idx; [|discriminate]. now rewrite app_nil_r.
Qed.

Lemma mvp_classify_pi_free C uv n ics d t na s1 s2 X b idx : (forall b, nth b ics 0 = 0) ->
  mvp_classify C uv n ics d t = mk_pi na s1 s2 X b idx ->
  t = tProd na s1 s2 X (tInd (mkInd C b) uv (mvp_params_at n (S d))) /\ Sort.is_propositional s2 = false /\ idx = [].
Proof.
  intros hf h. destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ _ _ h) as [-> [hp hl]]. rewrite hf in hl.
  destruct idx; [|discriminate]. now rewrite app_nil_r.
Qed.

Lemma mvp_copy_indices_nil k b : b.(ind_indices) = [] -> mvp_copy_indices k b = [].
Proof. intros h. now rewrite /mvp_copy_indices h. Qed.

Lemma mvp_copy_cindices_nil k c q : c.(cstr_indices) = [] -> mvp_copy_cindices k c q = [].
Proof. intros h. now rewrite /mvp_copy_cindices h. Qed.

Lemma nested_container_body_indices cmd n b : nested_container cmd n -> In b cmd.(ind_bodies) ->
  b.(ind_indices) = [] /\ forall c, In c b.(ind_ctors) -> c.(cstr_indices) = [].
Proof.
  move/andP => [_ /forallb_forall h] hb. move: (h b hb) => /andP [/andP [hi _] /forallb_forall hc].
  split; [by destruct (ind_indices b)|]. intros c hc'. move: (hc c hc') => /andP [hci _].
  by destruct (cstr_indices c).
Qed.

Lemma nested_container_index_free cmd n : nested_container cmd n -> mvp_index_free cmd.
Proof.
  intros h. apply mvp_index_free_of. apply/forallb_forall => b hb.
  by rewrite (proj1 (nested_container_body_indices _ _ _ h hb)).
Qed.

(** G5: an indexed occurrence splits at the container's parameter count. *)
Lemma mvp_iocc_split Σ kn ind u args : mvp_iocc Σ kn (tInd ind u args) ->
  exists cdecl idecl, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\ mvp_icontainer cdecl /\
    mvp_ind_npars Σ ind args = cdecl.(ind_npars) /\ #|args| = cdecl.(ind_npars) + #|idecl.(ind_indices)| /\
    forallb (nested_arg kn) (firstn cdecl.(ind_npars) args) /\ forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args) /\
    inductive_mind ind <> kn.
Proof.
  intros h. destruct (proj1 (mvp_iocc_spec _ _ _) h) as (ind' & u' & args' & cdecl & idecl & e & hk & hl & hb & hc & hn & ha & hi).
  injection e as <- <- <-. exists cdecl, idecl. rewrite /mvp_ind_npars hl.
  repeat split; try assumption. exact (proj2 (mvp_icontainer_spec _) hc).
Qed.

Lemma mvp_iocc_split_at Σ kn ind u args cdecl idecl : mvp_iocc Σ kn (tInd ind u args) ->
  lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) ->
  nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  mvp_icontainer cdecl /\
    mvp_ind_npars Σ ind args = cdecl.(ind_npars) /\ #|args| = cdecl.(ind_npars) + #|idecl.(ind_indices)| /\
    forallb (nested_arg kn) (firstn cdecl.(ind_npars) args) /\ forallb (no_ind_occ kn) (skipn cdecl.(ind_npars) args) /\
    inductive_mind ind <> kn.
Proof.
  intros h hl hb. destruct (mvp_iocc_split _ _ _ _ _ h) as (c & i & hl' & hb' & r).
  rewrite hl in hl'. injection hl' as <-. rewrite hb in hb'. injection hb' as <-. exact r.
Qed.

Lemma mvp_iocc_lookup Σ kn ind u args : mvp_iocc Σ kn (tInd ind u args) ->
  match lookup_global Σ ind.(inductive_mind) with
  | Some (InductiveDecl cdecl) => nth_error cdecl.(ind_bodies) ind.(inductive_ind) <> None
  | _ => False
  end.
Proof.
  intros h. destruct (mvp_iocc_split _ _ _ _ _ h) as (c & i & hl & hb & _). rewrite hl hb. discriminate.
Qed.

