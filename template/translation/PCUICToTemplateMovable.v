(* Distributed under the terms of the MIT license. *)
(** The movability test of [conv_up_Ind] ([ind_movable]) reads the erasure of
    annotations of the declared types of a block.  [template_movable_parts]
    is the same test on a Template declaration.  The two agree on the
    translation of a block as soon as no constructor field is an application
    whose head is the block's own type with as many arguments in all as the
    block has parameters ([own_bad]); a typed field never is, because a typed
    inductive node is fully applied (TO_REVIEW note 160). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICPrimitive
  PCUICEraseAnnotations PCUICCumulativitySpec.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Module T := Ast.
Module TE := Ast.Env.
Module TB := TemplateBasicAst.

(** * Shapes

    What the test reads of a declared type. *)
Inductive mv_head :=
| hd_rel (j : nat)
| hd_sort
| hd_ind (i : inductive) (u : Instance.t)
| hd_cstr (u : Instance.t)
| hd_other
| hd_const (u : Instance.t).

Inductive mv_atom := at_rel (j : nat) | at_node (c : bool) | at_other.

Inductive mv_shape :=
| sh_sort
| sh_rel (j : nat)
| sh_arity (j : nat)
| sh_ind (i : inductive) (u : Instance.t) (args : list (option nat))
| sh_cstr (c : bool)
| sh_app (j : nat) (x : mv_atom)
| sh_other
| sh_const (c : bool).

Definition hd_atom (h : mv_head) : mv_atom :=
  match h with
  | hd_rel j => at_rel j
  | hd_ind _ u | hd_cstr u => at_node (closedu_instance 0 u)
  | _ => at_other
  end.

Definition hd_arg (h : mv_head) : option nat :=
  match h with hd_rel j => Some j | _ => None end.

Definition hd_shape (h : mv_head) : mv_shape :=
  match h with
  | hd_rel j => sh_rel j
  | hd_sort => sh_sort
  | hd_ind i u => sh_ind i u []
  | hd_cstr u => sh_cstr (closedu_instance 0 u)
  | hd_other => sh_other
  | hd_const u => sh_const (closedu_instance 0 u)
  end.

(** * The test on shapes *)

Definition at_first_order (k : nat) (a : mv_atom) : bool :=
  match a with at_rel j => Nat.ltb j k | at_node c => c | at_other => false end.

Definition sh_first_order (k : nat) (s : mv_shape) : bool :=
  match s with
  | sh_rel j => Nat.ltb j k
  | sh_ind _ u [] => closedu_instance 0 u
  | sh_cstr c => c
  | _ => false
  end.

Definition sh_closed_const (s : mv_shape) : bool :=
  match s with sh_const c => c | _ => false end.

Definition sh_field_atom (k : nat) (s : mv_shape) : bool :=
  sh_first_order k s || sh_closed_const s.

Definition sh_entry_movable (pre : list mv_shape) (s : mv_shape) : bool :=
  match s with
  | sh_sort => true
  | sh_rel j | sh_arity j =>
    match nth_error pre j with Some sh_sort => true | _ => false end
  | s => sh_first_order 0 s
  end.

(** A telescope entry is whether it has a body, and the shape of its type. *)
Fixpoint sh_movable_tel (pre : list mv_shape) (tel : list (bool * mv_shape)) : bool :=
  match tel with
  | [] => true
  | d :: tel => negb d.1 && sh_entry_movable pre d.2 && sh_movable_tel (d.2 :: pre) tel
  end.

Fixpoint sh_is_rels (k n : nat) (args : list (option nat)) : bool :=
  match args, n with
  | [], 0 => true
  | Some j :: args, S n => Nat.eqb j (k + n) && sh_is_rels k n args
  | _, _ => false
  end.

Section Fields.
  Context (own : bool) (i : inductive) (u0 : Instance.t) (params : list mv_shape).

  Definition sh_own (k : nat) (s : mv_shape) : bool :=
    match s with
    | sh_ind j uj args => eqb j i && eqb uj u0 && sh_is_rels k #|params| args
    | _ => false
    end.

  Definition sh_arity_field (k : nat) (s : mv_shape) : bool :=
    match s with
    | sh_app jP x =>
      at_first_order k x && Nat.leb k jP &&
      match nth_error params (jP - k) with
      | Some (sh_arity j) => Nat.ltb ((jP - k) + 1 + j) #|params|
      | _ => false
      end
    | _ => false
    end.

  Definition sh_field_ok (k : nat) (s : mv_shape) : bool :=
    sh_field_atom k s
    || sh_arity_field k s
    || match s with
       | sh_rel j =>
         Nat.leb k j &&
         match nth_error params (j - k) with Some sh_sort => true | _ => false end
       | s => own && sh_own k s
       end.

  Fixpoint sh_fields_ok (k : nat) (tel : list (bool * mv_shape)) : bool :=
    match tel with
    | [] => true
    | d :: tel => negb d.1 && sh_field_ok k d.2 && sh_fields_ok (S k) tel
    end.

  Definition sh_other_entry (s : mv_shape) : bool :=
    match s with sh_sort | sh_arity _ => false | _ => true end.

  Definition sh_index_ok (k : nat) (s : mv_shape) : bool :=
    sh_first_order k s
    || match s with
       | sh_rel j =>
         Nat.leb k j &&
         match nth_error params (j - k) with Some p => sh_other_entry p | None => false end
       | _ => false
       end.

  (** A constructor is its fields, the outermost first, and its indices. *)
  Definition sh_ctor_movable (c : list (bool * mv_shape) * list mv_shape) : bool :=
    sh_fields_ok 0 c.1 && forallb (sh_index_ok #|c.1|) c.2.
End Fields.

Definition sh_own_entry (s : mv_shape) : bool :=
  match s with
  | sh_sort => true
  | sh_ind _ u [] => closedu_instance 0 u
  | _ => false
  end.

Definition sh_own_params (params indices : list (bool * mv_shape)) : bool :=
  match indices with
  | [] => forallb (fun d => negb d.1 && sh_own_entry d.2) params
  | _ :: _ => false
  end.

Definition sh_eta (nprojs : nat) (indices : list (bool * mv_shape))
    (ctors : list (list (bool * mv_shape) * list mv_shape)) : bool :=
  match ctors, indices with
  | [c], [] => Nat.eqb nprojs #|filter (fun d => negb d.1) c.1|
  | _, _ => false
  end.

(** [params] and [indices] are in context order, the innermost first. *)
Definition sh_ind_movable (cofinite : bool) (nprojs : nat) (i : inductive) (u0 : Instance.t)
    (params indices : list (bool * mv_shape))
    (ctors : list (list (bool * mv_shape) * list mv_shape)) : bool :=
  if sh_eta nprojs indices ctors then false else
  if cofinite then false else
  match nprojs with
  | 0 =>
    sh_movable_tel [] (List.rev (indices ++ params))
    && forallb (fun d => sh_other_entry d.2) indices
    && forallb (sh_ctor_movable (sh_own_params params indices) i u0 (map snd params)) ctors
  | S _ => false
  end.

(** * The PCUIC reading *)

Definition p_head (e : term) : mv_head :=
  match e with
  | tRel j => hd_rel j
  | tSort _ => hd_sort
  | tInd i u [] => hd_ind i u
  | tConstruct _ _ u [] => hd_cstr u
  | tConst _ u => hd_const u
  | _ => hd_other
  end.

Definition p_shape (e : term) : mv_shape :=
  match e with
  | tProd _ _ _ A B =>
    match p_head A, p_head B with hd_rel j, hd_sort => sh_arity j | _, _ => sh_other end
  | tApp _ _ _ _ _ f a =>
    match p_head f with hd_rel j => sh_app j (hd_atom (p_head a)) | _ => sh_other end
  | tInd i u args => sh_ind i u (map (fun a => hd_arg (p_head a)) args)
  | e => hd_shape (p_head e)
  end.

Definition p_decl (d : context_decl) : bool * mv_shape :=
  (isSome d.(decl_body), p_shape (ea d.(decl_type))).

Definition p_ctor (cd : constructor_body) : list (bool * mv_shape) * list mv_shape :=
  (map p_decl (List.rev cd.(cstr_args)), map (fun t => p_shape (ea t)) cd.(cstr_indices)).

Ltac dt :=
  repeat (cbn;
    match goal with
    | |- context [match ?x with _ => _ end] =>
      is_var x; match type of x with term => idtac | list term => idtac end; destruct x
    | |- context [p_head ?x] => is_var x; destruct x
    end); cbn.

Lemma p_first_order k e : first_order k e = sh_first_order k (p_shape e).
Proof. destruct e; dt; reflexivity. Qed.

Lemma p_field_atom k e : field_atom k e = sh_field_atom k (p_shape e).
Proof.
  unfold field_atom, sh_field_atom. rewrite p_first_order. f_equal.
  unfold closed_const, sh_closed_const. destruct e; dt; reflexivity.
Qed.

Lemma p_atom_first_order k e : first_order k e = at_first_order k (hd_atom (p_head e)).
Proof. destruct e; dt; reflexivity. Qed.

Lemma p_is_sort (e : term) :
  match e with tSort _ => true | _ => false end =
  match p_shape e with sh_sort => true | _ => false end.
Proof. destruct e; dt; reflexivity. Qed.

Lemma p_entry_movable pre ty :
  entry_movable pre ty = sh_entry_movable (map p_shape pre) (p_shape (ea ty)).
Proof.
  unfold entry_movable.
  assert (hs : forall j, match nth_error pre j with Some (tSort _) => true | _ => false end =
    match nth_error (map p_shape pre) j with Some sh_sort => true | _ => false end).
  { intros j. rw nth_error_map. destruct (nth_error pre j) as [x|]; [|reflexivity].
    cbn. destruct x; dt; reflexivity. }
  revert hs. generalize (map p_shape pre) as pre'. generalize pre as l.
  intros l pre' hs. destruct (ea ty); dt; try reflexivity; apply hs.
Qed.

Lemma p_movable_tel pre tel :
  movable_tel pre tel = sh_movable_tel (map p_shape pre) (map p_decl tel).
Proof.
  induction tel as [|d tel ih] in pre |- *; [reflexivity|].
  cbn [movable_tel map sh_movable_tel p_decl fst snd]. rw ih p_entry_movable. cbn [map].
  destruct (decl_body d); reflexivity.
Qed.

Lemma p_is_rels k n args :
  is_rels k n args = sh_is_rels k n (map (fun a => hd_arg (p_head a)) args).
Proof.
  induction args as [|a args ih] in n |- *; [destruct n; reflexivity|].
  destruct a; dt; try (destruct n; reflexivity).
  destruct n; [reflexivity|]. cbn. now rw ih.
Qed.

Definition p_params (mdecl : mutual_inductive_body) : list mv_shape :=
  map snd (map p_decl mdecl.(ind_params)).

Lemma p_params_length mdecl : #|p_params mdecl| = #|mdecl.(ind_params)|.
Proof. unfold p_params. now rw !length_map. Qed.

Lemma p_params_nth mdecl n :
  nth_error (p_params mdecl) n =
  option_map (fun d => p_shape (ea d.(decl_type))) (nth_error mdecl.(ind_params) n).
Proof. unfold p_params. rw map_map nth_error_map. reflexivity. Qed.

Definition p_u0 (mdecl : mutual_inductive_body) : Instance.t :=
  Instance.of_level_instance (abstract_instance mdecl.(ind_universes)).

Lemma p_own_occurrence i mdecl k e :
  own_occurrence i mdecl k e = sh_own i (p_u0 mdecl) (p_params mdecl) k (p_shape e).
Proof.
  destruct e; try (dt; reflexivity).
  cbn. now rw p_is_rels p_params_length.
Qed.

Lemma p_arity_shape (e : term) :
  match e with tProd _ _ _ (tRel j) (tSort _) => Some j | _ => None end =
  match p_shape e with sh_arity j => Some j | _ => None end.
Proof. destruct e; dt; reflexivity. Qed.

Lemma p_arity_field_ok mdecl k ty :
  arity_field_ok mdecl k ty = sh_arity_field (p_params mdecl) k (p_shape (ea ty)).
Proof.
  unfold arity_field_ok. destruct (ea ty); dt; try reflexivity.
  all: rw p_params_nth p_params_length ?p_atom_first_order.
  all: match goal with |- context [nth_error (ind_params ?m) ?n] =>
    destruct (nth_error (ind_params m) n) as [d|] end; cbn; [|reflexivity].
  all: f_equal; match goal with |- context [ea ?t] => destruct (ea t) end; dt; reflexivity.
Qed.

Lemma p_field_ok own i mdecl k ty :
  field_ok own i mdecl k ty =
  sh_field_ok own i (p_u0 mdecl) (p_params mdecl) k (p_shape (ea ty)).
Proof.
  unfold field_ok, sh_field_ok.
  rw p_field_atom p_arity_field_ok. f_equal.
  destruct (ea ty) eqn:E; try (rw p_own_occurrence; dt; reflexivity).
  cbn. rw p_params_nth. destruct (nth_error (ind_params mdecl) (n - k)) as [d|]; cbn; [|reflexivity].
  f_equal. apply p_is_sort.
Qed.

Lemma p_fields_ok own i mdecl k tel :
  fields_ok own i mdecl k tel =
  sh_fields_ok own i (p_u0 mdecl) (p_params mdecl) k (map p_decl tel).
Proof.
  induction tel as [|d tel ih] in k |- *; [reflexivity|].
  cbn [fields_ok map sh_fields_ok p_decl fst snd]. rw ih p_field_ok.
  destruct (decl_body d); reflexivity.
Qed.

Lemma p_other_entry ty : other_entry ty = sh_other_entry (p_shape (ea ty)).
Proof. unfold other_entry. destruct (ea ty); dt; reflexivity. Qed.

Lemma p_index_ok mdecl k t :
  index_ok mdecl k t = sh_index_ok (p_params mdecl) k (p_shape (ea t)).
Proof.
  unfold index_ok, sh_index_ok. rw p_first_order. f_equal.
  destruct (ea t); dt; try reflexivity.
  rw p_params_nth. destruct (nth_error (ind_params mdecl) (n - k)); cbn; [|reflexivity].
  now rw p_other_entry.
Qed.

Lemma p_ctor_movable own i mdecl cd :
  ctor_movable own i mdecl cd =
  sh_ctor_movable own i (p_u0 mdecl) (p_params mdecl) (p_ctor cd).
Proof.
  unfold ctor_movable, sh_ctor_movable, p_ctor. cbn [fst snd].
  rw p_fields_ok forallb_map !length_map List.length_rev. f_equal.
  apply forallb_ext. intro t. apply p_index_ok.
Qed.

Lemma p_own_entry ty : own_entry ty = sh_own_entry (p_shape (ea ty)).
Proof. unfold own_entry. destruct (ea ty); dt; reflexivity. Qed.

Lemma p_own_params mdecl idecl :
  own_params mdecl idecl =
  sh_own_params (map p_decl mdecl.(ind_params)) (map p_decl idecl.(ind_indices)).
Proof.
  unfold own_params, sh_own_params. destruct (ind_indices idecl); [|reflexivity].
  cbn [map]. rw forallb_map. apply forallb_ext. intro d. cbn. rw p_own_entry.
  destruct (decl_body d); reflexivity.
Qed.

Lemma p_assumptions (Γ : context) :
  context_assumptions Γ = #|filter (fun d : bool * mv_shape => negb d.1) (map p_decl (List.rev Γ))|.
Proof.
  induction Γ as [|d Γ ih]; [reflexivity|].
  cbn [List.rev context_assumptions]. rw map_app filter_app length_app ih.
  destruct d as [na [b|] ty]; cbn; lia.
Qed.

Lemma p_eta idecl :
  eta_record idecl =
  sh_eta #|idecl.(ind_projs)| (map p_decl idecl.(ind_indices)) (map p_ctor idecl.(ind_ctors)).
Proof.
  unfold eta_record, sh_eta. destruct (ind_ctors idecl) as [|cd [|]]; cbn [map]; try reflexivity.
  destruct (ind_indices idecl); cbn [map]; [|reflexivity].
  now rw p_assumptions.
Qed.

Theorem p_ind_movable i mdecl idecl :
  ind_movable i mdecl idecl =
  sh_ind_movable (isCoFinite mdecl.(ind_finite)) #|idecl.(ind_projs)| i (p_u0 mdecl)
    (map p_decl mdecl.(ind_params)) (map p_decl idecl.(ind_indices))
    (map p_ctor idecl.(ind_ctors)).
Proof.
  unfold ind_movable, sh_ind_movable. rw -p_eta.
  destruct (eta_record idecl); [reflexivity|].
  destruct (isCoFinite _); [reflexivity|].
  destruct (ind_projs idecl); [|reflexivity]. cbn [length].
  rw p_movable_tel. unfold app_context. rw map_rev map_app.
  rw !forallb_map. cbn [map]. f_equal; [f_equal|].
  - apply forallb_ext. intro d. apply p_other_entry.
  - apply forallb_ext. intro cd. rw p_own_params. apply p_ctor_movable.
Qed.

(** * The Template reading

    A Template constructor declaration is open over the arities of its block:
    [ab] is the number of local binders below which the arities sit, and
    [None] where nothing was abstracted (parameters and indices). *)
Section TemplateReading.
  Context (kn : kername) (ninds : nat) (u0 : Instance.t).

  Definition t_rel (ab : option nat) (j : nat) : nat + nat :=
    match ab with
    | None => inl j
    | Some K =>
      if Nat.ltb j K then inl j
      else if Nat.ltb j (K + ninds) then inr (ninds - S (j - K))
      else inl (j - ninds)
    end.

  Definition t_head (ab : option nat) (t : T.term) : mv_head :=
    match t with
    | T.tRel j =>
      match t_rel ab j with
      | inl j' => hd_rel j'
      | inr b => hd_ind (mkInd kn b) u0
      end
    | T.tSort _ => hd_sort
    | T.tInd i u => hd_ind i u
    | T.tConstruct _ _ u => hd_cstr u
    | T.tConst _ u => hd_const u
    | _ => hd_other
    end.

  Definition t_is_sort (t : T.term) : bool :=
    match t with T.tSort _ => true | _ => false end.

  Definition t_shape (ab : option nat) (t : T.term) : mv_shape :=
    match t with
    | T.tProd _ A B =>
      match t_head ab A with
      | hd_rel j => if t_is_sort B then sh_arity j else sh_other
      | _ => sh_other
      end
    | T.tApp f args =>
      match t_head ab f with
      | hd_rel j =>
        match args with
        | [x] => sh_app j (hd_atom (t_head ab x))
        | _ => sh_other
        end
      | hd_ind i u => sh_ind i u (map (fun a => hd_arg (t_head ab a)) args)
      | _ => sh_other
      end
    | t => hd_shape (t_head ab t)
    end.

  Definition t_decl (ab : option nat) (d : TE.context_decl) : bool * mv_shape :=
    (isSome d.(TB.decl_body), t_shape ab d.(TB.decl_type)).

  (** The fields of a constructor, the outermost first: the field with [m]
      fields before it sits below [npars + m] local binders. *)
  Fixpoint t_fields (npars : nat) (Γ : TE.context) : list (bool * mv_shape) :=
    match Γ with
    | [] => []
    | d :: Γ => t_fields npars Γ ++ [t_decl (Some (npars + #|Γ|)) d]
    end.

  Definition t_ctor (npars : nat) (cd : TE.constructor_body) :
      list (bool * mv_shape) * list mv_shape :=
    (t_fields npars cd.(TE.cstr_args),
     map (t_shape (Some (npars + #|cd.(TE.cstr_args)|))) cd.(TE.cstr_indices)).

  (** The test on the parts of a Template block. *)
  Definition template_movable_parts (finite : recursivity_kind) (params : TE.context)
      (i : nat) (indices : TE.context) (ctors : list TE.constructor_body) (nprojs : nat) : bool :=
    sh_ind_movable (isCoFinite finite) nprojs (mkInd kn i) u0
      (map (t_decl None) params) (map (t_decl None) indices) (map (t_ctor #|params|) ctors).

  (** ** Reading a translated term *)

  Definition tr (ab : option nat) (t : T.term) : T.term :=
    match ab with
    | None => t
    | Some K => abstract_inductive_block kn ninds K u0 t
    end.

  Lemma tr_mkApps ab f l : tr ab (T.mkApps f l) = T.mkApps (tr ab f) (map (tr ab) l).
  Proof.
    destruct ab; cbn; [apply abstract_inductive_block_mkApps'|].
    now rw map_id.
  Qed.

  Lemma mkApps_single (h x : T.term) :
    (exists g l, h = T.tApp g l /\ T.mkApps h [x] = T.tApp g (l ++ [x]))
    \/ (T.mkApps h [x] = T.tApp h [x] /\ forall g l, h <> T.tApp g l).
  Proof.
    destruct h; try (right; split; [reflexivity|intros; discriminate]).
    left. eexists _, _. split; reflexivity.
  Qed.

  Lemma mkApps_cons_app (h x : T.term) l : exists g l', T.mkApps h (x :: l) = T.tApp g l' /\ l' <> [] /\
    ((h = g /\ l' = x :: l) \/ (exists l0, h = T.tApp g l0 /\ l' = l0 ++ x :: l)).
  Proof.
    destruct h; try (eexists _, _; split; [reflexivity|split; [discriminate|left; split; reflexivity]]).
    eexists _, _. split; [reflexivity|]. split.
    - destruct args; discriminate.
    - right. eexists. split; reflexivity.
  Qed.

  Lemma t_rel_abs K n :
    t_rel (Some K) (if Nat.leb K n then ninds + n else n) = inl n.
  Proof.
    unfold t_rel. destruct (Nat.leb_spec K n).
    - destruct (Nat.ltb_spec (ninds + n) K); [lia|].
      destruct (Nat.ltb_spec (ninds + n) (K + ninds)); [lia|]. f_equal. lia.
    - destruct (Nat.ltb_spec n K); [reflexivity|lia].
  Qed.

  Lemma t_rel_block K b : b < ninds -> t_rel (Some K) (K + (ninds - S b)) = inr b.
  Proof.
    intro h. unfold t_rel.
    destruct (Nat.ltb_spec (K + (ninds - S b)) K); [lia|].
    destruct (Nat.ltb_spec (K + (ninds - S b)) (K + ninds)); [|lia]. f_equal. lia.
  Qed.

  Lemma t_head_node ab ind u : t_head ab (tr ab (T.tInd ind u)) = hd_ind ind u.
  Proof.
    destruct ab as [K|]; [|reflexivity]. cbn [tr abstract_inductive_block].
    match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; [|reflexivity].
    move/andP: E => [] /andP [] h1 /Nat.ltb_spec0 hlt h3.
    destruct (eqb_spec (inductive_mind ind) kn) as [e|]; [|discriminate].
    destruct (eqb_spec u u0) as [e'|]; [|discriminate].
    cbn [t_head]. rw t_rel_block; [assumption|]. subst. destruct ind; reflexivity.
  Qed.

  Lemma tr_node_not_app ab ind u g l : tr ab (T.tInd ind u) <> T.tApp g l.
  Proof.
    destruct ab as [K|]; cbn [tr abstract_inductive_block]; [|discriminate].
    match goal with |- context [if ?c then _ else _] => destruct c end; discriminate.
  Qed.

  Ltac is_app_tac :=
    match goal with |- context [T.mkApps ?h (?x :: ?l)] =>
      let g := fresh "g" in let l' := fresh "l'" in
      destruct (mkApps_cons_app h x l) as [g [l' [-> _]]] end.

  Lemma head_trans ab (t : term) : t_head ab (tr ab (trans t)) = p_head (ea t).
  Proof.
    induction t; try (destruct ab; reflexivity).
    - destruct ab as [K|]; [|reflexivity].
      cbn [trans tr abstract_inductive_block t_head]. now rw t_rel_abs.
    - assumption.
    - cbn [trans ea]. rw tr_mkApps. cbn [map]. is_app_tac. reflexivity.
    - cbn [trans ea]. rw tr_mkApps. destruct args as [|a args]; cbn [map].
      + apply t_head_node.
      + is_app_tac. reflexivity.
    - cbn [trans ea]. rw tr_mkApps. destruct args as [|a args]; cbn [map].
      + destruct ab; reflexivity.
      + is_app_tac. reflexivity.
    - destruct prim as [tag value]. destruct value; destruct ab; reflexivity.
    - assumption.
  Qed.
  Lemma is_sort_trans ab (t : term) :
    t_is_sort (tr ab (trans t)) = match p_head (ea t) with hd_sort => true | _ => false end.
  Proof.
    rw -(head_trans ab). generalize (tr ab (trans t)). intro X.
    destruct X; try reflexivity. cbn. destruct (t_rel ab n); reflexivity.
  Qed.

  Lemma tr_prod ab na A B :
    tr ab (T.tProd na A B) = T.tProd na (tr ab A) (tr (option_map S ab) B).
  Proof. destruct ab; reflexivity. Qed.

  (** The head and the length of an application chain over a node. *)
  Fixpoint p_spine (e : term) : option (inductive * Instance.t * nat) :=
    match e with
    | tInd i u args => Some (i, u, #|args|)
    | tApp _ _ _ _ _ f _ =>
      match p_spine f with
      | Some (i, u, m) => Some (i, u, S m)
      | None => None
      end
    | _ => None
    end.

  (** The one shape the two readings tell apart: an application (not a node)
      whose chain stands on the node of [i] and has [n] arguments in all. *)
  Definition own_bad (i : inductive) (n : nat) (ty : term) : bool :=
    match ea ty with
    | tApp _ _ _ _ _ f _ =>
      match p_spine f with
      | Some (j, _, m) => eqb j i && Nat.eqb (S m) n
      | None => false
      end
    | _ => false
    end.

  Lemma p_head_ind e i u : p_head e = hd_ind i u -> e = tInd i u [].
  Proof.
    destruct e; cbn; try discriminate.
    all: destruct args; try discriminate.
    intros [= -> ->]. reflexivity.
  Qed.

  Lemma spine_trans ab (t : term) g l :
    tr ab (trans t) = T.tApp g l ->
    l <> [] /\ forall j u, t_head ab g = hd_ind j u -> p_spine (ea t) = Some (j, u, #|l|).
  Proof.
    induction t in g, l |- *; try solve [destruct ab; cbn; discriminate]; try solve [eauto].
    - (* tApp *)
      cbn [trans ea]. rw tr_mkApps. cbn [map].
      match goal with |- T.mkApps ?h [?x] = _ -> _ =>
        destruct (mkApps_single h x) as [[g0 [l0 [eh ->]]] | [-> hn]] end; intros [= <- <-].
      + split; [destruct l0; discriminate|]. intros j u hj. cbn [p_spine].
        match goal with IH : forall g l, _ -> _ |- _ => destruct (IH _ _ eh) as [_ hsp] end.
        rw (hsp _ _ hj) length_app. cbn. repeat f_equal. lia.
      + split; [discriminate|]. intros j u hj. rw head_trans in hj. apply p_head_ind in hj.
        cbn [p_spine]. rw hj. reflexivity.
    - (* tInd *)
      cbn [trans ea]. rw tr_mkApps. destruct args as [|a args]; cbn [map].
      + cbn [T.mkApps]. intro h. exfalso. exact (tr_node_not_app _ _ _ _ _ h).
      + match goal with |- T.mkApps ?h (?x :: ?l0) = _ -> _ =>
          destruct (mkApps_cons_app h x l0) as [g' [l' [-> [hne [[<- ->] | [l1 [e _]]]]]]] end.
        * intros [= <- <-]. split; [discriminate|]. intros j u hj. rw t_head_node in hj.
          injection hj as <- <-. cbn [p_spine length]. now rw !length_map.
        * exfalso. exact (tr_node_not_app _ _ _ _ _ e).
    - (* tConstruct *)
      cbn [trans ea]. rw tr_mkApps. destruct args as [|a args]; cbn [map].
      + destruct ab; discriminate.
      + match goal with |- T.mkApps ?h (?x :: ?l0) = _ -> _ =>
          destruct (mkApps_cons_app h x l0) as [g' [l' [-> [hne [[<- ->] | [l1 [e _]]]]]]] end.
        * intros [= <- <-]. split; [discriminate|]. intros j u hj. destruct ab; discriminate.
        * destruct ab; discriminate.
    - destruct prim as [tag value]. destruct value; destruct ab; cbn; discriminate.
  Qed.

  (** The Template reading is the reading of the erasure, except on an
      application chain over a node, which Template flattens. *)
  Definition flat_rel (t : term) (sf sr : mv_shape) : Prop :=
    sf = sr \/
    (sr = sh_other /\ exists j u l, sf = sh_ind j u l /\ l <> [] /\
      forall i n, own_bad i n t = false -> j = i -> #|l| <> n).

  Lemma shape_trans ab (t : term) : flat_rel t (t_shape ab (tr ab (trans t))) (p_shape (ea t)).
  Proof.
    induction t in ab |- *; try solve [left; destruct ab; reflexivity];
      try (match goal with IH : forall ab, flat_rel _ _ _ |- _ => exact (IH ab) end).
    - (* tRel *)
      left. transitivity (hd_shape (t_head ab (tr ab (trans (tRel n))))); [destruct ab; reflexivity|].
      now rw head_trans.
    - (* tProd *)
      left. cbn [trans ea p_shape]. rw tr_prod. cbn [t_shape]. rw head_trans is_sort_trans.
      repeat match goal with |- context [p_head ?e] => destruct (p_head e) end; reflexivity.
    - (* tApp *)
      cbn [trans ea p_shape]. rw tr_mkApps. cbn [map].
      match goal with |- context [T.mkApps ?h [?x]] =>
        destruct (mkApps_single h x) as [[g0 [l0 [eh ->]]] | [-> hn]] end.
      + cbn [t_shape].
        match type of eh with tr _ (trans ?f) = _ =>
          pose proof (hh := head_trans ab f); destruct (spine_trans ab f _ _ eh) as [hne hsp] end.
        rw eh in hh. cbn [t_head] in hh. rw -hh.
        destruct (t_head ab g0) eqn:hg; try (left; reflexivity).
        * left. destruct l0 as [|? [|? ?]]; [now elim hne|reflexivity|reflexivity].
        * right. split; [reflexivity|]. eexists _, _, _. split; [reflexivity|].
          split; [destruct l0; discriminate|]. intros i' n hb e. subst i'.
          unfold own_bad in hb. cbn [ea] in hb. rw (hsp _ _ eq_refl) in hb. rw eqb_refl in hb.
          cbn [andb] in hb. apply Nat.eqb_neq in hb. rw length_map length_app. cbn. lia.
      + cbn [t_shape map]. rw !head_trans.
        match goal with |- context [match p_head ?e with _ => _ end] =>
          destruct (p_head e) eqn:hf end; try (left; reflexivity).
        right. split; [reflexivity|]. eexists _, _, _. split; [reflexivity|].
        split; [discriminate|]. intros i' n hb e. subst i'. apply p_head_ind in hf.
        unfold own_bad in hb. cbn [ea] in hb. rw hf in hb. cbn [p_spine length] in hb.
        rw eqb_refl in hb. cbn [andb] in hb. apply Nat.eqb_neq in hb. cbn. lia.
    - (* tInd *)
      cbn [trans ea p_shape]. rw tr_mkApps. destruct args as [|a args]; cbn [map].
      + left. cbn [T.mkApps].
        match goal with |- t_shape ab ?X = _ => transitivity (hd_shape (t_head ab X)) end.
        { destruct ab as [K|]; [|reflexivity]. cbn [tr abstract_inductive_block].
          match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity. }
        now rw t_head_node.
      + match goal with |- context [T.mkApps ?h (?x :: ?l0)] =>
          destruct (mkApps_cons_app h x l0) as [g' [l' [-> [hne [[<- ->] | [l1 [e _]]]]]]] end.
        * left. cbn [t_shape]. rw t_head_node. f_equal. cbn [map]. rw head_trans. f_equal.
          rw !map_map. apply map_ext. intro b. now rw head_trans.
        * exfalso. exact (tr_node_not_app _ _ _ _ _ e).
    - (* tConstruct *)
      cbn [trans ea p_shape]. rw tr_mkApps. destruct args as [|a args]; cbn [map].
      + left. destruct ab; reflexivity.
      + match goal with |- context [T.mkApps ?h (?x :: ?l0)] =>
          destruct (mkApps_cons_app h x l0) as [g' [l' [-> [hne [[<- ->] | [l1 [e _]]]]]]] end.
        * left. destruct ab; reflexivity.
        * destruct ab; discriminate.
    - left. destruct prim as [tag value]. destruct value; destruct ab; reflexivity.
  Qed.
End TemplateReading.

(** * The tests do not see the flattening, except at the own occurrence *)

Definition nz (s : mv_shape) : mv_shape :=
  match s with sh_ind _ _ (_ :: _) => sh_other | s => s end.
Definition nzd (d : bool * mv_shape) : bool * mv_shape := (d.1, nz d.2).

Ltac ds s := destruct s as [| | |? ? [|? ?]| | | |].

Lemma flat_rel_nz t sf sr : flat_rel t sf sr -> nz sf = nz sr.
Proof.
  intros [->|[-> [j [u [l [-> [hne _]]]]]]]; [reflexivity|].
  destruct l; [now elim hne|reflexivity].
Qed.

Lemma nz_first_order k s : sh_first_order k (nz s) = sh_first_order k s.
Proof. ds s; reflexivity. Qed.

Lemma nz_sort_nth pre j :
  match nth_error (map nz pre) j with Some sh_sort => true | _ => false end =
  match nth_error pre j with Some sh_sort => true | _ => false end.
Proof. rw nth_error_map. destruct (nth_error pre j) as [s|]; [ds s|]; reflexivity. Qed.

Lemma nz_entry pre s : sh_entry_movable (map nz pre) (nz s) = sh_entry_movable pre s.
Proof. ds s; cbn; try apply nz_sort_nth; reflexivity. Qed.

Lemma nz_movable_tel pre tel :
  sh_movable_tel (map nz pre) (map nzd tel) = sh_movable_tel pre tel.
Proof.
  induction tel as [|d tel ih] in pre |- *; [reflexivity|].
  cbn [map sh_movable_tel nzd fst snd]. rw nz_entry.
  change (nz d.2 :: map nz pre) with (map nz (d.2 :: pre)). now rw ih.
Qed.

Lemma nz_other_entry s : sh_other_entry (nz s) = sh_other_entry s.
Proof. ds s; reflexivity. Qed.

Lemma nz_own_entry s : sh_own_entry (nz s) = sh_own_entry s.
Proof. ds s; reflexivity. Qed.

Lemma nz_own_params params indices :
  sh_own_params (map nzd params) (map nzd indices) = sh_own_params params indices.
Proof.
  destruct indices; cbn; [|reflexivity]. rw forallb_map. apply forallb_ext. intro d.
  cbn. now rw nz_own_entry.
Qed.

Lemma nz_arity_field params k s :
  sh_arity_field (map nz params) k s = sh_arity_field params k s.
Proof.
  destruct s; cbn; try reflexivity. rw nth_error_map length_map.
  destruct (nth_error params (j - k)) as [s|]; [ds s|]; reflexivity.
Qed.

Lemma nz_field_params own i u0 params k s :
  sh_field_ok own i u0 (map nz params) k s = sh_field_ok own i u0 params k s.
Proof.
  unfold sh_field_ok. rw nz_arity_field. f_equal.
  destruct s; cbn; rw ?length_map; try reflexivity. f_equal. apply nz_sort_nth.
Qed.

Lemma nz_fields_params own i u0 params k tel :
  sh_fields_ok own i u0 (map nz params) k tel = sh_fields_ok own i u0 params k tel.
Proof.
  induction tel as [|d tel ih] in k |- *; [reflexivity|].
  cbn [sh_fields_ok]. now rw nz_field_params ih.
Qed.

Lemma nz_index params k s : sh_index_ok (map nz params) k (nz s) = sh_index_ok params k s.
Proof.
  unfold sh_index_ok. rw nz_first_order. f_equal. ds s; cbn; try reflexivity.
  rw nth_error_map. destruct (nth_error params (j - k)); cbn; rw ?nz_other_entry; reflexivity.
Qed.

Lemma sh_is_rels_length k n args : sh_is_rels k n args = true -> #|args| = n.
Proof.
  induction args as [|a args ih] in n |- *; destruct n; cbn; try discriminate; [reflexivity| |].
  - destruct a; discriminate.
  - destruct a; [|discriminate]. move/andP => [] _ h. now rw (ih _ h).
Qed.

Definition field_rel (own : bool) (i : inductive) (n : nat) (df dr : bool * mv_shape) : Prop :=
  df.1 = dr.1 /\
  (df.2 = dr.2 \/
   (dr.2 = sh_other /\ exists j u l, df.2 = sh_ind j u l /\ l <> [] /\
     (own = true -> j = i -> #|l| <> n))).

Definition ctor_rel (own : bool) (i : inductive) (n : nat)
    (cf cr : list (bool * mv_shape) * list mv_shape) : Prop :=
  Forall2 (field_rel own i n) cf.1 cr.1 /\ map nz cf.2 = map nz cr.2.

Lemma fields_rel own i u0 Q k Ff Fr :
  Forall2 (field_rel own i #|Q|) Ff Fr ->
  sh_fields_ok own i u0 Q k Ff = sh_fields_ok own i u0 Q k Fr.
Proof.
  intro h. induction h as [|[bf sf] [br sr] Ff Fr [h1 h2] _ ih] in k |- *; [reflexivity|].
  cbn [sh_fields_ok fst snd] in *. subst br. rw ih. do 2 f_equal.
  destruct h2 as [->|[-> [j [u [l [-> [hne hbad]]]]]]]; [reflexivity|].
  destruct l as [|a l]; [now elim hne|]. unfold sh_field_ok. cbn [sh_field_atom sh_first_order sh_closed_const sh_arity_field sh_own orb].
  destruct own; [|reflexivity]. cbn [andb].
  destruct (eqb_spec j i) as [e|]; [|reflexivity]. cbn [andb].
  destruct (eqb u u0); [|reflexivity]. cbn [andb].
  destruct (sh_is_rels k #|Q| (a :: l)) eqn:E; [|reflexivity].
  apply sh_is_rels_length in E. now elim (hbad eq_refl e E).
Qed.

Lemma field_rel_filter own i n Ff Fr :
  Forall2 (field_rel own i n) Ff Fr ->
  #|filter (fun d : bool * mv_shape => negb d.1) Ff| = #|filter (fun d : bool * mv_shape => negb d.1) Fr|.
Proof.
  intro h. induction h as [|df dr Ff Fr [h1 _] _ ih]; [reflexivity|].
  cbn. rw h1. destruct (negb dr.1); cbn; now rw ih.
Qed.

Lemma forallb_Forall2 {A B} (R : A -> B -> Prop) (f : A -> bool) (g : B -> bool) l l' :
  Forall2 R l l' -> (forall x y, R x y -> f x = g y) -> forallb f l = forallb g l'.
Proof.
  intros h hfg. induction h as [|x y l l' hxy _ ih]; [reflexivity|].
  cbn. now rw (hfg _ _ hxy) ih.
Qed.

Lemma nz_snd X : map nz (map snd X) = map snd (map nzd X).
Proof. rw !map_map. reflexivity. Qed.

Lemma ctor_rel_movable own i u0 Pf Pr cf cr :
  map nz Pf = map nz Pr ->
  ctor_rel own i #|Pr| cf cr ->
  sh_ctor_movable own i u0 Pf cf = sh_ctor_movable own i u0 Pr cr.
Proof.
  intros hP [hF hI]. unfold sh_ctor_movable.
  rw -(nz_fields_params own i u0 Pf) -(nz_fields_params own i u0 Pr) hP.
  rw (fields_rel own i u0 (map nz Pr) 0 cf.1 cr.1); [now rw length_map|].
  f_equal. rw (Forall2_length hF).
  transitivity (forallb (sh_index_ok (map nz Pf) #|cr.1|) (map nz cf.2)).
  { rw forallb_map. apply forallb_ext. intro s. cbn. now rw nz_index. }
  rw hP hI forallb_map. apply forallb_ext. intro s. cbn. now rw nz_index.
Qed.

Lemma sh_ind_movable_flat cof np i u0 Pf Pr If Ir Cf Cr :
  map nzd Pf = map nzd Pr -> map nzd If = map nzd Ir ->
  Forall2 (ctor_rel (sh_own_params Pr Ir) i #|Pr|) Cf Cr ->
  sh_ind_movable cof np i u0 Pf If Cf = sh_ind_movable cof np i u0 Pr Ir Cr.
Proof.
  intros hP hI hC. unfold sh_ind_movable.
  assert (he : sh_eta np If Cf = sh_eta np Ir Cr).
  { unfold sh_eta. destruct hC as [|cf cr Cf Cr [hF _] hC]; [reflexivity|].
    destruct hC; [|reflexivity].
    destruct If, Ir; try discriminate; [|reflexivity].
    now rw (field_rel_filter _ _ _ _ _ hF). }
  rw he. destruct (sh_eta np Ir Cr); [reflexivity|].
  destruct cof; [reflexivity|]. destruct np; [|reflexivity].
  f_equal; [f_equal|].
  - rw -(nz_movable_tel [] (List.rev (If ++ Pf))) -(nz_movable_tel [] (List.rev (Ir ++ Pr))).
    now rw !map_rev !map_app hP hI.
  - transitivity (forallb (fun d : bool * mv_shape => sh_other_entry d.2) (map nzd If)).
    { rw forallb_map. apply forallb_ext. intro d. cbn. now rw nz_other_entry. }
    rw hI forallb_map. apply forallb_ext. intro d. cbn. now rw nz_other_entry.
  - rw -(nz_own_params Pf If) hP hI nz_own_params.
    eapply forallb_Forall2; [exact hC|]. intros cf cr h.
    apply ctor_rel_movable; [|now rw length_map].
    now rw !nz_snd hP.
Qed.

(** * The Template test on a translated block *)

Lemma abstract_block_context_cons kn ninds base u d Γ :
  abstract_block_context kn ninds base u (d :: Γ) =
  TB.map_decl (abstract_inductive_block kn ninds (base + #|Γ|) u) d
  :: abstract_block_context kn ninds base u Γ.
Proof.
  unfold abstract_block_context. rw mapi_cons. cbn [length Nat.pred]. f_equal.
  - now rw Nat.sub_0_r.
  - apply mapi_ext. intros x y.
    replace (#|Γ| - S x) with (Nat.pred #|Γ| - x) by lia. reflexivity.
Qed.

Lemma abstract_block_context_length kn ninds base u Γ :
  #|abstract_block_context kn ninds base u Γ| = #|Γ|.
Proof. unfold abstract_block_context. now rw mapi_length. Qed.

Lemma Forall2_map_same {A B C} (R : B -> C -> Prop) (f : A -> B) (g : A -> C) l :
  (forall x, In x l -> R (f x) (g x)) -> Forall2 R (map f l) (map g l).
Proof.
  induction l as [|x l ih]; intro h; [constructor|].
  cbn. constructor; [apply h; now left|]. apply ih. intros y hy. apply h. now right.
Qed.

Section TranslatedBlock.
  Context (kn : kername) (ninds : nat).

  Lemma decls_nz u0 (Γ : context) :
    map nzd (map (t_decl kn ninds u0 None) (trans_local Γ)) = map nzd (map p_decl Γ).
  Proof.
    unfold trans_local. rw !map_map. apply map_ext. intro d.
    unfold nzd, t_decl, p_decl. cbn. f_equal.
    - destruct (decl_body d); reflexivity.
    - apply (flat_rel_nz (decl_type d)). exact (shape_trans kn ninds u0 None (decl_type d)).
  Qed.

  Lemma fields_trans u0 own (i : inductive) npars (Γ : context) :
    (own = true -> forall d, In d Γ -> own_bad i npars (decl_type d) = false) ->
    Forall2 (field_rel own i npars)
      (t_fields kn ninds u0 npars (abstract_block_context kn ninds npars u0 (trans_local Γ)))
      (map p_decl (List.rev Γ)).
  Proof.
    induction Γ as [|d Γ ih]; intro h; [constructor|].
    cbn [trans_local map]. rw abstract_block_context_cons. cbn [t_fields List.rev].
    rw map_app. apply Forall2_app.
    - apply ih. intros ho d' hd'. apply (h ho). now right.
    - constructor; [|constructor].
      rw abstract_block_context_length. unfold trans_local. rw length_map. split.
      + cbn. destruct (decl_body d); reflexivity.
      + cbn [t_decl p_decl snd TB.map_decl TB.decl_type trans_decl].
        destruct (shape_trans kn ninds u0 (Some (npars + #|Γ|)) (decl_type d))
          as [e|[e [j [u [l [e' [hne hb]]]]]]].
        * left. exact e.
        * right. split; [exact e|]. exists j, u, l. split; [exact e'|]. split; [exact hne|].
          intros ho ej. apply (hb i npars); [|exact ej]. apply (h ho). now left.
  Qed.

  Theorem template_movable_parts_trans (mdecl : mutual_inductive_body) (i : nat)
      (idecl : one_inductive_body) :
    (own_params mdecl idecl = true ->
     forall cd, In cd idecl.(ind_ctors) -> forall d, In d cd.(cstr_args) ->
     own_bad (mkInd kn i) #|mdecl.(ind_params)| (decl_type d) = false) ->
    template_movable_parts kn ninds (p_u0 mdecl) mdecl.(ind_finite)
      (trans_local mdecl.(ind_params)) i (trans_local idecl.(ind_indices))
      (map (trans_constructor_body kn ninds #|mdecl.(ind_params)| (p_u0 mdecl)) idecl.(ind_ctors))
      #|idecl.(ind_projs)|
    = ind_movable (mkInd kn i) mdecl idecl.
  Proof.
    intro hbad. rw p_ind_movable. unfold template_movable_parts.
    rw (map_map (trans_constructor_body _ _ _ _)).
    apply sh_ind_movable_flat; [apply decls_nz|apply decls_nz|].
    apply Forall2_map_same. intros cd hcd. split.
    - cbn [fst t_ctor trans_constructor_body TE.cstr_args p_ctor].
      rw -p_own_params. rw length_map. unfold trans_local at 1. rw length_map.
      apply fields_trans. intros ho d hd. exact (hbad ho cd hcd d hd).
    - cbn [snd t_ctor trans_constructor_body TE.cstr_args TE.cstr_indices p_ctor].
      rw abstract_block_context_length. unfold trans_local. rw !length_map !map_map.
      apply map_ext. intro t.
      apply (flat_rel_nz t).
      exact (shape_trans kn ninds (p_u0 mdecl) (Some (#|ind_params mdecl| + #|cstr_args cd|)) t).
  Qed.
End TranslatedBlock.

(** * The masks of a block

    One entry per movable body of a block that declares a variance. *)
Definition mask_entries := list (inductive * list Variance.t).

Definition mask_lookup (m : mask_entries) (ind : inductive) : option (list Variance.t) :=
  option_map snd (find (fun e => eqb e.1 ind) m).

Definition template_block_masks (kn : kername) (md : TE.mutual_inductive_body) : mask_entries :=
  match md.(TE.ind_variance) with
  | None => []
  | Some v =>
    concat (mapi (fun i id =>
      if template_movable_parts kn #|md.(TE.ind_bodies)|
           (Instance.of_level_instance (abstract_instance md.(TE.ind_universes)))
           md.(TE.ind_finite) md.(TE.ind_params) i id.(TE.ind_indices) id.(TE.ind_ctors)
           #|id.(TE.ind_projs)|
      then [(mkInd kn i, v)] else []) md.(TE.ind_bodies))
  end.

(** The same test on the translation of each part of a PCUIC block. *)
Definition pcuic_block_masks (kn : kername) (md : mutual_inductive_body) : mask_entries :=
  match md.(ind_variance) with
  | None => []
  | Some v =>
    concat (mapi (fun i id =>
      if template_movable_parts kn #|md.(ind_bodies)| (p_u0 md)
           md.(ind_finite) (trans_local md.(ind_params)) i (trans_local id.(ind_indices))
           (map (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (p_u0 md))
              id.(ind_ctors))
           #|id.(ind_projs)|
      then [(mkInd kn i, v)] else []) md.(ind_bodies))
  end.

Lemma mapi_rec_option_out {A B C} (f : A -> option B) (F : nat -> A -> C) (G : nat -> B -> C) l l' k :
  map_option_out (map f l) = Some l' ->
  (forall i x y, f x = Some y -> G i y = F i x) ->
  mapi_rec G l' k = mapi_rec F l k.
Proof.
  intros h hfg. induction l as [|x l ih] in l', k, h |- *.
  - cbn in h. injection h as <-. reflexivity.
  - cbn in h. destruct (f x) as [y|] eqn:E; [|discriminate].
    destruct (map_option_out (map f l)) as [l0|] eqn:E'; [|discriminate].
    injection h as <-. cbn. rw (hfg _ _ _ E). f_equal. now apply ih.
Qed.

Lemma template_block_masks_trans kn md md' :
  trans_minductive_body kn md = Some md' ->
  template_block_masks kn md' = pcuic_block_masks kn md.
Proof.
  unfold trans_minductive_body.
  destruct (map_option_out _) as [bodies|] eqn:E; [|discriminate].
  intros [= <-]. unfold template_block_masks, pcuic_block_masks. cbn.
  destruct (ind_variance md) as [v|]; [|reflexivity]. f_equal.
  pose proof (hl := map_option_out_length _ _ E). rw length_map in hl.
  unfold mapi. eapply mapi_rec_option_out; [exact E|].
  intros i x y hxy. unfold trans_one_ind_body in hxy.
  destruct (ind_kelim x); [|discriminate]. injection hxy as <-. cbn.
  rw -hl. rw length_map. reflexivity.
Qed.

(** The lookup in the masks of a block. *)
Lemma mask_lookup_block_rec {A} kn (v : list Variance.t) (test : nat -> A -> bool) (l : list A) k i :
  mask_lookup (concat (mapi_rec (fun i x => if test i x then [(mkInd kn i, v)] else []) l k))
    (mkInd kn i) =
  if Nat.leb k i then
    match nth_error l (i - k) with
    | Some x => if test i x then Some v else None
    | None => None
    end
  else None.
Proof.
  induction l as [|x l ih] in k |- *.
  - cbn. destruct (Nat.leb k i); [|reflexivity]. now rw nth_error_nil.
  - cbn [mapi_rec concat]. unfold mask_lookup in *.
    destruct (test k x) eqn:E; cbn [app find fst].
    + destruct (eqb_spec (mkInd kn k) (mkInd kn i)) as [e|ne].
      * injection e as <-. rw Nat.leb_refl Nat.sub_diag. cbn. now rw E.
      * rw ih. destruct (Nat.leb_spec (S k) i); destruct (Nat.leb_spec k i); try lia; try reflexivity.
        -- replace (i - k) with (S (i - S k)) by lia. reflexivity.
        -- assert (k = i) by lia. subst. now elim ne.
    + rw ih. destruct (Nat.leb_spec (S k) i); destruct (Nat.leb_spec k i); try lia; try reflexivity.
      * replace (i - k) with (S (i - S k)) by lia. reflexivity.
      * assert (k = i) by lia. subst. rw Nat.sub_diag. cbn. now rw E.
Qed.

Lemma mask_lookup_other_block kn kn' (md : mutual_inductive_body) i :
  kn <> kn' -> mask_lookup (pcuic_block_masks kn md) (mkInd kn' i) = None.
Proof.
  intro hne. unfold pcuic_block_masks. destruct (ind_variance md) as [v|]; [|reflexivity].
  unfold mapi. generalize 0 as k. generalize (ind_bodies md) at 3 as l.
  induction l as [|x l ih]; intro k; [reflexivity|].
  cbn [mapi_rec concat]. unfold mask_lookup in *.
  match goal with |- context [if ?c then _ else _] => destruct c end; cbn [app find fst].
  - destruct (eqb_spec (mkInd kn k) (mkInd kn' i)) as [e|_]; [injection e as e _; now elim hne|].
    apply ih.
  - apply ih.
Qed.

(** The mask of a block at one of its bodies is [ind_var], as soon as no
    field of the body is the shape the two readings tell apart. *)
Theorem pcuic_block_masks_lookup kn (md : mutual_inductive_body) i (id : one_inductive_body) :
  nth_error md.(ind_bodies) i = Some id ->
  (own_params md id = true ->
   forall cd, In cd id.(ind_ctors) -> forall d, In d cd.(cstr_args) ->
   own_bad (mkInd kn i) #|md.(ind_params)| (decl_type d) = false) ->
  mask_lookup (pcuic_block_masks kn md) (mkInd kn i) = ind_var (mkInd kn i) md id.
Proof.
  intros hnth hbad. unfold pcuic_block_masks, ind_var.
  destruct (ind_variance md) as [v|].
  - unfold mapi. rw mask_lookup_block_rec. cbn [Nat.leb]. rw Nat.sub_0_r hnth.
    now rw template_movable_parts_trans.
  - now destruct (ind_movable _ _ _).
Qed.
