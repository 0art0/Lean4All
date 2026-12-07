From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget.
From Stdlib Require Import ssreflect ssrbool.

Import PCUICEnvironment.

Section Born.
Context {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab}.

(** The container declaration and body of an inductive.  Run 198 (step 3,
    option O2, approved in run 197): the container is the guarded zeta image
    of the raw block, as in [mvp_container]. *)
Definition mvp_bcontainer (ind : inductive) : option (mutual_inductive_body * one_inductive_body) :=
  match lookup_global Σ ind.(inductive_mind) with
  | Some (InductiveDecl c) => let c := NestedMvpZeta.mvp_zeta_gd ind.(inductive_mind) c in
    match nth_error c.(ind_bodies) ind.(inductive_ind) with Some b => Some (c, b) | None => None end
  | _ => None
  end.

Lemma mvp_bcontainer_inv ind c b : mvp_bcontainer ind = Some (c, b) ->
  exists c0, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl c0) /\
    c = NestedMvpZeta.mvp_zeta_gd ind.(inductive_mind) c0 /\ nth_error c.(ind_bodies) ind.(inductive_ind) = Some b.
Proof.
  rw /mvp_bcontainer. destruct (lookup_global Σ _) as [[|c0]|]; try discriminate. cbv zeta.
  destruct (nth_error _ _) as [b'|] eqn:e; [|discriminate]. intros [= <- <-]. by exists c0.
Qed.

Lemma mvp_bcontainer_container ind c b u l : mvp_bcontainer ind = Some (c, b) ->
  mvp_container Σ (ind.(inductive_mind), u, l) = Some c.
Proof. move/mvp_bcontainer_inv => [c0 [hl [-> _]]]. by rw /mvp_container /= hl. Qed.

Lemma mvp_bcontainer_npars ind c b args : mvp_bcontainer ind = Some (c, b) -> mvp_ind_npars Σ ind args = c.(ind_npars).
Proof.
  move/mvp_bcontainer_inv => [c0 [hl [-> _]]]. rw /mvp_ind_npars hl.
  symmetry. exact (proj1 (proj2 (proj2 (NestedMvpZeta.mvp_zeta_gd_inv _ c0)))).
Qed.

(** ** The key table

    Run 57: the worklist state is a table of keys with their capture
    telescopes.  The old keys come first with [mvp_key_caps] (computed once,
    through the keyed twin [mvp_key_caps_k] of [NestedMvpShare.v]); a born
    key is appended with the telescope read at its first occurrence.  An
    entry is appended unless the very same pair (key, telescope) is already
    there, so a key met twice with two different telescopes gets two entries
    and the closure check [mvp_born_closedb] (no duplicate key) refuses. *)
Definition mvp_btab : Type := list (mvp_key * list nested_binder).

Definition mvp_bkeys (T : mvp_btab) : list mvp_key := map fst T.

Definition mvp_bcaps (T : mvp_btab) (k : mvp_key) : list nested_binder :=
  match find (fun e => k == e.1) T with Some e => e.2 | None => [] end.

Definition mvp_badd (k : mvp_key) (bs : list nested_binder) (T : mvp_btab) : mvp_btab :=
  if existsb (fun e => (k == e.1) && forallb2 mvp_binder_eqb bs e.2) T then T else T ++ [(k, bs)].

Definition mvp_btab0 (ik keys : list mvp_key) : mvp_btab :=
  map (fun k => (k, mvp_key_caps_k Σ kn target md ik k)) keys.

Definition mvp_btab_init : mvp_btab :=
  let ik := mvp_inner_keys Σ kn target md in mvp_btab0 ik (mvp_keys_k Σ kn target md ik).

(** ** Born occurrences and their captures *)

(** The key-specialised reduct of a fixed copy field, as the compiler reads it. *)
Definition mvp_born_red (k : mvp_key) (q : nat) (tc : term) : term :=
  mvp_fix_red_b Σ target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 tc)).

(** The binder of the copy-local variable [tRel i] of a copy constructor of
    the key [k] (captures [kc], container [C]/[cmd], container constructor
    fields [Tc] outermost first) at field position [q], i.e. at depth
    [#|kc| + q]; its type is read in the target parameter context.

    - [i < q]: the earlier field [q - 1 - i].  It must be a fixed field
      ([mk_fixed]) whose key-specialised reduct is target-free and closed up
      to the parameters (the v1 restriction of [mvp_cap_binders]).
    - [q <= i]: the capture [i - q] of [k], at position
      [#|kc| - 1 - (i - q)] of [kc]; its type must be closed up to the
      parameters (it is, for the telescopes built by [mvp_cap_binders] and
      by this file).
    Anything else is not representable: [None], the occurrence is not born. *)
Definition mvp_born_capty (k : mvp_key) (kc : list nested_binder) (C : kername) (cmd : mutual_inductive_body)
  (Tc : context) (q i : nat) : option nested_binder :=
  if i <? q then
    match nth_error Tc (q - 1 - i) with
    | Some dc =>
      match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) (q - 1 - i) dc.(decl_type) with
      | mk_fixed =>
        let X := mvp_born_red k (q - 1 - i) dc.(decl_type) in
        if noccur_between 0 (#|kc| + (q - 1 - i)) X && no_ind_occ target X then
          Some {| nb_name := dc.(decl_name); nb_sort := subst_instance k.1.2 dc.(decl_sort);
                  nb_type := mvp_lower (#|kc| + (q - 1 - i)) X |}
        else None
      | _ => None
      end
    | None => None
    end
  else
    match nth_error kc (#|kc| - 1 - (i - q)) with
    | Some b =>
      if noccur_between 0 (#|kc| - 1 - (i - q)) b.(nb_type) then
        Some {| nb_name := b.(nb_name); nb_sort := b.(nb_sort); nb_type := mvp_lower (#|kc| - 1 - (i - q)) b.(nb_type) |}
      else None
    | None => None
    end.

(** The capture telescope of a born key (outermost first, the binder at
    position [p] lifted over the [p] earlier ones), as [mvp_cap_binders]. *)
Fixpoint mvp_born_binders (cty : nat -> option nested_binder) (p : nat) (l : list nat) : option (list nested_binder) :=
  match l with
  | [] => Some []
  | i :: l =>
    match cty i with
    | Some b =>
      match mvp_born_binders cty (S p) l with
      | Some bs => Some ({| nb_name := b.(nb_name); nb_sort := b.(nb_sort); nb_type := lift0 p b.(nb_type) |} :: bs)
      | None => None
      end
    | None => None
    end
  end.

(** The key of a target-language container occurrence at copy depth [d]:
    the uniform arguments mention the target, the index arguments are
    target-free.  Run 57: the copy-local variables ([< d]) free in the
    uniform arguments are CAPTURED ([mvp_occ_captures], as for a first-level
    occurrence) and abstracted ([mvp_abstract]); their telescope must be
    representable ([mvp_born_binders] over [cty]).  The index arguments may
    mention copy-local variables (they are passed at the reference).
    Without captures the key is the stage-1 key ([mvp_abstract_nil]). *)
Definition mvp_born_key (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (inductive * mvp_key * list nat * list nested_binder) :=
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    match mvp_bcontainer ind with
    | Some (c, b) =>
      if mvp_icontainer c && (#|args| =? c.(ind_npars) + #|b.(ind_indices)|) &&
         existsb (fun a => negb (no_ind_occ target a)) (firstn c.(ind_npars) args) &&
         forallb (no_ind_occ target) (skipn c.(ind_npars) args)
      then
        let cs := mvp_occ_captures Σ d t in
        match mvp_born_binders cty 0 (List.rev cs) with
        | Some bs => Some (ind, (ind.(inductive_mind), u, map (mvp_abstract cs d) (firstn c.(ind_npars) args)), cs, bs)
        | None => None
        end
      else None
    | None => None
    end
  | _ => None
  end.

(** The reference to the copy of [k'] (body [ind']) at depth [d]; [idx] are
    the capture arguments followed by the index arguments. *)
Definition mvp_born_ref (T : mvp_btab) (d : nat) (ind' : inductive) (k' : mvp_key) (idx : list term) : term :=
  tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys T) k' + ind'.(inductive_ind)))) (mvp_instance md)
    (mvp_params_at (mvp_npars md) d ++ idx).

(** Normalisation of the arguments: inner occurrences first (innermost
    first), each replaced by the reference to the copy of its key (with its
    capture arguments), the key added when new.  Structural on the term
    (through [tInd] arguments only). *)
Fixpoint mvp_born_norm (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term) {struct t}
  : mvp_btab * term :=
  match t with
  | tInd ind u args =>
    let fix go (T : mvp_btab) (l : list term) : mvp_btab * list term :=
      match l with
      | [] => (T, [])
      | a :: l => let r := mvp_born_norm T d cty a in let r' := go r.1 l in (r'.1, r.2 :: r'.2)
      end in
    let r := go T args in
    match mvp_born_key d cty (tInd ind u r.2) with
    | Some (ind', k', cs, bs) =>
      let T' := mvp_badd k' bs r.1 in
      match mvp_bcontainer ind' with
      | Some (c, _) => (T', mvp_born_ref T' d ind' k' (map tRel (List.rev cs) ++ skipn c.(ind_npars) r.2))
      | None => (T, t)
      end
    | None => (r.1, tInd ind u r.2)
    end
  | _ => (T, t)
  end.

Fixpoint mvp_born_norms (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (l : list term)
  : mvp_btab * list term :=
  match l with
  | [] => (T, [])
  | a :: l => let r := mvp_born_norm T d cty a in let r' := mvp_born_norms r.1 d cty l in (r'.1, r.2 :: r'.2)
  end.

(** A born field: the reduct [t] of a fixed copy field at depth [d] is a
    target-language container occurrence after normalisation of its
    arguments.  Result: the extended table, the container body, the key, the
    capture arguments followed by the normalised index arguments. *)
Definition mvp_born_field (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  if no_ind_occ target t then None else
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    let r := mvp_born_norms T d cty args in
    match mvp_born_key d cty (tInd ind u r.2) with
    | Some (ind', k', cs, bs) =>
      match mvp_bcontainer ind' with
      | Some (c, _) => Some (mvp_badd k' bs r.1, ind', k', map tRel (List.rev cs) ++ skipn c.(ind_npars) r.2)
      | None => None
      end
    | None => None
    end
  | _ => None
  end.

Definition mvp_born_at (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_fixed => mvp_born_field T (#|kc| + q) (mvp_born_capty k kc C cmd Tc q) (mvp_born_red k q tc)
  | _ => None
  end.

(** ** The worklist *)

Fixpoint mvp_born_fields (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (F : context) : mvp_btab :=
  match F with
  | [] => T
  | d :: F =>
    let T' := match mvp_born_at T C cmd k kc Tc q d.(decl_type) with Some r => r.1.1.1 | None => T end in
    mvp_born_fields T' C cmd k kc Tc (S q) F
  end.

(** The keys born in the copies of [k], added to [T]; the captures of [k]
    are read once in the table. *)
Definition mvp_born_step (T : mvp_btab) (k : mvp_key) : mvp_btab :=
  match mvp_container Σ k with
  | Some cmd =>
    let kc := mvp_bcaps T k in
    fold_left (fun T b => fold_left (fun T c =>
      let Tc := List.rev c.(cstr_args) in mvp_born_fields T k.1.1 cmd k kc Tc 0 Tc)
      b.(ind_ctors) T) cmd.(ind_bodies) T
  | None => T
  end.

(** One walk over the environment, newest declaration first: the pending
    keys whose container is the current declaration are opened, the keys
    born there join the pending list.  Structural on [Σr]. *)
Fixpoint mvp_born_pass (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab :=
  match Σr with
  | [] => T
  | (c, _) :: Σr' =>
    let T' := fold_left mvp_born_step (filter (fun k => k.1.1 == c) todo) T in
    mvp_born_pass Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.

(** The closed table and key list. *)
Definition mvp_btab_born : mvp_btab := let T0 := mvp_btab_init in mvp_born_pass Σ T0 (mvp_bkeys T0).

Definition mvp_keys_born : list mvp_key := mvp_bkeys mvp_btab_born.

(** Closure, decided: no key twice, and opening any key adds no entry. *)
Definition mvp_born_closedb (T : mvp_btab) : bool :=
  (#|mvp_dedup (mvp_bkeys T)| =? #|T|) && forallb (fun k => #|mvp_born_step T k| =? #|T|) (mvp_bkeys T).

(** ** The compiled block over a table *)

Fixpoint mvp_view_ccK (K : list mvp_key) (v : nested_field_view) : nested_field_view :=
  match v with
  | nfv_recursive i args =>
    if #|md.(ind_bodies)| <=? i then
      match mvp_key_at Σ K (i - #|md.(ind_bodies)|) with
      | Some (k', b) => nfv_container (mkInd k'.1.1 b) k'.1.2 k'.2 [] args (i - #|md.(ind_bodies)|)
      | None => v
      end
    else v
  | nfv_product na sA sB A body => nfv_product na sA sB A (mvp_view_ccK K body)
  | _ => v
  end.

Section Pieces.
Context (ik keys : list mvp_key).

(** The copy field of a born key (its base read in the table). *)
Definition mvp_copy_field_K (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (m q : nat) (tc : term) : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx)
    (mvp_base_in Σ (mvp_bkeys T) k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_cap_sort kc k.1.2 cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed => mvp_view_ccK (mvp_bkeys T) (mvp_view_of_term target (mvp_instance md) (mvp_born_red k q tc))
  end.

(** The copy field over the table: a born field is the reference to the
    copy of its key; otherwise the old (shared) field for an old key, or the
    field over the table. *)
Definition mvp_copy_field_b (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term) : nested_field_view :=
  match mvp_born_at T C cmd k kc Tc q tc with
  | Some (_, ind', k', idx) =>
    nfv_container ind' k'.1.2 k'.2 (mvp_params_at (mvp_npars md) (#|kc| + q)) idx
      (mvp_base_in Σ (mvp_bkeys T) k' + ind'.(inductive_ind))
  | None =>
    if existsb (fun k0 => k == k0) keys then mvp_copy_field_m_sh Σ target md ik keys C cmd k kc #|kc| q tc
    else mvp_copy_field_K T C cmd k kc #|kc| q tc
  end.

Definition mvp_copy_constructor_b (T : mvp_btab) C cmd k (kc : list nested_binder) (c : constructor_body)
  : ident * nested_constructor_view :=
  let m := #|kc| in
  (c.(cstr_name), nested_parameters_prepend kc
     (mvp_fields (mvp_copy_field_b T C cmd k kc (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Definition mvp_copy_body_b (T : mvp_btab) C cmd k (kc : list nested_binder) (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := kc; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_cap_sort kc k.1.2 cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor_b T C cmd k kc) b.(ind_ctors) |}.

Definition mvp_copies_of_b (T : mvp_btab) (k : mvp_key) : list nested_body_view :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in map (mvp_copy_body_b T k.1.1 cmd k kc) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_copies_T (T : mvp_btab) : list nested_body_view := concat (map (mvp_copies_of_b T) (mvp_bkeys T)).

End Pieces.

Definition mvp_copies_born : list nested_body_view :=
  let ik := mvp_inner_keys Σ kn target md in
  let keys := mvp_keys_k Σ kn target md ik in
  let T0 := mvp_btab0 ik keys in
  mvp_copies_T ik keys (mvp_born_pass Σ T0 keys).

Definition mvp_compile_born : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) (mvp_params md) (mvp_originals Σ kn target md) mvp_copies_born.

(** The compiler arm under a switch (not read by any gate yet). *)
Definition mvp_compile_bsw (b : bool) : mutual_inductive_body :=
  if b then mvp_compile_born else mvp_compile Σ kn target md.

Lemma mvp_compile_bsw_false : mvp_compile_bsw false = mvp_compile Σ kn target md.
Proof. reflexivity. Qed.

(** ** The closed table extends the old one *)

Lemma mvp_badd_ext k bs T : exists E, mvp_badd k bs T = T ++ E.
Proof. rw /mvp_badd. destruct existsb; [exists []; by rw app_nil_r|by eexists]. Qed.

Lemma mvp_born_norm_ext d cty t : forall T, exists E, (mvp_born_norm T d cty t).1 = T ++ E.
Proof.
  induction t using term_forall_list_ind; intros T; cbn [mvp_born_norm fst]; try (exists []; by rw app_nil_r).
  set (go := fix go (T : mvp_btab) (l : list term) {struct l} : mvp_btab * list term :=
    match l with [] => (T, []) | a :: l => let r := mvp_born_norm T d cty a in let r' := go r.1 l in (r'.1, r.2 :: r'.2) end).
  have hgo : forall T, exists E, (go T args).1 = T ++ E.
  { clear T. induction X as [|a l Ha Hl IH]; intros T; cbn.
    - exists []; by rw app_nil_r.
    - destruct (Ha T) as [E1 e1]. destruct (IH (mvp_born_norm T d cty a).1) as [E2 e2].
      exists (E1 ++ E2). by rw e2 e1 app_assoc. }
  fold go. destruct (hgo T) as [E1 e1].
  destruct mvp_born_key as [[[[ind' k'] cs] bs]|].
  - destruct mvp_bcontainer as [[c b]|]; cbn.
    + destruct (mvp_badd_ext k' bs (go T args).1) as [E2 e2]. exists (E1 ++ E2). by rw e2 e1 app_assoc.
    + exists []; by rw app_nil_r.
  - exists E1. exact e1.
Qed.

Lemma mvp_born_norms_ext d cty l : forall T, exists E, (mvp_born_norms T d cty l).1 = T ++ E.
Proof.
  induction l as [|a l IH]; intros T; cbn; [exists []; by rw app_nil_r|].
  destruct (mvp_born_norm_ext d cty a T) as [E1 e1]. destruct (IH (mvp_born_norm T d cty a).1) as [E2 e2].
  exists (E1 ++ E2). by rw e2 e1 app_assoc.
Qed.

Lemma mvp_born_field_ext T d cty t r : mvp_born_field T d cty t = Some r -> exists E, r.1.1.1 = T ++ E.
Proof.
  rw /mvp_born_field. destruct no_ind_occ; [discriminate|]. destruct t; try discriminate.
  destruct (inductive_mind ind == target); [discriminate|].
  destruct mvp_born_key as [[[[ind' k'] cs] bs]|]; [|discriminate]. destruct mvp_bcontainer as [[c b]|]; [|discriminate].
  intros [= <-]; cbn. destruct (mvp_born_norms_ext d cty args T) as [E1 e1].
  destruct (mvp_badd_ext k' bs (mvp_born_norms T d cty args).1) as [E2 e2]. exists (E1 ++ E2). by rw e2 e1 app_assoc.
Qed.

Lemma mvp_born_at_ext T C cmd k kc Tc q tc r : mvp_born_at T C cmd k kc Tc q tc = Some r -> exists E, r.1.1.1 = T ++ E.
Proof. rw /mvp_born_at. destruct mvp_classify; try discriminate. apply mvp_born_field_ext. Qed.

Lemma mvp_born_fields_ext C cmd k kc Tc F : forall T q, exists E, mvp_born_fields T C cmd k kc Tc q F = T ++ E.
Proof.
  induction F as [|d F IH]; intros T q; cbn; [exists []; by rw app_nil_r|].
  destruct mvp_born_at as [r|] eqn:e.
  - destruct (mvp_born_at_ext _ _ _ _ _ _ _ _ _ e) as [E1 e1]. destruct (IH r.1.1.1 (S q)) as [E2 e2].
    exists (E1 ++ E2). by rw e2 e1 app_assoc.
  - apply IH.
Qed.

Lemma fold_left_ext_app {B A : Type} (f : list B -> A -> list B) (l : list A) :
  (forall K a, exists E, f K a = K ++ E) -> forall K, exists E, fold_left f l K = K ++ E.
Proof.
  intros hf. induction l as [|a l IH]; intros K; cbn; [exists []; by rw app_nil_r|].
  destruct (hf K a) as [E1 e1]. destruct (IH (f K a)) as [E2 e2]. exists (E1 ++ E2). by rw e2 e1 app_assoc.
Qed.

Lemma mvp_born_step_ext T k : exists E, mvp_born_step T k = T ++ E.
Proof.
  rw /mvp_born_step. destruct mvp_container as [cmd|]; [|exists []; by rw app_nil_r].
  apply fold_left_ext_app. intros T' b. apply fold_left_ext_app. intros T'' c. apply mvp_born_fields_ext.
Qed.

Lemma mvp_born_pass_ext Σr : forall T todo, exists E, mvp_born_pass Σr T todo = T ++ E.
Proof.
  induction Σr as [|[c d] Σr IH]; intros T todo; cbn; [exists []; by rw app_nil_r|].
  destruct (fold_left_ext_app mvp_born_step (filter (fun k => k.1.1 == c) todo) mvp_born_step_ext T) as [E1 e1].
  rw e1. destruct (IH (T ++ E1) (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| (T ++ E1)))) as [E2 e2].
  rw e2. exists (E1 ++ E2). by rw app_assoc.
Qed.

(** The initial table is [mvp_keys] with [mvp_key_caps]. *)
Definition mvp_btab_c : mvp_btab := map (fun k => (k, mvp_key_caps Σ kn target md k)) (mvp_keys Σ kn target md).

Lemma mvp_btab0_c : mvp_btab0 (mvp_inner_keys Σ kn target md) (mvp_keys Σ kn target md) = mvp_btab_c.
Proof. apply map_ext => k. by rw mvp_key_caps_k_eq. Qed.

Lemma mvp_btab_init_c : mvp_btab_init = mvp_btab_c.
Proof. rw /mvp_btab_init. cbv zeta. rw mvp_keys_k_eq. exact mvp_btab0_c. Qed.

Lemma mvp_bkeys_c : mvp_bkeys mvp_btab_c = mvp_keys Σ kn target md.
Proof. rw /mvp_bkeys /mvp_btab_c map_map. apply map_id. Qed.

Lemma mvp_bcaps_map (f : mvp_key -> list nested_binder) l k : In k l -> mvp_bcaps (map (fun k => (k, f k)) l) k = f k.
Proof.
  rw /mvp_bcaps. induction l as [|a l IH]; cbn; [intros []|]. intros h.
  destruct (eqb_spec k a) as [->|ne]; [reflexivity|]. destruct h as [->|h]; [congruence|]. exact (IH h).
Qed.

Lemma mvp_bcaps_c k : In k (mvp_keys Σ kn target md) -> mvp_bcaps mvp_btab_c k = mvp_key_caps Σ kn target md k.
Proof. apply mvp_bcaps_map. Qed.

Lemma mvp_bcaps_app T E k : In k (mvp_bkeys T) -> mvp_bcaps (T ++ E) k = mvp_bcaps T k.
Proof.
  rw /mvp_bcaps /mvp_bkeys. induction T as [|[a ca] T IH]; cbn; [intros []|]. intros h.
  destruct (eqb_spec k a) as [->|ne]; [reflexivity|]. destruct h as [->|h]; [congruence|]. exact (IH h).
Qed.

(** The closed key list extends [mvp_keys]; the old keys keep their
    offsets and their capture telescopes. *)
Lemma mvp_btab_born_ext : exists E, mvp_btab_born = mvp_btab_c ++ E.
Proof. rw /mvp_btab_born. cbv zeta. rw mvp_btab_init_c. apply mvp_born_pass_ext. Qed.

Lemma mvp_keys_born_ext : exists E, mvp_keys_born = mvp_keys Σ kn target md ++ E.
Proof.
  destruct mvp_btab_born_ext as [E e]. exists (mvp_bkeys E).
  by rw /mvp_keys_born e {1}/mvp_bkeys map_app -/(mvp_bkeys mvp_btab_c) mvp_bkeys_c.
Qed.

Lemma mvp_keys_born_base k : In k (mvp_keys Σ kn target md) ->
  mvp_base_in Σ mvp_keys_born k = mvp_base_in Σ (mvp_keys Σ kn target md) k.
Proof. destruct mvp_keys_born_ext as [E ->]. apply mvp_base_in_app. Qed.

Lemma mvp_keys_born_caps k : In k (mvp_keys Σ kn target md) ->
  mvp_bcaps mvp_btab_born k = mvp_key_caps Σ kn target md k.
Proof.
  intros hk. destruct mvp_btab_born_ext as [E ->]. rw mvp_bcaps_app ?mvp_bkeys_c //. exact (mvp_bcaps_c k hk).
Qed.

(** ** A born field was invalid in the old compiler *)

Lemma mvp_born_field_red T d cty t r : mvp_born_field T d cty t = Some r ->
  no_ind_occ target t = false /\ exists ind u args, t = tInd ind u args /\ (ind.(inductive_mind) == target) = false.
Proof.
  rw /mvp_born_field. destruct no_ind_occ; [discriminate|]. destruct t; try discriminate.
  destruct (inductive_mind ind == target) eqn:e; [discriminate|]. intros _. split; [reflexivity|]. by do 3 eexists.
Qed.

Lemma mvp_born_at_invalid source mt no n T C cmd k kc Tc m q tc r :
  mvp_born_at T C cmd k kc Tc q tc = Some r ->
  nested_field_validb source target mt no n (mvp_copy_field_m Σ kn target md C cmd k m q tc) = false.
Proof.
  rw /mvp_born_at /mvp_copy_field_m. destruct mvp_classify; try discriminate.
  intros h. destruct (mvp_born_field_red _ _ _ _ _ h) as [hno [ind [u [args [ht hi]]]]].
  rw /mvp_born_red in ht. rw ht. cbn. rw hi /=.
  rw /mvp_view_c. destruct mvp_inner_keys; cbn; rw /nested_retainedb -ht hno; by rw !andb_false_r.
Qed.

(** ** Without a born field the compiled block is unchanged *)

Fixpoint mvp_born_fields_noneb (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (F : context) : bool :=
  match F with
  | [] => true
  | d :: F => match mvp_born_at T C cmd k kc Tc q d.(decl_type) with
              | Some _ => false
              | None => mvp_born_fields_noneb T C cmd k kc Tc (S q) F
              end
  end.

(** No copy of a key of [T] has a born field (decidable). *)
Definition mvp_born_noneb (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in forallb (fun b => forallb (fun c =>
        let Tc := List.rev c.(cstr_args) in mvp_born_fields_noneb T k.1.1 cmd k kc Tc 0 Tc)
        b.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) (mvp_bkeys T).

Lemma mvp_born_fields_none T C cmd k kc Tc F : forall q, mvp_born_fields_noneb T C cmd k kc Tc q F ->
  mvp_born_fields T C cmd k kc Tc q F = T.
Proof.
  induction F as [|d F IH]; intros q; cbn; [reflexivity|].
  destruct mvp_born_at; [discriminate|]. apply IH.
Qed.

Lemma fold_left_fix {B A : Type} (f : B -> A -> B) (l : list A) K :
  (forall a, In a l -> f K a = K) -> fold_left f l K = K.
Proof.
  induction l as [|a l IH]; cbn; [reflexivity|]. intros h. rw h; [now left|]. apply IH. intros a' ha'. apply h. now right.
Qed.

Lemma mvp_born_step_none T k : mvp_born_noneb T -> In k (mvp_bkeys T) -> mvp_born_step T k = T.
Proof.
  intros hn hk. move: hn => /forallb_forall /(_ k hk). rw /mvp_born_step. destruct mvp_container as [cmd|]; [|reflexivity].
  move/forallb_forall => hb. apply fold_left_fix. intros b ib. move: (hb b ib) => /forallb_forall hc.
  apply fold_left_fix. intros c ic. apply mvp_born_fields_none. exact (hc c ic).
Qed.

Lemma mvp_born_pass_none Σr T todo : mvp_born_noneb T -> incl todo (mvp_bkeys T) -> mvp_born_pass Σr T todo = T.
Proof.
  intros hn. induction Σr as [|[c d] Σr IH] in todo |- *; cbn; [reflexivity|]. intros hi.
  rw fold_left_fix.
  { intros k hk. apply filter_In in hk as [hk _]. apply mvp_born_step_none; [exact hn|exact (hi k hk)]. }
  rw skipn_all. cbn [mvp_bkeys map]. rw app_nil_r. apply IH. intros k hk. apply filter_In in hk as [hk _]. exact (hi k hk).
Qed.

Lemma mvp_btab_born_none : mvp_born_noneb mvp_btab_c -> mvp_btab_born = mvp_btab_c.
Proof.
  intros hn. rw /mvp_btab_born. cbv zeta. rw mvp_btab_init_c. apply mvp_born_pass_none; [exact hn|apply incl_refl].
Qed.

Lemma mvp_keys_born_none : mvp_born_noneb mvp_btab_c -> mvp_keys_born = mvp_keys Σ kn target md.
Proof. intros hn. by rw /mvp_keys_born (mvp_btab_born_none hn) mvp_bkeys_c. Qed.

Lemma mvp_fields_ext_types (f g : nat -> term -> nested_field_view) T T' r : forall q,
  map (fun d : context_decl => d.(decl_type)) T = map (fun d : context_decl => d.(decl_type)) T' ->
  (forall i d, nth_error T' i = Some d -> f (q + i) d.(decl_type) = g (q + i) d.(decl_type)) ->
  mvp_fields f q T r = mvp_fields g q T r.
Proof.
  induction T as [|d T IH] in T' |- *; intros q; cbn; [reflexivity|].
  destruct T' as [|d' T']; [discriminate|]. cbn. intros [= ht hT] h.
  have h0 := h 0 d' eq_refl. rw Nat.add_0_r in h0. rw ht h0. f_equal. apply (IH T' (S q) hT).
  intros i d0 hd0. rw Nat.add_succ_comm. exact (h (S i) d0 hd0).
Qed.

Lemma mvp_born_fields_noneb_nth T C cmd k kc Tc F : forall q, mvp_born_fields_noneb T C cmd k kc Tc q F ->
  forall i d, nth_error F i = Some d -> mvp_born_at T C cmd k kc Tc (q + i) d.(decl_type) = None.
Proof.
  induction F as [|d0 F IH]; intros q h i d hd; [destruct i; discriminate|]. cbn in h.
  destruct i as [|i]; cbn in hd.
  - injection hd as <-. rw Nat.add_0_r. destruct mvp_born_at; [discriminate|reflexivity].
  - destruct mvp_born_at; [discriminate|]. rw -Nat.add_succ_comm. exact (IH _ h _ _ hd).
Qed.

Lemma mvp_copies_born_none : mvp_born_noneb mvp_btab_c -> mvp_copies_born = mvp_copies Σ kn target md.
Proof.
  intros hn. rw /mvp_copies_born. cbv zeta. rw mvp_keys_k_eq mvp_btab0_c.
  rw (mvp_born_pass_none _ _ _ hn); [rw mvp_bkeys_c; apply incl_refl|].
  rw /mvp_copies_T mvp_bkeys_c /mvp_copies. f_equal. apply map_ext_in. intros k hk.
  move: hn. rw /mvp_born_noneb mvp_bkeys_c => /forallb_forall /(_ k hk) hn.
  rw /mvp_copies_of_b /mvp_copies_of (mvp_bcaps_c k hk) in hn |- *. destruct mvp_container as [cmd|]; [|reflexivity].
  apply map_ext_in. intros b ib. move: hn => /forallb_forall /(_ b ib) /forallb_forall hn.
  rw /mvp_copy_body_b /mvp_copy_body. f_equal. apply map_ext_in. intros c ic.
  rw /mvp_copy_constructor_b /mvp_copy_constructor mvp_copy_sorts_sh_eq. f_equal. f_equal.
  apply (mvp_fields_ext_types _ _ _ (List.rev c.(cstr_args))).
  - rw mvp_copy_sorts_types /mvp_inst_sorts map_rev map_map /=. by rw map_rev.
  - intros i d hd. cbn. rw /mvp_copy_field_b (mvp_born_fields_noneb_nth _ _ _ _ _ _ _ 0 (hn c ic) i d hd).
    have -> : existsb (fun k0 => k == k0) (mvp_keys Σ kn target md) = true.
    { apply existsb_exists. exists k. split; [exact hk|apply eqb_refl]. }
    rw (mvp_copy_field_m_sh_eq Σ kn target md _ _ eq_refl eq_refl). reflexivity.
Qed.

Lemma mvp_compile_born_free : mvp_born_noneb mvp_btab_c -> mvp_compile_born = mvp_compile Σ kn target md.
Proof. intros hn. rw /mvp_compile_born (mvp_copies_born_none hn). reflexivity. Qed.

(** ** Every block with valid old copies has no born field *)

Lemma nested_prepend_validb source mt no bs v : forall n,
  nested_constructor_validb source target mt no n (nested_parameters_prepend bs v) ->
  nested_constructor_validb source target mt no (n + #|bs|) v.
Proof.
  induction bs as [|b bs IH]; intros n; cbn; [by rw Nat.add_0_r|].
  move/andP => [_ h]. rw -Nat.add_succ_comm. exact (IH _ h).
Qed.

Lemma mvp_fields_validb_nth source mt no f T r : forall q n,
  nested_constructor_validb source target mt no n (mvp_fields f q T r) ->
  forall i d, nth_error T i = Some d -> nested_field_validb source target mt no (n + i) (f (q + i) d.(decl_type)).
Proof.
  induction T as [|d0 T IH]; intros q n h i d hd; [destruct i; discriminate|]. cbn in h. move/andP: h => [h0 h].
  destruct i as [|i]; cbn in hd.
  - injection hd as <-. by rw !Nat.add_0_r.
  - rw -!Nat.add_succ_comm. exact (IH _ _ h _ _ hd).
Qed.

Lemma mvp_born_fields_noneb_intro T C cmd k kc Tc F : forall q,
  (forall i d, nth_error F i = Some d -> mvp_born_at T C cmd k kc Tc (q + i) d.(decl_type) = None) ->
  mvp_born_fields_noneb T C cmd k kc Tc q F.
Proof.
  induction F as [|d0 F IH]; intros q h; cbn; [reflexivity|].
  have h0 := h 0 d0 eq_refl. rw Nat.add_0_r in h0. rw h0. apply IH.
  intros i d hd. rw Nat.add_succ_comm. exact (h (S i) d hd).
Qed.

Lemma mvp_nth_error_types (T T' : context) i d :
  map (fun d : context_decl => d.(decl_type)) T = map (fun d : context_decl => d.(decl_type)) T' ->
  nth_error T' i = Some d -> exists d', nth_error T i = Some d' /\ d'.(decl_type) = d.(decl_type).
Proof.
  induction T as [|d0 T IH] in T', i |- *; destruct T' as [|d1 T']; try discriminate; [destruct i; discriminate|].
  cbn. intros [= e0 e]. destruct i as [|i]; cbn.
  - intros [= <-]. exists d0. split; [reflexivity|exact e0].
  - exact (IH _ _ e).
Qed.

Lemma mvp_copies_validb_born_none : mvp_copies_validb Σ kn target md -> mvp_born_noneb mvp_btab_c.
Proof.
  rw /mvp_copies_validb. move/andP => [_ hv]. rw /mvp_copies_validb_in /mvp_copies in hv.
  rw /mvp_born_noneb mvp_bkeys_c.
  apply forallb_forall. intros k hk. rw (mvp_bcaps_c k hk). destruct (mvp_container Σ k) as [cmd|] eqn:ec; [|reflexivity].
  apply forallb_forall. intros b ib. apply forallb_forall. intros c ic.
  move/forallb_forall: hv => /(_ (mvp_copy_body Σ kn target md k.1.1 cmd k b)) hv.
  forward hv.
  { apply in_concat. exists (mvp_copies_of Σ kn target md k). split; [apply in_map, hk|].
    rw /mvp_copies_of ec. by apply in_map. }
  move/forallb_forall: hv => /(_ (mvp_copy_constructor Σ kn target md k.1.1 cmd k c)) hv.
  forward hv by (cbn; by apply in_map).
  rw /mvp_copy_constructor /= in hv. apply nested_prepend_validb in hv.
  have hf := mvp_fields_validb_nth _ _ _ _ _ _ 0 _ hv.
  apply mvp_born_fields_noneb_intro. intros i d hd. cbn.
  have hd2 : nth_error (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))) i =
    Some {| decl_name := d.(decl_name); decl_body := d.(decl_body); decl_type := d.(decl_type);
            decl_sort := subst_instance k.1.2 d.(decl_sort) |}.
  { rw /mvp_inst_sorts -map_rev nth_error_map hd. reflexivity. }
  have e := mvp_copy_sorts_types Σ kn target md k.1.1 cmd k 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))).
  specialize (e hxf).
  have [d' hd'] := mvp_nth_error_types _ _ _ _ e hd2.
  destruct hd' as [hd' ht]. have hfi := hf i d' hd'. rw ht /= in hfi.
  destruct mvp_born_at as [r|] eqn:eb; [|reflexivity].
  rw /mvp_copy_field (mvp_born_at_invalid _ _ _ _ _ _ _ _ _ _ _ _ _ _ eb) in hfi. discriminate.
Qed.

(** Hence on every block whose old copies are valid, the closed table is
    [mvp_keys] with [mvp_key_caps] and the compiled block is [mvp_compile]. *)
Lemma mvp_compile_born_of_valid : mvp_copies_validb Σ kn target md ->
  mvp_keys_born = mvp_keys Σ kn target md /\ mvp_compile_born = mvp_compile Σ kn target md.
Proof.
  intros h. have hn := mvp_copies_validb_born_none h.
  split; [exact (mvp_keys_born_none hn)|exact (mvp_compile_born_free hn)].
Qed.

(** ** Run 62: the copies of a key of a table in the compiled block

    The copies of key [k] of the table [T] sit at [mvp_base_in (mvp_bkeys T) k]
    (first occurrence of [k]), with the captures [mvp_bcaps T k]: the
    instance of the [hcpb] hypothesis of [NestedMvpCtorTyping] Section Copy
    for the generic block at [cps := mvp_copies_T ik keys T]. *)
Lemma mvp_copies_of_b_length ik keys T k : #|mvp_copies_of_b ik keys T k| = mvp_width Σ k.
Proof. rw /mvp_copies_of_b mvp_width_container. destruct (mvp_container Σ k); [apply length_map|reflexivity]. Qed.

Lemma mvp_copies_T_nth ik keys T k cmd b bc : In k (mvp_bkeys T) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc ->
  nth_error (mvp_copies_T ik keys T) (mvp_base_in Σ (mvp_bkeys T) k + b) =
  Some (mvp_copy_body_b ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
Proof.
  intros hin hc hb.
  have hw : b < mvp_width Σ k by rw mvp_width_container hc; apply nth_error_Some_length in hb.
  have e : nth_error (mvp_copies_of_b ik keys T k) b = Some (mvp_copy_body_b ik keys T k.1.1 cmd k (mvp_bcaps T k) bc)
    by rw /mvp_copies_of_b hc nth_error_map hb.
  rw -e /mvp_copies_T. clear e hc hb. generalize (mvp_bkeys T) hin. intros K hK.
  induction K as [|k' K IH]; [destruct hK|]. cbn [map concat mvp_base_in].
  destruct (eqb_spec k k') as [<-|ne].
  - rw nth_error_app_lt //. now rw mvp_copies_of_b_length.
  - destruct hK as [->|hK]; [congruence|].
    rw nth_error_app_ge; rw mvp_copies_of_b_length; [lia|].
    rw -(IH hK). f_equal. lia.
Qed.

Lemma mvp_block_T_body univs ik keys T k cmd b bc : In k (mvp_bkeys T) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc ->
  ∑ bt, (nth_error (nested_declaration_block target univs (mvp_params md) (mvp_originals Σ kn target md)
           (mvp_copies_T ik keys T)).(ind_bodies) (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys T) k + b)) = Some bt) ×
    (bt.(ind_sort) = mvp_cap_sort (mvp_bcaps T k) k.1.2 cmd bc.(ind_sort)@[k.1.2]) ×
    (bt.(ind_indices) = nested_binders_context (mvp_bcaps T k ++ mvp_copy_indices k bc)).
Proof.
  intros hin hc hb. cbn [nested_declaration_block ind_bodies]. rw nth_error_mapi.
  have lo : #|mvp_originals Σ kn target md| = #|md.(ind_bodies)| by rw /mvp_originals length_map.
  rw nth_error_app_ge; [lia|]. rw lo.
  replace (#|md.(ind_bodies)| + _ - #|md.(ind_bodies)|) with (mvp_base_in Σ (mvp_bkeys T) k + b) by lia.
  rw (mvp_copies_T_nth ik keys T k cmd b bc hin hc hb). cbn.
  eexists; split; [reflexivity|split; reflexivity].
Qed.

End Born.
