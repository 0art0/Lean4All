(** * Run 56 (decision F, stage 1): keys born in copies, closed enumeration

    PLDI 2026 (Lamiaux, Forster, Sozeau, Tabareau) section 3.1 / Appendix E
    specialise a nested occurrence REPEATEDLY: a container occurrence that
    appears in a field of a specialised copy is itself opened as a further
    copy, until the set of copies is closed.  This file is the first stage of
    that iteration for the MVP compiler of [NestedMvpCompile.v].

    - [mvp_born_at K C cmd k m q tc] recognises a BORN occurrence: a fixed
      field [tc] of the container [cmd] of the key [k] whose key-specialised
      reduct (the term the compiler reads, [mvp_fix_red_b]) is a container
      occurrence [tInd C' u' args'] whose uniform arguments mention the
      target and no local variable of the copy constructor (stage 1: no
      captures).  Inner occurrences of the arguments are normalised first
      ([mvp_born_norm]): a sub-occurrence whose key is already known is
      replaced by the reference to its copy, a new one is added (sharing up
      to the substituted uniform arguments, as in PLDI).
    - [mvp_born_pass] is the worklist: it walks the global environment ONCE,
      newest declaration first, and opens the pending keys whose container is
      the current declaration.  A constructor of a declaration can only
      mention strictly older declarations, so the keys born there are
      scheduled later in the same walk.  The recursion is structural on the
      environment (no fuel); a key whose container was already passed (or is
      not declared) is never opened, and the decidable closure check
      [mvp_born_closedb] refuses such inputs.
    - [mvp_compile_born] is the compiled block over the closed key list: the
      old copies with their born fields read as container references, then
      the copies of the born keys.  [mvp_compile_bsw false] is [mvp_compile]
      by [reflexivity].

    Nothing reads this file yet: no gate, no switch of [mvp_hxf].  Proved
    here: the closed list extends [mvp_keys] ([mvp_keys_born_ext], bases of
    old keys unchanged: [mvp_keys_born_base]); a born field had an invalid
    view in the old compiler ([mvp_born_at_invalid]); a block without born
    fields (decided by [mvp_born_noneb]) compiles to the very same block
    ([mvp_compile_born_free]); and every block whose old copies are valid has
    no born field, so its closed list is [mvp_keys] and its compiled block is
    [mvp_compile] ([mvp_compile_born_of_valid]).  Hence a gate reading
    [mvp_compile_born] can only widen. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpTarget.
From Stdlib Require Import ssreflect ssrbool.

Import PCUICEnvironment.

Section Born.
Context {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab}.




(** The container declaration and body of an inductive. *)
Definition mvp_bcontainer (ind : inductive) : option (mutual_inductive_body * one_inductive_body) :=
  match lookup_global Σ ind.(inductive_mind) with
  | Some (InductiveDecl c) =>
    match nth_error c.(ind_bodies) ind.(inductive_ind) with Some b => Some (c, b) | None => None end
  | _ => None
  end.

(** The key of a target-language container occurrence at copy depth [d]:
    the uniform arguments mention the target and no local of depth [< d]
    (stage 1: no captures), the index arguments are target-free. *)
Definition mvp_born_key (d : nat) (t : term) : option (inductive * mvp_key) :=
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    match mvp_bcontainer ind with
    | Some (c, b) =>
      if mvp_icontainer c && (#|args| =? c.(ind_npars) + #|b.(ind_indices)|) &&
         existsb (fun a => negb (no_ind_occ target a)) (firstn c.(ind_npars) args) &&
         forallb (no_ind_occ target) (skipn c.(ind_npars) args) &&
         forallb (fun a => noccur_between 0 d a) args
      then Some (ind, (ind.(inductive_mind), u, map (mvp_lower d) (firstn c.(ind_npars) args)))
      else None
    | None => None
    end
  | _ => None
  end.

(** The reference to the copy of [k'] (body [ind']) at depth [d]. *)
Definition mvp_born_ref (K : list mvp_key) (d : nat) (ind' : inductive) (k' : mvp_key) (idx : list term) : term :=
  tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in Σ K k' + ind'.(inductive_ind)))) (mvp_instance md)
    (mvp_params_at (mvp_npars md) d ++ idx).

(** Normalisation of the arguments: inner occurrences first (innermost
    first), each replaced by the reference to the copy of its key, the key
    added when new.  Structural on the term (through [tInd] arguments only). *)
Fixpoint mvp_born_norm (K : list mvp_key) (d : nat) (t : term) {struct t} : list mvp_key * term :=
  match t with
  | tInd ind u args =>
    let fix go (K : list mvp_key) (l : list term) : list mvp_key * list term :=
      match l with
      | [] => (K, [])
      | a :: l => let r := mvp_born_norm K d a in let r' := go r.1 l in (r'.1, r.2 :: r'.2)
      end in
    let r := go K args in
    match mvp_born_key d (tInd ind u r.2) with
    | Some (ind', k') =>
      let K' := mvp_add k' r.1 in
      match mvp_bcontainer ind' with
      | Some (c, _) => (K', mvp_born_ref K' d ind' k' (skipn c.(ind_npars) r.2))
      | None => (K, t)
      end
    | None => (r.1, tInd ind u r.2)
    end
  | _ => (K, t)
  end.

Fixpoint mvp_born_norms (K : list mvp_key) (d : nat) (l : list term) : list mvp_key * list term :=
  match l with
  | [] => (K, [])
  | a :: l => let r := mvp_born_norm K d a in let r' := mvp_born_norms r.1 d l in (r'.1, r.2 :: r'.2)
  end.

(** A born field: the reduct [t] of a fixed copy field at depth [d] is a
    target-language container occurrence after normalisation of its
    arguments.  Result: the extended key list, the container body, the key,
    the normalised index arguments. *)
Definition mvp_born_field (K : list mvp_key) (d : nat) (t : term)
  : option (list mvp_key * inductive * mvp_key * list term) :=
  if no_ind_occ target t then None else
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    let r := mvp_born_norms K d args in
    match mvp_born_key d (tInd ind u r.2) with
    | Some (ind', k') =>
      match mvp_bcontainer ind' with
      | Some (c, _) => Some (mvp_add k' r.1, ind', k', skipn c.(ind_npars) r.2)
      | None => None
      end
    | None => None
    end
  | _ => None
  end.

(** The key-specialised reduct of a fixed copy field, as the compiler reads it. *)
Definition mvp_born_red (k : mvp_key) (q : nat) (tc : term) : term :=
  mvp_fix_red_b Σ target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 tc)).

Definition mvp_born_at (K : list mvp_key) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat) (tc : term)
  : option (list mvp_key * inductive * mvp_key * list term) :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_fixed => mvp_born_field K (m + q) (mvp_born_red k q tc)
  | _ => None
  end.

(** ** The worklist *)

Fixpoint mvp_born_fields (K : list mvp_key) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat)
  (T : context) : list mvp_key :=
  match T with
  | [] => K
  | d :: T =>
    let K' := match mvp_born_at K C cmd k m q d.(decl_type) with Some r => r.1.1.1 | None => K end in
    mvp_born_fields K' C cmd k m (S q) T
  end.

(** The keys born in the copies of [k], added to [K]. *)
Definition mvp_born_step (K : list mvp_key) (k : mvp_key) : list mvp_key :=
  match mvp_container Σ k with
  | Some cmd =>
    let m := #|mvp_key_caps Σ kn target md k| in
    fold_left (fun K b => fold_left (fun K c => mvp_born_fields K k.1.1 cmd k m 0 (List.rev c.(cstr_args)))
      b.(ind_ctors) K) cmd.(ind_bodies) K
  | None => K
  end.

(** One walk over the environment, newest declaration first: the pending
    keys whose container is the current declaration are opened, the keys
    born there join the pending list.  Structural on [Σr]. *)
Fixpoint mvp_born_pass (Σr : global_declarations) (K todo : list mvp_key) : list mvp_key :=
  match Σr with
  | [] => K
  | (c, _) :: Σr' =>
    let K' := fold_left mvp_born_step (filter (fun k => k.1.1 == c) todo) K in
    mvp_born_pass Σr' K' (filter (fun k => negb (k.1.1 == c)) todo ++ skipn #|K| K')
  end.

(** The closed key list. *)
Definition mvp_keys_born : list mvp_key := mvp_born_pass Σ (mvp_keys Σ kn target md) (mvp_keys Σ kn target md).

(** Closure, decided: opening any key of [K] adds no key. *)
Definition mvp_born_closedb (K : list mvp_key) : bool :=
  forallb (fun k => #|mvp_born_step K k| =? #|K|) K.

(** ** The compiled block over a key list *)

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

(** The copy field of a born key (its base read in [K]). *)
Definition mvp_copy_field_K (K : list mvp_key) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat) (tc : term)
  : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (mvp_base_in Σ K k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_key_sort Σ kn target md k cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed => mvp_view_ccK K (mvp_view_of_term target (mvp_instance md) (mvp_born_red k q tc))
  end.

(** The copy field over [K]: a born field is the reference to the copy of
    its key; otherwise the old field (an old key) or the field over [K]. *)
Definition mvp_copy_field_b (K : list mvp_key) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat) (tc : term)
  : nested_field_view :=
  match mvp_born_at K C cmd k m q tc with
  | Some (_, ind', k', idx) =>
    nfv_container ind' k'.1.2 k'.2 (mvp_params_at (mvp_npars md) (m + q)) idx (mvp_base_in Σ K k' + ind'.(inductive_ind))
  | None =>
    if existsb (fun k0 => k == k0) (mvp_keys Σ kn target md) then mvp_copy_field_m Σ kn target md C cmd k m q tc
    else mvp_copy_field_K K C cmd k m q tc
  end.

Definition mvp_copy_constructor_f (field : nat -> term -> nested_field_view) C cmd k (c : constructor_body)
  : ident * nested_constructor_view :=
  let m := #|mvp_key_caps Σ kn target md k| in
  (c.(cstr_name), nested_parameters_prepend (mvp_key_caps Σ kn target md k)
     (mvp_fields field 0 (mvp_copy_sorts Σ kn target md C cmd k 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Lemma mvp_copy_constructor_f_eq C cmd k c :
  mvp_copy_constructor Σ kn target md C cmd k c =
  mvp_copy_constructor_f (mvp_copy_field Σ kn target md C cmd k) C cmd k c.
Proof. reflexivity. Qed.

Definition mvp_copy_body_b (K : list mvp_key) C cmd k (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := mvp_key_caps Σ kn target md k; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_key_sort Σ kn target md k cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor_f
       (mvp_copy_field_b K C cmd k #|mvp_key_caps Σ kn target md k|) C cmd k) b.(ind_ctors) |}.

Definition mvp_copies_of_b (K : list mvp_key) (k : mvp_key) : list nested_body_view :=
  match mvp_container Σ k with
  | Some cmd => map (mvp_copy_body_b K k.1.1 cmd k) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_copies_K (K : list mvp_key) : list nested_body_view := concat (map (mvp_copies_of_b K) K).

Definition mvp_copies_born : list nested_body_view := mvp_copies_K mvp_keys_born.

Definition mvp_compile_born : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) (mvp_params md) (mvp_originals Σ kn target md) mvp_copies_born.

(** The compiler arm under a switch (not read by any gate in run 56). *)
Definition mvp_compile_bsw (b : bool) : mutual_inductive_body :=
  if b then mvp_compile_born else mvp_compile Σ kn target md.

Lemma mvp_compile_bsw_false : mvp_compile_bsw false = mvp_compile Σ kn target md.
Proof. reflexivity. Qed.

(** ** The closed list extends the old one *)

Lemma mvp_born_norm_ext d t : forall K, exists E, (mvp_born_norm K d t).1 = K ++ E.
Proof.
  induction t using term_forall_list_ind; intros K; cbn [mvp_born_norm fst]; try (exists []; by rewrite app_nil_r).
  set (go := fix go (K : list mvp_key) (l : list term) {struct l} : list mvp_key * list term :=
    match l with [] => (K, []) | a :: l => let r := mvp_born_norm K d a in let r' := go r.1 l in (r'.1, r.2 :: r'.2) end).
  have hgo : forall K, exists E, (go K args).1 = K ++ E.
  { clear K. induction X as [|a l Ha Hl IH]; intros K; cbn.
    - exists []; by rewrite app_nil_r.
    - destruct (Ha K) as [E1 e1]. destruct (IH (mvp_born_norm K d a).1) as [E2 e2].
      exists (E1 ++ E2). by rewrite e2 e1 app_assoc. }
  fold go. destruct (hgo K) as [E1 e1].
  destruct mvp_born_key as [[ind' k']|].
  - destruct mvp_bcontainer as [[c b]|]; cbn.
    + destruct (mvp_add_ext k' (go K args).1) as [E2 e2]. exists (E1 ++ E2). by rewrite e2 e1 app_assoc.
    + exists []; by rewrite app_nil_r.
  - exists E1. exact e1.
Qed.

Lemma mvp_born_norms_ext d l : forall K, exists E, (mvp_born_norms K d l).1 = K ++ E.
Proof.
  induction l as [|a l IH]; intros K; cbn; [exists []; by rewrite app_nil_r|].
  destruct (mvp_born_norm_ext d a K) as [E1 e1]. destruct (IH (mvp_born_norm K d a).1) as [E2 e2].
  exists (E1 ++ E2). by rewrite e2 e1 app_assoc.
Qed.

Lemma mvp_born_field_ext K d t r : mvp_born_field K d t = Some r -> exists E, r.1.1.1 = K ++ E.
Proof.
  rewrite /mvp_born_field. destruct no_ind_occ; [discriminate|]. destruct t; try discriminate.
  destruct (inductive_mind ind == target); [discriminate|].
  destruct mvp_born_key as [[ind' k']|]; [|discriminate]. destruct mvp_bcontainer as [[c b]|]; [|discriminate].
  intros [= <-]; cbn. destruct (mvp_born_norms_ext d args K) as [E1 e1].
  destruct (mvp_add_ext k' (mvp_born_norms K d args).1) as [E2 e2]. exists (E1 ++ E2). by rewrite e2 e1 app_assoc.
Qed.

Lemma mvp_born_at_ext K C cmd k m q tc r : mvp_born_at K C cmd k m q tc = Some r -> exists E, r.1.1.1 = K ++ E.
Proof. rewrite /mvp_born_at. destruct mvp_classify; try discriminate. apply mvp_born_field_ext. Qed.

Lemma mvp_born_fields_ext C cmd k m T : forall K q, exists E, mvp_born_fields K C cmd k m q T = K ++ E.
Proof.
  induction T as [|d T IH]; intros K q; cbn; [exists []; by rewrite app_nil_r|].
  destruct mvp_born_at as [r|] eqn:e.
  - destruct (mvp_born_at_ext _ _ _ _ _ _ _ _ e) as [E1 e1]. destruct (IH r.1.1.1 (S q)) as [E2 e2].
    exists (E1 ++ E2). by rewrite e2 e1 app_assoc.
  - apply IH.
Qed.

Lemma fold_left_ext_app {A : Type} (f : list mvp_key -> A -> list mvp_key) (l : list A) :
  (forall K a, exists E, f K a = K ++ E) -> forall K, exists E, fold_left f l K = K ++ E.
Proof.
  intros hf. induction l as [|a l IH]; intros K; cbn; [exists []; by rewrite app_nil_r|].
  destruct (hf K a) as [E1 e1]. destruct (IH (f K a)) as [E2 e2]. exists (E1 ++ E2). by rewrite e2 e1 app_assoc.
Qed.

Lemma mvp_born_step_ext K k : exists E, mvp_born_step K k = K ++ E.
Proof.
  rewrite /mvp_born_step. destruct mvp_container as [cmd|]; [|exists []; by rewrite app_nil_r].
  apply fold_left_ext_app. intros K' b. apply fold_left_ext_app. intros K'' c. apply mvp_born_fields_ext.
Qed.

Lemma mvp_born_pass_ext Σr : forall K todo, exists E, mvp_born_pass Σr K todo = K ++ E.
Proof.
  induction Σr as [|[c d] Σr IH]; intros K todo; cbn; [exists []; by rewrite app_nil_r|].
  destruct (fold_left_ext_app mvp_born_step (filter (fun k => k.1.1 == c) todo) mvp_born_step_ext K) as [E1 e1].
  rewrite e1. destruct (IH (K ++ E1) (filter (fun k => negb (k.1.1 == c)) todo ++ skipn #|K| (K ++ E1))) as [E2 e2].
  rewrite e2. exists (E1 ++ E2). by rewrite app_assoc.
Qed.

(** The closed list extends [mvp_keys]; the copies of the old keys keep
    their offsets. *)
Lemma mvp_keys_born_ext : exists E, mvp_keys_born = mvp_keys Σ kn target md ++ E.
Proof. apply mvp_born_pass_ext. Qed.

Lemma mvp_keys_born_base k : In k (mvp_keys Σ kn target md) ->
  mvp_base_in Σ mvp_keys_born k = mvp_base_in Σ (mvp_keys Σ kn target md) k.
Proof. destruct mvp_keys_born_ext as [E ->]. apply mvp_base_in_app. Qed.

(** ** A born field was invalid in the old compiler *)

Lemma mvp_born_field_red K d t r : mvp_born_field K d t = Some r ->
  no_ind_occ target t = false /\ exists ind u args, t = tInd ind u args /\ (ind.(inductive_mind) == target) = false.
Proof.
  rewrite /mvp_born_field. destruct no_ind_occ; [discriminate|]. destruct t; try discriminate.
  destruct (inductive_mind ind == target) eqn:e; [discriminate|]. intros _. split; [reflexivity|]. by do 3 eexists.
Qed.

Lemma mvp_born_at_invalid source mt no n K C cmd k m q tc r :
  mvp_born_at K C cmd k m q tc = Some r ->
  nested_field_validb source target mt no n (mvp_copy_field_m Σ kn target md C cmd k m q tc) = false.
Proof.
  rewrite /mvp_born_at /mvp_copy_field_m. destruct mvp_classify; try discriminate.
  intros h. destruct (mvp_born_field_red _ _ _ _ h) as [hno [ind [u [args [ht hi]]]]].
  rewrite /mvp_born_red in ht. rewrite ht. cbn. rewrite hi /=.
  rewrite /mvp_view_c. destruct mvp_inner_keys; cbn; rewrite /nested_retainedb -ht hno; by rewrite !andb_false_r.
Qed.

(** ** Without a born field the compiled block is unchanged *)

Fixpoint mvp_born_fields_noneb (K : list mvp_key) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (m q : nat)
  (T : context) : bool :=
  match T with
  | [] => true
  | d :: T => match mvp_born_at K C cmd k m q d.(decl_type) with
              | Some _ => false
              | None => mvp_born_fields_noneb K C cmd k m (S q) T
              end
  end.

(** No copy of a key of [K] has a born field (decidable). *)
Definition mvp_born_noneb (K : list mvp_key) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => forallb (fun b => forallb (fun c =>
        mvp_born_fields_noneb K k.1.1 cmd k #|mvp_key_caps Σ kn target md k| 0 (List.rev c.(cstr_args)))
        b.(ind_ctors)) cmd.(ind_bodies)
    | None => true end) K.

Lemma mvp_born_fields_none K C cmd k m T : forall q, mvp_born_fields_noneb K C cmd k m q T ->
  mvp_born_fields K C cmd k m q T = K.
Proof.
  induction T as [|d T IH]; intros q; cbn; [reflexivity|].
  destruct mvp_born_at; [discriminate|]. apply IH.
Qed.

Lemma fold_left_fix {A : Type} (f : list mvp_key -> A -> list mvp_key) (l : list A) K :
  (forall a, In a l -> f K a = K) -> fold_left f l K = K.
Proof.
  induction l as [|a l IH]; cbn; [reflexivity|]. intros h. rewrite h; [now left|]. apply IH. intros a' ha'. apply h. now right.
Qed.

Lemma mvp_born_step_none K k : mvp_born_noneb K -> In k K -> mvp_born_step K k = K.
Proof.
  intros hn hk. move: hn => /forallb_forall /(_ k hk). rewrite /mvp_born_step. destruct mvp_container as [cmd|]; [|reflexivity].
  move/forallb_forall => hb. apply fold_left_fix. intros b ib. move: (hb b ib) => /forallb_forall hc.
  apply fold_left_fix. intros c ic. apply mvp_born_fields_none. exact (hc c ic).
Qed.

Lemma mvp_born_pass_none Σr K todo : mvp_born_noneb K -> incl todo K -> mvp_born_pass Σr K todo = K.
Proof.
  intros hn. induction Σr as [|[c d] Σr IH] in todo |- *; cbn; [reflexivity|]. intros hi.
  rewrite fold_left_fix.
  { intros k hk. apply filter_In in hk as [hk _]. apply mvp_born_step_none; [exact hn|exact (hi k hk)]. }
  rewrite skipn_all app_nil_r. apply IH. intros k hk. apply filter_In in hk as [hk _]. exact (hi k hk).
Qed.

Lemma mvp_keys_born_none : mvp_born_noneb (mvp_keys Σ kn target md) -> mvp_keys_born = mvp_keys Σ kn target md.
Proof. intros hn. apply mvp_born_pass_none; [exact hn|apply incl_refl]. Qed.

Lemma mvp_fields_ext_types (f g : nat -> term -> nested_field_view) T T' r : forall q,
  map (fun d : context_decl => d.(decl_type)) T = map (fun d : context_decl => d.(decl_type)) T' ->
  (forall i d, nth_error T' i = Some d -> f (q + i) d.(decl_type) = g (q + i) d.(decl_type)) ->
  mvp_fields f q T r = mvp_fields g q T r.
Proof.
  induction T as [|d T IH] in T' |- *; intros q; cbn; [reflexivity|].
  destruct T' as [|d' T']; [discriminate|]. cbn. intros [= ht hT] h.
  have h0 := h 0 d' eq_refl. rewrite Nat.add_0_r in h0. rewrite ht h0. f_equal. apply (IH T' (S q) hT).
  intros i d0 hd0. rewrite Nat.add_succ_comm. exact (h (S i) d0 hd0).
Qed.

Lemma mvp_born_fields_noneb_nth K C cmd k m T : forall q, mvp_born_fields_noneb K C cmd k m q T ->
  forall i d, nth_error T i = Some d -> mvp_born_at K C cmd k m (q + i) d.(decl_type) = None.
Proof.
  induction T as [|d0 T IH]; intros q h i d hd; [destruct i; discriminate|]. cbn in h.
  destruct i as [|i]; cbn in hd.
  - injection hd as <-. rewrite Nat.add_0_r. destruct mvp_born_at; [discriminate|reflexivity].
  - destruct mvp_born_at; [discriminate|]. rewrite -Nat.add_succ_comm. exact (IH _ h _ _ hd).
Qed.

Lemma mvp_copies_born_none : mvp_born_noneb (mvp_keys Σ kn target md) ->
  mvp_copies_born = mvp_copies Σ kn target md.
Proof.
  intros hn. rewrite /mvp_copies_born /mvp_copies_K (mvp_keys_born_none hn) /mvp_copies.
  f_equal. apply map_ext_in. intros k hk. move: hn => /forallb_forall /(_ k hk) hn.
  rewrite /mvp_copies_of_b /mvp_copies_of. destruct mvp_container as [cmd|]; [|reflexivity].
  apply map_ext_in. intros b ib. move: hn => /forallb_forall /(_ b ib) /forallb_forall hn.
  rewrite /mvp_copy_body_b /mvp_copy_body. f_equal. apply map_ext_in. intros c ic.
  rewrite mvp_copy_constructor_f_eq /mvp_copy_constructor_f. f_equal. f_equal.
  apply (mvp_fields_ext_types _ _ _ (List.rev c.(cstr_args))).
  - rewrite mvp_copy_sorts_types /mvp_inst_sorts map_rev map_map /=. by rewrite map_rev.
  - intros i d hd. cbn. rewrite /mvp_copy_field_b (mvp_born_fields_noneb_nth _ _ _ _ _ _ 0 (hn c ic) i d hd).
    have -> : existsb (fun k0 => k == k0) (mvp_keys Σ kn target md) = true.
    { apply existsb_exists. exists k. split; [exact hk|apply eqb_refl]. }
    reflexivity.
Qed.

Lemma mvp_compile_born_free : mvp_born_noneb (mvp_keys Σ kn target md) ->
  mvp_compile_born = mvp_compile Σ kn target md.
Proof. intros hn. rewrite /mvp_compile_born (mvp_copies_born_none hn). reflexivity. Qed.

(** ** Every block with valid old copies has no born field *)

Lemma nested_prepend_validb source mt no bs v : forall n,
  nested_constructor_validb source target mt no n (nested_parameters_prepend bs v) ->
  nested_constructor_validb source target mt no (n + #|bs|) v.
Proof.
  induction bs as [|b bs IH]; intros n; cbn; [by rewrite Nat.add_0_r|].
  move/andP => [_ h]. rewrite -Nat.add_succ_comm. exact (IH _ h).
Qed.

Lemma mvp_fields_validb_nth source mt no f T r : forall q n,
  nested_constructor_validb source target mt no n (mvp_fields f q T r) ->
  forall i d, nth_error T i = Some d -> nested_field_validb source target mt no (n + i) (f (q + i) d.(decl_type)).
Proof.
  induction T as [|d0 T IH]; intros q n h i d hd; [destruct i; discriminate|]. cbn in h. move/andP: h => [h0 h].
  destruct i as [|i]; cbn in hd.
  - injection hd as <-. by rewrite !Nat.add_0_r.
  - rewrite -!Nat.add_succ_comm. exact (IH _ _ h _ _ hd).
Qed.

Lemma mvp_born_fields_noneb_intro K C cmd k m T : forall q,
  (forall i d, nth_error T i = Some d -> mvp_born_at K C cmd k m (q + i) d.(decl_type) = None) ->
  mvp_born_fields_noneb K C cmd k m q T.
Proof.
  induction T as [|d0 T IH]; intros q h; cbn; [reflexivity|].
  have h0 := h 0 d0 eq_refl. rewrite Nat.add_0_r in h0. rewrite h0. apply IH.
  intros i d hd. rewrite Nat.add_succ_comm. exact (h (S i) d hd).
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

Lemma mvp_copies_validb_born_none : mvp_copies_validb Σ kn target md ->
  mvp_born_noneb (mvp_keys Σ kn target md).
Proof.
  rewrite /mvp_copies_validb. move/andP => [_ hv]. rewrite /mvp_copies_validb_in /mvp_copies in hv.
  apply forallb_forall. intros k hk. destruct (mvp_container Σ k) as [cmd|] eqn:ec; [|reflexivity].
  apply forallb_forall. intros b ib. apply forallb_forall. intros c ic.
  move/forallb_forall: hv => /(_ (mvp_copy_body Σ kn target md k.1.1 cmd k b)) hv.
  forward hv.
  { apply in_concat. exists (mvp_copies_of Σ kn target md k). split; [apply in_map, hk|].
    rewrite /mvp_copies_of ec. by apply in_map. }
  move/forallb_forall: hv => /(_ (mvp_copy_constructor Σ kn target md k.1.1 cmd k c)) hv.
  forward hv by (cbn; by apply in_map).
  rewrite /mvp_copy_constructor /= in hv. apply nested_prepend_validb in hv.
  have hf := mvp_fields_validb_nth _ _ _ _ _ _ 0 _ hv.
  apply mvp_born_fields_noneb_intro. intros i d hd. cbn.
  have hd2 : nth_error (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))) i =
    Some {| decl_name := d.(decl_name); decl_body := d.(decl_body); decl_type := d.(decl_type);
            decl_sort := subst_instance k.1.2 d.(decl_sort) |}.
  { rewrite /mvp_inst_sorts -map_rev nth_error_map hd. reflexivity. }
  have e := mvp_copy_sorts_types Σ kn target md k.1.1 cmd k 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))).
  specialize (e hxf).
  have [d' hd'] := mvp_nth_error_types _ _ _ _ e hd2.
  destruct hd' as [hd' ht]. have hfi := hf i d' hd'. rewrite ht /= in hfi.
  destruct mvp_born_at as [r|] eqn:eb; [|reflexivity].
  rewrite /mvp_copy_field (mvp_born_at_invalid _ _ _ _ _ _ _ _ _ _ _ _ eb) in hfi. discriminate.
Qed.

(** Hence on every block whose old copies are valid, the closed list is
    [mvp_keys] and the compiled block is [mvp_compile]. *)
Lemma mvp_compile_born_of_valid : mvp_copies_validb Σ kn target md ->
  mvp_keys_born = mvp_keys Σ kn target md /\ mvp_compile_born = mvp_compile Σ kn target md.
Proof.
  intros h. have hn := mvp_copies_validb_born_none h.
  split; [exact (mvp_keys_born_none hn)|exact (mvp_compile_born_free hn)].
Qed.

End Born.
