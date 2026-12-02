(* Distributed under the terms of the MIT license. *)
(** Read a Template term into the LN fragment with exact closing. *)

From Stdlib Require Import List Arith BinPos Lia.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax
  TemplateLNScopes TemplateLNContexts.
Import ListNotations.
Local Open Scope bool_scope.

Module TemplateLNReadback.
Module L := TemplateLN.
Module C := TemplateLNContexts.

Definition then_read {A B} (o : option A) (f : A -> option B) : option B :=
  match o with Some a => f a | None => None end.

Fixpoint read_arguments {A B} (read : A -> option B) (args : list A) : option (list B) :=
  match args with
  | [] => Some []
  | arg :: rest =>
      then_read (read arg) (fun a => option_map (cons a) (read_arguments read rest))
  end.

Lemma read_arguments_fold {A B} (read : A -> option B) args :
  read_arguments read args =
    fold_right (fun arg rest =>
      then_read (read arg) (fun a => option_map (cons a) rest)) (Some []) args.
Proof.
  induction args as [|arg rest IH]; [reflexivity|].
  cbn [read_arguments fold_right]. now rewrite IH.
Qed.

Fixpoint read_at (delta : C.context) (depth : nat) (raw : Ast.term) : option L.term :=
  let read := read_at delta depth in
  let under_binder := read_at delta (S depth) in
  match raw with
  | Ast.tRel i =>
      if Nat.ltb i depth then Some (L.bvar i)
      else then_read (nth_error delta (i - depth)) (fun d =>
        if Nat.eqb (C.position (C.name d) delta) (i - depth)
        then Some (L.fvar (C.name d)) else None)
  | Ast.tSort s => Some (L.sort s)
  | Ast.tConst kn u => Some (L.constant kn u)
  | Ast.tInd i u => Some (L.inductive_head i u)
  | Ast.tConstruct i k u => Some (L.constructor i k u)
  | Ast.tNat i n => Some (L.numeral i n)
  | Ast.tProd na A B =>
      then_read (read A) (fun a => option_map (L.prod na a) (under_binder B))
  | Ast.tLambda na A b =>
      then_read (read A) (fun a => option_map (L.lam na a) (under_binder b))
  | Ast.tLetIn na v A b =>
      then_read (read v) (fun value => then_read (read A) (fun a =>
        option_map (L.letin na value a) (under_binder b)))
  | Ast.tProj p c => option_map (L.proj p) (read c)
  | Ast.tApp f args =>
      match args with
      | [] => None
      | _ :: _ =>
          if Ast.isApp f then None else
          then_read (read f) (fun head =>
            option_map (L.app head) (read_arguments read args))
      end
  | _ => None
  end.

Definition present (delta : C.context) x : bool :=
  match C.lookup x delta with Some _ => true | None => false end.

(** Check bound indices and resolve free names in one pass. *)
Fixpoint valid_at delta depth (t : L.term) : bool :=
  let same_depth := valid_at delta depth in
  let under_binder := valid_at delta (S depth) in
  match t with
  | L.bvar n => Nat.ltb n depth
  | L.fvar x => present delta x
  | L.prod _ A B | L.lam _ A B => same_depth A && under_binder B
  | L.letin _ v A b => same_depth v && same_depth A && under_binder b
  | L.app f args => same_depth f &&
      fold_right (fun arg rest => same_depth arg && rest) true args
  | L.proj _ receiver => same_depth receiver
  | _ => true
  end.

Definition validb delta t := valid_at delta 0 t.

Lemma present_spec delta x : present delta x = true <-> In x (C.names delta).
Proof.
  unfold present. induction delta as [|d older IH]; cbn [C.lookup C.names map].
  - split; [discriminate|contradiction].
  - destruct (Pos.eqb (C.name d) x) eqn:same.
    + apply Pos.eqb_eq in same. split; [intros _; now left|reflexivity].
    + apply Pos.eqb_neq in same.
      destruct (C.lookup x older) as [[i old]|]; cbn in IH |- *.
      * split; [intros _; right; now apply IH|intros _; reflexivity].
      * split; [discriminate|]. intros [at_head | in_tail].
        -- contradiction.
        -- exact (proj2 IH in_tail).
Qed.

Lemma valid_at_spec delta t : forall depth,
  valid_at delta depth t = true <-> L.scoped depth t /\ C.supported delta t.
Proof.
  induction t as [i|x|s|kn u|i u|i j u|i n|na A B IH_A IH_B|na A b IH_A IH_b|
    na v A b IH_v IH_A IH_b|f args IH_f IH_args|p c IH_c] using L.term_induction;
    intro depth; unfold C.supported in *;
    cbn [valid_at L.scoped C.free_names]; try solve [intuition constructor].
  - rewrite Nat.ltb_lt. intuition constructor.
  - rewrite present_spec. split.
    + intros found. split; [exact I|now repeat constructor].
    + intros [_ found]. now inversion found.
  - rewrite Bool.andb_true_iff, IH_A, IH_B, Forall_app. tauto.
  - rewrite Bool.andb_true_iff, IH_A, IH_b, Forall_app. tauto.
  - rewrite !Bool.andb_true_iff, IH_v, IH_A, IH_b, !Forall_app. tauto.
  - assert (spine :
        fold_right (fun a rest => valid_at delta depth a && rest) true args = true <->
        fold_right (fun a rest => L.scoped depth a /\ rest) True args /\
        Forall (fun x => In x (C.names delta))
          (fold_right (fun a rest => C.free_names a ++ rest) [] args)).
    { induction IH_args as [|a rest current _ tail]; cbn.
      - intuition constructor.
      - rewrite Bool.andb_true_iff, current, tail, Forall_app. tauto. }
    rewrite Bool.andb_true_iff, IH_f, spine, Forall_app. tauto.
  - apply IH_c.
Qed.

Lemma validb_sound delta t : validb delta t = true -> C.valid delta t.
Proof. apply valid_at_spec. Qed.

(** Relative lookup verifies the selected name's position, even for an
    unordered caller context. Application nodes must already be canonical. *)
Lemma read_at_sound raw :
  forall delta depth t, read_at delta depth raw = Some t ->
  L.scoped depth t /\ C.supported delta t /\
  L.close_at depth (C.assignment delta) t = raw.
Proof.
  revert raw. fix IH 1. intros raw delta depth t computed.
  destruct raw as [n|var|ev es|sort|v cast A|na A B|na A b|na v A b|f args
    |kn u|i u|i j u|ci predicate c branches|p c|m i|m i|word|fl|str|u vs default A|i n|names payload expansion];
    cbn [read_at then_read] in computed; try discriminate.
  all: try solve [injection computed as <-; repeat split; constructor].
  { destruct (Nat.ltb n depth) eqn:bound.
    + injection computed as <-. apply Nat.ltb_lt in bound.
      repeat split; [exact bound|constructor].
    + destruct (nth_error delta (n - depth)) as [d|] eqn:lookup; [|discriminate].
      cbn [then_read] in computed.
      destruct (Nat.eqb (C.position (C.name d) delta) (n - depth)) eqn:position;
        [|discriminate].
      injection computed as <-. apply Nat.eqb_eq in position.
      apply Nat.ltb_ge in bound. split; [exact I|].
      split.
      * constructor; [|constructor]. apply in_map. now apply nth_error_In in lookup.
      * change (Ast.tRel (depth + C.position (C.name d) delta) = Ast.tRel n).
        f_equal. lia. }
  all: try solve [
    destruct (read_at delta depth A) as [a|] eqn:read_A; [|discriminate];
    cbn [option_map] in computed;
    lazymatch type of computed with
    | context [read_at ?ctx (S ?d) ?body] =>
      destruct (read_at delta (S depth) body) as [result|] eqn:read_body; [|discriminate];
      injection computed as <-;
      destruct (IH A delta depth a read_A) as [scope_A [names_A closed_A]];
      destruct (IH body delta (S depth) result read_body) as [scope_B [names_B closed_B]];
      split; [now split|]; split;
      [unfold C.supported in *; cbn [C.free_names]; now apply Forall_app
      |cbn [L.close_at]; now rewrite closed_A, closed_B]
    end].
  { destruct (read_at delta depth v) as [value|] eqn:read_v; [|discriminate].
    cbn [then_read] in computed.
    destruct (read_at delta depth A) as [a|] eqn:read_A; [|discriminate].
    destruct (read_at delta (S depth) b) as [body|] eqn:read_b; [|discriminate].
    injection computed as <-.
    destruct (IH v delta depth value read_v) as [scope_v [names_v closed_v]].
    destruct (IH A delta depth a read_A) as [scope_A [names_A closed_A]].
    destruct (IH b delta (S depth) body read_b) as [scope_b [names_b closed_b]].
    split; [cbn [L.scoped]; tauto|]. split.
    - unfold C.supported in *. cbn [C.free_names].
      apply Forall_app. split; [exact names_v|now apply Forall_app].
    - cbn [L.close_at]. now rewrite closed_v, closed_A, closed_b. }
  { destruct args as [|first rest]; [discriminate|].
    destruct (Ast.isApp f) eqn:head_shape; [discriminate|].
    destruct (read_at delta depth f) as [head|] eqn:read_head; [|discriminate].
    cbn [then_read] in computed.
    rewrite read_arguments_fold in computed.
    destruct (fold_right (fun arg rest =>
      then_read (read_at delta depth arg) (fun a => option_map (cons a) rest))
      (Some []) (first :: rest)) as [spine|] eqn:read_spine;
      [|discriminate].
    injection computed as <-.
    destruct (IH f delta depth head read_head) as [head_scope [head_names head_close]].
    assert (forall args spine,
      fold_right (fun arg rest =>
        then_read (read_at delta depth arg) (fun a => option_map (cons a) rest))
        (Some []) args = Some spine ->
      Forall (L.scoped depth) spine /\
      Forall (fun x => In x (C.names delta))
        (fold_right (fun a rest => C.free_names a ++ rest) [] spine) /\
      map (L.close_at depth (C.assignment delta)) spine = args) as spine_sound.
    { intros args. induction args as [|arg args IH_args]; intros result read_args.
      - injection read_args as <-. repeat split; constructor.
      - cbn in read_args.
        destruct (read_at delta depth arg) as [item|] eqn:read_item; [|discriminate].
        destruct (fold_right _ _ args) as [items|] eqn:read_items; [|discriminate].
        injection read_args as <-.
        destruct (IH arg delta depth item read_item) as [scope [names closed]].
        destruct (IH_args _ eq_refl) as [scopes [remaining closed_rest]].
        cbn. split; [now constructor|].
        split; [now apply Forall_app|now rewrite closed, closed_rest]. }
    destruct (spine_sound _ _ read_spine) as [scopes [spine_names spine_close]].
    split.
    - cbn [L.scoped]. split; [exact head_scope|now apply L.fold_scoped_Forall].
    - split.
      + unfold C.supported in *. cbn [C.free_names]. now apply Forall_app.
      + cbn [L.close_at]. rewrite head_close, spine_close.
        now destruct f. }
  destruct (read_at delta depth c) as [receiver|] eqn:read_receiver; [|discriminate].
  injection computed as <-.
  destruct (IH c delta depth receiver read_receiver) as [scope [names closed]].
  split; [exact scope|]. split; [exact names|].
  cbn [L.close_at]. now rewrite closed.
Qed.

Definition read delta raw := read_at delta 0 raw.

Lemma read_sound delta raw t : read delta raw = Some t ->
  C.valid delta t /\ L.close (C.assignment delta) t = raw.
Proof.
  intros computed. destruct (read_at_sound raw delta 0 t computed) as [scope [names closed]].
  now split.
Qed.

(** Issue names from oldest to newest. An extension keeps the existing
    names and reads every added declaration against its own older context. *)
Fixpoint read_extension (next : positive) (delta : C.context)
    (raw : Ast.Env.context) : option (positive * C.context) :=
  match raw with
  | [] => Some (next, delta)
  | d :: tail =>
      then_read (read_extension next delta tail) (fun '(key, older) =>
        then_read (read older (TemplateBasicAst.decl_type d)) (fun A =>
          let label := TemplateBasicAst.decl_name d in
          match TemplateBasicAst.decl_body d with
          | None => Some (Pos.succ key, C.Decl key label None A :: older)
          | Some value => option_map (fun v =>
              (Pos.succ key, C.Decl key label (Some v) A :: older))
              (read older value)
          end))
  end.

Definition read_context_from := read_extension 1%positive [].
Definition read_context raw := option_map snd (read_context_from raw).

Lemma read_extension_sound next delta raw last result :
  C.ordered delta -> C.above next delta ->
  read_extension next delta raw = Some (last, result) ->
  exists prefix, result = prefix ++ delta /\ length prefix = length raw /\
    C.ordered result /\ C.above last result /\
    C.close_context result = raw ++ C.close_context delta.
Proof.
  intros ordered_delta fresh_delta.
  revert last result.
  induction raw as [|d tail IH]; intros last result computed.
  - injection computed as <- <-. exists []. now repeat split.
  - cbn [read_extension then_read] in computed.
    destruct (read_extension next delta tail) as [[key older]|] eqn:read_tail;
      [|discriminate].
    destruct (IH key older eq_refl) as [prefix [shape [size [ordered [fresh erased]]]]].
    cbn in computed.
    destruct (read older (TemplateBasicAst.decl_type d)) as [A|] eqn:read_A;
      [|discriminate].
    destruct (read_sound _ _ _ read_A) as [valid_A closed_A].
    destruct d as [label [value|] typ]; cbn in *.
    + destruct (read older value) as [v|] eqn:read_v; [|discriminate].
      destruct (read_sound _ _ _ read_v) as [valid_v closed_v].
      injection computed as <- <-.
      exists (C.Decl key label (Some v) A :: prefix).
      split; [now rewrite shape|]. split; [cbn; now rewrite size|].
      split; [now apply C.ordered_push|]. split; [now apply C.above_push|].
      change (TemplateBasicAst.mkdecl label (Some (L.close (C.assignment older) v))
        (L.close (C.assignment older) A) :: C.close_context older =
        TemplateBasicAst.mkdecl label (Some value) typ :: (tail ++ C.close_context delta)).
      now rewrite closed_A, closed_v, erased.
    + injection computed as <- <-.
      exists (C.Decl key label None A :: prefix).
      split; [now rewrite shape|]. split; [cbn; now rewrite size|].
      split; [now apply C.ordered_push|]. split; [now apply C.above_push|].
      change (TemplateBasicAst.mkdecl label None
        (L.close (C.assignment older) A) :: C.close_context older =
        TemplateBasicAst.mkdecl label None typ :: (tail ++ C.close_context delta)).
      now rewrite closed_A, erased.
Qed.

Lemma read_context_from_sound raw next delta :
  read_context_from raw = Some (next, delta) ->
  C.ordered delta /\ C.above next delta /\ C.close_context delta = raw.
Proof.
  intro computed.
  destruct (read_extension_sound 1%positive [] raw next delta
    C.ordered_nil (Forall_nil _) computed) as [_ [_ [_ [order [fresh erased]]]]].
  split; [exact order|]. split; [exact fresh|].
  now rewrite app_nil_r in erased.
Qed.

Lemma read_context_sound raw delta :
  read_context raw = Some delta ->
  C.ordered delta /\ C.close_context delta = raw.
Proof.
  unfold read_context.
  destruct (read_context_from raw) as [[next result]|] eqn:read_all; [|discriminate].
  intros [= <-]. destruct (read_context_from_sound _ _ _ read_all) as [ordered [_ erased]].
  now split.
Qed.

End TemplateLNReadback.
