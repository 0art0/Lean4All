(* Distributed under the terms of the MIT license. *)
(** Full kernel syntax with locally nameless variables. The Template
    constructors carry the original metadata. Below [depth] a relative
    index is bound. Above it, the offset encodes a positive free name. *)
From Stdlib Require Import List Arith BinPos Bool Lia.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.Utils Require MRList.
From MetaRocq.SafeChecker Require TemplateConversion.
Import ListNotations.

Module TemplateLNKernelReadback.

Definition map_free_step (recur : nat -> Ast.term -> Ast.term) (f : nat -> nat)
    (depth : nat) (raw : Ast.term) : Ast.term :=
  let here := recur depth in
  let under := recur (S depth) in
  match raw with
  | Ast.tRel i =>
      Ast.tRel (if i <? depth then i else depth + f (i - depth))
  | Ast.tEvar key args => Ast.tEvar key (map here args)
  | Ast.tCast t kind A => Ast.tCast (here t) kind (here A)
  | Ast.tProd na A B => Ast.tProd na (here A) (under B)
  | Ast.tLambda na A b => Ast.tLambda na (here A) (under b)
  | Ast.tLetIn na v A b => Ast.tLetIn na (here v) (here A) (under b)
  | Ast.tApp h args => Ast.tApp (here h) (map here args)
  | Ast.tCase ci p c branches =>
      Ast.tCase ci (Ast.map_predicate_k id recur depth p) (here c)
        (Ast.map_branches_k recur depth branches)
  | Ast.tProj p c => Ast.tProj p (here c)
  | Ast.tFix defs index =>
      Ast.tFix (map (TemplateBasicAst.map_def here (recur (length defs + depth))) defs) index
  | Ast.tCoFix defs index =>
      Ast.tCoFix (map (TemplateBasicAst.map_def here (recur (length defs + depth))) defs) index
  | Ast.tArray u values default A => Ast.tArray u (map here values) (here default) (here A)
  | Ast.tStr names payload body => Ast.tStr names payload (here body)
  | atom => atom
  end.

Fixpoint map_free f depth raw :=
  map_free_step (map_free f) f depth raw.

Fixpoint map_free_supported f depth raw {struct raw} :
  syntax_supported depth raw = true -> map_free f depth raw = raw.
Proof.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|h args
    |kn u|ind u|ind k u|ci p c branches|p c|defs k|defs k|w|x|str|u values default A|ind n|names payload body];
    cbn [map_free map_free_step syntax_supported]; intro closed; try reflexivity.
  - now rewrite closed.
  - now rewrite (syntax_test_map_identity _ _ (map_free_supported f depth) args closed).
  - apply andb_true_iff in closed as [l r]. now rewrite (map_free_supported _ _ _ l), (map_free_supported _ _ _ r).
  - apply andb_true_iff in closed as [l r]. now rewrite (map_free_supported _ _ _ l), (map_free_supported _ _ _ r).
  - apply andb_true_iff in closed as [l r]. now rewrite (map_free_supported _ _ _ l), (map_free_supported _ _ _ r).
  - repeat rewrite andb_true_iff in closed. destruct closed as [[cv cA] cb].
    now rewrite (map_free_supported _ _ _ cv), (map_free_supported _ _ _ cA), (map_free_supported _ _ _ cb).
  - repeat rewrite andb_true_iff in closed. destruct closed as [[[_ _] ch] ca].
    now rewrite (map_free_supported _ _ _ ch), (syntax_test_map_identity _ _ (map_free_supported f depth) args ca).
  - repeat rewrite andb_true_iff in closed. destruct closed as [[cp cc] cb].
    change (Ast.tCase ci (Ast.map_predicate id (map_free f depth)
      (map_free f (length (Ast.pcontext p) + depth)) p) (map_free f depth c)
      (Ast.map_branches_k (map_free f) depth branches) = Ast.tCase ci p c branches).
    rewrite (syntax_test_predicate_identity _ _ _ _ (map_free_supported f depth)
      (map_free_supported f (length (Ast.pcontext p) + depth)) p cp).
    rewrite (map_free_supported _ _ _ cc).
    now rewrite (syntax_test_map_identity _ _ (syntax_test_branch_identity _ _ (map_free_supported f) depth) branches cb).
  - now rewrite (map_free_supported _ _ _ closed).
  - now rewrite (syntax_test_map_identity _ _
      (syntax_test_def_identity _ _ _ _ (map_free_supported f depth)
        (map_free_supported f (length defs + depth))) defs closed).
  - now rewrite (syntax_test_map_identity _ _
      (syntax_test_def_identity _ _ _ _ (map_free_supported f depth)
        (map_free_supported f (length defs + depth))) defs closed).
  - repeat rewrite andb_true_iff in closed. destruct closed as [[cv cd] cA].
    now rewrite (syntax_test_map_identity _ _ (map_free_supported f depth) values cv),
      (map_free_supported _ _ _ cd), (map_free_supported _ _ _ cA).
  - now rewrite (map_free_supported _ _ _ closed).
Defined.

(** Each invocation fixes the renaming function. The extracted traversal
    shares a completed non-closed subtree only at the same binder depth.
    The reference traversal and its equality proof remain pure. *)
Definition renaming_cache := unit.
Definition with_renaming (run : renaming_cache -> Ast.term) := run tt.
Definition share_renaming (_ : renaming_cache) (_ : nat) (_ : Ast.term)
    (run : unit -> Ast.term) := run tt.

(** The existing syntax summary certifies that all variables in a
    canonical subtree are bound by the surrounding syntax. *)
Fixpoint map_free_skipping state cache f depth raw :=
  if proj1_sig (syntax_supported_cached state depth raw) then raw else
    share_renaming cache depth raw (fun _ =>
      map_free_step (map_free_skipping state cache f) f depth raw).

Lemma map_free_skipping_exact state cache f raw : forall depth,
  map_free_skipping state cache f depth raw = map_free f depth raw.
Proof.
  revert raw. fix ih 1. intros raw depth.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|h args
    |kn u|ind u|ind k u|ci p c branches|p c|defs k|defs k|w|x|str|u values default A|ind n|names payload body];
    cbn [map_free_skipping share_renaming map_free map_free_step];
    lazymatch goal with
    | |- (if proj1_sig (syntax_supported_cached state depth ?t) then _ else _) = _ =>
        destruct (proj1_sig (syntax_supported_cached state depth t)) eqn:closed;
          [symmetry; exact (map_free_supported f depth t closed)|]
    end; clear closed; try reflexivity; try solve [now rewrite !ih].
  - f_equal. induction args as [|arg rest tail]; cbn [map]; [reflexivity|].
    now rewrite ih, tail.
  - rewrite ih. f_equal. induction args as [|arg rest tail]; cbn [map]; [reflexivity|].
    now rewrite ih, tail.
  - rewrite ih. f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k. cbn. rewrite ih. f_equal.
      * induction params as [|arg rest tail]; cbn [map]; [reflexivity|].
        now rewrite ih, tail.
      * destruct invert as [indices|]; cbn [option_map]; [|reflexivity].
        f_equal. induction indices as [|arg rest tail]; cbn [map]; [reflexivity|].
        now rewrite ih, tail.
    + induction branches as [|[context body] rest tail]; cbn [map]; [reflexivity|].
      rewrite tail. unfold Ast.map_branch. cbn. now rewrite ih.
  - f_equal. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] rest tail]; intros size; cbn [map];
      [reflexivity|]. rewrite tail. unfold TemplateBasicAst.map_def; cbn. now rewrite !ih.
  - f_equal. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] rest tail]; intros size; cbn [map];
      [reflexivity|]. rewrite tail. unfold TemplateBasicAst.map_def; cbn. now rewrite !ih.
  - rewrite !ih. f_equal. induction values as [|arg rest tail]; cbn [map]; [reflexivity|].
    now rewrite ih, tail.
Qed.

Definition map_free_shared f depth raw :=
  syntax_equal (fun _ => map_free f depth raw)
    (fun _ => syntax_with_state (fun state => with_renaming (fun cache =>
      map_free_skipping state cache f depth raw)))
    (fun _ => map_free_skipping_exact tt tt f raw depth).

Lemma map_free_compose f g next (composed : forall i, g (f i) = next i) raw :
  forall depth, map_free g depth (map_free f depth raw) = map_free next depth raw.
Proof.
  revert raw. fix ih 1. intros raw depth.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|h args
    |kn u|ind u|ind k u|ci p c branches|p c|defs k|defs k|w|x|str|u values default A|ind n|names payload body];
    cbn [map_free map_free_step]; try reflexivity.
  - destruct (i <? depth) eqn:bound; [now rewrite bound|].
    apply Nat.ltb_ge in bound.
    replace (depth + f (i - depth) <? depth) with false by
      (symmetry; apply Nat.ltb_ge; lia).
    replace (depth + f (i - depth) - depth) with (f (i - depth)) by lia.
    now rewrite composed.
  - f_equal. rewrite map_map. induction args as [|arg rest tail]; cbn; [reflexivity|].
    now rewrite ih, tail.
  - now rewrite !ih.
  - now rewrite !ih.
  - now rewrite !ih.
  - now rewrite !ih.
  - rewrite ih. f_equal. rewrite map_map.
    induction args as [|arg rest tail]; cbn; [reflexivity|]. now rewrite ih, tail.
  - rewrite ih. f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k. cbn.
      rewrite ih. f_equal.
      * rewrite map_map. induction params as [|arg rest tail]; cbn; [reflexivity|].
        now rewrite ih, tail.
      * destruct invert as [indices|]; cbn [option_map]; [|reflexivity].
        f_equal. rewrite map_map. induction indices as [|arg rest tail]; cbn; [reflexivity|].
        now rewrite ih, tail.
    + rewrite map_map. induction branches as [|[context body] rest tail]; cbn [map];
        [reflexivity|]. rewrite tail. unfold Ast.map_branch; cbn. now rewrite ih.
  - now rewrite ih.
  - f_equal. rewrite length_map, map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] rest tail]; intros size; cbn [map];
      [reflexivity|]. rewrite tail. unfold TemplateBasicAst.map_def; cbn. now rewrite !ih.
  - f_equal. rewrite length_map, map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] rest tail]; intros size; cbn [map];
      [reflexivity|]. rewrite tail. unfold TemplateBasicAst.map_def; cbn. now rewrite !ih.
  - rewrite !ih. f_equal. rewrite map_map.
    induction values as [|arg rest tail]; cbn; [reflexivity|]. now rewrite ih, tail.
  - now rewrite ih.
Qed.

Lemma map_free_cancel f g (inverse : forall i, g (f i) = i) raw :
  forall depth, map_free g depth (map_free f depth raw) = raw.
Proof.
  revert raw. fix ih 1. intros raw depth.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|h args
    |kn u|ind u|ind k u|ci p c branches|p c|defs k|defs k|w|x|str|u values default A|ind n|names payload body];
    cbn [map_free map_free_step]; try reflexivity.
  - destruct (i <? depth) eqn:bound; [now rewrite bound|].
    apply Nat.ltb_ge in bound.
    replace (depth + f (i - depth) <? depth) with false by
      (symmetry; apply Nat.ltb_ge; lia).
    replace (depth + f (i - depth) - depth) with (f (i - depth)) by lia.
    rewrite inverse. f_equal. lia.
  - f_equal. rewrite map_map. induction args as [|arg rest tail]; cbn; [reflexivity|].
    now rewrite ih, tail.
  - now rewrite !ih.
  - now rewrite !ih.
  - now rewrite !ih.
  - now rewrite !ih.
  - rewrite ih. f_equal. rewrite map_map.
    induction args as [|arg rest tail]; cbn; [reflexivity|]. now rewrite ih, tail.
  - rewrite ih. f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k. cbn.
      rewrite ih. f_equal.
      * rewrite map_map. induction params as [|arg rest tail]; cbn; [reflexivity|].
        now rewrite ih, tail.
      * destruct invert as [indices|]; cbn [option_map]; [|reflexivity].
        f_equal. rewrite map_map. induction indices as [|arg rest tail]; cbn; [reflexivity|].
        now rewrite ih, tail.
    + rewrite map_map. induction branches as [|[context body] rest tail]; cbn [map];
        [reflexivity|]. rewrite tail. unfold Ast.map_branch; cbn. now rewrite ih.
  - now rewrite ih.
  - f_equal. rewrite length_map, map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] rest tail]; intros size; cbn [map];
      [reflexivity|]. rewrite tail. unfold TemplateBasicAst.map_def; cbn. now rewrite !ih.
  - f_equal. rewrite length_map, map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] rest tail]; intros size; cbn [map];
      [reflexivity|]. rewrite tail. unfold TemplateBasicAst.map_def; cbn. now rewrite !ih.
  - rewrite !ih. f_equal. rewrite map_map.
    induction values as [|arg rest tail]; cbn; [reflexivity|]. now rewrite ih, tail.
  - now rewrite ih.
Qed.

(** The free name of the newest of [size] declarations is [size]. Extending
    the context increases both the size and old relative indices by one.
    The second interval retains out-of-scope indices for rejection by the
    checking boundary. Zero is unused by readback. *)
Definition name_index size index :=
  if index <? size then size - index else S index.

Definition relative_index size name :=
  if name =? 0 then size
  else if name <=? size then size - name else Nat.pred name.

Lemma relative_name_index size index :
  relative_index size (name_index size index) = index.
Proof.
  unfold relative_index, name_index.
  destruct (index <? size) eqn:bound.
  - apply Nat.ltb_lt in bound.
    replace (size - index =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (size - index <=? size) with true by (symmetry; apply Nat.leb_le; lia).
    lia.
  - apply Nat.ltb_ge in bound.
    replace (S index <=? size) with false by (symmetry; apply Nat.leb_gt; lia).
    reflexivity.
Qed.

Lemma name_index_weaken size index :
  index < size -> name_index (S size) (S index) = name_index size index.
Proof.
  intro bound. unfold name_index.
  rewrite (proj2 (Nat.ltb_lt index size) bound).
  rewrite (proj2 (Nat.ltb_lt (S index) (S size)) (proj1 (Nat.succ_lt_mono index size) bound)).
  reflexivity.
Qed.

Lemma name_index_lift size amount index :
  index < size -> name_index (amount + size) (amount + index) = name_index size index.
Proof.
  intro bound. unfold name_index.
  rewrite (proj2 (Nat.ltb_lt index size) bound).
  rewrite (proj2 (Nat.ltb_lt (amount + index) (amount + size)) ltac:(lia)).
  lia.
Qed.

Local Lemma map_free_lift_insert f amount cutoff raw : forall depth,
  map_free f depth (Ast.lift amount (cutoff + depth) raw) =
  map_free (fun index => f (if cutoff <=? index then amount + index else index)) depth raw.
Proof.
  revert raw. fix IH 1. intros raw depth.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|names payload body];
    cbn [map_free map_free_step Ast.lift]; try reflexivity.
  - destruct (depth <=? i) eqn:free.
    + apply Nat.leb_le in free.
      rewrite (proj2 (Nat.ltb_ge i depth) free).
      destruct (cutoff + depth <=? i) eqn:shift.
      * apply Nat.leb_le in shift.
        cbn [map_free map_free_step].
        rewrite (proj2 (Nat.ltb_ge (amount + i) depth) ltac:(lia)).
        rewrite (proj2 (Nat.leb_le cutoff (i - depth)) ltac:(lia)).
        replace (amount + i - depth) with (amount + (i - depth)) by lia.
        reflexivity.
      * apply Nat.leb_gt in shift. cbn [map_free map_free_step].
        rewrite (proj2 (Nat.ltb_ge i depth) free).
        rewrite (proj2 (Nat.leb_gt cutoff (i - depth)) ltac:(lia)).
        reflexivity.
    + apply Nat.leb_gt in free.
      rewrite (proj2 (Nat.leb_gt (cutoff + depth) i) ltac:(lia)).
      cbn [map_free map_free_step].
      now rewrite (proj2 (Nat.ltb_lt i depth) free).
  - f_equal. rewrite !map_map. induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - now rewrite !IH.
  - now rewrite <- Nat.add_succ_r, !IH.
  - now rewrite <- Nat.add_succ_r, !IH.
  - now rewrite <- Nat.add_succ_r, !IH.
  - rewrite IH. f_equal. rewrite !map_map. induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - rewrite IH. f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k, Ast.map_predicate. cbn.
      replace (length context + (cutoff + depth)) with (cutoff + (length context + depth)) by lia.
      rewrite IH. f_equal.
      * rewrite !map_map. induction params as [|arg params tail]; cbn [map]; [reflexivity|].
        now rewrite IH, tail.
      * destruct invert as [indices|]; cbn [option_map]; [|reflexivity].
        f_equal. rewrite !map_map. induction indices as [|arg indices tail]; cbn [map]; [reflexivity|].
        now rewrite IH, tail.
    + rewrite !map_map.
      induction branches as [|[context body] branches tail]; cbn [map]; [reflexivity|].
      rewrite tail. unfold Ast.map_branch. cbn.
      replace (length context + (cutoff + depth)) with (cutoff + (length context + depth)) by lia.
      now rewrite IH.
  - now rewrite IH.
  - f_equal. rewrite !length_map, !map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    replace (size + (cutoff + depth)) with (cutoff + (size + depth)) by lia.
    now rewrite !IH.
  - f_equal. rewrite !length_map, !map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    replace (size + (cutoff + depth)) with (cutoff + (size + depth)) by lia.
    now rewrite !IH.
  - rewrite !IH. f_equal. rewrite !map_map.
    induction values as [|arg values tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - now rewrite IH.
Qed.

(** A scoped term only uses the free names within its bound. *)
Lemma map_free_scoped_congr f g size raw :
  (forall n, n < size -> f n = g n) ->
  forall depth, Ast.closedn (size + depth) raw = true ->
  map_free f depth raw = map_free g depth raw.
Proof.
  intro maps. revert raw. fix IH 1. intros raw depth scoped.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|names payload body];
    cbn [Ast.closedn map_free map_free_step] in *; try reflexivity.
  - apply Nat.ltb_lt in scoped.
    destruct (i <? depth) eqn:bound; [reflexivity|].
    apply Nat.ltb_ge in bound. rewrite maps; [reflexivity|lia].
  - f_equal.
    induction args as [|arg args tail]; cbn [map forallb] in *; [reflexivity|].
    apply andb_true_iff in scoped as [arg_scoped args_scoped].
    now rewrite (IH arg depth arg_scoped), (tail args_scoped).
  - apply andb_true_iff in scoped as [left right].
    now rewrite (IH t depth left), (IH A depth right).
  - apply andb_true_iff in scoped as [left right].
    replace (S (size + depth)) with (size + S depth) in right by lia.
    now rewrite (IH A depth left), (IH B (S depth) right).
  - apply andb_true_iff in scoped as [left right].
    replace (S (size + depth)) with (size + S depth) in right by lia.
    now rewrite (IH A depth left), (IH b (S depth) right).
  - repeat rewrite andb_true_iff in scoped. destruct scoped as [[value ty] body].
    replace (S (size + depth)) with (size + S depth) in body by lia.
    now rewrite (IH v depth value), (IH A depth ty), (IH b (S depth) body).
  - apply andb_true_iff in scoped as [head_scoped args_scoped].
    rewrite (IH head depth head_scoped). f_equal.
    clear head_scoped.
    induction args as [|arg args tail]; cbn [map forallb] in *; [reflexivity|].
    apply andb_true_iff in args_scoped as [arg_scoped args_scoped].
    now rewrite (IH arg depth arg_scoped), (tail args_scoped).
  - repeat rewrite andb_true_iff in scoped.
    destruct scoped as [[predicate_scoped scrutinee_scoped] branches_scoped].
    rewrite (IH c depth scrutinee_scoped). f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k, Ast.map_predicate.
      unfold Ast.test_predicate in predicate_scoped. cbn in *.
      repeat rewrite andb_true_iff in predicate_scoped.
      destruct predicate_scoped as [[params_scoped ret_scoped] invert_scoped].
      replace (length context + (size + depth)) with (size + (length context + depth))
        in ret_scoped by lia.
      rewrite (IH ret _ ret_scoped). f_equal.
      * clear ret_scoped invert_scoped.
        induction params as [|arg params tail]; cbn [map forallb] in *; [reflexivity|].
        apply andb_true_iff in params_scoped as [arg_scoped params_scoped].
        now rewrite (IH arg depth arg_scoped), (tail params_scoped).
      * destruct invert as [indices|]; cbn [option_map] in *; [|reflexivity].
        f_equal. clear ret_scoped params_scoped.
        induction indices as [|arg indices tail]; cbn [map forallb] in *; [reflexivity|].
        apply andb_true_iff in invert_scoped as [arg_scoped invert_scoped].
        now rewrite (IH arg depth arg_scoped), (tail invert_scoped).
    + clear predicate_scoped scrutinee_scoped.
      induction branches as [|[context body] branches tail]; cbn [map forallb] in *;
        [reflexivity|].
      apply andb_true_iff in branches_scoped as [body_scoped branches_scoped].
      rewrite (tail branches_scoped). unfold Ast.map_branch.
      cbn in body_scoped |- *.
      replace (length context + (size + depth)) with (size + (length context + depth))
        in body_scoped by lia.
      now rewrite (IH body _ body_scoped).
  - now rewrite (IH c depth scoped).
  - f_equal. revert scoped. generalize (length defs) as count.
    induction defs as [|[name ty body rarg] defs tail];
      intros count bounded; cbn [map forallb TemplateBasicAst.test_def] in *; [reflexivity|].
    apply andb_true_iff in bounded as [def_scoped defs_scoped].
    apply andb_true_iff in def_scoped as [ty_scoped body_scoped].
    rewrite (tail count defs_scoped). unfold TemplateBasicAst.map_def. cbn in *.
    replace (count + (size + depth)) with (size + (count + depth)) in body_scoped by lia.
    now rewrite (IH ty depth ty_scoped), (IH body _ body_scoped).
  - f_equal. revert scoped. generalize (length defs) as count.
    induction defs as [|[name ty body rarg] defs tail];
      intros count bounded; cbn [map forallb TemplateBasicAst.test_def] in *; [reflexivity|].
    apply andb_true_iff in bounded as [def_scoped defs_scoped].
    apply andb_true_iff in def_scoped as [ty_scoped body_scoped].
    rewrite (tail count defs_scoped). unfold TemplateBasicAst.map_def. cbn in *.
    replace (count + (size + depth)) with (size + (count + depth)) in body_scoped by lia.
    now rewrite (IH ty depth ty_scoped), (IH body _ body_scoped).
  - repeat rewrite andb_true_iff in scoped. destruct scoped as [[values_scoped def_scoped] ty_scoped].
    rewrite (IH default depth def_scoped), (IH A depth ty_scoped). f_equal.
    clear def_scoped ty_scoped.
    induction values as [|arg values tail]; cbn [map forallb] in *; [reflexivity|].
    apply andb_true_iff in values_scoped as [arg_scoped values_scoped].
    now rewrite (IH arg depth arg_scoped), (tail values_scoped).
  - now rewrite (IH body depth scoped).
Qed.

Lemma map_free_closed f raw depth :
  Ast.closedn depth raw = true -> map_free f depth raw = raw.
Proof.
  intro scoped.
  assert (names : forall n, n < 0 -> f n = n).
  { intros n outside. lia. }
  rewrite (map_free_scoped_congr f (fun n => n) 0 raw names depth scoped).
  pose proof (map_free_compose (fun n => n) (fun n => n) (fun n => n)
    (fun n => eq_refl) raw depth) as composed.
  rewrite <- composed.
  apply (map_free_cancel (fun n => n) (fun n => n) (fun n => eq_refl)).
Qed.

(** Lifting an original term across new context entries leaves its
    encoded free names alone. This applies below binders at the same cutoff. *)
Local Lemma map_free_weaken size amount raw : forall depth,
  Ast.closedn (size + depth) raw = true ->
  map_free (name_index (amount + size)) depth (Ast.lift amount depth raw) =
  map_free (name_index size) depth raw.
Proof.
  intros depth scoped.
  pose proof (map_free_lift_insert (name_index (amount + size)) amount 0 raw depth) as lifted.
  cbn [Nat.add Nat.leb] in lifted. rewrite lifted.
  apply (map_free_scoped_congr _ _ size raw); [|exact scoped].
  apply name_index_lift.
Qed.

Record term := encode { syntax : Ast.term }.

Definition read_at size depth raw := encode (map_free_shared (name_index size) depth raw).
Definition close_at size depth t := map_free_shared (relative_index size) depth t.(syntax).
Definition read size := read_at size 0.
Definition close size := close_at size 0.

Lemma read_weaken_at size amount depth raw :
  Ast.closedn (size + depth) raw = true ->
  read_at (amount + size) depth (Ast.lift amount depth raw) = read_at size depth raw.
Proof. intro scoped. unfold read_at, map_free_shared. f_equal. now apply map_free_weaken. Qed.

Lemma read_weaken size amount raw :
  Ast.closedn size raw = true -> read (amount + size) (Ast.lift amount 0 raw) = read size raw.
Proof. unfold read. rewrite <- (Nat.add_0_r size) at 1. apply read_weaken_at. Qed.

Lemma read_rel size index :
  read size (Ast.tRel index) = encode (Ast.tRel (name_index size index)).
Proof.
  unfold read, read_at, map_free_shared.
  cbn [syntax_equal map_free map_free_step Nat.ltb Nat.leb Nat.add].
  now rewrite Nat.sub_0_r.
Qed.

Lemma close_read_at size depth raw : close_at size depth (read_at size depth raw) = raw.
Proof. apply map_free_cancel, relative_name_index. Qed.

Lemma close_read size raw : close size (read size raw) = raw.
Proof. apply close_read_at. Qed.

(** Open the outermost binder at the fresh name [S size].
    Retain older names and keep dangling indices outside the enlarged context. *)
Local Definition open_name size index :=
  match index with
  | 0 => S size
  | S name => if name <=? size then name else S name
  end.

Definition open_binder size (body : term) : term :=
  encode (map_free_shared (open_name size) 0 (syntax body)).

Local Lemma map_free_open size raw : forall depth,
  map_free (open_name size) depth (map_free (name_index size) (S depth) raw) =
  map_free (name_index (S size)) depth raw.
Proof.
  revert raw. fix ih 1. intros raw depth.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|h args
    |kn u|ind u|ind k u|ci p c branches|p c|defs k|defs k|w|x|str|u values default A|ind n|names payload body];
    cbn [map_free map_free_step]; try reflexivity.
  - destruct (i <? depth) eqn:inner.
    + assert (outer : (i <? S depth) = true) by (apply Nat.ltb_lt; apply Nat.ltb_lt in inner; lia).
      now rewrite outer, inner.
    + apply Nat.ltb_ge in inner.
      destruct (i <? S depth) eqn:outer.
      * apply Nat.ltb_lt in outer. replace i with depth by lia.
        rewrite Nat.ltb_irrefl, Nat.sub_diag. cbn [open_name].
        reflexivity.
      * apply Nat.ltb_ge in outer.
        replace (S depth + name_index size (i - S depth) <? depth) with false by
          (symmetry; apply Nat.ltb_ge; lia).
        replace (S depth + name_index size (i - S depth) - depth)
          with (S (name_index size (i - S depth))) by lia.
        replace (i - depth) with (S (i - S depth)) by lia.
        f_equal. f_equal. cbn [open_name]. unfold name_index.
        replace (S (i - S depth) <? S size) with (i - S depth <? size) by reflexivity.
        destruct (i - S depth <? size) eqn:in_scope.
        -- apply Nat.ltb_lt in in_scope.
           rewrite (proj2 (Nat.leb_le (size - (i - S depth)) size) ltac:(lia)). lia.
        -- apply Nat.ltb_ge in in_scope.
           rewrite (proj2 (Nat.leb_gt (S (i - S depth)) size) ltac:(lia)). reflexivity.
  - f_equal. rewrite map_map. induction args as [|arg rest tail]; cbn; [reflexivity|].
    now rewrite ih, tail.
  - now rewrite !ih.
  - now rewrite !ih.
  - now rewrite !ih.
  - now rewrite !ih.
  - rewrite ih. f_equal. rewrite map_map.
    induction args as [|arg rest tail]; cbn; [reflexivity|]. now rewrite ih, tail.
  - rewrite ih. f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k. cbn.
      rewrite Nat.add_succ_r, ih. f_equal.
      * rewrite map_map. induction params as [|arg rest tail]; cbn; [reflexivity|].
        now rewrite ih, tail.
      * destruct invert as [indices|]; cbn [option_map]; [|reflexivity].
        f_equal. rewrite map_map. induction indices as [|arg rest tail]; cbn; [reflexivity|].
        now rewrite ih, tail.
    + rewrite map_map. induction branches as [|[context body] rest tail]; cbn [map];
        [reflexivity|]. rewrite tail. unfold Ast.map_branch; cbn. now rewrite Nat.add_succ_r, ih.
  - now rewrite ih.
  - f_equal. rewrite length_map, map_map. generalize (length defs) as block_size.
    induction defs as [|[name ty body rarg] rest tail]; intros block_size; cbn [map];
      [reflexivity|]. rewrite tail. unfold TemplateBasicAst.map_def; cbn. now rewrite Nat.add_succ_r, !ih.
  - f_equal. rewrite length_map, map_map. generalize (length defs) as block_size.
    induction defs as [|[name ty body rarg] rest tail]; intros block_size; cbn [map];
      [reflexivity|]. rewrite tail. unfold TemplateBasicAst.map_def; cbn. now rewrite Nat.add_succ_r, !ih.
  - rewrite !ih. f_equal. rewrite map_map.
    induction values as [|arg rest tail]; cbn; [reflexivity|]. now rewrite ih, tail.
  - now rewrite ih.
Qed.

Lemma open_binder_read size raw :
  open_binder size (read_at size 1 raw) = read (S size) raw.
Proof.
  change (encode (map_free (open_name size) 0 (map_free (name_index size) 1 raw)) =
    encode (map_free (name_index (S size)) 0 raw)).
  now rewrite (map_free_open size raw 0).
Qed.

(** Reclose the fresh name introduced by [open_binder]. *)
Local Definition abstract_name size name :=
  if name =? S size then 0 else if name <=? size then S name else name.

Definition abstract_binder size (body : term) : term :=
  encode (map_free_shared (abstract_name size) 0 (syntax body)).

Lemma abstract_open_binder size body :
  abstract_binder size (open_binder size body) = body.
Proof.
  destruct body as [body].
  unfold abstract_binder, open_binder, map_free_shared, syntax_equal.
  cbn [syntax]. f_equal. apply map_free_cancel.
  intros [|name].
  - change ((if S size =? S size then 0 else if S size <=? size then S (S size) else S size) = 0).
    now rewrite Nat.eqb_refl.
  - cbn [open_name]. destruct (name <=? size) eqn:older.
    + unfold abstract_name.
      rewrite (proj2 (Nat.eqb_neq name (S size))
        ltac:(apply Nat.leb_le in older; lia)), older. reflexivity.
    + unfold abstract_name.
      assert (outside : size < name) by now apply Nat.leb_gt.
      rewrite (proj2 (Nat.eqb_neq (S name) (S size)) ltac:(lia)),
        (proj2 (Nat.leb_gt (S name) size) ltac:(lia)). reflexivity.
Qed.

Lemma abstract_binder_read size body :
  abstract_binder size (read (S size) body) = read_at size 1 body.
Proof. rewrite <- open_binder_read. apply abstract_open_binder. Qed.

(** Move the first [offset] indices into the unchanged part of a free-name map. *)
Local Definition under_indices (f : nat -> nat) offset index :=
  if index <? offset then index else offset + f (index - offset).

Local Lemma map_free_under_indices f offset raw : forall depth,
  map_free f (offset + depth) raw =
  map_free (under_indices f offset) depth raw.
Proof.
  revert raw. fix ih 1. intros raw depth.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|h args
    |kn u|ind u|ind k u|ci p c branches|p c|defs k|defs k|w|x|str|u values default A|ind n|names payload body];
    cbn [map_free map_free_step]; try reflexivity.
  - unfold under_indices.
    destruct (i <? depth) eqn:bound.
    + rewrite (proj2 (Nat.ltb_lt i (offset + depth)) ltac:(apply Nat.ltb_lt in bound; lia)).
      reflexivity.
    + apply Nat.ltb_ge in bound.
      destruct (i <? offset + depth) eqn:under.
      * apply Nat.ltb_lt in under.
        rewrite (proj2 (Nat.ltb_lt (i - depth) offset) ltac:(lia)).
        f_equal. lia.
      * apply Nat.ltb_ge in under.
        rewrite (proj2 (Nat.ltb_ge (i - depth) offset) ltac:(lia)).
        replace (i - depth - offset) with (i - (offset + depth)) by lia.
        f_equal. lia.
  - f_equal. induction args as [|arg rest tail]; cbn [map]; [reflexivity|].
    now rewrite ih, tail.
  - now rewrite !ih.
  - now rewrite <- Nat.add_succ_r, !ih.
  - now rewrite <- Nat.add_succ_r, !ih.
  - now rewrite <- Nat.add_succ_r, !ih.
  - rewrite ih. f_equal.
    induction args as [|arg rest tail]; cbn [map]; [reflexivity|].
    now rewrite ih, tail.
  - rewrite ih. f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k. cbn.
      replace (length context + (offset + depth)) with (offset + (length context + depth)) by lia.
      rewrite ih.
      f_equal.
      * induction params as [|arg rest tail]; cbn [map]; [reflexivity|].
        now rewrite ih, tail.
      * destruct invert as [indices|]; cbn [option_map]; [|reflexivity].
        f_equal.
        induction indices as [|arg rest tail]; cbn [map]; [reflexivity|].
        now rewrite ih, tail.
    + induction branches as [|[context body] rest tail]; cbn [map]; [reflexivity|].
      rewrite tail. unfold Ast.map_branch. cbn.
      replace (length context + (offset + depth)) with (offset + (length context + depth)) by lia.
      now rewrite ih.
  - now rewrite ih.
  - f_equal. generalize (length defs) as block_size.
    induction defs as [|[name ty body rarg] rest tail]; intros block_size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    replace (block_size + (offset + depth)) with (offset + (block_size + depth)) by lia.
    now rewrite !ih.
  - f_equal. generalize (length defs) as block_size.
    induction defs as [|[name ty body rarg] rest tail]; intros block_size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    replace (block_size + (offset + depth)) with (offset + (block_size + depth)) by lia.
    now rewrite !ih.
  - rewrite !ih. f_equal.
    induction values as [|arg rest tail]; cbn [map]; [reflexivity|].
    now rewrite ih, tail.
  - now rewrite ih.
Qed.

Local Definition open_telescope_name size count index :=
  if index <? count then size + (count - index)
  else
    let name := index - count in
    if name <=? size then name else index.

Local Lemma open_telescope_name_step size rest index :
  open_telescope_name (S size) rest (under_indices (open_name size) rest index) =
  open_telescope_name size (S rest) index.
Proof.
  unfold open_telescope_name, under_indices.
  destruct (index <? rest) eqn:under.
  - rewrite under.
    rewrite (proj2 (Nat.ltb_lt index (S rest)) ltac:(apply Nat.ltb_lt in under; lia)).
    lia.
  - apply Nat.ltb_ge in under.
    destruct (Nat.eq_dec index rest) as [->|after].
    + rewrite Nat.sub_diag. cbn [open_name].
      rewrite (proj2 (Nat.ltb_ge (rest + S size) rest) ltac:(lia)),
        (proj2 (Nat.ltb_lt rest (S rest)) ltac:(lia)).
      replace (rest + S size - rest) with (S size) by lia.
      rewrite Nat.leb_refl. lia.
    + rewrite (proj2 (Nat.ltb_ge index (S rest)) ltac:(lia)).
      replace (index - rest) with (S (index - S rest)) by lia.
      cbn [open_name].
      destruct (index - S rest <=? size) eqn:in_scope.
      * apply Nat.leb_le in in_scope.
        rewrite (proj2 (Nat.ltb_ge (rest + (index - S rest)) rest) ltac:(lia)).
        replace (rest + (index - S rest) - rest) with (index - S rest) by lia.
        rewrite (proj2 (Nat.leb_le (index - S rest) (S size)) ltac:(lia)).
        reflexivity.
      * apply Nat.leb_gt in in_scope.
        rewrite (proj2 (Nat.ltb_ge (rest + S (index - S rest)) rest) ltac:(lia)).
        replace (rest + S (index - S rest) - rest) with (S (index - S rest)) by lia.
        rewrite (proj2 (Nat.leb_gt (S (index - S rest)) (S size)) ltac:(lia)).
        lia.
Qed.

Local Fixpoint open_binders_reference size count depth (body : term) : term :=
  match count with
  | 0 => body
  | S rest =>
    open_binders_reference (S size) rest depth
      (encode (map_free_shared (open_name size) (rest + depth) (syntax body)))
  end.

Local Lemma open_binders_reference_exact size count depth body :
  open_binders_reference size count depth body =
  encode (map_free_shared (open_telescope_name size count) depth (syntax body)).
Proof.
  revert size body. induction count as [|rest IH]; intros size [body].
  - unfold open_binders_reference, map_free_shared, syntax_equal.
    cbn [syntax]. f_equal.
    assert (identity : forall i, open_telescope_name size 0 i = i).
    { intro i. unfold open_telescope_name.
      rewrite (proj2 (Nat.ltb_ge i 0) (Nat.le_0_l i)), Nat.sub_0_r.
      now destruct (i <=? size). }
    pose proof (map_free_cancel (open_telescope_name size 0)
      (open_telescope_name size 0) ltac:(intros i; now rewrite !identity) body depth) as cancel.
    rewrite (map_free_compose _ _ (open_telescope_name size 0)) in cancel.
    + symmetry. exact cancel.
    + intros i. now rewrite !identity.
  - cbn [open_binders_reference]. rewrite IH.
    unfold map_free_shared, syntax_equal. cbn [syntax]. f_equal.
    rewrite map_free_under_indices.
    now apply map_free_compose, open_telescope_name_step.
Qed.

(** Open all binders in one traversal while preserving the original opening
    order and any indices outside the context. *)
Definition open_binders_at size count depth (body : term) : term :=
  match count with
  | 0 => body
  | S _ => syntax_equal
      (fun _ => open_binders_reference size count depth body)
      (fun _ => encode (map_free_shared (open_telescope_name size count) depth (syntax body)))
      (fun _ => eq_sym (open_binders_reference_exact size count depth body))
  end.

Definition open_binders size count (body : term) : term :=
  open_binders_at size count 0 body.

Lemma open_binders_at_read size count depth raw :
  open_binders_at size count depth (read_at size (count + depth) raw) =
  read_at (count + size) depth raw.
Proof.
  replace (open_binders_at size count depth (read_at size (count + depth) raw))
    with (open_binders_reference size count depth (read_at size (count + depth) raw))
    by (destruct count; reflexivity).
  revert size. induction count as [|count IH]; intro size; [reflexivity|].
  cbn [open_binders_reference Nat.add].
  assert (oldest : encode (map_free_shared (open_name size) (count + depth)
      (syntax (read_at size (S (count + depth)) raw))) =
    read_at (S size) (count + depth) raw).
  { unfold read_at, map_free_shared, syntax_equal. cbn [syntax].
    now rewrite map_free_open. }
  rewrite oldest, IH. replace (count + S size) with (S count + size) by lia.
  reflexivity.
Qed.

Lemma open_binders_read size count raw :
  open_binders size count (read_at size count raw) = read (count + size) raw.
Proof.
  unfold open_binders, read.
  pose proof (open_binders_at_read size count 0 raw) as opened.
  now rewrite Nat.add_0_r in opened.
Qed.

(** Store each declaration in the names of its original tail. Lookup
    returns the stored terms directly, without lifting them. *)
Definition context := list (TemplateBasicAst.context_decl term).

Fixpoint read_context (raw : Ast.Env.context) : context :=
  match raw with
  | [] => []
  | declaration :: tail =>
      TemplateBasicAst.map_decl (read (length tail)) declaration :: read_context tail
  end.

Fixpoint close_context (encoded : context) : Ast.Env.context :=
  match encoded with
  | [] => []
  | declaration :: tail =>
      TemplateBasicAst.map_decl (close (length tail)) declaration :: close_context tail
  end.

Lemma read_context_length raw : length (read_context raw) = length raw.
Proof. induction raw; cbn; congruence. Qed.

Lemma close_read_context raw : close_context (read_context raw) = raw.
Proof.
  induction raw as [|[name body ty] tail IH]; [reflexivity|].
  cbn [read_context close_context]. rewrite read_context_length, IH.
  unfold TemplateBasicAst.map_decl.
  cbn [TemplateBasicAst.decl_name TemplateBasicAst.decl_body TemplateBasicAst.decl_type].
  rewrite close_read. destruct body; cbn [option_map]; [now rewrite close_read|reflexivity].
Qed.

Definition lookup (encoded : context) name :=
  if (0 <? name) && (name <=? length encoded) then
    nth_error encoded (length encoded - name)
  else None.

Local Lemma nth_read_context (raw : Ast.Env.context) index :
  nth_error (read_context raw) index =
  option_map (TemplateBasicAst.map_decl (read (length raw - S index))) (nth_error raw index).
Proof.
  revert index. induction raw as [|decl tail IH]; intros [|index]; cbn; try reflexivity.
  - now replace (S (length tail) - 1) with (length tail) by lia.
  - apply IH.
Qed.

Lemma lookup_read_context (raw : Ast.Env.context) index :
  lookup (read_context raw) (name_index (length raw) index) =
  option_map (TemplateBasicAst.map_decl (read (length raw - S index))) (nth_error raw index).
Proof.
  unfold lookup, name_index. rewrite read_context_length.
  destruct (index <? length raw) eqn:bound.
  - apply Nat.ltb_lt in bound.
    rewrite (proj2 (Nat.ltb_lt 0 (length raw - index)) ltac:(lia)).
    rewrite (proj2 (Nat.leb_le (length raw - index) (length raw)) ltac:(lia)). cbn.
    replace (length raw - (length raw - index)) with index by lia.
    apply nth_read_context.
  - apply Nat.ltb_ge in bound.
    rewrite (proj2 (Nat.leb_gt (S index) (length raw)) ltac:(lia)), (proj2 (nth_error_None raw index) bound).
    reflexivity.
Qed.

Lemma lookup_read_type (raw : Ast.Env.context) index declaration :
  nth_error raw index = Some declaration ->
  Ast.closedn (length raw - S index) (TemplateBasicAst.decl_type declaration) = true ->
  option_map TemplateBasicAst.decl_type
    (lookup (read_context raw) (name_index (length raw) index)) =
  Some (read (length raw) (Ast.lift (S index) 0 (TemplateBasicAst.decl_type declaration))).
Proof.
  intros selected scoped. rewrite lookup_read_context, selected. cbn.
  replace (length raw) with (S index + (length raw - S index)) at 2
    by (assert (index < length raw) by (apply nth_error_Some; congruence); lia).
  now rewrite read_weaken.
Qed.

(** Context extensions retain in-range names and shift dangling names out of range. *)
Local Definition weaken_name size amount name :=
  if name <=? size then name else amount + name.

Definition weaken size amount (subject : term) : term :=
  encode (map_free_shared (weaken_name size amount) 0 (syntax subject)).

Local Lemma weaken_name_insert prefix binders amount index :
  weaken_name prefix amount (name_index (binders + prefix) index) =
  name_index (amount + (binders + prefix))
    (if binders <=? index then amount + index else index).
Proof.
  unfold weaken_name, name_index.
  destruct (index <? binders + prefix) eqn:inside.
  - apply Nat.ltb_lt in inside.
    destruct (binders <=? index) eqn:raised.
    + apply Nat.leb_le in raised.
      rewrite (proj2 (Nat.leb_le (binders + prefix - index) prefix) ltac:(lia)).
      rewrite (proj2 (Nat.ltb_lt (amount + index) (amount + (binders + prefix))) ltac:(lia)). lia.
    + apply Nat.leb_gt in raised.
      rewrite (proj2 (Nat.leb_gt (binders + prefix - index) prefix) ltac:(lia)).
      rewrite (proj2 (Nat.ltb_lt index (amount + (binders + prefix))) ltac:(lia)). lia.
  - apply Nat.ltb_ge in inside.
    rewrite (proj2 (Nat.leb_le binders index) ltac:(lia)).
    rewrite (proj2 (Nat.leb_gt (S index) prefix) ltac:(lia)).
    rewrite (proj2 (Nat.ltb_ge (amount + index) (amount + (binders + prefix))) ltac:(lia)). lia.
Qed.

Lemma weaken_read_closed_below prefix depth amount raw :
  depth <= prefix -> Ast.closedn depth raw = true ->
  weaken prefix amount (read depth raw) = read depth raw.
Proof.
  intros bound closed.
  unfold weaken, read, read_at, map_free_shared.
  change (encode (map_free (weaken_name prefix amount) 0
    (map_free (name_index depth) 0 raw)) =
    encode (map_free (name_index depth) 0 raw)).
  rewrite (map_free_compose (name_index depth) (weaken_name prefix amount)
    (fun n => weaken_name prefix amount (name_index depth n)) (fun _ => eq_refl)).
  f_equal. apply (map_free_scoped_congr _ _ depth raw); [|now rewrite Nat.add_0_r].
  intros n within. unfold weaken_name, name_index.
  rewrite (proj2 (Nat.ltb_lt _ _) within).
  now rewrite (proj2 (Nat.leb_le (depth - n) prefix) ltac:(lia)).
Qed.

Lemma weaken_read_insert prefix binders amount raw :
  weaken prefix amount (read (binders + prefix) raw) =
  read (amount + (binders + prefix)) (Ast.lift amount binders raw).
Proof.
  unfold weaken, read, read_at, map_free_shared, syntax_equal.
  cbn [syntax].
  rewrite (map_free_compose _ _ _ (weaken_name_insert prefix binders amount)).
  pose proof (map_free_lift_insert (name_index (amount + (binders + prefix)))
    amount binders raw 0) as lifted.
  rewrite Nat.add_0_r in lifted.
  now rewrite lifted.
Qed.

Lemma weaken_read_encoded size amount subject :
  weaken size amount (read size subject) = read (amount + size) (Ast.lift amount 0 subject).
Proof. exact (weaken_read_insert size 0 amount subject). Qed.

(** Inserting declarations below a group of new binders shifts their fresh
    names, while the names in the original prefix stay fixed. *)
Local Lemma weaken_lookup_read_context raw (extra : context) name :
  (forall i d,
    nth_error raw i = Some d ->
    Ast.closedn (length raw - S i) (TemplateBasicAst.decl_type d) = true /\
    (forall b, TemplateBasicAst.decl_body d = Some b ->
      Ast.closedn (length raw - S i) b = true)) ->
  name <= length raw ->
  option_map (TemplateBasicAst.map_decl (weaken (length raw) (length extra)))
      (lookup (read_context raw) name) = lookup (read_context raw) name.
Proof.
  intros scoped bounded.
  destruct (Nat.eq_dec name 0) as [->|positive]; [reflexivity|].
  pose (i := length raw - name).
  assert (index_bound : i < length raw) by (unfold i; lia).
  assert (lookup_index : name_index (length raw) i = name).
  { unfold name_index. rewrite (proj2 (Nat.ltb_lt _ _) index_bound).
    unfold i. lia. }
  rewrite <- lookup_index, !lookup_read_context.
  change (option_map (TemplateBasicAst.map_decl (weaken (length raw) (length extra)))
    (option_map (TemplateBasicAst.map_decl (read (length raw - S i))) (nth_error raw i)) =
    option_map (TemplateBasicAst.map_decl (read (length raw - S i))) (nth_error raw i)).
  destruct (nth_error raw i) as [[an body ty]|] eqn:found; [|reflexivity].
  cbn [option_map TemplateBasicAst.map_decl TemplateBasicAst.decl_type TemplateBasicAst.decl_body].
  specialize (scoped i _ found) as [ty_scoped body_scoped].
  cbn [TemplateBasicAst.decl_type TemplateBasicAst.decl_body] in *.
  destruct body as [b|]; cbn [option_map TemplateBasicAst.map_decl].
  - change (Some (TemplateBasicAst.mkdecl an
      (Some (weaken (length raw) (length extra) (read (length raw - S i) b)))
      (weaken (length raw) (length extra) (read (length raw - S i) ty))) =
      Some (TemplateBasicAst.mkdecl an
        (Some (read (length raw - S i) b)) (read (length raw - S i) ty))).
    rewrite (weaken_read_closed_below (length raw) (length raw - S i) (length extra) ty
      ltac:(lia) ty_scoped).
    now rewrite (weaken_read_closed_below (length raw) (length raw - S i) (length extra) b
      ltac:(lia) (body_scoped b eq_refl)).
  - change (Some (TemplateBasicAst.mkdecl an None
      (weaken (length raw) (length extra) (read (length raw - S i) ty))) =
      Some (TemplateBasicAst.mkdecl an None (read (length raw - S i) ty))).
    now rewrite (weaken_read_closed_below (length raw) (length raw - S i) (length extra) ty
      ltac:(lia) ty_scoped).
Qed.

Lemma lookup_retained_name (extra base : context) name :
  name <= length base ->
  lookup (extra ++ base) name = lookup base name.
Proof.
  intro bounded.
  unfold lookup.
  destruct (0 <? name) eqn:positive; cbn [andb]; [|reflexivity].
  rewrite length_app.
  rewrite (proj2 (Nat.leb_le name (length extra + length base)) ltac:(lia)).
  rewrite (proj2 (Nat.leb_le name (length base)) bounded).
  replace (length extra + length base - name) with
    (length extra + (length base - name)) by lia.
  assert (outside : length extra <= length extra + (length base - name)) by lia.
  rewrite (nth_error_app2 extra base outside).
  f_equal. lia.
Qed.
Section InsertContext.

Context (prefix extra opened : context).

Local Definition remap_declaration :=
  TemplateBasicAst.map_decl (weaken (length prefix) (length extra)).

Definition insert_context :=
  map remap_declaration opened ++ extra ++ prefix.

Lemma lookup_inserted_context name :
  let moved_name := if name <=? length prefix then name else length extra + name in
  lookup insert_context moved_name =
  if name <=? length prefix then lookup (opened ++ prefix) name
  else option_map remap_declaration (lookup (opened ++ prefix) name).
Proof.
  cbv zeta.
  destruct (name <=? length prefix) eqn:in_prefix.
  - apply Nat.leb_le in in_prefix.
    unfold insert_context. rewrite app_assoc.
    rewrite !lookup_retained_name by exact in_prefix.
    reflexivity.
  - apply Nat.leb_gt in in_prefix.
    unfold insert_context, lookup.
    rewrite !length_app, length_map.
    assert (positive : (0 <? name) = true) by (apply Nat.ltb_lt; lia).
    assert (positive_moved : (0 <? length extra + name) = true) by (apply Nat.ltb_lt; lia).
    rewrite positive, positive_moved. cbn [andb].
    assert (inside :
      (length extra + name <=? length opened + (length extra + length prefix)) =
      (name <=? length opened + length prefix)).
    { destruct (name <=? length opened + length prefix) eqn:valid.
      - apply Nat.leb_le in valid. apply Nat.leb_le. lia.
      - apply Nat.leb_gt in valid. apply Nat.leb_gt. lia. }
    rewrite inside.
    destruct (name <=? length opened + length prefix) eqn:valid; [|reflexivity].
    apply Nat.leb_le in valid.
    replace (length opened + (length extra + length prefix) - (length extra + name)) with
      (length opened + length prefix - name) by lia.
    assert (before_prefix : length opened + length prefix - name < length opened) by lia.
    assert (before_extra : length opened + length prefix - name <
      length (map remap_declaration opened)).
    { now rewrite length_map. }
    rewrite (nth_error_app1 _ _ before_extra), (nth_error_app1 _ _ before_prefix).
    apply nth_error_map.
Qed.
End InsertContext.

Section ReadContextInsertion.
Context (original : Ast.Env.context) (extra opened : context).
Local Abbreviation prefix := (read_context original).
Local Abbreviation relocate := (weaken (length prefix) (length extra)).
Local Abbreviation shifted := (weaken_name (length prefix) (length extra)).
Local Abbreviation inserted := (insert_context prefix extra opened).
Hypothesis scoped : forall i d,
  nth_error original i = Some d ->
  Ast.closedn (length original - S i) (TemplateBasicAst.decl_type d) = true /\
  (forall b, TemplateBasicAst.decl_body d = Some b ->
    Ast.closedn (length original - S i) b = true).

Lemma lookup_inserted_read_context name :
  lookup inserted (shifted name) =
  option_map (TemplateBasicAst.map_decl relocate) (lookup (opened ++ prefix) name).
Proof.
  unfold weaken_name.
  change (lookup (insert_context prefix extra opened)
    (if name <=? length prefix then name else length extra + name) =
    option_map (TemplateBasicAst.map_decl relocate) (lookup (opened ++ prefix) name)).
  rewrite (lookup_inserted_context prefix extra opened name).
  destruct (name <=? length prefix) eqn:in_prefix; [|reflexivity].
  apply Nat.leb_le in in_prefix.
  rewrite (lookup_retained_name opened prefix name in_prefix).
  symmetry. rewrite read_context_length in in_prefix |- *.
  exact (weaken_lookup_read_context original extra name scoped in_prefix).
Qed.

End ReadContextInsertion.

Lemma open_inserted_name prefix size amount index :
  prefix <= size ->
  weaken_name prefix amount (open_name size index) =
  open_name (amount + size) (under_indices (weaken_name prefix amount) 1 index).
Proof.
  intro bounded.
  destruct index as [|name].
  - cbn [open_name under_indices Nat.ltb Nat.leb].
    unfold weaken_name.
    rewrite (proj2 (Nat.leb_gt (S size) prefix) ltac:(lia)). lia.
  - unfold under_indices.
    rewrite (proj2 (Nat.ltb_ge (S name) 1) ltac:(lia)).
    replace (S name - 1) with name by lia.
    change (weaken_name prefix amount (open_name size (S name)) =
      open_name (amount + size) (S (weaken_name prefix amount name))).
    cbn [open_name].
    destruct (name <=? prefix) eqn:original.
    + apply Nat.leb_le in original.
      rewrite (proj2 (Nat.leb_le name size) ltac:(lia)).
      unfold weaken_name. rewrite (proj2 (Nat.leb_le name prefix) original).
      cbn [open_name].
      rewrite (proj2 (Nat.leb_le name (amount + size)) ltac:(lia)).
      reflexivity.
    + apply Nat.leb_gt in original.
      unfold weaken_name. rewrite (proj2 (Nat.leb_gt name prefix) original).
      cbn [open_name].
      destruct (name <=? size) eqn:known.
      * apply Nat.leb_le in known.
        rewrite (proj2 (Nat.leb_gt name prefix) original).
        rewrite (proj2 (Nat.leb_le (amount + name) (amount + size)) ltac:(lia)).
        reflexivity.
      * apply Nat.leb_gt in known.
        rewrite (proj2 (Nat.leb_gt (S name) prefix) ltac:(lia)).
        rewrite (proj2 (Nat.leb_gt (amount + name) (amount + size)) ltac:(lia)).
        lia.
Qed.

Lemma weaken_open_binder prefix size amount body :
  prefix <= size ->
  weaken prefix amount (open_binder size body) =
  open_binder (amount + size)
    (encode (map_free_shared (weaken_name prefix amount) 1 (syntax body))).
Proof.
  intro bounded.
  unfold weaken, open_binder, map_free_shared, syntax_equal.
  cbn [syntax].
  rewrite (map_free_under_indices _ 1 _ 0).
  rewrite (map_free_compose _ _
    (fun i => open_name (amount + size) (under_indices (weaken_name prefix amount) 1 i))
    (fun i => open_inserted_name prefix size amount i bounded)).
  now rewrite (map_free_compose (under_indices (weaken_name prefix amount) 1)
    (open_name (amount + size)) _ (fun _ => eq_refl)).
Qed.


Local Lemma open_inserted_telescope_name prefix size amount count index :
  prefix <= size ->
  weaken_name prefix amount (open_telescope_name size count index) =
  open_telescope_name (amount + size) count
    (under_indices (weaken_name prefix amount) count index).
Proof.
  intro bounded. unfold open_telescope_name, under_indices.
  destruct (index <? count) eqn:bound.
  - rewrite bound. apply Nat.ltb_lt in bound. unfold weaken_name.
    rewrite (proj2 (Nat.leb_gt (size + (count - index)) prefix) ltac:(lia)).
    lia.
  - apply Nat.ltb_ge in bound.
    set (name := index - count).
    assert (shifted : count <= count + weaken_name prefix amount name) by lia.
    rewrite (proj2 (Nat.ltb_ge (count + weaken_name prefix amount name) count) shifted).
    replace (count + weaken_name prefix amount name - count)
      with (weaken_name prefix amount name) by lia.
    unfold weaken_name.
    destruct (name <=? prefix) eqn:in_prefix.
    + apply Nat.leb_le in in_prefix.
      rewrite (proj2 (Nat.leb_le name size) ltac:(lia)).
      rewrite (proj2 (Nat.leb_le name (amount + size)) ltac:(lia)).
      now rewrite (proj2 (Nat.leb_le name prefix) in_prefix).
    + apply Nat.leb_gt in in_prefix.
      destruct (name <=? size) eqn:in_scope.
      * apply Nat.leb_le in in_scope.
        rewrite (proj2 (Nat.leb_le (amount + name) (amount + size)) ltac:(lia)).
        now rewrite (proj2 (Nat.leb_gt name prefix) in_prefix).
      * apply Nat.leb_gt in in_scope.
        rewrite (proj2 (Nat.leb_gt (amount + name) (amount + size)) ltac:(lia)).
        rewrite (proj2 (Nat.leb_gt index prefix) ltac:(unfold name in in_scope; lia)).
        unfold name. lia.
Qed.

Lemma weaken_open_binders prefix size amount count body :
  prefix <= size ->
  weaken prefix amount (open_binders size count body) =
  open_binders (amount + size) count
    (encode (map_free_shared (weaken_name prefix amount) count (syntax body))).
Proof.
  intro bounded. destruct count as [|count].
  - reflexivity.
  - unfold open_binders, open_binders_at, weaken, map_free_shared, syntax_equal.
    rewrite !open_binders_reference_exact.
    unfold map_free_shared, syntax_equal. cbn [syntax].
    pose proof (map_free_under_indices (weaken_name prefix amount) (S count) (syntax body) 0) as shifted.
    rewrite Nat.add_0_r in shifted. rewrite shifted.
    rewrite (map_free_compose _ _
      (fun i => open_telescope_name (amount + size) (S count)
        (under_indices (weaken_name prefix amount) (S count) i))
      (fun i => open_inserted_telescope_name prefix size amount (S count) i bounded)).
    now rewrite (map_free_compose (under_indices (weaken_name prefix amount) (S count))
      (open_telescope_name (amount + size) (S count)) _ (fun _ => eq_refl)).
Qed.

(** Declare each recursive signature at its original telescope position. *)
Local Fixpoint extend_recursive_context size added encoded (locals : context) : context :=
  match encoded with
  | [] => locals
  | def :: rest =>
      extend_recursive_context size (S added) rest
        (TemplateBasicAst.mkdecl (TemplateBasicAst.dname def) None
          (weaken size added (encode (TemplateBasicAst.dtype def))) :: locals)
  end.

Definition recursive_context (locals : context) encoded :=
  extend_recursive_context (length locals) 0 encoded locals.

Local Lemma weaken_recursive_name prefix size amount added name :
  prefix <= size ->
  weaken_name prefix amount (weaken_name size added name) =
  weaken_name (amount + size) added (weaken_name prefix amount name).
Proof.
  intro bounded. unfold weaken_name.
  destruct (name <=? prefix) eqn:prefix_name.
  - assert (fits : (name <=? size) = true) by (apply Nat.leb_le; apply Nat.leb_le in prefix_name; lia).
    rewrite fits, prefix_name.
    assert (fits' : (name <=? amount + size) = true)
      by (apply Nat.leb_le; apply Nat.leb_le in fits; lia).
    now rewrite fits'.
  - destruct (name <=? size) eqn:local_name.
    + rewrite prefix_name.
      assert (fits : (amount + name <=? amount + size) = true)
        by (apply Nat.leb_le; apply Nat.leb_le in local_name; lia).
      now rewrite fits.
    + assert (outside : (added + name <=? prefix) = false)
        by (apply Nat.leb_gt; apply Nat.leb_gt in local_name; lia).
      assert (outside' : (amount + name <=? amount + size) = false)
        by (apply Nat.leb_gt; apply Nat.leb_gt in local_name; lia).
      rewrite outside, outside'. lia.
Qed.

Lemma weaken_recursive prefix size amount added subject :
  prefix <= size ->
  weaken prefix amount (weaken size added subject) =
  weaken (amount + size) added (weaken prefix amount subject).
Proof.
  intro bounded.
  change (encode (map_free (weaken_name prefix amount) 0
    (map_free (weaken_name size added) 0 (syntax subject))) =
    encode (map_free (weaken_name (amount + size) added) 0
      (map_free (weaken_name prefix amount) 0 (syntax subject)))) .
  rewrite (map_free_compose (weaken_name size added) (weaken_name prefix amount)
    (fun name => weaken_name (amount + size) added (weaken_name prefix amount name))
    (fun name => weaken_recursive_name prefix size amount added name bounded)).
  now rewrite (map_free_compose (weaken_name prefix amount)
    (weaken_name (amount + size) added)
    (fun name => weaken_name (amount + size) added (weaken_name prefix amount name))
    (fun _ => eq_refl)).
Qed.


Lemma extend_recursive_context_insert prefix size amount added defs left right :
  prefix <= size ->
  let shift := weaken prefix amount in
  let defs' := map (TemplateBasicAst.map_def
    (fun raw => syntax (shift (encode raw))) id) defs in
  exists opened,
    extend_recursive_context size added defs left = opened ++ left /\
    extend_recursive_context (amount + size) added defs' right =
      map (TemplateBasicAst.map_decl shift) opened ++ right.
Proof.
  intro bounded. cbv zeta.
  revert added left right. induction defs as [|d defs IH]; intros added left right.
  - exists []. split; reflexivity.
  - cbn [map extend_recursive_context TemplateBasicAst.map_def
      TemplateBasicAst.dname TemplateBasicAst.dtype].
    change (encode (syntax (weaken prefix amount (encode (TemplateBasicAst.dtype d)))))
      with (weaken prefix amount (encode (TemplateBasicAst.dtype d))).
    rewrite <- (weaken_recursive prefix size amount added (encode (TemplateBasicAst.dtype d)) bounded).
    set (declaration := TemplateBasicAst.mkdecl (TemplateBasicAst.dname d) None
      (weaken size added (encode (TemplateBasicAst.dtype d)))).
    change (TemplateBasicAst.mkdecl (TemplateBasicAst.dname d) None
       (weaken prefix amount (weaken size added (encode (TemplateBasicAst.dtype d)))))
      with (TemplateBasicAst.map_decl (weaken prefix amount) declaration).
    destruct (IH (S added) (declaration :: left)
      (TemplateBasicAst.map_decl (weaken prefix amount) declaration :: right))
      as [opened [source target]].
    exists (opened ++ [declaration]). rewrite source, target, map_app, <- !app_assoc.
    split; reflexivity.
Qed.

Section InsertAtPrefix.
Context (prefix extra : context).

Local Definition shift_declaration :=
  TemplateBasicAst.map_decl (weaken (length prefix) (length extra)).

Definition insert_context_at (locals : context) :=
  map shift_declaration (firstn (length locals - length prefix) locals) ++
  extra ++ skipn (length locals - length prefix) locals.

Lemma insert_context_at_prefix opened :
  insert_context_at (opened ++ prefix) = insert_context prefix extra opened.
Proof.
  unfold insert_context_at, insert_context, remap_declaration, shift_declaration.
  rewrite length_app.
  replace (length opened + length prefix - length prefix) with (length opened) by lia.
  rewrite firstn_app, skipn_app, firstn_all, skipn_all, Nat.sub_diag.
  now cbn; rewrite app_nil_r.
Qed.

Lemma insert_context_at_extension locals fields :
  length prefix <= length locals ->
  insert_context_at (fields ++ locals) = map shift_declaration fields ++ insert_context_at locals.
Proof.
  intro included. unfold insert_context_at.
  rewrite length_app.
  replace (length fields + length locals - length prefix)
    with (length fields + (length locals - length prefix)) by lia.
  rewrite firstn_app, skipn_app.
  rewrite firstn_all2, skipn_all2 by lia.
  replace (length fields + (length locals - length prefix) - length fields)
    with (length locals - length prefix) by lia.
  rewrite map_app.
  now rewrite <- app_assoc.
Qed.

Lemma insert_context_at_length locals :
  length prefix <= length locals ->
  length (insert_context_at locals) = length extra + length locals.
Proof.
  intro included. unfold insert_context_at.
  rewrite !length_app, length_map, length_firstn, length_skipn.
  rewrite Nat.min_l by lia. lia.
Qed.

End InsertAtPrefix.

Lemma recursive_context_insert prefix extra opened defs :
  let rename := weaken (length prefix) (length extra) in
  let locals := opened ++ prefix in
  let defs' := map (TemplateBasicAst.map_def (fun raw => syntax (rename (encode raw))) id) defs in
  exists fields,
    recursive_context locals defs = fields ++ locals /\
    recursive_context (insert_context prefix extra opened) defs' =
      insert_context prefix extra (fields ++ opened).
Proof.
  cbv zeta.
  unfold recursive_context.
  assert (length prefix <= length (opened ++ prefix)) by (rewrite length_app; lia).
  assert (length (insert_context prefix extra opened) =
    length extra + length (opened ++ prefix)).
  { unfold insert_context. rewrite !length_app, length_map. lia. }
  rewrite H0.
  destruct (extend_recursive_context_insert (length prefix) (length (opened ++ prefix))
    (length extra) 0 defs (opened ++ prefix) (insert_context prefix extra opened) H)
    as [fields [source target]].
  exists fields. split; [exact source|].
  rewrite target. unfold insert_context. now rewrite map_app, <- app_assoc.
Qed.

Lemma recursive_context_extends locals defs :
  exists fields, recursive_context locals defs = fields ++ locals.
Proof.
  unfold recursive_context.
  assert (extends : forall size added entries (tail : context),
    exists fields, extend_recursive_context size added entries tail = fields ++ tail).
  { intros size added entries.
    induction entries as [|d rest IH] in added |- *; intro tail.
    - exists []. reflexivity.
    - cbn [extend_recursive_context].
      set (decl := TemplateBasicAst.mkdecl (TemplateBasicAst.dname d) None
        (weaken size added (encode (TemplateBasicAst.dtype d)))).
      destruct (IH (S added) (decl :: tail)) as [fields expanded].
      exists (fields ++ [decl]). now rewrite expanded, <- app_assoc. }
  apply extends.
Qed.

Local Lemma extend_recursive_context_read size added raw (defs : TemplateBasicAst.mfixpoint Ast.term)
    (f : Ast.term -> Ast.term) :
  length raw = added + size ->
  extend_recursive_context size added
    (map (TemplateBasicAst.map_def (fun ty => syntax (read size ty)) f) defs)
    (read_context raw) =
  read_context
    (List.rev (MRList.mapi_rec (fun k def => Ast.Env.vass (TemplateBasicAst.dname def)
       (TemplateSyntaxSharing.shared_lift k 0 (TemplateBasicAst.dtype def))) defs added) ++ raw).
Proof.
  revert added raw. induction defs as [|def defs IH]; intros added raw length_eq; [reflexivity|].
  cbn [map extend_recursive_context MRList.mapi_rec List.rev].
  rewrite <- app_assoc.
  cbn [app].
  rewrite <- (IH (S added) (Ast.Env.vass (TemplateBasicAst.dname def)
    (TemplateSyntaxSharing.shared_lift added 0 (TemplateBasicAst.dtype def)) :: raw))
    by (cbn [length]; lia).
  cbn [read_context TemplateBasicAst.map_def TemplateBasicAst.map_decl TemplateBasicAst.dtype Ast.Env.vass
    TemplateBasicAst.dname].
  rewrite length_eq, TemplateSyntaxSharing.shared_lift_exact.
  f_equal. f_equal.
  unfold Ast.Env.vass, TemplateBasicAst.map_decl. f_equal.
  change (weaken size added (read size (TemplateBasicAst.dtype def)) =
    read (added + size) (Ast.lift added 0 (TemplateBasicAst.dtype def))).
  apply weaken_read_encoded.
Qed.

Lemma recursive_context_read raw defs (f : Ast.term -> Ast.term) :
  recursive_context (read_context raw)
    (map (TemplateBasicAst.map_def (fun ty => syntax (read (length raw) ty)) f) defs) =
  read_context (TemplateConversion.template_fix_context defs ++ raw).
Proof.
  unfold recursive_context, TemplateConversion.template_fix_context, MRList.mapi. rewrite read_context_length.
  now apply extend_recursive_context_read.
Qed.
End TemplateLNKernelReadback.
