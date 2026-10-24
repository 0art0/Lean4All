(* Distributed under the terms of the MIT license. *)
(** * Export format: atoms (JSON)

    Everything below terms in the [rocq4all] dialect of lean4export 3.1:
    names, levels, universes, sorts, the binder annotations, universe
    constraints and declarations, context sets, retroknowledge and the
    enumerations.  This file is pure data: the tables that assign ids to
    names and levels, and the memoizing printer, are [ExportJsonTerm]'s.

    Names.  A Lean name is a list of components [lname], root first; the
    file stores it as one [in] line per nonempty prefix,
    [{"in":i,"str":{"pre":p,"str":s}}] or [{"in":i,"num":{"i":n,"pre":p}}]
    (name [i] is name [p] followed by the component), id [0] being the
    anonymous name [[]].  A kername becomes a name with exactly one [num]
    component, which marks the end of the base module path:
<<
    MPfile dp          ~>  dp (root first, i.e. rev of the stored list), num 0
    MPbound dp id k    ~>  dp (root first), str id, num (k+1)
    MPdot mp l         ~>  name(mp), str l
    (mp, id)           ~>  name(mp), str id
>>
    ([encode_kn], [decode_kn], [decode_kn_encode_kn]).  A binder name is
    [[]] (anonymous) or [[str s]] ([encode_binder]).

    Levels.  A level line [{"il":i,...}] is [succ], [max], [imax] or
    [param] of earlier ids ([llevel]), id [0] being zero.  Without the
    table, a level is a tree [ltree] with the names inlined.  A level is
    read as a max-chain [lchain], the list of its leaves with their number
    of [succ]s ([chain_of_ltree]); [imax] has no chain.  The leaves are
    zero ([Level.lzero]), [param [str s]] ([Level.level s]) and
    [param [num n]] ([Level.lvar n]).  A universe is printed as the
    right-nested [max] chain of its [LevelExprSet.elements]
    ([ltree_of_universe]) and read back with [universe_of_list], which is
    Leibniz equal ([universe_chain_roundtrip]).

    Sorts are shifted by one [succ], so that Lean's [Prop] ([sort 0]) is
    [SProp]: [sSProp] is [sort 0], [sType u] is the chain of
    [succ^(k+1) l] for the elements [(l, k)] of [u] (so [Set] is
    [sort (succ 0)]), and [sProp] has no Lean sort (the
    term printer writes the Rocq-only record [{"ie":i,"prop":null}]).  The
    reader maps [sort 0] to [sSProp] and otherwise needs at least one
    [succ] on every leaf ([sort_leaves], [sort_of_leaves],
    [sort_leaves_roundtrip], [sort_ltree_roundtrip]).  The shift is the
    dialect's own: the Lean->Template translator reads Lean's [Type] as
    [Type@{Set+1}] ([Sort.super] of [SProp]), while the dialect prints
    [Set] as [sort (succ 0)].  The two never read the same file.

    For the tables of [ExportJsonTerm]: [name_step], [chain_step],
    [sort_step] and [universe_step] read a record given what the earlier
    ids stand for, and [chain_step_tree] and [sort_step_tree] relate them
    to the tree semantics; [lcomp_eqb] and [llevel_eqb] decide equality
    for the printer's memo tables.

    Codecs.  [c_name_line] and [c_level_line] are the [in] and [il]
    lines: the alternatives ([c_alt]) of objects with an exact key set
    ([c_object_exact]); the inner objects ignore unknown keys.  The
    codecs of binder annotations ([f_aname]), constraints ([c_cstr]),
    context sets ([c_ctxset], the [univs] header), universe declarations
    ([c_univdecl]: ["mono"] or [{"poly":{"cstrs":[..],"names":[..]}}])
    and retroknowledge ([c_retro]) are parametrized by the codecs of the
    references they contain (name ids, level ids), related to the parsed
    value by a relation (e.g. ids resolved through the table of
    [ExportJsonTerm]).  The AVL sets [LevelSet.t] and [UnivConstraintSet.t] are parsed with [of_list],
    so they come back as [canon_*] of the printed set, a set [Equal] to
    it ([ctxset_rel_canon], [udecl_rel_canon]).

    Enumerations are strings.  [binderInfo] and [nondep] are read
    leniently: any of the four Lean binder infos and any boolean are
    accepted and ignored; the printer writes ["default"] and [false].

    [llevel] has no zero constructor, as zero is the implicit id [0] and
    never a line.  The names of a universe declaration are an array of
    name ids [[n..]], since Rocq's universe names carry no relevance. *)
From Stdlib Require Import List NArith Lia MSetProperties.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import BasicAst Kernames UnivConstraintType Universes Environment.
From MetaRocq.Export Require Export ExportJsonCodec.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope list_scope.

(** ** Names *)

Inductive lcomp : Set := LStr (s : string) | LNum (n : N).

(** Root first. *)
Definition lname : Set := list lcomp.

Definition lcomp_eqb (c c' : lcomp) : bool :=
  match c, c' with
  | LStr s, LStr s' => String.eqb s s'
  | LNum n, LNum n' => N.eqb n n'
  | _, _ => false
  end.

Lemma lcomp_eqb_spec c c' : lcomp_eqb c c' = true <-> c = c'.
Proof.
  destruct c, c'; cbn; split; intros h; try discriminate.
  - f_equal. now apply string_eqb_spec.
  - inversion h. apply string_eqb_refl.
  - f_equal. now apply N.eqb_eq.
  - inversion h. apply N.eqb_refl.
Qed.

(** *** Kernames *)

Fixpoint encode_mp (mp : modpath) : lname :=
  match mp with
  | MPfile dp => map LStr (rev dp) ++ [LNum 0]
  | MPbound dp id k => map LStr (rev dp) ++ [LStr id; LNum (N.of_nat (S k))]
  | MPdot mp l => encode_mp mp ++ [LStr l]
  end.

Definition encode_kn (kn : kername) : lname := encode_mp (fst kn) ++ [LStr (snd kn)].

(** The [str] components of [l], reversed onto [acc]. *)
Fixpoint strs_rev (l : lname) (acc : list string) : option (list string) :=
  match l with
  | [] => Some acc
  | LStr s :: l => strs_rev l (s :: acc)
  | LNum _ :: _ => None
  end.

(** [l = map LStr (rev before) ++ LNum n :: map LStr (rev after)] (with
    [before] reversed onto [acc]). *)
Fixpoint split_num (l : lname) (acc : list string) : option (list string * N * list string) :=
  match l with
  | [] => None
  | LStr s :: l => split_num l (s :: acc)
  | LNum n :: l =>
    match strs_rev l [] with
    | Some after => Some (acc, n, after)
    | None => None
    end
  end.

(** The base module path from the components before the [num] (stored
    order, i.e. innermost first) and the [num]. *)
Definition mp_base (before : list string) (n : N) : option modpath :=
  match n with
  | N0 => Some (MPfile before)
  | Npos p =>
    match before with
    | id :: dp => Some (MPbound dp id (Nat.pred (Pos.to_nat p)))
    | [] => None
    end
  end.

Definition decode_kn (l : lname) : option kername :=
  match split_num l [] with
  | Some (before, n, id :: rlabels) =>
    match mp_base before n with
    | Some base => Some (fold_right (fun l mp => MPdot mp l) base rlabels, id)
    | None => None
    end
  | _ => None
  end.

Lemma split_num_strs xs l acc : split_num (map LStr xs ++ l) acc = split_num l (rev xs ++ acc).
Proof.
  induction xs as [|x xs ih] in acc |- *; [reflexivity|].
  cbn. rewrite ih, <- app_assoc. reflexivity.
Qed.

Lemma strs_rev_map xs acc : strs_rev (map LStr xs) acc = Some (rev xs ++ acc).
Proof.
  induction xs as [|x xs ih] in acc |- *; [reflexivity|].
  cbn. rewrite ih, <- app_assoc. reflexivity.
Qed.

(** The base of a module path and its [MPdot] labels, outermost first. *)
Fixpoint mp_root (mp : modpath) : modpath :=
  match mp with
  | MPdot mp _ => mp_root mp
  | mp => mp
  end.

Fixpoint mp_rlabels (mp : modpath) : list ident :=
  match mp with
  | MPdot mp l => l :: mp_rlabels mp
  | _ => []
  end.

Lemma mp_root_rlabels mp : fold_right (fun l mp => MPdot mp l) (mp_root mp) (mp_rlabels mp) = mp.
Proof. induction mp as [| |mp ih l]; cbn; [reflexivity|reflexivity|now rewrite ih]. Qed.

Lemma split_num_encode_mp mp post :
  exists before n, split_num (encode_mp mp ++ map LStr post) [] = Some (before, n, rev post ++ mp_rlabels mp) /\
    mp_base before n = Some (mp_root mp).
Proof.
  induction mp as [dp|dp id k|mp ih l] in post |- *; cbn [encode_mp mp_rlabels mp_root].
  - rewrite <- app_assoc, split_num_strs. cbn. rewrite strs_rev_map, rev_involutive.
    eexists _, _. split; [reflexivity|]. now rewrite !app_nil_r.
  - rewrite <- app_assoc, split_num_strs. cbn. rewrite strs_rev_map, rev_involutive, !app_nil_r.
    eexists _, _. split; [reflexivity|]. cbn. now rewrite Pnat.SuccNat2Pos.pred_id.
  - destruct (ih (l :: post)) as (before & n & e & hb). exists before, n. split; [|exact hb].
    rewrite <- app_assoc. cbn in e |- *. rewrite e, <- app_assoc. reflexivity.
Qed.

Theorem decode_kn_encode_kn kn : decode_kn (encode_kn kn) = Some kn.
Proof.
  destruct kn as [mp id]. unfold decode_kn, encode_kn. cbn [fst snd].
  destruct (split_num_encode_mp mp [id]) as (before & n & e & hb). cbn in e.
  rewrite e, hb, mp_root_rlabels. reflexivity.
Qed.

(** *** Binder names *)

Definition encode_binder (n : name) : lname :=
  match n with
  | nAnon => []
  | nNamed s => [LStr s]
  end.

Definition decode_binder (l : lname) : option name :=
  match l with
  | [] => Some nAnon
  | [LStr s] => Some (nNamed s)
  | _ => None
  end.

Theorem decode_binder_encode_binder n : decode_binder (encode_binder n) = Some n.
Proof. now destruct n. Qed.

(** *** Name lines

    A name record [(pre, c)] stands for [name pre ++ [c]]; [lookup] gives
    the names of the earlier ids, [[]] for id [0]. *)
Definition name_rec : Set := N * lcomp.

Definition name_step (lookup : N -> option lname) (r : name_rec) : option lname :=
  match lookup (fst r) with
  | Some p => Some (p ++ [snd r])
  | None => None
  end.

Definition f_name_str : lfcodec (N * string) := c_lfpair (c_field "pre" c_N) (c_field "str" c_string) eq_refl.
Definition f_name_num : lfcodec (N * N) := c_lfpair (c_field "i" c_N) (c_field "pre" c_N) eq_refl.

Definition c_name_str_line : ljcodec (N * (N * string)) :=
  c_object_exact (c_lfpair (c_field "in" c_N) (c_field "str" (c_object f_name_str)) eq_refl).
Definition c_name_num_line : ljcodec (N * (N * N)) :=
  c_object_exact (c_lfpair (c_field "in" c_N) (c_field "num" (c_object f_name_num)) eq_refl).

Definition name_line_view (l : N * name_rec) : (N * (N * string)) + (N * (N * N)) :=
  match l with
  | (i, (p, LStr s)) => inl (i, (p, s))
  | (i, (p, LNum n)) => inr (i, (n, p))
  end.

Definition name_line_of_view (v : (N * (N * string)) + (N * (N * N))) : option (N * name_rec) :=
  match v with
  | inl (i, (p, s)) => Some (i, (p, LStr s))
  | inr (i, (n, p)) => Some (i, (p, LNum n))
  end.

(** [{"in":i,"str":{"pre":p,"str":s}}] and [{"in":i,"num":{"i":n,"pre":p}}]. *)
Definition c_name_line : ljcodec (N * name_rec) :=
  c_lview (c_lalt c_name_str_line c_name_num_line (fun b => eq_refl))
    name_line_view name_line_of_view
    (fun l => match l with (i, (p, LStr _)) | (i, (p, LNum _)) => eq_refl end).

(** ** Levels *)

(** A level line, by id; zero is the id [0]. *)
Inductive llevel : Set :=
| LSucc (l : N)
| LMax (a b : N)
| LIMax (a b : N)
| LParam (n : N).

Definition llevel_eqb (l l' : llevel) : bool :=
  match l, l' with
  | LSucc a, LSucc a' => N.eqb a a'
  | LMax a b, LMax a' b' | LIMax a b, LIMax a' b' => N.eqb a a' && N.eqb b b'
  | LParam n, LParam n' => N.eqb n n'
  | _, _ => false
  end.

Lemma llevel_eqb_spec l l' : llevel_eqb l l' = true <-> l = l'.
Proof.
  destruct l, l'; cbn; split; intros h; try discriminate;
    repeat match goal with
    | h : _ && _ = true |- _ => apply andb_prop in h as [? ?]
    | h : N.eqb _ _ = true |- _ => apply N.eqb_eq in h
    | h : _ = _ |- _ => injection h as ?
    end; subst; rewrite ?N.eqb_refl; reflexivity.
Qed.

(** A table-free level: the names are inlined. *)
Inductive ltree : Set :=
| TZero
| TSucc (t : ltree)
| TMax (a b : ltree)
| TIMax (a b : ltree)
| TParam (n : lname).

(** *** Leaves *)

Definition level_leaf (n : lname) : option Level.t :=
  match n with
  | [LStr s] => Some (Level.level s)
  | [LNum k] => Some (Level.lvar (N.to_nat k))
  | _ => None
  end.

(** [None] for zero, which is not a [param]. *)
Definition leaf_name (l : Level.t) : option lname :=
  match l with
  | Level.lzero => None
  | Level.level s => Some [LStr s]
  | Level.lvar k => Some [LNum (N.of_nat k)]
  end.

Lemma level_leaf_name l n : leaf_name l = Some n -> level_leaf n = Some l.
Proof.
  destruct l; cbn; intros e; inversion e; subst; cbn; [reflexivity|].
  now rewrite Nat2N.id.
Qed.

(** *** Max-chains

    The leaves of a level with their number of [succ]s, left to right. *)
Definition lchain : Set := list (Level.t * nat).

Definition chain_succ (c : lchain) : lchain := map (fun e => (fst e, S (snd e))) c.

Definition chain_max (a b : option lchain) : option lchain :=
  match a, b with
  | Some a, Some b => Some (a ++ b)
  | _, _ => None
  end.

Definition chain_param (n : lname) : option lchain :=
  match level_leaf n with
  | Some l => Some [(l, 0)]
  | None => None
  end.

Fixpoint chain_of_ltree (t : ltree) : option lchain :=
  match t with
  | TZero => Some [(Level.lzero, 0)]
  | TSucc t => option_map chain_succ (chain_of_ltree t)
  | TMax a b => chain_max (chain_of_ltree a) (chain_of_ltree b)
  | TIMax _ _ => None
  | TParam n => chain_param n
  end.

(** The same, one line at a time: [name_of] and [chain_of] give the
    earlier ids ([chain_of 0] is zero's chain). *)
Definition chain_step (name_of : N -> option lname) (chain_of : N -> option lchain) (l : llevel) :
  option lchain :=
  match l with
  | LSucc a => option_map chain_succ (chain_of a)
  | LMax a b => chain_max (chain_of a) (chain_of b)
  | LIMax _ _ => None
  | LParam n =>
    match name_of n with
    | Some nm => chain_param nm
    | None => None
    end
  end.

(** A line stands for a tree node when its references stand for the
    children. *)
Definition llevel_node_rel (name_of : N -> option lname) (chain_of : N -> option lchain)
  (l : llevel) (t : ltree) : Prop :=
  match l, t with
  | LSucc a, TSucc t => chain_of a = chain_of_ltree t
  | LMax a b, TMax ta tb | LIMax a b, TIMax ta tb =>
    chain_of a = chain_of_ltree ta /\ chain_of b = chain_of_ltree tb
  | LParam n, TParam nm => name_of n = Some nm
  | _, _ => False
  end.

Lemma chain_step_tree name_of chain_of l t :
  llevel_node_rel name_of chain_of l t -> chain_step name_of chain_of l = chain_of_ltree t.
Proof.
  destruct l, t; cbn; try contradiction.
  - now intros ->.
  - now intros [-> ->].
  - reflexivity.
  - now intros ->.
Qed.

(** *** Printing chains *)

Definition ltree_of_level (l : Level.t) : ltree :=
  match leaf_name l with
  | Some n => TParam n
  | None => TZero
  end.

Fixpoint succs (k : nat) (t : ltree) : ltree :=
  match k with
  | 0 => t
  | S k => TSucc (succs k t)
  end.

Definition ltree_of_expr (e : Level.t * nat) : ltree := succs (snd e) (ltree_of_level (fst e)).

(** Right-nested, in list order; [[]] is zero (the sort [SProp]). *)
Fixpoint ltree_of_chain (c : lchain) : ltree :=
  match c with
  | [] => TZero
  | [e] => ltree_of_expr e
  | e :: c => TMax (ltree_of_expr e) (ltree_of_chain c)
  end.

Lemma chain_of_ltree_level l : chain_of_ltree (ltree_of_level l) = Some [(l, 0)].
Proof.
  unfold ltree_of_level. destruct (leaf_name l) eqn:e.
  - cbn. unfold chain_param. now rewrite (level_leaf_name _ _ e).
  - destruct l; try discriminate. reflexivity.
Qed.

Lemma chain_of_ltree_expr e : chain_of_ltree (ltree_of_expr e) = Some [e].
Proof.
  destruct e as [l k]. unfold ltree_of_expr. cbn [fst snd].
  induction k as [|k ih]; [apply chain_of_ltree_level|]. cbn. now rewrite ih.
Qed.

Lemma chain_of_ltree_chain c : c <> [] -> chain_of_ltree (ltree_of_chain c) = Some c.
Proof.
  intros hne. induction c as [|e c ih]; [contradiction|].
  destruct c as [|e' c]; [apply chain_of_ltree_expr|].
  change (chain_max (chain_of_ltree (ltree_of_expr e)) (chain_of_ltree (ltree_of_chain (e' :: c))) =
          Some (e :: e' :: c)).
  rewrite chain_of_ltree_expr, ih by discriminate. reflexivity.
Qed.

Lemma ltree_of_chain_zero c : ltree_of_chain c = TZero -> c = [] \/ c = [(Level.lzero, 0)].
Proof.
  destruct c as [|[l k] [|e c]]; cbn; [now left| |discriminate].
  destruct k; [|discriminate]. unfold ltree_of_level. cbn.
  destruct l; cbn; try discriminate. now right.
Qed.

(** *** Universes *)

Definition chain_of_universe (u : Universe.t) : lchain := LevelExprSet.elements (Universe.t_set u).

(** [MSetList.MakeWithLeibniz] and the boolean nonemptiness proof make
    the read-back Leibniz equal. *)
Definition universe_of_list (l : list LevelExpr.t) : option Universe.t :=
  match l with
  | [] => None
  | e :: es => Some (Universe.add_list es (Universe.singleton e))
  end.

Definition universe_of_chain : lchain -> option Universe.t := universe_of_list.

Lemma chain_of_universe_nonempty u : chain_of_universe u <> [].
Proof.
  unfold chain_of_universe. intros he. pose proof (Universe.t_ne u) as hne.
  assert (LevelExprSet.Empty (Universe.t_set u)) as hempty.
  { intros x hx. apply Universe.In_elements in hx. rewrite he in hx. destruct hx. }
  apply LevelExprSet.is_empty_spec in hempty. congruence.
Qed.

Theorem universe_chain_roundtrip u : universe_of_chain (chain_of_universe u) = Some u.
Proof.
  unfold universe_of_chain, universe_of_list.
  pose proof (chain_of_universe_nonempty u) as hne. unfold chain_of_universe in *.
  destruct (LevelExprSet.elements (Universe.t_set u)) as [|e es] eqn:he; [contradiction|].
  f_equal. apply Universe.equal_exprsets. intros x.
  rewrite Universe.add_list_spec, Universe.singleton_spec, Universe.In_elements, he.
  cbn. intuition.
Qed.

Definition ltree_of_universe (u : Universe.t) : ltree := ltree_of_chain (chain_of_universe u).

Definition universe_of_ltree (t : ltree) : option Universe.t :=
  match chain_of_ltree t with
  | Some c => universe_of_chain c
  | None => None
  end.

Theorem universe_ltree_roundtrip u : universe_of_ltree (ltree_of_universe u) = Some u.
Proof.
  unfold universe_of_ltree, ltree_of_universe.
  rewrite chain_of_ltree_chain by apply chain_of_universe_nonempty.
  apply universe_chain_roundtrip.
Qed.

(** By id. *)
Definition universe_step (chain_of : N -> option lchain) (l : N) : option Universe.t :=
  match chain_of l with
  | Some c => universe_of_chain c
  | None => None
  end.

(** A level of a context set is a leaf without [succ]. *)
Definition level_of_chain (c : lchain) : option Level.t :=
  match c with
  | [(l, 0)] => Some l
  | _ => None
  end.

Lemma level_of_ltree_level l :
  match chain_of_ltree (ltree_of_level l) with Some c => level_of_chain c | None => None end = Some l.
Proof. now rewrite chain_of_ltree_level. Qed.

(** *** Sorts *)

(** [sSProp] is [sort 0], i.e. no leaf; [sType u] is shifted by one
    [succ]; [sProp] is not a Lean sort. *)
Definition sort_leaves (s : Sort.t) : option lchain :=
  match s with
  | Sort.sSProp => Some []
  | Sort.sProp => None
  | Sort.sType u => Some (chain_succ (chain_of_universe u))
  end.

(** Removes one [succ] from every leaf. *)
Fixpoint chain_pred (c : lchain) : option lchain :=
  match c with
  | [] => Some []
  | (l, S k) :: c =>
    match chain_pred c with
    | Some c => Some ((l, k) :: c)
    | None => None
    end
  | (_, 0) :: _ => None
  end.

Definition sort_of_leaves (c : lchain) : option Sort.t :=
  match c with
  | [] => Some Sort.sSProp
  | _ =>
    match chain_pred c with
    | Some c => option_map Sort.sType (universe_of_chain c)
    | None => None
    end
  end.

Lemma chain_pred_succ c : chain_pred (chain_succ c) = Some c.
Proof. unfold chain_succ. induction c as [|[l k] c ih]; [reflexivity|]. cbn. now rewrite ih. Qed.

Theorem sort_leaves_roundtrip s :
  s <> Sort.sProp -> exists ls, sort_leaves s = Some ls /\ sort_of_leaves ls = Some s.
Proof.
  intros hs. destruct s as [| |u]; [now eexists|contradiction|].
  eexists. split; [reflexivity|]. pose proof (chain_of_universe_nonempty u) as hne.
  unfold sort_of_leaves. rewrite chain_pred_succ, universe_chain_roundtrip.
  destruct (chain_of_universe u); [contradiction|reflexivity].
Qed.

Definition ltree_of_sort (s : Sort.t) : option ltree := option_map ltree_of_chain (sort_leaves s).

Definition sort_of_ltree (t : ltree) : option Sort.t :=
  match t with
  | TZero => Some Sort.sSProp
  | t =>
    match chain_of_ltree t with
    | Some c => sort_of_leaves c
    | None => None
    end
  end.

Lemma sort_of_ltree_nonzero t :
  t <> TZero -> sort_of_ltree t = match chain_of_ltree t with Some c => sort_of_leaves c | None => None end.
Proof. destruct t; [contradiction|reflexivity..]. Qed.

Theorem sort_ltree_roundtrip s :
  s <> Sort.sProp -> exists t, ltree_of_sort s = Some t /\ sort_of_ltree t = Some s.
Proof.
  intros hs. destruct (sort_leaves_roundtrip s hs) as (ls & e & hr).
  unfold ltree_of_sort. rewrite e. cbn. eexists. split; [reflexivity|].
  destruct ls as [|l ls].
  - destruct s as [| |u]; [reflexivity|contradiction|]. cbn in e. injection e as e.
    exfalso. apply (chain_of_universe_nonempty u). now destruct (chain_of_universe u).
  - assert (ltree_of_chain (l :: ls) <> TZero) as hz.
    { intros hz. apply ltree_of_chain_zero in hz as [hz|hz]; [discriminate|].
      inversion hz; subst. cbn in hr. discriminate. }
    rewrite (sort_of_ltree_nonzero _ hz), chain_of_ltree_chain by discriminate. exact hr.
Qed.

(** By id: id [0] is [sort 0]; [chain_of] as for [chain_step]. *)
Definition sort_step (chain_of : N -> option lchain) (l : N) : option Sort.t :=
  if N.eqb l 0 then Some Sort.sSProp
  else
    match chain_of l with
    | Some c => sort_of_leaves c
    | None => None
    end.

Lemma sort_step_tree chain_of l t :
  (l = 0%N <-> t = TZero) -> chain_of l = chain_of_ltree t -> sort_step chain_of l = sort_of_ltree t.
Proof.
  intros hz e. unfold sort_step. destruct (N.eqb_spec l 0) as [h0|h0].
  - now rewrite (proj1 hz h0).
  - rewrite e. destruct t; [now exfalso; apply h0, hz|..]; reflexivity.
Qed.

(** *** Level lines *)

Definition c_pair2 : ljcodec (N * N) :=
  c_lview (c_llist c_N) (fun p => [fst p; snd p])
    (fun l => match l with [a; b] => Some (a, b) | _ => None end)
    (fun p => match p with (a, b) => eq_refl end).

Definition c_level_succ_line : ljcodec (N * N) :=
  c_object_exact (c_lfpair (c_field "il" c_N) (c_field "succ" c_N) eq_refl).
Definition c_level_max_line : ljcodec (N * (N * N)) :=
  c_object_exact (c_lfpair (c_field "il" c_N) (c_field "max" c_pair2) eq_refl).
Definition c_level_imax_line : ljcodec (N * (N * N)) :=
  c_object_exact (c_lfpair (c_field "il" c_N) (c_field "imax" c_pair2) eq_refl).
Definition c_level_param_line : ljcodec (N * N) :=
  c_object_exact (c_lfpair (c_field "il" c_N) (c_field "param" c_N) eq_refl).

Definition level_view : Set := (N * N) + ((N * (N * N)) + ((N * (N * N)) + (N * N))).

Definition level_line_view (l : N * llevel) : level_view :=
  match l with
  | (i, LSucc a) => inl (i, a)
  | (i, LMax a b) => inr (inl (i, (a, b)))
  | (i, LIMax a b) => inr (inr (inl (i, (a, b))))
  | (i, LParam n) => inr (inr (inr (i, n)))
  end.

Definition level_line_of_view (v : level_view) : option (N * llevel) :=
  match v with
  | inl (i, a) => Some (i, LSucc a)
  | inr (inl (i, (a, b))) => Some (i, LMax a b)
  | inr (inr (inl (i, (a, b)))) => Some (i, LIMax a b)
  | inr (inr (inr (i, n))) => Some (i, LParam n)
  end.

Definition c_level_view : ljcodec level_view :=
  c_lalt c_level_succ_line
    (c_lalt c_level_max_line
      (c_lalt c_level_imax_line c_level_param_line (fun b => eq_refl))
      (fun b => match b with inl _ | inr _ => eq_refl end))
    (fun b => match b with inl _ | inr (inl _) | inr (inr _) => eq_refl end).

(** [{"il":i,"succ":l}], [{"il":i,"max":[a,b]}], [{"il":i,"imax":[a,b]}],
    [{"il":i,"param":n}]. *)
Definition c_level_line : ljcodec (N * llevel) :=
  c_lview c_level_view level_line_view level_line_of_view
    (fun l => match l with (i, LSucc _) | (i, LMax _ _) | (i, LIMax _ _) | (i, LParam _) => eq_refl end).

(** ** Enumerations *)

(** The constructor named [s] in a table of names. *)
Fixpoint enum_lookup {A} (tbl : list (string * A)) (s : string) : option A :=
  match tbl with
  | [] => None
  | (k, a) :: tbl => if String.eqb s k then Some a else enum_lookup tbl s
  end.

Definition relevance_string (r : relevance) : string :=
  match r with Relevant => "relevant" | Irrelevant => "irrelevant" end.
Definition c_relevance : ljcodec relevance :=
  c_enum relevance_string (enum_lookup [("relevant", Relevant); ("irrelevant", Irrelevant)])
    (fun r => match r with Relevant | Irrelevant => eq_refl end).

Definition is_relevant (r : relevance) : bool := match r with Relevant => true | Irrelevant => false end.

(** The key ["relevance"], printed only for [Irrelevant] (lean4export
    omits it for the shared binders). *)
Definition f_relevance : lfcodec relevance :=
  c_lofield "relevance" c_relevance is_relevant Relevant
    (fun r => match r with Relevant => fun _ => eq_refl | Irrelevant => fun e => False_ind _ (diff_false_true e) end).

(** The kind of a quotient primitive ([cst_quot]); the key ["quot"] of a
    constant, printed only when the constant is a quotient primitive. *)
Definition quot_kind_string (k : quot_kind) : string :=
  match k with QuotType => "type" | QuotMk => "mk" | QuotLift => "lift" | QuotInd => "ind" end.
Definition c_quot_kind : ljcodec quot_kind :=
  c_enum quot_kind_string
    (enum_lookup [("type", QuotType); ("mk", QuotMk); ("lift", QuotLift); ("ind", QuotInd)])
    (fun k => match k with QuotType | QuotMk | QuotLift | QuotInd => eq_refl end).

Definition is_none {A} (o : option A) : bool := match o with None => true | Some _ => false end.

Definition f_quot : lfcodec (option quot_kind) :=
  c_lofield "quot" (c_loption c_quot_kind (fun _ => eq_refl)) is_none None
    (fun o => match o with None => fun _ => eq_refl | Some _ => fun e => False_ind _ (diff_false_true e) end).

Definition cast_kind_string (c : cast_kind) : string :=
  match c with Cast => "cast" | VmCast => "vmcast" | NativeCast => "nativecast" end.
Definition c_cast_kind : ljcodec cast_kind :=
  c_enum cast_kind_string (enum_lookup [("cast", Cast); ("vmcast", VmCast); ("nativecast", NativeCast)])
    (fun c => match c with Cast | VmCast | NativeCast => eq_refl end).

Definition finite_string (f : recursivity_kind) : string :=
  match f with Finite => "finite" | CoFinite => "cofinite" | BiFinite => "bifinite" end.
Definition c_finite : ljcodec recursivity_kind :=
  c_enum finite_string (enum_lookup [("finite", Finite); ("cofinite", CoFinite); ("bifinite", BiFinite)])
    (fun f => match f with Finite | CoFinite | BiFinite => eq_refl end).

Definition kelim_string (k : allowed_eliminations) : string :=
  match k with IntoSProp => "sprop" | IntoProp => "prop" | IntoAny => "any" end.
Definition c_kelim : ljcodec allowed_eliminations :=
  c_enum kelim_string (enum_lookup [("sprop", IntoSProp); ("prop", IntoProp); ("any", IntoAny)])
    (fun k => match k with IntoSProp | IntoProp | IntoAny => eq_refl end).

Definition ctype_string (c : ConstraintType.t) : string :=
  match c with ConstraintType.Le => "le" | ConstraintType.Eq => "eq" end.
Definition c_ctype : ljcodec ConstraintType.t :=
  c_enum ctype_string (enum_lookup [("le", ConstraintType.Le); ("eq", ConstraintType.Eq)])
    (fun c => match c with ConstraintType.Le | ConstraintType.Eq => eq_refl end).

Definition variance_string (v : Variance.t) : string :=
  match v with
  | Variance.Irrelevant => "irrelevant"
  | Variance.Covariant => "covariant"
  | Variance.Invariant => "invariant"
  end.
Definition c_variance : ljcodec Variance.t :=
  c_enum variance_string
    (enum_lookup [("irrelevant", Variance.Irrelevant); ("covariant", Variance.Covariant);
                  ("invariant", Variance.Invariant)])
    (fun v => match v with Variance.Irrelevant | Variance.Covariant | Variance.Invariant => eq_refl end).

(** [null] or an array. *)
Definition c_ovariance : ljcodec (option (list Variance.t)) := c_loption (c_llist c_variance) (fun _ => eq_refl).

(** Lean's binder infos and [letE]'s [nondep] flag mean nothing to Rocq:
    any of them is accepted and dropped, and the printer writes
    ["default"] and [false]. *)
Definition c_binder_info : ljcodec unit :=
  c_enum (fun _ => "default")
    (enum_lookup [("default", tt); ("implicit", tt); ("strictImplicit", tt); ("instImplicit", tt)])
    (fun u => match u with tt => eq_refl end).

Definition c_nondep : ljcodec unit :=
  c_lview c_bool (fun _ => false) (fun _ => Some tt) (fun u => match u with tt => eq_refl end).

(** ** Codecs with references

    The codecs below print references (name ids, level ids) with a codec
    [cN], [cU], [cL] or [cK] whose relation says what the parser resolves
    the reference to (e.g. through the table of [ExportJsonTerm]). *)

(** *** Binder annotations: the keys ["name"] and ["relevance"] *)

Definition aname_rel {BN} (RN : BN -> name -> Prop) (b : BN * relevance) (a : aname) : Prop :=
  RN (fst b) (binder_name a) /\ snd b = binder_relevance a.

Definition f_aname {BN} {RN : BN -> name -> Prop} (cN : jcodec RN) : fcodec (aname_rel RN) :=
  c_fweaken
    (c_fiso (c_fpair (c_field "name" cN) f_relevance eq_refl) (fun b => b)
       (fun a => (binder_name a, binder_relevance a))
       (fun p => {| binder_name := fst p; binder_relevance := snd p |})
       (fun a => match a with mkBindAnn _ _ => eq_refl end))
    (fun b a h => h).

Definition c_aname {BN} {RN : BN -> name -> Prop} (cN : jcodec RN) : jcodec (aname_rel RN) :=
  c_object (f_aname cN).

(** *** Constraints: [{"l":a,"r":b,"type":"le"|"eq"}] *)

Definition cstr_tuple {U} (c : U * ConstraintType.t * U) : U * (U * ConstraintType.t) :=
  (fst (fst c), (snd c, snd (fst c))).

Definition cstr_rel {BU} (RU : BU -> Universe.t -> Prop) (b : BU * ConstraintType.t * BU)
  (a : UnivConstraint.t) : Prop :=
  prod_rel RU (prod_rel RU eq) (cstr_tuple b) (cstr_tuple a).

Definition c_cstr {BU} {RU : BU -> Universe.t -> Prop} (cU : jcodec RU) : jcodec (cstr_rel RU) :=
  c_object
    (c_fiso (c_fpair (c_field "l" cU) (c_fpair (c_field "r" cU) (c_field "type" c_ctype) eq_refl) eq_refl)
       cstr_tuple cstr_tuple (fun t => (fst t, snd (snd t), fst (snd t)))
       (fun c => match c with ((_, _), _) => eq_refl end)).

(** *** AVL sets, up to [Equal] *)

Definition canon_cstrs (cs : UnivConstraintSet.t) : UnivConstraintSet.t :=
  UnivConstraintSetProp.of_list (UnivConstraintSet.elements cs).

Definition canon_levels (ls : LevelSet.t) : LevelSet.t :=
  LevelSetProp.of_list (LevelSet.elements ls).

Lemma canon_cstrs_equal cs : UnivConstraintSet.Equal cs (canon_cstrs cs).
Proof. symmetry. apply UnivConstraintSetProp.of_list_3. Qed.

Lemma canon_levels_equal ls : LevelSet.Equal ls (canon_levels ls).
Proof. symmetry. apply LevelSetProp.of_list_3. Qed.

Definition canon_univdecl (d : universes_decl) : universes_decl :=
  match d with
  | Monomorphic_ctx => Monomorphic_ctx
  | Polymorphic_ctx (names, cs) => Polymorphic_ctx (names, canon_cstrs cs)
  end.

Definition canon_contextset (cs : ContextSet.t) : ContextSet.t :=
  (canon_levels (fst cs), canon_cstrs (snd cs)).

(** *** Context sets: [{"cstrs":[..],"levels":[..]}]

    The payload of the [univs] header line; levels are printed with [cL]
    (level ids of leaves, see [level_of_chain]). *)
Definition ctxset_rel {BL BC} (RL : BL -> Level.t -> Prop) (RC : BC -> UnivConstraint.t -> Prop)
  (b : list BL * list BC) (a : ContextSet.t) : Prop :=
  exists ls cs, Forall2 RL (fst b) ls /\ Forall2 RC (snd b) cs /\
    a = (LevelSetProp.of_list ls, UnivConstraintSetProp.of_list cs).

Section ContextSet.
  Context {BL BC} {RL : BL -> Level.t -> Prop} {RC : BC -> UnivConstraint.t -> Prop}
    (cL : jcodec RL) (cC : jcodec RC).

  Definition f_ctxset := c_fpair (c_field "cstrs" (c_list cC)) (c_field "levels" (c_list cL)) eq_refl.

  Definition ctxset_of_lists (p : list UnivConstraint.t * list Level.t) : option ContextSet.t :=
    Some (LevelSetProp.of_list (snd p), UnivConstraintSetProp.of_list (fst p)).

  Lemma c_ctxset_rel b a :
    ctxset_rel RL RC b a ->
    exists a0, prod_rel (Forall2 RC) (Forall2 RL) (snd b, fst b) a0 /\ ctxset_of_lists a0 = Some a.
  Proof. intros (ls & cs & hl & hc & ->). exists (cs, ls). split; [split; assumption|reflexivity]. Qed.

  Definition c_ctxset : jcodec (ctxset_rel RL RC) :=
    c_weaken (c_view (c_object f_ctxset) (fun b => (snd b, fst b)) ctxset_of_lists) c_ctxset_rel.

  (** [{"univs":{..}}]. *)
  Definition c_univs_line : jcodec (ctxset_rel RL RC) := c_tagged "univs" c_ctxset.
End ContextSet.

Lemma ctxset_rel_canon {BL BC} (RL : BL -> Level.t -> Prop) (RC : BC -> UnivConstraint.t -> Prop) bls bcs cs :
  Forall2 RL bls (LevelSet.elements (fst cs)) -> Forall2 RC bcs (UnivConstraintSet.elements (snd cs)) ->
  ctxset_rel RL RC (bls, bcs) (canon_contextset cs).
Proof. intros hl hc. eexists _, _. split; [exact hl|]. split; [exact hc|reflexivity]. Qed.

(** *** Universe declarations: ["mono"] or [{"poly":{"cstrs":[..],"names":[..]}}]

    The names are printed with [cN] (name ids of binder names). *)
Definition udecl_rel {BN BC} (RN : BN -> name -> Prop) (RC : BC -> UnivConstraint.t -> Prop)
  (b : option (list BN * list BC)) (a : universes_decl) : Prop :=
  match b, a with
  | None, Monomorphic_ctx => True
  | Some b, Polymorphic_ctx (names, cs) =>
    Forall2 RN (fst b) names /\ exists cl, Forall2 RC (snd b) cl /\ cs = UnivConstraintSetProp.of_list cl
  | _, _ => False
  end.

Definition c_mono : ljcodec unit :=
  c_enum (fun _ => "mono") (enum_lookup [("mono", tt)]) (fun u => match u with tt => eq_refl end).

Section UnivDecl.
  Context {BN BC} {RN : BN -> name -> Prop} {RC : BC -> UnivConstraint.t -> Prop}
    (cN : jcodec RN) (cC : jcodec RC).

  Definition c_poly := c_tagged "poly" (c_object (c_fpair (c_field "cstrs" (c_list cC)) (c_field "names" (c_list cN)) eq_refl)).

  Definition udecl_view (b : option (list BN * list BC)) : unit + (list BC * list BN) :=
    match b with
    | None => inl tt
    | Some (bn, bc) => inr (bc, bn)
    end.

  Definition udecl_of_view (v : unit + (list UnivConstraint.t * list name)) : option universes_decl :=
    match v with
    | inl _ => Some Monomorphic_ctx
    | inr (cl, names) => Some (Polymorphic_ctx (names, UnivConstraintSetProp.of_list cl))
    end.

  Lemma c_univdecl_rel b a :
    udecl_rel RN RC b a ->
    exists a0, sum_rel eq (prod_rel (Forall2 RC) (Forall2 RN)) (udecl_view b) a0 /\ udecl_of_view a0 = Some a.
  Proof.
    destruct b as [[bn bc]|], a as [|[names cs]]; cbn; try contradiction.
    - intros [hn (cl & hc & ->)]. exists (inr (cl, names)). split; [split; assumption|reflexivity].
    - intros _. exists (inl tt). split; reflexivity.
  Qed.

  Definition c_univdecl : jcodec (udecl_rel RN RC) :=
    c_weaken (c_view (c_alt c_mono c_poly (fun b => eq_refl)) udecl_view udecl_of_view) c_univdecl_rel.
End UnivDecl.

Lemma udecl_rel_canon {BN BC} (RN : BN -> name -> Prop) (RC : BC -> UnivConstraint.t -> Prop) d b :
  match d, b with
  | Monomorphic_ctx, None => True
  | Polymorphic_ctx (names, cs), Some (bn, bc) =>
    Forall2 RN bn names /\ Forall2 RC bc (UnivConstraintSet.elements cs)
  | _, _ => False
  end ->
  udecl_rel RN RC b (canon_univdecl d).
Proof.
  destruct d as [|[names cs]], b as [[bn bc]|]; cbn; try contradiction; [now intros|].
  intros [hn hc]. split; [exact hn|]. now exists (UnivConstraintSet.elements cs).
Qed.

(** *** Retroknowledge: [{"array":n|null,"eq":n|null,"float":n|null,"int":n|null,"quot":n|null,"quotMk":n|null,"string":n|null}]

    The kernames are printed with [cK] (name ids), which must not print
    [null].  The keys are in sorted order: [array], [eq] (the equality
    type of the quotient schema), [float], [int], [quot], [quotMk] (the
    quotient type and its constructor), [string]. *)
Definition retro_tuple (r : Retroknowledge.t) :=
  (Retroknowledge.retro_array r, (Retroknowledge.retro_eq r, (Retroknowledge.retro_float64 r,
   (Retroknowledge.retro_int63 r, (Retroknowledge.retro_quot r, (Retroknowledge.retro_quot_mk r,
   Retroknowledge.retro_string r)))))).

Definition retro_tuple_ty (BK : Type) : Type :=
  option BK * (option BK * (option BK * (option BK * (option BK * (option BK * option BK))))).

Definition retro_rel {BK} (RK : BK -> kername -> Prop)
  (b : retro_tuple_ty BK) (a : Retroknowledge.t) : Prop :=
  prod_rel (option_rel RK) (prod_rel (option_rel RK) (prod_rel (option_rel RK) (prod_rel (option_rel RK)
    (prod_rel (option_rel RK) (prod_rel (option_rel RK) (option_rel RK))))))
    b (retro_tuple a).

Section Retro.
  Context {BK} {RK : BK -> kername -> Prop} (cK : jcodec RK) (hK : forall b, is_null (jenc cK b) = false).

  Definition c_retro : jcodec (retro_rel RK) :=
    let cO := c_option cK hK in
    c_object
      (c_fiso (c_fpair (c_field "array" cO)
                 (c_fpair (c_field "eq" cO)
                    (c_fpair (c_field "float" cO)
                       (c_fpair (c_field "int" cO)
                          (c_fpair (c_field "quot" cO)
                             (c_fpair (c_field "quotMk" cO) (c_field "string" cO) eq_refl)
                             eq_refl) eq_refl) eq_refl) eq_refl) eq_refl)
         (fun b => b) retro_tuple
         (fun t => {| Retroknowledge.retro_array := fst t; Retroknowledge.retro_eq := fst (snd t);
                      Retroknowledge.retro_float64 := fst (snd (snd t));
                      Retroknowledge.retro_int63 := fst (snd (snd (snd t)));
                      Retroknowledge.retro_quot := fst (snd (snd (snd (snd t))));
                      Retroknowledge.retro_quot_mk := fst (snd (snd (snd (snd (snd t)))));
                      Retroknowledge.retro_string := snd (snd (snd (snd (snd (snd t))))) |})
         (fun r => match r with Retroknowledge.mk_retroknowledge _ _ _ _ _ _ _ => eq_refl end)).

  (** [{"retro":{..}}]. *)
  Definition c_retro_line : jcodec (retro_rel RK) := c_tagged "retro" c_retro.
End Retro.

(** ** Examples *)

Module Examples.
  Definition parse (s : string) : option json := option_map fst (parse_json s).
  Definition print (j : json) : string := print_json j "".

  (** Kernames. *)
  Example kn_bound :
    encode_kn (MPdot (MPbound ["M"] "X" 3) "N", "c") = [LStr "M"; LStr "X"; LNum 4; LStr "N"; LStr "c"] /\
    decode_kn (encode_kn (MPdot (MPbound ["M"] "X" 3) "N", "c")) = Some (MPdot (MPbound ["M"] "X" 3) "N", "c").
  Proof. split; reflexivity. Qed.

  Example kn_file :
    encode_kn (MPfile ["Datatypes"; "Init"; "Corelib"], "7") =
      [LStr "Corelib"; LStr "Init"; LStr "Datatypes"; LNum 0; LStr "7"] /\
    decode_kn (encode_kn (MPfile ["Datatypes"; "Init"; "Corelib"], "7")) =
      Some (MPfile ["Datatypes"; "Init"; "Corelib"], "7").
  Proof. split; reflexivity. Qed.

  (** Exactly one [num], and something after it. *)
  Example kn_bad :
    (decode_kn [LStr "a"; LStr "b"], decode_kn [LStr "a"; LNum 0; LNum 1; LStr "b"],
     decode_kn [LStr "a"; LNum 0], decode_kn [LNum 1; LStr "b"]) = (None, None, None, None).
  Proof. reflexivity. Qed.

  (** Name lines. *)
  Example name_lines :
    (print (jenc c_name_line (1%N, (0%N, LStr "Corelib"))),
     print (jenc c_name_line (4%N, (3%N, LNum 0)))) =
    ("{""in"":1,""str"":{""pre"":0,""str"":""Corelib""}}", "{""in"":4,""num"":{""i"":0,""pre"":3}}").
  Proof. vm_compute. reflexivity. Qed.

  (** The top-level key set is exact; inside, order and unknown keys do
      not matter. *)
  Example name_lines_parse :
    (option_map (jdec c_name_line) (parse "{""str"":{""x"":[],""str"":""a"",""pre"":2},""in"":3}"),
     option_map (jdec c_name_line) (parse "{""in"":3,""str"":{""pre"":2,""str"":""a""},""il"":1}"),
     option_map (jdec c_name_line) (parse "{""in"":3,""in"":3,""str"":{""pre"":2,""str"":""a""}}"),
     option_map (jdec c_name_line)
       (parse "{""in"":3,""num"":{""i"":0,""pre"":2},""str"":{""pre"":2,""str"":""a""}}")) =
    (Some (Some (3%N, (2%N, LStr "a"))), Some None, Some None, Some None).
  Proof. vm_compute. reflexivity. Qed.

  (** Level lines. *)
  Example level_lines :
    (print (jenc c_level_line (2%N, LSucc 0)), print (jenc c_level_line (3%N, LMax 1 2)),
     print (jenc c_level_line (4%N, LIMax 1 2)), print (jenc c_level_line (5%N, LParam 7))) =
    ("{""il"":2,""succ"":0}", "{""il"":3,""max"":[1,2]}", "{""il"":4,""imax"":[1,2]}",
     "{""il"":5,""param"":7}").
  Proof. vm_compute. reflexivity. Qed.

  Example level_lines_parse :
    (option_map (jdec c_level_line) (parse "{""max"":[1,2],""il"":3}"),
     option_map (jdec c_level_line) (parse "{""il"":3,""max"":[1,2,3]}"),
     option_map (jdec c_level_line) (parse "{""il"":3,""succ"":1,""param"":2}")) =
    (Some (Some (3%N, LMax 1 2)), Some None, Some None).
  Proof. vm_compute. reflexivity. Qed.

  (** Sorts: [SProp] is [sort 0], [Set] is [sort (succ 0)], [sProp] has
      no Lean sort, and a leaf without [succ] or an [imax] is refused. *)
  Example sorts :
    (ltree_of_sort Sort.sSProp, ltree_of_sort Sort.type0, ltree_of_sort Sort.sProp,
     sort_of_ltree TZero, sort_of_ltree (TSucc TZero),
     sort_of_ltree (TParam [LStr "u"]), sort_of_ltree (TMax (TSucc TZero) TZero),
     sort_of_ltree (TIMax (TSucc TZero) (TSucc TZero)), sort_of_ltree (TSucc (TParam [LStr "a"; LStr "b"]))) =
    (Some TZero, Some (TSucc TZero), None, Some Sort.sSProp, Some Sort.type0, None, None, None, None).
  Proof. vm_compute. reflexivity. Qed.

  (** [max(u+1, Set)] as a sort. *)
  Definition u1_set : Universe.t :=
    match universe_of_list [(Level.level "u", 1); (Level.lzero, 0)] with
    | Some u => u
    | None => Universe.make LevelExpr.set
    end.

  (** The universe read back is Leibniz equal ([sort_ltree_roundtrip]);
      [vm_compute] would also compare the proofs inside, so the examples
      look at its elements. *)
  Definition sort_elements (s : option Sort.t) : option lchain :=
    match s with
    | Some (Sort.sType u) => Some (chain_of_universe u)
    | _ => None
    end.

  Example sort_max :
    ltree_of_sort (Sort.sType u1_set) =
      Some (TMax (TSucc TZero) (TSucc (TSucc (TParam [LStr "u"])))) /\
    sort_elements (sort_of_ltree (TMax (TSucc TZero) (TSucc (TSucc (TParam [LStr "u"]))))) =
      Some (chain_of_universe u1_set) /\
    (* the order of the leaves does not matter *)
    sort_elements (sort_of_ltree (TMax (TSucc (TSucc (TParam [LStr "u"]))) (TSucc TZero))) =
      Some (chain_of_universe u1_set).
  Proof. vm_compute. repeat split. Qed.

  (** De Bruijn universe variables are [num] names. *)
  Example lvar_leaf : ltree_of_level (Level.lvar 2) = TParam [LNum 2] /\ level_leaf [LNum 2] = Some (Level.lvar 2).
  Proof. split; reflexivity. Qed.

  (** Enumerations; [binderInfo] and [nondep] are lenient. *)
  Example enums :
    (print (jenc c_relevance Irrelevant), print (jenc c_cast_kind VmCast), print (jenc c_finite BiFinite),
     print (jenc c_kelim IntoProp), print (jenc c_ctype ConstraintType.Le), print (jenc c_ovariance None),
     print (jenc c_ovariance (Some [Variance.Covariant]))) =
    ("""irrelevant""", """vmcast""", """bifinite""", """prop""", """le""", "null", "[""covariant""]").
  Proof. vm_compute. reflexivity. Qed.

  Example lenient :
    (print (jenc c_binder_info tt), map (jdec c_binder_info)
       [JStr "default"; JStr "implicit"; JStr "strictImplicit"; JStr "instImplicit"; JStr "explicit"],
     print (jenc c_nondep tt), map (jdec c_nondep) [JBool false; JBool true; JNull]) =
    ("""default""", [Some tt; Some tt; Some tt; Some tt; None], "false", [Some tt; Some tt; None]).
  Proof. vm_compute. reflexivity. Qed.

  (** References for the examples: ids printed as numbers and read from
      small tables. *)
  Definition ref {A} (lookup : N -> option A) := c_view c_N (fun i : N => i) lookup.
  Definition names_tb (i : N) : option name := if N.eqb i 0 then Some nAnon else Some (nNamed "u").
  Definition univs_tb (i : N) : option Universe.t := Some (Universe.make LevelExpr.set).
  Definition levels_tb (i : N) : option Level.t := Some (Level.level "u").
  Definition kns_tb (i : N) : option kername := Some (MPfile ["Prim"], "int").

  Example aname :
    (print (jenc (c_aname (ref names_tb)) (3%N, Relevant)),
     print (jenc (c_aname (ref names_tb)) (0%N, Irrelevant)),
     option_map (jdec (c_aname (ref names_tb))) (parse "{""relevance"":""irrelevant"",""name"":3}")) =
    ("{""name"":3}", "{""name"":0,""relevance"":""irrelevant""}",
     Some (Some {| binder_name := nNamed "u"; binder_relevance := Irrelevant |})).
  Proof. vm_compute. reflexivity. Qed.

  Example univdecl :
    (print (jenc (c_univdecl (ref names_tb) (c_cstr (ref univs_tb))) None),
     print (jenc (c_univdecl (ref names_tb) (c_cstr (ref univs_tb)))
              (Some ([1%N; 2%N], [(1%N, ConstraintType.Le, 2%N)])))) =
    ("""mono""", "{""poly"":{""cstrs"":[{""l"":1,""r"":2,""type"":""le""}],""names"":[1,2]}}").
  Proof. vm_compute. reflexivity. Qed.

  Example univs_line :
    print (jenc (c_univs_line (ref levels_tb) (c_cstr (ref univs_tb))) ([1%N; 2%N], [(1%N, ConstraintType.Eq, 3%N)])) =
    "{""univs"":{""cstrs"":[{""l"":1,""r"":3,""type"":""eq""}],""levels"":[1,2]}}".
  Proof. vm_compute. reflexivity. Qed.

  Example retro_line :
    print (jenc (c_retro_line (ref kns_tb) (fun _ => eq_refl)) (None, (None, (None, (Some 5%N, (None, (None, None))))))) =
    "{""retro"":{""array"":null,""eq"":null,""float"":null,""int"":5,""quot"":null,""quotMk"":null,""string"":null}}".
  Proof. vm_compute. reflexivity. Qed.
End Examples.
