(* Distributed under the terms of the MIT license. *)
(** * Untrusted re-annotation of blocks and environments (milestone G7d-0)

    The fully annotated syntax records, on every [tProd], [tLambda], [tApp]
    and [tLetIn] node and on every context declaration, sorts and types that
    are functions of the rest of the node.  A translation that does not know
    them (for instance [PCUICNativeTypingData.annotate]) writes placeholders,
    and every check of the gate that reads an annotation then fails for a
    reason that says nothing about the declaration itself.

    [mvp_reannot_block] and [mvp_reannot_env] recompute those annotations by
    a syntax-directed pass with no conversion: the type of a variable is read
    in the context, the type of a constant or of an inductive node in the
    environment, the annotations of an application are the components of the
    type computed for its function when that type is syntactically a product,
    and so on.  Where nothing can be computed the input annotation is kept.

    The pass is UNTRUSTED PREPROCESSING.  It is not part of the gate and no
    theorem depends on it; the gate re-checks whatever it produces.  What is
    proved here is only that it changes nothing but annotations:
    [annot_erase], which overwrites exactly the annotation slots, is
    invariant ([mvp_reannot_tm_erase], [mvp_reannot_ctx_erase],
    [mvp_reannot_block_erase], [mvp_reannot_env_erase]).

    [mvp_annot_defects] counts the nodes of a term whose annotations disagree
    with what [mvp_type_of] reads on their components; it is the measure used
    by the tests (zero on a faithful block). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** ** Erasure of the annotation slots *)
Definition ae_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition ae_sort : sort := sProp.
Definition ae_term : term := tRel 0.

(** The slots: both sorts of a [tProd]; both sorts and the codomain of a
    [tLambda]; the sort and the result type of a [tLetIn]; the name, both
    sorts, the domain and the codomain of a [tApp].  Other nodes ([tCase],
    [tProj], [tFix], ..) are left alone, as the pass does not enter them. *)
Fixpoint annot_erase (t : term) : term :=
  match t with
  | tProd na _ _ A B => tProd na ae_sort ae_sort (annot_erase A) (annot_erase B)
  | tLambda na _ _ A _ b => tLambda na ae_sort ae_sort (annot_erase A) ae_term (annot_erase b)
  | tLetIn na _ b B t _ => tLetIn na ae_sort (annot_erase b) (annot_erase B) (annot_erase t) ae_term
  | tApp _ _ _ _ _ f a => tApp ae_name ae_sort ae_sort ae_term ae_term (annot_erase f) (annot_erase a)
  | tInd i u args => tInd i u (map annot_erase args)
  | tConstruct i c u args => tConstruct i c u (map annot_erase args)
  | tUp s s' A => tUp s s' (annot_erase A)
  | t => t
  end.

Definition annot_erase_decl (d : context_decl) : context_decl :=
  {| decl_name := d.(decl_name); decl_body := option_map annot_erase d.(decl_body);
     decl_type := annot_erase d.(decl_type); decl_sort := ae_sort |}.

Definition annot_erase_ctor (c : constructor_body) : constructor_body :=
  {| cstr_name := c.(cstr_name); cstr_args := map annot_erase_decl c.(cstr_args);
     cstr_indices := map annot_erase c.(cstr_indices); cstr_type := annot_erase c.(cstr_type);
     cstr_arity := c.(cstr_arity) |}.

Definition annot_erase_body (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := map annot_erase_decl b.(ind_indices);
     ind_sort := b.(ind_sort); ind_type := annot_erase b.(ind_type); ind_type_sort := ae_sort;
     ind_kelim := b.(ind_kelim); ind_ctors := map annot_erase_ctor b.(ind_ctors);
     ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}.

Definition annot_erase_block (md : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars); ind_npars_rec := md.(ind_npars_rec);
     ind_params := map annot_erase_decl md.(ind_params);
     ind_bodies := map annot_erase_body md.(ind_bodies);
     ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |}.

Definition annot_erase_gdecl (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl cb => ConstantDecl
    {| cst_type := annot_erase cb.(cst_type); cst_body := option_map annot_erase cb.(cst_body);
       cst_universes := cb.(cst_universes); cst_relevance := cb.(cst_relevance); cst_quot := cb.(cst_quot);
       cst_height := cb.(cst_height); cst_abbrev := cb.(cst_abbrev) |}
  | InductiveDecl md => InductiveDecl (annot_erase_block md)
  end.

Definition annot_erase_env (ds : global_declarations) : global_declarations :=
  map (fun d => (d.1, annot_erase_gdecl d.2)) ds.

(** ** The pass *)
Section Reannot.
Context (lk : kername -> option global_decl).

(** The type of a node as a function of the node: no recursion. *)
Definition mvp_type_of (Γ : context) (t : term) : option term :=
  match t with
  | tRel n => option_map (fun d => lift0 (S n) d.(decl_type)) (nth_error Γ n)
  | tSort s => Some (tSort (Sort.super s))
  | tUp _ s' _ => Some (tSort s')
  | tProd _ sA sB _ _ => Some (tSort (Sort.sort_of_product sA sB))
  | tLambda na sA sB A B _ => Some (tProd na sA sB A B)
  | tLetIn _ _ b _ _ T => Some (T {0 := b})
  | tApp _ _ _ _ B _ a => Some (B {0 := a})
  | tConst c u =>
    match lk c with
    | Some (ConstantDecl cb) => Some (subst_instance u cb.(cst_type))
    | _ => None
    end
  | tInd ind u _ =>
    match lk ind.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      option_map (fun idecl => tSort (subst_instance_sort u idecl.(ind_sort)))
        (nth_error mdecl.(ind_bodies) ind.(inductive_ind))
    | _ => None
    end
  | tConstruct ind c u args =>
    match lk ind.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl => option_map (fun cdecl => cstr_node_type ind mdecl cdecl u args) (nth_error idecl.(ind_ctors) c)
      | None => None
      end
    | _ => None
    end
  | _ => None
  end.

(** The sort read on a computed type, the given one otherwise. *)
Definition ra_sort (T : option term) (s : sort) : sort :=
  match T with Some (tSort s') => s' | _ => s end.

(** [mvp_reannot_tm Γ t] is the re-annotated term and its type, when one is
    computed.  Structural recursion, no fuel. *)
Fixpoint mvp_reannot_tm (Γ : context) (t : term) {struct t} : term × option term :=
  match t with
  | tProd na sA sB A B =>
    let rA := mvp_reannot_tm Γ A in
    let sA' := ra_sort rA.2 sA in
    let rB := mvp_reannot_tm (Γ ,, vass na sA' rA.1) B in
    let sB' := ra_sort rB.2 sB in
    (tProd na sA' sB' rA.1 rB.1, Some (tSort (Sort.sort_of_product sA' sB')))
  | tLambda na sA sB A B b =>
    let rA := mvp_reannot_tm Γ A in
    let sA' := ra_sort rA.2 sA in
    let Γ' := Γ ,, vass na sA' rA.1 in
    let rb := mvp_reannot_tm Γ' b in
    let B' := match rb.2 with Some T => T | None => B end in
    let sB' := ra_sort (mvp_type_of Γ' B') sB in
    (tLambda na sA' sB' rA.1 B' rb.1, Some (tProd na sA' sB' rA.1 B'))
  | tLetIn na sB b B t T =>
    let rb := mvp_reannot_tm Γ b in
    let rB := mvp_reannot_tm Γ B in
    let sB' := ra_sort rB.2 sB in
    let rt := mvp_reannot_tm (Γ ,, vdef na sB' rb.1 rB.1) t in
    let T' := match rt.2 with Some T0 => T0 | None => T end in
    (tLetIn na sB' rb.1 rB.1 rt.1 T', Some (T' {0 := rb.1}))
  | tApp na sA sB A B f a =>
    let rf := mvp_reannot_tm Γ f in
    let ra := mvp_reannot_tm Γ a in
    match rf.2 with
    | Some (tProd na' sA' sB' A' B') => (tApp na' sA' sB' A' B' rf.1 ra.1, Some (B' {0 := ra.1}))
    | _ => (tApp na sA sB A B rf.1 ra.1, Some (B {0 := ra.1}))
    end
  | tInd ind u args =>
    let t' := tInd ind u (map (fun a => (mvp_reannot_tm Γ a).1) args) in (t', mvp_type_of Γ t')
  | tConstruct ind c u args =>
    let t' := tConstruct ind c u (map (fun a => (mvp_reannot_tm Γ a).1) args) in (t', mvp_type_of Γ t')
  | tUp s s' A => (tUp s s' (mvp_reannot_tm Γ A).1, Some (tSort s'))
  | t => (t, mvp_type_of Γ t)
  end.

Definition mvp_reannot_decl (Γ : context) (d : context_decl) : context_decl :=
  let r := mvp_reannot_tm Γ d.(decl_type) in
  {| decl_name := d.(decl_name);
     decl_body := option_map (fun b => (mvp_reannot_tm Γ b).1) d.(decl_body);
     decl_type := r.1; decl_sort := ra_sort r.2 d.(decl_sort) |}.

(** A telescope [Δ] over [Γ] (innermost declaration first). *)
Fixpoint mvp_reannot_ctx (Γ : context) (Δ : context) {struct Δ} : context :=
  match Δ with
  | [] => []
  | d :: Δ' => let Δ'' := mvp_reannot_ctx Γ Δ' in mvp_reannot_decl (Γ ,,, Δ'') d :: Δ''
  end.

(** The arity part of a body: indices over the parameters, the closed type. *)
Definition mvp_reannot_arity (pars : context) (b : one_inductive_body) : one_inductive_body :=
  let r := mvp_reannot_tm [] b.(ind_type) in
  {| ind_name := b.(ind_name); ind_indices := mvp_reannot_ctx pars b.(ind_indices);
     ind_sort := b.(ind_sort); ind_type := r.1; ind_type_sort := ra_sort r.2 b.(ind_type_sort);
     ind_kelim := b.(ind_kelim); ind_ctors := b.(ind_ctors);
     ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}.

Definition mvp_reannot_ctor (pars : context) (c : constructor_body) : constructor_body :=
  let args := mvp_reannot_ctx pars c.(cstr_args) in
  {| cstr_name := c.(cstr_name); cstr_args := args;
     cstr_indices := map (fun i => (mvp_reannot_tm (pars ,,, args) i).1) c.(cstr_indices);
     cstr_type := (mvp_reannot_tm [] c.(cstr_type)).1; cstr_arity := c.(cstr_arity) |}.

Definition mvp_reannot_ctors (pars : context) (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := b.(ind_indices);
     ind_sort := b.(ind_sort); ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort);
     ind_kelim := b.(ind_kelim); ind_ctors := map (mvp_reannot_ctor pars) b.(ind_ctors);
     ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}.

(** The number of nodes of [t] whose annotations are not the ones
    [mvp_type_of] reads on their components. *)
Definition ad_sortb (T : option term) (s : sort) : nat :=
  match T with Some (tSort s') => if s' == s then 0 else 1 | _ => 1 end.

Fixpoint mvp_annot_defects (Γ : context) (t : term) {struct t} : nat :=
  match t with
  | tProd na sA sB A B =>
    let Γ' := Γ ,, vass na sA A in
    ad_sortb (mvp_type_of Γ A) sA + ad_sortb (mvp_type_of Γ' B) sB
    + mvp_annot_defects Γ A + mvp_annot_defects Γ' B
  | tLambda na sA sB A B b =>
    let Γ' := Γ ,, vass na sA A in
    ad_sortb (mvp_type_of Γ A) sA + ad_sortb (mvp_type_of Γ' B) sB
    + (if mvp_type_of Γ' b == Some B then 0 else 1)
    + mvp_annot_defects Γ A + mvp_annot_defects Γ' b
  | tLetIn na sB b B t T =>
    let Γ' := Γ ,, vdef na sB b B in
    ad_sortb (mvp_type_of Γ B) sB + (if mvp_type_of Γ' t == Some T then 0 else 1)
    + mvp_annot_defects Γ b + mvp_annot_defects Γ B + mvp_annot_defects Γ' t
  | tApp na sA sB A B f a =>
    (if mvp_type_of Γ f == Some (tProd na sA sB A B) then 0 else 1)
    + mvp_annot_defects Γ f + mvp_annot_defects Γ a
  | tInd _ _ args => list_sum (map (mvp_annot_defects Γ) args)
  | tConstruct _ _ _ args => list_sum (map (mvp_annot_defects Γ) args)
  | tUp _ _ A => mvp_annot_defects Γ A
  | _ => 0
  end.

Fixpoint mvp_ctx_defects (Γ : context) (Δ : context) {struct Δ} : nat :=
  match Δ with
  | [] => 0
  | d :: Δ' =>
    mvp_ctx_defects Γ Δ' + ad_sortb (mvp_type_of (Γ ,,, Δ') d.(decl_type)) d.(decl_sort)
    + mvp_annot_defects (Γ ,,, Δ') d.(decl_type)
    + match d.(decl_body) with Some b => mvp_annot_defects (Γ ,,, Δ') b | None => 0 end
  end.
End Reannot.

(** A block.  Its constructors name the block by [tInd] nodes, so they are
    re-annotated with the block's own re-annotated arities in the lookup. *)
Definition mvp_reannot_block (lk : kername -> option global_decl) (kn : kername)
  (md : mutual_inductive_body) : mutual_inductive_body :=
  let pars := mvp_reannot_ctx lk [] md.(ind_params) in
  let ar := map (mvp_reannot_arity lk pars) md.(ind_bodies) in
  let md1 :=
    {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars); ind_npars_rec := md.(ind_npars_rec);
       ind_params := pars; ind_bodies := ar;
       ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |} in
  let lk' := fun k => if k == kn then Some (InductiveDecl md1) else lk k in
  {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars); ind_npars_rec := md.(ind_npars_rec);
     ind_params := pars; ind_bodies := map (mvp_reannot_ctors lk' pars) ar;
     ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |}.

Definition mvp_block_defects (lk : kername -> option global_decl) (kn : kername)
  (md : mutual_inductive_body) : nat :=
  let lk' := fun k => if k == kn then Some (InductiveDecl md) else lk k in
  let pars := md.(ind_params) in
  mvp_ctx_defects lk [] pars
  + list_sum (map (fun b =>
      mvp_ctx_defects lk pars b.(ind_indices)
      + list_sum (map (fun c =>
          mvp_ctx_defects lk' pars c.(cstr_args)
          + list_sum (map (mvp_annot_defects lk' (pars ,,, c.(cstr_args))) c.(cstr_indices)))
        b.(ind_ctors))) md.(ind_bodies)).

(** [deep] says whether the body of a constant is re-annotated as well.  The
    checks of the gate read the types of constants only, and the bodies are
    by far the larger part of an environment. *)
Definition mvp_reannot_gdecl (lk : kername -> option global_decl) (deep : bool) (kn : kername)
  (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl cb => ConstantDecl
    {| cst_type := (mvp_reannot_tm lk [] cb.(cst_type)).1;
       cst_body := if deep then option_map (fun b => (mvp_reannot_tm lk [] b).1) cb.(cst_body) else cb.(cst_body);
       cst_universes := cb.(cst_universes); cst_relevance := cb.(cst_relevance); cst_quot := cb.(cst_quot);
       cst_height := cb.(cst_height); cst_abbrev := cb.(cst_abbrev) |}
  | InductiveDecl md => InductiveDecl (mvp_reannot_block lk kn md)
  end.

(** An environment, oldest declaration first: each declaration is
    re-annotated with the re-annotated older ones in the lookup.  [deep]
    selects the constants whose body is re-annotated. *)
Definition mvp_reannot_env_sel (deep : kername -> bool) (ds : global_declarations) : global_declarations :=
  fold_right (fun d acc => (d.1, mvp_reannot_gdecl (lookup_global acc) (deep d.1) d.1 d.2) :: acc) [] ds.

(** Types, contexts and inductive declarations only. *)
Definition mvp_reannot_env : global_declarations -> global_declarations :=
  mvp_reannot_env_sel (fun _ => false).

(** The environment and the block declared on top of it. *)
Definition mvp_reannot_decl_in (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) :
  global_declarations × mutual_inductive_body :=
  let rest' := mvp_reannot_env rest in (rest', mvp_reannot_block (lookup_global rest') kn md).

(** ** The pass changes annotations only *)
Lemma mvp_reannot_tm_erase lk t : forall Γ, annot_erase (mvp_reannot_tm lk Γ t).1 = annot_erase t.
Proof.
  induction t using term_forall_list_ind; intros Γ; cbn; try reflexivity.
  all: try solve [repeat match goal with H : forall _, annot_erase _ = _ |- _ => rewrite H; clear H end; reflexivity].
  - repeat match goal with H : forall _, annot_erase _ = _ |- _ => rewrite ?H; revert H end. intros.
    match goal with |- context [match ?x with _ => _ end] => destruct x as [[]|] end; cbn;
      repeat match goal with H : forall _, annot_erase _ = _ |- _ => rewrite H; clear H end; reflexivity.
  - f_equal. rewrite map_map. induction X as [|a l ha hl IH]; cbn; [reflexivity|]. now rewrite ha IH.
  - f_equal. rewrite map_map. induction X as [|a l ha hl IH]; cbn; [reflexivity|]. now rewrite ha IH.
Qed.

Lemma mvp_reannot_decl_erase lk Γ d : annot_erase_decl (mvp_reannot_decl lk Γ d) = annot_erase_decl d.
Proof.
  rewrite /annot_erase_decl /mvp_reannot_decl /=. rewrite mvp_reannot_tm_erase. f_equal.
  destruct (decl_body d); cbn; [|reflexivity]. now rewrite mvp_reannot_tm_erase.
Qed.

Lemma mvp_reannot_ctx_erase lk Γ Δ : map annot_erase_decl (mvp_reannot_ctx lk Γ Δ) = map annot_erase_decl Δ.
Proof. induction Δ as [|d Δ IH]; cbn; [reflexivity|]. now rewrite mvp_reannot_decl_erase IH. Qed.

Lemma mvp_reannot_block_erase lk kn md : annot_erase_block (mvp_reannot_block lk kn md) = annot_erase_block md.
Proof.
  rewrite /annot_erase_block /mvp_reannot_block /=. rewrite mvp_reannot_ctx_erase. f_equal.
  rewrite !map_map. apply map_ext. intros b.
  rewrite /annot_erase_body /mvp_reannot_ctors /mvp_reannot_arity /=.
  rewrite mvp_reannot_ctx_erase mvp_reannot_tm_erase. f_equal.
  rewrite map_map. apply map_ext. intros c.
  rewrite /annot_erase_ctor /mvp_reannot_ctor /=.
  rewrite mvp_reannot_ctx_erase mvp_reannot_tm_erase. f_equal.
  rewrite map_map. apply map_ext. intros i. apply mvp_reannot_tm_erase.
Qed.

Lemma mvp_reannot_gdecl_erase lk deep kn d :
  annot_erase_gdecl (mvp_reannot_gdecl lk deep kn d) = annot_erase_gdecl d.
Proof.
  destruct d as [cb|md]; cbn.
  - rewrite mvp_reannot_tm_erase. do 2 f_equal. destruct deep; [|reflexivity].
    destruct (cst_body cb); cbn; [|reflexivity].
    now rewrite mvp_reannot_tm_erase.
  - now rewrite mvp_reannot_block_erase.
Qed.

Lemma mvp_reannot_env_sel_erase deep ds : annot_erase_env (mvp_reannot_env_sel deep ds) = annot_erase_env ds.
Proof.
  induction ds as [|d ds IH]; cbn; [reflexivity|]. rewrite mvp_reannot_gdecl_erase. f_equal. exact IH.
Qed.

Lemma mvp_reannot_env_erase ds : annot_erase_env (mvp_reannot_env ds) = annot_erase_env ds.
Proof. apply mvp_reannot_env_sel_erase. Qed.

(** The pass keeps the names of an environment, in order. *)
Lemma mvp_reannot_env_sel_names deep ds : map fst (mvp_reannot_env_sel deep ds) = map fst ds.
Proof. induction ds as [|d ds IH]; cbn; [reflexivity|]. now rewrite IH. Qed.

Lemma mvp_reannot_env_names ds : map fst (mvp_reannot_env ds) = map fst ds.
Proof. apply mvp_reannot_env_sel_names. Qed.
