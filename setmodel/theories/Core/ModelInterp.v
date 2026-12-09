(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import NArith ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary ModelSets ModelPCUICLemmas.

(** * Interpretation of raw terms in a model of [IZFU]

    A term denotes a set, given a universe valuation, a set for each de Bruijn
    variable and a set for each global constant.  The interpretation is total:
    it is defined on every term; the nodes the model does not cover
    (cofixpoints, primitive values, evars) denote [∅], and a block of
    fixpoints denotes its unique solution, junk if there is none.
    The annotations of the syntax are what make it total: a [tLambda] records
    its domain, which is the domain of the graph it denotes, and every binder
    records the sort of its body, so that the terms whose type is a
    proposition all denote [∅], the one proof.

    Propositions denote subsets of [oneS = {∅}] and [Type@{u}] denotes the
    universe [𝕍 (val v u)].  Products into a proposition are impredicative:
    they are the subset of [oneS] that holds when every instance holds. *)

Module ModelInterp (Import Z : IZFU).
Include ModelSets.ModelSets Z.
Import L.

Set Default Goal Selector "!".

Scheme All_induction_sprop := Induction for All Sort SProp.


(** ** Universe levels *)

Definition vagree (v v' : valuation) : Prop :=
  (forall s, valuation_mono v s = valuation_mono v' s) /\
  (forall n, valuation_poly v n = valuation_poly v' n).

Lemma val_agree v v' (x : Universe.t) : vagree v v' -> val v x = val v' x.
Proof.
  intros [h1 h2]. pose proof (eq_valuation v v' h1 h2 (sType x)) as e.
  cbn in e. now injection e.
Qed.

Lemma to_csort_agree v v' s : vagree v v' -> Sort.to_csort v s = Sort.to_csort v' s.
Proof. intros [h1 h2]. now apply eq_valuation. Qed.

Lemma to_csort_super v s :
  Sort.to_csort v (Sort.super s) =
  match Sort.to_csort v s with Sort.sType n => Sort.sType (S n) | _ => Sort.sType 1 end.
Proof.
  destruct s; cbn; [reflexivity|reflexivity|].
  f_equal. rw val_succ. lia.
Qed.

Lemma to_csort_sort_of_product v s1 s2 :
  Sort.to_csort v (Sort.sort_of_product s1 s2) =
  Sort.csort_of_product (Sort.to_csort v s1) (Sort.to_csort v s2).
Proof.
  destruct s1, s2; cbn; try reflexivity.
  f_equal. apply val_sup.
Qed.

Definition interp_sort (v : valuation) (s : sort) : ZFSet :=
  match Sort.to_csort v s with
  | Sort.sType n => 𝕍 n
  | _ => 𝒫 oneS
  end.

(** The level a product's function space is formed at. *)
Definition lvl (v : valuation) (s : sort) : nat :=
  match Sort.to_csort v s with
  | Sort.sType n => n
  | _ => 0
  end.

(** ** The interpretation *)

(** What the interpretation needs from the global environment: a set for
    each constant, each inductive type and each constructor, given the
    arguments of the node, and for a match, the values of the variables a
    branch binds, given the parameters and the scrutinee. *)
Record genv := mk_genv {
  g_const : kername -> Instance.t -> valuation -> ZFSet;
  g_ind : inductive -> Instance.t -> valuation -> list ZFSet -> ZFSet;
  g_ctor : inductive -> nat -> Instance.t -> valuation -> list ZFSet -> ZFSet;
  g_branch : inductive -> nat -> Instance.t -> valuation -> list ZFSet -> ZFSet -> list ZFSet
}.

Definition scons (a : ZFSet) (γ : nat -> ZFSet) : nat -> ZFSet :=
  fun n => match n with 0 => a | S n => γ n end.

(** [n] variables bound in front of [γ], with values [vals], innermost
    first. *)
Definition ctx_env (n : nat) (vals : list ZFSet) (γ : nat -> ZFSet) : nat -> ZFSet :=
  fun i => if i <? n then nth i vals ∅ else γ (i - n).

(** A block of [n] fixpoints denotes its unique solution: values [l] (the
    [k]-th for the [k]-th definition) in the types [tys], each of which is the
    value of its body, [bods] read with the block's functions bound to [l]
    (innermost last).  Where there is no unique solution, the block denotes
    junk. *)
Definition fix_sol (n : nat) (tys : list ZFSet) (bods : list (list ZFSet -> ZFSet))
    (l : list ZFSet) : SProp :=
  (#|l| ≡ n) ∧
  (forall k, k < n -> nth k l ∅ ∈ nth k tys ∅ ∧ nth k l ∅ ≡ nth k bods (fun _ => ∅) (List.rev l)).

Definition fix_val (n : nat) (tys : list ZFSet) (bods : list (list ZFSet -> ZFSet)) (idx : nat) : ZFSet :=
  ⋃ (ZFcomp (nth idx tys ∅)
       (fun y => exS (list ZFSet) (fun l => uniqueS (fix_sol n tys bods) l ∧ y ≡ nth idx l ∅))).

Lemma iter_set_ext n (f f' : ZFSet -> ZFSet) z z' :
 (forall x, f x ≡ f' x) -> z ≡ z' -> Nat.iter n f z ≡ Nat.iter n f' z'.
Proof.
 intros step seed;induction n;cbn;[exact seed|].
 exact (trans (fequal f IHn) (step _)).
Qed.

(** A proof-only constructor fold gives compact literals their set meaning.
    The executable checker never evaluates this unary specification. *)
Definition interp_native (g : genv) (v : valuation) (ind : inductive)
    (value : NatLit.natlit) : ZFSet :=
 Nat.iter (N.to_nat (NatLit.to_N value))
   (fun previous => g_ctor g ind 1 [] v [previous]) (g_ctor g ind 0 [] v []).

Lemma interp_native_ext g v g' v' ind ind' value :
 (forall k args, g.(g_ctor) ind k [] v args ≡ g'.(g_ctor) ind' k [] v' args) ->
 interp_native g v ind value ≡ interp_native g' v' ind' value.
Proof.
 intros coherent;unfold interp_native;apply iter_set_ext;
 [intros x;apply coherent|apply coherent].
Qed.

Fixpoint interp (g : genv) (v : valuation) (γ : nat -> ZFSet) (t : term) {struct t} : ZFSet :=
  match t with
  | tRel n => γ n
  | tSort s => interp_sort v s
  | tProd _ s1 s2 A B =>
    if Sort.is_propositional s2
    then propPi (interp g v γ A) (fun a => interp g v (scons a γ) B)
    else setPi (lvl v (Sort.sort_of_product s1 s2)) (interp g v γ A)
           (fun a => interp g v (scons a γ) B)
  | tLambda _ _ s2 A _ t =>
    if Sort.is_propositional s2 then ∅
    else lam (interp g v γ A) (fun a => interp g v (scons a γ) t)
  | tLetIn _ _ b _ t _ => interp g v (scons (interp g v γ b) γ) t
  | tApp _ _ sB _ _ u w =>
    if Sort.is_propositional sB then ∅
    else app (interp g v γ u) (interp g v γ w)
  | tConst c u => g.(g_const) c u v
  | tInd ind u args => g.(g_ind) ind u v (map (interp g v γ) args)
  | tConstruct ind k u args => g.(g_ctor) ind k u v (map (interp g v γ) args)
  | tCase ci p c brs =>
    if Sort.is_propositional p.(psort) then ∅
    else
      case_sel (interp g v γ c)
        (mapi (fun k br =>
           interp g v
             (ctx_env #|br.(bcontext)|
                (g.(g_branch) ci.(ci_ind) k p.(puinst) v
                   (map (interp g v γ) p.(pparams)) (interp g v γ c)) γ)
             br.(bbody)) brs)
  | tProj p _ _ s c =>
    if Sort.is_propositional s then ∅
    else dnth p.(proj_arg) (psnd (interp g v γ c))
  | tFix mfix idx =>
    fix_val #|mfix| (map (fun d => interp g v γ d.(dtype)) mfix)
      (map (fun d vals => interp g v (ctx_env #|mfix| vals γ) d.(dbody)) mfix) idx
  | tNat ind value => interp_native g v ind value
  | tStr _ _ e => interp g v γ e
  | tUp _ _ A => interp g v γ A
  | tUpA _ _ f => interp g v γ f
  | _ => ∅
  end.

Lemma interp_native_view g v γ ind value :
 interp g v γ (PCUICCumulativitySpec.nat_literal_view ind value) ≡
 interp_native g v ind value.
Proof.
 unfold PCUICCumulativitySpec.nat_literal_view.
 destruct (NatLit.pred_view value) as [previous|] eqn:previous_view;cbn [interp].
 - have shape := NatLit.pred_view_spec value. rw previous_view in shape. subst value.
   unfold interp_native. rw NatLit.to_N_succ N2Nat.inj_succ. reflexivity.
 - have shape := NatLit.pred_view_spec value. rw previous_view in shape. subst value.
   unfold interp_native. rw NatLit.to_N_of_N. reflexivity.
Qed.

(** ** Blocks of fixpoints *)

Lemma fix_val_eq n tys bods idx l :
  uniqueS (fix_sol n tys bods) l -> idx < n -> fix_val n tys bods idx ≡ nth idx l ∅.
Proof.
  intros [hl hu] hi. unfold fix_val.
  refine (trans (fequal ⋃ (_ : _ ≡ setSingl (nth idx l ∅))) (union_singl _)).
  apply ZFext.
  - intros y hy. apply ZFincomp in hy. destruct hy as [_ [l' [[hl' _] e]]].
    apply inSetSingl. refine (trans e _). exact (fequal (fun l => nth idx l ∅) (sym (hu l' hl'))).
  - intros y hy. apply inSetSingl in hy. apply ZFincomp.
    refine (transpS (fun y => y ∈ _ ∧ _) (sym hy) _).
    split; [exact (fstS (sndS hl idx hi))|]. exists l. split; [split; [exact hl|exact hu]|reflexivity].
Qed.

Lemma fix_sol_ext n tys tys' bods bods' l :
  tys ≡ tys' -> (forall k vals, nth k bods (fun _ => ∅) vals ≡ nth k bods' (fun _ => ∅) vals) ->
  fix_sol n tys bods l -> fix_sol n tys' bods' l.
Proof.
  intros et eb [hl h]. destruct et. split; [exact hl|].
  intros k hk. destruct (h k hk) as [h1 h2]. split; [exact h1|exact (trans h2 (eb k _))].
Qed.

Lemma fix_val_ext n tys tys' bods bods' idx :
  tys ≡ tys' -> (forall k vals, nth k bods (fun _ => ∅) vals ≡ nth k bods' (fun _ => ∅) vals) ->
  fix_val n tys bods idx ≡ fix_val n tys' bods' idx.
Proof.
  intros et eb.
  assert (hu : forall l, uniqueS (fix_sol n tys bods) l -> uniqueS (fix_sol n tys' bods') l).
  { intros l [h1 h2]. split; [exact (fix_sol_ext _ _ _ _ _ _ et eb h1)|].
    intros l' h'. apply h2. exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) h'). }
  assert (hu' : forall l, uniqueS (fix_sol n tys' bods') l -> uniqueS (fix_sol n tys bods) l).
  { intros l [h1 h2]. split; [exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) h1)|].
    intros l' h'. apply h2. exact (fix_sol_ext _ _ _ _ _ _ et eb h'). }
  destruct et. unfold fix_val. apply fequal. apply ZFext.
  - intros y hy. apply ZFincomp in hy. destruct hy as [hy [l [h e]]].
    apply ZFincomp. split; [exact hy|]. exists l. split; [exact (hu l h)|exact e].
  - intros y hy. apply ZFincomp in hy. destruct hy as [hy [l [h e]]].
    apply ZFincomp. split; [exact hy|]. exists l. split; [exact (hu' l h)|exact e].
Qed.

Lemma nth_map_fun_ext {A} (F F' : A -> list ZFSet -> ZFSet) (l : list A) :
  All (fun a => Box (forall vals, F a vals ≡ F' a vals)) l ->
  forall k vals, nth k (map F l) (fun _ => ∅) vals ≡ nth k (map F' l) (fun _ => ∅) vals.
Proof.
  induction 1 as [|a l [h] _ IH] using All_induction_sprop; intros [|k] vals; cbn; [reflexivity|reflexivity|apply h|apply IH].
Qed.

Definition fix_tys g v γ (mfix : mfixpoint) : list ZFSet :=
  map (fun d => interp g v γ d.(dtype)) mfix.

Definition fix_bods g v γ (mfix : mfixpoint) : list (list ZFSet -> ZFSet) :=
  map (fun d vals => interp g v (ctx_env #|mfix| vals γ) d.(dbody)) mfix.

Lemma interp_tFix g v γ mfix idx :
  interp g v γ (tFix mfix idx) = fix_val #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix) idx.
Proof. reflexivity. Qed.

(** The head of an application spine that is a block of fixpoints has a
    unique solution.  The codomain of a product is in the sort it is
    annotated with, at every value of the domain, and both satisfy [headok]
    as well; the body of a let does, at the value of the let. *)
Fixpoint headok (g : genv) (v : valuation) (γ : nat -> ZFSet) (t : term) : SProp :=
  match t with
  | tApp _ _ _ _ _ u _ => headok g v γ u
  | tProd _ _ s2 A B =>
    headok g v γ A ∧
    (∀ a ∈ interp g v γ A, interp g v (scons a γ) B ∈ interp_sort v s2 ∧ headok g v (scons a γ) B)
  | tLetIn _ _ b _ t _ => headok g v (scons (interp g v γ b) γ) t
  | tUp _ _ A => headok g v γ A
  | tUpA _ _ f => headok g v γ f
  | tFix mfix _ => exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix)))
  | _ => TrueS
  end.

(** The value of a match in [Type], given the values of its parameters and of
    its scrutinee. *)
Definition case_val g v γ (ci : case_info) (p : predicate term) (brs : list (branch term))
    (pv : list ZFSet) (cv : ZFSet) : ZFSet :=
  case_sel cv
    (mapi (fun k br =>
       interp g v (ctx_env #|br.(bcontext)| (g.(g_branch) ci.(ci_ind) k p.(puinst) v pv cv) γ)
         br.(bbody)) brs).

Lemma interp_tCase g v γ ci p c brs :
  interp g v γ (tCase ci p c brs) =
  if Sort.is_propositional p.(psort) then ∅
  else case_val g v γ ci p brs (map (interp g v γ) p.(pparams)) (interp g v γ c).
Proof. reflexivity. Qed.

(** ** Lists *)

Lemma map_eqS {A} (f f' : A -> ZFSet) l :
  All (fun a => Box (f a ≡ f' a)) l -> map f l ≡ map f' l.
Proof.
  induction 1 as [|a l [h] _ IH]; [reflexivity|]. cbn.
  exact (fequal2 (fun x y => x :: y) h IH).
Qed.

Lemma mapi_rec_eqS {A} (f f' : nat -> A -> ZFSet) l n :
  All (fun a => Box (forall k, f k a ≡ f' k a)) l -> mapi_rec f l n ≡ mapi_rec f' l n.
Proof.
  induction 1 as [|a l [h] _ IH] in n |- *; [reflexivity|]. cbn.
  exact (fequal2 (fun x y => x :: y) (h n) (IH (S n))).
Qed.

Lemma mapi_eqS {A} (f f' : nat -> A -> ZFSet) l :
  All (fun a => Box (forall k, f k a ≡ f' k a)) l -> mapi f l ≡ mapi f' l.
Proof. apply mapi_rec_eqS. Qed.

(** ** Dependence on the environment of variables *)

Lemma ctx_env_ext n vals γ γ' :
  (forall i, γ i ≡ γ' i) -> forall i, ctx_env n vals γ i ≡ ctx_env n vals γ' i.
Proof. intros e i. unfold ctx_env. destruct (i <? n); [reflexivity|apply e]. Qed.

Lemma case_val_args g v γ ci p brs pv pv' cv cv' :
  pv ≡ pv' -> cv ≡ cv' -> case_val g v γ ci p brs pv cv ≡ case_val g v γ ci p brs pv' cv'.
Proof. intros e1 e2. exact (fequal2 (case_val g v γ ci p brs) e1 e2). Qed.

Lemma interp_ext_box g v t : Box (forall γ γ',
  (forall n, γ n ≡ γ' n) -> interp g v γ t ≡ interp g v γ' t).
Proof.
  induction t using term_forall_list_ind; constructor; intros γ γ' e; cbn; try reflexivity.
  - apply e.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    pose proof (IHt1 γ γ' e) as hA.
    assert (hB : forall a, interp g v (scons a γ) t2 ≡ interp g v (scons a γ') t2).
    { intros a. apply IHt2. intros [|j0]; [reflexivity|apply e]. }
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact hA|intros a _; apply hB].
    + apply setPi_ext; [exact hA|intros a _; apply hB].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|].
    intros a _. apply IHt3. intros [|j0]; [reflexivity|apply e].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    apply IHt3. intros [|j0]; [now apply IHt1|apply e].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ γ' e) (IHt4 γ γ' e)).
  - apply fequal. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h γ γ' e).
  - apply fequal. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h γ γ' e).
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g v γ' ind p l (map (interp g v γ') (pparams p)) (interp g v γ' t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. eapply All_impl; [exact hpars|]. intros a [h]. constructor. exact (h γ γ' e).
    + exact (IHt γ γ' e).
    + unfold case_val. apply fequal. apply mapi_eqS. eapply All_impl; [exact X0|].
      intros br [_ [h]]. constructor. intros k. apply h. apply ctx_env_ext, e.
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ γ' e)).
  - apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. exact (h γ γ' e).
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor.
      intros vals. apply h. apply ctx_env_ext, e.
  - destruct IHt as [IHt]. exact (IHt γ γ' e).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ γ' e).
  - destruct IHt as [IHt]. exact (IHt γ γ' e).
Qed.

Lemma interp_ext g v t γ γ' :
  (forall n, γ n ≡ γ' n) -> interp g v γ t ≡ interp g v γ' t.
Proof. destruct (interp_ext_box g v t) as [h]. apply h. Qed.

Lemma shiftn1_0 f : shiftn 1 f 0 = 0.
Proof. reflexivity. Qed.

Lemma shiftn1_S f n : shiftn 1 f (S n) = S (f n).
Proof. unfold shiftn. destruct (Nat.ltb_spec (S n) 1); [lia|]. now replace (S n - 1) with n by lia. Qed.

Lemma ctx_env_shiftn n vals γ f i :
  ctx_env n vals γ (shiftn n f i) ≡ ctx_env n vals (fun j => γ (f j)) i.
Proof.
  unfold ctx_env, shiftn. destruct (Nat.ltb_spec i n) as [h|h].
  - rw (proj2 (Nat.ltb_lt _ _) h). reflexivity.
  - destruct (Nat.ltb_spec (n + f (i - n)) n); [lia|].
    now replace (n + f (i - n) - n) with (f (i - n)) by lia.
Qed.

Lemma interp_rename_box g v t : Box (forall f γ,
  interp g v γ (rename f t) ≡ interp g v (fun n => γ (f n)) t).
Proof.
  induction t using term_forall_list_ind; constructor; intros f γ; cbn; try reflexivity.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    pose proof (IHt1 f γ) as hA.
    assert (hB : forall a, interp g v (scons a γ) (rename (shiftn 1 f) t2) ≡
                        interp g v (scons a (fun n => γ (f n))) t2).
    { intros a. refine (trans (IHt2 _ _) _). apply interp_ext.
      intros [|j0]; [now rw shiftn1_0|now rw shiftn1_S]. }
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact hA|intros a _; apply hB].
    + apply setPi_ext; [exact hA|intros a _; apply hB].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|].
    intros a _. refine (trans (IHt3 _ _) _). apply interp_ext.
    intros [|j0]; [now rw shiftn1_0|now rw shiftn1_S].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _ _) _). apply interp_ext.
    intros [|j0]; [rw shiftn1_0; now apply IHt1|now rw shiftn1_S].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 f γ) (IHt4 f γ)).
  - apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h f γ).
  - apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h f γ).
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind (rename_predicate f p) (rename_branches f l)
              (map (interp g v γ) (map (rename f) (pparams p))) (interp g v γ (rename f t)) ≡
            case_val g v (fun n => γ (f n)) ind p l
              (map (interp g v (fun n => γ (f n))) (pparams p)) (interp g v (fun n => γ (f n)) t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + rw map_map. apply map_eqS. eapply All_impl; [exact hpars|].
      intros a [h]. constructor. exact (h f γ).
    + exact (IHt f γ).
    + unfold case_val. apply fequal. rw mapi_map. apply mapi_eqS.
      eapply All_impl; [exact X0|]. intros br [_ [h]]. constructor. intros k. cbn.
      refine (trans (h _ _) _). apply interp_ext. intros i. apply ctx_env_shiftn.
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt f γ)).
  - rw !length_map !map_map. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. cbn. exact (h f γ).
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor. intros vals. cbn.
      refine (trans (h _ _) _). apply interp_ext. intros i. apply ctx_env_shiftn.
  - destruct IHt as [IHt]. exact (IHt f γ).
  - destruct IHt2 as [IHt2]. exact (IHt2 f γ).
  - destruct IHt as [IHt]. exact (IHt f γ).
Qed.

Lemma interp_rename g v f t γ :
  interp g v γ (rename f t) ≡ interp g v (fun n => γ (f n)) t.
Proof. destruct (interp_rename_box g v t) as [h]. apply h. Qed.

Lemma up1_S σ n : up 1 σ (S n) = rename (Nat.add 1) (σ n).
Proof. unfold up. destruct (Nat.leb_spec 1 (S n)); [|lia]. now replace (S n - 1) with n by lia. Qed.

Lemma interp_up1 g v σ γ a n :
  interp g v (scons a γ) (up 1 σ n) ≡ scons a (fun n => interp g v γ (σ n)) n.
Proof.
  destruct n as [|j0]; [reflexivity|]. rw up1_S.
  refine (trans (interp_rename _ _ _ _ _) _). apply interp_ext.
  intros m. reflexivity.
Qed.

Lemma interp_up g v n vals σ γ i :
  interp g v (ctx_env n vals γ) (up n σ i) ≡ ctx_env n vals (fun j => interp g v γ (σ j)) i.
Proof.
  unfold up. destruct (Nat.leb_spec n i) as [h|h].
  - refine (trans (interp_rename _ _ _ _ _) _).
    unfold ctx_env at 2. rw (proj2 (Nat.ltb_ge _ _) h).
    apply interp_ext. intros j. unfold ctx_env.
    destruct (Nat.ltb_spec (n + j) n); [lia|]. now replace (n + j - n) with j by lia.
  - cbn. unfold ctx_env. now rw (proj2 (Nat.ltb_lt _ _) h).
Qed.

Lemma interp_inst_box g v t : Box (forall σ γ,
  interp g v γ (inst σ t) ≡ interp g v (fun n => interp g v γ (σ n)) t).
Proof.
  induction t using term_forall_list_ind; constructor; intros σ γ; cbn; try reflexivity.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    pose proof (IHt1 σ γ) as hA.
    assert (hB : forall a, interp g v (scons a γ) (inst (up 1 σ) t2) ≡
                        interp g v (scons a (fun n => interp g v γ (σ n))) t2).
    { intros a. refine (trans (IHt2 _ _) _). apply interp_ext. apply interp_up1. }
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact hA|intros a _; apply hB].
    + apply setPi_ext; [exact hA|intros a _; apply hB].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|].
    intros a _. refine (trans (IHt3 _ _) _). apply interp_ext. apply interp_up1.
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _ _) _). apply interp_ext.
    intros [|j0]; [unfold up; cbn; exact (IHt1 σ γ)|].
    exact (interp_up1 g v σ γ (interp g v γ (inst σ t1)) (S j0)).
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 σ γ) (IHt4 σ γ)).
  - apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h σ γ).
  - apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h σ γ).
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind (inst_predicate σ p) (inst_branches σ l)
              (map (interp g v γ) (map (inst σ) (pparams p))) (interp g v γ (inst σ t)) ≡
            case_val g v (fun n => interp g v γ (σ n)) ind p l
              (map (interp g v (fun n => interp g v γ (σ n))) (pparams p))
              (interp g v (fun n => interp g v γ (σ n)) t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + rw map_map. apply map_eqS. eapply All_impl; [exact hpars|].
      intros a [h]. constructor. exact (h σ γ).
    + exact (IHt σ γ).
    + unfold case_val. apply fequal. rw mapi_map. apply mapi_eqS.
      eapply All_impl; [exact X0|]. intros br [_ [h]]. constructor. intros k. cbn.
      refine (trans (h _ _) _). apply interp_ext. intros i. apply interp_up.
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt σ γ)).
  - rw !length_map !map_map. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. cbn. exact (h σ γ).
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor. intros vals. cbn.
      refine (trans (h _ _) _). apply interp_ext. intros i. apply interp_up.
  - destruct IHt as [IHt]. exact (IHt σ γ).
  - destruct IHt2 as [IHt2]. exact (IHt2 σ γ).
  - destruct IHt as [IHt]. exact (IHt σ γ).
Qed.

Lemma interp_inst g v σ t γ :
  interp g v γ (inst σ t) ≡ interp g v (fun n => interp g v γ (σ n)) t.
Proof. destruct (interp_inst_box g v t) as [h]. apply h. Qed.

Lemma interp_lift0 g v k t γ :
  interp g v γ (lift0 k t) ≡ interp g v (fun n => γ (k + n)) t.
Proof.
  rw lift_rename. refine (trans (interp_rename _ _ _ _ _) _).
  apply interp_ext. intros n. rw lift_renaming_spec.
  unfold shiftn, rshiftk. cbn. now rw Nat.sub_0_r.
Qed.

Lemma up0_subst_fn_S a n : up 0 (subst_fn [a]) (S n) = tRel n.
Proof.
  unfold up, subst_fn. cbn. rw !Nat.sub_0_r. destruct n; reflexivity.
Qed.

Lemma interp_subst0 g v a t γ :
  interp g v γ (t {0 := a}) ≡ interp g v (scons (interp g v γ a) γ) t.
Proof.
  rw /subst1 subst_inst_aux. refine (trans (interp_inst _ _ _ _ _) _).
  apply interp_ext. intros [|j0].
  - cbn. refine (trans (interp_rename _ _ _ _ _) _). apply interp_ext.
    intros m. reflexivity.
  - rw up0_subst_fn_S. reflexivity.
Qed.

(** ** Dependence on the valuation and the global environment *)

(** Two instances at two valuations that give their universes the same
    values. *)
Definition inst_agree (u1 u2 : Instance.t) (v1 v2 : valuation) : Prop :=
  (forall s, valuation_mono v1 s = valuation_mono v2 s) /\
  (forall i, val v1 (nth i u1 Universe.zero) = val v2 (nth i u2 Universe.zero)).

(** A global interpretation depends on the instance only through the values
    of its universes. *)
Definition genv_ok (g : genv) : SProp :=
  (forall c u1 u2 v1 v2, inst_agree u1 u2 v1 v2 -> g.(g_const) c u1 v1 ≡ g.(g_const) c u2 v2) ∧
  (forall ind u1 u2 v1 v2 args, inst_agree u1 u2 v1 v2 ->
     g.(g_ind) ind u1 v1 args ≡ g.(g_ind) ind u2 v2 args) ∧
  (forall ind k u1 u2 v1 v2 args, inst_agree u1 u2 v1 v2 ->
     g.(g_ctor) ind k u1 v1 args ≡ g.(g_ctor) ind k u2 v2 args) ∧
  (forall ind k u1 u2 v1 v2 pv cv, inst_agree u1 u2 v1 v2 ->
     g.(g_branch) ind k u1 v1 pv cv ≡ g.(g_branch) ind k u2 v2 pv cv).

Lemma inst_agree_vagree v v' u : vagree v v' -> inst_agree u u v v'.
Proof. intros [h1 h2]. split; [exact h1|]. intros i. now apply val_agree. Qed.

Lemma interp_agree_box g v v' t :
  genv_ok g -> vagree v v' -> Box (forall γ, interp g v γ t ≡ interp g v' γ t).
Proof.
  intros hg hv.
  induction t using term_forall_list_ind; constructor; intros γ;
    destruct hg as [hc [hi [hk hb]]]; cbn; try reflexivity.
  - unfold interp_sort. now rw (to_csort_agree v v' _ hv).
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    unfold lvl. rw (to_csort_agree v v' _ hv).
    destruct Sort.is_propositional.
    + apply propPi_ext; [apply IHt1|intros a _; apply IHt2].
    + apply setPi_ext; [apply IHt1|intros a _; apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [apply IHt1|intros a _; apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _) _). apply interp_ext.
    intros [|j0]; [apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ) (IHt4 γ)).
  - apply hc, inst_agree_vagree, hv.
  - refine (trans (hi _ _ _ _ _ _ (inst_agree_vagree _ _ _ hv)) _).
    apply fequal, map_eqS. eapply All_impl; [exact X|]. intros a [h]. constructor. apply h.
  - refine (trans (hk _ _ _ _ _ _ _ (inst_agree_vagree _ _ _ hv)) _).
    apply fequal, map_eqS. eapply All_impl; [exact X|]. intros a [h]. constructor. apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g v' γ ind p l (map (interp g v' γ) (pparams p)) (interp g v' γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. eapply All_impl; [exact hpars|]. intros a [h]. constructor. apply h.
    + apply IHt.
    + unfold case_val. apply fequal. apply mapi_eqS.
      eapply All_impl; [exact X0|]. intros br [_ [h]]. constructor. intros k.
      refine (trans (h _) _). apply interp_ext. intros i. unfold ctx_env.
      destruct (i <? _); [|reflexivity].
      exact (fequal (fun l => nth i l ∅) (hb _ _ _ _ _ _ _ _ (inst_agree_vagree _ _ _ hv))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ)).
  - apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. apply h.
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor. intros vals. apply h.
  - destruct IHt as [IHt]. exact (IHt γ).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ).
  - apply interp_native_ext. intros ctor arguments.
    apply hk, inst_agree_vagree, hv.
  - (* string literal *) destruct IHt as [IHt].
    first [exact (IHt γ) | apply IHt; rtoProp; assumption | eapply IHt; eassumption].

Qed.

Lemma interp_agree g v v' t γ :
  genv_ok g -> vagree v v' -> interp g v γ t ≡ interp g v' γ t.
Proof. intros hg hv. destruct (interp_agree_box g v v' t hg hv) as [h]. apply h. Qed.

Lemma nth_subst_instance_val u u' i v :
  val v (nth i u'@[u] Universe.zero) =
  val (subst_instance_valuation u v) (nth i u' Universe.zero).
Proof.
  rw /subst_instance /subst_instance_instance.
  destruct (Nat.ltb_spec i #|u'|) as [h|h].
  - rw (nth_indep _ _ (subst_instance_universe u Universe.zero)); [now len|].
    rw map_nth. apply subst_instance_universe_val'.
  - rw !nth_overflow; [now len|lia|]. reflexivity.
Qed.

Lemma is_propositional_subst_instance u s :
  Sort.is_propositional (subst_instance_sort u s) = Sort.is_propositional s.
Proof. now destruct s. Qed.

Lemma inst_agree_subst_instance u u' v :
  inst_agree u'@[u] u' v (subst_instance_valuation u v).
Proof. split; [reflexivity|]. intros i. apply nth_subst_instance_val. Qed.

Lemma interp_subst_instance_box g v u t :
  genv_ok g ->
  Box (forall γ, interp g v γ t@[u] ≡ interp g (subst_instance_valuation u v) γ t).
Proof.
  intros hg.
  induction t using term_forall_list_ind; constructor; intros γ;
    destruct hg as [hc [hi [hk hb]]]; cbn; try reflexivity.
  - unfold interp_sort. now rw subst_instance_sort_val'.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    rw !is_propositional_subst_instance.
    unfold lvl. rw !to_csort_sort_of_product !subst_instance_sort_val'.
    destruct Sort.is_propositional.
    + apply propPi_ext; [apply IHt1|intros a _; apply IHt2].
    + apply setPi_ext; [apply IHt1|intros a _; apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    rw is_propositional_subst_instance.
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [apply IHt1|intros a _; apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _) _). apply interp_ext.
    intros [|j0]; [apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    rw is_propositional_subst_instance.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ) (IHt4 γ)).
  - apply hc, inst_agree_subst_instance.
  - refine (trans (hi _ _ _ _ _ _ (inst_agree_subst_instance _ _ _)) _).
    apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. apply h.
  - refine (trans (hk _ _ _ _ _ _ _ (inst_agree_subst_instance _ _ _)) _).
    apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    rw is_propositional_subst_instance.
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind (map_predicate (subst_instance_instance u) (subst_instance_sort u)
              (subst_instance u) (subst_instance u) id p)
              (map (map_branch (subst_instance u) id) l)
              (map (interp g v γ) (map (subst_instance u) (pparams p)))
              (interp g v γ (subst_instance u t)) ≡
            case_val g (subst_instance_valuation u v) γ ind p l
              (map (interp g (subst_instance_valuation u v) γ) (pparams p))
              (interp g (subst_instance_valuation u v) γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + rw map_map. apply map_eqS. eapply All_impl; [exact hpars|].
      intros a [h]. constructor. apply h.
    + apply IHt.
    + unfold case_val. apply fequal. rw mapi_map. apply mapi_eqS.
      eapply All_impl; [exact X0|]. intros br [_ [h]]. constructor. intros k. cbn.
      refine (trans (h _) _). apply interp_ext. intros i. unfold ctx_env.
      destruct (i <? _); [|reflexivity].
      exact (fequal (fun l => nth i l ∅) (hb _ _ _ _ _ _ _ _ (inst_agree_subst_instance _ _ _))).
  - destruct IHt as [IHt].
    rw is_propositional_subst_instance.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ)).
  - rw !length_map !map_map. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. cbn. apply h.
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor. intros vals. cbn. apply h.
  - destruct IHt as [IHt]. exact (IHt γ).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ).
  - apply interp_native_ext. intros ctor arguments.
    apply hk. exact (inst_agree_subst_instance u [] v).
  - (* string literal *) destruct IHt as [IHt].
    first [exact (IHt γ) | apply IHt; rtoProp; assumption | eapply IHt; eassumption].

Qed.

Lemma interp_subst_instance g v u t γ :
  genv_ok g ->
  interp g v γ t@[u] ≡ interp g (subst_instance_valuation u v) γ t.
Proof. intros hg. destruct (interp_subst_instance_box g v u t hg) as [h]. apply h. Qed.

(** A universe-closed instance reads the same under every outer instance. *)
Lemma vagree_closedu_instance ui u v : closedu_instance 0 ui ->
  vagree (subst_instance_valuation ui (subst_instance_valuation u v)) (subst_instance_valuation ui v).
Proof.
  intros hc. split; [reflexivity|]. intros n. cbn.
  rw -subst_instance_universe_val'. f_equal.
  destruct (nth_in_or_default n ui Universe.zero) as [hin| ->].
  - apply closedu_subst_instance_universe. move/forallb_forall: hc. now apply.
  - apply closedu_subst_instance_universe. reflexivity.
Qed.

Lemma interp_closedu_instance g ui u v γ t : genv_ok g -> closedu_instance 0 ui ->
  interp g (subst_instance_valuation u v) γ t@[ui] ≡ interp g (subst_instance_valuation ui v) γ t.
Proof.
  intros hg hc. refine (trans (interp_subst_instance g _ ui t γ hg) _).
  exact (interp_agree g _ _ t γ hg (vagree_closedu_instance ui u v hc)).
Qed.

(** ** Terms of the fragment

    [wfm P k t]: [t] is built from the nodes the interpretation covers, its
    free variables are below [k], and the global names it uses satisfy [P].
    Typing establishes it, see [ModelSound.v]; it is what makes the
    interpretation of a term independent of the variables above [k] and of
    the declarations outside [P].  Only what the interpretation reads is
    checked: a match's parameters, scrutinee and branches, a projection's
    record. *)
Fixpoint wfm (P : kername -> bool) (k : nat) (t : term) : bool :=
  match t with
  | tRel n => n <? k
  | tSort _ => true
  | tProd _ _ _ A B => wfm P k A && wfm P (S k) B
  | tLambda _ _ _ A B t => wfm P k A && wfm P (S k) B && wfm P (S k) t
  | tLetIn _ _ b B t T => wfm P k b && wfm P k B && wfm P (S k) t && wfm P (S k) T
  | tApp _ _ _ A B u w => wfm P k A && wfm P (S k) B && wfm P k u && wfm P k w
  | tConst c _ => P c
  | tNat ind _ => P ind.(inductive_mind)
  | tStr _ _ e => wfm P k e
  | tInd ind _ args => P ind.(inductive_mind) && forallb (wfm P k) args
  | tConstruct ind _ _ args => P ind.(inductive_mind) && forallb (wfm P k) args
  | tCase ci p c brs =>
    P ci.(ci_ind).(inductive_mind) && forallb (wfm P k) p.(pparams) && wfm P k c &&
    forallb (fun br => wfm P (#|br.(bcontext)| + k) br.(bbody)) brs
  | tProj p _ _ _ c => P p.(proj_ind).(inductive_mind) && wfm P k c
  | tFix mfix _ =>
    forallb (fun d => wfm P k d.(dtype) && wfm P (#|mfix| + k) d.(dbody)) mfix
  | tUp _ _ A => wfm P k A
  | tUpA T _ f => wfm P k T && wfm P k f
  | _ => false
  end.

(** [wfm] with a separate test on inductive types that may look at their
    universe instance (run 144). *)
Fixpoint wfm2 (Pi : inductive -> Instance.t -> bool) (P : kername -> bool) (k : nat) (t : term) : bool :=
  match t with
  | tRel n => n <? k
  | tSort _ => true
  | tProd _ _ _ A B => wfm2 Pi P k A && wfm2 Pi P (S k) B
  | tLambda _ _ _ A B t => wfm2 Pi P k A && wfm2 Pi P (S k) B && wfm2 Pi P (S k) t
  | tLetIn _ _ b B t T => wfm2 Pi P k b && wfm2 Pi P k B && wfm2 Pi P (S k) t && wfm2 Pi P (S k) T
  | tApp _ _ _ A B u w => wfm2 Pi P k A && wfm2 Pi P (S k) B && wfm2 Pi P k u && wfm2 Pi P k w
  | tConst c _ => P c
  | tNat ind _ => P ind.(inductive_mind)
  | tStr _ _ e => wfm2 Pi P k e
  | tInd ind u args => Pi ind u && forallb (wfm2 Pi P k) args
  | tConstruct ind _ _ args => P ind.(inductive_mind) && forallb (wfm2 Pi P k) args
  | tCase ci p c brs =>
    P ci.(ci_ind).(inductive_mind) && forallb (wfm2 Pi P k) p.(pparams) && wfm2 Pi P k c &&
    forallb (fun br => wfm2 Pi P (#|br.(bcontext)| + k) br.(bbody)) brs
  | tProj p _ _ _ c => P p.(proj_ind).(inductive_mind) && wfm2 Pi P k c
  | tFix mfix _ =>
    forallb (fun d => wfm2 Pi P k d.(dtype) && wfm2 Pi P (#|mfix| + k) d.(dbody)) mfix
  | tUp _ _ A => wfm2 Pi P k A
  | tUpA T _ f => wfm2 Pi P k T && wfm2 Pi P k f
  | _ => false
  end.

Lemma wfm_wfm2 (P : kername -> bool) k t :
  wfm P k t -> wfm2 (fun ind _ => P ind.(inductive_mind)) P k t.
Proof.
  enough (e : wfm P k t = wfm2 (fun ind _ => P ind.(inductive_mind)) P k t) by (rw e; exact id).
  induction t using term_forall_list_ind in k |- *; cbn;
    repeat match goal with h : forall k, wfm P k ?t = _ |- context [wfm P ?k' ?t] => rw (h k') end;
    try reflexivity.
  all: try (f_equal; apply All_forallb_eq_forallb with (1 := X); intros; auto).
  - f_equal; [f_equal; f_equal; apply All_forallb_eq_forallb with (1 := X.1); intros; auto|].
    apply All_forallb_eq_forallb with (1 := X0). intros x [_ hx]. apply hx.
  - apply All_forallb_eq_forallb with (1 := X). intros d [h1 h2]. rw h1 h2. reflexivity.
Qed.

Lemma wfm_impl (P Q : kername -> bool) k t :
  (forall c, P c -> Q c) -> wfm P k t -> wfm Q k t.
Proof.
  intros hPQ. induction t using term_forall_list_ind in k |- *; cbn; rtoProp; intuition eauto.
  all: try solve_all.
Qed.

Lemma wfm_subst_instance P k u t : wfm P k t -> wfm P k t@[u].
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; rtoProp; intuition eauto.
  all: try (rw forallb_map; solve_all).
Qed.

Lemma interp_closed_box g v t (P : kername -> bool) :
  Box (forall k γ γ', wfm P k t -> (forall n, n < k -> γ n ≡ γ' n) ->
    interp g v γ t ≡ interp g v γ' t).
Proof.
  induction t using term_forall_list_ind; constructor; intros k γ γ' ht e; cbn in *;
    rtoProp; try reflexivity; try discriminate.
  - apply e. now apply Nat.ltb_lt.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    assert (hB' : forall a, interp g v (scons a γ) t2 ≡ interp g v (scons a γ') t2).
    { intros a. apply (IHt2 (S k)); [assumption|].
      intros [|j0] hn; [reflexivity|apply e; lia]. }
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply (IHt1 k)|intros a _; apply hB'].
    + apply setPi_ext; [now apply (IHt1 k)|intros a _; apply hB'].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply (IHt1 k)|].
    intros a _. apply (IHt3 (S k)); [assumption|].
    intros [|j0] hn; [reflexivity|apply e; lia].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    apply (IHt3 (S k)); [assumption|].
    intros [|j0] hn; [now apply (IHt1 k)|apply e; lia].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 k γ γ' ltac:(assumption) e) (IHt4 k γ γ' ltac:(assumption) e)).
  - apply fequal, map_eqS. solve_all. destruct a as [h]. constructor. exact (h k γ γ' ltac:(assumption) e).
  - apply fequal, map_eqS. solve_all. destruct a as [h]. constructor. exact (h k γ γ' ltac:(assumption) e).
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g v γ' ind p l (map (interp g v γ') (pparams p)) (interp g v γ' t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. solve_all. destruct a as [h]. constructor. exact (h k γ γ' ltac:(assumption) e).
    + exact (IHt k γ γ' ltac:(assumption) e).
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j. apply (h (#|bcontext x| + k)); [assumption|].
      intros j0 hn. unfold ctx_env. destruct (Nat.ltb_spec j0 #|bcontext x|); [reflexivity|].
      apply e. lia.
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt k γ γ' ltac:(assumption) e)).
  - have ha := forallb_All _ _ ht. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      rtoProp. exact (h k γ γ' ltac:(assumption) e).
    + apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. rtoProp. apply (h (#|m| + k)); [assumption|].
      intros j hj. unfold ctx_env. destruct (Nat.ltb_spec j #|m|); [reflexivity|]. apply e. lia.
  - destruct IHt as [IHt]. exact (IHt k γ γ' ht e).
  - destruct IHt2 as [IHt2]. apply (IHt2 k); assumption.
  - destruct IHt as [IHt]. exact (IHt k γ γ' ht e).
Qed.

Lemma interp_closed g v k t γ γ' (P : kername -> bool) :
  wfm P k t -> (forall n, n < k -> γ n ≡ γ' n) -> interp g v γ t ≡ interp g v γ' t.
Proof. destruct (interp_closed_box g v t P) as [h]. apply h. Qed.

(** Two global interpretations that agree on the names [P] holds of. *)
Definition genv_agree (P : kername -> bool) (g g' : genv) : SProp :=
  (forall c u v, P c -> g.(g_const) c u v ≡ g'.(g_const) c u v) ∧
  (forall ind u v args, P ind.(inductive_mind) -> g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ∧
  (forall ind k u v args, P ind.(inductive_mind) -> g.(g_ctor) ind k u v args ≡ g'.(g_ctor) ind k u v args) ∧
  (forall ind k u v pv cv, P ind.(inductive_mind) ->
     g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) ind k u v pv cv).

(** Agreement with a separate, instance-aware test on inductive types. *)
Definition genv_agree2 (Pi : inductive -> Instance.t -> bool) (P : kername -> bool) (g g' : genv) : SProp :=
  (forall c u v, P c -> g.(g_const) c u v ≡ g'.(g_const) c u v) ∧
  (forall ind u v args, Pi ind u -> g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ∧
  (forall ind k u v args, P ind.(inductive_mind) -> g.(g_ctor) ind k u v args ≡ g'.(g_ctor) ind k u v args) ∧
  (forall ind k u v pv cv, P ind.(inductive_mind) ->
     g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) ind k u v pv cv).

Lemma interp_genv2_box g g' v t Pi (P : kername -> bool) :
  genv_agree2 Pi P g g' ->
  Box (forall k γ, wfm2 Pi P k t -> interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hg.
  induction t using term_forall_list_ind; constructor; intros k γ ht;
    destruct hg as [hc [hi [hk hb]]]; cbn in *;
    rtoProp; try reflexivity; try discriminate.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply (IHt1 k)|intros a _; now apply (IHt2 (S k))].
    + apply setPi_ext; [now apply (IHt1 k)|intros a _; now apply (IHt2 (S k))].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply (IHt1 k)|intros a _; now apply (IHt3 (S k))].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 (S k) _ ltac:(assumption)) _). apply interp_ext.
    intros [|j0]; [now apply (IHt1 k)|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 k γ ltac:(assumption)) (IHt4 k γ ltac:(assumption))).
  - now apply hc.
  - refine (trans (fequal (g_ind g i u v) _) (hi i u v _ ltac:(assumption))).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply (h k).
  - refine (trans (fequal (g_ctor g i n u v) _) (hk i n u v _ ltac:(assumption))).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply (h k).
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g' v γ ind p l (map (interp g' v γ) (pparams p)) (interp g' v γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. solve_all. destruct a as [h]. constructor. now apply (h k).
    + now apply (IHt k).
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j.
      refine (trans (h (#|bcontext x| + k) _ ltac:(assumption)) _). apply interp_ext.
      intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
      exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _ ltac:(assumption))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt k γ ltac:(assumption))).
  - have ha := forallb_All _ _ ht. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      rtoProp. exact (h k γ ltac:(assumption)).
    + apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. rtoProp. exact (h (#|m| + k) _ ltac:(assumption)).
  - destruct IHt as [IHt]. exact (IHt k γ ht).
  - destruct IHt2 as [IHt2]. exact (IHt2 k γ ltac:(assumption)).
  - apply interp_native_ext. intros ctor arguments. now apply hk.
  - (* string literal *) destruct IHt as [IHt].
    first [exact (IHt k γ ht) | apply IHt; rtoProp; assumption | eapply IHt; eassumption].

Qed.

Lemma genv_agree_2 P g g' : genv_agree P g g' -> genv_agree2 (fun ind _ => P ind.(inductive_mind)) P g g'.
Proof. intros [hc [hi [hk hb]]]. split; [exact hc|split; [exact hi|split; [exact hk|exact hb]]]. Qed.

Lemma interp_genv_box g g' v t (P : kername -> bool) :
  genv_agree P g g' ->
  Box (forall k γ, wfm P k t -> interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hg. destruct (interp_genv2_box g g' v t _ P (genv_agree_2 P g g' hg)) as [h].
  constructor. intros k γ ht. exact (h k γ (wfm_wfm2 P k t ht)).
Qed.

Lemma interp_genv g g' v k t γ (P : kername -> bool) :
  wfm P k t -> genv_agree P g g' -> interp g v γ t ≡ interp g' v γ t.
Proof. intros ht hg. destruct (interp_genv_box g g' v t P hg) as [h]. exact (h k γ ht). Qed.

(** Two global interpretations that agree everywhere but on the inductives of
    one block interpret the terms that do not mention that block alike. *)
Lemma interp_genv_noocc_box g g' v t kn :
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g g' ->
  Box (forall γ, no_ind_occ kn t -> interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hc hg.
  induction t using term_forall_list_ind; constructor; intros γ ht;
    destruct hg as [_ [hi [hk hb]]]; cbn in *;
    rtoProp; try reflexivity; try discriminate.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply IHt1|intros a _; now apply IHt2].
    + apply setPi_ext; [now apply IHt1|intros a _; now apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|intros a _; now apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _ ltac:(assumption)) _). apply interp_ext.
    intros [|j0]; [now apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ ltac:(assumption)) (IHt4 γ ltac:(assumption))).
  - apply hc.
  - refine (trans (fequal (g_ind g i u v) _) (hi i u v _ ltac:(assumption))).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
  - refine (trans (fequal (g_ctor g i n u v) _) (hk i n u v _ ltac:(assumption))).
    apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g' v γ ind p l (map (interp g' v γ) (pparams p)) (interp g' v γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_eqS. solve_all. destruct a as [h]. constructor. now apply h.
    + now apply IHt.
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j.
      refine (trans (h _ ltac:(assumption)) _). apply interp_ext.
      intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
      exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _ ltac:(assumption))).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ ltac:(assumption))).
  - have ha := forallb_All _ _ ht. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact (All_mix X ha)|]. intros d [[[h] _] hd]. constructor.
      unfold test_def in hd. rtoProp. now apply h.
    + apply nth_map_fun_ext. eapply All_impl; [exact (All_mix X ha)|]. intros d [[_ [h]] hd]. constructor.
      intros vals. unfold test_def in hd. rtoProp. now apply h.
  - destruct IHt as [IHt]. exact (IHt γ ht).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ ht).
  - apply interp_native_ext. intros ctor arguments. now apply hk.
  - (* string literal *) destruct IHt as [IHt].
    first [exact (IHt γ ht) | apply IHt; rtoProp; assumption | eapply IHt; eassumption].

Qed.

Lemma interp_genv_noocc g g' v t γ kn :
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g g' ->
  no_ind_occ kn t -> interp g v γ t ≡ interp g' v γ t.
Proof. intros hc hg ht. destruct (interp_genv_noocc_box g g' v t kn hc hg) as [h]. exact (h γ ht). Qed.

End ModelInterp.
