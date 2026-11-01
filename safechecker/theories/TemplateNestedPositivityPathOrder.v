(* Distributed under the terms of the MIT license. *)
(** A lexicographic path order on erased container boundaries.
    Nested inspection may open a container only when the erased boundary of
    the new container is strictly below the boundary of the container that
    encloses it. The order is well founded for every erasure, so termination
    of nested inspection does not depend on any normalization property; the
    erasure only matters for completeness. *)
From Stdlib Require Import List Bool Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion.
Import ListNotations.

Inductive nested_tree := nested_node (symbol : nat) (children : list nested_tree).
Fixpoint nested_tree_eqb s t := match s,t with nested_node f ss, nested_node g ts =>
 Nat.eqb f g && (fix go ss ts := match ss,ts with [],[] => true | s::ss,t::ts => nested_tree_eqb s t && go ss ts | _,_ => false end) ss ts end.
Fixpoint nested_lex (gt : nested_tree -> nested_tree -> bool) ss ts := match ss,ts with
 | s::ss,t::ts => if nested_tree_eqb s t then nested_lex gt ss ts else gt s t | _,_ => false end.
(** Short-circuiting list tests: [vm_compute] evaluates both arguments of
    [orb] and [andb], which makes the path order exponential there. *)
Fixpoint nested_any {A} (p : A -> bool) l := match l with [] => false | x :: l => if p x then true else nested_any p l end.
Fixpoint nested_all {A} (p : A -> bool) l := match l with [] => true | x :: l => if p x then nested_all p l else false end.
Lemma nested_any_existsb {A} (p : A -> bool) l : nested_any p l = existsb p l.
Proof. induction l as [|x l ih]; cbn; [reflexivity|now rewrite ih]. Qed.
Lemma nested_all_forallb {A} (p : A -> bool) l : nested_all p l = forallb p l.
Proof. induction l as [|x l ih]; cbn; [reflexivity|rewrite ih; now destruct (p x)]. Qed.

Fixpoint nested_lpo s := match s with nested_node f ss => fix above t := match t with nested_node g ts =>
 if nested_any (fun si => if nested_tree_eqb si t then true else nested_lpo si t) ss then true
 else if (if g <? f then true else if Nat.eqb f g then (if length ts <? length ss then true
   else if Nat.eqb (length ss) (length ts) then (fix lex ss ts := match ss,ts with
   | s::ss,t::ts => if nested_tree_eqb s t then lex ss ts else nested_lpo s t | _,_ => false end) ss ts
   else false) else false)
 then nested_all above ts else false end end.

Fixpoint nested_tree_rect' (P : nested_tree -> Prop) (step : forall f ss, Forall P ss -> P (nested_node f ss)) t : P t :=
 match t with nested_node f ss => step f ss ((fix go ss := match ss return Forall P ss with
   | [] => Forall_nil _ | s::ss => Forall_cons _ (nested_tree_rect' P step s) (go ss) end) ss) end.

Lemma nested_tree_eqb_eq s t : nested_tree_eqb s t = true <-> s = t.
Proof.
 revert t. refine (nested_tree_rect' (fun s => forall t, _ s t = true <-> s = t) (fun f ss ih => _) s). intros [g ts]. cbn.
 rewrite andb_true_iff, Nat.eqb_eq. split.
 - intros [-> children]. f_equal. revert ts children. induction ih as [|s0 ss0 head tail ihs]; intros [|t0 ts0]; try discriminate; trivial.
   intros [here there]%andb_true_iff. f_equal; [now apply head|now apply ihs].
 - intros [=-> <-]. split; [reflexivity|]. clear - ih. induction ih as [|s0 ss0 head tail ihs]; trivial.
   apply andb_true_iff. split; [now apply head|exact ihs].
Qed.

Definition nested_lpo_lt t s := nested_lpo s t = true.

Fixpoint nested_lpo_lex ss ts := match ss,ts with
 | s::ss,t::ts => if nested_tree_eqb s t then nested_lpo_lex ss ts else nested_lpo s t | _,_ => false end.

Lemma nested_lpo_node f ss g ts : nested_lpo (nested_node f ss) (nested_node g ts) =
 existsb (fun si => nested_tree_eqb si (nested_node g ts) || nested_lpo si (nested_node g ts)) ss ||
 (((g <? f) || (Nat.eqb f g && ((length ts <? length ss) ||
   (Nat.eqb (length ss) (length ts) && nested_lpo_lex ss ts)))) && forallb (nested_lpo (nested_node f ss)) ts).
Proof.
 rewrite <- nested_any_existsb, <- nested_all_forallb. cbn [nested_lpo].
 destruct (nested_any _ ss), (g <? f), (Nat.eqb f g), (length ts <? length ss), (Nat.eqb (length ss) (length ts));
 reflexivity.
Qed.

Definition nested_lex_lt ts ss := length ts = length ss /\ Forall (Acc nested_lpo_lt) ts /\ nested_lpo_lex ss ts = true.

Lemma nested_lex_accessible n : forall ss, length ss = n -> Forall (Acc nested_lpo_lt) ss -> Acc nested_lex_lt ss.
Proof.
 induction n as [|n ihn]; intros ss len accessible.
 - destruct ss; [|discriminate]. constructor. intros ts [_ [_ lex]]. destruct ts; discriminate.
 - destruct ss as [|s ss]; [discriminate|]. injection len as len. apply Forall_cons_iff in accessible as [head tail].
   revert ss len tail. induction head as [s _ ihs]. intros ss len tail.
   pose proof (ihn ss len tail) as rest. revert len tail. induction rest as [ss _ ihss]. intros len tail.
   constructor. intros [|t ts] [len' [accs lex]]; [discriminate|]. cbn in len', lex. injection len' as len'.
   apply Forall_cons_iff in accs as [acct accts].
   destruct (nested_tree_eqb s t) eqn:same.
   + apply nested_tree_eqb_eq in same. subst t. apply ihss; [repeat split; auto|lia|exact accts].
   + apply ihs; [exact lex|lia|exact accts].
Qed.

Lemma nested_lpo_node_accessible : forall f n ss, length ss = n -> Forall (Acc nested_lpo_lt) ss -> Acc nested_lpo_lt (nested_node f ss).
Proof.
 intro f. induction f as [f ihf] using lt_wf_ind. intro n. induction n as [n ihn] using lt_wf_ind.
 intros ss len accessible. pose proof (nested_lex_accessible n ss len accessible) as lexacc.
 revert len accessible. induction lexacc as [ss lexacc ihlex]. intros len accessible.
 constructor. intro t. refine (nested_tree_rect' (fun t => nested_lpo_lt t _ -> Acc nested_lpo_lt t) (fun g ts iht => _) t). intro order0. unfold nested_lpo_lt in order0. rewrite nested_lpo_node in order0. revert order0.
 intros [above|[order children]%andb_true_iff]%orb_true_iff.
 - apply existsb_exists in above as [si [inside here]]. apply Forall_forall with (x:=si) in accessible; [|exact inside].
   apply orb_true_iff in here as [same|smaller].
   + apply nested_tree_eqb_eq in same. now subst.
   + exact (Acc_inv accessible smaller).
 - assert (accts : Forall (Acc nested_lpo_lt) ts).
   { apply Forall_forall. intros tj inside. apply forallb_forall with (x:=tj) in children; [|exact inside].
     exact (proj1 (Forall_forall _ _) iht tj inside children). }
   apply orb_true_iff in order as [lower|[same rest]%andb_true_iff].
   + apply Nat.ltb_lt in lower. exact (ihf g lower _ ts eq_refl accts).
   + apply Nat.eqb_eq in same. subst g. apply orb_true_iff in rest as [shorter|[samelen lex]%andb_true_iff].
     * apply Nat.ltb_lt in shorter. subst n. exact (ihn _ shorter ts eq_refl accts).
     * apply Nat.eqb_eq in samelen. apply ihlex; [repeat split; auto|lia|exact accts].
Qed.

Theorem nested_lpo_wf : well_founded nested_lpo_lt.
Proof. intro t. refine (nested_tree_rect' (Acc nested_lpo_lt) (fun f ss ih => _) t). exact (nested_lpo_node_accessible f _ ss eq_refl ih). Qed.


(** Erasure. Inductives are ranked by their position in the environment,
    constants sit just above the inductive declared before them. Inductive
    arguments survive only at parameters whose declared type is an arity;
    value parameters and indices are erased to a leaf. *)
Definition nested_leaf := nested_node 0 [].

Fixpoint nested_rank (declarations : Ast.Env.global_declarations) kn :=
 match declarations with
 | [] => 0
 | (name,_) :: declarations => if eqb name kn then S #|declarations| else nested_rank declarations kn
 end.

Fixpoint nested_arity_type (t : Ast.term) :=
 match t with
 | Ast.tProd _ _ b | Ast.tLetIn _ _ _ b => nested_arity_type b
 | Ast.tSort _ => true
 | _ => false
 end.

Definition nested_parameter_kinds declarations (ind : inductive) :=
 match template_inductive declarations ind with
 | None => []
 | Some (md,_) => List.rev (map (fun d => nested_arity_type d.(TemplateBasicAst.decl_type))
     (filter (fun d => match d.(TemplateBasicAst.decl_body) with None => true | Some _ => false end)
       md.(Ast.Env.ind_params)))
 end.

Fixpoint nested_erase declarations (t : Ast.term) : nested_tree :=
 match t with
 | Ast.tInd ind _ => nested_node (2 * nested_rank declarations ind.(inductive_mind)) []
 | Ast.tConst kn _ => nested_node (S (2 * nested_rank declarations kn)) []
 | Ast.tApp (Ast.tInd ind _) args =>
   nested_node (2 * nested_rank declarations ind.(inductive_mind))
     ((fix kinds mask args := match mask, args with
       | _, [] => []
       | true :: mask, a :: args => nested_erase declarations a :: kinds mask args
       | false :: mask, _ :: args => nested_leaf :: kinds mask args
       | [], _ :: args => nested_leaf :: kinds [] args
       end) (nested_parameter_kinds declarations ind) args)
 | Ast.tApp (Ast.tConst kn _) _ => nested_node (S (2 * nested_rank declarations kn)) []
 | Ast.tApp f _ => nested_node 0 [nested_erase declarations f]
 | Ast.tProd _ a b | Ast.tLambda _ a b => nested_node 0 [nested_erase declarations a; nested_erase declarations b]
 | Ast.tLetIn _ b ty t =>
   nested_node 0 [nested_erase declarations b; nested_erase declarations ty; nested_erase declarations t]
 | Ast.tCase _ _ _ brs => nested_node 0 (map (fun br => nested_erase declarations br.(Ast.bbody)) brs)
 | _ => nested_leaf
 end.

Definition nested_boundary declarations ind u args :=
 nested_erase declarations (Ast.mkApps (Ast.tInd ind u) args).

(** Boundaries: [None] is the root of an inspection, above every tree. *)
Definition nested_bound := option nested_tree.
Definition nested_bound_admits (bound : nested_bound) (next : nested_tree) :=
 match bound with None => true | Some limit => nested_lpo limit next end.
Definition nested_bound_lt (next bound : nested_bound) :=
 match next, bound with
 | Some next, None => True
 | Some next, Some limit => nested_lpo_lt next limit
 | None, _ => False
 end.

Lemma nested_bound_lt_wf : well_founded nested_bound_lt.
Proof.
 assert (trees : forall t, Acc nested_bound_lt (Some t)).
 { intro t. induction (nested_lpo_wf t) as [t _ ih]. constructor. intros [next|] lt; [|contradiction].
   exact (ih next lt). }
 intros [t|]; [exact (trees t)|]. constructor. intros [next|] lt; [exact (trees next)|contradiction].
Qed.

Lemma nested_bound_admits_lt bound next :
 nested_bound_admits bound next = true -> nested_bound_lt (Some next) bound.
Proof. destruct bound; cbn; trivial. Qed.
