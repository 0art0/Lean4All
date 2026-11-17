From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedPositivityPathOrder *)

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
From MetaRocq.Common Require Universes config Environment EnvironmentTyping.
From MetaRocq.Template Require AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateDirectPositivity TemplateIndCheck TemplateConstructorReadback.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConversionFoundations TemplateBlockReadback.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateOccurrence PCUICToTemplate.
From Partial Require Util Partial PFix.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction PCUICPositivitySpecification PCUICCases PCUICContextSubst PCUICCaseInstantiation PCUICUnivSubst PCUICSigmaCalculus.
From Stdlib Require Wf_nat ssreflect ssrbool.
From Equations Require Equations.
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv.
Import ListNotations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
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

(** * TemplateNestedPositivityReduction *)

(** Symbolic fields have structural invariants rather than typing judgments.
    Check exact constructor application at the selected projection/iota redex;
    the ordinary reducer otherwise relies on its typed-input contract for this.
    The guard follows only the selected reduction path, without a step budget. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateDirectPositivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Definition nested_template_constructor_count declarations ind c (args:list Ast.term) :=
 match template_constructor declarations ind c with
 | Some (md,cd) => Nat.eqb #|args| (md.(Ast.Env.ind_npars) + template_assumptions cd.(Ast.Env.cstr_args))
 | None => false
 end.
Fixpoint nested_template_reduction_guard declarations (t:Ast.term) : bool :=
 match t with
 | Ast.tApp f args =>
   match f,args with
   | Ast.tLambda _ _ _, _::_ => true
   | Ast.tFix ds idx,_ =>
     match template_fix_relevance ds idx, template_unfold false ds idx with
     | Some Relevant,Some(narg,_) =>
       match nth_error args narg with
       | Some arg => match AstUtils.decompose_app arg with
         | (Ast.tConstruct ind k _, arguments) => nested_template_constructor_count declarations ind k arguments
         | _ => match direct_positivity_select (nested_template_reduction_guard declarations) args narg with
           | Some valid => valid | None => true end
         end
       | None => true end
     | _,_ => true end
   | _,_ => nested_template_reduction_guard declarations f
   end
 | Ast.tCase ci p c _ =>
   let '(head,args) := AstUtils.decompose_app c in
   match head with
   | Ast.tConstruct ind k _ =>
     match template_inductive declarations ci.(ci_ind) with
     | Some(md,_) => Nat.eqb ci.(ci_npar) md.(Ast.Env.ind_npars) &&
       eqb (subst_instance p.(Ast.puinst)
         (Instance.of_level_instance (abstract_instance md.(Ast.Env.ind_universes)))) p.(Ast.puinst) &&
       Nat.eqb #|p.(Ast.pparams)| md.(Ast.Env.ind_npars) &&
       nested_template_constructor_count declarations ind k args
     | None => false end
   | _ => nested_template_reduction_guard declarations c end
 | Ast.tProj _ c =>
   let '(head,args) := AstUtils.decompose_app c in
   match head with
   | Ast.tConstruct ind k _ => nested_template_constructor_count declarations ind k args
   | Ast.tCoFix _ _ => true
   | _ => nested_template_reduction_guard declarations c end
 | _ => true
 end.
Definition nested_template_reduct declarations t :=
 if nested_template_reduction_guard declarations t then direct_positivity_reduct declarations t else None.
Lemma nested_template_reduct_selected declarations t result :
 nested_template_reduct declarations t=Some result ->
 direct_positivity_reduct declarations t=Some result.
Proof. unfold nested_template_reduct. destruct nested_template_reduction_guard; congruence. Qed.

(** Inside a container opening some active head is a fresh marker rather than
    an inductive of the block being checked. There the checker refuses to
    reduce a match, projection or fixpoint at the head of a field type: such a
    field computes its type by eliminating a value, possibly an argument of
    the opened container, and termination of the inspection would then depend
    on the termination of that recursion. Outside openings reductions are
    unrestricted, so ordinary positivity is unaffected. *)
Definition nested_opened kn (heads : list (inductive * Instance.t)) :=
 existsb (fun h => negb (eqb (fst h).(inductive_mind) kn)) heads.
(** Inside an opened container, unfolding a fixpoint is refused: recursion on a
    container argument is the case the termination argument cannot bound. Case
    and projection redexes stay allowed, since they compute on data the field
    itself builds, as in [lift_sorting] on [j_vass na t]. *)
Definition nested_elimination_head (t:Ast.term) :=
 match fst (AstUtils.decompose_app t) with
 | Ast.tFix _ _ => true
 | _ => false
 end.
Definition nested_inspection_reduct declarations kn heads t :=
 if nested_elimination_head t && nested_opened kn heads then None
 else nested_template_reduct declarations t.
Lemma nested_inspection_reduct_selected declarations kn heads t result :
 nested_inspection_reduct declarations kn heads t=Some result ->
 nested_template_reduct declarations t=Some result.
Proof. unfold nested_inspection_reduct. destruct (_ && _); congruence. Qed.
Lemma nested_inspection_reduct_unopened declarations kn heads t :
 nested_opened kn heads=false ->
 nested_inspection_reduct declarations kn heads t=nested_template_reduct declarations t.
Proof. intro closed. unfold nested_inspection_reduct. rewrite closed, andb_false_r. reflexivity. Qed.

(** * TemplateNestedPositivity *)

(** Executable container positivity on named, checked Template types.
    Reduction, constructor abstraction, fresh-name search and nested inspection
    all use rocq-partial. Natural-number arguments describe binders and arities;
    none is an execution budget. The established certified ordinary checker is
    kept separate until this worker's declarative correspondence is proved. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateDirectPositivity TemplateIndCheck TemplateConstructorReadback PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import MRMonadNotation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.

(** A quoted or imported recursive prefix controls nested openings.
    The minimum also bounds malformed unchecked metadata safely. *)
Definition nested_template_uniform_bound (md:Ast.Env.mutual_inductive_body):nat :=
 Nat.min md.(Ast.Env.ind_npars) md.(Ast.Env.ind_npars_rec).
Lemma nested_template_uniform_bound_parameters md:
 nested_template_uniform_bound md<=md.(Ast.Env.ind_npars).
Proof. apply Nat.le_min_l. Qed.
Lemma nested_template_uniform_bound_recorded md:
 nested_template_uniform_bound md<=md.(Ast.Env.ind_npars_rec).
Proof. apply Nat.le_min_r. Qed.

Definition nested_template_head := (inductive * Instance.t)%type.
Definition nested_template_absent kn depth t :=
  Ast.closedn depth t && template_no_ind_occ kn t.
(** A binder is recursive when its type mentions a name undeclared in the
    environment (the block being checked or an opened container's fresh
    marker); the requests carry one flag per enclosing binder (innermost
    first), the executable counterpart of [nested_rec_flags]. *)
Definition nested_template_declared (declarations : Ast.Env.global_declarations) (name : kername) : bool :=
  existsb (fun kd => eqb kd.1 name) declarations.
(** The checker tests declaredness against a set of the declared names,
    built once per run by the request dispatchers: scanning the declaration
    list at every binder dominated the inspection cost. *)
Definition nested_declared_set (declarations : Ast.Env.global_declarations) : KernameSet.t :=
  fold_left (fun set kd => KernameSet.add kd.1 set) declarations KernameSet.empty.
Lemma nested_declared_set_mem declarations name :
  KernameSet.mem name (nested_declared_set declarations) = nested_template_declared declarations name.
Proof.
  unfold nested_declared_set, nested_template_declared.
  enough (forall set, KernameSet.mem name (fold_left (fun set kd => KernameSet.add kd.1 set) declarations set) =
    KernameSet.mem name set || existsb (fun kd => eqb kd.1 name) declarations) as h.
  { rewrite h. now rewrite KernameSetFact.empty_b. }
  induction declarations as [|kd declarations ih]; intro set; cbn.
  - now rewrite orb_false_r.
  - rewrite ih, KernameSetFact.add_b.
    match goal with |- ((?b || _) || _) = _ => assert (hb : b = (kd.1 == name)); [|rewrite hb] end.
    + unfold KernameSetFact.eqb.
      destruct (eqb_spec kd.1 name) as [<-|ne];
        repeat match goal with |- context [if ?c then _ else _] => destruct c end;
        try contradiction; try reflexivity; symmetry; apply eqb_refl.
    + destruct (KernameSet.mem name set); cbn [orb];
        [now rewrite orb_true_r|rewrite orb_false_r; reflexivity].
Qed.
Definition nested_template_recursive_in (declared : KernameSet.t) (A : Ast.term) : bool :=
  negb (template_all_ind_occ (fun name => KernameSet.mem name declared) A).
Definition nested_template_recursive declarations (A : Ast.term) : bool :=
  nested_template_recursive_in (nested_declared_set declarations) A.
(** [t] mentions no recursive enclosing binder ([nested_capture_free_flags]). *)
Fixpoint nested_template_capture_free (rec : list bool) (k : nat) (t : Ast.term) : bool :=
  match rec with
  | [] => true
  | recursive :: rec =>
    (if recursive then template_noccur_plain k 1 t else true) && nested_template_capture_free rec (S k) t
  end.
(** Recursive flags are closed under dependency: a new binder is recursive
    when its type mentions an undeclared name or an earlier recursive binder
    ([nested_rec_flag]). *)
Definition nested_template_binder_flag_in (declared : KernameSet.t) (rec : list bool) (A : Ast.term) : bool :=
  nested_template_recursive_in declared A || negb (nested_template_capture_free rec 0 A).
Definition nested_template_binder_flag declarations rec (A : Ast.term) : bool :=
  nested_template_binder_flag_in (nested_declared_set declarations) rec A.
Definition nested_template_decl_flag_in (declared : KernameSet.t) (rec : list bool) (d : Ast.Env.context_decl) : bool :=
  nested_template_binder_flag_in declared rec d.(TemplateBasicAst.decl_type) ||
  match d.(TemplateBasicAst.decl_body) with
  | Some b => nested_template_binder_flag_in declared rec b
  | None => false
  end.
Fixpoint nested_template_rec_flags_ext (declared : KernameSet.t) (rec : list bool) (Δ : Ast.Env.context) : list bool :=
  match Δ with
  | [] => rec
  | d :: Δ => let fs := nested_template_rec_flags_ext declared rec Δ in nested_template_decl_flag_in declared fs d :: fs
  end.
Definition nested_template_instance (md : Ast.Env.mutual_inductive_body) :=
  Instance.of_level_instance (Universes.abstract_instance md.(Ast.Env.ind_universes)).

Fixpoint nested_template_prefix kn (args : list Ast.term) :=
 match args with
 | [] => 0
 | a :: args =>
   match nested_template_prefix kn args with
   | 0 => if template_no_ind_occ kn a then 0 else 1
   | S n => S (S n)
   end
 end.

Definition nested_template_source ind md (cd : Ast.Env.constructor_body) :=
 let u := nested_template_instance md in
 let params := md.(Ast.Env.ind_params) in
 let fields := name_block_context ind.(inductive_mind) 1 #|params| u cd.(Ast.Env.cstr_args) in
 let indices := map (name_inductive_block ind.(inductive_mind) 1
   (#|params| + #|fields|) u) cd.(Ast.Env.cstr_indices) in
 template_expand_lets params (template_products fields
   (Ast.mkApps (Ast.tInd ind u) (template_variables params #|fields| ++ indices))).

(** Expand parameter lets at the correct depth in every index declaration. *)
Definition nested_template_indices kn u params actual (indices : Ast.Env.context) :=
 let expanded := mapi (fun i d =>
   let depth := #|indices| - S i in
   TemplateBasicAst.map_decl (fun t => TemplateSyntaxSharing.shared_subst (template_extended_subst params 0) depth
     (TemplateSyntaxSharing.shared_lift (template_assumptions params) (depth + #|params|) t)) d) indices in
 let instantiated := template_subst_context (List.rev actual) 0
   (map (TemplateBasicAst.map_decl (subst_instance u)) expanded) in
 forallb (fun d => template_no_ind_occ kn d.(TemplateBasicAst.decl_type) &&
   match d.(TemplateBasicAst.decl_body) with
   | None => true | Some b => template_no_ind_occ kn b end) instantiated.

Inductive nested_template_request :=
| nt_argument (heads : list nested_template_head) (bound : nested_bound) (rec : list bool) (depth : nat) (t : Ast.term)
| nt_constructor (heads : list nested_template_head) (bound : nested_bound) (rec : list bool) (depth : nat)
    (head : inductive) (u : Instance.t) (reduce : bool) (t : Ast.term)
| nt_abstract (owner marker : inductive) (u : Instance.t) (nrec : nat)
    (parameters : list Ast.term) (t : Ast.term)
| nt_uniform (args parameters : list Ast.term)
| nt_fresh (candidate : kername) (heads : list nested_template_head)
    (args sources : list Ast.term).
Definition nested_template_response q : Type :=
 match q with nt_abstract _ _ _ _ _ _ => option Ast.term
 | nt_fresh _ _ _ _ => kername | _ => bool end.

Definition nested_template_call {C} q
 (next : nested_template_response q -> orec nested_template_request nested_template_response C) :=
 @o_rec nested_template_request nested_template_response C q next.

Definition nested_template_freshb declarations kn candidate (heads : list nested_template_head) args sources :=
 let missing := match template_lookup declarations candidate with None => true | _ => false end in
 missing && negb (eqb candidate kn) &&
 forallb (fun h => negb (eqb candidate (fst h).(inductive_mind))) heads &&
 forallb (template_no_ind_occ candidate) args && forallb (template_no_ind_occ candidate) sources.

Definition nested_template_fresh_body declarations kn candidate heads args sources :
 orec nested_template_request nested_template_response kername :=
 if nested_template_freshb declarations kn candidate heads args sources
   then o_ret candidate
   else nested_template_call (nt_fresh (MPdot candidate.1 "_nested", candidate.2) heads args sources) o_ret.

(** Formal recursive parameters are variables, lifted when crossing binders.
    Subterms independent of these variables and of the owner cannot acquire a
    recursive occurrence when actual parameters are substituted. *)
Definition nested_template_parameter_free parameters t :=
 forallb (fun parameter => match parameter with
   | Ast.tRel k => Ast.noccur_between k 1 t
   | _ => false end) parameters.

(** Normalize parameter-dependent subterms before instantiation: a reduction
    may discard a formal parameter that would otherwise appear negatively. *)
Definition nested_template_abstraction_shortcut owner parameters t :=
 template_no_ind_occ owner.(inductive_mind) t &&
 nested_template_parameter_free parameters t.

Definition nested_template_constructor_body declarations declared kn heads bound rec depth head u (reduce : bool) (t : Ast.term) :
 orec nested_template_request nested_template_response (bool) :=
match t with
   | Ast.tProd _ A B => nested_template_call (nt_argument heads bound rec depth A) (fun accepted =>
     if accepted then nested_template_call (nt_constructor heads bound (nested_template_binder_flag_in declared rec A :: rec) (S depth) head u reduce B) o_ret else o_ret false)
   | Ast.tLetIn _ b _ B => nested_template_call (nt_constructor heads bound rec depth head u reduce (TemplateSyntaxSharing.shared_subst0 [b] B)) o_ret
   | _ =>
     let '(h,args) := AstUtils.decompose_app t in
     let conclusion := match h with Ast.tInd i v => eqb i head && eqb v u &&
       forallb (nested_template_absent kn depth) args | _ => false end in
     if conclusion then o_ret true else if reduce then
       match nested_inspection_reduct declarations kn heads t with
       | Some reduct => nested_template_call (nt_constructor heads bound rec depth head u reduce reduct) o_ret
       | None => o_ret false end
     else o_ret false
   end.

(** * TemplateNestedPositivityFixfree *)

Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

(** * Fixpoint-free openings

    Inside an opened container the nested checker refuses to unfold a
    fixpoint-headed type ([nested_inspection_reduct]).  The declarative
    relation [nested_positive_argument] allows any [positivity_red] step, so
    the checker is complete only for derivations whose reduction steps under
    an opened container never start from such a type.  The checker also
    opens a container only when its erased boundary is below the boundary of
    the enclosing opening ([nested_bound_admits]).  These predicates state both
    conditions on a derivation, starting from the unbounded root; the
    specification itself is unchanged. *)

Section Fixfree.
Context {cf : checker_flags} (Σ : global_env_ext) (kn : kername) (md : mutual_inductive_body)
 (declarations : Ast.Env.global_declarations).

Definition nested_step_gated (heads : list nesting_head) (t : term) : bool :=
  nested_elimination_head (trans t) && nested_opened kn heads.

Fixpoint nested_reduction_fixfree heads {Γ t u} (r : positivity_reduction Σ Γ t u) : Prop :=
  match r with
  | pos_red_refl _ => True
  | pos_red_step t u v _ rest => nested_step_gated heads t = false /\ nested_reduction_fixfree heads rest
  end.

Fixpoint nested_argument_fixfree (bound : nested_bound) {heads Γ t} (d : nested_positive_argument Σ kn md heads Γ t) : Prop :=
  match d with
  | npa_closed _ _ _ _ | npa_recursive _ _ _ _ _ _ _ _ | npa_head _ _ _ _ _ _ _ => True
  | npa_product _ _ _ _ _ _ _ _ body => nested_argument_fixfree bound body
  | npa_let _ _ _ _ _ _ _ _ body => nested_argument_fixfree bound body
  | npa_up _ _ _ _ _ body => nested_argument_fixfree bound body
  | npa_upA _ _ _ _ _ body => nested_argument_fixfree bound body
  | npa_reduction heads _ _ _ r body =>
    @nested_reduction_fixfree heads _ _ _ r /\ nested_argument_fixfree bound body
  | npa_nested _ _ ind u args container _ nrec _ _ _ _ _ _ _ _ _ _ _ opened =>
    (nrec <= container.(ind_npars_rec) /\
     nested_bound_admits bound (nested_boundary declarations ind u (map trans args)) = true) /\
    forall marker h1 h2 h3 h4 h5 h6,
      (fix walk l (a : All _ l) : Prop :=
         match a with
         | All_nil => True
         | All_cons _ _ p rest =>
           nested_container_fixfree (Some (nested_boundary declarations ind u (map trans args))) (snd (projT2 p)) /\ walk _ rest
         end) _ (opened marker h1 h2 h3 h4 h5 h6)
  end
with nested_container_fixfree (bound : nested_bound) {heads Γ marker u t}
    (d : nested_positive_container Σ kn md heads Γ marker u t) : Prop :=
  match d with
  | npc_conclusion _ _ _ _ _ _ => True
  | npc_product _ _ _ _ _ _ _ _ _ domain body =>
    nested_argument_fixfree bound domain /\ nested_container_fixfree bound body
  | npc_let _ _ _ _ _ _ _ _ _ _ body => nested_container_fixfree bound body
  | npc_reduction heads _ _ _ _ _ r body =>
    @nested_reduction_fixfree heads _ _ _ r /\ nested_container_fixfree bound body
  end.

Definition nested_fixfree_argument bound heads Γ t : Prop :=
  exists p : nested_positive_argument Σ kn md heads Γ t, nested_argument_fixfree bound p.
Definition nested_fixfree_container bound heads Γ marker u t : Type :=
  { p : nested_positive_container Σ kn md heads Γ marker u t & nested_container_fixfree bound p }.

Fixpoint nested_outer_fixfree {i Γ t} (d : nested_positive_constructor Σ kn md i Γ t) : Prop :=
  match d with
  | npc_outer_conclusion _ _ => True
  | npc_outer_product _ _ _ _ _ domain body => nested_argument_fixfree None domain /\ nested_outer_fixfree body
  | npc_outer_let _ _ _ _ _ _ body => nested_outer_fixfree body
  end.
Definition nested_fixfree_constructor i Γ t : Type :=
  { p : nested_positive_constructor Σ kn md i Γ t & nested_outer_fixfree p }.

(** The container derivations of an opening, each with its fixpoint-free proof. *)
Lemma nested_fixfree_opening_pack {X} (B : X -> term -> Type) (F : term -> term) bound heads Γ marker u :
  forall l (a : All (fun cd => ∑ abstracted, B cd abstracted *
      nested_positive_container Σ kn md heads Γ marker u (F abstracted)) l),
  (fix walk l (a : All _ l) : Prop :=
     match a with
     | All_nil => True
     | All_cons _ _ p rest => nested_container_fixfree bound (snd (projT2 p)) /\ walk _ rest
     end) l a ->
  All (fun cd => ∑ abstracted, B cd abstracted * nested_fixfree_container bound heads Γ marker u (F abstracted)) l.
Proof.
  intros l a. induction a as [|x l [abstracted [source derivation]] rest ih]; cbn; intro free.
  - constructor.
  - destruct free as [here there]. constructor.
    + exists abstracted. exact (source, (derivation; here)).
    + exact (ih there).
Qed.

(** An ungated step reads the same reduct as the ungated checker. *)
Lemma nested_inspection_reduct_ungated decls heads t :
  nested_step_gated heads t = false ->
  nested_inspection_reduct decls kn heads (trans t) = nested_template_reduct decls (trans t).
Proof. intro g. unfold nested_step_gated in g. unfold nested_inspection_reduct. rewrite g. reflexivity. Qed.

(** Without an opened container the gate never fires. *)
Lemma nested_step_gated_unopened heads t : nested_opened kn heads = false -> nested_step_gated heads t = false.
Proof. intro closed. unfold nested_step_gated. rewrite closed. apply andb_false_r. Qed.

End Fixfree.

Section CFixfree.
Context {cf : checker_flags}
 (cmp : global_env_ext -> context -> term -> term -> term -> Type)
 (Σ : global_env_ext) (kn : kername) (md : mutual_inductive_body)
 (declarations : Ast.Env.global_declarations).

(** The same conditions on the typed comparison relation. *)
Fixpoint nested_cargument_fixfree (bound : nested_bound) {heads Γ t} (d : comparison_positive_argument cmp Σ kn md heads Γ t) : Prop :=
  match d with
  | cpa_closed _ _ _ _ | cpa_recursive _ _ _ _ _ _ _ _ | cpa_head _ _ _ _ _ _ _ => True
  | cpa_product _ _ _ _ _ _ _ _ body => nested_cargument_fixfree bound body
  | cpa_let _ _ _ _ _ _ _ _ body => nested_cargument_fixfree bound body
  | cpa_up _ _ _ _ _ body => nested_cargument_fixfree bound body
  | cpa_upA _ _ _ _ _ body => nested_cargument_fixfree bound body
  | cpa_reduction heads _ _ _ r body =>
    @nested_reduction_fixfree Σ kn heads _ _ _ r /\ nested_cargument_fixfree bound body
  | cpa_nested _ _ ind u args container _ nrec _ _ _ _ _ _ _ _ _ _ _ opened =>
    (nrec <= container.(ind_npars_rec) /\
     nested_bound_admits bound (nested_boundary declarations ind u (map trans args)) = true) /\
    forall marker h1 h2 h3 h4 h5 h6,
      (fix walk l (a : All _ l) : Prop :=
         match a with
         | All_nil => True
         | All_cons _ _ p rest =>
           nested_ccontainer_fixfree (Some (nested_boundary declarations ind u (map trans args))) (snd (projT2 p)) /\ walk _ rest
         end) _ (opened marker h1 h2 h3 h4 h5 h6)
  end
with nested_ccontainer_fixfree (bound : nested_bound) {heads Γ marker u t}
    (d : comparison_positive_container cmp Σ kn md heads Γ marker u t) : Prop :=
  match d with
  | cpc_conclusion _ _ _ _ _ _ => True
  | cpc_product _ _ _ _ _ _ _ _ _ domain body =>
    nested_cargument_fixfree bound domain /\ nested_ccontainer_fixfree bound body
  | cpc_let _ _ _ _ _ _ _ _ _ _ body => nested_ccontainer_fixfree bound body
  | cpc_reduction heads _ _ _ _ _ r body =>
    @nested_reduction_fixfree Σ kn heads _ _ _ r /\ nested_ccontainer_fixfree bound body
  end.

Definition nested_cfixfree_argument bound heads Γ t : Prop :=
  exists p : comparison_positive_argument cmp Σ kn md heads Γ t, nested_cargument_fixfree bound p.
Definition nested_cfixfree_container bound heads Γ marker u t : Type :=
  { p : comparison_positive_container cmp Σ kn md heads Γ marker u t & nested_ccontainer_fixfree bound p }.

Fixpoint nested_couter_fixfree {i Γ t} (d : comparison_positive_constructor cmp Σ kn md i Γ t) : Prop :=
  match d with
  | cpc_outer_conclusion _ _ => True
  | cpc_outer_product _ _ _ _ _ domain body => nested_cargument_fixfree None domain /\ nested_couter_fixfree body
  | cpc_outer_let _ _ _ _ _ _ body => nested_couter_fixfree body
  end.
Definition nested_cfixfree_constructor i Γ t : Type :=
  { p : comparison_positive_constructor cmp Σ kn md i Γ t & nested_couter_fixfree p }.

(** The container derivations of an opening, each with its fixpoint-free proof. *)
Lemma nested_cfixfree_opening_pack {X} (B : X -> term -> Type) (F : term -> term) bound heads Γ marker u :
  forall l (a : All (fun cd => ∑ abstracted, B cd abstracted *
      comparison_positive_container cmp Σ kn md heads Γ marker u (F abstracted)) l),
  (fix walk l (a : All _ l) : Prop :=
     match a with
     | All_nil => True
     | All_cons _ _ p rest => nested_ccontainer_fixfree bound (snd (projT2 p)) /\ walk _ rest
     end) l a ->
  All (fun cd => ∑ abstracted, B cd abstracted * nested_cfixfree_container bound heads Γ marker u (F abstracted)) l.
Proof.
  intros l a. induction a as [|x l [abstracted [source derivation]] rest ih]; cbn; intro free.
  - constructor.
  - destruct free as [here there]. constructor.
    + exists abstracted. exact (source, (derivation; here)).
    + exact (ih there).
Qed.

End CFixfree.

(** Completeness of the nested positivity checker is stated for blocks
    whose constructors have positivity derivations that never unfold a
    fixpoint inside an opened container. *)
Definition nested_block_fixfree {cf : checker_flags} cmp (Σ : global_env_ext) kn md declarations :=
 forall i body, nth_error md.(ind_bodies) i = Some body ->
  All (fun cd => nested_cfixfree_constructor cmp Σ kn md declarations i [] cd.(cstr_type)) body.(ind_ctors).

(** * TemplateNestedPositivityUniform *)

Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectPositivity PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

(** This relation records the head reductions chosen by raw uniform-parameter
    matching in [nested_raw_abstraction].
    Relating them to PCUIC reduction is a separate typed reflection obligation. *)
Inductive nested_uniform_reduction declarations : Ast.term -> Ast.term -> Type :=
| nur_refl t : nested_uniform_reduction declarations t t
| nur_step t next result : direct_positivity_reduct declarations t = Some next ->
    nested_uniform_reduction declarations next result ->
    nested_uniform_reduction declarations t result.

(** * TemplateNestedPositivityAbstraction *)

(** Erasure-level correctness of constructor abstraction. This intermediate
    grammar exposes original uniform arguments and every traversed field;
    reflection to the PCUIC abstraction judgment is a separate obligation. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectPositivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Inductive nested_raw_abstraction declarations owner marker u nrec :
 list Ast.term -> Ast.term -> Ast.term -> Type :=
| nra_closed parameters t : template_no_ind_occ owner.(inductive_mind) t ->
 nested_raw_abstraction declarations owner marker u nrec parameters t t
| nra_recursive parameters t args :
 AstUtils.decompose_app t = (Ast.tInd owner u,args) ->
 All2 (nested_uniform_reduction declarations) (firstn nrec args) parameters ->
 forallb (template_no_ind_occ owner.(inductive_mind)) args ->
 nested_raw_abstraction declarations owner marker u nrec parameters t
   (Ast.mkApps (Ast.tInd marker u) (skipn nrec args))
| nra_inductive parameters t ind v args output :
 AstUtils.decompose_app t = (Ast.tInd ind v,args) ->
 ind.(inductive_mind) <> owner.(inductive_mind) ->
 All2 (nested_raw_abstraction declarations owner marker u nrec parameters) args output ->
 nested_raw_abstraction declarations owner marker u nrec parameters t
   (Ast.mkApps (Ast.tInd ind v) output)
| nra_product parameters na A B A' B' :
 nested_raw_abstraction declarations owner marker u nrec parameters A A' ->
 nested_raw_abstraction declarations owner marker u nrec (map (TemplateSyntaxSharing.shared_lift 1 0) parameters) B B' ->
 nested_raw_abstraction declarations owner marker u nrec parameters (Ast.tProd na A B) (Ast.tProd na A' B')
| nra_lambda parameters na A B A' B' :
 nested_raw_abstraction declarations owner marker u nrec parameters A A' ->
 nested_raw_abstraction declarations owner marker u nrec (map (TemplateSyntaxSharing.shared_lift 1 0) parameters) B B' ->
 nested_raw_abstraction declarations owner marker u nrec parameters (Ast.tLambda na A B) (Ast.tLambda na A' B')
| nra_reduction parameters t next output :
 direct_positivity_reduct declarations t = Some next ->
 nested_raw_abstraction declarations owner marker u nrec parameters next output ->
 nested_raw_abstraction declarations owner marker u nrec parameters t output.

Lemma nested_ind_bind_assoc {A B C D} (a : A) (pre : A -> Prop)
 (post : forall q, B q -> Prop) (tree : orec A B C)
 (k : C -> orec A B D) (l : D -> orec A B (B a)) :
 orec_ind_step a pre post (orec_bind tree (fun x => orec_bind (k x) l)) ->
 orec_ind_step a pre post (orec_bind (orec_bind tree k) l).
Proof.
 induction tree as [x|P branch ih|q branch ih]; cbn.
 - trivial.
 - intros valid h. apply ih. apply valid.
 - intros [ready valid]. split; [exact ready|]. intros v good. apply ih. now apply valid.
Qed.

Lemma nested_raw_abstraction_absent declarations owner marker u nrec
 (different : marker.(inductive_mind) <> owner.(inductive_mind)) :
 forall parameters source output,
 nested_raw_abstraction declarations owner marker u nrec parameters source output ->
 template_no_ind_occ owner.(inductive_mind) output.
Proof.
 fix ih 4. intros parameters source output abstracted. destruct abstracted.
 - assumption.
 - rewrite template_no_ind_occ_mkApps. apply andb_and. split.
   + cbn [template_no_ind_occ]. apply ReflectEq.neqb. congruence.
   + eapply forallb_skipn. eassumption.
 - rewrite template_no_ind_occ_mkApps. apply andb_and. split.
   + cbn [template_no_ind_occ]. apply ReflectEq.neqb. congruence.
   + apply All_forallb. clear e. revert args output a. fix fields 3.
     intros args output mapped. destruct mapped; constructor.
     * eapply ih. eassumption.
     * eapply fields. eassumption.
 - apply andb_and. split; eapply ih; eassumption.
 - apply andb_and. split; eapply ih; eassumption.
 - eapply ih. eassumption.
Qed.

Section AbstractionWorker.
Context (declarations : Ast.Env.global_declarations) (kn : kername) (instance : Instance.t) (arities : list nat).
Definition nested_abstraction_pre q :=
 match q with nt_abstract _ _ _ _ _ _ | nt_uniform _ _ => True | _ => False end.
Definition nested_abstraction_post q : nested_template_response q -> Prop :=
 match q with
 | nt_abstract owner marker u nrec parameters source => fun result =>
     forall output, result = Some output -> squash (nested_raw_abstraction declarations owner marker u nrec parameters source output)
 | nt_uniform args parameters => fun accepted => accepted = true ->
     squash (All2 (nested_uniform_reduction declarations) args parameters)
 | _ => fun _ => True end.

End AbstractionWorker.

(** * TemplateNestedPositivityFresh *)

Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Lia Wf_nat.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Fixpoint nested_module_depth p :=
 match p with MPdot p _ => S (nested_module_depth p) | _ => 0 end.
Definition nested_name_depth (kn : kername) := nested_module_depth kn.1.
Definition nested_list_bound {A} (f : A -> nat) xs :=
 fold_right (fun x n => f x + n) 0 xs.

(** A finite syntactic bound, also strictly larger than each child bound. *)
Fixpoint nested_term_bound t := S (
 match t with
 | Ast.tEvar _ args => nested_list_bound nested_term_bound args
 | Ast.tCast t _ A | Ast.tProd _ t A | Ast.tLambda _ t A =>
   nested_term_bound t + nested_term_bound A
 | Ast.tLetIn _ b A t => nested_term_bound b + nested_term_bound A + nested_term_bound t
 | Ast.tApp f args => nested_term_bound f + nested_list_bound nested_term_bound args
 | Ast.tInd i _ | Ast.tConstruct i _ _ | Ast.tNat i _ => nested_name_depth i.(inductive_mind)
 | Ast.tCase ci p c brs => nested_name_depth ci.(ci_ind).(inductive_mind) +
   nested_list_bound nested_term_bound p.(Ast.pparams) +
   (match p.(Ast.pinvert) with Some indices => nested_list_bound nested_term_bound indices | None => 0 end) +
   nested_term_bound p.(Ast.preturn) +
   nested_term_bound c + nested_list_bound (fun b => nested_term_bound b.(Ast.bbody)) brs
 | Ast.tProj p c => nested_name_depth p.(proj_ind).(inductive_mind) + nested_term_bound c
 | Ast.tFix ds _ | Ast.tCoFix ds _ => nested_list_bound
   (fun d => nested_term_bound d.(TemplateBasicAst.dtype) + nested_term_bound d.(TemplateBasicAst.dbody)) ds
 | Ast.tArray _ arr def ty => nested_list_bound nested_term_bound arr +
   nested_term_bound def + nested_term_bound ty
 | _ => 0 end).

Lemma nested_list_bound_member {A} (f : A -> nat) xs x :
 In x xs -> f x <= nested_list_bound f xs.
Proof. unfold nested_list_bound. induction xs; cbn; intros member; [contradiction|]. destruct member; subst; [lia|]. specialize (IHxs H). lia. Qed.
Lemma nested_deeper_name a b : nested_name_depth b < nested_name_depth a ->
 negb (eqb a b) = true.
Proof. intro deeper. destruct (eqb a b) eqn:same; [apply eqb_eq in same; subst; lia|reflexivity]. Qed.

Lemma nested_term_bound_fresh t : forall name,
 nested_term_bound t < nested_name_depth name -> template_no_ind_occ name t = true.
Proof.
 induction t as [t ih] using (well_founded_induction (well_founded_ltof Ast.term nested_term_bound)).
 intros name bound. destruct t;
 try match goal with p : Ast.predicate Ast.term |- _ => destruct (Ast.pinvert p) eqn:inversion end;
 cbn [nested_term_bound] in bound; cbn [template_no_ind_occ];
 try match goal with h : Ast.pinvert _ = _ |- _ => rewrite h in bound |- *; cbn in bound |- * end;
 try reflexivity;
 repeat match goal with |- _ && _ = true => apply andb_true_iff; split end;
 try reflexivity;
 try (apply nested_deeper_name; lia);
 try (apply ih; unfold ltof; cbn [nested_term_bound];
     try match goal with h : Ast.pinvert _ = _ |- _ => rewrite h end; lia).
 all: apply forallb_forall; intros item member;
   lazymatch type of member with In item ?xs =>
     lazymatch type of bound with context[nested_list_bound ?f xs] =>
       pose proof (nested_list_bound_member f xs item member) as smaller
     end end;
   cbn in smaller;
   repeat match goal with |- _ && _ = true => apply andb_true_iff; split end;
   apply ih; unfold ltof; cbn [nested_term_bound];
     try match goal with h : Ast.pinvert _ = _ |- _ => rewrite h end; lia.
Qed.

Definition nested_fresh_bound (declarations : Ast.Env.global_declarations) kn
 (heads : list nested_template_head) args sources :=
 nested_name_depth kn + nested_list_bound (fun d => nested_name_depth d.1) declarations +
 nested_list_bound (fun h => nested_name_depth h.1.(inductive_mind)) heads +
 nested_list_bound nested_term_bound args + nested_list_bound nested_term_bound sources.

Lemma nested_lookup_deeper declarations candidate :
 nested_list_bound (fun d => nested_name_depth d.1) declarations < nested_name_depth candidate ->
 template_lookup declarations candidate = None.
Proof.
 unfold nested_list_bound. induction declarations as [|[name decl] declarations ih]; cbn [template_lookup template_shared_lookup template_equal_lookup template_lookup_list]; intro bound;
 [reflexivity|].
 destruct (eqb name candidate) eqn:same.
 - apply eqb_eq in same. subst name. cbn [fold_right fst] in bound. lia.
 - apply ih. cbn [fold_right fst] in bound |- *. lia.
Qed.

Lemma nested_freshb_deeper declarations kn candidate heads args sources :
 nested_fresh_bound declarations kn heads args sources < nested_name_depth candidate ->
 nested_template_freshb declarations kn candidate heads args sources = true.
Proof.
 unfold nested_fresh_bound, nested_template_freshb. intro bound.
 rewrite (nested_lookup_deeper declarations candidate ltac:(lia)). cbn.
 repeat match goal with |- _ && _ = true => apply andb_true_iff; split end.
 - apply nested_deeper_name. lia.
 - apply forallb_forall. intros h member.
   pose proof (nested_list_bound_member (fun h : inductive * Instance.t => nested_name_depth h.1.(inductive_mind)) heads h member) as smaller. cbn beta in smaller.
   apply nested_deeper_name. lia.
 - apply forallb_forall. intros t member.
   pose proof (nested_list_bound_member nested_term_bound args t member).
   apply nested_term_bound_fresh. lia.
 - apply forallb_forall. intros t member.
   pose proof (nested_list_bound_member nested_term_bound sources t member).
   apply nested_term_bound_fresh. lia.
Qed.

Section FreshWorker.
Context (declarations : Ast.Env.global_declarations) (kn : kername)
 (u : Instance.t) (arities : list nat).
Definition nested_fresh_pre q := match q with nt_fresh _ _ _ _ => True | _ => False end.
Definition nested_fresh_post q : nested_template_response q -> Prop :=
 match q with nt_fresh _ heads args sources => fun result =>
 nested_template_freshb declarations kn result heads args sources = true
 | _ => fun _ => True end.

End FreshWorker.

(** * TemplateNestedPositivityProperties *)

Import Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

(** The selected recursive prefix covers exactly the parameters which can
    contain the current block. Its length is metadata, not execution fuel. *)
Lemma nested_template_prefix_bound kn args :
 nested_template_prefix kn args <= #|args|.
Proof.
 induction args as [|a args ih]; cbn; [lia|].
 destruct (nested_template_prefix kn args); [destruct (template_no_ind_occ kn a)|]; lia.
Qed.

Lemma nested_template_prefix_suffix kn args :
 forallb (template_no_ind_occ kn) (skipn (nested_template_prefix kn args) args) = true.
Proof.
 induction args as [|a args ih]; [reflexivity|].
 cbn [nested_template_prefix].
 destruct (nested_template_prefix kn args) eqn:prefix.
 - destruct (template_no_ind_occ kn a) eqn:absent; cbn; cbn in ih;
   rewrite ?absent, ?ih; reflexivity.
 - cbn. exact ih.
Qed.

Lemma nested_template_prefix_minimal kn args n :
 forallb (template_no_ind_occ kn) (skipn n args) = true ->
 nested_template_prefix kn args <= n.
Proof.
 revert n. induction args as [|a args ih]; intros n absent; [cbn; lia|].
 destruct n as [|n].
 - cbn in absent. apply andb_prop in absent as [head tail].
   specialize (ih 0 tail). cbn [nested_template_prefix].
   assert (nested_template_prefix kn args = 0) by lia. rewrite H, head. lia.
 - cbn in absent. specialize (ih n absent). cbn [nested_template_prefix].
   destruct (nested_template_prefix kn args); [destruct (template_no_ind_occ kn a)|]; lia.
Qed.

Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Lemma nested_template_prefix_candidates lower upper candidate (bounded : lower <= upper) :
 In candidate (seq lower (S upper - lower)) <-> lower <= candidate <= upper.
Proof. rewrite in_seq. lia. Qed.

(** Every declaratively admissible prefix is enumerated; increasing the
    prefix also preserves the checked absence/closedness of the suffix. *)
Lemma nested_template_prefix_cover kn npars args chosen
 (within : chosen <= npars)
 (absent : forallb (template_no_ind_occ kn) (skipn chosen args) = true) :
 In chosen (seq (nested_template_prefix kn (firstn npars args))
   (S npars - nested_template_prefix kn (firstn npars args))).
Proof.
 assert (bound : nested_template_prefix kn (firstn npars args) <= npars).
 { eapply Nat.le_trans; [apply nested_template_prefix_bound|].
   rewrite length_firstn. lia. }
 apply (proj2 (nested_template_prefix_candidates _ _ _ bound)). split; [|exact within].
 apply nested_template_prefix_minimal. rewrite skipn_firstn_comm.
 generalize (npars - chosen) as count.
 revert absent. generalize (skipn chosen args).
 intros xs valid count. revert xs valid.
 induction count; intros [|x xs] valid; cbn; try reflexivity.
 cbn in valid. apply andb_prop in valid as [head tail].
 rewrite head. cbn. apply IHcount. exact tail.
Qed.

Lemma nested_template_prefix_suffix_monotone kn depth args lower upper
 (increases : lower <= upper)
 (valid : forallb (nested_template_absent kn depth) (skipn lower args) = true) :
 forallb (nested_template_absent kn depth) (skipn upper args) = true.
Proof.
 replace upper with ((upper - lower) + lower) by lia.
 rewrite <- (Stdlib.Lists.List.skipn_skipn (upper - lower) lower args).
 apply forallb_skipn. exact valid.
Qed.

(** * TemplateNestedPositivityAbstractionTotal *)

(** The computational descent visited by raw abstraction: head reduction and
    the children it inspects. Accessibility of this relation is a proof-only
    normalization premise; no bound is passed to the worker. *)
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectPositivity PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Module TemplateNestedPositivityAbstractionTotal.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Inductive nested_abstraction_descent declarations : Ast.term -> Ast.term -> Prop :=
| nad_product_domain na A B : nested_abstraction_descent declarations A (Ast.tProd na A B)
| nad_product_body na A B : nested_abstraction_descent declarations B (Ast.tProd na A B)
| nad_lambda_domain na A B : nested_abstraction_descent declarations A (Ast.tLambda na A B)
| nad_lambda_body na A B : nested_abstraction_descent declarations B (Ast.tLambda na A B)
| nad_argument t ind u args arg : AstUtils.decompose_app t=(Ast.tInd ind u,args) ->
 In arg args -> nested_abstraction_descent declarations arg t
| nad_reduction t next : direct_positivity_reduct declarations t=Some next ->
 nested_abstraction_descent declarations next t.

Lemma nested_abstraction_reduction_accessible declarations t :
 Acc(nested_abstraction_descent declarations) t ->
 Acc(fun next source=>direct_positivity_reduct declarations source=Some next) t.
Proof.
 intro accessible. induction accessible as [t children ih].
 constructor. intros next step. apply ih. now constructor.
Qed.

(** Structural accessibility for the inspected source shapes. *)
Lemma nested_accessible_product declarations na A B
 (dom:Acc(nested_abstraction_descent declarations) A)
 (body:Acc(nested_abstraction_descent declarations) B) :
 Acc(nested_abstraction_descent declarations)(Ast.tProd na A B).
Proof.
 constructor. intros next edge. depelim edge; try assumption; discriminate.
Qed.
Lemma nested_accessible_lambda declarations na A B
 (dom:Acc(nested_abstraction_descent declarations) A)
 (body:Acc(nested_abstraction_descent declarations) B) :
 Acc(nested_abstraction_descent declarations)(Ast.tLambda na A B).
Proof.
 constructor. intros next edge. depelim edge; try assumption; discriminate.
Qed.
Lemma nested_accessible_inductive declarations ind u args
 (children:All(Acc(nested_abstraction_descent declarations)) args) :
 Acc(nested_abstraction_descent declarations)(Ast.mkApps(Ast.tInd ind u) args).
Proof.
 constructor. intros next edge. remember(Ast.mkApps(Ast.tInd ind u) args) as source eqn:form in edge.
 destruct edge as [na A B|na A B|na A B|na A B|t ind' u' args' arg shape member|t next step].
 - destruct args;discriminate form.
 - destruct args;discriminate form.
 - destruct args;discriminate form.
 - destruct args;discriminate form.
 - subst t. rw (AstUtils.decompose_app_mkApps (Ast.tInd ind u) args ltac:(reflexivity)) in shape.
   injection shape as <- <- <-. destruct(All_In _ _ _ member children) as [accessible]. exact accessible.
 - subst t. destruct args; discriminate step.
Qed.
End TemplateNestedPositivityAbstractionTotal.
Export TemplateNestedPositivityAbstractionTotal.

(** * TemplateNestedPositivityAbstractionCandidates *)

(** Finite enumeration of every raw constructor abstraction. Owner-free syntax
    contributes its identity abstraction as well as the alternatives obtained
    by visiting children or selected reducts. Uniformity reuses the existing
    worker. Source accessibility proves termination, and list membership is
    equivalent to the original raw abstraction relation. No execution bound
    or normal-source hypothesis is used. This module supplies a fallback
    primitive; the public positivity worker is integrated separately. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectPositivity PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Module TemplateNestedPositivityAbstractionCandidates.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition nested_candidate_request := (list Ast.term * Ast.term)%type.
Definition nested_candidate_response (_:nested_candidate_request) := list Ast.term.
Definition nested_candidate_call {C} parameters t
 (next:list Ast.term -> orec nested_candidate_request nested_candidate_response C) :=
 @o_rec nested_candidate_request nested_candidate_response C (parameters,t) next.
Definition nested_candidate_pairs {A B C}(f:A->B->C)(left:list A)(right:list B) :=
 flat_map(fun x=>map(f x)right)left.
Fixpoint nested_candidate_arguments parameters args :
 orec nested_candidate_request nested_candidate_response (list(list Ast.term)) :=
 match args with
 | []=>o_ret [[]]
 | arg::args=>nested_candidate_call parameters arg(fun first=>
   orec_bind(nested_candidate_arguments parameters args)(fun rest=>
     o_ret(nested_candidate_pairs (@cons Ast.term)first rest)))
 end.
Lemma nested_candidate_lift_returns {A B C}(worker:forall a,orec A B(B a))(p:partial C)result :
 p ↦ result -> orec_returns worker (o_lift p) result.
Proof.
 intros [domain computed]. unfold o_lift. apply returns_guard with(h:=domain).
 rw(computed domain). constructor.
Qed.
Lemma nested_candidate_pairs_member {A B C}(f:A->B->C)left right result :
 In result(nested_candidate_pairs f left right) <->
 exists x y, In x left /\ In y right /\ result=f x y.
Proof.
 unfold nested_candidate_pairs. rw in_flat_map. split.
 - intros[x [member mapped]]. apply in_map_iff in mapped as [y [same present]].
   exists x,y. repeat split; auto.
 - intros[x [y [member [present same]]]]. exists x. split; [exact member|].
   subst result. now apply in_map.
Qed.
Lemma nested_candidate_pairs_All {A B C}(P:A->Type)(Q:B->Type)(R:C->Type)
 (f:A->B->C)left right : All P left -> All Q right ->
 (forall x y,P x -> Q y -> R(f x y)) -> All R(nested_candidate_pairs f left right).
Proof.
 intros first second combine. induction first as [|x xs hx first ih]; unfold nested_candidate_pairs in *; cbn.
 - constructor.
 - apply All_app_inv; [|exact ih]. apply All_map.
   eapply All_impl; [exact second|]. intros y hy. now apply combine.
Qed.
Section Soundness.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)
 (arities:list nat)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Let relation:=nested_raw_abstraction declarations owner marker u nrec.
Definition nested_candidate_post(q:nested_candidate_request)(results:nested_candidate_response q) : Prop :=
 ∥All(relation q.1 q.2)results∥.
Lemma nested_candidate_add_identity parameters source results :
 All(relation parameters source)results ->
 nested_candidate_post(parameters,source)
 ((if template_no_ind_occ owner.(inductive_mind)source then [source] else [])++results).
Proof.
 intro checked. apply sq,All_app_inv; [|exact checked].
 destruct(template_no_ind_occ owner.(inductive_mind)source)eqn:absent; constructor.
 - now apply nra_closed.
 - constructor.
Qed.
Lemma nested_candidate_args_sound parameters args a
 (k:list(list Ast.term)->orec nested_candidate_request nested_candidate_response(nested_candidate_response a)) :
 (forall results,All(All2(relation parameters)args)results ->
   orec_ind_step a (fun _=>True)nested_candidate_post(k results)) ->
 orec_ind_step a (fun _=>True)nested_candidate_post(orec_bind(nested_candidate_arguments parameters args)k).
Proof.
 revert k. induction args as [|arg args ih]; intros k accepted;
 cbn[nested_candidate_arguments nested_candidate_call orec_bind orec_ind_step].
 - apply accepted. constructor; constructor.
 - split; [exact I|]. intros results [checked].
   apply nested_ind_bind_assoc. apply ih. intros tails ready. apply accepted.
   eapply nested_candidate_pairs_All; [exact checked|exact ready|].
   intros x xs head tail. now constructor.
Qed.
End Soundness.
Lemma nested_candidate_lift_inv {A B C}(worker:forall a,orec A B(B a))(p:partial C)result :
 orec_returns worker(o_lift p)result -> p ↦ result.
Proof.
 intro execution. unfold o_lift in execution. depelim execution.
 apply(proj2(hasdef_equiv _ _ h)). now apply orec_returns_ret_inv in execution.
Qed.
End TemplateNestedPositivityAbstractionCandidates.
Export TemplateNestedPositivityAbstractionCandidates.

(** * TemplateNestedPositivityCandidateSearch *)

(** Prefer the existing abstraction output, then search all finite alternatives
    if its field check rejects. Success is equivalent to an admissible output
    whose field check accepts, assuming those checks terminate. The preferred
    success lemma needs no accessibility or fallback-termination premise. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectPositivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Module TemplateNestedPositivityCandidateSearch.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_returns_functional {Q R}(worker:forall q:Q,orec Q R(R q)) {C} tree (x y:C) :
 orec_returns worker tree x -> orec_returns worker tree y -> x=y.
Proof.
 intros first. induction first in y |- *; intro second; depelim second; try reflexivity.
 - assert(h=h0)as same by apply isprop. subst h0. now apply IHfirst.
 - assert(value=value0)as same by (eapply graph_functional; eassumption).
   subst value0. now apply IHfirst.
Qed.
Fixpoint nested_candidate_search {Q R}(check:Ast.term->orec Q R bool)(candidates:list Ast.term) :orec Q R bool:=
 match candidates with
 | []=>o_ret false
 | candidate::rest=>orec_bind(check candidate)(fun accepted=>
     if accepted then o_ret true else nested_candidate_search check rest)
 end.
Section Search.
Context {Q:Type}{R:Q->Type}(worker:forall q,orec Q R(R q))
 (check:Ast.term->orec Q R bool).
Lemma nested_candidate_search_total candidates :
 All(fun candidate=>exists accepted,orec_returns worker(check candidate)accepted)candidates ->
 exists accepted,orec_returns worker(nested_candidate_search check candidates)accepted.
Proof.
 intro ready. induction ready as [|candidate candidates [accepted checked] ready [tail rest]].
 - exists false. constructor.
 - cbn[nested_candidate_search]. destruct accepted.
   + exists true. eapply orec_returns_bind; [exact checked|constructor].
   + exists tail. eapply orec_returns_bind; eassumption.
Qed.
Lemma nested_candidate_search_sound candidates :
 orec_returns worker(nested_candidate_search check candidates)true ->
 exists candidate,In candidate candidates /\ orec_returns worker(check candidate)true.
Proof.
 induction candidates as [|candidate candidates ih]; cbn[nested_candidate_search]; intro execution.
 - apply orec_returns_ret_inv in execution. discriminate.
 - apply orec_returns_bind_inv in execution as [accepted [checked rest]]. destruct accepted.
   + exists candidate. split; [now left|exact checked].
   + destruct(ih rest)as[output [member accepted]]. exists output. split; [now right|exact accepted].
Qed.
Lemma nested_candidate_search_complete candidates
 (ready:All(fun candidate=>exists accepted,orec_returns worker(check candidate)accepted)candidates) candidate
 (member:In candidate candidates)(accepted:orec_returns worker(check candidate)true) :
 orec_returns worker(nested_candidate_search check candidates)true.
Proof.
 induction ready as [|head rest [value checked] ready ih]; [contradiction|].
 cbn[nested_candidate_search]. eapply orec_returns_bind; [exact checked|]. destruct value; [constructor|].
 destruct member as [same|member].
 - subst head. pose proof(nested_returns_functional worker _ _ _ checked accepted). discriminate.
 - now apply ih.
Qed.
End Search.
Section Fallback.
Context {Q:Type}{R:Q->Type}(worker:forall q,orec Q R(R q))
 (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat)
 (owner marker:inductive)(u:Instance.t)(nrec:nat)(parameters:list Ast.term)(source:Ast.term)
 (check:Ast.term->orec Q R bool).
Let abstraction:=nested_raw_abstraction declarations owner marker u nrec parameters source.
End Fallback.
Section Preferred.
Context {Q:Type}{R:Q->Type}(worker:forall q,orec Q R(R q))
 (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat)
 (owner marker:inductive)(u:Instance.t)(nrec:nat)(parameters:list Ast.term)(source:Ast.term)
 (check:Ast.term->orec Q R bool).
Let abstraction:=nested_raw_abstraction declarations owner marker u nrec parameters source.
Context(accessible:Acc(nested_abstraction_descent declarations)source)
 (fields:forall output,abstraction output -> exists accepted,orec_returns worker(check output)accepted).
End Preferred.

(** Keep lifted computations opaque while proving recursive-worker invariants. *)
Lemma nested_candidate_lift_ind {Q R} q pre post {A}(p:partial A)
 (k:A->orec Q R(R q)) :
 (forall result,p ↦ result -> orec_ind_step q pre post(k result)) ->
 orec_ind_step q pre post(orec_bind(o_lift p)k).
Proof.
 intro checked. cbn[o_lift orec_bind orec_ind_step]. intro domain.
 apply checked. apply(proj2(hasdef_equiv _ _ domain)). reflexivity.
Qed.
End TemplateNestedPositivityCandidateSearch.
Export TemplateNestedPositivityCandidateSearch.

(** * TemplateNestedPositivityExhaustive *)

Set Default Goal Selector "1".
(** Recursive positivity with the certified preferred-abstraction fallback.
    All opening restrictions and reduction guards are shared with the original
    worker. Candidate alternatives are inspected recursively by this worker. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateIndCheck TemplateConversion TemplateDirectPositivity PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
(** Parameterize only the constructor-abstraction policy. Both policies use
    the same container guards, prefix enumeration, and field inspection. *)
Definition nested_constructor_search:=inductive->inductive->Ast.Env.mutual_inductive_body->
 nat->list Ast.term->Ast.term->
 (Ast.term->orec nested_template_request nested_template_response bool)->
 orec nested_template_request nested_template_response bool.
(** Opening keeps the nonuniform parameters abstract: only the first [nrec]
    actual parameters are substituted, the remaining ones become variables of
    an opened context pushed on top of the request context (see
    [nested_open_context] in the specification). *)
Fixpoint nested_template_smash (acc ctx : Ast.Env.context) : Ast.Env.context :=
  match ctx with
  | [] => acc
  | d :: ctx => match d.(TemplateBasicAst.decl_body) with
    | Some b => nested_template_smash (template_subst_context [b] 0 acc) ctx
    | None => nested_template_smash (acc ++ [d]) ctx
    end
  end.
Definition nested_template_open_context u (md:Ast.Env.mutual_inductive_body) nrec actual : Ast.Env.context :=
  template_subst_context (List.rev (firstn nrec actual)) 0
    (TemplateBasicAst.map_context (subst_instance u)
      (firstn (md.(Ast.Env.ind_npars) - nrec) (nested_template_smash [] md.(Ast.Env.ind_params)))).
Definition nested_template_open_flags declarations u md nrec actual rec : list bool :=
  nested_template_rec_flags_ext (nested_declared_set declarations) rec
    (nested_template_open_context u md nrec actual).
Definition nested_template_open_arguments (md:Ast.Env.mutual_inductive_body) nrec actual : list Ast.term :=
  map (TemplateSyntaxSharing.shared_lift0 (md.(Ast.Env.ind_npars) - nrec)) (firstn nrec actual) ++
  map Ast.tRel (List.rev (seq 0 (md.(Ast.Env.ind_npars) - nrec))).
Fixpoint nested_exhaustive_constructors_with declarations (search:nested_constructor_search) heads bound rec depth ind marker u md nrec actual sources :
 orec nested_template_request nested_template_response bool :=
 match sources with
 | []=>o_ret true
 | source::sources=>
   let formal:=firstn nrec(map Ast.tRel(List.rev(seq 0 md.(Ast.Env.ind_npars)))) in
   orec_bind(search ind marker md nrec formal source
     (fun abstracted=>nested_template_call(nt_constructor((marker,u)::heads) bound
       (nested_template_open_flags declarations u md nrec actual rec)
       (md.(Ast.Env.ind_npars) - nrec + depth) marker u true
       (TemplateSyntaxSharing.shared_subst0(List.rev (nested_template_open_arguments md nrec actual))(subst_instance u abstracted)))o_ret))
     (fun accepted=>if accepted then nested_exhaustive_constructors_with declarations search
        heads bound rec depth ind marker u md nrec actual sources else o_ret false)
 end.
Fixpoint nested_exhaustive_prefixes_with declarations search heads bound rec depth ind marker u md actual sources candidates :
 orec nested_template_request nested_template_response bool :=
 match candidates with
 | [] => o_ret false
 | nrec :: candidates =>
   orec_bind (nested_exhaustive_constructors_with declarations search heads bound rec depth ind marker u md nrec actual sources)
    (fun accepted => if accepted then o_ret true else
      nested_exhaustive_prefixes_with declarations search heads bound rec depth ind marker u md actual sources candidates)
 end.

Definition nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args :
 orec nested_template_request nested_template_response bool :=
 match template_inductive declarations ind with
 | None => o_ret false
 | Some (md,body) =>
   let actual := firstn md.(Ast.Env.ind_npars) args in
   let nrec := nested_template_prefix kn actual in
   let singleton := match md.(Ast.Env.ind_bodies) with [_] => true | _ => false end in
   if singleton && Nat.eqb ind.(inductive_ind) 0 && negb (eqb ind.(inductive_mind) kn) &&
     Nat.eqb md.(Ast.Env.ind_npars) (template_assumptions md.(Ast.Env.ind_params)) &&
     Nat.eqb #|args| (md.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices)) &&
     nested_template_indices kn u md.(Ast.Env.ind_params) actual body.(Ast.Env.ind_indices) &&
     forallb (nested_template_absent kn depth) (skipn nrec args) &&
     Ast.closedn depth (Ast.mkApps (Ast.tInd ind u) args)
   then if nested_bound_admits bound (nested_boundary declarations ind u args) then
     if nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) then
     let sources := map (nested_template_source ind md) body.(Ast.Env.ind_ctors) in
     nested_template_call (nt_fresh (kn.1, (kn.2 ++ "_nested")%bs) heads args sources) (fun name =>
       nested_exhaustive_prefixes_with declarations search heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd name 0) u md actual sources
         (seq nrec (S (nested_template_uniform_bound md) - nrec)))
     else o_ret false
     else o_ret false
   else o_ret false
 end.

Definition nested_exhaustive_argument_body_with declarations declared kn block_instance arities search heads bound rec depth t :
 orec nested_template_request nested_template_response (bool) :=
if nested_template_absent kn depth t then o_ret true else
   match t with
   | Ast.tProd _ A B => if nested_template_absent kn depth A
     then nested_template_call (nt_argument heads bound (nested_template_binder_flag_in declared rec A :: rec) (S depth) B) o_ret else o_ret false
   | Ast.tLetIn _ b _ B => nested_template_call (nt_argument heads bound rec depth (TemplateSyntaxSharing.shared_subst0 [b] B)) o_ret
   | _ =>
     let '(head,args) := AstUtils.decompose_app t in
     match head with
     | Ast.tInd ind u =>
       if existsb (fun h => eqb h (ind,u)) heads then
         o_ret (forallb (nested_template_absent kn depth) args)
       else if eqb ind.(inductive_mind) kn then
         o_ret (direct_positive_occurrence kn block_instance arities t &&
           forallb (nested_template_absent kn depth) args)
       else nested_exhaustive_open_with declarations kn search heads bound rec depth ind u args
     | _ => match nested_inspection_reduct declarations kn heads t with
       | Some reduct => nested_template_call (nt_argument heads bound rec depth reduct) o_ret
       | None => o_ret false end
     end
   end.

(** * TemplateNestedPositivityExecutionPost *)

(** Postconditions for partial executions with an independent result predicate.
    These rules establish rejection/acceptance properties of completed runs;
    they do not assert termination. Candidate coverage therefore needs neither
    a source-normality premise nor accessibility of unexplored field calls. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Post.
Context {Q:Type}{R:Q->Type}(recursive_post:forall q,R q->Prop).
Fixpoint nested_orec_post {A}(tree:orec Q R A)(post:A->Prop):Prop:=
 match tree with
 | o_ret value=>post value
 | o_grd P k=>forall h,nested_orec_post(k h)post
 | o_rec q k=>True /\ forall value,recursive_post q value -> nested_orec_post(k value)post
 end.
Lemma nested_orec_post_true {A}(tree:orec Q R A):nested_orec_post tree(fun _=>True).
Proof. induction tree;cbn;[exact I|intro;apply H|split;[exact I|intros;apply H]]. Qed.
Lemma nested_orec_post_weaken {A}(tree:orec Q R A)(P P':A->Prop):
 nested_orec_post tree P ->(forall a,P a->P' a)->nested_orec_post tree P'.
Proof.
 induction tree;cbn;intros ready imply.
 - now apply imply.
 - intro h. eapply H;[apply ready|exact imply].
 - split;[exact I|]. intros value checked. eapply H;[exact(proj2 ready value checked)|exact imply].
Qed.
Lemma nested_orec_post_forall {A B}(tree:orec Q R A)(P:B->A->Prop):
 (forall b,nested_orec_post tree(P b))->nested_orec_post tree(fun a=>forall b,P b a).
Proof.
 induction tree;cbn;intro ready.
 - exact ready.
 - intro h. apply H. intro b. exact(ready b h).
 - split;[exact I|]. intros value checked. apply H. intro b. exact(proj2(ready b)value checked).
Qed.
Lemma nested_orec_post_bind {A B}(tree:orec Q R A)(k:A->orec Q R B)(P:A->Prop)(post:B->Prop):
 nested_orec_post tree P ->(forall a,P a->nested_orec_post(k a)post)->
 nested_orec_post(orec_bind tree k)post.
Proof.
 induction tree;cbn;intros ready next.
 - exact(next _ ready).
 - intro h. eapply H;[apply ready|exact next].
 - split;[exact I|]. intros value checked. eapply H;[exact(proj2 ready value checked)|exact next].
Qed.
Lemma nested_orec_post_lift {A}(p:partial A)(post:A->Prop):
 (forall value,p ↦ value->post value)->nested_orec_post(o_lift p)post.
Proof.
 intro valid. cbn[o_lift nested_orec_post]. intro domain.
 apply valid. apply(proj2(hasdef_equiv _ _ domain)). reflexivity.
Qed.
Lemma nested_orec_post_ind q (tree:orec Q R(R q)):
 nested_orec_post tree(recursive_post q) -> orec_ind_step q(fun _=>True)recursive_post tree.
Proof. induction tree;cbn;[trivial|intros ready h;apply H,ready|intros[_ ready];split;[exact I|intros;apply H;now apply ready]]. Qed.
End Post.
Section Candidate.
Context {Q:Type}{R:Q->Type}(post:forall q,R q->Prop)
 (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat)
 (owner marker:inductive)(u:Instance.t)(nrec:nat)(parameters:list Ast.term)(source:Ast.term)
 (check:Ast.term->orec Q R bool).
Lemma nested_candidate_search_post candidates output:
 In output candidates -> nested_orec_post post(check output)(fun result=>result=true)->
 nested_orec_post post(nested_candidate_search check candidates)(fun result=>result=true).
Proof.
 induction candidates as[|head tail ih];intros member checked;[contradiction|].
 cbn[nested_candidate_search]. destruct member as[<-|member].
 - eapply nested_orec_post_bind;[exact checked|]. intros result ->. reflexivity.
 - eapply nested_orec_post_bind;[apply nested_orec_post_true|]. intros[|]unused;[reflexivity|]. now apply ih.
Qed.
End Candidate.

(** * TemplateNestedPositivityCaptureBridge *)

Set Default Goal Selector "1".
(** Bridges between the executable capture test of the nested checker
    ([nested_template_recursive], [nested_template_capture_free]) and the
    specification's [rc_notin] condition ([nested_recursive_decl],
    [nested_capture_free_flags]): under the translation of the environment
    the declared names agree, hence so do the recursive binders and the
    capture test on translated terms. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import BasicAst Universes Kernames Common.Environment EnvironmentTyping.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICPositivitySpecification.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate PCUICToTemplateOccurrence.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Lemma nested_template_declared_translated ds raw name :
  trans_global_decls ds = Some raw ->
  nested_template_declared raw name = match lookup_global ds name with Some _ => true | None => false end.
Proof.
  revert raw. induction ds as [|[kn d] ds ih]; intros raw translated.
  - cbn in translated. injection translated as <-. reflexivity.
  - unfold trans_global_decls in translated. cbn [map map_option_out option_map fst snd] in translated.
    destruct (trans_global_decl kn d) as [rd|] eqn:decl; cbn [option_map] in translated; [|discriminate].
    destruct (map_option_out _) as [rs|] eqn:tail; [|discriminate].
    injection translated as <-. cbn [nested_template_declared existsb lookup_global fst].
    destruct (eqb_spec name kn) as [->|ne]; [now rw eqb_refl|].
    destruct (eqb_spec kn name) as [e|_]; [now destruct ne|].
    cbn. exact (ih _ tail).
Qed.

Lemma nested_template_declared_spec Σ raw name :
  trans_global_decls Σ.(declarations) = Some raw ->
  nested_template_declared raw name = nested_declared Σ name.
Proof. intro translated. unfold nested_declared, lookup_env. now apply nested_template_declared_translated. Qed.

Lemma nested_template_recursive_spec Σ raw na s A :
  trans_global_decls Σ.(declarations) = Some raw ->
  nested_template_recursive raw (trans A) = nested_recursive_decl Σ (vass na s A).
Proof.
  intro translated. unfold nested_template_recursive, nested_template_recursive_in, nested_recursive_decl. cbn.
  rw all_ind_occ_trans. f_equal. apply all_ind_occ_ext. intro name.
  rw nested_declared_set_mem. now apply nested_template_declared_spec.
Qed.

Lemma nested_template_capture_free_spec flags k t :
  nested_template_capture_free flags k (trans t) = nested_capture_free_flags flags k t.
Proof.
  induction flags as [|r flags ih] in k |- *; cbn; [reflexivity|].
  rw ih noccur_plain_trans. reflexivity.
Qed.

(** Completeness sections only know a [template_environment_view]; they take
    the agreement of declared names as an explicit hypothesis, discharged at
    the kernel level by [nested_declared_agree_translated]. *)
Definition nested_declared_agree declarations (Σ : global_env_ext) :=
  forall name, nested_template_declared declarations name = nested_declared Σ name.

Lemma nested_declared_agree_translated (Σ : global_env_ext) raw :
  trans_global_decls Σ.1.(declarations) = Some raw -> nested_declared_agree raw Σ.
Proof. intros translated name. exact (nested_template_declared_spec Σ raw name translated). Qed.

Lemma nested_template_recursive_agree declarations Σ (agree : nested_declared_agree declarations Σ) na s A :
  nested_template_recursive declarations (trans A) = nested_recursive_decl Σ (vass na s A).
Proof.
  unfold nested_template_recursive, nested_template_recursive_in, nested_recursive_decl. cbn.
  rw all_ind_occ_trans. f_equal. apply all_ind_occ_ext. intro name. rw nested_declared_set_mem. exact (agree name).
Qed.

(** Extending the context by an assumption extends the recursiveness flags by the
    template test of its translated type. *)
Lemma nested_template_binder_flag_agree declarations Σ (agree : nested_declared_agree declarations Σ) flags na s A :
  nested_template_binder_flag declarations flags (trans A) = nested_rec_flag Σ flags (vass na s A).
Proof.
  unfold nested_template_binder_flag, nested_template_binder_flag_in, nested_rec_flag. cbn.
  rw orb_false_r nested_template_capture_free_spec.
  change (nested_template_recursive declarations (trans A) || negb (nested_capture_free_flags flags 0 A) =
    nested_recursive_decl Σ (vass na s A) || negb (nested_capture_free_flags flags 0 A)).
  now rw (nested_template_recursive_agree declarations Σ agree na s A).
Qed.

Lemma nested_template_binder_flag_spec (Σ : global_env_ext) raw
 (tr : trans_global_decls Σ.1.(declarations) = Some raw) flags na s A :
  nested_template_binder_flag raw flags (trans A) = nested_rec_flag Σ flags (vass na s A).
Proof. exact (nested_template_binder_flag_agree raw Σ (nested_declared_agree_translated Σ raw tr) flags na s A). Qed.

Lemma nested_rec_flags_translated_extend (Σ : global_env_ext) raw
 (tr : trans_global_decls Σ.1.(declarations) = Some raw) Γ na s A :
 nested_template_binder_flag raw (nested_rec_flags Σ Γ) (trans A) :: nested_rec_flags Σ Γ = nested_rec_flags Σ (vass na s A :: Γ).
Proof. cbn. f_equal. exact (nested_template_binder_flag_spec Σ raw tr _ na s A). Qed.

Lemma nested_rec_flags_agree_extend declarations Σ (agree : nested_declared_agree declarations Σ) Γ na s A :
 nested_template_binder_flag declarations (nested_rec_flags Σ Γ) (trans A) :: nested_rec_flags Σ Γ = nested_rec_flags Σ (vass na s A :: Γ).
Proof. cbn. f_equal. exact (nested_template_binder_flag_agree declarations Σ agree _ na s A). Qed.

(** Translation of the opened (nonuniform) parameter context. *)
Lemma nested_template_smash_trans acc ctx :
  nested_template_smash (trans_local acc) (trans_local ctx) = trans_local (smash_context acc ctx).
Proof.
  induction ctx as [|[na [b|] A s] ctx ih] in acc |- *; cbn [trans_local map nested_template_smash smash_context].
  - reflexivity.
  - change (nested_template_smash (template_subst_context [trans b] 0 (trans_local acc))
      (trans_local ctx) = trans_local (smash_context (subst_context [b] 0 acc) ctx)).
    rewrite -(TemplateConversionFoundations.TemplateConversionContexts.trans_subst_context [b] 0 acc). exact (ih _).
  - change (nested_template_smash (trans_local acc ++ [trans_decl (vass na s A)])
      (trans_local ctx) = trans_local (smash_context (acc ++ [vass na s A]) ctx)).
    specialize (ih (acc ++ [vass na s A])). unfold trans_local in *.
    rewrite map_app in ih. exact ih.
Qed.

Lemma nested_template_open_context_trans (raw:Ast.Env.mutual_inductive_body) md u nrec args
  (params:raw.(Ast.Env.ind_params) = trans_local md.(ind_params))
  (npars:raw.(Ast.Env.ind_npars) = md.(ind_npars)) :
  nested_template_open_context u raw nrec (map trans args) =
  trans_local (nested_open_context u md nrec args).
Proof.
  unfold nested_template_open_context, nested_open_context.
  rewrite TemplateConversionFoundations.TemplateConversionContexts.trans_subst_context TemplateConversionFoundations.TemplateConversionContexts.trans_local_subst_instance params npars.
  have smash := nested_template_smash_trans [] md.(ind_params). cbn in smash. rewrite smash.
  rewrite firstn_map map_rev. f_equal.
  unfold trans_local. now rewrite firstn_map.
Qed.

Lemma nested_template_recursive_decl_agree declarations Σ (agree : nested_declared_agree declarations Σ) d :
  nested_template_recursive declarations (trans d.(decl_type)) = nested_recursive_decl Σ d.
Proof.
  unfold nested_template_recursive, nested_template_recursive_in, nested_recursive_decl.
  rewrite all_ind_occ_trans. f_equal. apply all_ind_occ_ext. intro name. rewrite nested_declared_set_mem. exact (agree name).
Qed.

Lemma nested_template_decl_flag_agree declarations Σ (agree : nested_declared_agree declarations Σ) flags d :
  nested_template_decl_flag_in (nested_declared_set declarations) flags (trans_decl d) = nested_rec_flag Σ flags d.
Proof.
  destruct d as [na b A sd]. unfold nested_template_decl_flag_in. cbn.
  pose proof (nested_template_binder_flag_agree declarations Σ agree flags na sd A) as hA.
  unfold nested_template_binder_flag in hA. rw hA.
  unfold nested_rec_flag, nested_recursive_decl. cbn. rw orb_false_r.
  destruct b as [b|]; cbn; [|reflexivity].
  unfold nested_template_binder_flag_in, nested_template_recursive_in.
  rw all_ind_occ_trans nested_template_capture_free_spec.
  rw (all_ind_occ_ext _ (nested_declared Σ)); [intro name; rw nested_declared_set_mem; exact (agree name)|reflexivity].
Qed.

Lemma nested_template_rec_flags_ext_agree declarations Σ (agree : nested_declared_agree declarations Σ) Γ Δ :
  nested_template_rec_flags_ext (nested_declared_set declarations) (nested_rec_flags Σ Γ) (trans_local Δ) =
  nested_rec_flags Σ (Γ ,,, Δ).
Proof.
  induction Δ as [|d Δ ih]; cbn; [reflexivity|].
  change (trans_local Δ) with (map trans_decl Δ) in ih. rw ih.
  f_equal. exact (nested_template_decl_flag_agree declarations Σ agree _ d).
Qed.

Lemma nested_template_open_flags_agree declarations Σ (agree : nested_declared_agree declarations Σ)
  (raw:Ast.Env.mutual_inductive_body) md u nrec args Γ
  (params:raw.(Ast.Env.ind_params) = trans_local md.(ind_params))
  (npars:raw.(Ast.Env.ind_npars) = md.(ind_npars)) :
  nested_template_open_flags declarations u raw nrec (map trans args) (nested_rec_flags Σ Γ) =
  nested_rec_flags Σ (Γ ,,, nested_open_context u md nrec args).
Proof.
  unfold nested_template_open_flags.
  rewrite (nested_template_open_context_trans raw md u nrec args params npars).
  exact (nested_template_rec_flags_ext_agree declarations Σ agree Γ _).
Qed.

Lemma nested_template_open_arguments_trans (raw:Ast.Env.mutual_inductive_body) md nrec args
  (npars:raw.(Ast.Env.ind_npars) = md.(ind_npars)) :
  nested_template_open_arguments raw nrec (map trans args) =
  map trans (nested_open_arguments md nrec args).
Proof.
  unfold nested_template_open_arguments, nested_open_arguments. rewrite npars map_app. f_equal.
  - rewrite firstn_map !map_map. apply map_ext => t. symmetry.
    apply TemplateConversionFoundations.TemplateConversionTranslation.trans_lift.
  - rewrite map_map. reflexivity.
Qed.

Lemma nested_template_open_arguments_firstn md nrec n (actual:list Ast.term) :
  nrec <= n -> nested_template_open_arguments md nrec (firstn n actual) = nested_template_open_arguments md nrec actual.
Proof.
  intro bounded. unfold nested_template_open_arguments. rewrite firstn_firstn.
  now replace (Nat.min nrec n) with nrec by lia.
Qed.

Lemma nested_template_open_flags_firstn declarations u md nrec n (actual:list Ast.term) rec :
  nrec <= n -> nested_template_open_flags declarations u md nrec (firstn n actual) rec = nested_template_open_flags declarations u md nrec actual rec.
Proof.
  intro bounded. unfold nested_template_open_flags, nested_template_open_context. rewrite firstn_firstn.
  now replace (Nat.min nrec n) with nrec by lia.
Qed.

(** * TemplateNestedPositivityCaseReadback *)

Set Default Goal Selector "1".
(** Case-field reconstruction and substitution for symbolic parameters.
    Counts and abstract-universe reconstruction suffice; no typing assumption
    is imposed on parameters containing temporary marker heads. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICContextSubst PCUICCaseInstantiation PCUICUnivSubst PCUICPositivityReduction PCUICSigmaCalculus.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICUnivSubstitutionConv.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateBlockReadback TemplateDirectPositivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionHeadReduction TemplateConversionCase.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Local Open Scope type_scope.
Lemma nested_template_constructor_fields_restored ind inst md raw cd
 (translated:trans_minductive_body ind.(inductive_mind) md=Some raw)
 (identity:subst_instance inst (abstract_ind_instance md)=inst) :
 template_subst_context (template_inductive_subst ind inst raw) #|md.(ind_params)|
 (TemplateBasicAst.map_context (subst_instance inst)
  (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md) cd).(Ast.Env.cstr_args)) =
 trans_local (subst_instance inst cd.(cstr_args)).
Proof.
 unfold template_inductive_subst.
 fold (template_block_values ind.(inductive_mind) inst raw.(Ast.Env.ind_bodies)).
 rw template_subst_block_context (template_translated_block_length _ _ _ translated).
 rw -{1}identity -template_name_block_context_instance.
 destruct (translated_constructor_naming ind.(inductive_mind) #|md.(ind_bodies)|
    #|md.(ind_params)| (abstract_ind_instance md) cd) as [fields rest].
 rw fields. now rw trans_local_subst_instance.
Qed.
Theorem nested_template_fields_context_trans ind md cd rawmd inst params names
 (block:trans_minductive_body ind.(inductive_mind) md=Some rawmd)
 (identity:subst_instance inst (abstract_ind_instance md)=inst)
 (parameter_count:#|params|=context_assumptions md.(ind_params))
 (names_length:#|names|= #|cd.(cstr_args)|) :
 template_fields_context ind inst rawmd
 (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md) cd) (map trans params) names =
 Some(trans_local(map2 set_binder_name names
  (inst_case_context params inst (cstr_branch_context ind md cd)))).
Proof.
 assert (count:context_assumptions (List.rev (subst_instance inst md.(ind_params)))= #|params|).
 { now rw context_assumptions_rev context_assumptions_subst_instance parameter_count. }
 destruct (make_context_subst_context_assumptions _ params [] count) as [values computed].
 pose proof (make_context_subst_spec _ _ _ computed) as sub. rw List.rev_involutive in sub.
 unfold template_fields_context,template_parameter_values.
 rw (template_translated_parameters _ _ _ block) -trans_local_subst_instance
    template_context_values_trans computed /= trans_local_length.
 rw (nested_template_constructor_fields_restored _ _ _ _ _ block identity).
 rw -trans_subst_context.
 rw (context_subst_subst_extended_subst _ _ _ sub).
 rw subst_context_map_subst_expand_lets.
 - now rw List.length_rev context_assumptions_subst_instance parameter_count.
 - rw -subst_instance_expand_lets_ctx.
   apply template_context_names_trans. now rw inst_case_context_length cstr_branch_context_length.
Qed.

Lemma nested_make_context_subst_names Γ names args values :
 #|names|= #|Γ| ->
 make_context_subst (map2 set_binder_name names Γ) args values = make_context_subst Γ args values.
Proof.
 induction Γ as [|[na [body|] A s] Γ ih] in names,args,values |- *;
 destruct names; cbn; intros count; try discriminate; try reflexivity.
 - apply ih. lia.
 - destruct args; cbn; [reflexivity|apply ih; lia].
Qed.
Lemma nested_map2_rev {A B C} (F:A->B->C) xs ys :
 #|xs|= #|ys| -> List.rev (map2 F xs ys) = map2 F (List.rev xs) (List.rev ys).
Proof.
 induction xs as [|a xs ih] in ys |- *; destruct ys as [|b ys]; cbn;
 intros count; try discriminate; try reflexivity.
 rw map2_app; try (rw !List.length_rev; cbn; lia).
 all: try reflexivity.
 rw (ih ys ltac:(lia)). reflexivity.
Qed.
Lemma nested_context_values_names Γ names args :
 #|names|= #|Γ| ->
 template_context_values (trans_local(map2 set_binder_name names Γ)) (map trans args) =
 template_context_values (trans_local Γ) (map trans args).
Proof.
 intro count. rw !template_context_values_trans.
 rw (nested_map2_rev _ _ _ count).
 rw nested_make_context_subst_names; [now rw !List.length_rev|reflexivity].
Qed.

Lemma nested_declared_iota_substitution ind md cd npars p args br names
 (arity:#|args|=(npars+context_assumptions cd.(cstr_args))%nat)
 (names_length:#|names|= #|cd.(cstr_args)|) :
 {values : list term &
  (template_context_values
    (trans_local(map2 set_binder_name names
      (pre_case_branch_context_gen ind md cd p.(pparams) p.(puinst))))
    (map trans (skipn npars args))=Some(map trans values)) *
  (Ast.subst0 (map trans values) (trans br.(bbody)) =
    trans(positivity_iota_red ind md cd npars p args br))}.
Proof.
 set (Δ:=pre_case_branch_context_gen ind md cd p.(pparams) p.(puinst)).
 assert (count:context_assumptions(List.rev Δ)= #|skipn npars args|).
 { unfold Δ,pre_case_branch_context_gen.
   rw context_assumptions_rev inst_case_context_assumptions cstr_branch_context_assumptions length_skipn.
   lia. }
 destruct(make_context_subst_context_assumptions (List.rev Δ) (skipn npars args) [] count)
   as [values computed].
 assert (names_count:#|names|= #|Δ|).
 { unfold Δ,pre_case_branch_context_gen. now rw inst_case_context_length cstr_branch_context_length. }
 exists values. split.
 - rw nested_context_values_names; [exact names_count|].
   now rw template_context_values_trans computed.
 - unfold positivity_iota_red. rw -trans_subst. f_equal.
   pose proof(make_context_subst_spec _ _ _ computed) as sub. rw List.rev_involutive in sub.
   exact(context_subst_subst_expand_lets _ _ _ _ _ sub).
Qed.

Lemma nested_declared_iota_trans declarations ci p args brs md body cd br k rawmd rawbody
 (block:trans_minductive_body ci.(ci_ind).(inductive_mind) md=Some rawmd)
 (translated_body:trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)|
    #|md.(ind_params)| (abstract_ind_instance md) body=Some rawbody)
 (lookup:template_inductive declarations ci.(ci_ind)=Some(rawmd,rawbody))
 (constructor:nth_error body.(ind_ctors) k=Some cd)
 (branch:nth_error brs k=Some br)
 (identity:subst_instance p.(puinst) (abstract_ind_instance md)=p.(puinst))
 (parameters:#|p.(pparams)|=context_assumptions md.(ind_params))
 (arity:#|args|=(ci.(ci_npar)+context_assumptions cd.(cstr_args))%nat)
 (names:#|br.(bcontext)|= #|cd.(cstr_args)|) :
 direct_positivity_iota declarations ci (template_erased_predicate p)
   (map trans args) (map template_erased_branch brs) k =
 Some(trans(positivity_iota_red ci.(ci_ind) md cd ci.(ci_npar) p args br)).
Proof.
 unfold direct_positivity_iota. rw lookup /= nth_error_map branch /=.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ translated_body) nth_error_map constructor /=.
 change (match template_fields_context ci.(ci_ind) p.(puinst) rawmd
   (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) cd) (map trans p.(pparams)) (map decl_name br.(bcontext)) with
 | Some fields => match template_context_values fields (skipn ci.(ci_npar) (map trans args)) with
   | Some values => Some(Ast.subst0 values (trans br.(bbody))) | None=>None end
 | None=>None end = Some(trans(positivity_iota_red ci.(ci_ind) md cd ci.(ci_npar) p args br))).
 rw (nested_template_fields_context_trans ci.(ci_ind) md cd rawmd p.(puinst) p.(pparams) (map decl_name br.(bcontext)) block identity parameters ltac:(now rw length_map)) -map_skipn.
 destruct(nested_declared_iota_substitution ci.(ci_ind) md cd ci.(ci_npar) p args br
   (map decl_name br.(bcontext)) arity ltac:(now rw length_map)) as [values [computed erased]].
 now rw computed /= erased.
Qed.
