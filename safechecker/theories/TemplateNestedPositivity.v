(* Distributed under the terms of the MIT license. *)
(** Executable container positivity on named, checked Template types.
    Reduction, constructor abstraction, fresh-name search and nested inspection
    all use rocq-partial. Natural-number arguments describe binders and arities;
    none is an execution budget. The established certified ordinary checker is
    kept separate until this worker's declarative correspondence is proved. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectPositivity TemplateNestedPositivityReduction
  TemplateIndCheck TemplateConstructorReadback PartialFixpoint.
From MetaRocq.SafeChecker Require Export TemplateNestedPositivityPathOrder.
From Partial Require Import Util Partial PFix.
Import MRMonadNotation.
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
   TemplateBasicAst.map_decl (fun t => Ast.subst (template_extended_subst params 0) depth
     (Ast.lift (template_assumptions params) (depth + #|params|) t)) d) indices in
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

Fixpoint nested_template_abstract_args owner marker u nrec parameters args :
 orec nested_template_request nested_template_response (option (list Ast.term)) :=
 match args with
 | [] => o_ret (Some [])
 | a :: args => nested_template_call (nt_abstract owner marker u nrec parameters a) (fun result =>
   match result with
   | None => o_ret None
   | Some a => orec_bind (nested_template_abstract_args owner marker u nrec parameters args)
       (fun rest => o_ret (option_map (cons a) rest))
   end)
 end.

Fixpoint nested_template_constructors heads bound rec depth ind marker u md nrec actual sources :
 orec nested_template_request nested_template_response bool :=
 match sources with
 | [] => o_ret true
 | source :: sources =>
   let formal := firstn nrec
     (map Ast.tRel (List.rev (seq 0 md.(Ast.Env.ind_npars)))) in
   nested_template_call (nt_abstract ind marker (nested_template_instance md) nrec formal source)
     (fun result => match result with
     | None => o_ret false
     | Some abstracted =>
       nested_template_call (nt_constructor ((marker,u)::heads) bound rec depth marker u true
         (Ast.subst0 (List.rev actual) (subst_instance u abstracted))) (fun accepted =>
         if accepted then nested_template_constructors heads bound rec depth ind marker u md nrec actual sources
         else o_ret false)
     end)
 end.

(** The minimal recursive prefix is only a lower bound. A later uniform
    parameter may contain a reducible occurrence of an earlier parameter, so
    retaining it on the temporary head can reject an otherwise positive type.
    Enumerate the finite declared-parameter positions; these are not fuel. *)
Fixpoint nested_template_prefixes heads bound rec depth ind marker u md actual sources candidates :
 orec nested_template_request nested_template_response bool :=
 match candidates with
 | [] => o_ret false
 | nrec :: candidates =>
   orec_bind (nested_template_constructors heads bound rec depth ind marker u md nrec actual sources)
    (fun accepted => if accepted then o_ret true else
      nested_template_prefixes heads bound rec depth ind marker u md actual sources candidates)
 end.

Definition nested_template_open declarations kn heads bound rec depth ind u args :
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
       nested_template_prefixes heads (Some (nested_boundary declarations ind u args)) rec depth ind (mkInd name 0) u md actual sources
         (seq nrec (S (nested_template_uniform_bound md) - nrec)))
     else o_ret false
     else o_ret false
   else o_ret false
 end.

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

Definition nested_template_uniform_body declarations args parameters :
 orec nested_template_request nested_template_response (bool) :=
match args, parameters with
   | [], [] => o_ret true
   | arg::args, expected::parameters =>
     if eqb arg expected then nested_template_call (nt_uniform args parameters) o_ret else
     match direct_positivity_reduct declarations arg with
     | Some reduct => nested_template_call (nt_uniform (reduct::args) (expected::parameters)) o_ret
     | None => o_ret false end
   | _,_ => o_ret false end.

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

Definition nested_template_abstraction_body declarations owner marker u nrec parameters t :
 orec nested_template_request nested_template_response (option Ast.term) :=
if nested_template_abstraction_shortcut owner parameters t then o_ret (Some t) else
   match t with
   | Ast.tProd na A B =>
     nested_template_call (nt_abstract owner marker u nrec parameters A) (fun a =>
     match a with None => o_ret None | Some a =>
     nested_template_call (nt_abstract owner marker u nrec (map (Ast.lift 1 0) parameters) B)
       (fun b => o_ret (option_map (Ast.tProd na a) b)) end)
   | Ast.tLambda na A b =>
     nested_template_call (nt_abstract owner marker u nrec parameters A) (fun a =>
     match a with None => o_ret None | Some a =>
     nested_template_call (nt_abstract owner marker u nrec (map (Ast.lift 1 0) parameters) b)
       (fun b => o_ret (option_map (Ast.tLambda na a) b)) end)
   | _ =>
     let '(head,args) := AstUtils.decompose_app t in
     match head with
     | Ast.tInd ind v =>
       if eqb ind.(inductive_mind) owner.(inductive_mind) then
         if eqb ind owner && eqb v u && forallb (template_no_ind_occ owner.(inductive_mind)) args then
           nested_template_call (nt_uniform (firstn nrec args) parameters) (fun uniform =>
             o_ret (if uniform then Some (Ast.mkApps (Ast.tInd marker u) (skipn nrec args)) else None))
         else o_ret None
       else orec_bind (nested_template_abstract_args owner marker u nrec parameters args)
         (fun args => o_ret (option_map (Ast.mkApps (Ast.tInd ind v)) args))
     | _ => match direct_positivity_reduct declarations t with
       | Some reduct => nested_template_call (nt_abstract owner marker u nrec parameters reduct) o_ret
       | None => o_ret (if template_no_ind_occ owner.(inductive_mind) t then Some t else None) end
     end
   end.

Definition nested_template_argument_body declarations declared kn block_instance arities heads bound rec depth t :
 orec nested_template_request nested_template_response (bool) :=
if nested_template_absent kn depth t then o_ret true else
   match t with
   | Ast.tProd _ A B => if nested_template_absent kn depth A
     then nested_template_call (nt_argument heads bound (nested_template_recursive_in declared A :: rec) (S depth) B) o_ret else o_ret false
   | Ast.tLetIn _ b _ B => nested_template_call (nt_argument heads bound rec depth (Ast.subst0 [b] B)) o_ret
   | _ =>
     let '(head,args) := AstUtils.decompose_app t in
     match head with
     | Ast.tInd ind u =>
       if existsb (fun h => eqb h (ind,u)) heads then
         o_ret (forallb (nested_template_absent kn depth) args)
       else if eqb ind.(inductive_mind) kn then
         o_ret (direct_positive_occurrence kn block_instance arities t &&
           forallb (nested_template_absent kn depth) args)
       else nested_template_open declarations kn heads bound rec depth ind u args
     | _ => match nested_inspection_reduct declarations kn heads t with
       | Some reduct => nested_template_call (nt_argument heads bound rec depth reduct) o_ret
       | None => o_ret false end
     end
   end.

Definition nested_template_constructor_body declarations declared kn heads bound rec depth head u (reduce : bool) (t : Ast.term) :
 orec nested_template_request nested_template_response (bool) :=
match t with
   | Ast.tProd _ A B => nested_template_call (nt_argument heads bound rec depth A) (fun accepted =>
     if accepted then nested_template_call (nt_constructor heads bound (nested_template_recursive_in declared A :: rec) (S depth) head u reduce B) o_ret else o_ret false)
   | Ast.tLetIn _ b _ B => nested_template_call (nt_constructor heads bound rec depth head u reduce (Ast.subst0 [b] B)) o_ret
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

Definition nested_template_body declarations kn block_instance arities :
 forall q : nested_template_request,
 orec nested_template_request nested_template_response (nested_template_response q) :=
 let declared := nested_declared_set declarations in fun q =>
 match q as q return orec nested_template_request nested_template_response (nested_template_response q) with
 | nt_fresh candidate heads args sources => nested_template_fresh_body declarations kn candidate heads args sources
 | nt_uniform args parameters => nested_template_uniform_body declarations args parameters
 | nt_abstract owner marker u nrec parameters t => nested_template_abstraction_body declarations owner marker u nrec parameters t
 | nt_argument heads bound rec depth t => nested_template_argument_body declarations declared kn block_instance arities heads bound rec depth t
 | nt_constructor heads bound rec depth head u reduce t => nested_template_constructor_body declarations declared kn heads bound rec depth head u reduce t
 end.

Definition template_nested_positivity declarations kn u arities :=
 computational_pfix (nested_template_body declarations kn u arities).
Definition template_nested_positive_argument declarations kn u arities rec depth t :=
 template_nested_positivity declarations kn u arities (nt_argument [] None rec depth t).
Definition template_nested_positive_constructor declarations kn u arities i t :=
 template_nested_positivity declarations kn u arities (nt_constructor [] None [] 0 (mkInd kn i) u false t).
Lemma template_nested_positivity_graph_value declarations kn u arities q result :
 graph (nested_template_body declarations kn u arities) q result ->
 template_nested_positivity declarations kn u arities q ↦ result.
Proof. apply (proj1 (computational_pfix_graph_iff _ _ _)). Qed.

(** Block entry point for checked raw Template metadata. Constructor types are
    first closed over their mutual block; positivity is independent of the
    separate typing, arity, universe and projection checks. *)
Fixpoint nested_template_check_constructors declarations kn md arities i
 (constructors : list Ast.Env.constructor_body) : partial bool :=
 match constructors with
 | [] => p_ret true
 | cd :: constructors =>
   p_bind (template_nested_positive_constructor declarations kn (nested_template_instance md)
     arities i (name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0
       (nested_template_instance md) cd.(Ast.Env.cstr_type))) (fun accepted =>
     if accepted then nested_template_check_constructors declarations kn md arities i constructors
     else p_ret false)
 end.
Fixpoint nested_template_check_bodies declarations kn md arities i
 (bodies : list Ast.Env.one_inductive_body) : partial bool :=
 match bodies with
 | [] => p_ret true
 | body :: bodies =>
   p_bind (nested_template_check_constructors declarations kn md arities i body.(Ast.Env.ind_ctors))
    (fun accepted => if accepted then
       nested_template_check_bodies declarations kn md arities (S i) bodies
     else p_ret false)
 end.
Definition template_nested_positive_block declarations kn md :=
 nested_template_check_bodies declarations kn md
  (map (fun body => (md.(Ast.Env.ind_npars) + template_assumptions body.(Ast.Env.ind_indices))%nat)
    md.(Ast.Env.ind_bodies)) 0 md.(Ast.Env.ind_bodies).

Lemma nested_template_check_constructors_accept declarations kn md arities i constructors :
 All (fun cd => template_nested_positive_constructor declarations kn (nested_template_instance md)
   arities i (name_inductive_block kn #|md.(Ast.Env.ind_bodies)| 0
     (nested_template_instance md) cd.(Ast.Env.cstr_type)) ↦ true) constructors ->
 nested_template_check_constructors declarations kn md arities i constructors ↦ true.
Proof.
 intro executions. induction executions; cbn [nested_template_check_constructors].
 - apply hasdef_ret.
 - eapply hasdef_bind; [exact p|exact IHexecutions].
Qed.
