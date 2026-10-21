(* Distributed under the terms of the MIT license. *)
(** * Direct conversion of unannotated Template terms

    This algorithm operates directly on Template syntax.
    Inputs are assumed well typed at the supplied common type and sort.
    All runtime syntax, including inferred types, is Template syntax. No
    annotation recovery or PCUIC term construction occurs here.

    [Some true] and [Some false] are algorithmic verdicts. [None] means that
    the recursion budget, universe oracle or a supported typing view did not
    suffice. In particular, an undecided computation is never a rejection.
    [TemplateConversionCompleteness] proves equivalence of every returned
    verdict with [cumulSpec0] on well-typed inputs. Eventual success with
    sufficient fuel remains a separate termination obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms.
From MetaRocq.SafeChecker Require Import TemplateSyntaxEquality.
From Stdlib Require Import ssreflect ssrbool.
Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.
Local Open Scope type_scope.

Record template_universe_comparison := {
  template_sort_compare : sort -> sort -> option bool;
  template_instance_compare : Instance.t -> Instance.t -> option bool
}.

(** Exact equality settles equal universes. Unequal Type universes and
    instances require a constraint-aware oracle, rather than syntactic rejection. *)
Definition template_exact_universes : template_universe_comparison :=
 {| template_sort_compare := fun s s' =>
      if eqb s s' then Some true else
      match s,s' with Sort.sType _,Sort.sType _ => None | _,_ => Some false end;
    template_instance_compare := fun u v => if eqb u v then Some true else None |}.

(** Reuse the universe decisions of the certified checker. These operations
    consume only universe constraints, sorts and instances; they construct no
    annotated terms or computational term normal forms. *)
Definition template_constraint_universes (constraints : UnivConstraintSet.t) : template_universe_comparison :=
 {| template_sort_compare := fun s t => Some (normal_sort_eqb constraints s t);
    template_instance_compare := fun u v => Some (forallb2 (normal_universe_eqb constraints) u v) |}.

Definition template_and (first : option bool) (next : unit -> option bool) : option bool :=
 match first with Some true => next tt | Some false => Some false | None => None end.
Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Fixpoint template_lookup (Σ : E.global_declarations) kn : option E.global_decl :=
 match Σ with [] => None | (name,d)::Σ => if eqb name kn then Some d else template_lookup Σ kn end.
Definition template_inductive Σ ind : option (E.mutual_inductive_body * E.one_inductive_body) :=
 let* d := template_lookup Σ ind.(inductive_mind) in
 match d with E.InductiveDecl md =>
   option_map (fun id => (md,id)) (nth_error md.(E.ind_bodies) ind.(inductive_ind))
 | _ => None end.
Definition template_constructor Σ ind k : option (E.mutual_inductive_body * E.constructor_body) :=
 let* (md,id) := template_inductive Σ ind in
 option_map (fun cd => (md,cd)) (nth_error id.(E.ind_ctors) k).
Definition template_recursive_subst is_cofix (ds : B.mfixpoint T.term) : list T.term :=
 let fix walk n := match n with 0 => [] | S k =>
   (if is_cofix then T.tCoFix ds k else T.tFix ds k) :: walk k end in walk (List.length ds).
Definition template_unfold is_cofix ds idx : option (nat * T.term) :=
 option_map (fun d => (d.(B.rarg), T.subst0 (template_recursive_subst is_cofix ds) d.(B.dbody)))
   (nth_error ds idx).
(** The [k]-th product binder of a declared type, skipping local definitions.
    Typing pins a binder's relevance to the sort of its domain, so a
    fixpoint's declared type tells whether its recursive argument is a proof
    without inferring that argument's type. *)
Fixpoint template_telescope_binder (k : nat) (t : T.term) : option aname :=
 match t with
 | T.tProd na _ B => match k with 0 => Some na | S k => template_telescope_binder k B end
 | T.tLetIn _ _ _ t => template_telescope_binder k t
 | _ => None
 end.
Definition template_fix_relevance (ds : B.mfixpoint T.term) idx : option relevance :=
 let* d := nth_error ds idx in
 option_map binder_relevance (template_telescope_binder d.(B.rarg) d.(B.dtype)).
Definition template_inductive_subst ind inst md : list T.term :=
 List.rev (mapi (fun k _ => T.tInd (mkInd ind.(inductive_mind) k) inst) md.(E.ind_bodies)).
Definition template_constructor_type ind inst md cd :=
 T.subst0 (template_inductive_subst ind inst md) (subst_instance inst cd.(E.cstr_type)).
Definition template_fix_context (ds : B.mfixpoint T.term) : E.context :=
 List.rev (mapi (fun k d => E.vass d.(B.dname) (T.lift k 0 d.(B.dtype))) ds).

Fixpoint template_compare_list {X : Type} (compare : X -> X -> option bool) (xs ys : list X) :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys => compare x y &&? template_compare_list compare xs ys
 | _,_ => Some false end.

(** The entire type pass precedes the body pass. Its acceptance justifies
    transporting the right bodies into the left recursive context. *)
Definition template_compare_block
 (compare_type : T.term -> T.term -> option bool)
 (compare_body : B.def T.term -> T.term -> T.term -> option bool)
 (ds es : B.mfixpoint T.term) : option bool :=
 template_compare_list (fun d e =>
   if Nat.eqb d.(B.rarg) e.(B.rarg) &&
       eqb d.(B.dname).(binder_relevance) e.(B.dname).(binder_relevance) then
     compare_type d.(B.dtype) e.(B.dtype) else Some false) ds es &&?
 template_compare_list (fun d e => compare_body d d.(B.dbody) e.(B.dbody)) ds es.

(** Declaration contexts keep let-bindings. Substitutions materialize them
    from the preceding arguments, so neither iota nor predicate application
    assumes that a telescope contains only products. *)
Fixpoint template_assumptions (ctx : E.context) : nat :=
 match ctx with [] => 0 | d::ctx =>
   match d.(B.decl_body) with None => S (template_assumptions ctx) | Some _ => template_assumptions ctx end end.
Definition template_eta_record id :=
 match id.(E.ind_ctors),id.(E.ind_indices) with
 | [cd],[] => Nat.eqb (List.length id.(E.ind_projs)) (template_assumptions cd.(E.cstr_args))
 | _,_ => false end.

Fixpoint template_context_values_outer (ctx : E.context) (values args : list T.term) :
 option (list T.term * list T.term) :=
 match ctx with
 | [] => Some (values,args)
 | d::ctx => match d.(B.decl_body) with
   | Some body => template_context_values_outer ctx (T.subst0 values body :: values) args
   | None => match args with [] => None | a::args => template_context_values_outer ctx (a::values) args end
   end end.
Definition template_context_values ctx args : option (list T.term) :=
 let* (values,rest) := template_context_values_outer (List.rev ctx) [] args in
 match rest with [] => Some values | _ => None end.
Fixpoint template_subst_context subs k (ctx : E.context) : E.context :=
 match ctx with [] => [] | d::ctx =>
   B.map_decl (T.subst subs (List.length ctx + k)) d :: template_subst_context subs k ctx end.
Fixpoint template_context_names names (ctx : E.context) : option E.context :=
 match names,ctx with
 | [],[] => Some []
 | name::names,d::ctx =>
   option_map (fun ctx => B.mkdecl name d.(B.decl_body) d.(B.decl_type) :: ctx)
     (template_context_names names ctx)
 | _,_ => None end.
Definition template_parameter_values md inst args :=
 template_context_values (B.map_context (subst_instance inst) md.(E.ind_params)) args.
Definition template_fields_context ind inst md cd params names :=
 let* values := template_parameter_values md inst params in
 let fields := B.map_context (subst_instance inst) cd.(E.cstr_args) in
 let fields := template_subst_context (template_inductive_subst ind inst md)
   (List.length md.(E.ind_params)) fields in
 template_context_names names (template_subst_context values 0 fields).
Definition template_indices_context inst md id params :=
 let* values := template_parameter_values md inst params in
 Some (template_subst_context values 0 (B.map_context (subst_instance inst) id.(E.ind_indices))).
Fixpoint template_context_arguments (ctx : E.context) k : list T.term :=
 match ctx with [] => [] | d::ctx =>
   match d.(B.decl_body) with
   | None => template_context_arguments ctx (S k) ++ [T.tRel k]
   | Some _ => template_context_arguments ctx (S k) end end.
Definition template_predicate_context ci md id (p : T.predicate T.term) :=
 let* indices := template_indices_context p.(T.puinst) md id p.(T.pparams) in
 match p.(T.pcontext) with
 | [] => None
 | selfName::names =>
   let* indices := template_context_names names indices in
   let count := List.length indices in
   let selfType := T.mkApps (T.tInd ci.(ci_ind) p.(T.puinst))
     (List.map (T.lift count 0) p.(T.pparams) ++ template_context_arguments indices 0) in
   Some (E.vass selfName selfType :: indices)
 end.
(** The motive as a function: the return type abstracted over the predicate
    context. The source rules apply it to its arguments without reducing the
    application, and so does every use here: a match's type, a branch's type
    and the two sides of the singleton guard are the terms the typing rules
    and the certificates describe. *)
Fixpoint template_abstract (ctx : E.context) (t : T.term) : T.term :=
 match ctx with
 | [] => t
 | d::ctx => template_abstract ctx
   match d.(B.decl_body) with
   | None => T.tLambda d.(B.decl_name) d.(B.decl_type) t
   | Some b => T.tLetIn d.(B.decl_name) b d.(B.decl_type) t
   end
 end.
Definition template_motive ci md id (p : T.predicate T.term) :=
 let* ctx := template_predicate_context ci md id p in
 Some (template_abstract ctx p.(T.preturn)).
Definition template_motive_application ci md id p indices c :=
 let* motive := template_motive ci md id p in
 Some (T.mkApps motive (indices ++ [c])).
(** A branch's declared type, as the source rule states it: the motive applied
    to the constructor's indices and to the constructor. *)
Definition template_branch_application ci md id (p : T.predicate T.term) cd k names :=
 let* fields := template_fields_context ci.(ci_ind) p.(T.puinst) md cd p.(T.pparams) names in
 let count := List.length fields in
 let* params := template_parameter_values md p.(T.puinst) p.(T.pparams) in
 let indices := List.map (fun t => T.subst params count
   (T.subst (template_inductive_subst ci.(ci_ind) p.(T.puinst) md)
     (List.length md.(E.ind_params) + count) (subst_instance p.(T.puinst) t))) cd.(E.cstr_indices) in
 let constructor := T.mkApps (T.tConstruct ci.(ci_ind) k p.(T.puinst))
   (List.map (T.lift count 0) p.(T.pparams) ++ template_context_arguments fields 0) in
 let* motive := template_motive ci md id p in
 Some (fields, T.mkApps (T.lift count 0 motive) (indices ++ [constructor])).
(** The indices of a constructor application: its declared indices at the
    given parameters and fields. *)
Definition template_constructor_indices ind inst md cd params args :=
 let* values := template_parameter_values md inst params in
 let fields := B.map_context (subst_instance inst) cd.(E.cstr_args) in
 let fields := template_subst_context (template_inductive_subst ind inst md)
   (List.length md.(E.ind_params)) fields in
 let fields := template_subst_context values 0 fields in
 let count := List.length fields in
 let* fieldValues := template_context_values fields args in
 Some (List.map (fun t => T.subst fieldValues 0 (T.subst values count
   (T.subst (template_inductive_subst ind inst md)
     (List.length md.(E.ind_params) + count) (subst_instance inst t)))) cd.(E.cstr_indices)).
Fixpoint template_extended_subst (ctx : E.context) n : list T.term :=
 match ctx with
 | [] => []
 | d::ctx => match d.(B.decl_body) with
   | None => T.tRel n :: template_extended_subst ctx (S n)
   | Some body =>
     let subs := template_extended_subst ctx n in
     T.subst0 subs (T.lift (template_assumptions ctx + n) (List.length subs) body) :: subs
   end end.
Definition template_expand_lets ctx t :=
 T.subst0 (template_extended_subst ctx 0) (T.lift (template_assumptions ctx) (List.length ctx) t).
Fixpoint template_make_projections ci (p : T.predicate T.term) c names count ctx : list T.term :=
 match ctx with
 | [] => []
 | d::ctx =>
   let previous := template_make_projections ci p c names count ctx in
   match d.(B.decl_body) with
   | Some _ => previous
   | None =>
     let fieldType := T.subst0 previous (template_expand_lets ctx d.(B.decl_type)) in
     let pred := {| T.puinst := p.(T.puinst); T.pparams := p.(T.pparams);
       T.pcontext := p.(T.pcontext); T.preturn := T.lift (List.length p.(T.pcontext)) 0 fieldType;
       T.pinvert := p.(T.pinvert) |} in
     let info := {| ci_ind := ci.(ci_ind); ci_npar := ci.(ci_npar); ci_relevance := Irrelevant |} in
     T.tCase info pred c [{| T.bcontext := names; T.bbody := T.tRel (count - S (List.length ctx)) |}] :: previous
   end end.

(** A positive-only syntactic shortcut. Beta, zeta, casts and binder names
    can be compared without reading a typing context. Failure here falls
    through to the type-directed comparison; it never means nonconversion. *)
Fixpoint template_surface_step (t : T.term) : option T.term :=
 match t with
 | T.tCast t _ _ => Some t
 | T.tLetIn _ b _ body => Some (T.subst0 [b] body)
 | T.tApp f args => match f,args with
   | T.tLambda _ _ body,a::args => Some (T.mkApps (T.subst0 [a] body) args)
   | T.tApp g prefix,_ => Some (T.mkApps g (prefix ++ args))
   | _,_ => option_map (fun f => T.mkApps f args) (template_surface_step f)
   end
 | _ => None end.

Module TemplateSyntacticComparison.
Import T B.
Fixpoint template_syntax_equal (fuel : nat) (x y : T.term) {struct fuel} : bool :=
 if eqb_template_term x y then true else
 match fuel with 0 => false | S remaining =>
 match template_surface_step x with Some x' => template_syntax_equal remaining x' y | None =>
 match template_surface_step y with Some y' => template_syntax_equal remaining x y' | None =>
  match x, y with
  | tRel n, tRel m => eqb n m
  | tVar n, tVar m => eqb n m
  | tEvar n xs, tEvar m ys => eqb n m && forallb2 (template_syntax_equal remaining) xs ys
  | tSort s, tSort s' => eqb s s'
  | tCast t k A, tCast t' k' A' =>
      eqb k k' && (template_syntax_equal remaining) t t' && (template_syntax_equal remaining) A A'
  | tProd na A B, tProd na' A' B'
  | tLambda na A B, tLambda na' A' B' =>
      eqb na.(binder_relevance) na'.(binder_relevance) && (template_syntax_equal remaining) A A' && (template_syntax_equal remaining) B B'
  | tLetIn na b A t, tLetIn na' b' A' t' =>
      eqb na.(binder_relevance) na'.(binder_relevance) && (template_syntax_equal remaining) b b' && (template_syntax_equal remaining) A A' && (template_syntax_equal remaining) t t'
  | tApp f args, tApp f' args' =>
      (template_syntax_equal remaining) f f' && forallb2 (template_syntax_equal remaining) args args'
  | tConst c u, tConst c' u' => eqb c c' && eqb u u'
  | tInd i u, tInd i' u' => eqb i i' && eqb u u'
  | tConstruct i k u, tConstruct i' k' u' => eqb i i' && eqb k k' && eqb u u'
  | tCase ci p c brs, tCase ci' p' c' brs' =>
      eqb ci ci' && forallb2 (template_syntax_equal remaining) p.(pparams) p'.(pparams) &&
      eqb p.(puinst) p'.(puinst) && forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) p.(pcontext) p'.(pcontext) &&
      (template_syntax_equal remaining) p.(preturn) p'.(preturn) && (template_syntax_equal remaining) c c' &&
      forallb2 (fun b b' => forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) b.(bcontext) b'.(bcontext) &&
        (template_syntax_equal remaining) b.(bbody) b'.(bbody)) brs brs'
  | tProj pr c, tProj pr' c' => eqb pr pr' && (template_syntax_equal remaining) c c'
  | tFix ds n, tFix ds' n'
  | tCoFix ds n, tCoFix ds' n' =>
      eqb n n' && forallb2 (fun d d' =>
        (template_syntax_equal remaining) d.(dtype) d'.(dtype) && (template_syntax_equal remaining) d.(dbody) d'.(dbody) &&
        eqb d.(rarg) d'.(rarg) && eqb d.(dname).(binder_relevance) d'.(dname).(binder_relevance)) ds ds'
  | tInt i, tInt i' => eqb i i'
  | tFloat f, tFloat f' => eqb f f'
  | tString s, tString s' => eqb s s'
  | tArray u xs d A, tArray u' xs' d' A' =>
      eqb u u' && forallb2 (template_syntax_equal remaining) xs xs' &&
      (template_syntax_equal remaining) d d' && (template_syntax_equal remaining) A A'
  | _, _ => false
  end end end end.
End TemplateSyntacticComparison.
Import TemplateSyntacticComparison.

(** A declared projection type already substitutes preceding fields by
    projections and expands parameter lets. Instantiation needs only the
    scrutinee and the parameters exposed by its inferred type. *)
Definition template_projection_type inst pd c params :=
 T.subst0 (c :: List.rev params) (subst_instance inst pd.(E.proj_type)).

(** Keep the fast decisions outside the recursive worker so their proofs
    do not need to unfold the mutually recursive evaluator and type reader. *)
Definition template_compare_with fuel
 (later : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 Γ A s t u : option bool :=
 if template_syntax_equal fuel t u then Some true else
 if Sort.is_sprop s then Some true else later Γ A s t u.

(** A comparison reads its sort only to decide proof irrelevance, so a
    binder's relevance determines a sort to compare at. *)
Definition template_relevance_sort (r : relevance) : sort :=
 match r with Relevant => Sort.type0 | Irrelevant => sSProp end.

(** Comparing types uses the sort view. Its universe is never inspected by
    the worker, so a fixed representative avoids inferring either type's sort. *)
Definition template_compare_types
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 Γ A B : option bool :=
 compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0) A B.

(** Two recursive blocks are compared at what they declare: the types as
    types, and each body at its definition's type lifted over the block, at
    the sort its binder's relevance determines. No type is inferred. *)
Definition template_compare_recursive_block
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 Γ (ds es : B.mfixpoint T.term) : option bool :=
 let bodyΓ := template_fix_context ds ++ Γ in
 template_compare_block (template_compare_types compare Γ)
   (fun d => compare bodyΓ (T.lift (List.length ds) 0 d.(B.dtype))
     (template_relevance_sort d.(B.dname).(binder_relevance))) ds es.

(** The arguments of an inductive node, parameters then indices, walk the
    declared telescope. Each argument is compared at its declaration's type
    under the left values before it, at the sort its binder's relevance
    determines; a let consumes no argument and contributes its body. *)
Definition template_inductive_telescope inst md id : E.context :=
 List.rev (B.map_context (subst_instance inst) (id.(E.ind_indices) ++ md.(E.ind_params))).

Fixpoint template_compare_telescope
 (compare : T.term -> sort -> T.term -> T.term -> option bool)
 (values : list T.term) (tel : E.context) (xs ys : list T.term) : option bool :=
 match tel with
 | [] => match xs,ys with [],[] => Some true | _,_ => Some false end
 | d :: tel =>
   match d.(B.decl_body) with
   | Some body => template_compare_telescope compare (T.subst0 values body :: values) tel xs ys
   | None =>
     match xs,ys with
     | x :: xs,y :: ys =>
       compare (T.subst values 0 d.(B.decl_type))
         (template_relevance_sort d.(B.decl_name).(binder_relevance)) x y &&?
       template_compare_telescope compare (x :: values) tel xs ys
     | _,_ => Some false
     end
   end
 end.

(** A record's constructor takes the record's parameters, then its
    fields, whose types are open over the block's inductives. *)
Definition template_constructor_telescope ind inst md cd : E.context :=
 List.rev (template_subst_context (template_inductive_subst ind inst md)
     (List.length md.(E.ind_params)) (B.map_context (subst_instance inst) cd.(E.cstr_args))
   ++ B.map_context (subst_instance inst) md.(E.ind_params)).
Definition template_record_projections ind npars (projs : list E.projection_body) x : list T.term :=
 mapi (fun k _ => T.tProj (mkProjection ind npars k) x) projs.

(** Inferring the left type alone does not justify proof irrelevance for
    the right input: indexed scrutinees may inhabit different propositions.
    Type agreement is checked before comparing their inhabitants. *)
Definition template_compare_typed fuel
 (infer : E.context -> T.term -> option T.term)
 (sort_of : E.context -> T.term -> option sort)
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 Γ t u : option bool :=
 if template_syntax_equal fuel t u then Some true else
 let* A := infer Γ t in let* s := sort_of Γ A in let* B := infer Γ u in
 compare Γ (T.tSort s) (Sort.super s) A B &&? compare Γ A s t u.

Section Algorithm.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).

(** One value-comparison step, parameterized by the operations at the
    smaller budget. Keeping this equation separate exposes recursive premises
    without unfolding the entire mutual evaluator in the correctness proof. *)
Definition template_compare_step
 (head : E.context -> T.term -> option T.term)
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 (neutral : E.context -> T.term -> T.term -> option bool)
 (Γ : E.context) (A : T.term) (s : sort) (t u : T.term) : option bool :=
   let* A' := head Γ A in
   match A' with
   | T.tProd na dom cod =>
     (* The applications inhabit the codomain, which is a proof exactly when
        the product is, so they are compared at the product's own sort. *)
     let Γ' := E.vass na dom :: Γ in
     compare Γ' cod s
       (T.mkApps (T.lift 1 0 t) [T.tRel 0]) (T.mkApps (T.lift 1 0 u) [T.tRel 0])
   | _ =>
     let* t' := head Γ t in let* u' := head Γ u in
     let '(head,args) := AstUtils.decompose_app A' in
     let compare_heads := fun _ =>
       match t',u' with
       | T.tSort x,T.tSort y => universes.(template_sort_compare) x y
       | T.tProd na dom cod,T.tProd na' dom' cod' =>
         if eqb na.(binder_relevance) na'.(binder_relevance) then
           template_compare_types compare Γ dom dom' &&?
           template_compare_types compare (E.vass na dom :: Γ) cod cod'
         else Some false
       | _,_ => neutral Γ t' u'
       end in
     match head with
     | T.tInd ind inst =>
       let* (md,id) := template_inductive Σ ind in
       if template_eta_record id then
         (* Eta expands both sides into the record's constructor, whose
            arguments walk its declared telescope: the parameters of the
            record type, then the projections of each side. *)
         let* cd := nth_error id.(E.ind_ctors) 0 in
         let projections := template_record_projections ind md.(E.ind_npars) id.(E.ind_projs) in
         template_compare_telescope (compare Γ) [] (template_constructor_telescope ind inst md cd)
           (args ++ projections t') (args ++ projections u')
       else compare_heads tt
     | T.tSort _ => compare_heads tt
     | T.tRel _ | T.tConst _ _ | T.tApp _ _ | T.tCase _ _ _ _ | T.tProj _ _
     | T.tFix _ _ => compare_heads tt
     | _ => None
     end
   end.

(** Consume a raw application spine using exposed products. The argument
    list is structural; exposing each type uses the supplied head operation. *)
Fixpoint template_apply_type
 (head : E.context -> T.term -> option T.term) (Γ : E.context)
 (A : T.term) (args : list T.term) : option T.term :=
 match args with
 | [] => Some A
 | a :: args =>
   let* A' := head Γ A in
   match A' with
   | T.tProd _ _ B => template_apply_type head Γ (T.subst0 [a] B) args
   | _ => None
   end
 end.

(** One type-reading step. The supplied operations run at the smaller
    budget; their correctness premises can therefore be used independently. *)
Definition template_infer_step
 (head : E.context -> T.term -> option T.term)
 (sort_of : E.context -> T.term -> option sort)
 (infer : E.context -> T.term -> option T.term)
 (Γ : E.context) (t : T.term) : option T.term :=
 match t with
 | T.tRel k => option_map (fun d => T.lift (S k) 0 d.(B.decl_type)) (nth_error Γ k)
 | T.tSort s => Some (T.tSort (Sort.super s))
 | T.tCast _ _ A => Some A
 | T.tProd na A B =>
   let* sa := sort_of Γ A in
   let* sb := sort_of (E.vass na A :: Γ) B in
   Some (T.tSort (Sort.sort_of_product sa sb))
 | T.tLambda na A body =>
   option_map (T.tProd na A) (infer (E.vass na A :: Γ) body)
 | T.tLetIn na b A body =>
   option_map (T.subst0 [b]) (infer (E.vdef na b A :: Γ) body)
 | T.tApp f args =>
   let* A := infer Γ f in
   template_apply_type head Γ A args
 | T.tConst kn inst =>
   let* d := template_lookup Σ kn in
   match d with E.ConstantDecl cb => Some (subst_instance inst cb.(E.cst_type)) | _ => None end
 | T.tInd ind inst =>
   let* (_,id) := template_inductive Σ ind in Some (subst_instance inst id.(E.ind_type))
 | T.tConstruct ind k inst =>
   let* (md,cd) := template_constructor Σ ind k in Some (template_constructor_type ind inst md cd)
 | T.tCase ci p c _ =>
   (* A match that stores its indices is typed without reading the
      scrutinee's type. Rocq stores them only for SProp singleton
      eliminations. Otherwise a scrutinee whose head is a constructor shows
      them, and any other scrutinee is typed and its type exposed. *)
   match p.(T.pinvert) with
   | Some indices =>
     let* (md,id) := template_inductive Σ ci.(ci_ind) in
     template_motive_application ci md id p indices c
   | None =>
     let shown :=
       let* c' := head Γ c in
       let '(h,args) := AstUtils.decompose_app c' in
       match h with T.tConstruct ind k inst =>
         if eqb ind ci.(ci_ind) then
           let* (md,id) := template_inductive Σ ind in
           let* cd := nth_error id.(E.ind_ctors) k in
           template_constructor_indices ind inst md cd
             (firstn ci.(ci_npar) args) (skipn ci.(ci_npar) args)
         else None
       | _ => None end in
     match shown with
     | Some indices =>
       let* (md,id) := template_inductive Σ ci.(ci_ind) in
       template_motive_application ci md id p indices c
     | None =>
       let* C := infer Γ c in let* C' := head Γ C in
       let '(head,args) := AstUtils.decompose_app C' in
       match head with T.tInd ind _ =>
         if eqb ind ci.(ci_ind) then
           let* (md,id) := template_inductive Σ ind in
           template_motive_application ci md id p (skipn ci.(ci_npar) args) c
         else None
       | _ => None end
     end
   end
 | T.tProj pr c =>
   let* C := infer Γ c in let* C' := head Γ C in
   let '(head,args) := AstUtils.decompose_app C' in
   match head with T.tInd ind inst =>
     if eqb ind pr.(proj_ind) then
       let* (md,id) := template_inductive Σ ind in
       let* pd := nth_error id.(E.ind_projs) pr.(proj_arg) in
       Some (template_projection_type inst pd c (firstn pr.(proj_npars) args))
     else None
   | _ => None end
 | T.tFix ds idx | T.tCoFix ds idx => option_map B.dtype (nth_error ds idx)
 | _ => None
 end.

Definition template_field_is_proof (d : E.context_decl) : bool :=
 match d.(B.decl_body) with
   | Some _ => true
   | None => match d.(B.decl_name).(binder_relevance) with
     | Irrelevant => true | Relevant => false end
 end.

Definition template_constructor_fields_are_proofs (cd : E.constructor_body) : bool :=
 forallb template_field_is_proof cd.(E.cstr_args).

(** One case-reduction step exposes the recursive operations used by iota
    and the singleton guard without unfolding the mutually recursive evaluator. *)
Definition template_case_step
 (reduce : E.context -> T.term -> option T.term)
 (sort_of : E.context -> T.term -> option sort)
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 (Γ : E.context) ci (p : T.predicate T.term) c brs : option T.term :=
 let t := T.tCase ci p c brs in
   let* (md,id) := template_inductive Σ ci.(ci_ind) in
   match id.(E.ind_relevance) with
   | Irrelevant =>
     match id.(E.ind_ctors),brs,id.(E.ind_kelim) with
     | [cd],[br],IntoAny =>
       (* Singleton elimination may ignore the scrutinee only when the
          instantiated motive agrees with the branch's declared type, the
          motive at the constructor's own indices. The comparison below is
          the dependent guard, not a constructor test. The motive is
          instantiated at the indices the match stores, as Rocq's
          [CaseInvert] does, so nothing is inferred about the scrutinee.
          Neither side is beta-reduced: they are the two types the source
          rule compares. *)
       let* indices := p.(T.pinvert) in
       let* result := template_motive_application ci md id p indices c in
       let* (fields,branchType) := template_branch_application ci md id p cd 0 br.(T.bcontext) in
       let branchΓ := fields ++ Γ in
       let result := T.lift (List.length fields) 0 result in
       let* guard := template_compare_types compare branchΓ result branchType in
       if template_constructor_fields_are_proofs cd && guard then
         let projections := template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args)) (List.length fields) fields in
         let* values := template_context_values fields (List.rev projections) in
         let reduct := T.subst0 values br.(T.bbody) in
         if eqb_template_term reduct t then Some t else reduce Γ reduct
       else Some t
     | _,_,_ => Some t
     end
   | Relevant =>
     let* c' := reduce Γ c in
     let '(head,args) := AstUtils.decompose_app c' in
     match head with
     | T.tConstruct ind k inst =>
       if eqb ind ci.(ci_ind) then
       let* same := universes.(template_instance_compare) inst p.(T.puinst) in
       if same then
       let* br := nth_error brs k in
       let* cd := nth_error id.(E.ind_ctors) k in
       let* fields := template_fields_context ci.(ci_ind) p.(T.puinst) md cd p.(T.pparams) br.(T.bcontext) in
       let* values := template_context_values fields (skipn ci.(ci_npar) args) in
       reduce Γ (T.subst0 values br.(T.bbody))
       else None
       else None
     | T.tCoFix _ _ => None (* Excluded by the fork's case typing conditions. *)
     | _ => Some (T.tCase ci p c' brs)
     end
   end.

(** The budget bounds recursive calls, not term size. A reduction may grow
    syntax; exhaustion is reported independently of the boolean verdict. *)
Fixpoint template_whnf (fuel : nat) (Γ : E.context) (t : T.term) {struct fuel} : option T.term :=
 match fuel with
 | 0 => None
 | S n =>
   let compare := template_compare_with n (template_compare_worker n) in
 match t with
 | T.tCast t _ _ => template_whnf n Γ t
 | T.tLetIn _ b _ body => template_whnf n Γ (T.subst0 [b] body)
 | T.tRel k =>
   match nth_error Γ k with
   | Some d => match d.(B.decl_body) with
     | Some body => template_whnf n Γ (T.lift (S k) 0 body)
     | None => Some t end
   | None => None end
 | T.tConst kn inst =>
   let* d := template_lookup Σ kn in
   match d with
   | E.ConstantDecl cb => match cb.(E.cst_body) with
     | Some body => template_whnf n Γ (subst_instance inst body)
     | None => Some t end
   | _ => None end
 | T.tApp f args =>
   let* f' := template_whnf n Γ f in
   let '(f',prefix) := AstUtils.decompose_app f' in
   let args := prefix ++ args in
   match f',args with
   | T.tLambda _ _ body,a::rest => template_whnf n Γ (T.mkApps (T.subst0 [a] body) rest)
   | T.tFix ds idx,_ =>
     let* (rarg,body) := template_unfold false ds idx in
     match nth_error args rarg with
     | None => Some (T.mkApps f' args)
     | Some arg =>
       let* relevance := template_fix_relevance ds idx in
       match relevance with
       | Irrelevant => Some (T.mkApps f' args)
       | Relevant =>
         let* arg' := template_whnf n Γ arg in
         let '(head,_) := AstUtils.decompose_app arg' in
         let args' := firstn rarg args ++ arg' :: skipn (S rarg) args in
         match head with
         | T.tConstruct _ _ _ => template_whnf n Γ (T.mkApps body args')
         | _ => Some (T.mkApps f' args') end
       end
     end
   | _,_ => Some (T.mkApps f' args)
   end
 | T.tCase ci p c brs =>
   template_case_step (template_whnf n) (template_sort n) compare Γ ci p c brs
 | T.tProj pr c =>
   let* c' := template_whnf n Γ c in
   let '(head,args) := AstUtils.decompose_app c' in
   match head with
   | T.tConstruct ind _ _ =>
     if eqb ind pr.(proj_ind) then
       let* field := nth_error args (pr.(proj_npars) + pr.(proj_arg)) in template_whnf n Γ field
     else None
   | T.tCoFix ds idx =>
     let* (_,body) := template_unfold true ds idx in
     template_whnf n Γ (T.tProj pr (T.mkApps body args))
   | _ => Some (T.tProj pr c') end
 | _ => Some t
 end
 end
with template_infer (fuel : nat) (Γ : E.context) (t : T.term) {struct fuel} : option T.term :=
 match fuel with
 | 0 => None
 | S n => template_infer_step (template_whnf n) (template_sort n) (template_infer n) Γ t
 end
with template_sort (fuel : nat) (Γ : E.context) (A : T.term) {struct fuel} : option sort :=
 match fuel with
 | 0 => None
 | S n =>
   let* sortType := template_infer n Γ A in
          let* sortHead := template_whnf n Γ sortType in
          match sortHead with T.tSort s => Some s | _ => None end
 end
with template_compare_worker (fuel : nat) (Γ : E.context) (A : T.term) (s : sort)
 (t u : T.term) {struct fuel} : option bool :=
 match fuel with
 | 0 => None
 | S n => template_compare_step (template_whnf n)
     (template_compare_with n (template_compare_worker n)) (template_compare_neutral n) Γ A s t u
 end
with template_compare_neutral (fuel : nat) (Γ : E.context) (t u : T.term) {struct fuel} : option bool :=
 if template_syntax_equal fuel t u then Some true else
 match fuel with
 | 0 => None
 | S n =>
   let compare := template_compare_with n (template_compare_worker n) in
   let compare_typed := template_compare_typed n (template_infer n) (template_sort n) compare in
   match t,u with
   | T.tRel k,T.tRel l => Some (Nat.eqb k l)
   | T.tConst c inst,T.tConst c' inst' =>
     if eqb c c' then universes.(template_instance_compare) inst inst' else Some false
   | T.tInd i inst,T.tInd j inst' =>
     if eqb i j then universes.(template_instance_compare) inst inst' else Some false
   | T.tConstruct i k inst,T.tConstruct j l inst' =>
     if eqb i j && Nat.eqb k l then universes.(template_instance_compare) inst inst' else Some false
   | T.tApp f xs,T.tApp g ys =>
     template_compare_neutral n Γ f g &&?
     (let* ftype := template_infer n Γ f in
      let fix arguments ftype xs ys := match xs,ys with
       | [],[] => Some true
       | x::xs,y::ys =>
         let* ty := template_whnf n Γ ftype in
         match ty with T.tProd na dom cod =>
           compare Γ dom (template_relevance_sort na.(binder_relevance)) x y &&?
           arguments (T.subst0 [x] cod) xs ys
         | _ => None end
       | _,_ => Some false end in arguments ftype xs ys)
   | T.tProj pr c,T.tProj pr' c' =>
     if eqb pr pr' then template_compare_neutral n Γ c c' else Some false
   | T.tCase ci p c brs,T.tCase ci' p' c' brs' =>
     if eqb ci ci' then
       let* (md,id) := template_inductive Σ ci.(ci_ind) in
       match p.(T.pinvert),p'.(T.pinvert) with
       | Some indices,Some indices' =>
         (* Stored indices give every component its declared type: the
            arguments walk the inductive's telescope, the scrutinees inhabit
            the left node, the return types are types and each branch body
            inhabits its branch's motive application. Nothing is inferred. *)
         universes.(template_instance_compare) p.(T.puinst) p'.(T.puinst) &&?
         template_compare_telescope (compare Γ) []
           (template_inductive_telescope p.(T.puinst) md id)
           (p.(T.pparams) ++ indices) (p'.(T.pparams) ++ indices') &&?
         compare Γ (T.mkApps (T.tInd ci.(ci_ind) p.(T.puinst)) (p.(T.pparams) ++ indices))
           (subst_instance p.(T.puinst) id.(E.ind_sort)) c c' &&?
         (let* predctx := template_predicate_context ci md id p in
          template_compare_types compare (predctx ++ Γ) p.(T.preturn) p'.(T.preturn) &&?
          (let fix branches k xs ys := match xs,ys with
           | [],[] => Some true
           | x::xs,y::ys =>
             let* cd := nth_error id.(E.ind_ctors) k in
             let* (fields,result) := template_branch_application ci md id p cd k x.(T.bcontext) in
             let* _ := template_context_names y.(T.bcontext) fields in
             compare (fields ++ Γ) result (template_relevance_sort ci.(ci_relevance))
               x.(T.bbody) y.(T.bbody) &&? branches (S k) xs ys
           | _,_ => Some false end in branches 0 brs brs'))
       | _,_ =>
       (* Rocq stores the indices only for an inverted match, so a quoted
          ordinary match has none; its components are compared at inferred
          types. A translated match always stores them. *)
         universes.(template_instance_compare) p.(T.puinst) p'.(T.puinst) &&?
         template_compare_list (compare_typed Γ) p.(T.pparams) p'.(T.pparams) &&?
         compare_typed Γ c c' &&?
         (let* predctx := template_predicate_context ci md id p in
          compare_typed (predctx ++ Γ) p.(T.preturn) p'.(T.preturn) &&?
          (let fix branches k xs ys := match xs,ys with
           | [],[] => Some true
           | x::xs,y::ys =>
             let* cd := nth_error id.(E.ind_ctors) k in
             let* (fields,_) := template_branch_application ci md id p cd k x.(T.bcontext) in
             let* _ := template_context_names y.(T.bcontext) fields in
             compare_typed (fields ++ Γ) x.(T.bbody) y.(T.bbody) &&? branches (S k) xs ys
           | _,_ => Some false end in branches 0 brs brs'))
       end
     else Some false
   | T.tFix ds k,T.tFix es l | T.tCoFix ds k,T.tCoFix es l =>
     if Nat.eqb k l then template_compare_recursive_block compare Γ ds es
     else Some false
   | T.tLambda _ _ _,_ | _,T.tLambda _ _ _
   | T.tCast _ _ _,_ | _,T.tCast _ _ _
   | T.tLetIn _ _ _ _,_ | _,T.tLetIn _ _ _ _
   | T.tEvar _ _,_ | _,T.tEvar _ _
   | T.tVar _,_ | _,T.tVar _
   | T.tInt _,_ | _,T.tInt _ | T.tFloat _,_ | _,T.tFloat _
   | T.tString _,_ | _,T.tString _ | T.tArray _ _ _ _,_ | _,T.tArray _ _ _ _ => None
   | _,_ => Some false
   end
 end.

Lemma template_whnf_case_next n Γ ci p c brs :
 template_whnf (S n) Γ (T.tCase ci p c brs) =
 template_case_step (template_whnf n) (template_sort n)
   (template_compare_with n (template_compare_worker n)) Γ ci p c brs.
Proof. reflexivity. Qed.

Lemma template_infer_next n Γ t :
 template_infer (S n) Γ t =
 template_infer_step (template_whnf n) (template_sort n) (template_infer n) Γ t.
Proof. reflexivity. Qed.

Lemma template_sort_next n Γ A :
 template_sort (S n) Γ A =
 match template_infer n Γ A with
 | Some T => match template_whnf n Γ T with Some (T.tSort s) => Some s | _ => None end
 | None => None end.
Proof. reflexivity. Qed.

Lemma template_compare_worker_step n Γ A s t u :
 template_compare_worker (S n) Γ A s t u =
 template_compare_step (template_whnf n)
   (template_compare_with n (template_compare_worker n)) (template_compare_neutral n) Γ A s t u.
Proof. reflexivity. Qed.

Lemma template_compare_type_sort_irrelevant fuel Γ s r A B :
 template_compare_with fuel (template_compare_worker fuel) Γ (T.tSort s) (Sort.super s) A B =
 template_compare_with fuel (template_compare_worker fuel) Γ (T.tSort r) (Sort.super r) A B.
Proof.
 unfold template_compare_with.
 destruct (template_syntax_equal fuel A B); [reflexivity|].
 assert (super_relevant : forall u, Sort.is_sprop (Sort.super u) = false) by (intros []; reflexivity).
 rw !super_relevant. destruct fuel as [|[|fuel]]; [reflexivity|reflexivity|].
 rw !template_compare_worker_step. reflexivity.
Qed.

(** The comparison reads its sort only to decide proof irrelevance, and
    passes it to the comparison of an eta expansion. Two sorts that agree on
    that decision give the same comparison. *)
Lemma template_compare_relevance_only fuel Γ A s r t u :
 Sort.is_sprop s = Sort.is_sprop r ->
 template_compare_with fuel (template_compare_worker fuel) Γ A s t u =
 template_compare_with fuel (template_compare_worker fuel) Γ A r t u.
Proof.
 induction fuel as [|n ih] in Γ, A, s, r, t, u |- *; intro same; unfold template_compare_with; rw same.
 all: destruct (template_syntax_equal _ t u); [reflexivity|].
 all: destruct (Sort.is_sprop r) eqn:relevance; [reflexivity|].
 - reflexivity.
 - rw !template_compare_worker_step. unfold template_compare_step.
   destruct (template_whnf n Γ A) as [A'|]; [|reflexivity].
   destruct A'; try reflexivity. apply ih; congruence.
Qed.

Lemma template_compare_types_at_sort fuel Γ s A B :
 template_compare_types (template_compare_with fuel (template_compare_worker fuel)) Γ A B =
 template_compare_with fuel (template_compare_worker fuel) Γ (T.tSort s) (Sort.super s) A B.
Proof. apply template_compare_type_sort_irrelevant. Qed.

Definition template_compare fuel Γ A s t u : option bool :=
 template_compare_with fuel (template_compare_worker fuel) Γ A s t u.

(** Check terms known to inhabit the same supplied type. This function does
    not check that precondition or validate the declarations and guard checks. *)
Definition isconv_template_direct := template_compare.

(** Obtain only a bare Template type and its sort from the left input. The
    right input is still assumed to inhabit that type. *)
Definition infer_template_conversion fuel Γ t u : option bool :=
 let* A := template_infer fuel Γ t in
 let* s := template_sort fuel Γ A in
 template_compare fuel Γ A s t u.
End Algorithm.
