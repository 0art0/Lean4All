From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** * Template-level operations of the direct checker

    Declaration lookup, universe comparison, telescopes, motives, branches,
    projections and the other operations the two-context checker of
    [TemplateConversionTwoContexts] performs on unannotated Template syntax,
    together with [template_immediate_type], the type read off a term's head
    without a recursive call. No annotation recovery or PCUIC term
    construction occurs here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Export TemplateDeclarationIndex.
From MetaRocq.Common Require Import BasicAst Universes UniversesDec.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms.
From MetaRocq.PCUIC Require PCUICAst.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateMovable.
From Stdlib Require Import ssreflect ssrbool.
Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.
Local Open Scope type_scope.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Record template_universe_comparison := {
  template_sort_compare : sort -> sort -> option bool;
  (** [leq_sort], used only by checks up to cumulativity (ruling 26). *)
  template_sort_leq : sort -> sort -> option bool;
  template_instance_compare : Instance.t -> Instance.t -> option bool;
  (** The variance mask of a movable cumulative block: the instances of two
      nodes or constructors of such a block are compared up to its irrelevant
      positions. [None] for every other block (TO_REVIEW notes 146 and 160). *)
  template_instance_mask : inductive -> option (list Variance.t);
  (** The primitive types registered by the environment; literals are typed
      by the constants recorded here. *)
  template_retroknowledge : MetaRocq.Common.Environment.Retroknowledge.t;
  (** The names of the constants declared as quotient primitives. The weak
      head step consults a constant's declaration only when its name is
      listed here, so ordinary heads cost no environment lookup. *)
  template_quot_names : list kername
}.

(** [template_blend_instance v u u'] is [u'] with the positions [v] declares
    irrelevant replaced by those of [u]: comparing [u] with it compares the
    two instances up to these positions, with the lengths still compared. *)
Fixpoint template_blend_instance (v : list Variance.t) (u u' : Instance.t) : Instance.t :=
  match u', u, v with
  | l' :: u', l :: u, Variance.Irrelevant :: v => l :: template_blend_instance v u u'
  | l' :: u', _ :: u, _ :: v => l' :: template_blend_instance v u u'
  | _, _, _ => u'
  end.

(** The instance test at an inductive or constructor head and at an iota
    redex: masked when the block has a mask. *)
Definition template_masked_compare (universes : template_universe_comparison)
    (ind : inductive) (u u' : Instance.t) : option bool :=
  match universes.(template_instance_mask) ind with
  | Some v => universes.(template_instance_compare) u (template_blend_instance v u u')
  | None => universes.(template_instance_compare) u u'
  end.

(** A constant is a candidate quotient eliminator when its name is registered. *)
Definition template_quot_registered (universes : template_universe_comparison) (kn : kername) : bool :=
  existsb (fun c => eqb c kn) universes.(template_quot_names).

(** What a universe comparison reads off the declarations of an environment:
    the names of its quotient constants and the variance masks of its movable
    cumulative blocks (TO_REVIEW note 160). Both are DATA computed from the
    declarations; neither is a trusted input. *)
Record template_env_summary := {
  summary_quots : list kername;
  summary_masks : PCUICToTemplateMovable.mask_entries }.

Definition template_empty_summary : template_env_summary :=
  {| summary_quots := []; summary_masks := [] |}.

(** The quotient constants of Template declarations. *)
Definition template_quots_of (ds : E.global_declarations) : list kername :=
  map fst (filter (fun kd => match kd.2 with
    | E.ConstantDecl cb => match cb.(E.cst_quot) with Some _ => true | None => false end
    | _ => false end) ds).

(** The same list read off PCUIC declarations. *)
Definition pcuic_quots_of (ds : PCUICAst.PCUICEnvironment.global_declarations) : list kername :=
  map fst (filter (fun kd => match kd.2 with
    | PCUICAst.PCUICEnvironment.ConstantDecl cb =>
        match cb.(PCUICAst.PCUICEnvironment.cst_quot) with Some _ => true | None => false end
    | _ => false end) ds).

(** The masks of Template declarations: one entry per movable body of a
    block that declares a variance, by the Template test of
    [PCUICToTemplateMovable] run on the block itself. *)
Fixpoint template_masks_of (ds : E.global_declarations) : PCUICToTemplateMovable.mask_entries :=
  match ds with
  | [] => []
  | (kn, E.InductiveDecl md) :: ds =>
      PCUICToTemplateMovable.template_block_masks kn md ++ template_masks_of ds
  | _ :: ds => template_masks_of ds
  end.

(** The same list read off PCUIC declarations: the Template test run on the
    translated parts of each block. *)
Fixpoint pcuic_masks_of (ds : PCUICAst.PCUICEnvironment.global_declarations)
    : PCUICToTemplateMovable.mask_entries :=
  match ds with
  | [] => []
  | (kn, PCUICAst.PCUICEnvironment.InductiveDecl md) :: ds =>
      PCUICToTemplateMovable.pcuic_block_masks kn md ++ pcuic_masks_of ds
  | _ :: ds => pcuic_masks_of ds
  end.

Definition template_summary_reference (ds : E.global_declarations) : template_env_summary :=
  {| summary_quots := template_quots_of ds; summary_masks := template_masks_of ds |}.

(** A persistent fold: one declaration contributes only its own scheduling
    metadata. The older lists are shared, including on temporary branches. *)
Definition template_summary_extend kn declaration tail : template_env_summary :=
 {| summary_quots := match declaration with
    | E.ConstantDecl cb => match cb.(E.cst_quot) with
       | Some _ => kn :: tail.(summary_quots) | None => tail.(summary_quots) end
    | _ => tail.(summary_quots) end;
    summary_masks := match declaration with
    | E.InductiveDecl md =>
        PCUICToTemplateMovable.template_block_masks kn md ++ tail.(summary_masks)
    | _ => tail.(summary_masks) end |}.

Lemma template_summary_reference_cons kn declaration ds :
 template_summary_reference ((kn,declaration)::ds) =
 template_summary_extend kn declaration (template_summary_reference ds).
Proof.
 destruct declaration as [cb|md].
 - unfold template_summary_reference, template_summary_extend, template_quots_of.
   cbn [template_masks_of filter map fst snd].
   destruct cb.(E.cst_quot); reflexivity.
 - reflexivity.
Qed.

Definition template_share_summary ds
 (compute : unit -> { summary : template_env_summary |
                      summary = template_summary_reference ds }) := compute tt.

Fixpoint template_summary_witness ds :
 { summary : template_env_summary | summary = template_summary_reference ds }.
Proof.
 refine (template_share_summary ds (fun _ => _)).
 destruct ds as [|[kn declaration] ds].
 - exact (@exist _ _ template_empty_summary eq_refl).
 - destruct (template_summary_witness ds) as [summary same].
   refine (@exist _ _ (template_summary_extend kn declaration summary) _).
   rewrite same. symmetry. apply template_summary_reference_cons.
Defined.

(** Thunks keep unused preparation out of reference and extracted execution.
    Selecting the efficient branch requires exact equality to the reference. *)
Definition template_equal_summary
 (reference efficient : unit -> template_env_summary)
 (agreement : forall _ : unit, efficient tt = reference tt) := reference tt.
Definition template_summary_of (ds : E.global_declarations) : template_env_summary :=
 template_equal_summary (fun _ => template_summary_reference ds)
   (fun _ => proj1_sig (template_summary_witness ds))
   (fun _ => proj2_sig (template_summary_witness ds)).
Lemma template_summary_shared_exact ds :
 proj1_sig (template_summary_witness ds) = template_summary_reference ds.
Proof. exact (proj2_sig (template_summary_witness ds)). Qed.

Definition pcuic_summary_of (ds : PCUICAst.PCUICEnvironment.global_declarations) : template_env_summary :=
  {| summary_quots := pcuic_quots_of ds; summary_masks := pcuic_masks_of ds |}.

(** Exact equality settles equal universes. Unequal Type universes and
    instances require a constraint-aware oracle, rather than syntactic rejection. *)
Definition template_exact_universes : template_universe_comparison :=
 {| template_sort_compare := fun s s' =>
      if eqb s s' then Some true else
      match s,s' with Sort.sType _,Sort.sType _ => None | _,_ => Some false end;
    template_sort_leq := fun s s' =>
      if eqb s s' then Some true else
      match s,s' with Sort.sType _,Sort.sType _ => None | _,_ => Some false end;
    template_instance_compare := fun u v => if eqb u v then Some true else None;
    template_instance_mask := fun _ => None;
    template_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty;
    template_quot_names := [] |}.

(** [leq_sort] relates sorts of the same kind only, and Type sorts by
    [leq_universe]. *)
Definition template_prepared_leq_sort_dec p : forall s s',
  {leq_sort (prepared_constraints p) s s'} + {~ leq_sort (prepared_constraints p) s s'}.
Proof.
  pose (compare := prepared_universe_leq_dec p). intros s s'.
  destruct s, s'; cbn.
  all: try (left; exact Logic.I).
  all: try (right; exact (fun h => h)).
  exact (compare _ _).
Defined.

(** Reuse the universe decisions of the certified checker. These operations
    consume only universe constraints, sorts and instances; they construct no
    annotated terms or computational term normal forms. *)
Definition template_prepared_universes (prepared : prepared_universes) (retro : MetaRocq.Common.Environment.Retroknowledge.t)
  (summary : template_env_summary) : template_universe_comparison :=
  let compare := prepared_universe_eq_dec prepared in
  let compare_sort := eq_sort__dec compare in
  {| template_sort_compare := fun s t => Some (if compare_sort s t then true else false);
     template_sort_leq := fun s t =>
       Some (if template_prepared_leq_sort_dec prepared s t then true else false);
     template_instance_compare := fun u v =>
       Some (forallb2 (fun x y => if compare x y then true else false) u v);
     template_instance_mask := PCUICToTemplateMovable.mask_lookup summary.(summary_masks);
     template_retroknowledge := retro;
     template_quot_names := summary.(summary_quots) |}.
(** Constraint-only universes register no primitive types. *)
Definition template_constraint_universes constraints :=
  template_prepared_universes (prepare_universes constraints) MetaRocq.Common.Environment.Retroknowledge.empty template_empty_summary.
(** The universes of an environment also carry its registered primitive types. *)
Definition template_environment_universes constraints (retro : MetaRocq.Common.Environment.Retroknowledge.t)
  (summary : template_env_summary) :=
  template_prepared_universes (prepare_universes constraints) retro summary.
(** The universes and primitive types of a PCUIC environment. *)
Definition template_universes (Σ : PCUICAst.PCUICEnvironment.global_env_ext) :=
  template_environment_universes (PCUICAst.PCUICLookup.global_ext_constraints Σ)
    Σ.1.(PCUICAst.PCUICEnvironment.retroknowledge)
    (pcuic_summary_of Σ.1.(PCUICAst.PCUICEnvironment.declarations)).

Lemma template_universes_retroknowledge (Σ : PCUICAst.PCUICEnvironment.global_env_ext) :
  (template_universes Σ).(template_retroknowledge) = Σ.1.(PCUICAst.PCUICEnvironment.retroknowledge).
Proof. reflexivity. Qed.


Definition template_and (first : option bool) (next : unit -> option bool) : option bool :=
 match first with Some true => next tt | Some false => Some false | None => None end.
Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Definition template_lookup (Σ : E.global_declarations) : kername -> option E.global_decl :=
 template_shared_lookup Σ.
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
 option_map (fun d => (d.(B.rarg), TemplateSyntaxSharing.shared_subst0 (template_recursive_subst is_cofix ds) d.(B.dbody)))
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
 TemplateSyntaxSharing.shared_subst0 (template_inductive_subst ind inst md) (subst_instance inst cd.(E.cstr_type)).
Definition template_fix_context (ds : B.mfixpoint T.term) : E.context :=
 List.rev (mapi (fun k d => E.vass d.(B.dname) (TemplateSyntaxSharing.shared_lift k 0 d.(B.dtype))) ds).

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
   | Some body => template_context_values_outer ctx (TemplateSyntaxSharing.shared_subst0 values body :: values) args
   | None => match args with [] => None | a::args => template_context_values_outer ctx (a::values) args end
   end end.
Definition template_context_values ctx args : option (list T.term) :=
 let* (values,rest) := template_context_values_outer (List.rev ctx) [] args in
 match rest with [] => Some values | _ => None end.
Fixpoint template_subst_context subs k (ctx : E.context) : E.context :=
 match ctx with [] => [] | d::ctx =>
   B.map_decl (TemplateSyntaxSharing.shared_subst subs (List.length ctx + k)) d :: template_subst_context subs k ctx end.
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
     (List.map (TemplateSyntaxSharing.shared_lift count 0) p.(T.pparams) ++ template_context_arguments indices 0) in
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
 let indices := List.map (fun t => TemplateSyntaxSharing.shared_subst params count
   (TemplateSyntaxSharing.shared_subst (template_inductive_subst ci.(ci_ind) p.(T.puinst) md)
     (List.length md.(E.ind_params) + count) (subst_instance p.(T.puinst) t))) cd.(E.cstr_indices) in
 let constructor := T.mkApps (T.tConstruct ci.(ci_ind) k p.(T.puinst))
   (List.map (TemplateSyntaxSharing.shared_lift count 0) p.(T.pparams) ++ template_context_arguments fields 0) in
 let* motive := template_motive ci md id p in
 Some (fields, T.mkApps (TemplateSyntaxSharing.shared_lift count 0 motive) (indices ++ [constructor])).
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
 Some (List.map (fun t => TemplateSyntaxSharing.shared_subst fieldValues 0 (TemplateSyntaxSharing.shared_subst values count
   (TemplateSyntaxSharing.shared_subst (template_inductive_subst ind inst md)
     (List.length md.(E.ind_params) + count) (subst_instance inst t)))) cd.(E.cstr_indices)).
Fixpoint template_extended_subst (ctx : E.context) n : list T.term :=
 match ctx with
 | [] => []
 | d::ctx => match d.(B.decl_body) with
   | None => T.tRel n :: template_extended_subst ctx (S n)
   | Some body =>
     let subs := template_extended_subst ctx n in
     TemplateSyntaxSharing.shared_subst0 subs (TemplateSyntaxSharing.shared_lift (template_assumptions ctx + n) (List.length subs) body) :: subs
   end end.
Definition template_expand_lets ctx t :=
 TemplateSyntaxSharing.shared_subst0 (template_extended_subst ctx 0) (TemplateSyntaxSharing.shared_lift (template_assumptions ctx) (List.length ctx) t).
Fixpoint template_make_projections ci (p : T.predicate T.term) c names count ctx : list T.term :=
 match ctx with
 | [] => []
 | d::ctx =>
   let previous := template_make_projections ci p c names count ctx in
   match d.(B.decl_body) with
   | Some _ => previous
   | None =>
     let fieldType := TemplateSyntaxSharing.shared_subst0 previous (template_expand_lets ctx d.(B.decl_type)) in
     let pred := {| T.puinst := p.(T.puinst); T.pparams := p.(T.pparams);
       T.pcontext := p.(T.pcontext); T.preturn := TemplateSyntaxSharing.shared_lift (List.length p.(T.pcontext)) 0 fieldType;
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
 | T.tLetIn _ b _ body => Some (TemplateSyntaxSharing.shared_subst0 [b] body)
 | T.tApp f args => match f,args with
   | T.tLambda _ _ body,a::args => Some (T.mkApps (TemplateSyntaxSharing.shared_subst0 [a] body) args)
   | T.tApp g prefix,_ => Some (T.mkApps g (prefix ++ args))
   | _,_ => option_map (fun f => T.mkApps f args) (template_surface_step f)
   end
 | _ => None end.

Module TemplateSyntacticComparison.
End TemplateSyntacticComparison.
Import TemplateSyntacticComparison.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

(** The type of a term that can be read off its head, without a recursive
    call: a variable, a sort, a cast, a global reference, a recursive block,
    or a match that stores its indices. *)
Definition template_immediate_type Σ (Γ : E.context) (t : T.term) : option T.term :=
 match t with
 | T.tRel k => option_map (fun d => TemplateSyntaxSharing.shared_lift (S k) 0 d.(B.decl_type)) (nth_error Γ k)
 | T.tSort s => Some (T.tSort (Sort.super s))
 | T.tCast _ _ A => Some A
 | T.tConst kn inst =>
   let* d := template_lookup Σ kn in
   match d with E.ConstantDecl cb => Some (subst_instance inst cb.(E.cst_type)) | _ => None end
 | T.tInd ind inst =>
   let* (_,id) := template_inductive Σ ind in Some (subst_instance inst id.(E.ind_type))
 | T.tConstruct ind k inst =>
   let* (md,cd) := template_constructor Σ ind k in Some (template_constructor_type ind inst md cd)
 | T.tCase ci p c _ =>
   match p.(T.pinvert) with
   | Some indices =>
     let* (md,id) := template_inductive Σ ci.(ci_ind) in
     template_motive_application ci md id p indices c
   | None => None
   end
 | T.tFix ds idx | T.tCoFix ds idx => option_map B.dtype (nth_error ds idx)
 | _ => None
 end.

(** A declared projection type already substitutes preceding fields by
    projections and expands parameter lets. Instantiation needs only the
    scrutinee and the parameters exposed by its inferred type. *)
Definition template_projection_type inst pd c params :=
 TemplateSyntaxSharing.shared_subst0 (c :: List.rev params) (subst_instance inst pd.(E.proj_type)).

(** A comparison reads its sort only to decide proof irrelevance, so a
    binder's relevance determines a sort to compare at. *)
Definition template_relevance_sort (r : relevance) : sort :=
 match r with Relevant => Sort.type0 | Irrelevant => sSProp end.

(** The arguments of an inductive node, parameters then indices, walk the
    declared telescope. Each argument is compared at its declaration's type
    under the left values before it, at the sort its binder's relevance
    determines; a let consumes no argument and contributes its body. *)
Definition template_inductive_telescope inst md id : E.context :=
 List.rev (B.map_context (subst_instance inst) (id.(E.ind_indices) ++ md.(E.ind_params))).

(** A record's constructor takes the record's parameters, then its
    fields, whose types are open over the block's inductives. *)
Definition template_constructor_telescope ind inst md cd : E.context :=
 List.rev (template_subst_context (template_inductive_subst ind inst md)
     (List.length md.(E.ind_params)) (B.map_context (subst_instance inst) cd.(E.cstr_args))
   ++ B.map_context (subst_instance inst) md.(E.ind_params)).
Definition template_record_projections ind npars (projs : list E.projection_body) x : list T.term :=
 mapi (fun k _ => T.tProj (mkProjection ind npars k) x) projs.

Definition template_field_is_proof (d : E.context_decl) : bool :=
 match d.(B.decl_body) with
   | Some _ => true
   | None => match d.(B.decl_name).(binder_relevance) with
     | Irrelevant => true | Relevant => false end
 end.

Definition template_constructor_fields_are_proofs (cd : E.constructor_body) : bool :=
 forallb template_field_is_proof cd.(E.cstr_args).
