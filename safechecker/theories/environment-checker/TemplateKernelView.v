(* Distributed under the terms of the MIT license. *)
(** * What the kernel checker returns

    [check_template_kernel_environment] is sound
    ([check_template_kernel_environment_sound]): what it returns is the
    Template translation of a well-formed PCUIC environment.  This file
    adds what it returns in terms of its input: a function of the input
    alone, [kernel_env_view], computed without checking anything
    ([check_template_kernel_environment_view]).

    The view of a term ([direct_cast_view], relative to the declarations
    checked before) removes casts and eta-expands bare and under-applied
    inductive types and constructors ([direct_global_checked_view]).  The
    environment view keeps the universes and the retroknowledge, and the
    name and order of every declaration, and is the view of each
    declaration relative to the views of the declarations before it
    ([kernel_decls_view]):

    - a constant: its type and body are viewed; [cst_universes] and
      [cst_relevance] are copied ([direct_constant_view]);
    - an inductive block: [ind_finite], [ind_npars], [ind_universes] and
      [ind_variance] are copied, [ind_params] are viewed; of each body,
      [ind_name], [ind_sort], [ind_kelim] and [ind_relevance] are copied;
      projection metadata is preserved when it already matches the checked
      fields, otherwise its types are viewed before exact validation; [ind_indices] are
      viewed, and [ind_type] is rebuilt as the products of the viewed
      parameters and indices over [tSort ind_sort] (the checker requires
      the input's [ind_type] to be the products of the input's parameters
      and indices: [direct_arity_body]); of each constructor, [cstr_name]
      and [cstr_arity] are copied, and [cstr_args], [cstr_indices] and
      [cstr_type] are viewed after naming the references to the block
      ([direct_name_constructor]: a variable bound to a body of the block
      becomes [tInd] of that body at the block's own universe instance)
      and abstracted back ([direct_abstract_constructor]: every [tInd] of
      a body of the block at that instance becomes the variable), the
      view being relative to the declarations before and the arities of
      the block ([stage_arities]).  The checker requires the input's
      [cstr_type] to view to the canonical constructor type it builds
      ([direct_named_constructor]), so the returned type is also that
      canonical type.

    Nothing else is computed: the checker's derived data (relevances,
    [ind_kelim]) is checked against the input. Projection names/relevances
    are preserved and their possibly viewed types are checked exactly against
    the checked fields.  The proof inverts the run of the checker through the
    partial monad ([kernel_direct_bind_inv]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Common Require UniversesDec.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectArityCheck TemplateStaged TemplateDirectConstructorCheck TemplateDirectConversionModel TemplateConstructorReadback TemplateConversion TemplateConversionTwoContexts.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From MetaRocq.SafeChecker Require Import TemplateConversionCumul.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateDeclarationUniformity.
Set Default Goal Selector "!".

(** ** Inverting runs of the partial monad *)

Lemma kernel_bind_inv {A B} (a : partial A) (f : A -> partial B) v :
  p_bind a f ↦ v -> exists w, a ↦ w /\ f w ↦ v.
Proof.
  destruct a as [da va]. intros [[p hp] e]. exists (va p). split.
  - split; [exact p|]. intros q. exact (unique_value (guarded da va) q p).
  - split; [exact hp|]. intros q.
    transitivity (value (f (va p)) hp); [apply unique_value|].
    exact (e (ex_intro _ p hp)).
Qed.

Lemma kernel_ret_inv {A} (a v : A) : p_ret a ↦ v -> a = v.
Proof. intros [d e]. exact (e d). Qed.

Lemma kernel_direct_bind_inv {X Y} (p : partial (option X)) (k : X -> partial (option Y)) y :
  direct_bind p k ↦ Some y -> exists x, p ↦ Some x /\ k x ↦ Some y.
Proof.
  unfold direct_bind. intros h. destruct (kernel_bind_inv _ _ _ h) as [[x|] [hp hk]].
  - exists x. split; assumption.
  - apply kernel_ret_inv in hk. discriminate.
Qed.

Lemma kernel_none_some {X} (x : X) : ~ (p_ret None ↦ Some x).
Proof. intros h. apply kernel_ret_inv in h. discriminate. Qed.

Ltac kernel_none := solve [exfalso; eapply kernel_none_some; eassumption].

(** ** The view *)

(** The view of a term in the staged environment of a block. *)
Definition template_direct_staged_view ds valid_instance raw :=
  @direct_cast_view (staged_completed_view ds) (staged_direct_signatures ds) valid_instance raw.

(** The universe-instance test of a declaration with universes [udecl]. *)
Definition kernel_instanceb (univs : ContextSet.t) (udecl : universes_decl) :=
  direct_instanceb (direct_ext_levels univs udecl) (direct_ext_constraints univs udecl).

Definition kernel_constant_view univs (decls : Ast.Env.global_declarations) (c : Ast.Env.constant_body) :=
  direct_constant_view decls (kernel_instanceb univs c.(Ast.Env.cst_universes)) c.

(** The signature the arity check returns. *)
Definition kernel_signature_view (decls : Ast.Env.global_declarations) valid_instance
    (raw : Ast.Env.mutual_inductive_body) : template_mutual_signature :=
  let params := direct_context_view decls valid_instance raw.(Ast.Env.ind_params) in
  direct_arity_block params
    (map (fun b => direct_arity_signature params
      (direct_context_view decls valid_instance b.(Ast.Env.ind_indices)) b) raw.(Ast.Env.ind_bodies)) raw.

(** A named constructor, viewed in the environment with the block's arities. *)
Definition kernel_named_constructor_view ds valid_instance (c : Ast.Env.constructor_body) :=
  {| Ast.Env.cstr_name := c.(Ast.Env.cstr_name);
     Ast.Env.cstr_args := @direct_context_view (staged_completed_view ds) (staged_direct_signatures ds)
       valid_instance c.(Ast.Env.cstr_args);
     Ast.Env.cstr_indices := map (template_direct_staged_view ds valid_instance) c.(Ast.Env.cstr_indices);
     Ast.Env.cstr_type := template_direct_staged_view ds valid_instance c.(Ast.Env.cstr_type);
     Ast.Env.cstr_arity := c.(Ast.Env.cstr_arity) |}.

Definition kernel_constructor_view ds valid_instance kn ninds npars u (c : Ast.Env.constructor_body) :=
  direct_abstract_constructor kn ninds npars u
    (kernel_named_constructor_view ds valid_instance (direct_name_constructor kn ninds npars u c)).

(** A body of the block, from its signature and its input. *)
Definition kernel_body_view ds valid_instance kn ninds npars u params count finite i
    (s : template_inductive_signature) (r : Ast.Env.one_inductive_body) : Ast.Env.one_inductive_body :=
  {| Ast.Env.ind_name := s.(signature_name);
     Ast.Env.ind_indices := s.(signature_indices);
     Ast.Env.ind_sort := s.(signature_sort);
     Ast.Env.ind_type := s.(signature_type);
     Ast.Env.ind_kelim := r.(Ast.Env.ind_kelim);
     Ast.Env.ind_ctors := map (kernel_constructor_view ds valid_instance kn ninds npars u) r.(Ast.Env.ind_ctors);
     Ast.Env.ind_projs := (direct_projection_metadata
       (template_direct_staged_view ds valid_instance) kn ninds i u count params s.(signature_indices) finite
       (map (kernel_constructor_view ds valid_instance kn ninds npars u) r.(Ast.Env.ind_ctors)) r).(Ast.Env.ind_projs);
     Ast.Env.ind_relevance := s.(signature_relevance) |}.

Fixpoint kernel_bodies_view ds valid_instance kn ninds npars u params count finite i
    (signatures : list template_inductive_signature) (raws : list Ast.Env.one_inductive_body) :=
  match signatures, raws with
  | s :: signatures, r :: raws =>
      kernel_body_view ds valid_instance kn ninds npars u params count finite i s r ::
      kernel_bodies_view ds valid_instance kn ninds npars u params count finite (S i) signatures raws
  | _, _ => []
  end.

Definition kernel_inductive_view univs (decls : Ast.Env.global_declarations) kn
    (raw : Ast.Env.mutual_inductive_body) : Ast.Env.mutual_inductive_body :=
  let valid_instance := kernel_instanceb univs raw.(Ast.Env.ind_universes) in
  let signature := kernel_signature_view decls valid_instance raw in
  let ds := stage_arities decls kn signature in
  let u := Instance.of_level_instance (abstract_instance signature.(signature_universes)) in
  direct_finished_block signature
    (kernel_bodies_view ds valid_instance kn #|signature.(signature_bodies)|
      #|signature.(signature_params)| u signature.(signature_params) signature.(signature_npars) signature.(signature_finite) 0
      signature.(signature_bodies) raw.(Ast.Env.ind_bodies)).

(** A constant registered as a primitive type ([direct_registered_tags])
    is checked against its primitive shape and returned unchanged. *)
Definition kernel_decl_view univs retro decls kn (d : Ast.Env.global_decl) : Ast.Env.global_decl :=
  match d with
  | Ast.Env.ConstantDecl c =>
      match direct_registered_tags retro kn with
      | [] => Ast.Env.ConstantDecl (kernel_constant_view univs decls c)
      | _ => Ast.Env.ConstantDecl c
      end
  | Ast.Env.InductiveDecl m => Ast.Env.InductiveDecl (kernel_inductive_view univs decls kn m)
  end.

(** Declarations are newest first: each is viewed relative to the views
    of the older ones. *)
Fixpoint kernel_decls_view univs retro (raws : Ast.Env.global_declarations) : Ast.Env.global_declarations :=
  match raws with
  | [] => []
  | (kn, d) :: rest =>
      let ds := kernel_decls_view univs retro rest in (kn, kernel_decl_view univs retro ds kn d) :: ds
  end.

Definition kernel_env_view (raw : Ast.Env.global_env) : Ast.Env.global_env :=
  {| Ast.Env.universes := raw.(Ast.Env.universes);
     Ast.Env.declarations :=
       kernel_decls_view raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) raw.(Ast.Env.declarations);
     Ast.Env.retroknowledge := raw.(Ast.Env.retroknowledge) |}.

(** What the checker requires of an input it accepts, and the view does
    not record: the arity of every body of a block is the products of the
    block's parameters and of the body's indices over its sort. *)
Definition kernel_arity_ok (params : Ast.Env.context) (b : Ast.Env.one_inductive_body) : Prop :=
  b.(Ast.Env.ind_type) =
    template_products params (template_products b.(Ast.Env.ind_indices) (Ast.tSort b.(Ast.Env.ind_sort))).

Definition kernel_decl_ok (d : Ast.Env.global_decl) : Prop :=
  match d with
  | Ast.Env.ConstantDecl _ => True
  | Ast.Env.InductiveDecl m => Forall (kernel_arity_ok m.(Ast.Env.ind_params)) m.(Ast.Env.ind_bodies)
  end.

Definition kernel_env_ok (raw : Ast.Env.global_env) : Prop :=
  Forall (fun kd => kernel_decl_ok kd.2) raw.(Ast.Env.declarations).

(** ** What the checker returns, relative to the view

    The view is a function of the input, and the checker returns it except
    at a constant whose body the term directed check rejects: the Cumul
    fallback (note 69) compares the inferred type of the body with its
    declared type and returns the body elaborated by the plan of that
    comparison ([direct_constant_eta]).  The plan comes from a comparison,
    so no function of the input computes it without checking (note 74):
    the checked environment is related to its input declaration by
    declaration, each one either the view of the input declaration or, at
    an unregistered constant, its elaboration by a plan the comparison
    accepts.  The older declarations are the checked ones. *)

(** The universe comparison a constant of the declarations [decls] with
    universes [udecl] is checked with. *)
Definition kernel_universes univs retro (decls : Ast.Env.global_declarations) udecl :=
  template_prepared_universes (UniversesDec.prepare_universes (direct_ext_constraints univs udecl)) retro
    (template_quot_names_of decls).

Definition kernel_constant_eta univs retro (decls : Ast.Env.global_declarations)
    (c c' : Ast.Env.constant_body) : Prop :=
  let valid_instance := kernel_instanceb univs c.(Ast.Env.cst_universes) in
  exists b B plan,
    c.(Ast.Env.cst_quot) = None /\ c.(Ast.Env.cst_body) = Some b /\
    template_backend_cumul decls (kernel_universes univs retro decls c.(Ast.Env.cst_universes)) [] B
      (direct_cast_view decls valid_instance c.(Ast.Env.cst_type)) ↦ Some (Some plan) /\
    c' = direct_constant_eta_view decls valid_instance c
      (template_cumul_elaborate plan (direct_cast_view decls valid_instance b)).

Definition kernel_decl_rel univs retro decls kn (raw d : Ast.Env.global_decl) : Prop :=
  d = kernel_decl_view univs retro decls kn raw \/
  exists c c', raw = Ast.Env.ConstantDecl c /\ direct_registered_tags retro kn = [] /\
    kernel_constant_eta univs retro decls c c' /\ d = Ast.Env.ConstantDecl c'.

Inductive kernel_decls_rel univs retro :
    Ast.Env.global_declarations -> Ast.Env.global_declarations -> Prop :=
| kernel_decls_rel_nil : kernel_decls_rel univs retro [] []
| kernel_decls_rel_cons kn raw d raws ds :
    kernel_decls_rel univs retro raws ds -> kernel_decl_rel univs retro ds kn raw d ->
    kernel_decls_rel univs retro ((kn, raw) :: raws) ((kn, d) :: ds).

Definition kernel_env_rel (raw Σt : Ast.Env.global_env) : Prop :=
  Σt.(Ast.Env.universes) = raw.(Ast.Env.universes) /\
  Σt.(Ast.Env.retroknowledge) = raw.(Ast.Env.retroknowledge) /\
  kernel_decls_rel raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge)
    raw.(Ast.Env.declarations) Σt.(Ast.Env.declarations).

(** The view is related to its input. *)
Lemma kernel_decls_view_rel univs retro raws :
  kernel_decls_rel univs retro raws (kernel_decls_view univs retro raws).
Proof.
  induction raws as [|[kn raw] rest ih]; cbn [kernel_decls_view]; constructor; [exact ih|now left].
Qed.

Lemma kernel_env_view_rel raw : kernel_env_rel raw (kernel_env_view raw).
Proof. split; [reflexivity|split; [reflexivity|apply kernel_decls_view_rel]]. Qed.

(** ** The checker returns a related declaration *)

(** The constructors of a checked block. *)
Section Constructors.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations universes}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).

Lemma kernel_named_constructor_inv kn i u params indices raw data :
  direct_named_constructor declarations universes valid_sort valid_instance guard kn i u params indices raw
    ↦ Some data ->
  data.(direct_constructor_checked) =
    {| Ast.Env.cstr_name := raw.(Ast.Env.cstr_name);
       Ast.Env.cstr_args := direct_context_view declarations valid_instance raw.(Ast.Env.cstr_args);
       Ast.Env.cstr_indices := map (direct_cast_view declarations valid_instance) raw.(Ast.Env.cstr_indices);
       Ast.Env.cstr_type := direct_cast_view declarations valid_instance raw.(Ast.Env.cstr_type);
       Ast.Env.cstr_arity := raw.(Ast.Env.cstr_arity) |}.
Proof.
  unfold direct_named_constructor. intros h.
  apply kernel_direct_bind_inv in h as [sorts [_ h]].
  destruct (eqb _ _); [|kernel_none].
  apply kernel_direct_bind_inv in h as [? [_ h]].
  apply kernel_direct_bind_inv in h as [? [_ h]].
  match type of h with context [if ?a == ?b then _ else _] =>
    destruct (eqb_specT a b) as [same|]; [|kernel_none] end.
  apply kernel_ret_inv in h. injection h as <-. cbn. now rw same.
Qed.

Lemma kernel_block_constructor_inv kn ninds i u params indices raw data :
  direct_block_constructor declarations universes valid_sort valid_instance guard kn ninds i u params indices raw
    ↦ Some data ->
  data.(direct_constructor_checked) =
    direct_abstract_constructor kn ninds #|params| u
      {| Ast.Env.cstr_name := (direct_name_constructor kn ninds #|params| u raw).(Ast.Env.cstr_name);
         Ast.Env.cstr_args := direct_context_view declarations valid_instance
           (direct_name_constructor kn ninds #|params| u raw).(Ast.Env.cstr_args);
         Ast.Env.cstr_indices := map (direct_cast_view declarations valid_instance)
           (direct_name_constructor kn ninds #|params| u raw).(Ast.Env.cstr_indices);
         Ast.Env.cstr_type := direct_cast_view declarations valid_instance
           (direct_name_constructor kn ninds #|params| u raw).(Ast.Env.cstr_type);
         Ast.Env.cstr_arity := (direct_name_constructor kn ninds #|params| u raw).(Ast.Env.cstr_arity) |}.
Proof.
  unfold direct_block_constructor. intros h.
  apply kernel_direct_bind_inv in h as [named [hnamed h]].
  apply kernel_ret_inv in h. injection h as <-. cbn.
  now rw (kernel_named_constructor_inv _ _ _ _ _ _ _ hnamed).
Qed.

Lemma kernel_block_constructors_inv kn ninds i u params indices raws datas :
  direct_block_constructors declarations universes valid_sort valid_instance guard kn ninds i u params indices raws
    ↦ Some datas ->
  map direct_constructor_checked datas =
    map (fun raw => direct_abstract_constructor kn ninds #|params| u
      {| Ast.Env.cstr_name := (direct_name_constructor kn ninds #|params| u raw).(Ast.Env.cstr_name);
         Ast.Env.cstr_args := direct_context_view declarations valid_instance
           (direct_name_constructor kn ninds #|params| u raw).(Ast.Env.cstr_args);
         Ast.Env.cstr_indices := map (direct_cast_view declarations valid_instance)
           (direct_name_constructor kn ninds #|params| u raw).(Ast.Env.cstr_indices);
         Ast.Env.cstr_type := direct_cast_view declarations valid_instance
           (direct_name_constructor kn ninds #|params| u raw).(Ast.Env.cstr_type);
         Ast.Env.cstr_arity := (direct_name_constructor kn ninds #|params| u raw).(Ast.Env.cstr_arity) |}) raws.
Proof.
  induction raws as [|raw raws ih] in datas |- *; cbn [direct_block_constructors].
  - intros h. apply kernel_ret_inv in h. injection h as <-. reflexivity.
  - intros h. apply kernel_direct_bind_inv in h as [data [hdata h]].
    apply kernel_direct_bind_inv in h as [rest [hrest h]].
    apply kernel_ret_inv in h. injection h as <-. cbn [map].
    now rw (kernel_block_constructor_inv _ _ _ _ _ _ _ _ hdata) (ih _ hrest).
Qed.
End Constructors.

Lemma kernel_staged_constructors_inv ds levels constraints retro valid_sort guard kn ninds i u params indices raws datas :
  staged_block_constructors ds levels constraints retro valid_sort guard kn ninds i u params indices raws ↦ Some datas ->
  map direct_constructor_checked datas =
    map (kernel_constructor_view ds (direct_instanceb levels constraints) kn ninds #|params| u) raws.
Proof.
  unfold staged_block_constructors, staged_prepared_block_constructors. intros h.
  eapply kernel_block_constructors_inv in h. exact h.
Qed.

Lemma kernel_inductive_bodies_inv ds levels constraints retro valid_sort guard kn signature i
    bodies raws checked :
  direct_inductive_bodies ds levels constraints retro valid_sort guard kn signature i bodies raws ↦ Some checked ->
  checked = kernel_bodies_view ds (direct_instanceb levels constraints) kn
    #|signature.(signature_bodies)| #|signature.(signature_params)|
    (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
    signature.(signature_params) signature.(signature_npars) signature.(signature_finite) i bodies raws.
Proof.
  induction bodies as [|body bodies ih] in i, raws, checked |- *; destruct raws as [|raw raws];
    unfold direct_inductive_bodies in *; cbn [direct_prepared_inductive_bodies kernel_bodies_view]; intros h;
    try kernel_none.
  - apply kernel_ret_inv in h. now injection h as <-.
  - apply kernel_direct_bind_inv in h as [one [hone h]].
    apply kernel_direct_bind_inv in h as [rest [hrest h]].
    apply kernel_ret_inv in h. injection h as <-. f_equal; [|exact (ih _ _ _ hrest)].
    unfold direct_prepared_inductive_body in hone.
    apply kernel_direct_bind_inv in hone as [datas [hdatas hone]].
    unfold direct_prepared_finish_constructor_checks in hone.
    apply kernel_bind_inv in hone as [positive [_ hone]].
    unfold direct_prepared_finish_constructor_metadata in hone.
    destruct (_ && _ && _); [|kernel_none].
    apply kernel_ret_inv in hone. injection hone as <-.
    pose proof (samectors := kernel_staged_constructors_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdatas).
    unfold direct_finished_body, kernel_body_view, direct_staged_projection_metadata.
    rewrite samectors.
    unfold TemplateDirectInductive.ninds, TemplateDirectInductive.params, TemplateDirectInductive.u.
    f_equal. unfold direct_projection_metadata.
    match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Section Arities.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).

Lemma kernel_arity_bodies_inv params raws bodies :
  direct_arity_bodies declarations universes valid_sort valid_instance guard params raws ↦ Some bodies ->
  bodies = map (fun b => direct_arity_signature (direct_context_view declarations valid_instance params)
    (direct_context_view declarations valid_instance b.(Ast.Env.ind_indices)) b) raws /\
  Forall (kernel_arity_ok params) raws.
Proof.
  induction raws as [|raw raws ih] in bodies |- *; cbn [direct_arity_bodies map].
  - intros h. apply kernel_ret_inv in h. injection h as <-. split; [reflexivity|constructor].
  - intros h. apply kernel_direct_bind_inv in h as [b [hb h]].
    apply kernel_direct_bind_inv in h as [bs [hbs h]].
    apply kernel_ret_inv in h. injection h as <-. destruct (ih _ hbs) as [-> hok].
    unfold direct_arity_body in hb. destruct (_ && _ && _) eqn:hc; [|kernel_none].
    apply andb_prop in hc as [_ he]. apply eqb_eq in he.
    apply kernel_direct_bind_inv in hb as [? [_ hb]].
    apply kernel_ret_inv in hb. injection hb as <-.
    split; [reflexivity|constructor; [exact he|exact hok]].
Qed.

Lemma kernel_arities_inv kn univs raw signature :
  direct_arities declarations universes valid_sort valid_instance guard kn univs raw ↦ Some signature ->
  signature = kernel_signature_view declarations valid_instance raw /\
  kernel_decl_ok (Ast.Env.InductiveDecl raw).
Proof.
  unfold direct_arities, direct_arities_with_universe_check. intros h.
  destruct (direct_freshb _ _); [|kernel_none].
  destruct (on_udecl_dec _ _); [|kernel_none].
  destruct (Nat.eqb _ _ && (Nat.leb _ _ && template_variance_universes_ok raw)); [|kernel_none].
  apply kernel_direct_bind_inv in h as [? [_ h]].
  apply kernel_direct_bind_inv in h as [bodies [hbodies h]].
  apply kernel_ret_inv in h. injection h as <-.
  destruct (kernel_arity_bodies_inv _ _ _ hbodies) as [-> hok].
  split; [reflexivity|exact hok].
Qed.
End Arities.

Lemma kernel_inductive_inv sprop guard (env : Ast.Env.global_env_ext) kn raw checked :
  direct_inductive sprop guard env kn raw ↦ Some checked ->
  checked = kernel_inductive_view env.1.(Ast.Env.universes) env.1.(Ast.Env.declarations) kn raw /\
  kernel_decl_ok (Ast.Env.InductiveDecl raw).
Proof.
  unfold direct_inductive, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. intros h.
  apply kernel_direct_bind_inv in h as [signature [hsignature h]].
  apply kernel_arities_inv in hsignature as [-> hok].
  apply kernel_direct_bind_inv in h as [bodies [hbodies h]].
  destruct (template_variance_okb _); [|kernel_none].
  apply kernel_ret_inv in h. injection h as <-.
  apply (kernel_inductive_bodies_inv _ _ _ _ _ _ _ _ _ _ _ _) in hbodies as ->. split; [reflexivity|exact hok].
Qed.

(** The checked constant is its view or, by the Cumul fallback, the body
    elaborated by the plan of an accepted comparison. *)
Lemma kernel_constant_check_inv decls universes `{backend : template_split_backend decls universes}
    valid_sort valid_instance guard retro kn raw c :
  direct_constant_check decls universes valid_sort valid_instance guard retro kn raw ↦ Some c ->
  c = direct_constant_view decls valid_instance raw \/
  exists b B plan, raw.(Ast.Env.cst_quot) = None /\ raw.(Ast.Env.cst_body) = Some b /\
    template_backend_cumul decls universes [] B (direct_cast_view decls valid_instance raw.(Ast.Env.cst_type))
      ↦ Some (Some plan) /\
    c = direct_constant_eta_view decls valid_instance raw
      (template_cumul_elaborate plan (direct_cast_view decls valid_instance b)).
Proof.
  unfold direct_constant_check. intros h. apply kernel_bind_inv in h as [[s|] [_ h]].
  { apply kernel_ret_inv in h. injection h as <-. now left. }
  apply kernel_direct_bind_inv in h as [b' [hb h]].
  apply kernel_ret_inv in h. injection h as <-. right.
  unfold direct_constant_eta in hb.
  destruct (Ast.Env.cst_quot raw) eqn:quot; [kernel_none|].
  destruct (Ast.Env.cst_body raw) as [b|] eqn:body; [|kernel_none].
  apply kernel_direct_bind_inv in hb as [s [_ hb]].
  destruct eqb; [|kernel_none].
  apply kernel_direct_bind_inv in hb as [B [_ hb]].
  apply kernel_direct_bind_inv in hb as [[plan|] [hplan hb]]; [|kernel_none].
  apply kernel_ret_inv in hb. injection hb as <-.
  exists b, B, plan. split; [reflexivity|split; [reflexivity|split; [exact hplan|reflexivity]]].
Qed.

Lemma kernel_uniform_inductive_inv sprop guard (env : Ast.Env.global_env_ext) kn raw checked :
  direct_uniform_inductive sprop guard env kn raw ↦ Some checked ->
  checked = kernel_inductive_view env.1.(Ast.Env.universes) env.1.(Ast.Env.declarations) kn raw /\
  kernel_decl_ok (Ast.Env.InductiveDecl raw).
Proof.
  unfold direct_uniform_inductive. intros h.
  apply kernel_direct_bind_inv in h as [out [hout h]].
  apply uniform_bind_observation in h as [accepted [_ h]].
  apply kernel_ret_inv in h. destruct accepted; [injection h as <-|discriminate].
  exact (kernel_inductive_inv _ _ _ _ _ _ hout).
Qed.

Lemma kernel_global_declaration_inv sprop guard iguard univs retro decls kn raw d :
  direct_global_declaration sprop guard (direct_uniform_inductive sprop iguard) univs retro decls kn raw ↦ Some d ->
  kernel_decl_rel univs retro decls kn raw d /\ kernel_decl_ok raw.
Proof.
  unfold direct_global_declaration. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs). intros h.
  destruct (direct_freshb _ _); [|kernel_none].
  destruct (on_udecl_dec _ _); [|kernel_none].
  destruct raw as [c|m].
  - unfold kernel_decl_rel. cbn [kernel_decl_view]. destruct (direct_registered_tags retro kn) eqn:tags.
    + apply kernel_direct_bind_inv in h as [c' [hc h]].
      apply kernel_ret_inv in h. injection h as <-. split; [|exact I].
      apply kernel_constant_check_inv in hc as [->|[b [B [plan [quot [body [hplan ->]]]]]]].
      * left. reflexivity.
      * right. eexists c, _. split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
        exists b, B, plan. split; [exact quot|split; [exact body|split; [exact hplan|reflexivity]]].
    + destruct forallb; [|kernel_none].
      apply kernel_ret_inv in h. injection h as <-. split; [left; reflexivity|exact I].
  - apply kernel_direct_bind_inv in h as [checked [hchecked h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply kernel_uniform_inductive_inv in hchecked as [-> hok]. split; [left; reflexivity|exact hok].
Qed.

Lemma kernel_global_declarations_inv sprop guard iguard univs retro raws ds :
  direct_global_declarations sprop guard (direct_uniform_inductive sprop iguard) univs retro raws ↦ Some ds ->
  kernel_decls_rel univs retro raws ds /\ Forall (fun kd => kernel_decl_ok kd.2) raws.
Proof.
  induction raws as [|[kn raw] rest ih] in ds |- *; cbn [direct_global_declarations].
  - intros h. apply kernel_ret_inv in h. injection h as <-. split; constructor.
  - intros h. apply kernel_direct_bind_inv in h as [decls [hdecls h]].
    apply ih in hdecls as [hrel hok].
    apply kernel_direct_bind_inv in h as [d [hd h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply kernel_global_declaration_inv in hd as [hd hdok]. split; constructor; assumption.
Qed.

Lemma kernel_environment_inv sprop guard raw Σt :
  direct_kernel_environment sprop guard raw ↦ Some Σt -> kernel_env_rel raw Σt /\ kernel_env_ok raw.
Proof.
  unfold direct_kernel_environment, direct_global_environment. intros h.
  destruct (on_global_univs_dec _); [|kernel_none].
  apply kernel_direct_bind_inv in h as [ds [hds h]].
  apply kernel_ret_inv in h. injection h as <-.
  apply kernel_global_declarations_inv in hds as [hrel hok].
  split; [split; [reflexivity|split; [reflexivity|exact hrel]]|exact hok].
Qed.

(** What the checker returns is related to its input declaration by
    declaration ([kernel_env_rel]: the view, or at a constant the Cumul
    elaboration of its body, note 74), and the arities of the input's
    blocks are the products of their parameters and indices. *)
Theorem check_template_kernel_environment_view {gc : GuardChecker} {tgc : TemplateGuardChecker}
    sprop raw certificate Σt :
  check_template_kernel_environment sprop raw certificate = Some Σt ->
  kernel_env_rel raw Σt /\ kernel_env_ok raw.
Proof.
  intros accepted. apply (kernel_environment_inv sprop template_recursive_guard).
  exact (proj2 (hasdef_equiv _ _ _) accepted).
Qed.
