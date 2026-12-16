(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Primitive Kernames.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICAnnotationSkeleton PCUICNamelessDef PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast TemplateBasicAst TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversion
  TemplateGuardSpecification TemplateConversionFoundations TemplateBlockReadback
  TemplateCheckCompleteness TemplateRecovery.
Import TemplateConversionContexts TemplateConversionBlock.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICGuardCorrectProofs PCUICFixShapeSubst.

Module B := TemplateBasicAst.
Module E := Ast.Env.

Local Definition placeholder := tSort Sort.type0.
Local Definition placeholder_binder :=
  {| binder_name := nAnon; binder_relevance := Relevant |}.
Local Definition skeleton_app f a :=
  tApp placeholder_binder Sort.type0 Sort.type0 placeholder placeholder f a.
Local Definition skeleton_binder na := vass (anonymize na) Sort.type0 placeholder.

(** Read the guard's syntax from Template. The extra slots of PCUIC syntax
    carry fixed placeholders. In particular no sort inference is performed.
    Template spines headed by an inductive or constructor supply the arguments
    of a single saturated node. *)
Fixpoint template_guard_skeleton (t : Ast.term) : term :=
  match t with
  | Ast.tRel n => tRel n
  | Ast.tVar id => tVar id
  | Ast.tEvar e args => tEvar e (map template_guard_skeleton args)
  | Ast.tSort s => tSort s
  | Ast.tCast t _ _ => template_guard_skeleton t
  | Ast.tProd na A B =>
    tProd (anonymize na) Sort.type0 Sort.type0 (template_guard_skeleton A) (template_guard_skeleton B)
  | Ast.tLambda na A b =>
    tLambda (anonymize na) Sort.type0 Sort.type0 (template_guard_skeleton A) placeholder (template_guard_skeleton b)
  | Ast.tLetIn na b A t =>
    tLetIn (anonymize na) Sort.type0 (template_guard_skeleton b) (template_guard_skeleton A)
      (template_guard_skeleton t) placeholder
  | Ast.tApp f args =>
    let args := map template_guard_skeleton args in
    match f with
    | Ast.tInd i u => tInd i u args
    | Ast.tConstruct i c u => tConstruct i c u args
    | _ => fold_left skeleton_app args (template_guard_skeleton f)
    end
  | Ast.tConst c u => tConst c u
  | Ast.tInd i u => tInd i u []
  | Ast.tConstruct i c u => tConstruct i c u []
  | Ast.tCase ci p c brs =>
    tCase ci
      {| puinst := p.(Ast.puinst); psort := Sort.type0;
         pparams := map template_guard_skeleton p.(Ast.pparams);
         pindices := match p.(Ast.pinvert) with
                     | Some indices => map template_guard_skeleton indices
                     | None => []
                     end;
         pcontext := map skeleton_binder p.(Ast.pcontext);
         preturn := template_guard_skeleton p.(Ast.preturn) |}
      (template_guard_skeleton c)
      (map (fun b => {| bcontext := map skeleton_binder b.(Ast.bcontext);
                       bbody := template_guard_skeleton b.(Ast.bbody) |}) brs)
  | Ast.tProj p t => tProj p Instance.empty [] Sort.type0 (template_guard_skeleton t)
  | Ast.tFix defs i =>
    tFix (map (fun d => {| dname := anonymize d.(B.dname);
                          dtype := template_guard_skeleton d.(B.dtype);
                          dbody := template_guard_skeleton d.(B.dbody);
                          rarg := d.(B.rarg); dsort := Sort.type0 |}) defs) i
  | Ast.tCoFix defs i =>
    tCoFix (map (fun d => {| dname := anonymize d.(B.dname);
                            dtype := template_guard_skeleton d.(B.dtype);
                            dbody := template_guard_skeleton d.(B.dbody);
                            rarg := d.(B.rarg); dsort := Sort.type0 |}) defs) i
  | Ast.tNat ind value => tNat ind value
  | Ast.tStr names payload t => tStr names payload (template_guard_skeleton t)
  | Ast.tInt x => tPrim (primInt; primIntModel x)
  | Ast.tFloat x => tPrim (primFloat; primFloatModel x)
  | Ast.tString x => tPrim (primString; primStringModel x)
  | Ast.tArray u elems d A =>
    tPrim (primArray; primArrayModel
      {| array_universe := u; array_value := map template_guard_skeleton elems;
         array_default := template_guard_skeleton d; array_type := template_guard_skeleton A |})
  end.

(** A genuine application extends the ordinary spine. The two special
    global heads are handled by the saturated-node clauses above. *)
Lemma template_guard_skeleton_mkApps_ordinary f args :
  ordinary_template_head (application_head f) = true ->
  template_guard_skeleton (Ast.mkApps f args) =
  fold_left skeleton_app (map template_guard_skeleton args) (template_guard_skeleton f).
Proof.
  destruct args as [|a args]; [reflexivity|].
  destruct f; try reflexivity; try discriminate.
  destruct f; try discriminate;
    cbn [Ast.mkApps template_guard_skeleton]; now rewrite map_app, fold_left_app.
Qed.

Definition template_guard_definition (d : B.def Ast.term) : def sort term :=
  {| dname := anonymize d.(B.dname); dtype := template_guard_skeleton d.(B.dtype);
     dbody := template_guard_skeleton d.(B.dbody); rarg := d.(B.rarg); dsort := Sort.type0 |}.

Local Definition skeleton_context (ctx : E.context) : context :=
  map (fun d => {| decl_name := anonymize d.(B.decl_name);
                   decl_body := option_map template_guard_skeleton d.(B.decl_body);
                   decl_type := template_guard_skeleton d.(B.decl_type);
                   decl_sort := Sort.type0 |}) ctx.

Local Definition restore_guard_constructor subs npars (c : E.constructor_body) : E.constructor_body :=
  let restore k := TemplateSyntaxSharing.shared_subst subs k in
  {| E.cstr_name := c.(E.cstr_name);
     E.cstr_args := template_subst_context subs npars c.(E.cstr_args);
     E.cstr_indices := map (restore (npars + #|c.(E.cstr_args)|)) c.(E.cstr_indices);
     E.cstr_type := restore 0 c.(E.cstr_type);
     E.cstr_arity := c.(E.cstr_arity) |}.

Local Definition skeleton_constructor (c : E.constructor_body) : constructor_body :=
  {| cstr_name := c.(E.cstr_name);
     cstr_args := skeleton_context c.(E.cstr_args);
     cstr_indices := map template_guard_skeleton c.(E.cstr_indices);
     cstr_type := template_guard_skeleton c.(E.cstr_type);
     cstr_arity := c.(E.cstr_arity) |}.

(** Constructor declarations store references to their mutual block as
    indices. Undo that abstraction before extracting the structural view. *)
Lemma restore_guard_constructor_exact {A} kn u (bodies : list A) npars c :
  restore_guard_constructor (template_block_values kn u bodies) npars
    (trans_constructor_body kn #|bodies| npars u c) =
  {| E.cstr_name := c.(cstr_name); E.cstr_args := trans_local c.(cstr_args);
     E.cstr_indices := map trans c.(cstr_indices); E.cstr_type := trans c.(cstr_type);
     E.cstr_arity := c.(cstr_arity) |}.
Proof.
  destruct (translated_constructor_naming kn #|bodies| npars u c) as [fields [indices typ]].
  unfold restore_guard_constructor.
  rewrite template_subst_block_context, fields.
  unfold TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
  rewrite template_subst_block, typ.
  erewrite map_ext; [rewrite indices; reflexivity|].
  intro t. apply template_subst_block.
Qed.

Local Definition skeleton_inductive subs npars (b : E.one_inductive_body)
    : one_inductive_body :=
  {| ind_name := b.(E.ind_name); ind_indices := skeleton_context b.(E.ind_indices);
     ind_sort := b.(E.ind_sort); ind_type := template_guard_skeleton b.(E.ind_type);
     ind_type_sort := Sort.type0; ind_kelim := Some b.(E.ind_kelim);
     ind_ctors := map (fun c => skeleton_constructor (restore_guard_constructor subs npars c))
       b.(E.ind_ctors);
     ind_projs := [];
     ind_relevance := b.(E.ind_relevance) |}.

(** Projection declarations are irrelevant to the guard's inductive lookup. A
    projection in a term still carries its computational projection index. *)
Definition guard_inductive_without_projections (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
     ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
     ind_ctors := b.(ind_ctors); ind_projs := []; ind_relevance := b.(ind_relevance) |}.

Definition guard_block_without_projections (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := m.(ind_finite); ind_npars := m.(ind_npars);
     ind_npars_rec := m.(ind_npars_rec); ind_params := m.(ind_params);
     ind_bodies := map guard_inductive_without_projections m.(ind_bodies);
     ind_universes := m.(ind_universes); ind_variance := m.(ind_variance) |}.

Definition template_guard_inductive kn (m : E.mutual_inductive_body) : mutual_inductive_body :=
  let u := Instance.of_level_instance (abstract_instance m.(E.ind_universes)) in
  let subs := template_inductive_subst (mkInd kn 0) u m in
  {| ind_finite := m.(E.ind_finite); ind_npars := m.(E.ind_npars);
     ind_npars_rec := m.(E.ind_npars_rec); ind_params := skeleton_context m.(E.ind_params);
     ind_bodies := map (skeleton_inductive subs #|m.(E.ind_params)|) m.(E.ind_bodies);
     ind_universes := m.(E.ind_universes); ind_variance := m.(E.ind_variance) |}.

Definition guard_term_exact t :=
  template_guard_skeleton (trans t) = nl (annotation_skeleton t).

Definition guard_context_exact (ctx : context) :=
  Forall (fun d => guard_term_exact d.(decl_type) /\
    option_default guard_term_exact d.(decl_body) True) ctx.

Local Lemma skeleton_context_trans ctx :
  guard_context_exact ctx ->
  skeleton_context (trans_local ctx) = nlctx (recursive_skeleton_context ctx).
Proof.
  induction 1 as [|[na body ty s] ctx [typ value] exact_ctx ih]; cbn;
    [reflexivity|].
  unfold skeleton_context, trans_local, nlctx, recursive_skeleton_context in ih. rewrite ih. unfold guard_term_exact in typ, value. cbn in typ, value.
  destruct body as [body|]; cbn in *; now rewrite typ, ?value.
Qed.

Definition guard_constructor_exact (c : constructor_body) :=
  guard_context_exact c.(cstr_args) /\
  Forall guard_term_exact c.(cstr_indices) /\ guard_term_exact c.(cstr_type).

Local Lemma skeleton_constructor_trans {A} kn u (bodies : list A) npars c :
  guard_constructor_exact c ->
  skeleton_constructor (restore_guard_constructor (template_block_values kn u bodies)
    npars (trans_constructor_body kn #|bodies| npars u c)) =
  nl_constructor_body (guard_constructor_skeleton c).
Proof.
  intros [fields [indices typ]].
  rewrite restore_guard_constructor_exact.
  unfold skeleton_constructor, nl_constructor_body, guard_constructor_skeleton.
  cbn [E.cstr_name E.cstr_args E.cstr_indices E.cstr_type E.cstr_arity cstr_name cstr_args cstr_indices cstr_type cstr_arity]. rewrite (skeleton_context_trans _ fields).
  unfold guard_term_exact in *. rewrite typ, !map_map.
  f_equal. induction indices as [|i rest exact_index exact_rest ih]; cbn;
    [reflexivity|now rewrite exact_index, ih].
Qed.

Definition guard_inductive_exact (b : one_inductive_body) :=
  guard_context_exact b.(ind_indices) /\ guard_term_exact b.(ind_type) /\
  Forall guard_constructor_exact b.(ind_ctors).

Definition guard_block_fields_exact (m : mutual_inductive_body) :=
  guard_context_exact m.(ind_params) /\ Forall guard_inductive_exact m.(ind_bodies).

Local Lemma skeleton_inductive_trans {A} kn u (bodies : list A) npars b raw :
  trans_one_ind_body kn #|bodies| npars u b = Some raw ->
  guard_inductive_exact b ->
  skeleton_inductive (template_block_values kn u bodies) npars raw =
  guard_inductive_without_projections (nl_one_inductive_body (guard_inductive_skeleton b)).
Proof.
  intros translated [indices [typ ctors]].
  unfold trans_one_ind_body in translated.
  destruct (ind_kelim b) as [kelim|] eqn:permission; [|discriminate].
  injection translated as <-.
  unfold skeleton_inductive, guard_inductive_without_projections, nl_one_inductive_body, guard_inductive_skeleton.
  cbn [option_map E.ind_name E.ind_indices E.ind_sort E.ind_type E.ind_kelim
    E.ind_ctors E.ind_projs E.ind_relevance ind_name ind_indices ind_sort
    ind_type ind_type_sort ind_kelim ind_ctors ind_projs ind_relevance].
  unfold guard_term_exact in typ.
  rewrite (skeleton_context_trans _ indices), typ, permission.
  assert (ctor_views :
    map (fun c => skeleton_constructor
      (restore_guard_constructor (template_block_values kn u bodies) npars c))
      (map (trans_constructor_body kn #|bodies| npars u) b.(ind_ctors)) =
    map nl_constructor_body (map guard_constructor_skeleton b.(ind_ctors))).
  { induction ctors as [|c cs exact_ctor cs_exact ih]; cbn; [reflexivity|].
    now rewrite (skeleton_constructor_trans kn u bodies npars c exact_ctor), ih. }
  now rewrite ctor_views.
Qed.

Lemma template_guard_inductive_trans kn m raw :
  trans_minductive_body kn m = Some raw ->
  guard_block_fields_exact m ->
  template_guard_inductive kn raw = guard_block_without_projections (nl_mutual_inductive_body (guard_block_skeleton m)).
Proof.
  intros translated [params fields].
  pose proof (len := template_translated_block_length _ _ _ translated).
  unfold trans_minductive_body in translated.
  destruct (map_option_out _) as [bs|] eqn:translated_bodies; [|discriminate].
  injection translated as <-.
  unfold template_guard_inductive.
  cbn [E.ind_universes E.ind_finite E.ind_npars E.ind_npars_rec E.ind_params
    E.ind_bodies E.ind_variance].
  change (List.length bs = List.length m.(ind_bodies)) in len.
  unfold template_inductive_subst.
  set (u := Instance.of_level_instance (abstract_instance m.(ind_universes))) in *.
  change (List.rev (mapi (fun k _ => Ast.tInd (mkInd kn k) u) bs))
    with (template_block_values kn u bs).
  unfold guard_block_without_projections, nl_mutual_inductive_body, guard_block_skeleton.
  cbn [ind_finite ind_npars ind_npars_rec ind_params ind_bodies ind_universes ind_variance].
  rewrite (skeleton_context_trans _ params), trans_local_length.
  enough (wanted : map (skeleton_inductive (template_block_values kn u bs) #|m.(ind_params)|) bs =
    map guard_inductive_without_projections
      (map nl_one_inductive_body (map guard_inductive_skeleton m.(ind_bodies)))).
  1: solve [f_equal; exact wanted].
  assert (body_views : forall source,
    Forall guard_inductive_exact source -> forall target,
    map_option_out (map (trans_one_ind_body kn #|m.(ind_bodies)| #|m.(ind_params)| u) source) =
      Some target ->
    map (skeleton_inductive (template_block_values kn u bs) #|m.(ind_params)|) target =
      map guard_inductive_without_projections (map nl_one_inductive_body (map guard_inductive_skeleton source))).
  { intros source exact_source. induction exact_source as [|b bodies exact_body bodies_exact ih].
    - intros target hit. cbn [map map_option_out] in hit. now injection hit as <-.
    - intros target hit. cbn [map map_option_out] in hit.
      destruct (trans_one_ind_body _ _ _ _ b) as [raw|] eqn:head; [|discriminate].
      destruct (map_option_out (map
        (trans_one_ind_body kn #|m.(ind_bodies)| #|m.(ind_params)| u) bodies))
        as [rest|] eqn:tail; [|discriminate].
      injection hit as <-. cbn.
      rewrite (skeleton_inductive_trans kn u bs #|m.(ind_params)| b raw);
        [|now rewrite len|exact exact_body].
      now rewrite (ih rest eq_refl). }
  exact (body_views _ fields _ translated_bodies).
Qed.

Local Lemma indices_ok_without_projections m ind u pars n ctx :
  FixShape.indices_ok (guard_block_without_projections m) ind u pars n ctx =
  FixShape.indices_ok m ind u pars n ctx.
Proof.
  unfold FixShape.indices_ok. cbn [guard_block_without_projections ind_bodies FixShape.obind].
  rewrite nth_error_map. destruct (nth_error (ind_bodies m) (inductive_ind ind)); reflexivity.
Qed.

Local Lemma recargs_prefix_without_projections n kn m :
  PCUICInductiveRenaming.recargs_prefix_ok n kn (guard_block_without_projections m) =
  PCUICInductiveRenaming.recargs_prefix_ok n kn m.
Proof.
  unfold PCUICInductiveRenaming.recargs_prefix_ok. cbn [guard_block_without_projections ind_bodies FixShape.obind].
  induction (ind_bodies m) as [|body bodies ih]; cbn [map forallb]; [reflexivity|].
  now rewrite ih.
Qed.

Local Lemma uniform_prefix_without_projections kn m :
  PCUICInductiveRenaming.uniform_prefix kn (guard_block_without_projections m) =
  PCUICInductiveRenaming.uniform_prefix kn m.
Proof.
  unfold PCUICInductiveRenaming.uniform_prefix. cbn [guard_block_without_projections ind_npars].
  induction (ind_npars m) as [|n ih]; cbn [PCUICInductiveRenaming.uniform_prefix_from];
    [reflexivity|].
  now rewrite recargs_prefix_without_projections, ih.
Qed.

Local Definition without_projections_lookup
    (lk : kername -> option mutual_inductive_body) kn :=
  option_map guard_block_without_projections (lk kn).

Local Lemma def_shape_without_projections lk d :
  FixShape.def_shape_lk (without_projections_lookup lk) d = FixShape.def_shape_lk lk d.
Proof.
  unfold FixShape.def_shape_lk.
  destruct (FixShape.strip_prods _ _) as [[ctx typ]|]; [|reflexivity].
  cbn [FixShape.obind].
  destruct (strip_up typ); try reflexivity.
  destruct (FixShape.strip_up_s _ _) as [domain s].
  destruct domain; try reflexivity.
  unfold without_projections_lookup.
  match goal with
  | |- context [lk ?kn] => destruct (lk kn) as [m|]
  end; [|reflexivity].
  cbn [option_map FixShape.obind guard_block_without_projections ind_npars].
  rewrite uniform_prefix_without_projections.
  repeat rewrite indices_ok_without_projections.
  reflexivity.
Qed.

Local Lemma def_obligations_without_projections kn m n shapes sh :
  FixShape.def_obligations kn (guard_block_without_projections m) n shapes sh =
  FixShape.def_obligations kn m n shapes sh.
Proof.
  unfold FixShape.def_obligations. cbn [guard_block_without_projections ind_bodies FixShape.obind]. rewrite nth_error_map.
  destruct (nth_error m.(ind_bodies) sh.(FixShape.fs_ind).(inductive_ind));
    reflexivity.
Qed.

Lemma fix_obligations_without_projections lk defs :
  FixShape.fix_obligations_lk (without_projections_lookup lk) defs =
  FixShape.fix_obligations_lk lk defs.
Proof.
  unfold FixShape.fix_obligations_lk.
  assert (shapes : map (FixShape.def_shape_lk (without_projections_lookup lk)) defs =
      map (FixShape.def_shape_lk lk) defs).
  { apply map_ext. intro d. apply def_shape_without_projections. }
  rewrite shapes. destruct (map_option_out _) as [[|sh rest]|]; try reflexivity.
  cbn [FixShape.obind].
  destruct (forallb _ rest), (FixShape.uniform_block sh rest); try reflexivity.
  unfold without_projections_lookup.
  destruct (lk sh.(FixShape.fs_ind).(inductive_mind)) as [m|]; [|reflexivity].
  cbn [option_map]. rewrite recargs_prefix_without_projections.
  assert (obligations :
    map (FixShape.def_obligations sh.(FixShape.fs_ind).(inductive_mind)
      (guard_block_without_projections m) #|defs| (sh :: rest)) (sh :: rest) =
    map (FixShape.def_obligations sh.(FixShape.fs_ind).(inductive_mind)
      m #|defs| (sh :: rest)) (sh :: rest)).
  { apply map_ext. intro shape. apply def_obligations_without_projections. }
  now rewrite obligations.
Qed.

Definition template_guard_lookup ds kn :=
  match staged_completed_lookup ds kn with
  | Some (E.InductiveDecl m) => Some (template_guard_inductive kn m)
  | _ => None
  end.

Lemma template_guard_lookup_sound ds Σ :
  staged_declarations_translation Σ.(declarations) ds ->
  (forall kn m, lookup_env Σ kn = Some (InductiveDecl m) -> guard_block_fields_exact m) ->
  forall kn block, template_guard_lookup ds kn = Some block ->
    option_map guard_block_without_projections (FixShape.skeleton_lookup_ind Σ kn) = Some block.
Proof.
  intros translated fields kn block.
  unfold template_guard_lookup.
  destruct (staged_completed_lookup ds kn) as [[cb|raw]|] eqn:found;
    try discriminate.
  intros hit. injection hit as <-.
  destruct (staged_completed_lookup_translation _ _ _ _ translated found)
    as [[c|m] [source erased]]; [discriminate|].
  cbn [trans_global_decl] in erased.
  destruct (trans_minductive_body kn m) as [r|] eqn:trans_m; [|discriminate].
  injection erased as <-.
  unfold FixShape.skeleton_lookup_ind, FixShape.lookup_ind.
  unfold lookup_env. rewrite source.
  cbn [option_map]. f_equal. symmetry.
  exact (template_guard_inductive_trans kn m r trans_m (fields kn m source)).
Qed.

Lemma template_guard_lookup_complete ds Σ :
  staged_declarations_translation Σ.(declarations) ds ->
  (forall kn m, lookup_env Σ kn = Some (InductiveDecl m) -> guard_block_fields_exact m) ->
  forall kn block body, option_map guard_block_without_projections
      (FixShape.skeleton_lookup_ind Σ kn) = Some block ->
    In body block.(ind_bodies) -> body.(ind_kelim) <> None ->
    template_guard_lookup ds kn = Some block.
Proof.
  intros translated fields kn block body.
  unfold FixShape.skeleton_lookup_ind, FixShape.lookup_ind.
  destruct (lookup_env Σ kn) as [[c|m]|] eqn:source; cbn [option_map]; try discriminate.
  intros [= <-] member eliminable.
  cbn [guard_block_without_projections guard_block_skeleton nl_mutual_inductive_body
    ind_bodies] in member.
  repeat rewrite map_map in member.
  apply in_map_iff in member as [original [<- member]].
  apply In_nth_error in member as [i position].
  assert (permission : original.(ind_kelim) <> None) by exact eliminable.
  destruct (staged_eliminable_translation _ _ (mkInd kn i) m original translated
    source position permission) as [raw [one [erased [_ completed]]]].
  unfold staged_completed_inductive in completed.
  cbn [inductive_mind inductive_ind] in completed.
  unfold template_guard_lookup.
  destruct (staged_completed_lookup ds kn) as [[c|r]|] eqn:found; try discriminate.
  destruct (nth_error r.(Ast.Env.ind_bodies) i); [|discriminate].
  injection completed as <- _.
  f_equal. exact (template_guard_inductive_trans kn m r erased (fields kn m source)).
Qed.

(** Guard acceptance is independent of branch typing. The PCUIC shape worker
    is used only on the skeletons reconstructed from Template syntax. *)
Definition template_structural_fix_guard ds defs : bool :=
  match FixShape.fix_obligations_lk (template_guard_lookup ds) (map template_guard_definition defs) with
  | Some _ => true
  | None => false
  end.

(** Template type checking validates each definition name's relevance against
    its signature sort. Read those same relevance flags before checking the
    structural shape of the block. *)
Definition template_fix_relevance_uniform (defs : B.mfixpoint Ast.term) : bool :=
  match defs with
  | [] => true
  | d :: rest =>
    forallb (fun e => ReflectEq.eqb
      d.(B.dname).(binder_relevance) e.(B.dname).(binder_relevance)) rest
  end.

Lemma template_fix_relevance_uniform_sound defs d e :
  template_fix_relevance_uniform defs = true ->
  In d defs -> In e defs ->
  d.(B.dname).(binder_relevance) = e.(B.dname).(binder_relevance).
Proof.
  destruct defs as [|first rest]; [contradiction|].
  cbn [template_fix_relevance_uniform].
  intros uniform d_in e_in.
  assert (same : forall x, In x (first :: rest) ->
    first.(B.dname).(binder_relevance) = x.(B.dname).(binder_relevance)).
  { intros x [<- | x_in]; [reflexivity|].
    apply ReflectEq.eqb_eq. exact (proj1 (forallb_forall _ _) uniform x x_in). }
  now rewrite <- (same d d_in), <- (same e e_in).
Qed.

Definition structural_template_guard : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds is_cofix _ defs =>
      if is_cofix then false
      else template_fix_relevance_uniform defs && template_structural_fix_guard ds defs |}.

(** A successful check depends only on the completed inductive it recurses
    on. Constant bodies and pending declarations are outside that lookup. *)
Lemma template_structural_fix_guard_transfer ds ds' defs :
  (forall kn block, template_guard_lookup ds kn = Some block ->
    template_guard_lookup ds' kn = Some block) ->
  template_structural_fix_guard ds defs = true ->
  template_structural_fix_guard ds' defs = true.
Proof.
  intros lookups.
  unfold template_structural_fix_guard.
  destruct (FixShape.fix_obligations_lk _ _) as [obs|] eqn:run; [|discriminate].
  intros _.
  destruct (fix_obligations_lk_block _ _ _ run)
    as (kn & block & body & found & _ & _ & _ & transfer).
  rewrite (transfer (template_guard_lookup ds')).
  - reflexivity.
  - now rewrite found, (lookups _ _ found).
Qed.

(** For soundness only the completed inductive used in a successful guard
    run needs to agree with the PCUIC view. During inductive checking the
    staged environment can also contain a pending arity. *)
Theorem template_structural_fix_guard_sound ds Σ defs :
  map template_guard_definition (map template_erased_definition defs) =
      map FixShape.guard_skeleton_def defs ->
  (forall kn block, template_guard_lookup ds kn = Some block ->
    without_projections_lookup (FixShape.skeleton_lookup_ind Σ) kn = Some block) ->
  template_structural_fix_guard ds (map template_erased_definition defs) = true ->
  GuardDef.structural_guard PCUICGuard.Fix Σ defs = true.
Proof.
  intros same_defs lookups.
  unfold template_structural_fix_guard, GuardDef.structural_guard, FixShape.skeleton_accepted.
  rewrite same_defs, <- (fix_obligations_without_projections
    (FixShape.skeleton_lookup_ind Σ) (map FixShape.guard_skeleton_def defs)).
  destruct (FixShape.fix_obligations_lk (template_guard_lookup ds) _) as [obs|] eqn:run;
    [|discriminate].
  intros _.
  destruct (fix_obligations_lk_block _ _ _ run)
    as (kn & block & body & found & _ & _ & _ & transfer).
  rewrite (transfer (without_projections_lookup (FixShape.skeleton_lookup_ind Σ))).
  - reflexivity.
  - now rewrite found, (lookups _ _ found).
Qed.

Theorem template_structural_fix_guard_complete ds Σ defs :
  map template_guard_definition (map template_erased_definition defs) =
      map FixShape.guard_skeleton_def defs ->
  (forall kn block body, without_projections_lookup (FixShape.skeleton_lookup_ind Σ) kn = Some block ->
    In body block.(ind_bodies) -> body.(ind_kelim) <> None ->
    template_guard_lookup ds kn = Some block) ->
  GuardDef.structural_guard PCUICGuard.Fix Σ defs = true ->
  template_structural_fix_guard ds (map template_erased_definition defs) = true.
Proof.
  intros same_defs lookups.
  unfold template_structural_fix_guard, GuardDef.structural_guard, FixShape.skeleton_accepted.
  rewrite same_defs, <- (fix_obligations_without_projections
    (FixShape.skeleton_lookup_ind Σ) (map FixShape.guard_skeleton_def defs)).
  destruct (FixShape.fix_obligations_lk (without_projections_lookup (FixShape.skeleton_lookup_ind Σ)) _) as [obs|] eqn:run;
    [|discriminate].
  intros _.
  destruct (fix_obligations_lk_block _ _ _ run)
    as (kn & block & body & found & member & eliminable & _ & transfer).
  rewrite (transfer (template_guard_lookup ds)).
  - reflexivity.
  - now rewrite found, (lookups _ _ _ found member eliminable).
Qed.
