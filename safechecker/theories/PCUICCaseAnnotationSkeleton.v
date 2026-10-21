(* Distributed under the terms of the MIT license. *)
(** Canonical case contexts follow reannotation of their inductive block.
    Unlike the names-only caches carried by a case, these contexts contain
    the declaration's types and definition values. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
  PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton PCUICRecursiveSkeleton
  PCUICGuardAnnotationInterface.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma recursive_skeleton_context_length Γ :
  #|recursive_skeleton_context Γ| = #|Γ|.
Proof. unfold recursive_skeleton_context, map_context_su. apply length_map. Qed.

Lemma annotation_skeleton_subst_instance u t :
  annotation_skeleton (subst_instance u t) =
  subst_instance u (annotation_skeleton t).
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map;
    unfold map_def_su, map_predicate, map_predicate_k, map_branch, map_branch_k in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy;
    repeat progress (f_equal; solve_all).
  all: rw closedu_subst_instance_level_expr; reflexivity.
Qed.

Lemma recursive_skeleton_context_lift n k Γ :
  recursive_skeleton_context (lift_context n k Γ) =
  lift_context n k (recursive_skeleton_context Γ).
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; [reflexivity| |];
    unfold recursive_skeleton_context, map_context_su in *;
    rw !lift_context_snoc;
    cbn [snoc map lift_decl map_decl map_decl_su];
    rw IH !length_map; unfold snoc, lift_decl, map_decl, map_decl_su;
    cbn; now rw !annotation_skeleton_lift.
Qed.

Lemma recursive_skeleton_context_instance u Γ :
  recursive_skeleton_context (subst_instance u Γ) =
  subst_instance u (recursive_skeleton_context Γ).
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; [reflexivity| |];
    unfold recursive_skeleton_context, map_context_su, subst_instance,
      subst_instance_context in *;
    unfold map_context_su in *;
    cbn [map]; rw IH; f_equal; unfold map_decl_su; cbn;
    try rw !annotation_skeleton_subst_instance;
    try rw closedu_subst_instance_level_expr; reflexivity.
Qed.

Lemma recursive_skeleton_context_assumptions Γ :
  context_assumptions (recursive_skeleton_context Γ) = context_assumptions Γ.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; cbn in *; now try rw IH.
Qed.

Lemma recursive_skeleton_extended_subst Γ k :
  map annotation_skeleton (extended_subst Γ k) =
  extended_subst (recursive_skeleton_context Γ) k.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH] in k |- *; [reflexivity| |].
  - cbn. rw IH annotation_skeleton_subst annotation_skeleton_lift.
    rw recursive_skeleton_context_assumptions !extended_subst_length.
    unfold recursive_skeleton_context, map_context_su. rw length_map IH. reflexivity.
  - cbn. rw IH. reflexivity.
Qed.

Lemma recursive_skeleton_expand_lets_k Γ k t :
  annotation_skeleton (expand_lets_k Γ k t) =
  expand_lets_k (recursive_skeleton_context Γ) k (annotation_skeleton t).
Proof.
  unfold expand_lets_k.
  rw annotation_skeleton_subst annotation_skeleton_lift
    recursive_skeleton_extended_subst recursive_skeleton_context_assumptions
    recursive_skeleton_context_length.
  reflexivity.
Qed.

Lemma recursive_skeleton_expand_lets_ctx Γ Δ :
  recursive_skeleton_context (expand_lets_ctx Γ Δ) =
  expand_lets_ctx (recursive_skeleton_context Γ) (recursive_skeleton_context Δ).
Proof.
  unfold expand_lets_ctx, expand_lets_k_ctx.
  rw recursive_skeleton_context_subst recursive_skeleton_context_lift
    recursive_skeleton_extended_subst recursive_skeleton_context_assumptions.
  unfold recursive_skeleton_context, map_context_su. now rw length_map.
Qed.

Lemma recursive_skeleton_to_extended_list Γ :
  map annotation_skeleton (to_extended_list Γ) =
  to_extended_list (recursive_skeleton_context Γ).
Proof.
  change (map annotation_skeleton (reln [] 0 Γ) =
    reln (map annotation_skeleton []) 0 (recursive_skeleton_context Γ)).
  generalize (@nil term) as acc. generalize 0 as k.
  induction Γ as [|[na [b|] ty s] Γ IH]; intros k acc; cbn; try apply IH.
  reflexivity.
Qed.

Lemma recursive_skeleton_context_app Γ Δ :
  recursive_skeleton_context (Γ ++ Δ) =
  recursive_skeleton_context Γ ++ recursive_skeleton_context Δ.
Proof. unfold recursive_skeleton_context, map_context_su. apply map_app. Qed.

Lemma recursive_skeleton_ind_predicate_context ind md id :
  recursive_skeleton_context (ind_predicate_context ind md id) =
  let params := recursive_skeleton_context md.(ind_params) in
  let indices := expand_lets_ctx params (recursive_skeleton_context id.(ind_indices)) in
  vass {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
    Sort.type0 (tInd ind (abstract_instance md.(ind_universes))
      (to_extended_list (smash_context [] params ,,, indices))) :: indices.
Proof.
  unfold ind_predicate_context.
  change (vass {| binder_name := nNamed id.(ind_name);
      binder_relevance := id.(ind_relevance) |} Sort.type0
    (tInd ind (abstract_instance md.(ind_universes))
      (map annotation_skeleton (to_extended_list
        (smash_context [] md.(ind_params) ,,,
         expand_lets_ctx md.(ind_params) id.(ind_indices))))) ::
    recursive_skeleton_context (expand_lets_ctx md.(ind_params) id.(ind_indices)) =
    let params := recursive_skeleton_context md.(ind_params) in
    let indices := expand_lets_ctx params (recursive_skeleton_context id.(ind_indices)) in
    vass {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
      Sort.type0 (tInd ind (abstract_instance md.(ind_universes))
        (to_extended_list (smash_context [] params ,,, indices))) :: indices).
  rw recursive_skeleton_expand_lets_ctx. f_equal. f_equal. f_equal.
  rw recursive_skeleton_to_extended_list.
  rw recursive_skeleton_context_app recursive_skeleton_smash_context
    recursive_skeleton_expand_lets_ctx.
  reflexivity.
Qed.

Lemma recursive_skeleton_inst_case_context params u Γ :
  recursive_skeleton_context (inst_case_context params u Γ) =
  inst_case_context (map annotation_skeleton params) u (recursive_skeleton_context Γ).
Proof.
  unfold inst_case_context.
  rw recursive_skeleton_context_subst recursive_skeleton_context_instance map_rev.
  reflexivity.
Qed.

Lemma recursive_skeleton_rename_context names Γ :
  recursive_skeleton_context (map2 set_binder_name names Γ) =
  map2 set_binder_name names (recursive_skeleton_context Γ).
Proof.
  induction names as [|name names IH] in Γ |- *; destruct Γ as [|d Γ];
    unfold recursive_skeleton_context, map_context_su in *;
    cbn [map2 map]; try reflexivity. rw IH. destruct d; reflexivity.
Qed.

Lemma pre_case_predicate_context_same_annotations ind md md' id id' params params' u
    (blocks : guard_block_skeleton md = guard_block_skeleton md')
    (bodies : guard_inductive_skeleton id = guard_inductive_skeleton id')
    (arguments : map annotation_skeleton params = map annotation_skeleton params') :
  recursive_skeleton_context (pre_case_predicate_context_gen ind md id params u) =
  recursive_skeleton_context (pre_case_predicate_context_gen ind md' id' params' u).
Proof.
  unfold pre_case_predicate_context_gen.
  rw !recursive_skeleton_inst_case_context arguments.
  rw !recursive_skeleton_ind_predicate_context.
  pose proof (f_equal ind_params blocks) as parameters.
  pose proof (f_equal ind_universes blocks) as universes.
  pose proof (f_equal ind_indices bodies) as indices.
  pose proof (f_equal ind_name bodies) as names_same.
  pose proof (f_equal ind_relevance bodies) as relevances.
  change (recursive_skeleton_context md.(ind_params) =
    recursive_skeleton_context md'.(ind_params)) in parameters.
  change (md.(ind_universes) = md'.(ind_universes)) in universes.
  change (recursive_skeleton_context id.(ind_indices) =
    recursive_skeleton_context id'.(ind_indices)) in indices.
  change (id.(ind_name) = id'.(ind_name)) in names_same.
  change (id.(ind_relevance) = id'.(ind_relevance)) in relevances.
  now rw parameters universes indices names_same relevances.
Qed.

Theorem case_predicate_context_same_annotations ind md md' id id' params params' u names
    (blocks : guard_block_skeleton md = guard_block_skeleton md')
    (bodies : guard_inductive_skeleton id = guard_inductive_skeleton id')
    (arguments : map annotation_skeleton params = map annotation_skeleton params') :
  recursive_skeleton_context (case_predicate_context_gen ind md id params u names) =
  recursive_skeleton_context (case_predicate_context_gen ind md' id' params' u names).
Proof.
  unfold case_predicate_context_gen. rw !recursive_skeleton_rename_context.
  now rw (pre_case_predicate_context_same_annotations ind md md' id id'
    params params' u blocks bodies arguments).
Qed.

Theorem case_branch_context_same_annotations ind md md' cd cd' params params' u names
    (blocks : guard_block_skeleton md = guard_block_skeleton md')
    (constructors : guard_constructor_skeleton cd = guard_constructor_skeleton cd')
    (arguments : map annotation_skeleton params = map annotation_skeleton params') :
  recursive_skeleton_context (case_branch_context_gen ind md params u names cd) =
  recursive_skeleton_context (case_branch_context_gen ind md' params' u names cd').
Proof.
  unfold case_branch_context_gen, pre_case_branch_context_gen, cstr_branch_context.
  rw !recursive_skeleton_rename_context !recursive_skeleton_inst_case_context
    !recursive_skeleton_expand_lets_ctx arguments.
  pose proof (f_equal ind_params blocks) as parameters.
  pose proof (f_equal cstr_args constructors) as fields.
  change (recursive_skeleton_context md.(ind_params) =
    recursive_skeleton_context md'.(ind_params)) in parameters.
  change (recursive_skeleton_context cd.(cstr_args) =
    recursive_skeleton_context cd'.(cstr_args)) in fields.
  now rw parameters fields.
Qed.

(** The spine's generated type annotations and its accumulator do not affect
    the skeleton. Only the number of assumptions limits its arguments. *)
Definition skeleton_argument (a : term) : app_annot :=
  mk_app_annot {| binder_name := nAnon; binder_relevance := Relevant |}
    Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0)
    (annotation_skeleton a).

Lemma skeleton_app_spine_tel Γ s T σ args :
  map skeleton_annot (app_spine_tel Γ s T σ args) =
  map skeleton_argument (firstn (context_assumptions Γ) args).
Proof.
  induction Γ as [|[na [b|] ty sd] Γ IH] in σ, args |- *.
  - reflexivity.
  - cbn [app_spine_tel decl_body context_assumptions]. apply IH.
  - destruct args as [|a args].
    + cbn [app_spine_tel decl_body context_assumptions firstn].
      reflexivity.
    + cbn [app_spine_tel decl_body context_assumptions firstn map].
      rw IH. reflexivity.
Qed.

Lemma skeleton_app_spine Γ s T args :
  map skeleton_annot (app_spine Γ s T args) =
  map skeleton_argument (firstn (context_assumptions Γ) args).
Proof. unfold app_spine. now rw skeleton_app_spine_tel context_assumptions_rev. Qed.

Lemma skeleton_app_spine_same Γ Γ' s s' T T' args args'
    (contexts : recursive_skeleton_context Γ = recursive_skeleton_context Γ')
    (arguments : map annotation_skeleton args = map annotation_skeleton args') :
  map skeleton_annot (app_spine Γ s T args) =
  map skeleton_annot (app_spine Γ' s' T' args').
Proof.
  rw !skeleton_app_spine.
  pose proof (f_equal context_assumptions contexts) as counts.
  rw !recursive_skeleton_context_assumptions in counts. rw counts.
  assert (factor : forall values, map skeleton_argument values =
    map (fun a => mk_app_annot
      {| binder_name := nAnon; binder_relevance := Relevant |}
      Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) a)
      (map annotation_skeleton values)).
  { intro values. induction values; cbn; [reflexivity|now rw IHvalues]. }
  now rw !factor -!firstn_map arguments.
Qed.

Lemma skeleton_map_subst σ k ts :
  map annotation_skeleton (map (subst σ k) ts) =
  map (subst (map annotation_skeleton σ) k) (map annotation_skeleton ts).
Proof. rw !map_map. apply map_ext. intro t. apply annotation_skeleton_subst. Qed.

Lemma skeleton_map_instance u ts :
  map annotation_skeleton (map (subst_instance u) ts) =
  map (subst_instance u) (map annotation_skeleton ts).
Proof. rw !map_map. apply map_ext. intro t. apply annotation_skeleton_subst_instance. Qed.

Lemma skeleton_map_expand_lets_k Γ k ts :
  map annotation_skeleton (map (expand_lets_k Γ k) ts) =
  map (expand_lets_k (recursive_skeleton_context Γ) k) (map annotation_skeleton ts).
Proof. rw !map_map. apply map_ext. intro t. apply recursive_skeleton_expand_lets_k. Qed.

Lemma skeleton_map_lift n k ts :
  map annotation_skeleton (map (lift n k) ts) =
  map (lift n k) (map annotation_skeleton ts).
Proof. rw !map_map. apply map_ext. intro t. apply annotation_skeleton_lift. Qed.

Lemma skeleton_mkLambda_or_LetIn d d' T T' s s' t t'
    (declarations : map_decl_su (fun _ => Sort.type0) annotation_skeleton d =
      map_decl_su (fun _ => Sort.type0) annotation_skeleton d')
    (bodies : annotation_skeleton t = annotation_skeleton t') :
  annotation_skeleton (mkLambda_or_LetIn d T s t) =
  annotation_skeleton (mkLambda_or_LetIn d' T' s' t').
Proof.
  destruct d as [na [b|] ty sd], d' as [na' [b'|] ty' sd'];
    unfold map_decl_su in declarations; cbn in declarations;
    injection declarations; intros; subst; unfold mkLambda_or_LetIn; cbn;
    congruence.
Qed.

Lemma skeleton_it_mkLambda_or_LetIn Γ Γ' T T' s s' t t'
    (contexts : recursive_skeleton_context Γ = recursive_skeleton_context Γ')
    (bodies : annotation_skeleton t = annotation_skeleton t') :
  annotation_skeleton (it_mkLambda_or_LetIn Γ T s t) =
  annotation_skeleton (it_mkLambda_or_LetIn Γ' T' s' t').
Proof.
  induction Γ as [|d Γ IH] in Γ', T, T', s, s', t, t', contexts, bodies |- *;
    destruct Γ' as [|d' Γ'].
  - exact bodies.
  - discriminate contexts.
  - discriminate contexts.
  - pose proof (f_equal (@List.tl context_decl) contexts) as tails.
    pose proof (f_equal (fun ctx : context => hd d ctx) contexts) as declarations.
    change (recursive_skeleton_context Γ = recursive_skeleton_context Γ') in tails.
    change (map_decl_su (fun _ => Sort.type0) annotation_skeleton d =
      map_decl_su (fun _ => Sort.type0) annotation_skeleton d') in declarations.
    rw !it_mkLambda_or_LetIn_cons. apply IH; [exact tails|].
    exact (skeleton_mkLambda_or_LetIn d d' T T' s s' t t' declarations bodies).
Qed.

Theorem case_motive_same_annotations ind md md' id id' p p'
    (blocks : guard_block_skeleton md = guard_block_skeleton md')
    (bodies : guard_inductive_skeleton id = guard_inductive_skeleton id')
    (arguments : map annotation_skeleton p.(pparams) =
      map annotation_skeleton p'.(pparams))
    (instances : p.(puinst) = p'.(puinst))
    (names : map decl_name p.(pcontext) = map decl_name p'.(pcontext))
    (returns : annotation_skeleton p.(preturn) = annotation_skeleton p'.(preturn)) :
  annotation_skeleton (case_motive (case_predicate_context ind md id p) p) =
  annotation_skeleton (case_motive (case_predicate_context ind md' id' p') p').
Proof.
  unfold case_motive. apply skeleton_it_mkLambda_or_LetIn; [|exact returns].
  unfold case_predicate_context, forget_types. rw instances names.
  exact (case_predicate_context_same_annotations ind md md' id id'
    p.(pparams) p'.(pparams) p'.(puinst) (map decl_name p'.(pcontext))
    blocks bodies arguments).
Qed.

(** The indices are explicit here: [annotation_skeleton] of a case node
    discards them, but the computed result type still uses them. *)
Lemma skeleton_case_type predctx predctx' p p' indices indices' c c'
    (contexts : recursive_skeleton_context predctx = recursive_skeleton_context predctx')
    (returns : annotation_skeleton p.(preturn) = annotation_skeleton p'.(preturn))
    (arguments : map annotation_skeleton indices = map annotation_skeleton indices')
    (scrutinees : annotation_skeleton c = annotation_skeleton c') :
  annotation_skeleton (case_type predctx p indices c) =
  annotation_skeleton (case_type predctx' p' indices' c').
Proof.
  unfold case_type. rw !skeleton_mkApps. f_equal.
  - unfold case_motive. now apply skeleton_it_mkLambda_or_LetIn.
  - apply skeleton_app_spine_same; [exact contexts|].
    rw !map_app. cbn [map]. now rw arguments scrutinees.
Qed.

(** Arguments used when applying the lifted motive to one constructor. *)
Definition case_branch_arguments ind md cd params u i : list term :=
  let nargs := #|cd.(cstr_args)| in
  let indices := map (subst (List.rev params) nargs)
    (map (expand_lets_k (subst_instance u md.(ind_params)) nargs)
      (map (subst_instance u) cd.(cstr_indices))) in
  indices ++ [tConstruct ind i u
    (map (lift0 nargs) params ++ to_extended_list cd.(cstr_args))].

Lemma case_branch_arguments_same_annotations ind md md' cd cd' params params' u i
    (blocks : guard_block_skeleton md = guard_block_skeleton md')
    (constructors : guard_constructor_skeleton cd = guard_constructor_skeleton cd')
    (arguments : map annotation_skeleton params = map annotation_skeleton params') :
  map annotation_skeleton (case_branch_arguments ind md cd params u i) =
  map annotation_skeleton (case_branch_arguments ind md' cd' params' u i).
Proof.
  pose proof (f_equal ind_params blocks) as parameters.
  pose proof (f_equal cstr_args constructors) as fields.
  pose proof (f_equal cstr_indices constructors) as indices.
  change (recursive_skeleton_context md.(ind_params) =
    recursive_skeleton_context md'.(ind_params)) in parameters.
  change (recursive_skeleton_context cd.(cstr_args) =
    recursive_skeleton_context cd'.(cstr_args)) in fields.
  change (map annotation_skeleton cd.(cstr_indices) =
    map annotation_skeleton cd'.(cstr_indices)) in indices.
  pose proof (f_equal (@List.length _) fields) as arities.
  rw !recursive_skeleton_context_length in arities.
  unfold case_branch_arguments.
  rw !map_app !skeleton_map_subst !skeleton_map_expand_lets_k
    !skeleton_map_instance !recursive_skeleton_context_instance !map_rev
    parameters indices arguments arities.
  f_equal. cbn [map annotation_skeleton]. f_equal. f_equal.
  now rw !map_app !skeleton_map_lift !recursive_skeleton_to_extended_list
    arguments fields.
Qed.

Theorem case_branch_type_same_annotations ind md md' id id' cd cd'
    params params' u ptm ptm' ps ps' i predicate_names branch_names
    (blocks : guard_block_skeleton md = guard_block_skeleton md')
    (bodies : guard_inductive_skeleton id = guard_inductive_skeleton id')
    (constructors : guard_constructor_skeleton cd = guard_constructor_skeleton cd')
    (arguments : map annotation_skeleton params = map annotation_skeleton params')
    (motives : annotation_skeleton ptm = annotation_skeleton ptm') :
  recursive_skeleton_context
    (case_branch_type_gen ind md id params u ps predicate_names branch_names ptm i cd).1 =
  recursive_skeleton_context
    (case_branch_type_gen ind md' id' params' u ps' predicate_names branch_names ptm' i cd').1 /\
  annotation_skeleton
    (case_branch_type_gen ind md id params u ps predicate_names branch_names ptm i cd).2 =
  annotation_skeleton
    (case_branch_type_gen ind md' id' params' u ps' predicate_names branch_names ptm' i cd').2.
Proof.
  split.
  - exact (case_branch_context_same_annotations ind md md' cd cd' params params'
      u branch_names blocks constructors arguments).
  - pose proof (f_equal cstr_args constructors) as fields.
    change (recursive_skeleton_context cd.(cstr_args) =
      recursive_skeleton_context cd'.(cstr_args)) in fields.
    pose proof (f_equal (@List.length _) fields) as arities.
    rw !recursive_skeleton_context_length in arities.
    change (annotation_skeleton (mkApps (lift0 #|cd.(cstr_args)| ptm)
      (app_spine
        (lift_context #|cd.(cstr_args)| 0
          (case_predicate_context_gen ind md id params u predicate_names))
        (Sort.super ps) (tSort ps)
        (case_branch_arguments ind md cd params u i))) =
      annotation_skeleton (mkApps (lift0 #|cd'.(cstr_args)| ptm')
      (app_spine
        (lift_context #|cd'.(cstr_args)| 0
          (case_predicate_context_gen ind md' id' params' u predicate_names))
        (Sort.super ps') (tSort ps')
        (case_branch_arguments ind md' cd' params' u i)))).
    rw !skeleton_mkApps !annotation_skeleton_lift arities motives.
    f_equal. apply skeleton_app_spine_same.
    + rw !recursive_skeleton_context_lift.
      now rw (case_predicate_context_same_annotations ind md md' id id'
        params params' u predicate_names blocks bodies arguments).
    + exact (case_branch_arguments_same_annotations ind md md' cd cd' params params'
        u i blocks constructors arguments).
Qed.
