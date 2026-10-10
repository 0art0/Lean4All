(* Distributed under the terms of the MIT license. *)
(** Constructor observers, their declared contexts, and field computation. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
  PCUICCases PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWeakeningTyp PCUICWfUniverses PCUICClosedTyp
  PCUICCaseInstantiation PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICIrrelevantIota
  PCUICRenameTyp PCUICCtxInst PCUICSigmaCalculus PCUICBranchInstantiation
  PCUICSubstCongr PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICSubstitution PCUICContextSubst PCUICUnivSubstitutionConv PCUICSubslet PCUICProofSubstitution PCUICWeakeningConv PCUICAnnotatedSmash PCUICClosed.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalValueInjectivity PCUICContextSelfInstantiation.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool Lia.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition constant_observer_predicate (predctx : context) (p : predicate term) X sx :=
  mk_predicate p.(pparams) p.(pindices) sx p.(puinst) p.(pcontext)
    (lift0 #|predctx| X).

Definition constant_observer_branch (br : branch term) value :=
  mk_branch br.(bcontext) (lift0 #|br.(bcontext)| value).

Definition constant_observer_branches (brs : list (branch term)) values :=
  mapi (fun i br => constant_observer_branch br (values i)) brs.

Definition observer_tag_name : aname :=
  {| binder_name := nAnon; binder_relevance := Relevant |}.

Definition observer_tag_sort := Sort.super Sort.type0.

Definition observer_tag_payload (hit : bool) : term :=
  if hit then tSort Sort.type0 else
    tProd observer_tag_name observer_tag_sort observer_tag_sort (tSort Sort.type0) (tSort Sort.type0).

Lemma observer_tag_elimination_any allowed :
  is_allowed_ind_elimination allowed (Sort.super observer_tag_sort) -> allowed = Some IntoAny.
Proof.
  destruct allowed as [[| |]|]; cbn [is_allowed_ind_elimination is_allowed_elimination observer_tag_sort Sort.super Sort.super_
    Sort.type0 Sort.is_sprop Sort.is_propositional]; intro permitted;
    try discriminate; reflexivity.
Qed.

Definition parameterized_observer_predicate ind md id u pars indices X sx :=
  let cache := ind_predicate_context ind md id in
  mk_predicate pars indices sx u cache (lift0 #|cache| X).

Definition indexed_observer_predicate ind md id u indices X sx :=
  let cache := ind_predicate_context ind md id in
  mk_predicate [] indices sx u cache (lift0 #|cache| X).

Definition unindexed_observer_predicate ind md id u X sx :=
  let cache := ind_predicate_context ind md id in
  mk_predicate [] [] sx u cache (lift0 #|cache| X).

Definition nullary_observer_branches (id : one_inductive_body) (values : nat -> term) :=
  mapi (fun i (_ : constructor_body) => mk_branch [] (values i)) id.(ind_ctors).

Definition unindexed_observer_branches_from_bodies ind md (id : one_inductive_body)
    (bodies : nat -> constructor_body -> term) :=
  mapi (fun i cd => mk_branch (cstr_branch_context ind md cd) (bodies i cd)) id.(ind_ctors).

Definition unindexed_observer_branches ind md (id : one_inductive_body) (values : nat -> term) :=
  mapi (fun i cd =>
    let cache := cstr_branch_context ind md cd in
    mk_branch cache (lift0 #|cache| (values i))) id.(ind_ctors).

Definition unindexed_field_type_body ctor field (d : context_decl) u fallback
    branch (cd : constructor_body) : term :=
  if Nat.eqb branch ctor then lift0 (S field) (d.(decl_type)@[u])
  else lift0 #|cd.(cstr_args)| fallback.

Definition constructor_spine_observer_body ctor (Δ : context) handler
    branch (cd : constructor_body) : term :=
  let n := #|cd.(cstr_args)| in
  if Nat.eqb branch ctor then
    mkApps (lift0 n handler)
      (app_spine (lift_context n 0 Δ) (Sort.super observer_tag_sort) (tSort observer_tag_sort)
        (to_extended_list cd.(cstr_args)))
  else tSort Sort.type0.

Definition constructor_spine_observer ind md id cd ctor u pars indices c handler :=
  let Δ := inst_case_context pars u (cstr_branch_context ind md cd) in
  tCase (mk_case_info ind md.(ind_npars) Relevant)
    (parameterized_observer_predicate ind md id u pars indices
      (tSort observer_tag_sort) (Sort.super observer_tag_sort)) c
    (unindexed_observer_branches_from_bodies ind md id
      (constructor_spine_observer_body ctor Δ handler)).

(** The result type may be a neutral proposition from the ambient context.
    Other constructor branches return an inhabitant of that same type. *)
Definition constant_spine_observer_body ctor (Δ : context) X sx handler fallback
    branch (cd : constructor_body) : term :=
  let n := #|cd.(cstr_args)| in
  if Nat.eqb branch ctor then
    mkApps (lift0 n handler)
      (app_spine (lift_context n 0 Δ) sx (lift0 #|Δ| (lift0 n X))
        (to_extended_list cd.(cstr_args)))
  else lift0 n fallback.

Definition constant_spine_observer ind md id cd ctor u pars indices c X sx handler fallback :=
  let Δ := inst_case_context pars u (cstr_branch_context ind md cd) in
  tCase (mk_case_info ind md.(ind_npars) (relevance_of_sort sx))
    (parameterized_observer_predicate ind md id u pars indices X sx) c
    (unindexed_observer_branches_from_bodies ind md id
      (constant_spine_observer_body ctor Δ X sx handler fallback)).

Definition parameterized_field_type_body ctor field (d : context_decl) u pars fallback
    branch (cd : constructor_body) : term :=
  if Nat.eqb branch ctor then
    subst (List.rev pars) #|cd.(cstr_args)| (lift0 (S field) d.(decl_type)@[u])
  else lift0 #|cd.(cstr_args)| fallback.

Definition parameterized_field_type_observer ind md id ctor field d u pars indices c fallback :=
  let sf := d.(decl_sort)@[u] in
  tCase (mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super sf)))
    (parameterized_observer_predicate ind md id u pars indices (tSort sf) (Sort.super sf)) c
    (unindexed_observer_branches_from_bodies ind md id
      (parameterized_field_type_body ctor field d u pars fallback)).

Definition unindexed_field_type_observer ind md id ctor field d u c fallback :=
  let sf := d.(decl_sort)@[u] in
  tCase (mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super sf)))
    (unindexed_observer_predicate ind md id u (tSort sf) (Sort.super sf)) c
    (unindexed_observer_branches_from_bodies ind md id
      (unindexed_field_type_body ctor field d u fallback)).

Definition indexed_field_type_observer ind md id ctor field d u indices c fallback :=
  let sf := d.(decl_sort)@[u] in
  tCase (mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super sf)))
    (indexed_observer_predicate ind md id u indices (tSort sf) (Sort.super sf)) c
    (unindexed_observer_branches_from_bodies ind md id
      (unindexed_field_type_body ctor field d u fallback)).

Definition unindexed_field_value_predicate ind md id ctor field d u fallback :=
  let cache := ind_predicate_context ind md id in
  mk_predicate [] [] d.(decl_sort)@[u] u cache
    (unindexed_field_type_observer ind md id ctor field d u (tRel 0)
      (lift0 #|cache| fallback)).

Definition indexed_field_value_predicate ind md id ctor field d u indices fallback :=
  let cache := ind_predicate_context ind md id in
  mk_predicate [] indices d.(decl_sort)@[u] u cache
    (indexed_field_type_observer ind md id ctor field d u
      (to_extended_list_k id.(ind_indices) 1) (tRel 0)
      (lift0 #|cache| fallback)).

Definition unindexed_field_value_body ctor field fallback branch (cd : constructor_body) :=
  if Nat.eqb branch ctor then tRel field else lift0 #|cd.(cstr_args)| fallback.

Definition indexed_field_value_observer ind md id ctor field d u indices c fallback value :=
  tCase (mk_case_info ind md.(ind_npars) (relevance_of_sort d.(decl_sort)@[u]))
    (indexed_field_value_predicate ind md id ctor field d u indices fallback) c
    (unindexed_observer_branches_from_bodies ind md id
      (unindexed_field_value_body ctor field value)).

Definition unindexed_field_value_observer ind md id ctor field d u c fallback value :=
  tCase (mk_case_info ind md.(ind_npars) (relevance_of_sort d.(decl_sort)@[u]))
    (unindexed_field_value_predicate ind md id ctor field d u fallback) c
    (unindexed_observer_branches_from_bodies ind md id
      (unindexed_field_value_body ctor field value)).

Lemma observer_expand_lets_lift Δ value :
  expand_lets Δ (lift0 #|Δ| value) = lift0 (context_assumptions Δ) value.
Proof.
  unfold expand_lets, expand_lets_k.
  rw Nat.add_0_l simpl_lift; try lia.
  rw (Nat.add_comm (context_assumptions Δ) #|Δ|).
  apply simpl_subst'; [symmetry; apply extended_subst_length|lia].
Qed.

Lemma constant_observer_branch_iota npar p args br value :
  #|args| = (npar + context_assumptions br.(bcontext))%nat ->
  iota_red npar p args (constant_observer_branch br value) = value.
Proof.
  intro arity.
  change (subst (List.rev (List.skipn npar args)) 0
    (expand_lets (inst_case_branch_context p br) (lift0 #|br.(bcontext)| value)) = value).
  rw -(inst_case_branch_context_length p br) observer_expand_lets_lift.
  apply simpl_subst_k.
  rw List.length_rev List.length_skipn /inst_case_branch_context inst_case_context_assumptions.
  lia.
Qed.

(** [to_extended_list] indexes the assumptions of a branch, skipping lets.
    A branch variable selected this way computes to the corresponding field
    in the constructor's forward argument list. *)
Lemma observer_branch_field_iota npar p args br m n field :
  #|args| = (npar + context_assumptions br.(bcontext))%nat ->
  nth_error (to_extended_list br.(bcontext)) m = Some (tRel n) ->
  br.(bbody) = tRel n ->
  nth_error (List.skipn npar args) m = Some field ->
  iota_red npar p args br = field.
Proof.
  intros arity variable body selected.
  set (Δ := inst_case_branch_context p br).
  assert (count : context_assumptions Δ = #|List.skipn npar args|).
  { unfold Δ, inst_case_branch_context.
    rw inst_case_context_assumptions List.length_skipn. lia. }
  pose proof (mk_ctx_subst_spec count) as substitution.
  assert (variables : to_extended_list Δ = to_extended_list br.(bcontext)).
  { unfold Δ, inst_case_branch_context, inst_case_context, to_extended_list.
    rw to_extended_list_k_subst map_subst_instance_to_extended_list_k. reflexivity. }
  pose proof (f_equal (fun l => nth_error l m)
    (context_subst_subst_to_extended_list_k substitution)) as fieldSubstitution.
  fold (to_extended_list Δ) in fieldSubstitution.
  rw nth_error_map variables variable selected in fieldSubstitution.
  cbn in fieldSubstitution. injection fieldSubstitution as fieldSubstitution.
  unfold iota_red. rw body.
  change (subst (List.rev (List.skipn npar args)) 0 (expand_lets Δ (tRel n)) = field).
  rw -(context_subst_subst_expand_lets _ _ _ _ 0 substitution).
  exact fieldSubstitution.
Qed.

Example observer_field_before_let p parameter field next :
  let context := [vass observer_tag_name observer_tag_sort (tSort Sort.type0);
    vdef observer_tag_name observer_tag_sort (tRel 0) (tSort Sort.type0);
    vass observer_tag_name observer_tag_sort (tSort Sort.type0)] in
  iota_red 1 p [parameter; field; next] (mk_branch context (tRel 2)) = field.
Proof.
  cbn zeta. eapply observer_branch_field_iota with (m := 0); reflexivity.
Qed.

Example observer_field_after_let p parameter previous field :
  let context := [vass observer_tag_name observer_tag_sort (tSort Sort.type0);
    vdef observer_tag_name observer_tag_sort (tRel 0) (tSort Sort.type0);
    vass observer_tag_name observer_tag_sort (tSort Sort.type0)] in
  iota_red 1 p [parameter; previous; field] (mk_branch context (tRel 0)) = field.
Proof.
  cbn zeta. eapply observer_branch_field_iota with (m := 1); reflexivity.
Qed.

(** The variables of an assumption telescope instantiate its lifted copy.
    Variables outside the telescope are preserved as well. *)
Lemma observer_subst_idsn_lift n t : subst0 (idsn n) (lift n n t) = t.
Proof.
  rw subst0_inst lift_rename rename_inst inst_assoc.
  transitivity t.[ids]; [|apply subst_ids].
  apply inst_ext. intro i.
  unfold subst_compose, ren, lift_renaming.
  destruct (Nat.leb_spec n i).
  - cbn [inst].
    rw (subst_consn_ge (l := idsn n) (i := n + i) ltac:(rw idsn_length; lia)).
    rw idsn_length. unfold ids. f_equal. lia.
  - cbn [inst].
    rw (subst_consn_lt (l := idsn n) (i := i) ltac:(rw idsn_length; lia)).
    now apply subst_ids_lt.
Qed.

Lemma observer_subst_idsn_closed n t :
  closedn n t -> subst0 (idsn n) t = t.
Proof.
  intro closed. pose proof (observer_subst_idsn_lift n t) as substituted.
  now rw (lift_closed n n t closed) in substituted.
Qed.

Lemma observer_mapi_identity {A} (l : list A) : mapi (fun _ x => x) l = l.
Proof.
  unfold mapi. generalize 0. induction l; intros n; cbn; [reflexivity|now rw IHl].
Qed.

Lemma observer_All2i_identity {A : Type} (l : list A) n :
  All2i (fun _ x y => x = y) n l l.
Proof.
  induction l in n |- *; constructor; [reflexivity|apply IHl].
Qed.

Lemma observer_Forall2_mapi_right {A B} (P : A -> B -> Prop) f l r :
  Forall2 P l r -> (forall i x y, P x y -> P x (f i y)) ->
  Forall2 P l (mapi f r).
Proof.
  intros paired stable. unfold mapi. generalize 0.
  induction paired; intros n; cbn; constructor; auto.
Qed.

(** Outer substitutions leave the declared field-type branch untouched.
    Its free variables are exactly those bound by its constructor telescope. *)
Lemma indexed_field_type_observer_subst
    {ind md id ctor field d u indices c fallback cd} σ k :
  md.(ind_params) = [] -> nth_error id.(ind_ctors) ctor = Some cd ->
  closedn #|cd.(cstr_args)| (lift0 (S field) (d.(decl_type)@[u])) ->
  subst σ k (indexed_field_type_observer ind md id ctor field d u indices c fallback) =
  indexed_field_type_observer ind md id ctor field d u (map (subst σ k) indices) (subst σ k c) (subst σ k fallback).
Proof.
  intros noParameters selected closedBody.
  unfold indexed_field_type_observer. cbn [subst indexed_observer_predicate map_predicate_k].
  f_equal.
  unfold unindexed_observer_branches_from_bodies.
  rw map_mapi. apply nth_error_ext. intro branch.
  rw !nth_error_mapi.
  destruct (nth_error id.(ind_ctors) branch) as [branchDecl|] eqn:atBranch;
    [|reflexivity].
  cbn -[lift subst unindexed_field_type_body]. f_equal.
  unfold map_branch_k. cbn -[lift subst unindexed_field_type_body]. f_equal.
  rw /cstr_branch_context noParameters
    (expand_lets_ctx_assumption_context [] _ ltac:(constructor)).
  unfold unindexed_field_type_body.
  destruct (Nat.eqb_spec branch ctor) as [same|different].
  - subst branch. assert (branchDecl = cd) by congruence. subst branchDecl.
    apply subst_closedn. eapply closed_upwards; [exact closedBody|lia].
  - symmetry. rw commut_lift_subst_rec; [lia|]. f_equal. lia.
Qed.

Lemma indexed_field_type_observer_lift
    {ind md id ctor field d u indices c fallback cd} n k :
  md.(ind_params) = [] -> nth_error id.(ind_ctors) ctor = Some cd ->
  closedn #|cd.(cstr_args)| (lift0 (S field) (d.(decl_type)@[u])) ->
  lift n k (indexed_field_type_observer ind md id ctor field d u indices c fallback) =
  indexed_field_type_observer ind md id ctor field d u (map (lift n k) indices) (lift n k c) (lift n k fallback).
Proof.
  intros noParameters selected closedBody.
  unfold indexed_field_type_observer. cbn [lift indexed_observer_predicate map_predicate_k].
  f_equal.
  unfold unindexed_observer_branches_from_bodies.
  rw map_mapi. apply nth_error_ext. intro branch.
  rw !nth_error_mapi.
  destruct (nth_error id.(ind_ctors) branch) as [branchDecl|] eqn:atBranch;
    [|reflexivity].
  cbn -[lift unindexed_field_type_body]. f_equal.
  unfold map_branch_k. cbn -[lift unindexed_field_type_body]. f_equal.
  rw /cstr_branch_context noParameters
    (expand_lets_ctx_assumption_context [] _ ltac:(constructor)).
  unfold unindexed_field_type_body.
  destruct (Nat.eqb_spec branch ctor) as [same|different].
  - subst branch. assert (branchDecl = cd) by congruence. subst branchDecl.
    apply lift_closed. eapply closed_upwards; [exact closedBody|lia].
  - symmetry. rw permute_lift; [lia|]. f_equal. lia.
Qed.

Lemma unindexed_field_type_observer_subst
    {ind md id ctor field d u c fallback cd} σ k :
  md.(ind_params) = [] -> nth_error id.(ind_ctors) ctor = Some cd ->
  closedn #|cd.(cstr_args)| (lift0 (S field) (d.(decl_type)@[u])) ->
  subst σ k (unindexed_field_type_observer ind md id ctor field d u c fallback) =
  unindexed_field_type_observer ind md id ctor field d u (subst σ k c) (subst σ k fallback).
Proof.
  intros noParameters selected closedBody.
  unfold unindexed_field_type_observer. cbn [subst unindexed_observer_predicate map_predicate_k].
  f_equal.
  unfold unindexed_observer_branches_from_bodies.
  rw map_mapi. apply nth_error_ext. intro branch.
  rw !nth_error_mapi.
  destruct (nth_error id.(ind_ctors) branch) as [branchDecl|] eqn:atBranch;
    [|reflexivity].
  cbn -[lift subst unindexed_field_type_body]. f_equal.
  unfold map_branch_k. cbn -[lift subst unindexed_field_type_body]. f_equal.
  rw /cstr_branch_context noParameters
    (expand_lets_ctx_assumption_context [] _ ltac:(constructor)).
  unfold unindexed_field_type_body.
  destruct (Nat.eqb_spec branch ctor) as [same|different].
  - subst branch. assert (branchDecl = cd) by congruence. subst branchDecl.
    apply subst_closedn. eapply closed_upwards; [exact closedBody|lia].
  - symmetry. rw commut_lift_subst_rec; [lia|]. f_equal. lia.
Qed.

Lemma unindexed_field_type_observer_lift
    {ind md id ctor field d u c fallback cd} n k :
  md.(ind_params) = [] -> nth_error id.(ind_ctors) ctor = Some cd ->
  closedn #|cd.(cstr_args)| (lift0 (S field) (d.(decl_type)@[u])) ->
  lift n k (unindexed_field_type_observer ind md id ctor field d u c fallback) =
  unindexed_field_type_observer ind md id ctor field d u (lift n k c) (lift n k fallback).
Proof.
  intros noParameters selected closedBody.
  unfold unindexed_field_type_observer. cbn [lift unindexed_observer_predicate map_predicate_k].
  f_equal.
  unfold unindexed_observer_branches_from_bodies.
  rw map_mapi. apply nth_error_ext. intro branch.
  rw !nth_error_mapi.
  destruct (nth_error id.(ind_ctors) branch) as [branchDecl|] eqn:atBranch;
    [|reflexivity].
  cbn -[lift unindexed_field_type_body]. f_equal.
  unfold map_branch_k. cbn -[lift unindexed_field_type_body]. f_equal.
  rw /cstr_branch_context noParameters
    (expand_lets_ctx_assumption_context [] _ ltac:(constructor)).
  unfold unindexed_field_type_body.
  destruct (Nat.eqb_spec branch ctor) as [same|different].
  - subst branch. assert (branchDecl = cd) by congruence. subst branchDecl.
    apply lift_closed. eapply closed_upwards; [exact closedBody|lia].
  - symmetry. rw permute_lift; [lia|]. f_equal. lia.
Qed.

Lemma unindexed_field_value_motive_subst
    {ind md id ctor field d u fallback cd} n c :
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  nth_error id.(ind_ctors) ctor = Some cd ->
  closedn #|cd.(cstr_args)| (lift0 (S field) (d.(decl_type)@[u])) ->
  subst0 [c] (lift n 1
    (unindexed_field_value_predicate ind md id ctor field d u fallback).(preturn)) =
  unindexed_field_type_observer ind md id ctor field d u c (lift0 n fallback).
Proof.
  intros noParameters noIndices selected closedBody.
  change (subst0 [c] (lift n 1
    (unindexed_field_type_observer ind md id ctor field d u (tRel 0)
      (lift0 #|ind_predicate_context ind md id| fallback))) =
    unindexed_field_type_observer ind md id ctor field d u c (lift0 n fallback)).
  rw ind_predicate_context_length noIndices.
  rw (unindexed_field_type_observer_lift n 1 noParameters selected closedBody)
    (unindexed_field_type_observer_subst [c] 0 noParameters selected closedBody).
  assert (variable : subst0 [c] (lift n 1 (tRel 0)) = c).
  { change (lift0 0 c = c). apply lift0_id. }
  rw variable.
  change (unindexed_field_type_observer ind md id ctor field d u c
    (subst0 [c] (lift n 1 (lift0 1 fallback))) =
    unindexed_field_type_observer ind md id ctor field d u c (lift0 n fallback)).
  rw -(permute_lift fallback n 0 1 0 ltac:(lia)).
  now rw simpl_subst_k.
Qed.

Lemma observer_branch_indices_no_parameters u n indices :
  map (subst [] n) (map (expand_lets_k [] n) (map (subst_instance u) indices)) =
    indices@[u].
Proof.
  rw map_map_compose.
  transitivity (map (fun t => t) (map (subst_instance u) indices)).
  - apply map_ext. intro t. unfold Basics.compose.
    rw (expand_lets_k_assumption_context [] n t ltac:(constructor)) subst_empty.
    reflexivity.
  - apply map_id.
Qed.

Lemma observer_smash_assumptions {Δ} :
  assumption_context Δ -> forall acc, smash_context acc Δ = acc ++ Δ.
Proof.
  intro assumptions. induction assumptions; intro acc; cbn.
  - now rw app_nil_r.
  - rw IHassumptions. now rw -app_assoc.
Qed.

Lemma observer_parameter_variables_subst {parameters fields args σ} :
  context_subst parameters args σ ->
  map (subst σ #|fields|) (to_extended_list (parameters ,,, fields)) =
    map (lift0 #|fields|) args ++ to_extended_list fields.
Proof.
  intro substituted.
  unfold to_extended_list at 1.
  rw to_extended_list_k_app_ctx Nat.add_0_r map_app.
  f_equal.
  - rw -{2}(Nat.add_0_r #|fields|) to_extended_list_k_lift.
    transitivity (map (lift0 #|fields|) (map (subst0 σ) (to_extended_list parameters))).
    + rw !map_map_compose. apply map_ext. intro t. unfold Basics.compose.
      symmetry. exact (commut_lift_subst_rec t σ #|fields| 0 0 ltac:(lia)).
    + now rw (context_subst_subst_to_extended_list_k substituted).
  - transitivity (map (fun t => t) (to_extended_list fields)); [|apply map_id].
    apply map_ext_in. intros t atT. apply subst_closedn.
    pose proof (closedn_to_extended_list fields) as closedVariables.
    exact ((proj1 (@List.forallb_forall term (closedn #|fields|)
      (to_extended_list fields))) closedVariables t atT).
Qed.

Lemma observer_lift_inst_case_context n pars u cache :
  closedn_ctx #|pars| cache ->
  lift_context n 0 (inst_case_context pars u cache) =
    inst_case_context (map (lift0 n) pars) u cache.
Proof.
  intro closedCache.
  assert (closedInstance : closedn_ctx #|pars| cache@[u]).
  { now rw closedn_subst_instance_context. }
  rw /inst_case_context distr_lift_subst_context List.length_rev Nat.add_0_r
    (closed_ctx_lift n #|pars| cache@[u] closedInstance) map_rev.
  reflexivity.
Qed.

Lemma observer_branch_indices_parameters u n pars parameterContext indices :
  assumption_context parameterContext ->
  map (subst (List.rev pars) n)
    (map (expand_lets_k parameterContext@[u] n) indices@[u]) =
    map (subst (List.rev pars) n) indices@[u].
Proof.
  intro assumptions. f_equal.
  transitivity (map (fun t => t) indices@[u]); [|apply map_id].
  apply map_ext. intro t. apply expand_lets_k_assumption_context.
  induction assumptions; cbn [subst_instance]; constructor; assumption.
Qed.

(** Lifting a context instance preserves computed bodies of local definitions. *)
Lemma observer_context_subst_lift n {Δ args σ} :
  context_subst Δ args σ ->
  context_subst (lift_context n 0 Δ) (map (lift0 n) args) (map (lift0 n) σ).
Proof.
  intro instance. induction instance; rw ?lift_context_snoc; cbn [map]; [constructor| |].
  - rw map_app. cbn. now constructor.
  - pose proof (context_subst_length instance) as count.
    rw /lift_decl /map_decl /= Nat.add_0_r.
    rw (distr_lift_subst b s n 0) -count Nat.add_0_r.
    now constructor.
Qed.

(** The variables of assumption fields cancel the lifting of a parameter
    substitution, even when that substitution contains computed let bodies. *)
Lemma observer_subst_field_variables n σ t :
  closedn (n + #|σ|) t ->
  subst0 (idsn n ++ map (lift0 n) σ) t = subst σ n t.
Proof.
  intro closed.
  rw subst_app_simpl idsn_length Nat.add_0_l.
  pose proof (distr_lift_subst_rec t σ n n 0) as lifted.
  rw !Nat.add_0_r (lift_closed n (n + #|σ|) t closed) in lifted.
  rw -lifted observer_subst_idsn_lift. reflexivity.
Qed.

Lemma observer_expand_lets_context_variables P F :
  to_extended_list (expand_lets_ctx P F) = to_extended_list F.
Proof.
  unfold expand_lets_ctx, expand_lets_k_ctx, to_extended_list.
  rw to_extended_list_k_subst.
  change (to_extended_list (lift_context (context_assumptions P) #|P| F) = to_extended_list F).
  apply to_extended_list_lift.
Qed.

Lemma observer_expand_lets_context_names P F :
  forget_types (expand_lets_ctx P F) = forget_types F.
Proof.
  unfold expand_lets_ctx, expand_lets_k_ctx, subst_context, lift_context.
  now rw !forget_types_fold_context_k.
Qed.

Section ObserverTyping.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma observer_subslet_lift {Γ Δ s Θ} :
  wf_local Σ (Γ ,,, Δ) -> subslet Σ Γ s Θ ->
  subslet Σ (Γ ,,, Δ) (map (lift0 #|Δ|) s) (lift_context #|Δ| 0 Θ).
Proof.
  intros wfExtended substituted.
  induction substituted; rw ?lift_context_snoc /=; try constructor; auto.
  - rw -(subslet_length substituted) -distr_lift_subst.
    exact (weakening Σ Γ Δ _ _ wfΣ wfExtended t0).
  - rw -(subslet_length substituted) distr_lift_subst.
    constructor; [exact IHsubstituted|].
    rw -!distr_lift_subst.
    exact (weakening Σ Γ Δ _ _ wfΣ wfExtended t0).
Qed.

Lemma observer_idsn_cons n : tRel 0 :: map (lift0 1) (idsn n) = idsn (S n).
Proof.
  induction n as [|n ih]; [reflexivity|].
  cbn [idsn]. rw map_app app_comm_cons ih. reflexivity.
Qed.

Lemma observer_subslet_self {Γ Δ} :
  assumption_context Δ -> wf_local Σ (Γ ,,, Δ) ->
  subslet Σ (Γ ,,, Δ) (idsn #|Δ|) (lift_context #|Δ| 0 Δ).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih]; intros assumptions wfExtended.
  - constructor.
  - pose proof (assumption_context_hd _ _ assumptions). discriminate.
  - pose proof (All_local_env_tip wfExtended).1 as wfTail.
    specialize (ih (assumption_context_tl _ _ assumptions) wfTail).
    pose proof (observer_subslet_lift (Δ := [vass na sd A]) wfExtended ih) as lifted.
    cbn [length] in lifted |- *.
    rw lift_context_lift_context in lifted.
    rw lift_context_snoc Nat.add_0_r.
    change (subslet Σ (Γ ,,, Δ ,, vass na sd A) (idsn (S #|Δ|))
      (lift_context (S #|Δ|) 0 Δ ,, vass na sd (lift (S #|Δ|) #|Δ| A))).
    rw -observer_idsn_cons. constructor; [exact lifted|].
    pose proof (distr_lift_subst (lift #|Δ| #|Δ| A) (idsn #|Δ|) 1 0) as headType.
    rw idsn_length Nat.add_0_r simpl_lift in headType; try lia.
    rw observer_subst_idsn_lift in headType.
    rw -headType.
    exact (type_Rel Σ _ 0 (vass na sd A) wfExtended eq_refl).
Qed.

Lemma observer_assumption_context_lift n k Δ :
  assumption_context Δ -> assumption_context (lift_context n k Δ).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih]; intro assumptions; [constructor| |].
  - pose proof (assumption_context_hd _ _ assumptions). discriminate.
  - rw lift_context_snoc. constructor.
    apply ih. exact (assumption_context_tl _ _ assumptions).
Qed.

Lemma observer_assumption_context_expand_lets P F :
  assumption_context F -> assumption_context (expand_lets_ctx P F).
Proof.
  intro fields. unfold expand_lets_ctx, expand_lets_k_ctx.
  apply assumption_context_subst_ctx.
  now apply observer_assumption_context_lift.
Qed.

Lemma observer_assumption_context_length Δ :
  assumption_context Δ -> context_assumptions Δ = #|Δ|.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih]; intro assumptions; [reflexivity| |].
  - pose proof (assumption_context_hd _ _ assumptions). discriminate.
  - cbn. f_equal. apply ih. exact (assumption_context_tl _ _ assumptions).
Qed.

Lemma observer_reln_alt_idsn Δ :
  assumption_context Δ -> reln_alt 0 Δ = idsn #|Δ|.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih]; intro assumptions; [reflexivity| |].
  - pose proof (assumption_context_hd _ _ assumptions). discriminate.
  - cbn [reln_alt length decl_body]. rw -observer_idsn_cons.
    rw -(ih (assumption_context_tl _ _ assumptions)). f_equal.
    now rw -(reln_alt_lift 1 0 Δ).
Qed.

Lemma observer_variables_idsn Δ :
  assumption_context Δ -> List.rev (to_extended_list Δ) = idsn #|Δ|.
Proof.
  intro assumptions.
  rw /to_extended_list /to_extended_list_k reln_alt_eq app_nil_r List.rev_involutive.
  exact (observer_reln_alt_idsn Δ assumptions).
Qed.

Lemma observer_ctx_inst_self {Γ Δ} :
  assumption_context Δ -> wf_local Σ (Γ ,,, Δ) ->
  ctx_inst (typing Σ) (Γ ,,, Δ) (to_extended_list Δ)
    (List.rev (lift_context #|Δ| 0 Δ)).
Proof.
  intros _ wfExtended. exact (ctx_inst_self (Γ := Γ) (Δ := Δ) wfExtended).
Qed.

Lemma observer_ctx_inst_closed_self {Γ Δ} :
  assumption_context Δ -> wf_local Σ Δ -> wf_local Σ Γ ->
  ctx_inst (typing Σ) (Γ ,,, Δ) (to_extended_list Δ) (List.rev Δ).
Proof.
  intros assumptions wfTelescope wfΓ.
  pose proof (observer_ctx_inst_self assumptions
    (PCUICWeakeningTyp.weaken_wf_local Γ wfΓ wfTelescope)) as walk.
  now rw (closed_ctx_lift #|Δ| 0 Δ (closed_wf_local wfΣ wfTelescope)) in walk.
Qed.

Lemma observer_assumption_context_instance u Δ :
  assumption_context Δ -> assumption_context Δ@[u].
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih]; intro assumptions; [constructor| |].
  - pose proof (assumption_context_hd _ _ assumptions). discriminate.
  - constructor. apply ih. exact (assumption_context_tl _ _ assumptions).
Qed.

Lemma declared_observer_inductive_variables {Γ ind md id u} :
  wf_local Σ Γ -> declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  typing Σ (Γ ,,, id.(ind_indices)@[u])
    (tInd ind u (to_extended_list id.(ind_indices)@[u]))
    (tSort id.(ind_sort)@[u]).
Proof.
  intros wfΓ declared consistent noParameters assumptions.
  pose proof (conv_boundary_ind_telescope (Γ := []) localenv_nil declared consistent).1 as wfIndices.
  rw /ind_telescope noParameters /app_context /= !app_nil_r in wfIndices.
  eapply type_Ind; [exact (PCUICWeakeningTyp.weaken_wf_local Γ wfΓ wfIndices)
    |exact declared|exact consistent|].
  rw /ind_telescope noParameters /app_context /= app_nil_r.
  exact (observer_ctx_inst_closed_self
    (observer_assumption_context_instance _ _ assumptions) wfIndices wfΓ).
Qed.

Lemma declared_observer_inductive_telescope_variables {Γ ind md id u} :
  wf_local Σ Γ -> declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  assumption_context md.(ind_params) -> assumption_context id.(ind_indices) ->
  typing Σ (Γ ,,, ind_telescope md id u)
    (tInd ind u (to_extended_list (ind_telescope md id u)))
    (tSort id.(ind_sort)@[u]).
Proof.
  intros wfΓ declared consistent parameters indices.
  assert (assumptions : assumption_context (ind_telescope md id u)).
  { unfold ind_telescope. apply observer_assumption_context_instance.
    unfold app_context. now apply assumption_context_app_inv. }
  pose proof (conv_boundary_ind_telescope (Γ := []) localenv_nil declared consistent).1
    as wfTelescope.
  rw app_context_nil_l in wfTelescope.
  exact (type_Ind Σ (Γ ,,, ind_telescope md id u) ind u
    (to_extended_list (ind_telescope md id u)) md id
    (PCUICWeakeningTyp.weaken_wf_local Γ wfΓ wfTelescope) declared consistent
    (observer_ctx_inst_closed_self assumptions wfTelescope wfΓ)).
Qed.

Lemma declared_observer_constructor_variables {Γ ind k md id cd u} :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context cd.(cstr_args) ->
  typing Σ (Γ ,,, cd.(cstr_args)@[u])
    (tConstruct ind k u (to_extended_list cd.(cstr_args)@[u]))
    (cstr_node_type ind md cd u (to_extended_list cd.(cstr_args)@[u])).
Proof.
  intros wfΓ declared consistent noParameters assumptions.
  pose proof (conv_boundary_cstr_telescope (Γ := []) localenv_nil declared consistent) as wfFields.
  rw /cstr_telescope noParameters /app_context /= !app_nil_r in wfFields.
  eapply type_Construct; [exact (PCUICWeakeningTyp.weaken_wf_local Γ wfΓ wfFields)
    |exact declared|exact consistent|].
  rw /cstr_telescope noParameters /app_context /= app_nil_r.
  exact (observer_ctx_inst_closed_self
    (observer_assumption_context_instance _ _ assumptions) wfFields wfΓ).
Qed.

Lemma declared_observer_field_type_closed {ind ctor md id cd field d u} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] ->
  closedn #|cd.(cstr_args)| (lift0 (S field) (d.(decl_type)@[u])).
Proof.
  intros declared selected consistent noParameters.
  pose proof (conv_boundary_cstr_telescope (Γ := []) localenv_nil declared consistent)
    as wfFields.
  rw /cstr_telescope noParameters /app_context /= !app_nil_r in wfFields.
  assert (atField : nth_error cd.(cstr_args)@[u] field = Some (subst_instance u d)).
  { change (nth_error (map (subst_instance u) cd.(cstr_args)) field = Some (subst_instance u d)).
    now rw nth_error_map selected. }
  pose proof (All_local_env_nth_error_weaken wfΣ wfFields atField) as judge.
  pose proof (subject_closed (unlift_TypUniv judge)) as closedFieldType.
  change (closedn #|cd.(cstr_args)@[u]| (lift0 (S field) (d.(decl_type)@[u])) = true)
    in closedFieldType.
  now rw subst_instance_length in closedFieldType.
Qed.

(** A generic constructor inhabits its declared conclusion in the complete
    parameter and field telescope. *)
Lemma declared_observer_constructor_telescope_variables {Γ ind k md id cd u} :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  assumption_context md.(ind_params) -> assumption_context cd.(cstr_args) ->
  typing Σ (Γ ,,, cstr_telescope ind md cd u)
    (tConstruct ind k u (to_extended_list (cstr_telescope ind md cd u)))
    (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)@[u].
Proof.
  intros wfΓ declared consistent parameters fields.
  assert (assumptions : assumption_context (cstr_telescope ind md cd u)).
  { unfold cstr_telescope, app_context.
    apply assumption_context_app_inv;
      now apply observer_assumption_context_instance. }
  pose proof (conv_boundary_cstr_telescope (Γ := []) localenv_nil declared consistent) as wfTelescope.
  rw app_context_nil_l in wfTelescope.
  pose proof (type_Construct Σ (Γ ,,, cstr_telescope ind md cd u) ind k u
    (to_extended_list (cstr_telescope ind md cd u)) md id cd
    (PCUICWeakeningTyp.weaken_wf_local Γ wfΓ wfTelescope) declared consistent
    (observer_ctx_inst_closed_self assumptions wfTelescope wfΓ)) as typed.
  assert (substituted : context_subst (cstr_telescope ind md cd u)
    (to_extended_list (cstr_telescope ind md cd u))
    (List.rev (to_extended_list (cstr_telescope ind md cd u)))).
  { apply context_subst_assumption_context; [exact assumptions|].
    rw /to_extended_list to_extended_list_k_length.
    symmetry. exact (observer_assumption_context_length _ assumptions). }
  pose proof (conv_boundary_cstr_conclusion (Γ := []) localenv_nil declared consistent)
    as conclusion.
  rw app_context_nil_l in conclusion.
  pose proof (subject_closed conclusion) as closedConclusion.
  rw -(cstr_concl_subst consistent substituted)
    (observer_variables_idsn _ assumptions)
    (observer_subst_idsn_closed _ _ closedConclusion) in typed.
  exact typed.
Qed.

Lemma declared_observer_inductive_walk {Γ ind md id u indices c} :
  declared_inductive Σ ind md id -> typing Σ Γ c (tInd ind u indices) ->
  ctx_inst (typing Σ) Γ indices (List.rev (ind_telescope md id u)).
Proof.
  intros declared typed.
  destruct (annotated_typing_boundary typed) as [s sorted].
  destruct (PCUICNormalSound.typing_ind_args sorted ind u indices eq_refl)
    as (md' & id' & declared' & consistent & walk).
  assert (md' = md /\ id' = id) as [-> ->].
  { pose proof declared as d. pose proof declared' as d'.
    unshelve eapply declared_inductive_to_gen in d, d'; tea.
    destruct (declared_inductive_inj d' d) as [sameMd sameId]. now split. }
  exact walk.
Qed.

Lemma observer_expand_lets_nil Δ : expand_lets_ctx [] Δ = Δ.
Proof.
  unfold expand_lets_ctx, expand_lets_k_ctx. cbn.
  now rw lift0_context subst0_context.
Qed.

(** The predicate context is well formed after instantiating the parameter
    telescope; its index binders and scrutinee binder come from the arity. *)
Lemma declared_observer_predicate_context_parameters
    {Γ ind md id u pars} :
  wf_local Σ Γ -> declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  assumption_context md.(ind_params) -> assumption_context id.(ind_indices) ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  wf_local Σ (Γ ,,, inst_case_context pars u (ind_predicate_context ind md id)).
Proof.
  intros wfΓ declared consistent parameterAssumptions indices parameters.
  pose proof (declared_observer_inductive_telescope_variables wfΓ declared consistent
    parameterAssumptions indices) as generic.
  unfold ind_telescope in generic. rw subst_instance_app_ctx app_context_assoc in generic.
  pose proof (All_local_env_app_inv (typing_wf_local generic)).1 as wfParameters.
  pose proof (ctx_inst_subslet wfParameters parameters) as substituted.
  assert (substitutionEq : ctx_inst_sub parameters = List.rev pars).
  { eapply context_subst_fun; [exact (ctx_inst_context_subst parameters)|].
    apply context_subst_assumption_context;
      [exact (observer_assumption_context_instance _ _ parameterAssumptions)|].
    pose proof (ctx_inst_length parameters) as count.
    rw context_assumptions_rev context_assumptions_subst_instance
      (observer_assumption_context_length _ parameterAssumptions) in count.
    rw subst_instance_length. symmetry. exact count. }
  rw substitutionEq in substituted.
  pose proof (substitution substituted generic) as typedInductive.
  rw inst_case_ind_predicate_context
    (expand_lets_ctx_assumption_context _ _ parameterAssumptions)
    (observer_smash_assumptions parameterAssumptions []).
  cbn -[subst_instance_instance to_extended_list subst subst_instance].
  assert (sameInstance : subst_instance_instance u
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) = u).
  { exact (subst_instance_id_mdecl Σ u md consistent). }
  apply localenv_cons_abs; [exact (typing_wf_local typedInductive)|].
  split; [exact tt|]. exists id.(ind_sort)@[u]. split.
  - cbn -[subst_instance_instance to_extended_list subst] in typedInductive |- *.
    rw sameInstance subst_instance_to_extended_list subst_instance_app_ctx.
    rw subst_instance_length in typedInductive.
    exact typedInductive.
  - split; [reflexivity|]. apply relevance_subst.
    exact (ind_relevance_compat (on_declared_inductive declared).2).
Qed.

Lemma declared_observer_predicate_context_no_parameters {Γ ind md id u} :
  wf_local Σ Γ -> declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  wf_local Σ (Γ ,,, inst_case_context [] u (ind_predicate_context ind md id)).
Proof.
  intros wfΓ declared consistent noParameters indices.
  exact (declared_observer_predicate_context_parameters wfΓ declared consistent
    ltac:(rw noParameters; constructor) indices
    ltac:(rw noParameters; constructor)).
Qed.

Lemma unindexed_observer_predicate_context {ind md id u X sx} :
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  case_predicate_context ind md id (unindexed_observer_predicate ind md id u X sx) =
    [vass {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
      id.(ind_sort)@[u] (tInd ind u [])].
Proof.
  intros declared consistent noParameters noIndices.
  assert (cache : eq_context_upto_names
    (unindexed_observer_predicate ind md id u X sx).(pcontext)
    (ind_predicate_context ind md id)) by reflexivity.
  rw (case_predicate_context_eq cache).
  change (inst_case_context [] u (ind_predicate_context ind md id) =
    [vass {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
      id.(ind_sort)@[u] (tInd ind u [])]).
  rw inst_case_ind_predicate_context noParameters noIndices observer_expand_lets_nil
    subst0_context subst_empty.
  cbn -[subst_instance_instance].
  assert (sameInstance : subst_instance_instance u
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) = u).
  { exact (subst_instance_id_mdecl Σ u md consistent). }
  now rw sameInstance.
Qed.

Lemma indexed_observer_predicate_context {ind md id u indices X sx} :
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u -> md.(ind_params) = [] ->
  case_predicate_context ind md id
    (indexed_observer_predicate ind md id u indices X sx) =
    vass {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
      id.(ind_sort)@[u] (tInd ind u (to_extended_list id.(ind_indices)))
    :: id.(ind_indices)@[u].
Proof.
  intros declared consistent noParameters.
  assert (cache : eq_context_upto_names
    (indexed_observer_predicate ind md id u indices X sx).(pcontext)
    (ind_predicate_context ind md id)) by reflexivity.
  rw (case_predicate_context_eq cache).
  change (inst_case_context [] u (ind_predicate_context ind md id) =
    vass {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
      id.(ind_sort)@[u] (tInd ind u (to_extended_list id.(ind_indices)))
    :: id.(ind_indices)@[u]).
  rw inst_case_ind_predicate_context noParameters observer_expand_lets_nil
    subst0_context subst_empty.
  cbn -[subst_instance_instance to_extended_list].
  assert (sameInstance : subst_instance_instance u
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) = u).
  { exact (subst_instance_id_mdecl Σ u md consistent). }
  rw sameInstance subst_instance_to_extended_list /app_context app_nil_r
    to_extended_list_subst_instance.
  reflexivity.
Qed.

(** Branch contexts come from the declaration and its parameter instance;
    their well-formedness does not require an existing case expression. *)
Lemma declared_observer_branch_context {Γ ind k md id cd u pars} :
  wf_local Σ Γ ->
  declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  wf_local Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd)).
Proof.
  intros wfΓ declared consistent parameters.
  pose proof (conv_boundary_cstr_telescope wfΓ declared consistent) as wfConstructor.
  unfold cstr_telescope in wfConstructor.
  rw app_context_assoc in wfConstructor.
  pose proof (All_local_env_app_inv wfConstructor).1 as wfParameters.
  pose proof (ctx_inst_subslet wfParameters parameters) as substitution.
  pose proof (substitution_wf_local substitution wfConstructor) as wfBranch.
  pose proof (ctx_inst_context_subst parameters) as parameterSubstitution.
  assert (arity : #|pars| = context_assumptions md.(ind_params)@[u]).
  { pose proof (ctx_inst_length parameters) as lengthParameters.
    now rw context_assumptions_rev in lengthParameters. }
  assert (instantiated : subst_context (ctx_inst_sub parameters) 0 cd.(cstr_args)@[u] =
      inst_case_context pars u (cstr_branch_context ind md cd)).
  { unfold inst_case_context, cstr_branch_context.
    rw (context_subst_subst_extended_subst _ _ _ parameterSubstitution).
    rw (subst_context_map_subst_expand_lets _ _ _).
    - rw List.length_rev. symmetry. exact arity.
    - now rw subst_instance_expand_lets_ctx. }
  now rw instantiated in wfBranch.
Qed.

Lemma observer_parameter_context_substitution
    {Γ P F u pars}
    (parameters : ctx_inst (typing Σ) Γ pars (List.rev P@[u])) :
  subst_context (ctx_inst_sub parameters) 0 F@[u] =
    inst_case_context pars u (expand_lets_ctx P F).
Proof.
  pose proof (ctx_inst_context_subst parameters) as parameterSubstitution.
  pose proof (ctx_inst_length parameters) as arity.
  rw context_assumptions_rev in arity.
  unfold inst_case_context.
  rw (context_subst_subst_extended_subst _ _ _ parameterSubstitution).
  rw (subst_context_map_subst_expand_lets _ _ _).
  - now rw List.length_rev.
  - now rw subst_instance_expand_lets_ctx.
Qed.

Lemma observer_branch_context_substitution
    {Γ ind md cd u pars}
    (parameters : ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u])) :
  subst_context (ctx_inst_sub parameters) 0 cd.(cstr_args)@[u] =
    inst_case_context pars u (cstr_branch_context ind md cd).
Proof.
  exact (observer_parameter_context_substitution parameters).
Qed.

(** Parameter instantiation and branch variables account for every local
    definition in the field telescope. *)
Lemma observer_telescope_parameter_instance_with_lets
    {Γ P F pars} (parameters : ctx_inst (typing Σ) Γ pars (List.rev P)) :
  wf_local Σ Γ -> wf_local Σ (P ,,, F) ->
  let σ := ctx_inst_sub parameters in
  let Δ := subst_context σ 0 F in
  ctx_inst (typing Σ) (Γ ,,, Δ)
    (map (lift0 #|F|) pars ++ to_extended_list F) (List.rev (P ,,, F)) ×
  context_subst (P ,,, F) (map (lift0 #|F|) pars ++ to_extended_list F)
    (unfolded_context_entries Δ ++ map (lift0 #|F|) σ).
Proof.
  intros wfΓ wfTelescope σ Δ.
  pose proof (All_local_env_app_inv wfTelescope).1 as wfP.
  assert (wfParameterContext : wf_local Σ (Γ ,,, P)).
  { exact (PCUICWeakeningTyp.weaken_wf_local Γ wfΓ wfP). }
  pose proof (ctx_inst_subslet wfParameterContext parameters) as parameterSubstitution.
  assert (wfFields : wf_local Σ (Γ ,,, Δ)).
  { unfold Δ. eapply substitution_wf_local; [exact parameterSubstitution|].
    rw -app_context_assoc.
    exact (PCUICWeakeningTyp.weaken_wf_local Γ wfΓ wfTelescope). }
  assert (len : #|Δ| = #|F|) by (unfold Δ; apply subst_context_length).
  pose proof (closed_wf_local wfΣ wfP) as closedP.
  pose proof (closed_ctx_app P F (closed_wf_local wfΣ wfTelescope)) as closedF.
  pose proof (observer_subslet_lift wfFields parameterSubstitution) as liftedParameters.
  rw len (closed_ctx_lift #|F| 0 P closedP) in liftedParameters.
  assert (fieldsContext : subst_context (map (lift0 #|F|) σ) 0 F = lift_context #|F| 0 Δ).
  { unfold Δ. rw distr_lift_subst_context.
    rw (subslet_length parameterSubstitution) Nat.add_0_r (closed_ctx_lift #|F| #|P| F closedF).
    reflexivity. }
  pose proof (unfolded_context_subslet_self (Γ := Γ) (Δ := Δ) wfFields) as fieldSubstitution.
  rw len -fieldsContext in fieldSubstitution.
  pose proof (subslet_app Σ (Γ ,,, Δ) _ _ F P fieldSubstitution liftedParameters) as fullSubstitution.
  pose proof (observer_context_subst_lift #|F| (ctx_inst_context_subst parameters)) as parameterContextSubst.
  rw (closed_ctx_lift #|F| 0 P closedP) in parameterContextSubst.
  assert (vars : to_extended_list Δ = to_extended_list F).
  { unfold Δ, to_extended_list. apply to_extended_list_k_subst. }
  pose proof (unfolded_context_substitution_self Δ) as fieldContextSubst.
  rw len vars in fieldContextSubst.
  assert (entryCount : #|unfolded_context_entries Δ| = #|F|).
  { now rw unfolded_context_entries_length len. }
  assert (fullContextSubst : context_subst (P ,,, F)
    (map (lift0 #|F|) pars ++ to_extended_list F)
    (unfolded_context_entries Δ ++ map (lift0 #|F|) σ)).
  { apply context_subst_app_inv.
    pose proof (context_subst_assumptions_length parameterContextSubst) as parameterCount.
    assert (countPars : context_assumptions P = #|map (lift0 #|F|) pars|)
      by exact parameterCount.
    rw (skipn_all_app_eq #|F| (unfolded_context_entries Δ) _ (eq_sym entryCount))
      (firstn_app_left #|F| (unfolded_context_entries Δ) _ (eq_sym entryCount))
      (firstn_app_left _ (map (lift0 #|F|) pars) _ countPars)
      (skipn_all_app_eq _ (map (lift0 #|F|) pars) _ countPars).
    rw fieldsContext. split.
    - exact fieldContextSubst.
    - exact parameterContextSubst. }
  split; [|exact fullContextSubst].
  eapply ctx_inst_of_smash.
  - exact (PCUICWeakeningTyp.weaken_wf_local (Γ ,,, Δ) wfFields wfTelescope).
  - symmetry. exact (context_subst_assumptions_length fullContextSubst).
  - exact (annotated_subslet_smash fullContextSubst fullSubstitution).
Qed.

(** For an assumption-only field telescope, the complete field substitution
    is the identity list. *)
Lemma observer_telescope_parameter_instance
    {Γ P F pars} (parameters : ctx_inst (typing Σ) Γ pars (List.rev P)) :
  wf_local Σ Γ -> wf_local Σ (P ,,, F) -> assumption_context F ->
  let σ := ctx_inst_sub parameters in
  let Δ := subst_context σ 0 F in
  ctx_inst (typing Σ) (Γ ,,, Δ)
    (map (lift0 #|F|) pars ++ to_extended_list F) (List.rev (P ,,, F)) ×
  context_subst (P ,,, F) (map (lift0 #|F|) pars ++ to_extended_list F)
    (idsn #|F| ++ map (lift0 #|F|) σ).
Proof.
  intros wfΓ wfTelescope fields σ Δ.
  pose proof (All_local_env_app_inv wfTelescope).1 as wfP.
  assert (wfParameterContext : wf_local Σ (Γ ,,, P)).
  { exact (PCUICWeakeningTyp.weaken_wf_local Γ wfΓ wfP). }
  pose proof (ctx_inst_subslet wfParameterContext parameters) as parameterSubstitution.
  assert (wfFields : wf_local Σ (Γ ,,, Δ)).
  { unfold Δ. eapply substitution_wf_local; [exact parameterSubstitution|].
    rw -app_context_assoc.
    exact (PCUICWeakeningTyp.weaken_wf_local Γ wfΓ wfTelescope). }
  assert (len : #|Δ| = #|F|) by (unfold Δ; apply subst_context_length).
  pose proof (closed_wf_local wfΣ wfP) as closedP.
  pose proof (closed_ctx_app P F (closed_wf_local wfΣ wfTelescope)) as closedF.
  pose proof (observer_subslet_lift wfFields parameterSubstitution) as liftedParameters.
  rw len (closed_ctx_lift #|F| 0 P closedP) in liftedParameters.
  assert (fieldsContext : subst_context (map (lift0 #|F|) σ) 0 F = lift_context #|F| 0 Δ).
  { unfold Δ. rw distr_lift_subst_context.
    rw (subslet_length parameterSubstitution) Nat.add_0_r (closed_ctx_lift #|F| #|P| F closedF).
    reflexivity. }
  assert (fieldAssumptions : assumption_context Δ).
  { unfold Δ. now apply assumption_context_subst_ctx. }
  pose proof (observer_subslet_self fieldAssumptions wfFields) as fieldSubstitution.
  rw len -fieldsContext in fieldSubstitution.
  pose proof (subslet_app Σ (Γ ,,, Δ) _ _ F P fieldSubstitution liftedParameters) as fullSubstitution.
  pose proof (observer_context_subst_lift #|F| (ctx_inst_context_subst parameters)) as parameterContextSubst.
  rw (closed_ctx_lift #|F| 0 P closedP) in parameterContextSubst.
  assert (vars : to_extended_list Δ = to_extended_list F).
  { unfold Δ, to_extended_list. apply to_extended_list_k_subst. }
  pose proof (context_subst_assumption_context (lift_context #|F| 0 Δ)
    (to_extended_list F) (observer_assumption_context_lift _ _ _ fieldAssumptions)
    ltac:(rw lift_context_length len /to_extended_list to_extended_list_k_length;
      symmetry; exact (observer_assumption_context_length _ fields))) as fieldContextSubst.
  rw -vars (observer_variables_idsn _ fieldAssumptions) len vars in fieldContextSubst.
  assert (fullContextSubst : context_subst (P ,,, F)
    (map (lift0 #|F|) pars ++ to_extended_list F)
    (idsn #|F| ++ map (lift0 #|F|) σ)).
  { apply context_subst_app_inv.
    pose proof (context_subst_assumptions_length parameterContextSubst) as parameterCount.
    assert (countPars : context_assumptions P = #|map (lift0 #|F|) pars|)
      by exact parameterCount.
    rw (skipn_all_app_eq _ (idsn #|F|) _ ltac:(now rw idsn_length))
      (firstn_app_left _ (idsn #|F|) _ ltac:(now rw idsn_length))
      (firstn_app_left _ (map (lift0 #|F|) pars) _ countPars)
      (skipn_all_app_eq _ (map (lift0 #|F|) pars) _ countPars).
    rw fieldsContext. split; assumption. }
  split; [|exact fullContextSubst].
  eapply ctx_inst_of_smash.
  - exact (PCUICWeakeningTyp.weaken_wf_local (Γ ,,, Δ) wfFields wfTelescope).
  - symmetry. exact (context_subst_assumptions_length fullContextSubst).
  - exact (annotated_subslet_smash fullContextSubst fullSubstitution).
Qed.

(** A constructor with let-bound parameters has the same branch variables
    as its declaration. Its indices use the complete parameter substitution. *)
Lemma declared_observer_constructor_with_lets
    {Γ ind k md id cd u pars} :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  typing Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd))
    (tConstruct ind k u
      (map (lift0 #|cd.(cstr_args)|) pars ++ to_extended_list cd.(cstr_args)))
    (tInd ind u (map (lift0 #|cd.(cstr_args)|) pars ++
      map (subst (List.rev pars) #|cd.(cstr_args)|)
        (map (expand_lets_k md.(ind_params)@[u] #|cd.(cstr_args)|)
          cd.(cstr_indices)@[u]))).
Proof.
  intros wfΓ declared consistent parameters.
  pose proof (conv_boundary_cstr_telescope (Γ := []) localenv_nil declared consistent) as wfTelescope.
  rw app_context_nil_l in wfTelescope.
  pose proof (observer_telescope_parameter_instance_with_lets parameters wfΓ wfTelescope) as [walk fullSubstitution].
  cbn zeta in walk, fullSubstitution.
  rw subst_instance_length to_extended_list_subst_instance in walk, fullSubstitution.
  rw (observer_branch_context_substitution (ind := ind) (cd := cd) parameters) in walk, fullSubstitution.
  pose proof (declared_observer_branch_context wfΓ declared consistent parameters) as wfBranch.
  pose proof (type_Construct Σ _ ind k u _ md id cd wfBranch declared consistent walk) as typed.
  pose proof (conv_boundary_cstr_conclusion (Γ := []) localenv_nil declared consistent) as conclusion.
  rw app_context_nil_l in conclusion.
  pose proof (subject_closed conclusion) as closedConclusion.
  assert (closed : closedn (#|cd.(cstr_args)| + #|ctx_inst_sub parameters|)
    (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)@[u]).
  { rw -(context_subst_length (ctx_inst_context_subst parameters)) subst_instance_length.
    unfold cstr_telescope in closedConclusion.
    rw app_context_length !subst_instance_length in closedConclusion.
    exact closedConclusion. }
  rw -(cstr_concl_subst consistent fullSubstitution) in typed.
  set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)).
  assert (lengthBranch : #|Δ| = #|cd.(cstr_args)|).
  { unfold Δ. rw inst_case_context_length cstr_branch_context_length. reflexivity. }
  assert (closedBranch : closedn (#|Δ| + #|ctx_inst_sub parameters|)
    (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)@[u]).
  { now rw lengthBranch. }
  pose proof (unfold_local_definitions_parameter_substitution Δ (ctx_inst_sub parameters)
    _ closedBranch) as unfoldedConclusion.
  rw lengthBranch in unfoldedConclusion.
  rw unfoldedConclusion in typed.
  pose proof (conv_boundary_cstr_conclusion wfΓ declared consistent) as sortedConclusion.
  unfold cstr_telescope in sortedConclusion. rw app_context_assoc in sortedConclusion.
  pose proof (All_local_env_app_inv (typing_wf_local sortedConclusion)).1 as wfParameters.
  pose proof (ctx_inst_subslet wfParameters parameters) as parameterSubstitution.
  pose proof (substitution parameterSubstitution sortedConclusion) as sortedRaw.
  rw subst_instance_length (observer_branch_context_substitution (ind := ind) (cd := cd) parameters) in sortedRaw.
  cbn [subst] in sortedRaw.
  pose proof (typing_subst_congr sortedRaw _ _ _ _ _
    (unfold_local_definitions_conversion (Γ := Γ) (Δ := Δ) wfBranch)) as convertedType.
  rw PCUICSigmaCalculus.subst_ids in convertedType. cbn in convertedType.
  assert (typedRaw : typing Σ (Γ ,,, Δ)
    (tConstruct ind k u (map (lift0 #|cd.(cstr_args)|) pars ++ to_extended_list cd.(cstr_args)))
    (subst (ctx_inst_sub parameters) #|cd.(cstr_args)|
      (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)@[u])).
  { eapply type_Cumul; [exact typed|exact sortedRaw|]. exact convertedType. }
  clear typed. rename typedRaw into typed.
  pose proof (context_subst_subst_to_extended_list_k (ctx_inst_context_subst parameters))
    as parameterVariables.
  change (map (subst0 (ctx_inst_sub parameters)) (to_extended_list md.(ind_params)@[u]) = pars)
    in parameterVariables.
  rw to_extended_list_subst_instance in parameterVariables.
  assert (liftedParameters : map (subst (ctx_inst_sub parameters) #|cd.(cstr_args)|)
    (to_extended_list_k md.(ind_params) #|cd.(cstr_args)|) =
      map (lift0 #|cd.(cstr_args)|) pars).
  { rw -{2}(Nat.add_0_r #|cd.(cstr_args)|) to_extended_list_k_lift.
    transitivity (map (lift0 #|cd.(cstr_args)|)
      (map (subst0 (ctx_inst_sub parameters)) (to_extended_list md.(ind_params)))).
    - rw !map_map_compose. apply map_ext. intro t. unfold Basics.compose.
      symmetry. exact (commut_lift_subst_rec t _ #|cd.(cstr_args)| 0 0 ltac:(lia)).
    - now rw parameterVariables. }
  unfold cstr_concl in typed.
  cbn -[subst_instance_instance abstract_ind_instance to_extended_list_k subst] in typed.
  assert (sameInstance : subst_instance_instance u (abstract_ind_instance md) = u).
  { exact (subst_instance_id_mdecl Σ u md consistent). }
  rw sameInstance in typed.
  cbn -[to_extended_list_k subst_instance] in typed.
  rw !map_app PCUICUnivSubst.map_subst_instance_to_extended_list_k liftedParameters in typed.
  assert (indices : map (subst (ctx_inst_sub parameters) #|cd.(cstr_args)|) cd.(cstr_indices)@[u] =
    map (subst (List.rev pars) #|cd.(cstr_args)|)
      (map (expand_lets_k md.(ind_params)@[u] #|cd.(cstr_args)|) cd.(cstr_indices)@[u])).
  { rw map_map_compose. apply map_ext. intro t.
    exact (context_subst_subst_expand_lets _ _ _ _ _ (ctx_inst_context_subst parameters)). }
  rw indices in typed. destruct ind as [mind index]. exact typed.
Qed.

Lemma declared_observer_constructor_parameter_lets
    {Γ ind k md id cd u pars} :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  assumption_context cd.(cstr_args) ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  typing Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd))
    (tConstruct ind k u
      (map (lift0 #|cd.(cstr_args)|) pars ++ to_extended_list cd.(cstr_args)))
    (tInd ind u (map (lift0 #|cd.(cstr_args)|) pars ++
      map (subst (List.rev pars) #|cd.(cstr_args)|)
        (map (expand_lets_k md.(ind_params)@[u] #|cd.(cstr_args)|)
          cd.(cstr_indices)@[u]))).
Proof.
  intros wfΓ declared consistent _ parameters.
  exact (declared_observer_constructor_with_lets wfΓ declared consistent parameters).
Qed.

(** Substituting the typed parameters leaves the constructor fields as
    branch variables and lifts the parameters over those fields. *)
Lemma declared_observer_constructor_parameter_instance
    {Γ ind k md id cd u pars} :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  assumption_context md.(ind_params) -> assumption_context cd.(cstr_args) ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  typing Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd))
    (tConstruct ind k u
      (map (lift0 #|cd.(cstr_args)|) pars ++ to_extended_list cd.(cstr_args)))
    (tInd ind u (map (lift0 #|cd.(cstr_args)|) pars ++
      map (subst (List.rev pars) #|cd.(cstr_args)|) cd.(cstr_indices)@[u])).
Proof.
  intros wfΓ declared consistent parameterAssumptions fields parameters.
  pose proof (declared_observer_constructor_parameter_lets wfΓ declared consistent
    fields parameters) as typed.
  now rw (observer_branch_indices_parameters u #|cd.(cstr_args)| pars
    md.(ind_params) cd.(cstr_indices) parameterAssumptions) in typed.
Qed.

Lemma declared_observer_constructor_indices {Γ ind ctor md id cd u} :
  wf_local Σ Γ -> declared_constructor Σ (ind, ctor) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context cd.(cstr_args) ->
  typing Σ (Γ ,,, cd.(cstr_args)@[u])
    (tConstruct ind ctor u (to_extended_list cd.(cstr_args)))
    (tInd ind u cd.(cstr_indices)@[u]).
Proof.
  intros wfΓ declared consistent noParameters fields.
  pose proof (declared_observer_constructor_parameter_instance (pars := []) wfΓ declared consistent
    ltac:(rw noParameters; constructor) fields ltac:(rw noParameters; constructor)) as typed.
  unfold inst_case_context, cstr_branch_context in typed.
  rw noParameters (expand_lets_ctx_assumption_context [] _ ltac:(constructor))
    subst0_context in typed.
  cbn -[subst_instance subst] in typed.
  assert (indices : map (subst [] #|cd.(cstr_args)|) cd.(cstr_indices)@[u] = cd.(cstr_indices)@[u]).
  { transitivity (map (fun t => t) cd.(cstr_indices)@[u]); [|apply map_id].
    apply map_ext. intro t. apply subst_empty. }
  now rw indices in typed.
Qed.

Lemma constructor_observer_parameters {Γ ind k md id cd u args T} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T ->
  ctx_inst (typing Σ) Γ (firstn md.(ind_npars) args)
    (List.rev md.(ind_params)@[u]).
Proof.
  intros declared typed.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typed) as arguments.
  unfold cstr_telescope in arguments. rw /app_context rev_app_distr in arguments.
  destruct (ctx_inst_app_inv arguments) as [parameters fields].
  clear fields.
  rw context_assumptions_rev context_assumptions_subst_instance
    (onNpars (on_declared_inductive (proj1 declared)).1) in parameters.
  exact parameters.
Qed.


(** A field keeps its dependencies on earlier fields after substituting
    parameters. Both its type and the corresponding branch variable are typed. *)
Lemma declared_observer_field_parameter_lets
    {Γ ind k md id cd field d u pars} :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  forall parameters : ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]),
  let Δ := inst_case_context pars u (cstr_branch_context ind md cd) in
  let A := subst (ctx_inst_sub parameters) #|cd.(cstr_args)| (lift0 (S field) d.(decl_type)@[u]) in
  typing Σ (Γ ,,, Δ) A (tSort d.(decl_sort)@[u]) ×
  typing Σ (Γ ,,, Δ) (tRel field) A.
Proof.
  intros wfΓ declared selected consistent parameters Δ A.
  pose proof (declared_observer_branch_context wfΓ declared consistent parameters) as wfBranch.
  assert (contextEq : Δ = subst_context (ctx_inst_sub parameters) 0 cd.(cstr_args)@[u]).
  { unfold Δ. symmetry. exact (observer_branch_context_substitution parameters). }
  assert (atField : nth_error (Γ ,,, Δ) field =
    Some (subst_decl (ctx_inst_sub parameters) (#|cd.(cstr_args)| - S field) (subst_instance u d))).
  { rw nth_error_app_lt; [|].
    - rw contextEq subst_context_length subst_instance_length.
      exact (nth_error_Some_length selected).
    - rw contextEq nth_error_subst_context subst_instance_length Nat.add_0_r.
      change (option_map (subst_decl (ctx_inst_sub parameters) (#|cd.(cstr_args)| - S field))
        (nth_error (map (subst_instance u) cd.(cstr_args)) field) =
        Some (subst_decl (ctx_inst_sub parameters) (#|cd.(cstr_args)| - S field) (subst_instance u d))).
      now rw nth_error_map selected. }
  assert (fieldType : lift0 (S field)
    (decl_type (subst_decl (ctx_inst_sub parameters) (#|cd.(cstr_args)| - S field) (subst_instance u d))) = A).
  { change (lift0 (S field)
      (subst (ctx_inst_sub parameters) (#|cd.(cstr_args)| - S field) d.(decl_type)@[u]) = A).
    rw (commut_lift_subst_rec _ _ (S field) _ 0 ltac:(lia)).
    unfold A. f_equal. pose proof (nth_error_Some_length selected). lia. }
  pose proof (unlift_TypUniv (All_local_env_nth_error_weaken wfΣ wfBranch atField)) as sorted.
  pose proof (type_Rel Σ _ field _ wfBranch atField) as typed.
  change (typing Σ (Γ ,,, Δ)
    (lift0 (S field) (decl_type (subst_decl (ctx_inst_sub parameters)
      (#|cd.(cstr_args)| - S field) (subst_instance u d)))) (tSort d.(decl_sort)@[u])) in sorted.
  rw fieldType in sorted, typed. split; assumption.
Qed.

Lemma declared_observer_field_parameter_instance
    {Γ ind k md id cd field d u pars} :
  wf_local Σ Γ -> declared_constructor Σ (ind, k) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  assumption_context md.(ind_params) -> assumption_context cd.(cstr_args) ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  let Δ := inst_case_context pars u (cstr_branch_context ind md cd) in
  let A := subst (List.rev pars) #|cd.(cstr_args)| (lift0 (S field) d.(decl_type)@[u]) in
  typing Σ (Γ ,,, Δ) A (tSort d.(decl_sort)@[u]) ×
  typing Σ (Γ ,,, Δ) (tRel field) A.
Proof.
  intros wfΓ declared selected consistent parameterAssumptions fields parameters Δ A.
  pose proof (declared_observer_field_parameter_lets wfΓ declared selected consistent parameters)
    as typed.
  assert (substitutionEq : ctx_inst_sub parameters = List.rev pars).
  { eapply context_subst_fun; [exact (ctx_inst_context_subst parameters)|].
    apply context_subst_assumption_context;
      [exact (observer_assumption_context_instance _ _ parameterAssumptions)|].
    pose proof (ctx_inst_length parameters) as count.
    rw context_assumptions_rev context_assumptions_subst_instance
      (observer_assumption_context_length _ parameterAssumptions) in count.
    rw subst_instance_length. symmetry. exact count. }
  now rw substitutionEq in typed.
Qed.

(** All branches of the family use the same parameter spine, even when
    the scrutinee is built with a different constructor. *)
Lemma constructor_observer_branch_contexts {Γ ind k md id cd u args T} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T ->
  forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
  wf_local Σ (Γ ,,, inst_case_context (firstn md.(ind_npars) args) u
    (cstr_branch_context ind md branchDecl)).
Proof.
  intros declared typed j branchDecl selected.
  apply (declared_observer_branch_context (k := j) (id := id));
    [exact (typing_wf_local typed)|exact (conj (proj1 declared) selected)
    |exact (constructor_instance_consistent declared typed)
    |exact (constructor_observer_parameters declared typed)].
Qed.

(** The index portion of the predicate context is likewise obtained from
    the declared arity by substituting the typed parameter spine. *)
Lemma declared_observer_index_context {Γ ind md id u pars} :
  wf_local Σ Γ ->
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  wf_local Σ (Γ ,,, inst_case_context pars u
    (expand_lets_ctx md.(ind_params) id.(ind_indices))).
Proof.
  intros wfΓ declared consistent parameters.
  pose proof (conv_boundary_ind_telescope wfΓ declared consistent).1 as wfArity.
  unfold ind_telescope in wfArity. rw subst_instance_app_ctx app_context_assoc in wfArity.
  pose proof (All_local_env_app_inv wfArity).1 as wfParameters.
  pose proof (ctx_inst_subslet wfParameters parameters) as substitution.
  pose proof (substitution_wf_local substitution wfArity) as wfIndices.
  pose proof (ctx_inst_context_subst parameters) as parameterSubstitution.
  assert (arity : context_assumptions md.(ind_params)@[u] = #|List.rev pars|).
  { pose proof (ctx_inst_length parameters) as lengthParameters.
    rw context_assumptions_rev in lengthParameters.
    now rw List.length_rev. }
  unfold inst_case_context.
  rw (context_subst_subst_extended_subst _ _ _ parameterSubstitution)
    (subst_context_map_subst_expand_lets _ _ _ arity)
    -subst_instance_expand_lets_ctx in wfIndices.
  exact wfIndices.
Qed.

(** Predicate metadata uses the instantiated arity, including parameter
    definitions, rather than a typing premise for an existing case. *)
Lemma declared_observer_predicate_context_with_lets
    {Γ ind md id u pars} :
  wf_local Σ Γ -> declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  wf_local Σ (Γ ,,, inst_case_context pars u (ind_predicate_context ind md id)).
Proof.
  intros wfΓ declared consistent parameters.
  pose proof (conv_boundary_ind_telescope (Γ := []) localenv_nil declared consistent).1 as wfArity.
  rw app_context_nil_l /ind_telescope subst_instance_app_ctx in wfArity.
  pose proof (observer_telescope_parameter_instance_with_lets parameters wfΓ wfArity).1 as walk.
  cbn zeta in walk.
  rw subst_instance_length to_extended_list_subst_instance
    (observer_parameter_context_substitution parameters) in walk.
  rw -subst_instance_app_ctx in walk.
  fold (ind_telescope md id u) in walk.
  pose proof (declared_observer_index_context wfΓ declared consistent parameters) as wfIndices.
  pose proof (type_Ind Σ _ ind u _ md id wfIndices declared consistent walk) as typedInductive.
  rw inst_case_ind_predicate_context expand_lets_ctx_length.
  cbn -[subst_instance_instance to_extended_list subst subst_instance].
  assert (sameInstance : subst_instance_instance u
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) = u).
  { exact (subst_instance_id_mdecl Σ u md consistent). }
  apply localenv_cons_abs; [exact wfIndices|].
  split; [exact tt|]. exists id.(ind_sort)@[u]. split.
  - cbn -[subst_instance_instance to_extended_list subst].
    rw sameInstance subst_instance_to_extended_list subst_instance_app_ctx.
    assert (count : #|pars| = context_assumptions md.(ind_params)@[u]).
    { pose proof (ctx_inst_length parameters) as count.
      now rw context_assumptions_rev in count. }
    assert (smashInstance : context_subst (smash_context [] md.(ind_params))@[u] pars (List.rev pars)).
    { apply context_subst_assumption_context.
      - apply observer_assumption_context_instance. apply assumption_context_smash_nil.
      - rw subst_instance_length smash_context_length context_assumptions_subst_instance in count |- *.
        cbn. symmetry. exact count. }
    pose proof (observer_parameter_variables_subst (fields := (expand_lets_ctx md.(ind_params) id.(ind_indices))@[u])
      smashInstance) as cachedArguments.
    rw subst_instance_length expand_lets_ctx_length in cachedArguments.
    cbn -[to_extended_list subst_instance subst_context].
    rw cachedArguments to_extended_list_subst_instance observer_expand_lets_context_variables.
    exact typedInductive.
  - split; [reflexivity|]. apply relevance_subst.
    exact (ind_relevance_compat (on_declared_inductive declared).2).
Qed.

Lemma declared_observer_predicate_context_parameter_lets
    {Γ ind md id u pars} :
  wf_local Σ Γ -> declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  assumption_context id.(ind_indices) ->
  ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u]) ->
  wf_local Σ (Γ ,,, inst_case_context pars u (ind_predicate_context ind md id)).
Proof.
  intros wfΓ declared consistent _ parameters.
  exact (declared_observer_predicate_context_with_lets wfΓ declared consistent parameters).
Qed.

Lemma observer_tag_payload_typed {Γ} : wf_local Σ Γ -> forall hit,
  typing Σ Γ (observer_tag_payload hit) (tSort observer_tag_sort).
Proof.
  intros wfΓ hit.
  pose proof (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)) as typed0.
  destruct hit; [exact typed0|].
  assert (judge : lift_typing typing Σ Γ
      (j_vass_s observer_tag_name (tSort Sort.type0) observer_tag_sort)).
  { split; [exact tt|]. exists observer_tag_sort. split; [exact typed0|]. now split. }
  pose proof (type_Sort Σ (Γ ,, vass observer_tag_name observer_tag_sort (tSort Sort.type0))
    Sort.type0 (localenv_cons_abs wfΓ judge) (wf_sort_type0 Σ)) as codomain.
  pose proof (type_Prod Σ Γ observer_tag_name (tSort Sort.type0) (tSort Sort.type0)
    observer_tag_sort observer_tag_sort judge codomain) as product.
  rw sort_of_product_idem in product. exact product.
Qed.

Lemma constant_observer_branch_type
    {Γ ci p ps md id cd br k indices X sx} :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let oldtype := case_branch_type ci.(ci_ind) md id p br (case_motive predctx p) k cd in
  let q := constant_observer_predicate predctx p X sx in
  let newtype := case_branch_type ci.(ci_ind) md id q
    (constant_observer_branch br (tRel 0)) (case_motive predctx q) k cd in
  declared_inductive Σ ci.(ci_ind) md id ->
  nth_error id.(ind_ctors) k = Some cd ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices predctx ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ->
  wf_local Σ (Γ ,,, oldtype.1) ->
  typing Σ (Γ ,,, oldtype.1) oldtype.2 (tSort ps) ->
  typing Σ Γ X (tSort sx) ->
  typing Σ (Γ ,,, newtype.1) newtype.2 (tSort sx) ×
  cumulSpec0 typing Σ (Γ ,,, newtype.1) Conv newtype.2
    (lift0 #|br.(bcontext)| X) (tSort sx).
Proof.
  intros predctx oldtype q newtype declared selected side alpha wfBranch sorted typedX.
  set (n := #|cd.(cstr_args)|).
  set (args := map (subst (List.rev p.(pparams)) n)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) n)
      (map (subst_instance p.(puinst)) cd.(cstr_indices))) ++
    [tConstruct ci.(ci_ind) k p.(puinst)
      (map (lift0 n) p.(pparams) ++ to_extended_list cd.(cstr_args))]).
  assert (lengthBranch : #|oldtype.1| = n).
  { unfold oldtype. rw case_branch_type_fst (case_branch_context_eq alpha).
    unfold inst_case_branch_context. rw inst_case_context_length.
    pose proof (All2_length alpha) as lengths. rw cstr_branch_context_length in lengths.
    exact lengths. }
  assert (lengthCache : #|br.(bcontext)| = n).
  { pose proof (All2_length alpha) as lengths. now rw cstr_branch_context_length in lengths. }
  assert (arity : #|args| = context_assumptions (lift_context n 0 predctx)).
  { unfold args. rw length_app !length_map /=
      (declared_constructor_indices_length (conj declared selected))
      context_assumptions_lift_context.
    destruct side as [_ _ _ _ cache _ _ _ _ _ _ _].
    unfold predctx. rw (case_predicate_context_eq cache).
    rw /inst_case_predicate_context inst_case_context_assumptions
      (eq_context_upto_names_context_assumptions _ _ cache).
    rw /ind_predicate_context /= /expand_lets_ctx /expand_lets_k_ctx
      !context_assumptions_subst_context context_assumptions_lift_context. lia. }
  assert (walk : ctx_inst (typing Σ) (Γ ,,, oldtype.1) args
      (List.rev (lift_context n 0 predctx))).
  { eapply ctx_inst_of_app_spine; [exact arity|exact sorted]. }
  assert (wfExtended : wf_local Σ (Γ ,,, oldtype.1 ,,, lift_context n 0 predctx)).
  { rw -lengthBranch. apply weakening_wf_local; [|exact wfBranch].
    destruct side; assumption. }
  pose proof (weakening Σ Γ oldtype.1 X (tSort sx) wfΣ wfBranch typedX) as typedLift.
  pose proof (annotated_constant_application wfExtended walk typedLift) as result.
  unfold newtype, case_branch_type, case_branch_type_gen, case_motive,
    q, constant_observer_predicate, constant_observer_branch.
  cbn -[predctx lift_context app_spine].
  rw lift_it_mkLambda_or_LetIn. cbn -[predctx lift_context app_spine].
  rw lift_context_length in result.
  assert (body : lift n (#|predctx| + 0) (lift0 #|predctx| X) =
    lift0 #|predctx| (lift0 #|oldtype.1| X)).
  { rw lengthBranch Nat.add_0_r. rw !simpl_lift; try lia. f_equal. lia. }
  rw body. rw lengthBranch in result |- *. rw lengthCache. exact result.
Qed.

Theorem constant_case_observer_typing
    {Γ ci p c brs oldT md id X sx} (values : nat -> term) :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let q := constant_observer_predicate predctx p X sx in
  let ci' := mk_case_info ci.(ci_ind) ci.(ci_npar) (relevance_of_sort sx) in
  declared_inductive Σ ci.(ci_ind) md id ->
  typing Σ Γ (tCase ci p c brs) oldT ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ X (tSort sx) ->
  (forall i, typing Σ Γ (values i) X) ->
  typing Σ Γ (tCase ci' q c (constant_observer_branches brs values)) X.
Proof.
  intros predctx q ci' declared typed allowed typedX typedValues.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed)
    as (ps & md0 & id0 & declaration & motive & scrutinee & side & branches).
  assert (md0 = md /\ id0 = id) as [-> ->].
  { pose proof declaration as dg. pose proof declared as dg'.
    unshelve eapply declared_inductive_to_gen in dg; tea.
    unshelve eapply declared_inductive_to_gen in dg'; tea.
    destruct (declared_inductive_inj dg dg') as [sameMd sameId].
    now split. }
  assert (newSide : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
      Σ Γ ci' q sx md id p.(pindices) predctx).
  { destruct side. constructor; try assumption; reflexivity. }
  assert (newMotive : typing Σ (Γ ,,, predctx) q.(preturn) (tSort sx)).
  { unfold q, constant_observer_predicate; cbn.
    exact (weakening Σ Γ predctx X (tSort sx) wfΣ
      (typing_wf_local motive) typedX). }
  assert (newBranches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing
      Σ Γ ci' q sx md id (case_motive predctx q)
      (constant_observer_branches brs values)).
  { destruct branches as [wellformed paired]. constructor.
    - unfold constant_observer_branches, wf_branches.
      eapply observer_Forall2_mapi_right; [exact wellformed|].
      intros i cd br valid. exact valid.
    - unfold constant_observer_branches.
      rw -(observer_mapi_identity id.(ind_ctors)).
      apply All2i_mapi.
      eapply All2i_impl; [exact (All2i_nth_hyp _ _ _ paired)|].
      intros i cd br [selected [alpha [wfBranch [bodyOld sortedOld]]]].
      split; [exact alpha|].
      split; [exact wfBranch|].
      destruct (constant_observer_branch_type declared selected side alpha
        wfBranch sortedOld typedX) as [sortedNew convertedType].
      split; [|exact sortedNew].
      eapply type_Cumul; [|exact sortedNew|now apply cumul_Sym].
      unfold constant_observer_branch; cbn.
      pose proof (All2_length alpha) as lengths.
      rw cstr_branch_context_length in lengths.
      assert (len : #|(case_branch_type ci.(ci_ind) md id q
          (constant_observer_branch br (values i)) (case_motive predctx q) i cd).1|
        = #|br.(bcontext)|).
      { rw case_branch_type_fst (case_branch_context_eq alpha).
        unfold inst_case_branch_context. now rw inst_case_context_length. }
      rw -len. exact (weakening Σ Γ _ _ _ wfΣ wfBranch (typedValues i)). }
  pose proof (case_predicate_ctx_inst (ci := ci') (p := q)
    (typing_wf_local scrutinee) declared
    newSide scrutinee) as walk.
  assert (wfPredicate : wf_local Σ (Γ ,,, predctx)) by (destruct side; assumption).
  destruct (annotated_constant_application wfPredicate walk typedX)
    as [sortedResult resultConversion].
  eapply type_Cumul; [|exact typedX|exact resultConversion].
  exact (type_Case Σ Γ ci' q c (constant_observer_branches brs values)
    p.(pindices) sx md id declared newMotive scrutinee newSide newBranches sortedResult).
Qed.

Lemma constructor_at_parameterized_family {Γ ind k md id cd u args T} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T ->
  consistent_instance_ext Σ md.(ind_universes) u ×
  (#|firstn md.(ind_npars) args| = md.(ind_npars) ×
  typing Σ Γ (tConstruct ind k u args)
    (tInd ind u (firstn md.(ind_npars) args ++ cstr_node_indices ind md cd u args))).
Proof.
  intros declared typed.
  pose proof (constructor_instance_consistent declared typed) as consistent.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typed) as walk.
  pose proof (type_Construct Σ Γ ind k u args md id cd (typing_wf_local typed)
    declared consistent walk) as principal.
  pose proof (ctx_inst_length walk) as arity.
  rw context_assumptions_rev /cstr_telescope context_assumptions_app
    !context_assumptions_subst_instance
    (onNpars (on_declared_inductive (proj1 declared)).1) in arity.
  split; [exact consistent|]. split.
  - rw length_firstn. lia.
  - now rw /cstr_node_type (onNpars (on_declared_inductive (proj1 declared)).1) in principal.
Qed.

Lemma constructor_at_indexed_family {Γ ind k md id cd u args T} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T -> md.(ind_params) = [] ->
  consistent_instance_ext Σ md.(ind_universes) u ×
  typing Σ Γ (tConstruct ind k u args)
    (tInd ind u (cstr_node_indices ind md cd u args)).
Proof.
  intros declared typed noParameters.
  pose proof (constructor_instance_consistent declared typed) as consistent.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typed) as walk.
  pose proof (type_Construct Σ Γ ind k u args md id cd (typing_wf_local typed)
    declared consistent walk) as principal.
  split; [exact consistent|].
  now rw /cstr_node_type noParameters in principal.
Qed.

Lemma constructor_at_unindexed_family {Γ ind k md id cd u args T} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  consistent_instance_ext Σ md.(ind_universes) u ×
  typing Σ Γ (tConstruct ind k u args) (tInd ind u []).
Proof.
  intros declared typed noParameters noIndices.
  pose proof (constructor_instance_consistent declared typed) as consistent.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typed) as walk.
  pose proof (type_Construct Σ Γ ind k u args md id cd (typing_wf_local typed)
    declared consistent walk) as principal.
  assert (emptyIndices : cd.(cstr_indices) = []).
  { pose proof (declared_constructor_indices_length declared) as count.
    rw noIndices in count. destruct cd.(cstr_indices); [reflexivity|discriminate]. }
  split; [exact consistent|].
  now rw /cstr_node_type /cstr_node_indices noParameters emptyIndices in principal.
Qed.

(** A declaration-only observer for parameterized indexed families.
    Parameters, indices, and fields may contain definitions. Its predicate and branches are
    constructed without typing an existing case. *)
Theorem parameterized_case_observer_typing_from_bodies_with_lets
    {Γ ind md id u c pars indices X sx} (bodies : nat -> constructor_body -> term) :
  let p := parameterized_observer_predicate ind md id u pars indices X sx in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx) in
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u (pars ++ indices)) -> typing Σ Γ X (tSort sx) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd ->
    typing Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd)) (bodies k cd) (lift0 #|cd.(cstr_args)| X)) ->
  typing Σ Γ (tCase ci p c (unindexed_observer_branches_from_bodies ind md id bodies)) X.
Proof.
  intros p ci declared consistent parameterCount finite noEta
    allowed typedC typedX typedBodies.
  pose proof (typing_wf_local typedC) as wfΓ.
  assert (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ind md id))
    by reflexivity.
  assert (contextEq : case_predicate_context ind md id p =
    inst_case_context pars u (ind_predicate_context ind md id)).
  { exact (case_predicate_context_eq cache). }
  set (predctx := case_predicate_context ind md id p).
  assert (arguments : ctx_inst (typing Σ) Γ (pars ++ indices) (List.rev (ind_telescope md id u))).
  { exact (declared_observer_inductive_walk declared typedC). }
  assert (parameters : ctx_inst (typing Σ) Γ pars (List.rev md.(ind_params)@[u])).
  { pose proof arguments as walk.
    unfold ind_telescope in walk. rw subst_instance_app_ctx /app_context rev_app_distr in walk.
    destruct (ctx_inst_app_inv walk) as [parameterWalk indexWalk].
    clear indexWalk.
    rw context_assumptions_rev context_assumptions_subst_instance
      (onNpars (on_declared_inductive declared).1) in parameterWalk.
    rw (firstn_app_left _ pars indices (eq_sym parameterCount)) in parameterWalk.
    exact parameterWalk. }
  assert (wfPredicate : wf_local Σ (Γ ,,, predctx)).
  { unfold predctx. rw contextEq.
    exact (declared_observer_predicate_context_with_lets wfΓ declared consistent parameters). }
  assert (closedCache : closedn_ctx #|pars| (ind_predicate_context ind md id)).
  { rw parameterCount -(onNpars (on_declared_inductive declared).1).
    apply (PCUICClosed.closed_ind_predicate_context (Σ := Σ.1) declared).
    exact (declared_minductive_closed (wfΣ := wfΣ) (proj1 declared)). }
  assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
      Σ Γ ci p sx md id indices predctx).
  { constructor; try assumption; try reflexivity.
    unfold p, parameterized_observer_predicate, wf_predicate, wf_predicate_gen.
    cbn. split.
    - exact parameterCount.
    - rw /ind_predicate_context. cbn -[expand_lets_ctx].
      pose proof (observer_expand_lets_context_names md.(ind_params) id.(ind_indices)) as names.
      unfold forget_types in names. rw names.
      cbn -[ind_indices]. constructor; [reflexivity|].
      unfold forget_types. generalize id.(ind_indices) as indexContext. intro indexContext.
      induction indexContext; constructor; auto. }
  assert (motive : typing Σ (Γ ,,, predctx) p.(preturn) (tSort sx)).
  { change (typing Σ (Γ ,,, predctx) (lift0 #|ind_predicate_context ind md id| X) (tSort sx)).
    assert (lengths : #|predctx| = #|ind_predicate_context ind md id|).
    { unfold predctx. rw contextEq inst_case_context_length. reflexivity. }
    rw -lengths. exact (weakening Σ Γ predctx _ _ wfΣ wfPredicate typedX). }
  assert (motiveEq : case_motive predctx p =
    it_mkLambda_or_LetIn predctx (tSort sx) (Sort.super sx) (lift0 #|predctx| X)).
  { unfold case_motive. change
      (it_mkLambda_or_LetIn predctx (tSort sx) (Sort.super sx)
        (lift0 #|ind_predicate_context ind md id| X) =
        it_mkLambda_or_LetIn predctx (tSort sx) (Sort.super sx) (lift0 #|predctx| X)).
    f_equal. f_equal. unfold predctx. rw contextEq inst_case_context_length. reflexivity. }
  assert (paired : All2i (fun i cd cd' => cd = cd') 0 id.(ind_ctors) id.(ind_ctors)).
  { exact (observer_All2i_identity _ _). }
  assert (branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ ci p sx md id (case_motive predctx p) (unindexed_observer_branches_from_bodies ind md id bodies)).
  { assert (certificates : All2i (fun k cd br => wf_branch cd br ×
        eq_context_upto_names br.(bcontext) (cstr_branch_context ci md cd) ×
        let branchType := case_branch_type ind md id p br (case_motive predctx p) k cd in
        wf_local Σ (Γ ,,, branchType.1) ×
        typing Σ (Γ ,,, branchType.1) br.(bbody) branchType.2 ×
        typing Σ (Γ ,,, branchType.1) branchType.2 (tSort sx))
      0 id.(ind_ctors) (unindexed_observer_branches_from_bodies ind md id bodies)).
    { unfold unindexed_observer_branches_from_bodies.
      rw -{1}(observer_mapi_identity id.(ind_ctors)). apply All2i_mapi.
      eapply All2i_impl; [exact (All2i_nth_hyp _ _ _ paired)|].
      intros k cd cd' [selected same]. subst cd'.
      set (br := mk_branch (cstr_branch_context ind md cd) (bodies k cd)).
      assert (alpha : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd))
        by reflexivity.
      split.
      - unfold wf_branch, wf_branch_gen. change
          (Forall2 (fun na d => eq_binder_annot na d.(decl_name))
            (forget_types (cstr_branch_context ind md cd)) cd.(cstr_args)).
        rw /cstr_branch_context observer_expand_lets_context_names /forget_types.
        generalize cd.(cstr_args) as fields. intro fields.
        induction fields; constructor; auto.
      - split; [exact alpha|].
        assert (branchContext : (case_branch_type ind md id p br
          (case_motive predctx p) k cd).1 = inst_case_context pars u (cstr_branch_context ind md cd)).
        { rw case_branch_type_fst (case_branch_context_eq (p := p) (br := br) alpha).
          unfold inst_case_branch_context, inst_case_context, br; cbn.
          reflexivity. }
        pose proof (declared_observer_constructor_with_lets (ind := ind) (k := k)
          wfΓ (conj declared selected) consistent parameters)
          as typedConstructor.
        pose proof (typing_wf_local typedConstructor) as wfBranch.
        set (n := #|cd.(cstr_args)|).
        set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)).
        assert (lengthBranch : #|Δ| = n).
        { unfold Δ, n. rw inst_case_context_length cstr_branch_context_length. reflexivity. }
        assert (wfPredicateBranch : wf_local Σ (Γ ,,, Δ ,,, lift_context n 0 predctx)).
        { eapply weakening_wf_local_eq; [exact wfPredicate|exact wfBranch|symmetry; exact lengthBranch]. }
        set (branchIndices := map (subst (List.rev pars) n)
          (map (expand_lets_k md.(ind_params)@[u] n) cd.(cstr_indices)@[u])).
        set (q := mk_predicate (map (lift0 n) pars) branchIndices sx u p.(pcontext) p.(preturn)).
        assert (cacheQ : eq_context_upto_names q.(pcontext) (ind_predicate_context ind md id))
          by reflexivity.
        assert (predicateContext : case_predicate_context ind md id q = lift_context n 0 predctx).
        { rw (case_predicate_context_eq cacheQ).
          unfold predctx. rw contextEq (observer_lift_inst_case_context n pars u _ closedCache).
          reflexivity. }
        assert (sideBranch : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
          Σ (Γ ,,, Δ) ci q sx md id branchIndices (lift_context n 0 predctx)).
        { destruct side as [npars wfPred cons wfPredctx convPred allowedElim rel argWalk notCofinite noEtaRecord indicesEq sortEq].
          constructor; try assumption; try reflexivity.
          - unfold q, wf_predicate, wf_predicate_gen; cbn -[ind_predicate_context].
            destruct wfPred as [count names]. split; [now rw length_map|exact names].
          - exact (declared_observer_inductive_walk declared typedConstructor).
        }
        rw -predicateContext in sideBranch.
        pose proof (case_predicate_ctx_inst (ci := ci) (p := q)
          wfBranch declared sideBranch typedConstructor) as walk.
        rw predicateContext in walk.
        pose proof (weakening Σ Γ Δ X (tSort sx) wfΣ wfBranch typedX) as typedLift.
        rw lengthBranch in typedLift.
        destruct (annotated_constant_application wfPredicateBranch walk typedLift)
          as [sorted converted].
        assert (motiveLift : lift0 n (case_motive predctx p) =
          it_mkLambda_or_LetIn (lift_context n 0 predctx) (tSort sx) (Sort.super sx)
            (lift0 #|lift_context n 0 predctx| (lift0 n X))).
        { rw motiveEq lift_it_mkLambda_or_LetIn.
          cbn -[predctx lift_context lift]. rw lift_context_length.
          f_equal. rw Nat.add_0_r !simpl_lift; try lia. f_equal. lia. }
        assert (branchResult : (case_branch_type ind md id p br (case_motive predctx p) k cd).2 =
          mkApps (it_mkLambda_or_LetIn (lift_context n 0 predctx) (tSort sx) (Sort.super sx)
            (lift0 #|lift_context n 0 predctx| (lift0 n X)))
            (app_spine (lift_context n 0 predctx) (Sort.super sx) (tSort sx)
              (branchIndices ++ [tConstruct ind k u
                (map (lift0 n) pars ++ to_extended_list cd.(cstr_args))]))).
        { unfold case_branch_type, case_branch_type_gen.
          cbn -[case_motive case_predicate_context_gen app_spine lift].
          change (mkApps (lift0 n (case_motive predctx p))
            (app_spine (lift_context n 0 predctx) (Sort.super sx) (tSort sx)
              (branchIndices ++ [tConstruct ind k u
                (map (lift0 n) pars ++ to_extended_list cd.(cstr_args))])) =
            mkApps (it_mkLambda_or_LetIn (lift_context n 0 predctx) (tSort sx) (Sort.super sx)
              (lift0 #|lift_context n 0 predctx| (lift0 n X)))
              (app_spine (lift_context n 0 predctx) (Sort.super sx) (tSort sx)
                (branchIndices ++ [tConstruct ind k u
                  (map (lift0 n) pars ++ to_extended_list cd.(cstr_args))]))).
          now rw motiveLift. }
        rw branchContext.
        change (wf_local Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd)) ×
          typing Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd)) br.(bbody)
            (case_branch_type ind md id p br (case_motive predctx p) k cd).2 ×
          typing Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd))
            (case_branch_type ind md id p br (case_motive predctx p) k cd).2 (tSort sx)).
        split; [exact wfBranch|]. rw branchResult.
        split; [|exact sorted].
        eapply type_Cumul; [|exact sorted|now apply cumul_Sym].
        exact (typedBodies k cd selected). }

    constructor.
    - apply All2_Forall2. eapply All2i_All2; [exact certificates|].
      intros k cd br certificate. exact certificate.1.
    - eapply All2i_impl; [exact certificates|].
      intros k cd br certificate. exact certificate.2. }
  pose proof (case_predicate_ctx_inst (ci := ci) (p := p) wfΓ declared side typedC) as walk.
  destruct (annotated_constant_application wfPredicate walk typedX) as [sorted converted].
  rw -motiveEq in sorted converted.
  eapply type_Cumul; [|exact typedX|exact converted].
  exact (type_Case Σ Γ ci p c (unindexed_observer_branches_from_bodies ind md id bodies) indices sx md id
    declared motive typedC side branches sorted).
Qed.

Theorem parameterized_case_observer_typing_from_bodies_with_index_lets
    {Γ ind md id u c pars indices X sx} (bodies : nat -> constructor_body -> term) :
  let p := parameterized_observer_predicate ind md id u pars indices X sx in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx) in
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd -> assumption_context cd.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u (pars ++ indices)) -> typing Σ Γ X (tSort sx) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd ->
    typing Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd)) (bodies k cd) (lift0 #|cd.(cstr_args)| X)) ->
  typing Σ Γ (tCase ci p c (unindexed_observer_branches_from_bodies ind md id bodies)) X.
Proof.
  intros p ci declared consistent parameterCount _ finite noEta allowed
    typedC typedX typedBodies.
  exact (parameterized_case_observer_typing_from_bodies_with_lets bodies
    declared consistent parameterCount finite noEta allowed typedC typedX typedBodies).
Qed.

Theorem parameterized_case_observer_typing_from_bodies_parameter_lets
    {Γ ind md id u c pars indices X sx} (bodies : nat -> constructor_body -> term) :
  let p := parameterized_observer_predicate ind md id u pars indices X sx in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx) in
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  assumption_context id.(ind_indices) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd -> assumption_context cd.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u (pars ++ indices)) -> typing Σ Γ X (tSort sx) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd ->
    typing Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd)) (bodies k cd) (lift0 #|cd.(cstr_args)| X)) ->
  typing Σ Γ (tCase ci p c (unindexed_observer_branches_from_bodies ind md id bodies)) X.
Proof.
  intros p ci declared consistent parameterCount _ fields finite noEta allowed
    typedC typedX typedBodies.
  exact (parameterized_case_observer_typing_from_bodies_with_index_lets bodies
    declared consistent parameterCount fields finite noEta allowed typedC typedX typedBodies).
Qed.

Theorem parameterized_case_observer_typing_from_bodies
    {Γ ind md id u c pars indices X sx} (bodies : nat -> constructor_body -> term) :
  let p := parameterized_observer_predicate ind md id u pars indices X sx in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx) in
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) -> assumption_context md.(ind_params) ->
  assumption_context id.(ind_indices) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd -> assumption_context cd.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u (pars ++ indices)) -> typing Σ Γ X (tSort sx) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd ->
    typing Σ (Γ ,,, inst_case_context pars u (cstr_branch_context ind md cd)) (bodies k cd) (lift0 #|cd.(cstr_args)| X)) ->
  typing Σ Γ (tCase ci p c (unindexed_observer_branches_from_bodies ind md id bodies)) X.
Proof.
  intros p ci declared consistent parameterCount parameterAssumptions indexAssumptions
    fields finite noEta allowed typedC typedX typedBodies.
  exact (parameterized_case_observer_typing_from_bodies_parameter_lets bodies declared
    consistent parameterCount indexAssumptions fields finite noEta allowed typedC typedX typedBodies).
Qed.

Theorem indexed_case_observer_typing_from_bodies
    {Γ ind md id u c indices X sx} (bodies : nat -> constructor_body -> term) :
  let p := indexed_observer_predicate ind md id u indices X sx in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx) in
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd -> assumption_context cd.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u indices) -> typing Σ Γ X (tSort sx) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd ->
    typing Σ (Γ ,,, cd.(cstr_args)@[u]) (bodies k cd) (lift0 #|cd.(cstr_args)| X)) ->
  typing Σ Γ (tCase ci p c (unindexed_observer_branches_from_bodies ind md id bodies)) X.
Proof.
  intros p ci declared consistent noParameters indexAssumptions fields finite noEta
    allowed typedC typedX typedBodies.
  assert (parameterCount : #|@nil term| = md.(ind_npars)).
  { rw -(onNpars (on_declared_inductive declared).1) noParameters. reflexivity. }
  eapply (parameterized_case_observer_typing_from_bodies (pars := []) bodies);
    [exact declared|exact consistent|exact parameterCount
    |rw noParameters; constructor|exact indexAssumptions|exact fields
    |exact finite|exact noEta|exact allowed|exact typedC|exact typedX|].
  intros k cd selected.
  rw /inst_case_context /cstr_branch_context noParameters observer_expand_lets_nil subst0_context.
  exact (typedBodies k cd selected).
Qed.

Theorem unindexed_case_observer_typing_from_bodies
    {Γ ind md id u c X sx} (bodies : nat -> constructor_body -> term) :
  let p := unindexed_observer_predicate ind md id u X sx in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx) in
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd -> assumption_context cd.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u []) -> typing Σ Γ X (tSort sx) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd ->
    typing Σ (Γ ,,, cd.(cstr_args)@[u]) (bodies k cd) (lift0 #|cd.(cstr_args)| X)) ->
  typing Σ Γ (tCase ci p c (unindexed_observer_branches_from_bodies ind md id bodies)) X.
Proof.
  intros p ci declared consistent noParameters noIndices fields finite noEta allowed typedC typedX typedBodies.
  exact (indexed_case_observer_typing_from_bodies bodies declared consistent noParameters
    ltac:(rw noIndices; constructor) fields finite noEta allowed typedC typedX typedBodies).
Qed.

(** A shared handler observes every field, including dependencies between
    fields, while the case motive remains constant. *)
Theorem constructor_spine_observer_typing_parameter_lets
    {Γ ind ctor md id cd u pars indices c handler} :
  declared_constructor Σ (ind, ctor) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  typing Σ Γ c (tInd ind u (pars ++ indices)) ->
  typing Σ Γ handler (it_mkProd_or_LetIn
    (inst_case_context pars u (cstr_branch_context ind md cd)) (Sort.super observer_tag_sort) (tSort observer_tag_sort)) ->
  typing Σ Γ (constructor_spine_observer ind md id cd ctor u pars indices c handler)
    (tSort observer_tag_sort).
Proof.
  intros declared consistent parameterCount indicesAssumptions fields
    finite noEta allowed typedC typedHandler.
  pose proof (typing_wf_local typedC) as wfΓ.
  pose proof (declared_observer_inductive_walk (proj1 declared) typedC) as walk.
  unfold ind_telescope in walk. rw subst_instance_app_ctx /app_context rev_app_distr in walk.
  destruct (ctx_inst_app_inv walk) as [parameterWalk indexWalk]. clear indexWalk.
  rw context_assumptions_rev context_assumptions_subst_instance
    (onNpars (on_declared_inductive (proj1 declared)).1)
    (firstn_app_left _ pars indices (eq_sym parameterCount)) in parameterWalk.
  eapply (parameterized_case_observer_typing_from_bodies_parameter_lets (sx := Sort.super observer_tag_sort)
    (constructor_spine_observer_body ctor
      (inst_case_context pars u (cstr_branch_context ind md cd)) handler));
    [exact (proj1 declared)|exact consistent|exact parameterCount
    |exact indicesAssumptions|exact fields|exact finite|exact noEta|exact allowed|exact typedC
    |exact (type_Sort Σ Γ observer_tag_sort wfΓ (wf_sort_super (wf_sort_type0 Σ)))|].
  intros k branchDecl atBranch.
  pose proof (declared_observer_constructor_parameter_lets (ind := ind) (k := k)
    wfΓ (conj (proj1 declared) atBranch) consistent
    (fields k branchDecl atBranch) parameterWalk) as generic.
  pose proof (typing_wf_local generic) as wfBranch.
  unfold constructor_spine_observer_body.
  destruct (Nat.eqb_spec k ctor) as [same|different].
  - subst k. assert (branchDecl = cd).
    { pose proof (proj2 declared) as selected. cbn in selected. congruence. }
    subst branchDecl.
    set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)) in *.
    assert (len : #|Δ| = #|cd.(cstr_args)|).
    { unfold Δ. rw inst_case_context_length cstr_branch_context_length. reflexivity. }
    assert (assumptions : assumption_context Δ).
    { unfold Δ, inst_case_context, cstr_branch_context.
      apply assumption_context_subst_ctx.
      apply observer_assumption_context_instance.
      apply observer_assumption_context_expand_lets.
      exact (fields ctor cd (proj2 declared)). }
    pose proof (observer_ctx_inst_self assumptions wfBranch) as variables.
    assert (vars : to_extended_list Δ = to_extended_list cd.(cstr_args)).
    { unfold Δ, inst_case_context, cstr_branch_context, to_extended_list.
      rw to_extended_list_k_subst.
      change (to_extended_list (expand_lets_ctx md.(ind_params) cd.(cstr_args))@[u] =
        to_extended_list cd.(cstr_args)).
      now rw to_extended_list_subst_instance observer_expand_lets_context_variables. }
    rw len vars in variables.
    pose proof (weakening Σ Γ Δ _ _ wfΣ wfBranch typedHandler) as liftedHandler.
    rw len lift_it_mkProd_or_LetIn in liftedHandler.
    cbn -[lift_context] in liftedHandler.
    assert (sorted : typing Σ (Γ ,,, Δ)
      (it_mkProd_or_LetIn (lift_context #|cd.(cstr_args)| 0 Δ) (Sort.super observer_tag_sort) (tSort observer_tag_sort))
      (tSort (it_sort_of_prod (lift_context #|cd.(cstr_args)| 0 Δ) (Sort.super observer_tag_sort)))).
    { apply type_annotated_prod. apply type_Sort.
      - rw -len. exact (weakening_wf_local wfBranch wfBranch).
      - exact (wf_sort_super (wf_sort_type0 Σ)). }
    exact (type_app_spine_sort variables liftedHandler sorted).
  - exact (type_Sort Σ _ Sort.type0 wfBranch (wf_sort_type0 Σ)).
Qed.

Theorem constant_spine_observer_typing_with_lets
    {Γ ind ctor md id cd u pars indices c X sx handler fallback} :
  declared_constructor Σ (ind, ctor) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u (pars ++ indices)) ->
  typing Σ Γ X (tSort sx) -> typing Σ Γ fallback X ->
  typing Σ Γ handler (it_mkProd_or_LetIn
    (inst_case_context pars u (cstr_branch_context ind md cd)) sx
    (lift0 #|inst_case_context pars u (cstr_branch_context ind md cd)| X)) ->
  typing Σ Γ (constant_spine_observer ind md id cd ctor u pars indices c X sx handler fallback) X.
Proof.
  intros declared consistent parameterCount finite noEta allowed typedC typedX typedFallback typedHandler.
  pose proof (typing_wf_local typedC) as wfΓ.
  pose proof (declared_observer_inductive_walk (proj1 declared) typedC) as walk.
  unfold ind_telescope in walk. rw subst_instance_app_ctx /app_context rev_app_distr in walk.
  destruct (ctx_inst_app_inv walk) as [parameterWalk indexWalk]. clear indexWalk.
  rw context_assumptions_rev context_assumptions_subst_instance
    (onNpars (on_declared_inductive (proj1 declared)).1)
    (firstn_app_left _ pars indices (eq_sym parameterCount)) in parameterWalk.
  eapply (parameterized_case_observer_typing_from_bodies_with_lets (sx := sx)
    (constant_spine_observer_body ctor
      (inst_case_context pars u (cstr_branch_context ind md cd)) X sx handler fallback));
    [exact (proj1 declared)|exact consistent|exact parameterCount
    |exact finite|exact noEta|exact allowed|exact typedC
    |exact typedX|].
  intros k branchDecl atBranch.
  pose proof (declared_observer_constructor_with_lets (ind := ind) (k := k)
    wfΓ (conj (proj1 declared) atBranch) consistent parameterWalk) as generic.
  pose proof (typing_wf_local generic) as wfBranch.
  unfold constant_spine_observer_body.
  destruct (Nat.eqb_spec k ctor) as [same|different].
  - subst k. assert (branchDecl = cd).
    { pose proof (proj2 declared) as selected. cbn in selected. congruence. }
    subst branchDecl.
    set (Δ := inst_case_context pars u (cstr_branch_context ind md cd)) in *.
    assert (len : #|Δ| = #|cd.(cstr_args)|).
    { unfold Δ. rw inst_case_context_length cstr_branch_context_length. reflexivity. }
    pose proof (ctx_inst_self (Γ := Γ) (Δ := Δ) wfBranch) as variables.
    assert (vars : to_extended_list Δ = to_extended_list cd.(cstr_args)).
    { unfold Δ, inst_case_context, cstr_branch_context, to_extended_list.
      rw to_extended_list_k_subst.
      change (to_extended_list (expand_lets_ctx md.(ind_params) cd.(cstr_args))@[u] =
        to_extended_list cd.(cstr_args)).
      now rw to_extended_list_subst_instance observer_expand_lets_context_variables. }
    rw len vars in variables.
    destruct (annotated_typing_boundary typedHandler) as [sH sortedHandler].
    pose proof (weakening Σ Γ Δ _ _ wfΣ wfBranch typedHandler) as liftedHandler.
    pose proof (weakening Σ Γ Δ _ _ wfΣ wfBranch sortedHandler) as liftedSorted.
    rw len lift_it_mkProd_or_LetIn in liftedHandler, liftedSorted.
    rw Nat.add_0_r -len in liftedHandler, liftedSorted.
    assert (codomainLift :
      lift #|Δ| #|Δ| (lift0 #|Δ| X) =
      lift0 #|Δ| (lift0 #|Δ| X)).
    { rw !simpl_lift; try lia; reflexivity. }
    rw codomainLift in liftedHandler, liftedSorted.
    assert (result : typing Σ (Γ ,,, Δ)
      (mkApps (lift0 #|Δ| handler)
        (app_spine (lift_context #|Δ| 0 Δ) sx
          (lift0 #|lift_context #|Δ| 0 Δ| (lift0 #|Δ| X))
            (to_extended_list cd.(cstr_args))))
      (lift0 #|Δ| X)).
    { eapply type_app_spine_constant.
      - now rw len.
      - rw lift_context_length. exact liftedHandler.
      - rw lift_context_length. exact liftedSorted. }
    now rw lift_context_length len in result.
  - pose proof (weakening Σ Γ _ _ _ wfΣ wfBranch typedFallback) as result.
    rw inst_case_context_length cstr_branch_context_length in result.
    exact result.
Qed.

Theorem constant_spine_observer_typing_parameter_lets
    {Γ ind ctor md id cd u pars indices c X sx handler fallback} :
  declared_constructor Σ (ind, ctor) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u (pars ++ indices)) ->
  typing Σ Γ X (tSort sx) -> typing Σ Γ fallback X ->
  typing Σ Γ handler (it_mkProd_or_LetIn
    (inst_case_context pars u (cstr_branch_context ind md cd)) sx
    (lift0 #|inst_case_context pars u (cstr_branch_context ind md cd)| X)) ->
  typing Σ Γ (constant_spine_observer ind md id cd ctor u pars indices c X sx handler fallback) X.
Proof.
  intros declared consistent parameterCount _ _ finite noEta allowed
    typedC typedX typedFallback typedHandler.
  exact (constant_spine_observer_typing_with_lets declared consistent parameterCount
    finite noEta allowed typedC typedX typedFallback typedHandler).
Qed.

Theorem constructor_spine_observer_typing
    {Γ ind ctor md id cd u pars indices c handler} :
  declared_constructor Σ (ind, ctor) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) -> assumption_context md.(ind_params) ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  typing Σ Γ c (tInd ind u (pars ++ indices)) ->
  typing Σ Γ handler (it_mkProd_or_LetIn
    (inst_case_context pars u (cstr_branch_context ind md cd)) (Sort.super observer_tag_sort) (tSort observer_tag_sort)) ->
  typing Σ Γ (constructor_spine_observer ind md id cd ctor u pars indices c handler)
    (tSort observer_tag_sort).
Proof.
  intros declared consistent parameterCount parameters indicesAssumptions fields
    finite noEta allowed typedC typedHandler.
  exact (constructor_spine_observer_typing_parameter_lets declared consistent parameterCount
    indicesAssumptions fields finite noEta allowed typedC typedHandler).
Qed.

(** Dependent field types are instantiated by the predicate's parameter spine. *)
Theorem parameterized_field_type_observer_typing
    {Γ ind ctor md id cd field d u pars indices c fallback} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) -> assumption_context md.(ind_params) ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ c (tInd ind u (pars ++ indices)) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  typing Σ Γ (parameterized_field_type_observer ind md id ctor field d u pars indices c fallback)
    (tSort d.(decl_sort)@[u]).
Proof.
  intros declared selected consistent parameterCount parameterAssumptions indicesAssumptions fields
    finite noEta allowed typedC typedFallback.
  pose proof (typing_wf_local typedC) as wfΓ.
  pose proof (declared_observer_inductive_walk (proj1 declared) typedC) as walk.
  unfold ind_telescope in walk. rw subst_instance_app_ctx /app_context rev_app_distr in walk.
  destruct (ctx_inst_app_inv walk) as [parameterWalk indexWalk]. clear indexWalk.
  rw context_assumptions_rev context_assumptions_subst_instance
    (onNpars (on_declared_inductive (proj1 declared)).1)
    (firstn_app_left _ pars indices (eq_sym parameterCount)) in parameterWalk.
  eapply (parameterized_case_observer_typing_from_bodies
    (parameterized_field_type_body ctor field d u pars fallback));
    [exact (proj1 declared)|exact consistent|exact parameterCount|exact parameterAssumptions
    |exact indicesAssumptions|exact fields|exact finite|exact noEta|exact allowed|exact typedC
    |exact (type_Sort Σ Γ _ wfΓ (typing_wf_sort wfΣ typedFallback))|].
  intros k branchDecl atBranch.
  unfold parameterized_field_type_body.
  destruct (Nat.eqb_spec k ctor) as [same|different].
  - subst k. assert (branchDecl = cd).
    { pose proof (proj2 declared) as selectedConstructor. cbn in selectedConstructor. congruence. }
    subst branchDecl.
    exact (declared_observer_field_parameter_instance wfΓ declared selected consistent
      parameterAssumptions (fields ctor cd (proj2 declared)) parameterWalk).1.
  - pose proof (declared_observer_constructor_parameter_instance (ind := ind) (k := k)
      wfΓ (conj (proj1 declared) atBranch) consistent parameterAssumptions
      (fields k branchDecl atBranch) parameterWalk) as generic.
    pose proof (weakening Σ Γ (inst_case_context pars u (cstr_branch_context ind md branchDecl))
      _ _ wfΣ (typing_wf_local generic) typedFallback) as liftedFallback.
    now rw inst_case_context_length cstr_branch_context_length in liftedFallback.
Qed.

(** The selected branch returns the type of a field in its local context.
    This type may depend on earlier fields; the other branches return a
    supplied type at the same sort. *)
Theorem indexed_field_type_observer_typing
    {Γ ind ctor md id cd field d u indices c fallback} :
  let sf := d.(decl_sort)@[u] in
  let p := indexed_observer_predicate ind md id u indices (tSort sf) (Sort.super sf) in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super sf)) in
  let branches := unindexed_observer_branches_from_bodies ind md id
    (unindexed_field_type_body ctor field d u fallback) in
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super sf) ->
  typing Σ Γ c (tInd ind u indices) -> typing Σ Γ fallback (tSort sf) ->
  typing Σ Γ (tCase ci p c branches) (tSort sf).
Proof.
  intros sf p ci branches declared selected consistent noParameters indicesAssumptions fields
    finite noEta allowed typedC typedFallback.
  pose proof (typing_wf_local typedC) as wfΓ.
  pose proof (typing_wf_sort wfΣ typedFallback) as wfFieldSort.
  eapply (indexed_case_observer_typing_from_bodies
    (unindexed_field_type_body ctor field d u fallback));
    [exact (proj1 declared)|exact consistent|exact noParameters|exact indicesAssumptions
    |exact fields|exact finite|exact noEta|exact allowed|exact typedC
    |exact (type_Sort Σ Γ sf wfΓ wfFieldSort)|].
  intros k branchDecl atBranch.
  pose proof (declared_observer_constructor_variables (ind := ind) (k := k) wfΓ (conj (proj1 declared) atBranch)
    consistent noParameters (fields k branchDecl atBranch)) as typedConstructor.
  pose proof (typing_wf_local typedConstructor) as wfBranch.
  unfold unindexed_field_type_body.
  destruct (Nat.eqb_spec k ctor) as [same|different].
  - subst k. assert (branchDecl = cd).
    { pose proof (proj2 declared) as selectedConstructor. cbn in selectedConstructor. congruence. }
    subst branchDecl.
    assert (atField : nth_error (Γ ,,, cd.(cstr_args)@[u]) field =
      Some (subst_instance u d)).
    { rw nth_error_app_lt; [rw subst_instance_length; exact (nth_error_Some_length selected)|].
      change (nth_error (map (subst_instance u) cd.(cstr_args)) field = Some (subst_instance u d)).
      now rw nth_error_map selected. }
    pose proof (All_local_env_nth_error_weaken wfΣ wfBranch atField) as judge.
    exact (unlift_TypUniv judge).
  - pose proof (weakening Σ Γ branchDecl.(cstr_args)@[u] _ _ wfΣ wfBranch typedFallback) as valueLift.
    now rw subst_instance_length in valueLift.
Qed.

Theorem unindexed_field_type_observer_typing
    {Γ ind ctor md id cd field d u c fallback} :
  let sf := d.(decl_sort)@[u] in
  let p := unindexed_observer_predicate ind md id u (tSort sf) (Sort.super sf) in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super sf)) in
  let branches := unindexed_observer_branches_from_bodies ind md id
    (unindexed_field_type_body ctor field d u fallback) in
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super sf) ->
  typing Σ Γ c (tInd ind u []) -> typing Σ Γ fallback (tSort sf) ->
  typing Σ Γ (tCase ci p c branches) (tSort sf).
Proof.
  intros sf p ci branches declared selected consistent noParameters noIndices fields
    finite noEta allowed typedC typedFallback.
  exact (indexed_field_type_observer_typing declared selected consistent noParameters
    ltac:(rw noIndices; constructor) fields finite noEta allowed typedC typedFallback).
Qed.

(** The value observer's motive is a type-valued match on the bound
    scrutinee. It therefore retains dependencies on earlier constructor
    fields rather than replacing the field type by a constant. *)
Theorem unindexed_field_value_motive_typing
    {Γ ind ctor md id cd field d u fallback} :
  let p := unindexed_field_value_predicate ind md id ctor field d u fallback in
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  typing Σ (Γ ,,, case_predicate_context ind md id p) p.(preturn)
    (tSort d.(decl_sort)@[u]).
Proof.
  intros p declared selected consistent noParameters noIndices fields finite noEta
    allowed typedFallback.
  set (Δ := [vass
    {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
    id.(ind_sort)@[u] (tInd ind u [])]).
  assert (contextEq : case_predicate_context ind md id p = Δ).
  { change (case_predicate_context ind md id
      (unindexed_observer_predicate ind md id u
        (unindexed_field_type_observer ind md id ctor field d u (tRel 0)
          (lift0 #|ind_predicate_context ind md id| fallback)) d.(decl_sort)@[u]) = Δ).
    exact (unindexed_observer_predicate_context (proj1 declared) consistent noParameters noIndices). }
  assert (wfΔ : wf_local Σ (Γ ,,, Δ)).
  { pose proof (declared_observer_predicate_context_no_parameters
      (typing_wf_local typedFallback) (proj1 declared) consistent noParameters
      ltac:(rw noIndices; constructor)) as wellformed.
    rw inst_case_ind_predicate_context noParameters noIndices observer_expand_lets_nil
      subst0_context subst_empty in wellformed.
    cbn -[subst_instance_instance] in wellformed.
    assert (sameInstance : subst_instance_instance u
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) = u).
    { exact (subst_instance_id_mdecl Σ u md consistent). }
    rw sameInstance in wellformed.
    exact wellformed. }
  assert (variable : typing Σ (Γ ,,, Δ) (tRel 0) (tInd ind u [])).
  { pose proof (type_Rel Σ (Γ ,,, Δ) 0
      (vass {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
        id.(ind_sort)@[u] (tInd ind u [])) wfΔ eq_refl) as typed.
    exact typed. }
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ typedFallback) as liftedFallback.
  rw contextEq.
  change (typing Σ (Γ ,,, Δ)
    (unindexed_field_type_observer ind md id ctor field d u (tRel 0)
      (lift0 #|ind_predicate_context ind md id| fallback))
    (tSort d.(decl_sort)@[u])).
  rw ind_predicate_context_length noIndices.
  exact (unindexed_field_type_observer_typing declared selected consistent noParameters noIndices
    fields finite noEta allowed variable liftedFallback).
Qed.

Theorem indexed_field_value_motive_typing
    {Γ ind ctor md id cd field d u indices fallback} :
  let p := indexed_field_value_predicate ind md id ctor field d u indices fallback in
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  typing Σ (Γ ,,, case_predicate_context ind md id p) p.(preturn)
    (tSort d.(decl_sort)@[u]).
Proof.
  intros p declared selected consistent noParameters indexAssumptions fields finite noEta
    allowed typedFallback.
  set (Δ := vass
    {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
    id.(ind_sort)@[u] (tInd ind u (to_extended_list id.(ind_indices)))
    :: id.(ind_indices)@[u]).
  assert (contextEq : case_predicate_context ind md id p = Δ).
  { change (case_predicate_context ind md id
      (indexed_observer_predicate ind md id u indices p.(preturn) d.(decl_sort)@[u]) = Δ).
    exact (indexed_observer_predicate_context (proj1 declared) consistent noParameters). }
  assert (wfΔ : wf_local Σ (Γ ,,, Δ)).
  { pose proof (declared_observer_predicate_context_no_parameters
      (typing_wf_local typedFallback) (proj1 declared) consistent noParameters indexAssumptions)
      as wellformed.
    rw inst_case_ind_predicate_context noParameters observer_expand_lets_nil
      subst0_context subst_empty in wellformed.
    cbn -[subst_instance_instance to_extended_list] in wellformed.
    assert (sameInstance : subst_instance_instance u
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) = u).
    { exact (subst_instance_id_mdecl Σ u md consistent). }
    rw sameInstance subst_instance_to_extended_list /app_context app_nil_r
      to_extended_list_subst_instance in wellformed.
    exact wellformed. }
  assert (variable : typing Σ (Γ ,,, Δ) (tRel 0)
    (tInd ind u (to_extended_list_k id.(ind_indices) 1))).
  { pose proof (type_Rel Σ (Γ ,,, Δ) 0
      (vass {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
        id.(ind_sort)@[u] (tInd ind u (to_extended_list id.(ind_indices)))) wfΔ eq_refl) as typed.
    cbn in typed. unfold to_extended_list in typed.
    now rw -to_extended_list_k_lift in typed. }
  pose proof (weakening Σ Γ Δ _ _ wfΣ wfΔ typedFallback) as liftedFallback.
  rw contextEq.
  change (typing Σ (Γ ,,, Δ)
    (indexed_field_type_observer ind md id ctor field d u
      (to_extended_list_k id.(ind_indices) 1) (tRel 0)
      (lift0 #|ind_predicate_context ind md id| fallback))
    (tSort d.(decl_sort)@[u])).
  rw ind_predicate_context_length.
  unfold Δ in liftedFallback. cbn -[subst_instance] in liftedFallback.
  rw subst_instance_length in liftedFallback.
  exact (indexed_field_type_observer_typing declared selected consistent noParameters indexAssumptions
    fields finite noEta allowed variable liftedFallback).
Qed.

(** The index variables and scrutinee are substituted together when the
    indexed value motive is applied. *)
Lemma indexed_field_value_motive_subst
    {ind ctor md id cd field d u indices fallback σ actualIndices c} n :
  let p := indexed_field_value_predicate ind md id ctor field d u indices fallback in
  declared_constructor Σ (ind, ctor) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u -> md.(ind_params) = [] ->
  closedn #|cd.(cstr_args)| (lift0 (S field) (d.(decl_type)@[u])) ->
  context_subst (case_predicate_context ind md id p) (actualIndices ++ [c]) σ ->
  subst0 σ (lift n #|ind_predicate_context ind md id| p.(preturn)) =
    indexed_field_type_observer ind md id ctor field d u actualIndices c (lift0 n fallback).
Proof.
  intros p declared consistent noParameters closedBody substituted.
  assert (contextEq : case_predicate_context ind md id p =
    vass {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
      id.(ind_sort)@[u] (tInd ind u (to_extended_list id.(ind_indices)))
    :: id.(ind_indices)@[u]).
  { change (case_predicate_context ind md id
      (indexed_observer_predicate ind md id u indices p.(preturn) d.(decl_sort)@[u]) =
      vass {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
        id.(ind_sort)@[u] (tInd ind u (to_extended_list id.(ind_indices)))
      :: id.(ind_indices)@[u]).
    exact (indexed_observer_predicate_context (proj1 declared) consistent noParameters). }
  pose proof (context_subst_length substituted) as count.
  rw contextEq in count. cbn -[subst_instance] in count.
  rw subst_instance_length in count.
  pose proof (context_subst_subst_to_extended_list_k substituted) as variables.
  rw contextEq in variables.
  unfold to_extended_list_k at 1 in variables. cbn -[subst] in variables.
  rw reln_acc map_app in variables.
  change (map (subst0 σ) (to_extended_list_k id.(ind_indices)@[u] 1) ++
    [subst0 σ (tRel 0)] = actualIndices ++ [c]) in variables.
  rw map_subst_instance_to_extended_list_k in variables.
  apply app_inj_tail in variables as [indicesEq scrutineeEq].
  assert (liftIndices : map (lift n (S #|id.(ind_indices)|))
    (to_extended_list_k id.(ind_indices) 1) = to_extended_list_k id.(ind_indices) 1).
  { transitivity (map (fun t => t) (to_extended_list_k id.(ind_indices) 1)); [|apply map_id].
    apply map_ext_in. intros t atT. apply lift_closed.
    pose proof (closedn_to_extended_list_k id.(ind_indices) 1) as closedIndices.
    change (forallb (closedn (S #|id.(ind_indices)|))
      (to_extended_list_k id.(ind_indices) 1) = true) in closedIndices.
    exact ((proj1 (@List.forallb_forall term (closedn (S #|id.(ind_indices)|))
      (to_extended_list_k id.(ind_indices) 1))) closedIndices t atT). }
  change (subst0 σ (lift n #|ind_predicate_context ind md id|
    (indexed_field_type_observer ind md id ctor field d u
      (to_extended_list_k id.(ind_indices) 1) (tRel 0)
      (lift0 #|ind_predicate_context ind md id| fallback))) =
    indexed_field_type_observer ind md id ctor field d u actualIndices c (lift0 n fallback)).
  rw ind_predicate_context_length
    (indexed_field_type_observer_lift n _ noParameters (proj2 declared) closedBody)
    (indexed_field_type_observer_subst σ 0 noParameters (proj2 declared) closedBody)
    liftIndices.
  assert (liftVariable : lift n (S #|id.(ind_indices)|) (tRel 0) = tRel 0) by reflexivity.
  rw liftVariable indicesEq scrutineeEq.
  rw -(permute_lift fallback n 0 (S #|id.(ind_indices)|) 0 ltac:(lia)).
  now rw (simpl_subst_k σ _ 0 (S #|id.(ind_indices)|) count).
Qed.

Lemma indexed_field_value_motive_application
    {Γ Θ ind ctor md id cd field d u indices fallback c} :
  let sf := d.(decl_sort)@[u] in
  let p := indexed_field_value_predicate ind md id ctor field d u indices fallback in
  let Π := case_predicate_context ind md id p in
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super sf) ->
  typing Σ Γ fallback (tSort sf) -> wf_local Σ (Γ ,,, Θ) ->
  ctx_inst (typing Σ) (Γ ,,, Θ) (indices ++ [c]) (List.rev Π) ->
  cumulSpec0 typing Σ (Γ ,,, Θ) Conv
    (mkApps (lift0 #|Θ| (case_motive Π p))
      (app_spine (lift_context #|Θ| 0 Π) (Sort.super sf) (tSort sf) (indices ++ [c])))
    (indexed_field_type_observer ind md id ctor field d u indices c (lift0 #|Θ| fallback))
    (tSort sf).
Proof.
  intros sf p Π declared selected consistent noParameters indexAssumptions fields finite noEta
    allowed typedFallback wfExtended walk.
  assert (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ind md id))
    by reflexivity.
  assert (contextEq : Π = inst_case_context [] u (ind_predicate_context ind md id)).
  { exact (case_predicate_context_eq cache). }
  assert (wfPredicateGlobal : wf_local Σ Π).
  { rw -(app_context_nil_l Π) contextEq.
    exact (declared_observer_predicate_context_no_parameters localenv_nil
      (proj1 declared) consistent noParameters indexAssumptions). }
  assert (predicateLift : lift_context #|Θ| 0 Π = Π).
  { exact (closed_ctx_lift _ _ _ (closed_wf_local wfΣ wfPredicateGlobal)). }
  pose proof (indexed_field_value_motive_typing (indices := indices) declared selected consistent
    noParameters indexAssumptions fields finite noEta allowed typedFallback) as motive.
  pose proof (weakening_typing (Γ' := Π) wfExtended motive) as liftedMotive.
  rw predicateLift in liftedMotive.
  assert (lengthPredicate : #|Π| = #|ind_predicate_context ind md id|).
  { rw contextEq /inst_case_context subst_context_length subst_instance_length. reflexivity. }
  rw lengthPredicate in liftedMotive.
  assert (sortedSort : typing Σ (Γ ,,, Θ ,,, Π) (tSort sf) (tSort (Sort.super sf))).
  { exact (type_Sort Σ _ sf (typing_wf_local liftedMotive) (typing_wf_sort wfΣ motive)). }
  destruct (annotated_beta_telescope walk liftedMotive sortedSort) as [τ [made beta]].
  pose proof (make_context_subst_spec (List.rev Π) (indices ++ [c]) τ made) as substituted.
  rw List.rev_involutive in substituted.
  pose proof (declared_observer_field_type_closed declared selected consistent noParameters)
    as closedBody.
  rw (indexed_field_value_motive_subst #|Θ| declared consistent noParameters closedBody substituted)
    in beta.
  rw predicateLift.
  assert (motiveLift : lift0 #|Θ| (case_motive Π p) =
    it_mkLambda_or_LetIn Π (tSort sf) (Sort.super sf)
      (lift #|Θ| #|ind_predicate_context ind md id| p.(preturn))).
  { unfold case_motive. rw lift_it_mkLambda_or_LetIn predicateLift.
    cbn -[Π lift]. rw lengthPredicate Nat.add_0_r. reflexivity. }
  now rw motiveLift.
Qed.

(** Applying the dependent observer motive computes its nested type match.
    This is the conversion used by both the branch and result certificates. *)
Lemma unindexed_field_value_motive_application
    {Γ Θ ind ctor md id cd field d u fallback c} :
  let sf := d.(decl_sort)@[u] in
  let p := unindexed_field_value_predicate ind md id ctor field d u fallback in
  let Π := case_predicate_context ind md id p in
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super sf) ->
  typing Σ Γ fallback (tSort sf) -> wf_local Σ (Γ ,,, Θ) ->
  ctx_inst (typing Σ) (Γ ,,, Θ) [c] (List.rev Π) ->
  cumulSpec0 typing Σ (Γ ,,, Θ) Conv
    (mkApps (lift0 #|Θ| (case_motive Π p))
      (app_spine (lift_context #|Θ| 0 Π) (Sort.super sf) (tSort sf) [c]))
    (unindexed_field_type_observer ind md id ctor field d u c (lift0 #|Θ| fallback))
    (tSort sf).
Proof.
  intros sf p Π declared selected consistent noParameters noIndices fields finite noEta
    allowed typedFallback wfExtended walk.
  assert (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ind md id))
    by reflexivity.
  assert (contextEq : Π = inst_case_context [] u (ind_predicate_context ind md id)).
  { exact (case_predicate_context_eq cache). }
  assert (wfPredicateGlobal : wf_local Σ Π).
  { rw -(app_context_nil_l Π) contextEq.
    eapply declared_observer_predicate_context_no_parameters;
      [constructor|exact (proj1 declared)|exact consistent|exact noParameters|].
    rw noIndices. constructor. }
  assert (predicateLift : lift_context #|Θ| 0 Π = Π).
  { exact (closed_ctx_lift _ _ _ (closed_wf_local wfΣ wfPredicateGlobal)). }
  assert (predicateOne : Π =
    [vass {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
      id.(ind_sort)@[u] (tInd ind u [])]).
  { change (case_predicate_context ind md id
      (unindexed_observer_predicate ind md id u p.(preturn) sf) =
      [vass {| binder_name := nNamed id.(ind_name); binder_relevance := id.(ind_relevance) |}
        id.(ind_sort)@[u] (tInd ind u [])]).
    exact (unindexed_observer_predicate_context (proj1 declared) consistent noParameters noIndices). }
  pose proof (unindexed_field_value_motive_typing declared selected consistent
    noParameters noIndices fields finite noEta allowed typedFallback) as motive.
  pose proof (weakening_typing (Γ' := Π) wfExtended motive) as liftedMotive.
  rw predicateLift in liftedMotive.
  assert (lengthOne : #|Π| = 1) by (rw predicateOne; reflexivity).
  rw lengthOne in liftedMotive.
  assert (sortedSort : typing Σ (Γ ,,, Θ ,,, Π) (tSort sf) (tSort (Sort.super sf))).
  { exact (type_Sort Σ _ sf (typing_wf_local liftedMotive) (typing_wf_sort wfΣ motive)). }
  destruct (annotated_beta_telescope walk liftedMotive sortedSort) as [τ [made beta]].
  assert (substitution : τ = [c]).
  { rw predicateOne in made. cbn in made. now injection made. }
  subst τ.
  pose proof (declared_observer_field_type_closed declared selected consistent noParameters)
    as closedBody.
  rw (unindexed_field_value_motive_subst #|Θ| c noParameters noIndices
    (proj2 declared) closedBody) in beta.
  change (cumulSpec0 typing Σ (Γ ,,, Θ) Conv
    (mkApps (it_mkLambda_or_LetIn Π (tSort sf) (Sort.super sf)
      (lift #|Θ| 1 p.(preturn))) (app_spine Π (Sort.super sf) (tSort sf) [c]))
    (unindexed_field_type_observer ind md id ctor field d u c (lift0 #|Θ| fallback))
    (tSort sf)) in beta.
  rw predicateLift.
  assert (motiveLift : lift0 #|Θ| (case_motive Π p) =
    it_mkLambda_or_LetIn Π (tSort sf) (Sort.super sf) (lift #|Θ| 1 p.(preturn))).
  { unfold case_motive. rw lift_it_mkLambda_or_LetIn predicateLift.
    cbn -[Π lift]. rw lengthOne Nat.add_0_r. reflexivity. }
  now rw motiveLift.
Qed.

(** Constant observers with explicit parameter and index spines. *)
Theorem parameterized_case_observer_typing_with_lets
    {Γ ind md id u c pars indices X sx} (values : nat -> term) :
  let p := parameterized_observer_predicate ind md id u pars indices X sx in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx) in
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u (pars ++ indices)) -> typing Σ Γ X (tSort sx) ->
  (forall i, typing Σ Γ (values i) X) ->
  typing Σ Γ (tCase ci p c (unindexed_observer_branches ind md id values)) X.
Proof.
  intros p ci declared consistent parameterCount finite noEta allowed typedC typedX typedValues.
  pose proof (declared_observer_inductive_walk declared typedC) as walk.
  unfold ind_telescope in walk. rw subst_instance_app_ctx /app_context rev_app_distr in walk.
  destruct (ctx_inst_app_inv walk) as [parameterWalk indexWalk].
  clear indexWalk.
  rw context_assumptions_rev context_assumptions_subst_instance
    (onNpars (on_declared_inductive declared).1)
    (firstn_app_left _ pars indices (eq_sym parameterCount)) in parameterWalk.
  eapply (parameterized_case_observer_typing_from_bodies_with_lets
    (fun k cd => lift0 #|cstr_branch_context ind md cd| (values k)));
    [exact declared|exact consistent|exact parameterCount
    |exact finite|exact noEta|exact allowed
    |exact typedC|exact typedX|].
  intros k cd selected.
  pose proof (declared_observer_constructor_with_lets (ind := ind) (k := k)
    (typing_wf_local typedC) (conj declared selected) consistent parameterWalk) as typedConstructor.
  pose proof (weakening Σ Γ (inst_case_context pars u (cstr_branch_context ind md cd))
    _ _ wfΣ (typing_wf_local typedConstructor) (typedValues k)) as valueLift.
  rw inst_case_context_length in valueLift.
  now rw cstr_branch_context_length in valueLift |- *.
Qed.

Theorem parameterized_case_observer_typing_parameter_lets
    {Γ ind md id u c pars indices X sx} (values : nat -> term) :
  let p := parameterized_observer_predicate ind md id u pars indices X sx in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx) in
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) ->
  assumption_context id.(ind_indices) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd -> assumption_context cd.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u (pars ++ indices)) -> typing Σ Γ X (tSort sx) ->
  (forall i, typing Σ Γ (values i) X) ->
  typing Σ Γ (tCase ci p c (unindexed_observer_branches ind md id values)) X.
Proof.
  intros p ci declared consistent parameterCount _ _ finite noEta allowed
    typedC typedX typedValues.
  exact (parameterized_case_observer_typing_with_lets values declared consistent
    parameterCount finite noEta allowed typedC typedX typedValues).
Qed.

Theorem parameterized_case_observer_typing
    {Γ ind md id u c pars indices X sx} (values : nat -> term) :
  let p := parameterized_observer_predicate ind md id u pars indices X sx in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx) in
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) -> assumption_context md.(ind_params) ->
  assumption_context id.(ind_indices) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd -> assumption_context cd.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u (pars ++ indices)) -> typing Σ Γ X (tSort sx) ->
  (forall i, typing Σ Γ (values i) X) ->
  typing Σ Γ (tCase ci p c (unindexed_observer_branches ind md id values)) X.
Proof.
  intros p ci declared consistent parameterCount parameterAssumptions indexAssumptions
    fields finite noEta allowed typedC typedX typedValues.
  exact (parameterized_case_observer_typing_parameter_lets values declared consistent
    parameterCount indexAssumptions fields finite noEta allowed typedC typedX typedValues).
Qed.

Theorem indexed_case_observer_typing
    {Γ ind md id u c indices X sx} (values : nat -> term) :
  let p := indexed_observer_predicate ind md id u indices X sx in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx) in
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd -> assumption_context cd.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u indices) -> typing Σ Γ X (tSort sx) ->
  (forall i, typing Σ Γ (values i) X) ->
  typing Σ Γ (tCase ci p c (unindexed_observer_branches ind md id values)) X.
Proof.
  intros p ci declared consistent noParameters indexAssumptions fields finite noEta
    allowed typedC typedX typedValues.
  eapply (indexed_case_observer_typing_from_bodies
    (fun k cd => lift0 #|cstr_branch_context ind md cd| (values k)));
    [exact declared|exact consistent|exact noParameters|exact indexAssumptions
    |exact fields|exact finite|exact noEta|exact allowed|exact typedC|exact typedX|].
  intros k cd selected.
  rw /cstr_branch_context noParameters observer_expand_lets_nil.
  pose proof (declared_observer_constructor_variables (typing_wf_local typedC)
    (conj declared selected) consistent noParameters (fields k cd selected)) as typedConstructor.
  pose proof (weakening Σ Γ cd.(cstr_args)@[u] _ _ wfΣ
    (typing_wf_local typedConstructor) (typedValues k)) as valueLift.
  now rw subst_instance_length in valueLift.
Qed.

Theorem unindexed_case_observer_typing
    {Γ ind md id u c X sx} (values : nat -> term) :
  let p := unindexed_observer_predicate ind md id u X sx in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx) in
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd -> assumption_context cd.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u []) -> typing Σ Γ X (tSort sx) ->
  (forall i, typing Σ Γ (values i) X) ->
  typing Σ Γ (tCase ci p c (unindexed_observer_branches ind md id values)) X.
Proof.
  intros p ci declared consistent noParameters noIndices fields finite noEta
    allowed typedC typedX typedValues.
  eapply (unindexed_case_observer_typing_from_bodies
    (fun k cd => lift0 #|cstr_branch_context ind md cd| (values k)));
    [exact declared|exact consistent|exact noParameters|exact noIndices
    |exact fields|exact finite|exact noEta|exact allowed|exact typedC|exact typedX|].
  intros k cd selected.
  rw /cstr_branch_context noParameters observer_expand_lets_nil.
  pose proof (declared_observer_constructor_variables (typing_wf_local typedC)
    (conj declared selected) consistent noParameters (fields k cd selected)) as typedConstructor.
  pose proof (weakening Σ Γ cd.(cstr_args)@[u] _ _ wfΣ
    (typing_wf_local typedConstructor) (typedValues k)) as valueLift.
  now rw subst_instance_length in valueLift.
Qed.

(** A declaration-only observer for nullary families. No typing of an
    existing case is needed to construct its predicate or branches. *)
Theorem nullary_case_observer_typing
    {Γ ind md id u c X sx} (values : nat -> term) :
  let p := unindexed_observer_predicate ind md id u X sx in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sx) in
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k cd, nth_error id.(ind_ctors) k = Some cd -> cd.(cstr_args) = []) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ c (tInd ind u []) -> typing Σ Γ X (tSort sx) ->
  (forall i, typing Σ Γ (values i) X) ->
  typing Σ Γ (tCase ci p c (nullary_observer_branches id values)) X.
Proof.
  intros p ci declared consistent noParameters noIndices noFields finite noEta
    allowed typedC typedX typedValues.
  assert (branchesEqual : unindexed_observer_branches ind md id values =
      nullary_observer_branches id values).
  { unfold unindexed_observer_branches, nullary_observer_branches.
    apply All2_eq. eapply (All2i_All2
      (P := fun (_ : nat) (br br' : branch term) => br = br') 0 _ _).
    - apply All2i_mapi.
      eapply All2i_impl; [exact (All2i_nth_hyp _ _ _ (observer_All2i_identity id.(ind_ctors) 0))|].
      intros k cd cd' [selected same]. subst cd'.
      rw /cstr_branch_context noParameters (noFields k cd selected).
      cbn. now rw lift0_id.
    - intros k br br' same. exact same. }
  rw -branchesEqual.
  eapply unindexed_case_observer_typing;
    [exact declared|exact consistent|exact noParameters|exact noIndices
    | |exact finite|exact noEta|exact allowed|exact typedC|exact typedX|exact typedValues].
  intros k cd selected. rw (noFields k cd selected). constructor.
Qed.

Lemma constructor_case_branch_data {Γ ci p k u args brs T} :
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  ∑ br, nth_error brs k = Some br ×
    (#|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat).
Proof.
  intro typed.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed)
    as (ps & md & id & declared & motive & scrutinee & side & branches).
  destruct (inversion_tConstruct_decl scrutinee)
    as (md0 & id0 & cd & declaredCtor & consistent).
  assert (md0 = md /\ id0 = id) as [-> ->].
  { pose proof (proj1 declaredCtor) as dg. pose proof declared as dg'.
    unshelve eapply declared_inductive_to_gen in dg; tea.
    unshelve eapply declared_inductive_to_gen in dg'; tea.
    destruct (declared_inductive_inj dg dg') as [sameMd sameId]. now split. }
  destruct branches as [wellformed paired].
  destruct (All2i_nth_error_l _ _ _ k cd 0 paired (proj2 declaredCtor))
    as (br & selected & alpha & wfBranch & body & sorted).
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declaredCtor scrutinee) as walk.
  pose proof (ctx_inst_length walk) as arity.
  rw context_assumptions_rev /cstr_telescope context_assumptions_app
    !context_assumptions_subst_instance in arity.
  pose proof (eq_context_upto_names_context_assumptions _ _ alpha) as assumptions.
  unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx in assumptions.
  rw context_assumptions_subst_context context_assumptions_lift_context in assumptions.
  rw (onNpars (on_declared_inductive declared).1) in arity.
  destruct side as [parameters _ _ _ _ _ _ _ _ _ _ _].
  exists br. split; [exact selected|]. lia.
Qed.

(** The type observer computes to the actual dependent field type. The
    substitution uses the complete constructor spine, so dependencies on
    preceding fields are preserved. *)
(** Iota exposes the complete field spine to the shared handler. *)
Lemma constructor_spine_observer_branch_iota_parameter_lets
    {ind md id cd ctor u pars indices handler args} :
  assumption_context cd.(cstr_args) ->
  #|List.skipn md.(ind_npars) args| = #|cd.(cstr_args)| ->
  let Δ := inst_case_context pars u (cstr_branch_context ind md cd) in
  let p := parameterized_observer_predicate ind md id u pars indices
    (tSort observer_tag_sort) (Sort.super observer_tag_sort) in
  iota_red md.(ind_npars) p args
    (mk_branch (cstr_branch_context ind md cd)
      (constructor_spine_observer_body ctor Δ handler ctor cd)) =
    mkApps handler (app_spine Δ (Sort.super observer_tag_sort) (tSort observer_tag_sort)
      (List.skipn md.(ind_npars) args)).
Proof.
  intros fields count Δ p.
  assert (assumptions : assumption_context Δ).
  { unfold Δ, inst_case_context, cstr_branch_context.
    apply assumption_context_subst_ctx. apply observer_assumption_context_instance.
    now apply observer_assumption_context_expand_lets. }
  assert (vars : to_extended_list Δ = to_extended_list cd.(cstr_args)).
  { unfold Δ, inst_case_context, cstr_branch_context, to_extended_list.
    rw to_extended_list_k_subst.
    change (to_extended_list (expand_lets_ctx md.(ind_params) cd.(cstr_args))@[u] =
      to_extended_list cd.(cstr_args)).
    now rw to_extended_list_subst_instance observer_expand_lets_context_variables. }
  assert (arity : context_assumptions Δ = #|List.skipn md.(ind_npars) args|).
  { rw (observer_assumption_context_length _ assumptions).
    unfold Δ. rw inst_case_context_length cstr_branch_context_length.
    symmetry. exact count. }
  rw (observer_assumption_context_length _ assumptions) in arity.
  pose proof (context_subst_subst_to_extended_list_k
    (context_subst_assumption_context _ _ assumptions arity)) as variables.
  fold (to_extended_list Δ) in variables. rw vars in variables.
  unfold iota_red, constructor_spine_observer_body.
  rw Nat.eqb_refl.
  change (subst0 (List.rev (List.skipn md.(ind_npars) args))
    (expand_lets Δ
      (mkApps (lift0 #|cd.(cstr_args)| handler)
        (app_spine (lift_context #|cd.(cstr_args)| 0 Δ) (Sort.super observer_tag_sort) (tSort observer_tag_sort)
          (to_extended_list cd.(cstr_args))))) =
    mkApps handler (app_spine Δ (Sort.super observer_tag_sort) (tSort observer_tag_sort)
      (List.skipn md.(ind_npars) args))).
  rw (expand_lets_assumption_context _ _ assumptions) subst_mkApps_app_spine.
  assert (len : #|cd.(cstr_args)| = #|List.rev (List.skipn md.(ind_npars) args)|).
  { rw List.length_rev. symmetry. exact count. }
  rw (simpl_subst_k _ handler 0 _ len)
    (subst_context_lift_cancel _ 0 _ Δ len) variables.
  reflexivity.
Qed.

(** Iota substitutes both argument variables and the expanded definition
    bodies. Only assumptions consume constructor arguments. *)
Lemma constant_spine_observer_branch_iota_with_lets
    {ind md id cd ctor u pars indices X sx handler fallback args} :
  #|List.skipn md.(ind_npars) args| = context_assumptions cd.(cstr_args) ->
  let Δ := inst_case_context pars u (cstr_branch_context ind md cd) in
  let p := parameterized_observer_predicate ind md id u pars indices
    X sx in
  iota_red md.(ind_npars) p args
    (mk_branch (cstr_branch_context ind md cd)
      (constant_spine_observer_body ctor Δ X sx handler fallback ctor cd)) =
    mkApps handler (app_spine Δ sx (lift0 #|Δ| X)
      (List.skipn md.(ind_npars) args)).
Proof.
  intros count Δ p.
  assert (vars : to_extended_list Δ = to_extended_list cd.(cstr_args)).
  { unfold Δ, inst_case_context, cstr_branch_context, to_extended_list.
    rw to_extended_list_k_subst.
    change (to_extended_list (expand_lets_ctx md.(ind_params) cd.(cstr_args))@[u] =
      to_extended_list cd.(cstr_args)).
    now rw to_extended_list_subst_instance observer_expand_lets_context_variables. }
  assert (arity : context_assumptions Δ = #|List.skipn md.(ind_npars) args|).
  { unfold Δ, inst_case_context, cstr_branch_context.
    rw context_assumptions_subst_context context_assumptions_subst_instance
      context_assumptions_expand_lets_ctx. symmetry. exact count. }
  pose proof (mk_ctx_subst_spec arity) as substitution.
  pose proof (context_subst_subst_to_extended_list_k substitution) as variables.
  fold (to_extended_list Δ) in variables. rw vars in variables.
  unfold iota_red, constant_spine_observer_body.
  rw Nat.eqb_refl.
  change (subst0 (List.rev (List.skipn md.(ind_npars) args))
    (expand_lets Δ
      (mkApps (lift0 #|cd.(cstr_args)| handler)
        (app_spine (lift_context #|cd.(cstr_args)| 0 Δ) sx (lift0 #|Δ| (lift0 #|cd.(cstr_args)| X))
          (to_extended_list cd.(cstr_args))))) =
    mkApps handler (app_spine Δ sx (lift0 #|Δ| X)
      (List.skipn md.(ind_npars) args))).
  rw -(context_subst_subst_expand_lets _ _ _ _ 0 substitution) subst_mkApps_app_spine.
  assert (len : #|cd.(cstr_args)| = #|mk_ctx_subst Δ (List.skipn md.(ind_npars) args)|).
  { rw -(context_subst_length substitution). unfold Δ.
    rw inst_case_context_length cstr_branch_context_length. reflexivity. }
  rw (simpl_subst_k _ handler 0 _ len)
    (subst_context_lift_cancel _ 0 _ Δ len) variables.
  rw lift_context_length.
  assert (codomainLift : lift0 #|Δ| (lift0 #|cd.(cstr_args)| X) =
    lift #|cd.(cstr_args)| #|Δ| (lift0 #|Δ| X)).
  { rw !simpl_lift; try lia. f_equal. lia. }
  rw codomainLift (simpl_subst_k _ (lift0 #|Δ| X) #|Δ| _ len).
  reflexivity.
Qed.

Lemma constant_spine_observer_branch_iota_parameter_lets
    {ind md id cd ctor u pars indices X sx handler fallback args} :
  assumption_context cd.(cstr_args) ->
  #|List.skipn md.(ind_npars) args| = #|cd.(cstr_args)| ->
  let Δ := inst_case_context pars u (cstr_branch_context ind md cd) in
  let p := parameterized_observer_predicate ind md id u pars indices
    X sx in
  iota_red md.(ind_npars) p args
    (mk_branch (cstr_branch_context ind md cd)
      (constant_spine_observer_body ctor Δ X sx handler fallback ctor cd)) =
    mkApps handler (app_spine Δ sx (lift0 #|Δ| X)
      (List.skipn md.(ind_npars) args)).
Proof.
  intros fields count Δ p.
  apply constant_spine_observer_branch_iota_with_lets.
  now rw (observer_assumption_context_length _ fields).
Qed.

Lemma constructor_spine_observer_branch_iota
    {ind md id cd ctor u pars indices handler args} :
  assumption_context md.(ind_params) -> assumption_context cd.(cstr_args) ->
  #|List.skipn md.(ind_npars) args| = #|cd.(cstr_args)| ->
  let Δ := inst_case_context pars u (cstr_branch_context ind md cd) in
  let p := parameterized_observer_predicate ind md id u pars indices
    (tSort observer_tag_sort) (Sort.super observer_tag_sort) in
  iota_red md.(ind_npars) p args
    (mk_branch (cstr_branch_context ind md cd)
      (constructor_spine_observer_body ctor Δ handler ctor cd)) =
    mkApps handler (app_spine Δ (Sort.super observer_tag_sort) (tSort observer_tag_sort)
      (List.skipn md.(ind_npars) args)).
Proof.
  intros parameters fields count Δ p.
  exact (constructor_spine_observer_branch_iota_parameter_lets fields count).
Qed.

Lemma parameterized_field_type_branch_iota
    {ind md id cd ctor field d u pars indices fallback args sf} :
  assumption_context md.(ind_params) -> assumption_context cd.(cstr_args) ->
  let p := parameterized_observer_predicate ind md id u pars indices (tSort sf) (Sort.super sf) in
  iota_red md.(ind_npars) p args
    (mk_branch (cstr_branch_context ind md cd)
      (parameterized_field_type_body ctor field d u pars fallback ctor cd)) =
    subst0 (List.rev (List.skipn md.(ind_npars) args))
      (subst (List.rev pars) #|cd.(cstr_args)| (lift0 (S field) d.(decl_type)@[u])).
Proof.
  intros parameters fields p.
  unfold iota_red, parameterized_field_type_body.
  rw Nat.eqb_refl /cstr_branch_context (expand_lets_ctx_assumption_context _ _ parameters).
  cbn -[expand_lets subst subst_instance lift].
  unfold inst_case_branch_context, inst_case_context.
  cbn -[expand_lets subst subst_instance lift].
  rw (expand_lets_assumption_context _ _
    (assumption_context_subst_ctx _ _ _ (observer_assumption_context_instance u _ fields))).
  reflexivity.
Qed.

Lemma indexed_field_type_branch_iota
    {ind md id cd ctor field d u indices fallback args sf} :
  md.(ind_params) = [] -> assumption_context cd.(cstr_args) ->
  let p := indexed_observer_predicate ind md id u indices (tSort sf) (Sort.super sf) in
  iota_red 0 p args
    (mk_branch (cstr_branch_context ind md cd)
      (unindexed_field_type_body ctor field d u fallback ctor cd)) =
    subst0 (List.rev args) (lift0 (S field) (d.(decl_type)@[u])).
Proof.
  intros noParameters assumptions p.
  unfold iota_red, unindexed_field_type_body.
  rw Nat.eqb_refl /cstr_branch_context noParameters observer_expand_lets_nil.
  cbn -[expand_lets subst subst_instance lift].
  unfold inst_case_branch_context, inst_case_context.
  cbn -[expand_lets subst subst_instance lift].
  rw subst0_context.
  rw (expand_lets_assumption_context _ _
    (observer_assumption_context_instance u _ assumptions)).
  reflexivity.
Qed.

Lemma unindexed_field_type_branch_iota
    {ind md id cd ctor field d u fallback args sf} :
  md.(ind_params) = [] -> assumption_context cd.(cstr_args) ->
  let p := unindexed_observer_predicate ind md id u (tSort sf) (Sort.super sf) in
  iota_red 0 p args
    (mk_branch (cstr_branch_context ind md cd)
      (unindexed_field_type_body ctor field d u fallback ctor cd)) =
    subst0 (List.rev args) (lift0 (S field) (d.(decl_type)@[u])).
Proof.
  intros noParameters assumptions p.
  unfold iota_red, unindexed_field_type_body.
  rw Nat.eqb_refl /cstr_branch_context noParameters observer_expand_lets_nil.
  cbn -[expand_lets subst subst_instance lift].
  unfold inst_case_branch_context, inst_case_context.
  cbn -[expand_lets subst subst_instance lift].
  rw subst0_context.
  rw (expand_lets_assumption_context _ _
    (observer_assumption_context_instance u _ assumptions)).
  reflexivity.
Qed.

Lemma parameterized_field_type_observer_reduction (injective : Property1 Σ)
    {Γ ind ctor md id cd field d u pars indices args fallback} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|pars| = md.(ind_npars) -> assumption_context md.(ind_params) ->
  assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ (tConstruct ind ctor u args) (tInd ind u (pars ++ indices)) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  cumulSpec0 typing Σ Γ Conv
    (parameterized_field_type_observer ind md id ctor field d u pars indices
      (tConstruct ind ctor u args) fallback)
    (subst0 (List.rev (List.skipn md.(ind_npars) args))
      (subst (List.rev pars) #|cd.(cstr_args)| (lift0 (S field) d.(decl_type)@[u])))
    (tSort d.(decl_sort)@[u]).
Proof.
  intros declared selected relevant consistent parameterCount parameterAssumptions indicesAssumptions fields finite noEta
    allowed typedConstructor typedFallback.
  pose proof (parameterized_field_type_observer_typing declared selected consistent
    parameterCount parameterAssumptions indicesAssumptions fields finite noEta allowed typedConstructor typedFallback)
    as observed.
  set (sf := d.(decl_sort)@[u]) in *.
  set (p := parameterized_observer_predicate ind md id u pars indices (tSort sf) (Sort.super sf)) in *.
  set (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super sf))) in *.
  set (brs := unindexed_observer_branches_from_bodies ind md id
    (parameterized_field_type_body ctor field d u pars fallback)) in *.
  set (br := mk_branch (cstr_branch_context ind md cd)
    (parameterized_field_type_body ctor field d u pars fallback ctor cd)).
  assert (atBranch : nth_error brs ctor = Some br).
  { unfold brs, br, unindexed_observer_branches_from_bodies.
    rw nth_error_mapi. exact (f_equal
      (option_map (fun cd => mk_branch (cstr_branch_context ind md cd)
        (parameterized_field_type_body ctor field d u pars fallback ctor cd)))
      (proj2 declared)). }
  change (typing Σ Γ (tCase ci p (tConstruct ind ctor u args) brs) (tSort sf)) in observed.
  destruct (constructor_case_branch_data observed) as (br0 & atBranch0 & arity).
  assert (br0 = br) by congruence. subst br0.
  pose proof (constructor_case_iota wfΣ injective (ci := ci)
    (proj1 declared) relevant atBranch arity observed) as reduced.
  change (cumulSpec0 typing Σ Γ Conv
    (parameterized_field_type_observer ind md id ctor field d u pars indices
      (tConstruct ind ctor u args) fallback)
    (iota_red md.(ind_npars) p args br) (tSort sf)) in reduced.
  unfold br in reduced.
  now rw (parameterized_field_type_branch_iota parameterAssumptions (fields ctor cd (proj2 declared)))
    in reduced.
Qed.

Lemma indexed_field_type_observer_reduction (injective : Property1 Σ)
    {Γ ind ctor md id cd field d u indices args fallback} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ (tConstruct ind ctor u args) (tInd ind u indices) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  cumulSpec0 typing Σ Γ Conv
    (indexed_field_type_observer ind md id ctor field d u indices
      (tConstruct ind ctor u args) fallback)
    (subst0 (List.rev args) (lift0 (S field) (d.(decl_type)@[u])))
    (tSort d.(decl_sort)@[u]).
Proof.
  intros declared selected relevant consistent noParameters indicesAssumptions fields finite noEta
    allowed typedConstructor typedFallback.
  pose proof (indexed_field_type_observer_typing declared selected consistent
    noParameters indicesAssumptions fields finite noEta allowed typedConstructor typedFallback)
    as observed.
  set (sf := d.(decl_sort)@[u]) in *.
  set (p := indexed_observer_predicate ind md id u indices (tSort sf) (Sort.super sf)) in *.
  set (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super sf))) in *.
  set (brs := unindexed_observer_branches_from_bodies ind md id
    (unindexed_field_type_body ctor field d u fallback)) in *.
  set (br := mk_branch (cstr_branch_context ind md cd)
    (unindexed_field_type_body ctor field d u fallback ctor cd)).
  assert (atBranch : nth_error brs ctor = Some br).
  { unfold brs, br, unindexed_observer_branches_from_bodies.
    rw nth_error_mapi. exact (f_equal
      (option_map (fun cd => mk_branch (cstr_branch_context ind md cd)
        (unindexed_field_type_body ctor field d u fallback ctor cd)))
      (proj2 declared)). }
  destruct (constructor_case_branch_data observed) as (br0 & atBranch0 & arity).
  assert (br0 = br) by congruence. subst br0.
  pose proof (constructor_case_iota wfΣ injective (ci := ci)
    (proj1 declared) relevant atBranch arity observed) as reduced.
  assert (noParametersCount : md.(ind_npars) = 0).
  { rw -(onNpars (on_declared_inductive (proj1 declared)).1) noParameters.
    reflexivity. }
  change (cumulSpec0 typing Σ Γ Conv
    (indexed_field_type_observer ind md id ctor field d u indices
      (tConstruct ind ctor u args) fallback)
    (iota_red md.(ind_npars) p args br) (tSort sf)) in reduced.
  rw noParametersCount in reduced. unfold br in reduced.
  now rw (indexed_field_type_branch_iota noParameters (fields ctor cd (proj2 declared)))
    in reduced.
Qed.

Lemma indexed_field_type_observer_other_reduction (injective : Property1 Σ)
    {Γ ind ctor md id cd field d k branchDecl u indices args fallback} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  nth_error id.(ind_ctors) k = Some branchDecl -> k <> ctor ->
  id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ (tConstruct ind k u args) (tInd ind u indices) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  cumulSpec0 typing Σ Γ Conv
    (indexed_field_type_observer ind md id ctor field d u indices
      (tConstruct ind k u args) fallback) fallback (tSort d.(decl_sort)@[u]).
Proof.
  intros declared selected atConstructor different relevant consistent noParameters indicesAssumptions
    fields finite noEta allowed typedConstructor typedFallback.
  pose proof (indexed_field_type_observer_typing declared selected consistent
    noParameters indicesAssumptions fields finite noEta allowed typedConstructor typedFallback)
    as observed.
  set (sf := d.(decl_sort)@[u]) in *.
  set (p := indexed_observer_predicate ind md id u indices (tSort sf) (Sort.super sf)) in *.
  set (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super sf))) in *.
  set (brs := unindexed_observer_branches_from_bodies ind md id
    (unindexed_field_type_body ctor field d u fallback)) in *.
  set (br := mk_branch (cstr_branch_context ind md branchDecl)
    (unindexed_field_type_body ctor field d u fallback k branchDecl)).
  assert (atBranch : nth_error brs k = Some br).
  { unfold brs, br, unindexed_observer_branches_from_bodies.
    now rw nth_error_mapi atConstructor. }
  destruct (constructor_case_branch_data observed) as (br0 & atBranch0 & arity).
  assert (br0 = br) by congruence. subst br0.
  pose proof (constructor_case_iota wfΣ injective (ci := ci)
    (proj1 declared) relevant atBranch arity observed) as reduced.
  assert (differentb : Nat.eqb k ctor = false) by (apply Nat.eqb_neq; exact different).
  assert (branchEq : br = constant_observer_branch
      (mk_branch (cstr_branch_context ind md branchDecl) (tRel 0)) fallback).
  { unfold br, unindexed_field_type_body, constant_observer_branch.
    rw differentb /cstr_branch_context noParameters observer_expand_lets_nil. reflexivity. }
  rw branchEq in arity reduced.
  now rw (constant_observer_branch_iota _ _ _ _ _ arity) in reduced.
Qed.

Lemma unindexed_field_type_observer_reduction (injective : Property1 Σ)
    {Γ ind ctor md id cd field d u args fallback} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ (tConstruct ind ctor u args) (tInd ind u []) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  cumulSpec0 typing Σ Γ Conv
    (unindexed_field_type_observer ind md id ctor field d u
      (tConstruct ind ctor u args) fallback)
    (subst0 (List.rev args) (lift0 (S field) (d.(decl_type)@[u])))
    (tSort d.(decl_sort)@[u]).
Proof.
  intros declared selected relevant consistent noParameters noIndices fields finite noEta
    allowed typedConstructor typedFallback.
  exact (indexed_field_type_observer_reduction injective declared selected relevant consistent
    noParameters ltac:(rw noIndices; constructor) fields finite noEta allowed typedConstructor typedFallback).
Qed.

Lemma unindexed_field_type_observer_other_reduction (injective : Property1 Σ)
    {Γ ind ctor md id cd field d k branchDecl u args fallback} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  nth_error id.(ind_ctors) k = Some branchDecl -> k <> ctor ->
  id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ (tConstruct ind k u args) (tInd ind u []) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  cumulSpec0 typing Σ Γ Conv
    (unindexed_field_type_observer ind md id ctor field d u
      (tConstruct ind k u args) fallback) fallback (tSort d.(decl_sort)@[u]).
Proof.
  intros declared selected atConstructor different relevant consistent noParameters noIndices
    fields finite noEta allowed typedConstructor typedFallback.
  exact (indexed_field_type_observer_other_reduction injective declared selected atConstructor
    different relevant consistent noParameters ltac:(rw noIndices; constructor) fields
    finite noEta allowed typedConstructor typedFallback).
Qed.

(** In its own constructor branch the dependent motive computes to the
    declared local field type. This certifies the selected field as a value
    of the motive, even when its type mentions preceding fields. *)
Theorem indexed_field_value_selected_branch (injective : Property1 Σ)
    {Γ ind ctor md id cd field d u fallback} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  typing Σ (Γ ,,, cd.(cstr_args)@[u]) (tRel field)
    (indexed_field_type_observer ind md id ctor field d u cd.(cstr_indices)@[u]
      (tConstruct ind ctor u (to_extended_list cd.(cstr_args)))
      (lift0 #|cd.(cstr_args)| fallback)).
Proof.
  intros declared selected relevant consistent noParameters indexAssumptions fields finite noEta
    allowed typedFallback.
  pose proof (fields ctor cd (proj2 declared)) as assumptions.
  pose proof (declared_observer_constructor_indices (typing_wf_local typedFallback)
    declared consistent noParameters assumptions) as typedConstructor.
  pose proof (typing_wf_local typedConstructor) as wfBranch.
  pose proof (weakening Σ Γ cd.(cstr_args)@[u] _ _ wfΣ wfBranch typedFallback)
    as liftedFallback.
  rw subst_instance_length in liftedFallback.
  pose proof (indexed_field_type_observer_reduction injective declared selected relevant
    consistent noParameters indexAssumptions fields finite noEta allowed typedConstructor liftedFallback)
    as reduced.
  rw (observer_variables_idsn _ assumptions) in reduced.
  pose proof (declared_observer_field_type_closed declared selected consistent noParameters)
    as closedFieldType.
  rw (observer_subst_idsn_closed _ _ closedFieldType) in reduced.
  assert (atFieldGlobal : nth_error cd.(cstr_args)@[u] field = Some (subst_instance u d)).
  { change (nth_error (map (subst_instance u) cd.(cstr_args)) field = Some (subst_instance u d)).
    now rw nth_error_map selected. }
  assert (atField : nth_error (Γ ,,, cd.(cstr_args)@[u]) field = Some (subst_instance u d)).
  { rw nth_error_app_lt; [rw subst_instance_length; exact (nth_error_Some_length selected)|].
    exact atFieldGlobal. }
  pose proof (type_Rel Σ (Γ ,,, cd.(cstr_args)@[u]) field (subst_instance u d)
    wfBranch atField) as typedField.
  destruct (cumul_typing wfΣ _ _ _ _ _ reduced) as [sortedMotive sortedFieldType].
  eapply type_Cumul; [exact typedField|exact sortedMotive|now apply cumul_Sym].
Qed.

Theorem indexed_field_value_other_branch (injective : Property1 Σ)
    {Γ ind ctor md id cd field d k branchDecl u fallback value} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  nth_error id.(ind_ctors) k = Some branchDecl -> k <> ctor ->
  id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) -> typing Σ Γ value fallback ->
  typing Σ (Γ ,,, branchDecl.(cstr_args)@[u]) (lift0 #|branchDecl.(cstr_args)| value)
    (indexed_field_type_observer ind md id ctor field d u branchDecl.(cstr_indices)@[u]
      (tConstruct ind k u (to_extended_list branchDecl.(cstr_args)))
      (lift0 #|branchDecl.(cstr_args)| fallback)).
Proof.
  intros declared selected atConstructor different relevant consistent noParameters indexAssumptions
    fields finite noEta allowed typedFallback typedValue.
  pose proof (declared_observer_constructor_indices (ind := ind) (ctor := k)
    (typing_wf_local typedFallback) (conj (proj1 declared) atConstructor) consistent
    noParameters (fields k branchDecl atConstructor)) as typedConstructor.
  pose proof (typing_wf_local typedConstructor) as wfBranch.
  pose proof (weakening Σ Γ branchDecl.(cstr_args)@[u] _ _ wfΣ wfBranch typedFallback)
    as liftedFallback.
  pose proof (weakening Σ Γ branchDecl.(cstr_args)@[u] _ _ wfΣ wfBranch typedValue)
    as liftedValue.
  rw subst_instance_length in liftedFallback liftedValue.
  pose proof (indexed_field_type_observer_other_reduction injective declared selected
    atConstructor different relevant consistent noParameters indexAssumptions fields finite noEta
    allowed typedConstructor liftedFallback) as reduced.
  destruct (cumul_typing wfΣ _ _ _ _ _ reduced) as [sortedMotive sortedFallback].
  eapply type_Cumul; [exact liftedValue|exact sortedMotive|now apply cumul_Sym].
Qed.

Theorem unindexed_field_value_selected_branch (injective : Property1 Σ)
    {Γ ind ctor md id cd field d u fallback} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  typing Σ (Γ ,,, cd.(cstr_args)@[u]) (tRel field)
    (unindexed_field_type_observer ind md id ctor field d u
      (tConstruct ind ctor u (to_extended_list cd.(cstr_args)))
      (lift0 #|cd.(cstr_args)| fallback)).
Proof.
  intros declared selected relevant consistent noParameters noIndices fields finite noEta
    allowed typedFallback.
  pose proof (fields ctor cd (proj2 declared)) as assumptions.
  pose proof (declared_observer_constructor_variables (typing_wf_local typedFallback)
    declared consistent noParameters assumptions) as typedConstructor.
  assert (emptyIndices : cd.(cstr_indices) = []).
  { pose proof (declared_constructor_indices_length declared) as count.
    rw noIndices in count. destruct cd.(cstr_indices); [reflexivity|discriminate]. }
  rw /cstr_node_type /cstr_node_indices noParameters emptyIndices
    to_extended_list_subst_instance in typedConstructor.
  pose proof (typing_wf_local typedConstructor) as wfBranch.
  pose proof (weakening Σ Γ cd.(cstr_args)@[u] _ _ wfΣ wfBranch typedFallback)
    as liftedFallback.
  rw subst_instance_length in liftedFallback.
  pose proof (unindexed_field_type_observer_reduction injective declared selected relevant
    consistent noParameters noIndices fields finite noEta allowed typedConstructor liftedFallback)
    as reduced.
  rw (observer_variables_idsn _ assumptions) in reduced.
  pose proof (declared_observer_field_type_closed declared selected consistent noParameters)
    as closedFieldType.
  rw (observer_subst_idsn_closed _ _ closedFieldType) in reduced.
  assert (atFieldGlobal : nth_error cd.(cstr_args)@[u] field = Some (subst_instance u d)).
  { change (nth_error (map (subst_instance u) cd.(cstr_args)) field = Some (subst_instance u d)).
    now rw nth_error_map selected. }
  assert (atField : nth_error (Γ ,,, cd.(cstr_args)@[u]) field = Some (subst_instance u d)).
  { rw nth_error_app_lt; [rw subst_instance_length; exact (nth_error_Some_length selected)|].
    exact atFieldGlobal. }
  pose proof (type_Rel Σ (Γ ,,, cd.(cstr_args)@[u]) field (subst_instance u d)
    wfBranch atField) as typedField.
  destruct (cumul_typing wfΣ _ _ _ _ _ reduced) as [sortedMotive sortedFieldType].
  eapply type_Cumul; [exact typedField|exact sortedMotive|now apply cumul_Sym].
Qed.

Theorem unindexed_field_value_other_branch (injective : Property1 Σ)
    {Γ ind ctor md id cd field d k branchDecl u fallback value} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  nth_error id.(ind_ctors) k = Some branchDecl -> k <> ctor ->
  id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) -> typing Σ Γ value fallback ->
  typing Σ (Γ ,,, branchDecl.(cstr_args)@[u]) (lift0 #|branchDecl.(cstr_args)| value)
    (unindexed_field_type_observer ind md id ctor field d u
      (tConstruct ind k u (to_extended_list branchDecl.(cstr_args)))
      (lift0 #|branchDecl.(cstr_args)| fallback)).
Proof.
  intros declared selected atConstructor different relevant consistent noParameters noIndices
    fields finite noEta allowed typedFallback typedValue.
  pose proof (declared_observer_constructor_variables (ind := ind) (k := k)
    (typing_wf_local typedFallback) (conj (proj1 declared) atConstructor) consistent
    noParameters (fields k branchDecl atConstructor)) as typedConstructor.
  assert (emptyIndices : branchDecl.(cstr_indices) = []).
  { pose proof (declared_constructor_indices_length (ind := ind) (k := k) (conj (proj1 declared) atConstructor)) as count.
    rw noIndices in count. destruct branchDecl.(cstr_indices); [reflexivity|discriminate]. }
  rw /cstr_node_type /cstr_node_indices noParameters emptyIndices
    to_extended_list_subst_instance in typedConstructor.
  pose proof (typing_wf_local typedConstructor) as wfBranch.
  pose proof (weakening Σ Γ branchDecl.(cstr_args)@[u] _ _ wfΣ wfBranch typedFallback)
    as liftedFallback.
  pose proof (weakening Σ Γ branchDecl.(cstr_args)@[u] _ _ wfΣ wfBranch typedValue)
    as liftedValue.
  rw subst_instance_length in liftedFallback liftedValue.
  pose proof (unindexed_field_type_observer_other_reduction injective declared selected
    atConstructor different relevant consistent noParameters noIndices fields finite noEta
    allowed typedConstructor liftedFallback) as reduced.
  destruct (cumul_typing wfΣ _ _ _ _ _ reduced) as [sortedMotive sortedFallback].
  eapply type_Cumul; [exact liftedValue|exact sortedMotive|now apply cumul_Sym].
Qed.

(** The generated dependent match returns the selected field, using a
    supplied value in the other constructors. All case certificates are
    constructed from the declaration. *)
Theorem indexed_field_value_observer_typing (injective : Property1 Σ)
    {Γ ind ctor md id sourceDecl field d u indices c fallback value} :
  let sf := d.(decl_sort)@[u] in
  let p := indexed_field_value_predicate ind md id ctor field d u indices fallback in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sf) in
  declared_constructor Σ (ind, ctor) md id sourceDecl ->
  nth_error sourceDecl.(cstr_args) field = Some d ->
  id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sf ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super sf) ->
  typing Σ Γ c (tInd ind u indices) -> typing Σ Γ fallback (tSort sf) ->
  typing Σ Γ value fallback ->
  typing Σ Γ (indexed_field_value_observer ind md id ctor field d u indices c fallback value)
    (indexed_field_type_observer ind md id ctor field d u indices c fallback).
Proof.
  intros sf p ci declaredCtor atField relevant consistent noParameters indexAssumptions fieldAssumptions
    finite noEta allowedValue allowedType typedC typedFallback typedValue.
  pose proof (proj1 declaredCtor) as declared.
  set (bodies := unindexed_field_value_body ctor field value).
  pose proof (typing_wf_local typedC) as wfΓ.
  assert (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ind md id))
    by reflexivity.
  assert (contextEq : case_predicate_context ind md id p =
    inst_case_context [] u (ind_predicate_context ind md id)).
  { exact (case_predicate_context_eq cache). }
  set (predctx := case_predicate_context ind md id p).
  assert (wfPredicate : wf_local Σ (Γ ,,, predctx)).
  { unfold predctx. rw contextEq.
    eapply declared_observer_predicate_context_no_parameters;
      [exact wfΓ|exact declared|exact consistent|exact noParameters|].
    exact indexAssumptions. }
  assert (parameters : ctx_inst (typing Σ) Γ indices (List.rev (ind_telescope md id u))).
  { exact (declared_observer_inductive_walk declared typedC). }
  assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
      Σ Γ ci p sf md id indices predctx).
  { constructor; try assumption; try reflexivity.
    unfold p, indexed_field_value_predicate, wf_predicate, wf_predicate_gen.
    cbn. split.
    - pose proof (onNpars (on_declared_inductive declared).1) as count.
      now rw noParameters in count.
    - rw /ind_predicate_context noParameters observer_expand_lets_nil.
      cbn -[ind_indices]. constructor; [reflexivity|].
      unfold forget_types. generalize id.(ind_indices) as indexContext. intro indexContext.
      induction indexContext; constructor; auto. }
  pose proof (indexed_field_value_motive_typing (indices := indices) declaredCtor atField consistent
    noParameters indexAssumptions fieldAssumptions finite noEta allowedType typedFallback) as motive.
  assert (paired : All2i (fun i cd cd' => cd = cd') 0 id.(ind_ctors) id.(ind_ctors)).
  { exact (observer_All2i_identity _ _). }
  assert (branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ ci p sf md id (case_motive predctx p) (unindexed_observer_branches_from_bodies ind md id bodies)).
  { assert (certificates : All2i (fun k cd br => wf_branch cd br ×
        eq_context_upto_names br.(bcontext) (cstr_branch_context ci md cd) ×
        let branchType := case_branch_type ind md id p br (case_motive predctx p) k cd in
        wf_local Σ (Γ ,,, branchType.1) ×
        typing Σ (Γ ,,, branchType.1) br.(bbody) branchType.2 ×
        typing Σ (Γ ,,, branchType.1) branchType.2 (tSort sf))
      0 id.(ind_ctors) (unindexed_observer_branches_from_bodies ind md id bodies)).
    { unfold unindexed_observer_branches_from_bodies.
      rw -{1}(observer_mapi_identity id.(ind_ctors)). apply All2i_mapi.
      eapply All2i_impl; [exact (All2i_nth_hyp _ _ _ paired)|].
      intros k cd cd' [atConstructor same]. subst cd'.
      pose proof (fieldAssumptions k cd atConstructor) as assumptions.
      assert (cacheFields : cstr_branch_context ind md cd = cd.(cstr_args)).
      { rw /cstr_branch_context noParameters observer_expand_lets_nil. reflexivity. }
      set (br := mk_branch (cstr_branch_context ind md cd) (bodies k cd)).
      assert (alpha : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd))
        by reflexivity.
      split.
      - unfold wf_branch, wf_branch_gen. change
          (Forall2 (fun na d => eq_binder_annot na d.(decl_name))
            (forget_types (cstr_branch_context ind md cd)) cd.(cstr_args)).
        rw cacheFields /forget_types.
        generalize cd.(cstr_args) as fields. intro fields.
        induction fields; constructor; auto.
      - split; [exact alpha|].
        assert (branchContext : (case_branch_type ind md id p br
          (case_motive predctx p) k cd).1 = cd.(cstr_args)@[u]).
        { rw case_branch_type_fst (case_branch_context_eq (p := p) (br := br) alpha).
          unfold inst_case_branch_context, inst_case_context, br; cbn.
          rw cacheFields subst0_context. reflexivity. }
        pose proof (declared_observer_constructor_indices (ind := ind) (ctor := k) wfΓ
          (conj declared atConstructor) consistent noParameters assumptions) as typedConstructor.
        pose proof (typing_wf_local typedConstructor) as wfBranch.
        assert (wfPredicateGlobal : wf_local Σ predctx).
        { rw -(app_context_nil_l predctx).
          unfold predctx. rw contextEq.
          eapply declared_observer_predicate_context_no_parameters;
            [constructor|exact declared|exact consistent|exact noParameters|].
          exact indexAssumptions. }
        assert (wfPredicateBranch : wf_local Σ (Γ ,,, cd.(cstr_args)@[u] ,,, predctx)).
        { exact (PCUICWeakeningTyp.weaken_wf_local _ wfBranch wfPredicateGlobal). }
        set (q := mk_predicate [] cd.(cstr_indices)@[u] sf u p.(pcontext) p.(preturn)).
        assert (predicateContext : case_predicate_context ind md id q = predctx) by reflexivity.
        assert (sideBranch : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
          Σ (Γ ,,, cd.(cstr_args)@[u]) ci q sf md id cd.(cstr_indices)@[u] predctx).
        { destruct side. constructor; try assumption; try reflexivity.
          exact (declared_observer_inductive_walk declared typedConstructor). }
        pose proof (case_predicate_ctx_inst (ci := ci) (p := q)
          wfBranch declared sideBranch typedConstructor) as walk.
        rw predicateContext in walk.
        pose proof (indexed_field_value_motive_application (Θ := cd.(cstr_args)@[u])
          declaredCtor atField consistent noParameters indexAssumptions fieldAssumptions finite noEta
          allowedType typedFallback wfBranch walk) as converted.
        rw subst_instance_length in converted.
        pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as sorted.
        set (n := #|cd.(cstr_args)|).
        assert (branchResult : (case_branch_type ind md id p br (case_motive predctx p) k cd).2 =
          mkApps (lift0 n (case_motive predctx p))
            (app_spine (lift_context n 0 predctx) (Sort.super sf) (tSort sf)
              (cd.(cstr_indices)@[u] ++ [tConstruct ind k u (to_extended_list cd.(cstr_args))]))).
        { unfold case_branch_type, case_branch_type_gen.
          cbn -[case_motive case_predicate_context_gen app_spine lift].
          assert (branchIndices : map (subst [] n)
            (map (expand_lets_k md.(ind_params)@[u] n) (map (subst_instance u) cd.(cstr_indices))) =
            cd.(cstr_indices)@[u]).
          { rw noParameters. exact (observer_branch_indices_no_parameters u n cd.(cstr_indices)). }
          now rw branchIndices. }
        rw branchContext.
        change (wf_local Σ (Γ ,,, cd.(cstr_args)@[u]) ×
          typing Σ (Γ ,,, cd.(cstr_args)@[u]) br.(bbody)
            (case_branch_type ind md id p br (case_motive predctx p) k cd).2 ×
          typing Σ (Γ ,,, cd.(cstr_args)@[u])
            (case_branch_type ind md id p br (case_motive predctx p) k cd).2 (tSort sf)).
        split; [exact wfBranch|]. rw branchResult.
        split; [|exact sorted].
        eapply type_Cumul; [|exact sorted|now apply cumul_Sym].
        unfold br, bodies, unindexed_field_value_body; cbn -[lift].
        destruct (Nat.eqb_spec k ctor) as [same|different].
        + subst k. assert (cd = sourceDecl).
          { pose proof (proj2 declaredCtor) as sourceConstructor. cbn in sourceConstructor. congruence. }
          subst cd.
          exact (indexed_field_value_selected_branch injective declaredCtor atField relevant
            consistent noParameters indexAssumptions fieldAssumptions finite noEta allowedType typedFallback).
        + exact (indexed_field_value_other_branch injective declaredCtor atField atConstructor
            different relevant consistent noParameters indexAssumptions fieldAssumptions finite noEta
            allowedType typedFallback typedValue). }

    constructor.
    - apply All2_Forall2. eapply All2i_All2; [exact certificates|].
      intros k cd br certificate. exact certificate.1.
    - eapply All2i_impl; [exact certificates|].
      intros k cd br certificate. exact certificate.2. }
  pose proof (case_predicate_ctx_inst (ci := ci) (p := p) wfΓ declared side typedC) as walk.
  pose proof (indexed_field_value_motive_application (Θ := []) declaredCtor atField consistent
    noParameters indexAssumptions fieldAssumptions finite noEta allowedType typedFallback wfΓ walk)
    as converted.
  rw !lift0_id lift0_context in converted.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as sorted.
  eapply type_Cumul; [|exact (cumul_typing wfΣ _ _ _ _ _ converted).2|exact converted].
  exact (type_Case Σ Γ ci p c (unindexed_observer_branches_from_bodies ind md id bodies) indices sf md id
    declared motive typedC side branches sorted).
Qed.

Theorem unindexed_field_value_observer_typing (injective : Property1 Σ)
    {Γ ind ctor md id sourceDecl field d u c fallback value} :
  let sf := d.(decl_sort)@[u] in
  let p := unindexed_field_value_predicate ind md id ctor field d u fallback in
  let ci := mk_case_info ind md.(ind_npars) (relevance_of_sort sf) in
  declared_constructor Σ (ind, ctor) md id sourceDecl ->
  nth_error sourceDecl.(cstr_args) field = Some d ->
  id.(ind_relevance) = Relevant ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) sf ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super sf) ->
  typing Σ Γ c (tInd ind u []) -> typing Σ Γ fallback (tSort sf) ->
  typing Σ Γ value fallback ->
  typing Σ Γ (unindexed_field_value_observer ind md id ctor field d u c fallback value)
    (unindexed_field_type_observer ind md id ctor field d u c fallback).
Proof.
  intros sf p ci declared atField relevant consistent noParameters noIndices fields
    finite noEta allowedValue allowedType typedC typedFallback typedValue.
  pose proof (indexed_field_value_observer_typing injective declared atField relevant consistent
    noParameters ltac:(rw noIndices; constructor) fields finite noEta allowedValue allowedType
    typedC typedFallback typedValue) as observed.
  unfold indexed_field_value_observer, indexed_field_value_predicate,
    indexed_field_type_observer in observed.
  rw noIndices in observed. exact observed.
Qed.

Lemma indexed_field_value_branch_iota
    {ind md id cd ctor field d u indices fallback branchValue args value} :
  md.(ind_params) = [] -> assumption_context cd.(cstr_args) ->
  nth_error (List.rev args) field = Some value ->
  let p := indexed_field_value_predicate ind md id ctor field d u indices fallback in
  iota_red 0 p args
    (mk_branch (cstr_branch_context ind md cd)
      (unindexed_field_value_body ctor field branchValue ctor cd)) = value.
Proof.
  intros noParameters assumptions selected p.
  unfold iota_red, unindexed_field_value_body.
  rw Nat.eqb_refl /cstr_branch_context noParameters observer_expand_lets_nil.
  cbn -[expand_lets subst subst_instance lift].
  unfold inst_case_branch_context, inst_case_context.
  cbn -[expand_lets subst subst_instance lift].
  rw subst0_context.
  rw (expand_lets_assumption_context _ _
    (observer_assumption_context_instance u _ assumptions)).
  cbn [subst].
  assert (bound : Nat.leb 0 field = true) by (apply Nat.leb_le; lia).
  now rw bound Nat.sub_0_r selected lift0_id.
Qed.

Lemma unindexed_field_value_branch_iota
    {ind md id cd ctor field d u fallback branchValue args value} :
  md.(ind_params) = [] -> assumption_context cd.(cstr_args) ->
  nth_error (List.rev args) field = Some value ->
  let p := unindexed_field_value_predicate ind md id ctor field d u fallback in
  iota_red 0 p args
    (mk_branch (cstr_branch_context ind md cd)
      (unindexed_field_value_body ctor field branchValue ctor cd)) = value.
Proof.
  intros noParameters assumptions selected p.
  unfold iota_red, unindexed_field_value_body.
  rw Nat.eqb_refl /cstr_branch_context noParameters observer_expand_lets_nil.
  cbn -[expand_lets subst subst_instance lift].
  unfold inst_case_branch_context, inst_case_context.
  cbn -[expand_lets subst subst_instance lift].
  rw subst0_context.
  rw (expand_lets_assumption_context _ _
    (observer_assumption_context_instance u _ assumptions)).
  cbn [subst].
  assert (bound : Nat.leb 0 field = true) by (apply Nat.leb_le; lia).
  now rw bound Nat.sub_0_r selected lift0_id.
Qed.

(** Recover the chosen field and its recorded sort by substituting the
    constructor's typed argument walk into its declared local variable. *)
Lemma constructor_observer_field_typing
    {Γ ind ctor md id cd field d u args value T} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  md.(ind_params) = [] -> assumption_context cd.(cstr_args) ->
  typing Σ Γ (tConstruct ind ctor u args) T ->
  nth_error (List.rev args) field = Some value ->
  let A := subst0 (List.rev args) (lift0 (S field) (d.(decl_type)@[u])) in
  typing Σ Γ A (tSort d.(decl_sort)@[u]) × typing Σ Γ value A.
Proof.
  intros declared selected consistent noParameters assumptions typedConstructor atValue A.
  pose proof (typing_wf_local typedConstructor) as wfΓ.
  pose proof (declared_observer_constructor_variables wfΓ declared consistent noParameters assumptions)
    as genericConstructor.
  pose proof (typing_wf_local genericConstructor) as wfBranch.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typedConstructor) as walk.
  rw /cstr_telescope noParameters /app_context /= app_nil_r in walk.
  pose proof (ctx_inst_subslet wfBranch walk) as substituted.
  assert (substitutionEq : ctx_inst_sub walk = List.rev args).
  { eapply context_subst_fun; [exact (ctx_inst_context_subst walk)|].
    apply context_subst_assumption_context;
      [exact (observer_assumption_context_instance _ _ assumptions)|].
    pose proof (ctx_inst_length walk) as count.
    rw context_assumptions_rev context_assumptions_subst_instance
      (observer_assumption_context_length _ assumptions) in count.
    rw subst_instance_length. exact (eq_sym count). }
  rw substitutionEq in substituted.
  assert (atField : nth_error (Γ ,,, cd.(cstr_args)@[u]) field = Some (subst_instance u d)).
  { rw nth_error_app_lt; [rw subst_instance_length; exact (nth_error_Some_length selected)|].
    change (nth_error (map (subst_instance u) cd.(cstr_args)) field = Some (subst_instance u d)).
    now rw nth_error_map selected. }
  pose proof (unlift_TypUniv (All_local_env_nth_error_weaken wfΣ wfBranch atField)) as sortedField.
  pose proof (type_Rel Σ _ field (subst_instance u d) wfBranch atField) as typedField.
  pose proof (substitution (Δ := []) substituted sortedField) as sorted.
  pose proof (substitution (Δ := []) substituted typedField) as typed.
  split; [exact sorted|].
  change (typing Σ Γ (subst0 (List.rev args) (tRel field)) A) in typed.
  assert (variable : subst0 (List.rev args) (tRel field) = value).
  { cbn [subst].
    assert (bound : Nat.leb 0 field = true) by (apply Nat.leb_le; lia).
    now rw bound Nat.sub_0_r atValue lift0_id. }
  now rw variable in typed.
Qed.

Theorem indexed_constructor_field_values_convert (injective : Property1 Σ)
    {Γ ind ctor md id cd field d u u' args args' value value' U} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) d.(decl_sort)@[u] ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  nth_error (List.rev args) field = Some value ->
  nth_error (List.rev args') field = Some value' ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  ∑ T, cumulSpec0 typing Σ Γ Conv value value' T.
Proof.
  intros declared selected relevant noParameters indexAssumptions fields finite noEta
    allowedValue allowedType atValue atValue' converted.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typedConstructor.
  destruct (constructor_at_indexed_family declared typedConstructor noParameters)
    as [consistent atInductive].
  destruct (constructor_observer_field_typing declared selected consistent noParameters
    (fields ctor cd (proj2 declared)) atInductive atValue) as [typedFallback typedValue].
  set (fallback := subst0 (List.rev args) (lift0 (S field) (d.(decl_type)@[u]))) in *.
  pose proof (indexed_field_value_observer_typing injective declared selected relevant consistent
    noParameters indexAssumptions fields finite noEta allowedValue allowedType atInductive
    typedFallback typedValue) as observed.
  set (p := indexed_field_value_predicate ind md id ctor field d u (cstr_node_indices ind md cd u args) fallback) in *.
  set (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort d.(decl_sort)@[u])) in *.
  set (brs := unindexed_observer_branches_from_bodies ind md id
    (unindexed_field_value_body ctor field value)) in *.
  set (br := mk_branch (cstr_branch_context ind md cd)
    (unindexed_field_value_body ctor field value ctor cd)).
  assert (atBranch : nth_error brs ctor = Some br).
  { unfold brs, br, unindexed_observer_branches_from_bodies. now rw nth_error_mapi (proj2 declared). }
  assert (matches : cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ind ctor u args) brs)
    (tCase ci p (tConstruct ind ctor u' args') brs)
    (indexed_field_type_observer ind md id ctor field d u (cstr_node_indices ind md cd u args)
      (tConstruct ind ctor u args) fallback)).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ observed).
    intros A atA. exact (PCUICNormalSound.conversion_retype wfΣ converted atA). }
  destruct (constructor_case_branch_data observed) as (br0 & atBranch0 & arity).
  destruct (constructor_case_branch_data (cumul_typing wfΣ _ _ _ _ _ matches).2)
    as (br1 & atBranch1 & arity').
  change (nth_error brs ctor = Some br0) in atBranch0.
  change (nth_error brs ctor = Some br1) in atBranch1.
  assert (br0 = br) by congruence. subst br0.
  assert (br1 = br) by congruence. subst br1.
  pose proof (converted_constructor_case_results wfΣ injective (ci := ci)
    (proj1 declared) relevant atBranch atBranch arity arity' observed converted) as results.
  assert (noParametersCount : md.(ind_npars) = 0).
  { rw -(onNpars (on_declared_inductive (proj1 declared)).1) noParameters. reflexivity. }
  change (cumulSpec0 typing Σ Γ Conv (iota_red md.(ind_npars) p args br)
    (iota_red md.(ind_npars) p args' br)
    (indexed_field_type_observer ind md id ctor field d u (cstr_node_indices ind md cd u args)
      (tConstruct ind ctor u args) fallback)) in results.
  rw noParametersCount in results. unfold br in results.
  rw (indexed_field_value_branch_iota noParameters (fields ctor cd (proj2 declared)) atValue)
    (indexed_field_value_branch_iota noParameters (fields ctor cd (proj2 declared)) atValue') in results.
  eexists. exact results.
Qed.

Theorem unindexed_constructor_field_values_convert (injective : Property1 Σ)
    {Γ ind ctor md id cd field d u u' args args' value value' U} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) d.(decl_sort)@[u] ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  nth_error (List.rev args) field = Some value ->
  nth_error (List.rev args') field = Some value' ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  ∑ T, cumulSpec0 typing Σ Γ Conv value value' T.
Proof.
  intros declared selected relevant noParameters noIndices fields finite noEta
    allowedValue allowedType atValue atValue' converted.
  exact (indexed_constructor_field_values_convert injective declared selected relevant
    noParameters ltac:(rw noIndices; constructor) fields finite noEta allowedValue allowedType
    atValue atValue' converted).
Qed.

Lemma constructor_observer_spine_length {Γ ind ctor md id cd u args T} :
  declared_constructor Σ (ind, ctor) md id cd ->
  md.(ind_params) = [] -> assumption_context cd.(cstr_args) ->
  typing Σ Γ (tConstruct ind ctor u args) T -> #|args| = #|cd.(cstr_args)|.
Proof.
  intros declared noParameters assumptions typed.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typed) as walk.
  pose proof (ctx_inst_length walk) as count.
  now rw /cstr_telescope noParameters /app_context /= app_nil_r
    context_assumptions_rev context_assumptions_subst_instance
    (observer_assumption_context_length _ assumptions) in count.
Qed.

(** Each corresponding field is convertible at a type supplied by its
    dependent observer. No argument conversion is assumed. *)
Theorem indexed_constructor_arguments_convert (injective : Property1 Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  (forall field d, nth_error cd.(cstr_args) field = Some d ->
    is_allowed_ind_elimination id.(ind_kelim) d.(decl_sort)@[u] ×
    is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u])) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args args'.
Proof.
  intros declared relevant noParameters indexAssumptions fields finite noEta allowed converted.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [typed typed'].
  pose proof (fields ctor cd (proj2 declared)) as assumptions.
  pose proof (constructor_observer_spine_length declared noParameters assumptions typed) as count.
  pose proof (constructor_observer_spine_length declared noParameters assumptions typed') as count'.
  assert (sameCount : #|args| = #|args'|) by lia.
  apply All2_from_nth_error; [exact sameCount|].
  intros n a b bound atA atB.
  set (field := #|args| - S n).
  assert (fieldBound : field < #|cd.(cstr_args)|) by (unfold field; lia).
  destruct (nth_error cd.(cstr_args) field) as [d|] eqn:atField.
  - destruct (allowed field d atField) as [allowedValue allowedType].
    assert (atValue : nth_error (List.rev args) field = Some a).
    { unfold field. rw -(nth_error_rev args n bound). exact atA. }
    assert (atValue' : nth_error (List.rev args') field = Some b).
    { unfold field. rw sameCount -(nth_error_rev args' n ltac:(lia)). exact atB. }
    exact (indexed_constructor_field_values_convert injective declared atField relevant
      noParameters indexAssumptions fields finite noEta allowedValue allowedType atValue atValue' converted).
  - apply nth_error_None in atField. lia.
Qed.

Theorem unindexed_constructor_arguments_convert (injective : Property1 Σ)
    {Γ ind ctor md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  (forall field d, nth_error cd.(cstr_args) field = Some d ->
    is_allowed_ind_elimination id.(ind_kelim) d.(decl_sort)@[u] ×
    is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u])) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args args'.
Proof.
  intros declared relevant noParameters noIndices fields finite noEta allowed converted.
  exact (indexed_constructor_arguments_convert injective declared relevant noParameters
    ltac:(rw noIndices; constructor) fields finite noEta allowed converted).
Qed.

(** Constructor conversion compares dependent field types through the
    generated type-valued match. No case typing certificate or conversion
    of the argument telescopes is assumed. *)
Theorem parameterized_constructor_field_types_convert (injective : Property1 Σ)
    {Γ ind ctor md id cd field d u u' args args' fallback U} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  id.(ind_relevance) = Relevant ->
  assumption_context md.(ind_params) -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  cumulSpec0 typing Σ Γ Conv
    (subst0 (List.rev (List.skipn md.(ind_npars) args))
      (subst (List.rev (firstn md.(ind_npars) args)) #|cd.(cstr_args)|
        (lift0 (S field) d.(decl_type)@[u])))
    (subst0 (List.rev (List.skipn md.(ind_npars) args'))
      (subst (List.rev (firstn md.(ind_npars) args)) #|cd.(cstr_args)|
        (lift0 (S field) d.(decl_type)@[u])))
    (tSort d.(decl_sort)@[u]).
Proof.
  intros declared selected relevant parameterAssumptions indicesAssumptions fields finite noEta
    allowed typedFallback converted.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typedConstructor.
  destruct (constructor_at_parameterized_family declared typedConstructor)
    as [consistent [parameterCount atInductive]].
  set (pars := firstn md.(ind_npars) args) in *.
  pose proof (parameterized_field_type_observer_typing declared selected consistent
    parameterCount parameterAssumptions indicesAssumptions fields finite noEta allowed atInductive typedFallback)
    as observed.
  set (sf := d.(decl_sort)@[u]) in *.
  set (p := parameterized_observer_predicate ind md id u pars (cstr_node_indices ind md cd u args) (tSort sf) (Sort.super sf)) in *.
  set (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super sf))) in *.
  set (brs := unindexed_observer_branches_from_bodies ind md id
    (parameterized_field_type_body ctor field d u pars fallback)) in *.
  set (br := mk_branch (cstr_branch_context ind md cd)
    (parameterized_field_type_body ctor field d u pars fallback ctor cd)).
  assert (atBranch : nth_error brs ctor = Some br).
  { unfold brs, br, unindexed_observer_branches_from_bodies.
    rw nth_error_mapi. exact (f_equal
      (option_map (fun cd => mk_branch (cstr_branch_context ind md cd)
        (parameterized_field_type_body ctor field d u pars fallback ctor cd)))
      (proj2 declared)). }
  change (typing Σ Γ (tCase ci p (tConstruct ind ctor u args) brs) (tSort sf)) in observed.
  assert (matches : cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ind ctor u args) brs)
    (tCase ci p (tConstruct ind ctor u' args') brs) (tSort sf)).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ observed).
    intros A atA. exact (PCUICNormalSound.conversion_retype wfΣ converted atA). }
  destruct (constructor_case_branch_data observed) as (br0 & atBranch0 & arity).
  destruct (constructor_case_branch_data (cumul_typing wfΣ _ _ _ _ _ matches).2)
    as (br1 & atBranch1 & arity').
  assert (br0 = br) by congruence. subst br0.
  assert (br1 = br) by congruence. subst br1.
  pose proof (converted_constructor_case_results wfΣ injective (ci := ci)
    (proj1 declared) relevant atBranch atBranch arity arity' observed converted)
    as results.
  change (cumulSpec0 typing Σ Γ Conv
    (iota_red md.(ind_npars) p args br)
    (iota_red md.(ind_npars) p args' br) (tSort sf)) in results.
  unfold br in results.
  rw (parameterized_field_type_branch_iota parameterAssumptions (fields ctor cd (proj2 declared)))
    (parameterized_field_type_branch_iota parameterAssumptions (fields ctor cd (proj2 declared))) in results.
  exact results.
Qed.

Theorem indexed_constructor_field_types_convert (injective : Property1 Σ)
    {Γ ind ctor md id cd field d u u' args args' fallback U} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  cumulSpec0 typing Σ Γ Conv
    (subst0 (List.rev args) (lift0 (S field) (d.(decl_type)@[u])))
    (subst0 (List.rev args') (lift0 (S field) (d.(decl_type)@[u])))
    (tSort d.(decl_sort)@[u]).
Proof.
  intros declared selected relevant noParameters indicesAssumptions fields finite noEta
    allowed typedFallback converted.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typedConstructor.
  destruct (constructor_at_indexed_family declared typedConstructor
    noParameters) as [consistent atInductive].
  pose proof (indexed_field_type_observer_typing declared selected consistent
    noParameters indicesAssumptions fields finite noEta allowed atInductive typedFallback)
    as observed.
  set (sf := d.(decl_sort)@[u]) in *.
  set (p := indexed_observer_predicate ind md id u (cstr_node_indices ind md cd u args) (tSort sf) (Sort.super sf)) in *.
  set (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super sf))) in *.
  set (brs := unindexed_observer_branches_from_bodies ind md id
    (unindexed_field_type_body ctor field d u fallback)) in *.
  set (br := mk_branch (cstr_branch_context ind md cd)
    (unindexed_field_type_body ctor field d u fallback ctor cd)).
  assert (atBranch : nth_error brs ctor = Some br).
  { unfold brs, br, unindexed_observer_branches_from_bodies.
    rw nth_error_mapi. exact (f_equal
      (option_map (fun cd => mk_branch (cstr_branch_context ind md cd)
        (unindexed_field_type_body ctor field d u fallback ctor cd)))
      (proj2 declared)). }
  assert (matches : cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ind ctor u args) brs)
    (tCase ci p (tConstruct ind ctor u' args') brs) (tSort sf)).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ observed).
    intros A atA. exact (PCUICNormalSound.conversion_retype wfΣ converted atA). }
  destruct (constructor_case_branch_data observed) as (br0 & atBranch0 & arity).
  destruct (constructor_case_branch_data (cumul_typing wfΣ _ _ _ _ _ matches).2)
    as (br1 & atBranch1 & arity').
  assert (br0 = br) by congruence. subst br0.
  assert (br1 = br) by congruence. subst br1.
  pose proof (converted_constructor_case_results wfΣ injective (ci := ci)
    (proj1 declared) relevant atBranch atBranch arity arity' observed converted)
    as results.
  assert (noParametersCount : md.(ind_npars) = 0).
  { rw -(onNpars (on_declared_inductive (proj1 declared)).1) noParameters.
    reflexivity. }
  change (cumulSpec0 typing Σ Γ Conv
    (iota_red md.(ind_npars) p args br)
    (iota_red md.(ind_npars) p args' br) (tSort sf)) in results.
  rw noParametersCount in results.
  unfold br in results.
  rw (indexed_field_type_branch_iota noParameters (fields ctor cd (proj2 declared)))
    (indexed_field_type_branch_iota noParameters (fields ctor cd (proj2 declared))) in results.
  exact results.
Qed.

Theorem unindexed_constructor_field_types_convert (injective : Property1 Σ)
    {Γ ind ctor md id cd field d u u' args args' fallback U} :
  declared_constructor Σ (ind, ctor) md id cd ->
  nth_error cd.(cstr_args) field = Some d ->
  id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall k branchDecl, nth_error id.(ind_ctors) k = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super d.(decl_sort)@[u]) ->
  typing Σ Γ fallback (tSort d.(decl_sort)@[u]) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor u' args') U ->
  cumulSpec0 typing Σ Γ Conv
    (subst0 (List.rev args) (lift0 (S field) (d.(decl_type)@[u])))
    (subst0 (List.rev args') (lift0 (S field) (d.(decl_type)@[u])))
    (tSort d.(decl_sort)@[u]).
Proof.
  intros declared selected relevant noParameters noIndices fields finite noEta
    allowed typedFallback converted.
  exact (indexed_constructor_field_types_convert injective declared selected relevant
    noParameters ltac:(rw noIndices; constructor) fields finite noEta allowed typedFallback converted).
Qed.

(** The selected branch can return a field even when earlier declarations
    are lets. Typing supplies the argument counts on both sides. *)
Theorem constructor_case_fields_convert (injective : Property1 Σ)
    {Γ ci p k u u' args args' brs br oldT md id U m n field field'} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) oldT ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k u' args') U ->
  nth_error brs k = Some br ->
  nth_error (to_extended_list br.(bcontext)) m = Some (tRel n) ->
  br.(bbody) = tRel n ->
  nth_error (List.skipn ci.(ci_npar) args) m = Some field ->
  nth_error (List.skipn ci.(ci_npar) args') m = Some field' ->
  cumulSpec0 typing Σ Γ Conv field field' oldT.
Proof.
  intros declared relevant typed converted selected variable body fieldAt fieldAt'.
  assert (matches : cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (tCase ci p (tConstruct ci.(ci_ind) k u' args') brs) oldT).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ typed).
    intros A atA. exact (PCUICNormalSound.conversion_retype wfΣ converted atA). }
  destruct (constructor_case_branch_data typed) as (br0 & selected0 & arity).
  destruct (constructor_case_branch_data (cumul_typing wfΣ _ _ _ _ _ matches).2)
    as (br1 & selected1 & arity').
  assert (br0 = br) by congruence. subst br0.
  assert (br1 = br) by congruence. subst br1.
  pose proof (converted_constructor_case_results wfΣ injective declared relevant
    selected selected arity arity' typed converted) as results.
  rw (observer_branch_field_iota _ _ _ _ _ _ _ arity variable body fieldAt)
    (observer_branch_field_iota _ _ _ _ _ _ _ arity' variable body fieldAt') in results.
  exact results.
Qed.

Lemma constructor_observer_reduction (injective : Property1 Σ)
    {Γ ci p k u args brs oldT md id X sx} (values : nat -> term) :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let q := constant_observer_predicate predctx p X sx in
  let ci' := mk_case_info ci.(ci_ind) ci.(ci_npar) (relevance_of_sort sx) in
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) oldT ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ X (tSort sx) -> (forall i, typing Σ Γ (values i) X) ->
  cumulSpec0 typing Σ Γ Conv
    (tCase ci' q (tConstruct ci.(ci_ind) k u args) (constant_observer_branches brs values))
    (values k) X.
Proof.
  intros predctx q ci' declared relevant typed allowed typedX typedValues.
  destruct (constructor_case_branch_data typed) as (br & selected & arity).
  pose proof (constant_case_observer_typing values declared typed allowed typedX typedValues)
    as observed.
  assert (selectedNew : nth_error (constant_observer_branches brs values) k =
      Some (constant_observer_branch br (values k))).
  { unfold constant_observer_branches. now rw nth_error_mapi selected. }
  pose proof (constructor_case_iota wfΣ injective (ci := ci') (p := q)
    declared relevant selectedNew arity observed) as reduced.
  now rw (constant_observer_branch_iota _ _ _ _ _ arity) in reduced.
Qed.

Theorem constructor_observer_values_convert (injective : Property1 Σ)
    {Γ ci p k k' u u' args args' brs oldT md id X sx U}
    (values : nat -> term) :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) oldT ->
  is_allowed_ind_elimination id.(ind_kelim) sx ->
  typing Σ Γ X (tSort sx) -> (forall i, typing Σ Γ (values i) X) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k' u' args') U ->
  cumulSpec0 typing Σ Γ Conv (values k) (values k') X.
Proof.
  intros declared relevant typed allowed typedX typedValues converted.
  assert (oldMatches : cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (tCase ci p (tConstruct ci.(ci_ind) k' u' args') brs) oldT).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ typed).
    intros A atA. exact (PCUICNormalSound.conversion_retype wfΣ converted atA). }
  destruct (constructor_case_branch_data typed) as (br & selected & arity).
  destruct (constructor_case_branch_data (cumul_typing wfΣ _ _ _ _ _ oldMatches).2)
    as (br' & selected' & arity').
  set (predctx := case_predicate_context ci.(ci_ind) md id p).
  set (q := constant_observer_predicate predctx p X sx).
  set (ci' := mk_case_info ci.(ci_ind) ci.(ci_npar) (relevance_of_sort sx)).
  pose proof (constant_case_observer_typing values declared typed allowed typedX typedValues)
    as observed.
  assert (selectedNew : nth_error (constant_observer_branches brs values) k =
      Some (constant_observer_branch br (values k))).
  { unfold constant_observer_branches. now rw nth_error_mapi selected. }
  assert (selectedNew' : nth_error (constant_observer_branches brs values) k' =
      Some (constant_observer_branch br' (values k'))).
  { unfold constant_observer_branches. now rw nth_error_mapi selected'. }
  pose proof (converted_constructor_case_results wfΣ injective
    (ci := ci') (p := q) declared relevant selectedNew selectedNew'
    arity arity' observed converted) as results.
  rw (constant_observer_branch_iota _ _ _ _ _ arity)
    (constant_observer_branch_iota _ _ _ _ _ arity') in results.
  exact results.
Qed.

Theorem constructor_tags_equal_from_case (injective : Property1 Σ)
    {Γ ci p k k' u u' args args' brs oldT md id U} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) oldT ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k' u' args') U ->
  k = k'.
Proof.
  intros declared relevant typed allowed converted.
  destruct (Nat.eq_dec k k') as [same|different]; [exact same|exfalso].
  pose proof (typing_wf_local typed) as wfΓ.
  pose proof (type_Sort Σ Γ observer_tag_sort wfΓ (wf_sort_super (wf_sort_type0 Σ))) as typedResult.
  pose proof (constructor_observer_values_convert injective
    (fun i => observer_tag_payload (Nat.eqb i k)) declared relevant typed allowed
    typedResult (fun i => observer_tag_payload_typed wfΓ (Nat.eqb i k)) converted) as results.
  assert (differentTag : Nat.eqb k' k = false) by (apply Nat.eqb_neq; lia).
  rw Nat.eqb_refl differentTag in results.
  cbn [observer_tag_payload] in results.
  destruct (cumul_typing wfΣ _ _ _ _ _ results) as [sorted sorted'].
  pose proof (injective Γ Conv _ _ observer_tag_sort observer_tag_sort observer_tag_sort
    (dn_whnf_sort Σ Γ Sort.type0)
    (dn_whnf_prod Σ Γ observer_tag_name observer_tag_sort observer_tag_sort (tSort Sort.type0) (tSort Sort.type0))
    sorted sorted' results) as agreement.
  dependent destruction agreement. now eapply deep_whne_not_sort.
Qed.

Theorem constructor_neutral_distinct_from_case (injective : Property1 Σ)
    {Γ ci p k u args brs oldT md id U neutral} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) oldT ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ci.(ci_ind) k u args) neutral U ->
  whne Σ Γ neutral -> False.
Proof.
  intros declared relevant typed allowed converted neutralHead.
  pose proof (typing_wf_local typed) as wfΓ.
  pose proof (type_Sort Σ Γ observer_tag_sort wfΓ
    (wf_sort_super (wf_sort_type0 Σ))) as typedResult.
  pose proof (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)) as typedValue.
  set (values := fun _ : nat => tSort Sort.type0).
  set (predctx := case_predicate_context ci.(ci_ind) md id p).
  set (q := constant_observer_predicate predctx p (tSort observer_tag_sort)
    (Sort.super observer_tag_sort)).
  set (ci' := mk_case_info ci.(ci_ind) ci.(ci_npar) Relevant).
  pose proof (constant_case_observer_typing values declared typed allowed
    typedResult (fun _ => typedValue)) as observed.
  pose proof (constructor_observer_reduction injective values declared relevant
    typed allowed typedResult (fun _ => typedValue)) as reduced.
  assert (matches : cumulSpec0 typing Σ Γ Conv
    (tCase ci' q (tConstruct ci.(ci_ind) k u args) (constant_observer_branches brs values))
    (tCase ci' q neutral (constant_observer_branches brs values)) (tSort observer_tag_sort)).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ observed).
    intros A atA. exact (PCUICNormalSound.conversion_retype wfΣ converted atA). }
  assert (results : cumulSpec0 typing Σ Γ Conv (tSort Sort.type0)
    (tCase ci' q neutral (constant_observer_branches brs values)) (tSort observer_tag_sort)).
  { eapply cumul_Trans;
      [exact (typing_closed_context typed)|now apply cumul_Sym|exact matches]. }
  assert (stuck : whne Σ Γ (tCase ci' q neutral (constant_observer_branches brs values))).
  { eapply dn_whne_case;
      [exact declared|exact relevant|exact (cumul_typing wfΣ _ _ _ _ _ converted).2
      |exact neutralHead]. }
  destruct (cumul_typing wfΣ _ _ _ _ _ results) as [sorted sorted'].
  pose proof (injective Γ Conv _ _ observer_tag_sort observer_tag_sort observer_tag_sort
    (dn_whnf_sort Σ Γ Sort.type0) (dn_whnf_ne Σ Γ _ stuck) sorted sorted' results) as agreement.
  dependent destruction agreement. now eapply deep_whne_not_sort.
Qed.

(** The declared conclusion exposes constructor parameters through type
    injectivity, independently of field comparison or elimination. *)
Theorem constructor_parameters_convert (injective : Property1 Σ)
    {Γ ind ctor ctor' md id cd cd' u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd ->
  declared_constructor Σ (ind, ctor') md id cd' ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor' u' args') U ->
  All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T)
    (firstn md.(ind_npars) args) (firstn md.(ind_npars) args').
Proof.
  intros declared declared' converted.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [typed typed'].
  destruct (constructor_at_parameterized_family declared typed) as [consistent [count principal]].
  destruct (constructor_at_parameterized_family declared' typed') as [consistent' [count' principal']].
  destruct (annotated_typing_boundary principal) as [s sorted].
  destruct (annotated_typing_boundary principal') as [s' sorted'].
  pose proof (converted_types_agree wfΣ injective converted principal principal' sorted sorted'
    (dn_whnf_ind Σ Γ ind u _) (dn_whnf_ind Σ Γ ind u' _)) as agreement.
  dependent destruction agreement.
  - pose proof (cumul_ctx_inst_All2 c2) as arguments.
    pose proof (All2_firstn _ _ _ _ _ md.(ind_npars) arguments) as parameters.
    now rw (firstn_app_left _ _ _ (eq_sym count))
      (firstn_app_left _ _ _ (eq_sym count')) in parameters.
  - exfalso. now eapply deep_whne_not_ind.
Qed.

Lemma constructor_parameter_only_spine {Γ ind ctor md id cd u args T} :
  declared_constructor Σ (ind, ctor) md id cd -> cd.(cstr_args) = [] ->
  typing Σ Γ (tConstruct ind ctor u args) T ->
  firstn md.(ind_npars) args = args.
Proof.
  intros declared noFields typed.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typed) as walk.
  pose proof (ctx_inst_length walk) as count.
  rw /cstr_telescope noFields /app_context /=
    context_assumptions_rev context_assumptions_subst_instance
    (onNpars (on_declared_inductive (proj1 declared)).1) in count.
  rw -count firstn_all. reflexivity.
Qed.

Theorem constructor_parameter_only_arguments_convert (injective : Property1 Σ)
    {Γ ind ctor ctor' md id cd cd' u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> cd.(cstr_args) = [] ->
  declared_constructor Σ (ind, ctor') md id cd' -> cd'.(cstr_args) = [] ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ind ctor u args) (tConstruct ind ctor' u' args') U ->
  All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args args'.
Proof.
  intros declared noFields declared' noFields' converted.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [typed typed'].
  pose proof (constructor_parameters_convert injective declared declared' converted) as parameters.
  now rw (constructor_parameter_only_spine declared noFields typed)
    (constructor_parameter_only_spine declared' noFields' typed') in parameters.
Qed.

(** Constructor tags and neutral no-confusion obtained from declaration-only
    observers, including families with nonempty parameter spines. *)
Theorem parameterized_constructor_tags_equal_with_lets (injective : Property1 Σ)
    {Γ ind k k' md id cd u u' args args' U} :
  declared_constructor Σ (ind, k) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) (tConstruct ind k' u' args') U ->
  k = k'.
Proof.
  intros declared relevant finite noEta allowed converted.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typed.
  destruct (constructor_at_parameterized_family declared typed)
    as [consistent [parameterCount typedAtFamily]].
  pose proof (typing_wf_local typed) as wfΓ.
  pose proof (type_Sort Σ Γ observer_tag_sort wfΓ
    (wf_sort_super (wf_sort_type0 Σ))) as typedResult.
  pose proof (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)) as typedValue.
  pose proof (parameterized_case_observer_typing_with_lets (fun _ => tSort Sort.type0)
    (proj1 declared) consistent parameterCount
    finite noEta allowed typedAtFamily typedResult (fun _ => typedValue)) as observer.
  exact (constructor_tags_equal_from_case injective
    (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super observer_tag_sort)))
    (proj1 declared) relevant observer allowed converted).
Qed.

Theorem parameterized_constructor_tags_equal (injective : Property1 Σ)
    {Γ ind k k' md id cd u u' args args' U} :
  declared_constructor Σ (ind, k) md id cd -> id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) (tConstruct ind k' u' args') U ->
  k = k'.
Proof.
  intros declared relevant indexAssumptions fields finite noEta allowed converted.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typed.
  destruct (constructor_at_parameterized_family declared typed)
    as [consistent [parameterCount typedAtFamily]].
  pose proof (typing_wf_local typed) as wfΓ.
  pose proof (type_Sort Σ Γ observer_tag_sort wfΓ
    (wf_sort_super (wf_sort_type0 Σ))) as typedResult.
  pose proof (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)) as typedValue.
  pose proof (parameterized_case_observer_typing_parameter_lets (fun _ => tSort Sort.type0)
    (proj1 declared) consistent parameterCount indexAssumptions fields
    finite noEta allowed typedAtFamily typedResult (fun _ => typedValue)) as observer.
  exact (constructor_tags_equal_from_case injective
    (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super observer_tag_sort)))
    (proj1 declared) relevant observer allowed converted).
Qed.

Theorem parameterized_constructor_neutral_distinct_with_lets (injective : Property1 Σ)
    {Γ ind k md id cd u args neutral U} :
  declared_constructor Σ (ind, k) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) neutral U ->
  whne Σ Γ neutral -> False.
Proof.
  intros declared relevant finite noEta allowed converted stuck.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typed.
  destruct (constructor_at_parameterized_family declared typed)
    as [consistent [parameterCount typedAtFamily]].
  pose proof (typing_wf_local typed) as wfΓ.
  pose proof (type_Sort Σ Γ observer_tag_sort wfΓ
    (wf_sort_super (wf_sort_type0 Σ))) as typedResult.
  pose proof (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)) as typedValue.
  pose proof (parameterized_case_observer_typing_with_lets (fun _ => tSort Sort.type0)
    (proj1 declared) consistent parameterCount
    finite noEta allowed typedAtFamily typedResult (fun _ => typedValue)) as observer.
  exact (constructor_neutral_distinct_from_case injective
    (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super observer_tag_sort)))
    (proj1 declared) relevant observer allowed converted stuck).
Qed.

Theorem parameterized_constructor_neutral_distinct (injective : Property1 Σ)
    {Γ ind k md id cd u args neutral U} :
  declared_constructor Σ (ind, k) md id cd -> id.(ind_relevance) = Relevant ->
  assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) neutral U ->
  whne Σ Γ neutral -> False.
Proof.
  intros declared relevant indexAssumptions fields finite noEta allowed converted stuck.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typed.
  destruct (constructor_at_parameterized_family declared typed)
    as [consistent [parameterCount typedAtFamily]].
  pose proof (typing_wf_local typed) as wfΓ.
  pose proof (type_Sort Σ Γ observer_tag_sort wfΓ
    (wf_sort_super (wf_sort_type0 Σ))) as typedResult.
  pose proof (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)) as typedValue.
  pose proof (parameterized_case_observer_typing_parameter_lets (fun _ => tSort Sort.type0)
    (proj1 declared) consistent parameterCount indexAssumptions fields
    finite noEta allowed typedAtFamily typedResult (fun _ => typedValue)) as observer.
  exact (constructor_neutral_distinct_from_case injective
    (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super observer_tag_sort)))
    (proj1 declared) relevant observer allowed converted stuck).
Qed.

(** Constructor tag injectivity for indexed families with assumption-only
    fields and indices. The observer metadata is generated from declarations. *)
Theorem indexed_constructor_tags_equal (injective : Property1 Σ)
    {Γ ind k k' md id cd u u' args args' U} :
  declared_constructor Σ (ind, k) md id cd -> id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) (tConstruct ind k' u' args') U ->
  k = k'.
Proof.
  intros declared relevant noParameters indices fields finite noEta allowed converted.
  exact (parameterized_constructor_tags_equal injective declared relevant
    indices fields finite noEta allowed converted).
Qed.

Theorem indexed_constructor_neutral_distinct (injective : Property1 Σ)
    {Γ ind k md id cd u args neutral U} :
  declared_constructor Σ (ind, k) md id cd -> id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> assumption_context id.(ind_indices) ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) neutral U ->
  whne Σ Γ neutral -> False.
Proof.
  intros declared relevant noParameters indices fields finite noEta allowed converted stuck.
  exact (parameterized_constructor_neutral_distinct injective declared relevant
    indices fields finite noEta allowed converted stuck).
Qed.

Theorem unindexed_constructor_tags_equal (injective : Property1 Σ)
    {Γ ind k k' md id cd u u' args args' U} :
  declared_constructor Σ (ind, k) md id cd -> id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) (tConstruct ind k' u' args') U ->
  k = k'.
Proof.
  intros declared relevant noParameters noIndices fields finite noEta allowed converted.
  exact (indexed_constructor_tags_equal injective declared relevant noParameters
    ltac:(rw noIndices; constructor) fields finite noEta allowed converted).
Qed.

Theorem unindexed_constructor_neutral_distinct (injective : Property1 Σ)
    {Γ ind k md id cd u args neutral U} :
  declared_constructor Σ (ind, k) md id cd -> id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    assumption_context branchDecl.(cstr_args)) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) neutral U ->
  whne Σ Γ neutral -> False.
Proof.
  intros declared relevant noParameters noIndices fields finite noEta allowed converted stuck.
  exact (indexed_constructor_neutral_distinct injective declared relevant noParameters
    ltac:(rw noIndices; constructor) fields finite noEta allowed converted stuck).
Qed.

(** Constructor tag injectivity for nullary families with large elimination:
    the case observer, including all its typing metadata, is generated here. *)
Theorem nullary_constructor_tags_equal (injective : Property1 Σ)
    {Γ ind k k' md id cd u u' args args' U} :
  declared_constructor Σ (ind, k) md id cd -> id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    branchDecl.(cstr_args) = []) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) (tConstruct ind k' u' args') U ->
  k = k'.
Proof.
  intros declared relevant noParameters noIndices noFields finite noEta allowed converted.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typed.
  destruct (constructor_at_unindexed_family declared typed noParameters noIndices)
    as [consistent typedAtFamily].
  pose proof (typing_wf_local typed) as wfΓ.
  pose proof (type_Sort Σ Γ observer_tag_sort wfΓ
    (wf_sort_super (wf_sort_type0 Σ))) as typedResult.
  pose proof (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)) as typedValue.
  pose proof (nullary_case_observer_typing (fun _ => tSort Sort.type0)
    (proj1 declared) consistent noParameters noIndices noFields finite noEta allowed
    typedAtFamily typedResult (fun _ => typedValue)) as observer.
  exact (constructor_tags_equal_from_case injective
    (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super observer_tag_sort)))
    (proj1 declared) relevant observer allowed converted).
Qed.

Theorem nullary_constructor_neutral_distinct (injective : Property1 Σ)
    {Γ ind k md id cd u args neutral U} :
  declared_constructor Σ (ind, k) md id cd -> id.(ind_relevance) = Relevant ->
  md.(ind_params) = [] -> id.(ind_indices) = [] ->
  (forall j branchDecl, nth_error id.(ind_ctors) j = Some branchDecl ->
    branchDecl.(cstr_args) = []) ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ->
  cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) neutral U ->
  whne Σ Γ neutral -> False.
Proof.
  intros declared relevant noParameters noIndices noFields finite noEta allowed converted stuck.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typed.
  destruct (constructor_at_unindexed_family declared typed noParameters noIndices)
    as [consistent typedAtFamily].
  pose proof (typing_wf_local typed) as wfΓ.
  pose proof (type_Sort Σ Γ observer_tag_sort wfΓ
    (wf_sort_super (wf_sort_type0 Σ))) as typedResult.
  pose proof (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)) as typedValue.
  pose proof (nullary_case_observer_typing (fun _ => tSort Sort.type0)
    (proj1 declared) consistent noParameters noIndices noFields finite noEta allowed
    typedAtFamily typedResult (fun _ => typedValue)) as observer.
  exact (constructor_neutral_distinct_from_case injective
    (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (Sort.super observer_tag_sort)))
    (proj1 declared) relevant observer allowed converted stuck).
Qed.

End ObserverTyping.
