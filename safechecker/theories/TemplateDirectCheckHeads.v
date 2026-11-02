(* Distributed under the terms of the MIT license. *)
(** * Direct checking of bare global heads

    Declaration telescopes determine both the inferred type and a Template
    view of a bare head. Annotated eta expansions occur only in the proof.
    The view is needed when a checked head enters a dependent type or context.
    There is no search, reduction, or annotation recovery in these workers. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation PCUICUnivSubstitutionConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionAgreements PCUICGlobalTelescopeClosure TemplateBlockReadback TemplateBidirectional TemplateDirectCheck
  TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateStagedEnvironment.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

(** A lambda telescope's type substitutes local definitions, as does the
    typing rule for let expressions. This is a structural Template operation. *)
Fixpoint direct_abstract_type (Δ : Ast.Env.context) (A : Ast.term) : Ast.term :=
  match Δ with
  | [] => A
  | d :: Δ => direct_abstract_type Δ
      (match d.(TemplateBasicAst.decl_body) with
       | None => Ast.tProd d.(TemplateBasicAst.decl_name) d.(TemplateBasicAst.decl_type) A
       | Some b => Ast.subst0 [b] A
       end)
  end.

Definition direct_inductive_head md id ind inst : Ast.term * Ast.term :=
  let Δ := List.rev (template_inductive_telescope inst md id) in
  let args := template_context_arguments Δ 0 in
  (template_abstract Δ (Ast.mkApps (Ast.tInd ind inst) args),
   direct_abstract_type Δ (Ast.tSort (subst_instance inst id.(Ast.Env.ind_sort)))).

Definition direct_constructor_result ind inst md cd Δ args : Ast.term :=
  let indices := map (fun t =>
    Ast.subst0 (List.rev args) (template_expand_lets Δ
      (Ast.subst (template_inductive_subst ind inst md)
        (#|md.(Ast.Env.ind_params)| + #|cd.(Ast.Env.cstr_args)|)
        (subst_instance inst t)))) cd.(Ast.Env.cstr_indices) in
  Ast.mkApps (Ast.tInd ind inst)
    (firstn (template_assumptions md.(Ast.Env.ind_params)) args ++ indices).

Definition direct_constructor_head md cd ind k inst : Ast.term * Ast.term :=
  let Δ := List.rev (template_constructor_telescope ind inst md cd) in
  let args := template_context_arguments Δ 0 in
  (template_abstract Δ (Ast.mkApps (Ast.tConstruct ind k inst) args),
   direct_abstract_type Δ (direct_constructor_result ind inst md cd Δ args)).

Definition direct_signature_context inst md id : Ast.Env.context :=
  TemplateBasicAst.map_context (subst_instance inst) (id.(signature_indices) ++ md.(signature_params)).
Definition direct_signature_head md id ind inst : Ast.term * Ast.term :=
  let Δ := direct_signature_context inst md id in
  (template_abstract Δ (Ast.mkApps (Ast.tInd ind inst) (template_context_arguments Δ 0)),
   direct_abstract_type Δ (Ast.tSort (subst_instance inst id.(signature_sort)))).

Definition direct_global_head declarations
    `{signatures : direct_signature_backend declarations}
    (valid_instance : universes_decl -> Instance.t -> bool) raw : option (Ast.term * Ast.term) :=
  match raw with
  | Ast.tInd ind inst =>
      match @direct_signature_lookup declarations signatures ind with
      | Some (md, id) => if valid_instance md.(signature_universes) inst
          then Some (direct_signature_head md id ind inst) else None
      | None => None
      end
  | Ast.tConstruct ind k inst =>
      match template_constructor declarations ind k with
      | Some (md, cd) => if valid_instance md.(Ast.Env.ind_universes) inst
          then Some (direct_constructor_head md cd ind k inst) else None
      | None => None
      end
  | _ => None
  end.

Lemma direct_abstract_type_trans Δ A s :
  direct_abstract_type (trans_local Δ) (trans A) =
    trans (it_type_of_lambda_or_LetIn Δ (A, s)).1.
Proof.
  induction Δ as [|[na [b|] T sd] Δ ih] in A, s |- *; [reflexivity| |].
  - cbn [trans_local map trans_decl direct_abstract_type].
    change (direct_abstract_type (trans_local Δ) (Ast.subst [trans b] 0 (trans A)) =
      trans (it_type_of_lambda_or_LetIn Δ (subst0 [b] A, s)).1).
    pose proof (eq := trans_subst A [b] 0). cbn [map] in eq.
    rw -eq. exact (ih (subst0 [b] A) s).
  - cbn [trans_local map trans_decl direct_abstract_type].
    exact (ih (tProd na sd s T A) (Sort.sort_of_product sd s)).
Qed.

Lemma direct_telescope_trans Δ :
  List.rev (trans_local (List.rev Δ)) = trans_local Δ.
Proof. unfold trans_local. now rw -map_rev List.rev_involutive. Qed.

Lemma direct_translated_universes kn md raw :
  trans_minductive_body kn md = Some raw -> raw.(Ast.Env.ind_universes) = md.(ind_universes).
Proof.
  unfold trans_minductive_body. destruct (map_option_out _); [|discriminate].
  intro eq. inversion eq. reflexivity.
Qed.

Lemma direct_inductive_head_trans kn md id rmd rid ind inst s
    (block : trans_minductive_body kn md = Some rmd)
    (body : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) :
  direct_inductive_head rmd rid ind inst =
    (trans (it_mkLambda_or_LetIn (ind_telescope md id inst) (tSort id.(ind_sort)@[inst]) s
      (tInd ind inst (to_extended_list (ind_telescope md id inst)))),
     trans (it_type_of_lambda_or_LetIn (ind_telescope md id inst)
       (tSort id.(ind_sort)@[inst], s)).1).
Proof.
  unfold direct_inductive_head.
  rw (template_inductive_telescope_trans _ _ _ _ _ _ block body) direct_telescope_trans.
  rw (template_translated_sort _ _ _ _ _ _ body) template_context_arguments_trans.
  rw trans_it_mkLambda_or_LetIn. f_equal.
  exact (direct_abstract_type_trans _ (tSort id.(ind_sort)@[inst]) s).
Qed.

Lemma direct_signature_context_trans md id inst :
  direct_signature_context inst (trans_mutual_signature md) (trans_inductive_signature id) =
    trans_local (ind_telescope md id inst).
Proof.
  unfold direct_signature_context, ind_telescope.
  cbn [trans_mutual_signature trans_inductive_signature signature_indices signature_params].
  rw trans_local_subst_instance. unfold app_context, trans_local. now rw map_app.
Qed.
Lemma direct_signature_head_trans md id ind inst s :
  direct_signature_head (trans_mutual_signature md) (trans_inductive_signature id) ind inst =
    (trans (it_mkLambda_or_LetIn (ind_telescope md id inst) (tSort id.(ind_sort)@[inst]) s
      (tInd ind inst (to_extended_list (ind_telescope md id inst)))),
     trans (it_type_of_lambda_or_LetIn (ind_telescope md id inst)
       (tSort id.(ind_sort)@[inst], s)).1).
Proof.
  unfold direct_signature_head. rw direct_signature_context_trans.
  cbn [trans_inductive_signature signature_sort].
  rw template_context_arguments_trans trans_it_mkLambda_or_LetIn. f_equal.
  exact (direct_abstract_type_trans _ (tSort id.(ind_sort)@[inst]) s).
Qed.

Lemma direct_constructor_result_trans {cf : checker_flags} {Σ : global_env_ext}
    ind inst md rmd cd args
    (block : trans_minductive_body ind.(inductive_mind) md = Some rmd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  direct_constructor_result ind inst rmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (trans_local (cstr_telescope ind md cd inst)) (map trans args) =
  trans (cstr_node_type ind md cd inst args).
Proof.
  unfold direct_constructor_result, cstr_node_type, cstr_node_indices.
  rw (template_translated_parameters _ _ _ block) trans_local_length trans_context_assumptions.
  cbn [trans_constructor_body Ast.Env.cstr_args Ast.Env.cstr_indices].
  unfold abstract_block_context. rw mapi_length trans_local_length.
  cbn [trans]. rw map_app firstn_map. f_equal. f_equal.
  rw !map_map. apply map_ext. intro t.
  assert (restored : forall k,
    Ast.subst (template_inductive_subst ind inst rmd) k
      (subst_instance inst (abstract_inductive_block ind.(inductive_mind) #|md.(ind_bodies)| k
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) (trans t))) =
    subst_instance inst (trans t)).
  { intro k. unfold template_inductive_subst.
    fold (template_block_values ind.(inductive_mind) inst rmd.(Ast.Env.ind_bodies)).
    rw template_subst_block (template_translated_block_length _ _ _ block).
    pose proof (identity := subst_instance_id_mdecl Σ inst md consistent).
    rw -{1}identity -template_name_block_instance.
    now rw (name_abstract_trans _ _ _ t). }
  rw restored -trans_subst_instance -trans_expand_lets trans_subst map_rev. reflexivity.
Qed.

Lemma direct_constructor_head_trans {cf : checker_flags} {Σ : global_env_ext}
    ind k inst md rmd cd s
    (block : trans_minductive_body ind.(inductive_mind) md = Some rmd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  let Δ := cstr_telescope ind md cd inst in
  let A := cstr_node_type ind md cd inst (to_extended_list Δ) in
  direct_constructor_head rmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) ind k inst =
    (trans (it_mkLambda_or_LetIn Δ A s (tConstruct ind k inst (to_extended_list Δ))),
     trans (it_type_of_lambda_or_LetIn Δ (A, s)).1).
Proof.
  intros Δ A. unfold direct_constructor_head.
  rw (template_constructor_telescope_trans ind md cd rmd inst block consistent) direct_telescope_trans.
  rw template_context_arguments_trans (direct_constructor_result_trans _ _ _ _ _ _ block consistent).
  rw trans_it_mkLambda_or_LetIn. f_equal.
  exact (direct_abstract_type_trans Δ A s).
Qed.

(** Successful translated lookups reflect declared PCUIC heads. *)
Lemma direct_translated_nth_inv {X Y : Type} (f : X -> option Y) xs ys i y :
  map_option_out (map f xs) = Some ys -> nth_error ys i = Some y ->
  {x : X & (nth_error xs i = Some x) * (f x = Some y)}.
Proof.
  induction xs as [|x xs ih] in ys, i |- *.
  - cbn. intros same. inversion same; subst ys. destruct i; discriminate.
  - cbn [map map_option_out]. destruct (f x) as [a|] eqn:first; [|discriminate].
    destruct (map_option_out _) as [rest|] eqn:tail; [|discriminate].
    intro same. inversion same; subst ys. destruct i as [|i]; cbn [nth_error].
    + intro found. inversion found; subst a. exists x. now split.
    + intro found. destruct (ih rest i eq_refl found) as [z [position translated]].
      exists z. now split.
Qed.

Section Lookup.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    {declarations : Ast.Env.global_declarations}
    `{signatures : direct_signature_backend declarations}
    (translated : direct_environment_contract Σ declarations signatures).

Lemma direct_inductive_lookup ind rmd rid :
  template_inductive declarations ind = Some (rmd, rid) ->
  ∑ md id, declared_inductive Σ ind md id *
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid).
Proof.
  unfold template_inductive.
  destruct (template_lookup declarations ind.(inductive_mind)) as [[rawcb|rawmd]|] eqn:lookup;
    try discriminate.
  destruct (direct_global_lookup translated _ _ lookup) as [[cb|md] [found erased]].
  - discriminate erased.
  - cbn [trans_global_decl] in erased.
    destruct (trans_minductive_body ind.(inductive_mind) md) as [raw|] eqn:block;
      [|discriminate].
    injection erased as <-.
  cbn [option_map]. destruct (nth_error raw.(Ast.Env.ind_bodies) ind.(inductive_ind))
    as [one|] eqn:selected; [|discriminate].
  intro same. inversion same; subst raw one.
  pose proof (body := block). unfold trans_minductive_body in body.
  destruct (map_option_out _) as [bodies|] eqn:bodies_eq; [|discriminate].
  inversion body; subst rmd. cbn in selected.
  destruct (direct_translated_nth_inv _ _ _ _ _ bodies_eq selected) as [id [nth transid]].
  exists md, id. split; [split; [|exact block]|exact transid].
  apply declared_inductive_from_gen. now split.
Qed.

Lemma direct_constructor_lookup ind k rmd rcd :
  template_constructor declarations ind k = Some (rmd, rcd) ->
  ∑ md id cd, declared_constructor Σ (ind, k) md id cd *
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd = rcd).
Proof.
  unfold template_constructor. destruct (template_inductive declarations ind)
    as [[raw one]|] eqn:lookup; [|discriminate].
  destruct (direct_inductive_lookup _ _ _ lookup) as [md [id [[declared block] body]]].
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map.
  destruct (nth_error id.(ind_ctors) k) as [cd|] eqn:selected; [|discriminate].
  cbn [option_map]. intro same. inversion same; subst rmd rcd.
  exists md, id, cd. split; [split; [now split|exact block]|reflexivity].
Qed.
Lemma direct_declared_constructor ind k md id cd
    (declared : declared_constructor Σ (ind, k) md id cd) :
  exists rmd, trans_minductive_body ind.(inductive_mind) md = Some rmd /\
    template_constructor declarations ind k = Some (rmd,
      trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd).
Proof.
  destruct (template_view_constructor _ _
    (@direct_environment_view cf Σ declarations signatures translated) _ _ _ _ _ declared)
    as [rmd [rid [[block body] lookup]]].
  exists rmd. split; [exact block|]. unfold template_constructor. rw lookup.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 declared).
  reflexivity.
Qed.

Lemma direct_signature_source (wfΣ : wf Σ) ind sm sb
    (found : @direct_signature_lookup declarations signatures ind = Some (sm, sb)) :
  ∑ md id, declared_inductive Σ ind md id *
    (sm = trans_mutual_signature md) * (sb = trans_inductive_signature id).
Proof.
  assert (resolved : exists md id,
    lookup_global Σ.1.(PCUICEnvironment.declarations) ind.(inductive_mind) = Some (InductiveDecl md) /\
    nth_error md.(ind_bodies) ind.(inductive_ind) = Some id /\
    sm = trans_mutual_signature md /\ sb = trans_inductive_signature id).
  { destruct (@direct_signature_reflection cf Σ declarations signatures translated _ _ _ found)
      as [md [id [declared [block one]]]].
    destruct (declared_inductive_to_gen (wfΣ := wfΣ) declared) as [global position].
    exists md, id. repeat split; assumption. }
  destruct (lookup_global Σ.1.(PCUICEnvironment.declarations) ind.(inductive_mind))
    as [[cb|md]|] eqn:global.
  - exfalso. destruct resolved as [md [id [same rest]]]. discriminate same.
  - destruct (nth_error md.(ind_bodies) ind.(inductive_ind)) as [id|] eqn:position.
    + exists md, id. split; [split|].
      * apply declared_inductive_from_gen. now split.
      * destruct resolved as [md' [id' [same [selected [block one]]]]]. congruence.
      * destruct resolved as [md' [id' [same [selected [block one]]]]]. congruence.
    + exfalso. destruct resolved as [md' [id' [same [selected rest]]]]. congruence.
  - exfalso. destruct resolved as [md [id [same rest]]]. discriminate same.
Qed.

End Lookup.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : Ast.Env.global_declarations}
    `{signatures : direct_signature_backend declarations}
    (translated : direct_environment_contract Σ declarations signatures)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Lemma direct_inductive_head_sound Γ ind inst md id rmd rid
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (block : trans_minductive_body ind.(inductive_mind) md = Some rmd)
    (body : trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) :
  let result := direct_inductive_head rmd rid ind inst in
  ∥ ∑ t A, typing Σ Γ t A * template_adaptation (Ast.tInd ind inst) (trans t) *
      (trans t = result.1) * (trans A = result.2) ∥.
Proof.
  pose (Δ := ind_telescope md id inst).
  pose proof (boundary := conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).
  pose proof (closed := conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := [])
    localenv_nil declared consistent).
  rw app_context_nil_l in closed.
  pose proof (args := ctx_inst_closed_self (wfΣ := wfΣ) closed.1 wfΓ).
  pose (s := Sort.super id.(ind_sort)@[inst]).
  rw (direct_inductive_head_trans _ _ _ _ _ _ _ s block body). cbn [fst snd].
  apply sq. eexists; eexists. repeat split; try reflexivity.
  - apply (type_annotated_lambda (wfΣ := wfΣ)).
    + eapply type_Ind; [exact boundary.1|exact declared|exact consistent|exact args].
    + apply type_Sort; exact boundary.1 || exact boundary.2.
  - apply adapt_ind_eta. exact (declared_inductive_telescope_closed wfΣ ind md id inst declared).
Qed.

Lemma direct_constructor_head_sound Γ ind k inst md id cd rmd
    (wfΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
    (block : trans_minductive_body ind.(inductive_mind) md = Some rmd) :
  let result := direct_constructor_head rmd
    (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) ind k inst in
  ∥ ∑ t A, typing Σ Γ t A * template_adaptation (Ast.tConstruct ind k inst) (trans t) *
      (trans t = result.1) * (trans A = result.2) ∥.
Proof.
  pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared consistent).
  pose proof (closed := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := [])
    localenv_nil declared consistent).
  rw app_context_nil_l in closed.
  pose proof (args := ctx_inst_closed_self (wfΣ := wfΣ) closed wfΓ).
  pose proof (sorted := conv_boundary_cstr_type_sorting (wfΣ := wfΣ) boundary declared consistent args).
  rw (direct_constructor_head_trans _ _ _ _ _ _ id.(ind_sort)@[inst] block consistent).
  cbn [fst snd]. apply sq. eexists; eexists. repeat split; try reflexivity.
  - apply (type_annotated_lambda (wfΣ := wfΣ)); [|exact sorted].
    eapply type_Construct; eassumption.
  - apply adapt_construct_eta. exact (declared_constructor_telescope_closed wfΣ ind k md id cd inst declared).
Qed.

Lemma direct_signature_head_sound Γ ind inst md id
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  let result := direct_signature_head (trans_mutual_signature md) (trans_inductive_signature id) ind inst in
  ∥ ∑ t A, typing Σ Γ t A * template_adaptation (Ast.tInd ind inst) (trans t) *
      (trans t = result.1) * (trans A = result.2) ∥.
Proof.
  pose (Δ := ind_telescope md id inst).
  pose proof (boundary := conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).
  pose proof (closed := conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil declared consistent).
  rw app_context_nil_l in closed.
  pose proof (args := ctx_inst_closed_self (wfΣ := wfΣ) closed.1 wfΓ).
  pose (s := Sort.super id.(ind_sort)@[inst]).
  rw (direct_signature_head_trans _ _ _ _ s). cbn [fst snd].
  apply sq. eexists; eexists. repeat split; try reflexivity.
  - apply (type_annotated_lambda (wfΣ := wfΣ)).
    + eapply type_Ind; [exact boundary.1|exact declared|exact consistent|exact args].
    + apply type_Sort; exact boundary.1 || exact boundary.2.
  - apply adapt_ind_eta. exact (declared_inductive_telescope_closed wfΣ ind md id inst declared).
Qed.


Theorem direct_global_head_sound Γ raw view A (wfΓ : wf_local Σ Γ) :
  direct_global_head declarations valid_instance raw = Some (view, A) ->
  ∥ ∑ t T, typing Σ Γ t T * template_adaptation raw (trans t) *
      (trans t = view) * (trans T = A) ∥.
Proof.
  destruct raw; cbn [direct_global_head]; try discriminate.
  - destruct (@direct_signature_lookup declarations signatures ind) as [[sm sb]|] eqn:lookup;
      [|discriminate].
    destruct (valid_instance sm.(signature_universes) u) eqn:valid; [|discriminate].
    intro accepted. inversion accepted; subst view A.
    destruct (@direct_signature_reflection cf Σ declarations signatures translated _ _ _ lookup)
      as [md [id [declared [-> ->]]]].
    exact (direct_signature_head_sound _ _ _ _ _ wfΓ declared
      (proj1 (valid_instance_spec _ _) valid)).
  - destruct (template_constructor declarations ind idx) as [[md cd]|] eqn:lookup; [|discriminate].
    destruct (valid_instance md.(Ast.Env.ind_universes) u) eqn:valid; [|discriminate].
    intro accepted. inversion accepted; subst view A.
    destruct (direct_constructor_lookup translated _ _ _ _ lookup)
      as [md' [id' [cd' [[declared block] body]]]].
    rw (direct_translated_universes _ _ _ block) in valid. rw -body.
    exact (direct_constructor_head_sound _ _ _ _ _ _ _ _ wfΓ declared
      (proj1 (valid_instance_spec _ _) valid) block).
Qed.
End Correctness.

Definition direct_global_view declarations
    `{signatures : direct_signature_backend declarations} valid_instance raw : Ast.term :=
  match direct_global_head declarations valid_instance raw with
  | Some (view, _) => view
  | None => raw
  end.

Section Interface.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : Ast.Env.global_declarations}
    `{signatures : direct_signature_backend declarations}
    (translated : direct_environment_contract Σ declarations signatures)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Lemma direct_global_head_adaptation raw result :
  direct_global_head declarations valid_instance raw = Some result ->
  template_adaptation raw result.1.
Proof.
  destruct raw; cbn [direct_global_head]; try discriminate.
  - destruct (@direct_signature_lookup declarations signatures ind) as [[sm sb]|] eqn:lookup;
      [|discriminate].
    destruct (valid_instance sm.(signature_universes) u) eqn:valid; [|discriminate].
    intro accepted. inversion accepted; subst result.
    destruct (direct_signature_source translated wfΣ _ _ _ lookup)
      as [md [id [[declared ->] ->]]].
    rw (direct_signature_head_trans _ _ _ _ Sort.type0). cbn [fst].
    apply adapt_ind_eta. exact (declared_inductive_telescope_closed wfΣ ind md id u declared).
  - destruct (template_constructor declarations ind idx) as [[rmd rcd]|] eqn:lookup; [|discriminate].
    destruct (valid_instance rmd.(Ast.Env.ind_universes) u) eqn:valid; [|discriminate].
    intro accepted. inversion accepted; subst result.
    destruct (direct_constructor_lookup translated _ _ _ _ lookup)
      as [md [id [cd [[declared block] body]]]].
    rw (direct_translated_universes _ _ _ block) in valid. rw -body.
    rw (direct_constructor_head_trans _ _ _ _ _ _ Sort.type0 block
      (proj1 (valid_instance_spec _ _) valid)). cbn [fst].
    apply adapt_construct_eta. exact (declared_constructor_telescope_closed wfΣ ind idx md id cd u declared).
Qed.

Lemma direct_global_view_adaptation raw :
  template_adaptation raw (direct_global_view declarations valid_instance raw).
Proof.
  unfold direct_global_view. destruct (direct_global_head _ _ raw) as [[view A]|] eqn:computed;
    [|apply adapt_refl].
  exact (direct_global_head_adaptation raw (view, A) computed).
Qed.

Lemma direct_global_head_correct Γ raw (wfΓ : wf_local Σ Γ) :
  direct_inference_correct (Σ := Σ) Γ (direct_global_view declarations valid_instance raw)
    (p_ret (option_map snd (direct_global_head declarations valid_instance raw))).
Proof.
  unfold direct_global_view. destruct (direct_global_head _ _ raw) as [[view A]|] eqn:computed.
  - exists (Some A). split; [apply hasdef_ret|].
    destruct (direct_global_head_sound wfΣ translated valid_instance valid_instance_spec
      Γ raw view A wfΓ computed) as [[t [T [[[typed adapted] erased] erasedT]]]].
    apply sq. exists t, T. now split; [split|].
  - exists None. split; [apply hasdef_ret|exact I].
Qed.

Lemma direct_global_inductive_complete ind inst md id
    (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  exists result, direct_global_head declarations valid_instance (Ast.tInd ind inst) = Some result.
Proof.
  cbn [direct_global_head].
  rw (@direct_signature_forward cf Σ declarations signatures translated _ _ _ declared).
  cbn [trans_mutual_signature signature_universes].
  rw (proj2 (valid_instance_spec _ _) consistent). eexists. reflexivity.
Qed.

Lemma direct_global_constructor_complete ind k inst md id cd
    (declared : declared_constructor Σ (ind, k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  exists result, direct_global_head declarations valid_instance (Ast.tConstruct ind k inst) = Some result.
Proof.
  destruct (direct_declared_constructor translated _ _ _ _ _ declared) as [rmd [block lookup]].
  cbn [direct_global_head]. rw lookup (direct_translated_universes _ _ _ block).
  rw (proj2 (valid_instance_spec _ _) consistent). eexists. reflexivity.
Qed.
End Interface.
