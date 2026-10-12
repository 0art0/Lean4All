(* Distributed under the terms of the MIT license. *)
(** Composing positivity certificates through recovered products and lets. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSize
  PCUICLiftSubst PCUICClosed PCUICTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateGlobalApplicationCompleteness
  TemplateRecoveryOccurrence TemplateRecoverySubstitution PCUICRecursiveSubstitution.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Shapes.
Context {cf : checker_flags} {Σ : global_env_ext}
  (settings : validation_settings Σ).
Local Abbreviation search := (infer_template (sq settings.(validation_environment))
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
  settings.(validation_conversion_budget) settings.(validation_head_fuel) settings.(validation_guard)).

Lemma recovered_subject_closed Γ raw (result : inferred_term (Σ := Σ) Γ raw) :
  closedn #|Γ| result.π1.
Proof.
  pose proof (typed := map_squash fst result.π2.π2). destruct typed as [typed].
  exact (subject_closed (wfΣ := settings.(validation_environment)) typed).
Qed.

Lemma recovered_product_shape fuel Γ hw na rawA rawB result
    (found : search (S fuel) Γ hw (Ast.tProd na rawA rawB) = Some result) :
  {domain : inferred_term (Σ := Σ) Γ rawA &
    (search fuel Γ hw rawA = Some domain) *
    {A : term & {sA : sort &
    {hwB : ∥ wf_local Σ (Γ ,, vass na sA A) ∥ &
    {body : inferred_term (Σ := Σ) (Γ ,, vass na sA A) rawB &
      (search fuel (Γ ,, vass na sA A) hwB rawB = Some body) *
      ((A = domain.π1) * {sB : sort &
        result.π1 = tProd na sA sB A body.π1})}}}}}.
Proof.
  cbn [infer_template] in found.
  destruct (search fuel Γ hw rawA) as [domain|] eqn:domain_found; [|discriminate found].
  destruct (expose_sort (sq settings.(validation_environment)) (sq settings.(validation_injectivity))
    settings.(validation_normalizer) settings.(validation_head_fuel) domain)
    as [[A [sA hpA]]|] eqn:domain_sorted; [|discriminate found].
  pose proof (sameA := expose_sort_retains_subject settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalizer)
    settings.(validation_head_fuel) domain (existT _ A (existT _ sA hpA)) domain_sorted).
  destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)); [|discriminate found].
  match type of found with
  | context [search fuel ?extended ?extended_wf rawB] =>
    destruct (search fuel extended extended_wf rawB) as [body|] eqn:body_found;
      [exists domain; split; [reflexivity|]; exists A, sA, extended_wf, body|]
  end; [|discriminate found].
  destruct (expose_sort (sq settings.(validation_environment)) (sq settings.(validation_injectivity))
    settings.(validation_normalizer) settings.(validation_head_fuel) body)
    as [[B [sB hpB]]|] eqn:body_sorted; [|discriminate found].
  pose proof (sameB := expose_sort_retains_subject settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalizer)
    settings.(validation_head_fuel) body (existT _ B (existT _ sB hpB)) body_sorted).
  injection found as same. subst result. cbn in sameA, sameB |- *.
  split; [exact body_found|]. split; [exact sameA|]. exists sB. now rw sameB.
Qed.

Lemma recovered_let_shape fuel Γ hw na rawvalue rawA rawbody result
    (found : search (S fuel) Γ hw (Ast.tLetIn na rawvalue rawA rawbody) = Some result) :
  {value : inferred_term (Σ := Σ) Γ rawvalue &
    (search fuel Γ hw rawvalue = Some value) *
    {A : term & {s : sort &
    {hwbody : ∥ wf_local Σ (Γ ,, vdef na s value.π1 A) ∥ &
    {body : inferred_term (Σ := Σ) (Γ ,, vdef na s value.π1 A) rawbody &
      (search fuel (Γ ,, vdef na s value.π1 A) hwbody rawbody = Some body) *
      {cache : term & result.π1 = tLetIn na s value.π1 A body.π1 cache}}}}}}.
Proof.
  cbn [infer_template] in found.
  destruct (search fuel Γ hw rawA) as [inferredA|]; [|discriminate found].
  destruct (expose_sort (sq settings.(validation_environment)) (sq settings.(validation_injectivity))
    settings.(validation_normalizer) settings.(validation_head_fuel) inferredA)
    as [[A [s hpA]]|]; [|discriminate found].
  destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance)); [|discriminate found].
  destruct (search fuel Γ hw rawvalue) as [value|] eqn:value_found; [|discriminate found].
  destruct (check_inferred (sq settings.(validation_environment)) (sq settings.(validation_injectivity))
    (sq settings.(validation_normalization)) (sq settings.(validation_comparison_injectivity))
    settings.(validation_normalizer) settings.(validation_conversion_budget) settings.(validation_head_fuel)
    (map_squash fst hpA) value) as [[b hpb]|] eqn:value_checked; [|discriminate found].
  pose proof (retained := check_inferred_retains_subject settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)
    settings.(validation_conversion_budget) settings.(validation_head_fuel)
    (map_squash fst hpA) value (existT _ b hpb) value_checked).
  cbn in retained. subst b.
  match type of found with
  | context [search fuel ?extended ?extended_wf rawbody] =>
    destruct (search fuel extended extended_wf rawbody) as [[body [B hpbody]]|] eqn:body_found;
      [exists value; split; [reflexivity|]; exists A, s, extended_wf,
        (existT _ body (existT _ B hpbody))|]
  end; [|discriminate found].
  destruct (computed_assigned_sort (sq settings.(validation_environment))
    (sq settings.(validation_injectivity)) settings.(validation_normalizer)
    settings.(validation_head_fuel) (map_squash fst hpbody)) as [[sB hB]|]; [|discriminate found].
  destruct (normalize_cache_products (sq settings.(validation_environment))
    (sq settings.(validation_injectivity)) settings.(validation_normalizer) (size B)
    settings.(validation_head_fuel) _ B sB hB) as [cache cert].
  injection found as same. subst result. split; [exact body_found|]. exists cache. reflexivity.
Qed.
End Shapes.

Section Positivity.
Context {cf : checker_flags} (Σ : global_env_ext) (kn : kername) (block : mutual_inductive_body)
  (prefix_wf : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
  (settings : validation_settings (arities_env Σ kn block)).
Local Abbreviation Ψ := (arities_env Σ kn block).
Local Abbreviation search := (infer_template (sq settings.(validation_environment))
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
  settings.(validation_conversion_budget) settings.(validation_head_fuel) settings.(validation_guard)).

(** The domain may change computational structure. Its actual recovery call
    and occurrence support, rather than annotation equality, justify positivity. *)
Theorem recovered_product_argument_positive target fuel Γ hw na A B σ τ k Γ' result
    (values : All2 (positive_value_replacement kn target 0) σ τ)
    (domain_absent : no_ind_occ kn (subst σ k A))
    (bodies : forall A' s hwB body,
      search fuel (Γ ,, vass na s A') hwB (trans B) = Some body ->
      positive_cstr_arg kn target (Γ' ,, vass na s (subst τ k A'))
        (subst τ (S k) body.π1))
    (found : search (S fuel) Γ hw (Ast.tProd na (trans A) (trans B)) = Some result)
    (closed : closedn #|Γ'| (subst τ k result.π1)) :
  positive_cstr_arg kn target Γ' (subst τ k result.π1).
Proof.
  destruct (recovered_product_shape settings fuel Γ hw na (trans A) (trans B) result found)
    as [domain [domain_found [A' [sA [hwB [body [body_found [sameA [sB shape]]]]]]]]].
  rw shape in closed. rw shape. cbn [subst closedn] in closed |- *.
  move/andP: closed=> [domain_closed _]. apply pos_arg_ass.
  - unfold no_block_occ. apply/andP; split; [exact domain_closed|]. rw sameA.
    exact (recovered_body_substitution_absence Σ kn block prefix_wf fresh settings
      fuel Γ hw A domain σ τ k domain_found
      (replacement_occurrences kn target 0 σ τ values) domain_absent).
  - exact (bodies A' sA hwB body body_found).
Qed.

Theorem recovered_product_constructor_positive target i fuel Γ hw na A B τ k Γ' result
    (domains : forall inferred, search fuel Γ hw (trans A) = Some inferred ->
      positive_cstr_arg kn target Γ' (subst τ k inferred.π1))
    (bodies : forall A' s hwB body,
      search fuel (Γ ,, vass na s A') hwB (trans B) = Some body ->
      positive_cstr kn target i (Γ' ,, vass na s (subst τ k A'))
        (subst τ (S k) body.π1))
    (found : search (S fuel) Γ hw (Ast.tProd na (trans A) (trans B)) = Some result) :
  positive_cstr kn target i Γ' (subst τ k result.π1).
Proof.
  destruct (recovered_product_shape settings fuel Γ hw na (trans A) (trans B) result found)
    as [domain [domain_found [A' [sA [hwB [body [body_found [sameA [sB shape]]]]]]]]].
  rw shape. cbn [subst]. apply pos_ass.
  - rw sameA. exact (domains domain domain_found).
  - exact (bodies A' sA hwB body body_found).
Qed.

Theorem recovered_nonrecursive_value_replacement target i fuel Γ hw b value
    (found : search fuel Γ hw (trans b) = Some value)
    (absent : no_ind_occ kn b) :
  positive_value_replacement kn target i b value.π1.
Proof.
  apply nonrecursive_value_replacement; [exact absent|].
  pose proof (recovered := recovered_body_substitution_absence Σ kn block prefix_wf fresh settings
    fuel Γ hw b value [] [] 0 found All2_nil ltac:(now rw subst_empty)).
  now rw subst_empty in recovered.
Qed.

(** A let may bind a recursive value while its substituted body is
    nonrecursive. The recovered body's variable support handles this case. *)
Theorem recovered_let_absent_body_positive target i fuel Γ hw na b A body result
    (values : forall value, search fuel Γ hw (trans b) = Some value ->
      positive_value_replacement kn target i b value.π1)
    (absent : no_ind_occ kn (subst0 [b] body))
    (found : search (S fuel) Γ hw
      (Ast.tLetIn na (trans b) (trans A) (trans body)) = Some result) :
  positive_cstr_arg kn target Γ result.π1.
Proof.
  pose proof (closed := recovered_subject_closed settings Γ _ result).
  destruct (recovered_let_shape settings fuel Γ hw na (trans b) (trans A) (trans body) result found)
    as [value [value_found [A' [s [hwbody [recovered [body_found [cache shape]]]]]]]].
  rw shape in closed. rw shape. apply pos_arg_let. apply pos_arg_closed.
  cbn [closedn] in closed.
  move/andP: closed=> [/andP [/andP [value_closed _] body_closed] _].
  assert (compatible : All2 (fun b b' => no_ind_occ kn b = no_ind_occ kn b') [b] [value.π1]).
  { constructor; [exact (values value value_found).1|constructor]. }
  exact (recovered_body_substitution_no_block_occ Σ kn block prefix_wf fresh settings
    fuel (Γ ,, vdef na s value.π1 A') hwbody body recovered [b] [value.π1] Γ
    body_found compatible absent ltac:(cbn; now rw Nat.add_1_r)
    ltac:(cbn; now rw value_closed)).
Qed.

(** Body induction first uses the source alias. Value replacement then changes
    that alias to the checked value retained by the executable recovery. *)
Theorem recovered_let_constructor_positive target i fuel Γ hw na b A body result
    (values : forall value, search fuel Γ hw (trans b) = Some value ->
      positive_value_replacement kn target i b value.π1)
    (bodies : forall A' s value hwbody recovered,
      search fuel Γ hw (trans b) = Some value ->
      search fuel (Γ ,, vdef na s value.π1 A') hwbody (trans body) = Some recovered ->
      positive_cstr kn target i Γ (subst0 [b] recovered.π1))
    (found : search (S fuel) Γ hw
      (Ast.tLetIn na (trans b) (trans A) (trans body)) = Some result) :
  positive_cstr kn target i Γ result.π1.
Proof.
  pose proof (closed := recovered_subject_closed settings Γ _ result).
  destruct (recovered_let_shape settings fuel Γ hw na (trans b) (trans A) (trans body) result found)
    as [value [value_found [A' [s [hwbody [recovered [body_found [cache shape]]]]]]]].
  rw shape in closed. rw shape. apply pos_let.
  cbn [closedn] in closed.
  move/andP: closed=> [/andP [/andP [value_closed _] body_closed] _].
  assert (substituted_closed : closedn #|Γ| (subst0 [value.π1] recovered.π1)).
  { apply closedn_subst0; [cbn; now rw value_closed|]. cbn. now rw Nat.add_1_r. }
  assert (compatible : All2 (positive_value_replacement kn target i) [b] [value.π1]).
  { constructor; [exact (values value value_found)|constructor]. }
  exact (positive_constructor_replace_values kn target i [b] [value.π1] compatible
    Γ _ (bodies A' s value hwbody recovered value_found body_found)
    recovered.π1 0 Γ eq_refl substituted_closed).
Qed.

Theorem recovered_let_argument_positive target fuel Γ hw na b A body result
    (values : forall value, search fuel Γ hw (trans b) = Some value ->
      positive_value_replacement kn target 0 b value.π1)
    (bodies : forall A' s value hwbody recovered,
      search fuel Γ hw (trans b) = Some value ->
      search fuel (Γ ,, vdef na s value.π1 A') hwbody (trans body) = Some recovered ->
      positive_cstr_arg kn target Γ (subst0 [b] recovered.π1))
    (found : search (S fuel) Γ hw
      (Ast.tLetIn na (trans b) (trans A) (trans body)) = Some result) :
  positive_cstr_arg kn target Γ result.π1.
Proof.
  pose proof (closed := recovered_subject_closed settings Γ _ result).
  destruct (recovered_let_shape settings fuel Γ hw na (trans b) (trans A) (trans body) result found)
    as [value [value_found [A' [s [hwbody [recovered [body_found [cache shape]]]]]]]].
  rw shape in closed. rw shape. apply pos_arg_let.
  cbn [closedn] in closed.
  move/andP: closed=> [/andP [/andP [value_closed _] body_closed] _].
  assert (substituted_closed : closedn #|Γ| (subst0 [value.π1] recovered.π1)).
  { apply closedn_subst0; [cbn; now rw value_closed|]. cbn. now rw Nat.add_1_r. }
  assert (compatible : All2 (positive_value_replacement kn target 0) [b] [value.π1]).
  { constructor; [exact (values value value_found)|constructor]. }
  exact (positive_argument_replace_values kn target 0 [b] [value.π1] compatible
    Γ _ (bodies A' s value hwbody recovered value_found body_found)
    recovered.π1 0 Γ eq_refl substituted_closed).
Qed.
End Positivity.
