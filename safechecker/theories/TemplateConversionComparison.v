(* Distributed under the terms of the MIT license. *)
(** Declarative specifications for recursive Template comparison steps. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAlphaAdmissible PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionCorrectness TemplateSyntaxEquality
  TemplateMetadataCompleteness TemplateAnnotationCompleteness PCUICConversionCongruence
  PCUICSafeConversionComplete.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** One specification covers acceptance and rejection. No claim is made
    about a call returning [None]. *)
Definition template_verdict {cf : checker_flags} (Σ : global_env_ext)
  Γ A t u (answer : bool) : Prop :=
  answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

(** The second recursive call becomes justified only after the first has
    accepted. In dependent comparisons this acceptance transports its typing. *)
Lemma template_and_spec (P Q : Prop) first next
  (first_correct : forall b, first = Some b -> (b = true <-> P))
  (next_correct : P -> forall b, next tt = Some b -> (b = true <-> Q)) :
  forall answer, template_and first next = Some answer -> (answer = true <-> P /\ Q).
Proof.
  destruct first as [[|]|] eqn:computed; cbn [template_and].
  - pose proof (present := (proj1 (first_correct true eq_refl)) eq_refl).
    intros answer success. destruct (next_correct present answer success) as [forward backward].
    split; [intro accepted; exact (conj present (forward accepted))|].
    intros [_ accepted]. exact (backward accepted).
  - intros answer success. injection success as <-.
    split; [discriminate|]. intros [present _].
    exact ((proj2 (first_correct false eq_refl)) present).
  - intros answer impossible. discriminate.
Qed.

(** Later field comparisons become valid after the preceding fields have
    been accepted, as required by dependency between record fields. *)
Lemma template_compare_fields_spec {X} (R : nat -> Prop) compare first (fields : list X)
  (prefix : forall k, k < first -> R k)
  (correct : forall k, first <= k < first + #|fields| ->
    (forall j, j < k -> R j) ->
    forall answer, compare k = Some answer -> (answer = true <-> R k)) :
  forall answer, template_compare_fields compare first fields = Some answer ->
    (answer = true <-> forall k, first <= k < first + #|fields| -> R k).
Proof.
  induction fields as [|field fields ih] in first, prefix, correct |- *.
  - cbn [template_compare_fields]. intros answer computed. injection computed as <-.
    split; [intros _ k bounds; cbn in bounds; lia|intros; reflexivity].
  - cbn [template_compare_fields]. intros answer computed.
    assert (tail_correct : R first -> forall b,
      template_compare_fields compare (S first) fields = Some b ->
      (b = true <-> forall k, S first <= k < S first + #|fields| -> R k)).
    { intro accepted. apply ih.
      - intros j smaller. destruct (Nat.eq_dec j first) as [->|other]; [exact accepted|apply prefix; lia].
      - intros k bounds previous b found. apply (correct k); [cbn; lia|exact previous|exact found]. }
    pose proof (components := template_and_spec (R first)
      (forall k, S first <= k < S first + #|fields| -> R k)
      _ _ (correct first ltac:(cbn; lia) prefix) tail_correct answer computed).
    split.
    + intro accepted. destruct ((proj1 components) accepted) as [head tail].
      intros k bounds. destruct (Nat.eq_dec k first) as [->|other]; [exact head|apply tail; cbn in *; lia].
    + intro all_fields. apply (proj2 components). split.
      * apply all_fields. cbn. lia.
      * intros k bounds. apply all_fields. cbn in *. lia.
Qed.

Lemma template_compare_list_map {X Y} (erase : X -> Y) compare xs ys :
  template_compare_list compare (map erase xs) (map erase ys) =
  template_compare_list (fun x y => compare (erase x) (erase y)) xs ys.
Proof.
  revert ys. induction xs as [|x xs ih]; intros [|y ys]; try reflexivity.
  cbn [map template_compare_list]. now rw ih.
Qed.

(** Specifications are needed only for entries at the same position. This
    retains the correspondence established by the preceding type pass. *)
Lemma template_compare_list_spec {X} (R : X -> X -> Type) compare xs ys
  (correct : forall k x y, nth_error xs k = Some x -> nth_error ys k = Some y ->
    forall b, compare x y = Some b -> (b = true <-> ∥ R x y ∥)) :
  forall answer, template_compare_list compare xs ys = Some answer ->
    (answer = true <-> ∥ All2 R xs ys ∥).
Proof.
  revert ys correct. induction xs as [|x xs ih]; intros [|y ys] correct answer;
    cbn [template_compare_list].
  - intro computed. injection computed as <-. split; [intros; apply sq; constructor|intros; reflexivity].
  - intro computed. injection computed as <-. split; [discriminate|]. intros [related]. inversion related.
  - intro computed. injection computed as <-. split; [discriminate|]. intros [related]. inversion related.
  - intro computed.
    pose proof (components := template_and_spec (∥ R x y ∥) (∥ All2 R xs ys ∥)
      _ _ (correct 0 x y eq_refl eq_refl)
      (fun _ => ih ys (fun k a b => correct (S k) a b)) answer computed).
    split.
    + intro accepted. destruct ((proj1 components) accepted) as [[head] [tail]].
      apply sq. now constructor.
    + intros [related]. inversion related; subst.
      apply (proj2 components). split; now apply sq.
Qed.

Lemma template_compare_list_accepts {X} (check : X -> X -> bool) compare xs ys
  (accepted : forall x y, check x y = true -> compare x y = Some true) :
  forallb2 check xs ys = true -> template_compare_list compare xs ys = Some true.
Proof.
  revert ys. induction xs as [|x xs ih]; intros [|y ys]; cbn [forallb2 template_compare_list];
    try discriminate; [reflexivity|].
  intro checked. apply andb_true_iff in checked as [head tail].
  rw (accepted x y head) /template_and. now apply ih.
Qed.

Definition template_definition_syntax fuel (d e : TemplateBasicAst.def Ast.term) :=
  TemplateSyntacticComparison.template_syntax_equal fuel d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) &&
  TemplateSyntacticComparison.template_syntax_equal fuel d.(TemplateBasicAst.dbody) e.(TemplateBasicAst.dbody) &&
  eqb d.(TemplateBasicAst.rarg) e.(TemplateBasicAst.rarg) &&
  eqb d.(TemplateBasicAst.dname).(binder_relevance) e.(TemplateBasicAst.dname).(binder_relevance).

Lemma template_definition_syntax_refl fuel ds :
  forallb2 (template_definition_syntax fuel) ds ds = true.
Proof.
  induction ds as [|d ds ih]; [reflexivity|].
  cbn [forallb2 template_definition_syntax].
  rw ih. unfold template_definition_syntax.
  now rw !template_syntax_equal_refl !ReflectEq.eqb_refl.
Qed.

Lemma template_compare_block_syntactic fuel infer sort_of compare Γtypes Γbodies ds es :
  forallb2 (template_definition_syntax fuel) ds es = true ->
  template_compare_block (template_compare_typed fuel infer sort_of compare Γtypes)
    (template_compare_typed fuel infer sort_of compare Γbodies) ds es = Some true.
Proof.
  intro checked. unfold template_compare_block.
  assert (types : template_compare_list (fun d e =>
    if Nat.eqb d.(TemplateBasicAst.rarg) e.(TemplateBasicAst.rarg) &&
      eqb d.(TemplateBasicAst.dname).(binder_relevance) e.(TemplateBasicAst.dname).(binder_relevance)
    then template_compare_typed fuel infer sort_of compare Γtypes
      d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) else Some false) ds es = Some true).
  { refine (template_compare_list_accepts (template_definition_syntax fuel) _ ds es _ checked).
    intros d e accepted. unfold template_definition_syntax in accepted.
    repeat rw andb_true_iff in accepted. destruct accepted as [[[type_agrees body_agrees] rarg] annots].
    apply ReflectEq.eqb_eq in rarg. rw rarg Nat.eqb_refl annots /=.
    unfold template_compare_typed. now rw type_agrees. }
  rw types /template_and.
  refine (template_compare_list_accepts (template_definition_syntax fuel) _ ds es _ checked).
  intros d e accepted. unfold template_definition_syntax in accepted.
  repeat rw andb_true_iff in accepted. destruct accepted as [[[type_agrees body_agrees] rarg] annots].
  unfold template_compare_typed. now rw body_agrees.
Qed.

Lemma template_recursive_syntax_components fuel is_cofix ds es k l :
  TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
    (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) = true ->
  k = l /\ forallb2 (template_definition_syntax fuel) ds es = true.
Proof.
  assert (step : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
    (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) =
    if eqb_template_term (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
      (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) then true else
      eqb k l && forallb2 (template_definition_syntax fuel) ds es).
  { destruct is_cofix; reflexivity. }
  rw step. destruct (eqb_template_term _ _) eqn:identical.
  - destruct is_cofix; apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical; injection identical as <- <-;
      intros; split; [reflexivity|apply template_definition_syntax_refl|reflexivity|apply template_definition_syntax_refl].
  - intro checked. apply andb_true_iff in checked as [indices fields].
    apply ReflectEq.eqb_eq in indices. exact (conj indices fields).
Qed.

Lemma template_trans_eta na sa sb A B t :
  trans (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)) =
  Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0].
Proof. cbn [trans]. now rw trans_lift. Qed.

Section Semantics.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_verdict_retype {Γ A B t u answer}
  (atA : typing Σ Γ t A) (atB : typing Σ Γ t B) :
  template_verdict Σ Γ A t u answer <-> template_verdict Σ Γ B t u answer.
Proof.
  unfold template_verdict. split; intros [accept reject]; split.
  - intros yes. destruct (accept yes) as [converted].
    exact (sq (conversion_retype wfΣ converted atB)).
  - intros [converted]. apply reject. exact (sq (conversion_retype wfΣ converted atA)).
  - intros yes. destruct (accept yes) as [converted].
    exact (sq (conversion_retype wfΣ converted atA)).
  - intros [converted]. apply reject. exact (sq (conversion_retype wfΣ converted atB)).
Qed.

Lemma template_verdict_eta {Γ na sa sb A B t u s answer}
  (sorted : ∥ typing Σ Γ (tProd na sa sb A B) (tSort s) ∥)
  (left : ∥ typing Σ Γ t (tProd na sa sb A B) ∥)
  (right : ∥ typing Σ Γ u (tProd na sa sb A B) ∥) :
  template_verdict Σ (Γ ,, vass na sa A) B
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) answer <->
  template_verdict Σ Γ (tProd na sa sb A B) t u answer.
Proof.
  unfold template_verdict. split; intros [accept reject]; split.
  - intros yes. exact (eta_fun_conversion (sq wfΣ) sorted left right (accept yes)).
  - intros converted. apply reject.
    exact (eta_fun_conversion_inverse (sq wfΣ) sorted left right converted).
  - intros yes. exact (eta_fun_conversion_inverse (sq wfΣ) sorted left right (accept yes)).
  - intros converted. apply reject.
    exact (eta_fun_conversion (sq wfΣ) sorted left right converted).
Qed.

(** The parent may be compared at a type different from the exposed product.
    Typing of the left term at both types suffices for retargeting; no equality
    of its original annotation caches is required. *)
Theorem template_compare_step_eta_correct declarations universes head sort_of infer compare neutral
  {Γ T t u na sa sb A B s answer}
  (atT : typing Σ Γ t T)
  (sorted : ∥ typing Σ Γ (tProd na sa sb A B) (tSort s) ∥)
  (left : ∥ typing Σ Γ t (tProd na sa sb A B) ∥)
  (right : ∥ typing Σ Γ u (tProd na sa sb A B) ∥)
  (exposed : head (trans_local Γ) (trans T) = Some (trans (tProd na sa sb A B)))
  (recursive : forall read_sb, sort_of (trans_local (Γ ,, vass na sa A)) (trans B) = Some read_sb -> forall b,
    compare (trans_local (Γ ,, vass na sa A)) (trans B) read_sb
      (trans (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)))
      (trans (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0))) = Some b ->
    template_verdict Σ (Γ ,, vass na sa A) B
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) b)
  parent_sort :
  template_compare_step declarations universes head sort_of infer compare neutral
    (trans_local Γ) (trans T) parent_sort (trans t) (trans u) = Some answer ->
  template_verdict Σ Γ T t u answer.
Proof.
  unfold template_compare_step. rw exposed.
  change (match sort_of (trans_local (Γ ,, vass na sa A)) (trans B) with
    | Some rs => compare (trans_local (Γ ,, vass na sa A)) (trans B) rs
        (Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0])
        (Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0])
    | None => None end = Some answer -> template_verdict Σ Γ T t u answer).
  destruct (sort_of (trans_local (Γ ,, vass na sa A)) (trans B)) as [read_sb|] eqn:read;
    [|discriminate]. intro computed.
  assert (body : template_verdict Σ (Γ ,, vass na sa A) B
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) answer).
  { apply (recursive read_sb eq_refl). now rw !template_trans_eta. }
  pose proof (parent := (proj1 (template_verdict_eta sorted left right)) body).
  destruct left as [left].
  exact ((proj2 (template_verdict_retype atT left)) parent).
Qed.
(** This operation admits independently typed inputs. Conversion of their
    inferred types establishes the common typing needed by term comparison,
    including when that comparison uses proof irrelevance. *)
Theorem template_compare_typed_correct fuel infer sort_of compare
  {Γ t u T A B s answer}
  (atT : typing Σ Γ t T)
  (left_type : typing Σ Γ t A) (right_type : typing Σ Γ u B)
  (sorted : typing Σ Γ A (tSort s))
  (inferred_left : infer (trans_local Γ) (trans t) = Some (trans A))
  (inferred_right : infer (trans_local Γ) (trans u) = Some (trans B))
  (read_sort : sort_of (trans_local Γ) (trans A) = Some s)
  (shortcut : TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true ->
    ∥ cumulSpec0 typing Σ Γ Conv t u T ∥)
  (types : forall b,
    compare (trans_local Γ) (Ast.tSort s) (Sort.super s) (trans A) (trans B) = Some b ->
    template_verdict Σ Γ (tSort s) A B b)
  (terms : typing Σ Γ u A -> forall b,
    compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some b ->
    template_verdict Σ Γ A t u b) :
  template_compare_typed fuel infer sort_of compare (trans_local Γ) (trans t) (trans u) = Some answer ->
  template_verdict Σ Γ T t u answer.
Proof.
  unfold template_compare_typed.
  destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:syntactic.
  - intro computed. injection computed as <-. split; [intro; exact (shortcut eq_refl)|intros; reflexivity].
  - rw inferred_left read_sort inferred_right. intro computed.
    assert (next_correct : ∥ cumulSpec0 typing Σ Γ Conv A B (tSort s) ∥ -> forall b,
      compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some b ->
      (b = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥)).
    { intros [converted] b successful.
      assert (right_at_A : typing Σ Γ u A).
      { eapply type_Cumul; [exact right_type|exact sorted|now apply cumul_Sym]. }
      exact (terms right_at_A b successful). }
    pose proof (components := template_and_spec
      (∥ cumulSpec0 typing Σ Γ Conv A B (tSort s) ∥)
      (∥ cumulSpec0 typing Σ Γ Conv t u A ∥) _ _ types next_correct answer computed).
    unfold template_verdict. split.
    + intro accepted. destruct ((proj1 components) accepted) as [_ [converted]].
      exact (sq (conversion_retype wfΣ converted atT)).
    + intros [converted]. apply (proj2 components).
      pose proof (at_A := conversion_retype wfΣ converted left_type).
      split; [apply sq|exact (sq at_A)].
      exact (chain_conversion_at_sort wfΣ
        (typing_unique wfΣ Γ u A B (cumul_typing wfΣ _ Conv _ _ _ at_A).2 right_type) sorted).
Qed.

End Semantics.

Section Products.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Product components can have different assigned universe sorts. Thus a
    component comparison must not assume the right component already has
    the left component's type before accepting it. *)
Theorem template_products_conversion_iff {Γ na na' sa sa' sb sb' A A' B B' T U}
  (left : typing Σ Γ (tProd na sa sb A B) T)
  (right : typing Σ Γ (tProd na' sa' sb' A' B') U) :
  ∥ cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) (tProd na' sa' sb' A' B') T ∥ <->
  eq_binder_annot na na' /\
    ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ /\
    ∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ∥.
Proof.
  pose proof (inv_left := inversion_tProd (wfΣ := wfΣ) left).
  pose proof (inv_right := inversion_tProd (wfΣ := wfΣ) right).
  pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
  pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
  pose proof (principal_left := type_Prod Σ Γ na A B sa sb inv_left.1 inv_left.2).
  pose proof (principal_right := type_Prod Σ Γ na' A' B' sa' sb' inv_right.1 inv_right.2).
  split.
  - intros [converted].
    pose proof (parts := property1_product_injective hInj Γ na na' sa sa' sb sb' A A' B B'
      _ _ _ principal_left principal_right (conversion_retype wfΣ converted principal_left)).
    split; [exact parts.1|]. split; apply sq; [exact parts.2.2.2.2.2.1|exact parts.2.2.2.2.2.2].
  - intros [annots [[domains] [codomains]]].
    pose proof (sortsA := sort_of_type_unique wfΣ hNorm hInj
      (cumul_typing wfΣ _ Conv _ _ _ domains).2 domain_right).
    pose proof (right_codom := carry_binder (sq wfΣ) annots sortsA
      (sq inv_left.1) (sq inv_right.1) (sq domains) (sq inv_right.2)).
    destruct right_codom as [right_codom].
    pose proof (sortsB := sort_of_type_unique wfΣ hNorm hInj
      (cumul_typing wfΣ _ Conv _ _ _ codomains).2 right_codom).
    exact (prod_conversion (sq wfΣ) (sq left) annots sortsA
      (typing_wf_sort wfΣ domain_right) sortsB (typing_wf_sort wfΣ inv_right.2)
      (sq domains) (sq codomains)).
Qed.
Theorem template_compare_step_products_correct declarations universes head sort_of infer compare neutral
  {Γ na na' sa sa' sb sb' A A' B B' T U assigned answer}
  (left : typing Σ Γ (tProd na sa sb A B) T)
  (right : typing Σ Γ (tProd na' sa' sb' A' B') U)
  (exposed_type : head (trans_local Γ) (trans T) = Some (Ast.tSort assigned))
  (exposed_left : head (trans_local Γ) (trans (tProd na sa sb A B)) = Some (trans (tProd na sa sb A B)))
  (exposed_right : head (trans_local Γ) (trans (tProd na' sa' sb' A' B')) = Some (trans (tProd na' sa' sb' A' B')))
  (domains : forall read_sa, sort_of (trans_local Γ) (trans A) = Some read_sa -> forall b,
    compare (trans_local Γ) (Ast.tSort read_sa) (Sort.super read_sa) (trans A) (trans A') = Some b ->
    template_verdict Σ Γ (tSort sa) A A' b)
  (codomains : eq_binder_annot na na' ->
    ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ ->
    forall read_sb, sort_of (trans_local (Γ ,, vass na sa A)) (trans B) = Some read_sb -> forall b,
    compare (trans_local (Γ ,, vass na sa A)) (Ast.tSort read_sb) (Sort.super read_sb)
      (trans B) (trans B') = Some b ->
    template_verdict Σ (Γ ,, vass na sa A) (tSort sb) B B' b)
  parent_sort :
  template_compare_step declarations universes head sort_of infer compare neutral
    (trans_local Γ) (trans T) parent_sort
    (trans (tProd na sa sb A B)) (trans (tProd na' sa' sb' A' B')) = Some answer ->
  template_verdict Σ Γ T (tProd na sa sb A B) (tProd na' sa' sb' A' B') answer.
Proof.
  unfold template_compare_step. rw exposed_type exposed_left exposed_right.
  change ((if eqb na.(binder_relevance) na'.(binder_relevance) then
    match sort_of (trans_local Γ) (trans A) with
    | Some rs => template_and
        (compare (trans_local Γ) (Ast.tSort rs) (Sort.super rs) (trans A) (trans A'))
        (fun _ => match sort_of (trans_local (Γ ,, vass na sa A)) (trans B) with
          | Some cs => compare (trans_local (Γ ,, vass na sa A))
              (Ast.tSort cs) (Sort.super cs) (trans B) (trans B')
          | None => None end)
    | None => None end
    else Some false) = Some answer ->
    template_verdict Σ Γ T (tProd na sa sb A B) (tProd na' sa' sb' A' B') answer).
  destruct (eqb na.(binder_relevance) na'.(binder_relevance)) eqn:annotations.
  - apply ReflectEq.eqb_eq in annotations.
    destruct (sort_of (trans_local Γ) (trans A)) as [read_sa|] eqn:read_domain; [|discriminate].
    intro computed.
    assert (next_correct : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ -> forall b,
      (match sort_of (trans_local (Γ ,, vass na sa A)) (trans B) with
       | Some cs => compare (trans_local (Γ ,, vass na sa A))
           (Ast.tSort cs) (Sort.super cs) (trans B) (trans B')
       | None => None end) = Some b ->
      (b = true <-> ∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ∥)).
    { intros converted b accepted.
      destruct (sort_of (trans_local (Γ ,, vass na sa A)) (trans B)) as [read_sb|] eqn:read_codom;
        [|discriminate accepted].
      exact (codomains annotations converted read_sb eq_refl b accepted). }
    pose proof (components := template_and_spec
      (∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥)
      (∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ∥)
      _ _ (domains read_sa eq_refl) next_correct answer computed).
    unfold template_verdict. split.
    + intro accepted. apply (proj2 (template_products_conversion_iff left right)).
      exact (conj annotations ((proj1 components) accepted)).
    + intro converted. apply (proj2 components).
      exact (proj2 ((proj1 (template_products_conversion_iff left right)) converted)).
  - intro computed. injection computed as <-. unfold template_verdict. split; [discriminate|].
    intro converted.
    pose proof (annots := (proj1 ((proj1 (template_products_conversion_iff left right)) converted))).
    unfold eq_binder_annot in annots. rw annots ReflectEq.eqb_refl in annotations. discriminate.
Qed.

End Products.

Section RecursiveBlocks.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Definition template_recursive_types Γ (d e : def sort term) : Type :=
  cumulSpec0 typing Σ Γ Conv d.(dtype) e.(dtype) (tSort d.(dsort)) ×
  definition_metadata (Σ := Σ) d e.

(** Successful comparison of all declaration types transports the right
    recursive bodies into the left context, even when their annotations differ. *)
Theorem template_recursive_body_retyping {Γ ds es k d e}
  (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
  (types : ∥ All2 (template_recursive_types Γ) ds es ∥)
  (left_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
  (left_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥)
  (right_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥)
  (at_left : nth_error ds k = Some d) (at_right : nth_error es k = Some e) :
  ∥ typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ∥.
Proof.
  destruct types as [types].
  pose proof (entry := All2_nth_error k d e types at_left at_right).
  assert (contexts : ∥ cumul_ctx Σ (Γ ,,, fix_context ds) (Γ ,,, fix_context es) ∥).
  { apply (fix_contexts_conv (sq wfΣ) left_context). apply sq.
    eapply All2_impl; [exact types|]. intros a b [converted [rarg [annots sorts]]].
    exact (converted, ((cumul_typing wfΣ _ Conv _ _ _ converted).2, (annots, sorts))). }
  destruct left_types as [left_types], left_bodies as [left_bodies], right_bodies as [right_bodies].
  refine (def_body_moved (sq wfΣ) (sq entry.2) contexts left_context _
    (def_type_typing (sq (All_nth_error _ _ _ _ _ left_types at_left)))
    (def_body_typing (sq (All_nth_error _ _ _ _ _ left_bodies at_left))) (sq entry.1)
    (def_body_typing (sq (All_nth_error _ _ _ _ _ right_bodies at_right)))).
  rw !fix_context_length. symmetry. exact (All2_length types).
Qed.

Theorem template_compare_block_correct compare_type compare_body {Γ ds es answer}
  (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
  (left_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
  (right_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ∥)
  (left_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥)
  (right_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥)
  (types_correct : forall k d e, nth_error ds k = Some d -> nth_error es k = Some e -> forall b,
    compare_type (trans d.(dtype)) (trans e.(dtype)) = Some b ->
    template_verdict Σ Γ (tSort d.(dsort)) d.(dtype) e.(dtype) b)
  (bodies_correct : forall k d e, nth_error ds k = Some d -> nth_error es k = Some e ->
    ∥ typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ∥ -> forall b,
    compare_body (trans d.(dbody)) (trans e.(dbody)) = Some b ->
    template_verdict Σ (Γ ,,, fix_context ds) (lift0 #|fix_context ds| d.(dtype)) d.(dbody) e.(dbody) b) :
  template_compare_block compare_type compare_body
    (map template_erased_definition ds) (map template_erased_definition es) = Some answer ->
  (answer = true <->
    ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_sort Σ Conv) Γ ds es ∥).
Proof.
  unfold template_compare_block. rw !template_compare_list_map.
  cbn [template_erased_definition].
  assert (type_pass : forall b,
    template_compare_list (fun d e =>
      if Nat.eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)
      then compare_type (trans d.(dtype)) (trans e.(dtype)) else Some false) ds es = Some b ->
    (b = true <-> ∥ All2 (template_recursive_types Γ) ds es ∥)).
  { apply template_compare_list_spec. intros k d e at_left at_right b.
    destruct (Nat.eqb d.(rarg) e.(rarg) &&
      eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)) eqn:metadata.
    - apply andb_true_iff in metadata as [rarg annots].
      apply Nat.eqb_eq in rarg. apply ReflectEq.eqb_eq in annots.
      intro computed. split.
      + intro accepted.
        destruct ((proj1 (types_correct k d e at_left at_right b computed)) accepted) as [converted].
        destruct right_types as [right_types].
        destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ right_types at_right))) as [right_sorted].
        apply sq. split; [exact converted|].
        split; [exact rarg|]. split; [exact annots|].
        exact (sort_of_type_unique wfΣ hNorm hInj
          (cumul_typing wfΣ _ Conv _ _ _ converted).2 right_sorted).
      + intros [[converted meta]].
        exact ((proj2 (types_correct k d e at_left at_right b computed)) (sq converted)).
    - intro computed. injection computed as <-. split; [discriminate|].
      intros [[converted [rarg [annots sorts]]]].
      unfold eq_binder_annot in annots. rw rarg annots Nat.eqb_refl ReflectEq.eqb_refl in metadata.
      discriminate. }
  assert (body_pass : ∥ All2 (template_recursive_types Γ) ds es ∥ -> forall b,
    template_compare_list (fun d e => compare_body (trans d.(dbody)) (trans e.(dbody))) ds es = Some b ->
    (b = true <-> ∥ All2 (fun d e => cumulSpec0 typing Σ (Γ ,,, fix_context ds) Conv
      d.(dbody) e.(dbody) (lift0 #|fix_context ds| d.(dtype))) ds es ∥)).
  { intro accepted. apply template_compare_list_spec. intros k d e at_left at_right.
    exact (bodies_correct k d e at_left at_right
      (template_recursive_body_retyping left_context accepted left_types left_bodies right_bodies at_left at_right)). }
  intro computed.
  pose proof (components := template_and_spec _ _ _ _ type_pass body_pass answer computed).
  split.
  - intro accepted. destruct ((proj1 components) accepted) as [[types] [bodies]].
    apply sq. unfold cumul_mfixpoint.
    eapply All2_impl; [exact (All2_prod _ _ _ _ types bodies)|].
    intros d e [[converted [rarg [annots sorts]]] body].
    exact (converted, (body, (rarg, (annots, sorts)))).
  - intros [converted]. apply (proj2 components). split; apply sq.
    + eapply All2_impl; [exact converted|].
      intros d e [types [bodies [rarg [annots sorts]]]].
      exact (types, (rarg, (annots, sorts))).
    + eapply All2_impl; [exact converted|]. intros d e entry. exact entry.2.1.
Qed.

End RecursiveBlocks.

Definition template_recursive_source is_cofix ds k :=
  if is_cofix then tCoFix ds k else tFix ds k.

Lemma template_recursive_agreement_iff {cf : checker_flags} {Σ Γ} is_cofix ds es k l :
  ∥ declarative_neutral_agree Σ Γ (template_recursive_source is_cofix ds k)
      (template_recursive_source is_cofix es l) ∥ <->
  k = l /\ ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    (compare_sort Σ Conv) Γ ds es ∥.
Proof.
  destruct is_cofix; cbn [template_recursive_source]; split.
  - intros [agree]. destruct (declarative_neutral_cofix_left agree) as [es' [same blocks]].
    injection same as <- <-. split; [reflexivity|exact (sq blocks)].
  - intros [<- [blocks]]. apply sq. now constructor.
  - intros [agree]. destruct (declarative_neutral_fix_left agree) as [es' [same blocks]].
    injection same as <- <-. split; [reflexivity|exact (sq blocks)].
  - intros [<- [blocks]]. apply sq. now constructor.
Qed.

(** The neutral recursion asks for head agreement, including at a function
    type. Conversion injectivity at a positive result type is used at the
    parent application, rather than asserted for these bare recursive heads. *)
Theorem template_compare_recursive_agreement_correct declarations universes fuel
  {cf : checker_flags} {Σ Γ} is_cofix ds es k l
  (blocks : forall b,
    template_compare_block
      (template_compare_typed fuel (template_infer declarations universes fuel)
        (template_sort declarations universes fuel)
        (template_compare_with fuel (template_compare_worker declarations universes fuel)) (trans_local Γ))
      (template_compare_typed fuel (template_infer declarations universes fuel)
        (template_sort declarations universes fuel)
        (template_compare_with fuel (template_compare_worker declarations universes fuel))
        (template_fix_context (map template_erased_definition ds) ++ trans_local Γ))
      (map template_erased_definition ds) (map template_erased_definition es) = Some b ->
    (b = true <-> ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_sort Σ Conv) Γ ds es ∥)) :
  forall b,
  template_compare_neutral declarations universes (S fuel) (trans_local Γ)
    (trans (template_recursive_source is_cofix ds k))
    (trans (template_recursive_source is_cofix es l)) = Some b ->
  (b = true <-> ∥ declarative_neutral_agree Σ Γ (template_recursive_source is_cofix ds k)
    (template_recursive_source is_cofix es l) ∥).
Proof.
  intros b.
  assert (step : template_compare_neutral declarations universes (S fuel) (trans_local Γ)
    (trans (template_recursive_source is_cofix ds k))
    (trans (template_recursive_source is_cofix es l)) =
    if TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (template_recursive_source is_cofix ds k)) (trans (template_recursive_source is_cofix es l))
    then Some true else if Nat.eqb k l then
      template_compare_block
        (template_compare_typed fuel (template_infer declarations universes fuel)
          (template_sort declarations universes fuel)
          (template_compare_with fuel (template_compare_worker declarations universes fuel)) (trans_local Γ))
        (template_compare_typed fuel (template_infer declarations universes fuel)
          (template_sort declarations universes fuel)
          (template_compare_with fuel (template_compare_worker declarations universes fuel))
          (template_fix_context (map template_erased_definition ds) ++ trans_local Γ))
        (map template_erased_definition ds) (map template_erased_definition es)
    else Some false).
  { destruct is_cofix; reflexivity. }
  rw step.
  destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (template_recursive_source is_cofix ds k)) (trans (template_recursive_source is_cofix es l))) eqn:syntactic.
  - intro computed. injection computed as <-. split; [intro accepted|intros; reflexivity].
    assert (fields : k = l /\ forallb2 (template_definition_syntax fuel)
      (map template_erased_definition ds) (map template_erased_definition es) = true).
    { apply (template_recursive_syntax_components fuel is_cofix).
      destruct is_cofix; exact syntactic. }
    apply (proj2 (template_recursive_agreement_iff is_cofix ds es k l)).
    split; [exact (proj1 fields)|].
    refine ((proj1 (blocks true _)) eq_refl).
    apply template_compare_block_syntactic. exact (proj2 fields).

  - destruct (Nat.eqb k l) eqn:indices.
    + apply Nat.eqb_eq in indices. intro computed.
      pose proof (compared := blocks b computed). split.
      * intro accepted. apply (proj2 (template_recursive_agreement_iff is_cofix ds es k l)).
        exact (conj indices ((proj1 compared) accepted)).
      * intro agreed. apply (proj2 compared).
        exact (proj2 ((proj1 (template_recursive_agreement_iff is_cofix ds es k l)) agreed)).
    + intro computed. injection computed as <-. split; [discriminate|].
      intro agreed. pose proof (same := proj1 ((proj1 (template_recursive_agreement_iff is_cofix ds es k l)) agreed)).
      subst l. now rw Nat.eqb_refl in indices.
Qed.

Section RecursiveAlgorithm.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (fuel : nat).

Let compare_at := template_compare_typed fuel (template_infer declarations universes fuel)
  (template_sort declarations universes fuel)
  (template_compare_with fuel (template_compare_worker declarations universes fuel)).

Theorem template_compare_recursive_correct {Γ ds es k l T U} is_cofix
  (left : ∥ typing Σ Γ (template_recursive_source is_cofix ds k) T ∥)
  (right : ∥ typing Σ Γ (template_recursive_source is_cofix es l) U ∥)
  (types_correct : forall n d e, nth_error ds n = Some d -> nth_error es n = Some e -> forall b,
    compare_at (trans_local Γ) (trans d.(dtype)) (trans e.(dtype)) = Some b ->
    template_verdict Σ Γ (tSort d.(dsort)) d.(dtype) e.(dtype) b)
  (bodies_correct : forall n d e, nth_error ds n = Some d -> nth_error es n = Some e ->
    ∥ typing Σ (Γ ,,, fix_context ds) e.(dbody) (lift0 #|fix_context ds| d.(dtype)) ∥ -> forall b,
    compare_at (trans_local (Γ ,,, fix_context ds)) (trans d.(dbody)) (trans e.(dbody)) = Some b ->
    template_verdict Σ (Γ ,,, fix_context ds) (lift0 #|fix_context ds| d.(dtype)) d.(dbody) e.(dbody) b) :
  forall b,
  template_compare_neutral declarations universes (S fuel) (trans_local Γ)
    (trans (template_recursive_source is_cofix ds k))
    (trans (template_recursive_source is_cofix es l)) = Some b ->
  (b = true <-> ∥ declarative_neutral_agree Σ Γ (template_recursive_source is_cofix ds k)
    (template_recursive_source is_cofix es l) ∥).
Proof.
  assert (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥).
  { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) left)|exact (fix_block_context_wf (sq wfΣ) left)]. }
  assert (left_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ×
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
  { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) left)|exact (fix_block_data (sq wfΣ) left)]. }
  assert (right_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ×
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
  { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) right)|exact (fix_block_data (sq wfΣ) right)]. }
  assert (context_trans : trans_local (Γ ,,, fix_context ds) =
    template_fix_context (map template_erased_definition ds) ++ trans_local Γ).
  { change (map trans_decl (fix_context ds ++ Γ) =
      template_fix_context (map template_erased_definition ds) ++ trans_local Γ). rw map_app.
    change (trans_local (fix_context ds) ++ trans_local Γ =
      template_fix_context (map template_erased_definition ds) ++ trans_local Γ). now rw trans_fix_context. }
  apply template_compare_recursive_agreement_correct.
  intros b computed.
  refine (template_compare_block_correct wfΣ hInj hNorm _ _ left_context
    (map_squash fst left_data) (map_squash fst right_data)
    (map_squash snd left_data) (map_squash snd right_data) types_correct _ computed).
  intros n d e at_left at_right typed b0 successful.
  apply (bodies_correct n d e at_left at_right typed b0).
  now rw context_trans.
Qed.
End RecursiveAlgorithm.

Section Certified.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Theorem template_verdict_certified {Γ t u A s answer}
  (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
  (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
  template_verdict Σ Γ A t u answer <->
  answer = conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison left right sorted).
Proof.
  unfold template_verdict.
  pose proof (isconv_term_view_iff wfΣ hInj hNorm hComparison left right sorted) as certified.
  split.
  - intros [forward backward].
    destruct answer; destruct (conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison left right sorted));
      try reflexivity; exfalso.
    + pose proof (certified.2 (forward eq_refl)). discriminate.
    + pose proof (backward (certified.1 eq_refl)). discriminate.
  - intro equal. rw equal. split; [exact certified.1|exact certified.2].
Qed.
End Certified.

(** Fuel bounds for eta compose independently of the semantic argument. *)
Lemma template_compare_step_eta_eventually declarations universes head sort_of infer compare neutral
  Γ T parent_sort t u na A B read_sb answer :
  eventually (fun fuel => head fuel Γ T = Some (Ast.tProd na A B)) ->
  eventually (fun fuel => sort_of fuel (Ast.Env.vass na A :: Γ) B = Some read_sb) ->
  eventually (fun fuel => compare fuel (Ast.Env.vass na A :: Γ) B read_sb
    (Ast.mkApps (Ast.lift 1 0 t) [Ast.tRel 0])
    (Ast.mkApps (Ast.lift 1 0 u) [Ast.tRel 0]) = Some answer) ->
  eventually (fun fuel => template_compare_step declarations universes (head fuel) (sort_of fuel)
    (infer fuel) (compare fuel) (neutral fuel) Γ T parent_sort t u = Some answer).
Proof.
  intros exposed read compared.
  destruct (eventually_pair _ _ exposed (eventually_pair _ _ read compared)) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [exposed' [read' compared']].
  unfold template_compare_step. now rw exposed' read'.
Qed.

(** A rejecting prefix needs no bound for the comparisons it skips. *)
Lemma template_and_eventually first next :
  {b : bool & eventually (fun fuel => first fuel = Some b)} ->
  (eventually (fun fuel => first fuel = Some true) ->
    {b : bool & eventually (fun fuel => next fuel = Some b)}) ->
  {b : bool & eventually (fun fuel => template_and (first fuel) (fun _ => next fuel) = Some b)}.
Proof.
  intros [[|] first_total] next_total.
  - destruct (next_total first_total) as [b next_complete]. exists b.
    destruct (eventually_pair _ _ first_total next_complete) as [bound complete].
    exists bound. intros fuel enough. destruct (complete fuel enough) as [head tail].
    now rw head /template_and tail.
  - exists false. destruct first_total as [bound complete].
    exists bound. intros fuel enough. now rw (complete fuel enough).
Qed.

Lemma template_compare_list_eventually {X} (compare : nat -> X -> X -> option bool) xs ys :
  (forall k x y, nth_error xs k = Some x -> nth_error ys k = Some y ->
    {b : bool & eventually (fun fuel => compare fuel x y = Some b)}) ->
  {b : bool & eventually (fun fuel => template_compare_list (compare fuel) xs ys = Some b)}.
Proof.
  revert ys. induction xs as [|x xs ih]; intros [|y ys] complete.
  - exists true. exists 0. reflexivity.
  - exists false. exists 0. reflexivity.
  - exists false. exists 0. reflexivity.
  - apply template_and_eventually.
    + exact (complete 0 x y eq_refl eq_refl).
    + intro accepted. apply ih. intros k a b. exact (complete (S k) a b).
Qed.

Lemma template_compare_block_eventually compare_type compare_body ds es :
  let type_pass := fun fuel => template_compare_list (fun d e =>
    if Nat.eqb d.(TemplateBasicAst.rarg) e.(TemplateBasicAst.rarg) &&
      eqb d.(TemplateBasicAst.dname).(binder_relevance) e.(TemplateBasicAst.dname).(binder_relevance)
    then compare_type fuel d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) else Some false) ds es in
  (forall k d e, nth_error ds k = Some d -> nth_error es k = Some e ->
    {b : bool & eventually (fun fuel => compare_type fuel d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) = Some b)}) ->
  (eventually (fun fuel => type_pass fuel = Some true) ->
    forall k d e, nth_error ds k = Some d -> nth_error es k = Some e ->
    {b : bool & eventually (fun fuel => compare_body fuel d.(TemplateBasicAst.dbody) e.(TemplateBasicAst.dbody) = Some b)}) ->
  {b : bool & eventually (fun fuel => template_compare_block (compare_type fuel) (compare_body fuel) ds es = Some b)}.
Proof.
  intros type_pass types_total bodies_total.
  apply template_and_eventually.
  - apply template_compare_list_eventually. intros k d e at_left at_right.
    destruct (Nat.eqb d.(TemplateBasicAst.rarg) e.(TemplateBasicAst.rarg) &&
      eqb d.(TemplateBasicAst.dname).(binder_relevance) e.(TemplateBasicAst.dname).(binder_relevance)).
    + exact (types_total k d e at_left at_right).
    + exists false. exists 0. reflexivity.
  - intro accepted. apply template_compare_list_eventually. exact (bodies_total accepted).
Qed.

Definition template_recursive_block declarations universes fuel Γ ds es :=
  template_compare_block
    (template_compare_typed fuel (template_infer declarations universes fuel)
      (template_sort declarations universes fuel)
      (template_compare_with fuel (template_compare_worker declarations universes fuel)) Γ)
    (template_compare_typed fuel (template_infer declarations universes fuel)
      (template_sort declarations universes fuel)
      (template_compare_with fuel (template_compare_worker declarations universes fuel))
      (template_fix_context ds ++ Γ)) ds es.

Lemma template_compare_neutral_recursive_step declarations universes fuel Γ is_cofix ds es k l :
  template_compare_neutral declarations universes (S fuel) Γ
    (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
    (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) =
  if TemplateSyntacticComparison.template_syntax_equal (S fuel)
      (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
      (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) then Some true
  else if Nat.eqb k l then template_recursive_block declarations universes fuel Γ ds es else Some false.
Proof. destruct is_cofix; reflexivity. Qed.

(** An early syntactic acceptance cannot upset an eventual block verdict:
    its field comparisons make the block itself accept at the same fuel. *)
Lemma template_compare_recursive_eventually declarations universes Γ is_cofix ds es k l answer :
  eventually (fun fuel => template_recursive_block declarations universes fuel Γ ds es = Some answer) ->
  eventually (fun fuel => template_compare_neutral declarations universes fuel Γ
    (if is_cofix then Ast.tCoFix ds k else Ast.tFix ds k)
    (if is_cofix then Ast.tCoFix es l else Ast.tFix es l) = Some (Nat.eqb k l && answer)).
Proof.
  intros [bound complete]. exists (S bound). intros [|fuel] enough; [lia|].
  rw template_compare_neutral_recursive_step.
  destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _) eqn:syntactic.
  - destruct (template_recursive_syntax_components fuel is_cofix ds es k l syntactic) as [indices fields].
    subst l. rw Nat.eqb_refl /=.
    assert (accepted : template_recursive_block declarations universes fuel Γ ds es = Some true).
    { unfold template_recursive_block. now apply template_compare_block_syntactic. }
    rw (complete fuel ltac:(lia)) in accepted. now injection accepted as ->.
  - destruct (Nat.eqb k l); [exact (complete fuel ltac:(lia))|reflexivity].
Qed.
