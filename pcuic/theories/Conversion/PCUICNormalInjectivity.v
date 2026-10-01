(* Distributed under the terms of the MIT license. *)
(** Property 1 for weak-head normal types in the fully annotated syntax. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICEquality PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.

(** These existing proofs concern the typing-certified relation.
    Computational normalization is defined independently in [PCUICDeepNormal]. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
Import TypingCertificates.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Both endpoints are sorted at the index of the comparison. *)
Definition sconv_pb {cf : checker_flags} (Σ : global_env_ext) Γ pb A B s : Type :=
  typing Σ Γ A (tSort s) × typing Σ Γ B (tSort s) ×
    cumulSpec0 typing Σ Γ pb A B (tSort s).

Definition sconv {cf : checker_flags} (Σ : global_env_ext) Γ A B s : Type :=
  sconv_pb Σ Γ Conv A B s.

Definition sconv_left {cf : checker_flags} {Σ Γ pb A B s}
    (h : sconv_pb Σ Γ pb A B s) : typing Σ Γ A (tSort s) := h.1.
Definition sconv_right {cf : checker_flags} {Σ Γ pb A B s}
    (h : sconv_pb Σ Γ pb A B s) : typing Σ Γ B (tSort s) := h.2.1.
Definition sconv_conv {cf : checker_flags} {Σ Γ pb A B s}
    (h : sconv_pb Σ Γ pb A B s) :
    cumulSpec0 typing Σ Γ pb A B (tSort s) := h.2.2.

(** The four possible shapes of two agreeing weak-head normal types.  Stored
    product sorts are shared, as in [cumul_Prod]; saturated inductive arguments
    are compared along the declared telescope, as in [cumul_Ind]. *)
Inductive deep_type_ctor_agree {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (pb : conv_pb) : term -> term -> Type :=
| dtca_Sort s s' :
    wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ pb s s' ->
    deep_type_ctor_agree Σ Γ pb (tSort s) (tSort s')
(* The two products' stored sorts are COMPARED, exactly as [cumul_Prod]
   compares them.  Sharing them, which this rule used to do, made [Property1]
   false: [cumul_Prod] relates two products carrying distinct comparable sorts,
   and then no constructor here applied, since [dtca_ne] wants both sides
   neutral.  See [PCUICProductSortAgreement] and [TO_REVIEW.md]. *)
| dtca_Prod na na' sA sA' sB sB' A A' B B' :
    eq_binder_annot na na' ->
    compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
    compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
    sconv Σ Γ A A' sA ->
    sconv_pb Σ (Γ ,, vass na sA A) pb B B' sB ->
    deep_type_ctor_agree Σ Γ pb
      (tProd na sA sB A B) (tProd na' sA' sB' A' B')
| dtca_Ind i u u' args args' mdecl idecl :
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ args args' (List.rev (ind_telescope mdecl idecl u)) ->
    deep_type_ctor_agree Σ Γ pb (tInd i u args) (tInd i u' args')
| dtca_ne A B s :
    whne Σ Γ A -> whne Σ Γ B -> sconv Σ Γ A B s ->
    deep_type_ctor_agree Σ Γ pb A B.
Derive Signature for deep_type_ctor_agree.

(** This is the single Property 1 hypothesis used by conversion soundness.
    It is a statement, with no global axiom or normalization premise. *)
Definition DeepTypeCtorInjStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
  forall Γ pb A B s s' S,
    whnf Σ Γ A -> whnf Σ Γ B ->
    typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
    cumulSpec0 typing Σ Γ pb A B (tSort S) ->
    deep_type_ctor_agree Σ Γ pb A B.

Definition Property1 {cf : checker_flags} (Σ : global_env_ext) : Type :=
  DeepTypeCtorInjStatement Σ.

Lemma deep_whne_not_sort {cf : checker_flags} Σ Γ s :
  whne Σ Γ (tSort s) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_product {cf : checker_flags} Σ Γ na sA sB A B :
  whne Σ Γ (tProd na sA sB A B) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_ind {cf : checker_flags} Σ Γ i u args :
  whne Σ Γ (tInd i u args) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_sort_agreement {cf : checker_flags} {Σ Γ pb s s'} :
  deep_type_ctor_agree Σ Γ pb (tSort s) (tSort s') ->
  compare_sort Σ pb s s'.
Proof.
  intro h. dependent destruction h.
  - assumption.
  - exfalso. now eapply deep_whne_not_sort.
Qed.

Lemma deep_product_agreement {cf : checker_flags}
    {Σ Γ pb na na' sA sA' sB sB' A A' B B'} :
  deep_type_ctor_agree Σ Γ pb
    (tProd na sA sB A B) (tProd na' sA' sB' A' B') ->
  eq_binder_annot na na' ×
    compare_sort Σ Conv sA sA' × wf_sort Σ sA' ×
    compare_sort Σ Conv sB sB' × wf_sort Σ sB' ×
    sconv Σ Γ A A' sA ×
    sconv_pb Σ (Γ ,, vass na sA A) pb B B' sB.
Proof.
  intro h. dependent destruction h.
  - exact (e, (c, (w, (c0, (w0, (s, s0)))))).
  - exfalso. now eapply deep_whne_not_product.
Qed.

Lemma deep_product_agreement_left {cf : checker_flags}
    {Σ Γ pb na sA sB A B Y} :
  deep_type_ctor_agree Σ Γ pb (tProd na sA sB A B) Y ->
  ∑ na' sA' sB' A' B',
    (Y = tProd na' sA' sB' A' B') × eq_binder_annot na na' ×
      compare_sort Σ Conv sA sA' × wf_sort Σ sA' ×
      compare_sort Σ Conv sB sB' × wf_sort Σ sB' ×
      sconv Σ Γ A A' sA ×
      sconv_pb Σ (Γ ,, vass na sA A) pb B B' sB.
Proof.
  intro h. dependent destruction h.
  - exists na', sA', sB', A', B'.
    exact (eq_refl, (e, (c, (w, (c0, (w0, (s, s0))))))).
  - exfalso. now eapply deep_whne_not_product.
Qed.

Lemma deep_ind_agreement_left {cf : checker_flags}
    {Σ Γ pb i u args Y} :
  deep_type_ctor_agree Σ Γ pb (tInd i u args) Y ->
  ∑ u' args' mdecl idecl,
    (Y = tInd i u' args') × declared_inductive Σ i mdecl idecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance (compare_universe Σ Conv) u u' ×
      cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
        Γ args args' (List.rev (ind_telescope mdecl idecl u)).
Proof.
  intro h. dependent destruction h.
  - exists u', args', mdecl, idecl.
    exact (eq_refl, (d, (c, (c0, (c1, c2))))).
  - exfalso. now eapply deep_whne_not_ind.
Qed.

Section Property1Consequences.
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (hInj : Property1 Σ).

Lemma property1_sort Γ pb s s' r r' S :
  whnf Σ Γ (tSort s) -> whnf Σ Γ (tSort s') ->
  typing Σ Γ (tSort s) (tSort r) ->
  typing Σ Γ (tSort s') (tSort r') ->
  cumulSpec0 typing Σ Γ pb (tSort s) (tSort s') (tSort S) ->
  compare_sort Σ pb s s'.
Proof.
  intros w w' ht ht' hc.
  exact (deep_sort_agreement (hInj Γ pb _ _ r r' S w w' ht ht' hc)).
Qed.

Lemma property1_product_left Γ pb na sA sB A B Y r r' S :
  whnf Σ Γ (tProd na sA sB A B) -> whnf Σ Γ Y ->
  typing Σ Γ (tProd na sA sB A B) (tSort r) ->
  typing Σ Γ Y (tSort r') ->
  cumulSpec0 typing Σ Γ pb (tProd na sA sB A B) Y (tSort S) ->
  ∑ na' sA' sB' A' B',
    (Y = tProd na' sA' sB' A' B') × eq_binder_annot na na' ×
      compare_sort Σ Conv sA sA' × wf_sort Σ sA' ×
      compare_sort Σ Conv sB sB' × wf_sort Σ sB' ×
      sconv Σ Γ A A' sA ×
      sconv_pb Σ (Γ ,, vass na sA A) pb B B' sB.
Proof.
  intros w w' ht ht' hc.
  exact (deep_product_agreement_left
    (hInj Γ pb _ _ r r' S w w' ht ht' hc)).
Qed.

Lemma property1_ind_left Γ pb i u args Y r r' S :
  whnf Σ Γ (tInd i u args) -> whnf Σ Γ Y ->
  typing Σ Γ (tInd i u args) (tSort r) ->
  typing Σ Γ Y (tSort r') ->
  cumulSpec0 typing Σ Γ pb (tInd i u args) Y (tSort S) ->
  ∑ u' args' mdecl idecl,
    (Y = tInd i u' args') × declared_inductive Σ i mdecl idecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance (compare_universe Σ Conv) u u' ×
      cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
        Γ args args' (List.rev (ind_telescope mdecl idecl u)).
Proof.
  intros w w' ht ht' hc.
  exact (deep_ind_agreement_left
    (hInj Γ pb _ _ r r' S w w' ht ht' hc)).
Qed.
(** Injectivity of the product former, with the two weak head normality
    premises discharged: a product IS weak head normal.  This is the shape a
    consumer that already holds two products wants, and it keeps the
    certificate's [whnf] inside this file. *)
Lemma property1_product_injective Γ na na' sA sA' sB sB' A A' B B' r r' S :
  typing Σ Γ (tProd na sA sB A B) (tSort r) ->
  typing Σ Γ (tProd na' sA' sB' A' B') (tSort r') ->
  cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na' sA' sB' A' B') (tSort S) ->
  eq_binder_annot na na' ×
    compare_sort Σ Conv sA sA' × wf_sort Σ sA' ×
    compare_sort Σ Conv sB sB' × wf_sort Σ sB' ×
    cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ×
    cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB).
Proof.
  intros ht ht' hc.
  destruct (property1_product_left Γ Conv na sA sB A B
    (tProd na' sA' sB' A' B') r r' S
    (dn_whnf_prod _ _ _ _ _ _ _) (dn_whnf_prod _ _ _ _ _ _ _) ht ht' hc)
    as [na0 [sA0 [sB0 [A0 [B0 [e [en [ca [wa [cb [wb [sa sb]]]]]]]]]]]].
  injection e as e1 e2 e3 e4 e5. subst na0 sA0 sB0 A0 B0.
  exact (en, (ca, (wa, (cb, (wb, (sa.2.2, sb.2.2)))))).
Qed.

(** Injectivity of an applied inductive, with the two weak head normality
    premises discharged: a [tInd] node IS weak head normal.  The walk it
    returns compares the two argument lists along the inductive's telescope,
    which is what a consumer that has to align a constructor's parameters with
    an eliminator's needs. *)
Lemma property1_ind_injective Γ i u u' args args' r r' S :
  typing Σ Γ (tInd i u args) (tSort r) ->
  typing Σ Γ (tInd i u' args') (tSort r') ->
  cumulSpec0 typing Σ Γ Conv (tInd i u args) (tInd i u' args') (tSort S) ->
  ∑ mdecl idecl,
    declared_inductive Σ i mdecl idecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance (compare_universe Σ Conv) u u' ×
      cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
        Γ args args' (List.rev (ind_telescope mdecl idecl u)).
Proof.
  intros ht ht' hc.
  destruct (property1_ind_left Γ Conv i u args (tInd i u' args') r r' S
    (dn_whnf_ind _ _ _ _ _) (dn_whnf_ind _ _ _ _ _) ht ht' hc)
    as [u0 [args0 [md [id [e [hd [cu [cu' [ce cw]]]]]]]]].
  injection e as e1 e2. subst u0 args0.
  exists md, id. exact (hd, (cu, (cu', (ce, cw)))).
Qed.

(** A product and an applied inductive are never convertible: both are weak head
    normal, so [Property1] applies, and no case of [deep_type_ctor_agree]
    relates the two formers.  The two orientations are what an arity walk needs
    when the declared chain runs out of binders, or has one too many. *)
Lemma property1_prod_not_ind Γ na sA sB A B i u l r r' S :
  typing Σ Γ (tProd na sA sB A B) (tSort r) ->
  typing Σ Γ (tInd i u l) (tSort r') ->
  cumulSpec0 typing Σ Γ Conv (tProd na sA sB A B) (tInd i u l) (tSort S) ->
  False.
Proof.
  intros ht ht' hc.
  destruct (property1_product_left Γ Conv na sA sB A B (tInd i u l) r r' S
    (dn_whnf_prod _ _ _ _ _ _ _) (dn_whnf_ind _ _ _ _ _) ht ht' hc)
    as [na' [sA' [sB' [A' [B' [e _]]]]]].
  discriminate e.
Qed.

Lemma property1_ind_not_prod Γ i u l na sA sB A B r r' S :
  typing Σ Γ (tInd i u l) (tSort r) ->
  typing Σ Γ (tProd na sA sB A B) (tSort r') ->
  cumulSpec0 typing Σ Γ Conv (tInd i u l) (tProd na sA sB A B) (tSort S) ->
  False.
Proof.
  intros ht ht' hc.
  destruct (property1_ind_left Γ Conv i u l (tProd na sA sB A B) r r' S
    (dn_whnf_ind _ _ _ _ _) (dn_whnf_prod _ _ _ _ _ _ _) ht ht' hc)
    as [u' [l' [md [id [e _]]]]].
  discriminate e.
Qed.

(** Two convertible applied inductives are applications of the SAME inductive,
    which is the step that identifies a cofixpoint's declared family with the
    one its application is used at. *)
Lemma property1_ind_same Γ i j u u' l l' r r' S :
  typing Σ Γ (tInd i u l) (tSort r) ->
  typing Σ Γ (tInd j u' l') (tSort r') ->
  cumulSpec0 typing Σ Γ Conv (tInd i u l) (tInd j u' l') (tSort S) ->
  i = j.
Proof.
  intros ht ht' hc.
  destruct (property1_ind_left Γ Conv i u l (tInd j u' l') r r' S
    (dn_whnf_ind _ _ _ _ _) (dn_whnf_ind _ _ _ _ _) ht ht' hc)
    as [u0 [l0 [md [id [e _]]]]].
  now injection e as e1 e2.
Qed.

End Property1Consequences.
