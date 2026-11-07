(* Distributed under the terms of the MIT license. *)
(** * Congruence and eta for the conversion view

    Component typings put both endpoints of a recursive comparison at one
    assigned type. Assembly rules build the node's conversion from successful
    component comparisons. The inverse rules for function and record eta
    carry conversion back to applications and dependent field telescopes, so
    refuting one of those components refutes the original pair. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICAlphaAdmissible
  PCUICConversionBoundary PCUICTelescopeWf PCUICLiftSubst PCUICAnnotatedProjection
  PCUICSubslet PCUICSubstitution PCUICContextSubst PCUICCtxInst PCUICAnnotatedBeta
  PCUICBranchInstantiation PCUICIrrelevantIota PCUICAnnotatedSpine
  PCUICGlobalEnv
  PCUICAnnotatedTypingBoundary
  PCUICOnFreeVars PCUICSigmaCalculus PCUICAnnotatedTypingUnique
  PCUICCaseInstantiation PCUICAnnotatedCumulTyping
  PCUICEquality.
From MetaRocq.SafeChecker Require Import PCUICCaseParameters.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningEnvTyp
  PCUICClosedTyp
  PCUICSubstCongr
  PCUICWeakeningTyp
  PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICInstConv
  PCUICUnivSubstitutionConv
  PCUICAlphaCase PCUICComputationalNormalComparison
  PCUICComputationalNormalCertification PCUICComputationalNormalSound
  PCUICDeepNormal PCUICNormalForms PCUICNormalInjectivity PCUICNormalSound
  PCUICConstructorObserver PCUICNormalComparisonSteps.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Congruence.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (hNorm : ∥ PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ ∥).

(** The two decisions the application view needs.  [decide_reflected] of the
    search layer is downstream of the view, so they are taken here. *)
Definition wf_sort_dec (s : sort) : {wf_sort Σ s} + {~ wf_sort Σ s}.
Proof.
  destruct (wf_sortb Σ s) eqn:e.
  - left. destruct (wf_sort_reflect Σ (s := s)); congruence.
  - right. destruct (wf_sort_reflect Σ (s := s)); congruence.
Defined.

Definition eq_binder_annot_dec {A B} (b : binder_annot A) (b' : binder_annot B) :
    {eq_binder_annot b b'} + {~ eq_binder_annot b b'} :=
  Classes.eq_dec b.(binder_relevance) b'.(binder_relevance).

(** A sort is typed by its successor wherever the context is well formed. *)
Lemma sort_of_sort_typing {Γ s} (wfΓ : ∥ wf_local Σ Γ ∥) (ws : wf_sort Σ s) :
  ∥ typing Σ Γ (tSort s) (tSort (Sort.super s)) ∥.
Proof. destruct wfΓ as [w]. exact (sq (type_Sort Σ Γ s w ws)). Qed.

(** The context of a typing, as a proposition. *)
Lemma typing_context {Γ t A} (h : ∥ typing Σ Γ t A ∥) : ∥ wf_local Σ Γ ∥.
Proof. destruct h as [h0]. exact (sq (typing_wf_local h0)). Qed.

(** ** Retargeting, which every node's right endpoint needs

    A node stores its own annotations, so the right endpoint's parts are typed
    at the RIGHT node's sorts and under the RIGHT node's binder, while a
    recursive call needs both endpoints at ONE type. Two moves cover every
    node, and each node's preparers are then just field extraction:

    - a sort is moved along the comparison the view has already decided;
    - a binder is moved along the domains' conversion, which is the premise
      that comparison was for.

    Neither move is available to an untyped conversion, and neither is needed
    by one. They are the price of comparing stored annotations, and they are
    paid in [Prop]. *)

Definition retarget_sort {Γ A' sA sA'}
    (hA' : ∥ typing Σ Γ A' (tSort sA') ∥)
    (sorts : compare_sort Σ Conv sA sA') (ws : wf_sort Σ sA) :
    ∥ typing Σ Γ A' (tSort sA) ∥.
Proof.
  destruct wfΣ as [w]. destruct hA' as [h].
  apply sq. eapply typing_sort_move.
  - exact (typing_wf_sort w h).
  - exact ws.
  - now apply compare_sort_sym'.
  - exact (typing_wf_local h).
  - exact h.
Qed.

Definition carry_binder {Γ na na' sA sA' A A' t T}
    (annots : eq_binder_annot na na') (sortsA : compare_sort Σ Conv sA sA')
    (hjA : ∥ lift_typing typing Σ Γ (j_vass_s na A sA) ∥)
    (hjA' : ∥ lift_typing typing Σ Γ (j_vass_s na' A' sA') ∥)
    (domains : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ∥)
    (ht : ∥ typing Σ (Γ ,, vass na' sA' A') t T ∥) :
    ∥ typing Σ (Γ ,, vass na sA A) t T ∥.
Proof.
  destruct wfΣ as [w]. destruct hjA as [hj]. destruct hjA' as [hj'].
  destruct domains as [cA]. destruct ht as [h].
  exact (sq (alpha_vass_typ (wfΣ := w) annots sortsA hj hj' cA h)).
Qed.

(** ** Applications

    Each projection of [inversion_tApp] is a proposition, so the whole
    preparation happens under the squash and costs no assumption in the
    computation. *)

Definition app_binder {Γ na sA sB A B f a T}
    (ht : ∥ typing Σ Γ (tApp na sA sB A B f a) T ∥) :
    ∥ lift_typing typing Σ Γ (j_vass_s na A sA) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  exact (sq (inversion_tApp (wfΣ := w) h).1).
Qed.

Definition app_domain {Γ na sA sB A B f a T}
    (ht : ∥ typing Σ Γ (tApp na sA sB A B f a) T ∥) :
    ∥ typing Σ Γ A (tSort sA) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  exact (sq (conv_boundary_vass_typ (inversion_tApp (wfΣ := w) h).1)).
Qed.

Definition app_codomain {Γ na sA sB A B f a T}
    (ht : ∥ typing Σ Γ (tApp na sA sB A B f a) T ∥) :
    ∥ typing Σ (Γ ,, vass na sA A) B (tSort sB) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  exact (sq (inversion_tApp (wfΣ := w) h).2.1).
Qed.

Definition app_head {Γ na sA sB A B f a T}
    (ht : ∥ typing Σ Γ (tApp na sA sB A B f a) T ∥) :
    ∥ typing Σ Γ f (tProd na sA sB A B) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  exact (sq (inversion_tApp (wfΣ := w) h).2.2.1).
Qed.

Definition app_argument {Γ na sA sB A B f a T}
    (ht : ∥ typing Σ Γ (tApp na sA sB A B f a) T ∥) :
    ∥ typing Σ Γ a A ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  exact (sq (inversion_tApp (wfΣ := w) h).2.2.2).
Qed.

(** The right node's parts, by the two moves. The domain annotation is sorted
    by the right node's OWN derivation, at a sort the comparison only says is
    equal to the left's; the codomain lives under the RIGHT binder. *)
Definition app_right_domain {Γ na' sA' sB' A' B' f' a' T sA}
    (hu : ∥ typing Σ Γ (tApp na' sA' sB' A' B' f' a') T ∥)
    (sorts : compare_sort Σ Conv sA sA') (ws : wf_sort Σ sA) :
    ∥ typing Σ Γ A' (tSort sA) ∥ :=
  retarget_sort (app_domain hu) sorts ws.

Definition app_right_codomain {Γ na na' sA sA' sB sB' A A' B' f' a' T}
    (hu : ∥ typing Σ Γ (tApp na' sA' sB' A' B' f' a') T ∥)
    (hjA : ∥ lift_typing typing Σ Γ (j_vass_s na A sA) ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sA sA')
    (sortsB : compare_sort Σ Conv sB sB') (wsB : wf_sort Σ sB)
    (domains : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ∥) :
    ∥ typing Σ (Γ ,, vass na sA A) B' (tSort sB) ∥ :=
  retarget_sort
    (carry_binder annots sortsA hjA (app_binder hu) domains (app_codomain hu))
    sortsB wsB.

(** The right head is typed at the right product. Retyping it at the LEFT one
    is the product congruence, which the domains' and codomains' conversions
    supply. *)
Definition app_right_head {Γ na na' sA sA' sB sB' A A' B B' f' a' T}
    (hu : ∥ typing Σ Γ (tApp na' sA' sB' A' B' f' a') T ∥)
    (hjA : ∥ lift_typing typing Σ Γ (j_vass_s na A sA) ∥)
    (hB : ∥ typing Σ (Γ ,, vass na sA A) B (tSort sB) ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sA sA') (wsA' : wf_sort Σ sA')
    (sortsB : compare_sort Σ Conv sB sB') (wsB' : wf_sort Σ sB')
    (domains : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ∥)
    (codomains : ∥ cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ∥) :
    ∥ typing Σ Γ f' (tProd na sA sB A B) ∥.
Proof.
  destruct wfΣ as [w]. destruct hu as [h]. destruct hjA as [hj]. destruct hB as [hB0].
  destruct domains as [cA]. destruct codomains as [cB].
  pose proof (inv := inversion_tApp (wfΣ := w) h).
  assert (products : cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na' sA' sB' A' B')
    (tSort (Sort.sort_of_product sA sB)))
    by (eapply cumul_Prod; try eassumption).
  apply sq. eapply type_Conv.
  - exact inv.2.2.1.
  - eapply type_Prod; [exact hj|exact hB0].
  - eapply cumul_Sym. exact products.
Qed.

(** The right argument is typed at the right domain, and the domains' own
    conversion moves it to the left one. *)
Definition app_right_argument {Γ na' sA' sB' A A' B' f' a' T sA}
    (hu : ∥ typing Σ Γ (tApp na' sA' sB' A' B' f' a') T ∥)
    (hA : ∥ typing Σ Γ A (tSort sA) ∥)
    (domains : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ∥) :
    ∥ typing Σ Γ a' A ∥.
Proof.
  destruct wfΣ as [w]. destruct hu as [h]. destruct hA as [hA0].
  destruct domains as [cA].
  pose proof (inv := inversion_tApp (wfΣ := w) h).
  apply sq. eapply type_Conv.
  - exact inv.2.2.2.
  - exact hA0.
  - eapply cumul_Sym. exact cA.
Qed.

(** The left product, sorted, which is the type the two heads are compared
    at. *)
Definition app_product_sorting {Γ na sA sB A B f a T}
    (ht : ∥ typing Σ Γ (tApp na sA sB A B f a) T ∥) :
    ∥ typing Σ Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  pose proof (inv := inversion_tApp (wfΣ := w) h).
  exact (sq (type_Prod Σ Γ na A B sA sB inv.1 inv.2.1)).
Qed.

(** The certificate. Its own conclusion is at the application's computed type
    [B{0 := a}]; [conv_retarget] reads it at the type the caller asked about,
    which is a type of the same left endpoint. *)
Definition app_conversion {Γ na na' sA sA' sB sB' A A' B B' f f' a a' T}
    (ht : ∥ typing Σ Γ (tApp na sA sB A B f a) T ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sA sA') (wsA' : wf_sort Σ sA')
    (sortsB : compare_sort Σ Conv sB sB') (wsB' : wf_sort Σ sB')
    (domains : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ∥)
    (codomains : ∥ cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ∥)
    (heads : ∥ cumulSpec0 typing Σ Γ Conv f f' (tProd na sA sB A B) ∥)
    (arguments : ∥ cumulSpec0 typing Σ Γ Conv a a' A ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv
        (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a') T ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct domains as [cA]. destruct codomains as [cB].
  destruct heads as [cf']. destruct arguments as [ca].
  pose proof (inv := inversion_tApp (wfΣ := w) h).
  apply sq. eapply (conv_retarget (wfΣ := w)); [|exact h].
  eapply cumul_App; try eassumption.
  exact inv.1.
Qed.

(** ** Products

    Two products is the pair a checker meets most often, since every
    application compares a function's domain against its argument's type. The
    node has two components, and the same two moves put the right one's parts
    where the recursive calls need them. *)

Definition prod_binder {Γ na sA sB A B T}
    (ht : ∥ typing Σ Γ (tProd na sA sB A B) T ∥) :
    ∥ lift_typing typing Σ Γ (j_vass_s na A sA) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  exact (sq (inversion_tProd (wfΣ := w) h).1).
Qed.

Definition prod_domain {Γ na sA sB A B T}
    (ht : ∥ typing Σ Γ (tProd na sA sB A B) T ∥) :
    ∥ typing Σ Γ A (tSort sA) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  exact (sq (conv_boundary_vass_typ (inversion_tProd (wfΣ := w) h).1)).
Qed.

Definition prod_codomain {Γ na sA sB A B T}
    (ht : ∥ typing Σ Γ (tProd na sA sB A B) T ∥) :
    ∥ typing Σ (Γ ,, vass na sA A) B (tSort sB) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  exact (sq (inversion_tProd (wfΣ := w) h).2).
Qed.

Definition prod_right_domain {Γ na' sA' sB' A' B' T sA}
    (hu : ∥ typing Σ Γ (tProd na' sA' sB' A' B') T ∥)
    (sorts : compare_sort Σ Conv sA sA') (ws : wf_sort Σ sA) :
    ∥ typing Σ Γ A' (tSort sA) ∥ :=
  retarget_sort (prod_domain hu) sorts ws.

Definition prod_right_codomain {Γ na na' sA sA' sB sB' A A' B' T}
    (hu : ∥ typing Σ Γ (tProd na' sA' sB' A' B') T ∥)
    (hjA : ∥ lift_typing typing Σ Γ (j_vass_s na A sA) ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sA sA')
    (sortsB : compare_sort Σ Conv sB sB') (wsB : wf_sort Σ sB)
    (domains : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ∥) :
    ∥ typing Σ (Γ ,, vass na sA A) B' (tSort sB) ∥ :=
  retarget_sort
    (carry_binder annots sortsA hjA (prod_binder hu) domains (prod_codomain hu))
    sortsB wsB.

(** The certificate, read at the type the caller asked about: the rule's own
    conclusion is at the product's computed sort. *)
Definition prod_conversion {Γ na na' sA sA' sB sB' A A' B B' T}
    (ht : ∥ typing Σ Γ (tProd na sA sB A B) T ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sA sA') (wsA' : wf_sort Σ sA')
    (sortsB : compare_sort Σ Conv sB sB') (wsB' : wf_sort Σ sB')
    (domains : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ∥)
    (codomains : ∥ cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv
        (tProd na sA sB A B) (tProd na' sA' sB' A' B') T ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct domains as [cA]. destruct codomains as [cB].
  pose proof (inv := inversion_tProd (wfΣ := w) h).
  apply sq. eapply (conv_retarget (wfΣ := w)); [|exact h].
  eapply cumul_Prod; try eassumption.
  exact inv.1.
Qed.

(** Product injectivity also applies when the caller assigns a type convertible
    to the product's principal sort. With explicit lifts the domains and the
    codomains are only related by a [Chain] (conversion up to lift insertion),
    as in [dtca_Prod] ([cumul_up_dom]). *)
Definition prod_components_conversion_inverse {Γ na na' sA sA' sB sB' A A' B B' T}
    (ht : ∥ typing Σ Γ (tProd na sA sB A B) T ∥)
    (hu : ∥ typing Σ Γ (tProd na' sA' sB' A' B') T ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv
      (tProd na sA sB A B) (tProd na' sA' sB' A' B') T ∥) :
    (∥ PCUICConversionChain.Chain Σ Γ A A' ∥) *
    (∥ PCUICConversionChain.Chain Σ (Γ ,, vass na sA A) B B' ∥).
Proof.
  assert (components : ∥ PCUICConversionChain.Chain Σ Γ A A' ×
    PCUICConversionChain.Chain Σ (Γ ,, vass na sA A) B B' ∥).
  { destruct wfΣ as [w], hInj as [injective], ht as [ht], hu as [hu], converted as [converted].
    pose proof (left := inversion_tProd (wfΣ := w) ht).
    pose proof (right := inversion_tProd (wfΣ := w) hu).
    pose proof (principal := type_Prod Σ Γ na A B sA sB left.1 left.2).
    pose proof (principal' := type_Prod Σ Γ na' A' B' sA' sB' right.1 right.2).
    pose proof (parts := property1_product_injective injective Γ na na' sA sA' sB sB'
      A A' B B' _ _ _ principal principal' (conversion_retype w converted principal)).
    exact (sq (parts.2.2.2.2.2.1, parts.2.2.2.2.2.2)).
  }
  split; destruct components as [parts]; apply sq; exact parts.1 || exact parts.2.
Qed.

(** ** Projection of a constructor

    The one reduction the shallow step relation cannot carry. A [shallow_step]
    stores [elementary_reduction], which for this rule is the projected
    argument's typing at the redex's type, and that is a [Type]: it cannot come
    out of the squashed [wf Σ] the checker holds, and the step relation is
    built before that hypothesis is even in scope. So the view stores the
    syntax, which is all decidable, and the certificate is built here, under
    the squash, where [wf Σ] and injectivity can be opened.

    [computation_step_sound] gives both halves at once, and it needs no
    residual premise from the caller: [normal_derivation_comp_residuals] proves
    every rule's residual, this one included.

    The inductive the constructor stores is kept as its own parameter, with the
    identification as a premise: deciding it gives an equality whose PROOF does
    not compute, so rewriting with it in the view would block the view. Here
    the rewrite is behind [Qed], where nothing computes anyway. *)
Definition proj_iota_reduct {Γ p inst pars s ind inst' args arg T}
    (hind : ind = p.(proj_ind))
    (hnth : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg)
    (hinst : normal_form_eqb Σ (normal_instance inst) (normal_instance inst') = true)
    (ht : ∥ typing Σ Γ (tProj p inst pars s (tConstruct ind 0 inst' args)) T ∥) :
    ∥ typing Σ Γ arg T
      × cumulSpec0 typing Σ Γ Conv
          (tProj p inst pars s (tConstruct ind 0 inst' args)) arg T ∥.
Proof.
  subst ind.
  destruct wfΣ as [w]. destruct hInj as [inj]. destruct hHeads as [quot]. destruct hNorm as [norm].
  destruct ht as [h].
  apply sq.
  exact (ComputationalCertification.computation_step_sound w norm inj quot
    (dn_proj Σ Γ p inst pars s args inst' arg hnth hinst) h).
Qed.

(** ** Saturated inductive nodes

    A [tInd] node carries its arguments, so comparing two of them is the
    constructor congruence's sibling: the arguments are walked along the
    declared telescope, with each comparison at the type the telescope gives
    it. Everything the walk needs comes off each side's own typing. *)
Definition ind_node_data {Γ ind inst args md id T}
    (hd : declared_inductive Σ ind md id)
    (ht : ∥ typing Σ Γ (tInd ind inst args) T ∥) :
    ∥ consistent_instance_ext Σ md.(ind_universes) inst
      × ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id inst)) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct (typing_ind_args h ind inst args eq_refl) as [md' [id' [hd' [cu walk]]]].
  assert (he : md' = md /\ id' = id).
  { pose proof hd as h1. pose proof hd' as h2.
    unshelve eapply declared_inductive_to_gen in h1; tea.
    unshelve eapply declared_inductive_to_gen in h2; tea.
    destruct (declared_inductive_inj h2 h1) as [-> ->]. now split. }
  destruct he as [-> ->]. exact (sq (cu, walk)).
Qed.

(** The declared telescope is a well formed context, so the walk over it has
    every declaration's type sorted at the sort the declaration stores. *)

(** Literal instance equality provides a cheap universe comparison. *)
Definition instance_comparison_refl {inst inst'} (e : inst' = inst) :
    cmp_universe_instance (compare_universe Σ Conv) inst inst'.
Proof. subst inst'. reflexivity. Qed.

(** The certificate. Its own conclusion is at the block's sort, and
    [conv_retarget] reads it at the type the caller asked about. *)
Definition ind_conversion {Γ ind ind' inst inst' args args' md id T}
    (family : ind' = ind)
    (hd : declared_inductive Σ ind md id)
    (ht : ∥ typing Σ Γ (tInd ind inst args) T ∥)
    (hu : ∥ typing Σ Γ (tInd ind' inst' args') T ∥)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (walk : ∥ cumul_ctx_inst (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A)
        Γ args args' (List.rev (ind_telescope md id inst)) ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv
        (tInd ind inst args) (tInd ind' inst' args') T ∥.
Proof.
  subst ind'.
  destruct (ind_node_data hd ht) as [[cu _]].
  destruct (ind_node_data hd hu) as [[cu' _]].
  destruct wfΣ as [w]. destruct ht as [h]. destruct walk as [cw].
  apply sq. eapply (conv_retarget (wfΣ := w)); [|exact h].
  eapply cumul_Ind;
    [exact (typing_wf_local h)|exact hd|exact cu|exact cu'|exact instances|exact cw].
Qed.

(** Equal universe instances need not produce literally equal telescopes.
    Carry the right argument typing to the left instantiation using the
    declaration's universe substitution theorem. *)
Definition ind_right_arguments {Γ ind ind' inst inst' args args' md id T T'}
    (family : ind' = ind) (hd : declared_inductive Σ ind md id)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (ht : ∥ typing Σ Γ (tInd ind inst args) T ∥)
    (hu : ∥ typing Σ Γ (tInd ind' inst' args') T' ∥) :
    ∥ ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope md id inst)) ∥.
Proof.
  subst ind'. destruct (ind_node_data hd ht) as [[cu _]].
  destruct (ind_node_data hd hu) as [[cu' walk]].
  destruct wfΣ as [w], ht as [ht]. apply sq.
  assert (reverse : cmp_universe_instance (compare_universe Σ Conv) inst' inst)
    by now symmetry.
  unfold ind_telescope in walk |- *.
  exact (ctx_inst_instances (wfΣ := w) (conv_boundary_ind_lookup hd) cu' cu
    reverse (typing_wf_local ht)
    (conv_boundary_ind_telescope_decl (wfΣ := w) hd) walk).
Qed.

(** ** Two sided telescope walks, where the arguments differ

    The one sided walks decline a step whose two arguments leave DIFFERENT
    telescope tails, which is exactly a later declaration's type depending on
    the argument just compared. This is what removes that restriction.

    The walk keeps the DECLARED telescope together with the two substitutions
    built so far, related by [conv_subslet2], and reads each side's head type
    off its own substitution. Then nothing has to be transported except the
    right endpoint's HEAD, which the substitution congruence moves along the
    relation the earlier comparisons built; the two tails stay where they are,
    each under its own substitution. The relation is extended at every step by
    the comparison the step just made, which is exactly what
    [conv_subslet2_ass] takes. *)
Definition prefix_left_sorting {Γ Δ s s' T sd}
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hT : ∥ typing Σ (Γ ,,, Δ) T (tSort sd) ∥) :
    ∥ typing Σ Γ (subst0 s T) (tSort sd) ∥.
Proof.
  destruct wfΣ as [w]. destruct hsub as [hs]. destruct hT as [h].
  pose proof (hl := substitution_prop (wfΣ := w) (Γ := Γ) (Δ := [])
    (conv_subslet2_left hs)
    (All_local_env_app_inv (typing_wf_local h)).1 h).
  cbn in hl. exact (sq hl).
Qed.

(** The declaration's type under the two substitutions, which the earlier
    comparisons relate. *)
Definition prefix_head_conversion {Γ Δ s s' T sd}
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hT : ∥ typing Σ (Γ ,,, Δ) T (tSort sd) ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv (subst0 s T) (subst0 s' T) (tSort sd) ∥.
Proof.
  destruct wfΣ as [w]. destruct hsub as [hs]. destruct hT as [h].
  pose proof (wfΓ := (All_local_env_app_inv (typing_wf_local h)).1).
  pose proof (hc := typing_subst_congr_list2 (wfΣ := w) (Δ := Δ) (Δ' := Δ)
    wfΓ (typing_wf_local h) (cumul_ctx_pb_refl (typing_wf_local h)) hs h).
  cbn in hc. exact (sq hc).
Qed.

Definition prefix_right_head {Γ Δ s s' T sd a'}
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hT : ∥ typing Σ (Γ ,,, Δ) T (tSort sd) ∥)
    (h : ∥ typing Σ Γ a' (subst0 s' T) ∥) :
    ∥ typing Σ Γ a' (subst0 s T) ∥.
Proof.
  destruct (prefix_left_sorting hsub hT) as [hleft].
  destruct (prefix_head_conversion hsub hT) as [hc].
  destruct wfΣ as [w]. destruct h as [h'].
  apply sq. eapply type_Conv; [exact h'|exact hleft|].
  now apply cumul_Sym.
Qed.

(** A step's component, in the TYPED form the walk now carries: the
    comparison together with both endpoints' typings at the left's type, which
    is what [case_predicate_conv_subslet] and the universe instance transports
    consume. *)
Definition prefix_typed_step {Γ s T a a'}
    (ha : ∥ typing Σ Γ a (subst0 s T) ∥)
    (ha' : ∥ typing Σ Γ a' (subst0 s T) ∥)
    (conv : ∥ cumulSpec0 typing Σ Γ Conv a a' (subst0 s T) ∥) :
    ∥ typed_cumul (Σ := Σ) Γ a a' (subst0 s T) ∥.
Proof.
  destruct ha as [h]. destruct ha' as [h']. destruct conv as [c].
  exact (sq (c, (h, h'))).
Qed.

Definition prefix_extend {Γ Δ s s' T sd a a'} {na : aname}
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (ha : ∥ typing Σ Γ a (subst0 s T) ∥)
    (ha' : ∥ typing Σ Γ a' (subst0 s' T) ∥)
    (conv : ∥ cumulSpec0 typing Σ Γ Conv a a' (subst0 s T) ∥) :
    ∥ conv_subslet2 (Σ := Σ) Γ (a :: s) (a' :: s')
        (Δ ,, vass na sd T) (Δ ,, vass na sd T) ∥.
Proof.
  destruct hsub as [hs]. destruct ha as [h]. destruct ha' as [h'].
  destruct conv as [c]. apply sq.
  exact (conv_subslet2_ass Γ Δ Δ s s' na na sd sd T T a a' hs h h' c).
Qed.

(** The telescope's own bookkeeping, each piece under the squash since what it
    moves is a derivation. The walk consumes the declared telescope from its
    outer end, which is the LAST declaration of the reversed context, so a step
    regroups [Γ ,,, Δ ,,, rev (d :: tel)] as [Γ ,,, (Δ ,, d) ,,, rev tel]. *)
Definition prefix_head_sorted {Γ Δ tel} {na : aname} {sd T}
    (h : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev (vass na sd T :: tel)) ∥) :
    ∥ typing Σ (Γ ,,, Δ) T (tSort sd) ∥.
Proof.
  destruct h as [hw]. cbn in hw.
  rw /app_context -app_assoc in hw.
  change (wf_local Σ (((Γ ,,, Δ) ,, vass na sd T) ,,, List.rev tel)) in hw.
  apply sq. exact (conv_boundary_vass_typ
    (All_local_env_tip (All_local_env_app_inv hw).1).2).
Qed.

Definition prefix_tail_wf {Γ Δ tel decl}
    (h : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev (decl :: tel)) ∥) :
    ∥ wf_local Σ (Γ ,,, (Δ ,, decl) ,,, List.rev tel) ∥.
Proof.
  destruct h as [hw]. cbn in hw.
  rw /app_context -app_assoc in hw. exact (sq hw).
Qed.

Definition prefix_head_let {Γ Δ tel} {na : aname} {sd body T}
    (h : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev (vdef na sd body T :: tel)) ∥) :
    ∥ typing Σ (Γ ,,, Δ) body T ∥.
Proof.
  destruct h as [hw]. cbn in hw.
  rw /app_context -app_assoc in hw.
  change (wf_local Σ (((Γ ,,, Δ) ,, vdef na sd body T) ,,, List.rev tel)) in hw.
  apply sq.
  exact (All_local_env_tip (All_local_env_app_inv hw).1).2.1.
Qed.

(** A let's body under each substitution, and the two related. Its type comes
    from the declaration, so this is the same substitution congruence the
    assumption case uses, applied to the body rather than to an argument. *)
Definition prefix_let_sides {Γ Δ s s' body T}
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hbody : ∥ typing Σ (Γ ,,, Δ) body T ∥) :
    ∥ typing Σ Γ (subst0 s body) (subst0 s T)
      × typing Σ Γ (subst0 s' body) (subst0 s' T)
      × cumulSpec0 typing Σ Γ Conv (subst0 s body) (subst0 s' body)
          (subst0 s T) ∥.
Proof.
  destruct wfΣ as [w]. destruct hsub as [hs]. destruct hbody as [h].
  pose proof (wfΓ := (All_local_env_app_inv (typing_wf_local h)).1).
  pose proof (hl := substitution_prop (wfΣ := w) (Γ := Γ) (Δ := [])
    (conv_subslet2_left hs) wfΓ h).
  pose proof (hr := substitution_prop (wfΣ := w) (Γ := Γ) (Δ := [])
    (conv_subslet2_right hs) wfΓ h).
  pose proof (hc := typing_subst_congr_list2 (wfΣ := w) (Δ := Δ) (Δ' := Δ)
    wfΓ (typing_wf_local h) (cumul_ctx_pb_refl (typing_wf_local h)) hs h).
  cbn in hl, hr, hc. exact (sq (hl, (hr, hc))).
Qed.

Definition prefix_extend_def {Γ Δ s s' body T sd} {na : aname}
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hbody : ∥ typing Σ (Γ ,,, Δ) body T ∥) :
    ∥ conv_subslet2 (Σ := Σ) Γ (subst0 s body :: s) (subst0 s' body :: s')
        (Δ ,, vdef na sd body T) (Δ ,, vdef na sd body T) ∥.
Proof.
  destruct (prefix_let_sides hsub hbody) as [[hl [hr hc]]].
  destruct hsub as [hs]. apply sq.
  exact (conv_subslet2_def Γ Δ Δ s s' na na sd sd T T body body hs hl hr hc).
Qed.

(** Splitting a substituted telescope at its head is a LEMMA and not a
    reduction, so both the walk's inputs and its result are moved across it.
    The result's move has to sit behind [Qed]: a transport in the view's own
    term would hide the option's constructor and stall the loop. *)
(** Starting the walk: the empty substitution leaves a telescope alone, which
    is again a lemma rather than a reduction. *)
Definition ctx_inst_empty_move {Γ tel args}
    (h : ∥ ctx_inst (typing Σ) Γ args tel ∥) :
    ∥ ctx_inst (typing Σ) Γ args (subst_telescope [] 0 tel) ∥.
Proof. rw subst_telescope_empty. exact h. Qed.

Definition cumul_ctx_inst_empty_move {R} {Γ tel args args'}
    (h : ∥ cumul_ctx_inst R Γ args args' (subst_telescope [] 0 tel) ∥) :
    ∥ cumul_ctx_inst R Γ args args' tel ∥.
Proof. rw subst_telescope_empty in h. exact h. Qed.

Definition conv_subslet2_empty {Γ} :
    ∥ conv_subslet2 (Σ := Σ) Γ [] [] [] [] ∥ := sq (conv_subslet2_nil Γ).

Definition ctx_inst_cons_move {Γ s decl tel args}
    (h : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 (decl :: tel)) ∥) :
    ∥ ctx_inst (typing Σ) Γ args
        (map_decl (subst s 0) decl :: subst_telescope s 1 tel) ∥.
Proof. rw -subst_telescope_cons. exact h. Qed.

Definition cumul_ctx_inst_cons_move {R} {Γ s decl tel args args'}
    (h : ∥ cumul_ctx_inst R Γ args args'
        (map_decl (subst s 0) decl :: subst_telescope s 1 tel) ∥) :
    ∥ cumul_ctx_inst R Γ args args' (subst_telescope s 0 (decl :: tel)) ∥.
Proof. rw subst_telescope_cons. exact h. Qed.

Definition ctx_inst_prefix_move {Γ a s tel args}
    (h : ∥ ctx_inst (typing Σ) Γ args
        (subst_telescope [a] 0 (subst_telescope s 1 tel)) ∥) :
    ∥ ctx_inst (typing Σ) Γ args (subst_telescope (a :: s) 0 tel) ∥.
Proof.
  pose proof (e := subst_app_telescope [a] s 0 tel). cbn in e.
  rw e. exact h.
Qed.

Definition cumul_ctx_inst_prefix_move {R} {Γ a s tel args args'}
    (h : ∥ cumul_ctx_inst R Γ args args' (subst_telescope (a :: s) 0 tel) ∥) :
    ∥ cumul_ctx_inst R Γ args args'
        (subst_telescope [a] 0 (subst_telescope s 1 tel)) ∥.
Proof.
  pose proof (e := subst_app_telescope [a] s 0 tel). cbn in e.
  rw -e. exact h.
Qed.

(** Inverses for inspecting a converted telescope. Refutations use the same
    substituted tail as the successful walk. *)
Definition cumul_ctx_inst_cons_unmove {R} {Γ s decl tel args args'}
    (h : ∥ cumul_ctx_inst R Γ args args' (subst_telescope s 0 (decl :: tel)) ∥) :
    ∥ cumul_ctx_inst R Γ args args'
      (map_decl (subst s 0) decl :: subst_telescope s 1 tel) ∥.
Proof. rw subst_telescope_cons in h. exact h. Qed.

Definition cumul_ctx_inst_prefix_unmove {R} {Γ a s tel args args'}
    (h : ∥ cumul_ctx_inst R Γ args args'
      (subst_telescope [a] 0 (subst_telescope s 1 tel)) ∥) :
    ∥ cumul_ctx_inst R Γ args args' (subst_telescope (a :: s) 0 tel) ∥.
Proof.
  pose proof (e := subst_app_telescope [a] s 0 tel). cbn in e.
  rw -e in h. exact h.
Qed.

Definition cumul_ctx_inst_empty_unmove {R} {Γ tel args args'}
    (h : ∥ cumul_ctx_inst R Γ args args' tel ∥) :
    ∥ cumul_ctx_inst R Γ args args' (subst_telescope [] 0 tel) ∥.
Proof. rw subst_telescope_empty. exact h. Qed.

Definition cumul_ctx_inst_ass_component {R} {Γ na sd T tel a b args args'}
    (h : ∥ cumul_ctx_inst R Γ (a :: args) (b :: args') (vass na sd T :: tel) ∥) :
    ∥ R Γ a b T ∥.
Proof. destruct h as [h]. depelim h. now apply sq. Qed.

Definition cumul_ctx_inst_ass_rest {R} {Γ na sd T tel a b args args'}
    (h : ∥ cumul_ctx_inst R Γ (a :: args) (b :: args') (vass na sd T :: tel) ∥) :
    ∥ cumul_ctx_inst R Γ args args' (subst_telescope [a] 0 tel) ∥.
Proof. destruct h as [h]. depelim h. now apply sq. Qed.

Definition cumul_ctx_inst_def_rest {R} {Γ na sd body T tel args args'}
    (h : ∥ cumul_ctx_inst R Γ args args' (vdef na sd body T :: tel) ∥) :
    ∥ cumul_ctx_inst R Γ args args' (subst_telescope [body] 0 tel) ∥.
Proof. destruct h as [h]. depelim h. now apply sq. Qed.

(** ** Fixpoints and cofixpoints

    Each node carries a block of definitions, and the rule compares them
    pairwise: a definition's TYPE at the sort the definition stores, its BODY
    under the block's own context, and three annotations. This takes the shape
    where the two blocks agree on everything but the bodies, which is the pair
    a checker meets when one body has taken a step the other has not. Then the
    block's context is the same on both sides, the types' and annotations'
    comparisons are reflexivity, and only the bodies are the recursion's
    business. The general shape has to carry the two blocks' contexts'
    relation, since the context a body is checked in is built from the block's
    own types.

    The guard condition and the well formedness of a block are premises of the
    rule on BOTH sides, and neither is transportable along a conversion: each
    side's own typing is what supplies them. *)
(** What a definition's two judgements give: its type sorted at the sort the
    definition stores, and its body under the block's context at the lifted
    type. The lifted type's own sorting is the first one weakened, since
    lifting does not touch a sort. *)
Definition def_type_typing {Γ d}
    (h : ∥ on_def_type (lift_typing1 (typing Σ)) Γ d ∥) :
    ∥ typing Σ Γ d.(dtype) (tSort d.(dsort)) ∥.
Proof.
  destruct h as [[_ (s0 & hA & [[e _]])]]. cbn in e. subst s0. exact (sq hA).
Qed.

Definition def_body_typing {Γ Δ d}
    (h : ∥ on_def_body (lift_typing1 (typing Σ)) Δ Γ d ∥) :
    ∥ typing Σ (Γ ,,, Δ) d.(dbody) (lift0 #|Δ| d.(dtype)) ∥.
Proof. destruct h as [[hb _]]. exact (sq hb). Qed.

Definition def_lifted_sorting {Γ Δ d}
    (hbody : ∥ typing Σ (Γ ,,, Δ) d.(dbody) (lift0 #|Δ| d.(dtype)) ∥)
    (htype : ∥ typing Σ Γ d.(dtype) (tSort d.(dsort)) ∥) :
    ∥ typing Σ (Γ ,,, Δ) (lift0 #|Δ| d.(dtype)) (tSort d.(dsort)) ∥.
Proof.
  destruct wfΣ as [w]. destruct hbody as [hb]. destruct htype as [h].
  pose proof (hl := weakening_typing (wfΣ := w) (Γ := Γ) (Γ' := [])
    (Γ'' := Δ) (typing_wf_local hb) h).
  cbn in hl. exact (sq hl).
Qed.

(** ** Two lets whose DEFINITION differs

    A let is a zeta redex, so the reduction view would take a step and compare
    the two reducts. That copies the definition into every occurrence of the
    bound variable, and the comparison then meets the two definitions once per
    occurrence. So when the body MENTIONS the variable the congruence is the
    cheaper route: it compares the definition once, and its type once.

    The shape stops at the let's BODY and its result type, which it asks to be
    the same term. [type_LetIn] QUANTIFIES the sort of the result type and the
    node does not store it, unlike [tLambda], which stores both of its sorts,
    so nothing names the sort a recursive call on the two result types, or on
    the two bodies, would be made at. *)
Definition letin_node_data {Γ na sB b B t T U}
    (ht : ∥ typing Σ Γ (tLetIn na sB b B t T) U ∥) :
    ∥ (typing Σ Γ b B) × (typing Σ Γ B (tSort sB)) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct (inversion_tLetIn (wfΣ := w) h) as (sT & hj & hT & htt).
  exact (sq (unlift_TermTyp hj, judge_type_sorting hj)).
Qed.

Definition letin_definition_typing {Γ na sB b B t T U}
    (ht : ∥ typing Σ Γ (tLetIn na sB b B t T) U ∥) :
    ∥ typing Σ Γ b B ∥ := map_squash fst (letin_node_data ht).

Definition letin_type_typing {Γ na sB b B t T U}
    (ht : ∥ typing Σ Γ (tLetIn na sB b B t T) U ∥) :
    ∥ typing Σ Γ B (tSort sB) ∥ := map_squash snd (letin_node_data ht).

Definition letin_type_sorting {Γ na sB b B t T U}
    (ht : ∥ typing Σ Γ (tLetIn na sB b B t T) U ∥) :
    ∥ typing Σ Γ (tSort sB) (tSort (Sort.super sB)) ∥.
Proof.
  destruct wfΣ as [w]. destruct (letin_type_typing ht) as [h]. apply sq.
  apply type_Sort; [exact (typing_wf_local h)|exact (typing_wf_sort w h)].
Qed.

(** The right node's declared type, read at the LEFT node's stored sort, and
    its definition, read at the LEFT node's type. *)
Definition letin_right_type_typing {Γ na' sB sB' b' B' t' T' U}
    (esort : sB' = sB)
    (hu : ∥ typing Σ Γ (tLetIn na' sB' b' B' t' T') U ∥) :
    ∥ typing Σ Γ B' (tSort sB) ∥.
Proof. rw -esort. exact (letin_type_typing hu). Qed.

Definition letin_right_definition_moved {Γ na na' sB sB' b b' B B' t t' T T' U U'}
    (esort : sB' = sB)
    (ht : ∥ typing Σ Γ (tLetIn na sB b B t T) U ∥)
    (hu : ∥ typing Σ Γ (tLetIn na' sB' b' B' t' T') U' ∥)
    (types : ∥ cumulSpec0 typing Σ Γ Conv B B' (tSort sB) ∥) :
    ∥ typing Σ Γ b' B ∥.
Proof.
  destruct wfΣ as [w].
  destruct (letin_definition_typing hu) as [hb'].
  destruct (letin_type_typing ht) as [hB].
  destruct types as [cB].
  apply sq. eapply type_Conv; [exact hb'|exact hB|].
  apply cumul_Sym. exact cB.
Qed.

Definition letin_conversion {Γ na na' sB sB' b b' B B' x x' T T' U}
    (ename : eq_binder_annot na na') (esort : sB' = sB)
    (ebody : x' = x) (ecodom : T' = T)
    (ht : ∥ typing Σ Γ (tLetIn na sB b B x T) U ∥)
    (hu : ∥ typing Σ Γ (tLetIn na' sB' b' B' x' T') U ∥)
    (defs : ∥ cumulSpec0 typing Σ Γ Conv b b' B ∥)
    (types : ∥ cumulSpec0 typing Σ Γ Conv B B' (tSort sB) ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv
        (tLetIn na sB b B x T) (tLetIn na' sB' b' B' x' T') U ∥.
Proof.
  destruct wfΣ as [w]. subst x' T'.
  destruct (letin_right_type_typing esort hu) as [hB'].
  destruct ht as [h]. destruct hu as [h'].
  destruct defs as [cb]. destruct types as [cB].
  destruct (inversion_tLetIn (wfΣ := w) h) as (sT & hj & hT & htt).
  apply sq. eapply (conv_retarget (wfΣ := w)); [|exact h].
  subst sB'.
  eapply cumul_LetIn;
    [exact ename|reflexivity|exact (typing_wf_sort w hB')
    |exact hj|exact cb|exact cB
    |exact (cumul_Refl typing Σ _ Conv _ _ hT)
    |exact (cumul_Refl typing Σ _ Conv _ _ htt)].
Qed.

(** ** Two blocks whose declared TYPES differ

    [cumul_mfixpoint] compares the two declared types at the sort the LEFT
    definition stores, so the types need not be the same term. What the shape
    above bought by keeping them equal was the two blocks' CONTEXTS: a body is
    checked under the block's own types, lifted. With the types only
    convertible the two contexts are only convertible too, and that relation
    is what [PCUICAlphaAdmissible.alpha_fix_context_cc] proves, declaration by
    declaration, from the types' own comparisons.

    So the walk over the definitions runs TWICE: once over the types, whose
    comparisons build the contexts' relation, and then over the bodies, each
    read in the LEFT block's context and at the LEFT type. *)
(** Recursive metadata agrees modulo universe constraints. Binder names are
    irrelevant; recursive argument indices and binder relevances are exact. *)
Definition definition_metadata (d d' : def Sort.t term) : Type :=
  d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)
    × compare_sort Σ Conv d.(dsort) d'.(dsort).

(** A definition's type comparison determines its binder's context relation. *)
Definition def_type_relation {Γ d d'}
    (e : ∥ definition_metadata d d' ∥)
    (types : ∥ cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype)
        (tSort d.(dsort)) ∥)
    (htype' : ∥ typing Σ Γ d'.(dtype) (tSort d.(dsort)) ∥) :
    ∥ (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
      × (typing Σ Γ d'.(dtype) (tSort d.(dsort)))
      × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σ Conv d.(dsort) d'.(dsort) ∥.
Proof.
  destruct e as [[rarg [annots sorts]]].
  destruct types as [c]. destruct htype' as [h']. apply sq.
  refine (c, (h', (annots, sorts))).
Qed.

Lemma recursive_contexts_conv_gen (w : wf Σ) Γ :
  forall mfix mfix' Θ Θ',
  conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Θ') ->
  wf_local Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix) ->
  All2 (fun d d' =>
    (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
    × (Σ ;;; Γ |- d'.(dtype) : tSort d.(dsort))
    × eq_binder_annot d.(dname) d'.(dname)
    × compare_sort Σ Conv d.(dsort) d'.(dsort)) mfix mfix' ->
  conv_ctx Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix)
              (Γ ,,, Θ' ,,, fix_context_gen #|Θ| mfix').
Proof.
  induction mfix as [|d ds ih]; intros mfix' Θ Θ' hcc hwL hall.
  - depelim hall. exact hcc.
  - depelim hall. destruct p as (cty & hty' & ename & esort).
    rw alpha_app_context_fix_context_gen_cons in hwL.
    pose proof (hwdL := wf_local_app_l _ _ _ hwL).
    pose proof (hwΓΘ := (All_local_env_tip hwdL).1).
    pose proof (hwΓ := wf_local_app_l _ _ _ hwΓΘ).
    assert (hclΓ : is_closed_context Γ) by exact (wf_local_closed_context hwΓ).
    (* the two declared types are compared in the ambient context, so the
       comparison and the right type's sorting are lifted past [Θ] *)
    assert (cty' : cumulSpec0 typing Σ (Γ ,,, Θ) Conv
      (lift0 #|Θ| d.(dtype)) (lift0 #|Θ| y.(dtype)) (tSort d.(dsort)))
      by exact (weakening_cumulSpec0_0 (Γ' := Θ) hwΓΘ hclΓ cty).
    assert (hty'' : Σ ;;; Γ ,,, Θ |- lift0 #|Θ| y.(dtype) : tSort d.(dsort))
      by exact (weakening Σ Γ Θ _ _ w hwΓΘ hty').
    rw !alpha_app_context_fix_context_gen_cons.
    refine (ih l' (Θ ,, vass d.(dname) d.(dsort) (lift0 #|Θ| d.(dtype)))
              (Θ' ,, vass y.(dname) y.(dsort) (lift0 #|Θ| y.(dtype)))
              _ hwL hall).
    constructor; [exact hcc|].
    eapply all_decls_alpha_vass;
      [exact ename|exact esort|exact (cty', hty'')].
Qed.

Definition recursive_contexts_conv {Γ mfix mfix'}
    (hwL : ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥)
    (relation : ∥ All2 (fun d d' =>
        (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
        × (typing Σ Γ d'.(dtype) (tSort d.(dsort)))
        × eq_binder_annot d.(dname) d'.(dname)
        × compare_sort Σ Conv d.(dsort) d'.(dsort)) mfix mfix' ∥) :
    ∥ conv_ctx Σ (Γ ,,, fix_context mfix) (Γ ,,, fix_context mfix') ∥.
Proof.
  destruct wfΣ as [w]. destruct hwL as [wL]. destruct relation as [rel].
  pose proof (hwΓ := wf_local_app_l _ _ _ wL).
  exact (sq (recursive_contexts_conv_gen w Γ mfix mfix' [] []
    (cumul_ctx_pb_refl hwΓ) wL rel)).
Qed.


(** The two blocks' contexts, related by those comparisons. *)
Definition fix_contexts_conv {Γ mfix mfix'}
    (hwL : ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥)
    (relation : ∥ All2 (fun d d' =>
        (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
        × (typing Σ Γ d'.(dtype) (tSort d.(dsort)))
        × eq_binder_annot d.(dname) d'.(dname)
        × compare_sort Σ Conv d.(dsort) d'.(dsort)) mfix mfix' ∥) :
    ∥ cumul_ctx Σ (Γ ,,, fix_context mfix) (Γ ,,, fix_context mfix') ∥.
Proof.
  destruct (recursive_contexts_conv hwL relation) as [contexts].
  exact (sq (conv_ctx_cumul_ctx contexts)).
Qed.

(** The right definition's body, read in the LEFT block's context and at the
    LEFT definition's type: the contexts are convertible, which carries the
    typing, and the two types are convertible, which retypes it. *)
Definition def_body_moved {Γ mfix mfix' d d'}
    (e : ∥ definition_metadata d d' ∥)
    (ccfix : ∥ cumul_ctx Σ (Γ ,,, fix_context mfix)
      (Γ ,,, fix_context mfix') ∥)
    (hwL : ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥)
    (elen : #|fix_context mfix'| = #|fix_context mfix|)
    (htypeL : ∥ typing Σ Γ d.(dtype) (tSort d.(dsort)) ∥)
    (hbodyL : ∥ typing Σ (Γ ,,, fix_context mfix) d.(dbody)
        (lift0 #|fix_context mfix| d.(dtype)) ∥)
    (types : ∥ cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype)
        (tSort d.(dsort)) ∥)
    (hbody' : ∥ typing Σ (Γ ,,, fix_context mfix') d'.(dbody)
        (lift0 #|fix_context mfix'| d'.(dtype)) ∥) :
    ∥ typing Σ (Γ ,,, fix_context mfix) d'.(dbody)
        (lift0 #|fix_context mfix| d.(dtype)) ∥.
Proof.
  destruct wfΣ as [w]. destruct ccfix as [cc].
  pose proof (hsortL := def_lifted_sorting hbodyL htypeL).
  destruct hwL as [wL]. destruct hsortL as [hsort].
  destruct htypeL as [hL]. destruct types as [c]. destruct hbody' as [hb].
  rw elen in hb.
  pose proof (moved := context_cumulativity_typing (wfΣ := w) cc wL hb).
  (* the two lifted types, compared in the block's context *)
  pose proof (hclΓ := wf_local_closed_context (wfΣ := w)
    (wf_local_app_l Σ _ _ wL)).
  assert (clift : cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv
    (lift0 #|fix_context mfix| d.(dtype)) (lift0 #|fix_context mfix| d'.(dtype))
    (tSort d.(dsort))).
  { exact (weakening_cumulSpec0_0 (wfΣ := w) (Γ' := fix_context mfix) wL
      hclΓ c). }
  apply sq. eapply type_Conv;
    [exact moved|exact hsort|apply cumul_Sym; exact clift].
Qed.

(** A definition's comparison, with the TYPE compared rather than equal. *)
Definition def_comparison_types {Γ Δ d d'}
    (e : ∥ definition_metadata d d' ∥)
    (types : ∥ cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype)
        (tSort d.(dsort)) ∥)
    (bodies : ∥ cumulSpec0 typing Σ (Γ ,,, Δ) Conv
        d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype)) ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort))
      × cumulSpec0 typing Σ (Γ ,,, Δ) Conv d.(dbody) d'.(dbody)
          (lift0 #|Δ| d.(dtype))
      × Box (d.(rarg) = d'.(rarg))
      × Box (eq_binder_annot d.(dname) d'.(dname))
      × Box (compare_sort Σ Conv d.(dsort) d'.(dsort)) ∥.
Proof.
  destruct e as [[rarg [annots sorts]]].
  destruct types as [ct]. destruct bodies as [cb]. apply sq.
  exact (ct, (cb, (box rarg, (box annots, box sorts)))).
Qed.

(** The right definition's declared type, read at the LEFT definition's sort,
    and the sort's own typing, which the recursive call on the two types
    takes. *)
Definition def_type_moved {Γ d d'} (e : ∥ definition_metadata d d' ∥)
    (htype : ∥ typing Σ Γ d.(dtype) (tSort d.(dsort)) ∥)
    (htype' : ∥ typing Σ Γ d'.(dtype) (tSort d'.(dsort)) ∥) :
    ∥ typing Σ Γ d'.(dtype) (tSort d.(dsort)) ∥.
Proof.
  destruct e as [[rarg [annots sorts]]].
  destruct wfΣ as [w], htype as [h], htype' as [h'].
  apply sq. eapply typing_sort_move;
    [exact (typing_wf_sort w h')|exact (typing_wf_sort w h)
    |now apply compare_sort_sym'|exact (typing_wf_local h')|exact h'].
Qed.

Definition def_sort_typing {Γ d}
    (htype : ∥ typing Σ Γ d.(dtype) (tSort d.(dsort)) ∥) :
    ∥ typing Σ Γ (tSort d.(dsort)) (tSort (Sort.super d.(dsort))) ∥.
Proof.
  destruct wfΣ as [w]. destruct htype as [h]. apply sq.
  apply type_Sort; [exact (typing_wf_local h)|exact (typing_wf_sort w h)].
Qed.

(** The head and the tail of a pairwise relation, squashed. *)
Definition all2_head_squash {A B} {R : A -> B -> Type} {x y l r}
    (h : ∥ All2 R (x :: l) (y :: r) ∥) : ∥ R x y ∥ × ∥ All2 R l r ∥.
Proof.
  destruct h as [h]. depelim h.
  match goal with k : R x y |- _ => exact (sq k, sq h) end.
Qed.

(** The block's own context, well formed, and the two blocks' lengths. *)
Definition fix_block_context_wf {Γ mfix idx T}
    (ht : ∥ typing Σ Γ (tFix mfix idx) T ∥) :
    ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct (inversion_tFix (wfΣ := w) h)
    as [_ [wfΓ [_ [_ [_ [bodies _]]]]]].
  exact (sq (alpha_wf_local_fix_context wfΓ bodies)).
Qed.

Definition cofix_block_context_wf {Γ mfix idx T}
    (ht : ∥ typing Σ Γ (tCoFix mfix idx) T ∥) :
    ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct (inversion_tCoFix (wfΣ := w) h)
    as [_ [wfΓ [_ [_ [_ [bodies _]]]]]].
  exact (sq (alpha_wf_local_fix_context wfΓ bodies)).
Qed.

(** The two certificates. Each node's own typing supplies its guard and the
    well formedness of its block, neither of which travels along a
    conversion, and the rule's conclusion is at the selected definition's
    type, which [conv_retarget] reads where the caller wants it. *)
Definition fix_conversion {Γ mfix mfix' idx idx' T}
    (eidx : idx' = idx)
    (ht : ∥ typing Σ Γ (tFix mfix idx) T ∥)
    (hu : ∥ typing Σ Γ (tFix mfix' idx') T ∥)
    (defs : ∥ cumul_mfixpoint (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A)
        (compare_sort Σ Conv) Γ mfix mfix' ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv (tFix mfix idx) (tFix mfix' idx') T ∥.
Proof.
  subst idx'.
  destruct wfΣ as [w]. destruct ht as [h]. destruct hu as [h'].
  destruct defs as [cd].
  destruct (inversion_tFix (wfΣ := w) h)
    as [decl [wfΓ [guard [nth [types [bodies [wff obs]]]]]]].
  destruct (inversion_tFix (wfΣ := w) h')
    as [decl' [_ [guard' [_ [types' [bodies' [wff' obs']]]]]]].
  apply sq. eapply (conv_retarget (wfΣ := w)); [|exact h].
  eapply cumul_Fix;
    [exact nth|exact wfΓ|exact guard|exact guard'|exact types|exact bodies
    |exact types'|exact bodies'|exact wff|exact wff'|exact cd|exact obs|exact obs'].
Qed.

Definition cofix_conversion {Γ mfix mfix' idx idx' T}
    (eidx : idx' = idx)
    (ht : ∥ typing Σ Γ (tCoFix mfix idx) T ∥)
    (hu : ∥ typing Σ Γ (tCoFix mfix' idx') T ∥)
    (defs : ∥ cumul_mfixpoint (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A)
        (compare_sort Σ Conv) Γ mfix mfix' ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv (tCoFix mfix idx) (tCoFix mfix' idx') T ∥.
Proof.
  subst idx'.
  destruct wfΣ as [w]. destruct ht as [h]. destruct hu as [h'].
  destruct defs as [cd].
  destruct (inversion_tCoFix (wfΣ := w) h)
    as [decl [wfΓ [guard [nth [types [bodies wff]]]]]].
  destruct (inversion_tCoFix (wfΣ := w) h')
    as [decl' [_ [guard' [_ [types' [bodies' wff']]]]]].
  apply sq. eapply (conv_retarget (wfΣ := w)); [|exact h].
  eapply cumul_CoFix;
    [exact nth|exact wfΓ|exact guard|exact guard'|exact types|exact bodies
    |exact types'|exact bodies'|exact wff|exact wff'|exact cd].
Qed.

(** The two blocks' judgements, as the walk over the definitions consumes
    them: the left block's types and bodies, and the right block's bodies read
    in the LEFT block's context, which the shapes make the same. *)
Definition fix_block_data {Γ mfix idx T}
    (ht : ∥ typing Σ Γ (tFix mfix idx) T ∥) :
    ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix
      × All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct (inversion_tFix (wfΣ := w) h) as [_ [_ [_ [_ [types [bodies _]]]]]].
  exact (sq (types, bodies)).
Qed.

Definition cofix_block_data {Γ mfix idx T}
    (ht : ∥ typing Σ Γ (tCoFix mfix idx) T ∥) :
    ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix
      × All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct (inversion_tCoFix (wfΣ := w) h) as [_ [_ [_ [_ [types [bodies _]]]]]].
  exact (sq (types, bodies)).
Qed.

Definition fix_block_data_at {Γ mfix idx idx' T} (eidx : idx' = idx)
    (hu : ∥ typing Σ Γ (tFix mfix idx') T ∥) :
    ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix
      × All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ∥.
Proof. subst idx'. exact (fix_block_data hu). Qed.

Definition cofix_block_data_at {Γ mfix idx idx' T} (eidx : idx' = idx)
    (hu : ∥ typing Σ Γ (tCoFix mfix idx') T ∥) :
    ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix
      × All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ∥.
Proof. subst idx'. exact (cofix_block_data hu). Qed.

Definition head_squash {A : Type} {P : A -> Type} {x l}
    (h : ∥ All P (x :: l) ∥) : ∥ P x ∥ × ∥ All P l ∥.
Proof. destruct h as [h]. depelim h. exact (sq p, sq h). Qed.

(** ** Constants

    The one congruence where the instances must be compared MODULO the
    constraints rather than decided syntactically: two occurrences of the same
    constant at syntactically equal instances are the same term, which
    reflexivity already settles. What this view adds is the pair at instances
    that are equal only up to the constraints, which until now was delta
    unfolded and normalized. *)
Definition const_node_data {Γ c inst decl T}
    (hd : declared_constant Σ c decl)
    (ht : ∥ typing Σ Γ (tConst c inst) T ∥) :
    ∥ wf_local Σ Γ × consistent_instance_ext Σ decl.(cst_universes) inst ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct (inversion_tConst (wfΣ := w) h) as [decl' [wfΓ [hd' cu]]].
  pose proof hd as h1. pose proof hd' as h2.
  unshelve eapply declared_constant_to_gen in h1; tea.
  unshelve eapply declared_constant_to_gen in h2; tea.
  pose proof (e := declared_constant_inj decl' decl h2 h1). subst decl'.
  exact (sq (wfΓ, cu)).
Qed.

Definition const_conversion {Γ c c' inst inst' decl T}
    (family : c' = c)
    (hd : declared_constant Σ c decl)
    (ht : ∥ typing Σ Γ (tConst c inst) T ∥)
    (hu : ∥ typing Σ Γ (tConst c' inst') T ∥)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst') :
    ∥ cumulSpec0 typing Σ Γ Conv (tConst c inst) (tConst c' inst') T ∥.
Proof.
  subst c'.
  destruct (const_node_data hd ht) as [[wfΓ cu]].
  destruct (const_node_data hd hu) as [[_ cu']].
  destruct wfΣ as [w]. destruct ht as [h].
  apply sq. eapply (conv_retarget (wfΣ := w)); [|exact h].
  eapply cumul_Const; [exact wfΓ|exact hd|exact cu|exact cu'|exact instances].
Qed.

(** ** Projections

    The node stores the projection, the instance, the PARAMETERS, the field's
    sort and the scrutinee, so the congruence walks the parameters along the
    declared parameter context and recurses on the scrutinee. A projection
    exists only for a record, which has no indices, so that context is the
    inductive's whole telescope and the sorting brick applies to it unchanged.

    [annotated_projection_inversion] hands over a retargeting function: any
    term at the node's own result type is at the type the caller asked about,
    which is what reads the rule's conclusion where it is needed. *)
Definition proj_node_data {Γ p inst pars s c md id cd pd T}
    (hd : declared_projection Σ p md id cd pd)
    (ht : ∥ typing Σ Γ (tProj p inst pars s c) T ∥) :
    ∥ consistent_instance_ext Σ md.(ind_universes) inst
      × (typing Σ Γ c (tInd p.(proj_ind) inst pars))
      × (#|pars| = md.(ind_npars))
      × ctx_inst (typing Σ) Γ pars
          (List.rev (subst_instance inst md.(ind_params)))
      × (typing Σ Γ (subst0 (c :: List.rev pars) pd.(proj_type)@[inst]) (tSort s))
      × compare_sort Σ Conv (subst_instance_sort inst pd.(proj_sort)) s
      × (forall v, typing Σ Γ v (subst0 (c :: List.rev pars) pd.(proj_type)@[inst]) ->
          typing Σ Γ v T) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct (annotated_projection_inversion h)
    as [md' [id' [cd' [pd' [hd' [cu [hc [hlen [hip [hsf [hcompat hr]]]]]]]]]]].
  destruct (annotated_projection_unique (wfΣ := w) hd hd') as [-> [-> [-> ->]]].
  exact (sq (cu, (hc, (hlen, (hip, (hsf, (hcompat, hr))))))).
Qed.


(** The scrutinee's type is a saturated inductive node, so it is sorted at the
    block's own sort. *)
Definition proj_scrutinee_sorting {Γ p inst pars s c md id cd pd T}
    (hd : declared_projection Σ p md id cd pd)
    (ht : ∥ typing Σ Γ (tProj p inst pars s c) T ∥) :
    ∥ typing Σ Γ (tInd p.(proj_ind) inst pars)
        (tSort id.(ind_sort)@[inst]) ∥.
Proof.
  destruct (proj_node_data hd ht) as [[_ [hc _]]].
  destruct wfΣ as [w].
  destruct (annotated_typing_boundary hc) as [sc hsc].
  exact (sq (conv_boundary_ind_exact (wfΣ := w) (proj1 (proj1 hd)) hsc)).
Qed.

Definition proj_scrutinee {Γ p inst pars s c md id cd pd T}
    (hd : declared_projection Σ p md id cd pd)
    (ht : ∥ typing Σ Γ (tProj p inst pars s c) T ∥) :
    ∥ typing Σ Γ c (tInd p.(proj_ind) inst pars) ∥ :=
  map_squash (fun d => d.2.1) (proj_node_data hd ht).

Definition proj_right_parameters {Γ p p' inst inst' pars pars' s s' c c' md id cd pd T}
    (family : p' = p)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (hd : declared_projection Σ p md id cd pd)
    (ht : ∥ typing Σ Γ (tProj p inst pars s c) T ∥)
    (hu : ∥ typing Σ Γ (tProj p' inst' pars' s' c') T ∥) :
    ∥ ctx_inst (typing Σ) Γ pars' (List.rev (subst_instance inst md.(ind_params))) ∥.
Proof.
  subst p'.
  destruct wfΣ as [w].
  destruct (on_declared_projection (wfΣ := w) hd) as [[_ _] [[[_ hps] _] _]].
  assert (eindices : id.(ind_indices) = []).
  { apply length_zero_iff_nil. exact (on_projs_noidx _ _ _ _ _ _ hps). }
  pose proof (ind_right_arguments eq_refl (proj1 (proj1 hd)) instances
    (proj_scrutinee_sorting hd ht) (proj_scrutinee_sorting hd hu)) as moved.
  unfold ind_telescope in moved. now rw eindices /app_context /= in moved.
Qed.

(** The right scrutinee is typed at the RIGHT node's parameters, and the
    recursive call needs both endpoints at one type. The parameters' own walk
    is what moves it: it gives the two scrutinee TYPES' conversion by the
    inductive congruence, and a record has no indices, so the walk's telescope
    is the inductive's. *)
Definition proj_right_scrutinee {Γ p p' inst inst' pars pars' s s' c c' md id cd pd T}
    (family : p' = p)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (hd : declared_projection Σ p md id cd pd)
    (ht : ∥ typing Σ Γ (tProj p inst pars s c) T ∥)
    (hu : ∥ typing Σ Γ (tProj p' inst' pars' s' c') T ∥)
    (walk : ∥ cumul_ctx_inst (fun Ξ a b B => cumulSpec0 typing Σ Ξ Conv a b B)
        Γ pars pars' (List.rev (subst_instance inst md.(ind_params))) ∥) :
    ∥ typing Σ Γ c' (tInd p.(proj_ind) inst pars) ∥.
Proof.
  subst p'.
  destruct (proj_node_data hd ht) as [[cu [hc _]]].
  destruct (proj_node_data hd hu) as [[cu' [hc' _]]].
  destruct (proj_scrutinee_sorting hd ht) as [hsort].
  destruct wfΣ as [w]. destruct walk as [cw].
  destruct (on_declared_projection (wfΣ := w) hd) as [[_ _] [[[_ hps] _] _]].
  assert (eindices : id.(ind_indices) = []).
  { apply length_zero_iff_nil. exact (on_projs_noidx _ _ _ _ _ _ hps). }
  assert (etel : List.rev (ind_telescope md id inst)
                 = List.rev (subst_instance inst md.(ind_params))).
  { now rw /ind_telescope eindices /app_context /=. }
  apply sq. eapply type_Conv; [exact hc'|exact hsort|].
  eapply cumul_Sym. eapply cumul_Ind;
    [exact (typing_wf_local hc)|exact (proj1 (proj1 hd))|exact cu|exact cu'
    |exact instances|rw etel; exact cw].
Qed.

Definition proj_conversion {Γ p p' inst inst' pars pars' s s' c c' md id cd pd T}
    (family : p' = p)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (hd : declared_projection Σ p md id cd pd)
    (ht : ∥ typing Σ Γ (tProj p inst pars s c) T ∥)
    (hu : ∥ typing Σ Γ (tProj p' inst' pars' s' c') T ∥)
    (sorts : compare_sort Σ Conv s s') (ws' : wf_sort Σ s')
    (walk : ∥ cumul_ctx_inst (fun Ξ a b B => cumulSpec0 typing Σ Ξ Conv a b B)
        Γ pars pars' (List.rev (subst_instance inst md.(ind_params))) ∥)
    (scrutinees : ∥ cumulSpec0 typing Σ Γ Conv c c' (tInd p.(proj_ind) inst pars) ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv
        (tProj p inst pars s c) (tProj p' inst' pars' s' c') T ∥.
Proof.
  subst p'.
  destruct (proj_node_data hd ht) as [[cu [hc [hlen [hip [hsf [hcompat hr]]]]]]].
  destruct (proj_node_data hd hu) as [[cu' _]].
  destruct wfΣ as [w]. destruct ht as [h].
  destruct walk as [cw]. destruct scrutinees as [cscrut].
  apply sq. eapply (conv_retarget (wfΣ := w)); [|exact h].
  eapply cumul_Proj;
    [exact hd|exact sorts|exact ws'|exact instances
    |exact cu|exact cu'|exact hlen|exact hsf|exact cw|exact cscrut|exact hcompat].
Qed.

(** ** Abstracting a conversion over a context

    The congruence for [it_mkLambda_or_LetIn]: two bodies convertible under a
    context are convertible once abstracted over it. Every annotation the
    abstraction stores is the SAME on the two sides, so each step's sort
    comparisons and domain conversions are reflexivity and only the body's
    conversion travels. A let step concludes at its zeta reduct, which is what
    the annotated [tLetIn] records and what the fold tracks.

    This is what a motive's congruence needs, and the tree did not have it. *)
(** A let declaration's two components, kept separate from its judgement so
    that the judgement itself can still be handed to the congruence. *)
Definition vdef_body_typing {Γ} {na : aname} {sd body ty}
    (hj : lift_typing typing Σ Γ
      (Judge (Some body) ty (Some sd) (Some na.(binder_relevance)))) :
    typing Σ Γ body ty := hj.1.

Definition vdef_type_typing {Γ} {na : aname} {sd body ty}
    (hj : lift_typing typing Σ Γ
      (Judge (Some body) ty (Some sd) (Some na.(binder_relevance)))) :
    typing Σ Γ ty (tSort sd).
Proof.
  destruct hj as [_ (s0 & hA & [[e _]])]. cbn in e. subst s0. exact hA.
Qed.

Lemma it_mkLambda_or_LetIn_conv (w : wf Σ) Γ (l : context) :
  forall T s t t',
  wf_local Σ (Γ ,,, l) ->
  typing Σ (Γ ,,, l) T (tSort s) ->
  cumulSpec0 typing Σ (Γ ,,, l) Conv t t' T ->
  cumulSpec0 typing Σ Γ Conv
    (it_mkLambda_or_LetIn l T s t) (it_mkLambda_or_LetIn l T s t')
    (it_type_of_lambda_or_LetIn l (T, s)).1.
Proof.
  induction l as [|d l ih]; intros T s t t' hw hT hc; [exact hc|].
  change (wf_local Σ ((Γ ,,, l) ,, d)) in hw.
  change (typing Σ ((Γ ,,, l) ,, d) T (tSort s)) in hT.
  change (cumulSpec0 typing Σ ((Γ ,,, l) ,, d) Conv t t' T) in hc.
  pose proof (hwl := (All_local_env_tip hw).1).
  pose proof (hj := (All_local_env_tip hw).2).
  destruct d as [na [body|] ty sd]; cbn in hj.
  - (* a let: the abstraction is a [tLetIn] and its type the zeta reduct *)
    apply ih; [exact hwl| |].
    + exact (substitution_let (wfΣ := w) hT).
    + eapply cumul_LetIn;
        [reflexivity|reflexivity
        |exact (typing_wf_sort w (vdef_type_typing hj))
        |exact hj
        |exact (cumul_Refl typing Σ _ Conv _ _ (vdef_body_typing hj))
        |exact (cumul_Refl typing Σ _ Conv _ _ (vdef_type_typing hj))
        |exact (cumul_Refl typing Σ _ Conv _ _ hT)
        |exact hc].
  - (* an assumption: the abstraction is a [tLambda] at the product *)
    apply ih; [exact hwl| |].
    + exact (type_Prod Σ (Γ ,,, l) na ty T sd s hj hT).
    + eapply cumul_Lambda;
        [reflexivity|reflexivity
        |exact (typing_wf_sort w (conv_boundary_vass_typ hj))
        |reflexivity|exact (typing_wf_sort w hT)
        |exact hj
        |exact (cumul_Refl typing Σ _ Conv _ _ (conv_boundary_vass_typ hj))
        |exact (cumul_Refl typing Σ _ Conv _ _ hT)
        |exact hc].
Qed.

(** The predicate's context reads its parameters, instance and context names,
    so those three equalities fix it; and then the MOTIVE's congruence is the
    abstraction above, since a motive is the return abstracted over that
    context with the same annotations on both sides. *)
Lemma predicate_context_eq_fields {ci : case_info} {md id p p'}
    (eparams : p'.(pparams) = p.(pparams))
    (einst : p'.(puinst) = p.(puinst))
    (epctx : p'.(pcontext) = p.(pcontext)) :
  case_predicate_context ci.(ci_ind) md id p'
  = case_predicate_context ci.(ci_ind) md id p.
Proof.
  unfold case_predicate_context, case_predicate_context_gen,
    pre_case_predicate_context_gen, inst_case_context.
  rw eparams einst epctx. reflexivity.
Qed.

(** *** A branch's type, when the predicate's RETURN moves

    A branch's type applies the motive, lifted past the branch's own context,
    to a spine the predicate's other fields compute: the constructor's indices
    and the constructor's node. So two predicates that agree on everything but
    their return give branch types that differ in that HEAD alone, and the
    motive's congruence travels along the shared spine.

    The walk the spine performs is not handed over by the branch judgement, so
    it is read back off the branch type's own sorting, which is: the branch
    type is an application, and an annotated application records the telescope
    it walked.

    This is what lets the view compare the branch BODIES at the left branch's
    type while the right predicate's return is merely convertible to the
    left's. *)
Definition branch_type_spine_args ind md (p : predicate term) k cd : list term :=
  (map (subst (List.rev p.(pparams)) #|cd.(cstr_args)|)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params))
            #|cd.(cstr_args)|)
      (map (subst_instance p.(puinst)) cd.(cstr_indices))))
  ++ [tConstruct ind k p.(puinst)
       (map (lift0 #|cd.(cstr_args)|) p.(pparams)
        ++ to_extended_list cd.(cstr_args))].

(** The branch type's shape, as the two pieces a spine congruence consumes. *)
Lemma case_branch_type_snd ind md id p br ptm k cd :
  (case_branch_type ind md id p br ptm k cd).2
  = mkApps (lift0 #|cd.(cstr_args)| ptm)
      (app_spine (lift_context #|cd.(cstr_args)| 0
            (case_predicate_context ind md id p))
        (Sort.super p.(psort)) (tSort p.(psort))
        (branch_type_spine_args ind md p k cd)).
Proof. reflexivity. Qed.

(** How many arguments that spine carries: one per index of the inductive,
    plus the scrutinee's own slot, which is what the predicate context's
    assumptions count. *)
Lemma branch_type_spine_arity (w : wf Σ) {ci : case_info} {md id p k cd}
    (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd)
    (cache : eq_context_upto_names p.(pcontext)
      (ind_predicate_context ci.(ci_ind) md id)) :
  #|branch_type_spine_args ci.(ci_ind) md p k cd|
  = context_assumptions (lift_context #|cd.(cstr_args)| 0
      (case_predicate_context ci.(ci_ind) md id p)).
Proof.
  rw /branch_type_spine_args length_app !length_map /=
    (declared_constructor_indices_length (wfΣ := w) hd)
    context_assumptions_lift_context (case_predicate_context_eq cache)
    /inst_case_predicate_context inst_case_context_assumptions
    (eq_context_upto_names_context_assumptions _ _ cache)
    /ind_predicate_context /= /expand_lets_ctx /expand_lets_k_ctx
    !context_assumptions_subst_context context_assumptions_lift_context.
  lia.
Qed.

(** Congruence for a telescope application whose walk returns a SORT: the two
    heads' conversion travels along the same spine, and the result is still at
    the sort the walk returns. *)
Lemma cumul_app_spine_sort (w : wf Σ) {Γ Δ args f f' ps} :
  wf_local Σ (Γ ,,, Δ) ->
  wf_sort Σ ps ->
  ctx_inst (typing Σ) Γ args (List.rev Δ) ->
  typing Σ Γ f (it_mkProd_or_LetIn Δ (Sort.super ps) (tSort ps)) ->
  typing Σ Γ f' (it_mkProd_or_LetIn Δ (Sort.super ps) (tSort ps)) ->
  cumulSpec0 typing Σ Γ Conv f f'
    (it_mkProd_or_LetIn Δ (Sort.super ps) (tSort ps)) ->
  cumulSpec0 typing Σ Γ Conv
    (mkApps f (app_spine Δ (Sort.super ps) (tSort ps) args))
    (mkApps f' (app_spine Δ (Sort.super ps) (tSort ps) args))
    (tSort ps).
Proof.
  intros hwf ws walk hf hf' he.
  pose proof (hss := type_Sort Σ (Γ ,,, Δ) ps hwf ws).
  pose proof (hP := type_annotated_prod (wfΣ := w) hss).
  pose proof (h := cumul_app_spine_tel (wfΣ := w) Γ (List.rev Δ)
    (Sort.super ps) (tSort ps) [] args f f'
    (tSort (it_sort_of_prod Δ (Sort.super ps)))).
  rw List.rev_involutive subst_telescope_empty !subst_empty in h.
  destruct (h walk hf hf' hP he) as [τ [_ result]].
  exact result.
Qed.

(** The motive's congruence at the PRODUCT its application walks: the fold
    [it_mkLambda_or_LetIn] reports its own type, which is convertible to that
    product, so the conversion is retyped. *)
Lemma it_mkLambda_or_LetIn_conv_prod (w : wf Σ) {Γ} {l : context} {ps t t'}
    (hwf : wf_local Σ (Γ ,,, l)) (ws : wf_sort Σ ps)
    (hc : cumulSpec0 typing Σ (Γ ,,, l) Conv t t' (tSort ps)) :
  cumulSpec0 typing Σ Γ Conv
    (it_mkLambda_or_LetIn l (tSort ps) (Sort.super ps) t)
    (it_mkLambda_or_LetIn l (tSort ps) (Sort.super ps) t')
    (it_mkProd_or_LetIn l (Sort.super ps) (tSort ps)).
Proof.
  pose proof (hss := type_Sort Σ (Γ ,,, l) ps hwf ws).
  eapply cumul_Cumul.
  - exact (it_mkLambda_or_LetIn_conv w Γ l _ _ t t' hwf hss hc).
  - exact (type_annotated_prod (wfΣ := w) hss).
  - exact (annotated_lambda_type_prod (wfΣ := w) hss).
Qed.

(** The branch type's congruence in the motive's BODY.  Both motives abstract
    over the SAME predicate context with the same annotations, so what moves
    is the body, and the spine the branch type applies is literally the same
    on the two sides. *)
Lemma case_branch_type_body_conv (w : wf Σ) {Γ} {ci : case_info}
    {md id p br k cd} {t t'}
    (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd)
    (cache : eq_context_upto_names p.(pcontext)
      (ind_predicate_context ci.(ci_ind) md id))
    (alpha : eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd))
    (ws : wf_sort Σ p.(psort))
    (hwfp : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
    (hL : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      t (tSort p.(psort)))
    (hR : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      t' (tSort p.(psort)))
    (hc : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv t t' (tSort p.(psort)))
    (hwfb : wf_local Σ (Γ ,,,
      case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd))
    (hsorted : typing Σ (Γ ,,,
        case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)
      (case_branch_type ci.(ci_ind) md id p br
        (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) md id p)
          (tSort p.(psort)) (Sort.super p.(psort)) t) k cd).2
      (tSort p.(psort))) :
  cumulSpec0 typing Σ (Γ ,,,
      case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd) Conv
    (case_branch_type ci.(ci_ind) md id p br
      (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) md id p)
        (tSort p.(psort)) (Sort.super p.(psort)) t) k cd).2
    (case_branch_type ci.(ci_ind) md id p br
      (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) md id p)
        (tSort p.(psort)) (Sort.super p.(psort)) t') k cd).2
    (tSort p.(psort)).
Proof.
  set (predctx := case_predicate_context ci.(ci_ind) md id p) in *.
  set (brctx := case_branch_context ci.(ci_ind) md p
    (forget_types br.(bcontext)) cd) in *.
  set (n := #|cd.(cstr_args)|) in *.
  pose proof (hss := type_Sort Σ (Γ ,,, predctx) p.(psort) hwfp ws).
  (* the branch's context is as long as the constructor's arguments *)
  assert (lengthBranch : #|brctx| = n).
  { rw /brctx (case_branch_context_eq alpha) /inst_case_branch_context
      inst_case_context_length.
    pose proof (All2_length alpha) as lengths.
    rw cstr_branch_context_length in lengths. exact lengths. }
  (* the telescope the spine walks, weakened past the branch's context *)
  assert (wfExtended : wf_local Σ (Γ ,,, brctx ,,, lift_context n 0 predctx)).
  { eapply (weakening_wf_local_eq (wfΣ := w));
      [exact hwfp|exact hwfb|exact (eq_sym lengthBranch)]. }
  (* the walk, read back off the branch type's sorting *)
  rw case_branch_type_snd in hsorted.
  assert (walk : ctx_inst (typing Σ) (Γ ,,, brctx)
    (branch_type_spine_args ci.(ci_ind) md p k cd)
    (List.rev (lift_context n 0 predctx))).
  { eapply ctx_inst_of_app_spine;
      [exact (branch_type_spine_arity w hd cache)|exact hsorted]. }
  (* the two motives, typed and compared at the product the spine walks *)
  assert (liftProd : forall u, typing Σ (Γ ,,, predctx) u (tSort p.(psort)) ->
    typing Σ (Γ ,,, brctx)
      (lift0 n (it_mkLambda_or_LetIn predctx (tSort p.(psort))
        (Sort.super p.(psort)) u))
      (it_mkProd_or_LetIn (lift_context n 0 predctx)
        (Sort.super p.(psort)) (tSort p.(psort)))).
  { intros u hu.
    pose proof (hm := weakening Σ Γ brctx
      (it_mkLambda_or_LetIn predctx (tSort p.(psort)) (Sort.super p.(psort)) u)
      (it_mkProd_or_LetIn predctx (Sort.super p.(psort)) (tSort p.(psort)))
      w hwfb (type_annotated_lambda_prod (wfΣ := w) hu hss)).
    rw lengthBranch lift_it_mkProd_or_LetIn in hm. exact hm. }
  assert (heads : cumulSpec0 typing Σ (Γ ,,, brctx) Conv
    (lift0 n (it_mkLambda_or_LetIn predctx (tSort p.(psort))
      (Sort.super p.(psort)) t))
    (lift0 n (it_mkLambda_or_LetIn predctx (tSort p.(psort))
      (Sort.super p.(psort)) t'))
    (it_mkProd_or_LetIn (lift_context n 0 predctx)
      (Sort.super p.(psort)) (tSort p.(psort)))).
  { pose proof (hw := weakening_cumulSpec0 (wfΣ := w) (Γ := Γ) (Γ' := [])
      (Γ'' := brctx) hwfb
      (wf_local_closed_context (wfΣ := w) (wf_local_app_l Σ Γ predctx hwfp))
      (it_mkLambda_or_LetIn_conv_prod w hwfp ws hc)).
    rw lengthBranch lift_it_mkProd_or_LetIn in hw. exact hw. }
  rw !case_branch_type_snd.
  eapply (cumul_app_spine_sort w);
    [exact wfExtended|exact ws|exact walk
    |exact (liftProd t hL)|exact (liftProd t' hR)|exact heads].
Qed.

(** The two branch types of two predicates that differ only in their return:
    the branch type reads the predicate's parameters, instance, sort and
    context names, and all four agree, so the right-hand branch type IS the
    left's with the motive's body replaced. *)
Lemma case_branch_type_fields {ci : case_info} {md id p p' br k cd}
    (eparams : p'.(pparams) = p.(pparams))
    (einst : p'.(puinst) = p.(puinst))
    (epctx : p'.(pcontext) = p.(pcontext))
    (esort : p'.(psort) = p.(psort)) :
  case_branch_type ci.(ci_ind) md id p' br
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd
  = case_branch_type ci.(ci_ind) md id p br
      (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) md id p)
        (tSort p.(psort)) (Sort.super p.(psort)) p'.(preturn)) k cd.
Proof.
  unfold case_branch_type, case_branch_type_gen, case_motive,
    case_predicate_context.
  rw eparams einst epctx esort. reflexivity.
Qed.

Lemma case_branch_type_conv (w : wf Σ) {Γ} {ci : case_info} {md id p p' br k cd}
    (eparams : p'.(pparams) = p.(pparams))
    (einst : p'.(puinst) = p.(puinst))
    (epctx : p'.(pcontext) = p.(pcontext))
    (esort : p'.(psort) = p.(psort))
    (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd)
    (cache : eq_context_upto_names p.(pcontext)
      (ind_predicate_context ci.(ci_ind) md id))
    (alpha : eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd))
    (ws : wf_sort Σ p.(psort))
    (hwfp : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
    (hL : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)))
    (hR : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p'.(preturn) (tSort p.(psort)))
    (hret : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) p'.(preturn) (tSort p.(psort)))
    (hwfb : wf_local Σ (Γ ,,,
      case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd))
    (hsorted : typing Σ (Γ ,,,
        case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)
      (case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
      (tSort p.(psort))) :
  cumulSpec0 typing Σ (Γ ,,,
      (case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).1) Conv
    (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
    (case_branch_type ci.(ci_ind) md id p' br
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd).2
    (tSort p.(psort)).
Proof.
  rw case_branch_type_fst
    (case_branch_type_fields (ci := ci) (md := md) (id := id) (br := br)
      (k := k) (cd := cd) eparams einst epctx esort).
  exact (case_branch_type_body_conv w hd cache alpha ws hwfp hL hR hret hwfb
    hsorted).
Qed.

(** *** The two branch types when the PARAMETERS differ

    A branch's type is the motive applied to the constructor's indices and
    the constructor's node, and the parameters are read by all three: by the
    motive, through the predicate context it abstracts over, and by the
    indices and the node themselves. So the two types differ in their head,
    in the spine's arguments AND in the telescope those arguments are
    annotated from, which is one difference too many for a spine congruence.

    BETA removes all three at once. The motive applied to its own spine
    reduces to the RETURN substituted by that spine
    ([annotated_beta_telescope]), and the reduct has no application node left,
    so no annotation the two sides could disagree about. What is left is two
    substitutions applied to two returns, which is a substitution congruence:
    the returns' own conversion carried through one substitution
    ([substitution_cumulSpec0]), and then one return carried from one
    substitution to the other ([typing_subst_congr_list2]).

    The substitutions are the two spines, and their relation is what this
    takes as a premise: it is the branch's analogue of what
    [case_predicate_conv_subslet] proves for the node itself. *)
Definition case_branch_spine_tel (ind : inductive) md id (p : predicate term)
    (cd : constructor_body) : context :=
  lift_context #|cd.(cstr_args)| 0 (case_predicate_context ind md id p).

Lemma case_branch_type_params_conv (w : wf Σ) {Γ} {ci : case_info}
    {md id p p' br br' k cd}
    (esort : compare_sort Σ Conv p.(psort) p'.(psort))
    (elen : #|case_predicate_context ci.(ci_ind) md id p'|
      = #|case_predicate_context ci.(ci_ind) md id p|)
    (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd)
    (cacheL : eq_context_upto_names p.(pcontext)
      (ind_predicate_context ci.(ci_ind) md id))
    (cacheR : eq_context_upto_names p'.(pcontext)
      (ind_predicate_context ci.(ci_ind) md id))
    (alphaL : eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd))
    (hwfbL : wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd))
    (* the right branch's context, so that its type can be read in the left *)
    (ccb : cumul_ctx Σ
      (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd)
      (Γ ,,, case_branch_context ci.(ci_ind) md p'
        (forget_types br'.(bcontext)) cd))
    (* the two lifted predicate contexts, inside the left branch's *)
    (ccp : conv_ctx Σ
      (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd
        ,,, case_branch_spine_tel ci.(ci_ind) md id p cd)
      (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd
        ,,, case_branch_spine_tel ci.(ci_ind) md id p' cd))
    (* the two returns, and their comparison in the LEFT predicate context *)
    (hretL : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)))
    (hretR : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p')
      p'.(preturn) (tSort p'.(psort)))
    (cret : cumulSpec0 typing Σ
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
      p.(preturn) p'.(preturn) (tSort p.(psort)))
    (* each branch type's sorting, in its own branch context *)
    (hsortedL : typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd)
      (case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
      (tSort p.(psort)))
    (hsortedR : typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p'
        (forget_types br'.(bcontext)) cd)
      (case_branch_type ci.(ci_ind) md id p' br'
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd).2
      (tSort p'.(psort)))
    (* and the two spines, related *)
    (hsub : forall τL τR,
      make_context_subst (List.rev (case_branch_spine_tel ci.(ci_ind) md id p cd))
        (branch_type_spine_args ci.(ci_ind) md p k cd) [] = Some τL ->
      make_context_subst (List.rev (case_branch_spine_tel ci.(ci_ind) md id p' cd))
        (branch_type_spine_args ci.(ci_ind) md p' k cd) [] = Some τR ->
      conv_subslet2 (Σ := Σ)
        (Γ ,,, case_branch_context ci.(ci_ind) md p
          (forget_types br.(bcontext)) cd) τL τR
        (case_branch_spine_tel ci.(ci_ind) md id p cd)
        (case_branch_spine_tel ci.(ci_ind) md id p' cd)) :
  cumulSpec0 typing Σ
    (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd) Conv
    (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
    (case_branch_type ci.(ci_ind) md id p' br'
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd).2
    (tSort p.(psort)).
Proof.
  set (n := #|cd.(cstr_args)|) in *.
  set (predctxL := case_predicate_context ci.(ci_ind) md id p) in *.
  set (predctxR := case_predicate_context ci.(ci_ind) md id p') in *.
  set (brctxL := case_branch_context ci.(ci_ind) md p
    (forget_types br.(bcontext)) cd) in *.
  (* the branch's context is as long as the constructor's arguments *)
  assert (lengthBranch : #|brctxL| = n).
  { rw /brctxL (case_branch_context_eq alphaL) /inst_case_branch_context
      inst_case_context_length.
    pose proof (All2_length alphaL) as lengths.
    rw cstr_branch_context_length in lengths. exact lengths. }
  (* the right branch type, read in the LEFT branch's context *)
  pose proof (hsortedR' := context_cumulativity_typing (wfΣ := w) ccb hwfbL
    hsortedR).
  (* each side's walk, read back off its sorting *)
  rw case_branch_type_snd in hsortedL, hsortedR'.
  assert (walkL : ctx_inst (typing Σ) (Γ ,,, brctxL)
    (branch_type_spine_args ci.(ci_ind) md p k cd)
    (List.rev (case_branch_spine_tel ci.(ci_ind) md id p cd))).
  { eapply ctx_inst_of_app_spine;
      [exact (branch_type_spine_arity w hd cacheL)|exact hsortedL]. }
  assert (walkR : ctx_inst (typing Σ) (Γ ,,, brctxL)
    (branch_type_spine_args ci.(ci_ind) md p' k cd)
    (List.rev (case_branch_spine_tel ci.(ci_ind) md id p' cd))).
  { eapply ctx_inst_of_app_spine;
      [exact (branch_type_spine_arity w hd cacheR)|exact hsortedR']. }
  (* the two returns, weakened past the branch's context *)
  assert (hliftL : typing Σ (Γ ,,, brctxL
      ,,, case_branch_spine_tel ci.(ci_ind) md id p cd)
    (lift n #|predctxL| p.(preturn)) (tSort p.(psort))).
  { pose proof (h := weakening_typing (wfΣ := w) (Γ := Γ) (Γ' := predctxL)
      (Γ'' := brctxL) hwfbL hretL).
    rw lengthBranch in h. exact h. }
  assert (hliftR : typing Σ (Γ ,,, brctxL
      ,,, case_branch_spine_tel ci.(ci_ind) md id p' cd)
    (lift n #|predctxL| p'.(preturn)) (tSort p'.(psort))).
  { pose proof (h := weakening_typing (wfΣ := w) (Γ := Γ) (Γ' := predctxR)
      (Γ'' := brctxL) hwfbL hretR).
    rw lengthBranch elen in h. exact h. }
  assert (hsortL : typing Σ (Γ ,,, brctxL
      ,,, case_branch_spine_tel ci.(ci_ind) md id p cd)
    (tSort p.(psort)) (tSort (Sort.super p.(psort)))).
  { apply type_Sort; [exact (typing_wf_local hliftL)
                     |exact (typing_wf_sort w hliftL)]. }
  assert (hsortR : typing Σ (Γ ,,, brctxL
      ,,, case_branch_spine_tel ci.(ci_ind) md id p' cd)
    (tSort p'.(psort)) (tSort (Sort.super p'.(psort)))).
  { apply type_Sort; [exact (typing_wf_local hliftR)
                     |exact (typing_wf_sort w hliftR)]. }
  (* beta on each side *)
  destruct (annotated_beta_telescope (wfΣ := w) walkL hliftL hsortL)
    as [τL [hmL cbetaL]].
  destruct (annotated_beta_telescope (wfΣ := w) walkR hliftR hsortR)
    as [τR [hmR cbetaR]].
  pose proof (hrel := hsub τL τR hmL hmR).
  pose proof (hsubL := conv_subslet2_left hrel).
  (* the returns' comparison, weakened and then substituted *)
  assert (cliftret : cumulSpec0 typing Σ (Γ ,,, brctxL
      ,,, case_branch_spine_tel ci.(ci_ind) md id p cd) Conv
    (lift n #|predctxL| p.(preturn)) (lift n #|predctxL| p'.(preturn))
    (tSort p.(psort))).
  { pose proof (h := weakening_cumulSpec0 (wfΣ := w) (Γ := Γ)
      (Γ' := predctxL) (Γ'' := brctxL) hwfbL
      (wf_local_closed_context (wfΣ := w) (typing_wf_local hretL)) cret).
    rw lengthBranch in h. exact h. }
  assert (csubst1 : cumulSpec0 typing Σ (Γ ,,, brctxL) Conv
    (subst0 τL (lift n #|predctxL| p.(preturn)))
    (subst0 τL (lift n #|predctxL| p'.(preturn))) (tSort p.(psort))).
  { exact (substitution_cumulSpec0 (wfΣ := w) (Δ := []) hsubL
      (typing_wf_local hliftL) cliftret). }
  (* and the same return, carried from one substitution to the other *)
  assert (hmid : typing Σ (Γ ,,, brctxL
      ,,, case_branch_spine_tel ci.(ci_ind) md id p cd)
    (lift n #|predctxL| p'.(preturn)) (tSort p.(psort))).
  { apply (context_cumulativity_typing (wfΣ := w) (conv_ctx_cumul_ctx ccp)
      (typing_wf_local hliftL)).
    eapply typing_sort_move;
      [exact (typing_wf_sort w hliftR)|exact (typing_wf_sort w hliftL)
      |now apply compare_sort_sym'|exact (typing_wf_local hliftR)|exact hliftR]. }
  assert (csubst2 : cumulSpec0 typing Σ (Γ ,,, brctxL) Conv
    (subst0 τL (lift n #|predctxL| p'.(preturn)))
    (subst0 τR (lift n #|predctxL| p'.(preturn))) (tSort p.(psort))).
  { exact (typing_subst_congr_list2 (wfΣ := w) hwfbL
      (typing_wf_local hliftR)
      (conv_ctx_cumul_ctx (conv_ctx_sym (typing_wf_local hliftL)
        (typing_wf_local hliftR) ccp))
      hrel hmid). }
  (* the two heads, in the shape beta reads them *)
  assert (eheadL : lift0 n (case_motive predctxL p)
    = it_mkLambda_or_LetIn (case_branch_spine_tel ci.(ci_ind) md id p cd)
        (tSort p.(psort)) (Sort.super p.(psort))
        (lift n #|predctxL| p.(preturn))).
  { rw /case_motive /case_branch_spine_tel lift_it_mkLambda_or_LetIn
      Nat.add_0_r. reflexivity. }
  assert (eheadR : lift0 n (case_motive predctxR p')
    = it_mkLambda_or_LetIn (case_branch_spine_tel ci.(ci_ind) md id p' cd)
        (tSort p'.(psort)) (Sort.super p'.(psort))
        (lift n #|predctxL| p'.(preturn))).
  { rw /case_motive /case_branch_spine_tel lift_it_mkLambda_or_LetIn
      Nat.add_0_r elen. reflexivity. }
  (* and now the chain *)
  pose proof (hcl := wf_local_closed_context (wfΣ := w) hwfbL).
  rw !case_branch_type_snd eheadL eheadR.
  eapply cumul_Trans; [exact hcl|exact cbetaL|].
  eapply cumul_Trans; [exact hcl|exact csubst1|].
  eapply cumul_Trans; [exact hcl|exact csubst2|].
  apply cumul_Sym. eapply conv_retarget; [exact cbetaR|].
  pose proof (cumul_typing w _ Conv _ _ _ cbetaR).1 as hbetaR.
  eapply typing_sort_move;
    [exact (typing_wf_sort w hbetaR)|exact (typing_wf_sort w hretL)
    |now apply compare_sort_sym'|exact (typing_wf_local hbetaR)|exact hbetaR].
Qed.


(** The arguments of two convertible saturated inductive nodes, compared along
    the declared telescope. This is the INJECTIVITY the view assumes, read at
    an inductive node: a conversion of two weak head normal types that are
    both sorted agrees on the type constructor, and for an inductive node that
    agreement IS the walk over the arguments. *)
(** The same walk when the two nodes carry different instances, which is what
    the view's congruence allows, and read at the TYPED relation its argument
    walk reports. This is the inverse of that walk: a refuted argument refutes
    the pair of nodes. *)
Definition ind_node_conv_walk_at (w : wf Σ) {Γ ind u u' args args' md id s s'}
    (hd : declared_inductive Σ ind md id)
    (hL : typing Σ Γ (tInd ind u args) (tSort s))
    (hR : typing Σ Γ (tInd ind u' args') (tSort s'))
    (hconv : cumulSpec0 typing Σ Γ Conv
      (tInd ind u args) (tInd ind u' args') (tSort s)) :
    ∥ cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) Γ
        args args' (List.rev (ind_telescope md id u)) ∥.
Proof.
  destruct hInj as [inj]. destruct hHeads as [quot].
  pose proof (agreement := inj Γ Conv (tInd ind u args) (tInd ind u' args')
    s s' s (PCUICNormalCertificate.TypingCertificates.dn_whnf_ind Σ Γ ind u args)
    (PCUICNormalCertificate.TypingCertificates.dn_whnf_ind Σ Γ ind u' args') hL hR hconv).
  apply sq. depelim agreement.
  - assert (he : mdecl = md /\ idecl = id).
    { pose proof hd as h1. pose proof d as h2.
      unshelve eapply declared_inductive_to_gen in h1; tea.
      unshelve eapply declared_inductive_to_gen in h2; tea.
      destruct (declared_inductive_inj h2 h1) as [-> ->]. now split. }
    destruct he as [-> ->]. exact c2.
  - exfalso. now eapply deep_whne_not_ind.
Qed.

Definition ind_node_arguments_moved {Γ ind ind' u u' args args' md id A}
    (family : ind' = ind)
    (hd : declared_inductive Σ ind md id)
    (hL : ∥ typing Σ Γ (tInd ind u args) A ∥)
    (hR : ∥ typing Σ Γ (tInd ind' u' args') A ∥)
    (hconv : ∥ cumulSpec0 typing Σ Γ Conv
      (tInd ind u args) (tInd ind' u' args') A ∥) :
    ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args'
        (List.rev (ind_telescope md id u)) ∥.
Proof.
  subst ind'.
  pose proof wfΣ as wellformed. destruct wellformed as [w].
  destruct hL as [hL0]. destruct hR as [hR0]. destruct hconv as [conv].
  pose proof (ComputationalSoundness.annotated_ind_node_sort w hd hL0) as principalL.
  pose proof (ComputationalSoundness.annotated_ind_node_sort w hd hR0) as principalR.
  destruct (ind_node_conv_walk_at w hd principalL principalR
    (conversion_retype w conv principalL)) as [plain].
  apply sq.
  exact (cumul_ctx_inst_impl (cumul' := typed_cumul (Σ := Σ)) plain
    (fun a a' A0 cc => (cc, cumul_typing w _ Conv a a' A0 cc))).
Qed.

Definition ind_node_conv_walk (w : wf Σ) {Γ ind u args args' md id s s'}
    (hd : declared_inductive Σ ind md id)
    (hL : typing Σ Γ (tInd ind u args) (tSort s))
    (hR : typing Σ Γ (tInd ind u args') (tSort s'))
    (hconv : cumulSpec0 typing Σ Γ Conv
      (tInd ind u args) (tInd ind u args') (tSort s)) :
    ∥ cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) Γ
        args args' (List.rev (ind_telescope md id u)) ∥.
Proof.
  destruct hInj as [inj]. destruct hHeads as [quot].
  pose proof (agreement := inj Γ Conv (tInd ind u args) (tInd ind u args')
    s s' s (PCUICNormalCertificate.TypingCertificates.dn_whnf_ind Σ Γ ind u args)
    (PCUICNormalCertificate.TypingCertificates.dn_whnf_ind Σ Γ ind u args') hL hR hconv).
  apply sq. depelim agreement.
  - assert (he : mdecl = md /\ idecl = id).
    { pose proof hd as h1. pose proof d as h2.
      unshelve eapply declared_inductive_to_gen in h1; tea.
      unshelve eapply declared_inductive_to_gen in h2; tea.
      destruct (declared_inductive_inj h2 h1) as [-> ->]. now split. }
    destruct he as [-> ->]. exact c2.
  - exfalso. now eapply deep_whne_not_ind.
Qed.


(** *** The two spines, related

    What [case_branch_type_params_conv] asks for is the relation between the
    two substitutions the two spines make. It factors into two steps that the
    tree already proves, glued at the LEFT telescope:

    - the two argument lists, walked along the LEFT telescope, give two
      substitutions of it that are related ([cumul_ctx_inst_subslet]);
    - the RIGHT list, read along each telescope, gives two substitutions that
      are related because the two telescopes are
      ([conv_subslet2_of_ctx_rel], which is exactly one declared context
      instantiated twice by the same arguments);
    - and [conv_subslet2_trans] composes them at the middle telescope.

    So all that a differing parameter block has to supply is ONE walk: the two
    spines' arguments, compared along the left telescope. *)
(** ** A predicate differing in its indices and its RETURN

    A branch's type reads the predicate's parameters, instance, sort and
    context names: that is its FRAME, and it is what this shape keeps equal.
    The two fields the frame leaves free are the ones nothing in a branch's
    type reads directly: the INDICES, which only the scrutinee's type carries,
    and the RETURN, which reaches a branch's type through the motive alone and
    so reaches it up to conversion ([case_branch_type_conv]). *)
Definition pred_frame (p : predicate term) :=
  (p.(pparams), p.(puinst), p.(psort), p.(pcontext)).

Definition pred_frame_params {p p'} (e : pred_frame p' = pred_frame p) :
    p'.(pparams) = p.(pparams) := f_equal (fun x => x.1.1.1) e.
Definition pred_frame_inst {p p'} (e : pred_frame p' = pred_frame p) :
    p'.(puinst) = p.(puinst) := f_equal (fun x => x.1.1.2) e.
Definition pred_frame_sort {p p'} (e : pred_frame p' = pred_frame p) :
    p'.(psort) = p.(psort) := f_equal (fun x => x.1.2) e.
Definition pred_frame_context {p p'} (e : pred_frame p' = pred_frame p) :
    p'.(pcontext) = p.(pcontext) := f_equal (fun x => x.2) e.

Definition pred_frame_predicate_context {ci : case_info} {md id p p'}
    (e : pred_frame p' = pred_frame p) :
  case_predicate_context ci.(ci_ind) md id p'
  = case_predicate_context ci.(ci_ind) md id p :=
  predicate_context_eq_fields (ci := ci) (md := md) (id := id)
    (pred_frame_params e) (pred_frame_inst e) (pred_frame_context e).

(** The right node's branch type, read where the left node's is: the frame
    fixes everything but the motive's body, which the return supplies. *)
Definition pred_frame_branch_type {ci : case_info} {md id p p' br i cdecl}
    (e : pred_frame p' = pred_frame p) :
  case_branch_type ci.(ci_ind) md id p' br
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') i cdecl
  = case_branch_type ci.(ci_ind) md id p br
      (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) md id p)
        (tSort p.(psort)) (Sort.super p.(psort)) p'.(preturn)) i cdecl :=
  case_branch_type_fields (pred_frame_params e) (pred_frame_inst e)
    (pred_frame_context e) (pred_frame_sort e).

(** The branches, when the two nodes agree on every field of the predicate a
    branch's type reads and on every branch's CONTEXT, and differ only in the
    bodies. A branch's type reads its context and those fields and not its
    body, so the two sides' branch contexts and types are the same term and
    nothing has to be moved. *)
Definition all2i_head_squash {A B} {R : nat -> A -> B -> Type} {n x y l r}
    (h : ∥ All2i R n (x :: l) (y :: r) ∥) :
    ∥ R n x y ∥ × ∥ All2i R (S n) l r ∥.
Proof.
  destruct h as [h]. depelim h.
  match goal with k : R _ x y |- _ => exact (sq k, sq h) end.
Qed.

(** Each branch's constructor is DECLARED: the branch typing walks the
    declared constructors in order, so the walk's index IS the constructor's
    position, and the walk can hand that declaration to what it calls. The
    index arithmetic is done here, once, so that none of it reaches the
    checker's own recursion. *)
Lemma all2i_declared {R : nat -> constructor_body -> branch term -> Type}
    {ind md id} (hd : declared_inductive Σ ind md id) {n ctors brs} :
  (forall i cd, nth_error ctors i = Some cd ->
    nth_error id.(ind_ctors) (n + i) = Some cd) ->
  All2i R n ctors brs ->
  All2i (fun i cd br => declared_constructor Σ (ind, i) md id cd × R i cd br)
    n ctors brs.
Proof.
  induction ctors as [|cd ctors ih] in n, brs |- *; intros suffix h;
    depelim h; [constructor|].
  constructor.
  - split; [|assumption].
    split; [exact hd|].
    pose proof (h0 := suffix 0 cd eq_refl). rw Nat.add_0_r in h0. exact h0.
  - apply (ih (S n)); [|assumption].
    intros j cd' e. rw Nat.add_succ_comm. exact (suffix (S j) cd' e).
Qed.

(** What the branch typing records for one branch, named so that a walk over
    the branches can state what it consumes. *)
Definition branch_judgement Γ (ci : case_info) md id p ps ptm i cdecl br : Type :=
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci md cdecl)
  × (wf_local Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).1)
     × (typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).1)
          br.(bbody) (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).2
        × typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).1)
            (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).2 (tSort ps))).

Definition case_branches_judgements {Γ} {ci : case_info} {md id p ps ptm brs}
    (h : ∥ case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
        ptm brs ∥) :
    ∥ All2i (branch_judgement Γ ci md id p ps ptm) 0 id.(ind_ctors) brs ∥.
Proof. destruct h as [[_ brsty]]. exact (sq brsty). Qed.

(** The same judgements, each with its constructor's declaration. *)
Definition branch_declared Γ (ci : case_info) md id p ps ptm i cdecl br : Type :=
  declared_constructor Σ (ci.(ci_ind), i) md id cdecl
  × branch_judgement Γ ci md id p ps ptm i cdecl br.

Definition case_branches_declared {Γ} {ci : case_info} {md id p ps ptm brs}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (h : ∥ All2i (branch_judgement Γ ci md id p ps ptm) 0 id.(ind_ctors) brs ∥) :
    ∥ All2i (branch_declared Γ ci md id p ps ptm) 0 id.(ind_ctors) brs ∥.
Proof.
  destruct h as [h]. apply sq.
  exact (all2i_declared (n := 0) (ctors := id.(ind_ctors)) hd
    (fun i cd e => e) h).
Qed.

(** The branch's own context, well formed, which the retyping of a moved body
    needs and [branch_body_typing] does not report. *)
Definition branch_context_wf {Γ} {ci : case_info} {md id p ps ptm i cdecl br}
    (h : ∥ branch_judgement Γ ci md id p ps ptm i cdecl br ∥) :
    ∥ wf_local Σ (Γ ,,,
        (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).1) ∥.
Proof. destruct h as [[_ [hwf _]]]. exact (sq hwf). Qed.

Definition branch_body_typing {Γ} {ci : case_info} {md id p ps ptm i cdecl br}
    (h : ∥ branch_judgement Γ ci md id p ps ptm i cdecl br ∥) :
    ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).1)
        br.(bbody) (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).2 ∥
    × ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).1)
        (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).2 (tSort ps) ∥
    × ∥ eq_context_upto_names br.(bcontext)
        (cstr_branch_context ci md cdecl) ∥.
Proof.
  destruct h as [[econtext [_ [hbody hsort]]]].
  exact (sq hbody, (sq hsort, sq econtext)).
Qed.

(** The right branch's body, read where the left branch's is. *)
Definition branch_body_moved {Γ} {ci : case_info} {md id p ptm i cdecl br br'}
    (econtext : br'.(bcontext) = br.(bcontext))
    (h : ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br' ptm i cdecl).1)
        br'.(bbody) (case_branch_type ci.(ci_ind) md id p br' ptm i cdecl).2 ∥) :
    ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).1)
        br'.(bbody) (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).2 ∥.
Proof.
  unfold case_branch_type, case_branch_type_gen in *.
  rw econtext in h. exact h.
Qed.

(** The right branch's body, read where the left branch's is, across ALL
    THREE differences: the right node's predicate frame, its return, and the
    right branch's context. The frame and the context are rewritings, since
    nothing in a branch's type reads an index. The RETURN is not: it reaches
    the branch's type through the motive, so the two types are only
    CONVERTIBLE and the body is retyped across that conversion. *)
Definition branch_body_moved_frame {Γ} {ci : case_info}
    {md id p p' i cdecl br br'}
    (eframe : pred_frame p' = pred_frame p)
    (econtext : br'.(bcontext) = br.(bcontext))
    (hd : ∥ declared_constructor Σ (ci.(ci_ind), i) md id cdecl ∥)
    (cache : ∥ eq_context_upto_names p.(pcontext)
      (ind_predicate_context ci.(ci_ind) md id) ∥)
    (hL : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)) ∥)
    (hR : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p'.(preturn) (tSort p.(psort)) ∥)
    (hret : ∥ cumulSpec0 typing Σ
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
      p.(preturn) p'.(preturn) (tSort p.(psort)) ∥)
    (alpha : ∥ eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cdecl) ∥)
    (hwfb : ∥ wf_local Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
        i cdecl).1) ∥)
    (hsorted : ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
          i cdecl).1)
        (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
          i cdecl).2 (tSort p.(psort)) ∥)
    (h : ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p' br'
          (case_motive (case_predicate_context ci.(ci_ind) md id p') p')
          i cdecl).1)
        br'.(bbody)
        (case_branch_type ci.(ci_ind) md id p' br'
          (case_motive (case_predicate_context ci.(ci_ind) md id p') p')
          i cdecl).2 ∥) :
    ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
          i cdecl).1)
        br'.(bbody)
        (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
          i cdecl).2 ∥.
Proof.
  rw (pred_frame_branch_type (ci := ci) (md := md) (id := id) (br := br')
    (i := i) (cdecl := cdecl) eframe) in h.
  pose proof (moved := branch_body_moved (p := p) econtext h).
  destruct wfΣ as [w].
  destruct moved as [hbody]. destruct alpha as [ha]. destruct hd as [hdc].
  destruct cache as [hca]. destruct hL as [hl]. destruct hR as [hr].
  destruct hret as [hc]. destruct hwfb as [hwf]. destruct hsorted as [hs].
  apply sq. eapply type_Conv; [exact hbody|exact hs|].
  apply cumul_Sym.
  exact (case_branch_type_body_conv w hdc hca ha
    (typing_wf_sort w hl) (typing_wf_local hl) hl hr hc hwf hs).
Qed.

(** One branch's comparison, from its body's. *)
Definition branch_comparison {Γ} {ci : case_info} {md id p ptm i cdecl br br'}
    (econtext : br'.(bcontext) = br.(bcontext))
    (bodies : ∥ cumulSpec0 typing Σ
        (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).1) Conv
        br.(bbody) br'.(bbody)
        (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).2 ∥)
    (econtexts : ∥ eq_context_upto_names br.(bcontext)
        (cstr_branch_context ci md cdecl) ∥) :
    ∥ cumul_branch (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p br br'
        (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).2 ∥.
Proof.
  destruct wfΣ as [w]. destruct bodies as [c]. destruct econtexts as [ec].
  apply sq. split.
  - rw econtext. exact (eq_context_upto_names_refl _).
  - rw -(case_branch_context_eq ec). exact c.
Qed.

(** Branch caches may choose different binder names. Their own typing
    certificates identify both caches with the declared constructor context. *)
Definition branch_comparison_alpha {Γ} {ci : case_info} {md id p ptm i cdecl br br'}
    (bodies : ∥ cumulSpec0 typing Σ
        (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).1) Conv
        br.(bbody) br'.(bbody)
        (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).2 ∥)
    (left_cache : ∥ eq_context_upto_names br.(bcontext)
        (cstr_branch_context ci md cdecl) ∥)
    (right_cache : ∥ eq_context_upto_names br'.(bcontext)
        (cstr_branch_context ci md cdecl) ∥) :
    ∥ cumul_branch (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p br br'
        (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).2 ∥.
Proof.
  destruct bodies as [c], left_cache as [ecL], right_cache as [ecR].
  apply sq. split.
  - eapply alpha_eq_trans; [exact ecL|]. now apply alpha_eq_symmmetric.
  - rw -(case_branch_context_eq ecL). exact c.
Qed.

(** Read a declarative branch comparison at the type used by its typing
    certificate. The comparison's existential type need not be canonical. *)
Definition branch_body_conversion_inverse
    {Γ ci md id p ps ptm i cdecl br br' ty}
    (judge : ∥ branch_judgement Γ ci md id p ps ptm i cdecl br ∥)
    (converted : ∥ cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p br br' ty ∥) :
    ∥ cumulSpec0 typing Σ
      (Γ ,,, (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).1) Conv
      br.(bbody) br'.(bbody)
      (case_branch_type ci.(ci_ind) md id p br ptm i cdecl).2 ∥.
Proof.
  destruct wfΣ as [w].
  destruct (branch_body_typing judge).1 as [typed].
  destruct (branch_body_typing judge).2.2 as [alpha].
  destruct converted as [[_ converted]]. apply sq.
  rw -(case_branch_context_eq alpha) in converted.
  exact (conversion_retype w converted typed).
Qed.

Definition branch_comparisons_cons_inverse {Γ p br br' brs brs'}
    (converted : ∥ ∑ typs, cumul_branches
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B)
      Γ p (br :: brs) (br' :: brs') typs ∥) :
    (∥ ∑ ty, cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p br br' ty ∥) ×
    (∥ ∑ typs, cumul_branches
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p brs brs' typs ∥).
Proof.
  destruct converted as [[typs converted]]. depelim converted.
  split; apply sq; eexists; eassumption.
Qed.

(** ** Matches, where only the scrutinee differs

    The heaviest rule in the system, taken here in its simplest useful shape:
    the two nodes agree on the predicate and on every branch, and differ only
    in the SCRUTINEE. That is the pair a checker meets when one match is
    applied to two convertible terms, and it needs no walk at all: the
    predicate's and the branches' comparisons are reflexivity and the single
    recursive call is on the scrutinees. The general shape wants two walks,
    over the predicate's parameters and indices along the declared telescope
    and over the branches along the constructors; [case_comparison_step] takes
    its premises either way, which is what makes this shape worth having on its
    own. That lemma is also what discharges the rule's hard premise, the RIGHT
    node read at the LEFT node's result type, which a dependent motive makes
    depend on the predicate, the indices and the scrutinee at once.

    [case_side_conditions] carries [p.(pindices) = indices] and
    [p.(psort) = ps], so the checker uses the node's own annotations and the
    inversion's existentials are never computed. *)
Definition case_node_data {Γ ci p c brs md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ (typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
         p.(preturn) (tSort p.(psort)))
      × (typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
      × case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
          md id p.(pindices) (case_predicate_context ci.(ci_ind) md id p)
      × case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
          md id (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct (inversion_tCase (wfΣ := w) h)
    as [md' [id' [indices [ps [hd' [hret [hc [hside [hbr _]]]]]]]]].
  assert (he : md' = md /\ id' = id).
  { pose proof hd as h1. pose proof hd' as h2.
    unshelve eapply declared_inductive_to_gen in h1; tea.
    unshelve eapply declared_inductive_to_gen in h2; tea.
    destruct (declared_inductive_inj h2 h1) as [-> ->]. now split. }
  destruct he as [-> ->].
  destruct hside as [eq_npars wf_pred cons wf_pctx conv_pctx allowed_elim
    elim_relevance ind_inst not_cofinite no_eta indices_eq sort_eq].
  subst indices ps.
  exact (sq (hret, (hc, (case_side_info _ _ _ _ _ _ _ _ _ _ _
    eq_npars wf_pred cons wf_pctx conv_pctx allowed_elim elim_relevance
    ind_inst not_cofinite no_eta eq_refl eq_refl, hbr)))).
Qed.

(** The scrutinee's type is a saturated inductive node, so it is sorted at the
    block's own sort, which the checker can compute. *)
Definition case_scrutinee_sorting {Γ ci p c brs md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
        (tSort id.(ind_sort)@[p.(puinst)]) ∥.
Proof.
  destruct (case_node_data hd ht) as [[_ [hc _]]].
  destruct wfΣ as [w].
  destruct (annotated_typing_boundary hc) as [s hs].
  exact (sq (conv_boundary_ind_exact (wfΣ := w) hd hs)).
Qed.

(** The branches compared with themselves. The types the comparison is indexed
    by are the ones the branch typing computes, and each branch's body is read
    in the instantiated context rather than the declared one, which is what
    [case_branch_context_eq] moves it to. *)
Definition case_branches_refl {Γ ci p ps md id ptm brs}
    (hbr : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
        ptm brs) :
    ∑ typs, cumul_branches
      (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A) Γ p brs brs typs.
Proof.
  destruct hbr as [wf_brs brsty]. clear wf_brs.
  induction brsty as [|i cdecl br ctors brs' hhead htail ih].
  - exists []. constructor.
  - destruct ih as [typs ctail].
    destruct hhead as [econtext [wfb [hbody hty]]].
    eexists (_ :: typs).
    constructor; [|exact ctail].
    refine (eq_context_upto_names_refl _, _).
    rw -(case_branch_context_eq econtext).
    exact (cumul_Refl typing Σ _ Conv _ _ hbody).
Qed.

Definition case_conversion {Γ ci p p' c c' brs brs' md id T}
    (eframe : pred_frame p' = pred_frame p)
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') T ∥)
    (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥)
    (scrutinees : ∥ cumulSpec0 typing Σ Γ Conv c c'
        (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥)
    (returns : ∥ cumulSpec0 typing Σ
        (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
        p.(preturn) p'.(preturn) (tSort p.(psort)) ∥)
    (branches : ∥ ∑ typs, cumul_branches
        (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p brs brs' typs ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p' c' brs') T ∥.
Proof.
  destruct (case_node_data hd ht) as [[hret [hc [hside hbr]]]].
  destruct (case_node_data hd hu) as [[hret' [hc' [hside' hbr']]]].
  destruct wfΣ as [w]. destruct ht as [h]. destruct scrutinees as [cscrut].
  destruct indices as [cw]. destruct branches as [[typs cbrs]].
  destruct returns as [cretD].
  pose proof (wfΓ := typing_wf_local h).
  pose proof (pctx := match hside with
    case_side_info _ _ _ _ cp _ _ _ _ _ _ _ => cp end).
  pose proof (epc := case_predicate_context_eq (ci := ci.(ci_ind))
    (mdecl := md) (idecl := id) (p := p) pctx).
  assert (euinst : cmp_universe_instance (compare_universe Σ Conv)
    p.(puinst) p'.(puinst))
    by exact (instance_comparison_refl (pred_frame_inst eframe)).
  assert (esort : compare_sort Σ Conv p.(psort) p'.(psort)).
  { rw (pred_frame_sort eframe). reflexivity. }
  assert (esort' : compare_sort Σ Conv p'.(psort) p.(psort)).
  { rw (pred_frame_sort eframe). reflexivity. }
  assert (cret : cumulSpec0 typing Σ
    (Γ ,,, PCUICCases.inst_case_predicate_context p) Conv
    p.(preturn) p'.(preturn) (tSort p.(psort))).
  { rw -epc. exact cretD. }
  assert (cpred : cumul_predicate
    (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A)
    (compare_universe Σ Conv) Γ p p'
    (List.rev (ind_telescope md id p.(puinst))) p.(psort)).
  { refine (cumul_ctx_inst_impl cw (fun _ _ _ d => d.1), (box euinst, (_, cret))).
    rw (pred_frame_context eframe). exact (eq_context_upto_names_refl _). }
  destruct (case_predicate_conv_subslet w wfΓ hd hside hside' hc hc' euinst
    cw cscrut) as [sind [sind' [hτ [hτ' hsubp]]]].
  (* the predicate's own context reads no index, so the two coincide *)
  pose proof (epctx := pred_frame_predicate_context (ci := ci) (md := md)
    (id := id) eframe).
  apply sq. eapply (conv_retarget (wfΣ := w)); [|exact h].
  refine (case_comparison_step (wfΣ := w)
    (Ξ := case_predicate_context ci.(ci_ind) md id p')
    hd hret hside hbr hc hret' hside' hbr' hc' esort cpred cscrut cbrs
    hτ hτ' hsubp hret' _ _ cretD esort').
  - rw epctx. exact (cumul_ctx_pb_refl (typing_wf_local hret)).
  - rw epctx. exact (cumul_ctx_pb_refl (typing_wf_local hret)).
Qed.

(** The scrutinee of each side, at the type the left node's annotations give,
    and the certificate read at the right node as the caller wrote it. *)
Definition case_scrutinee {Γ ci p c brs md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥ :=
  map_squash (fun d => d.2.1) (case_node_data hd ht).

(** The parameters and indices of each side, as the walk takes them, and the
    telescope they walk, well formed. The right node's walk is at its own
    instance, which the shape makes the left's. *)
Definition case_parameters {Γ ci p c brs md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ ctx_inst (typing Σ) Γ (p.(pparams) ++ p.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥.
Proof.
  destruct (case_node_data hd ht) as [[_ [_ [hside _]]]].
  apply sq.
  exact (match hside with case_side_info _ _ _ _ _ _ _ w _ _ _ _ => w end).
Qed.

Definition case_right_parameters {Γ ci ci'} {p p' : predicate term}
    {c brs c' brs' md id T}
    (einfo : ci' = ci) (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥) :
    ∥ ctx_inst (typing Σ) Γ (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥.
Proof.
  subst ci'.
  destruct (case_node_data hd ht) as [[_ [_ [hside _]]]].
  destruct (case_node_data hd hu) as [[_ [_ [hside' _]]]].
  pose proof (cu := match hside with
    case_side_info _ _ c0 _ _ _ _ _ _ _ _ _ => c0 end).
  pose proof (cu' := match hside' with
    case_side_info _ _ c0 _ _ _ _ _ _ _ _ _ => c0 end).
  destruct (case_parameters hd hu) as [walk].
  destruct wfΣ as [w], ht as [ht]. apply sq.
  assert (reverse : cmp_universe_instance (compare_universe Σ Conv)
    p'.(puinst) p.(puinst)) by now symmetry.
  unfold ind_telescope in walk |- *.
  exact (ctx_inst_instances (wfΣ := w) (conv_boundary_ind_lookup hd) cu' cu
    reverse (typing_wf_local ht)
    (conv_boundary_ind_telescope_decl (wfΣ := w) hd) walk).
Qed.

Definition case_telescope_wf {Γ ci p c brs md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ wf_local Σ (Γ ,,, List.rev
        (List.rev (ind_telescope md id p.(puinst)))) ∥.
Proof.
  destruct (case_node_data hd ht) as [[_ [hc [hside _]]]].
  pose proof (cu := match hside with
    case_side_info _ _ c0 _ _ _ _ _ _ _ _ _ => c0 end).
  destruct wfΣ as [w].
  rw List.rev_involutive. apply sq.
  exact (conv_boundary_ind_telescope (wfΣ := w) (typing_wf_local hc) hd cu).1.
Qed.

(** The right node's branch judgements, at its OWN predicate: the walk moves
    each branch as it reaches it, since the move depends on that branch. *)
Definition case_right_branches {Γ ci ci' p' c' brs' md id T}
    (einfo : ci' = ci)
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (hu : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥) :
    ∥ All2i (branch_judgement Γ ci md id p' p'.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p'))
        0 id.(ind_ctors) brs' ∥.
Proof.
  subst ci'.
  exact (case_branches_judgements (map_squash (fun d => d.2.2.2)
    (case_node_data hd hu))).
Qed.

(** The right scrutinee, at the LEFT node's type. The two types differ in the
    predicate's indices, and the walk over the parameters and indices is what
    relates them, by the inductive congruence. *)
Definition case_right_scrutinee_moved {Γ ci ci' p p' c c' brs brs' md id T}
    (einfo : ci' = ci) (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥)
    (indices : ∥ cumul_ctx_inst (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B)
        Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥) :
    ∥ typing Σ Γ c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥.
Proof.
  subst ci'.
  destruct (case_node_data hd ht) as [[_ [hc [hside _]]]].
  destruct (case_node_data hd hu) as [[_ [hc' [hside' _]]]].
  pose proof (cu := match hside with
    case_side_info _ _ c0 _ _ _ _ _ _ _ _ _ => c0 end).
  pose proof (cu' := match hside' with
    case_side_info _ _ c0 _ _ _ _ _ _ _ _ _ => c0 end).
  destruct (case_scrutinee_sorting hd ht) as [hsort].
  destruct wfΣ as [w]. destruct indices as [cw].
  apply sq. eapply type_Conv; [exact hc'|exact hsort|].
  eapply cumul_Sym. eapply cumul_Ind;
    [exact (typing_wf_local hc)|exact hd|exact cu
    |exact cu'|exact einst|exact cw].
Qed.

(** The predicate's return, its sorting, and the alpha equality its context
    satisfies: what the walk over the returns and the branches reads off the
    node. The right node's return is read in the LEFT node's predicate
    context, which the frame makes the right node's own. *)
Definition case_return {Γ ci p c brs md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
        p.(preturn) (tSort p.(psort)) ∥ :=
  map_squash (fun d => d.1) (case_node_data hd ht).

Definition case_right_return {Γ ci ci' p p' c' brs' md id T}
    (einfo : ci' = ci) (eframe : pred_frame p' = pred_frame p)
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (hu : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥) :
    ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
        p'.(preturn) (tSort p.(psort)) ∥.
Proof.
  subst ci'.
  rw -(pred_frame_predicate_context (ci := ci) (md := md) (id := id) eframe)
    -(pred_frame_sort eframe).
  exact (case_return hd hu).
Qed.

Definition case_return_sorting {Γ ci p c brs md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
        (tSort p.(psort)) (tSort (Sort.super p.(psort))) ∥.
Proof.
  destruct wfΣ as [w]. destruct (case_return hd ht) as [hret]. apply sq.
  apply type_Sort; [exact (typing_wf_local hret)|exact (typing_wf_sort w hret)].
Qed.

Definition case_predicate_cache {Γ ci p c brs md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ eq_context_upto_names p.(pcontext)
        (ind_predicate_context ci.(ci_ind) md id) ∥.
Proof.
  destruct (case_node_data hd ht) as [[_ [_ [hside _]]]]. apply sq.
  exact (match hside with case_side_info _ _ _ _ cp _ _ _ _ _ _ _ => cp end).
Qed.

(** Two returns that are the SAME term need no comparison. *)
Definition case_returns_refl {Γ ci p p' c brs md id T}
    (ereturn : p'.(preturn) = p.(preturn))
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ cumulSpec0 typing Σ
        (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
        p.(preturn) p'.(preturn) (tSort p.(psort)) ∥.
Proof.
  destruct (case_return hd ht) as [hret]. apply sq.
  rw ereturn. exact (cumul_Refl typing Σ _ Conv _ _ hret).
Qed.

Definition case_node_conversion {Γ ci ci' p p' c c' brs brs' md id T}
    (einfo : ci' = ci) (eframe : pred_frame p' = pred_frame p)
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥)
    (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥)
    (scrutinees : ∥ cumulSpec0 typing Σ Γ Conv c c'
        (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥)
    (returns : ∥ cumulSpec0 typing Σ
        (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
        p.(preturn) p'.(preturn) (tSort p.(psort)) ∥)
    (branches : ∥ ∑ typs, cumul_branches
        (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p brs brs' typs ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv
        (tCase ci p c brs) (tCase ci' p' c' brs') T ∥.
Proof.
  subst ci'.
  exact (case_conversion eframe hd ht hu indices scrutinees returns branches).
Qed.

(** ** A predicate whose FRAME differs

    A branch's type reads the predicate's parameters, instance, sort and
    context names, and the PARAMETERS move more than that: the predicate's
    own context is the declared one instantiated with them, so the two nodes'
    predicate contexts are no longer the same term. They are CONVERTIBLE, and
    what relates them is the parameters' own comparisons: the walk the node
    carries runs along the whole telescope, the predicate context is built
    from the parameters alone, and [alpha_case_params_conv_subslet] splits
    that walk at the parameters/indices boundary into the substitution
    relation the two contexts need.

    The cached binder names need no decision at all: both caches are alpha
    equal to the DECLARED predicate context, hence to each other, which is
    the only thing [cumul_predicate] asks of them.

    What this shape still waits on is the two BRANCH types, which the
    parameters move as well, since a branch's type is the motive applied to
    the constructor's indices and both read the parameters. So it is taken
    here for branches that are the SAME: a body that is the same term is
    compared with itself AT THE LEFT branch's type, where it is typed, and
    nothing has to be moved. *)
Definition case_npars {Γ ci p c brs md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ context_assumptions md.(ind_params) = #|p.(pparams)| ∥.
Proof.
  destruct wfΣ as [w]. destruct (case_node_data hd ht) as [[_ [_ [hside _]]]].
  pose proof (wfpred := match hside with
    case_side_info _ wp _ _ _ _ _ _ _ _ _ _ => wp end).
  apply sq. rw -(declared_minductive_ind_npars (wfΣ := w) (proj1 hd)).
  symmetry. exact (proj1 wfpred).
Qed.

Definition case_instance_consistent {Γ ci p c brs md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ consistent_instance_ext Σ md.(ind_universes) p.(puinst) ∥.
Proof.
  destruct (case_node_data hd ht) as [[_ [_ [hside _]]]]. apply sq.
  exact (match hside with case_side_info _ _ cu _ _ _ _ _ _ _ _ _ => cu end).
Qed.

(** The parameters alone, split off the walk the node carries. *)
Definition case_parameters_only {Γ ci p c brs md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ ctx_inst (typing Σ) Γ p.(pparams)
        (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥.
Proof.
  destruct (case_parameters hd ht) as [full]. destruct (case_npars hd ht) as [hnp].
  apply sq.
  rw /ind_telescope subst_instance_app_ctx /app_context rev_app_distr in full.
  destruct (ctx_inst_app_inv full) as [dom _].
  rw context_assumptions_rev context_assumptions_subst_instance hnp
    (firstn_app_left _ _ _ eq_refl) in dom.
  exact dom.
Qed.

(** The predicate contexts instantiate the same declaration at convertible
    instances and parameter blocks. The argument walk supplies the parameter
    conversions needed to relate them. *)
Definition case_predicate_ctx_conv {Γ ci p p' c c' brs brs' md id T U}
    (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
    (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥) :
    ∥ conv_ctx Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
        (Γ ,,, case_predicate_context ci.(ci_ind) md id p') ∥.
Proof.
  destruct wfΣ as [w].
  destruct (case_node_data hd ht) as [[hret [hc [hside _]]]].
  destruct (case_node_data hd hu) as [[hret' [hc' [hside' _]]]].
  destruct (case_npars hd ht) as [hnp]. destruct (case_npars hd hu) as [hnp'].
  destruct (case_instance_consistent hd ht) as [cu].
  destruct (case_instance_consistent hd hu) as [cu'].
  destruct (case_predicate_cache hd ht) as [convpctx].
  destruct (case_predicate_cache hd hu) as [convpctx'].
  destruct indices as [hargs].
  pose proof (wfΓ := typing_wf_local hc).
  assert (euinst : cmp_universe_instance (compare_universe Σ Conv)
    p.(puinst) p'.(puinst)) by exact einst.
  (* the parameters' own relation, read off the walk *)
  destruct (alpha_case_params_conv_subslet (wfΣ := w) wfΓ hd cu cu' euinst
    hnp hnp' hargs) as [sp [sp' [hsp [hsp' hsub]]]].
  (* and their pointwise conversions, which the walk also reports *)
  pose proof (hall := cumul_ctx_inst_All2 hargs).
  assert (elen : #|p.(pparams)| = #|p'.(pparams)|)
    by (rw -hnp -hnp'; reflexivity).
  destruct (All2_app_inv _ _ _ _ _ _ _ elen hall) as [hpars0 _].
  assert (hpars : All2 (fun a a' => ∑ A, (Σ ;;; Γ |- a : A)
      × cumulSpec0 typing Σ Γ Conv a a' A) p.(pparams) p'.(pparams)).
  { eapply All2_impl; [exact hpars0|]. intros a a' (A & c0 & hl & _).
    exists A. exact (hl, c0). }
  pose proof (epc := case_predicate_context_eq (ci := ci.(ci_ind))
    (mdecl := md) (idecl := id) (p := p) convpctx).
  pose proof (epc' := case_predicate_context_eq (ci := ci.(ci_ind))
    (mdecl := md) (idecl := id) (p := p') convpctx').
  assert (hwpc : wf_local Σ (Γ ,,, PCUICCases.inst_case_predicate_context p))
    by (rw -epc; exact (typing_wf_local hret)).
  assert (hwpc' : wf_local Σ (Γ ,,, PCUICCases.inst_case_predicate_context p'))
    by (rw -epc'; exact (typing_wf_local hret')).
  apply sq. rw epc epc'.
  exact (alpha_predicate_ctx_cc_names (wfΣ := w) (Γ := Γ) (ind := ci.(ci_ind))
    (md := md) (id := id) (u := p.(puinst)) (v := p'.(puinst))
    (pars := p.(pparams)) (pars' := p'.(pparams)) (sp := sp) (sp' := sp')
    (pctx := p.(pcontext)) (pctx' := p'.(pcontext))
    wfΓ hd cu cu' euinst hnp hnp' hsp hsp' hsub hpars convpctx convpctx'
    hwpc hwpc').
Qed.

(** The two predicate contexts have ONE length, the inductive's indices plus
    the scrutinee, so a term that reads none of the left one reads none of the
    right one either. *)
Definition case_predicate_length {Γ ci p c brs md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ #|case_predicate_context ci.(ci_ind) md id p| = S #|id.(ind_indices)| ∥.
Proof.
  destruct (case_node_data hd ht) as [[_ [_ [hside _]]]]. apply sq.
  exact (case_predicate_context_length_indices (ci := ci)
    (match hside with case_side_info _ wp _ _ _ _ _ _ _ _ _ _ => wp end)).
Qed.

(** The two branch contexts, related: the declared constructor's context
    instantiated with the two parameter blocks. The walk's parameter half is
    what relates them, as it does the predicate's own context. *)
Definition case_branch_ctx_conv {Γ ci p p' c c' brs brs' md id T U k cd br br'}
    (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd)
    (alphaL : ∥ eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd) ∥)
    (alphaR : ∥ eq_context_upto_names br'.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd) ∥)
    (hwfL : ∥ wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd) ∥)
    (hwfR : ∥ wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p'
      (forget_types br'.(bcontext)) cd) ∥)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
    (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥) :
    ∥ conv_ctx Σ
        (Γ ,,, case_branch_context ci.(ci_ind) md p
          (forget_types br.(bcontext)) cd)
        (Γ ,,, case_branch_context ci.(ci_ind) md p'
          (forget_types br'.(bcontext)) cd) ∥.
Proof.
  destruct wfΣ as [w].
  destruct (case_node_data (proj1 hd) ht) as [[_ [hc [_ _]]]].
  destruct (case_npars (proj1 hd) ht) as [hnp].
  destruct (case_npars (proj1 hd) hu) as [hnp'].
  destruct (case_instance_consistent (proj1 hd) ht) as [cu].
  destruct (case_instance_consistent (proj1 hd) hu) as [cu'].
  destruct indices as [hargs]. destruct alphaL as [aL]. destruct alphaR as [aR].
  destruct hwfL as [wL]. destruct hwfR as [wR].
  pose proof (wfΓ := typing_wf_local hc).
  assert (euinst : cmp_universe_instance (compare_universe Σ Conv)
    p.(puinst) p'.(puinst)) by exact einst.
  destruct (alpha_case_params_conv_subslet (wfΣ := w) wfΓ (proj1 hd) cu cu'
    euinst hnp hnp' hargs) as [sp [sp' [hsp [hsp' hsub]]]].
  apply sq.
  rw (case_branch_context_eq aL) (case_branch_context_eq aR).
  exact (alpha_branch_ctx_cc_names (wfΣ := w) (Γ := Γ) (ind := ci.(ci_ind))
    (kk := k) (md := md) (id := id) (cd := cd)
    (u := p.(puinst)) (v := p'.(puinst))
    (pars := p.(pparams)) (pars' := p'.(pparams)) (sp := sp) (sp' := sp')
    (bctx := br.(bcontext)) (bctx' := br'.(bcontext))
    wfΓ hd cu cu' euinst hnp hnp' hsp hsp' hsub aL aR
    (eq_rect _ (fun Δ => wf_local Σ (Γ ,,, Δ)) wL _ (case_branch_context_eq aL))
    (eq_rect _ (fun Δ => wf_local Σ (Γ ,,, Δ)) wR _ (case_branch_context_eq aR))).
Qed.

(** *** The two spines, related, with no restriction on the RETURN

    The branch's spine is the SAME shape as the node's: the constructor's
    indices and then the constructor's node, instantiating the predicate
    context lifted past the branch's own context. And the lifted predicate
    context IS the predicate context of the predicate whose parameters are
    lifted ([lift_recovered_predicate_context]). So the relation between the
    two spines is what [case_predicate_conv_subslet] proves for a node,
    applied in the BRANCH's context to those two lifted predicates, with the
    constructor's node for the scrutinee.

    Three of its premises are the branch's own data. The side conditions are
    the node's, with the parameters lifted and the constructor's indices for
    the node's ([lifted_side_conditions]). The constructor's node is typed at
    the lifted predicate's own conclusion, which the spine's split reports
    ([predicate_spine_subst_split]), so the branch type's sorting is what
    types it. And the walk comparing the two spines along the DECLARED
    telescope is read off the two conclusions' conversion by the INJECTIVITY
    the view already assumes: a conversion of two saturated inductive nodes
    agrees on their arguments, which is [dtca_Ind]. *)
Definition branch_indices (ind : inductive) md (p : predicate term) cd :
    list term :=
  map (subst (List.rev p.(pparams)) #|cd.(cstr_args)|)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params))
            #|cd.(cstr_args)|)
      (map (subst_instance p.(puinst)) cd.(cstr_indices))).

Definition branch_node (ind : inductive) (p : predicate term) k cd : term :=
  tConstruct ind k p.(puinst)
    (map (lift0 #|cd.(cstr_args)|) p.(pparams) ++ to_extended_list cd.(cstr_args)).

Definition lifted_predicate (n : nat) (p : predicate term) (indices : list term) :
    predicate term :=
  {| pparams := map (lift0 n) p.(pparams); puinst := p.(puinst);
     pcontext := p.(pcontext); psort := p.(psort); pindices := indices;
     preturn := p.(preturn) |}.

Lemma lifted_predicate_context (w : wf Σ) {ci : case_info} {md id}
    {p : predicate term} {n indices}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (shape : wf_predicate md id p) :
  case_predicate_context ci.(ci_ind) md id (lifted_predicate n p indices)
  = lift_context n 0 (case_predicate_context ci.(ci_ind) md id p).
Proof. rw (lift_recovered_predicate_context w n hd shape). reflexivity. Qed.

Lemma lifted_side_conditions (w : wf Σ) {Γ Δ} {ci : case_info} {md id p cd}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (hside : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p
      p.(psort) md id p.(pindices) (case_predicate_context ci.(ci_ind) md id p))
    (hwΔ : wf_local Σ (Γ ,,, Δ))
    (walk : ctx_inst (typing Σ) (Γ ,,, Δ)
      (map (lift0 #|cd.(cstr_args)|) p.(pparams)
        ++ branch_indices ci.(ci_ind) md p cd)
      (List.rev (ind_telescope md id p.(puinst))))
    (hwfptel : wf_local Σ (Γ ,,, Δ ,,, lift_context #|cd.(cstr_args)| 0
      (case_predicate_context ci.(ci_ind) md id p))) :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ (Γ ,,, Δ) ci
    (lifted_predicate #|cd.(cstr_args)| p (branch_indices ci.(ci_ind) md p cd))
    p.(psort) md id (branch_indices ci.(ci_ind) md p cd)
    (case_predicate_context ci.(ci_ind) md id
      (lifted_predicate #|cd.(cstr_args)| p
        (branch_indices ci.(ci_ind) md p cd))).
Proof.
  destruct hside as [enp shape cu wfpctx cache elim rel inst cofin eta eidx es].
  assert (shape' : wf_predicate md id
    (lifted_predicate #|cd.(cstr_args)| p (branch_indices ci.(ci_ind) md p cd))).
  { destruct shape as [epars enames]. split; [|exact enames].
    cbn. rw length_map. exact epars. }
  assert (wfpctx' : wf_local Σ (Γ ,,, Δ ,,, case_predicate_context ci.(ci_ind)
    md id (lifted_predicate #|cd.(cstr_args)| p
      (branch_indices ci.(ci_ind) md p cd)))).
  { rw (lifted_predicate_context w hd shape). exact hwfptel. }
  exact (case_side_info _ _ _ _ _ _ _ _ _ _ _
    enp shape' cu wfpctx' cache elim rel walk cofin eta eq_refl es).
Qed.

(** The branch's context is as long as the constructor's arguments. *)
Lemma case_branch_length {ci : case_info} {md p cd br}
    (alphaL : eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd)) :
  #|case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd|
  = #|cd.(cstr_args)|.
Proof.
  rw (case_branch_context_eq alphaL) /inst_case_branch_context
    inst_case_context_length.
  pose proof (All2_length alphaL) as lengths.
  rw cstr_branch_context_length in lengths. exact lengths.
Qed.

(** In the branch's own context, the constructor's node type: the inductive at
    the LIFTED parameters and the constructor's indices, which is the declared
    conclusion under the parameters' substitution. Its own walk along the
    declared telescope is what the lifted predicate's side conditions ask
    for. *)
Definition branch_conclusion_data (w : wf Σ) {Γ ci p c brs md id T k cd br}
    (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (alphaL : ∥ eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd) ∥)
    (hwfL : ∥ wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd) ∥) :
    ∥ (typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
          (forget_types br.(bcontext)) cd)
        (tInd ci.(ci_ind) p.(puinst)
          (map (lift0 #|cd.(cstr_args)|) p.(pparams)
            ++ branch_indices ci.(ci_ind) md p cd))
        (tSort id.(ind_sort)@[p.(puinst)]))
      × ctx_inst (typing Σ) (Γ ,,, case_branch_context ci.(ci_ind) md p
          (forget_types br.(bcontext)) cd)
          (map (lift0 #|cd.(cstr_args)|) p.(pparams)
            ++ branch_indices ci.(ci_ind) md p cd)
          (List.rev (ind_telescope md id p.(puinst))) ∥.
Proof.
  destruct (case_parameters_only (proj1 hd) ht) as [pars].
  destruct (case_instance_consistent (proj1 hd) ht) as [cu].
  destruct (case_node_data (proj1 hd) ht) as [[_ [hc _]]].
  destruct alphaL as [aL]. destruct hwfL as [wL].
  pose proof (wfΓ := typing_wf_local hc).
  pose proof (canonical := recovered_branch_conclusion w wfΓ hd cu pars).
  assert (hmove : cumul_ctx Σ
    (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)
    (Γ ,,, inst_case_context p.(pparams) p.(puinst)
      (cstr_branch_context ci.(ci_ind) md cd))).
  { apply conv_ctx_cumul_ctx. rw (case_branch_context_eq aL).
    apply alpha_names_cc; [apply inst_case_context_alpha; exact aL|].
    rw -(case_branch_context_eq aL). exact wL. }
  pose proof (moved := context_cumulativity_typing (wfΣ := w) hmove wL canonical).
  apply sq. split; [exact moved|].
  destruct (typing_ind_args moved _ _ _ eq_refl) as [md' [id' [hd' [cu' walk]]]].
  assert (he : md' = md /\ id' = id).
  { pose proof (proj1 hd) as h1. pose proof hd' as h2.
    unshelve eapply declared_inductive_to_gen in h1; tea.
    unshelve eapply declared_inductive_to_gen in h2; tea.
    destruct (declared_inductive_inj h2 h1) as [-> ->]. now split. }
  destruct he as [-> ->]. exact walk.
Qed.

(** The constructor's node, typed at the LIFTED predicate's own conclusion.
    The branch type's sorting gives the spine's walk, the spine's split says
    which declaration the last argument fills and what its type substitutes
    to, and the last argument of the walk is the node. *)
Definition branch_node_typing (w : wf Σ) {Γ} {ci : case_info}
    {md id p c brs T k cd br}
    (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (alphaL : ∥ eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd) ∥)
    (hwfL : ∥ wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd) ∥)
    (hwfptel : ∥ wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd
      ,,, case_branch_spine_tel ci.(ci_ind) md id p cd) ∥)
    (hsortedL : ∥ typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd)
      (case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
      (tSort p.(psort)) ∥) :
    ∥ typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd) (branch_node ci.(ci_ind) p k cd)
        (tInd ci.(ci_ind) p.(puinst) (map (lift0 #|cd.(cstr_args)|) p.(pparams)
          ++ branch_indices ci.(ci_ind) md p cd)) ∥.
Proof.
  destruct (branch_conclusion_data w hd ht alphaL hwfL) as [[_ walkInd]].
  destruct (case_node_data (proj1 hd) ht) as [[_ [hc [hside _]]]].
  destruct (case_predicate_cache (proj1 hd) ht) as [cache].
  destruct hwfL as [wL]. destruct hwfptel as [wptel].
  destruct hsortedL as [sortL].
  pose proof (side := lifted_side_conditions w (proj1 hd) hside wL walkInd wptel).
  pose proof (shape := match hside with
    case_side_info _ wp _ _ _ _ _ _ _ _ _ _ => wp end).
  pose proof (cu := match hside with
    case_side_info _ _ c0 _ _ _ _ _ _ _ _ _ => c0 end).
  (* the spine's walk, off the branch type's sorting *)
  rw case_branch_type_snd in sortL.
  assert (walkL : ctx_inst (typing Σ) (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd)
    (branch_type_spine_args ci.(ci_ind) md p k cd)
    (List.rev (case_branch_spine_tel ci.(ci_ind) md id p cd))).
  { eapply ctx_inst_of_app_spine;
      [exact (branch_type_spine_arity w hd cache)|exact sortL]. }
  (* what the split says about the last declaration *)
  destruct (predicate_spine_subst_split (wfΣ := w) wL (proj1 hd)
    (match side with case_side_info _ wp _ _ _ _ _ _ _ _ _ _ => wp end)
    cu (match side with case_side_info _ _ _ wp _ _ _ _ _ _ _ _ => wp end)
    cache walkInd)
    as [na [sd [ty [Δidx [sind [esplit [hcsidx [hciidx [hsubidx [halpha hty]]]]]]]]]].
  (* so the walk's last argument is the node, at that type *)
  rw /case_branch_spine_tel
    -(lifted_predicate_context (ci := ci) (n := #|cd.(cstr_args)|)
        (indices := branch_indices ci.(ci_ind) md p cd) w (proj1 hd) shape)
    in walkL.
  rw esplit /= in walkL.
  destruct (ctx_inst_app_inv walkL) as [dom rest].
  rw context_assumptions_rev
    (context_subst_assumptions_length hcsidx)
    /branch_type_spine_args
    (firstn_app_left _ _ _ eq_refl) (skipn_all_app_eq _ _ _ eq_refl) in dom, rest.
  cbn in rest. depelim rest.
  rw (context_subst_fun (ctx_inst_context_subst dom) hcsidx) hty in t0.
  exact (sq t0).
Qed.

(** The two constructor NODES, compared. Their parameters are the two
    parameter blocks lifted past the branch's context, so the parameters' own
    comparisons lift ([cmp_at_lift]); their arguments are the branch context's
    own variables, the same term on both sides. The congruence reports the
    conversion at the DECLARED conclusion, and the node is typed at that and
    at the lifted predicate's conclusion both, so unicity of typing retypes
    it. *)
Definition branch_node_conv (w : wf Σ) {Γ} {ci : case_info}
    {md id p p' c c' brs brs' T U k cd br}
    (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
    (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥)
    (alphaL : ∥ eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd) ∥)
    (hwfL : ∥ wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd) ∥)
    (elenb : #|case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd| = #|cd.(cstr_args)|)
    (nodeL : ∥ typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd) (branch_node ci.(ci_ind) p k cd)
        (tInd ci.(ci_ind) p.(puinst) (map (lift0 #|cd.(cstr_args)|) p.(pparams)
          ++ branch_indices ci.(ci_ind) md p cd)) ∥) :
    ∥ cumulSpec0 typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd) Conv
        (branch_node ci.(ci_ind) p k cd) (branch_node ci.(ci_ind) p' k cd)
        (tInd ci.(ci_ind) p.(puinst) (map (lift0 #|cd.(cstr_args)|) p.(pparams)
          ++ branch_indices ci.(ci_ind) md p cd)) ∥.
Proof.
  destruct (branch_conclusion_data w hd ht alphaL hwfL) as [[hIndL _]].
  destruct (case_instance_consistent (proj1 hd) ht) as [cu].
  destruct (case_instance_consistent (proj1 hd) hu) as [cu'].
  destruct (case_parameters_only (proj1 hd) hu) as [parsR].
  destruct (case_npars (proj1 hd) ht) as [hnpL].
  destruct (case_npars (proj1 hd) hu) as [hnpR].
  destruct indices as [hargs]. destruct hwfL as [wL]. destruct nodeL as [hnodeL].
  pose proof (hall := cumul_ctx_inst_All2 hargs).
  assert (elenp : #|p.(pparams)| = #|p'.(pparams)|)
    by (rw -hnpL -hnpR; reflexivity).
  destruct (All2_app_inv _ _ _ _ _ _ _ elenp hall) as [hpars _].
  assert (hcmp : All2 (cmp_at (Σ := Σ)
      (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd))
    (map (lift0 #|cd.(cstr_args)|) p.(pparams) ++ to_extended_list cd.(cstr_args))
    (map (lift0 #|cd.(cstr_args)|) p'.(pparams) ++ to_extended_list cd.(cstr_args))).
  { apply All2_app.
    - rw -elenb. apply All2_map. eapply All2_impl; [exact hpars|].
      intros a a' [A0 [conv [hta hta']]].
      exact (cmp_at_lift (wfΣ := w) wL hta conv).
    - apply All2_same. intro a. exact cmp_at_refl. }
  assert (known : All (fun a => ∑ A0, typing Σ
      (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd) a A0)
    (map (lift0 #|cd.(cstr_args)|) p'.(pparams) ++ to_extended_list cd.(cstr_args))).
  { rw -elenb. apply All_app_inv.
    - exact (lift_typed_certificates w _ wL (ctx_inst_args_typed parsR)).
    - exact (to_extended_list_typed _ cd.(cstr_args) (eq_sym elenb) wL). }
  pose proof (walkL := typed_constructor_arguments w hd hnodeL).
  pose proof (walk2 := ctx_inst_cmp_at_typed (wfΣ := w) walkL known hcmp).
  destruct hInj as [inj]. destruct hNorm as [norm].
  apply sq.
  eapply cumul_Cumul.
  - eapply cumul_Construct;
      [exact wL|exact hd|exact cu|exact cu'
      |exact einst|].
    eapply cumul_ctx_inst_impl; [exact walk2|]. intros a a' A0 cc. exact cc.1.
  - exact hIndL.
  - apply cumul_Sym.
    exact (ComputationalSoundness.typing_ind_types_comparison w norm inj hnodeL
      (type_Construct Σ _ ci.(ci_ind) k p.(puinst) _ md id cd wL hd cu walkL)
      hIndL).
Qed.

(** And the two spines, related, with the RETURN left free. Everything the
    node's own proof asks for is here: the two lifted predicates' side
    conditions, the constructor's node for each scrutinee, the walk comparing
    the two spines along the declared telescope, which INJECTIVITY reads off
    the two conclusions' conversion, and the two nodes' own conversion. *)
Definition case_branch_spine_params (w : wf Σ) {Γ} {ci : case_info}
    {md id p p' c c' brs brs' T U k cd br br'}
    (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
    (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥)
    (alphaL : ∥ eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd) ∥)
    (alphaR : ∥ eq_context_upto_names br'.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd) ∥)
    (hwfL : ∥ wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd) ∥)
    (hwfR : ∥ wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p'
      (forget_types br'.(bcontext)) cd) ∥)
    (hwfptelL : ∥ wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd
      ,,, case_branch_spine_tel ci.(ci_ind) md id p cd) ∥)
    (hwfptelR : ∥ wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p'
      (forget_types br'.(bcontext)) cd
      ,,, case_branch_spine_tel ci.(ci_ind) md id p' cd) ∥)
    (hsortedL : ∥ typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd)
      (case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
      (tSort p.(psort)) ∥)
    (hsortedR : ∥ typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p'
        (forget_types br'.(bcontext)) cd)
      (case_branch_type ci.(ci_ind) md id p' br'
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd).2
      (tSort p'.(psort)) ∥) :
    ∥ (conv_ctx Σ
         (Γ ,,, case_branch_context ci.(ci_ind) md p
           (forget_types br.(bcontext)) cd
           ,,, case_branch_spine_tel ci.(ci_ind) md id p cd)
         (Γ ,,, case_branch_context ci.(ci_ind) md p
           (forget_types br.(bcontext)) cd
           ,,, case_branch_spine_tel ci.(ci_ind) md id p' cd))
      × (forall τL τR,
        make_context_subst (List.rev (case_branch_spine_tel ci.(ci_ind) md id p cd))
          (branch_type_spine_args ci.(ci_ind) md p k cd) [] = Some τL ->
        make_context_subst (List.rev (case_branch_spine_tel ci.(ci_ind) md id p' cd))
          (branch_type_spine_args ci.(ci_ind) md p' k cd) [] = Some τR ->
        conv_subslet2 (Σ := Σ)
          (Γ ,,, case_branch_context ci.(ci_ind) md p
            (forget_types br.(bcontext)) cd) τL τR
          (case_branch_spine_tel ci.(ci_ind) md id p cd)
          (case_branch_spine_tel ci.(ci_ind) md id p' cd)) ∥.
Proof.
  destruct (case_branch_ctx_conv (k := k) (cd := cd) einst hd alphaL alphaR
    hwfL hwfR ht hu indices) as [ccb].
  destruct (branch_node_typing w hd ht alphaL hwfL hwfptelL hsortedL) as [nodeL].
  destruct (branch_node_typing w hd hu alphaR hwfR hwfptelR hsortedR) as [nodeR].
  destruct (branch_conclusion_data w hd ht alphaL hwfL) as [[hIndL walkIndL]].
  destruct (branch_conclusion_data w hd hu alphaR hwfR) as [[hIndR _]].
  destruct (case_node_data (proj1 hd) ht) as [[_ [hcL [hsideL _]]]].
  destruct (case_node_data (proj1 hd) hu) as [[_ [_ [hsideR _]]]].
  destruct (case_npars (proj1 hd) ht) as [hnpL].
  destruct (case_npars (proj1 hd) hu) as [hnpR].
  destruct (case_instance_consistent (proj1 hd) ht) as [cu].
  destruct (case_instance_consistent (proj1 hd) hu) as [cu'].
  pose proof (aLc := alphaL).
  destruct aLc as [aL0].
  pose proof (nconv := branch_node_conv w einst hd ht hu indices alphaL hwfL
    (case_branch_length (p := p) (md := md) aL0) (sq nodeL)).
  destruct indices as [hargs]. destruct alphaL as [aL]. destruct alphaR as [aR].
  destruct hwfL as [wL]. destruct hwfR as [wR].
  destruct hwfptelL as [wptelL]. destruct hwfptelR as [wptelR].
  destruct nconv as [nodeConv].
  pose proof (wfΓ := typing_wf_local hcL).
  pose proof (elenb := case_branch_length (p := p) (md := md) aL).
  assert (euinst : cmp_universe_instance (compare_universe Σ Conv)
    p.(puinst) p'.(puinst)) by exact einst.
  (* the right side's data, read in the LEFT branch context *)
  pose proof (hIndR' := context_cumulativity_typing (wfΣ := w)
    (conv_ctx_cumul_ctx ccb) wL hIndR).
  pose proof (nodeR' := context_cumulativity_typing (wfΣ := w)
    (conv_ctx_cumul_ctx ccb) wL nodeR).
  destruct (case_return (proj1 hd) hu) as [hretR].
  pose proof (wptelR' := weakening_wf_local_eq (wfΣ := w)
    (Γ' := case_predicate_context ci.(ci_ind) md id p')
    (typing_wf_local hretR) wL (eq_sym elenb)).
  destruct (typing_ind_args hIndR' _ _ _ eq_refl)
    as [md' [id' [hdR [cuR walkIndR]]]].
  assert (heR : md' = md /\ id' = id).
  { pose proof (proj1 hd) as h1. pose proof hdR as h2.
    unshelve eapply declared_inductive_to_gen in h1; tea.
    unshelve eapply declared_inductive_to_gen in h2; tea.
    destruct (declared_inductive_inj h2 h1) as [-> ->]. now split. }
  destruct heR as [-> ->].
  (* Constructor congruence types the right node at the left conclusion.
     Type uniqueness relates that conclusion to its own declared conclusion. *)
  pose proof (leftConclusion := (cumul_typing w _ Conv _ _ _ nodeConv).2).
  pose proof hInj as inj0. destruct inj0 as [inj]. pose proof hNorm as norm0. destruct norm0 as [norm].
  pose proof (hconv := ComputationalSoundness.typing_ind_types_comparison w norm inj
    leftConclusion nodeR' hIndL).
  destruct (ind_node_conv_walk_at w (proj1 hd) hIndL hIndR' hconv) as [hplain].
  pose proof (hargs2 := cumul_ctx_inst_impl
    (cumul' := typed_cumul (Σ := Σ)) hplain
    (fun a a' A0 cc => (cc, cumul_typing w _ Conv a a' A0 cc))).
  (* the two lifted predicates' side conditions *)
  pose proof (sideL := lifted_side_conditions w (proj1 hd) hsideL wL walkIndL
    wptelL).
  pose proof (sideR := lifted_side_conditions w (proj1 hd) hsideR wL walkIndR
    wptelR').
  (* and the node's own relation, at the lifted predicates *)
  destruct (case_predicate_conv_subslet w wL (proj1 hd) sideL sideR nodeL
    nodeR' euinst hargs2 nodeConv) as [sindL [sindR [hcsL [hcsR hsubs]]]].
  (* and the two lifted predicate contexts, related by the same walk *)
  destruct (case_predicate_cache (proj1 hd) ht) as [cache].
  destruct (case_predicate_cache (proj1 hd) hu) as [cache'].
  assert (hnpl : context_assumptions md.(ind_params)
    = #|map (lift0 #|cd.(cstr_args)|) p.(pparams)|) by (rw length_map; exact hnpL).
  assert (hnpl' : context_assumptions md.(ind_params)
    = #|map (lift0 #|cd.(cstr_args)|) p'.(pparams)|)
    by (rw length_map; exact hnpR).
  destruct (alpha_case_params_conv_subslet (wfΣ := w) wL (proj1 hd) cu cu'
    euinst hnpl hnpl' hargs2) as [spl [spl' [hspl [hspl' hsubpl]]]].
  pose proof (halll := cumul_ctx_inst_All2 hargs2).
  assert (elenl : #|map (lift0 #|cd.(cstr_args)|) p.(pparams)|
    = #|map (lift0 #|cd.(cstr_args)|) p'.(pparams)|)
    by (rw -hnpl -hnpl'; reflexivity).
  destruct (All2_app_inv _ _ _ _ _ _ _ elenl halll) as [hparsl0 _].
  assert (hparsl : All2 (fun a a' => ∑ A0,
      (Σ ;;; Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd |- a : A0)
      × cumulSpec0 typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd) Conv a a' A0)
    (map (lift0 #|cd.(cstr_args)|) p.(pparams))
    (map (lift0 #|cd.(cstr_args)|) p'.(pparams))).
  { eapply All2_impl; [exact hparsl0|]. intros a a' (A0 & c0 & hl & _).
    exists A0. exact (hl, c0). }
  pose proof (epcl := case_predicate_context_eq (ci := ci.(ci_ind)) (mdecl := md)
    (idecl := id) (p := lifted_predicate #|cd.(cstr_args)| p
      (branch_indices ci.(ci_ind) md p cd)) cache).
  pose proof (epcl' := case_predicate_context_eq (ci := ci.(ci_ind)) (mdecl := md)
    (idecl := id) (p := lifted_predicate #|cd.(cstr_args)| p'
      (branch_indices ci.(ci_ind) md p' cd)) cache').
  pose proof (shapeL0 := match hsideL with
    case_side_info _ wp _ _ _ _ _ _ _ _ _ _ => wp end).
  pose proof (shapeR0 := match hsideR with
    case_side_info _ wp _ _ _ _ _ _ _ _ _ _ => wp end).
  assert (wptelLc : wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd
      ,,, PCUICCases.inst_case_predicate_context
            (lifted_predicate #|cd.(cstr_args)| p
              (branch_indices ci.(ci_ind) md p cd)))).
  { rw -epcl (lifted_predicate_context (ci := ci) w (proj1 hd) shapeL0).
    exact wptelL. }
  assert (wptelRc : wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd
      ,,, PCUICCases.inst_case_predicate_context
            (lifted_predicate #|cd.(cstr_args)| p'
              (branch_indices ci.(ci_ind) md p' cd)))).
  { rw -epcl' (lifted_predicate_context (ci := ci) w (proj1 hd) shapeR0).
    exact wptelR'. }
  pose proof (ccp0 := alpha_predicate_ctx_cc_names (wfΣ := w)
    (Γ := Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd)
    (ind := ci.(ci_ind)) (md := md) (id := id)
    (u := p.(puinst)) (v := p'.(puinst))
    (pars := map (lift0 #|cd.(cstr_args)|) p.(pparams))
    (pars' := map (lift0 #|cd.(cstr_args)|) p'.(pparams))
    (sp := spl) (sp' := spl')
    (pctx := p.(pcontext)) (pctx' := p'.(pcontext))
    wL (proj1 hd) cu cu' euinst hnpl hnpl' hspl hspl' hsubpl hparsl
    cache cache' wptelLc wptelRc).
  assert (ccp : conv_ctx Σ
    (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd
      ,,, case_branch_spine_tel ci.(ci_ind) md id p cd)
    (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd
      ,,, case_branch_spine_tel ci.(ci_ind) md id p' cd)).
  { rw /case_branch_spine_tel
      -(lifted_predicate_context (ci := ci) (n := #|cd.(cstr_args)|)
          (indices := branch_indices ci.(ci_ind) md p cd) w (proj1 hd) shapeL0)
      -(lifted_predicate_context (ci := ci) (n := #|cd.(cstr_args)|)
          (indices := branch_indices ci.(ci_ind) md p' cd) w (proj1 hd) shapeR0)
      epcl epcl'.
    exact ccp0. }
  apply sq. split; [exact ccp|]. intros τL τR hmL hmR.
  pose proof (hcτL := make_context_subst_spec _ _ _ hmL).
  pose proof (hcτR := make_context_subst_spec _ _ _ hmR).
  rw List.rev_involutive in hcτL. rw List.rev_involutive in hcτR.
  pose proof (shapeL := match hsideL with
    case_side_info _ wp _ _ _ _ _ _ _ _ _ _ => wp end).
  pose proof (shapeR := match hsideR with
    case_side_info _ wp _ _ _ _ _ _ _ _ _ _ => wp end).
  rw /case_branch_spine_tel
    -(lifted_predicate_context (ci := ci) (n := #|cd.(cstr_args)|)
        (indices := branch_indices ci.(ci_ind) md p cd) w (proj1 hd) shapeL)
    in hcτL.
  rw /case_branch_spine_tel
    -(lifted_predicate_context (ci := ci) (n := #|cd.(cstr_args)|)
        (indices := branch_indices ci.(ci_ind) md p' cd) w (proj1 hd) shapeR)
    in hcτR.
  rw /case_branch_spine_tel
    -(lifted_predicate_context (ci := ci) (n := #|cd.(cstr_args)|)
        (indices := branch_indices ci.(ci_ind) md p cd) w (proj1 hd) shapeL)
    -(lifted_predicate_context (ci := ci) (n := #|cd.(cstr_args)|)
        (indices := branch_indices ci.(ci_ind) md p' cd) w (proj1 hd) shapeR).
  rw (context_subst_fun hcτL hcsL) (context_subst_fun hcτR hcsR).
  exact hsubs.
Qed.

(** The right node's return, read in the LEFT node's predicate context: the
    two contexts are convertible, which is all a typing needs to move. *)
Definition case_right_return_frame {Γ ci ci' p p' c c' brs brs' md id T}
    (einfo : ci' = ci) (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (esorts : compare_sort Σ Conv p.(psort) p'.(psort))
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥)
    (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥) :
    ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
        p'.(preturn) (tSort p.(psort)) ∥.
Proof.
  subst ci'. destruct wfΣ as [w].
  destruct (case_predicate_ctx_conv einst hd ht hu indices) as [ccp].
  destruct (case_return hd ht) as [hret].
  destruct (case_return hd hu) as [hret'].
  pose proof (context_cumulativity_typing (wfΣ := w) (conv_ctx_cumul_ctx ccp)
    (typing_wf_local hret) hret') as moved.
  apply sq. eapply typing_sort_move;
    [exact (typing_wf_sort w moved)|exact (typing_wf_sort w hret)
    |now apply compare_sort_sym'|exact (typing_wf_local moved)|exact moved].
Qed.

(** Branches that are the same list: each body is compared with itself, at the
    left branch's type, where the branch typing puts it. *)
Definition case_branches_same {Γ ci p c brs brs' md id T}
    (ebrs : brs' = brs)
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ ∑ typs, cumul_branches
        (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p brs brs' typs ∥.
Proof.
  destruct (case_node_data hd ht) as [[_ [_ [_ hbr]]]]. apply sq.
  rw ebrs. exact (case_branches_refl hbr).
Qed.

(** The right node, read at the left node's case info. *)
Definition case_node_moved {Γ ci ci' p' c' brs' T} (einfo : ci' = ci)
    (hu : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥) :
    ∥ typing Σ Γ (tCase ci p' c' brs') T ∥.
Proof. subst ci'. exact hu. Qed.

(** The right branch's body, read at the LEFT branch's type, with the RETURN
    left free: the two branch types are related by the spine relation that
    injectivity gives, so nothing is asked of the motive. *)
Definition branch_body_moved_dep {Γ} {ci : case_info}
    {md id p p' c c' brs brs' T U i cdecl br br'}
    (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)) (esorts : compare_sort Σ Conv p.(psort) p'.(psort))
    (hd : ∥ declared_constructor Σ (ci.(ci_ind), i) md id cdecl ∥)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
    (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥)
    (returns : ∥ cumulSpec0 typing Σ
        (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
        p.(preturn) p'.(preturn) (tSort p.(psort)) ∥)
    (judgeL : ∥ branch_judgement Γ ci md id p p.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
      i cdecl br ∥)
    (judgeR : ∥ branch_judgement Γ ci md id p' p'.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p')
      i cdecl br' ∥)
    (h : ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p' br'
          (case_motive (case_predicate_context ci.(ci_ind) md id p') p')
          i cdecl).1)
        br'.(bbody)
        (case_branch_type ci.(ci_ind) md id p' br'
          (case_motive (case_predicate_context ci.(ci_ind) md id p') p')
          i cdecl).2 ∥) :
    ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
          i cdecl).1)
        br'.(bbody)
        (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
          i cdecl).2 ∥.
Proof.
  destruct wfΣ as [w]. destruct hd as [hdc].
  pose proof (ccb := case_branch_ctx_conv (k := i) (cd := cdecl) einst hdc
    (branch_body_typing judgeL).2.2 (branch_body_typing judgeR).2.2
    (branch_context_wf judgeL) (branch_context_wf judgeR) ht hu indices).
  destruct (case_return (proj1 hdc) ht) as [hretL].
  destruct (case_return (proj1 hdc) hu) as [hretR].
  pose proof (wfbL := branch_context_wf judgeL).
  pose proof (wfbR := branch_context_wf judgeR).
  pose proof (alL := (branch_body_typing judgeL).2.2).
  pose proof (alR := (branch_body_typing judgeR).2.2).
  pose proof (srtL := (branch_body_typing judgeL).2.1).
  pose proof (srtR := (branch_body_typing judgeR).2.1).
  destruct wfbL as [wL]. destruct wfbR as [wR].
  destruct alL as [aL]. destruct alR as [aR].
  pose proof (wptelL := weakening_wf_local_eq (wfΣ := w)
    (Γ' := case_predicate_context ci.(ci_ind) md id p)
    (typing_wf_local hretL) wL (eq_sym (case_branch_length (p := p) aL))).
  pose proof (wptelR := weakening_wf_local_eq (wfΣ := w)
    (Γ' := case_predicate_context ci.(ci_ind) md id p')
    (typing_wf_local hretR) wR (eq_sym (case_branch_length (p := p') aR))).
  destruct (case_branch_spine_params w einst hdc ht hu indices
    (sq aL) (sq aR) (sq wL) (sq wR) (sq wptelL) (sq wptelR) srtL srtR)
    as [[ccp hsub]].
  destruct (case_predicate_length (proj1 hdc) ht) as [elenL].
  destruct (case_predicate_length (proj1 hdc) hu) as [elenR].
  destruct (case_predicate_cache (proj1 hdc) ht) as [cacheL].
  destruct (case_predicate_cache (proj1 hdc) hu) as [cacheR].
  destruct srtL as [sortL]. destruct srtR as [sortR].
  destruct ccb as [ccb0]. destruct returns as [cret]. destruct h as [hbody].
  apply sq.
  pose proof (moved := context_cumulativity_typing (wfΣ := w)
    (conv_ctx_cumul_ctx ccb0) wL hbody).
  eapply type_Conv; [exact moved|exact sortL|].
  apply cumul_Sym.
  exact (case_branch_type_params_conv w esorts (eq_trans elenR (eq_sym elenL))
    hdc cacheL cacheR aL wL (conv_ctx_cumul_ctx ccb0) ccp hretL hretR cret
    sortL sortR hsub).
Qed.

(** The right branch's body, read at the LEFT branch's type, when the two
    returns are stored at different sorts and are only convertible once both
    are raised to the supremum of their sorts: the body is raised along the
    right branch type, moved between the raised branch types, and lowered
    back along the left one. *)
Definition branch_body_moved_raised {Γ} {ci : case_info}
    {md id p p' c c' brs brs' T U i cdecl br br'}
    (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (hd : ∥ declared_constructor Σ (ci.(ci_ind), i) md id cdecl ∥)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
    (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥)
    (returns : ∥ cumulSpec0 typing Σ
        (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
        (tUp p.(psort) (Sort.sup p.(psort) p'.(psort)) p.(preturn))
        (tUp p'.(psort) (Sort.sup p.(psort) p'.(psort)) p'.(preturn))
        (tSort (Sort.sup p.(psort) p'.(psort))) ∥)
    (common : ∥ ∑ s, leq_sort (global_ext_constraints Σ) s p.(psort) ×
        leq_sort (global_ext_constraints Σ) s p'.(psort) ∥)
    (judgeL : ∥ branch_judgement Γ ci md id p p.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
      i cdecl br ∥)
    (judgeR : ∥ branch_judgement Γ ci md id p' p'.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p')
      i cdecl br' ∥)
    (h : ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p' br'
          (case_motive (case_predicate_context ci.(ci_ind) md id p') p')
          i cdecl).1)
        br'.(bbody)
        (case_branch_type ci.(ci_ind) md id p' br'
          (case_motive (case_predicate_context ci.(ci_ind) md id p') p')
          i cdecl).2 ∥) :
    ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
          i cdecl).1)
        br'.(bbody)
        (case_branch_type ci.(ci_ind) md id p br
          (case_motive (case_predicate_context ci.(ci_ind) md id p) p)
          i cdecl).2 ∥.
Proof.
  pose proof wfΣ as [w]. destruct hd as [hdc].
  destruct (case_node_data (proj1 hdc) ht) as [[hret [hc [hside hbr]]]].
  destruct (case_node_data (proj1 hdc) hu) as [[hret' [hc' [hside' hbr']]]].
  destruct common as [[s0 [l0 l0']]].
  set (V := Sort.sup p.(psort) p'.(psort)) in *.
  destruct (leq_sort_sup_of_common _ s0 _ _ l0 l0') as [hleL hleR].
  pose proof (hV := wf_sort_sup (typing_wf_sort w hret) (typing_wf_sort w hret')).
  pose proof hside as hsL. destruct hsL as [_ _ _ _ _ alL _ _ _ _ _ _].
  pose proof hside' as hsR. destruct hsR as [_ _ _ _ _ alR _ _ _ _ _ _].
  pose proof (hallowed := is_allowed_ind_elimination_sup _ _ _ alL alR).
  pose proof (hTL := raised_case_typing Σ w (proj1 hdc) hret hc hside hbr hV hleL hallowed).
  pose proof (hTR := raised_case_typing Σ w (proj1 hdc) hret' hc' hside' hbr' hV hleR hallowed).
  destruct judgeL as [[alphaL [wfL [bodyL sortedL]]]].
  destruct judgeR as [[alphaR [wfR [bodyR sortedR]]]].
  destruct h as [hbody].
  destruct (raised_branch_type Σ w (proj1 hdc) (proj2 hdc) hside alphaL wfL sortedL hret hV hleL)
    as [_ convL].
  destruct (raised_branch_type Σ w (proj1 hdc) (proj2 hdc) hside' alphaR wfR sortedR hret' hV hleR)
    as [_ convR].
  pose proof (sortedNewL := fst (cumul_typing w _ _ _ _ _ convL)).
  pose proof (sortedNewR := fst (cumul_typing w _ _ _ _ _ convR)).
  assert (eV : compare_sort Σ Conv V V) by (cbn; reflexivity).
  assert (judgeLV : ∥ branch_judgement Γ ci md id (lift_predicate p V) V
    (case_motive (case_predicate_context ci.(ci_ind) md id (lift_predicate p V)) (lift_predicate p V))
    i cdecl br ∥).
  { apply sq. refine (alphaL, (wfL, (_, sortedNewL))).
    eapply type_Conv; [|exact sortedNewL|apply cumul_Sym; exact convL].
    exact (type_Raise Σ _ _ _ _ V bodyL sortedL hV hleL). }
  assert (judgeRV : ∥ branch_judgement Γ ci md id (lift_predicate p' V) V
    (case_motive (case_predicate_context ci.(ci_ind) md id (lift_predicate p' V)) (lift_predicate p' V))
    i cdecl br' ∥).
  { apply sq. refine (alphaR, (wfR, (_, sortedNewR))).
    eapply type_Conv; [|exact sortedNewR|apply cumul_Sym; exact convR].
    exact (type_Raise Σ _ _ _ _ V bodyR sortedR hV hleR). }
  pose proof (hV' := judgeRV). destruct hV' as [[_ [_ [bodyRV _]]]].
  destruct (branch_body_moved_dep (p := lift_predicate p V) (p' := lift_predicate p' V)
    einst eV (sq hdc) (sq hTL) (sq hTR) indices returns judgeLV judgeRV (sq bodyRV)) as [moved].
  apply sq.
  pose proof (hup := type_Up Σ _ _ _ V sortedL hV hleL).
  eapply type_Lower; [|exact sortedL|exact hV|exact hleL].
  eapply type_Conv; [exact moved|exact hup|exact convL].
Qed.

Definition case_frame_conversion {Γ ci p p' c c' brs brs' md id T U}
    (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)) (esorts : compare_sort Σ Conv p.(psort) p'.(psort))
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
    (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥)
    (scrutinees : ∥ cumulSpec0 typing Σ Γ Conv c c'
        (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥)
    (returns : ∥ cumulSpec0 typing Σ
        (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
        p.(preturn) p'.(preturn) (tSort p.(psort)) ∥)
    (branches : ∥ ∑ typs, cumul_branches
        (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p brs brs' typs ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p' c' brs') T ∥.
Proof.
  destruct (case_node_data hd ht) as [[hret [hc [hside hbr]]]].
  destruct (case_node_data hd hu) as [[hret' [hc' [hside' hbr']]]].
  destruct (case_predicate_ctx_conv einst hd ht hu indices) as [ccp].
  destruct branches as [[typs cbrs]].
  destruct wfΣ as [w]. destruct ht as [h]. destruct indices as [hargs].
  destruct scrutinees as [cscrut]. destruct returns as [cret].
  pose proof (wfΓ := typing_wf_local h).
  assert (euinst : cmp_universe_instance (compare_universe Σ Conv)
    p.(puinst) p'.(puinst)) by exact einst.
  assert (esort : compare_sort Σ Conv p.(psort) p'.(psort))
    by exact esorts.
  assert (esort' : compare_sort Σ Conv p'.(psort) p.(psort))
    by (symmetry; exact esorts).
  pose proof (cpred := case_cumul_predicate hside hside' hargs euinst cret).
  destruct (case_predicate_conv_subslet w wfΓ hd hside hside' hc hc' euinst
    hargs cscrut) as [sind [sind' [hτ [hτ' hsubp]]]].
  pose proof (hwL := typing_wf_local hret).
  pose proof (hwR := typing_wf_local hret').
  apply sq. eapply (conv_retarget (wfΣ := w)); [|exact h].
  refine (case_comparison_step (wfΣ := w)
    (Ξ := case_predicate_context ci.(ci_ind) md id p')
    hd hret hside hbr hc hret' hside' hbr' hc' esort cpred cscrut cbrs
    hτ hτ' hsubp hret'
    (conv_ctx_cumul_ctx (conv_ctx_sym hwL hwR ccp))
    (conv_ctx_cumul_ctx ccp) cret esort').
Qed.

(** Two matches whose returns are stored at different sorts are compared
    through their copies raised to the supremum of the two sorts
    ([cumul_case_up], TO_REVIEW note 37): the raised returns are convertible
    at the supremum, and every other component is compared as for
    [case_frame_conversion]. *)
Definition case_raised_conversion {Γ ci p p' c c' brs brs' md id T T'}
    (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') T' ∥)
    (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥)
    (scrutinees : ∥ cumulSpec0 typing Σ Γ Conv c c'
        (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥)
    (returns : ∥ cumulSpec0 typing Σ
        (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
        (tUp p.(psort) (Sort.sup p.(psort) p'.(psort)) p.(preturn))
        (tUp p'.(psort) (Sort.sup p.(psort) p'.(psort)) p'.(preturn))
        (tSort (Sort.sup p.(psort) p'.(psort))) ∥)
    (common : ∥ ∑ s, leq_sort (global_ext_constraints Σ) s p.(psort) ×
        leq_sort (global_ext_constraints Σ) s p'.(psort) ∥)
    (branches : ∥ ∑ typs, cumul_branches
        (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p brs brs' typs ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p' c' brs') T ∥.
Proof.
  destruct (case_node_data hd ht) as [[hret [hc [hside hbr]]]].
  destruct (case_node_data hd hu) as [[hret' [hc' [hside' hbr']]]].
  destruct common as [[s0 [l0 l0']]].
  pose proof wfΣ as [w]. pose proof ht as [h].
  set (U := Sort.sup p.(psort) p'.(psort)) in *.
  destruct (leq_sort_sup_of_common _ s0 _ _ l0 l0') as [hleL hleR].
  pose proof (hU := wf_sort_sup (typing_wf_sort w hret) (typing_wf_sort w hret')).
  pose proof hside as hsL. destruct hsL as [_ _ _ _ _ alL _ _ _ _ _ _].
  pose proof hside' as hsR. destruct hsR as [_ _ _ _ _ alR _ _ _ _ _ _].
  pose proof (hallowed := is_allowed_ind_elimination_sup _ _ _ alL alR).
  pose proof (hTL := raised_case_typing Σ w hd hret hc hside hbr hU hleL hallowed).
  pose proof (hTR := raised_case_typing Σ w hd hret' hc' hside' hbr' hU hleR hallowed).
  assert (eU : compare_sort Σ Conv U U) by (cbn; reflexivity).
  destruct (case_frame_conversion (p := lift_predicate p U) (p' := lift_predicate p' U)
    einst eU hd (sq hTL) (sq hTR) indices scrutinees returns branches) as [cstep].
  pose proof (hcaseL := type_Case Σ Γ _ p c brs _ _ md id hd hret hc hside hbr
    (case_type_sorting (wfΣ := w) hd hret hside hc)).
  pose proof (hcaseR := type_Case Σ Γ _ p' c' brs' _ _ md id hd hret' hc' hside' hbr'
    (case_type_sorting (wfΣ := w) hd hret' hside' hc')).
  pose proof (c1 := cumul_case_up typing Σ Γ Conv _ p c brs U _ hU hleL hTL hcaseL).
  pose proof (c2' := conversion_retype w cstep hTL).
  pose proof (hTR2 := snd (cumul_typing w _ _ _ _ _ c2')).
  pose proof (c3 := cumul_case_up typing Σ Γ Conv _ p' c' brs' U _ hU hleR hTR hcaseR).
  pose proof (c3' := conversion_retype w c3 hTR2).
  pose proof (hcl := typing_closed_context hcaseL).
  pose proof (cAll := cumul_Trans typing Σ Γ Conv _ _ _ _ hcl
    (cumul_Sym typing Σ Γ Conv _ _ _ c1)
    (cumul_Trans typing Σ Γ Conv _ _ _ _ hcl c2' c3')).
  exact (sq (conversion_retype w cAll h)).
Qed.

Definition case_frame_node_conversion {Γ ci ci' p p' c c' brs brs' md id T}
    (einfo : ci' = ci) (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (esorts : compare_sort Σ Conv p.(psort) p'.(psort))
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥)
    (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (List.rev (ind_telescope md id p.(puinst))) ∥)
    (scrutinees : ∥ cumulSpec0 typing Σ Γ Conv c c'
        (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥)
    (returns : ∥ cumulSpec0 typing Σ
        (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
        p.(preturn) p'.(preturn) (tSort p.(psort)) ∥)
    (branches : ∥ ∑ typs, cumul_branches
        (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p brs brs' typs ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv
        (tCase ci p c brs) (tCase ci' p' c' brs') T ∥.
Proof.
  subst ci'.
  exact (case_frame_conversion einst esorts hd ht hu indices scrutinees
    returns branches).
Qed.

(** ** Saturated constructor nodes

    The same walk as for an inductive node, along the constructor's telescope:
    the block's parameters and the constructor's own arguments. *)
Definition construct_node_data {Γ ind k inst args md id cd T}
    (hd : declared_constructor Σ (ind, k) md id cd)
    (ht : ∥ typing Σ Γ (tConstruct ind k inst args) T ∥) :
    ∥ consistent_instance_ext Σ md.(ind_universes) inst
      × ctx_inst (typing Σ) Γ args
          (List.rev (cstr_telescope ind md cd inst)) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h]. apply sq.
  exact (constructor_instance_consistent (wfΣ := w) hd h,
         ComputationalSoundness.constructor_telescope_typing w hd h).
Qed.


Definition construct_conversion {Γ ind ind' k k' inst inst' args args' md id cd T}
    (family : ind' = ind) (index : k' = k)
    (hd : declared_constructor Σ (ind, k) md id cd)
    (ht : ∥ typing Σ Γ (tConstruct ind k inst args) T ∥)
    (hu : ∥ typing Σ Γ (tConstruct ind' k' inst' args') T ∥)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (walk : ∥ cumul_ctx_inst (fun Ξ a b B => cumulSpec0 typing Σ Ξ Conv a b B)
        Γ args args' (List.rev (cstr_telescope ind md cd inst)) ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv
        (tConstruct ind k inst args) (tConstruct ind' k' inst' args') T ∥.
Proof.
  subst ind' k'.
  destruct (construct_node_data hd ht) as [[cu _]].
  destruct (construct_node_data hd hu) as [[cu' _]].
  destruct wfΣ as [w]. destruct ht as [h]. destruct walk as [cw].
  apply sq. eapply (conv_retarget (wfΣ := w)); [|exact h].
  eapply cumul_Construct;
    [exact (typing_wf_local h)|exact hd|exact cu|exact cu'|exact instances|exact cw].
Qed.

(** The pieces a two sided telescope walk reads off its inputs, each under the
    squash, since what they carry is a derivation and the walk only needs it to
    build a certificate. *)
Definition ctx_inst_def_tail {Γ na sd body T Δ args}
    (h : ∥ ctx_inst (typing Σ) Γ args (vdef na sd body T :: Δ) ∥) :
    ∥ ctx_inst (typing Σ) Γ args (subst_telescope [body] 0 Δ) ∥.
Proof. destruct h as [h]. depelim h. apply sq. assumption. Qed.

Definition ctx_inst_ass_head {Γ na sd T Δ a args}
    (h : ∥ ctx_inst (typing Σ) Γ (a :: args) (vass na sd T :: Δ) ∥) :
    ∥ typing Σ Γ a T ∥.
Proof. destruct h as [h]. depelim h. apply sq. assumption. Qed.

Definition ctx_inst_ass_tail {Γ na sd T Δ a args}
    (h : ∥ ctx_inst (typing Σ) Γ (a :: args) (vass na sd T :: Δ) ∥) :
    ∥ ctx_inst (typing Σ) Γ args (subst_telescope [a] 0 Δ) ∥.
Proof. destruct h as [h]. depelim h. apply sq. assumption. Qed.

(** Both lists are empty once the telescope is. *)
Definition cumul_ctx_inst_done {R} {Γ args args'}
    (hleft : ∥ ctx_inst (typing Σ) Γ args [] ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' [] ∥) :
    ∥ cumul_ctx_inst R Γ args args' [] ∥.
Proof.
  destruct hleft as [hl]. destruct hright as [hr].
  depelim hl. depelim hr. exact (sq (cumul_ctx_inst_nil _ _)).
Qed.

(** Each node's declared telescope, well formed, in the shape the two sided
    walk consumes: the walk takes the telescope in WALK order and asks for the
    context it reverses to. *)
Definition ind_telescope_wf {Γ ind inst args md id T}
    (hd : declared_inductive Σ ind md id)
    (ht : ∥ typing Σ Γ (tInd ind inst args) T ∥) :
    ∥ wf_local Σ (Γ ,,, List.rev (List.rev (ind_telescope md id inst))) ∥.
Proof.
  destruct (ind_node_data hd ht) as [[cu _]].
  destruct wfΣ as [w]. destruct ht as [h].
  rw List.rev_involutive. apply sq.
  exact (conv_boundary_ind_telescope (wfΣ := w) (typing_wf_local h) hd cu).1.
Qed.

Definition construct_telescope_wf {Γ ind k inst args md id cd T}
    (hd : declared_constructor Σ (ind, k) md id cd)
    (ht : ∥ typing Σ Γ (tConstruct ind k inst args) T ∥) :
    ∥ wf_local Σ (Γ ,,, List.rev (List.rev (cstr_telescope ind md cd inst))) ∥.
Proof.
  destruct (construct_node_data hd ht) as [[cu _]].
  destruct wfΣ as [w]. destruct ht as [h].
  rw List.rev_involutive. apply sq.
  exact (conv_boundary_cstr_telescope (wfΣ := w) (typing_wf_local h) hd cu).
Qed.

Definition proj_telescope_wf {Γ p inst pars s c md id cd pd T}
    (hd : declared_projection Σ p md id cd pd)
    (ht : ∥ typing Σ Γ (tProj p inst pars s c) T ∥) :
    ∥ wf_local Σ (Γ ,,, List.rev
        (List.rev (subst_instance inst md.(ind_params)))) ∥.
Proof.
  destruct (proj_node_data hd ht) as [[cu [hc _]]].
  destruct wfΣ as [w].
  destruct (on_declared_projection (wfΣ := w) hd) as [[_ _] [[[_ hps] _] _]].
  assert (eindices : id.(ind_indices) = []).
  { apply length_zero_iff_nil. exact (on_projs_noidx _ _ _ _ _ _ hps). }
  pose proof (hw := (conv_boundary_ind_telescope (wfΣ := w) (typing_wf_local hc)
    (proj1 (proj1 hd)) cu).1).
  rw /ind_telescope eindices /app_context /= in hw.
  rw List.rev_involutive. exact (sq hw).
Qed.

(** ** Eta for records with a two sided telescope walk *)
(** The eta expansion's constructor arguments are a typed walk of the
    constructor telescope, including dependent fields. *)
Definition record_eta_walk {Γ ind md id cd inst args t}
    (hd : declared_constructor Σ (ind, 0) md id cd)
    (heta : eta_record id = true)
    (ht : ∥ typing Σ Γ t (tInd ind inst args) ∥) :
    ∥ ctx_inst (typing Σ) Γ
      (args ++ PCUICCumulativitySpec.record_projections ind md id inst args t)
      (List.rev (cstr_telescope ind md cd inst)) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct (eta_record_inv heta) as [_ [_ [eindices _]]].
  destruct (annotated_typing_boundary h) as [S sorted].
  pose proof (count := record_params_length w (proj1 hd) eindices sorted).
  rw (onNpars (on_declared_inductive (proj1 hd)).1) in count.
  pose proof (walk := declared_observer_inductive_walk (proj1 hd) h).
  assert (telescope : ind_telescope md id inst = md.(ind_params)@[inst]).
  { now rw /ind_telescope eindices /app_context /=. }
  rw telescope in walk.
  exact (sq (record_eta_instantiation (wfΣ := w) hd heta
    (annotated_scrutinee_instance (proj1 hd) h) h count walk)).
Qed.

Definition record_eta_telescope_wf {Γ ind md id cd inst args t}
    (hd : declared_constructor Σ (ind, 0) md id cd)
    (ht : ∥ typing Σ Γ t (tInd ind inst args) ∥) :
    ∥ wf_local Σ (Γ ,,, List.rev (List.rev (cstr_telescope ind md cd inst))) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  rw List.rev_involutive. apply sq.
  exact (conv_boundary_cstr_telescope (typing_wf_local h) hd
    (annotated_scrutinee_instance (proj1 hd) h)).
Qed.

(** A two sided telescope walk gives constructor congruence directly; eta
    then converts the original record values. *)
Definition record_eta_conversion_walk {Γ ind md id cd inst args t u}
    (hd : declared_constructor Σ (ind, 0) md id cd)
    (heta : eta_record id = true)
    (ht : ∥ typing Σ Γ t (tInd ind inst args) ∥)
    (hu : ∥ typing Σ Γ u (tInd ind inst args) ∥)
    (walk : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (args ++ PCUICCumulativitySpec.record_projections ind md id inst args t)
      (args ++ PCUICCumulativitySpec.record_projections ind md id inst args u)
      (List.rev (cstr_telescope ind md cd inst)) ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv t u (tInd ind inst args) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h1]. destruct hu as [h2].
  destruct walk as [cw].
  pose proof (cu1 := annotated_scrutinee_instance (proj1 hd) h1).
  pose proof (cu2 := annotated_scrutinee_instance (proj1 hd) h2).
  destruct (annotated_typing_boundary h1) as [S sorted].
  pose proof (left_walk := record_eta_walk hd heta (sq h1)).
  destruct left_walk as [left_walk].
  apply sq. eapply cumul_η_record; [exact hd|exact heta|exact h1|exact h2|].
  eapply (conversion_retype w);
    [|exact (typing_record_eta w hd heta sorted left_walk)].
  eapply cumul_Construct;
    [exact (typing_wf_local h1)|exact hd|exact cu1|exact cu2
    |reflexivity|exact (cumul_ctx_inst_impl cw (fun _ _ _ d => d.1))].
Qed.

(** Conversion of record values converts every projection. The resulting
    argument relation is at the left telescope, including dependent fields. *)
Definition record_eta_conversion_walk_inverse {Γ ind md id cd inst args t u}
    (hd : declared_constructor Σ (ind, 0) md id cd)
    (heta : eta_record id = true)
    (ht : ∥ typing Σ Γ t (tInd ind inst args) ∥)
    (hu : ∥ typing Σ Γ u (tInd ind inst args) ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv t u (tInd ind inst args) ∥) :
    ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (args ++ PCUICCumulativitySpec.record_projections ind md id inst args t)
      (args ++ PCUICCumulativitySpec.record_projections ind md id inst args u)
      (List.rev (cstr_telescope ind md cd inst)) ∥.
Proof.
  pose proof (record_eta_walk hd heta ht) as left_walk.
  destruct wfΣ as [w]. destruct ht as [h]. destruct hu as [h'].
  destruct converted as [conv]. destruct left_walk as [left_walk].
  pose proof (declared_observer_inductive_walk (proj1 hd) h) as params.
  destruct (eta_record_inv heta) as [_ [_ [noindices _]]].
  rw /ind_telescope noindices /app_context /= in params.
  pose proof (record_eta_projections_convert w hd heta h h'
    ltac:(reflexivity)
    (cumul_ctx_inst_refl params) conv) as fields.
  apply sq. eapply cumul_ctx_inst_of_conv_pairs; [exact w | exact left_walk |].
  apply All2_app.
  - apply All2_refl. intros a T typed.
    exact (cumul_Refl typing Σ Γ Conv a T typed).
  - eapply All2_impl; [exact fields |].
    intros a b [T ab] B typed.
    exact (conv_retarget ab typed).
Qed.

(** Telescope walks can change the presentation of their right arguments
    along pointwise conversion, without changing the left telescope. *)
Definition conversion_pair Γ a b := ∑ T, cumulSpec0 typing Σ Γ Conv a b T.

Lemma telescope_conversion_pairs Γ args args' tel
    (walk : cumul_ctx_inst (fun Δ a b T => cumulSpec0 typing Σ Δ Conv a b T) Γ args args' tel) :
    All2 (conversion_pair Γ) args args'.
Proof.
 induction walk as [|na sd T a b rest rest' tel converted walk IH|na sd body T rest rest' tel walk IH].
 - constructor.
 - constructor; [exact (T; converted)|exact IH].
 - exact IH.
Qed.

Lemma conversion_pair_trans (w : wf Σ) Γ : CRelationClasses.Transitive (conversion_pair Γ).
Proof.
 intros a b c [T ab] [U bc]. exists T.
 eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) (cumul_typing w _ Conv _ _ _ ab).1)|exact ab|].
 exact (conversion_retype w bc (cumul_typing w _ Conv _ _ _ ab).2).
Qed.

Definition conversion_pairs_sym Γ args args'
    (pairs : ∥ All2 (conversion_pair Γ) args args' ∥) :
    ∥ All2 (conversion_pair Γ) args' args ∥.
Proof.
 destruct pairs as [pairs]. apply sq.
 apply All2_symP; [|exact pairs]. intros a b [T converted]. exists T. now apply cumul_Sym.
Qed.

Definition telescope_change_right Γ args middle args' tel
    (walk : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args middle tel ∥)
    (pairs : ∥ All2 (conversion_pair Γ) middle args' ∥) :
    ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥.
Proof.
 destruct walk as [walk], pairs as [pairs], wfΣ as [w].
 pose proof (cumul_ctx_inst_left walk) as typed.
 pose proof (telescope_conversion_pairs _ _ _ _
   (cumul_ctx_inst_impl walk (fun _ _ _ c => c.1))) as initial.
 pose proof (All2_trans (conversion_pair Γ) (conversion_pair_trans w Γ) _ _ _ initial pairs) as composed.
 apply sq. apply (cumul_ctx_inst_of_conv_pairs w Γ _ _ _ typed).
 eapply All2_impl; [exact composed|]. intros a b [T converted] U typedA.
 exact (conversion_retype w converted typedA).
Qed.

Definition telescope_right_typing Γ args args' tel
    (local : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (walk : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥) :
    ∥ ctx_inst (typing Σ) Γ args' tel ∥.
Proof.
 destruct local as [local], walk as [walk], wfΣ as [w].
 assert (reversed : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' (List.rev (List.rev tel))).
 { now rw List.rev_involutive. }
 pose proof (cumul_ctx_inst_subslet (wfΣ := w) local reversed).1 as typed.
 rw List.rev_involutive in typed. exact (sq typed).
Qed.

Definition record_eta_annotations {Γ ind md id cd inst inst' args args' t}
    (declared : declared_constructor Σ (ind,0) md id cd)
    (record : eta_record id = true)
    (typed : ∥ typing Σ Γ t (tInd ind inst args) ∥)
    (ownTyped : ∥ typing Σ Γ t (tInd ind inst' args') ∥)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (parameters : ∥ cumul_ctx_inst (fun Δ a b T => cumulSpec0 typing Σ Δ Conv a b T) Γ args args'
      (List.rev (ind_telescope md id inst)) ∥) :
    ∥ All2 (conversion_pair Γ)
      (args ++ PCUICCumulativitySpec.record_projections ind md id inst args t)
      (args' ++ PCUICCumulativitySpec.record_projections ind md id inst' args' t) ∥.
Proof.
 destruct parameters as [parameters], typed as [typed], ownTyped as [ownTyped], wfΣ as [w].
 destruct (eta_record_inv record) as [_ [_ [noIndices _]]].
 assert (telescope : ind_telescope md id inst = subst_instance inst md.(ind_params)).
 { now rw /ind_telescope noIndices /app_context /=. }
 apply sq. apply All2_app.
 - exact (telescope_conversion_pairs _ _ _ _ parameters).
 - apply (record_eta_projections_convert w (T := tInd ind inst args) declared record typed ownTyped instances).
   + now rw -telescope.
   + exact (cumul_Refl typing Σ Γ Conv _ _ typed).
Qed.

(** ** Eta for functions

    No syntactic condition on the two sides: at a product type a pair is
    convertible as soon as its applications to a fresh variable are. So the
    caller needs no lambda congruence: two lambdas expand, their expansions
    beta reduce to the two bodies, and the bodies are compared under the
    binder, which is what a congruence for [tLambda] would have done. *)

Definition eta_codomain {Γ na sA sB A B s}
    (hT : ∥ typing Σ Γ (tProd na sA sB A B) (tSort s) ∥) :
    ∥ typing Σ (Γ ,, vass na sA A) B (tSort sB) ∥.
Proof.
  destruct wfΣ as [w]. destruct hT as [h].
  exact (sq (inversion_tProd (wfΣ := w) h).2).
Qed.

(** The expansion's typing is the existing one from the normalizer's eta case:
    the function is weakened under the binder and applied to [tRel 0], and
    [(lift 1 1 B){0 := tRel 0}] is [B]. *)
Definition eta_expansion_typing {Γ na sA sB A B t s}
    (hT : ∥ typing Σ Γ (tProd na sA sB A B) (tSort s) ∥)
    (ht : ∥ typing Σ Γ t (tProd na sA sB A B) ∥) :
    ∥ typing Σ (Γ ,, vass na sA A)
        (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)) B ∥.
Proof.
  destruct wfΣ as [w]. destruct hT as [hT0]. destruct ht as [ht0].
  exact (sq (ComputationalComparison.comp_eta_expansion_typing w hT0 ht0)).
Qed.

(** Changing the product annotations used for eta expansion preserves its
    conversion class. The expanded function and argument stay the same. *)
Definition eta_expansion_annotations {Γ na sa sb A B na' sa' sb' A' B' u s}
    (sorted : ∥ typing Σ Γ (tProd na sa sb A B) (tSort s) ∥)
    (typed : ∥ typing Σ Γ u (tProd na sa sb A B) ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB' : wf_sort Σ sb')
    (domains : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥)
    (codomains : ∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ∥) :
    ∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0))
      (tApp na' sa' sb' (lift0 1 A') (lift 1 1 B') (lift0 1 u) (tRel 0)) B ∥.
Proof.
 pose (body := eta_expansion_typing sorted typed).
 pose (head := app_head body). pose (arg := app_argument body).
 destruct wfΣ as [w], domains as [domains], codomains as [codomains].
 pose proof (prod_codomain sorted) as [codomain].
 pose proof (typing_wf_local codomain) as hwext.
 pose proof sorted as [sorted0].
 pose proof (typing_wf_local sorted0) as hwΓ.
 pose proof (weakening_cumulSpec0_0 (wfΣ := w) (Γ' := [vass na sa A]) hwext
   (wf_local_closed_context hwΓ) domains) as domainLift.
 pose proof (weakening_cumulSpec0 (wfΣ := w) (Γ' := [vass na sa A])
   (Γ'' := [vass na sa A]) hwext (wf_local_closed_context hwext) codomains) as codomainLift.
 cbn in domainLift, codomainLift.
 apply (app_conversion body annots sortsA wsA' sortsB wsB'
   (sq domainLift) (sq codomainLift)).
 - destruct head as [head]. exact (sq (cumul_Refl typing Σ _ Conv _ _ head)).
 - destruct arg as [arg]. exact (sq (cumul_Refl typing Σ _ Conv _ _ arg)).
Qed.

(** The converse direction, which is what lets a REFUTED pair of bodies refute
    the pair itself. It uses no eta rule: the two expansions are the two
    functions weakened under the binder and applied to the same variable, so
    weakening carries the functions' conversion and the application
    congruence closes it. *)
Definition eta_fun_conversion_inverse {Γ na sA sB A B t u s}
    (hT : ∥ typing Σ Γ (tProd na sA sB A B) (tSort s) ∥)
    (ht : ∥ typing Σ Γ t (tProd na sA sB A B) ∥)
    (hu : ∥ typing Σ Γ u (tProd na sA sB A B) ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv t u (tProd na sA sB A B) ∥) :
    ∥ cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv
        (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
        (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ∥.
Proof.
  pose proof (hA := prod_domain hT).
  pose proof (hB := eta_codomain (sB := sB) hT).
  pose proof (hbody := eta_expansion_typing hT ht).
  pose proof wfΣ as wellformed. destruct wellformed as [w].
  pose proof hT as sorted. destruct sorted as [hT0].
  pose proof hA as domain. destruct domain as [hA0].
  pose proof hB as codomain. destruct codomain as [hB0].
  pose proof converted as moved. destruct moved as [conv].
  pose proof (hwext := typing_wf_local hB0).
  pose proof (hwΓ := typing_wf_local hT0).
  (* the two functions, weakened under the binder *)
  pose proof (heads := weakening_cumulSpec0_0 (wfΣ := w) (Γ := Γ)
    (Γ' := [vass na sA A]) hwext (wf_local_closed_context hwΓ) conv).
  cbn in heads.
  (* the domain and the codomain, weakened, and the variable *)
  pose proof (hAlift := weakening_typing (wfΣ := w) (Γ := Γ) (Γ' := [])
    (Γ'' := [vass na sA A]) hwext hA0).
  cbn in hAlift.
  pose proof (hBlift := weakening_typing (wfΣ := w) (Γ := Γ)
    (Γ' := [vass na sA A]) (Γ'' := [vass na sA A]) hwext hB0).
  cbn in hBlift.
  pose proof (hRel := type_Rel Σ (Γ ,, vass na sA A) 0 (vass na sA A) hwext eq_refl).
  cbn in hRel.
  exact (app_conversion hbody eq_refl ltac:(reflexivity) (typing_wf_sort w hA0)
    ltac:(reflexivity) (typing_wf_sort w hB0)
    (sq (cumul_Refl typing Σ _ Conv _ _ hAlift))
    (sq (cumul_Refl typing Σ _ Conv _ _ hBlift))
    (sq heads)
    (sq (cumul_Refl typing Σ _ Conv _ _ hRel))).
Qed.

Definition eta_fun_conversion {Γ na sA sB A B t u s}
    (hT : ∥ typing Σ Γ (tProd na sA sB A B) (tSort s) ∥)
    (ht : ∥ typing Σ Γ t (tProd na sA sB A B) ∥)
    (hu : ∥ typing Σ Γ u (tProd na sA sB A B) ∥)
    (bodies : ∥ cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv
        (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
        (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv t u (tProd na sA sB A B) ∥.
Proof.
  destruct wfΣ as [w]. destruct hT as [hT0]. destruct ht as [ht0].
  destruct hu as [hu0]. destruct bodies as [c].
  pose proof (inv := inversion_tProd (wfΣ := w) hT0).
  apply sq. eapply cumul_η_fun; [exact inv.1|exact inv.2|exact ht0|exact hu0|exact c].
Qed.

Definition construct_right_arguments {Γ ind ind' k k' inst inst' args args' md id cd T}
    (family : ind' = ind) (index : k' = k)
    (hd : declared_constructor Σ (ind, k) md id cd)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (ht : ∥ typing Σ Γ (tConstruct ind k inst args) T ∥)
    (hu : ∥ typing Σ Γ (tConstruct ind' k' inst' args') T ∥) :
    ∥ ctx_inst (typing Σ) Γ args' (List.rev (cstr_telescope ind md cd inst)) ∥.
Proof.
  subst ind' k'. destruct (construct_node_data hd ht) as [[cu _]].
  destruct (construct_node_data hd hu) as [[cu' walk]].
  destruct wfΣ as [w], ht as [ht]. apply sq.
  assert (reverse : cmp_universe_instance (compare_universe Σ Conv) inst' inst)
    by now symmetry.
  unfold cstr_telescope in walk |- *. rw -!subst_instance_app_ctx in walk |- *.
  exact (ctx_inst_instances (wfΣ := w) (conv_boundary_ind_lookup (proj1 hd)) cu' cu
    reverse (typing_wf_local ht)
    (conv_boundary_cstr_telescope_decl (wfΣ := w) hd) walk).
Qed.

Lemma case_annotation_conversion {Γ ci p p' c c' brs brs' md id T}
    (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci p' c' brs') T ∥)
    (pars : p'.(pparams) = p.(pparams)) (indices : p'.(pindices) = p.(pindices))
    (returns : p'.(preturn) = p.(preturn)) (scrutinee : c' = c) (branches : brs' = brs)
    (sorts : compare_sort Σ Conv p.(psort) p'.(psort))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)) :
    ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p' c' brs') T ∥.
Proof.
  destruct (case_predicate_cache hd ht) as [cacheL].
  destruct (case_predicate_cache hd hu) as [cacheR].
  destruct wfΣ as [w], ht as [ht], hu as [hu]. apply sq.
  apply (alpha_cumulSpec0_closed (wfΣ := w) ht hu).
  apply eq_Case.
  - unfold eq_predicate. repeat split.
    + rw pars. apply All2_refl. intro x. reflexivity.
    + rw indices. apply All2_refl. intro x. reflexivity.
    + exact sorts.
    + exact instances.
    + eapply alpha_eq_trans; [exact cacheL|]. now apply alpha_eq_symmmetric.
    + rw returns. reflexivity.
  - rw scrutinee. reflexivity.
  - rw branches. apply All2_refl. intro br. split; reflexivity.
Qed.

Definition case_annotation_node_conversion {Γ ci ci' p p' c c' brs brs' md id T}
    (family : ci' = ci) (hd : declared_inductive Σ ci.(ci_ind) md id)
    (ht : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hu : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥)
    (pars : p'.(pparams) = p.(pparams)) (indices : p'.(pindices) = p.(pindices))
    (returns : p'.(preturn) = p.(preturn)) (scrutinee : c' = c) (branches : brs' = brs)
    (sorts : compare_sort Σ Conv p.(psort) p'.(psort))
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)) :
    ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci' p' c' brs') T ∥.
Proof.
  subst ci'. exact (case_annotation_conversion hd ht hu pars indices returns scrutinee branches sorts instances).
Qed.

End Congruence.
