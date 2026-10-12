(* Distributed under the terms of the MIT license. *)
(** * Congruence and eta for the conversion view

    The view loop of [PCUICSafeConversionView] could do three things with a
    pair: conclude it, take a head step, or hand it to the deep checker, which
    normalizes both sides completely. It could not DESCEND. So two stuck terms
    with the same head, [P x] against [P y], went to full normalization even
    when every component was reflexive or irrelevant.

    This file supplies what a descending loop needs, for applications and for
    eta of functions. Two directions per node:

    - PREPARE: the component typings the recursive calls take. Both endpoints
      of a call must be typed at ONE type, so the right-hand side's annotation
      is retyped at the left's sort ([typing_sort_move]) and its codomain is
      carried into the left binder's context ([alpha_vass_typ]).
    - ASSEMBLE: the node's certificate from the components' conversions. These
      mirror [PCUICAlphaAdmissible.alpha_App], which proves the same
      congruences with the premises coming from an induction on alpha
      equivalence rather than from a checker's answers.

    Nothing here can report NON-conversion. A component that fails to convert
    does not refute the node's conversion, since the two sides may still meet
    after a reduction, so the caller falls back to the deep checker. Congruence
    is an optimization of the success path, which is the path a checker takes
    almost always. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICAlphaAdmissible
  PCUICConversionBoundary PCUICTelescopeWf PCUICLiftSubst PCUICAnnotatedProjection
  PCUICAnnotatedTypingBoundary
  PCUICEquality.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalComparison
  PCUICComputationalNormalCertification PCUICComputationalNormalSound
  PCUICDeepNormal PCUICNormalForms PCUICNormalInjectivity PCUICNormalSound
  PCUICConstructorObserver.
From Stdlib Require Import ssreflect.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Congruence.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥).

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
  apply sq. eapply type_Cumul.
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
  apply sq. eapply type_Cumul.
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
  destruct wfΣ as [w]. destruct hInj as [inj]. destruct ht as [h].
  apply sq.
  exact (ComputationalCertification.computation_step_sound w inj
    (dn_proj Σ Γ p inst pars s args inst' arg hnth hinst) h).
Qed.

(** ** Eta for records

    At a record type a pair converts as soon as its FIELDS do. The rule
    compares the two eta expansions, and an expansion is a constructor node
    built from the scrutinee's own projections, so the comparison is the
    constructor congruence: the arguments are walked along the declared
    telescope. The two expansions share the parameters and the instance, which
    the rule fixes to the TYPE's, so the parameters compare by reflexivity and
    only the fields are the recursion's business.

    The fields arrive in retypable form, which is what the telescope walk
    wants: each field's comparison has to be read at the type the telescope
    gives it, not at the type the projection node records. *)
Definition record_eta_conversion {Γ ind md id cd inst args t u}
    (hd : declared_constructor Σ (ind, 0) md id cd)
    (heta : eta_record id = true)
    (ht : ∥ typing Σ Γ t (tInd ind inst args) ∥)
    (hu : ∥ typing Σ Γ u (tInd ind inst args) ∥)
    (fields : ∥ All2 (ComputationalSoundness.retypable_conv Σ Γ)
        (PCUICCumulativitySpec.record_projections ind md id inst args t)
        (PCUICCumulativitySpec.record_projections ind md id inst args u) ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv t u (tInd ind inst args) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h1]. destruct hu as [h2].
  destruct fields as [hf].
  destruct (eta_record_inv heta) as [cd0 [ectors [eindices _]]].
  destruct (annotated_typing_boundary h1) as [S sorted].
  pose proof (count := record_params_length w (proj1 hd) eindices sorted).
  rw (onNpars (on_declared_inductive (proj1 hd)).1) in count.
  pose proof (walk := declared_observer_inductive_walk (proj1 hd) h1).
  assert (telescope : ind_telescope md id inst = md.(ind_params)@[inst]).
  { now rw /ind_telescope eindices /app_context /=. }
  rw telescope in walk.
  pose proof (consistent := annotated_scrutinee_instance (proj1 hd) h1).
  pose proof (left_walk := record_eta_instantiation (wfΣ := w) hd heta consistent
    h1 count walk).
  pose proof (pairs := All2_app _ _ _ _ _ _ _
    (ComputationalSoundness.All2_retypable_refl (Σ := Σ) (Γ := Γ) args) hf).
  pose proof (both := ComputationalSoundness.cumul_ctx_inst_of_All2 left_walk pairs).
  apply sq.
  eapply cumul_η_record; [exact hd|exact heta|exact h1|exact h2|].
  eapply (conversion_retype w);
    [|exact (typing_record_eta w hd heta sorted left_walk)].
  eapply cumul_Construct;
    [exact (typing_wf_local h1)|exact hd|exact consistent|exact consistent
    |reflexivity|exact both].
Qed.

(** The scrutinee's parameter data, which every field's typing needs: the
    record type's own typing fixes how many parameters it carries and how they
    walk the declared parameter context. *)
Definition record_scrutinee_data {Γ ind md id cd inst args t}
    (hd : declared_constructor Σ (ind, 0) md id cd) (heta : eta_record id = true)
    (ht : ∥ typing Σ Γ t (tInd ind inst args) ∥) :
    ∥ (#|args| = md.(ind_npars))
      × ctx_inst (typing Σ) Γ args
          (List.rev (subst_instance inst md.(ind_params))) ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h].
  destruct (eta_record_inv heta) as [cd0 [ectors [eindices _]]].
  destruct (annotated_typing_boundary h) as [S sorted].
  pose proof (count := record_params_length w (proj1 hd) eindices sorted).
  rw (onNpars (on_declared_inductive (proj1 hd)).1) in count.
  pose proof (walk := declared_observer_inductive_walk (proj1 hd) h).
  assert (telescope : ind_telescope md id inst = md.(ind_params)@[inst]).
  { now rw /ind_telescope eindices /app_context /=. }
  rw telescope in walk.
  exact (sq (count, walk)).
Qed.

(** The [k]-th field of a record value, at the type the projection node
    records, and that type's own sort. *)
Definition record_field_typing {Γ ind md id cd pd inst args t k}
    (hd : declared_constructor Σ (ind, 0) md id cd) (heta : eta_record id = true)
    (hnth : nth_error id.(ind_projs) k = Some pd)
    (ht : ∥ typing Σ Γ t (tInd ind inst args) ∥) :
    ∥ typing Σ Γ
        (tProj (mkProjection ind md.(ind_npars) k) inst args
          (subst_instance inst pd.(proj_sort)) t)
        (subst0 (t :: List.rev args) pd.(proj_type)@[inst]) ∥.
Proof.
  destruct (record_scrutinee_data hd heta ht) as [[count walk]].
  destruct wfΣ as [w]. destruct ht as [h].
  assert (hproj : declared_projection Σ (mkProjection ind md.(ind_npars) k) md id cd pd).
  { split; [exact hd|]. split; [exact hnth|reflexivity]. }
  exact (sq (declared_projection_typing (wfΣ := w) hproj h count walk)).
Qed.

Definition record_field_sorting {Γ ind md id cd pd inst args t k}
    (hd : declared_constructor Σ (ind, 0) md id cd) (heta : eta_record id = true)
    (hnth : nth_error id.(ind_projs) k = Some pd)
    (ht : ∥ typing Σ Γ t (tInd ind inst args) ∥) :
    ∥ typing Σ Γ (subst0 (t :: List.rev args) pd.(proj_type)@[inst])
        (tSort (subst_instance inst pd.(proj_sort))) ∥.
Proof.
  destruct (record_scrutinee_data hd heta ht) as [[count walk]].
  destruct wfΣ as [w]. destruct ht as [h].
  assert (hproj : declared_projection Σ (mkProjection ind md.(ind_npars) k) md id cd pd).
  { split; [exact hd|]. split; [exact hnth|reflexivity]. }
  exact (sq (declared_projection_sorting (wfΣ := w) hproj h count walk)).
Qed.

(** The right side's field, read at the LEFT side's field type. The two differ
    only when the field's type depends on the scrutinee, and then they are
    related by the EARLIER fields' conversions, which the walk does not carry;
    so the caller decides the equality and declines the node when it fails. *)
Definition record_field_typing_moved {Γ ind md id cd pd inst args t u k}
    (hd : declared_constructor Σ (ind, 0) md id cd) (heta : eta_record id = true)
    (hnth : nth_error id.(ind_projs) k = Some pd)
    (hu : ∥ typing Σ Γ u (tInd ind inst args) ∥)
    (heq : subst0 (u :: List.rev args) pd.(proj_type)@[inst]
         = subst0 (t :: List.rev args) pd.(proj_type)@[inst]) :
    ∥ typing Σ Γ
        (tProj (mkProjection ind md.(ind_npars) k) inst args
          (subst_instance inst pd.(proj_sort)) u)
        (subst0 (t :: List.rev args) pd.(proj_type)@[inst]) ∥.
Proof. rw -heq. exact (record_field_typing hd heta hnth hu). Qed.

(** A field's comparison, in the retypable form the telescope walk wants. *)
Definition retypable_of_conversion {Γ a b T}
    (conv : ∥ cumulSpec0 typing Σ Γ Conv a b T ∥) :
    ∥ ComputationalSoundness.retypable_conv Σ Γ a b ∥.
Proof.
  destruct wfΣ as [w]. destruct conv as [c].
  apply sq. intros B hB. exact (conversion_retype w c hB).
Qed.

(** The field walk, as the expansion congruence wants it: the two expansions
    read their projections off the same declared list, so an indexed family of
    comparisons is a pairwise comparison of the two lists. *)
Definition record_fields_all2 {Γ ind md id inst args t u}
    (fields : ∥ Alli (fun k pd => ComputationalSoundness.retypable_conv Σ Γ
        (tProj (mkProjection ind md.(ind_npars) k) inst args
          (subst_instance inst pd.(proj_sort)) t)
        (tProj (mkProjection ind md.(ind_npars) k) inst args
          (subst_instance inst pd.(proj_sort)) u))
        0 id.(ind_projs) ∥) :
    ∥ All2 (ComputationalSoundness.retypable_conv Σ Γ)
        (PCUICCumulativitySpec.record_projections ind md id inst args t)
        (PCUICCumulativitySpec.record_projections ind md id inst args u) ∥.
Proof.
  destruct fields as [h]. apply sq.
  unfold PCUICCumulativitySpec.record_projections, mapi.
  exact (record_mapi_pairwise h).
Qed.

(** ** Eta for functions

    No syntactic condition on the two sides: at a product type a pair is
    convertible as soon as its applications to a fresh variable are. So the
    caller needs no lambda congruence: two lambdas expand, their expansions
    beta reduce to the two bodies, and the bodies are compared under the
    binder, which is what a congruence for [tLambda] would have done. *)

Definition eta_binder {Γ na sA sB A B s}
    (hT : ∥ typing Σ Γ (tProd na sA sB A B) (tSort s) ∥) :
    ∥ lift_typing typing Σ Γ (j_vass_s na A sA) ∥.
Proof.
  destruct wfΣ as [w]. destruct hT as [h].
  exact (sq (inversion_tProd (wfΣ := w) h).1).
Qed.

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

End Congruence.
