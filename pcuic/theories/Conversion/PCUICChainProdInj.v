(* Distributed under the terms of the MIT license. *)
(** * [chain_tProd_inj]: injectivity of [tProd] along a conversion chain

    [PCUICTelescopeChain.chain_tProd_inj] is one of the three facts that
    [telescope_chain_app] reduces to, and through it validity's residue
    [IndParamsStatement] (sections 128 to 130 of TO_REVIEW.md).  This file
    proves it, from the algorithmic layer.

    ** The route, and why it is available

    Every [cstep] carries a SORT index (section 126), so (O8) restricted to two
    TYPES compared at a sort, [SpecImpliesAlgoTypeStatement], applies to a chain
    step; the algorithmic relation is syntax directed, so its own injectivity of
    [tProd] is free, and Conversion/PCUICAlgoConvProps.v proves it under no
    hypothesis at all; and (O3) brings the result back to the specification.
    Until section 129 that route was circular, (O8) resting on
    [ValidityProjStatement] and so on [IndParamsStatement].

    ** What it costs

    Nothing new.  [gaps], [no_sort_at_sProp] and [relevance_exclusive] are in
    the root set; (O3) at the two layers is DISCHARGED, by
    [algo_impl_spec_check_of] and [algo_impl_spec_whnf_of] of
    Conversion/PCUICSoundnessOf.v, and is taken here by name only because this
    file sits beside that one rather than under it; and
    [SpecImpliesAlgoTypeStatement] is already assumed by
    Conversion/PCUICAlgoConvSubst.v and Conversion/PCUICAlgoConvSym.v.  So the
    first of the three facts [telescope_chain_app] reduces to is closed, and
    the account of validity's residue is now: (O8) at a sort index, plus
    [chain_rigid_not_tProd] and [letin_sort_inv].  Section 133 of
    TO_REVIEW.md.

    ** The invariant, and why it is "reduces to a product" and not "is one"

    The obvious induction carries "the current term IS a [tProd]" along the
    chain.  It does not work: one step relates [X] to [Y], and what the
    inversion gives is that Y's weak head NORMAL FORM is a product, while the
    next step starts at [Y].  Moving the chain from [Y] to its normal form
    would need a step prepended, and the chain would grow rather than shrink.

    So the invariant is that the current term WEAK HEAD REDUCES to a product,
    which is exactly what the inversion produces and what the next step's
    inversion consumes: [cc_red], the only rule of the checking layer, reduces
    both sides to weak head normal form itself, and [whnf_unique] identifies
    the normal form it chose with the one the invariant carries.  The chain is
    then traversed as it stands.

    ** The two conclusions are CHAINS

    Each step relates its domains at a sort of its own and [cumul_Trans]
    composes only at a fixed index, so what accumulates is a [Chain] and not a
    conversion.  The domains are related at [Conv], so the domain chain can be
    accumulated in EITHER direction; it is built in the direction the consumer
    wants, from the outer product's domain to the telescope's, since what that
    consumer does is retype the argument.  The codomains live in the context
    extended by the CURRENT domain, so composing them moves one context
    conversion per step, which is what the domain relation at that step is
    for. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
     PCUICEquality PCUICValidity PCUICValidityFull PCUICCumulTyping
     PCUICContextConversionTyp PCUICTelescopeChain PCUICSubstCongr.
From MetaRocq.PCUIC Require Import PCUICSortRelevance PCUICNormalLegacy PCUICAlgoConv
     PCUICAlgoConvProps PCUICOpenStatements PCUICIndSpine PCUICValidityProj
     PCUICInduction PCUICSubslet PCUICSubstitution PCUICLiftSubst
     PCUICUnivSubstitutionTyp PCUICUnivInstanceCongr PCUICClosedTyp
     PCUICWeakeningEnvTyp PCUICWeakeningEnv PCUICUnivSubstitutionConv
     PCUICContextSubst
     PCUICCasePredicate PCUICIotaTyping PCUICAbstractInstance PCUICSigmaCalculus
     PCUICRenameTyp PCUICWfUniverses PCUICValidityCase PCUICValidityCtor
     PCUICCongrRight PCUICProjTypeValid PCUICWeakeningTyp
     PCUICClosed
     PCUICValidityDecl
     PCUICInstConv
     PCUICConstructSpine.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * Telescopes are well formed contexts                                     *)
(*                                                                            *)
(*  Held OUTSIDE the section below, and at an arbitrary [Σ], because the       *)
(*  constructor's telescope has to be reached at the DECLARATION's own         *)
(*  environment [(Σ.1, ind_universes mdecl)] as well as at [Σ].               *)
(* ========================================================================== *)

Section TelescopeWfLocal.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The BODY of a well typed [tLetIn], in the extended context; the companion
    of [PCUICValidity.inversion_LetIn_decl], which gives the declaration.  The
    body's type is left open, since [type_LetIn] concludes at a [tLetIn] and a
    sorting of the whole is only chain-connected to it. *)
Lemma inversion_LetIn_body {Γ} {na : aname} {b B t T} :
  Σ ;;; Γ |- tLetIn na b B t : T -> ∑ A, Σ ;;; Γ ,, vdef na b B |- t : A.
Proof using All.
  intros H. depind H.
  - eexists. eassumption.
  - eauto.
Qed.

(** A telescope over a well typed body is a well formed context.  Upstream this
    is [PCUICArities.isType_it_mkProd_or_LetIn_wf_local], which this branch does
    not have (PCUICSpine.v and PCUICArities.v are not built here).  The
    induction is from the OUTERMOST binder in, and the inversions of [tProd]
    and [tLetIn] carry exactly the declaration [wf_local] wants; the CODOMAIN's
    type is left open, which is what lets the [tLetIn] case go through, its
    inversion producing a type that is not a sort. *)
Lemma it_mkProd_or_LetIn_wf_local (Δ : context) :
  forall Γ B T, Σ ;;; Γ |- it_mkProd_or_LetIn Δ B : T -> wf_local Σ (Γ ,,, Δ).
Proof using All.
  induction Δ using ctx_length_rev_ind; intros Γ0 B T h.
  - exact (typing_wf_local h).
  - rename Γ into Δ0. rename X into IH.
    rewrite it_mkProd_or_LetIn_app in h.
    rewrite /app_context -app_assoc.
    destruct d as [na [b|] ty]; cbn in h.
    + destruct (inversion_LetIn_body h) as (A & hbody).
      exact (IH Δ0 ltac:(len; lia) _ _ _ hbody).
    + destruct (inversion_Prod_codom h) as (s2 & hbody).
      exact (IH Δ0 ltac:(len; lia) _ _ _ hbody).
Qed.

(** The same induction, reading off the BODY's typing rather than the context's
    well formedness.  The body's type is again left open, and that is enough
    for a body that is a sort: [PCUICValidity.inversion_Sort_wf] then says the
    sort is well formed, which is what an [arity_spine] into a sort asks for. *)
Lemma it_mkProd_or_LetIn_body (Δ : context) :
  forall Γ B T, Σ ;;; Γ |- it_mkProd_or_LetIn Δ B : T ->
    ∑ T', Σ ;;; Γ ,,, Δ |- B : T'.
Proof using All.
  induction Δ using ctx_length_rev_ind; intros Γ0 B T h.
  - exists T. exact h.
  - rename Γ into Δ0. rename X into IH.
    rewrite it_mkProd_or_LetIn_app in h.
    rewrite /app_context -app_assoc.
    destruct d as [na [b|] ty]; cbn in h.
    + destruct (inversion_LetIn_body h) as (A & hbody).
      exact (IH Δ0 ltac:(len; lia) _ _ _ hbody).
    + destruct (inversion_Prod_codom h) as (s2 & hbody).
      exact (IH Δ0 ltac:(len; lia) _ _ _ hbody).
Qed.

(** The constructor's declared telescope, spelled out.  [type_of_constructor]
    is a telescope over an applied inductive (section 2 of
    PCUICConstructSpine.v) and validity sorts it, so the telescope is a well
    formed context over any well formed [Γ]. *)
Definition ctor_telescope (ind : inductive) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) (u : Instance.t) : context :=
  subst_context (inds (inductive_mind ind) u (ind_bodies mdecl)) 0
    (subst_instance u (ind_params mdecl ,,, cstr_args cdecl)).

Lemma ctor_telescope_wf_local {Γ ind k u mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  wf_local Σ Γ ->
  wf_local Σ (Γ ,,, ctor_telescope ind mdecl cdecl u).
Proof using All.
  intros declc cu wfΓ.
  destruct (type_of_constructor_shape (u := u) declc)
    as (Δ & l & heq & _ & _ & _ & -> & _).
  destruct (validity_full
              (type_Construct Σ Γ ind k u mdecl idecl cdecl wfΓ declc cu))
    as (_ & sT & hsT & _). cbn in hsT.
  rewrite heq in hsT.
  exact (it_mkProd_or_LetIn_wf_local _ _ _ _ hsT).
Qed.

Lemma assumption_context_len {Ξ : context} :
  assumption_context Ξ -> context_assumptions Ξ = #|Ξ|.
Proof using Type. induction 1; cbn; [reflexivity|congruence]. Qed.

Lemma context_subst_assumption_rev {Ξ args ss} :
  assumption_context Ξ -> context_subst Ξ args ss -> ss = List.rev args.
Proof using Type.
  intros hass h. induction h.
  - reflexivity.
  - rewrite List.rev_app_distr. cbn. f_equal. apply IHh. now depelim hass.
  - exfalso. now depelim hass.
Qed.

(** ** A context's own variables instantiate it

    The parameter half of section 170's missing input.  Smashing does nothing to
    a let-free context, so [PCUICProjTypeValid.spine_subst_smash_inv] already
    says that such a context is instantiated by its OWN de Bruijn indices, and
    [context_subst_assumption_rev] identifies the substitution it produces with
    the reversed extended list.  Weakening underneath and lifting past an
    extension then put it where a consumer meets it, the lift being the identity
    on the context itself because the context is closed. *)
Lemma smash_context_assumption_context (Δ : context) :
  assumption_context Δ -> forall acc, smash_context acc Δ = acc ++ Δ.
Proof using Type.
  induction 1 as [|na t Δ0 h ih]; intro acc; cbn.
  - now rewrite app_nil_r.
  - rewrite ih. now rewrite -app_assoc.
Qed.

Lemma subslet_weaken_ctx {Γ Δ s Ξ} :
  wf_local Σ Γ -> subslet Σ Δ s Ξ -> subslet Σ (Γ ,,, Δ) s Ξ.
Proof using wfΣ.
  intros wfΓ h. induction h; constructor; auto;
    exact (weaken_ctx Γ wfΓ t0).
Qed.

Lemma subslet_to_extended_list_k {Γ} (Δ Ξ : context) :
  assumption_context Δ -> closed_ctx Δ ->
  wf_local Σ Δ -> wf_local Σ Γ -> wf_local Σ (Γ ,,, Δ ,,, Ξ) ->
  subslet Σ (Γ ,,, Δ ,,, Ξ) (List.rev (to_extended_list_k Δ #|Ξ|)) Δ.
Proof using wfΣ.
  intros hass hcl wfΔ wfΓ wfΞ.
  pose proof (sp := spine_subst_smash_inv Δ wfΔ).
  rewrite (smash_context_assumption_context Δ hass []) in sp. cbn in sp.
  destruct sp as [_ _ hcs0 h0].
  assert (eext : extended_subst Δ 0 = List.rev (to_extended_list Δ))
    by exact (context_subst_assumption_rev hass hcs0).
  rewrite eext in h0.
  pose proof (h1 := subslet_weaken_ctx wfΓ h0).
  pose proof (h2 := subslet_lift (Γ ,,, Δ) Ξ _ Δ wfΞ h1).
  rewrite (closed_ctx_lift #|Ξ| 0 Δ hcl) map_rev in h2.
  rewrite -(Nat.add_0_r #|Ξ|) to_extended_list_k_lift.
  exact h2.
Qed.

(** ** The index half

    [subslet_app] glues a substitution for a telescope's outer block to one for
    its inner block, and it asks for the inner block SUBSTITUTED by the outer
    one.  The constructor's conclusion instantiates the parameters by their own
    de Bruijn indices, so the outer block is [to_extended_list_k], and what the
    index telescope then meets is a substitution of a context by its own
    variables.  That is a LIFT: the telescope is closed over the parameters, so
    every variable it mentions is replaced by itself, displaced by whatever the
    substitution was lifted past.  With that identity [cstr_indices_spine]
    (section 164), which is stated over the LIFTED telescope, fits [subslet_app]
    exactly, and the constructor's conclusion gets its spine substitution. *)
Lemma idsn_cons_lift n : tRel 0 :: map (lift0 1) (idsn n) = idsn (S n).
Proof using Type.
  induction n as [|n ih]; [reflexivity|].
  cbn [idsn]. rewrite map_app app_comm_cons ih. reflexivity.
Qed.

Lemma reln_alt_idsn (Δ : context) :
  assumption_context Δ -> reln_alt 0 Δ = idsn #|Δ|.
Proof using Type.
  induction 1 as [|na t Δ0 h ih]; [reflexivity|].
  cbn [reln_alt length decl_body vass].
  rewrite -(idsn_cons_lift #|Δ0|) -ih. f_equal.
  now rewrite -(reln_alt_lift 1 0 Δ0).
Qed.

Lemma rev_to_extended_list_idsn (Δ : context) :
  assumption_context Δ -> List.rev (to_extended_list Δ) = idsn #|Δ|.
Proof using Type.
  intro hass.
  rewrite /to_extended_list /to_extended_list_k reln_alt_eq app_nil_r
    List.rev_involutive.
  exact (reln_alt_idsn Δ hass).
Qed.

(** A context's own variables act as the identity on anything the context
    closes, at any depth: below the depth the substitution is not reached, and
    above it every index is replaced by itself, shifted back by the depth. *)
Lemma subst_idsn_id_k m n t : closedn (m + n) t -> subst (idsn m) n t = t.
Proof using Type.
  intro hcl.
  assert (hext : forall x, x < m + n -> (⇑^n (idsn m ⋅n ids)) x = ids x).
  { intros x hx. rewrite /Upn.
    destruct (Nat.ltb_spec x n) as [hlt|hge].
    - exact (subst_idsn_consn_lt hlt).
    - assert (hle : #|idsn n| <= x) by (len; lia).
      rewrite (subst_consn_ge hle) idsn_length.
      rewrite /subst_compose (subst_idsn_consn_lt (i := x - n) (n := m)); [lia|].
      rewrite /shiftk /ids. cbn. f_equal. lia. }
  rewrite subst_inst -{2}(subst_ids t).
  exact (inst_ext_closed _ _ _ _ hext hcl).
Qed.

Lemma subst_to_extended_list_id (Δ : context) n t :
  assumption_context Δ -> closedn (#|Δ| + n) t ->
  subst (List.rev (to_extended_list Δ)) n t = t.
Proof using Type.
  intros hass hcl.
  rewrite (rev_to_extended_list_idsn Δ hass).
  exact (subst_idsn_id_k #|Δ| n t hcl).
Qed.

Lemma subst_context_to_extended_list_id (Δ Ξ : context) :
  assumption_context Δ -> closedn_ctx #|Δ| Ξ ->
  subst_context (List.rev (to_extended_list Δ)) 0 Ξ = Ξ.
Proof using Type.
  intro hass. induction Ξ as [|d Ξ ih]; [reflexivity|].
  rewrite closedn_ctx_cons => /andb_and [hΞ hd].
  rewrite subst_context_snoc (ih hΞ) Nat.add_0_r.
  f_equal. destruct d as [na bo ty].
  rewrite /subst_decl /map_decl /=. cbn in hd.
  move: hd => /andb_and [hb hty]. cbn in hb, hty.
  rewrite (subst_to_extended_list_id Δ #|Ξ| ty hass hty).
  destruct bo as [b|]; cbn in hb |- *; [|reflexivity].
  now rewrite (subst_to_extended_list_id Δ #|Ξ| b hass hb).
Qed.

(** The identity the gluing needs, in the shape [subslet_app] asks for. *)
Lemma subst_context_to_extended_list_k_lift (Δ Ξ : context) k :
  assumption_context Δ -> closedn_ctx #|Δ| Ξ ->
  subst_context (List.rev (to_extended_list_k Δ k)) 0 Ξ = lift_context k 0 Ξ.
Proof using Type.
  intros hass hcl.
  pose proof (h := distr_lift_subst_context k 0 (List.rev (to_extended_list Δ)) Ξ).
  rewrite (subst_context_to_extended_list_id Δ Ξ hass hcl) in h.
  assert (hlen : #|List.rev (to_extended_list Δ)| = #|Δ|)
    by (len; now rewrite assumption_context_len).
  rewrite hlen Nat.add_0_r (closed_ctx_lift k #|Δ| Ξ hcl) in h.
  rewrite h. f_equal. rewrite map_rev. f_equal.
  now rewrite -{1}(Nat.add_0_r k) to_extended_list_k_lift.
Qed.

(** An assumption context is instantiated by any list of the right length, the
    substitution being the reversal.  This is the converse of
    [context_subst_assumption_rev], and it is what presents the parameter block
    of the constructor's conclusion as a [context_subst]. *)
Lemma context_subst_assumption {Δ : context} {args} :
  assumption_context Δ -> #|args| = #|Δ| ->
  context_subst Δ args (List.rev args).
Proof using Type.
  induction Δ as [|d Δ ih] in args |- *; intros hass hlen.
  - destruct args; cbn in hlen; [constructor|discriminate].
  - destruct args as [|a args _] using rev_case.
    + cbn in hlen. discriminate.
    + destruct d as [na [b|] ty].
      * exfalso. depelim hass.
      * rewrite List.rev_app_distr. cbn [List.rev app].
        constructor. apply ih; [now depelim hass|].
        rewrite length_app in hlen. cbn in hlen. lia.
Qed.

End TelescopeWfLocal.

Section ChainProdInj.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The specification side. *)
Context (gaps : cumul_typing_gaps Σ).

(** (O8) restricted to two TYPES compared at a sort, which is what a [cstep]
    is.  The unrestricted (O8) is not needed. *)
Context (hO8Ty : @SpecImpliesAlgoTypeStatement cf Σ).

(** (O3) at the checking layer, PROVED as
    [Conversion/PCUICSoundnessOf.algo_impl_spec_check_of]; taken by name here
    because that file is downstream of the (O2) gaps and this one needs only
    the statement. *)
Context (hO3 : @AlgoImpliesSpecCheckStatement cf Σ).

(** (O3) at the whnf layer, the other projection of the same induction.  It is
    used once, to type the product the inversion produces: [red_typed] carries
    the typing of each step's SOURCE, so the typing of the normal form has to
    come from the comparison rather than from the reduction. *)
Context (hO3D : @AlgoImpliesSpecWhnfStatement cf Σ).

(** A sort is not at [sProp]: this kills [cd_PI], the one escape the inversion
    at a sort index leaves. *)
Context (hSort : @no_sort_at_sProp cf Σ).

(** [whnf_unique] asks for it. *)
Context (hRelExcl : relevance_exclusive Σ).

(** The binder judgement of a well typed product, in SUBJECT position: the same
    two-case induction as [PCUICValidity.inversion_Prod_dom] and
    [inversion_LetIn_decl], reading off what [wf_local] asks for. *)
Lemma inversion_Prod_decl {Γ} {na : aname} {A B T} :
  Σ ;;; Γ |- tProd na A B : T -> lift_typing typing Σ Γ (j_vass na A).
Proof using All.
  intros H. depind H.
  - clear X IHtyping. exact (lift_sorting_forget_univ l).
  - eauto.
Qed.

(** A term together with a weak head normal form of it that is a product. *)
Definition reduces_to_prod (Γ : context) (t : term)
  (na : aname) (A B : term) : Type :=
  whred (Σ := Σ) Γ t (tProd na A B).

Lemma reduces_to_prod_refl {Γ na A B} : reduces_to_prod Γ (tProd na A B) na A B.
Proof using Type. apply whred_refl. Qed.

(** Chains compose, and travel along a context conversion. *)
Lemma chain_app {Γ X Y Z} : Chain Σ Γ X Y -> Chain Σ Γ Y Z -> Chain Σ Γ X Z.
Proof using Type.
  induction 1 as [X|X X' Y st ch ih]; intro h; [exact h|].
  exact (chain_cons st (ih h)).
Qed.

Lemma chain_ctx {Γ Γ' X Y} :
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' -> Chain Σ Γ X Y -> Chain Σ Γ' X Y.
Proof using wfΣ.
  intros h w ch. induction ch as [X|X X' Y [s1 st] ch ih].
  - apply chain_nil.
  - eapply chain_cons; [|exact ih]. exists s1.
    exact (context_cumulativity_cumulSpec0 h w st).
Qed.

(** ONE step of the chain.  This is where the algorithmic layer is used, and
    the only place: [hO8Ty] turns the step into a checking comparison, whose
    single rule [cc_red] has already reduced both sides to weak head normal
    form; [whnf_unique] says the left one it chose is the product the invariant
    carries, and [conv_whnf_tProd_inv] reads the right one off.  [cd_PI] is the
    one escape and [hSort] closes it. *)
Lemma step_prod {Γ X Y} {na0 : aname} {A0 D0 s1} :
  wf_local Σ Γ ->
  wf_local Σ (Γ ,, vass na0 A0) ->
  reduces_to_prod Γ X na0 A0 D0 ->
  @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s1) ->
  ∑ (na1 : aname) A1 D1,
    reduces_to_prod Γ Y na1 A1 D1
    × Chain Σ Γ A1 A0
    × Chain Σ (Γ ,, vass na0 A0) D0 D1
    × wf_local Σ (Γ ,, vass na1 A1)
    × cumul_ctx Σ (Γ ,, vass na0 A0) (Γ ,, vass na1 A1).
Proof using All.
  intros wfG wfext hred hst.
  pose proof (halgo := hO8Ty Γ Cumul X Y s1 wfG hst). depelim halgo.
  apply red_typed_tSort in r as ->.
  assert (et' : t' = tProd na0 A0 D0).
  { eapply whnf_unique;
      [exact (red_typed_whred r0)|exact w0|exact hred|apply whnf_tProd]. }
  subst t'.
  destruct (conv_whnf_tProd_inv c)
    as [[e|(na1 & A1 & D1 & t1 & t2 & e & eann & hdom & hcod & hcmp)]|hirr].
  - (* the step does not move the product *)
    subst u'. exists na0, A0, D0. repeat split.
    + exact (red_typed_whred r1).
    + apply chain_nil.
    + apply chain_nil.
    + exact wfext.
    + exact (cumul_ctx_pb_refl wfext).
  - (* the step moves it, and (O3) brings the two comparisons back to the
       specification, where they are single chain steps *)
    subst u'. exists na1, A1, D1.
    pose proof (hdomS := hO3 Γ Conv A0 A1 (tSort t1) hdom).
    pose proof (hcodS := hO3 (Γ ,, vass na0 A0) Cumul D0 D1 (tSort t2) hcod).
    destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A0 A1 (tSort t1) hdomS)
      as [hA0t hA1t].
    (* [red_typed] carries the typing of each step's SOURCE, so the normal
       form is typed from the COMPARISON, not from the reduction *)
    pose proof (hprodS := hO3D Γ Cumul (tProd na0 A0 D0) (tProd na1 A1 D1)
                            (tSort s1) c).
    destruct (cumulSpec0_typing Σ wfΣ gaps Γ Cumul _ _ (tSort s1) hprodS)
      as [_ hP1].
    assert (wf1 : wf_local Σ (Γ ,, vass na1 A1))
      by (constructor; [exact wfG|exact (inversion_Prod_decl hP1)]).
    repeat split.
    + exact (red_typed_whred r1).
    + eapply chain_cons; [|apply chain_nil]. exists t1.
      exact (cumul_Sym typing Σ Γ Cumul A0 A1 (tSort t1) hdomS).
    + eapply chain_cons; [|apply chain_nil]. exists t2. exact hcodS.
    + exact wf1.
    + constructor; [exact (cumul_ctx_pb_refl wfG)|].
      eapply all_decls_alpha_vass; [exact eann|].
      split; [|exact hA1t].
      exact (cumul_Sym typing Σ Γ Cumul A1 A0 (tSort t1)
               (cumul_Sym typing Σ Γ Conv A0 A1 (tSort t1) hdomS)).
  - (* [cd_PI], at a sort index *)
    exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(** The chain, traversed as it stands. *)
Lemma chain_prod_gen {Γ X Z} (ch : Chain Σ Γ X Z) :
  forall (na0 : aname) A0 D0,
  wf_local Σ Γ -> wf_local Σ (Γ ,, vass na0 A0) ->
  reduces_to_prod Γ X na0 A0 D0 ->
  ∑ (na1 : aname) A1 D1,
    reduces_to_prod Γ Z na1 A1 D1
    × Chain Σ Γ A1 A0
    × Chain Σ (Γ ,, vass na0 A0) D0 D1.
Proof using All.
  induction ch as [X|X Y Z [s1 stc] ch ih];
    intros na0 A0 D0 wfG wfext hred.
  - exists na0, A0, D0. split; [exact hred|]. split; apply chain_nil.
  - destruct (step_prod wfG wfext hred stc)
      as (na1 & A1 & D1 & hredY & chA & chD & wf1 & hcc).
    destruct (ih na1 A1 D1 wfG wf1 hredY)
      as (na2 & A2 & D2 & hredZ & chA' & chD').
    exists na2, A2, D2. split; [exact hredZ|]. split.
    + exact (chain_app chA' chA).
    + exact (chain_app chD (chain_ctx hcc wfext chD')).
Qed.

(* ========================================================================== *)
(** * The second fact: no rigid codomain chain-converts to a product          *)
(*                                                                            *)
(*  The same argument as [chain_tProd_inj], read at the other two heads, and   *)
(*  simpler: no relations are accumulated, only the SHAPE is propagated, so    *)
(*  (O3) is not used at all.                                                   *)
(*                                                                            *)
(*  One ingredient had to be generalised first, and it is why this looked      *)
(*  harder than it is: [conv_whnf_tSort_inv] of                                *)
(*  Conversion/PCUICAlgoConvProps.v pins a sort on BOTH sides, so it           *)
(*  PRESUPPOSES what the propagation needs.  Its right-hand side is left open  *)
(*  below, by the same [depelim], and then a sort behaves exactly as a product *)
(*  does.  The applied-inductive case needed nothing:                          *)
(*  [conv_whnf_mkApps_tInd_inv] already quantifies its right-hand side.        *)
(* ========================================================================== *)

(** [conv_whnf_tSort_inv] of Conversion/PCUICAlgoConvProps.v pins a sort on
    BOTH sides, so it presupposes what the propagation below needs.  This is
    the same case analysis with the right-hand side left open. *)
Lemma conv_whnf_tSort_right {Γ pb s u S} :
  Σ ;;; Γ ⊢ tSort s ≤D[pb] u : tSort S ->
  (∑ s', u = tSort s') + is_irrelevant typing Σ Γ (tSort S).
Proof using Type.
  intro h. depelim h.
  - exfalso. eapply whne_tSort_False; eassumption.
  - exfalso. eapply conv_ne_whnf_tSort; eassumption.
  - exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  - now right.
  - exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  - left. now eexists.
  - exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  - exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
Qed.

(** A rigid codomain is weak head normal. *)
Lemma rigid_whnf {Γ R} : rigid_concl R -> whnf Σ Γ R.
Proof using Type.
  intros [[ps ->]|[ind [u [l ->]]]]; [apply whnf_tSort|apply whnf_tInd].
Qed.

(** One step: a rigid weak head normal form stays rigid.  The same argument as
    [step_prod], at the other two heads. *)
Lemma step_rigid {Γ X Y R s1} :
  wf_local Σ Γ ->
  whred (Σ := Σ) Γ X R -> rigid_concl R ->
  @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s1) ->
  ∑ R', whred (Σ := Σ) Γ Y R' × rigid_concl R'.
Proof using wfΣ gaps hO8Ty hSort hRelExcl.
  intros wfG hred hrig hst.
  pose proof (halgo := hO8Ty Γ Cumul X Y s1 wfG hst). depelim halgo.
  apply red_typed_tSort in r as ->.
  assert (et' : t' = R).
  { eapply whnf_unique;
      [exact (red_typed_whred r0)|exact w0|exact hred|exact (rigid_whnf hrig)]. }
  subst t'.
  destruct hrig as [[ps ->]|[ind [u0 [l ->]]]].
  - destruct (conv_whnf_tSort_right c) as [[s' ->]|hirr].
    + exists (tSort s'). split;
        [exact (red_typed_whred r1)|exact (rigid_concl_sort s')].
    + exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  - destruct (conv_whnf_mkApps_tInd_inv c)
      as [[e|(univ' & args' & mdecl & idecl & sp & e & _)]|hirr].
    + subst u'. exists (mkApps (tInd ind u0) l). split;
        [exact (red_typed_whred r1)|exact (rigid_concl_ind _ _ _)].
    + subst u'. exists (mkApps (tInd ind univ') args'). split;
        [exact (red_typed_whred r1)|exact (rigid_concl_ind _ _ _)].
    + exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

Lemma chain_rigid_gen {Γ X Z} (ch : Chain Σ Γ X Z) :
  wf_local Σ Γ ->
  forall R, whred (Σ := Σ) Γ X R -> rigid_concl R ->
  ∑ R', whred (Σ := Σ) Γ Z R' × rigid_concl R'.
Proof using wfΣ gaps hO8Ty hSort hRelExcl.
  induction ch as [X|X Y Z [s1 stc] ch ih]; intros wfG R hred hrig.
  - exists R. split; [exact hred|exact hrig].
  - destruct (step_rigid wfG hred hrig stc) as (R1 & hred1 & hrig1).
    exact (ih wfG R1 hred1 hrig1).
Qed.

(** [chain_rigid_not_tProd] of PCUICTelescopeChain.v. *)
Theorem chain_rigid_not_tProd_of : @chain_rigid_not_tProd cf Σ.
Proof using wfΣ gaps hO8Ty hSort hRelExcl.
  intros Γ C na A B rc ch.
  depelim ch.
  - (* the empty chain: the rigid codomain IS the product *)
    exact (rigid_concl_not_tProd rc na A B eq_refl).
  - (* [wf_local] is not a premise of the statement and does not have to be:
       the first step types its left side at a sort. *)
    destruct c as [s1 stc].
    pose proof (hX := fst (cumulSpec0_typing Σ wfΣ gaps Γ Cumul C Y (tSort s1) stc)).
    pose proof (wfG := typing_wf_local hX).
    destruct (step_rigid wfG (whred_refl Γ C) rc stc) as (R1 & hred1 & hrig1).
    destruct (chain_rigid_gen ch wfG R1 hred1 hrig1) as (R' & hredZ & hrigZ).
    assert (e : R' = tProd na A B).
    { eapply whnf_unique;
        [exact hredZ|exact (rigid_whnf hrigZ)|apply whred_refl|apply whnf_tProd]. }
    subst R'.
    exact (rigid_concl_not_tProd hrigZ na A B eq_refl).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(** [chain_tProd_inj] of PCUICTelescopeChain.v. *)
Theorem chain_tProd_inj_of : @chain_tProd_inj cf Σ.
Proof using All.
  intros Γ na0 A0 D0 na A B s0 s hX hZ ch.
  pose proof (wfG := typing_wf_local hX).
  destruct (inversion_Prod_codom hX) as [sD hD0].
  pose proof (wfext := typing_wf_local hD0).
  destruct (chain_prod_gen ch na0 A0 D0 wfG wfext reduces_to_prod_refl)
    as (na1 & A1 & D1 & hredZ & chA & chD).
  (* the right end is already a weak head normal form, so the normal form the
     induction arrived at is it *)
  assert (e : tProd na1 A1 D1 = tProd na A B).
  { eapply whnf_unique;
      [exact hredZ|apply whnf_tProd|apply whred_refl|apply whnf_tProd]. }
  noconf e.
  split; [exact chA|exact chD].
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(* ========================================================================== *)
(** * The same at an applied inductive                                        *)
(*                                                                            *)
(*  [conv_whnf_mkApps_tInd_inv] already quantifies its right-hand side, so     *)
(*  this needs less work than the sort case did.  What accumulates along the   *)
(*  chain is the HEAD and the LENGTH of the spine, which is exactly what       *)
(*  [PCUICConstructSpine.ind_telescope_chain_ind] asks for; the universe       *)
(*  instances are deliberately not asked for there, [cumul_Ind] comparing them *)
(*  positionwise rather than fixing them, and the spines relate at the         *)
(*  inductive's type AT THAT STEP's instance, so they do not compose without   *)
(*  moving the type.                                                          *)
(* ========================================================================== *)

(* ========================================================================== *)
(** * The ENTRIES of two related spines                                       *)
(*                                                                            *)
(*  What a step gives is a [conv_spine], whose entries are compared at the     *)
(*  successive domains of the inductive's type AT THAT STEP's instance.  Two   *)
(*  consecutive steps therefore compare their entries at DIFFERENT types, and  *)
(*  [cumul_Trans] composes only at a fixed index.  The answer is the one       *)
(*  [Chain] gives for types: a chain, here at arbitrary indices, since the     *)
(*  entries are TERMS and their types are not sorts.                          *)
(* ========================================================================== *)

Inductive TChain (Γ : context) : term -> term -> Type :=
| tchain_nil t : TChain Γ t t
| tchain_cons t v u :
    (∑ A, @cumulSpec0 cf typing Σ Γ Conv t v A) -> TChain Γ v u -> TChain Γ t u.

Lemma tchain_app {Γ t v w} : TChain Γ t v -> TChain Γ v w -> TChain Γ t w.
Proof using Type.
  intro h1. induction h1 as [t|t v0 u0 st ch ih]; intro h2; [exact h2|].
  exact (tchain_cons Γ t v0 _ st (ih h2)).
Qed.

(** The entries of a [conv_spine], forgetting at which domain each was
    compared. *)
Lemma conv_spine_All2 {R S Γ T args args' T'} :
  conv_spine R S Γ T args args' T' ->
  All2 (fun a a' => ∑ A, R Γ a a' A) args args'.
Proof using Type.
  induction 1; constructor; [now eexists|assumption].
Qed.

Lemma conv_spine_length {R S Γ T args args' T'} :
  conv_spine R S Γ T args args' T' -> #|args| = #|args'|.
Proof using Type.
  induction 1; cbn; [reflexivity|now f_equal].
Qed.

Lemma step_ind {Γ X Y i univ args s1} :
  wf_local Σ Γ ->
  whred (Σ := Σ) Γ X (mkApps (tInd i univ) args) ->
  @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s1) ->
  ∑ univ' args',
    whred (Σ := Σ) Γ Y (mkApps (tInd i univ') args')
    × cmp_universe_instance (compare_universe Σ Conv) univ univ'
    × All2 (TChain Γ) args args'.
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros wfG hred hst.
  pose proof (halgo := hO8Ty Γ Cumul X Y s1 wfG hst). depelim halgo.
  apply red_typed_tSort in r as ->.
  assert (et' : t' = mkApps (tInd i univ) args).
  { eapply whnf_unique;
      [exact (red_typed_whred r0)|exact w0|exact hred|apply whnf_tInd]. }
  subst t'.
  destruct (conv_whnf_mkApps_tInd_inv c)
    as [[e|(univ' & args' & mdecl & idecl & sp & e & hdecl & hcu & hcu' & hui & hsp)]|hirr].
  - subst u'. exists univ, args. split; [exact (red_typed_whred r1)|].
    split; [reflexivity|].
    apply All2_refl. intro. apply tchain_nil.
  - subst u'. exists univ', args'. split; [exact (red_typed_whred r1)|].
    split; [exact hui|].
    (* the entries, brought back to the specification one at a time *)
    eapply All2_impl; [exact (conv_spine_All2 hsp)|].
    intros a a' [A ha]. eapply tchain_cons; [|apply tchain_nil].
    exists A. exact (hO3 Γ Conv a a' A ha).
  - exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

Lemma chain_ind_gen {Γ X Z} (ch : Chain Σ Γ X Z) :
  wf_local Σ Γ ->
  forall i univ args, whred (Σ := Σ) Γ X (mkApps (tInd i univ) args) ->
  ∑ univ' args',
    whred (Σ := Σ) Γ Z (mkApps (tInd i univ') args')
    × cmp_universe_instance (compare_universe Σ Conv) univ univ'
    × All2 (TChain Γ) args args'.
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  induction ch as [X|X Y Z [s1 stc] ch ih]; intros wfG i univ args hred.
  - exists univ, args. split; [exact hred|]. split; [reflexivity|].
    apply All2_refl. intro. apply tchain_nil.
  - destruct (step_ind wfG hred stc) as (univ1 & args1 & hred1 & hui1 & hent1).
    destruct (ih wfG i univ1 args1 hred1)
      as (univ2 & args2 & hredZ & hui2 & hent2).
    exists univ2, args2. split; [exact hredZ|]. split.
    + etransitivity; [exact hui1|exact hui2].
    + eapply All2_trans; [|exact hent1|exact hent2].
      intros x y z. apply tchain_app.
Qed.

(** Injectivity of an applied inductive along a chain: the HEAD, the universe
    instances, and the entries pointwise.  The length follows by
    [All2_length]. *)
Theorem chain_tInd_inj_of {Γ i univ args i' univ' args'} :
  Chain Σ Γ (mkApps (tInd i univ) args) (mkApps (tInd i' univ') args') ->
  (i = i')
  × cmp_universe_instance (compare_universe Σ Conv) univ univ'
  × All2 (TChain Γ) args args'.
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros ch. depelim ch.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
    noconf hhd. split; [reflexivity|]. split; [reflexivity|].
    subst args'. apply All2_refl. intro. apply tchain_nil.
  - destruct c as [s1 stc].
    pose proof (hX := fst (cumulSpec0_typing Σ wfΣ gaps Γ Cumul _ Y (tSort s1) stc)).
    pose proof (wfG := typing_wf_local hX).
    destruct (chain_ind_gen (chain_cons (s1; stc) ch) wfG i univ args
                (whred_refl Γ _)) as (univ2 & args2 & hredZ & hui & hent).
    assert (e : mkApps (tInd i univ2) args2 = mkApps (tInd i' univ') args').
    { eapply whnf_unique;
        [exact hredZ|apply whnf_tInd|apply whred_refl|apply whnf_tInd]. }
    destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
    noconf hhd. subst args2.
    split; [reflexivity|]. split; [exact hui|exact hent].
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(** The shape half of [step_prod], without the relations and so without the
    [wf_local] of the extension. *)
Lemma step_prod_shape {Γ X Y} {na0 : aname} {A0 D0 s1} :
  wf_local Σ Γ ->
  whred (Σ := Σ) Γ X (tProd na0 A0 D0) ->
  @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s1) ->
  ∑ (na1 : aname) A1 D1, whred (Σ := Σ) Γ Y (tProd na1 A1 D1).
Proof using wfΣ hO8Ty hSort hRelExcl.
  intros wfG hred hst.
  pose proof (halgo := hO8Ty Γ Cumul X Y s1 wfG hst). depelim halgo.
  apply red_typed_tSort in r as ->.
  assert (et' : t' = tProd na0 A0 D0).
  { eapply whnf_unique;
      [exact (red_typed_whred r0)|exact w0|exact hred|apply whnf_tProd]. }
  subst t'.
  destruct (conv_whnf_tProd_inv c)
    as [[e|(na1 & A1 & D1 & t1 & t2 & e & _)]|hirr].
  - subst u'. exists na0, A0, D0. exact (red_typed_whred r1).
  - subst u'. exists na1, A1, D1. exact (red_typed_whred r1).
  - exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

Lemma chain_prod_shape {Γ X Z} (ch : Chain Σ Γ X Z) :
  wf_local Σ Γ ->
  forall (na0 : aname) A0 D0, whred (Σ := Σ) Γ X (tProd na0 A0 D0) ->
  ∑ (na1 : aname) A1 D1, whred (Σ := Σ) Γ Z (tProd na1 A1 D1).
Proof using wfΣ hO8Ty hSort hRelExcl.
  induction ch as [X|X Y Z [s1 stc] ch ih]; intros wfG na0 A0 D0 hred.
  - exists na0, A0, D0. exact hred.
  - destruct (step_prod_shape wfG hred stc) as (na1 & A1 & D1 & hred1).
    exact (ih wfG na1 A1 D1 hred1).
Qed.

(* ========================================================================== *)
(** * The telescope, weak head reduced                                        *)
(*                                                                            *)
(*  [it_mkProd_or_LetIn Δ C] zeta-reduces its OUTER lets, and then either hits *)
(*  an assumption, and is a [tProd], or runs out of binders, and is [C] with   *)
(*  those lets substituted.  Which of the two is decided by                    *)
(*  [context_assumptions Δ], which [subst_context] preserves, so the two cases *)
(*  are two inductions on the length of Δ and not one case analysis.           *)
(* ========================================================================== *)

Lemma telescope_ind_whred_nil {Γ} Δ {ind u l} :
  context_assumptions Δ = 0 ->
  ∑ l', whred (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
          (mkApps (tInd ind u) l') × (#|l'| = #|l|).
Proof using Type.
  induction Δ using PCUICInduction.ctx_length_rev_ind in l |- *; intro hass.
  - exists l. split; [apply whred_refl|reflexivity].
  - rename Γ0 into Δ0. rename X into IH.
    rewrite it_mkProd_or_LetIn_app /= /mkProd_or_LetIn /=.
    destruct d as [na [b|] ty]; cbn in hass.
    + (* a definition: zeta, and the telescope under it is one shorter *)
      cbn. rewrite context_assumptions_app /= Nat.add_0_r in hass.
      destruct (IH (subst_context [b] 0 Δ0)
                  ltac:(now rewrite subst_context_length)
                  (map (subst [b] #|Δ0|) l)
                  ltac:(now rewrite context_assumptions_subst_context))
        as [l' [hred elen]].
      exists l'. split; [|now rewrite elen length_map].
      eapply whred_step; [apply wh_zeta|].
      rewrite /subst1 subst_it_mkProd_or_LetIn subst_mkApps /= Nat.add_0_r.
      exact hred.
    + (* an assumption: [context_assumptions] is not 0 *)
      exfalso. rewrite context_assumptions_app /= in hass. lia.
Qed.

Lemma telescope_ind_whred_prod {Γ} Δ {C} :
  context_assumptions Δ <> 0 ->
  ∑ (na : aname) A B,
    whred (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) (tProd na A B).
Proof using Type.
  induction Δ using PCUICInduction.ctx_length_rev_ind in C |- *; intro hass.
  - cbn in hass. lia.
  - rename Γ0 into Δ0. rename X into IH.
    rewrite it_mkProd_or_LetIn_app /= /mkProd_or_LetIn /=.
    destruct d as [na [b|] ty]; cbn in hass.
    + (* a definition: zeta, and the assumptions are unchanged *)
      cbn. rewrite context_assumptions_app /= Nat.add_0_r in hass.
      destruct (IH (subst_context [b] 0 Δ0)
                  ltac:(now rewrite subst_context_length)
                  (subst [b] #|Δ0| C)
                  ltac:(now rewrite context_assumptions_subst_context))
        as (na1 & A1 & B1 & hred).
      exists na1, A1, B1.
      eapply whred_step; [apply wh_zeta|].
      rewrite /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r. exact hred.
    + (* an assumption: the telescope IS a product *)
      cbn. exists na, ty, (it_mkProd_or_LetIn Δ0 C). apply whred_refl.
Qed.

(** [PCUICConstructSpine.ind_telescope_chain_ind], the inductive analogue of
    [telescope_chain_app] and what (G2a) waits on.  Its three conclusions are
    the two whnf computations above and the two propagations: a telescope with
    an assumption left reduces to a PRODUCT, which no chain can carry to an
    applied inductive, so the assumptions are exhausted; and with none left it
    reduces to the codomain, whose head and spine length the chain preserves. *)
Theorem ind_telescope_chain_ind_of : @ind_telescope_chain_ind cf Σ.
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros Γ Δ ind u l ind' u' l' ch.
  assert (hass : context_assumptions Δ = 0).
  { destruct (Nat.eq_dec (context_assumptions Δ) 0) as [e|ne]; [exact e|].
    exfalso.
    destruct (telescope_ind_whred_prod (Γ := Γ) Δ
                (C := mkApps (tInd ind u) l) ne) as (na0 & A0 & D0 & hredP).
    assert (hP : ∑ (na1 : aname) A1 D1,
                   whred (Σ := Σ) Γ (mkApps (tInd ind' u') l') (tProd na1 A1 D1)).
    { depelim ch.
      - rewrite H. exists na0, A0, D0. exact hredP.
      - destruct c as [s1 stc].
        pose proof (hX := fst (cumulSpec0_typing Σ wfΣ gaps Γ Cumul _ Y
                                 (tSort s1) stc)).
        exact (chain_prod_shape (chain_cons (s1; stc) ch) (typing_wf_local hX)
                 na0 A0 D0 hredP). }
    destruct hP as (na1 & A1 & D1 & hredP').
    assert (e : tProd na1 A1 D1 = mkApps (tInd ind' u') l').
    { eapply whnf_unique;
        [exact hredP'|apply whnf_tProd|apply whred_refl|apply whnf_tInd]. }
    symmetry in e. now apply mkApps_tProd_inv in e as [_ [=]]. }
  destruct (telescope_ind_whred_nil (Γ := Γ) Δ (ind := ind) (u := u) (l := l) hass)
    as [l0 [hred0 elen0]].
  assert (hI : ∑ univ2 args2,
                 whred (Σ := Σ) Γ (mkApps (tInd ind' u') l')
                   (mkApps (tInd ind univ2) args2) × #|l0| = #|args2|).
  { depelim ch.
    - rewrite H. exists u, l0. split; [exact hred0|reflexivity].
    - destruct c as [s1 stc].
      pose proof (hX := fst (cumulSpec0_typing Σ wfΣ gaps Γ Cumul _ Y
                               (tSort s1) stc)).
      destruct (chain_ind_gen (chain_cons (s1; stc) ch) (typing_wf_local hX)
                  ind u l0 hred0) as (univ2 & args2 & hredZ & _ & hent).
      exists univ2, args2. split; [exact hredZ|exact (All2_length hent)]. }
  destruct hI as (univ2 & args2 & hredI & elen).
  assert (e : mkApps (tInd ind univ2) args2 = mkApps (tInd ind' u') l').
  { eapply whnf_unique;
      [exact hredI|apply whnf_tInd|apply whred_refl|apply whnf_tInd]. }
  destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
  noconf hhd.
  split; [exact hass|]. split; [reflexivity|].
  now rewrite -elen0 elen htl.
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(** The same at the telescope, with the ENTRIES.  The spine the chain relates
    to [l'] is not [l] but [l] with the telescope's lets substituted into it,
    which is what the zeta reduction produces and what a consumer that has
    replayed the telescope has in hand; [l0] is exposed for that reason. *)
Theorem ind_telescope_chain_ind_entries :
  forall (Γ Δ : context) (ind : inductive) (u : Instance.t) (l : list term)
         (ind' : inductive) (u' : Instance.t) (l' : list term),
    Chain Σ Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
              (mkApps (tInd ind' u') l') ->
    (context_assumptions Δ = 0) × (ind = ind')
    × ∑ l0,
        whred (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
          (mkApps (tInd ind u) l0)
        × (#|l0| = #|l|)
        × cmp_universe_instance (compare_universe Σ Conv) u u'
        × All2 (TChain Γ) l0 l'.
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros Γ Δ ind u l ind' u' l' ch.
  destruct (ind_telescope_chain_ind_of Γ Δ ind u l ind' u' l' ch)
    as (hass & eind & _).
  destruct (telescope_ind_whred_nil (Γ := Γ) Δ (ind := ind) (u := u) (l := l) hass)
    as [l0 [hred0 elen0]].
  split; [exact hass|]. split; [exact eind|].
  exists l0. split; [exact hred0|]. split; [exact elen0|].
  depelim ch.
  - (* the empty chain: the telescope IS the applied inductive *)
    rewrite <- H in hred0.
    assert (e : mkApps (tInd ind u) l0 = mkApps (tInd ind' u') l').
    { eapply whnf_unique;
        [exact hred0|apply whnf_tInd|apply whred_refl|apply whnf_tInd]. }
    destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
    noconf hhd. subst l'.
    split; [reflexivity|]. apply All2_refl. intro. apply tchain_nil.
  - destruct c as [s1 stc].
    pose proof (hX := fst (cumulSpec0_typing Σ wfΣ gaps Γ Cumul _ Y (tSort s1) stc)).
    destruct (chain_ind_gen (chain_cons (s1; stc) ch) (typing_wf_local hX)
                ind u l0 hred0) as (univ2 & args2 & hredZ & hui & hent).
    assert (e : mkApps (tInd ind univ2) args2 = mkApps (tInd ind' u') l').
    { eapply whnf_unique;
        [exact hredZ|apply whnf_tInd|apply whred_refl|apply whnf_tInd]. }
    destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
    noconf hhd. subst args2.
    split; [exact hui|exact hent].
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(* ========================================================================== *)
(** * What is left                                                            *)
(*                                                                            *)
(*  Two of the three facts PCUICTelescopeChain.v reduces [telescope_chain_app] *)
(*  to are proved above, so the whole of validity's residue now sits behind    *)
(*  [letin_sort_inv] and the hypotheses of this section.  The two theorems     *)
(*  below say exactly that, so that the remaining debt is visible in one type. *)
(*                                                                            *)
(*  PCUICInjectivity.v now proves [telescope_chain_app] outright, over the     *)
(*  injectivity of the type constructors (Property 1 of Meven                  *)
(*  Lennon-Bertrand, FSCD 2025), and its route uses neither of the two facts   *)
(*  above, nor [letin_sort_inv], nor (O8), nor (O3).  It proves the two facts  *)
(*  above as well.  So what this section establishes is no longer the only     *)
(*  route to validity's residue, and the debt the two theorems below make      *)
(*  visible is no longer the whole of it.                                      *)
(* ========================================================================== *)

Theorem telescope_chain_app_of_letin (hLet : @letin_sort_inv cf Σ) :
  telescope_chain_app Σ.
Proof using All.
  exact (telescope_chain_app_of gaps chain_rigid_not_tProd_of
           chain_tProd_inj_of hLet).
Qed.

(** [PCUICValidityProj.IndParamsStatement], validity's residue, from
    [letin_sort_inv] and this section's hypotheses.  Through
    [PCUICValidityFull.validity_proj_of_ind_params] this is also (G5), through
    Conversion/PCUICAlgoConvSym.v it is [cd_eta_record]'s parameter subslet,
    and through PCUICConstructSpine.v it is (G2a). *)
Theorem ind_params_of_letin (hLet : @letin_sort_inv cf Σ) :
  @IndParamsStatement cf Σ.
Proof using All.
  exact (ind_params_of_conversion_facts gaps chain_rigid_not_tProd_of
           chain_tProd_inj_of hLet).
Qed.

(* ========================================================================== *)
(** * From a [conv_spine] to a [conv_subslet]                                 *)
(*                                                                            *)
(*  One step of a chain hands back a [conv_spine] over the inductive's         *)
(*  declared type, and a [conv_spine]'s entries are compared at exactly the    *)
(*  types a [conv_subslet] prescribes: the successive domains of the           *)
(*  telescope, under the entries already consumed.  So the two are the same    *)
(*  data, and this section converts one into the other.                        *)
(*                                                                            *)
(*  There is ONE thing to repair.  A [conv_spine] types its PRIMED entries at  *)
(*  the UNPRIMED types: its recursion substitutes the LEFT entry, so the       *)
(*  primed side never gets a type of its own, while [conv_subslet] asks for    *)
(*  [a' : subst0 s' T].  Each primed entry is therefore retyped by             *)
(*  [type_Cumul] along [typing_subst_congr_list] on the declaration's type,    *)
(*  with the [conv_subslet] built so far as the induction's invariant.  That   *)
(*  is the same move [conv_subst_Up'] makes under a binder, and it is why the  *)
(*  accumulator is carried rather than the telescope being peeled from the     *)
(*  inside.                                                                    *)
(*                                                                            *)
(*  [conv_spine] has no let-in step, so a telescope with a let can only be     *)
(*  walked by the EMPTY spine.  That case is not degenerate here: the lets     *)
(*  still have to be added to the [conv_subslet], and their entries are        *)
(*  related by the congruence on the let's BODY.                               *)
(* ========================================================================== *)

(** Splitting a substitution of a context, the context analogue of
    [subst_app_simpl].  Upstream it is [PCUICSpine.subst_app_context_gen],
    and that file is not on this branch. *)
Lemma subst_app_context_gen s s' k Ξ :
  subst_context (s ++ s') k Ξ = subst_context s k (subst_context s' (k + #|s|) Ξ).
Proof using Type.
  induction Ξ as [|d Ξ ih] in k |- *; [reflexivity|].
  rewrite !subst_context_snoc ih /=.
  f_equal. rewrite /subst_decl /map_decl /=. len.
  f_equal.
  - destruct (decl_body d) => //=. f_equal.
    rewrite subst_app_simpl. lia_f_equal.
  - rewrite subst_app_simpl. lia_f_equal.
Qed.

Lemma assumption_context_snoc_ass {Ξ : context} {na : aname} {T} :
  assumption_context (Ξ ++ [vass na T]) -> assumption_context Ξ.
Proof using Type.
  induction Ξ as [|d Ξ ih]; cbn; intro h; [constructor|].
  depelim h. constructor. now apply ih.
Qed.

Lemma assumption_context_snoc_def {Ξ : context} {na : aname} {b T} :
  assumption_context (Ξ ++ [vdef na b T]) -> False.
Proof using Type.
  induction Ξ as [|d Ξ ih]; cbn; intro h; [depelim h|].
  depelim h. now apply ih.
Qed.

Lemma conv_spine_conv_subslet_gen {Γ} (Ξ : context) :
  wf_local Σ Γ ->
  forall Δ0 s2 s2', conv_subslet (Σ := Σ) Γ s2 s2' Δ0 ->
  wf_local Σ (Γ ,,, Δ0 ,,, Ξ) -> assumption_context Ξ ->
  forall C args args' T,
    #|args| = context_assumptions Ξ ->
    conv_spine (fun Δ t v A => @cumulSpec0 cf typing Σ Δ Conv t v A) (typing Σ) Γ
      (it_mkProd_or_LetIn (subst_context s2 0 Ξ) C) args args' T ->
    conv_subslet (Σ := Σ) Γ (List.rev args ++ s2) (List.rev args' ++ s2')
      (Δ0 ,,, Ξ).
Proof using wfΣ gaps.
  induction Ξ using ctx_length_rev_ind;
    intros wfΓ Δ0 s2 s2' acc wfΞ hass C args args' T hlen sp.
  - cbn in hlen. destruct args as [|a args]; [|discriminate hlen].
    depelim sp. cbn. exact acc.
  - rename Γ0 into Ξ. rename X into IH.
    assert (ewf : Γ ,,, Δ0 ,,, (Ξ ++ [d]) = Γ ,,, (Δ0 ,, d) ,,, Ξ)
      by (rewrite /app_context -!app_assoc //).
    assert (ectx : Δ0 ,,, (Ξ ++ [d]) = (Δ0 ,, d) ,,, Ξ)
      by (rewrite /app_context -app_assoc //).
    rewrite ewf in wfΞ. rewrite ectx.
    destruct (All_local_env_app_inv wfΞ) as [wfd _].
    destruct (All_local_env_tip wfd) as [wfΔ0 hjd].
    rewrite (subst_context_app' s2 0 [d] Ξ) in sp.
    rewrite it_mkProd_or_LetIn_app in sp.
    rewrite context_assumptions_app in hlen.
    destruct d as [na [b|] A]; cbn in sp, hlen, hjd |- *.
    + exfalso. exact (assumption_context_snoc_def hass).
    + destruct hjd as (_ & sA & hA & _). cbn in hA.
      destruct args as [|a args]; [cbn in hlen; lia|].
      cbn in hlen. depelim sp.
      rename c into hconv.
      assert (hsub : subslet Σ Γ s2 Δ0) by exact (conv_subslet_left acc).
      assert (hsub' : subslet Σ Γ s2' Δ0) by exact (conv_subslet_right acc).
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv a a' (subst0 s2 A) hconv)
        as [hal har0].
      assert (hAl : Σ ;;; Γ |- subst0 s2 A : tSort sA)
        by exact (substitution (Δ := []) hsub hA).
      assert (hAr : Σ ;;; Γ |- subst0 s2' A : tSort sA)
        by exact (substitution (Δ := []) hsub' hA).
      assert (hcA : @cumulSpec0 cf typing Σ Γ Conv (subst0 s2 A) (subst0 s2' A)
                      (tSort sA))
        by exact (typing_subst_congr_list wfΓ acc hA).
      assert (hcA' : @cumulSpec0 cf typing Σ Γ Cumul (subst0 s2 A) (subst0 s2' A)
                       (tSort sA)).
      { eapply cumul_Sym. eapply cumul_Sym. exact hcA. }
      assert (har : Σ ;;; Γ |- a' : subst0 s2' A)
        by exact (type_Cumul Σ Γ a' (subst0 s2 A) (subst0 s2' A) sA har0 hAr hcA').
      pose proof (acc' := conv_subslet_ass Γ Δ0 s2 s2' na A a a' acc hal har hconv).
      rewrite /subst1 subst_it_mkProd_or_LetIn in sp.
      rewrite -(subst_app_context_gen [a] s2 0 Ξ) in sp.
      cbn [List.app] in sp.
      cbn [List.rev]. rewrite -!app_assoc. cbn [List.app].
      exact (IH Ξ ltac:(len; lia) wfΓ (Δ0 ,, vass na A) _ _ acc' wfΞ
               (assumption_context_snoc_ass hass) _ args _ _
               ltac:(cbn; lia) sp).
Qed.

(** The form a consumer uses: a spine walked against a closed telescope. *)
Corollary conv_spine_conv_subslet {Γ} (Ξ : context) {C args args' T} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ) -> assumption_context Ξ ->
  #|args| = context_assumptions Ξ ->
  conv_spine (fun Δ t v A => @cumulSpec0 cf typing Σ Δ Conv t v A) (typing Σ) Γ
    (it_mkProd_or_LetIn Ξ C) args args' T ->
  conv_subslet (Σ := Σ) Γ (List.rev args) (List.rev args') Ξ.
Proof using wfΣ gaps.
  intros wfΓ wfΞ hass hlen sp.
  pose proof (h := conv_spine_conv_subslet_gen Ξ wfΓ [] [] [] (conv_subslet_nil Γ)
                     wfΞ hass C args args' T hlen
                     ltac:(now rewrite subst0_context)).
  rewrite !app_nil_r in h. rewrite /app_context app_nil_r in h. exact h.
Qed.

(* ========================================================================== *)
(** * The declared telescope at two universe instances                        *)
(*                                                                            *)
(*  What [Typing/PCUICSubstCongr.conv_subslet_conv_ctx] takes is a            *)
(*  [conv_ctx_rel]: per declaration, the two types converted AND both typed.  *)
(*  For the case the chain needs, the two contexts are ONE declared telescope *)
(*  at two related universe instances, and the conversion is                  *)
(*  [typing_univ_instance_congr_decl].  Two adjustments are needed and that   *)
(*  is all: the congruence lands in the telescope alone, so it is weakened by *)
(*  the ambient context, and it gives a conversion but no typings, which      *)
(*  [cumulSpec0_typing] reads off it.                                        *)
(* ========================================================================== *)

Lemma cumulSpec0_weaken_ctx_gaps {Γ Ξ pb M N A} :
  wf_local Σ Γ -> wf_local Σ Ξ ->
  @cumulSpec0 cf typing Σ Ξ pb M N A ->
  @cumulSpec0 cf typing Σ (Γ ,,, Ξ) pb M N A.
Proof using wfΣ gaps.
  intros wfΓ wfΞ h.
  destruct (cumulSpec0_typing Σ wfΣ gaps Ξ pb M N A h) as [hM hN].
  exact (cumulSpec0_weaken_ctx wfΓ wfΞ (subject_closed hM) (subject_closed hN)
           (type_closed hM) h).
Qed.

(** The conversion, its two typings, and the weakening, for one term of the
    declared telescope. *)
Lemma conv_typed2_ui {Γ Ξ0 t A c decl u0 u1} :
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ;;; Ξ0 |- t : A ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u0 ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u1 ->
  cmp_universe_instance (compare_universe (global_ext_constraints Σ) Conv) u0 u1 ->
  wf_local Σ Γ -> wf_local Σ (Ξ0@[u0]) ->
  conv_typed2 (Σ := Σ) (Γ ,,, Ξ0@[u0]) Conv t@[u0] t@[u1] A@[u0].
Proof using wfΣ gaps.
  intros look ht cu0 cu1 hcmp wfΓ wfΞ.
  pose proof (hc := typing_univ_instance_congr_decl Σ Ξ0 t A c decl u0 u1
                      wfΣ look ht cu0 cu1 hcmp).
  pose proof (hw := cumulSpec0_weaken_ctx_gaps wfΓ wfΞ hc).
  destruct (cumulSpec0_typing Σ wfΣ gaps _ Conv _ _ _ hw) as [h0 h1].
  exact ((hw, h0), h1).
Qed.

Theorem conv_ctx_rel_subst_instance {Γ} (Ξ : context) {c decl u0 u1} :
  lookup_env Σ.1 c = Some decl ->
  wf_local (Σ.1, universes_decl_of_decl decl) Ξ ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u0 ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u1 ->
  cmp_universe_instance (compare_universe (global_ext_constraints Σ) Conv) u0 u1 ->
  wf_local Σ Γ ->
  conv_ctx_rel (Σ := Σ) Γ (Ξ@[u0]) (Ξ@[u1]).
Proof using wfΣ gaps.
  intros look wfΞ cu0 cu1 hcmp wfΓ.
  induction wfΞ as [|Ξ0 na T wfΞ ih hj|Ξ0 na b T wfΞ ih hj]; [constructor| |].
  - assert (wf0 : wf_local Σ (Ξ0@[u0]))
      by exact (wf_local_subst_instance_decl Σ Ξ0 c decl u0 wfΣ look wfΞ cu0).
    destruct hj as (_ & sT & hT & _). cbn in hT.
    cbn [subst_instance subst_instance_context map_context map map_decl] in *.
    constructor; [exact ih|].
    eapply all_decls_alpha_vass; [reflexivity|].
    exact (conv_typed2_ui (A := tSort sT) look hT cu0 cu1 hcmp wfΓ wf0).
  - assert (wf0 : wf_local Σ (Ξ0@[u0]))
      by exact (wf_local_subst_instance_decl Σ Ξ0 c decl u0 wfΣ look wfΞ cu0).
    destruct hj as (hb & sT & hT & _). cbn in hb, hT.
    cbn [subst_instance subst_instance_context map_context map map_decl] in *.
    constructor; [exact ih|].
    eapply all_decls_alpha_vdef; [reflexivity| |].
    + exact (conv_typed2_ui (A := T) look hb cu0 cu1 hcmp wfΓ wf0).
    + exact (conv_typed2_ui (A := tSort sT) look hT cu0 cu1 hcmp wfΓ wf0).
Qed.

(** Instances preserve assumption contexts; [subst_instance] on a context is a
    [map] and [map_decl] keeps the body's shape. *)
Lemma assumption_context_subst_instance u (Ξ : context) :
  assumption_context Ξ -> assumption_context Ξ@[u].
Proof using Type.
  induction 1 as [|na t Ξ0 h ih]; [constructor|]. cbn. now constructor.
Qed.

(** The composition the chain performs, in one statement: two consecutive
    steps, over the SAME declared telescope at two related instances, compose
    into one relation over the first. *)
Theorem conv_subslet_trans_ui {Γ} (Ξ : context) {c decl u0 u1 s0 s1 s2} :
  lookup_env Σ.1 c = Some decl ->
  wf_local (Σ.1, universes_decl_of_decl decl) Ξ ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u0 ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u1 ->
  cmp_universe_instance (compare_universe (global_ext_constraints Σ) Conv) u0 u1 ->
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ@[u0]) ->
  assumption_context Ξ ->
  conv_subslet (Σ := Σ) Γ s0 s1 (Ξ@[u0]) ->
  conv_subslet (Σ := Σ) Γ s1 s2 (Ξ@[u1]) ->
  conv_subslet (Σ := Σ) Γ s0 s2 (Ξ@[u0]).
Proof using wfΣ gaps.
  intros look wfΞ cu0 cu1 hcmp wfΓ wf0 hass h01 h12.
  eapply conv_subslet_trans; [exact wfΓ|exact wf0|exact h01|].
  eapply conv_subslet_conv_ctx;
    [exact wfΓ|exact wf0|exact (assumption_context_subst_instance u0 Ξ hass)
    |exact (conv_ctx_rel_subst_instance Ξ look wfΞ cu0 cu1 hcmp wfΓ)
    |exact h12].
Qed.

(* ========================================================================== *)
(** * [chain_ind_gen], with the entries as a [conv_subslet]                   *)
(*                                                                            *)
(*  The assembly.  One step of the chain gives a [conv_spine] over the        *)
(*  inductive's declared type ([step_ind_spine], which is [step_ind] with the *)
(*  spine kept instead of collapsed to a [TChain]); a [conv_spine] gives a    *)
(*  [conv_subslet] ([conv_spine_conv_subslet]); and two consecutive           *)
(*  [conv_subslet]s over the telescope at two instances compose               *)
(*  ([conv_subslet_trans_ui]).  The induction over the chain is then only     *)
(*  bookkeeping, and the degenerate step, where the whnf does not move, is    *)
(*  the reason the conclusion is a disjunction rather than a bare relation:   *)
(*  a chain of length zero relates a spine to ITSELF, and nothing in the      *)
(*  hypotheses types that spine, so the reflexive [conv_subslet] is not       *)
(*  available.  A caller that has it collapses the disjunction at once.       *)
(* ========================================================================== *)

Lemma step_ind_spine {Γ X Y i univ args s1} :
  wf_local Σ Γ ->
  whred (Σ := Σ) Γ X (mkApps (tInd i univ) args) ->
  @cumulSpec0 cf typing Σ Γ Cumul X Y (tSort s1) ->
  ∑ univ' args',
    whred (Σ := Σ) Γ Y (mkApps (tInd i univ') args')
    × cmp_universe_instance (compare_universe Σ Conv) univ univ'
    × (((univ' = univ) × (args' = args))
       + (∑ mdecl idecl s,
            declared_inductive Σ i mdecl idecl
            × consistent_instance_ext Σ (ind_universes mdecl) univ
            × consistent_instance_ext Σ (ind_universes mdecl) univ'
            × conv_spine (fun Δ t v A => @cumulSpec0 cf typing Σ Δ Conv t v A)
                (typing Σ) Γ (idecl.(ind_type)@[univ]) args args' (tSort s))).
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros wfG hred hst.
  pose proof (halgo := hO8Ty Γ Cumul X Y s1 wfG hst). depelim halgo.
  apply red_typed_tSort in r as ->.
  assert (et' : t' = mkApps (tInd i univ) args).
  { eapply whnf_unique;
      [exact (red_typed_whred r0)|exact w0|exact hred|apply whnf_tInd]. }
  subst t'.
  destruct (conv_whnf_mkApps_tInd_inv c)
    as [[e|(univ' & args' & mdecl & idecl & sp & e & hdecl & hcu & hcu' & hui & hsp)]
       |hirr].
  - subst u'. exists univ, args. split; [exact (red_typed_whred r1)|].
    split; [reflexivity|]. left. now split.
  - subst u'. exists univ', args'. split; [exact (red_typed_whred r1)|].
    split; [exact hui|]. right. exists mdecl, idecl, sp.
    split; [exact hdecl|]. split; [exact hcu|]. split; [exact hcu'|].
    exact (conv_spine_impl hsp (fun Δ t v A h => hO3 Δ Conv t v A h)).
  - exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s1 hirr).
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

Theorem chain_ind_subslet {Γ X Z} (ch : Chain Σ Γ X Z) {i mdecl idecl} :
  declared_inductive Σ i mdecl idecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  forall univ args,
    #|args| = context_assumptions (ind_params mdecl ,,, ind_indices idecl) ->
    whred (Σ := Σ) Γ X (mkApps (tInd i univ) args) ->
  ∑ univ' args',
    whred (Σ := Σ) Γ Z (mkApps (tInd i univ') args')
    × cmp_universe_instance (compare_universe Σ Conv) univ univ'
    × (((univ' = univ) × (args' = args))
       + (consistent_instance_ext Σ (ind_universes mdecl) univ
          × consistent_instance_ext Σ (ind_universes mdecl) univ'
          × conv_subslet (Σ := Σ) Γ (List.rev args) (List.rev args')
              ((ind_params mdecl ,,, ind_indices idecl)@[univ]))).
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros isdecl wfΞ hass wfΓ.
  set (Ξ := ind_params mdecl ,,, ind_indices idecl) in *.
  assert (look : lookup_env Σ.1 (inductive_mind i)
                 = Some (InductiveDecl mdecl)).
  { pose proof (h := isdecl.p1).
    unshelve eapply declared_minductive_to_gen in h; tea. }
  induction ch as [X|X Y Z [s1 stc] ch ih]; intros univ args hlen hred.
  - exists univ, args. split; [exact hred|]. split; [reflexivity|]. left. now split.
  - destruct (step_ind_spine wfΓ hred stc)
      as (univ1 & args1 & hred1 & hui1 & [[-> ->]|(mdecl1 & idecl1 & sc & hdecl1 & hcu & hcu1 & hsp)]).
    + exact (ih univ args hlen hred1).
    + unshelve epose proof (dg := declared_inductive_to_gen isdecl); eauto.
      unshelve epose proof (dg1 := declared_inductive_to_gen hdecl1); eauto.
      destruct (declared_inductive_inj dg dg1) as [emd eid].
      subst mdecl1 idecl1.
      (* the step, as a relation between the two spines *)
      assert (wf0 : wf_local Σ (Ξ@[univ]))
        by exact (wf_local_subst_instance_decl Σ Ξ (inductive_mind i)
                    (InductiveDecl mdecl) univ wfΣ look wfΞ hcu).
      assert (wf1 : wf_local Σ (Ξ@[univ1]))
        by exact (wf_local_subst_instance_decl Σ Ξ (inductive_mind i)
                    (InductiveDecl mdecl) univ1 wfΣ look wfΞ hcu1).
      assert (hassi : forall u, assumption_context Ξ@[u])
        by (intro u; exact (assumption_context_subst_instance u Ξ hass)).
      assert (hlen0 : #|args| = context_assumptions Ξ@[univ])
        by (rewrite context_assumptions_subst_instance; exact hlen).
      pose proof (ear := ind_type_arity (u := univ) isdecl).
      rewrite ear in hsp.
      pose proof (hstep := conv_spine_conv_subslet Ξ@[univ]
                             wfΓ (wf_local_weaken wfΓ wf0) (hassi univ) hlen0 hsp).
      assert (hlen1 : #|args1| = context_assumptions Ξ)
        by (rewrite -(conv_spine_length hsp); exact hlen).
      destruct (ih univ1 args1 hlen1 hred1)
        as (univ2 & args2 & hredZ & hui2 & [[-> ->]|(hcu1' & hcu2 & hrest)]).
      * exists univ1, args1. split; [exact hredZ|]. split; [exact hui1|].
        right. split; [exact hcu|]. split; [exact hcu1|]. exact hstep.
      * exists univ2, args2. split; [exact hredZ|].
        split; [etransitivity; [exact hui1|exact hui2]|].
        right. split; [exact hcu|]. split; [exact hcu2|].
        exact (conv_subslet_trans_ui Ξ look wfΞ hcu hcu1 hui1 wfΓ
                 (wf_local_weaken wfΓ wf0) hass hstep hrest).
Qed.

(** Injectivity of an applied inductive along a chain, with the entries as a
    [conv_subslet] instead of an [All2 (TChain Γ)].  This is
    [chain_tInd_inj_of] at the strength its consumers want. *)
Theorem chain_tInd_inj_subslet {Γ i univ args i' univ' args' mdecl idecl} :
  declared_inductive Σ i mdecl idecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  #|args| = context_assumptions (ind_params mdecl ,,, ind_indices idecl) ->
  Chain Σ Γ (mkApps (tInd i univ) args) (mkApps (tInd i' univ') args') ->
  (i = i')
  × cmp_universe_instance (compare_universe Σ Conv) univ univ'
  × (((univ' = univ) × (args' = args))
     + (consistent_instance_ext Σ (ind_universes mdecl) univ
        × consistent_instance_ext Σ (ind_universes mdecl) univ'
        × conv_subslet (Σ := Σ) Γ (List.rev args) (List.rev args')
            ((ind_params mdecl ,,, ind_indices idecl)@[univ]))).
Proof using wfΣ gaps hO8Ty hO3 hSort hRelExcl.
  intros isdecl wfΞ hass wfΓ hlen ch.
  destruct (chain_ind_subslet ch isdecl wfΞ hass wfΓ univ args hlen
              (whred_refl Γ _))
    as (univ2 & args2 & hredZ & hui & hres).
  assert (e : mkApps (tInd i univ2) args2 = mkApps (tInd i' univ') args').
  { eapply whnf_unique;
      [exact hredZ|apply whnf_tInd|apply whred_refl|apply whnf_tInd]. }
  destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
  noconf hhd. subst args2.
  split; [reflexivity|]. split; [exact hui|exact hres].
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(* ========================================================================== *)
(** * The constructor spine, with its conclusion related to the ambient one   *)
(*                                                                            *)
(*  [PCUICConstructSpine.construct_ind_ind_eq] builds the conversion CHAIN     *)
(*  from the constructor's residual conclusion to the type the derivation      *)
(*  ends at, and then throws it away on the injectivity hypothesis.  Here it   *)
(*  is kept: the residual telescope has no assumptions, so it zeta-reduces to  *)
(*  an applied inductive ([telescope_ind_whred_nil]), and [chain_ind_subslet]  *)
(*  turns the chain into a relation between that spine and the ambient one.    *)
(*  [conv_subslet_skipn] then splits off the PARAMETER half, which is the      *)
(*  half [branch_spine_subst_stmt] wants.                                      *)
(* ========================================================================== *)

Lemma ctx_inst_length {P Γ args Δ} :
  ctx_inst P Γ args Δ -> #|args| = context_assumptions Δ.
Proof using Type.
  induction 1; cbn; [reflexivity| |];
    rewrite IHX context_assumptions_subst_telescope //.
Qed.

(** A constructor has as many indices as its inductive, read off [on_cindices]. *)
Lemma cstr_indices_length {ind k mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  #|cstr_indices cdecl| = context_assumptions (ind_indices idecl).
Proof using wfΣ.
  intro declc.
  destruct (on_declared_constructor declc) as [[oni oib] [cunivs [_ onc]]].
  pose proof (h := ctx_inst_length onc.(on_cindices)).
  rewrite context_assumptions_rev context_assumptions_lift_context in h.
  exact h.
Qed.

Theorem construct_ind_spine_conv (hsp : telescope_chain_app Σ)
    {Γ ind k u args ind' u' args' mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args : mkApps (tInd ind' u') args' ->
  (ind = ind')
  × consistent_instance_ext Σ (ind_universes mdecl) u
  × ∑ Δ l s,
      (type_of_constructor mdecl cdecl (ind, k) u
         = it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
      × (∑ T0, arity_spine (Σ := Σ) Γ
                 (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)) args T0)
      × context_subst Δ args s
      × subslet Σ Γ s Δ
      × (Δ = subst_context (inds (inductive_mind ind) u (ind_bodies mdecl)) 0
               (subst_instance u (ind_params mdecl ,,, cstr_args cdecl)))
      × (#|l| = context_assumptions (ind_params mdecl ,,, ind_indices idecl))
      × (firstn (ind_npars mdecl) (map (subst0 s) l)
         = firstn (ind_npars mdecl) args)
      × (skipn (ind_npars mdecl) (map (subst0 s) l)
         = map (fun t => subst0 (s ++ inds (inductive_mind ind) u
                                      (ind_bodies mdecl)) (subst_instance u t))
               (cstr_indices cdecl))
      × cmp_universe_instance (compare_universe Σ Conv) u u'
      × (((u' = u) × (args' = map (subst0 s) l))
         + (consistent_instance_ext Σ (ind_universes mdecl) u
            × consistent_instance_ext Σ (ind_universes mdecl) u'
            × conv_subslet (Σ := Σ) Γ (List.rev (map (subst0 s) l)) (List.rev args')
                ((ind_params mdecl ,,, ind_indices idecl)@[u])
            × conv_subslet (Σ := Σ) Γ
                (skipn #|ind_indices idecl| (List.rev (map (subst0 s) l)))
                (skipn #|ind_indices idecl| (List.rev args'))
                ((ind_params mdecl)@[u]))).
Proof using All.
  intros declc wfΞ hass wfΓ ht.
  pose proof (typing_construct_app_type ht ind k u args eq_refl) as hcat.
  destruct (construct_app_arity_spine hsp hcat)
    as (mdecl0 & idecl0 & cdecl0 & T0 & declc0 & cu & sp & ch).
  unshelve epose proof (dg := declared_constructor_to_gen declc); eauto.
  unshelve epose proof (dg0 := declared_constructor_to_gen declc0); eauto.
  destruct (declared_constructor_inj dg dg0) as (emd & eid & ecd).
  subst mdecl0 idecl0 cdecl0.
  destruct (type_of_constructor_shape (u := u) declc)
    as (Δ & l & heq & hassΔ & hlenl & hpars & heqΔ & hidx).
  rewrite heq in sp.
  (* the residual telescope is exhausted of assumptions *)
  pose proof (ch0 := ch).
  destruct (arity_spine_ind_concl Δ sp) as (Δ' & l' & e0 & hl' & hcount).
  rewrite e0 in ch.
  destruct (ind_telescope_chain_ind_of Γ Δ' ind u l' ind' u' args' ch)
    as (hΔ' & hindeq & _).
  assert (hlenargs : #|args| = context_assumptions Δ) by lia.
  (* the conclusion the spine arrives at, with the substitution it built *)
  destruct (arity_spine_whred_concl Δ hlenargs sp) as (s & hcs & hred0).
  destruct (on_declared_inductive declc.p1) as [oni _].
  assert (hlenl0 : #|l| = context_assumptions (ind_params mdecl ,,, ind_indices idecl)).
  { rewrite hlenl context_assumptions_app.
    rewrite -(onNpars oni) -(cstr_indices_length declc). lia. }
  split; [exact hindeq|]. split; [exact cu|].
  (* the telescope is a well formed context, so the spine substitutes into it *)
  assert (wfΔ : wf_local Σ (Γ ,,, Δ)).
  { rewrite heqΔ. exact (ctor_telescope_wf_local declc cu wfΓ). }
  pose proof (ci0 := arity_spine_ctx_inst Δ hlenargs sp).
  assert (hsub : subslet Σ Γ s Δ).
  { rewrite -(context_subst_fun (ctx_inst_context_subst ci0) hcs).
    exact (ctx_inst_subslet wfΔ ci0). }
  exists Δ, l, s. split; [exact heq|]. split; [exists T0; exact sp|].
  split; [exact hcs|].
  split; [exact hsub|]. split; [exact heqΔ|]. split; [exact hlenl0|].
  split; [exact (hpars args s hcs)|]. split; [exact (hidx args s hcs)|].
  assert (hlen0 : #|map (subst0 s) l|
                  = context_assumptions (ind_params mdecl ,,, ind_indices idecl))
    by (rewrite length_map; exact hlenl0).
  destruct (chain_ind_subslet ch0 declc.p1 wfΞ hass wfΓ u (map (subst0 s) l)
              hlen0 hred0)
    as (univ2 & args2 & hredZ & hui & hres).
  assert (e : mkApps (tInd ind univ2) args2 = mkApps (tInd ind' u') args').
  { eapply whnf_unique;
      [exact hredZ|apply whnf_tInd|apply whred_refl|apply whnf_tInd]. }
  destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
  noconf hhd. subst args2.
  split; [exact hui|].
  destruct hres as [[-> ->]|(hcu & hcu' & hrel)].
  - left. now split.
  - right. split; [exact hcu|]. split; [exact hcu'|]. split; [exact hrel|].
    rewrite subst_instance_app_ctx in hrel.
    relativize #|ind_indices idecl|;
      [exact (conv_subslet_skipn (ind_params mdecl)@[u] (ind_indices idecl)@[u] hrel)
      |now rewrite length_map].
  Unshelve. all: try exact hRelExcl; try exact wfΣ.
Qed.

(* ========================================================================== *)
(** * The branch context of a case                                            *)
(*                                                                            *)
(*  [branch_spine_subst_stmt] of PCUICIotaTyping.v asks for a [subslet] over   *)
(*  [case_branch_type ... .1], which is the declared branch context at the     *)
(*  CASE's parameters and instance.  What the constructor's own derivation     *)
(*  gives is the same context at the CONSTRUCTOR's parameters and instance,    *)
(*  and the two are related, not equal: section 152 of TO_REVIEW.md.  The      *)
(*  lemmas here identify the two contexts and relate them.                     *)
(* ========================================================================== *)

(** The constructor's ARGUMENT telescope at [u], once the [inds] substitution
    is performed, IS the declared branch context at [u].  This is the inner
    half of [PCUICConstructSpine.cstr_args_branch_context], before the
    parameters are substituted. *)
Lemma cstr_args_subst_instance {ind mdecl cdecl u} :
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  assumption_context (ind_params mdecl) ->
  subst_context (inds (inductive_mind ind) u (ind_bodies mdecl)) #|ind_params mdecl|
    (subst_instance u (cstr_args cdecl))
  = subst_instance u (cstr_branch_context ind mdecl cdecl).
Proof using Type.
  intros cu hass.
  rewrite /cstr_branch_context (expand_lets_ctx_assumption_context _ _ hass).
  rewrite subst_instance_subst_context subst_instance_inds.
  now rewrite (subst_instance_id_mdecl Σ u mdecl cu).
Qed.

(** The constructor's telescope, split at the parameters.  The parameters are
    closed, so the [inds] substitution is the identity on them. *)
Lemma ctor_telescope_split {ind mdecl cdecl u} :
  closed_ctx (ind_params mdecl) ->
  assumption_context (ind_params mdecl) ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  ctor_telescope ind mdecl cdecl u
  = (ind_params mdecl)@[u] ,,, (cstr_branch_context ind mdecl cdecl)@[u].
Proof using Type.
  intros hcl hass cu.
  rewrite /ctor_telescope PCUICUnivSubstitutionConv.subst_instance_app_ctx
          subst_context_app'.
  rewrite Nat.add_0_l length_map (cstr_args_subst_instance cu hass).
  f_equal. apply closed_ctx_subst.
  now rewrite closedn_subst_instance_context.
Qed.

(** The telescope at [u] is the telescope at the declaration's own instance,
    instantiated: both the [inds] substitution and the context carry the
    instance, and [subst_instance_id_mdecl] composes the two. *)
Lemma ctor_telescope_subst_instance {ind mdecl cdecl u} :
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  subst_instance u (ctor_telescope ind mdecl cdecl (uabs mdecl))
  = ctor_telescope ind mdecl cdecl u.
Proof using Type.
  intros cu. rewrite /ctor_telescope /uabs.
  rewrite subst_instance_subst_context subst_instance_inds
          subst_instance_two_context.
  now rewrite (subst_instance_id_mdecl Σ u mdecl cu).
Qed.

Lemma ctor_telescope_wf_local_abs {ind k mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ctor_telescope ind mdecl cdecl (uabs mdecl)).
Proof using wfΣ.
  intros declc.
  pose proof (cuabs := abstract_instance_consistent (inductive_mind ind) mdecl
                         declc.p1.p1).
  pose proof (h := ctor_telescope_wf_local (Σ := (Σ.1, ind_universes mdecl))
                     (Γ := []) declc cuabs localenv_nil).
  now rewrite app_context_nil_l in h.
Qed.

(** The telescope at two related instances is a context relation. *)
Lemma ctor_telescope_conv_ctx_rel {Γ ind k mdecl idecl cdecl u u'} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  wf_local Σ Γ ->
  conv_ctx_rel (Σ := Σ) Γ (ctor_telescope ind mdecl cdecl u)
                          (ctor_telescope ind mdecl cdecl u').
Proof using wfΣ gaps.
  intros declc cu cu' hcmp wfΓ.
  assert (look : lookup_env Σ.1 (inductive_mind ind) = Some (InductiveDecl mdecl)).
  { pose proof (h := declc.p1.p1).
    unshelve eapply declared_minductive_to_gen in h; tea. }
  rewrite -(ctor_telescope_subst_instance (cdecl := cdecl) cu)
          -(ctor_telescope_subst_instance (cdecl := cdecl) cu').
  exact (conv_ctx_rel_subst_instance _ look (ctor_telescope_wf_local_abs declc)
           cu cu' hcmp wfΓ).
Qed.

(** The relation, cut at the parameters: the parameters at the two instances,
    and the branch context at the two instances UNDER the parameters. *)
Lemma branch_ctx_rel_halves {Γ ind k mdecl idecl cdecl u u'} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  closed_ctx (ind_params mdecl) -> assumption_context (ind_params mdecl) ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  wf_local Σ Γ ->
  conv_ctx_rel (Σ := Σ) Γ ((ind_params mdecl)@[u]) ((ind_params mdecl)@[u'])
  × conv_ctx_rel (Σ := Σ) (Γ ,,, (ind_params mdecl)@[u])
      ((cstr_branch_context ind mdecl cdecl)@[u])
      ((cstr_branch_context ind mdecl cdecl)@[u']).
Proof using wfΣ gaps.
  intros declc hcl hass cu cu' hcmp wfΓ.
  pose proof (h := ctor_telescope_conv_ctx_rel declc cu cu' hcmp wfΓ).
  rewrite (ctor_telescope_split (cdecl := cdecl) hcl hass cu)
          (ctor_telescope_split (cdecl := cdecl) hcl hass cu') in h.
  assert (elen : #|(cstr_branch_context ind mdecl cdecl)@[u]|
                 = #|(cstr_branch_context ind mdecl cdecl)@[u']|) by now len.
  destruct (All2_fold_app_inv ((ind_params mdecl)@[u]) ((ind_params mdecl)@[u'])
              ((cstr_branch_context ind mdecl cdecl)@[u])
              ((cstr_branch_context ind mdecl cdecl)@[u'])
              elen h) as [hp hb].
  split; [exact hp|].
  eapply All2_fold_impl; [exact hb|].
  intros Ξ0r Ξ1r d0 d1 hd. rewrite -app_context_assoc. exact hd.
Qed.

(** Two small readings of [assumption_context]: a context with no definitions
    has as many assumptions as declarations, and a [context_subst] over one is
    just the reversed spine. *)
(** The spine of a constructor application substitutes into the branch context
    at the CASE's parameters and instance, and the two substitutions, the
    constructor's and the case's, are related.  This is the first component of
    [branch_spine_subst_stmt], with the standing let-free restriction on the
    declared telescope (section 141 of TO_REVIEW.md) taken as a hypothesis. *)
Theorem branch_ctx_conv_subslet2 (hsp : telescope_chain_app Σ)
    {Γ ind k u mdecl idecl cdecl args pars1 indices u'} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args
           : mkApps (tInd ind u') (pars1 ++ indices) ->
  #|pars1| = ind_npars mdecl ->
  #|indices| = #|ind_indices idecl| ->
  consistent_instance_ext Σ (ind_universes mdecl) u
  × consistent_instance_ext Σ (ind_universes mdecl) u'
  × cmp_universe_instance (compare_universe Σ Conv) u u'
  × conv_subslet (Σ := Σ) Γ (List.rev (firstn (ind_npars mdecl) args))
      (List.rev pars1) ((ind_params mdecl)@[u])
  × ∑ ss0,
    (context_assumptions
       (inst_case_context pars1 u' (cstr_branch_context ind mdecl cdecl))
     = #|skipn (ind_npars mdecl) args|)
    × conv_subslet2 (Σ := Σ) Γ ss0
      (mk_ctx_subst (inst_case_context pars1 u' (cstr_branch_context ind mdecl cdecl))
         (skipn (ind_npars mdecl) args))
      (inst_case_context (firstn (ind_npars mdecl) args) u
         (cstr_branch_context ind mdecl cdecl))
      (inst_case_context pars1 u' (cstr_branch_context ind mdecl cdecl))
    × conv_subslet2 (Σ := Σ) Γ
      (ss0 ++ List.rev (firstn (ind_npars mdecl) args))
      (mk_ctx_subst (inst_case_context pars1 u' (cstr_branch_context ind mdecl cdecl))
         (skipn (ind_npars mdecl) args) ++ List.rev pars1)
      (ctor_telescope ind mdecl cdecl u) (ctor_telescope ind mdecl cdecl u')
    × context_subst
        (inst_case_context (firstn (ind_npars mdecl) args) u
           (cstr_branch_context ind mdecl cdecl))
        (skipn (ind_npars mdecl) args) ss0
    × context_subst (ctor_telescope ind mdecl cdecl u) args
        (ss0 ++ List.rev (firstn (ind_npars mdecl) args)).
Proof using All.
  intros declc wfΞ hass wfΓ ht hlenp hleni.
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  destruct (on_declared_inductive declc.p1) as [oni oib].
  pose proof (hnp := onNpars oni).
  assert (hclp : closed_ctx (ind_params mdecl))
    by exact (closed_wf_local (Σ := (Σ.1, ind_universes mdecl)) wfΣ (onParams oni)).
  destruct (construct_ind_spine_conv hsp declc wfΞ hass wfΓ ht)
    as (_ & cu & Δ & l & ss & heq & _ & hcs & hsub & heqΔ & hlenl & hpars & hidx
        & hui & hres).
  (* the telescope, split at the parameters *)
  assert (heqΔ' : Δ = (ind_params mdecl)@[u]
                      ,,, (cstr_branch_context ind mdecl cdecl)@[u]).
  { rewrite heqΔ. exact (ctor_telescope_split hclp hassp cu). }
  clear heqΔ. subst Δ.
  set (Pu := (ind_params mdecl)@[u]) in *.
  set (Ξu := (cstr_branch_context ind mdecl cdecl)@[u]) in *.
  assert (hassPu : assumption_context Pu)
    by exact (assumption_context_subst_instance u _ hassp).
  assert (hcap : context_assumptions Pu = ind_npars mdecl)
    by (subst Pu; rewrite context_assumptions_subst_instance; lia).
  (* the spine splits with it, and the parameter half is the reversed spine *)
  destruct (context_subst_app hcs) as [hcsa hcsp].
  rewrite hcap in hcsa, hcsp.
  pose proof (hrevp := context_subst_assumption_rev hassPu hcsp).
  destruct (subslet_app_inv hsub) as [hsubp hsuba].
  rewrite hrevp in hcsa, hsuba, hsubp.
  set (pars0 := firstn (ind_npars mdecl) args) in *.
  set (Ξ0 := inst_case_context pars0 u (cstr_branch_context ind mdecl cdecl)) in *.
  set (Ξ1 := inst_case_context pars1 u' (cstr_branch_context ind mdecl cdecl)) in *.
  assert (wfΔu : wf_local Σ (Γ ,,, Pu ,,, Ξu)).
  { pose proof (h := ctor_telescope_wf_local declc cu wfΓ).
    rewrite (ctor_telescope_split (cdecl := cdecl) hclp hassp cu) in h.
    rewrite -app_context_assoc. exact h. }
  assert (wfPu : wf_local Σ (Γ ,,, Pu)).
  { apply All_local_env_app_inv in wfΔu as [w wrel]. exact w. }
  assert (wfΞ0 : wf_local Σ (Γ ,,, Ξ0))
    by exact (substitution_wf_local hsubp wfΔu).
  (* the parameters at the case's instance: either the degenerate case, where
     the two spines are equal, or the relation injectivity returned *)
  assert (hpar : consistent_instance_ext Σ (ind_universes mdecl) u'
                 × conv_subslet (Σ := Σ) Γ (List.rev pars0) (List.rev pars1) Pu).
  { destruct hres as [[eu eargs]|(hcu & hcu' & _ & hrelp)].
    - subst u'. split; [exact cu|].
      assert (epars : pars1 = pars0).
      { rewrite -hpars -eargs firstn_app hlenp Nat.sub_diag
          firstn_O app_nil_r firstn_all2; [lia|reflexivity]. }
      rewrite epars. exact (conv_subslet_refl hsubp).
    - split; [exact hcu'|].
      assert (e1 : skipn #|ind_indices idecl| (List.rev (pars1 ++ indices))
                   = List.rev pars1).
      { rewrite List.rev_app_distr.
        relativize #|ind_indices idecl|; [apply skipn_all_app|]. now len. }
      assert (elenl : #|map (subst0 ss) l|
                      = (ind_npars mdecl + #|ind_indices idecl|)%nat).
      { rewrite length_map hlenl context_assumptions_app.
        rewrite (assumption_context_len hassi). lia. }
      assert (e0 : skipn #|ind_indices idecl| (List.rev (map (subst0 ss) l))
                   = List.rev pars0).
      { rewrite -{1}(firstn_skipn (ind_npars mdecl) (map (subst0 ss) l)).
        rewrite List.rev_app_distr hpars.
        relativize #|ind_indices idecl|; [apply skipn_all_app|].
        rewrite List.length_rev length_skipn elenl. lia. }
      rewrite e0 e1 in hrelp. exact hrelp. }
  destruct hpar as [cu' hconvp].
  set (Pu' := (ind_params mdecl)@[u']) in *.
  set (Ξu' := (cstr_branch_context ind mdecl cdecl)@[u']) in *.
  destruct (branch_ctx_rel_halves declc hclp hassp cu cu' hui wfΓ) as [hrelp hrelb].
  assert (hcs2p : conv_subslet2 (Σ := Σ) Γ (List.rev pars0) (List.rev pars1) Pu Pu')
    by exact (conv_subslet2_of_conv_subslet Pu Pu' wfΓ wfPu hassPu hrelp hconvp).
  assert (wfΔu' : wf_local Σ (Γ ,,, Pu' ,,, Ξu')).
  { pose proof (h := ctor_telescope_wf_local declc cu' wfΓ).
    rewrite (ctor_telescope_split (cdecl := cdecl) hclp hassp cu') in h.
    rewrite -app_context_assoc. exact h. }
  assert (wfPu' : wf_local Σ (Γ ,,, Pu')).
  { apply All_local_env_app_inv in wfΔu' as [w wrel]. exact w. }
  assert (hccp : cumul_ctx Σ (Γ ,,, Pu') (Γ ,,, Pu))
    by exact (conv_ctx_rel_to_cumul_ctx_rev wfΓ wfPu' hrelp).
  assert (hccp' : cumul_ctx Σ (Γ ,,, Pu) (Γ ,,, Pu'))
    by exact (conv_ctx_rel_to_cumul_ctx wfΓ hrelp).
  assert (wfmix : wf_local Σ (Γ ,,, Pu ,,, Ξu'))
    by exact (fst (context_cumulativity_wf_local hccp' wfPu wfΔu')).
  (* the two branch contexts are related, and the case's is well formed *)
  assert (hrel01 : conv_ctx_rel (Σ := Σ) Γ Ξ0 Ξ1)
    by exact (conv_ctx_rel_subst Ξu Ξu' wfΓ wfPu wfPu' wfΔu wfmix hccp hcs2p hrelb).
  assert (wfΞ1 : wf_local Σ (Γ ,,, Ξ1))
    by exact (substitution_wf_local (conv_subslet2_right hcs2p) wfΔu').
  assert (hcc01 : cumul_ctx Σ (Γ ,,, Ξ1) (Γ ,,, Ξ0))
    by exact (conv_ctx_rel_to_cumul_ctx_rev wfΓ wfΞ1 hrel01).
  (* the arity equation, so that [mk_ctx_subst] is a [context_subst] *)
  pose proof (hlenargs := context_subst_assumptions_length hcs).
  rewrite context_assumptions_app hcap in hlenargs.
  assert (harity : context_assumptions Ξ1 = #|skipn (ind_npars mdecl) args|).
  { rewrite length_skipn /Ξ1 /inst_case_context.
    rewrite context_assumptions_subst_context context_assumptions_subst_instance
            cstr_branch_context_assumptions.
    revert hlenargs. rewrite /Ξu.
    rewrite context_assumptions_subst_instance cstr_branch_context_assumptions.
    lia. }
  split; [exact cu|]. split; [exact cu'|]. split; [exact hui|].
  split; [exact hconvp|].
  pose proof (hfin := conv_subslet2_of_ctx_rel Ξ0 Ξ1 wfΓ hrel01 wfΞ0 wfΞ1 hcc01
                        (skipn (ind_npars mdecl) args) (firstn #|Ξu| ss) _
                        hcsa (mk_ctx_subst_spec harity) hsuba).
  exists (firstn #|Ξu| ss). split; [exact harity|]. split; [exact hfin|].
  split.
  - (* the two blocks, glued into one relation over the whole telescope *)
    rewrite (ctor_telescope_split (cdecl := cdecl) hclp hassp cu)
            (ctor_telescope_split (cdecl := cdecl) hclp hassp cu').
    exact (conv_subslet2_app Ξu Ξu' Pu Pu' hfin hcs2p).
  - (* and the substitution the spine itself builds, at both blocks: this is
       what identifies the LEFT list of the relation with the constructor
       spine's own substitution, by [context_subst_fun] *)
    split; [exact hcsa|].
    rewrite (ctor_telescope_split (cdecl := cdecl) hclp hassp cu).
    rewrite -hrevp firstn_skipn. exact hcs.
Qed.

(** The [subslet] itself, which is what [branch_spine_subst_stmt] asks for,
    modulo the binder names [case_branch_context] puts on with
    [map2 set_binder_name]. *)
Corollary branch_ctx_subslet (hsp : telescope_chain_app Σ)
    {Γ ind k u mdecl idecl cdecl args pars1 indices u'} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args
           : mkApps (tInd ind u') (pars1 ++ indices) ->
  #|pars1| = ind_npars mdecl ->
  #|indices| = #|ind_indices idecl| ->
  (context_assumptions
     (inst_case_context pars1 u' (cstr_branch_context ind mdecl cdecl))
   = #|skipn (ind_npars mdecl) args|)
  × subslet Σ Γ
      (mk_ctx_subst (inst_case_context pars1 u' (cstr_branch_context ind mdecl cdecl))
         (skipn (ind_npars mdecl) args))
      (inst_case_context pars1 u' (cstr_branch_context ind mdecl cdecl)).
Proof using All.
  intros declc wfΞ hass wfΓ ht hlenp hleni.
  destruct (branch_ctx_conv_subslet2 hsp declc wfΞ hass wfΓ ht hlenp hleni)
    as (_ & _ & _ & _ & ss0 & harity & h & _).
  split; [exact harity|exact (conv_subslet2_right h)].
Qed.

(** [context_subst] does not look at binder names, and neither does
    [make_context_subst]: both recurse on the DEFINITIONS. *)
Lemma eq_context_upto_names_sym {Ξ Ξ' : context} :
  eq_context_upto_names Ξ Ξ' -> eq_context_upto_names Ξ' Ξ.
Proof using Type.
  induction 1 as [|d d' Ξ0 Ξ1 hd h ih]; constructor; [|exact ih].
  depelim hd; constructor; now symmetry.
Qed.

Lemma context_subst_eq_context_alpha {Ξ Ξ' args ss} :
  eq_context_upto_names Ξ Ξ' -> context_subst Ξ args ss -> context_subst Ξ' args ss.
Proof using Type.
  intros e h. induction h in Ξ', e |- *.
  - depelim e. constructor.
  - depelim e. depelim e. constructor. now apply IHh.
  - depelim e. depelim e. constructor. now apply IHh.
Qed.

(** The first component of [branch_spine_subst_stmt] VERBATIM: the branch
    context the statement names is [case_branch_context], which is the context
    proved about above with the branch's own binder names put on by
    [map2 set_binder_name].  Names are all that separates the two, so
    [PCUICSubslet.subslet_eq_context_alpha] moves the [subslet] and
    [context_subst_fun] identifies the two [mk_ctx_subst]s. *)
Corollary branch_ctx_subslet_alpha (hsp : telescope_chain_app Σ)
    {Γ ci mdecl idecl cdecl c ui args p indices br} :
  declared_constructor Σ (ci.(ci_ind), c) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ci.(ci_ind) c ui) args
           : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  #|p.(pparams)| = ind_npars mdecl ->
  #|indices| = #|ind_indices idecl| ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  let brctx := case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl in
  subslet Σ Γ (mk_ctx_subst brctx (skipn (ind_npars mdecl) args)) brctx.
Proof using All.
  intros declc wfΞ hass wfΓ ht hlenp hleni halpha brctx.
  set (Ξ1 := inst_case_context p.(pparams) p.(puinst)
               (cstr_branch_context ci.(ci_ind) mdecl cdecl)) in *.
  assert (ealpha : eq_context_upto_names Ξ1 brctx).
  { subst brctx. rewrite (case_branch_context_eq halpha).
    apply eq_context_upto_names_sym.
    exact (inst_case_context_alpha _ _ _ _ halpha). }
  destruct (branch_ctx_subslet hsp declc wfΞ hass wfΓ ht hlenp hleni)
    as [harity hsub].
  assert (harity' : context_assumptions brctx = #|skipn (ind_npars mdecl) args|)
    by (rewrite -(eq_context_upto_names_context_assumptions _ _ ealpha); exact harity).
  assert (e : mk_ctx_subst brctx (skipn (ind_npars mdecl) args)
              = mk_ctx_subst Ξ1 (skipn (ind_npars mdecl) args)).
  { exact (context_subst_fun (mk_ctx_subst_spec harity')
             (context_subst_eq_context_alpha ealpha (mk_ctx_subst_spec harity))). }
  rewrite e. exact (subslet_eq_context_alpha ealpha hsub).
Qed.

(* ========================================================================== *)
(** * The branch TYPE                                                         *)
(*                                                                            *)
(*  The second component of [branch_spine_subst_stmt]: the branch type, with  *)
(*  the branch's own arguments substituted in, converts to the case's type.    *)
(*  Two steps separate them, and this section builds the first, which is       *)
(*  purely syntactic, plus the congruence that will assemble the second.       *)
(* ========================================================================== *)

(** A [conv_spine] IS an application conversion.  This is the exact inverse of
    [conv_spine_conv_subslet], and it is one [cumul_App] per entry: that rule's
    premises are the inductive's constructor verbatim. *)
Lemma cumul_mkApps_conv_spine {Γ pb T args args' T'} :
  conv_spine (fun Δ t v A => @cumulSpec0 cf typing Σ Δ Conv t v A) (typing Σ) Γ
    T args args' T' ->
  forall f f', @cumulSpec0 cf typing Σ Γ pb f f' T ->
  @cumulSpec0 cf typing Σ Γ pb (mkApps f args) (mkApps f' args') T'.
Proof using Type.
  induction 1 as [T|na A B a a' l l' T sA hprod hconv hsp ih];
    intros f f' hf; [exact hf|].
  cbn. apply ih. eapply cumul_App; [exact hprod|exact hf|exact hconv].
Qed.

(** The branch type's second projection, once the branch's own arguments are
    substituted in.  Purely syntactic: [ptm] loses its lift, the parameters
    lose theirs, and the constructor's argument variables become the spine the
    branch context was instantiated by.  The [expand_lets_k] over the
    parameters disappears by the standing let-free restriction. *)
Lemma case_branch_type_snd_subst {ind mdecl idecl cdecl c p br ptm aa ss} :
  assumption_context (ind_params mdecl) ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ind mdecl cdecl) ->
  context_subst (case_branch_context ind mdecl p (forget_types br.(bcontext)) cdecl)
    aa ss ->
  subst0 ss (case_branch_type ind mdecl idecl p br ptm c cdecl).2
  = mkApps ptm
      (map (fun t =>
              subst0 ss (subst (List.rev p.(pparams)) #|cstr_args cdecl|
                (subst (inds (inductive_mind ind) p.(puinst) (ind_bodies mdecl))
                   (#|ind_params mdecl| + #|cstr_args cdecl|)
                   (subst_instance p.(puinst) t))))
           (cstr_indices cdecl)
       ++ [mkApps (tConstruct ind c p.(puinst)) (p.(pparams) ++ aa)]).
Proof using Type.
  intros hass halpha hcs.
  (* the substitution has the length of the constructor's arguments *)
  pose proof (ebr := case_branch_context_eq (p := p) halpha).
  rewrite ebr in hcs.
  pose proof (elen := context_subst_length hcs).
  rewrite /inst_case_branch_context inst_case_context_length in elen.
  assert (ecs : #|br.(bcontext)| = #|cstr_args cdecl|).
  { rewrite (All2_length halpha). now len. }
  assert (ess : #|ss| = #|cstr_args cdecl|) by (rewrite -elen; exact ecs).
  (* the extended list of the branch context is that of the arguments *)
  assert (etel : to_extended_list (cstr_args cdecl)
                 = to_extended_list (inst_case_branch_context p br)).
  { rewrite /to_extended_list /inst_case_branch_context /inst_case_context
            to_extended_list_k_subst to_extended_list_k_subst_instance.
    rewrite (eq_context_upto_names_to_extended_list_k 0 halpha).
    rewrite /cstr_branch_context (expand_lets_ctx_assumption_context _ _ hass).
    now rewrite to_extended_list_k_subst. }
  assert (e1 : map (subst0 ss) (map (lift0 #|cstr_args cdecl|) p.(pparams))
               = p.(pparams)).
  { rewrite map_map_compose -{2}(map_id p.(pparams)). apply map_ext. intro t.
    exact (simpl_subst_k ss t 0 #|cstr_args cdecl| (eq_sym ess)). }
  assert (e2 : map (subst0 ss) (to_extended_list (cstr_args cdecl)) = aa).
  { rewrite etel. exact (context_subst_subst_to_extended_list_k hcs). }
  rewrite /case_branch_type /case_branch_type_gen. cbn [snd].
  rewrite subst_mkApps (simpl_subst_k ss ptm 0 #|cstr_args cdecl| (eq_sym ess)).
  rewrite map_app. cbn [map List.app]. f_equal. f_equal.
  - rewrite !map_map_compose. apply map_ext. intro t.
    now rewrite (expand_lets_k_assumption_context _ _ _
                   (assumption_context_subst_instance _ _ hass)).
  - rewrite subst_mkApps. cbn [subst]. f_equal.
    rewrite map_app e1 e2. reflexivity.
Qed.

(** The three substitutions the branch type's indices carry, flattened into
    one.  What the right-hand side exhibits is the DECLARED index, at the
    case's instance, under a single substitution for the declaration's own
    context [arities_context ,,, ind_params ,,, cstr_args]. *)
Lemma subst_flatten3 (ss pars inds0 : list term) (t : term) :
  subst0 ss (subst pars #|ss| (subst inds0 (#|pars| + #|ss|) t))
  = subst (ss ++ pars ++ inds0) 0 t.
Proof using Type.
  rewrite subst_app_simpl subst_app_simpl.
  now rewrite Nat.add_0_l (Nat.add_comm #|ss| #|pars|).
Qed.

(** ** The congruence with the let-ins kept

    [conv_spine] has no let step (section 141 of TO_REVIEW.md), and the
    constructor's ARGUMENTS may have them: the standing restriction is on
    [ind_params ,,, ind_indices], not on [cstr_args].  So the congruence that
    walks a constructor application down its own telescope needs the
    conversion analogue of [PCUICValidityCase.arity_spine], in which a let
    consumes no argument and only moves the type index, by [cumul_zeta]. *)
Inductive conv_arity_spine (Γ : context)
  : term -> list term -> list term -> term -> Type :=
| cas_nil T : conv_arity_spine Γ T [] [] T
| cas_def na a A B B' tl tl' s :
    lift_typing typing Σ Γ (j_vdef na a A) ->
    Σ ;;; Γ ,, vdef na a A |- B : tSort s ->
    conv_arity_spine Γ (B {0 := a}) tl tl' B' ->
    conv_arity_spine Γ (tLetIn na a A B) tl tl' B'
| cas_ass na A B B' hd hd' tl tl' s :
    Σ ;;; Γ |- tProd na A B : tSort s ->
    @cumulSpec0 cf typing Σ Γ Conv hd hd' A ->
    conv_arity_spine Γ (B {0 := hd}) tl tl' B' ->
    conv_arity_spine Γ (tProd na A B) (hd :: tl) (hd' :: tl') B'.

Lemma cumul_mkApps_conv_arity_spine {Γ pb T args args' T'} :
  conv_arity_spine Γ T args args' T' ->
  forall f f', @cumulSpec0 cf typing Σ Γ pb f f' T ->
  @cumulSpec0 cf typing Σ Γ pb (mkApps f args) (mkApps f' args') T'.
Proof using wfΣ.
  induction 1 as [T|na a A B B' tl tl' s hj hB hsp ih
                 |na A B B' hd hd' tl tl' s hprod hconv hsp ih];
    intros f f' hf; [exact hf| |].
  - apply ih.
    assert (ha : Σ ;;; Γ |- a : A) by (destruct hj as (ha & _); exact ha).
    assert (hBa : Σ ;;; Γ |- B {0 := a} : tSort s)
      by exact (substitution (Δ := []) (subslet_def_tip ha) hB).
    eapply cumul_Cumul; [exact hf|exact hBa|].
    exact (cumul_zeta typing Σ Γ Cumul na A B a (tSort s) (Sort.super s) hj hB
             (type_Sort Σ _ s (typing_wf_local hB) (typing_wf_sort wfΣ hB))).
  - cbn. apply ih. eapply cumul_App; [exact hprod|exact hf|exact hconv].
Qed.

(** ** Building the let-aware congruence

    A spine whose two argument lists are EQUAL, which is every block a
    consumer does not move.  The conversions are [cumul_Refl] of the typings
    the [arity_spine] already carries, so nothing is assumed. *)
Lemma conv_arity_spine_refl {Γ T args T'} :
  arity_spine (Σ := Σ) Γ T args T' -> conv_arity_spine Γ T args args T'.
Proof using Type.
  induction 1; [constructor| |].
  - econstructor; eassumption.
  - econstructor; [eassumption| |eassumption]. apply cumul_Refl. eassumption.
Qed.

Lemma conv_arity_spine_app {Γ T args1 args1' T2 args2 args2' T'} :
  conv_arity_spine Γ T args1 args1' T2 ->
  conv_arity_spine Γ T2 args2 args2' T' ->
  conv_arity_spine Γ T (args1 ++ args2) (args1' ++ args2') T'.
Proof using Type.
  induction 1; cbn; intro h; [exact h|econstructor; eauto|econstructor; eauto].
Qed.

(** The inverse of [conv_spine_conv_subslet_gen]: a [conv_subslet] over a
    let-free telescope, plus the LEFT side's own [arity_spine], is the
    congruence.  The two hypotheses divide the work exactly: the [arity_spine]
    supplies every sort premise, so nothing about validity is needed here, and
    the [conv_subslet] supplies every argument conversion, at the type the
    telescope prescribes.  The accumulator is the one that lemma uses, the
    already-consumed OUTER part of the telescope. *)
Lemma conv_arity_spine_of_conv_subslet_gen {Γ} (Ξ : context) :
  forall Δ0 s2 s2' C args args' aa T,
    assumption_context Ξ ->
    #|args| = context_assumptions Ξ ->
    #|args| = #|args'| ->
    conv_subslet (Σ := Σ) Γ (List.rev args ++ s2) (List.rev args' ++ s2')
      (Δ0 ,,, Ξ) ->
    arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn (subst_context s2 0 Ξ) C)
      (args ++ aa) T ->
    conv_arity_spine Γ (it_mkProd_or_LetIn (subst_context s2 0 Ξ) C)
      (args ++ aa) (args' ++ aa) T.
Proof using Type.
  induction Ξ using ctx_length_rev_ind;
    intros Δ0 s2 s2' C args args' aa T hass hlen hlen' hcs sp.
  - cbn in hlen. destruct args as [|a args]; [|discriminate hlen].
    destruct args' as [|a' args']; [|discriminate hlen'].
    cbn [List.app] in sp |- *. exact (conv_arity_spine_refl sp).
  - rename Γ0 into Ξ. rename X into IH.
    assert (ectx : Δ0 ,,, (Ξ ++ [d]) = (Δ0 ,, d) ,,, Ξ)
      by (rewrite /app_context -app_assoc //).
    rewrite ectx in hcs.
    rewrite context_assumptions_app in hlen.
    destruct d as [na [b|] A];
      [exfalso; exact (assumption_context_snoc_def hass)|].
    cbn in hlen.
    destruct args as [|a args0]; [cbn in hlen; lia|].
    destruct args' as [|a' args0']; [discriminate hlen'|].
    assert (hassΞ : assumption_context Ξ)
      by exact (assumption_context_snoc_ass hass).
    assert (elenΞ : #|Ξ| = #|args0|)
      by (rewrite -(assumption_context_len hassΞ); cbn in hlen; lia).
    (* the conversion at this step, read off the accumulator *)
    cbn [List.rev] in hcs. rewrite -!app_assoc in hcs. cbn [List.app] in hcs.
    assert (hhead : conv_subslet (Σ := Σ) Γ (a :: s2) (a' :: s2')
                      (Δ0 ,, vass na A)).
    { pose proof (h := conv_subslet_skipn (Δ0 ,, vass na A) Ξ hcs).
      assert (e2 : skipn #|Ξ| (List.rev args0 ++ (a :: s2)) = a :: s2).
      { relativize #|Ξ|; [apply skipn_all_app|]. len. }
      assert (e3 : skipn #|Ξ| (List.rev args0' ++ (a' :: s2')) = a' :: s2').
      { relativize #|Ξ|; [apply skipn_all_app|]. len. cbn in hlen'. lia. }
      rewrite e2 e3 in h. exact h. }
    destruct (conv_subslet_ass_inv hhead)
      as (a0 & a0' & s00 & s00' & e0 & e1 & _ & _ & _ & hconv).
    noconf e0. noconf e1.
    (* the spine, peeled at the outermost binder, which supplies the sort *)
    cbn [List.app] in sp |- *.
    rewrite (subst_context_app' s2 0 [vass na A] Ξ) it_mkProd_or_LetIn_app
      in sp |- *.
    cbn in sp |- *.
    assert (eit : forall X, it_mkProd_or_LetIn (subst_context s2 0 [vass na A]) X
                            = tProd na (subst0 s2 A) X) by reflexivity.
    rewrite !eit in sp |- *.
    depelim sp.
    econstructor; [exact t|exact hconv|].
    rewrite /subst1 subst_it_mkProd_or_LetIn in sp |- *.
    rewrite -(subst_app_context_gen [a] s2 0 Ξ) in sp |- *.
    cbn [List.app] in sp |- *.
    exact (IH Ξ ltac:(len; lia) (Δ0 ,, vass na A) (a :: s2) (a' :: s2') _
             args0 args0' aa T hassΞ ltac:(cbn in hlen; lia)
             ltac:(cbn in hlen'; lia) hcs sp).
Qed.

Corollary conv_arity_spine_of_conv_subslet {Γ} (Ξ : context) {C args args' aa T} :
  assumption_context Ξ ->
  #|args| = context_assumptions Ξ ->
  #|args| = #|args'| ->
  conv_subslet (Σ := Σ) Γ (List.rev args) (List.rev args') Ξ ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Ξ C) (args ++ aa) T ->
  conv_arity_spine Γ (it_mkProd_or_LetIn Ξ C) (args ++ aa) (args' ++ aa) T.
Proof using Type.
  intros hass hlen hlen' hcs sp.
  pose proof (h := conv_arity_spine_of_conv_subslet_gen Ξ [] [] [] C args args'
                     aa T hass hlen hlen'
                     ltac:(rewrite !app_nil_r /app_context app_nil_r; exact hcs)
                     ltac:(now rewrite subst0_context)).
  rewrite subst0_context in h. exact h.
Qed.

(** ** The [inds] substitution at two related instances

    [PCUICValidityCtor.subslet_inds] is this branch's plain [subslet] for
    [inds]; what the branch type's INDICES need is the two-context relation, the
    same substitution at two instances.  Nothing but [cumul_Ind] and the
    closedness of an arity enters: every entry is a [tInd] and every type is a
    closed arity, so the accumulated substitution does nothing to it, and the
    two sides never have to be retyped against each other. *)
Lemma conv_subslet2_inds_gen {Γ mind u u'} (l : list one_inductive_body) :
  (forall n x, nth_error l n = Some x ->
     closedn 0 (ind_type x)
     × (Σ ;;; Γ |- tInd (mkInd mind n) u : (ind_type x)@[u])
     × (Σ ;;; Γ |- tInd (mkInd mind n) u' : (ind_type x)@[u'])
     × @cumulSpec0 cf typing Σ Γ Conv (tInd (mkInd mind n) u)
         (tInd (mkInd mind n) u') ((ind_type x)@[u])) ->
  conv_subslet2 (Σ := Σ) Γ (inds_gen mind u #|l|) (inds_gen mind u' #|l|)
    ((arities_context l)@[u]) ((arities_context l)@[u']).
Proof using Type.
  induction l as [|x l IH] using rev_ind; intro hl.
  - constructor.
  - rewrite length_app Nat.add_1_r !inds_gen_S !arities_context_app_one.
    cbn [subst_instance subst_instance_context map_context map List.map snoc].
    assert (hx : nth_error (l ++ [x]) #|l| = Some x).
    { rewrite nth_error_app_ge // Nat.sub_diag //. }
    destruct (hl _ _ hx) as (hcl & htl & htr & hconv).
    assert (ecl : forall v (s0 : list term),
                    subst0 s0 ((ind_type x)@[v]) = (ind_type x)@[v]).
    { intros v s0. apply subst_closedn. now rewrite closedn_subst_instance. }
    constructor;
      [apply IH; intros n y hn; apply hl; now apply nth_error_app_left
      |rewrite ecl; exact htl|rewrite ecl; exact htr|rewrite ecl; exact hconv].
Qed.

Lemma conv_subslet2_inds {Γ ind u u' mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  wf_local Σ Γ ->
  conv_subslet2 (Σ := Σ) Γ
    (inds (inductive_mind ind) u (ind_bodies mdecl))
    (inds (inductive_mind ind) u' (ind_bodies mdecl))
    ((arities_context (ind_bodies mdecl))@[u])
    ((arities_context (ind_bodies mdecl))@[u']).
Proof using wfΣ.
  intros isdecl cu cu' hui wfΓ.
  rewrite !inds_inds_gen.
  apply conv_subslet2_inds_gen.
  intros n x hn.
  assert (hdecl : declared_inductive Σ (mkInd (inductive_mind ind) n) mdecl x)
    by (split; [apply isdecl|exact hn]).
  split.
  { pose proof (h := type_Ind Σ [] (mkInd (inductive_mind ind) n) u mdecl x
                       localenv_nil hdecl cu).
    pose proof (hc := @type_closed cf Σ wfΣ [] _ _ h). cbn in hc.
    now rewrite closedn_subst_instance in hc. }
  split; [exact (type_Ind Σ Γ _ u mdecl x wfΓ hdecl cu)|].
  split; [exact (type_Ind Σ Γ _ u' mdecl x wfΓ hdecl cu')|].
  exact (cumul_Ind typing Σ Γ Conv (mkInd (inductive_mind ind) n) u u' mdecl x
           wfΓ hdecl cu cu' hui).
Qed.

(** The relation over the DECLARATION's own context.  Section 156's index
    entries are the declared [cstr_indices], which live over
    [arities_context ,,, ind_params ,,, cstr_args]; [conv_subslet2_app] glues the
    [inds] block under the telescope relation, and
    [PCUICUnivSubstitutionConv.subst_instance_app_ctx] puts the instance back
    outside.  With this, [typing_subst_congr_list2] applies to anything the
    declaration types in its own context. *)
Corollary branch_decl_conv_subslet2 (hsp : telescope_chain_app Σ)
    {Γ ind k u mdecl idecl cdecl args pars1 indices u'} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args
           : mkApps (tInd ind u') (pars1 ++ indices) ->
  #|pars1| = ind_npars mdecl ->
  #|indices| = #|ind_indices idecl| ->
  ∑ ss0 ss1,
    conv_subslet2 (Σ := Σ) Γ
      ((ss0 ++ List.rev (firstn (ind_npars mdecl) args))
       ++ inds (inductive_mind ind) u (ind_bodies mdecl))
      ((ss1 ++ List.rev pars1)
       ++ inds (inductive_mind ind) u' (ind_bodies mdecl))
      ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                        ,,, cstr_args cdecl)@[u])
      ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                        ,,, cstr_args cdecl)@[u'])
    × (ss1 = mk_ctx_subst
               (inst_case_context pars1 u' (cstr_branch_context ind mdecl cdecl))
               (skipn (ind_npars mdecl) args)).
Proof using All.
  intros declc wfΞ hass wfΓ ht hlenp hleni.
  destruct (branch_ctx_conv_subslet2 hsp declc wfΞ hass wfΓ ht hlenp hleni)
    as (cu & cu' & hui & _ & ss0 & _ & _ & htel & _).
  eexists ss0, _. split; [|reflexivity].
  pose proof (hinds := conv_subslet2_inds (Γ := Γ) declc.p1 cu cu' hui wfΓ).
  pose proof (h := conv_subslet2_app
                     ((ind_params mdecl ,,, cstr_args cdecl)@[u])
                     ((ind_params mdecl ,,, cstr_args cdecl)@[u'])
                     ((arities_context (ind_bodies mdecl))@[u])
                     ((arities_context (ind_bodies mdecl))@[u'])
                     htel hinds).
  rewrite !PCUICUnivSubstitutionConv.subst_instance_app_ctx in h.
  rewrite !PCUICUnivSubstitutionConv.subst_instance_app_ctx -!app_context_assoc.
  exact h.
Qed.

(** ** Moving a term of the declaration's own context

    The composition section 156 called for, in one lemma.  A term the
    DECLARATION types in a context of its own travels to [Γ] in two steps: the
    universe instance moves first, at the declaration's own context instantiated
    ([conv_typed2_ui]), and the substitution moves second, along a relation
    between the two instantiations ([typing_subst_congr_list2]).  The first step
    is then pushed through the substitution by [conv_subslet_subst_conv] and
    [cumul_Trans] composes.  Both steps keep the type the UNPRIMED side
    prescribes, which is what makes the composition legal at a fixed index. *)
Lemma decl_term_conv_subst {Γ mind mdecl u u' σ0 σ1} (Θ : context) {t A} :
  lookup_env Σ.1 mind = Some (InductiveDecl mdecl) ->
  wf_local (Σ.1, ind_universes mdecl) Θ ->
  (Σ.1, ind_universes mdecl) ;;; Θ |- t : A ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  wf_local Σ Γ ->
  conv_subslet2 (Σ := Σ) Γ σ0 σ1 (Θ@[u]) (Θ@[u']) ->
  @cumulSpec0 cf typing Σ Γ Conv (subst0 σ0 (t@[u])) (subst0 σ1 (t@[u']))
    (subst0 σ0 (A@[u])).
Proof using All.
  intros look wfΘ ht cu cu' hcmp wfΓ h.
  assert (wf0 : wf_local Σ (Θ@[u]))
    by exact (wf_local_subst_instance_decl Σ Θ mind (InductiveDecl mdecl) u wfΣ
                look wfΘ cu).
  assert (wf0' : wf_local Σ (Θ@[u']))
    by exact (wf_local_subst_instance_decl Σ Θ mind (InductiveDecl mdecl) u' wfΣ
                look wfΘ cu').
  destruct (conv_typed2_ui (Ξ0 := Θ) look ht cu cu' hcmp wfΓ wf0)
    as [[hconv hl] hr].
  pose proof (hrel := conv_ctx_rel_subst_instance Θ look wfΘ cu cu' hcmp wfΓ).
  assert (wfΓΘ' : wf_local Σ (Γ ,,, Θ@[u'])) by exact (wf_local_weaken wfΓ wf0').
  assert (hcc : cumul_ctx Σ (Γ ,,, Θ@[u']) (Γ ,,, Θ@[u]))
    by exact (conv_ctx_rel_to_cumul_ctx_rev wfΓ wfΓΘ' hrel).
  assert (hstep1 : @cumulSpec0 cf typing Σ Γ Conv (subst0 σ0 (t@[u]))
                     (subst0 σ0 (t@[u'])) (subst0 σ0 (A@[u])))
    by exact (conv_subslet_subst_conv wfΓ (wf_local_weaken wfΓ wf0)
                (conv_subslet2_left h) hconv).
  assert (hstep2 : @cumulSpec0 cf typing Σ Γ Conv (subst0 σ0 (t@[u']))
                     (subst0 σ1 (t@[u'])) (subst0 σ0 (A@[u])))
    by exact (typing_subst_congr_list2 wfΓ wfΓΘ' hcc h hr).
  eapply cumul_Trans;
    [exact (wf_local_closed_context wfΓ)|exact hstep1|exact hstep2].
Qed.

(** One entry of a declared substitution, instantiated and substituted. *)
Lemma decl_term_typed_subst {Γ mind mdecl v σ} (Θ : context) {t A} :
  lookup_env Σ.1 mind = Some (InductiveDecl mdecl) ->
  consistent_instance_ext Σ (ind_universes mdecl) v ->
  wf_local Σ Γ ->
  (Σ.1, ind_universes mdecl) ;;; Θ |- t : A ->
  subslet Σ Γ σ (Θ@[v]) ->
  Σ ;;; Γ |- subst0 σ (t@[v]) : subst0 σ (A@[v]).
Proof using wfΣ.
  intros look cv wfΓ ht hsub.
  pose proof (h1 := typing_subst_instance_decl Σ Θ t A mind (InductiveDecl mdecl)
                      v wfΣ look ht cv).
  exact (substitution (Δ := []) hsub (weaken_ctx Γ wfΓ h1)).
Qed.

(** A substitution the DECLARATION carries, read at the two instances and
    substituted on both sides, IS a two-context relation.  This is the shape the
    branch type's indices need, and the induction is over the [subslet]: at each
    entry the conversion is [decl_term_conv_subst] and the two typings are
    [decl_term_typed_subst], the only arithmetic being [distr_subst], which
    splits the entry's type exactly as the target relation prescribes. *)
Lemma conv_subslet2_of_subslet_decl {Γ mind mdecl u u' σ0 σ1} (Θ : context) :
  lookup_env Σ.1 mind = Some (InductiveDecl mdecl) ->
  wf_local (Σ.1, ind_universes mdecl) Θ ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  wf_local Σ Γ ->
  conv_subslet2 (Σ := Σ) Γ σ0 σ1 (Θ@[u]) (Θ@[u']) ->
  forall (Δ : context) s,
    subslet (Σ.1, ind_universes mdecl) Θ s Δ ->
    conv_subslet2 (Σ := Σ) Γ
      (map (subst0 σ0) (subst_instance u s))
      (map (subst0 σ1) (subst_instance u' s))
      (subst_context σ0 0 (Δ@[u])) (subst_context σ1 0 (Δ@[u'])).
Proof using All.
  intros look wfΘ cu cu' hcmp wfΓ h Δ s hs.
  assert (hsl : subslet Σ Γ σ0 (Θ@[u])) by exact (conv_subslet2_left h).
  assert (hsr : subslet Σ Γ σ1 (Θ@[u'])) by exact (conv_subslet2_right h).
  induction hs as [|Δ s na t T hs ih hty|Δ s na b T hs ih hty].
  - constructor.
  - (* an assumption: only the TYPE is split *)
    pose proof (elen := subslet_length hs).
    cbn [subst_instance subst_instance_context subst_instance_list map_context
         map List.map].
    rewrite !subst_context_snoc0. rewrite !length_map.
    assert (eb : forall (σ : list term) (v : Instance.t) x,
                   subst0 σ ((subst0 s x)@[v])
                   = subst0 (map (subst0 σ) (subst_instance v s))
                       (subst σ #|Δ| (x@[v]))).
    { intros σ v x.
      rewrite subst_instance_subst (distr_subst σ (subst_instance v s)).
      rewrite Nat.add_0_r. now rewrite length_map elen. }
    cbn [subst_decl map_decl].
    refine (conv_subslet2_ass Γ _ _ _ _ na na _ _ _ _ ih _ _ _);
      [rewrite -(eb σ0 u T); exact (decl_term_typed_subst Θ look cu wfΓ hty hsl)
      |rewrite -(eb σ1 u' T); exact (decl_term_typed_subst Θ look cu' wfΓ hty hsr)
      |rewrite -(eb σ0 u T);
       exact (decl_term_conv_subst Θ look wfΘ hty cu cu' hcmp wfΓ h)].
  - (* a definition: the ENTRY is the body substituted, so it is split too *)
    pose proof (elen := subslet_length hs).
    cbn [subst_instance subst_instance_context map_context map List.map].
    rewrite !subst_context_snoc0. rewrite !length_map.
    assert (eb : forall (σ : list term) (v : Instance.t) x,
                   subst0 σ ((subst0 s x)@[v])
                   = subst0 (map (subst0 σ) (subst_instance v s))
                       (subst σ #|Δ| (x@[v]))).
    { intros σ v x.
      rewrite subst_instance_subst (distr_subst σ (subst_instance v s)).
      rewrite Nat.add_0_r. now rewrite length_map elen. }
    cbn [subst_instance subst_instance_list List.map map].
    rewrite (eb σ0 u b) (eb σ1 u' b).
    cbn [subst_decl map_decl].
    refine (conv_subslet2_def Γ _ _ _ _ na na _ _ _ _ ih _ _ _);
      [rewrite -(eb σ0 u b) -(eb σ0 u T);
       exact (decl_term_typed_subst Θ look cu wfΓ hty hsl)
      |rewrite -(eb σ1 u' b) -(eb σ1 u' T);
       exact (decl_term_typed_subst Θ look cu' wfΓ hty hsr)
      |rewrite -(eb σ0 u b) -(eb σ1 u' b) -(eb σ0 u T);
       exact (decl_term_conv_subst Θ look wfΘ hty cu cu' hcmp wfΓ h)].
Qed.

(** The context the declaration types [cstr_indices] in is well formed.  This is
    [it_mkProd_or_LetIn_wf_local] at the declaration's own environment, applied
    to the constructor's own type, which [cstr_eq] exhibits as a telescope over
    the parameters and the arguments. *)
Lemma ctor_decl_wf_local {ind k mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl)
    (arities_context (ind_bodies mdecl) ,,, ind_params mdecl ,,, cstr_args cdecl).
Proof using wfΣ.
  intros declc.
  destruct (on_declared_constructor declc) as [[oni oib] [cunivs [_ onc]]].
  destruct (on_ctype onc) as (_ & sT & hT & _). cbn in hT.
  rewrite onc.(cstr_eq) -it_mkProd_or_LetIn_app in hT.
  pose proof (h := it_mkProd_or_LetIn_wf_local _ _ _ _ hT).
  now rewrite app_context_assoc in h.
Qed.

(** Walking a [ctx_inst]: every entry of the instantiating spine is typed.  The
    telescope's own shape is irrelevant, so this is three lines. *)
Lemma ctx_inst_all_typed {P : context -> term -> term -> Type} {Γ args Δ} :
  ctx_inst P Γ args Δ -> All (fun t => ∑ A, P Γ t A) args.
Proof using Type.
  induction 1; [constructor| |assumption].
  constructor; [eexists; eassumption|assumption].
Qed.

(** The index entries of section 156's [conv_spine], as one [All] over the
    DECLARED indices.  Each is [decl_term_conv_subst] at the typing
    [on_cindices] carries. *)
Corollary cstr_indices_conv {Γ ind k mdecl idecl cdecl u u' σ0 σ1} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  wf_local Σ Γ ->
  conv_subslet2 (Σ := Σ) Γ σ0 σ1
    ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                      ,,, cstr_args cdecl)@[u])
    ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                      ,,, cstr_args cdecl)@[u']) ->
  All (fun t => ∑ A, @cumulSpec0 cf typing Σ Γ Conv
                       (subst0 σ0 (t@[u])) (subst0 σ1 (t@[u'])) A)
      (cstr_indices cdecl).
Proof using All.
  intros declc cu cu' hcmp wfΓ h.
  assert (look : lookup_env Σ.1 (inductive_mind ind)
                 = Some (InductiveDecl mdecl)).
  { pose proof (hd := declc.p1.p1).
    unshelve eapply declared_minductive_to_gen in hd; tea. }
  pose proof (wfΘ := ctor_decl_wf_local declc).
  destruct (on_declared_constructor declc) as [[oni oib] [cunivs [_ onc]]].
  pose proof (hall := ctx_inst_all_typed onc.(on_cindices)).
  eapply All_impl; [exact hall|].
  intros t (A & hA). cbn in hA.
  exists (subst0 σ0 (A@[u])).
  exact (decl_term_conv_subst _ look wfΘ (unlift_TermTyp hA) cu cu' hcmp wfΓ h).
Qed.


(** ** The congruence at the shape a TYPING gives

    The outer assembly compares two applications of the case's [ptm], and what
    is in hand about [ptm] is a TYPING of the whole application, which
    [PCUICCongrRight.typing_spine_inv] inverts to a [typing_spine].  Unlike
    [arity_spine] that relation may change the type by a [tsp_cumul] step, so
    the conversion analogue has to mirror it, which it does with [cumul_Cumul],
    the rule [tsp_cumul] IS on the conversion side.  The final type is then the
    one the typing ends at, not one recomputed from a telescope, which is what
    the consumer needs: [branch_spine_subst_stmt] compares at the sort its
    caller supplies. *)
Inductive conv_typing_spine (Γ : context)
  : term -> list term -> list term -> term -> Type :=
| cts_nil T : conv_typing_spine Γ T [] [] T
| cts_cumul T T' s args args' U :
    Σ ;;; Γ |- T' : tSort s ->
    @cumulSpec0 cf typing Σ Γ Cumul T T' (tSort s) ->
    conv_typing_spine Γ T' args args' U ->
    conv_typing_spine Γ T args args' U
| cts_cons na A B s hd hd' tl tl' U :
    Σ ;;; Γ |- tProd na A B : tSort s ->
    @cumulSpec0 cf typing Σ Γ Conv hd hd' A ->
    conv_typing_spine Γ (B {0 := hd}) tl tl' U ->
    conv_typing_spine Γ (tProd na A B) (hd :: tl) (hd' :: tl') U.

Lemma cumul_mkApps_conv_typing_spine {Γ pb T L L' U} :
  conv_typing_spine Γ T L L' U ->
  forall f f', @cumulSpec0 cf typing Σ Γ pb f f' T ->
  @cumulSpec0 cf typing Σ Γ pb (mkApps f L) (mkApps f' L') U.
Proof using Type.
  induction 1 as [T|T T' sT args args' U hT hc hsp ih
                 |na A B sT hd hd' tl tl' U hprod hconv hsp ih];
    intros f f' hf; [exact hf| |].
  - apply ih. eapply cumul_Cumul; [exact hf|exact hT|exact hc].
  - cbn. apply ih. eapply cumul_App; [exact hprod|exact hf|exact hconv].
Qed.

(** A spine whose two lists are EQUAL, from the typing alone. *)
Lemma conv_typing_spine_refl {Γ T L U} :
  typing_spine Σ Γ T L U -> conv_typing_spine Γ T L L U.
Proof using Type.
  induction 1; [constructor|econstructor; eassumption|].
  econstructor; [eassumption| |eassumption]. apply cumul_Refl. eassumption.
Qed.

Lemma conv_typing_spine_app {Γ T L1 L1' T2 L2 L2' U} :
  conv_typing_spine Γ T L1 L1' T2 ->
  conv_typing_spine Γ T2 L2 L2' U ->
  conv_typing_spine Γ T (L1 ++ L2) (L1' ++ L2') U.
Proof using Type.
  induction 1 as [T|T T' sT args args' U0 hT hc hsp ih
                 |na A B sT hd hd' tl tl' U0 hprod hconv hsp ih]; cbn; intro h.
  - exact h.
  - exact (cts_cumul Γ T T' sT _ _ U hT hc (ih h)).
  - exact (cts_cons Γ na A B sT hd hd' _ _ U hprod hconv (ih h)).
Qed.

(* ========================================================================== *)
(** * The PREDICATE context                                                    *)
(*                                                                            *)
(*  The predicate context is [ind_predicate_context] instantiated at the        *)
(*  case's parameters and instance, exactly as the branch context is            *)
(*  [cstr_branch_context] instantiated at them, so sections 152 to 159 replay    *)
(*  for it.  They replay MORE CHEAPLY: the inductive's telescope is typed in    *)
(*  the declaration's environment with NO arities context and no [inds]         *)
(*  substitution, which is precisely what the hypothesis every consumer here    *)
(*  already carries says, so the split at the parameters is                     *)
(*  [subst_instance_app_ctx] and needs neither closedness nor                   *)
(*  [ctor_telescope_split].                                                     *)
(* ========================================================================== *)

(** The INDEX part of the predicate context, at two parameter lists and two
    instances, is a [conv_ctx_rel].  This is section 154's chain for the
    inductive's telescope instead of the constructor's, and the parameter
    relation is an argument so that the two instantiations a consumer needs, the
    one that moves both and the one that moves only the instance, are the same
    lemma. *)
Lemma ind_indices_rel_gen {Γ ind mdecl idecl u u'} (pars pars' : list term) :
  declared_inductive Σ ind mdecl idecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl) ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  wf_local Σ Γ ->
  conv_subslet (Σ := Σ) Γ (List.rev pars) (List.rev pars')
    ((ind_params mdecl)@[u]) ->
  conv_ctx_rel (Σ := Σ) Γ (inst_case_context pars u (ind_indices idecl))
                          (inst_case_context pars' u' (ind_indices idecl)).
Proof using All.
  intros isdecl wfΞ hassp cu cu' hui wfΓ hconvp.
  assert (look : lookup_env Σ.1 (inductive_mind ind)
                 = Some (InductiveDecl mdecl)).
  { pose proof (hd := isdecl.p1).
    unshelve eapply declared_minductive_to_gen in hd; tea. }
  (* the whole telescope, at the two instances, cut at the parameters *)
  pose proof (hrel := conv_ctx_rel_subst_instance
                        (ind_params mdecl ,,, ind_indices idecl) look wfΞ cu cu'
                        hui wfΓ).
  rewrite !PCUICUnivSubstitutionConv.subst_instance_app_ctx in hrel.
  set (Pu := (ind_params mdecl)@[u]) in *.
  set (Pu' := (ind_params mdecl)@[u']) in *.
  set (Iu := (ind_indices idecl)@[u]) in *.
  set (Iu' := (ind_indices idecl)@[u']) in *.
  assert (elen : #|Iu| = #|Iu'|) by (subst Iu Iu'; now len).
  destruct (All2_fold_app_inv Pu Pu' Iu Iu' elen hrel) as [hrelp hrelb0].
  assert (hrelb : conv_ctx_rel (Σ := Σ) (Γ ,,, Pu) Iu Iu').
  { eapply All2_fold_impl; [exact hrelb0|].
    intros Ξ0r Ξ1r d0 d1 hd. rewrite -app_context_assoc. exact hd. }
  (* well formedness at the two instances *)
  assert (wfIu : wf_local Σ (Γ ,,, Pu ,,, Iu)).
  { pose proof (h := wf_local_subst_instance_decl Σ
                       (ind_params mdecl ,,, ind_indices idecl)
                       (inductive_mind ind) (InductiveDecl mdecl) u wfΣ look
                       wfΞ cu).
    rewrite PCUICUnivSubstitutionConv.subst_instance_app_ctx in h.
    pose proof (h2 := wf_local_weaken wfΓ h).
    now rewrite app_context_assoc in h2. }
  assert (wfIu' : wf_local Σ (Γ ,,, Pu' ,,, Iu')).
  { pose proof (h := wf_local_subst_instance_decl Σ
                       (ind_params mdecl ,,, ind_indices idecl)
                       (inductive_mind ind) (InductiveDecl mdecl) u' wfΣ look
                       wfΞ cu').
    rewrite PCUICUnivSubstitutionConv.subst_instance_app_ctx in h.
    pose proof (h2 := wf_local_weaken wfΓ h).
    now rewrite app_context_assoc in h2. }
  assert (wfPu : wf_local Σ (Γ ,,, Pu)).
  { apply All_local_env_app_inv in wfIu as [w wrel]. exact w. }
  assert (wfPu' : wf_local Σ (Γ ,,, Pu')).
  { apply All_local_env_app_inv in wfIu' as [w wrel]. exact w. }
  (* the parameters, widened to the two-context form *)
  assert (hassPu : assumption_context Pu)
    by (subst Pu; exact (assumption_context_subst_instance u _ hassp)).
  assert (hcs2p : conv_subslet2 (Σ := Σ) Γ (List.rev pars) (List.rev pars')
                    Pu Pu')
    by exact (conv_subslet2_of_conv_subslet Pu Pu' wfΓ wfPu hassPu hrelp hconvp).
  assert (hccp : cumul_ctx Σ (Γ ,,, Pu') (Γ ,,, Pu))
    by exact (conv_ctx_rel_to_cumul_ctx_rev wfΓ wfPu' hrelp).
  assert (hccp' : cumul_ctx Σ (Γ ,,, Pu) (Γ ,,, Pu'))
    by exact (conv_ctx_rel_to_cumul_ctx wfΓ hrelp).
  assert (wfmix : wf_local Σ (Γ ,,, Pu ,,, Iu'))
    by exact (fst (context_cumulativity_wf_local hccp' wfPu wfIu')).
  exact (conv_ctx_rel_subst Iu Iu' wfΓ wfPu wfPu' wfIu wfmix hccp hcs2p hrelb).
Qed.

(** The instantiation the assembly needs first: BOTH the parameters and the
    instance move, from the constructor's to the case's. *)
Theorem pred_ctx_indices_rel (hsp : telescope_chain_app Σ)
    {Γ ind k u mdecl idecl cdecl args pars1 indices u'} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args
           : mkApps (tInd ind u') (pars1 ++ indices) ->
  #|pars1| = ind_npars mdecl ->
  #|indices| = #|ind_indices idecl| ->
  conv_ctx_rel (Σ := Σ) Γ
    (inst_case_context (firstn (ind_npars mdecl) args) u (ind_indices idecl))
    (inst_case_context pars1 u' (ind_indices idecl)).
Proof using All.
  intros declc wfΞ hass wfΓ ht hlenp hleni.
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  destruct (branch_ctx_conv_subslet2 hsp declc wfΞ hass wfΓ ht hlenp hleni)
    as (cu & cu' & hui & hconvp & _).
  exact (ind_indices_rel_gen _ _ declc.p1 wfΞ hassp cu cu' hui wfΓ hconvp).
Qed.

(** And the one it needs second, where only the INSTANCE moves: the case's own
    parameters on both sides, the relation being reflexivity there. *)
Corollary pred_ctx_indices_rel_ui (hsp : telescope_chain_app Σ)
    {Γ ind k u mdecl idecl cdecl args pars1 indices u'} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args
           : mkApps (tInd ind u') (pars1 ++ indices) ->
  #|pars1| = ind_npars mdecl ->
  #|indices| = #|ind_indices idecl| ->
  conv_ctx_rel (Σ := Σ) Γ
    (inst_case_context pars1 u (ind_indices idecl))
    (inst_case_context pars1 u' (ind_indices idecl)).
Proof using All.
  intros declc wfΞ hass wfΓ ht hlenp hleni.
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  destruct (branch_ctx_conv_subslet2 hsp declc wfΞ hass wfΓ ht hlenp hleni)
    as (cu & cu' & hui & hconvp & _).
  exact (ind_indices_rel_gen _ _ declc.p1 wfΞ hassp cu cu' hui wfΓ
           (conv_subslet_refl (conv_subslet_right hconvp))).
Qed.

(** ** The [ctx_inst] bridge

    [on_cindices] presents the declared indices as a [ctx_inst] over the
    REVERSED index telescope, and that walk substitutes the preceding entries one
    at a time, by [subst_telescope].  What a consumer of an index's TYPE needs is
    the other presentation: the telescope's own declaration with the whole
    accumulated substitution applied, which is what [subslet_nth_error] reads off
    a [subslet].  [PCUICCasePredicate.ctx_inst_context_subst] and
    [ctx_inst_subslet] are the bridge between the two, and the one thing they ask
    for that this branch did not have is the [wf_local] of the index telescope
    LIFTED over the constructor's arguments, which is [weakening_wf_local] of the
    standing hypothesis past [cstr_args]. *)
Lemma ind_indices_wf_local_lift {ind k mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local (Σ.1, ind_universes mdecl)
    (arities_context (ind_bodies mdecl) ,,, ind_params mdecl ,,, cstr_args cdecl
       ,,, lift_context #|cstr_args cdecl| 0 (ind_indices idecl)).
Proof using wfΣ.
  intros declc wfΞ.
  assert (wfi : wf_local (Σ.1, ind_universes mdecl)
                  (arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                     ,,, ind_indices idecl)).
  { pose proof (h := weaken_wf_local (Σ := (Σ.1, ind_universes mdecl))
                       (arities_context (ind_bodies mdecl))
                       (wf_arities_context declc.p1.p1) wfΞ).
    now rewrite app_context_assoc in h. }
  exact (weakening_wf_local (Σ := (Σ.1, ind_universes mdecl))
           (Γ := arities_context (ind_bodies mdecl) ,,, ind_params mdecl)
           (Γ' := ind_indices idecl) (Γ'' := cstr_args cdecl)
           wfi (ctor_decl_wf_local declc)).
Qed.

(** The declared indices, as a substitution for the inductive's index telescope
    lifted over the constructor's arguments.  Every index's TYPE is then the
    telescope's own, by [PCUICSubslet.subslet_nth_error], which is the
    presentation [cumul_App] and the [conv_subslet]s want. *)
Theorem cstr_indices_spine {ind k mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  ∑ σ,
    context_subst (lift_context #|cstr_args cdecl| 0 (ind_indices idecl))
      (cstr_indices cdecl) σ
    × subslet (Σ.1, ind_universes mdecl)
        (arities_context (ind_bodies mdecl) ,,, ind_params mdecl
           ,,, cstr_args cdecl)
        σ (lift_context #|cstr_args cdecl| 0 (ind_indices idecl)).
Proof using wfΣ.
  intros declc wfΞ.
  destruct (on_declared_constructor declc) as [[oni oib] [cunivs [_ onc]]].
  assert (ci1 : ctx_inst (typing (Σ.1, ind_universes mdecl))
                  (arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                     ,,, cstr_args cdecl)
                  (cstr_indices cdecl)
                  (List.rev (lift_context #|cstr_args cdecl| 0
                               (ind_indices idecl)))).
  { eapply ctx_inst_impl; [exact onc.(on_cindices)|].
    intros t T h. exact (unlift_TermTyp h). }
  exists (ctx_inst_sub ci1).
  split; [exact (ctx_inst_context_subst ci1)|].
  exact (ctx_inst_subslet (ind_indices_wf_local_lift declc wfΞ) ci1).
Qed.

(** A [context_subst] survives a substitution.  This is the half of upstream's
    [PCUICSpine.spine_subst_subst] that needs no typing: the relation reads only
    the DEFINITIONS, and at one of them the two sides agree by [distr_subst],
    the accumulated list having the length of the context. *)
Lemma context_subst_subst_image (ss : list term) (Δ : context) {args σ} :
  context_subst Δ args σ ->
  context_subst (subst_context ss 0 Δ) (map (subst0 ss) args) (map (subst0 ss) σ).
Proof using Type.
  induction 1 as [|Δ args σ na t a h ih|Δ args σ na b t h ih].
  - constructor.
  - rewrite subst_context_snoc0 map_app. cbn [map].
    exact (context_subst_ass _ _ _ na (subst ss #|Δ| t) (subst0 ss a) ih).
  - pose proof (elen := context_subst_length h).
    rewrite subst_context_snoc0. cbn [map].
    rewrite (distr_subst ss σ b 0) Nat.add_0_r -elen.
    exact (context_subst_def _ _ _ na (subst ss #|Δ| b) (subst ss #|Δ| t) ih).
Qed.

(** ** The arithmetic

    Two cancellations identify the two presentations of the index telescope's
    types, and they cancel for two different reasons.  The ARGUMENT block of the
    substitution cancels against the [lift_context #|cstr_args|] that
    [on_cindices] carries: the lift is exactly what that block jumps over, which
    is why the invariant lifts at all.  The [inds] block cancels by CLOSEDNESS:
    [ind_indices] is typed under [ind_params] alone, so it mentions no inductive
    body and the block sits above every variable it has. *)
Lemma subst_app_lift_cancel (ss rest : list term) k t :
  subst (ss ++ rest) k (lift #|ss| k t) = subst rest k t.
Proof using Type.
  assert (e : #|ss| = (#|map (lift0 #|rest|) ss| + 0)%nat)
    by (rewrite length_map; lia).
  rewrite subst_app_decomp {}e.
  rewrite (simpl_subst_rec t (map (lift0 #|rest|) ss) 0 k k ltac:(lia) ltac:(lia)).
  now rewrite lift0_id.
Qed.

Lemma subst_context_lift_cancel (ss rest : list term) (Ξ : context) :
  subst_context (ss ++ rest) 0 (lift_context #|ss| 0 Ξ) = subst_context rest 0 Ξ.
Proof using Type.
  rewrite /subst_context /lift_context fold_context_k_compose.
  apply fold_context_k_ext. intros k t. cbn.
  apply subst_app_lift_cancel.
Qed.

Lemma subst_app_closed_cancel (l l' : list term) k t :
  closedn (k + #|l|) t -> subst (l ++ l') k t = subst l k t.
Proof using Type.
  intro hcl. rewrite subst_app_simpl. now rewrite (subst_closedn l' _ t hcl).
Qed.

Lemma subst_context_app_closed (l l' : list term) (Ξ : context) :
  closedn_ctx #|l| Ξ ->
  subst_context (l ++ l') 0 Ξ = subst_context l 0 Ξ.
Proof using Type.
  induction Ξ as [|d Ξ ih]; [reflexivity|].
  rewrite closedn_ctx_cons => /andb_and [hΞ hd].
  rewrite !subst_context_snoc0 (ih hΞ). f_equal.
  destruct d as [na [b|] T]; cbn in hd |- *; rewrite /subst_decl /map_decl /=.
  - move: hd => /andb_and [hb hT]. f_equal; [f_equal|].
    + apply subst_app_closed_cancel. rewrite Nat.add_comm. exact hb.
    + apply subst_app_closed_cancel. rewrite Nat.add_comm. exact hT.
  - f_equal. apply subst_app_closed_cancel. rewrite Nat.add_comm. exact hd.
Qed.

(** An instance commutes with a lift of the context, which is how the consumer
    meets the telescope: [cstr_indices_spine] lifts in the DECLARATION's
    environment and the instance is applied afterwards. *)
Lemma subst_instance_lift_context u n k (Ξ : context) :
  subst_instance u (lift_context n k Ξ) = lift_context n k (subst_instance u Ξ).
Proof using Type.
  rewrite /lift_context !fold_context_k_alt /subst_instance
          /subst_instance_context /map_context map_mapi mapi_map.
  apply mapi_ext. intros i d. len.
  destruct d as [na [b|] T]; rewrite /lift_decl /map_decl /=; f_equal; cbn;
    now rewrite subst_instance_lift.
Qed.

(** The two cancellations at once, which is the identity section 164 left. *)
Corollary subst_context_lift_app_closed (ss pars inds0 : list term) (Ξ : context) :
  closedn_ctx #|pars| Ξ ->
  subst_context ((ss ++ pars) ++ inds0) 0 (lift_context #|ss| 0 Ξ)
  = subst_context pars 0 Ξ.
Proof using Type.
  intro hcl.
  rewrite -app_assoc subst_context_lift_cancel.
  exact (subst_context_app_closed pars inds0 Ξ hcl).
Qed.

(** And at the inductive's index telescope, where the closedness is the standing
    hypothesis read through [closedn_ctx_app]. *)
Corollary ind_indices_subst_presentations {mdecl idecl} (u : Instance.t)
    (ss pars inds0 : list term) :
  closed_ctx (ind_params mdecl ,,, ind_indices idecl) ->
  #|pars| = #|ind_params mdecl| ->
  subst_context ((ss ++ pars) ++ inds0) 0
    (lift_context #|ss| 0 ((ind_indices idecl)@[u]))
  = subst_context pars 0 ((ind_indices idecl)@[u]).
Proof using Type.
  intros hcl hlen.
  apply subst_context_lift_app_closed.
  rewrite closedn_subst_instance_context hlen.
  move: hcl. rewrite closedn_ctx_app => /andb_and [_ h].
  now rewrite Nat.add_0_l in h.
Qed.

(** The identity in the shape the consumer meets it: the DECLARATION's
    presentation of the index telescope, instantiated and substituted, IS the
    inductive's telescope at the case's parameters.  This is the whole of what
    section 164 left, and it holds with no hypothesis about conversion and no
    axiom. *)
Corollary ind_indices_presentations {mdecl idecl} (u : Instance.t)
    (ss pars inds0 : list term) :
  closed_ctx (ind_params mdecl ,,, ind_indices idecl) ->
  #|pars| = #|ind_params mdecl| ->
  subst_context ((ss ++ pars) ++ inds0) 0
    (subst_instance u (lift_context #|ss| 0 (ind_indices idecl)))
  = subst_context pars 0 ((ind_indices idecl)@[u]).
Proof using Type.
  intros hcl hlen.
  rewrite subst_instance_lift_context.
  exact (ind_indices_subst_presentations u ss pars inds0 hcl hlen).
Qed.

(** With the lift amount as a separate argument, which is how a consumer that
    has two substitutions of the same length meets it: rewriting the length in
    place would clash between the two sides. *)
Corollary ind_indices_presentations_len {mdecl idecl} (u : Instance.t) n
    (ss pars inds0 : list term) :
  closed_ctx (ind_params mdecl ,,, ind_indices idecl) ->
  #|pars| = #|ind_params mdecl| -> n = #|ss| ->
  subst_context ((ss ++ pars) ++ inds0) 0
    (subst_instance u (lift_context n 0 (ind_indices idecl)))
  = subst_context pars 0 ((ind_indices idecl)@[u]).
Proof using Type.
  intros hcl hlen ->.
  exact (ind_indices_presentations u ss pars inds0 hcl hlen).
Qed.


Lemma assumption_context_lift_context n k (Ξ : context) :
  assumption_context Ξ -> assumption_context (lift_context n k Ξ).
Proof using Type.
  induction 1 as [|na t Ξ0 h ih]; [constructor|].
  rewrite lift_context_snoc0. now constructor.
Qed.

(** The branch type's index entries, as a RELATION: the declared indices at the
    constructor's parameters and instance against the same at the case's.  This
    is [conv_subslet2_of_subslet_decl] at the substitution [cstr_indices_spine]
    reads off [on_cindices], with section 165's identity turning the
    declaration's presentation of the index telescope into the inductive's. *)
Lemma cstr_indices_conv_rel {Γ ind k mdecl idecl cdecl u u' σ0 σ1}
    (pars pars' ss ss' : list term) :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  conv_subslet2 (Σ := Σ) Γ σ0 σ1
    ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                      ,,, cstr_args cdecl)@[u])
    ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                      ,,, cstr_args cdecl)@[u']) ->
  #|ss| = #|cstr_args cdecl| -> #|ss'| = #|cstr_args cdecl| ->
  #|pars| = #|ind_params mdecl| -> #|pars'| = #|ind_params mdecl| ->
  σ0 = (ss ++ List.rev pars) ++ inds (inductive_mind ind) u (ind_bodies mdecl) ->
  σ1 = (ss' ++ List.rev pars') ++ inds (inductive_mind ind) u' (ind_bodies mdecl) ->
  conv_subslet2 (Σ := Σ) Γ
    (List.rev (map (subst0 σ0) (subst_instance u (cstr_indices cdecl))))
    (List.rev (map (subst0 σ1) (subst_instance u' (cstr_indices cdecl))))
    (inst_case_context pars u (ind_indices idecl))
    (inst_case_context pars' u' (ind_indices idecl)).
Proof using All.
  intros declc wfΞ hass wfΓ cu cu' hcmp h hl hl' hp hp' e0 e1.
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  assert (look : lookup_env Σ.1 (inductive_mind ind)
                 = Some (InductiveDecl mdecl)).
  { pose proof (hd := declc.p1.p1).
    unshelve eapply declared_minductive_to_gen in hd; tea. }
  assert (hclp : closed_ctx (ind_params mdecl ,,, ind_indices idecl))
    by exact (closed_wf_local (Σ := (Σ.1, ind_universes mdecl)) wfΣ wfΞ).
  destruct (cstr_indices_spine declc wfΞ) as (σ & hcs & hsub).
  pose proof (hrel := conv_subslet2_of_subslet_decl _ look
                        (ctor_decl_wf_local declc) cu cu' hcmp wfΓ h _ _ hsub).
  (* the lists: the index telescope is let-free, so the substitution is the
     reversed spine *)
  rewrite (context_subst_assumption_rev
             (assumption_context_lift_context _ _ _ hassi) hcs) in hrel.
  rewrite /subst_instance /subst_instance_list in hrel.
  rewrite !map_rev in hrel.
  (* the contexts: section 165's identity *)
  rewrite e0 e1 in hrel.
  rewrite (ind_indices_presentations_len u #|cstr_args cdecl| ss (List.rev pars)
             (inds (inductive_mind ind) u (ind_bodies mdecl)) hclp
             ltac:(len; lia) (eq_sym hl)) in hrel.
  rewrite (ind_indices_presentations_len u' #|cstr_args cdecl| ss' (List.rev pars')
             (inds (inductive_mind ind) u' (ind_bodies mdecl)) hclp
             ltac:(len; lia) (eq_sym hl')) in hrel.
  rewrite e0 e1. exact hrel.
Qed.

(** ** Collapsing a weak-head reduction

    A [whred] between TYPED terms IS a conversion, at the type the subject has.
    Each step is (O2), [Whred1CumulSpecAtStatement], and subject reduction (O1)
    carries the type to the next, so the index never moves and [cumul_Trans]
    composes.  This is the ONE shape of chain that collapses, and it is why:
    a chain's steps carry sorts of their own, a reduction's do not.

    Both statements are named open statements of this development, and both are
    taken here as explicit hypotheses of the lemma rather than of the section, so
    that the file's own debt is unchanged; (O1) is moreover DERIVED, not assumed,
    from the hypotheses this file already carries
    ([Conversion/PCUICWhnfProgress.whred1_sr_from_named_debt]). *)
Lemma cumul_of_whred (hO2 : Whred1CumulSpecAtStatement Σ)
    (hSR : forall Γ t v A, Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t ⇝w v ->
             Σ ;;; Γ |- v : A)
    {Γ t u A} :
  Σ ;;; Γ |- t : A -> whred (Σ := Σ) Γ t u ->
  @cumulSpec0 cf typing Σ Γ Conv t u A.
Proof using wfΣ.
  intros ht h. induction h as [t|t v u st h ih] in A, ht |- *.
  - exact (cumul_Refl typing Σ Γ Conv t A ht).
  - eapply cumul_Trans;
      [exact (wf_local_closed_context (typing_wf_local ht))| |].
    + exact (hO2 Γ t v A ht st).
    + exact (ih A (hSR Γ t v A ht st)).
Qed.

(** [PCUICIndSpine.arity_spine_ind_concl] records the residual telescope and the
    LENGTH of the residual conclusion's spine.  What the scrutinee's entry needs
    (section 169) is its SORT, and the sort does not move along the walk: each
    step substitutes the telescope's outermost declaration away, and the
    substitution theorem carries a sorting through unchanged, [tSort s] being
    closed.  So the conclusion is sorted at the SAME sort it started at, which is
    what makes the two conversions composable. *)
Lemma arity_spine_ind_concl_sorted {Γ} (Δ : context) {ind u l args T0 sC} :
  wf_local Σ (Γ ,,, Δ) ->
  Σ ;;; Γ ,,, Δ |- mkApps (tInd ind u) l : tSort sC ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)) args T0 ->
  ∑ Δ' l',
    (T0 = it_mkProd_or_LetIn Δ' (mkApps (tInd ind u) l'))
    × wf_local Σ (Γ ,,, Δ')
    × (Σ ;;; Γ ,,, Δ' |- mkApps (tInd ind u) l' : tSort sC)
    × (context_assumptions Δ' + #|args| = context_assumptions Δ)%nat.
Proof using wfΣ.
  revert l args T0.
  induction Δ using ctx_length_rev_ind; intros l args T0 wfΔ hC sp.
  - cbn in sp.
    destruct (arity_spine_nonbinder sp
                (fun na a A B e => mkApps_tInd_not_tLetIn e)
                (fun na A B e => mkApps_tInd_not_tProd e)) as [-> ->].
    exists [], l. split; [reflexivity|]. split; [exact wfΔ|].
    split; [exact hC|reflexivity].
  - rename Γ0 into Δ. rename X into IH.
    assert (ectx : Γ ,,, (Δ ++ [d]) = (Γ ,, d) ,,, Δ)
      by (rewrite /app_context -app_assoc //).
    rewrite ectx in wfΔ, hC.
    rewrite it_mkProd_or_LetIn_app in sp.
    destruct d as [na [b|] ty]; cbn in sp |- *.
    + (* a definition *)
      depelim sp.
      * exists (Δ ++ [vdef na b ty]), l.
        rewrite it_mkProd_or_LetIn_app /=. split; [reflexivity|].
        rewrite ectx. split; [exact wfΔ|]. split; [exact hC|].
        cbn. rewrite context_assumptions_app /=. lia.
      * assert (hsub : subslet Σ Γ [b] [vdef na b ty]).
        { apply subslet_def_tip. now destruct l0 as (hb & _). }
        rewrite /subst1 subst_it_mkProd_or_LetIn subst_mkApps /= in sp.
        rewrite Nat.add_0_r in sp.
        pose proof (h := substitution (Γ := Γ) (Γ' := [vdef na b ty])
                           (Δ := Δ) hsub hC).
        rewrite subst_mkApps /= in h.
        destruct (IH (subst_context [b] 0 Δ) ltac:(len; lia) _ _ _
                    (substitution_wf_local hsub wfΔ) h sp)
          as (Δ' & l' & e & wf' & h' & hcount).
        exists Δ', l'. split; [exact e|]. split; [exact wf'|]. split; [exact h'|].
        rewrite context_assumptions_app /=.
        rewrite context_assumptions_subst_context in hcount. lia.
    + (* an assumption *)
      depelim sp.
      * exists (Δ ++ [vass na ty]), l.
        rewrite it_mkProd_or_LetIn_app /=. split; [reflexivity|].
        rewrite ectx. split; [exact wfΔ|]. split; [exact hC|].
        cbn. rewrite context_assumptions_app /=. lia.
      * assert (hsub : subslet Σ Γ [hd] [vass na ty])
          by exact (subslet_ass_tip t0).
        rewrite /subst1 subst_it_mkProd_or_LetIn subst_mkApps /= in sp.
        rewrite Nat.add_0_r in sp.
        pose proof (h := substitution (Γ := Γ) (Γ' := [vass na ty])
                           (Δ := Δ) hsub hC).
        rewrite subst_mkApps /= in h.
        destruct (IH (subst_context [hd] 0 Δ) ltac:(len; lia) _ _ _
                    (substitution_wf_local hsub wfΔ) h sp)
          as (Δ' & l' & e & wf' & h' & hcount).
        exists Δ', l'. split; [exact e|]. split; [exact wf'|]. split; [exact h'|].
        cbn. rewrite context_assumptions_app /=.
        rewrite context_assumptions_subst_context in hcount. lia.
Qed.

(** A telescope with no assumptions is sorted at its body's sort: a product
    would raise the sort, a let does not, and [PCUICValidity.type_LetIn_sort] is
    exactly that.  With the lemma above this turns a sorting of the
    CONSTRUCTOR's conclusion into a sorting of the type its spine ends at, which
    is what section 169 needs to compose the two conversions. *)
Lemma it_mkProd_or_LetIn_sort_letonly {Γ} (Δ : context) {C sC} :
  context_assumptions Δ = 0 ->
  wf_local Σ (Γ ,,, Δ) ->
  Σ ;;; Γ ,,, Δ |- C : tSort sC ->
  Σ ;;; Γ |- it_mkProd_or_LetIn Δ C : tSort sC.
Proof using wfΣ.
  revert Γ C.
  induction Δ using ctx_length_rev_ind; intros Γ0 C hass wfΔ hC.
  - exact hC.
  - rename Γ into Δ. rename X into IH.
    rewrite context_assumptions_app in hass.
    destruct d as [na [b|] ty]; cbn in hass; [|lia].
    assert (ectx : Γ0 ,,, (Δ ++ [vdef na b ty]) = (Γ0 ,, vdef na b ty) ,,, Δ)
      by (rewrite /app_context -app_assoc //).
    rewrite ectx in wfΔ, hC.
    rewrite it_mkProd_or_LetIn_app /=.
    pose proof (h := IH Δ ltac:(len; lia) (Γ0 ,, vdef na b ty) C
                       ltac:(lia) wfΔ hC).
    apply All_local_env_app_inv in wfΔ as [wfd _].
    destruct (All_local_env_tip wfd) as [_ hj].
    exact (type_LetIn_sort hj h).
Qed.

(** ** The constructor's conclusion over the inductive's telescope

    Gluing the two halves.  The conclusion's spine is the parameters' own
    variables followed by the declared indices, and the inductive's telescope is
    the parameters followed by the indices, so the substitution [subslet_app]
    builds is the declared indices' substitution on top of the reversed extended
    list.  The parameter half is [subslet_to_extended_list_k], the index half is
    [cstr_indices_spine], and they meet because substituting a context by its own
    variables is the lift that [cstr_indices_spine] already carries.  This is the
    input that sorts the conclusion, and through it the scrutinee's entry of the
    predicate context (sections 169 to 171). *)
Theorem cstr_concl_spine {ind k mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl) ->
  ∑ σ,
    context_subst (ind_params mdecl ,,, ind_indices idecl)
      (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl|
         ++ cstr_indices cdecl) σ
    × subslet (Σ.1, ind_universes mdecl)
        (arities_context (ind_bodies mdecl) ,,, ind_params mdecl
           ,,, cstr_args cdecl)
        σ (ind_params mdecl ,,, ind_indices idecl).
Proof using wfΣ.
  intros declc wfΞ hassp.
  (* the two closedness facts, from the standing well formedness *)
  pose proof (hcl := closed_wf_local (Σ := (Σ.1, ind_universes mdecl)) wfΣ wfΞ).
  rewrite closedn_ctx_app in hcl.
  move: hcl => /andb_and [hclp hcli]. rewrite Nat.add_0_l in hcli.
  (* the parameters alone are well formed *)
  pose proof (wfp := wfΞ).
  apply All_local_env_app_inv in wfp as [wfp _].
  (* the two halves *)
  pose proof (sp := subslet_to_extended_list_k
                      (Σ := (Σ.1, ind_universes mdecl))
                      (Γ := arities_context (ind_bodies mdecl))
                      (ind_params mdecl) (cstr_args cdecl)
                      hassp hclp wfp (wf_arities_context declc.p1.p1)
                      (ctor_decl_wf_local declc)).
  destruct (cstr_indices_spine declc wfΞ) as (σi & hcsi & hsli).
  assert (hlensi : #|σi| = #|ind_indices idecl|).
  { pose proof (h := context_subst_length hcsi). len in h. exact (eq_sym h). }
  assert (hlenp : #| to_extended_list_k (ind_params mdecl) #|cstr_args cdecl| |
                  = context_assumptions (ind_params mdecl)).
  { rewrite /to_extended_list_k. len. }
  exists (σi ++ List.rev (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl|)).
  split.
  - (* the [context_subst], one block at a time *)
    apply context_subst_app_inv.
    rewrite (skipn_all_app_eq _ _ _ (eq_sym hlensi))
      (firstn_app_left _ _ _ (eq_sym hlensi)).
    rewrite (firstn_app_left _ _ _ (eq_sym hlenp))
      (skipn_all_app_eq _ _ _ (eq_sym hlenp)).
    split.
    + rewrite (subst_context_to_extended_list_k_lift (ind_params mdecl)
                 (ind_indices idecl) #|cstr_args cdecl| hassp hcli).
      exact hcsi.
    + apply (context_subst_assumption hassp).
      rewrite hlenp. exact (assumption_context_len hassp).
  - (* and the [subslet], the same way *)
    apply subslet_app; [|exact sp].
    rewrite (subst_context_to_extended_list_k_lift (ind_params mdecl)
               (ind_indices idecl) #|cstr_args cdecl| hassp hcli).
    exact hsli.
Qed.
(** ** The conclusion's sort

    The head of the constructor's conclusion is the inductive's own variable of
    [arities_context], and its declaration carries the inductive's arity
    unchanged, the arity being closed so that the lift [type_Rel] applies is the
    identity. *)
Lemma cstr_concl_head_typed {ind k mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  (Σ.1, ind_universes mdecl) ;;;
    arities_context (ind_bodies mdecl) ,,, ind_params mdecl ,,, cstr_args cdecl
    |- cstr_concl_head mdecl (inductive_ind ind) cdecl : ind_type idecl.
Proof using wfΣ.
  intros declc.
  pose proof (wfΘ := ctor_decl_wf_local declc).
  pose proof (hi := nth_error_Some_length declc.p1.p2).
  assert (hnth : nth_error
      (arities_context (ind_bodies mdecl) ,,, ind_params mdecl
         ,,, cstr_args cdecl)
      (#|ind_bodies mdecl| - S (inductive_ind ind) + #|ind_params mdecl|
         + #|cstr_args cdecl|)
    = Some {| decl_name := {| binder_name := nNamed (ind_name idecl);
                              binder_relevance := rel_of_Type |};
              decl_body := None; decl_type := ind_type idecl |}).
  { rewrite /app_context nth_error_app_ge; [len; lia|].
    rewrite nth_error_app_ge; [len; lia|].
    replace (#|ind_bodies mdecl| - S (inductive_ind ind) + #|ind_params mdecl|
               + #|cstr_args cdecl| - #|cstr_args cdecl| - #|ind_params mdecl|)
      with (#|ind_bodies mdecl| - S (inductive_ind ind)) by (len; lia).
    apply nth_error_arities_context.
    rewrite -(nth_error_rev _ _ hi). exact declc.p1.p2. }
  pose proof (hcl := declared_inductive_closed (wfΣ := wfΣ) declc.p1).
  move: hcl => /andb_and [/andb_and [/andb_and [hcla _] _] _].
  pose proof (h := type_Rel (Σ.1, ind_universes mdecl) _ _ _ wfΘ hnth).
  cbn in h. rewrite (lift_closed _ 0 _ hcla) in h. exact h.
Qed.

(** And the conclusion itself is sorted at the inductive's own sort: it is the
    head applied to the FULL spine of the inductive's telescope, by
    [cstr_concl_spine], and [ind_arity_eq] says the arity ends at
    [tSort (ind_sort idecl)] after exactly that telescope. *)
Theorem cstr_concl_sorted {ind k mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl) ->
  (Σ.1, ind_universes mdecl) ;;;
    arities_context (ind_bodies mdecl) ,,, ind_params mdecl ,,, cstr_args cdecl
    |- cstr_concl mdecl (inductive_ind ind) cdecl : tSort (ind_sort idecl).
Proof using wfΣ.
  intros declc wfΞ hassp.
  destruct (on_declared_constructor declc) as [[oni oib] _].
  destruct (cstr_concl_spine declc wfΞ hassp) as (σ & hcs & hsl).
  pose proof (wfΘ := ctor_decl_wf_local declc).
  (* the sort is well formed: the arity is typed, and its body is the sort *)
  destruct (onArity oib) as (_ & s & hs & _). cbn in hs.
  rewrite oib.(ind_arity_eq) in hs.
  destruct (it_mkProd_or_LetIn_body (Σ := (Σ.1, ind_universes mdecl))
              _ _ _ _ hs) as (T' & hT').
  destruct (it_mkProd_or_LetIn_body (Σ := (Σ.1, ind_universes mdecl))
              _ _ _ _ hT') as (T'' & hT'').
  pose proof (wfsort := inversion_Sort_wf hT'').
  (* and the spine of the telescope walks the arity down to it *)
  rewrite /cstr_concl.
  refine (type_arity_spine (Σ := (Σ.1, ind_universes mdecl))
            (cstr_concl_head_typed declc) _).
  rewrite oib.(ind_arity_eq) -it_mkProd_or_LetIn_app.
  refine (arity_spine_it_mkProd_or_LetIn_sort (s := σ) wfsort _).
  refine {| spine_dom_wf := wfΘ; spine_codom_wf := _;
            inst_ctx_subst := hcs; inst_subslet := hsl |}.
  exact (weaken_wf_local (Σ := (Σ.1, ind_universes mdecl)) _ wfΘ wfΞ).
Qed.
(** ** The conclusion's sort, in the case's environment

    Three standard moves take the declaration's judgement to the case's: the
    instance, the [inds] substitution that replaces the arities' variables by
    the inductives themselves, and the weakening under the ambient context.  A
    sort is closed, so it survives all three as [(ind_sort idecl)@[u]], and the
    context the middle one produces is [ctor_telescope] by definition. *)
Lemma it_mkProd_or_LetIn_body_inj (Δ : context) {A B} :
  it_mkProd_or_LetIn Δ A = it_mkProd_or_LetIn Δ B -> A = B.
Proof using Type.
  induction Δ as [|d Δ ih] in A, B |- *; cbn; [auto|].
  intro h. apply ih in h. destruct d as [na [b|] ty]; cbn in h; now noconf h.
Qed.

(** [type_of_constructor_shape] of PCUICConstructSpine.v records the telescope
    and the SPINE of the conclusion; what the transport needs is the conclusion
    itself, before it is read as an application, so the same computation is done
    here and stopped one step earlier. *)
Lemma type_of_constructor_body {ind k u mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  type_of_constructor mdecl cdecl (ind, k) u
  = it_mkProd_or_LetIn (ctor_telescope ind mdecl cdecl u)
      (subst (inds (inductive_mind ind) u (ind_bodies mdecl))
         #|ind_params mdecl ,,, cstr_args cdecl|
         (subst_instance u (cstr_concl mdecl (inductive_ind ind) cdecl))).
Proof using wfΣ.
  intros declc.
  destruct (on_declared_constructor declc) as [[oni oib] [cunivs [_ onc]]].
  unfold type_of_constructor, ctor_telescope. cbn [fst snd].
  rewrite onc.(cstr_eq) -it_mkProd_or_LetIn_app.
  rewrite subst_instance_it_mkProd_or_LetIn subst_it_mkProd_or_LetIn.
  now rewrite Nat.add_0_r; len.
Qed.

Theorem ctor_concl_sorted {Γ ind k u mdecl idecl cdecl C} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  wf_local Σ Γ ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl) ->
  type_of_constructor mdecl cdecl (ind, k) u
    = it_mkProd_or_LetIn (ctor_telescope ind mdecl cdecl u) C ->
  Σ ;;; Γ ,,, ctor_telescope ind mdecl cdecl u
    |- C : tSort (ind_sort idecl)@[u].
Proof using wfΣ.
  intros declc cu wfΓ wfΞ hassp heq.
  rewrite (type_of_constructor_body declc) in heq.
  apply it_mkProd_or_LetIn_body_inj in heq. subst C.
  pose proof (h0 := cstr_concl_sorted declc wfΞ hassp).
  rewrite -app_context_assoc in h0.
  pose proof (h1 := instantiate_minductive
                      (mind := inductive_mind ind) (mdecl := mdecl)
                      declc.p1.p1 cu h0).
  rewrite subst_instance_app_ctx in h1.
  rewrite -(app_context_nil_l
              ((arities_context (ind_bodies mdecl))@[u]
                 ,,, (ind_params mdecl ,,, cstr_args cdecl)@[u])) in h1.
  rewrite app_context_assoc in h1.
  pose proof (h2 := substitution
                      (s := inds (inductive_mind ind) u (ind_bodies mdecl))
                      (subslet_inds declc.p1 cu) h1).
  rewrite app_context_nil_l in h2. cbn in h2.
  rewrite subst_instance_length in h2.
  rewrite /ctor_telescope. exact (weaken_ctx Γ wfΓ h2).
Qed.

(** ** Where the constructor's spine ends, and at which sort

    Section 169's missing input, assembled.  The spine of a constructor
    application consumes every assumption of the constructor's telescope, so
    what is left of the telescope at the end of the walk is let-only, and a
    let-only telescope over a sorted body is sorted at the SAME sort
    ([it_mkProd_or_LetIn_sort_letonly]).  The body is the inductive applied to
    the residual spine, sorted at [(ind_sort idecl)@[u]] by [ctor_concl_sorted],
    and the sort does not move along the walk.  So the type the constructor's
    arity spine ends at is sorted at the inductive's own sort, which is the sort
    the [cumul_Ind] congruence of the scrutinee's entry is built at. *)
Corollary ctor_spine_end_sorted {Γ ind k u mdecl idecl cdecl args T0 l} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  wf_local Σ Γ ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl) ->
  type_of_constructor mdecl cdecl (ind, k) u
    = it_mkProd_or_LetIn (ctor_telescope ind mdecl cdecl u)
        (mkApps (tInd ind u) l) ->
  #|args| = context_assumptions (ctor_telescope ind mdecl cdecl u) ->
  arity_spine (Σ := Σ) Γ
    (it_mkProd_or_LetIn (ctor_telescope ind mdecl cdecl u)
       (mkApps (tInd ind u) l)) args T0 ->
  Σ ;;; Γ |- T0 : tSort (ind_sort idecl)@[u].
Proof using wfΣ.
  intros declc cu wfΓ wfΞ hassp heq hlen sp.
  pose proof (hC := ctor_concl_sorted declc cu wfΓ wfΞ hassp heq).
  pose proof (wfΔ := ctor_telescope_wf_local declc cu wfΓ).
  destruct (arity_spine_ind_concl_sorted _ wfΔ hC sp)
    as (Δ' & l' & -> & wf' & h' & hcount).
  assert (hass0 : context_assumptions Δ' = 0) by lia.
  exact (it_mkProd_or_LetIn_sort_letonly Δ' hass0 wf' h').
Qed.

(** ** The inductive applied to a full spine, and its sort

    The other side of the scrutinee's entry: the type the ambient judgement
    gives the scrutinee is the inductive applied to the case's parameters and
    indices, and it too is sorted at the inductive's own sort.  The telescope is
    let-free by the standing restriction, so the [context_subst] any spine of the
    right length needs is [context_subst_assumption], and the [subslet] is the
    one the relation already carries. *)
Lemma ind_telescope_wf_local {Γ ind u mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  wf_local Σ (Γ ,,, (ind_params mdecl ,,, ind_indices idecl)@[u]).
Proof using wfΣ.
  intros decli cu wfΞ wfΓ.
  refine (weaken_wf_local _ wfΓ _).
  exact (wf_local_subst_instance_decl Σ _ (inductive_mind ind)
           (InductiveDecl mdecl) u wfΣ
           (declared_minductive_lookup_env (wfΣ := wfΣ) decli.p1) wfΞ cu).
Qed.

Lemma ind_sort_wf {Γ ind u mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  wf_local Σ Γ ->
  wf_sort Σ ((ind_sort idecl)@[u]).
Proof using wfΣ.
  intros decli cu wfΓ.
  destruct (validity_Ind wfΓ decli cu) as (_ & s0 & hs0 & _). cbn in hs0.
  rewrite (ind_type_arity decli) in hs0.
  destruct (it_mkProd_or_LetIn_body _ _ _ _ hs0) as (T' & hT').
  exact (inversion_Sort_wf hT').
Qed.

Lemma ind_app_sorted {Γ ind u mdecl idecl ss vals} :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  wf_local Σ Γ ->
  spine_subst (Σ := Σ) Γ vals ss
    ((ind_params mdecl ,,, ind_indices idecl)@[u]) ->
  Σ ;;; Γ |- mkApps (tInd ind u) vals : tSort ((ind_sort idecl)@[u]).
Proof using wfΣ.
  intros decli cu wfΓ sp.
  refine (type_arity_spine (type_Ind Σ Γ ind u mdecl idecl wfΓ decli cu) _).
  rewrite (ind_type_arity decli).
  exact (arity_spine_it_mkProd_or_LetIn_sort (ind_sort_wf decli cu wfΓ) sp).
Qed.

(** The spine substitution any full spine of the let-free telescope provides. *)
Lemma ind_telescope_spine_subst {Γ ind u mdecl idecl vals} :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  subslet Σ Γ (List.rev vals) ((ind_params mdecl ,,, ind_indices idecl)@[u]) ->
  #|vals| = context_assumptions (ind_params mdecl ,,, ind_indices idecl) ->
  spine_subst (Σ := Σ) Γ vals (List.rev vals)
    ((ind_params mdecl ,,, ind_indices idecl)@[u]).
Proof using wfΣ.
  intros decli cu wfΞ hass wfΓ hsub hlen.
  assert (hassu : assumption_context
                    ((ind_params mdecl ,,, ind_indices idecl)@[u]))
    by exact (assumption_context_subst_instance u _ hass).
  refine {| spine_dom_wf := wfΓ;
            spine_codom_wf := ind_telescope_wf_local decli cu wfΞ wfΓ;
            inst_ctx_subst := context_subst_assumption hassu _;
            inst_subslet := hsub |}.
  rewrite hlen (assumption_context_len hass). len.
Qed.

(** ** The constructor application's entry

    Section 156's other entry: the scrutinee against the constructor
    application [case_branch_type] writes, which is the same constructor at the
    CASE's parameters and instance.  [cumul_Construct] compares the two heads and
    [conv_arity_spine_of_conv_subslet] walks the parameters down the
    constructor's own telescope, the ARGUMENT block being untouched and so
    carried by the trailing block of that lemma. *)
Theorem construct_app_conv_pars (hsp : telescope_chain_app Σ)
    {Γ ind k u mdecl idecl cdecl args pars1 indices u'} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args
           : mkApps (tInd ind u') (pars1 ++ indices) ->
  #|pars1| = ind_npars mdecl ->
  #|indices| = #|ind_indices idecl| ->
  ∑ T vals,
    (@cumulSpec0 cf typing Σ Γ Conv
       (mkApps (tConstruct ind k u) args)
       (mkApps (tConstruct ind k u') (pars1 ++ skipn (ind_npars mdecl) args)) T)
    × (Σ ;;; Γ |- T : tSort ((ind_sort idecl)@[u]))
    × whred (Σ := Σ) Γ T (mkApps (tInd ind u) vals)
    × (#|vals| = context_assumptions (ind_params mdecl ,,, ind_indices idecl))
    × consistent_instance_ext Σ (ind_universes mdecl) u
    × consistent_instance_ext Σ (ind_universes mdecl) u'
    × cmp_universe_instance (compare_universe Σ Conv) u u'
    × (((u' = u) × (vals = pars1 ++ indices))
       + conv_subslet (Σ := Σ) Γ (List.rev vals) (List.rev (pars1 ++ indices))
           ((ind_params mdecl ,,, ind_indices idecl)@[u])).
Proof using All.
  intros declc wfΞ hass wfΓ ht hlenp hleni.
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  destruct (on_declared_inductive declc.p1) as [oni oib].
  pose proof (hnp := onNpars oni).
  assert (hclp : closed_ctx (ind_params mdecl))
    by exact (closed_wf_local (Σ := (Σ.1, ind_universes mdecl)) wfΣ (onParams oni)).
  destruct (construct_ind_spine_conv hsp declc wfΞ hass wfΓ ht)
    as (_ & cu & Δ & l & ss & heq & (T0 & sp) & hcs & _ & heqΔ
        & hlenl & _ & _ & _ & hdisj).
  destruct (branch_ctx_conv_subslet2 hsp declc wfΞ hass wfΓ ht hlenp hleni)
    as (_ & cu' & hui & hconvp & _).
  (* the sort at which the spine ends, and the conclusion it reduces to: both
     read off the telescope BEFORE it is split, since that is the form
     [ctor_spine_end_sorted] and [arity_spine_whred_concl] meet it in *)
  pose proof (hlenargs0 := context_subst_assumptions_length hcs).
  assert (hT0 : Σ ;;; Γ |- T0 : tSort ((ind_sort idecl)@[u])).
  { refine (ctor_spine_end_sorted (args := args) declc cu wfΓ wfΞ hassp _ _ _).
    - rewrite /ctor_telescope -heqΔ. exact heq.
    - rewrite /ctor_telescope -heqΔ. lia.
    - rewrite /ctor_telescope -heqΔ. exact sp. }
  destruct (arity_spine_whred_concl Δ (eq_sym hlenargs0) sp)
    as (s1 & hcs1 & hred0).
  rewrite (context_subst_fun hcs1 hcs) in hred0.
  assert (hlenvals : #|map (subst0 ss) l|
                     = context_assumptions (ind_params mdecl ,,, ind_indices idecl))
    by (rewrite length_map; exact hlenl).
  (* the telescope, split at the parameters *)
  assert (heqΔ' : Δ = (ind_params mdecl)@[u]
                      ,,, (cstr_branch_context ind mdecl cdecl)@[u]).
  { rewrite heqΔ. exact (ctor_telescope_split hclp hassp cu). }
  clear heqΔ. subst Δ.
  set (Pu := (ind_params mdecl)@[u]) in *.
  set (Ξu := (cstr_branch_context ind mdecl cdecl)@[u]) in *.
  assert (hassPu : assumption_context Pu)
    by exact (assumption_context_subst_instance u _ hassp).
  (* the spine, cut at the parameters *)
  pose proof (hlenargs := context_subst_assumptions_length hcs).
  rewrite context_assumptions_app in hlenargs.
  assert (hcap : context_assumptions Pu = ind_npars mdecl)
    by (subst Pu; rewrite context_assumptions_subst_instance; lia).
  set (pars0 := firstn (ind_npars mdecl) args) in *.
  set (aa := skipn (ind_npars mdecl) args) in *.
  assert (eargs : args = pars0 ++ aa)
    by (subst pars0 aa; symmetry; apply firstn_skipn).
  assert (hlen1 : #|pars0| = context_assumptions Pu).
  { subst pars0. rewrite hcap length_firstn. lia. }
  assert (hlen2 : #|pars0| = #|pars1|) by (rewrite hlen1 hcap; lia).
  rewrite it_mkProd_or_LetIn_app in sp.
  rewrite eargs in sp.
  (* the congruence *)
  pose proof (hspine := conv_arity_spine_of_conv_subslet Pu hassPu hlen1 hlen2
                          hconvp sp).
  exists T0, (map (subst0 ss) l).
  refine (_, (hT0, (hred0, (hlenvals, (cu, (cu', (hui, _))))))).
  - rewrite eargs.
    refine (cumul_mkApps_conv_arity_spine hspine _ _ _).
    rewrite -it_mkProd_or_LetIn_app -heq.
    exact (cumul_Construct typing Σ Γ Conv ind k u u' mdecl idecl cdecl wfΓ declc
             cu cu' hui).
  - destruct hdisj as [[-> e]|(_ & _ & hcv & _)];
      [left; split; [reflexivity|now rewrite e]|right; exact hcv].
Qed.

(** ** The scrutinee's entry, at the AMBIENT type

    Section 169's finish line.  [construct_app_conv_pars] relates the two
    constructor applications at [T], the type its arity spine ends at, and the
    entry of the predicate context needs them related at the type the ambient
    judgement gives the scrutinee.  Only [cumul_Cumul] moves the type index, and
    it asks for a conversion of the two TYPES at one sort.  That sort is the
    inductive's own: [T] is sorted there by [ctor_spine_end_sorted],
    [cumul_of_whred] collapses the reduction from [T] to its weak head normal
    form at that same sort because a reduction's steps are all at the subject's
    one type, and the normal form is compared to the ambient type by
    [cumul_Ind] and the spine congruence, which live at
    [ind_type idecl @[u]], that is at [tSort ((ind_sort idecl)@[u])] once the
    telescope is walked down. *)
Corollary construct_app_conv_ambient (hsp : telescope_chain_app Σ)
    (hO2 : Whred1CumulSpecAtStatement Σ)
    (hSR : forall Γ t v A, Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t ⇝w v ->
             Σ ;;; Γ |- v : A)
    {Γ ind k u mdecl idecl cdecl args pars1 indices u'} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args
           : mkApps (tInd ind u') (pars1 ++ indices) ->
  #|pars1| = ind_npars mdecl ->
  #|indices| = #|ind_indices idecl| ->
  @cumulSpec0 cf typing Σ Γ Conv
    (mkApps (tConstruct ind k u) args)
    (mkApps (tConstruct ind k u') (pars1 ++ skipn (ind_npars mdecl) args))
    (mkApps (tInd ind u') (pars1 ++ indices)).
Proof using All.
  intros declc wfΞ hass wfΓ ht hlenp hleni.
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  destruct (on_declared_inductive declc.p1) as [oni _].
  pose proof (hnp := onNpars oni).
  destruct (construct_app_conv_pars hsp declc wfΞ hass wfΓ ht hlenp hleni)
    as (T & vals & hcv & hT & hred & hlenvals & cu & cu' & hui & hdisj).
  (* the reduction collapses, at the sort the conclusion is sorted at *)
  pose proof (hcw := cumul_of_whred hO2 hSR hT hred).
  assert (hTT' : @cumulSpec0 cf typing Σ Γ Cumul T
                   (mkApps (tInd ind u) vals) (tSort ((ind_sort idecl)@[u])))
    by exact (cumul_Sym typing Σ Γ Cumul _ _ _
                (cumul_Sym typing Σ Γ Conv _ _ _ hcw)).
  assert (hTA : @cumulSpec0 cf typing Σ Γ Cumul T
                  (mkApps (tInd ind u') (pars1 ++ indices))
                  (tSort ((ind_sort idecl)@[u]))).
  { destruct hdisj as [[-> ->]|hconv]; [exact hTT'|].
    assert (hlenΞ : #|vals| = context_assumptions
                      ((ind_params mdecl ,,, ind_indices idecl)@[u]))
      by (rewrite hlenvals; now rewrite context_assumptions_subst_instance).
    assert (hlen2 : #|vals| = #|pars1 ++ indices|).
    { rewrite hlenvals context_assumptions_app hnp length_app hlenp hleni.
      rewrite (assumption_context_len hassi). lia. }
    pose proof (ssp := ind_telescope_spine_subst declc.p1 cu wfΞ hass wfΓ
                         (conv_subslet_left hconv) hlenvals).
    pose proof (harsp := arity_spine_it_mkProd_or_LetIn_sort
                           (ind_sort_wf declc.p1 cu wfΓ) ssp).
    rewrite -(app_nil_r vals) in harsp.
    pose proof (hcas := conv_arity_spine_of_conv_subslet _
                          (assumption_context_subst_instance u _ hass)
                          hlenΞ hlen2 hconv harsp).
    rewrite !app_nil_r in hcas.
    refine (cumul_Trans typing Σ Γ Cumul _ _ _ _
              (wf_local_closed_context wfΓ) hTT' _).
    refine (cumul_mkApps_conv_arity_spine hcas _ _ _).
    rewrite -(ind_type_arity declc.p1).
    exact (cumul_Ind typing Σ Γ Cumul ind u u' mdecl idecl wfΓ declc.p1
             cu cu' hui). }
  assert (hA : Σ ;;; Γ |- mkApps (tInd ind u') (pars1 ++ indices)
                 : tSort ((ind_sort idecl)@[u]))
    by exact (snd (cumulSpec0_typing Σ wfΣ gaps Γ Cumul _ _ _ hTA)).
  exact (cumul_Cumul typing Σ Γ Conv _ _ T _ _ hcv hA hTA).
Qed.

(** ** The predicate spine

    The second component of [branch_spine_subst_stmt].  The predicate's own
    spine, the case's indices followed by the scrutinee, instantiates the
    predicate context: that is [PCUICCasePredicate.case_predicate_spine_subst],
    which is DISCHARGED on this branch, and its premises are exactly the
    [case_side_conditions] and the scrutinee's typing that the statement
    carries.  With it the applied predicate is sorted at the predicate's own
    sort, by the same [arity_spine] that sorts any applied telescope. *)
Lemma type_it_mkLambda_or_LetIn (Δ : context) :
  forall Γ t T, Σ ;;; Γ ,,, Δ |- t : T ->
    Σ ;;; Γ |- it_mkLambda_or_LetIn Δ t : it_mkProd_or_LetIn Δ T.
Proof using Type.
  induction Δ using ctx_length_rev_ind; intros Γ0 t T h.
  - exact h.
  - rename Γ into Δ. rename X into IH.
    assert (ectx : Γ0 ,,, (Δ ++ [d]) = (Γ0 ,, d) ,,, Δ)
      by (rewrite /app_context -app_assoc //).
    rewrite ectx in h.
    pose proof (h1 := IH Δ ltac:(len; lia) (Γ0 ,, d) t T h).
    rewrite it_mkLambda_or_LetIn_app it_mkProd_or_LetIn_app.
    destruct (All_local_env_tip (typing_wf_local h1)) as [_ hj].
    destruct d as [na [b|] ty]; cbn in hj |- *.
    + exact (type_LetIn Σ Γ0 na b ty _ _ hj h1).
    + exact (type_Lambda Σ Γ0 na ty _ _ hj h1).
Qed.

Theorem pred_spine_typed {Γ ci p c indices ps mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  (Σ ;;; Γ |- ptm : it_mkProd_or_LetIn predctx (tSort ps))
  × (Σ ;;; Γ |- mkApps ptm (indices ++ [c]) : tSort ps)
  × ∑ sP, spine_subst (Σ := Σ) Γ (indices ++ [c]) sP predctx.
Proof using wfΣ.
  intros predctx ptm wfΓ decli hside hc hret.
  destruct (case_predicate_spine_subst Γ ci p c indices ps mdecl idecl
              wfΓ decli hside hc) as (sP & spP).
  pose proof (hptm := type_it_mkLambda_or_LetIn predctx Γ _ _ hret).
  refine (hptm, (_, (sP; spP))).
  refine (type_arity_spine hptm _).
  exact (arity_spine_it_mkProd_or_LetIn_sort (typing_wf_sort wfΣ hret) spP).
Qed.

(** ** Splitting a spine at a block

    The predicate's spine is the case's indices followed by the scrutinee, and
    the two blocks move for different reasons: the indices by the relation over
    the index telescope, the scrutinee by [construct_app_conv_ambient].  So the
    [arity_spine] has to be cut in two, and for a LET-FREE block the cut is
    canonical: the walk consumes one argument per declaration, so when the
    arguments of the first block run out the telescope is exhausted.  (With lets
    it would not be: a definition is consumed without an argument, so where the
    walk stands after a given number of arguments is not determined.) *)
Lemma arity_spine_split {Γ} (Ξ : context) :
  forall C args aa T,
    assumption_context Ξ ->
    #|args| = context_assumptions Ξ ->
    arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Ξ C) (args ++ aa) T ->
    arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Ξ C) args
      (subst0 (List.rev args) C)
    × arity_spine (Σ := Σ) Γ (subst0 (List.rev args) C) aa T.
Proof using Type.
  induction Ξ using ctx_length_rev_ind; intros C args aa T hass hlen sp.
  - cbn in hlen. destruct args as [|a args]; [|discriminate hlen].
    cbn [List.app List.rev] in sp |- *. rewrite subst_empty.
    split; [constructor|exact sp].
  - rename Γ0 into Ξ. rename X into IH.
    rewrite context_assumptions_app in hlen.
    destruct d as [na [b|] A];
      [exfalso; exact (assumption_context_snoc_def hass)|].
    cbn in hlen.
    destruct args as [|a args0]; [cbn in hlen; lia|].
    assert (hassΞ : assumption_context Ξ)
      by exact (assumption_context_snoc_ass hass).
    assert (hlen0 : #|args0| = #|Ξ|)
      by (rewrite -(assumption_context_len hassΞ); cbn in hlen; lia).
    (* the residual type after a let-free block is the block substituted *)
    assert (ebody : subst0 (List.rev (a :: args0)) C
                    = subst0 (List.rev args0) (subst [a] #|Ξ| C)).
    { cbn [List.rev]. rewrite (subst_app_simpl (List.rev args0) [a] 0 C). len. }
    rewrite it_mkProd_or_LetIn_app in sp |- *. cbn in sp |- *.
    cbn [List.app] in sp.
    depelim sp.
    rewrite /subst1 subst_it_mkProd_or_LetIn in sp.
    destruct (IH (subst_context [a] 0 Ξ) ltac:(len; lia) _ args0 aa T
                (assumption_context_subst_ctx _ _ _ hassΞ)
                ltac:(rewrite context_assumptions_subst_context; cbn in hlen; lia)
                sp) as (sp1 & sp2).
    rewrite ebody. rewrite Nat.add_0_r in sp1, sp2.
    split; [|exact sp2].
    econstructor; [exact t|exact t0|].
    rewrite /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r. exact sp1.
Qed.

(** ** The branch relation's left list IS the constructor spine's

    Section 175's first plumbing step.  [branch_ctx_conv_subslet2] builds its
    left list from the SPINE of the constructor application, split at the
    parameters, but returned it only as the left-hand side of a relation, where
    nothing ties it to the substitution [construct_ind_spine_conv] hands its own
    caller.  It now returns the [context_subst] as well, and
    [PCUICContextSubst.context_subst_fun] closes the gap: a context is
    instantiated by a given spine in ONE way, so the two substitutions are the
    same, and the relation over the declared telescope can be restated at the
    caller's own. *)
Corollary branch_subst_is_ctor_spine (hsp : telescope_chain_app Σ)
    {Γ ind k u mdecl idecl cdecl args pars1 indices u' Δ s} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args
           : mkApps (tInd ind u') (pars1 ++ indices) ->
  #|pars1| = ind_npars mdecl ->
  #|indices| = #|ind_indices idecl| ->
  Δ = ctor_telescope ind mdecl cdecl u ->
  context_subst Δ args s ->
  ∑ ss0,
    (s = ss0 ++ List.rev (firstn (ind_npars mdecl) args))
    × (#|ss0| = #|cstr_args cdecl|)
    × context_subst
        (inst_case_context (firstn (ind_npars mdecl) args) u
           (cstr_branch_context ind mdecl cdecl))
        (skipn (ind_npars mdecl) args) ss0
    × conv_subslet2 (Σ := Σ) Γ s
        (mk_ctx_subst (inst_case_context pars1 u'
             (cstr_branch_context ind mdecl cdecl))
           (skipn (ind_npars mdecl) args) ++ List.rev pars1)
        (ctor_telescope ind mdecl cdecl u) (ctor_telescope ind mdecl cdecl u').
Proof using All.
  intros declc wfΞ hass wfΓ ht hlenp hleni -> hcs.
  destruct (branch_ctx_conv_subslet2 hsp declc wfΞ hass wfΓ ht hlenp hleni)
    as (_ & _ & _ & _ & ss0 & _ & _ & htel & hcs0 & hcstel).
  pose proof (e := context_subst_fun hcs hcstel).
  exists ss0. split; [exact e|].
  split.
  - pose proof (h := context_subst_length hcs0).
    rewrite inst_case_context_length cstr_branch_context_length in h.
    now symmetry.
  - split; [exact hcs0|]. rewrite e. exact htel.
Qed.

(** ** Route A: the constructor's index spine against the case's

    Section 175's second plumbing step.  [construct_ind_spine_conv] relates the
    two spines over the WHOLE of the inductive's telescope, parameters and
    indices at once; what the predicate context asks for is the index block
    alone, at the two telescopes the two parameter spines instantiate.
    [conv_subslet_app_inv] cuts the relation there, and the cut is exactly the
    two-context relation, because once the parameters are substituted the left
    side uses the constructor's and the right the case's.  The rest is the
    arithmetic of [firstn] and [skipn] against a reversed append. *)
Lemma conv_subslet_index_split {Γ} (P X : context) {u pars0 I0 pars1 I1} :
  #|I0| = #|X| -> #|I1| = #|X| ->
  conv_subslet (Σ := Σ) Γ (List.rev (pars0 ++ I0)) (List.rev (pars1 ++ I1))
    ((P ,,, X)@[u]) ->
  conv_subslet2 (Σ := Σ) Γ (List.rev I0) (List.rev I1)
    (subst_context (List.rev pars0) 0 X@[u])
    (subst_context (List.rev pars1) 0 X@[u]).
Proof using Type.
  intros h0 h1 h.
  rewrite subst_instance_app_ctx in h.
  destruct (conv_subslet_app_inv P@[u] X@[u] h) as [_ hidx].
  rewrite !List.rev_app_distr in hidx.
  assert (e0 : #|X@[u]| = #|List.rev I0|) by (len; lia).
  assert (e1 : #|X@[u]| = #|List.rev I1|) by (len; lia).
  rewrite (firstn_app_left _ _ _ e0) (skipn_all_app_eq _ _ _ e0) in hidx.
  rewrite (firstn_app_left _ _ _ e1) (skipn_all_app_eq _ _ _ e1) in hidx.
  exact hidx.
Qed.

(** And route A, packaged against [construct_ind_spine_conv]: the constructor's
    own index spine, written in the form route B produces it, against the case's.
    In the DEGENERATE branch of that theorem's disjunction the two spines and
    the two instances are equal, so there is nothing to relate and the
    composition uses route B alone; the branch is returned as the equations it
    is, and not as a reflexive relation, because reflexivity would ask for a
    [subslet] of the index spine over the inductive's telescope that nothing in
    that branch supplies. *)
Theorem construct_ind_index_rel (hsp : telescope_chain_app Σ)
    {Γ ind k u mdecl idecl cdecl args pars1 indices u'} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args
           : mkApps (tInd ind u') (pars1 ++ indices) ->
  #|pars1| = ind_npars mdecl ->
  #|indices| = #|ind_indices idecl| ->
  ∑ ss0,
    let I0 := map (fun t => subst0 ((ss0 ++ List.rev (firstn (ind_npars mdecl) args))
                        ++ inds (inductive_mind ind) u (ind_bodies mdecl))
                     (subst_instance u t)) (cstr_indices cdecl) in
    (#|ss0| = #|cstr_args cdecl|)
    × conv_subslet2 (Σ := Σ) Γ
        (ss0 ++ List.rev (firstn (ind_npars mdecl) args))
        (mk_ctx_subst (inst_case_context pars1 u'
             (cstr_branch_context ind mdecl cdecl))
           (skipn (ind_npars mdecl) args) ++ List.rev pars1)
        (ctor_telescope ind mdecl cdecl u) (ctor_telescope ind mdecl cdecl u')
    × (((u' = u) × (pars1 = firstn (ind_npars mdecl) args) × (indices = I0))
       + conv_subslet2 (Σ := Σ) Γ (List.rev I0) (List.rev indices)
           (inst_case_context (firstn (ind_npars mdecl) args) u (ind_indices idecl))
           (inst_case_context pars1 u (ind_indices idecl))).
Proof using All.
  intros declc wfΞ hass wfΓ ht hlenp hleni.
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  destruct (on_declared_inductive declc.p1) as [oni _].
  pose proof (hnp := onNpars oni).
  destruct (construct_ind_spine_conv hsp declc wfΞ hass wfΓ ht)
    as (_ & cu & Δ & l & s & heq & _ & hcs & _ & heqΔ & hlenl & hpars & hidx
        & _ & hres).
  destruct (branch_subst_is_ctor_spine hsp declc wfΞ hass wfΓ ht hlenp hleni
              heqΔ hcs)
    as (ss0 & es & hlenss0 & _ & htel).
  exists ss0. cbn zeta.
  split; [exact hlenss0|].
  (* the two substitutions are one (section 176), so the index spine is the
     constructor's own, written in the form route B produces it *)
  rewrite -es. split; [exact htel|]. rewrite -hidx.
  assert (hlenml : #|map (subst0 s) l|
                   = (ind_npars mdecl + #|ind_indices idecl|)%nat).
  { rewrite length_map hlenl context_assumptions_app.
    rewrite (assumption_context_len hassi). lia. }
  assert (hlenp0 : #|firstn (ind_npars mdecl) args| = ind_npars mdecl).
  { rewrite -hpars length_firstn. lia. }
  assert (esplit : map (subst0 s) l
                   = firstn (ind_npars mdecl) args
                     ++ skipn (ind_npars mdecl) (map (subst0 s) l)).
  { rewrite -{1}(firstn_skipn (ind_npars mdecl) (map (subst0 s) l)).
    now f_equal. }
  assert (hlenI0 : #|skipn (ind_npars mdecl) (map (subst0 s) l)|
                   = #|ind_indices idecl|)
    by (rewrite length_skipn hlenml; lia).
  destruct hres as [[-> eargs]|(_ & _ & hrel & _)].
  - (* the degenerate branch: the two spines and the two instances are equal *)
    left. rewrite esplit in eargs.
    destruct (app_inj_length_l _ _ _ _ eargs ltac:(lia)) as [-> ->].
    split; [reflexivity|]. now split.
  - (* and the other, where the relation is cut at the parameter block *)
    right. rewrite esplit in hrel.
    exact (conv_subslet_index_split (ind_params mdecl) (ind_indices idecl)
             hlenI0 hleni hrel).
Qed.
(** ** The composition

    Sections 166 and 167's plan, carried out.  Write [I0] for the constructor's
    own index spine, [I1] for the branch type's, and [Ξ_A], [Ξ_A'], [Ξ_P] for
    the inductive's index telescope at the constructor's parameters and
    instance, at the case's parameters and the constructor's instance, and at
    the case's parameters and instance.  Route A relates [I0] to the case's
    indices over [Ξ_A] and [Ξ_A'], route B relates [I0] to [I1] over [Ξ_A] and
    [Ξ_P]; symmetry on the first and transitivity compose them into a relation
    over [Ξ_A'] and [Ξ_P], and the narrowing along [pred_ctx_indices_rel_ui]
    puts the left context at [Ξ_P] too, which is where the predicate's own
    [arity_spine] reads it. *)
Lemma inst_case_indices_wf_local {Γ ind u mdecl idecl pars} :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  subslet Σ Γ (List.rev pars) ((ind_params mdecl)@[u]) ->
  wf_local Σ (Γ ,,, inst_case_context pars u (ind_indices idecl)).
Proof using wfΣ.
  intros decli cu wfΞ wfΓ hsub.
  pose proof (h := ind_telescope_wf_local (Γ := Γ) decli cu wfΞ wfΓ).
  rewrite subst_instance_app_ctx app_context_assoc in h.
  exact (substitution_wf_local hsub h).
Qed.

Theorem pred_ctx_index_conv (hsp : telescope_chain_app Σ)
    {Γ ind k u mdecl idecl cdecl args pars1 indices u'} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl) ->
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  wf_local Σ Γ ->
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args
           : mkApps (tInd ind u') (pars1 ++ indices) ->
  #|pars1| = ind_npars mdecl ->
  #|indices| = #|ind_indices idecl| ->
  conv_subslet2 (Σ := Σ) Γ (List.rev indices)
    (List.rev (map (fun t => subst0 ((mk_ctx_subst
          (inst_case_context pars1 u' (cstr_branch_context ind mdecl cdecl))
          (skipn (ind_npars mdecl) args) ++ List.rev pars1)
         ++ inds (inductive_mind ind) u' (ind_bodies mdecl))
        (subst_instance u' t)) (cstr_indices cdecl)))
    (inst_case_context pars1 u' (ind_indices idecl))
    (inst_case_context pars1 u' (ind_indices idecl)).
Proof using All.
  intros declc wfΞ hass wfΓ ht hlenp hleni.
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  destruct (on_declared_inductive declc.p1) as [oni _].
  pose proof (hnp := onNpars oni).
  assert (hclp : closed_ctx (ind_params mdecl))
    by exact (closed_wf_local (Σ := (Σ.1, ind_universes mdecl)) wfΣ
                (onParams oni)).
  destruct (branch_ctx_conv_subslet2 hsp declc wfΞ hass wfΓ ht hlenp hleni)
    as (cu & cu' & hui & hconvp & _).
  destruct (construct_ind_index_rel hsp declc wfΞ hass wfΓ ht hlenp hleni)
    as (ss0 & hlenss0 & htel & hA).
  (* the lengths the restatement of section 160 asks for *)
  assert (hlenpar : #|ind_params mdecl| = ind_npars mdecl)
    by (rewrite -hnp; now rewrite (assumption_context_len hassp)).
  assert (hlen0 : #|firstn (ind_npars mdecl) args| = #|ind_params mdecl|).
  { pose proof (h := subslet_length (conv_subslet_left hconvp)). len in h.
    exact h. }
  assert (hlen1 : #|pars1| = #|ind_params mdecl|) by lia.
  assert (hlenss1 : #|mk_ctx_subst
                       (inst_case_context pars1 u'
                          (cstr_branch_context ind mdecl cdecl))
                       (skipn (ind_npars mdecl) args)| = #|cstr_args cdecl|).
  { pose proof (h := subslet_length (conv_subslet2_right htel)).
    rewrite /ctor_telescope in h. len in h. lia. }
  (* the relation over the DECLARED telescope, the arities' block put back in
     front of the branch context's by [conv_subslet2_app] *)
  assert (hdecl : conv_subslet2 (Σ := Σ) Γ
                    ((ss0 ++ List.rev (firstn (ind_npars mdecl) args))
                     ++ inds (inductive_mind ind) u (ind_bodies mdecl))
                    ((mk_ctx_subst (inst_case_context pars1 u'
                         (cstr_branch_context ind mdecl cdecl))
                         (skipn (ind_npars mdecl) args) ++ List.rev pars1)
                     ++ inds (inductive_mind ind) u' (ind_bodies mdecl))
                    ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                                      ,,, cstr_args cdecl)@[u])
                    ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                                      ,,, cstr_args cdecl)@[u'])).
  { pose proof (hinds := conv_subslet2_inds (Γ := Γ) declc.p1 cu cu' hui wfΓ).
    pose proof (h := conv_subslet2_app
                       ((ind_params mdecl ,,, cstr_args cdecl)@[u])
                       ((ind_params mdecl ,,, cstr_args cdecl)@[u'])
                       ((arities_context (ind_bodies mdecl))@[u])
                       ((arities_context (ind_bodies mdecl))@[u'])
                       htel hinds).
    rewrite !PCUICUnivSubstitutionConv.subst_instance_app_ctx in h.
    rewrite !PCUICUnivSubstitutionConv.subst_instance_app_ctx
            -!app_context_assoc.
    exact h. }
  (* route B *)
  pose proof (hB := cstr_indices_conv_rel (firstn (ind_npars mdecl) args) pars1
                      ss0
                      (mk_ctx_subst (inst_case_context pars1 u'
                          (cstr_branch_context ind mdecl cdecl))
                          (skipn (ind_npars mdecl) args))
                      declc wfΞ hass wfΓ cu cu' hui hdecl hlenss0 hlenss1
                      hlen0 hlen1 eq_refl eq_refl).
  rewrite /subst_instance /subst_instance_list in hB.
  rewrite !map_map_compose in hB.
  (* in the degenerate branch of route A there is nothing to compose *)
  destruct hA as [(-> & -> & ->)|hA]; [exact hB|].
  (* the three telescopes, all three well formed *)
  assert (hassPu : assumption_context ((ind_params mdecl)@[u]))
    by exact (assumption_context_subst_instance u _ hassp).
  assert (wfPu : wf_local Σ (Γ ,,, (ind_params mdecl)@[u])).
  { pose proof (h := ind_telescope_wf_local (Γ := Γ) declc.p1 cu wfΞ wfΓ).
    rewrite subst_instance_app_ctx app_context_assoc in h.
    now apply All_local_env_app_inv in h as [w _]. }
  pose proof (hrelp := fst (branch_ctx_rel_halves declc hclp hassp cu cu' hui
                              wfΓ)).
  pose proof (hcs2p := conv_subslet2_of_conv_subslet ((ind_params mdecl)@[u])
                         ((ind_params mdecl)@[u']) wfΓ wfPu hassPu hrelp hconvp).
  assert (wfA : wf_local Σ (Γ ,,, inst_case_context
                              (firstn (ind_npars mdecl) args) u
                              (ind_indices idecl)))
    by exact (inst_case_indices_wf_local declc.p1 cu wfΞ wfΓ
                (conv_subslet_left hconvp)).
  assert (wfA' : wf_local Σ (Γ ,,, inst_case_context pars1 u
                               (ind_indices idecl)))
    by exact (inst_case_indices_wf_local declc.p1 cu wfΞ wfΓ
                (conv_subslet_right hconvp)).
  assert (wfP : wf_local Σ (Γ ,,, inst_case_context pars1 u'
                              (ind_indices idecl)))
    by exact (inst_case_indices_wf_local declc.p1 cu' wfΞ wfΓ
                (conv_subslet2_right hcs2p)).
  (* the parameters move, the instance does not: that is the relation the
     symmetry and the transitivity are taken along *)
  assert (hrelAA' : conv_ctx_rel (Σ := Σ) Γ
                      (inst_case_context (firstn (ind_npars mdecl) args) u
                         (ind_indices idecl))
                      (inst_case_context pars1 u (ind_indices idecl)))
    by exact (ind_indices_rel_gen _ _ declc.p1 wfΞ hassp cu cu
                ltac:(reflexivity) wfΓ hconvp).
  pose proof (hrelA'A := conv_ctx_rel_sym wfΓ wfA' hrelAA').
  pose proof (hccA := conv_ctx_rel_to_cumul_ctx_rev wfΓ wfA' hrelAA').
  pose proof (hccA' := conv_ctx_rel_to_cumul_ctx_rev wfΓ wfA hrelA'A).
  pose proof (hsymA := conv_subslet2_sym _ _ wfΓ hrelAA' wfA wfA' hccA _ _ hA).
  pose proof (hcomp := conv_subslet2_trans _ _ wfΓ hrelA'A wfA' wfA hccA'
                         _ _ _ _ hsymA hB).
  (* and the instance moves, the parameters do not: that is the narrowing *)
  pose proof (hrelA'P := pred_ctx_indices_rel_ui hsp declc wfΞ hass wfΓ ht
                           hlenp hleni).
  pose proof (hrelPA' := conv_ctx_rel_sym wfΓ wfP hrelA'P).
  assert (hassP : assumption_context
                    (inst_case_context pars1 u' (ind_indices idecl)))
    by exact (assumption_context_subst_ctx _ _ _
                (assumption_context_subst_instance u' _ hassi)).
  exact (conv_subslet2_conv_ctx _ _ wfΓ wfP hassP hrelPA' _ _ _ hcomp).
Qed.

(** ** The assembly

    Two small facts first: binder names do not decide whether a context is
    let-free, and the standing well formedness of the inductive's telescope is
    not an assumption at all but a consequence of [onArity] and [ind_arity_eq],
    read through [it_mkProd_or_LetIn_wf_local]. *)
Lemma assumption_context_alpha {Ξ Ξ' : context} :
  eq_context_upto_names Ξ Ξ' -> assumption_context Ξ -> assumption_context Ξ'.
Proof using Type.
  intros e h. induction h in Ξ', e |- *; depelim e;
    try match goal with H : eq_decl_upto_names _ _ |- _ => depelim H end.
  - constructor.
  - constructor. now apply IHh.
Qed.

Lemma ind_params_indices_wf_local {ind mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl ,,, ind_indices idecl).
Proof using wfΣ.
  intro decli.
  destruct (on_declared_inductive decli) as [_ oib].
  destruct (onArity oib) as (_ & s & hs & _). cbn in hs.
  rewrite oib.(ind_arity_eq) -it_mkProd_or_LetIn_app in hs.
  pose proof (h := it_mkProd_or_LetIn_wf_local
                     (Σ := (Σ.1, ind_universes mdecl))
                     (ind_params mdecl ,,, ind_indices idecl) [] _ _ hs).
  now rewrite app_context_nil_l in h.
Qed.

Theorem branch_spine_subst_of (hsp : telescope_chain_app Σ)
    (hO2 : Whred1CumulSpecAtStatement Σ)
    (hSR : forall Γ t v A, Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t ⇝w v ->
             Σ ;;; Γ |- v : A)
    (hletfree : forall ind mdecl idecl,
       declared_inductive Σ ind mdecl idecl ->
       assumption_context (ind_params mdecl ,,, ind_indices idecl)) :
  branch_spine_subst_stmt Σ.
Proof using All.
  intros Γ ci mdecl idecl cdecl c ui args p indices br ps predctx ptm.
  intros declc ht hargs halpha hret hside brctxty s.
  pose proof (wfΓ := typing_wf_local ht).
  pose proof (hass := hletfree _ _ _ declc.p1).
  pose proof (wfΞ := ind_params_indices_wf_local declc.p1).
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  destruct (on_declared_inductive declc.p1) as [oni _].
  pose proof (hnp := onNpars oni).
  pose proof (hside0 := hside).
  destruct hside0
    as [eqnpars wfpred cu wfpctx convpctx allowelim elimrel indinst notcofin].
  assert (hlenp : #|p.(pparams)| = ind_npars mdecl) by exact (proj1 wfpred).
  assert (hleni : #|indices| = #|ind_indices idecl|).
  { pose proof (h := ctx_inst_length indinst).
    rewrite context_assumptions_rev context_assumptions_subst_instance
      context_assumptions_app length_app (assumption_context_len hassi) in h.
    lia. }
  split.
  - (* the first component, section 155 *)
    rewrite /s /brctxty -eqnpars.
    exact (branch_ctx_subslet_alpha hsp declc wfΞ hass wfΓ ht hlenp hleni halpha).
  - (* the second, section 175 *)
    destruct (pred_spine_typed (c := mkApps (tConstruct ci c ui) args)
                wfΓ declc.p1 hside ht hret) as (hptm & htyped & sP & spP).
    split; [exact htyped|].
    (* the predicate context, split at the scrutinee's declaration *)
    destruct (case_predicate_spine_subst_split wfΓ declc.p1 hside ht)
      as (na & ty & Δidx & sind & epred & hcsidx & hsubidx & hidxalpha & hty).
    assert (eexp : expand_lets_ctx (ind_params mdecl) (ind_indices idecl)
                   = ind_indices idecl)
      by exact (expand_lets_ctx_assumption_context _ _ hassp).
    rewrite eexp in hidxalpha.
    assert (hassP : assumption_context
                      (inst_case_context p.(pparams) p.(puinst)
                         (ind_indices idecl)))
      by exact (assumption_context_subst_ctx _ _ _
                  (assumption_context_subst_instance _ _ hassi)).
    assert (hassidx : assumption_context Δidx)
      by exact (assumption_context_alpha (eq_context_upto_names_sym hidxalpha)
                  hassP).
    pose proof (hlenidx := context_subst_assumptions_length hcsidx).
    assert (hlenidx2 : #|indices| = #|Δidx|)
      by (rewrite -(assumption_context_len hassidx); lia).
    pose proof (esind := context_subst_assumption_rev hassidx hcsidx).
    rewrite esind in hty.
    (* the predicate's own spine, cut at the index block *)
    pose proof (spfull := arity_spine_it_mkProd_or_LetIn_sort
                            (typing_wf_sort wfΣ hret) spP).
    rewrite epred in spfull.
    destruct (arity_spine_split Δidx (tProd na ty (tSort ps)) indices
                [mkApps (tConstruct ci c ui) args] (tSort ps) hassidx
                ltac:(lia) spfull) as (sp1 & sp2).
    cbn in sp1, sp2. rewrite hty in sp1, sp2.
    (* the index block: section 178, read at the predicate context's own
       binder names and as a one-context relation *)
    pose proof (hidxrel := pred_ctx_index_conv hsp declc wfΞ hass wfΓ ht
                             hlenp hleni).
    pose proof (hconv := conv_subslet_alpha
                  (conv_subslet_of_conv_subslet2_diag hidxrel eq_refl)
                  (eq_context_upto_names_sym hidxalpha)).
    assert (hlenI1 : #|indices|
                     = #|map (fun t : term => subst0
                           ((mk_ctx_subst (inst_case_context p.(pparams)
                                p.(puinst) (cstr_branch_context ci mdecl cdecl))
                                (skipn (ind_npars mdecl) args)
                             ++ List.rev p.(pparams))
                            ++ inds (inductive_mind ci) p.(puinst)
                                 (ind_bodies mdecl))
                           (subst_instance p.(puinst) t)) (cstr_indices cdecl)|).
    { rewrite length_map (cstr_indices_length declc)
        (assumption_context_len hassi). exact hleni. }
    assert (hlen1 : #|indices| = context_assumptions Δidx) by lia.
    assert (sp1' : arity_spine (Σ := Σ) Γ
                     (it_mkProd_or_LetIn Δidx (tProd na ty (tSort ps)))
                     (indices ++ [])
                     (tProd na (mkApps (tInd ci p.(puinst))
                                  (p.(pparams) ++ indices)) (tSort ps)))
      by (rewrite app_nil_r; exact sp1).
    pose proof (hcas1 := conv_arity_spine_of_conv_subslet (aa := []) Δidx
                           hassidx hlen1 hlenI1 hconv sp1').
    rewrite !app_nil_r in hcas1.
    (* the scrutinee's entry: section 174, at the ambient type, which is what
       the last declaration of the predicate context prescribes *)
    pose proof (hscr := construct_app_conv_ambient hsp hO2 hSR declc wfΞ hass
                          wfΓ ht hlenp hleni).
    depelim sp2.
    assert (hcas2 : conv_arity_spine Γ
                      (tProd na (mkApps (tInd ci p.(puinst))
                                   (p.(pparams) ++ indices)) (tSort ps))
                      [mkApps (tConstruct ci c ui) args]
                      [mkApps (tConstruct ci c p.(puinst))
                         (p.(pparams) ++ skipn (ind_npars mdecl) args)]
                      (tSort ps)).
    { econstructor; [exact t|exact hscr|]. cbn. constructor. }
    pose proof (hcas := conv_arity_spine_app hcas1 hcas2).
    assert (hptm' : Σ ;;; Γ |- ptm
                     : it_mkProd_or_LetIn (Δidx ,, vass na ty) (tSort ps)).
    { rewrite -epred. exact hptm. }
    pose proof (hfin := cumul_mkApps_conv_arity_spine hcas ptm ptm
                          (cumul_Refl typing Σ Γ Conv ptm _ hptm')).
    (* and the branch type's own shape, section 156 *)
    assert (ealpha : eq_context_upto_names
                       (inst_case_context p.(pparams) p.(puinst)
                          (cstr_branch_context ci mdecl cdecl)) brctxty.1).
    { rewrite /brctxty case_branch_type_fst (case_branch_context_eq halpha).
      apply eq_context_upto_names_sym.
      exact (inst_case_context_alpha _ _ _ _ halpha). }
    assert (harity : context_assumptions brctxty.1 = #|skipn (ci_npar ci) args|).
    { rewrite -(eq_context_upto_names_context_assumptions _ _ ealpha).
      rewrite /inst_case_context context_assumptions_subst_context
              context_assumptions_subst_instance
              cstr_branch_context_assumptions.
      rewrite length_skipn hargs.
      pose proof (e := eq_context_upto_names_context_assumptions _ _ halpha).
      rewrite cstr_branch_context_assumptions in e. lia. }
    pose proof (hcs := mk_ctx_subst_spec harity).
    assert (hlens : #|s| = #|cstr_args cdecl|).
    { pose proof (h := context_subst_length hcs).
      rewrite -(All2_length ealpha) inst_case_context_length
              cstr_branch_context_length in h.
      rewrite /s -h. reflexivity. }
    assert (hlenrevp : #|List.rev p.(pparams)| = #|ind_params mdecl|).
    { len. rewrite hlenp -hnp. now rewrite (assumption_context_len hassp). }
    assert (harity1 : context_assumptions
                        (inst_case_context p.(pparams) p.(puinst)
                           (cstr_branch_context ci mdecl cdecl))
                      = #|skipn (ci_npar ci) args|)
      by (rewrite (eq_context_upto_names_context_assumptions _ _ ealpha);
          exact harity).
    assert (es : mk_ctx_subst (inst_case_context p.(pparams) p.(puinst)
                    (cstr_branch_context ci mdecl cdecl))
                   (skipn (ci_npar ci) args) = s).
    { symmetry.
      exact (context_subst_fun hcs
               (context_subst_eq_context_alpha ealpha
                  (mk_ctx_subst_spec harity1))). }
    rewrite eqnpars in hfin. rewrite es in hfin.
    (* the two presentations of the branch type's index spine: section 176 *)
    assert (emap : forall x : term,
              subst0 ((s ++ List.rev p.(pparams))
                      ++ inds (inductive_mind ci) p.(puinst) (ind_bodies mdecl))
                (subst_instance p.(puinst) x)
              = subst0 s (subst (List.rev p.(pparams)) #|cstr_args cdecl|
                   (subst (inds (inductive_mind ci) p.(puinst)
                             (ind_bodies mdecl))
                      (#|ind_params mdecl| + #|cstr_args cdecl|)
                      (subst_instance p.(puinst) x)))).
    { intro x. rewrite -app_assoc -subst_flatten3 hlens hlenrevp. reflexivity. }
    rewrite (map_ext _ _ _ emap) in hfin.
    rewrite (case_branch_type_snd_subst hassp halpha hcs).
    exact (cumul_Sym typing Σ Γ Cumul _ _ _ hfin).
Qed.

End ChainProdInj.
