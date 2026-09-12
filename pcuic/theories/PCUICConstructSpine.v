(* Distributed under the terms of the MIT license. *)
(** * The constructor spine: upstream's [Construct_Ind_ind_eq].

    When a constructor application is well typed at an applied inductive
    type, its own inductive IS that inductive, and its spine has exactly as
    many arguments as the parameters and the constructor arguments of the
    declaration have assumptions, forming (reversed) a substitution for the
    smashing of the constructor's telescope.

    Upstream this is [PCUICInductiveInversion.Construct_Ind_ind_eq], resting
    on [PCUICSpine.v] and [PCUICInductives.v]; none of those files is in
    [pcuic/_RocqProject.in] on this branch, all being written against the
    untyped conversion this branch deletes.

    ** The shape of the argument

    The device is the one PCUICIndSpine.v uses for a head [tInd] and
    Conversion/PCUICTypeShape.v uses for a head [tConstruct] without a spine:
    only [type_Construct], [type_App] and [type_Cumul] can conclude at a
    subject of the form [mkApps (tConstruct ind k u) args], so a derivation is
    read off once and for all into the family [construct_app_type] (section 1).

    Section 2 computes the shape of [type_of_constructor]: it is a telescope of
    the parameters and the constructor's arguments over the inductive itself
    applied to the parameters and the constructor's indices.  Only [cstr_eq] of
    [on_constructor] and [onNpars] of [on_inductive] are used.  This sharpens
    Conversion/PCUICTypeShape.[ind_arity_type_of_constructor], which records
    only that the shape is SOME telescope over SOME inductive application.

    Section 3 runs a spine down such a telescope, and says where it lands: at a
    telescope over the same inductive, with the spines counted.

    Section 4 replays the family of section 1 as an [arity_spine] over the
    constructor's declared type, exactly as PCUICIndSpine.v does for an
    inductive, and with the SAME hypothesis it uses,
    [PCUICIndSpine.telescope_chain_app], which speaks of one application step
    down a telescope over a RIGID codomain, and is injectivity of [tProd] for
    the typed conversion.  The codomain here is the applied inductive a
    constructor's type ends at, not the sort an arity ends at, which is why
    that hypothesis leaves the codomain open between the two shapes; sections 2
    and 3 are what put the source of every chain into that shape.  The
    [type_Cumul] steps are not discarded, they are carried in a conversion
    chain, because the target type is where the inductive has to be recognised.

    The looser shape [PCUICIndSpine.arity_spine_chain_app], which leaves the
    source of the chain an arbitrary term, is REFUTABLE
    ([PCUICPiInjectivity.arity_spine_chain_app_absurd]): an arbitrary term may
    be a beta redex, and [arity_spine] cannot start at a redex.  A telescope
    over an applied inductive cannot: with binders it is a [tProd] or a
    [tLetIn], and without them an application whose head is a [tInd].  That is
    why [telescope_chain_app] is what is assumed here, and why one hypothesis
    serves both clients rather than two.

    Section 5 is where the type index of the derivation finally has to be
    recognised, and it is the one genuinely missing ingredient: [type_Cumul]
    can change the type, so the derivation lands at
    [mkApps (tInd ind' u') args'] only CHAIN-connected to the constructor's own
    conclusion.  Injectivity of applied inductive types for the typed
    conversion is what identifies the two, and it is named there as
    [ind_telescope_chain_ind].  It is no longer ASSUMED anywhere:
    [ind_telescope_chain_ind_of_inj] proves it from Property 1 and its
    reduction half, and section 123 of TO_REVIEW.md records the wiring.  Its
    empty-chain instance is proved separately, as
    [ind_telescope_chain_ind_nil], so that the statement is known not to be
    malformed.

    Section 6 assembles [construct_ind_ind_eq], the central fact, and section 7
    discharges from it the three redex obligations of
    Conversion/PCUICNoBlock.v, each stated VERBATIM as that file states it:
    [case_ctor_fires], [proj_ctor_fires] and (from two further hypotheses that
    are not about the spine) [fix_fires].

    Section 8 records what separates the two remaining clients of the fact,
    [branch_spine_subst_stmt] and [proj_arg_typing_stmt] of PCUICIotaTyping.v,
    from what is proved here.  Neither is discharged.

    Nothing here is admitted and this file declares no axiom. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICContextSubst PCUICSubslet PCUICSubstitution PCUICInduction
     PCUICGlobalEnv PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICClosed
     PCUICValidity PCUICValidityCase PCUICValidityCtor PCUICRecordEta
     PCUICIndSpine PCUICIotaTyping
     PCUICSortRelevance PCUICTypeShape
     PCUICNormal PCUICAlgoConv PCUICWhnfProgress PCUICNoBlock
     PCUICOpenStatementsCore PCUICOpenStatements
     Conversion.PCUICWhnfTypeShape.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * 1. The types a constructor spine can have, with its spine               *)
(*                                                                            *)
(*  Conversion/PCUICTypeShape.v already reads a derivation at such a subject  *)
(*  into [ctor_spine_type], but forgets the spine and the premises of         *)
(*  [type_App], neither of which it needs.  Both are needed here, so the      *)
(*  family is redone in the shape of [PCUICIndSpine.ind_app_type].            *)
(* ========================================================================== *)

Inductive construct_app_type {cf} (Σ : global_env_ext) (Γ : context)
    (ind : inductive) (k : nat) (u : Instance.t) : list term -> term -> Type :=
| cat_decl mdecl idecl cdecl :
    wf_local Σ Γ ->
    declared_constructor Σ (ind, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ (ind_universes mdecl) u ->
    construct_app_type Σ Γ ind k u [] (type_of_constructor mdecl cdecl (ind, k) u)
| cat_app args na A B s a :
    construct_app_type Σ Γ ind k u args (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    construct_app_type Σ Γ ind k u (args ++ [a]) (B {0 := a})
| cat_cumul args A B s :
    construct_app_type Σ Γ ind k u args A ->
    Σ ;;; Γ |- B : tSort s ->
    @cumulSpec0 _ typing Σ Γ Cumul A B (tSort s) ->
    construct_app_type Σ Γ ind k u args B.
Arguments cat_decl {cf Σ Γ ind k u} [mdecl idecl cdecl].
Arguments cat_app {cf Σ Γ ind k u} [args na A B s a].
Arguments cat_cumul {cf Σ Γ ind k u} [args A B s].

(** The whole typing side, in one induction: the three rules that survive
    [ctor_clash] are exactly the three constructors above.  [ctor_clash] and
    [mkApps_tConstruct_eq_tApp] are Conversion/PCUICTypeShape.v's. *)
Lemma typing_construct_app_type {cf} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall ind k u args, t = mkApps (tConstruct ind k u) args ->
  construct_app_type Σ Γ ind k u args T.
Proof.
  induction H; intros ind0 k0 u0 sp Heq; try ctor_clash.
  - (* type_App *)
    destruct (mkApps_tConstruct_eq_tApp (eq_sym Heq)) as [sp' [-> e]].
    refine (cat_app (IHtyping2 ind0 k0 u0 sp' e) _ _); eassumption.
  - (* type_Construct *)
    cbn in Heq.
    destruct (mkApps_nisApp (eq_sym Heq) eq_refl) as [e' ->].
    noconf e'. eapply cat_decl; eassumption.
  - (* type_Cumul *)
    refine (cat_cumul (IHtyping1 ind0 k0 u0 sp Heq) _ _); eassumption.
Qed.

(* ========================================================================== *)
(** * 2. The shape of [type_of_constructor]                                   *)
(*                                                                            *)
(*  A sharpening of Conversion/PCUICTypeShape.[ind_arity_type_of_constructor],*)
(*  which records only that the type is SOME telescope over SOME inductive    *)
(*  application.  Here the inductive is identified as the constructor's own,  *)
(*  the telescope's assumptions are counted (the parameters and the           *)
(*  constructor's arguments) and so are the conclusion's arguments (the       *)
(*  parameters and the constructor's indices).  Only [cstr_eq] of             *)
(*  [on_constructor] and [onNpars] of [on_inductive] are used.                *)
(* ========================================================================== *)

Section ConstructorType.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma type_of_constructor_shape {ind k u mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  ∑ Δ l,
    (type_of_constructor mdecl cdecl (ind, k) u
       = it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
    × (context_assumptions Δ
       = (ind_npars mdecl + context_assumptions (cstr_args cdecl))%nat)
    × (#|l| = (ind_npars mdecl + #|cstr_indices cdecl|)%nat).
Proof using wfΣ.
  intros declc.
  assert (hi : inductive_ind ind < #|ind_bodies mdecl|).
  { destruct declc as [[_ hnth] _]. now apply nth_error_Some_length in hnth. }
  destruct (on_declared_constructor declc) as [[oni oib] [cunivs [_ onc]]].
  pose proof (onNpars oni) as hnpars.
  (* the head of the conclusion, once the [inds] substitution is performed *)
  assert (hhead : forall K,
             K = (#|cstr_args cdecl| + #|ind_params mdecl|)%nat ->
             subst (inds (inductive_mind ind) u (ind_bodies mdecl)) K
               (tRel (#|ind_bodies mdecl| - S (inductive_ind ind)
                      + #|ind_params mdecl| + #|cstr_args cdecl|))
             = tInd ind u).
  { intros K ->. destruct ind as [mind idx]. cbn in hi |- *.
    apply (subst_inds_head (i := idx)); [exact hi|lia]. }
  unfold type_of_constructor. cbn [fst snd].
  rewrite onc.(cstr_eq) -it_mkProd_or_LetIn_app.
  rewrite subst_instance_it_mkProd_or_LetIn subst_it_mkProd_or_LetIn.
  unfold cstr_concl, cstr_concl_head.
  rewrite subst_instance_mkApps subst_mkApps.
  cbn [subst_instance subst_instance_constr].
  rewrite hhead; [len; lia|].
  eexists _, _. refine (eq_refl, (_, _)).
  - rewrite context_assumptions_subst_context context_assumptions_subst_instance.
    rewrite context_assumptions_app hnpars. lia.
  - rewrite !length_map length_app.
    rewrite (to_extended_list_k_length (ind_params mdecl)) hnpars. reflexivity.
Qed.

End ConstructorType.

(* ========================================================================== *)
(** * 3. Running a spine down a telescope over an inductive application       *)
(*                                                                            *)
(*  The counting half of the argument, and the only place where the LENGTH of *)
(*  the spine is produced.  Nothing about constructors enters: [Δ] is an      *)
(*  arbitrary telescope and the conclusion an arbitrary inductive             *)
(*  application.  The induction is the one of                                 *)
(*  [PCUICIndSpine.arity_spine_subslet], from the outermost binder in.        *)
(* ========================================================================== *)

(** [mkApps_tInd_not_tProd], [mkApps_tInd_not_tLetIn] and
    [arity_spine_ind_concl] moved to PCUICIndSpine.v, where they sit beside
    [arity_spine_nonbinder] that they use and are reachable by the files that
    need them upstream of this one. *)

(* ========================================================================== *)
(** * 4. Replaying the derivation over the constructor's declared type        *)
(*                                                                            *)
(*  Exactly [PCUICIndSpine.ind_app_arity_spine_from_telescope], for a head    *)
(*  [tConstruct], and with two differences forced by the use made of it here: *)
(*  the declaration reached by the base case is returned (it is not an input, *)
(*  since nothing but the derivation knows which constructor is declared), and*)
(*  the conversion chain to the type the derivation actually ends at is KEPT, *)
(*  because that type is where the inductive has to be recognised.            *)
(*                                                                            *)
(*  The hypothesis is [PCUICIndSpine.telescope_chain_app], the same one       *)
(*  PCUICIndSpine.v assumes, at the OTHER of its two rigid codomains.  The    *)
(*  chains here do not start at an arity: [type_of_constructor] is a telescope*)
(*  over an APPLIED INDUCTIVE (section 2), not over a sort, so the sort-only  *)
(*  restriction [PCUICPiInjectivity.arity_chain_app] does not serve this file.*)
(*  It is the same statement at [C := mkApps (tInd ind u) l] that does, and   *)
(*  that is why the restriction is stated once, with the codomain open between*)
(*  the two shapes, rather than twice.                                        *)
(*                                                                            *)
(*  The shape the hypothesis wants is not carried through the induction as an *)
(*  invariant: it is recovered at each application step from the spine itself,*)
(*  by section 2 for the source and section 3 for where the spine has arrived.*)
(*  That is what makes the source of every chain a telescope over an applied  *)
(*  inductive, hence never a beta redex, which is what refutes the            *)
(*  unrestricted [PCUICIndSpine.arity_spine_chain_app].                       *)
(*                                                                            *)
(*  That the restriction is not a sideways trade is checked in section 4b of  *)
(*  PCUICPiInjectivity.v, for the codomain this file supplies as well as for  *)
(*  the sort: [telescope_chain_app_refl] proves the EMPTY-CHAIN instance, so  *)
(*  what is assumed concerns chains of length at least one, and the two       *)
(*  degenerate telescopes show what it still contains here,                   *)
(*  [telescope_chain_app_ind_not_prod] (an applied inductive does not         *)
(*  chain-convert to a product) and [telescope_chain_app_ind_tProd_inv]       *)
(*  (injectivity of [tProd] on domain and codomain, the codomain half landing *)
(*  at the constructor's own conclusion instead of at a sort).                *)
(* ========================================================================== *)

Theorem construct_app_arity_spine {cf} {Σ : global_env_ext} {wfΣ : wf Σ}
  (h : telescope_chain_app Σ) {Γ ind k u args T} :
  construct_app_type Σ Γ ind k u args T ->
  ∑ mdecl idecl cdecl T0,
    declared_constructor Σ (ind, k) mdecl idecl cdecl
    × consistent_instance_ext Σ (ind_universes mdecl) u
    × arity_spine (Σ := Σ) Γ (type_of_constructor mdecl cdecl (ind, k) u) args T0
    × Chain Σ Γ T0 T
    (* the type the spine has ARRIVED at has a type, which is the premise
       [telescope_chain_app] now asks for: the base case has it from
       [validity_Construct] and each step keeps it by [arity_spine_welltyped] *)
    × (∑ Ty, Σ ;;; Γ |- T0 : Ty).
Proof.
  induction 1 as [mdecl idecl cdecl wfΓ declc cu
                 |args na A B s a hcat ih hprod ha
                 |args A B s hcat ih hB hc].
  - eexists _, _, _, _.
    refine (declc, (cu, (arity_spine_nil _ _, (chain_nil _ _ _, _)))).
    destruct (validity_Construct wfΓ declc cu) as (_ & s0 & hs0 & _).
    exists (tSort s0). exact hs0.
  - destruct ih as (mdecl & idecl & cdecl & T0 & declc & cu & sp & ch & hT0).
    (* where the spine started: a telescope over the constructor's own
       inductive, applied *)
    destruct (type_of_constructor_shape (u := u) declc) as (Δ & l & heq & _ & _).
    (* and so, where it has arrived: a telescope over the same *)
    pose proof sp as sp'. rewrite heq in sp'.
    destruct (arity_spine_ind_concl Δ sp') as (Δ' & l' & e0 & _ & _).
    subst T0.
    destruct (h Γ Δ' (mkApps (tInd ind u) l') na A B s a
                (rigid_concl_ind ind u l') hT0 ch hprod ha) as [T1 [sp1 ch1]].
    eexists _, _, _, _.
    refine (declc, (cu, (arity_spine_snoc sp sp1, (ch1, _)))).
    exact (arity_spine_welltyped sp1 hT0).
  - destruct ih as (mdecl & idecl & cdecl & T0 & declc & cu & sp & ch & hT0).
    eexists _, _, _, _.
    refine (declc, (cu, (sp, (_, hT0)))).
    eapply chain_snoc; [exact ch|]. exists (tSort s). exact hc.
Qed.

(* ========================================================================== *)
(** * 5. The one thing that is missing                                        *)
(*                                                                            *)
(*  [type_Cumul] can change the type index, so the derivation of section 1    *)
(*  reaches the ambient type [mkApps (tInd ind' u') args'] only up to the     *)
(*  typed conversion.  What sections 3 and 4 produce is the constructor's own *)
(*  conclusion, [mkApps (tInd ind u) l] under whatever is left of the         *)
(*  telescope, and the two are related only by a conversion CHAIN (the [Chain]*)
(*  of Conversion/PCUICSortRelevance.v, which composes at unrelated type      *)
(*  indices, exactly as [cat_cumul] needs).  Identifying them is injectivity  *)
(*  of applied inductive types for the typed conversion.                      *)
(*                                                                            *)
(*  It is the inductive analogue of the injectivity of [tProd] that           *)
(*  Conversion/PCUICTypeShape.v names [ind_arity_upto_tProd_inv] and          *)
(*  PCUICIndSpine.v [telescope_chain_app], and like both of those it is now    *)
(*  DERIVED rather than assumed, by [ind_telescope_chain_ind_of_inj] just     *)
(*  below, from Property 1 and its reduction half.  Upstream all three come   *)
(*  out of confluence of the untyped reduction, and none of the files that    *)
(*  establish that survives on this branch, which is why Property 1 is what   *)
(*  is assumed in its place.                                                  *)
(*                                                                            *)
(*  Three things are asked of the chain, and none of them is an equality of   *)
(*  universe instances, which the rule [cumul_Ind] does NOT give: that the    *)
(*  telescope left over is exhausted of assumptions (its let-ins may zeta     *)
(*  away), that the two inductives are the same, and that the two spines have *)
(*  the same length.                                                          *)
(* ========================================================================== *)

Definition ind_telescope_chain_ind {cf} (Σ : global_env_ext) : Type :=
  forall (Γ Δ : context) (ind : inductive) (u : Instance.t) (l : list term)
         (ind' : inductive) (u' : Instance.t) (l' : list term),
    (* the telescope's own typing, which every consumer has: section 124 of
       TO_REVIEW.md.  With it the let-ins of the telescope can be zeta-stepped
       by [cumul_zeta], which is what the reduction half of Property 1 was
       doing here, and nothing else was. *)
    (∑ Ty, Σ ;;; Γ |- it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l) : Ty) ->
    Chain Σ Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
              (mkApps (tInd ind' u') l') ->
    (context_assumptions Δ = 0) × (ind = ind') × (#|l| = #|l'|).

Section IndChainOfInj.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hinj : ChainTypeConstructorsInj Σ).

(** The head view's off diagonal, at the two shapes a telescope presents when
    its outermost declaration is an assumption or when it has none left. *)
Lemma no_chain_tProd_ind {Γ na A B ind' u' l'} :
  Chain Σ Γ (tProd na A B) (mkApps (tInd ind' u') l') -> False.
Proof using wfΣ hinj.
  intros ch.
  destruct (hinj Γ _ _ (whnf_tProd _ _ _ _ _) (whnf_tInd _ _ _ _ _) ch)
    as [[[hs | hp] | hi] | [_ w']].
  - destruct hs as (s0 & s0' & e1 & _). discriminate e1.
  - destruct hp as (na1 & na2 & A1 & A2 & B1 & B2 & s1 & s2 & _ & e2 & _).
    exact (mkApps_tInd_not_tProd e2).
  - destruct hi as (i & v & v' & args & args' & e1 & _).
    exact (mkApps_tInd_not_tProd (eq_sym e1)).
  - exact (whne_tInd_False w').
Qed.

Lemma chain_ind_ind {Γ ind u l ind' u' l'} :
  Chain Σ Γ (mkApps (tInd ind u) l) (mkApps (tInd ind' u') l') ->
  (ind = ind') × (#|l| = #|l'|).
Proof using wfΣ hinj.
  intros ch.
  destruct (hinj Γ _ _ (whnf_tInd _ _ _ _ _) (whnf_tInd _ _ _ _ _) ch)
    as [[[hs | hp] | hi] | [w _]].
  - destruct hs as (s0 & s0' & e1 & _).
    exfalso. destruct (mkApps_nisApp e1 eq_refl) as [e' _]. discriminate e'.
  - destruct hp as (na1 & na2 & A1 & A2 & B1 & B2 & s1 & s2 & e1 & _).
    exfalso. destruct (mkApps_nisApp e1 eq_refl) as [e' _]. discriminate e'.
  - destruct hi as (i & v & v' & args & args' & e1 & e2 & _ & hall).
    destruct (mkApps_eq_inj e1 eq_refl eq_refl) as [ei ->]. noconf ei.
    destruct (mkApps_eq_inj e2 eq_refl eq_refl) as [ei' ->]. noconf ei'.
    split; [reflexivity|exact (All2_length hall)].
  - exfalso. exact (whne_tInd_False w).
Qed.

(** [ind_telescope_chain_ind] from Property 1 ALONE, ported in
    Conversion/PCUICOpenStatementsCore.v as [ChainTypeConstructorsInj].  It
    used to need the reduction half as well, to bring the telescope to a weak
    head normal form before the head view could be applied; what that
    reduction consisted of was zeta steps and nothing else, and a zeta step is
    [cumul_zeta], whose premises are the let's own judgement and ANY typing of
    its body.  So the telescope's typing does the same work, and section 124
    of TO_REVIEW.md records the trade.

    The induction peels the outermost declaration.  An ASSUMPTION makes the
    telescope a product against an applied inductive, which is off the
    diagonal; the EMPTY telescope is the diagonal, and reads the inductive and
    the arities off it; a DEFINITION zeta-steps and recurses. *)
Theorem ind_telescope_chain_ind_of_inj : ind_telescope_chain_ind Σ.
Proof using wfΣ hinj.
  intros Γ Δ ind u l ind' u' l'. revert Γ l.
  induction Δ using ctx_length_rev_ind; intros Γ' l hT ch.
  - cbn in ch. destruct (chain_ind_ind ch) as [-> hlen].
    exact (eq_refl, (eq_refl, hlen)).
  - rename Γ into Δ. rename H into IH.
    destruct hT as [Ty hTy].
    rewrite it_mkProd_or_LetIn_app in hTy, ch.
    destruct d as [nd [bd|] td]; cbn in hTy, ch.
    + (* a definition: zeta-step the chain forward and recurse *)
      pose proof (inversion_LetIn_judge hTy) as hj.
      destruct (inversion_LetIn_body hTy) as [Dty hD].
      assert (chz : Chain Σ Γ'
                      ((it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)) {0 := bd})
                      (mkApps (tInd ind' u') l')).
      { eapply chain_cons; [|exact ch]. exists (Dty {0 := bd}).
        exact (cumul_Sym typing Σ Γ' Cumul _ _ _
                 (cumul_zeta typing Σ Γ' Conv nd td _ bd Dty hj hD)). }
      assert (hTz : ∑ Ty', Σ ;;; Γ' |-
                      (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)) {0 := bd} : Ty')
        by (exists (Dty {0 := bd}); exact (substitution_let hD)).
      unfold subst1 in chz, hTz.
      rewrite subst_it_mkProd_or_LetIn subst_mkApps /= Nat.add_0_r in chz.
      rewrite subst_it_mkProd_or_LetIn subst_mkApps /= Nat.add_0_r in hTz.
      destruct (IH (subst_context [bd] 0 Δ) ltac:(len; lia) _
                   (map (subst [bd] #|Δ|) l) hTz chz) as (hass & hindeq & hlen).
      split; [|split; [exact hindeq|]].
      * rewrite context_assumptions_app. cbn.
        rewrite context_assumptions_subst_context in hass. lia.
      * rewrite <- hlen. now rewrite length_map.
    + (* an assumption: a product against an applied inductive *)
      exact (False_rect _ (no_chain_tProd_ind ch)).
Qed.

End IndChainOfInj.

(** A telescope with a binder is a [tProd] or a [tLetIn], hence never an
    inductive application. *)
Lemma it_mkProd_or_LetIn_eq_mkApps_tInd {Δ ind u l ind' u' l'} :
  it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l) = mkApps (tInd ind' u') l' ->
  Δ = [].
Proof.
  destruct Δ as [|d Δ _] using rev_ind; [reflexivity|].
  rewrite it_mkProd_or_LetIn_app. destruct d as [na [b|] ty]; cbn; intros e;
    exfalso; destruct (mkApps_nisApp (eq_sym e) eq_refl) as [e' _];
    discriminate e'.
Qed.

(** The empty-chain instance of the hypothesis, proved: it is pure
    no-confusion for the syntax, and it is here so that the statement above is
    known not to be malformed. *)
Lemma ind_telescope_chain_ind_nil {Δ ind u l ind' u' l'} :
  it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l) = mkApps (tInd ind' u') l' ->
  (context_assumptions Δ = 0) × (ind = ind') × (#|l| = #|l'|).
Proof.
  intros e. pose proof (it_mkProd_or_LetIn_eq_mkApps_tInd e) as ->.
  cbn in e. destruct (mkApps_eq_inj e eq_refl eq_refl) as [e' ->].
  noconf e'. exact (eq_refl, (eq_refl, eq_refl)).
Qed.

(* ========================================================================== *)
(** * 5b. Both readings of injectivity down a telescope live upstream        *)
(*                                                                            *)
(*  The SPINE reading is [PCUICIndSpine.telescope_chain_app_of_inj] and the    *)
(*  SHAPE reading [PCUICRecordEta.ind_arity_upto_tProd_inv_of_inj], each as    *)
(*  far upstream as its first consumer forced it: PCUICValidityFull.v for the  *)
(*  first, Conversion/PCUICAlgoConvType.v for the second.  Sections 119 to 121 *)
(*  of TO_REVIEW.md record why the two readings are different statements and   *)
(*  where each ended up.                                                      *)
(* ========================================================================== *)

(* ========================================================================== *)
(** * 6. The constructor spine                                                *)
(* ========================================================================== *)

(** Everything upstream's [Construct_Ind_ind_eq] reads off the typing of a
    constructor application at an applied inductive type, except the
    identification of the INDICES, which needs the [ctx_inst] premise of
    whatever consumes it and is not part of this statement.

    [nindices] is the length of the spine of the TYPE; [args] is the spine of
    the TERM.  The two are counted separately because they count different
    things: the type carries the parameters and the constructor's indices, the
    term carries the parameters and the constructor's arguments. *)
Record constructor_spine {cf} (Σ : global_env_ext) (Γ : context)
    (ind : inductive) (k : nat) (u : Instance.t) (args : list term)
    (nindices : nat) : Type := {
  cs_mdecl : mutual_inductive_body ;
  cs_idecl : one_inductive_body ;
  cs_cdecl : constructor_body ;
  cs_telescope : context ;
  cs_concl_args : list term ;

  (** the constructor is one of [ind]'s, at a consistent instance *)
  cs_declared : declared_constructor Σ (ind, k) cs_mdecl cs_idecl cs_cdecl ;
  cs_consistent : consistent_instance_ext Σ (ind_universes cs_mdecl) u ;

  (** its type is a telescope of the parameters and its own arguments over
      [ind] itself applied to the parameters and its own indices *)
  cs_type_eq :
    type_of_constructor cs_mdecl cs_cdecl (ind, k) u
      = it_mkProd_or_LetIn cs_telescope (mkApps (tInd ind u) cs_concl_args) ;
  cs_telescope_assumptions :
    context_assumptions cs_telescope
      = (ind_npars cs_mdecl + context_assumptions (cstr_args cs_cdecl))%nat ;
  cs_concl_length :
    #|cs_concl_args| = (ind_npars cs_mdecl + #|cstr_indices cs_cdecl|)%nat ;

  (** the spine of the term is exhausted against that telescope *)
  cs_args_length :
    #|args| = (ind_npars cs_mdecl + context_assumptions (cstr_args cs_cdecl))%nat ;
  (** and the spine of the type against the conclusion *)
  cs_indices_length :
    nindices = (ind_npars cs_mdecl + #|cstr_indices cs_cdecl|)%nat ;

  (** reversed, the spine substitutes for the smashed telescope *)
  cs_subslet : subslet Σ Γ (List.rev args) (smash_context [] cs_telescope) }.
Arguments cs_mdecl {cf Σ Γ ind k u args nindices}.
Arguments cs_idecl {cf Σ Γ ind k u args nindices}.
Arguments cs_cdecl {cf Σ Γ ind k u args nindices}.
Arguments cs_telescope {cf Σ Γ ind k u args nindices}.
Arguments cs_concl_args {cf Σ Γ ind k u args nindices}.
Arguments cs_declared {cf Σ Γ ind k u args nindices}.
Arguments cs_consistent {cf Σ Γ ind k u args nindices}.
Arguments cs_args_length {cf Σ Γ ind k u args nindices}.
Arguments cs_indices_length {cf Σ Γ ind k u args nindices}.
Arguments cs_subslet {cf Σ Γ ind k u args nindices}.

Section ConstructSpine.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** ** The central fact.

    Upstream's [PCUICInductiveInversion.Construct_Ind_ind_eq].  It used to take
    the two injectivity statements of the typed conversion by name,
    [telescope_chain_app] of PCUICIndSpine.v (one application step down a
    telescope over a rigid codomain, injectivity of [tProd]) and
    [ind_telescope_chain_ind] of section 5 (injectivity of applied inductive
    types).  Neither is assumed any more: the first is
    [PCUICIndSpine.telescope_chain_app_of_inj] from Property 1 alone and the
    second [ind_telescope_chain_ind_of_inj] above from Property 1 and its
    reduction half, so what this fact costs is ONE class, Property 1 itself.
    Sections 123 and 124 of TO_REVIEW.md record the wiring and the removal of
    the reduction half.  Validity is still not needed, the subject being typed
    at the inductive application already. *)
Theorem construct_ind_ind_eq
    (hInj : ChainTypeConstructorsInj Σ)
    {Γ ind k u args ind' u' args'} :
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args : mkApps (tInd ind' u') args' ->
  (ind = ind') × constructor_spine Σ Γ ind k u args #|args'|.
Proof using wfΣ.
  intros ht.
  pose proof (@telescope_chain_app_of_inj cf Σ wfΣ hInj) as hsp.
  pose proof (@ind_telescope_chain_ind_of_inj cf Σ wfΣ hInj) as hinj.
  pose proof (typing_construct_app_type ht ind k u args eq_refl) as hcat.
  destruct (construct_app_arity_spine hsp hcat)
    as (mdecl & idecl & cdecl & T0 & declc & cu & sp & ch & hT0).
  destruct (type_of_constructor_shape (u := u) declc)
    as (Δ & l & heq & hass & hlenl).
  rewrite heq in sp.
  destruct (arity_spine_ind_concl Δ sp) as (Δ' & l' & e0 & hl' & hcount).
  rewrite e0 in ch. rewrite e0 in hT0.
  destruct (hinj Γ Δ' ind u l' ind' u' args' hT0 ch)
    as (hΔ' & hindeq & hargs').
  split; [exact hindeq|].
  assert (hlenargs : #|args| = context_assumptions Δ) by lia.
  refine {| cs_mdecl := mdecl ; cs_idecl := idecl ; cs_cdecl := cdecl ;
            cs_telescope := Δ ; cs_concl_args := l ;
            cs_declared := declc ; cs_consistent := cu ;
            cs_type_eq := heq ; cs_telescope_assumptions := hass ;
            cs_concl_length := hlenl |}.
  - rewrite hlenargs. exact hass.
  - rewrite -hargs' hl'. exact hlenl.
  - exact (arity_spine_subslet Δ hlenargs sp).
Qed.

End ConstructSpine.

(* ========================================================================== *)
(** * 7. The three redex obligations of Conversion/PCUICNoBlock.v             *)
(*                                                                            *)
(*  [case_ctor_fires], [proj_ctor_fires] and [fix_fires] are stated there as  *)
(*  [Definition]s; what is proved below has those types VERBATIM, so each     *)
(*  plugs straight into the corresponding [Context] of that file.             *)
(* ========================================================================== *)

Section NoBlockObligations.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Validity, modulo its own residue at the five global heads; the same
    hypothesis PCUICIotaTyping.v and PCUICIndSpine.v carry. *)
Context (gv : validity_global Σ).

(** What the central fact of section 6 costs, now that neither injectivity
    statement is assumed: Property 1, and nothing else. *)
Context (hInj : ChainTypeConstructorsInj Σ).

(** The dichotomy the relevance premises of [wh_iota] and [wh_fix] need: the
    type of a well typed term is a type, and a sort is relevant or
    irrelevant.  Nothing else is behind the "irrelevant escape" of the three
    statements. *)
Lemma relevance_dichotomy {Γ t T} :
  Σ ;;; Γ |- t : T ->
  is_relevant typing Σ Γ T + is_irrelevant typing Σ Γ T.
Proof using wfΣ gv.
  intros ht.
  destruct (validity_mod gv ht) as (_ & s & hs & _). cbn in hs.
  destruct (relevance_of_sort s) eqn:e.
  - left. exists s. exact (hs, e).
  - right. exists s. exact (hs, e).
Qed.

(** ** Iota.

    Of the four premises of [wh_iota], the typing of the scrutinee and the
    branch are read off [inversion_Case]; the constructor's inductive and the
    arity of its spine are section 6; the relevance is the dichotomy above. *)
Context (hIrrelFires : IrrelFiresStatement Σ).

Theorem case_ctor_fires_from : case_ctor_fires Σ.
Proof using wfΣ gv hInj hIrrelFires.
  intros Γ ci p ind k u args brs A ht.
  destruct (inversion_Case ht)
    as (indices & ps & mdecl & idecl & isdecl & hret & hc & hside & hbrs & _).
  cbn zeta in hbrs.
  (* Since [wh_iota_irrel] entered the strategy, an irrelevant scrutinee no
     longer escapes: it steps too.  Building that step needs the rule's own
     conversion premise between the lifted case type and the branch type,
     which [inversion_Case] does not supply, so it is named. *)
  destruct (relevance_dichotomy hc) as [hrel|hirr];
    [|eapply hIrrelFires; [exact isdecl|exact hc|exact hirr]].
  (* the spine *)
  destruct (construct_ind_ind_eq hInj hc) as [-> cs].
  (* the declaration the derivation used is the one [type_Case] used *)
  pose proof (cs.(cs_declared)) as declc.
  unshelve epose proof (isdeclg := declared_inductive_to_gen isdecl); eauto.
  unshelve epose proof (declcg := declared_constructor_to_gen declc); eauto.
  destruct (declared_inductive_inj (proj1 declcg) isdeclg) as [emd eid].
  (* the branch at index [k] *)
  destruct hbrs as [wfbrs brs_ty].
  assert (hnthc : nth_error idecl.(ind_ctors) k = Some cs.(cs_cdecl)).
  { rewrite eid. exact (proj2 declc). }
  destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hnthc)
    as [br [hbr [halpha _]]].
  (* the arity *)
  destruct hside as [enpars _ _ _ _ _ _ _ _].
  assert (hargs : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat).
  { rewrite (cs.(cs_args_length)) -emd -enpars.
    rewrite (eq_context_upto_names_context_assumptions _ _ halpha).
    rewrite cstr_branch_context_assumptions. reflexivity. }
  eexists. eapply wh_iota; eassumption.
Qed.

(** ** Projection.

    Here the spine fact is used twice: to know that the constructor is one of
    the record's, hence (the record having a single constructor) the zeroth,
    and to know that its spine is long enough for the projected argument to be
    there.  [on_declared_projection] supplies both record invariants,
    [ind_ctors idecl = [cdecl]] and [proj_arg < context_assumptions
    (cstr_args cdecl)].  [wh_proj] has no relevance premise, so the escape of
    the statement is not used. *)
Theorem proj_ctor_fires_from : proj_ctor_fires Σ.
Proof using wfΣ hInj.
  intros Γ pr ind k u args A ht.
  destruct (inversion_Proj ht)
    as (ui & mdecl & idecl & cdecl & pdecl & args' & hdecl & hc & hlen & _).
  destruct (construct_ind_ind_eq hInj hc) as [-> cs].
  pose proof (cs.(cs_declared)) as declc.
  destruct (on_declared_projection hdecl) as [[_ hctors] [[[_ _] hlt] _]].
  (* the declarations agree *)
  destruct hdecl as [hdc [hnthp enpars]].
  unshelve epose proof (hdcg := declared_constructor_to_gen hdc); eauto.
  unshelve epose proof (declcg := declared_constructor_to_gen declc); eauto.
  destruct (declared_inductive_inj (proj1 declcg) (proj1 hdcg)) as [emd eid].
  (* a record has one constructor, so [k] is the zeroth *)
  assert (hk : k = 0 /\ cs.(cs_cdecl) = cdecl).
  { pose proof (proj2 declc) as hnthc. rewrite -eid hctors in hnthc.
    destruct k as [|k']; cbn in hnthc; [|now destruct k'].
    noconf hnthc. split; reflexivity. }
  destruct hk as [-> ecd].
  (* the projected argument is in the spine *)
  assert (hlt' : (pr.(proj_npars) + pr.(proj_arg))%nat < #|args|).
  { rewrite (cs.(cs_args_length)) ecd -emd enpars. lia. }
  destruct (nth_error args (pr.(proj_npars) + pr.(proj_arg))) as [arg|] eqn:enth.
  - eexists. eapply wh_proj. exact enth.
  - exfalso. apply nth_error_None in enth. lia.
Qed.

(** ** The fixpoint.

    This one is NOT the constructor spine fact and is not derived from it: by
    the time the structural argument is known to be a constructor application,
    [isConstruct_app] is immediate and nothing about the spine is asked.  What
    it needs is that the structural argument of a well typed fixpoint spine
    has an INDUCTIVE type, and that a value of an inductive type which is not
    neutral is a constructor application.  Both are stated as hypotheses.

    The first is [wf_fixpoint] read through the spine, and needs injectivity
    of [tProd]; note that it does not mention [whnf], so it says nothing about
    reduction. *)
Definition fix_arg_ind_type : Type :=
  forall Γ mfix idx args a narg fn A,
    unfold_fix mfix idx = Some (narg, fn) ->
    #|args| = narg ->
    Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a : A ->
    ∑ ind u sp, Σ ;;; Γ |- a : mkApps (tInd ind u) sp.

(** The second is [no_junk_at_ind] of Conversion/PCUICNoBlock.v (a sort, a
    product, a lambda and an inductive application do not inhabit an inductive
    type) together with the one shape that file's [elim_scrutinee] leaves
    open here, a COFIXPOINT at an inductive type: [wh_cofix_case] and
    [wh_cofix_proj] consume it at a [tCase] and a [tProj], but the fixpoint
    rule has no such escape, so it has to be excluded outright.  Upstream that
    is [PCUICClassification]'s "a cofixpoint's type is coinductive" plus
    [not_isCoFinite]; neither file is on this branch. *)
Definition no_cofix_at_ind : Type :=
  forall Γ mfix idx sp ind u l,
    Σ ;;; Γ |- mkApps (tCoFix mfix idx) sp : mkApps (tInd ind u) l -> False.

Theorem fix_fires_from (hfixarg : fix_arg_ind_type)
    (hjunk : no_junk_at_ind Σ) (hcofix : no_cofix_at_ind) : fix_fires Σ.
Proof using wfΣ gv.
  intros Γ mfix idx args a narg fn A hu hlen hw hn ht.
  destruct (hfixarg Γ mfix idx args a narg fn A hu hlen ht) as (ind & ui & sp & ha).
  (* the escape: an irrelevant structural argument does not step *)
  destruct (relevance_dichotomy ha) as [hrel|hirr];
    [|right; exists (mkApps (tInd ind ui) sp); exact (ha, hirr)].
  left.
  (* a value of an inductive type is a constructor application *)
  destruct (whnf_value_shape hw hn) as
    [s|na A' B|na A' b|ind' u' l|ind' c u' l|mf i l|pr].
  - exfalso. eapply hjunk; [apply ind_junk_tSort|exact ha].
  - exfalso. eapply hjunk; [apply ind_junk_tProd|exact ha].
  - exfalso. eapply hjunk; [apply ind_junk_tLambda|exact ha].
  - exfalso. eapply hjunk; [apply ind_junk_tInd|exact ha].
  - eexists. eapply wh_fix; try eassumption.
    unfold isConstruct_app.
    rewrite (decompose_app_mkApps (tConstruct ind' c u') l eq_refl). reflexivity.
  - exfalso. exact (hcofix _ _ _ _ _ _ _ ha).
  - exfalso. exact (no_typing_tPrim ha).
Qed.

End NoBlockObligations.

(* ========================================================================== *)
(** * 8. What the two obligations of PCUICIotaTyping.v still need             *)
(*                                                                            *)
(*  [branch_spine_subst_stmt] and [proj_arg_typing_stmt] are the other two    *)
(*  clients of this fact, and neither is discharged here.  What separates them*)
(*  from section 6 is recorded, since it is not the spine.                    *)
(*                                                                            *)
(*  [branch_spine_subst_stmt] wants a [subslet] for the BRANCH context, which *)
(*  is [subst_context (List.rev p.(pparams)) 0] of                            *)
(*  [expand_lets_ctx (ind_params mdecl) (cstr_args cdecl)] up to the [inds]   *)
(*  substitution, binder names and the universe instance.  Section 6 produces *)
(*  a [subslet] for [smash_context [] Δ], with [Δ] the whole telescope,       *)
(*  parameters included.  Three steps are missing, none of them about which   *)
(*  constructor is declared:                                                  *)
(*                                                                            *)
(*   - splitting the substitution at the parameters, which is upstream's      *)
(*     [PCUICSpine.spine_subst_smash_app_inv], and identifying the parameter  *)
(*     half with [p.(pparams)] (section 5's hypothesis gives the LENGTH of the*)
(*     type's spine, not its entries);                                        *)
(*   - commuting [smash_context] past that split, upstream's                  *)
(*     [smash_context_subst] and [expand_lets_smash_context];                 *)
(*   - UNsmashing: the statement's substitution is [mk_ctx_subst] over the    *)
(*     branch context, so the let-ins the smashing dropped have to be put back.*)
(*     Upstream that is the [context_subst] half of a [spine_subst], which    *)
(*     [PCUICSpine.ctx_inst_spine_subst] builds from the [ctx_inst] premise   *)
(*     rather than from a smashed subslet.                                    *)
(*                                                                            *)
(*  Of those three, only the IDENTIFICATION is open.  [smash_context_subst]   *)
(*  is in Syntax/PCUICClosed.v, [expand_lets_smash_context] and               *)
(*  [smash_context_app] in PCUICProjTypeValid.v, [subslet_app_inv] and        *)
(*  [subslet_app] in PCUICSubslet.v, and PCUICCasePredicate.v already carries *)
(*  a port of [ctx_inst_spine_subst] and says how it avoided needing          *)
(*  [spine_subst_smash_app_inv], whose only copy is in the dead PCUICSpine.v. *)
(*  So the bookkeeping is mechanical here, not missing; what is genuinely     *)
(*  absent is one fact.                                                       *)
(*                                                                            *)
(*  THAT FACT is the strengthening of section 5's hypothesis from the LENGTHS *)
(*  of the two spines to their ENTRIES.  It cannot be routed around: a well   *)
(*  typed constructor application reaches its ambient type through            *)
(*  [type_Cumul] steps, so the conclusion type is only CONVERTIBLE to the one *)
(*  the declaration computes, and since [cumul_Ind] is stated at a BARE head  *)
(*  the spine relation has to be recovered by inverting a chain of            *)
(*  [cumul_App]s.  That is the inversion this branch parks, not a gap in the  *)
(*  spine machinery.                                                          *)
(*                                                                            *)
(*  Its second component, that the branch's type converts to the case's own   *)
(*  type, additionally needs the constructor's INDICES to be identified with  *)
(*  the case's, which section 5's hypothesis does not give: it deliberately   *)
(*  concludes only that the two spines have the same length, since that is all*)
(*  section 6 needs.  Identifying the entries as well, and the two universe   *)
(*  instances, is a strictly stronger injectivity statement.                  *)
(*                                                                            *)
(*  [proj_arg_typing_stmt] is further away still.  Reading the type of one    *)
(*  entry off the [subslet] of section 6 is [subslet_nth_error]; what that    *)
(*  gives is the argument's type under the PRECEDING ARGUMENTS, whereas       *)
(*  [pdecl.(proj_type)] is, by [on_projection], that same type under the      *)
(*  PRECEDING PROJECTIONS of the scrutinee.  Upstream bridges the two with    *)
(*  [PCUICInductiveInversion.projection_subslet], which needs the projections *)
(*  of a constructor application to convert to its arguments, that is exactly *)
(*  rule [cumul_proj], the rule whose right-hand side [proj_arg_typing_stmt]  *)
(*  is being asked to retype.  Upstream that is not a circle because the      *)
(*  conversion there is untyped and subject reduction is proved after it; on  *)
(*  this branch the two are the same statement, so the bridge has to come from*)
(*  somewhere else, presumably the eta rule for records that                  *)
(*  PCUICRecordEta.v already carries.                                         *)
(* ========================================================================== *)
