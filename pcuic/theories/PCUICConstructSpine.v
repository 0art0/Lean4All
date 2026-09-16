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
    conversion is what identifies the two, and it is stated as the named
    hypothesis [ind_telescope_chain_ind] with the comment there.  Its
    empty-chain instance is proved, as [ind_telescope_chain_ind_nil], so that
    the statement is known not to be malformed.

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
     PCUICSigmaCalculus PCUICUnivSubstitutionConv
     PCUICGlobalEnv PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICClosed
     PCUICValidity PCUICValidityCase PCUICIndSpine PCUICIotaTyping
     PCUICCasePredicate
     PCUICSortRelevance PCUICTypeShape.
(** [PCUICNormal] (through [PCUICNormalCaseRelevance]) first: both it and
    [PCUICNormalLegacy] define [whnf], [whne] and [whred1], and this file is
    about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalCaseRelevance.
From MetaRocq.PCUIC Require Import
     PCUICNormalLegacy PCUICAlgoConv PCUICWhnfProgress PCUICNoBlock
     PCUICOpenStatements
     PCUICValidityFull.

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
    @cumulSpec0 _ typing Σ Γ Conv A B (tSort s) ->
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

(** ** Three syntactic facts the parameter identification needs

    [to_extended_list_k] looks only at which declarations are assumptions and
    at the length, so it survives an instance; its entries are [tRel]s, so an
    instance is the identity on them; and substituting past a lift drops the
    part of the substitution the lift jumped over. *)

Lemma to_extended_list_k_subst_instance u (Γ : context) k :
  to_extended_list_k (subst_instance u Γ) k = to_extended_list_k Γ k.
Proof.
  unfold to_extended_list_k. revert k.
  generalize (@nil term) at 1 2.
  induction Γ as [|d Γ ih]; intros acc k; [reflexivity|].
  destruct d as [na [b|] t]; cbn; now rewrite ih.
Qed.

Lemma map_subst_instance_to_extended_list_k u (Δ : context) k :
  map (subst_instance u) (to_extended_list_k Δ k) = to_extended_list_k Δ k.
Proof.
  pose proof (to_extended_list_k_spec Δ k) as h.
  revert h. generalize (to_extended_list_k Δ k) as ls.
  induction ls as [|x ls ih]; cbn; [reflexivity|].
  intro h. depelim h. destruct H as [n [-> _]]. cbn. f_equal. now apply ih.
Qed.

Lemma subst_lift0_skipn (s : list term) n t :
  n <= #|s| -> subst0 s (lift0 n t) = subst0 (skipn n s) t.
Proof.
  intro hn.
  rewrite -{1}(firstn_skipn n s) subst_app_simpl.
  rewrite firstn_length_le //.
  rewrite -(commut_lift_subst_rec t (skipn n s) n 0 0) //.
  rewrite (simpl_subst_k (firstn n s) _ 0 n) //.
  now rewrite firstn_length_le.
Qed.

Section ConstructorType.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma type_of_constructor_shape {ind k u mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  ∑ Δ l,
    (type_of_constructor mdecl cdecl (ind, k) u
       = it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
    × (context_assumptions Δ
       = (ind_npars mdecl + context_assumptions (cstr_args cdecl))%nat)
    × (#|l| = (ind_npars mdecl + #|cstr_indices cdecl|)%nat)
    × (forall args s, context_subst Δ args s ->
         firstn (ind_npars mdecl) (map (subst0 s) l)
         = firstn (ind_npars mdecl) args)
    × (Δ = subst_context (inds (inductive_mind ind) u (ind_bodies mdecl)) 0
             (subst_instance u (ind_params mdecl ,,, cstr_args cdecl)))
    × (forall args s, context_subst Δ args s ->
         skipn (ind_npars mdecl) (map (subst0 s) l)
         = map (fun t => subst (s ++ inds (inductive_mind ind) u
                                     (ind_bodies mdecl)) 0 (subst_instance u t))
               (cstr_indices cdecl)).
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
  eexists _, _. refine (eq_refl, (_, (_, (_, (eq_refl, _))))).
  - rewrite context_assumptions_subst_context context_assumptions_subst_instance.
    rewrite context_assumptions_app hnpars. lia.
  - rewrite !length_map length_app.
    rewrite (to_extended_list_k_length (ind_params mdecl)) hnpars. reflexivity.
  - (* the parameter identification: the conclusion's parameter spine is
       [to_extended_list_k] of the parameters, which the spine's own
       substitution sends back to the first [ind_npars] arguments *)
    intros args s hcs.
    rewrite Nat.add_0_r !map_app map_subst_instance_to_extended_list_k.
    rewrite map_subst_to_extended_list_k_lt; [len; lia|].
    assert (elen : #|map (subst0 s)
                      (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl|)|
                   = ind_npars mdecl).
    { rewrite length_map to_extended_list_k_length. exact hnpars. }
    rewrite firstn_app elen Nat.sub_diag firstn_O app_nil_r.
    rewrite firstn_all2; [rewrite elen; lia|].
    rewrite PCUICUnivSubstitutionConv.subst_instance_app_ctx subst_context_app'
      in hcs.
    pose proof (hlens := context_subst_length hcs).
    assert (hle : #|cstr_args cdecl| <= #|s|) by (revert hlens; len; lia).
    destruct (context_subst_app hcs) as [_ hcsp].
    pose proof (hte := context_subst_subst_to_extended_list_k hcsp).
    rewrite to_extended_list_k_subst to_extended_list_k_subst_instance in hte.
    rewrite context_assumptions_subst_context context_assumptions_subst_instance
      hnpars in hte.
    rewrite -hte.
    rewrite -{1}(Nat.add_0_r #|cstr_args cdecl|) to_extended_list_k_lift.
    rewrite map_map_compose.
    rewrite (map_ext (fun t => subst0 s (lift0 #|cstr_args cdecl| t))
                     (subst0 (skipn #|cstr_args cdecl| s)));
      [intro; now apply subst_lift0_skipn|].
    now len.
  - (* the index identification: what is left of the conclusion's spine after
       the parameters is the DECLARED indices, the [inds] substitution merged
       into the spine's own by [subst_app_simpl] *)
    intros args s hcs.
    pose proof (hlens := context_subst_length hcs). revert hlens. len.
    intro hlens.
    rewrite !map_app !map_map_compose.
    assert (elen : #|map (fun x : term => subst0 s
                      (subst (inds (inductive_mind ind) u (ind_bodies mdecl))
                         (#|cstr_args cdecl| + #|ind_params mdecl|) x@[u]))
                      (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl|)|
                   = ind_npars mdecl)
      by (rewrite length_map to_extended_list_k_length; exact hnpars).
    rewrite -elen skipn_all_app. apply map_ext. intro t.
    rewrite (subst_app_simpl s (inds (inductive_mind ind) u (ind_bodies mdecl)) 0
               (subst_instance u t)).
    cbn [Nat.add]. f_equal. f_equal. lia.
Qed.


(** The constructor's ARGUMENT telescope, once its own parameters are
    substituted, IS the branch context that [case_branch_context] builds, at
    those parameters and that instance.  Both sides are
    [cstr_args cdecl] with the [inds] substitution and the instance applied;
    what separates them is that [cstr_branch_context] expands the parameters'
    lets first and carries the declaration's ABSTRACT instance, which
    [subst_instance_id_mdecl] turns back into [u].

    The [assumption_context] on the parameters is the restriction already in
    force upstream of here: [conv_spine] cannot walk past a let in the declared
    telescope either. *)
Lemma cstr_args_branch_context {ind k u mdecl idecl cdecl} (pars : list term) :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  assumption_context (ind_params mdecl) ->
  subst_context (List.rev pars) 0
    (subst_context (inds (inductive_mind ind) u (ind_bodies mdecl))
       #|ind_params mdecl| (subst_instance u (cstr_args cdecl)))
  = inst_case_context pars u (cstr_branch_context ind mdecl cdecl).
Proof using wfΣ.
  intros declc cu hass.
  rewrite /inst_case_context /cstr_branch_context.
  rewrite (expand_lets_ctx_assumption_context _ _ hass).
  rewrite subst_instance_subst_context subst_instance_inds.
  rewrite (subst_instance_id_mdecl Σ u mdecl cu).
  reflexivity.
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
    × Chain Σ Γ T0 T.
Proof.
  induction 1 as [mdecl idecl cdecl wfΓ declc cu
                 |args na A B s a hcat ih hprod ha
                 |args A B s hcat ih hB hc].
  - eexists _, _, _, _.
    refine (declc, (cu, (arity_spine_nil _ _, chain_nil _ _ _))).
  - destruct ih as (mdecl & idecl & cdecl & T0 & declc & cu & sp & ch).
    (* where the spine started: a telescope over the constructor's own
       inductive, applied *)
    destruct (type_of_constructor_shape (u := u) declc) as (Δ & l & heq & _ & _).
    (* and so, where it has arrived: a telescope over the same *)
    pose proof sp as sp'. rewrite heq in sp'.
    destruct (arity_spine_ind_concl Δ sp') as (Δ' & l' & e0 & _ & _).
    subst T0.
    destruct (h Γ Δ' (mkApps (tInd ind u) l') na A B s a
                (inl (rigid_concl_ind ind u l')) ch hprod ha) as [T1 [sp1 ch1]].
    eexists _, _, _, _.
    refine (declc, (cu, (arity_spine_snoc sp sp1, ch1))).
  - destruct ih as (mdecl & idecl & cdecl & T0 & declc & cu & sp & ch).
    eexists _, _, _, _.
    refine (declc, (cu, (sp, _))).
    eapply chain_snoc; [exact ch|]. exists s. exact hc.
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
(*  It is stated here as a hypothesis.  It is PROVED, in                      *)
(*  Conversion/PCUICChainProdInj.v as [ind_telescope_chain_ind_of], by the    *)
(*  same argument as [chain_tProd_inj] and on the same hypotheses minus (O3),  *)
(*  which the shape propagation does not need.                                 *)
(*  And again in PCUICInjectivity.v as [ind_telescope_chain_ind_of_inj],      *)
(*  from the injectivity of the type constructors (Property 1 of Meven        *)
(*  Lennon-Bertrand, FSCD 2025), where it costs neither (O8) nor (O3): the    *)
(*  name comes from [tca_Ind], which shares it between the two sides by       *)
(*  construction, and the length from [conv_spine_length].                    *)
(*  It is the inductive analogue of the injectivity of [tProd] that           *)
(*  Conversion/PCUICTypeShape.v parks as [ind_arity_upto_tProd_inv] and       *)
(*  PCUICIndSpine.v parks as [telescope_chain_app].  Upstream both come out of *)
(*  confluence of the untyped reduction, and none of the files that establish  *)
(*  it survives on this branch, which is why the route here goes through the   *)
(*  algorithmic relation instead.                                             *)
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
    Chain Σ Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
              (mkApps (tInd ind' u') l') ->
    (context_assumptions Δ = 0) × (ind = ind') × (#|l| = #|l'|).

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
(** * 5b. The spine as a [ctx_inst], with the let-ins still in place          *)
(*                                                                            *)
(*  [arity_spine_subslet] of PCUICIndSpine.v reads the spine as a [subslet]   *)
(*  for the SMASHED telescope, which is what counting needs and what the      *)
(*  redex obligations of section 7 use.  What the two obligations of          *)
(*  PCUICIotaTyping.v need instead is the telescope UNsmashed: their          *)
(*  substitution is [mk_ctx_subst] over a branch context that still has its   *)
(*  let-ins, and a [subslet] over a smashed context has lost them.            *)
(*                                                                            *)
(*  The unsmashed reading is a [ctx_inst] over [List.rev] of the telescope,   *)
(*  by the same induction, from the outermost binder in: an assumption is a   *)
(*  [ctx_inst_ass] and carries the argument's typing, a definition is a       *)
(*  [ctx_inst_def] and carries nothing, which is exactly the asymmetry        *)
(*  between [arity_spine_ass] and [arity_spine_def].  PCUICCasePredicate.v    *)
(*  then turns it into the [context_subst] and the [subslet] over the         *)
(*  telescope itself ([ctx_inst_context_subst], [ctx_inst_subslet]).          *)
(* ========================================================================== *)

Section CtxInstSpine.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A telescope with no assumptions is instantiated by the empty spine.  No
    typing is needed: [ctx_inst_def] carries none. *)
Lemma ctx_inst_no_assumptions {Γ} Δ :
  context_assumptions Δ = 0 ->
  ctx_inst (typing Σ) Γ [] (List.rev Δ).
Proof using Type.
  induction Δ using ctx_length_rev_ind; intro hass.
  - constructor.
  - rename Γ0 into Δ. rename X into IH.
    rewrite context_assumptions_app in hass.
    destruct d as [na [b|] ty]; cbn in hass; [|lia].
    rewrite List.rev_app_distr. cbn [List.rev List.app].
    constructor. rewrite subst_telescope_subst_context.
    refine (IH (subst_context [b] 0 Δ) _ _); [len; lia|].
    rewrite context_assumptions_subst_context. lia.
Qed.

(** The spine, read off the telescope with its definitions kept. *)
Lemma arity_spine_ctx_inst {Γ} Δ {B args B'} :
  #|args| = context_assumptions Δ ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ B) args B' ->
  ctx_inst (typing Σ) Γ args (List.rev Δ).
Proof using Type.
  revert B args B'.
  induction Δ using ctx_length_rev_ind; intros B args B' hlen sp.
  - cbn in hlen. destruct args as [|a args]; [constructor|discriminate hlen].
  - rename Γ0 into Δ. rename X into IH.
    rewrite it_mkProd_or_LetIn_app in sp.
    rewrite context_assumptions_app in hlen.
    rewrite List.rev_app_distr. cbn [List.rev List.app].
    destruct d as [na [b|] ty]; cbn in sp, hlen |- *.
    + rewrite Nat.add_0_r in hlen.
      depelim sp.
      * constructor. rewrite subst_telescope_subst_context.
        refine (ctx_inst_no_assumptions (subst_context [b] 0 Δ) _).
        rewrite context_assumptions_subst_context. cbn in hlen. lia.
      * constructor. rewrite subst_telescope_subst_context.
        refine (IH (subst_context [b] 0 Δ) _ _ _ _ _ _); [len; lia|len; lia|].
        rewrite /subst1 subst_it_mkProd_or_LetIn in sp. exact sp.
    + destruct args as [|a args]; [cbn in hlen; lia|].
      cbn in hlen. depelim sp.
      constructor; [eassumption|].
      rewrite subst_telescope_subst_context.
      refine (IH (subst_context [a] 0 Δ) _ _ _ _ _ _); [len; lia|len; lia|].
      rewrite /subst1 subst_it_mkProd_or_LetIn in sp. exact sp.
Qed.


(** ** Tracking the substitution the spine builds

    [arity_spine_ind_concl] records only the LENGTH of the residual conclusion
    spine.  What the constructor's parameters need is its CONTENT: the residual
    is the declared conclusion with the telescope substituted, and the
    substitution is the one [context_subst] names.  These two build a
    [context_subst] at the OUTERMOST declaration, which is the direction the
    spine is consumed in and the opposite of the one [context_subst] recurses
    in. *)

Lemma context_subst_snoc_ass {Δ args s} {na : aname} {A a} :
  #|s| = #|Δ| ->
  context_subst (subst_context [a] 0 Δ) args s ->
  context_subst (Δ ++ [vass na A]) (a :: args) (s ++ [a]).
Proof using Type.
  induction Δ as [|d Δ ih] in args, s |- *; intros hlen h.
  - cbn in h |- *. depelim h.
    exact (context_subst_ass [] [] [] na A a context_subst_nil).
  - rewrite subst_context_snoc Nat.add_0_r in h.
    destruct d as [na' [b'|] T']; cbn in h |- *.
    + depelim h.
      assert (hs0 : #|s0| = #|Δ|).
      { pose proof (hcl := context_subst_length h).
        rewrite subst_context_length in hcl. lia. }
      assert (eb : subst0 s0 (subst [a] #|Δ| b') = subst0 (s0 ++ [a]) b')
        by (rewrite subst_app_simpl hs0 //).
      rewrite eb.
      exact (context_subst_def _ _ _ na' b' T' (ih _ _ hs0 h)).
    + depelim h.
      assert (hs0 : #|s0| = #|Δ|) by (cbn in hlen; lia).
      exact (context_subst_ass _ _ _ na' T' _ (ih _ _ hs0 h)).
Qed.

Lemma context_subst_snoc_def {Δ args s} {na : aname} {b A} :
  #|s| = #|Δ| ->
  context_subst (subst_context [b] 0 Δ) args s ->
  context_subst (Δ ++ [vdef na b A]) args (s ++ [b]).
Proof using Type.
  induction Δ as [|d Δ ih] in args, s |- *; intros hlen h.
  - cbn in h |- *. depelim h.
    relativize [b].
    1: exact (context_subst_def [] [] [] na b A context_subst_nil).
    cbn. now rewrite subst_empty.
  - rewrite subst_context_snoc Nat.add_0_r in h.
    destruct d as [na' [b'|] T']; cbn in h |- *.
    + depelim h.
      assert (hs0 : #|s0| = #|Δ|).
      { pose proof (hcl := context_subst_length h).
        rewrite subst_context_length in hcl. lia. }
      assert (eb : subst0 s0 (subst [b] #|Δ| b') = subst0 (s0 ++ [b]) b')
        by (rewrite subst_app_simpl hs0 //).
      rewrite eb.
      exact (context_subst_def _ _ _ na' b' T' (ih _ _ hs0 h)).
    + depelim h.
      assert (hs0 : #|s0| = #|Δ|) by (cbn in hlen; lia).
      exact (context_subst_ass _ _ _ na' T' _ (ih _ _ hs0 h)).
Qed.

(** The residual conclusion, with its substitution named.  [telescope_ind_whred_nil]
    of Conversion/PCUICChainProdInj.v does the zeta half of this without
    tracking anything; here the two halves are done at once, because the
    substitution has to be threaded through both. *)
Lemma arity_spine_whred_concl {Γ} Δ {ind uu l args T0} :
  #|args| = context_assumptions Δ ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind uu) l)) args T0 ->
  ∑ s, context_subst Δ args s
       × whred (Σ := Σ) Γ T0 (mkApps (tInd ind uu) (map (subst0 s) l)).
Proof using Type.
  induction Δ using ctx_length_rev_ind in l, args, T0 |- *; intros hlen sp.
  - cbn in sp, hlen.
    destruct (arity_spine_nonbinder sp
                (fun na a A B e => mkApps_tInd_not_tLetIn e)
                (fun na A B e => mkApps_tInd_not_tProd e)) as [-> ->].
    exists []. split; [constructor|].
    rewrite (map_ext (subst0 []) id); [intro; apply subst_empty|].
    rewrite map_id. apply whred_refl.
  - rename Γ0 into Δ. rename X into IH.
    rewrite it_mkProd_or_LetIn_app in sp.
    rewrite context_assumptions_app in hlen.
    destruct d as [na [b|] A]; cbn in sp, hlen |- *.
    + (* a definition: the spine either steps past it or stops at it *)
      rewrite Nat.add_0_r in hlen.
      assert (ebody : forall t, (it_mkProd_or_LetIn Δ (mkApps (tInd ind uu) l)) {0 := t}
                = it_mkProd_or_LetIn (subst_context [t] 0 Δ)
                    (mkApps (tInd ind uu) (map (subst [t] #|Δ|) l))).
      { intro t. rewrite /subst1 subst_it_mkProd_or_LetIn subst_mkApps /=.
        now rewrite Nat.add_0_r. }
      assert (hIH : forall T1,
                arity_spine (Σ := Σ) Γ
                  (it_mkProd_or_LetIn (subst_context [b] 0 Δ)
                     (mkApps (tInd ind uu) (map (subst [b] #|Δ|) l))) args T1 ->
                ∑ s, context_subst (Δ ++ [vdef na b A]) args s
                     × whred (Σ := Σ) Γ T1 (mkApps (tInd ind uu) (map (subst0 s) l))).
      { intros T1 sp1.
        destruct (IH (subst_context [b] 0 Δ) ltac:(rewrite subst_context_length; lia)
                    (map (subst [b] #|Δ|) l) args T1
                    ltac:(rewrite context_assumptions_subst_context; lia) sp1)
          as (s0 & hcs & hw).
        assert (hs0 : #|s0| = #|Δ|).
        { pose proof (hcl := context_subst_length hcs).
          rewrite subst_context_length in hcl. lia. }
        exists (s0 ++ [b]). split; [now apply context_subst_snoc_def|].
        rewrite map_map_compose in hw.
        rewrite (map_ext (fun x => subst0 s0 (subst [b] #|Δ| x))
                   (subst0 (s0 ++ [b]))) in hw;
          [intro; rewrite subst_app_simpl hs0 //|].
        exact hw. }
      depelim sp.
      * (* the spine stops at the let: one zeta step, then the same statement *)
        destruct (hIH _ (arity_spine_nil _ _)) as (s & hcs & hw).
        exists s. split; [exact hcs|].
        eapply whred_step; [apply wh_zeta|]. rewrite ebody. exact hw.
      * rewrite ebody in sp. exact (hIH _ sp).
    + (* an assumption *)
      destruct args as [|a args]; [cbn in hlen; lia|].
      cbn in hlen. depelim sp.
      rewrite /subst1 subst_it_mkProd_or_LetIn subst_mkApps /= Nat.add_0_r in sp.
      destruct (IH (subst_context [a] 0 Δ) ltac:(rewrite subst_context_length; lia)
                  (map (subst [a] #|Δ|) l) args _
                  ltac:(rewrite context_assumptions_subst_context; lia) sp)
        as (s0 & hcs & hw).
      assert (hs0 : #|s0| = #|Δ|).
      { pose proof (hcl := context_subst_length hcs).
        rewrite subst_context_length in hcl. lia. }
      exists (s0 ++ [a]). split; [now apply context_subst_snoc_ass|].
      rewrite map_map_compose in hw.
      rewrite (map_ext (fun x => subst0 s0 (subst [a] #|Δ| x))
                 (subst0 (s0 ++ [a]))) in hw;
        [intro; rewrite subst_app_simpl hs0 //|].
      exact hw.
Qed.

End CtxInstSpine.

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
  cs_subslet : subslet Σ Γ (List.rev args) (smash_context [] cs_telescope) ;

  (** and, UNsmashed, it instantiates the telescope itself.  This is the
      reading the two obligations of PCUICIotaTyping.v need, their
      substitution being [mk_ctx_subst] over a context that still has its
      let-ins; PCUICCasePredicate.[ctx_inst_context_subst] and
      [ctx_inst_subslet] read the [context_subst] and the [subslet] off it. *)
  cs_ctx_inst : ctx_inst (typing Σ) Γ args (List.rev cs_telescope) }.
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
Arguments cs_ctx_inst {cf Σ Γ ind k u args nindices}.

Section ConstructSpine.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** ** The central fact.

    Upstream's [PCUICInductiveInversion.Construct_Ind_ind_eq].  The two
    hypotheses are the two injectivity statements of the typed conversion,
    neither of them about constructors: [telescope_chain_app] of
    PCUICIndSpine.v (one application step down a telescope over a rigid
    codomain, injectivity of [tProd]) and [ind_telescope_chain_ind] of
    section 5 (injectivity of applied inductive types).  Nothing else is assumed; in particular validity is not needed,
    the subject being typed at the inductive application already. *)
Theorem construct_ind_ind_eq
    (hsp : telescope_chain_app Σ) (hinj : ind_telescope_chain_ind Σ)
    {Γ ind k u args ind' u' args'} :
  Σ ;;; Γ |- mkApps (tConstruct ind k u) args : mkApps (tInd ind' u') args' ->
  (ind = ind') × constructor_spine Σ Γ ind k u args #|args'|.
Proof using wfΣ.
  intros ht.
  pose proof (typing_construct_app_type ht ind k u args eq_refl) as hcat.
  destruct (construct_app_arity_spine hsp hcat)
    as (mdecl & idecl & cdecl & T0 & declc & cu & sp & ch).
  destruct (type_of_constructor_shape (u := u) declc)
    as (Δ & l & heq & hass & hlenl & _).
  rewrite heq in sp.
  destruct (arity_spine_ind_concl Δ sp) as (Δ' & l' & e0 & hl' & hcount).
  rewrite e0 in ch.
  destruct (hinj Γ Δ' ind u l' ind' u' args' ch) as (hΔ' & hindeq & hargs').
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
  - exact (arity_spine_ctx_inst Δ hlenargs sp).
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

(** Validity is a THEOREM here ([PCUICValidityFull.validity_global_of]), since
    [type_Proj] carries the typing of its conclusion type. *)
Local Definition gv : validity_global Σ := validity_global_of (wfΣ := wfΣ).
Context (hsp : telescope_chain_app Σ).
Context (hinj : ind_telescope_chain_ind Σ).

(** The dichotomy the relevance premises of [wh_iota] and [wh_fix] need: the
    type of a well typed term is a type, and a sort is relevant or
    irrelevant.  Nothing else is behind the "irrelevant escape" of the three
    statements. *)
Lemma relevance_dichotomy {Γ t T} :
  Σ ;;; Γ |- t : T ->
  is_relevant typing Σ Γ T + is_irrelevant typing Σ Γ T.
Proof using wfΣ.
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
Proof using wfΣ hsp hinj hIrrelFires.
  intros Γ ci p ind k u args brs A ht.
  destruct (inversion_Case ht)
    as (indices & ps & mdecl & idecl & isdecl & hret & hc & hside & hbrs & _).
  cbn zeta in hbrs.
  (* Since [wh_iota_irrel] entered the strategy, an irrelevant scrutinee no
     longer escapes: it steps too.  Building that step needs the rule's own
     conversion premise between the lifted case type and the branch type,
     which [inversion_Case] does not supply, so it is named. *)
  (* The split is now the OPERATIONAL one the rules select on, read off the
     declaration rather than off a sorting of the scrutinee's type; the
     semantic relevance each rule also carries comes back from it through
     [case_inductive_relevance]. *)
  pose proof (hlook := inductive_relevance_declared (wfΣ := wfΣ) isdecl).
  destruct (case_inductive_relevance (wfΣ := wfΣ) idecl.(ind_relevance) isdecl
              (typing_wf_local hc) hside hlook) as (ss & hss & hsr).
  destruct idecl.(ind_relevance) eqn:eir; try rewrite eir in hlook.
  2:{ eapply hIrrelFires; [exact isdecl|exact hc|exists ss; exact (hss, hsr)]. }
  assert (hrel : is_relevant typing Σ Γ
            (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)))
    by (exists ss; exact (hss, hsr)).
  (* the spine *)
  destruct (construct_ind_ind_eq hsp hinj hc) as [-> cs].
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
Proof using wfΣ hsp hinj.
  intros Γ pr ind k u args A ht.
  destruct (inversion_Proj ht)
    as (ui & mdecl & idecl & cdecl & pdecl & args' & hdecl & hc & hlen & _).
  destruct (construct_ind_ind_eq hsp hinj hc) as [-> cs].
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
    reduction.  It reports the DECLARED inductive as well, because the rules
    select relevance operationally: [fix_relevance] reads the inductive of the
    recursive argument off the fixpoint's telescope, and what makes the
    selector agree with the argument's type is that the two inductives are the
    same one.  Both come out of [wf_fixpoint] read through the spine.

    It is a THEOREM, [fix_arg_ind_type_of_inj] in section 17 of
    PCUICInjectivity.v, from [telescope_chain_app] and validity: the
    spine is replayed over the declared telescope, cut at the recursive
    argument's position, and read off as a substitution for the SMASHED outer
    segment, which is where [check_one_fix] looked.  It stays a hypothesis
    here because PCUICInjectivity.v depends on this file; section 18 there
    gives the versions with it discharged. *)
Definition fix_arg_ind_type : Type :=
  forall Γ mfix idx args a narg fn A,
    unfold_fix mfix idx = Some (narg, fn) ->
    #|args| = narg ->
    Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a : A ->
    ∑ ind u sp mdecl idecl,
      declared_inductive Σ ind mdecl idecl
      × (fix_recursive_inductive mfix idx = Some ind)
      × (Σ ;;; Γ |- a : mkApps (tInd ind u) sp).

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

(** The selector is defined on a well typed fixpoint application, which is
    what refutes the [whb_fix_norel] leaf of progress. *)
Theorem fix_relevance_defined_from (hfixarg : fix_arg_ind_type) :
  fix_relevance_defined Σ.
Proof using wfΣ.
  intros Γ mfix idx args a narg fn A hu hlen ht.
  destruct (hfixarg Γ mfix idx args a narg fn A hu hlen ht)
    as (ind & ui & sp & mdecl & idecl & hdecl & hrec & ha).
  unfold fix_relevance. rewrite hrec.
  rewrite (inductive_relevance_declared (wfΣ := wfΣ) hdecl). discriminate.
Qed.

Theorem fix_fires_from (hfixarg : fix_arg_ind_type)
    (hIndRel : ind_relevance_certificate Σ)
    (hjunk : no_junk_at_ind Σ) (hcofix : no_cofix_at_ind) : fix_fires Σ.
Proof using wfΣ.
  intros Γ mfix idx args a narg fn A hu hlen hw hn ht.
  destruct (hfixarg Γ mfix idx args a narg fn A hu hlen ht)
    as (ind & ui & sp & mdecl & idecl & hdecl & hrec & ha).
  (* the split is the OPERATIONAL one the rules select on *)
  pose proof (hlook := inductive_relevance_declared (wfΣ := wfΣ) hdecl).
  assert (hfr : fix_relevance Σ mfix idx = Some idecl.(ind_relevance))
    by (unfold fix_relevance; now rewrite hrec hlook).
  destruct idecl.(ind_relevance) eqn:eir.
  2:{ right. rewrite hfr; congruence. }
  left.
  assert (hlookR : inductive_relevance Σ ind = Some Relevant)
    by (rewrite hlook; congruence).
  assert (hfrR : fix_relevance Σ mfix idx = Some Relevant)
    by (rewrite hfr; congruence).
  assert (hrel : is_relevant typing Σ Γ (mkApps (tInd ind ui) sp))
    by (eapply hIndRel; [exact ha|exact hlookR]).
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
(*     This one is DONE: section 5b reads the spine as a [ctx_inst] over      *)
(*     [List.rev] of the telescope, [cs_ctx_inst] carries it, and             *)
(*     PCUICCasePredicate.[ctx_inst_context_subst] and [ctx_inst_subslet]     *)
(*     turn it into the [context_subst] and the [subslet] the statement asks  *)
(*     for.                                                                   *)
(*                                                                            *)
(*  Of the other two, only the IDENTIFICATION was open, and                   *)
(*  [Conversion/PCUICChainProdInj.ind_telescope_chain_ind_entries] gives the  *)
(*  entries and the universe instances, not merely the lengths.               *)
(*  [smash_context_subst] is in Syntax/PCUICClosed.v,                         *)
(*  [expand_lets_smash_context] and [smash_context_app] in                    *)
(*  PCUICProjTypeValid.v, and [subslet_app_inv] and [subslet_app] in          *)
(*  PCUICSubslet.v.                                                           *)
(*                                                                            *)
(*  WHAT BLOCKS IT NOW, precisely.  The entries arrive as CONVERSIONS,        *)
(*  necessarily: a well typed constructor application reaches its ambient type*)
(*  through [type_Cumul] steps, so its own parameters are only CONVERTIBLE to *)
(*  [p.(pparams)] and its instance only comparable to [p.(puinst)], never     *)
(*  equal.  That is the substitution congruence at many holes, and that       *)
(*  congruence is proved, [Typing/PCUICSubstCongr.typing_subst_congr], at no  *)
(*  open assumption.                                                          *)
(*                                                                            *)
(*  It is not enough, and the reason is the SHAPE of what injectivity gives.  *)
(*  [ind_telescope_chain_ind_entries] returns [All2 (TChain Γ)] on the        *)
(*  entries: a CHAIN of conversions per entry, each step at its own type      *)
(*  index, because [Chain] composes steps that [cumul_Trans] cannot, its      *)
(*  index being fixed.  [typing_subst_congr] asks for the opposite: its       *)
(*  [conv_subst] record wants, per variable, ONE conversion at the type the   *)
(*  telescope prescribes, [((lift0 (S x)) (decl_type decl)).[σ]].  Collapsing  *)
(*  a chain into one conversion at a prescribed type is uniqueness of types,  *)
(*  which this branch does not have and which is not in view.                 *)
(*                                                                            *)
(*  WHAT WOULD REMOVE IT, and it is not uniqueness of types.  Each SINGLE     *)
(*  step of the chain gives more than a [TChain] step: [step_ind] obtains a   *)
(*  [conv_spine], whose entries are compared at the successive domains of     *)
(*  [idecl.(ind_type)@[u]] under the preceding entries, which is exactly the  *)
(*  type [conv_subst] prescribes.  So one step already builds a [conv_subst]  *)
(*  from the declared telescope at that step's instance.  What the chain      *)
(*  loses is only the COMPOSITION, and the composition can be done at the     *)
(*  declared telescope instead of at an abstract pair of types: at step [k]   *)
(*  the comparison happens at [ind_type@[u_k]] under [args_k], and that type  *)
(*  converts to [ind_type@[u_0]] under [args_0] by                            *)
(*  [Typing/PCUICUnivInstanceCongr.typing_univ_instance_congr] (the instances *)
(*  are related, [cmp_universe_instance] at [Conv] being transitive) followed *)
(*  by [typing_subst_congr] on the induction hypothesis.  One [cumul_Cumul]   *)
(*  moves the step to the reference type and one [cumul_Trans] composes it.   *)
(*  No injectivity of [tProd] is needed for this, because the two heads are   *)
(*  the SAME declared telescope and their products are exposed syntactically. *)
(*                                                                            *)
(*  So the next thing to build is a strengthening of [chain_ind_gen] whose    *)
(*  output is a [conv_subst] over the declared parameter-and-indices          *)
(*  telescope rather than an [All2 (TChain Γ)], with that record as the       *)
(*  induction's invariant.  Everything it needs now exists.                   *)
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
