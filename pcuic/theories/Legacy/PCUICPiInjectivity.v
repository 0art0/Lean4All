(* Distributed under the terms of the MIT license. *)
(** Product-conversion inversion and the limits of syntactic chain invariants.
   Refute application transport from arbitrary source terms, restrict it to
   rigid telescopes, and isolate the product and no-confusion facts needed by
   clients. Longer notes: [proof-commentary.md#pcuicpiinjectivity]. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
     PCUICSubslet PCUICValidity PCUICValidityCase PCUICValidityProj PCUICValidityFull PCUICIndSpine
     PCUICSortRelevance PCUICTypeShape.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * 1. What an [arity_spine] can start at                                   *)
(*                                                                            *)
(*  [arity_spine Γ T args T'] has three constructors, and the only one that    *)
(*  accepts a non-empty [args] asks [T] to be a [tProd] or a [tLetIn].  So a   *)
(*  spine of length one cannot start at an application, and in particular not  *)
(*  at a beta redex.  This is the entire content of the refutation below.      *)
(* ========================================================================== *)

Section SpineHead.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma no_arity_spine_tApp {Γ f b a T1} :
  arity_spine (Σ := Σ) Γ (tApp f b) [a] T1 -> False.
Proof using Type. intros sp. depelim sp. Qed.

Lemma no_arity_spine_tSort {Γ s a T1} :
  arity_spine (Σ := Σ) Γ (tSort s) [a] T1 -> False.
Proof using Type. intros sp. depelim sp. Qed.

End SpineHead.

(* ========================================================================== *)
(** * 2. [arity_spine_chain_app] is false                                     *)
(* ========================================================================== *)

Section Refutation.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition anonR := {| binder_name := nAnon; binder_relevance := Relevant |}.

(** A closed product between two copies of the same sort.  It is all the
    counterexample needs to fill a lambda's body with. *)
Lemma type_prod_sorts {Γ s} :
  wf_local Σ Γ -> wf_sort Σ s ->
  Σ ;;; Γ |- tProd anonR (tSort s) (tSort s)
           : tSort (Sort.sort_of_product (Sort.super s) (Sort.super s)).
Proof using Type.
  intros wfΓ wfs.
  assert (wfs' : wf_sort Σ (Sort.super s)) by now apply wf_sort_super.
  assert (hj : lift_typing typing Σ Γ (j_vass_s anonR (tSort s) (Sort.super s))).
  { refine (tt, existT _ (Sort.super s)
              (type_Sort Σ Γ s wfΓ wfs, conj eq_refl _)).
    apply relevance_super_Relevant. }
  assert (wfΓ' : wf_local Σ (Γ ,, vass anonR (tSort s))).
  { constructor; [exact wfΓ|].
    exact (tt, existT _ (Sort.super s)
             (type_Sort Σ Γ s wfΓ wfs, conj I (relevance_super_Relevant _))). }
  exact (type_Prod Σ Γ anonR (tSort s) (tSort s) _ _ hj
           (type_Sort Σ _ s wfΓ' wfs)).
Qed.

(** A well-typed beta redex with a closed product body converts to that
   product at a sort. This witnesses failure of literal product shape at a
   conversion endpoint. *)
Lemma cumul_beta_to_tProd {Γ s} (pb : conv_pb) :
  wf_local Σ Γ -> wf_sort Σ s ->
  ∑ f b s', @cumulSpec0 cf typing Σ Γ pb (tApp f b)
              (tProd anonR (tSort s) (tSort s)) (tSort s').
Proof using Type.
  intros wfΓ wfs.
  assert (wfs' : wf_sort Σ (Sort.super s)) by now apply wf_sort_super.
  assert (wfs'' : wf_sort Σ (Sort.super (Sort.super s))) by now apply wf_sort_super.
  assert (hj : lift_typing typing Σ Γ (j_vass anonR (tSort (Sort.super s)))).
  { exact (tt, existT _ (Sort.super (Sort.super s))
             (type_Sort Σ Γ (Sort.super s) wfΓ wfs',
              conj I (relevance_super_Relevant _))). }
  assert (wfΓ' : wf_local Σ (Γ ,, vass anonR (tSort (Sort.super s)))).
  { constructor; [exact wfΓ|].
    exact (tt, existT _ (Sort.super (Sort.super s))
             (type_Sort Σ Γ (Sort.super s) wfΓ wfs',
              conj I (relevance_super_Relevant _))). }
  eexists _, _, _.
  exact (cumul_beta typing Σ Γ pb anonR (tSort (Sort.super s))
           (tProd anonR (tSort s) (tSort s)) (tSort s)
           (tSort (Sort.sort_of_product (Sort.super s) (Sort.super s))) _
           hj (type_prod_sorts wfΓ' wfs)
           (type_Sort Σ (Γ ,, vass anonR (tSort (Sort.super s)))
              (Sort.sort_of_product (Sort.super s) (Sort.super s)) wfΓ'
              (wf_sort_product wfs' wfs'))
           (type_Sort Σ Γ s wfΓ wfs)).
Qed.

(** The counterexample, in any context and over any sort: the redex above
    reaches a product in one chain step, and [arity_spine] cannot start there.
    The argument applied to the product is one universe lower. *)
Theorem arity_spine_chain_app_false {Γ} (s : sort) :
  wf_local Σ Γ -> wf_sort Σ s -> @arity_spine_chain_app cf Σ -> False.
Proof using Type.
  intros wfΓ wfs H.
  assert (wf0 : wf_sort Σ (Sort.super s)) by now apply wf_sort_super.
  destruct (cumul_beta_to_tProd (Γ := Γ) (s := Sort.super s) Conv wfΓ wf0)
    as [f [b [T st]]].
  assert (ch : Chain Σ Γ (tApp f b)
                 (tProd anonR (tSort (Sort.super s)) (tSort (Sort.super s)))).
  { eapply chain_cons; [|apply chain_nil]. exists T. exact st. }
  destruct (H Γ (tApp f b) anonR (tSort (Sort.super s)) (tSort (Sort.super s))
              (Sort.sort_of_product (Sort.super (Sort.super s))
                                    (Sort.super (Sort.super s)))
              (tSort s) ch (type_prod_sorts wfΓ wf0)
              (type_Sort Σ Γ s wfΓ wfs))
    as [T1 [sp _]].
  exact (no_arity_spine_tApp sp).
Qed.

(** No hypothesis at all: [Sort.type0] is well formed in every environment and
    the empty context is well formed. *)
Corollary arity_spine_chain_app_absurd : @arity_spine_chain_app cf Σ -> False.
Proof using Type.
  exact (arity_spine_chain_app_false (Γ := []) Sort.type0
           localenv_nil (wf_sort_type0 Σ)).
Qed.

End Refutation.

(* Restrict application transport to a telescope over a sort, the shape
   reached from a declared inductive arity. Derive this instance from the
   shared rigid-codomain statement [telescope_chain_app]. *)

Definition arity_chain_app {cf} (Σ : global_env_ext) : Type :=
  forall Γ Δ ps na A B s a,
    Chain Σ Γ (it_mkProd_or_LetIn Δ (tSort ps)) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ∑ Δ' ps',
      arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (tSort ps)) [a]
                  (it_mkProd_or_LetIn Δ' (tSort ps'))
      × Chain Σ Γ (it_mkProd_or_LetIn Δ' (tSort ps')) (B {0 := a}).

Section Repair.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Specialize [telescope_chain_app] to a sort codomain, then recover the
   result shape from [arity_spine_sort]. *)
Theorem arity_chain_app_from_telescope : telescope_chain_app Σ -> arity_chain_app Σ.
Proof using Type.
  intros h Γ Δ ps na A B s a ch hprod ha.
  destruct (h Γ Δ (tSort ps) na A B s a (inl (rigid_concl_sort ps)) ch hprod ha)
    as [T1 [sp1 ch1]].
  destruct (arity_spine_sort Δ sp1) as [Δ' e]. subst T1.
  exists Δ', ps. exact (sp1, ch1).
Qed.

(** That the declared arity of an inductive, instantiated, is a telescope over
    a sort is [PCUICIndSpine.ind_type_arity]. *)

(** [PCUICIndSpine.ind_app_arity_spine], from the corrected hypothesis.  It is
    the three-case induction of PCUICIndSpine.v with the invariant
    strengthened by "the type the spine has arrived at is an arity", which is
    what makes the hypothesis applicable at the [iat_app] step.  The route
    PCUICIndSpine.v itself takes, from the shared hypothesis, recovers that
    invariant from the spine instead; the two land at the same place. *)
Theorem ind_app_arity_spine_from_arity :
  arity_chain_app Σ -> ind_app_arity_spine Σ.
Proof using wfΣ.
  intros h Γ ind u args T mdecl idecl decli hiat.
  assert (inv : ∑ Δ0 ps0,
    arity_spine (Σ := Σ) Γ (idecl.(ind_type)@[u]) args
                (it_mkProd_or_LetIn Δ0 (tSort ps0))
    × Chain Σ Γ (it_mkProd_or_LetIn Δ0 (tSort ps0)) T).
  { induction hiat as [mdecl' idecl' wfΓ decli' cu
                      |args na A B s a hiat ih hprod ha
                      |args A B s hiat ih hB hc].
    - pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli) as decli_.
      pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli') as decli'_.
      destruct (declared_inductive_inj decli_ decli'_) as [_ e]. subst idecl'.
      exists ((ind_params mdecl ,,, ind_indices idecl)@[u]),
             (idecl.(ind_sort)@[u]).
      rewrite <- (ind_type_arity (u := u) decli).
      split; [constructor|constructor].
    - destruct ih as [Δ0 [ps0 [sp ch]]].
      destruct (h Γ Δ0 ps0 na A B s a ch hprod ha) as [Δ1 [ps1 [sp1 ch1]]].
      exists Δ1, ps1. split; [exact (arity_spine_snoc sp sp1)|exact ch1].
    - destruct ih as [Δ0 [ps0 [sp ch]]]. exists Δ0, ps0. split; [exact sp|].
      eapply chain_snoc; [exact ch|]. exists s. exact hc. }
  destruct inv as [Δ0 [ps0 [sp _]]]. now eexists.
Qed.

(** And so [PCUICIndSpine.ind_params_subslet], which is [hIndParams] of
    PCUICValidityProj.v, is available: this has exactly the type that theorem
    has, with the refuted hypothesis replaced. *)
Theorem ind_params_subslet_from_arity (h : arity_chain_app Σ) :
  @IndParamsStatement cf Σ.
Proof using wfΣ.
  exact (ind_params_subslet (validity_global_of (wfΣ := wfΣ))
           (ind_app_arity_spine_from_arity h)).
Qed.

End Repair.

(* ========================================================================== *)
(** * 4. The repair did not trade the difficulty away                          *)
(*                                                                            *)
(*  Two instances of [arity_chain_app], at a telescope of length zero and of   *)
(*  length one, are the two halves of what it is supposed to contain: that a   *)
(*  sort does not chain-convert to a product, and injectivity of [tProd] on    *)
(*  domains and codomains.  So the hypothesis is not weaker than the fact it   *)
(*  stands for; only its false reading of the source term is gone.            *)
(* ========================================================================== *)

Section ResidueContent.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** [arity_spine] at a product whose codomain is a SORT: the argument is typed
    at the domain and the spine stops there.  The codomain has to be a sort
    and not an arbitrary term, because a spine with no arguments left may
    still unfold head [tLetIn]s. *)
Lemma arity_spine_tProd_sort_inv {Γ n A0 ps a T1} :
  arity_spine (Σ := Σ) Γ (tProd n A0 (tSort ps)) [a] T1 ->
  (Σ ;;; Γ |- a : A0) × (tSort ps = T1).
Proof using Type.
  intros sp. depelim sp. cbn in sp. depelim sp.
  split; [assumption|reflexivity].
Qed.

(** The EMPTY-CHAIN instance of [arity_chain_app] is proved, not assumed: if
    the arity IS the product, its outermost binder is an assumption, the
    argument is applied to it directly, and the codomain telescope is
    instantiated.  This is the analogue of [PCUICTypeShape.ind_arity_tProd_inv],
    and it says the residue is entirely about chains of length at least one. *)
Lemma arity_chain_app_refl {Γ Δ ps na A B s a} :
  it_mkProd_or_LetIn Δ (tSort ps) = tProd na A B ->
  Σ ;;; Γ |- tProd na A B : tSort s ->
  Σ ;;; Γ |- a : A ->
  ∑ Δ' ps',
    arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (tSort ps)) [a]
                (it_mkProd_or_LetIn Δ' (tSort ps'))
    × Chain Σ Γ (it_mkProd_or_LetIn Δ' (tSort ps')) (B {0 := a}).
Proof using Type.
  intros e hprod ha.
  destruct Δ as [|d Δ0 _] using rev_ind.
  - cbn in e. discriminate e.
  - rewrite it_mkProd_or_LetIn_app in e. destruct d as [nd [bd|] td]; cbn in e.
    + discriminate e.
    + noconf e.
      exists (subst_context [a] 0 Δ0), ps.
      assert (esub : (it_mkProd_or_LetIn Δ0 (tSort ps)) {0 := a}
                     = it_mkProd_or_LetIn (subst_context [a] 0 Δ0) (tSort ps)).
      { unfold subst1. rewrite subst_it_mkProd_or_LetIn. reflexivity. }
      split.
      * rewrite it_mkProd_or_LetIn_app. cbn.
        eapply arity_spine_ass; [exact hprod|exact ha|].
        rewrite esub. constructor.
      * rewrite esub. constructor.
Qed.

(** The empty telescope. *)
Theorem arity_chain_app_sort_not_prod :
  arity_chain_app Σ ->
  forall Γ ps na A B s a,
    Chain Σ Γ (tSort ps) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A -> False.
Proof using Type.
  intros h Γ ps na A B s a ch hprod ha.
  destruct (h Γ [] ps na A B s a ch hprod ha) as [Δ' [ps' [sp _]]].
  exact (no_arity_spine_tSort sp).
Qed.

(** The one-binder telescope: injectivity of [tProd], in exactly the form the
    client of the hypothesis needs it.  The domain half moves the argument
    from one product's domain to the other's; the codomain half is the chain
    that survives instantiation. *)
Theorem arity_chain_app_tProd_inv :
  arity_chain_app Σ ->
  forall Γ n A0 ps na A B s a,
    Chain Σ Γ (tProd n A0 (tSort ps)) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    (Σ ;;; Γ |- a : A0) × Chain Σ Γ (tSort ps) (B {0 := a}).
Proof using Type.
  intros h Γ n A0 ps na A B s a ch hprod ha.
  destruct (h Γ [vass n A0] ps na A B s a ch hprod ha) as [Δ' [ps' [sp ch']]].
  destruct (arity_spine_tProd_sort_inv sp) as [ha0 e].
  split; [exact ha0|]. rewrite e. exact ch'.
Qed.

End ResidueContent.

(* Analyze the shared telescope statement at both rigid codomains. Empty
   chains are structural; nonempty chains require no-confusion between an
   applied inductive and a product. *)

Section SharedResidueContent.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The EMPTY-CHAIN instance, proved: if the telescope IS the product then its
    outermost binder is an assumption (its codomain being rigid, it cannot be
    the product itself), the argument is applied to it directly and the chain
    that remains is empty.  This is [arity_chain_app_refl] at an arbitrary
    rigid codomain. *)
Lemma telescope_chain_app_refl {Γ Δ C na A B s a} :
  rigid_concl C ->
  it_mkProd_or_LetIn Δ C = tProd na A B ->
  Σ ;;; Γ |- tProd na A B : tSort s ->
  Σ ;;; Γ |- a : A ->
  ∑ T1, arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) [a] T1
        × Chain Σ Γ T1 (B {0 := a}).
Proof using Type.
  intros rc e hprod ha.
  destruct Δ as [|d Δ0 _] using rev_ind.
  - cbn in e. exact (False_rect _ (rigid_concl_not_tProd rc na A B e)).
  - rewrite it_mkProd_or_LetIn_app in e. destruct d as [nd [bd|] td]; cbn in e.
    + discriminate e.
    + noconf e.
      eexists. split.
      * rewrite it_mkProd_or_LetIn_app. cbn.
        eapply arity_spine_ass; [exact hprod|exact ha|constructor].
      * constructor.
Qed.

(** The one instance the sort codomain does not already give: the empty
    telescope at an applied inductive.  [arity_spine] cannot start there
    either, its three constructors asking for a [tProd], a [tLetIn] or an
    empty spine, so the hypothesis says an applied inductive does not
    chain-convert to a product.  This is the exact analogue of
    [arity_chain_app_sort_not_prod], and it is what PCUICConstructSpine.v
    needs at the end of the constructor's telescope. *)
Theorem telescope_chain_app_ind_not_prod :
  telescope_chain_app Σ ->
  forall Γ ind u l na A B s a,
    Chain Σ Γ (mkApps (tInd ind u) l) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A -> False.
Proof using Type.
  intros h Γ ind u l na A B s a ch hprod ha.
  destruct (h Γ [] (mkApps (tInd ind u) l) na A B s a
              (inl (rigid_concl_ind ind u l)) ch hprod ha) as [T1 [sp _]].
  cbn in sp.
  destruct (arity_spine_nonbinder sp
              (fun n0 b0 A0 B0 e =>
                 rigid_concl_not_tLetIn (rigid_concl_ind ind u l) n0 b0 A0 B0 e)
              (fun n0 A0 B0 e =>
                 rigid_concl_not_tProd (rigid_concl_ind ind u l) n0 A0 B0 e))
    as [e _].
  discriminate e.
Qed.

(** [arity_spine] at a product whose codomain is an APPLIED INDUCTIVE: as for
    a sort, the argument is typed at the domain and the spine stops there, the
    codomain being rigid under the substitution the step performs. *)
Lemma arity_spine_tProd_ind_inv {Γ n A0 ind u l a T1} :
  arity_spine (Σ := Σ) Γ (tProd n A0 (mkApps (tInd ind u) l)) [a] T1 ->
  (Σ ;;; Γ |- a : A0) × ((mkApps (tInd ind u) l) {0 := a} = T1).
Proof using Type.
  intros sp. depelim sp. cbn in sp.
  destruct (arity_spine_nonbinder sp
              (fun n0 b0 A1 B1 e =>
                 rigid_concl_not_tLetIn
                   (rigid_concl_subst (rigid_concl_ind ind u l) [a] 0)
                   n0 b0 A1 B1 e)
              (fun n0 A1 B1 e =>
                 rigid_concl_not_tProd
                   (rigid_concl_subst (rigid_concl_ind ind u l) [a] 0)
                   n0 A1 B1 e)) as [_ ->].
  split; [assumption|reflexivity].
Qed.

(** A one-binder telescope at an inductive codomain exposes product
   injectivity on both components, preserving the constructor's conclusion
   after substitution. *)
Theorem telescope_chain_app_ind_tProd_inv :
  telescope_chain_app Σ ->
  forall Γ n A0 ind u l na A B s a,
    Chain Σ Γ (tProd n A0 (mkApps (tInd ind u) l)) (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    (Σ ;;; Γ |- a : A0)
    × Chain Σ Γ ((mkApps (tInd ind u) l) {0 := a}) (B {0 := a}).
Proof using Type.
  intros h Γ n A0 ind u l na A B s a ch hprod ha.
  destruct (h Γ [vass n A0] (mkApps (tInd ind u) l) na A B s a
              (inl (rigid_concl_ind ind u l)) ch hprod ha) as [T1 [sp ch']].
  cbn in sp.
  destruct (arity_spine_tProd_ind_inv sp) as [ha0 e].
  split; [exact ha0|]. rewrite e. exact ch'.
Qed.

(** The beta-redex counterexample cannot instantiate this source: a rigid
   telescope is a binder or has an inductive or sort head. *)
Lemma telescope_source_not_beta_redex {Δ C f b} :
  rigid_concl C -> it_mkProd_or_LetIn Δ C = tApp f b ->
  ∑ ind u l, f = mkApps (tInd ind u) l.
Proof using Type.
  intros rc e.
  destruct Δ as [|d Δ0 _] using rev_ind.
  - cbn in e. destruct rc as [[ps ->]|[ind [u [l ->]]]]; [discriminate e|].
    destruct l as [|x l _] using rev_ind; [discriminate e|].
    rewrite mkApps_app in e. cbn in e. noconf e.
    exists ind, u, l. reflexivity.
  - rewrite it_mkProd_or_LetIn_app in e.
    destruct d as [na [bd|] ty]; cbn in e; discriminate e.
Qed.

End SharedResidueContent.

(* No-confusion premises exclude proof irrelevance and the two eta rules when
   inverting product conversion. The following chain lemmas connect them to
   the sorting of a product's type. *)

Definition tProd_not_irrelevant {cf} (Σ : global_env_ext) : Type :=
  forall Γ na A B T,
    Σ ;;; Γ |- tProd na A B : T -> is_irrelevant typing Σ Γ T -> False.

Definition tProd_not_at_prod {cf} (Σ : global_env_ext) : Type :=
  forall Γ na A B na' A' B',
    Σ ;;; Γ |- tProd na A B : tProd na' A' B' -> False.

Definition tProd_not_at_ind {cf} (Σ : global_env_ext) : Type :=
  forall Γ na A B ind u args,
    Σ ;;; Γ |- tProd na A B : mkApps (tInd ind u) args -> False.

(* Invert conversion with a product on the left. Syntax excludes other head
   constructors; the no-confusion premises remove proof irrelevance and eta,
   leaving product congruence and the structural conversion rules. *)

Section ProdInversion.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma mkApps_snoc_not_tProd t l x na A B : mkApps t (l ++ [x]) <> tProd na A B.
Proof using Type.
  revert t. induction l as [|y l IH]; intros t; cbn; [discriminate|]. apply IH.
Qed.

Lemma mkApps_eq_tProd f l na A B :
  mkApps f l = tProd na A B -> (l = []) * (f = tProd na A B).
Proof using Type.
  destruct l as [|x l] using rev_ind.
  - cbn. intros ->. split; reflexivity.
  - intros h. exfalso. exact (mkApps_snoc_not_tProd f l x na A B h).
Qed.

Ltac not_a_prod :=
  match goal with
  | hm : mkApps _ _ = tProd _ _ _ |- _ =>
      exfalso; apply mkApps_eq_tProd in hm as [_ hm]; discriminate
  end.

Lemma cumulSpec0_tProd_left_inv
  (hPI : tProd_not_irrelevant Σ)
  (hFun : tProd_not_at_prod Σ)
  (hRec : tProd_not_at_ind Σ)
  {Γ pb t u T} (H : @cumulSpec0 cf typing Σ Γ pb t u T) :
  forall na A B, t = tProd na A B ->
      (* Refl *) (u = tProd na A B)
    + ((* Trans *) (∑ v, (@cumulSpec0 cf typing Σ Γ pb (tProd na A B) v T)
                       * (@cumulSpec0 cf typing Σ Γ pb v u T))
    + ((* Sym *)   (@cumulSpec0 cf typing Σ Γ Conv u (tProd na A B) T)
    + ((* Cumul *) (∑ A0, @cumulSpec0 cf typing Σ Γ pb (tProd na A B) u A0)
    +  (* Prod *)  (∑ na' A' B' s1 s2,
                      (u = tProd na' A' B')
                    * (T = tSort (Sort.sort_of_product s1 s2))
                    * (@cumulSpec0 cf typing Σ Γ Conv A A' (tSort s1))
                    * (@cumulSpec0 cf typing Σ (Γ ,, vass na A) pb B B'
                         (tSort s2)))))).
Proof using Type.
  destruct H; intros na0 A0 B0 E; try discriminate; try not_a_prod.
  - (* Trans *) subst. right; left. exists u. exact (H, H0).
  - (* Sym *) subst. right; right; left. exact H.
  - (* Refl *) left. exact E.
  - (* Cumul *) subst. right; right; right; left. exists A. exact H.
  - (* Prod *) noconf E. right; right; right; right.
    exists na', a', b', s1, s2. repeat split; assumption.
  - (* PI *) subst. exfalso. eapply hPI; eassumption.
  - (* eta for functions *) subst. exfalso. eapply hFun; eassumption.
  - (* eta for records *) subst. exfalso. eapply hRec; eassumption.
Qed.


(** At a sort index, outermost function and record eta rules are excluded by
   their conclusion types. This simplification does not persist through
   [cumul_Cumul], whose inner conversion can have an arbitrary index. *)
Lemma cumulSpec0_tProd_left_inv_sort
  (hPI : forall Γ s, is_irrelevant typing Σ Γ (tSort s) -> False)
  {Γ pb t u s} (H : @cumulSpec0 cf typing Σ Γ pb t u (tSort s)) :
  forall na A B, t = tProd na A B ->
      (* Refl *) (u = tProd na A B)
    + ((* Trans *) (∑ v, (@cumulSpec0 cf typing Σ Γ pb (tProd na A B) v (tSort s))
                       * (@cumulSpec0 cf typing Σ Γ pb v u (tSort s)))
    + ((* Sym *)   (@cumulSpec0 cf typing Σ Γ Conv u (tProd na A B) (tSort s))
    + ((* Cumul *) (∑ A0, @cumulSpec0 cf typing Σ Γ pb (tProd na A B) u A0)
    +  (* Prod *)  (∑ na' A' B' s1 s2,
                      (u = tProd na' A' B')
                    * (tSort s = tSort (Sort.sort_of_product s1 s2))
                    * (@cumulSpec0 cf typing Σ Γ Conv A A' (tSort s1))
                    * (@cumulSpec0 cf typing Σ (Γ ,, vass na A) pb B B'
                         (tSort s2)))))).
Proof using Type.
  depelim H; intros na0 A0 B0 E; try discriminate; try not_a_prod.
  - (* Trans *) subst. right; left. exists u0. exact (H, H0).
  - (* Sym *) subst. right; right; left. exact H.
  - (* Refl *) left. exact E.
  - (* Cumul *) subst. right; right; right; left. exists A. exact H.
  - (* Prod *) noconf E. right; right; right; right.
    exists na', a', b', s1, s2. repeat split; assumption.
  - (* PI: the index is a sort, and a sort is not irrelevant *)
    exfalso. exact (hPI Γ s i).
  - (* eta for records: its index is an applied inductive, not a sort.
       [cumul_η_fun] is gone already, [depelim] having seen the clash between
       [tSort] and [tProd] on its own. *)
    exfalso. destruct (mkApps_nisApp (eq_sym H0) eq_refl) as [e' _].
    discriminate e'.
Qed.

End ProdInversion.

(* Collect a product's typing conversions into a chain starting at its
   declared sort. This reduces the required typing exclusions to no-confusion
   for chains from sorts. *)

Definition chain_sort_not_prod {cf} (Σ : global_env_ext) : Type :=
  forall Γ s na A B, Chain Σ Γ (tSort s) (tProd na A B) -> False.

Definition chain_sort_not_ind {cf} (Σ : global_env_ext) : Type :=
  forall Γ s ind u args, Chain Σ Γ (tSort s) (mkApps (tInd ind u) args) -> False.

Definition chain_from_sort_not_irrelevant {cf} (Σ : global_env_ext) : Type :=
  forall Γ s T, Chain Σ Γ (tSort s) T -> is_irrelevant typing Σ Γ T -> False.

Section ProdTypingChain.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma prod_typing_chain {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall na A B, t = tProd na A B -> ∑ s, Chain Σ Γ (tSort s) T.
Proof using Type.
  induction H; intros na0 A0 B0 Ea; try discriminate.
  - (* type_Prod *) eexists. apply chain_nil.
  - (* type_Cumul *)
    destruct (IHtyping1 na0 A0 B0 Ea) as [s0 ch].
    exists s0. eapply chain_snoc; [exact ch|]. exists s. exact c.
Qed.

Theorem tProd_not_at_prod_of :
  chain_sort_not_prod Σ -> tProd_not_at_prod Σ.
Proof using Type.
  intros h Γ na A B na' A' B' hty.
  destruct (prod_typing_chain hty na A B eq_refl) as [s ch].
  exact (h Γ s na' A' B' ch).
Qed.

Theorem tProd_not_at_ind_of :
  chain_sort_not_ind Σ -> tProd_not_at_ind Σ.
Proof using Type.
  intros h Γ na A B ind u args hty.
  destruct (prod_typing_chain hty na A B eq_refl) as [s ch].
  exact (h Γ s ind u args ch).
Qed.

Theorem tProd_not_irrelevant_of :
  chain_from_sort_not_irrelevant Σ -> tProd_not_irrelevant Σ.
Proof using Type.
  intros h Γ na A B T hty hirr.
  destruct (prod_typing_chain hty na A B eq_refl) as [s ch].
  exact (h Γ s T ch hirr).
Qed.

(** And the third is a strengthening of an already isolated hypothesis, not a
    new one: its empty-chain instance is [sort_not_irrelevant]. *)
Lemma sort_not_irrelevant_of_chain :
  chain_from_sort_not_irrelevant Σ ->
  forall Γ s, is_irrelevant typing Σ Γ (tSort s) -> False.
Proof using Type.
  intros h Γ s hirr. exact (h Γ s (tSort s) (chain_nil Σ Γ (tSort s)) hirr).
Qed.

End ProdTypingChain.

(* Syntactic product shape is not preserved along conversion: beta gives a
   non-product convertible to a product, and symmetry reverses it. A chain
   proof needs a normalization invariant rather than literal shape at every
   intermediate term. *)

Definition step_into_tProd {cf} (Σ : global_env_ext) : Type :=
  forall Γ t na A B T,
    @cumulSpec0 cf typing Σ Γ Conv t (tProd na A B) T ->
    ∑ na' A' B', t = tProd na' A' B'.

Definition step_out_of_tProd {cf} (Σ : global_env_ext) : Type :=
  forall Γ na A B u T,
    @cumulSpec0 cf typing Σ Γ Conv (tProd na A B) u T ->
    ∑ na' A' B', u = tProd na' A' B'.

Section Breakage.
Context {cf : checker_flags} {Σ : global_env_ext}.

Theorem step_into_tProd_absurd : step_into_tProd Σ -> False.
Proof using Type.
  intros H.
  destruct (cumul_beta_to_tProd (Γ := []) (s := Sort.type0) Conv
              localenv_nil (wf_sort_type0 Σ)) as [f [b [T st]]].
  destruct (H [] (tApp f b) anonR (tSort Sort.type0) (tSort Sort.type0)
              (tSort T) st)
    as [na' [A' [B' e]]].
  discriminate e.
Qed.

Theorem step_out_of_tProd_absurd : step_out_of_tProd Σ -> False.
Proof using Type.
  intros H.
  destruct (cumul_beta_to_tProd (Γ := []) (s := Sort.type0) Conv
              localenv_nil (wf_sort_type0 Σ)) as [f [b [T st]]].
  destruct (H [] anonR (tSort Sort.type0) (tSort Sort.type0) (tApp f b) (tSort T)
              (cumul_Sym typing Σ [] Conv (tApp f b)
                 (tProd anonR (tSort Sort.type0) (tSort Sort.type0)) (tSort T) st))
    as [na' [A' [B' e]]].
  discriminate e.
Qed.

(** The two are not independent: at [Conv] each gives the other, through
    [cumul_Sym].  So flipping the orientation of the statement cannot help,
    and this is why the [cumul_Sym] case of [cumulSpec0_tProd_left_inv] is not
    dischargeable by an inversion on the other side. *)
Theorem step_into_tProd_of_out : step_out_of_tProd Σ -> step_into_tProd Σ.
Proof using Type.
  intros h Γ t na A B T st.
  exact (h Γ na A B t T (cumul_Sym typing Σ Γ Conv t (tProd na A B) T st)).
Qed.

Theorem step_out_of_tProd_of_into : step_into_tProd Σ -> step_out_of_tProd Σ.
Proof using Type.
  intros h Γ na A B u T st.
  exact (h Γ u na A B T (cumul_Sym typing Σ Γ Conv (tProd na A B) u T st)).
Qed.

End Breakage.
