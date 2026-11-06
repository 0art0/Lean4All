(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalComparisonInduction PCUICChainCollapse.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
(** * Conversion by a view and shallow reduction

    Reflexivity and SProp proof irrelevance conclude immediately. Otherwise
    the view exposes certified computational head steps on either side. The
    recursive driver reduces both heads using accessibility from deep
    normalization at every call. Applications, projections, products,
    argument walks, cases, recursive blocks and eta follow the retained-certificate
    order, even when reduction expands their syntax. Totality and the public
    complete interface are provided by [PCUICSafeConversionComplete]. *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSize PCUICPosition PCUICReflect PCUICEquality
  PCUICCtxInst PCUICContextSubst PCUICGlobalEnv PCUICConversionBoundary
  PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICConversionChain PCUICClosedTyp
  PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICOnFreeVars PCUICAlphaAdmissible.
From MetaRocq.PCUIC Require PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr
  PCUICContextConversionTyp PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalSound
  PCUICNormalInjectivity PCUICComputationalNormalSound PCUICComputationalNormalComparison
  PCUICDeepNormalDeterminism PCUICNormalComplete PCUICComputationalNormalCertification
  PCUICNormalComparisonEquivalence.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Export PCUICSafeConversion.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence PCUICConstructorComparison PCUICRecursiveEtaOrder.
From MetaRocq.SafeChecker Require Export PCUICCertifiedComparisonOrder.
From MetaRocq.SafeChecker Require PCUICSafeConversionElChains.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From Stdlib Require Import Init.Wf Arith.Wf_nat Logic.Eqdep_dec.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module EC := PCUICSafeConversionElChains.

Definition source_head_tag t : nat :=
 match t with
 | tSort _ => 1 | tProd _ _ _ _ _ => 2 | tInd _ _ _ => 3 | tConstruct _ _ _ _ => 4
 | tPrim _ => 7 | tUp _ _ _ => 8
 | _ => if PCUICNormalSyntax.head_cofix t then 5 else 6 end.
Definition form_head_tag n : nat :=
 match n with nfSort _ => 1 | nfProd _ _ _ _ _ => 2 | nfInd _ _ _ => 3
 | nfConstruct _ _ _ _ => 4 | nfCoFix _ _ _ => 5
 | nfPrimInt _ | nfPrimFloat _ | nfPrimString _ | nfPrimArray _ _ _ _ => 7 | nfUp _ _ _ => 8 | _ => 6 end.
Lemma form_head_tag_eqb Σ n m (equal : normal_form_eqb Σ n m = true) : form_head_tag n = form_head_tag m.
Proof. destruct n,m; cbn [normal_form_eqb form_head_tag] in *; try reflexivity; discriminate equal. Qed.

Derive Signature for declarative_opaque_head.

Section Views.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

(** The same accessibility can be obtained from the assumed certified
    normalization, without calling the computational normalizer. *)
Definition certified_weak_head_accessibility_statement (j : C.normalization_judgment) :
    Type :=
  match j with
  | C.nj_red Γ t u => C.whnf Σ Γ u ->
      Acc (fun x y => inhabited (C.whred1 Σ Γ y x)) t
  | _ => unit
  end.

Lemma certified_derivation_weak_head_accessible
    (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ)
    (hInj : Property1 Σ) j (h : C.certified_derivation Σ j) :
    certified_weak_head_accessibility_statement j.
Proof.
  induction h; cbn [certified_weak_head_accessibility_statement] in *;
    try exact tt.
  - intro normal. constructor. intros successor [step].
    exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj normal step).
  - intro normal. constructor. intros successor [step].
    pose proof (PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ h1 step)
      as same.
    subst successor. exact (IHh2 normal).
Qed.

Lemma certified_deep_normal_head {Γ t n A nA s}
    (normal : C.deep_normal Σ Γ t n A nA s)
    (nonproof : Sort.is_sprop s = false) :
    {u : term & C.whred Σ Γ t u * C.whnf Σ Γ u}.
Proof.
  unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
  match goal with
  | h : C.certified_derivation Σ (C.nj_red_term _ _ _ _ _) |- _ =>
      depelim h
  end.
  exists t'. split; assumption.
Defined.

Lemma certified_normal_weak_head_accessible
    (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ)
    (hInj : Property1 Σ) {Γ t A s}
    (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
    (nonproof : Sort.is_sprop s = false) :
    Acc (fun x y => inhabited (C.whred1 Σ Γ y x)) t.
Proof.
  destruct (C.deep_type_normalization_in typed sorted) as [nA [n normal]].
  destruct (certified_deep_normal_head normal nonproof) as [u [red head]].
  exact (certified_derivation_weak_head_accessible wfΣ hNorm hInj _ red head).
Qed.

(** Computational evidence for a shallow step, with the residual condition
    used by the existing reduction soundness theorem. No typing is stored. *)
Record shallow_step (Γ : context) (t u : term) : Type := {
  shallow_derivation : normal_derivation Σ (nj_step Γ t u);
  shallow_elementary : ComputationalSoundness.elementary_reduction shallow_derivation
}.
Arguments shallow_derivation {Γ t u} _.
Arguments shallow_elementary {Γ t u} _.

Definition shallow_beta Γ na sA sB A B na' sA' sB' A' B' b a :
    shallow_step Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a}) :=
  {| shallow_derivation := dn_beta Σ Γ na sA sB A B na' sA' sB' A' B' b a;
     shallow_elementary := tt |}.

Definition shallow_zeta Γ na sB b B t T :
    shallow_step Γ (tLetIn na sB b B t T) (t{0 := b}) :=
  {| shallow_derivation := dn_zeta Σ Γ na sB b B t T;
     shallow_elementary := tt |}.

Definition direct_head_step Γ (t : term) : option ({ u : term & shallow_step Γ t u }).
Proof.
  refine (match t as t0 return option ({ u : term & shallow_step Γ t0 u }) with
  | tRel i => _
  | tLetIn na sB b B body T => Some (existT _ _ (shallow_zeta Γ na sB b B body T))
  | tApp na sA sB A B f a => _
  | tConst c inst => _
  | _ => None
  end).
  - destruct (nth_error Γ i) as [decl|] eqn:lookup; [|exact None].
    destruct decl as [na [body|] A sd]; [|exact None].
    refine (Some (existT _ (lift0 (S i) body) _)).
    unshelve refine {| shallow_derivation := dn_rel Σ Γ i body _;
      shallow_elementary := tt |}.
    rewrite lookup. reflexivity.
  - exact (match f as f0 return option ({ u : term & shallow_step Γ (tApp na sA sB A B f0 a) u }) with
    | tLambda na' sa sb A' B' b =>
      Some (existT _ _ (shallow_beta Γ na sA sB A B na' sa sb A' B' b a))
    | _ => None end).
  - destruct (lookup_env Σ c) as [decl|] eqn:lookup; [|exact None].
    destruct decl as [decl|decl]; [|exact None].
    destruct decl.(cst_body) as [body|] eqn:body_eq; [|exact None].
    refine (Some (existT _ (body@[inst]) _)).
    unshelve refine {| shallow_derivation := dn_delta Σ Γ c decl body inst _ body_eq;
      shallow_elementary := tt |}.
    apply declared_constant_from_gen. exact lookup.
Defined.

Definition shallow_app Γ na sA sB A B f f' a (h : shallow_step Γ f f') :
    shallow_step Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a) :=
  {| shallow_derivation := dn_step_app Σ Γ na sA sB A B f f' a h.(shallow_derivation);
     shallow_elementary := h.(shallow_elementary) |}.

Definition shallow_proj Γ p inst pars s c c' (h : shallow_step Γ c c') :
    shallow_step Γ (tProj p inst pars s c) (tProj p inst pars s c') :=
  {| shallow_derivation := dn_step_proj Σ Γ p inst pars s c c' h.(shallow_derivation);
     shallow_elementary := h.(shallow_elementary) |}.

(** A step inside a match's SCRUTINEE, which is what exposes its iota. Unlike
    the projection's iota this one fits the step record: [dn_step_case]
    inherits its premise from the step it carries, and its two side conditions
    are a lookup and a relevance, neither of which needs [wf Σ]. The
    irrelevant case has its own rule and is not taken here. *)
Definition shallow_case_step Γ ci p brs c c' (h : shallow_step Γ c c') :
    option (shallow_step Γ (tCase ci p c brs) (tCase ci p c' brs)).
Proof.
  destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup; [|exact None].
  destruct id.(ind_relevance) eqn:relevant; [|exact None].
  unshelve refine (Some {| shallow_derivation :=
      dn_step_case Σ Γ ci p c c' brs md id _ relevant h.(shallow_derivation);
    shallow_elementary := h.(shallow_elementary) |}).
  apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

(** Frames retain the annotations of a head spine while its focus moves
    inward. A step is lifted through them only once, after finding the redex. *)
Inductive shallow_frame : Type :=
| ShallowApp (na : aname) (sA sB : sort) (A B a : term)
| ShallowProj (p : projection) (inst : Instance.t) (pars : list term) (s : sort)
| ShallowCase (ci : case_info) (p : predicate term) (brs : list (branch term)).

Definition plug_frame (frame : shallow_frame) (t : term) : term :=
  match frame with
  | ShallowApp na sA sB A B a => tApp na sA sB A B t a
  | ShallowProj p inst pars s => tProj p inst pars s t
  | ShallowCase ci p brs => tCase ci p t brs
  end.

Fixpoint plug_frames (frames : list shallow_frame) (t : term) : term :=
  match frames with
  | [] => t
  | frame :: rest => plug_frames rest (plug_frame frame t)
  end.

Definition lift_frame_step Γ (frame : shallow_frame) {t u}
    (h : shallow_step Γ t u) :
    option (shallow_step Γ (plug_frame frame t) (plug_frame frame u)) :=
  match frame with
  | ShallowApp na sA sB A B a =>
      Some (shallow_app Γ na sA sB A B t u a h)
  | ShallowProj p inst pars s =>
      Some (shallow_proj Γ p inst pars s t u h)
  | ShallowCase ci p brs => shallow_case_step Γ ci p brs t u h
  end.

Fixpoint lift_frames_step Γ (frames : list shallow_frame) {t u}
    (h : shallow_step Γ t u) {struct frames} :
    option (shallow_step Γ (plug_frames frames t) (plug_frames frames u)) :=
  match frames with
  | [] => Some h
  | frame :: rest =>
      match lift_frame_step Γ frame h with
      | Some lifted => lift_frames_step Γ rest lifted
      | None => None
      end
  end.

Fixpoint shallow_head_step_at Γ (frames : list shallow_frame) (t : term)
    {struct t} : option ({ u : term & shallow_step Γ (plug_frames frames t) u }) :=
  match direct_head_step Γ t with
  | Some (existT t' step) =>
      option_map (fun lifted => existT _ (plug_frames frames t') lifted)
        (lift_frames_step Γ frames step)
  | None =>
      match t as t0 return
          option ({ u : term & shallow_step Γ (plug_frames frames t0) u }) with
      | tApp na sA sB A B f a =>
          shallow_head_step_at Γ (ShallowApp na sA sB A B a :: frames) f
      | tProj p inst pars s c =>
          shallow_head_step_at Γ (ShallowProj p inst pars s :: frames) c
      | tCase ci p c brs =>
          shallow_head_step_at Γ (ShallowCase ci p brs :: frames) c
      | _ => None
      end
  end.

Definition shallow_head_step Γ (t : term) :
    option ({ u : term & shallow_step Γ t u }) :=
  shallow_head_step_at Γ [] t.

Fixpoint recursive_frames_agree (ds ds' : mfixpoint) : bool :=
  match ds, ds' with
  | [], [] => true
  | d :: ds, d' :: ds' =>
      eqb d.(rarg) d'.(rarg) &&
      eqb d.(dname).(binder_relevance) d'.(dname).(binder_relevance) &&
      normal_sort_eqb Σ d.(dsort) d'.(dsort) && recursive_frames_agree ds ds'
  | _, _ => false
  end.
Lemma recursive_frames_head {d d' ds ds'} :
  recursive_frames_agree (d :: ds) (d' :: ds') = true ->
  ∥ definition_metadata (Σ := Σ) d d' ∥.
Proof.
  cbn. rewrite !andb_true_iff.
  intros [[[rarg annot] sorts] rest]. apply sq. repeat split.
  - now apply eqb_eq.
  - now apply eqb_eq.
  - now apply normal_sort_eqb_spec.
Qed.

Lemma recursive_frames_tail {d d' ds ds'} :
  recursive_frames_agree (d :: ds) (d' :: ds') = true ->
  recursive_frames_agree ds ds' = true.
Proof. cbn. now rewrite andb_true_iff; intros [_ tail]. Qed.

Lemma recursive_frames_length {ds ds'} :
  recursive_frames_agree ds ds' = true ->
  #|fix_context ds'| = #|fix_context ds|.
Proof.
  rewrite !fix_context_length.
  revert ds'. induction ds as [|d ds IH]; intros [|d' ds'] frames;
    try discriminate frames; [reflexivity|].
  cbn. f_equal. apply IH. exact (recursive_frames_tail frames).
Qed.

Inductive conversion_view (Γ : context) (A t u : term) : Type :=
| ViewReflexive : t = u -> conversion_view Γ A t u
| ViewProof : ∥ is_irrelevant typing Σ Γ A ∥ -> conversion_view Γ A t u
(** Projection of a constructor, which the shallow step relation cannot carry:
    its specification premise is the projected argument's typing, a [Type] that
    the squashed [wf Σ] cannot yield and that the step record would have to
    store. This view stores the decidable syntax instead. The shared head
    loop also lifts computational eliminator steps through spine frames and
    certifies them under squash at the outer node. *)
| ViewProjLeft : forall p inst pars s ind inst' args arg,
    t = tProj p inst pars s (tConstruct ind 0 inst' args) ->
    ind = p.(proj_ind) ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    normal_form_eqb Σ (normal_instance inst) (normal_instance inst') = true ->
    conversion_view Γ A t u
| ViewProjRight : forall p inst pars s ind inst' args arg,
    u = tProj p inst pars s (tConstruct ind 0 inst' args) ->
    ind = p.(proj_ind) ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    normal_form_eqb Σ (normal_instance inst) (normal_instance inst') = true ->
    conversion_view Γ A t u
| ViewSort : forall sl sr, t = tSort sl -> u = tSort sr -> conversion_view Γ A t u
(** At a product type a pair converts as soon as its applications to a fresh
    variable do.  No condition on the two sides: two lambdas expand and then
    beta reduce, which is the abstraction congruence for free. *)
| ViewEta : forall na sA sB dom cod, A = tProd na sA sB dom cod ->
    conversion_view Γ A t u
(** Two stuck applications descend into their four components.  The stored
    annotations are compared, which is what the typed congruence needs, and
    the decidable parts of that comparison are settled here. *)
| ViewApp : forall na sA sB dom cod f a na' sA' sB' dom' cod' f' a',
    t = tApp na sA sB dom cod f a -> u = tApp na' sA' sB' dom' cod' f' a' ->
    eq_binder_annot na na' ->
    compare_sort Σ Conv sA sA' -> wf_sort Σ sA -> wf_sort Σ sA' ->
    compare_sort Σ Conv sB sB' -> wf_sort Σ sB -> wf_sort Σ sB' ->
    conversion_view Γ A t u
(** Two products descend into domain and codomain.  This is the pair a
    checker meets most often, since comparing a function's domain against its
    argument's type is a conversion between two types. *)
| ViewProd : forall na sA sB dom cod na' sA' sB' dom' cod',
    t = tProd na sA sB dom cod -> u = tProd na' sA' sB' dom' cod' ->
    eq_binder_annot na na' ->
    compare_sort Σ Conv sA sA' -> wf_sort Σ sA -> wf_sort Σ sA' ->
    compare_sort Σ Conv sB sB' -> wf_sort Σ sB -> wf_sort Σ sB' ->
    conversion_view Γ A t u
(** At a record type a pair descends into its FIELDS: the rule compares the two
    eta expansions, which are constructor nodes built from each side's own
    projections. Keyed on the inductive being a record and not on a projection
    existing, so a record with no fields is covered. *)
| ViewRecord : forall ind inst args md id cd,
    A = tInd ind inst args ->
    declared_constructor Σ (ind, 0) md id cd ->
    eta_record id = true ->
    conversion_view Γ A t u
(** Two saturated inductive nodes of the same block descend into their
    arguments, which are walked along the declared telescope. The node's
    arguments are plain terms, so this is where the measurement said the
    remaining deep checks were going. *)
| ViewInd : forall ind inst args ind' inst' args' md id,
    t = tInd ind inst args -> u = tInd ind' inst' args' ->
    ind' = ind ->
    declared_inductive Σ ind md id ->
    cmp_universe_instance (compare_universe Σ Conv) inst inst' ->
    conversion_view Γ A t u
(** Two saturated constructor nodes of the same constructor, walked along its
    own telescope: the block's parameters and the constructor's arguments. *)
| ViewConstruct : forall ind k inst args ind' k' inst' args' md id cd,
    t = tConstruct ind k inst args -> u = tConstruct ind' k' inst' args' ->
    ind' = ind -> k' = k ->
    declared_constructor Σ (ind, k) md id cd ->
    cmp_universe_instance (compare_universe Σ Conv) inst inst' ->
    conversion_view Γ A t u
(** Two lets that agree on their binder's relevance, their stored sort, their
    BODY and their result type, and whose body MENTIONS the bound variable:
    the definition and its type are compared, and the step the reduction view
    would take is declined, because it would copy the definition into every
    one of those occurrences. The body and the result type are asked to be the
    same term because the node does not store the sort of the result type, so
    nothing names the sort a call on either of them would be made at. *)
| ViewLetIn : forall na sB b B x T na' sB' b' B' x' T',
    t = tLetIn na sB b B x T -> u = tLetIn na' sB' b' B' x' T' ->
    eq_binder_annot na na' -> sB' = sB -> x' = x -> T' = T ->
    conversion_view Γ A t u
(** Two matches on the same inductive whose predicates agree on their FRAME,
    the parameters, instance, sort and context names, and whose branches agree
    on their CONTEXTS. The predicate's indices, its RETURN, the scrutinee and
    every branch's body may differ: the walk compares the parameters and
    indices along the declared telescope, the two returns in the predicate's
    own context, the scrutinees, and the branch bodies. *)
| ViewCase : forall ci p c brs ci' p' c' brs' md id,
    t = tCase ci p c brs -> u = tCase ci' p' c' brs' ->
    ci' = ci -> pred_frame p' = pred_frame p ->
    map bcontext brs' = map bcontext brs ->
    declared_inductive Σ ci.(ci_ind) md id ->
    conversion_view Γ A t u
(** Two matches whose predicates differ in their PARAMETERS, and so in their
    contexts: the two predicate contexts instantiate the declared one with
    the two parameter blocks, and are therefore only convertible. Everything
    a branch's type reads moves with them, so this shape asks for the
    branches to be the same list, and compares the parameters and indices,
    the two returns and the scrutinees. The cached binder names are not
    compared at all: both caches are alpha equal to the declared predicate
    context, hence to each other. *)
| ViewCaseFrame : forall ci p c brs ci' p' c' brs' md id,
    t = tCase ci p c brs -> u = tCase ci' p' c' brs' ->
    ci' = ci -> cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) -> compare_sort Σ Conv p.(psort) p'.(psort) ->
    brs' = brs ->
    declared_inductive Σ ci.(ci_ind) md id ->
    conversion_view Γ A t u
(** The same, with the branch BODIES walked as well. That needs the two branch
    types related, which the parameters' difference leaves only convertible;
    the relation holds, and what proves it is the INJECTIVITY this view already
    assumes, read at the two constructor nodes' own conclusions. *)
| ViewCaseFrameBody : forall ci p c brs ci' p' c' brs' md id,
    t = tCase ci p c brs -> u = tCase ci' p' c' brs' ->
    ci' = ci -> cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) -> compare_sort Σ Conv p.(psort) p'.(psort) ->
    #|brs'| = #|brs| ->
    declared_inductive Σ ci.(ci_ind) md id ->
    conversion_view Γ A t u
(** Two projection nodes of the same field: the stored PARAMETERS are walked
    along the declared parameter context and the scrutinees are compared. *)
| ViewProjection : forall p inst pars ps c p' inst' pars' ps' c' md id cd pd,
    t = tProj p inst pars ps c -> u = tProj p' inst' pars' ps' c' ->
    p' = p -> cmp_universe_instance (compare_universe Σ Conv) inst inst' ->
    declared_projection Σ p md id cd pd ->
    compare_sort Σ Conv ps ps' -> wf_sort Σ ps' ->
    conversion_view Γ A t u
(** Two occurrences of one constant at universe-equal instances. *)
| ViewConst : forall c inst c' inst' decl,
    t = tConst c inst -> u = tConst c' inst' ->
    c' = c ->
    declared_constant Σ c decl ->
    cmp_universe_instance (compare_universe Σ Conv) inst inst' ->
    conversion_view Γ A t u
(** Recursive blocks compare declared types before bodies. Stored sorts
    agree modulo universe constraints; indices and relevances agree exactly. *)
| ViewFix : forall mfix idx mfix' idx',
    t = tFix mfix idx -> u = tFix mfix' idx' ->
    idx' = idx -> recursive_frames_agree mfix mfix' = true ->
    conversion_view Γ A t u
| ViewCoFix : forall mfix idx mfix' idx',
    t = tCoFix mfix idx -> u = tCoFix mfix' idx' ->
    idx' = idx -> recursive_frames_agree mfix mfix' = true ->
    conversion_view Γ A t u
| ViewDeep : conversion_view Γ A t u.
Arguments ViewReflexive {Γ A t u} _.
Arguments ViewProof {Γ A t u} _.
Arguments ViewProjLeft {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjRight {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewSort {Γ A t u} _ _ _ _.
Arguments ViewEta {Γ A t u} _ _ _ _ _ _.
Arguments ViewApp {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProd {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewLetIn {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewRecord {Γ A t u} _ _ _ _ _ _ _ _ _.
Arguments ViewInd {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewConstruct {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCase {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCaseFrame {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCaseFrameBody {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjection {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewConst {Γ A t u} _ _ _ _ _ _ _ _ _ _.
Arguments ViewFix {Γ A t u} _ _ _ _ _ _ _ _.
Arguments ViewCoFix {Γ A t u} _ _ _ _ _ _ _ _.
Arguments ViewDeep {Γ A t u}.

Definition shape_view Γ A t u : conversion_view Γ A t u :=
  match t as t0 return conversion_view Γ A t0 u with
  | tSort sl => match u as u0 return conversion_view Γ A (tSort sl) u0 with
    | tSort sr => ViewSort sl sr eq_refl eq_refl
    | _ => ViewDeep end
  | _ => ViewDeep end.

(** The decidable part of comparing two binder-carrying nodes' annotations,
    which [tApp] and [tProd] store in the same shape: the binder annotation,
    the two sort comparisons, and the well formedness of all four sorts. An
    equal sort may still mention a level the environment does not declare, so
    both sides are checked; the unprimed halves are what lets a recursive call
    sort [tSort sA] on its own. *)
Definition binder_sorts_agree (na : aname) (sA sB : sort)
    (na' : aname) (sA' sB' : sort) :
    option (eq_binder_annot na na' × compare_sort Σ Conv sA sA'
      × wf_sort Σ sA × wf_sort Σ sA'
      × compare_sort Σ Conv sB sB' × wf_sort Σ sB × wf_sort Σ sB').
Proof.
  destruct (eq_binder_annot_dec na na') as [annots|]; [|exact None].
  destruct (normal_sort_eqb Σ sA sA') eqn:sortsA; [|exact None].
  destruct (normal_sort_eqb Σ sB sB') eqn:sortsB; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sA) as [wsA|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sA') as [wsA'|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sB) as [wsB|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sB') as [wsB'|]; [|exact None].
  apply Some. repeat split; try eassumption.
  - now apply normal_sort_eqb_spec.
  - now apply normal_sort_eqb_spec.
Defined.

Lemma binder_sorts_agree_present {na sA sB na' sA' sB'}
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sA sA') (sortsB : compare_sort Σ Conv sB sB')
    (wsA : wf_sort Σ sA) (wsA' : wf_sort Σ sA')
    (wsB : wf_sort Σ sB) (wsB' : wf_sort Σ sB') :
    binder_sorts_agree na sA sB na' sA' sB' = None -> False.
Proof.
  unfold binder_sorts_agree.
  destruct (eq_binder_annot_dec na na') as [same|different]; [|contradiction].
  generalize (normal_sort_eqb_spec Σ sA sA').
  generalize (normal_sort_eqb_spec Σ sB sB').
  generalize (normal_sort_eqb Σ sA sA').
  generalize (normal_sort_eqb Σ sB sB').
  intros bB bA specB specA.
  destruct bA; [|exfalso; pose proof (proj2 specA sortsA); discriminate].
  destruct bB; [|exfalso; pose proof (proj2 specB sortsB); discriminate].
  destruct (wf_sort_dec (Σ := Σ) sA); [|contradiction].
  destruct (wf_sort_dec (Σ := Σ) sA'); [|contradiction].
  destruct (wf_sort_dec (Σ := Σ) sB); [|contradiction].
  destruct (wf_sort_dec (Σ := Σ) sB'); [|contradiction].
  discriminate.
Qed.

(** The same check with both binder sorts compared only in relevance: two
    types of one function are products whose domains and codomains are
    related up to lifts, and a lift keeps only the relevance of a sort
    (TO_REVIEW notes 32 and 37). *)
Definition binder_relevance_agree (na : aname) (sA sB : sort)
    (na' : aname) (sA' sB' : sort) :
    option (eq_binder_annot na na' × (relevance_of_sort sA = relevance_of_sort sA')
      × wf_sort Σ sA × wf_sort Σ sA'
      × (relevance_of_sort sB = relevance_of_sort sB') × wf_sort Σ sB × wf_sort Σ sB').
Proof.
  destruct (eq_binder_annot_dec na na') as [annots|]; [|exact None].
  destruct (Classes.eq_dec (relevance_of_sort sA) (relevance_of_sort sA')) as [relA|]; [|exact None].
  destruct (Classes.eq_dec (relevance_of_sort sB) (relevance_of_sort sB')) as [relB|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sA) as [wsA|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sA') as [wsA'|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sB) as [wsB|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sB') as [wsB'|]; [|exact None].
  apply Some. repeat split; assumption.
Defined.

Lemma binder_relevance_agree_present {na sA sB na' sA' sB'}
    (annots : eq_binder_annot na na')
    (relA : relevance_of_sort sA = relevance_of_sort sA') (relB : relevance_of_sort sB = relevance_of_sort sB')
    (wsA : wf_sort Σ sA) (wsA' : wf_sort Σ sA')
    (wsB : wf_sort Σ sB) (wsB' : wf_sort Σ sB') :
    binder_relevance_agree na sA sB na' sA' sB' = None -> False.
Proof.
  unfold binder_relevance_agree.
  destruct (eq_binder_annot_dec na na') as [same|different]; [|contradiction].
  destruct (Classes.eq_dec (relevance_of_sort sA) (relevance_of_sort sA')); [|contradiction].
  destruct (Classes.eq_dec (relevance_of_sort sB) (relevance_of_sort sB')); [|contradiction].
  destruct (wf_sort_dec (Σ := Σ) sA); [|contradiction].
  destruct (wf_sort_dec (Σ := Σ) sA'); [|contradiction].
  destruct (wf_sort_dec (Σ := Σ) sB); [|contradiction].
  destruct (wf_sort_dec (Σ := Σ) sB'); [|contradiction].
  discriminate.
Qed.

(** Two applications descend only if the decidable part of the annotation
    comparison holds: the binder annotations, the two sort comparisons, and
    the well formedness of the four sorts.  A sort an equal sort mentions may
    still be undeclared, which is why both sides are checked. *)
Definition congruence_app Γ A na sA sB dom cod f a na' sA' sB' dom' cod' f' a' :
    conversion_view Γ A
      (tApp na sA sB dom cod f a) (tApp na' sA' sB' dom' cod' f' a') :=
  match binder_sorts_agree na sA sB na' sA' sB' with
  | Some (annots, (sortsA, (wsA, (wsA', (sortsB, (wsB, wsB')))))) =>
      ViewApp na sA sB dom cod f a na' sA' sB' dom' cod' f' a'
        eq_refl eq_refl annots sortsA wsA wsA' sortsB wsB wsB'
  | None => ViewDeep
  end.

Definition congruence_prod Γ A na sA sB dom cod na' sA' sB' dom' cod' :
    conversion_view Γ A (tProd na sA sB dom cod) (tProd na' sA' sB' dom' cod') :=
  match binder_sorts_agree na sA sB na' sA' sB' with
  | Some (annots, (sortsA, (wsA, (wsA', (sortsB, (wsB, wsB')))))) =>
      ViewProd na sA sB dom cod na' sA' sB' dom' cod'
        eq_refl eq_refl annots sortsA wsA wsA' sortsB wsB wsB'
  | None => ViewDeep
  end.

(** Prefer literal instance equality, then compare modulo constraints. *)
Definition instance_agree (inst inst' : Instance.t) :
    option (cmp_universe_instance (compare_universe Σ Conv) inst inst').
Proof.
  destruct (eq_dec inst' inst) as [same|different].
  - exact (Some (instance_comparison_refl same)).
  - destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
      eqn:instances; [|exact None].
    exact (Some (proj1 (normal_instance_eqb_spec Σ inst inst') instances)).
Defined.

(** Two inductive nodes descend when their declared family and instances
    agree. The argument walk transports typing between the instantiated
    telescopes. *)
Definition congruence_ind Γ A ind inst args ind' inst' args' :
    conversion_view Γ A (tInd ind inst args) (tInd ind' inst' args').
Proof.
  destruct (eq_dec ind' ind) as [family|]; [|exact ViewDeep].
  destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact ViewDeep].
  destruct (instance_agree inst inst')
    as [instances|]; [|exact ViewDeep].
  refine (ViewInd ind inst args ind' inst' args' md id eq_refl eq_refl family _
    instances).
  apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

(** Constructor congruence has the same semantic instance check. *)
Definition congruence_construct Γ A ind k inst args ind' k' inst' args' :
    conversion_view Γ A
      (tConstruct ind k inst args) (tConstruct ind' k' inst' args').
Proof.
  destruct (eq_dec ind' ind) as [family|]; [|exact ViewDeep].
  destruct (eq_dec k' k) as [index|]; [|exact ViewDeep].
  destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact ViewDeep].
  destruct (nth_error id.(ind_ctors) k) as [cd|] eqn:ctor; [|exact ViewDeep].
  destruct (instance_agree inst inst')
    as [instances|]; [|exact ViewDeep].
  refine (ViewConstruct ind k inst args ind' k' inst' args' md id cd
    eq_refl eq_refl family index _ instances).
  - split; [|exact ctor].
    apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

(** General case congruence walks parameters, returns and branch bodies.
    Branch typing supplies agreement of cached contexts up to binder names. *)
Definition congruence_case_general Γ A ci p c brs ci' p' c' brs' md id
    (einfo : ci' = ci) (declared : declared_inductive Σ ci.(ci_ind) md id) :
    conversion_view Γ A (tCase ci p c brs) (tCase ci' p' c' brs').
Proof.
  destruct (instance_agree p.(puinst) p'.(puinst)) as [einst|]; [|exact ViewDeep].
  destruct (normal_sort_eqb Σ p.(psort) p'.(psort)) eqn:esorts; [|exact ViewDeep].
  destruct (eqb brs' brs) eqn:ebrs.
  - exact (ViewCaseFrame ci p c brs ci' p' c' brs' md id eq_refl eq_refl
      einfo einst (proj1 (normal_sort_eqb_spec Σ p.(psort) p'.(psort)) esorts) (eqb_eq _ _ ebrs) declared).
  - destruct (eqb #|brs'| #|brs|) eqn:ebranches; [|exact ViewDeep].
    exact (ViewCaseFrameBody ci p c brs ci' p' c' brs' md id eq_refl eq_refl
      einfo einst (proj1 (normal_sort_eqb_spec Σ p.(psort) p'.(psort)) esorts) (eqb_eq _ _ ebranches) declared).
Defined.

(** Identical predicate frames and branch contexts select the cheaper walk.
    Boolean equality avoids evaluating the opaque context reflection proof. *)
Definition congruence_case Γ A ci p c brs ci' p' c' brs' :
    conversion_view Γ A (tCase ci p c brs) (tCase ci' p' c' brs').
Proof.
  destruct (eqb ci' ci) eqn:einfo; [|exact ViewDeep].
  destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup;
    [|exact ViewDeep].
  assert (declared : declared_inductive Σ ci.(ci_ind) md id).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  pose (general := congruence_case_general Γ A ci p c brs ci' p' c' brs' md id
    (eqb_eq _ _ einfo) declared).
  destruct (eqb (pred_frame p') (pred_frame p)) eqn:eframe; [|exact general].
  destruct (eqb (map bcontext brs') (map bcontext brs)) eqn:ebranches; [|exact general].
  exact (ViewCase ci p c brs ci' p' c' brs' md id eq_refl eq_refl
    (eqb_eq _ _ einfo) (eqb_eq _ _ eframe) (eqb_eq _ _ ebranches) declared).
Defined.

Definition congruence_proj Γ A p inst pars ps c p' inst' pars' ps' c' :
    conversion_view Γ A (tProj p inst pars ps c) (tProj p' inst' pars' ps' c').
Proof.
  destruct (eqb p' p) eqn:family; [|exact ViewDeep].
  destruct (instance_agree inst inst') as [einst|]; [|exact ViewDeep].
  destruct (normal_sort_eqb Σ ps ps') eqn:sorts; [|exact ViewDeep].
  destruct (wf_sort_dec (Σ := Σ) ps') as [ws'|]; [|exact ViewDeep].
  destruct (lookup_inductive Σ p.(proj_ind)) as [[md id]|] eqn:lookup;
    [|exact ViewDeep].
  destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor; [|exact ViewDeep].
  destruct (nth_error id.(ind_projs) p.(proj_arg)) as [pd|] eqn:field;
    [|exact ViewDeep].
  destruct (eq_dec p.(proj_npars) md.(ind_npars)) as [npars|]; [|exact ViewDeep].
  refine (ViewProjection p inst pars ps c p' inst' pars' ps' c' md id cd pd
    eq_refl eq_refl (eqb_eq _ _ family) einst _ _ ws').
  - split; [split; [|exact ctor]|split; [exact field|exact (eq_sym npars)]].
    apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
  - now apply normal_sort_eqb_spec.
Defined.

Definition congruence_const Γ A c inst c' inst' :
    conversion_view Γ A (tConst c inst) (tConst c' inst').
Proof.
  destruct (eq_dec c' c) as [family|]; [|exact ViewDeep].
  destruct (lookup_env Σ c) as [gd|] eqn:lookup; [|exact ViewDeep].
  destruct gd as [decl|]; [|exact ViewDeep].
  destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
    eqn:instances; [|exact ViewDeep].
  refine (ViewConst c inst c' inst' decl eq_refl eq_refl family _ _).
  - apply declared_constant_from_gen. exact lookup.
  - now apply (normal_instance_eqb_spec Σ).
Defined.

Definition congruence_fix Γ A mfix idx mfix' idx' :
    conversion_view Γ A (tFix mfix idx) (tFix mfix' idx').
Proof.
  destruct (eq_dec idx' idx) as [eidx|]; [|exact ViewDeep].
  destruct (recursive_frames_agree mfix mfix') eqn:frames;
    [|exact ViewDeep].
  exact (ViewFix mfix idx mfix' idx' eq_refl eq_refl eidx frames).
Defined.

Definition congruence_cofix Γ A mfix idx mfix' idx' :
    conversion_view Γ A (tCoFix mfix idx) (tCoFix mfix' idx').
Proof.
  destruct (eq_dec idx' idx) as [eidx|]; [|exact ViewDeep].
  destruct (recursive_frames_agree mfix mfix') eqn:frames;
    [|exact ViewDeep].
  exact (ViewCoFix mfix idx mfix' idx' eq_refl eq_refl eidx
    frames).
Defined.

Definition congruence_view Γ A t u : conversion_view Γ A t u :=
  match t as t0, u as u0 return conversion_view Γ A t0 u0 with
  | tApp na sA sB dom cod f a, tApp na' sA' sB' dom' cod' f' a' =>
      congruence_app Γ A na sA sB dom cod f a na' sA' sB' dom' cod' f' a'
  | tProd na sA sB dom cod, tProd na' sA' sB' dom' cod' =>
      congruence_prod Γ A na sA sB dom cod na' sA' sB' dom' cod'
  | tInd ind inst args, tInd ind' inst' args' =>
      congruence_ind Γ A ind inst args ind' inst' args'
  | tConstruct ind k inst args, tConstruct ind' k' inst' args' =>
      congruence_construct Γ A ind k inst args ind' k' inst' args'
  | tCase ci p c brs, tCase ci' p' c' brs' =>
      congruence_case Γ A ci p c brs ci' p' c' brs'
  | tProj p inst pars ps c, tProj p' inst' pars' ps' c' =>
      congruence_proj Γ A p inst pars ps c p' inst' pars' ps' c'
  | tConst c inst, tConst c' inst' => congruence_const Γ A c inst c' inst'
  | tFix mfix idx, tFix mfix' idx' => congruence_fix Γ A mfix idx mfix' idx'
  | tCoFix mfix idx, tCoFix mfix' idx' =>
      congruence_cofix Γ A mfix idx mfix' idx'
  | t0, u0 => shape_view Γ A t0 u0
  end.

(** Eta is tried at a product type before congruence, since a function's
    components are not the node's: the pair may be any two terms. *)
(** Against one constructor, eta exposes projections that reduce by iota.
    For a record with no fields, eta also settles two stuck values directly. *)

Definition record_side (v : term) : bool :=
  match v with tConstruct _ _ _ _ => true | _ => false end.

Definition record_expand (id : one_inductive_body) (t u : term) : bool :=
  xorb (record_side t) (record_side u) ||
    (negb (record_side t) && negb (record_side u) &&
      Nat.eqb #|id.(ind_projs)| 0).

(** A record type, looked up: the inductive must declare one constructor and
    carry the eta flag. Nothing else of the declaration is read here. *)
Definition record_view Γ ind inst args t u :
    conversion_view Γ (tInd ind inst args) t u.
Proof.
  destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup;
    [|exact (congruence_view Γ (tInd ind inst args) t u)].
  destruct (record_expand id t u || (record_side t && record_side u)) eqn:expandable;
    [|exact (congruence_view Γ (tInd ind inst args) t u)].
  destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor;
    [|exact (congruence_view Γ (tInd ind inst args) t u)].
  destruct (eta_record id) eqn:record;
    [|exact (congruence_view Γ (tInd ind inst args) t u)].
  refine (ViewRecord ind inst args md id cd eq_refl _ record).
  split; [|exact ctor].
  apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

(** Expanding two stuck function heads would recreate the original comparison
    when application congruence visits their heads.  Eta is useful here when
    a lambda side can take a beta step after expansion. *)
Definition lambda_side (t : term) : bool :=
  match t with tLambda _ _ _ _ _ _ => true | _ => false end.

Definition eta_view Γ A t u : conversion_view Γ A t u :=
  match A as A0 return conversion_view Γ A0 t u with
  | tProd na sA sB dom cod =>
      if lambda_side t || lambda_side u then
        ViewEta na sA sB dom cod eq_refl
      else congruence_view Γ (tProd na sA sB dom cod) t u
  | tInd ind inst args => record_view Γ ind inst args t u
  | A0 => congruence_view Γ A0 t u
  end.

(** The projected field, when a side is a projection of a constructor of the
    projection's own inductive. Everything checked here is syntax, except the
    universe instances, which are compared modulo the ambient constraints as
    the reduction rule asks. *)
Definition proj_iota_left Γ A t u : option (conversion_view Γ A t u).
Proof.
  refine (match t as t0 return option (conversion_view Γ A t0 u) with
  | tProj p inst pars s (tConstruct ind k inst' args) => _
  | _ => None
  end).
  destruct (eq_dec ind p.(proj_ind)) as [same|]; [|exact None].
  destruct k as [|k]; [|exact None].
  destruct (nth_error args (p.(proj_npars) + p.(proj_arg))) as [arg|] eqn:hnth;
    [|exact None].
  destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
    eqn:hinst; [|exact None].
  exact (Some (ViewProjLeft p inst pars s ind inst' args arg
    eq_refl same hnth hinst)).
Defined.

Definition proj_iota_right Γ A t u : option (conversion_view Γ A t u).
Proof.
  refine (match u as u0 return option (conversion_view Γ A t u0) with
  | tProj p inst pars s (tConstruct ind k inst' args) => _
  | _ => None
  end).
  destruct (eq_dec ind p.(proj_ind)) as [same|]; [|exact None].
  destruct k as [|k]; [|exact None].
  destruct (nth_error args (p.(proj_npars) + p.(proj_arg))) as [arg|] eqn:hnth;
    [|exact None].
  destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
    eqn:hinst; [|exact None].
  exact (Some (ViewProjRight p inst pars s ind inst' args arg
    eq_refl same hnth hinst)).
Defined.

(** Iota at a projection comes after the shallow steps and before eta, since
    it is a reduction: a redex is cheaper to reduce than to decompose. *)
Definition iota_view Γ A t u : conversion_view Γ A t u :=
  match proj_iota_left Γ A t u with
  | Some view => view
  | None => match proj_iota_right Γ A t u with
    | Some view => view
    | None => eta_view Γ A t u end
  end.

(** The one redex a step is NOT cheaper than a congruence for: a let copies
    its definition into every occurrence of the bound variable, so when there
    is an occurrence and the two nodes agree on everything the copy would
    touch, the definition and its type are compared instead. With no
    occurrence the step deletes the definition, which no congruence beats, and
    then the step is taken. *)
Definition congruence_letin Γ A na sB b B x T na' sB' b' B' x' T' :
    conversion_view Γ A (tLetIn na sB b B x T) (tLetIn na' sB' b' B' x' T').
Proof.
  destruct (noccur_between 0 1 x) eqn:unused;
    [exact (iota_view Γ A _ _)|].
  destruct (eqb na'.(binder_relevance) na.(binder_relevance)) eqn:erel;
    [|exact (iota_view Γ A _ _)].
  destruct (eqb sB' sB) eqn:esort;
    [|exact (iota_view Γ A _ _)].
  destruct (eqb x' x) eqn:ebody;
    [|exact (iota_view Γ A _ _)].
  destruct (eqb T' T) eqn:ecodom;
    [|exact (iota_view Γ A _ _)].
  exact (ViewLetIn na sB b B x T na' sB' b' B' x' T' eq_refl eq_refl
    (eq_sym (eqb_eq _ _ erel)) (eqb_eq _ _ esort) (eqb_eq _ _ ebody)
    (eqb_eq _ _ ecodom)).
Defined.

Definition reduction_view Γ A t u : conversion_view Γ A t u :=
  match t as t0, u as u0 return conversion_view Γ A t0 u0 with
  | tLetIn na sB b B x T, tLetIn na' sB' b' B' x' T' =>
      congruence_letin Γ A na sB b B x T na' sB' b' B' x' T'
  | t0, u0 => iota_view Γ A t0 u0
  end.

(** Equality is checked before inspecting the type or looking for reductions.
    Equality of the Template views alone does not justify this branch. *)
Definition conversion_viewc {Γ A s}
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) (t u : term) : conversion_view Γ A t u.
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ViewReflexive same).
  - destruct s.
    + apply ViewProof. sq. exists sSProp. exact (hAs, box eq_refl).
    + exact (reduction_view Γ A t u).
    + exact (reduction_view Γ A t u).
Defined.

Definition reflexivity_conversion {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (same : t = u) :
    ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. subst u. sq. now apply cumul_Refl. Defined.

Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥).
Context (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥).

(** The step itself stays computational: it is built from syntax and costs no
    assumption.  What it JUSTIFIES is a proposition, which is where the
    injectivity assumption is used and therefore erased. *)
Definition shallow_step_sound {Γ t u A} (h : shallow_step Γ t u)
    (ht : ∥ typing Σ Γ t A ∥) :
    ∥ typing Σ Γ u A * cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  sq.
  pose proof (ComputationalSoundness.normal_derivation_elementary_reduction_sound
    wfΣ hNorm hInj _ h.(shallow_derivation) h.(shallow_elementary) A ht) as hc.
  exact ((cumul_typing wfΣ _ _ _ _ _ hc).2, hc).
Defined.

(** This reducer consumes accessibility derived from certified deep
    normalization. Its execution follows only the shallow step search; the
    accessibility proof and the certified conversion premises are erased. *)
Definition typed_head_step_rel Γ A (x y : term) : Prop :=
  inhabited (C.whred1 Σ Γ y x) /\ inhabited (typing Σ Γ x A).

(** The universe decision does not inspect the assigned type. Conversion
    transport justifies reading the result at any common type of the sorts. *)
Definition sort_conversion {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥)
    (equal : normal_sort_eqb Σ sl sr = true) :
    ∥ cumulSpec0 typing Σ Γ Conv (tSort sl) (tSort sr) A ∥.
Proof.
  sq. eapply (conv_retarget (wfΣ := wfΣ)); [|exact ht].
  apply cumul_Sort.
  - exact (typing_wf_local ht).
  - exact (typing_sort_wf wfΣ ht).
  - exact (typing_sort_wf wfΣ hu).
  - now apply normal_sort_eqb_spec.
Defined.

Lemma sort_conversion_universe_agreement {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv (tSort sl) (tSort sr) A ∥) :
    normal_sort_eqb Σ sl sr = true.
Proof.
  destruct wfΣ as [w], hInj as [injective], ht as [ht], hu as [hu], converted as [converted].
  pose (left := type_Sort Σ Γ sl (typing_wf_local ht) (typing_sort_wf w ht)).
  pose (right := type_Sort Σ Γ sr (typing_wf_local hu) (typing_sort_wf w hu)).
  pose proof (injective Γ Conv (tSort sl) (tSort sr)
    (Sort.super sl) (Sort.super sr) (Sort.super sl)
    (C.dn_whnf_sort Σ Γ sl) (C.dn_whnf_sort Σ Γ sr) left right
    (conv_retarget (wfΣ := w) converted left)) as agreement.
  depelim agreement.
  - now apply normal_sort_eqb_spec.
  - match goal with neutral : C.whne Σ Γ (tSort _) |- _ =>
      pose proof (PCUICNormalComplete.whne_not_value_former _ _ neutral) as invalid end.
    discriminate invalid.
Qed.

Definition compare_sort_conversion {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv (tSort sl) (tSort sr) A ∥).
Proof.
  destruct (normal_sort_eqb Σ sl sr) eqn:equal.
  - exact (ConvSuccess (sort_conversion ht hu equal)).
  - refine (ConvError
      {| error_left := trans (tSort sl); error_right := trans (tSort sr);
         error_left_normal := nfSort sl; error_right_normal := nfSort sr |} _).
    intro converted. pose proof (sort_conversion_universe_agreement ht hu converted) as same.
    rewrite equal in same. discriminate same.
Defined.

Definition try_sort_conversion {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)) :=
  match t as t0, u as u0 return
      ∥ typing Σ Γ t0 A ∥ -> ∥ typing Σ Γ u0 A ∥ ->
      option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t0 u0 A ∥)) with
  | tSort sl, tSort sr => fun ht hu => Some (compare_sort_conversion ht hu)
  | _, _ => fun _ _ => None
  end ht hu.

(** The part of two applications' annotations that a declarative agreement
    fixes: the binder annotation and the relevance of the domain and
    codomain sorts. The sorts themselves may differ, since a head may be
    stored at a product whose domain or codomain is lifted (TO_REVIEW 1.12,
    notes 18 (b) and 37), so only a failure of this check refutes the
    agreement. *)
Definition app_annotations_compatible (na : aname) (sA sB : sort)
    (na' : aname) (sA' sB' : sort) : bool :=
  (if eq_binder_annot_dec na na' then true else false)
  && (relevance_of_sort sA == relevance_of_sort sA')
  && (relevance_of_sort sB == relevance_of_sort sB').

Lemma application_annotations_refuted {Γ na sa sb D B f a na' sa' sb' D' B' g b T}
    (ht : ∥ typing Σ Γ (tApp na sa sb D B f a) T ∥)
    (hu : ∥ typing Σ Γ (tApp na' sa' sb' D' B' g b) T ∥)
    (failed : app_annotations_compatible na sa sb na' sa' sb' = false) :
  ∥ declarative_neutral_agree Σ Γ
    (tApp na sa sb D B f a) (tApp na' sa' sb' D' B' g b) ∥ -> False.
Proof.
  intros [agreement]. depelim agreement.
  unfold app_annotations_compatible in failed.
  destruct (eq_binder_annot_dec na na') as [_|different]; [|contradiction].
  match goal with h : relevance_of_sort sa = relevance_of_sort sa' |- _ => rewrite h in failed end.
  match goal with h : relevance_of_sort sb = relevance_of_sort sb' |- _ => rewrite h in failed end.
  rewrite !eqb_refl in failed. discriminate.
Qed.

Context (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

(** Product injectivity for the domains at equal domain sorts: the
    domains are related by a [Chain] (TO_REVIEW 1.12, note 37), which is a
    conversion when the two sorts agree. *)
Lemma prod_domains_conversion_inverse {Γ na na' sA sA' sB sB' A A' B B' T}
    (ht : ∥ typing Σ Γ (tProd na sA sB A B) T ∥)
    (hu : ∥ typing Σ Γ (tProd na' sA' sB' A' B') T ∥)
    (sortsA : compare_sort Σ Conv sA sA')
    (converted : ∥ cumulSpec0 typing Σ Γ Conv
      (tProd na sA sB A B) (tProd na' sA' sB' A' B') T ∥) :
    ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ∥.
Proof.
  pose proof (fst (prod_components_conversion_inverse wfΣ hInj ht hu converted)) as [domains].
  pose proof (prod_domain wfΣ ht) as [hA]. pose proof (prod_domain wfΣ hu) as [hA'].
  destruct wfΣ as [w], hInj as [inj], hNorm as [normalizes], hComparison as [comparison].
  exact (sq (chain_conversion_at_sort w normalizes inj comparison domains hA hA'
    (proj2 (normal_sort_eqb_spec _ _ _) sortsA))).
Qed.

(** Product injectivity for the codomains at equal codomain sorts. With
    explicit lifts [property1_product_injective] only relates the codomains by
    a [Chain] (TO_REVIEW 1.12, note 28), and equal domain sorts do not
    suffice: [cumul_up_Prod] and [cumul_up_refl] convert a product with
    codomain sort [sB] to one with a lifted codomain when the product sort
    absorbs both. When the codomain sorts agree, the
    conversion of the products is read through their deep normal forms in the
    common context: completeness compares the two [nfProd] forms strictly, so
    the codomain forms compare, and soundness across the bridge of the two
    domains gives the codomain conversion. *)
Lemma prod_codomains_conversion_inverse {Γ na na' sA sA' sB sB' A A' B B' T}
    (ht : ∥ typing Σ Γ (tProd na sA sB A B) T ∥)
    (hu : ∥ typing Σ Γ (tProd na' sA' sB' A' B') T ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sA sA') (sortsB : compare_sort Σ Conv sB sB')
    (converted : ∥ cumulSpec0 typing Σ Γ Conv
      (tProd na sA sB A B) (tProd na' sA' sB' A' B') T ∥) :
    ∥ cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ∥.
Proof.
  pose proof (fst (prod_components_conversion_inverse wfΣ hInj ht hu converted)) as [domains].
  destruct wfΣ as [w], hInj as [inj], hNorm as [normalizes], hComparison as [comparison],
    ht as [ht], hu as [hu], converted as [converted].
  apply sq.
  pose proof (happ := joint_steps_certified_neutral_app w normalizes inj comparison).
  pose proof (left := inversion_tProd (wfΣ := w) ht).
  pose proof (right := inversion_tProd (wfΣ := w) hu).
  pose proof (principal := type_Prod Σ Γ na A B sA sB left.1 left.2).
  pose proof (principal' := type_Prod Σ Γ na' A' B' sA' sB' right.1 right.2).
  pose proof (c := conversion_retype w converted principal).
  pose proof (sorted := type_Sort Σ _ _ (typing_wf_local principal) (typing_wf_sort w principal)).
  pose proof (sorted' := type_Sort Σ _ _ (typing_wf_local principal') (typing_wf_sort w principal')).
  destruct (@C.deep_type_normalization_in cf gc Σ normalizes _ _ _ _ principal sorted) as [nS [nl normal_left]].
  destruct (@C.deep_type_normalization_in cf gc Σ normalizes _ _ _ _ principal' sorted') as [mS [nr normal_right]].
  pose proof (hl := PCUICNormalComplete.deep_normal_sort_type w normal_left).
  pose proof (hr := PCUICNormalComplete.deep_normal_sort_type w normal_right).
  pose proof (e := PCUICNormalComplete.type_comparison_complete_of_conversion w normalizes inj
    happ c _ _ _ _ hl hr).
  assert (parts : forall Δ nb sa sb X Y n S, C.deep_type Σ Δ (tProd nb sa sb X Y) n S ->
    ∑ nX nY, n = nfProd nb.(binder_relevance) sa sb nX nY ×
      C.deep_type Σ (Δ ,, vass nb sa X) Y nY sb).
  { clear -w. intros Δ nb sa sb X Y n S h.
    destruct (deep_type_reduction_certificate Σ _ _ _ _ h) as [P0 [red whc]].
    unfold C.deep_red_type in red. depelim red.
    depelim red1;
      [|exfalso; match goal with st : C.certified_derivation Σ (C.nj_step _ _ _) |- _ =>
        pose proof (PCUICChainCollapse.cert_step_not_value_former _ _ _ st) as hv; discriminate hv end].
    unfold C.deep_type_whnf in whc. depelim whc.
    - do 2 eexists. split; [reflexivity|eassumption].
    - exfalso. eapply deep_whne_not_product; eassumption. }
  destruct (parts _ _ _ _ _ _ _ _ hl) as [nA [nB [-> hB]]].
  destruct (parts _ _ _ _ _ _ _ _ hr) as [nA' [nB' [-> hB']]].
  cbn [normal_form_eqb] in e.
  repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?] end.
  match goal with H : normal_type_el_eqb _ _ _ _ _ = true |- _ => rename H into codomains_el end.
  pose proof (codomains := PCUICNormalStructuralComplete.el_eqb_strict_at_sort hB hB'
      (proj2 (normal_sort_eqb_spec _ _ _) sortsB) codomains_el).
  pose proof (bridge := normal_ctx_bridge_vass_chain w (normal_ctx_bridge_refl (typing_wf_local ht))
    (typing_wf_local left.2) (typing_wf_local right.2) domains).
  exact ((normal_derivation_comparison_sound w _ hB).1 _ _ _ _ _ _ _ bridge hB hB' codomains).
Qed.

Lemma certified_weak_head_accessible_sq {Γ t A s}
    (typed : ∥ typing Σ Γ t A ∥)
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (nonproof : Sort.is_sprop s = false) :
    Acc (fun x y => inhabited (C.whred1 Σ Γ y x)) t.
Proof.
  sq. exact (certified_normal_weak_head_accessible
    wfΣ hNorm hInj typed sorted nonproof).
Qed.

Lemma typed_head_accessible_from_cert Γ A t
    (accessible : Acc (fun x y => inhabited (C.whred1 Σ Γ y x)) t) :
    Acc (typed_head_step_rel Γ A) t.
Proof.
  induction accessible as [t earlier ih]. constructor.
  intros u [step typed]. exact (ih u step).
Qed.

Lemma typed_head_well_founded Γ A s
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (nonproof : Sort.is_sprop s = false) :
    well_founded (typed_head_step_rel Γ A).
Proof.
  intro t. constructor. intros u [step [typed]].
  exact (typed_head_accessible_from_cert Γ A u
    (certified_weak_head_accessible_sq (sq typed) sorted nonproof)).
Qed.

(** Retain the caller's translated terms in error reports after head reduction. *)
Definition original_error t u (e : conversion_error) : conversion_error :=
  {| error_left := trans t; error_right := trans u;
     error_left_normal := e.(error_left_normal);
     error_right_normal := e.(error_right_normal) |}.

(** ** Comparing dependent argument lists

    The walk consumes the declared telescope structurally and maintains two
    substitutions related by [conv_subslet2]. A support predicate tracks any
    evidence needed to justify the comparison callback. Ordinary comparisons
    use [True]; retained comparisons track smaller normalization certificates.
    Support is used only in proofs, never to select a computation branch. *)
Section PrefixWalk.
Context (Γ : context).

Definition prefix_comparator : Type :=
  forall a b B sB, ∥ typing Σ Γ a B ∥ -> ∥ typing Σ Γ b B ∥ ->
    ∥ typing Σ Γ B (tSort sB) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv a b B ∥).

Record telescope_walk_support : Type := {
  telescope_covered : list term -> context -> Prop;
  telescope_ass_tail : forall na sd B a args tel,
    telescope_covered (a :: args) (vass na sd B :: tel) ->
    telescope_covered args (subst_telescope [a] 0 tel);
  telescope_def_tail : forall na sd B b args tel,
    telescope_covered args (vdef na sd b B :: tel) ->
    telescope_covered args (subst_telescope [b] 0 tel)
}.

Definition supported_prefix_comparator (support : telescope_walk_support) : Type :=
  forall na a b B sB args tel,
    support.(telescope_covered) (a :: args) (vass na sB B :: tel) ->
    ∥ typing Σ Γ a B ∥ -> ∥ typing Σ Γ b B ∥ ->
    ∥ typing Σ Γ B (tSort sB) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv a b B ∥).

Lemma telescope_covered_cons_move (support : telescope_walk_support) prefix decl tel args :
  support.(telescope_covered) args (subst_telescope prefix 0 (decl :: tel)) ->
  support.(telescope_covered) args
    (map_decl (subst prefix 0) decl :: subst_telescope prefix 1 tel).
Proof. rewrite <- subst_telescope_cons. exact (fun h => h). Qed.

Lemma telescope_covered_prefix_move (support : telescope_walk_support) a prefix tel args :
  support.(telescope_covered) args
    (subst_telescope [a] 0 (subst_telescope prefix 1 tel)) ->
  support.(telescope_covered) args (subst_telescope (a :: prefix) 0 tel).
Proof.
  pose proof (e := subst_app_telescope [a] prefix 0 tel). cbn in e.
  rewrite e. exact (fun h => h).
Qed.

Fixpoint isconv_prefix_result (support : telescope_walk_support)
    (compare : supported_prefix_comparator support)
    (Δ tel : context) (s s' args args' : list term)
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hwf : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ∥)
    (covered : support.(telescope_covered) args (subst_telescope s 0 tel))
    {struct tel} :
    conversion_result (∥ cumul_ctx_inst (typed_cumul (Σ := Σ))
      Γ args args' (subst_telescope s 0 tel) ∥).
Proof.
  destruct tel as [|decl tel].
  - exact (ConvSuccess (cumul_ctx_inst_done hleft hright)).
  - pose proof (hleftc := ctx_inst_cons_move hleft).
    pose proof (hrightc := ctx_inst_cons_move hright).
    pose proof (coveredc := telescope_covered_cons_move support s decl tel args covered).
    destruct decl as [na [body|] T sd].
    + (* a let consumes no argument and contributes its body on each side *)
      destruct (isconv_prefix_result support compare (Δ ,, vdef na sd body T) tel
        (subst0 s body :: s) (subst0 s' body :: s') args args'
        (prefix_extend_def wfΣ hsub (prefix_head_let hwf))
        (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_def_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_def_tail hrightc))
        (telescope_covered_prefix_move support (subst0 s body) s tel args
          (support.(telescope_def_tail) na sd (subst0 s T) (subst0 s body)
            args (subst_telescope s 1 tel) coveredc))) as [rest|e no];
        [| refine (ConvError e _); intro converted; apply no;
           exact (cumul_ctx_inst_prefix_unmove
             (cumul_ctx_inst_def_rest (cumul_ctx_inst_cons_unmove converted)))].
      refine (ConvSuccess (cumul_ctx_inst_cons_move _)).
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_def _ _ na sd (subst s 0 body) (subst s 0 T)
        _ _ _ r)).
    + destruct args as [|a args].
      { exfalso. destruct hleftc as [missing]. depelim missing. }
      destruct args' as [|a' args'].
      { exfalso. destruct hrightc as [missing]. depelim missing. }
      pose proof (hT := prefix_head_sorted hwf).
      pose proof (ha := ctx_inst_ass_head hleftc).
      destruct (compare na a a' (subst s 0 T) sd args
        (subst_telescope s 1 tel) coveredc ha
        (prefix_right_head wfΣ hsub hT (ctx_inst_ass_head hrightc))
        (prefix_left_sorting wfΣ hsub hT)) as [conv|e no];
        [| refine (ConvError e _); intro converted; apply no;
           exact (map_squash fst
             (cumul_ctx_inst_ass_component (cumul_ctx_inst_cons_unmove converted)))].
      destruct (isconv_prefix_result support compare (Δ ,, vass na sd T) tel
        (a :: s) (a' :: s') args args'
        (prefix_extend hsub ha (ctx_inst_ass_head hrightc) conv)
        (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_ass_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hrightc))
        (telescope_covered_prefix_move support a s tel args
          (support.(telescope_ass_tail) na sd (subst0 s T) a args
            (subst_telescope s 1 tel) coveredc))) as [rest|e no];
        [| refine (ConvError e _); intro converted; apply no;
           exact (cumul_ctx_inst_prefix_unmove
             (cumul_ctx_inst_ass_rest (cumul_ctx_inst_cons_unmove converted)))].
      refine (ConvSuccess (cumul_ctx_inst_cons_move _)).
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      destruct (prefix_typed_step ha
        (prefix_right_head wfΣ hsub hT (ctx_inst_ass_head hrightc)) conv) as [c].
      exact (sq (cumul_ctx_inst_ass _ _ na sd (subst s 0 T) a a' _ _ _ c r)).
Defined.

(** Start the shared walk with empty substitutions. Errors are transported
    back to the declared telescope, just as successful comparisons are. *)
Definition isconv_supported_telescope_result
    (support : telescope_walk_support) (compare : supported_prefix_comparator support)
    (tel : context) (args args' : list term)
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
    (covered : support.(telescope_covered) args tel) :
    conversion_result (∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥).
Proof.
  refine ((fun result =>
    match result with
    | ConvSuccess walk => ConvSuccess (cumul_ctx_inst_empty_move walk)
    | ConvError e no => ConvError e (fun walk => no (cumul_ctx_inst_empty_unmove walk))
    end)
    (isconv_prefix_result support compare [] tel [] [] args args'
      conv_subslet2_empty hwf (ctx_inst_empty_move hleft) (ctx_inst_empty_move hright) _)).
  rewrite subst_telescope_empty. exact covered.
Defined.

Definition unrestricted_telescope_support : telescope_walk_support :=
  {| telescope_covered := fun _ _ => True;
     telescope_ass_tail := fun _ _ _ _ _ _ _ => I;
     telescope_def_tail := fun _ _ _ _ _ _ _ => I |}.

Definition isconv_telescope_result (compare : prefix_comparator)
    (tel : context) (args args' : list term)
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥) :
    conversion_result (∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥) :=
  isconv_supported_telescope_result unrestricted_telescope_support
    (fun _ a b B sB _ _ _ ha hb hBs => compare a b B sB ha hb hBs)
    tel args args' hwf hleft hright I.

(** The same walk for an attempt: an undecided component leaves the walk
    undecided, a refuted one refutes it exactly as above. *)
Definition attempt_supported_prefix_comparator (support : telescope_walk_support) : Type :=
  forall na a b B sB args tel,
    support.(telescope_covered) (a :: args) (vass na sB B :: tel) ->
    ∥ typing Σ Γ a B ∥ -> ∥ typing Σ Γ b B ∥ ->
    ∥ typing Σ Γ B (tSort sB) ∥ ->
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv a b B ∥)).

Fixpoint try_supported_prefix_result (support : telescope_walk_support)
    (compare : attempt_supported_prefix_comparator support)
    (Δ tel : context) (s s' args args' : list term)
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hwf : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ∥)
    (covered : support.(telescope_covered) args (subst_telescope s 0 tel))
    {struct tel} :
    option (conversion_result (∥ cumul_ctx_inst (typed_cumul (Σ := Σ))
      Γ args args' (subst_telescope s 0 tel) ∥)).
Proof.
  destruct tel as [|decl tel].
  - exact (Some (ConvSuccess (cumul_ctx_inst_done hleft hright))).
  - pose proof (hleftc := ctx_inst_cons_move hleft).
    pose proof (hrightc := ctx_inst_cons_move hright).
    pose proof (coveredc := telescope_covered_cons_move support s decl tel args covered).
    destruct decl as [na [body|] T sd].
    + destruct (try_supported_prefix_result support compare (Δ ,, vdef na sd body T) tel
        (subst0 s body :: s) (subst0 s' body :: s') args args'
        (prefix_extend_def wfΣ hsub (prefix_head_let hwf))
        (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_def_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_def_tail hrightc))
        (telescope_covered_prefix_move support (subst0 s body) s tel args
          (support.(telescope_def_tail) na sd (subst0 s T) (subst0 s body)
            args (subst_telescope s 1 tel) coveredc))) as [[rest|e no]|];
        [| refine (Some (ConvError e _)); intro converted; apply no;
           exact (cumul_ctx_inst_prefix_unmove
             (cumul_ctx_inst_def_rest (cumul_ctx_inst_cons_unmove converted)))
         | exact None].
      refine (Some (ConvSuccess (cumul_ctx_inst_cons_move _))).
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_def _ _ na sd (subst s 0 body) (subst s 0 T)
        _ _ _ r)).
    + destruct args as [|a args].
      { exfalso. destruct hleftc as [missing]. depelim missing. }
      destruct args' as [|a' args'].
      { exfalso. destruct hrightc as [missing]. depelim missing. }
      pose proof (hT := prefix_head_sorted hwf).
      pose proof (ha := ctx_inst_ass_head hleftc).
      destruct (compare na a a' (subst s 0 T) sd args
        (subst_telescope s 1 tel) coveredc ha
        (prefix_right_head wfΣ hsub hT (ctx_inst_ass_head hrightc))
        (prefix_left_sorting wfΣ hsub hT)) as [[conv|e no]|];
        [| refine (Some (ConvError e _)); intro converted; apply no;
           exact (map_squash fst
             (cumul_ctx_inst_ass_component (cumul_ctx_inst_cons_unmove converted)))
         | exact None].
      destruct (try_supported_prefix_result support compare (Δ ,, vass na sd T) tel
        (a :: s) (a' :: s') args args'
        (prefix_extend hsub ha (ctx_inst_ass_head hrightc) conv)
        (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_ass_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hrightc))
        (telescope_covered_prefix_move support a s tel args
          (support.(telescope_ass_tail) na sd (subst0 s T) a args
            (subst_telescope s 1 tel) coveredc))) as [[rest|e no]|];
        [| refine (Some (ConvError e _)); intro converted; apply no;
           exact (cumul_ctx_inst_prefix_unmove
             (cumul_ctx_inst_ass_rest (cumul_ctx_inst_cons_unmove converted)))
         | exact None].
      refine (Some (ConvSuccess (cumul_ctx_inst_cons_move _))).
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      destruct (prefix_typed_step ha
        (prefix_right_head wfΣ hsub hT (ctx_inst_ass_head hrightc)) conv) as [c].
      exact (sq (cumul_ctx_inst_ass _ _ na sd (subst s 0 T) a a' _ _ _ c r)).
Defined.

Definition try_supported_telescope_result
    (support : telescope_walk_support) (compare : attempt_supported_prefix_comparator support)
    (tel : context) (args args' : list term)
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
    (covered : support.(telescope_covered) args tel) :
    option (conversion_result (∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥)).
Proof.
  refine (option_map (fun result =>
    match result with
    | ConvSuccess walk => ConvSuccess (cumul_ctx_inst_empty_move walk)
    | ConvError e no => ConvError e (fun walk => no (cumul_ctx_inst_empty_unmove walk))
    end)
    (try_supported_prefix_result support compare [] tel [] [] args args'
      conv_subslet2_empty hwf (ctx_inst_empty_move hleft) (ctx_inst_empty_move hright) _)).
  rewrite subst_telescope_empty. exact covered.
Defined.

End PrefixWalk.

(** ** The definitions of a block, compared pairwise

    Recursive argument indices and relevances agree exactly. Stored sorts
    agree modulo the environment's universe constraints. The walk first
    compares declared types, builds the conversion between block contexts,
    then compares bodies under those contexts. *)
(** The first block pass records typing and frame agreement as well as
    conversion. The second adds body conversion in the left block's context. *)
Definition definition_type_relation Γ (ds ds' : mfixpoint) : Type :=
  All2 (fun d d' =>
      (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
      × (typing Σ Γ d'.(dtype) (tSort d.(dsort)))
      × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds ds'.

Definition definition_body_relation Γ mfix (ds ds' : mfixpoint) : Type :=
  All2 (fun d d' =>
      cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort))
      × cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv d.(dbody) d'.(dbody)
          (lift0 #|fix_context mfix| d.(dtype))
      × Box (d.(rarg) = d'.(rarg))
      × Box (eq_binder_annot d.(dname) d'.(dname))
      × Box (compare_sort Σ Conv d.(dsort) d'.(dsort))) ds ds'.

Record definition_walk_support : Type := {
  definitions_covered : mfixpoint -> Prop;
  definitions_tail : forall d ds, definitions_covered (d :: ds) -> definitions_covered ds
}.

Definition unrestricted_definition_support : definition_walk_support :=
  {| definitions_covered := fun _ => True;
     definitions_tail := fun _ _ _ => I |}.

Section FixpointDefinitions.
Context (Γ : context).

(** Declared types are compared at the sort stored by the left definition. *)
Definition supported_definition_type_comparator (support : definition_walk_support) : Type :=
  forall (d d' : def sort term) (ds : mfixpoint), support.(definitions_covered) (d :: ds) ->
    ∥ typing Σ Γ d.(dtype) (tSort d.(dsort)) ∥ ->
    ∥ typing Σ Γ d'.(dtype) (tSort d.(dsort)) ∥ ->
    ∥ typing Σ Γ (tSort d.(dsort)) (tSort (Sort.super d.(dsort))) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)) ∥).

Fixpoint isconv_def_types_result (support : definition_walk_support)
    (compare : supported_definition_type_comparator support)
    (ds ds' : mfixpoint) (covered : support.(definitions_covered) ds)
    (frames : recursive_frames_agree ds ds' = true)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    {struct ds} :
    (∥ definition_type_relation Γ ds ds' ∥
    + (conversion_error * (∥ All2 (fun d d' =>
        cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
        ds ds' ∥ -> False))).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (inl (sq All2_nil)).
  - discriminate frames.
  - discriminate frames.
  - pose proof (ehead := recursive_frames_head frames).
    pose proof (etail := recursive_frames_tail frames).
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (htype' := def_type_typing (head_squash htypes').1).
    destruct (compare d d' ds covered htype (def_type_moved wfΣ ehead htype htype')
      (def_sort_typing wfΣ htype))
      as [conv|e no];
      [|exact (inr (e, fun block => no (all2_head_squash block).1))].
    destruct (isconv_def_types_result support compare ds ds'
      (support.(definitions_tail) d ds covered) etail (head_squash htypes).2
      (head_squash htypes').2) as [rest|[etail' no]];
      [|exact (inr (etail', fun block => no (all2_head_squash block).2))].
    refine (inl _).
    destruct (def_type_relation ehead conv (def_type_moved wfΣ ehead htype htype')) as [c].
    destruct rest as [r].
    exact (sq (All2_cons c r)).
Defined.

End FixpointDefinitions.

(** ** The bodies of a block, compared pairwise

    The second pass. Each body is compared in the LEFT block's context at the
    LEFT definition's lifted type, and the right one is moved there twice: the
    two contexts are convertible, which carries its typing, and the two
    declared types are convertible, which retypes it. *)
Section FixpointBodies.
Context (Γ : context) (mfix mfix' : mfixpoint)
  (ccfix : ∥ cumul_ctx Σ (Γ ,,, fix_context mfix)
    (Γ ,,, fix_context mfix') ∥)
  (hwfix : ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥)
  (elen : #|fix_context mfix'| = #|fix_context mfix|).

Definition supported_definition_body_comparator (support : definition_walk_support) : Type :=
  forall (d d' : def sort term) (ds : mfixpoint), support.(definitions_covered) (d :: ds) ->
    ∥ typing Σ (Γ ,,, fix_context mfix) d.(dbody) (lift0 #|fix_context mfix| d.(dtype)) ∥ ->
    ∥ typing Σ (Γ ,,, fix_context mfix) d'.(dbody) (lift0 #|fix_context mfix| d.(dtype)) ∥ ->
    ∥ typing Σ (Γ ,,, fix_context mfix) (lift0 #|fix_context mfix| d.(dtype)) (tSort d.(dsort)) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv d.(dbody) d'.(dbody)
      (lift0 #|fix_context mfix| d.(dtype)) ∥).

Fixpoint isconv_def_bodies_result (support : definition_walk_support)
    (compare : supported_definition_body_comparator support)
    (ds ds' : mfixpoint)
    (covered : support.(definitions_covered) ds)
    (frames : recursive_frames_agree ds ds' = true)
    (relation : ∥ definition_type_relation Γ ds ds' ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix) Γ) ds ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix') Γ) ds' ∥)
    {struct ds} :
    (∥ definition_body_relation Γ mfix ds ds' ∥
    + (conversion_error * (∥ All2 (fun d d' =>
        cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv d.(dbody) d'.(dbody)
          (lift0 #|fix_context mfix| d.(dtype))) ds ds' ∥ -> False))).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (inl (sq All2_nil)).
  - discriminate frames.
  - discriminate frames.
  - pose proof (ehead := recursive_frames_head frames).
    pose proof (etail := recursive_frames_tail frames).
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (hbody := def_body_typing (head_squash hbodies).1).
    pose proof (types := map_squash (fun x => x.1)
      (all2_head_squash relation).1).
    destruct (compare d d' ds covered hbody
      (def_body_moved wfΣ ehead ccfix hwfix elen htype hbody types
        (def_body_typing (head_squash hbodies').1))
      (def_lifted_sorting wfΣ hbody htype)) as [conv|e no];
      [|exact (inr (e, fun block => no (all2_head_squash block).1))].
    destruct (isconv_def_bodies_result support compare ds ds'
      (support.(definitions_tail) d ds covered) etail
      (all2_head_squash relation).2 (head_squash htypes).2
      (head_squash hbodies).2 (head_squash hbodies').2) as [rest|[etail' no]];
      [|exact (inr (etail', fun block => no (all2_head_squash block).2))].
    refine (inl _).
    destruct (def_comparison_types ehead types conv) as [c].
    destruct rest as [r].
    exact (sq (All2_cons c r)).
Defined.

End FixpointBodies.

(** Compare a complete recursive block. A failure in either pass refutes the
    block relation, including failures after successfully compared definitions. *)
Definition compare_recursive_definitions Γ mfix mfix' support
    (compare_types : supported_definition_type_comparator Γ support)
    (compare_bodies : supported_definition_body_comparator Γ mfix support)
    (covered : support.(definitions_covered) mfix)
    (frames : recursive_frames_agree mfix mfix' = true)
    (hwfix : ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ∥) :
    ((∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_sort Σ Conv) Γ mfix mfix' ∥) +
    (conversion_error * (∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_sort Σ Conv) Γ mfix mfix' ∥ -> False))).
Proof.
  destruct (isconv_def_types_result Γ support compare_types mfix mfix' covered frames htypes htypes')
    as [relation|[e no]].
  2: exact (inr (e, fun block => no (map_squash
       (fun r => All2_impl r (fun d d' c => c.1)) block))).
  destruct (isconv_def_bodies_result Γ mfix mfix'
    (fix_contexts_conv wfΣ hwfix relation) hwfix (recursive_frames_length frames)
    support compare_bodies mfix mfix' covered frames relation htypes hbodies hbodies')
    as [defs|[e no]].
  - exact (inl defs).
  - exact (inr (e, fun block => no (map_squash
      (fun r => All2_impl r (fun d d' c => c.2.1)) block))).
Defined.

(** ** The return of a match's predicate

    The two returns are compared in the predicate's own context, at the sort
    the predicate stores. Returns that are the SAME term are not compared at
    all: that is the shape a checker meets when a match is applied to two
    convertible terms, and it must not pay for a call. *)
Section CaseReturn.
Context (Γ Δ : context) (ps : sort) (r r' : term).

Definition return_comparator : Type :=
  forall a b B sB, ∥ typing Σ (Γ ,,, Δ) a B ∥ -> ∥ typing Σ (Γ ,,, Δ) b B ∥ ->
    ∥ typing Σ (Γ ,,, Δ) B (tSort sB) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ (Γ ,,, Δ) Conv a b B ∥).

Definition isconv_return (compare : return_comparator)
    (same : r' = r -> ∥ cumulSpec0 typing Σ (Γ ,,, Δ) Conv r r' (tSort ps) ∥)
    (hL : ∥ typing Σ (Γ ,,, Δ) r (tSort ps) ∥)
    (hR : ∥ typing Σ (Γ ,,, Δ) r' (tSort ps) ∥)
    (hs : ∥ typing Σ (Γ ,,, Δ) (tSort ps) (tSort (Sort.super ps)) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ (Γ ,,, Δ) Conv r r' (tSort ps) ∥).
Proof.
  destruct (eqb r' r) eqn:ereturn.
  - exact (ConvSuccess (same (eqb_eq _ _ ereturn))).
  - exact (compare r r' (tSort ps) (Sort.super ps) hL hR hs).
Defined.
End CaseReturn.

(** ** The branches of a match, compared pairwise

    The two nodes agree on the predicate's frame and on every branch's
    CONTEXT. A branch's type reads its context and the predicate's frame and
    not its body, so the two sides' branch contexts are the same term; their
    TYPES differ only through the predicate's return, so the right branch's
    body is retyped at the left's type across the conversion the returns give
    ([branch_body_moved_frame]). The walk itself is a lockstep recursion that
    compares the bodies, each in its own branch context. *)
Record branch_walk_support : Type := {
  branch_walk_covered : nat -> list constructor_body -> list (branch term) -> Prop;
  branch_walk_tail : forall k cd ctors br brs,
    branch_walk_covered k (cd :: ctors) (br :: brs) ->
    branch_walk_covered (S k) ctors brs
}.

Definition unrestricted_branch_support : branch_walk_support :=
  {| branch_walk_covered := fun _ _ _ => True;
     branch_walk_tail := fun _ _ _ _ _ _ => I |}.

Definition supported_branch_comparator Γ ci md id p (support : branch_walk_support) : Type :=
  forall k cd ctors br brs br',
    support.(branch_walk_covered) k (cd :: ctors) (br :: brs) ->
    let cbty := case_branch_type ci.(ci_ind) md id p br
      (PCUICNormalSyntax.case_predicate_term ci md id p) k cd in
    ∥ typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 ∥ ->
    ∥ typing Σ (Γ ,,, cbty.1) br'.(bbody) cbty.2 ∥ ->
    ∥ typing Σ (Γ ,,, cbty.1) cbty.2 (tSort p.(psort)) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv br.(bbody) br'.(bbody) cbty.2 ∥).

Section CaseBranches.
Context (Γ : context) (ci : case_info) (md : mutual_inductive_body)
  (id : one_inductive_body) (p p' : predicate term)
  (eframe : pred_frame p' = pred_frame p)
  (cache : ∥ eq_context_upto_names p.(pcontext)
    (ind_predicate_context ci.(ci_ind) md id) ∥)
  (hL : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p.(preturn) (tSort p.(psort)) ∥)
  (hR : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p'.(preturn) (tSort p.(psort)) ∥)
  (returns : ∥ cumulSpec0 typing Σ
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
    p.(preturn) p'.(preturn) (tSort p.(psort)) ∥).

Abbreviation left_motive :=
  (case_motive (case_predicate_context ci.(ci_ind) md id p) p).
Abbreviation right_motive :=
  (case_motive (case_predicate_context ci.(ci_ind) md id p') p').

Definition branch_comparator : Type :=
  forall Δ a b B sB, ∥ typing Σ (Γ ,,, Δ) a B ∥ -> ∥ typing Σ (Γ ,,, Δ) b B ∥ ->
    ∥ typing Σ (Γ ,,, Δ) B (tSort sB) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ (Γ ,,, Δ) Conv a b B ∥).

Fixpoint isconv_supported_branches (support : branch_walk_support)
    (compare : supported_branch_comparator Γ ci md id p support) (n : nat)
    (ctors : list constructor_body) (brs brs' : list (branch term))
    (econtexts : map bcontext brs' = map bcontext brs)
    (hleft : ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
        left_motive) n ctors brs ∥)
    (hright : ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
        right_motive) n ctors brs' ∥)
    (covered : support.(branch_walk_covered) n ctors brs)
    {struct brs} :
    conversion_result (∥ ∑ typs, All3 (cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥).
Proof.
  destruct brs as [|br brs]; destruct brs' as [|br' brs'].
  - exact (ConvSuccess (sq (existT _ [] All3_nil))).
  - discriminate econtexts.
  - discriminate econtexts.
  - destruct ctors as [|cdecl ctors].
    { exfalso. destruct hleft as [hleft]. depelim hleft. }
    pose proof (ehead := f_equal
      (fun l => match l with [] => br.(bcontext) | x :: _ => x end) econtexts).
    pose proof (etail := f_equal
      (fun l => match l with [] => @nil _ | _ :: r => r end) econtexts).
    cbn in ehead, etail.
    pose proof (hdecl := map_squash fst (all2i_head_squash hleft).1).
    pose proof (hjudge := map_squash snd (all2i_head_squash hleft).1).
    pose proof (hbody := (branch_body_typing hjudge).1).
    pose proof (hsort := (branch_body_typing hjudge).2.1).
    pose proof (hcontext := (branch_body_typing hjudge).2.2).
    destruct (compare n cdecl ctors br brs br' covered hbody
      (branch_body_moved_frame wfΣ eframe ehead hdecl cache hL hR returns
        hcontext (branch_context_wf hjudge) hsort
        (branch_body_typing (all2i_head_squash hright).1).1)
      hsort) as [bodies|e no].
    2: { refine (ConvError e _). intro converted.
      destruct (branch_comparisons_cons_inverse converted).1 as [[ty head]].
      exact (no (branch_body_conversion_inverse wfΣ hjudge (sq head))). }
    destruct (isconv_supported_branches support compare (S n) ctors brs brs' etail
      (all2i_head_squash hleft).2 (all2i_head_squash hright).2
      (support.(branch_walk_tail) n cdecl ctors br brs covered)) as [rest|e no];
      [|exact (ConvError e (fun converted =>
          no (branch_comparisons_cons_inverse converted).2))].
    refine (ConvSuccess _).
    destruct (branch_comparison wfΣ ehead bodies hcontext) as [c].
    destruct rest as [[typs r]].
    exact (sq (existT _ (_ :: typs) (All3_cons c r))).
Defined.

Definition isconv_branches (compare : branch_comparator) (n : nat)
    (ctors : list constructor_body) (brs brs' : list (branch term))
    (econtexts : map bcontext brs' = map bcontext brs)
    (hleft : ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
        left_motive) n ctors brs ∥)
    (hright : ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
        right_motive) n ctors brs' ∥) :
    conversion_result (∥ ∑ typs, All3 (cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥).
Proof.
  exact (isconv_supported_branches unrestricted_branch_support
    (fun k cd cs br bs br' _ ha hb hB =>
      compare _ br.(bbody) br'.(bbody) _ p.(psort) ha hb hB)
    n ctors brs brs' econtexts hleft hright I).
Defined.
End CaseBranches.

(** ** The branches of a match whose predicates differ in their PARAMETERS

    The same lockstep walk, with the right body moved TWICE: the two branch
    contexts are convertible, which carries its typing, and the two branch
    types are convertible, which retypes it. The second relation is the one
    injectivity gives, so the return is left free. *)
Section CaseBranchesParams.
Context (Γ : context) (ci : case_info) (md : mutual_inductive_body)
  (id : one_inductive_body) (p p' : predicate term) (c c' : term)
  (brs0 brs0' : list (branch term)) (A : term)
  (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)) (esorts : compare_sort Σ Conv p.(psort) p'.(psort))
  (ht : ∥ typing Σ Γ (tCase ci p c brs0) A ∥)
  (hu : ∥ typing Σ Γ (tCase ci p' c' brs0') A ∥)
  (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))) ∥)
  (returns : ∥ cumulSpec0 typing Σ
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
      p.(preturn) p'.(preturn) (tSort p.(psort)) ∥).

Fixpoint isconv_supported_branches_params (support : branch_walk_support)
    (compare : supported_branch_comparator Γ ci md id p support) (n : nat)
    (ctors : list constructor_body) (brs brs' : list (branch term))
    (econtexts : #|brs'| = #|brs|)
    (hleft : ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p))
        n ctors brs ∥)
    (hright : ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p'))
        n ctors brs' ∥)
    (covered : support.(branch_walk_covered) n ctors brs)
    {struct brs} :
    conversion_result (∥ ∑ typs, All3 (cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥).
Proof.
  destruct brs as [|br brs]; destruct brs' as [|br' brs'].
  - exact (ConvSuccess (sq (existT _ [] All3_nil))).
  - discriminate econtexts.
  - discriminate econtexts.
  - destruct ctors as [|cdecl ctors].
    { exfalso. destruct hleft as [hleft]. depelim hleft. }
    pose proof (etail := f_equal Nat.pred econtexts).
    cbn in etail.
    pose proof (hdecl := map_squash fst (all2i_head_squash hleft).1).
    pose proof (hjudge := map_squash snd (all2i_head_squash hleft).1).
    pose proof (hbody := (branch_body_typing hjudge).1).
    pose proof (hsort := (branch_body_typing hjudge).2.1).
    pose proof (hcontext := (branch_body_typing hjudge).2.2).
    destruct (compare n cdecl ctors br brs br' covered hbody
      (branch_body_moved_dep wfΣ hInj hHeads hNorm einst esorts hdecl ht hu indices returns
        hjudge (all2i_head_squash hright).1
        (branch_body_typing (all2i_head_squash hright).1).1)
      hsort) as [bodies|e no].
    2: { refine (ConvError e _). intro converted.
      destruct (branch_comparisons_cons_inverse converted).1 as [[ty head]].
      exact (no (branch_body_conversion_inverse wfΣ hjudge (sq head))). }
    destruct (isconv_supported_branches_params support compare (S n) ctors brs brs' etail
      (all2i_head_squash hleft).2 (all2i_head_squash hright).2
      (support.(branch_walk_tail) n cdecl ctors br brs covered)) as [rest|e no];
      [|exact (ConvError e (fun converted =>
          no (branch_comparisons_cons_inverse converted).2))].
    refine (ConvSuccess _).
    destruct (branch_comparison_alpha bodies hcontext
      (branch_body_typing (all2i_head_squash hright).1).2.2) as [cmp].
    destruct rest as [[typs r]].
    exact (sq (existT _ (_ :: typs) (All3_cons cmp r))).
Defined.

Definition isconv_branches_params (compare : branch_comparator Γ) (n : nat)
    (ctors : list constructor_body) (brs brs' : list (branch term))
    (econtexts : #|brs'| = #|brs|)
    (hleft : ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p))
        n ctors brs ∥)
    (hright : ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p'))
        n ctors brs' ∥) :
    conversion_result (∥ ∑ typs, All3 (cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥).
Proof.
  exact (isconv_supported_branches_params unrestricted_branch_support
    (fun k cd cs br bs br' _ ha hb hB =>
      compare _ br.(bbody) br'.(bbody) _ p.(psort) ha hb hB)
    n ctors brs brs' econtexts hleft hright I).
Defined.
End CaseBranchesParams.

Definition typed_view_comparator : Type :=
  forall Γ t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
    ∥ typing Σ Γ A (tSort s) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).

(** An undecided attempt is distinct from a certified rejection. *)
Definition typed_view_attempt : Type :=
  forall Γ t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
    ∥ typing Σ Γ A (tSort s) ∥ ->
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)).

Definition complete_view_attempt (compare : typed_view_comparator) : typed_view_attempt :=
  fun Γ t u A s ht hu hAs => Some (compare Γ t u A s ht hu hAs).

(** A neutral head is compared without eta, even when its common type is a
    product or a record. Its provenance remains the parent's neutral premise. *)
Inductive comparison_request_kind := CompareValue | CompareNeutral.

Record view_problem : Type := {
  problem_context : context;
  problem_left : term;
  problem_right : term;
  problem_type : term;
  problem_sort : sort;
  problem_kind : comparison_request_kind;
  problem_left_typed : ∥ typing Σ problem_context problem_left problem_type ∥;
  problem_right_typed : ∥ typing Σ problem_context problem_right problem_type ∥;
  problem_type_sorted : ∥ typing Σ problem_context problem_type (tSort problem_sort) ∥
}.

Definition view_problem_result (p : view_problem) : Type :=
  conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv
    p.(problem_left) p.(problem_right) p.(problem_type) ∥).

(** A neutral comparison may disprove head agreement without disproving
    conversion at a function or record type. Its parent consumes that stronger
    structural information at the positive result type of an eliminator. *)
Definition neutral_comparison_result Γ t u A : Type :=
  (∥ cumulSpec0 typing Σ Γ Conv t u A ∥) +
  (conversion_error * (∥ declarative_neutral_agree Σ Γ t u ∥ -> False)).

Inductive retained_view_result (p : view_problem) : Type :=
| RetainedDecision : view_problem_result p -> retained_view_result p
| RetainedHeadMismatch : p.(problem_kind) = CompareNeutral -> conversion_error ->
    (∥ declarative_neutral_agree Σ p.(problem_context) p.(problem_left) p.(problem_right) ∥ -> False) ->
    retained_view_result p.
Arguments RetainedDecision {p} _.
Arguments RetainedHeadMismatch {p} _ _ _.

Definition retained_value_decision p (value : p.(problem_kind) = CompareValue)
    (result : retained_view_result p) : view_problem_result p.
Proof.
  destruct result as [result|neutral error no]; [exact result|].
  rewrite value in neutral. discriminate neutral.
Defined.

(** Keep the right source's own type and context after transporting its typing
    into the common comparison context. Recursive bounds use this provenance. *)
Record view_problem_origin (p : view_problem) : Type := {
  origin_context : context;
  origin_type : term;
  origin_sort : sort;
  origin_right_typed : ∥ typing Σ origin_context p.(problem_right) origin_type ∥;
  origin_type_sorted : ∥ typing Σ origin_context origin_type (tSort origin_sort) ∥;
  origin_contexts : ∥ EC.ctx_moves (Σ := Σ) p.(problem_context) origin_context ∥;
  origin_sorts : relevance_of_sort p.(problem_sort) = relevance_of_sort origin_sort
}.
Global Arguments origin_context {p} _.
Global Arguments origin_type {p} _.
Global Arguments origin_sort {p} _.
Global Arguments origin_right_typed {p} _.
Global Arguments origin_type_sorted {p} _.
Global Arguments origin_contexts {p} _.
Global Arguments origin_sorts {p} _.

(** The request and its origin type the same right term; a lift can raise a
    type, so the two types need not share a sort, and the origin records only
    that their sorts agree in relevance (TO_REVIEW note 32). *)
Lemma origin_sorts_eqb {s s'} : normal_sort_eqb Σ s s' = true -> compare_sort Σ Conv s s'.
Proof. intro h. exact (proj1 (normal_sort_eqb_spec _ _ _) h). Qed.
Lemma origin_sorts_compare {s s'} : compare_sort Σ Conv s s' -> relevance_of_sort s = relevance_of_sort s'.
Proof. intro h. exact (PCUICConversionBoundary.compare_sort_relevance h). Qed.
Lemma origin_sorts_refl (s : sort) : relevance_of_sort s = relevance_of_sort s.
Proof. reflexivity. Qed.
Lemma origin_sorts_super {s s'} : compare_sort Σ Conv s s' ->
  relevance_of_sort (Sort.super s) = relevance_of_sort (Sort.super s').
Proof. intro h. apply origin_sorts_compare. exact (PCUICConversionBoundary.compare_sort_super' h). Qed.
Lemma origin_sorts_product {s1 s1' s2 s2'} : compare_sort Σ Conv s1 s1' -> compare_sort Σ Conv s2 s2' ->
  relevance_of_sort (Sort.sort_of_product s1 s2) = relevance_of_sort (Sort.sort_of_product s1' s2').
Proof. intros h1 h2. apply origin_sorts_compare. exact (PCUICConversionBoundary.compare_sort_product' h1 h2). Qed.
Lemma origin_sorts_instances {u u'} (instances : cmp_universe_instance (compare_universe Σ Conv) u u') s :
  relevance_of_sort (subst_instance_sort u s) = relevance_of_sort (subst_instance_sort u' s).
Proof. apply origin_sorts_compare. apply (PCUICUnivSubstitutionConv.compare_sort_substu _ Conv). exact instances. Qed.
Lemma recursive_frames_sorts {d d' ds ds'} :
  recursive_frames_agree (d :: ds) (d' :: ds') = true -> normal_sort_eqb Σ d.(dsort) d'.(dsort) = true.
Proof. cbn. rewrite !andb_true_iff. intros [[[_ _] sorts] _]. exact sorts. Qed.

Definition view_problem_own_origin (p : view_problem) : view_problem_origin p.
Proof.
 refine {| origin_context := p.(problem_context); origin_type := p.(problem_type);
   origin_sort := p.(problem_sort); origin_right_typed := p.(problem_right_typed);
   origin_type_sorted := p.(problem_type_sorted); origin_contexts := _;
   origin_sorts := origin_sorts_refl _ |}.
 pose proof (typing_context p.(problem_right_typed)) as [context].
 exact (sq (EC.ctx_moves_refl context)).
Defined.

Definition origin_problem {p} (origin : view_problem_origin p) : view_problem :=
 {| problem_context := origin.(origin_context); problem_left := p.(problem_right);
    problem_right := p.(problem_right); problem_type := origin.(origin_type);
    problem_sort := origin.(origin_sort); problem_kind := p.(problem_kind);
    problem_left_typed := origin.(origin_right_typed);
    problem_right_typed := origin.(origin_right_typed);
    problem_type_sorted := origin.(origin_type_sorted) |}.

Lemma chain_of_conversion {Γ A B s} :
  cumulSpec0 typing Σ Γ Conv A B (tSort s) -> Chain Σ Γ A B.
Proof. intro h. exact (chain_cons (existT _ s h) (chain_nil _ _ _)). Qed.

(** Extending both contexts of a request and its origin by assumptions whose
    types are related by a chain (TO_REVIEW note 37). *)
Lemma origin_contexts_vass Γ Δ na na' sa sa' dom dom'
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (wfl : ∥ wf_local Σ (Γ ,, vass na sa dom) ∥) (wfr : ∥ wf_local Σ (Δ ,, vass na' sa' dom') ∥)
    (domains : ∥ Chain Σ Γ dom dom' ∥) :
  ∥ EC.ctx_moves (Σ := Σ) (Γ ,, vass na sa dom) (Δ ,, vass na' sa' dom') ∥.
Proof.
 destruct wfΣ as [w], contexts as [related], wfl as [wfl], wfr as [wfr], domains as [domains].
 exact (sq (EC.ctx_moves_vass_chain w related wfl wfr domains)).
Qed.

Definition application_request_component Γ na sa sb dom cod f arg (q : view_problem) : Prop :=
  (q.(problem_kind), q.(problem_context), q.(problem_left)) = (CompareNeutral, Γ, f)
  \/ (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
      (CompareValue, Γ, dom, tSort sa)
  \/ (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
      (CompareValue, Γ ,, vass na sa dom, cod, tSort sb)
  \/ (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort)) =
      (CompareValue, Γ, arg, dom, sa).

(** Both drivers build the same typed component requests. Only the callback
    justifying recursion, and the treatment of a refuted component, differ. *)
Definition application_origin_component Δ na sa sb dom cod f arg
    (q : view_problem) (origin : view_problem_origin q) : Prop :=
  (q.(problem_kind), origin.(origin_context), q.(problem_right)) = (CompareNeutral, Δ, f)
  \/ (q.(problem_kind), origin.(origin_context), q.(problem_right), origin.(origin_type)) =
      (CompareValue, Δ, dom, tSort sa)
  \/ (q.(problem_kind), origin.(origin_context), q.(problem_right), origin.(origin_type)) =
      (CompareValue, Δ ,, vass na sa dom, cod, tSort sb)
  \/ (q.(problem_kind), origin.(origin_context), q.(problem_right), origin.(origin_type), origin.(origin_sort)) =
      (CompareValue, Δ, arg, dom, sa).

Definition compare_application_components_with_origins
    {Γ na sa sb dom cod f a na' sa' sb' dom' cod' f' a' T}
    (hl : ∥ typing Σ Γ (tApp na sa sb dom cod f a) T ∥)
    (hr : ∥ typing Σ Γ (tApp na' sa' sb' dom' cod' f' a') T ∥)
    {Δ R} (own : ∥ typing Σ Δ (tApp na' sa' sb' dom' cod' f' a') R ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (compare : forall q (origin : view_problem_origin q),
      application_request_component Γ na sa sb dom cod f a q ->
      application_origin_component Δ na' sa' sb' dom' cod' f' a' q origin -> view_problem_result q)
    (domain_failure : conversion_error ->
      (∥ cumulSpec0 typing Σ Γ Conv dom dom' (tSort sa) ∥ -> False) ->
      conversion_result (∥ cumulSpec0 typing Σ Γ Conv
        (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T ∥))
    (codomain_failure : conversion_error ->
      (∥ cumulSpec0 typing Σ (Γ ,, vass na sa dom) Conv cod cod' (tSort sb) ∥ -> False) ->
      conversion_result (∥ cumulSpec0 typing Σ Γ Conv
        (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T ∥))
    (head_failure : conversion_error ->
      (∥ cumulSpec0 typing Σ Γ Conv f f' (tProd na sa sb dom cod) ∥ -> False) ->
      conversion_result (∥ cumulSpec0 typing Σ Γ Conv
        (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T ∥))
    (argument_failure : conversion_error ->
      (∥ cumulSpec0 typing Σ Γ Conv a a' dom ∥ -> False) ->
      conversion_result (∥ cumulSpec0 typing Σ Γ Conv
        (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T ∥)) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv
      (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T ∥).
Proof.
  pose (qD := {| problem_context := Γ; problem_left := dom; problem_right := dom';
    problem_type := tSort sa; problem_sort := Sort.super sa; problem_kind := CompareValue;
    problem_left_typed := app_domain wfΣ hl;
    problem_right_typed := app_right_domain wfΣ hr sortsA wsA;
    problem_type_sorted := sort_of_sort_typing (typing_context hl) wsA |}).
  pose (oD := @Build_view_problem_origin qD
    (Δ)
    (tSort sa')
    (Sort.super sa')
    (app_domain wfΣ own)
    (sort_of_sort_typing (typing_context (app_domain wfΣ own)) wsA')
    (contexts) (origin_sorts_super sortsA)).
  destruct (compare qD oD ltac:(right; left; reflexivity) ltac:(right; left; reflexivity)) as [domains|e no]; [|exact (domain_failure e no)].
  pose (qC := {| problem_context := Γ ,, vass na sa dom;
    problem_left := cod; problem_right := cod';
    problem_type := tSort sb; problem_sort := Sort.super sb; problem_kind := CompareValue;
    problem_left_typed := app_codomain wfΣ hl;
    problem_right_typed := app_right_codomain wfΣ hr (app_binder wfΣ hl) annots
      sortsA sortsB wsB domains;
    problem_type_sorted := sort_of_sort_typing (typing_context (app_codomain wfΣ hl)) wsB |}).
  pose (oC := @Build_view_problem_origin qC
    (Δ ,, vass na' sa' dom')
    (tSort sb')
    (Sort.super sb')
    (app_codomain wfΣ own)
    (sort_of_sort_typing (typing_context (app_codomain wfΣ own)) wsB')
    (origin_contexts_vass Γ Δ na na' sa sa' dom dom' contexts (typing_context (app_codomain wfΣ hl)) (typing_context (app_codomain wfΣ own)) (map_squash chain_of_conversion domains)) (origin_sorts_super sortsB)).
  destruct (compare qC oC ltac:(right; right; left; reflexivity) ltac:(right; right; left; reflexivity)) as [codomains|e no]; [|exact (codomain_failure e no)].
  pose (qH := {| problem_context := Γ; problem_left := f; problem_right := f';
    problem_type := tProd na sa sb dom cod;
    problem_sort := Sort.sort_of_product sa sb; problem_kind := CompareNeutral;
    problem_left_typed := app_head wfΣ hl;
    problem_right_typed := app_right_head wfΣ hr (app_binder wfΣ hl) (app_codomain wfΣ hl)
      annots sortsA wsA' sortsB wsB' domains codomains;
    problem_type_sorted := app_product_sorting wfΣ hl |}).
  pose (oH := @Build_view_problem_origin qH
    (Δ)
    (tProd na' sa' sb' dom' cod')
    (Sort.sort_of_product sa' sb')
    (app_head wfΣ own)
    (app_product_sorting wfΣ own)
    (contexts) (origin_sorts_product sortsA sortsB)).
  destruct (compare qH oH ltac:(left; reflexivity) ltac:(left; reflexivity)) as [heads|e no]; [|exact (head_failure e no)].
  pose (qA := {| problem_context := Γ; problem_left := a; problem_right := a';
    problem_type := dom; problem_sort := sa; problem_kind := CompareValue;
    problem_left_typed := app_argument wfΣ hl;
    problem_right_typed := app_right_argument wfΣ hr (app_domain wfΣ hl) domains;
    problem_type_sorted := app_domain wfΣ hl |}).
  pose (oA := @Build_view_problem_origin qA
    (Δ)
    (dom')
    (sa')
    (app_argument wfΣ own)
    (app_domain wfΣ own)
    (contexts) (origin_sorts_compare sortsA)).
  destruct (compare qA oA ltac:(right; right; right; reflexivity) ltac:(right; right; right; reflexivity)) as [arguments|e no];
    [|exact (argument_failure e no)].
  exact (ConvSuccess (app_conversion wfΣ hl annots sortsA wsA' sortsB wsB'
    domains codomains heads arguments)).
Defined.

Definition compare_application_components
    {Γ na sa sb dom cod f a na' sa' sb' dom' cod' f' a' T}
    (hl : ∥ typing Σ Γ (tApp na sa sb dom cod f a) T ∥)
    (hr : ∥ typing Σ Γ (tApp na' sa' sb' dom' cod' f' a') T ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (compare : forall q, application_request_component Γ na sa sb dom cod f a q ->
      view_problem_result q)
    (domain_failure : conversion_error ->
      (∥ cumulSpec0 typing Σ Γ Conv dom dom' (tSort sa) ∥ -> False) ->
      conversion_result (∥ cumulSpec0 typing Σ Γ Conv
        (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T ∥))
    (codomain_failure : conversion_error ->
      (∥ cumulSpec0 typing Σ (Γ ,, vass na sa dom) Conv cod cod' (tSort sb) ∥ -> False) ->
      conversion_result (∥ cumulSpec0 typing Σ Γ Conv
        (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T ∥))
    (head_failure : conversion_error ->
      (∥ cumulSpec0 typing Σ Γ Conv f f' (tProd na sa sb dom cod) ∥ -> False) ->
      conversion_result (∥ cumulSpec0 typing Σ Γ Conv
        (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T ∥))
    (argument_failure : conversion_error ->
      (∥ cumulSpec0 typing Σ Γ Conv a a' dom ∥ -> False) ->
      conversion_result (∥ cumulSpec0 typing Σ Γ Conv
        (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T ∥)) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv
      (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T ∥).
Proof.
  assert (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Γ ∥).
  { pose proof (typing_context hr) as [context]. exact (sq (EC.ctx_moves_refl context)). }
  exact (compare_application_components_with_origins hl hr hr contexts
    annots sortsA wsA wsA' sortsB wsB wsB'
    (fun q origin component _ => compare q component)
    domain_failure codomain_failure head_failure argument_failure).
Defined.

Definition product_request_component Γ na sa sb dom cod (q : view_problem) : Prop :=
  (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
    (CompareValue, Γ, dom, tSort sa) \/
  (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
    (CompareValue, Γ ,, vass na sa dom, cod, tSort sb).

Definition product_origin_component Δ na sa sb dom cod
    (q : view_problem) (origin : view_problem_origin q) : Prop :=
  (q.(problem_kind), origin.(origin_context), q.(problem_right), origin.(origin_type)) =
    (CompareValue, Δ, dom, tSort sa) \/
  (q.(problem_kind), origin.(origin_context), q.(problem_right), origin.(origin_type)) =
    (CompareValue, Δ ,, vass na sa dom, cod, tSort sb).
Lemma product_origin_component_intrinsic Δ na sa sb dom cod q origin :
  product_origin_component Δ na sa sb dom cod q origin ->
  product_request_component Δ na sa sb dom cod (origin_problem origin).
Proof. exact (fun h => h). Qed.
Definition compare_product_components_with_origins
    {Γ na sa sb dom cod na' sa' sb' dom' cod' T}
    (hl : ∥ typing Σ Γ (tProd na sa sb dom cod) T ∥)
    (hr : ∥ typing Σ Γ (tProd na' sa' sb' dom' cod') T ∥)
    {Δ R} (own : ∥ typing Σ Δ (tProd na' sa' sb' dom' cod') R ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (compare : forall q (origin : view_problem_origin q),
      product_request_component Γ na sa sb dom cod q ->
      product_origin_component Δ na' sa' sb' dom' cod' q origin -> view_problem_result q) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv
      (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') T ∥).
Proof.
  pose (qD := {| problem_context := Γ; problem_left := dom; problem_right := dom';
    problem_type := tSort sa; problem_sort := Sort.super sa; problem_kind := CompareValue;
    problem_left_typed := prod_domain wfΣ hl;
    problem_right_typed := prod_right_domain wfΣ hr sortsA wsA;
    problem_type_sorted := sort_of_sort_typing (typing_context hl) wsA |}).
  pose (oD := @Build_view_problem_origin qD Δ (tSort sa') (Sort.super sa')
    (prod_domain wfΣ own) (sort_of_sort_typing (typing_context (prod_domain wfΣ own)) wsA') contexts (origin_sorts_super sortsA)).
  destruct (compare qD oD ltac:(left; reflexivity) ltac:(left; reflexivity)) as [domains|e no].
  2: { refine (ConvError (original_error (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') e) _).
       intro converted. exact (no (prod_domains_conversion_inverse hl hr sortsA converted)). }
  pose (qC := {| problem_context := Γ ,, vass na sa dom;
    problem_left := cod; problem_right := cod';
    problem_type := tSort sb; problem_sort := Sort.super sb; problem_kind := CompareValue;
    problem_left_typed := prod_codomain wfΣ hl;
    problem_right_typed := prod_right_codomain wfΣ hr (prod_binder wfΣ hl)
      annots sortsA sortsB wsB domains;
    problem_type_sorted := sort_of_sort_typing (typing_context (prod_codomain wfΣ hl)) wsB |}).
  pose (oC := @Build_view_problem_origin qC (Δ ,, vass na' sa' dom') (tSort sb') (Sort.super sb')
    (prod_codomain wfΣ own) (sort_of_sort_typing (typing_context (prod_codomain wfΣ own)) wsB')
    (origin_contexts_vass Γ Δ na na' sa sa' dom dom' contexts (typing_context (prod_codomain wfΣ hl)) (typing_context (prod_codomain wfΣ own)) (map_squash chain_of_conversion domains)) (origin_sorts_super sortsB)).
  destruct (compare qC oC ltac:(right; reflexivity) ltac:(right; reflexivity)) as [codomains|e no].
  2: { refine (ConvError (original_error (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') e) _).
       intro converted. exact (no (prod_codomains_conversion_inverse hl hr annots sortsA sortsB converted)). }
  exact (ConvSuccess (prod_conversion wfΣ hl annots sortsA wsA' sortsB wsB' domains codomains)).
Defined.

Definition compare_product_components
    {Γ na sa sb dom cod na' sa' sb' dom' cod' T}
    (hl : ∥ typing Σ Γ (tProd na sa sb dom cod) T ∥)
    (hr : ∥ typing Σ Γ (tProd na' sa' sb' dom' cod') T ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (compare : forall q, product_request_component Γ na sa sb dom cod q -> view_problem_result q) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv
      (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') T ∥).
Proof.
  assert (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Γ ∥).
  { pose proof (typing_context hr) as [context]. exact (sq (EC.ctx_moves_refl context)). }
  exact (compare_product_components_with_origins hl hr hr contexts
    annots sortsA wsA wsA' sortsB wsB wsB'
    (fun q origin component _ => compare q component)).
Defined.

(** Eliminator steps carry computational evidence until the full head spine
    has been rebuilt. Typing of the reduct is recovered at that outer node. *)
Definition direct_eliminator_step Γ (t : term) :
    option ({ u : term & normal_derivation Σ (nj_step Γ t u) }).
Proof.
  refine (match t as t0 return
      option ({ u : term & normal_derivation Σ (nj_step Γ t0 u) }) with
    | tCase ci p (tConstruct ind k inst args) brs => _
    | tProj p inst pars s (tConstruct ind k inst' args) => _
    | _ => None
    end).
  - destruct (eq_dec ind ci.(ci_ind)) as [family|]; [|exact None].
    destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup; [|exact None].
    destruct id.(ind_relevance) eqn:relevance; [|exact None].
    destruct (nth_error brs k) as [br|] eqn:selected; [|exact None].
    destruct (Nat.eq_dec #|args| (ci.(ci_npar) + context_assumptions br.(bcontext)))
      as [length|]; [|exact None].
    destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance p.(puinst)))
      eqn:instances; [|exact None].
    refine (Some (existT _ (iota_red ci.(ci_npar) p args br) _)).
    subst ind. eapply dn_iota; try eassumption.
    apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
  - destruct (eq_dec ind p.(proj_ind)) as [family|]; [|exact None].
    destruct k as [|k]; [|exact None].
    destruct (nth_error args (p.(proj_npars) + p.(proj_arg))) as [arg|]
      eqn:selected; [|exact None].
    destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
      eqn:instances; [|exact None].
    refine (Some (existT _ arg _)).
    subst ind. exact (dn_proj Σ Γ p inst pars s args inst' arg selected instances).
Defined.

Definition lift_eliminator_frame_step Γ (frame : shallow_frame) {t u}
    (step : normal_derivation Σ (nj_step Γ t u)) :
    option (normal_derivation Σ (nj_step Γ (plug_frame frame t) (plug_frame frame u))).
Proof.
  destruct frame as [na sa sb A B a|p inst pars s|ci p brs]; cbn.
  - exact (Some (dn_step_app Σ Γ na sa sb A B t u a step)).
  - exact (Some (dn_step_proj Σ Γ p inst pars s t u step)).
  - destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup; [|exact None].
    destruct id.(ind_relevance) eqn:relevance; [|exact None].
    refine (Some (dn_step_case Σ Γ ci p t u brs md id _ relevance step)).
    apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

(** A single recursive search visits only proper syntax subterms. Repeated
    contractions remain controlled by the certified weak-head order. *)
Definition computational_head_step_result Γ t :=
  option ({ u : term & normal_derivation Σ (nj_step Γ t u) }).

Lemma head_argument_split {A : Type} (args : list A) n a :
  nth_error args n = Some a -> args = firstn n args ++ a :: skipn (S n) args.
Proof.
  induction n in args |- *; destruct args; cbn; intro selected; try discriminate selected.
  - injection selected as same. now subst.
  - f_equal. now apply IHn.
Qed.

Definition fix_computational_step Γ t
    (later : forall u, size u < size t -> computational_head_step_result Γ u) :
    computational_head_step_result Γ t.
Proof.
  destruct (decompose_app t) as [h args] eqn:spine.
  destruct h.
  all: tryif lazymatch goal with
    | [ spine : decompose_app ?source = (tFix _ _, _) |- _ ] => idtac
    | _ => fail end then idtac else exact None.
  destruct (unfold_fix mfix idx) as [[narg fn]|] eqn:unfolding; [|exact None].
  destruct (nth_error args narg) as [a|] eqn:selected; [|exact None].
  destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Relevant) as [rel|]; [|exact None].
  assert (shape : t = mkApps (tFix mfix idx) args).
  { pose proof (mkApps_decompose_app t) as shape. now rewrite spine in shape. }
  destruct (is_constructor narg (map aa_arg args)) eqn:constructor.
  - refine (Some (existT _ (mkApps fn args) _)). rewrite shape.
    exact (dn_fix Σ Γ mfix idx args narg fn a unfolding constructor selected rel).
  - assert (smaller : size a.(aa_arg) < size t).
    { rewrite shape, size_mkApps.
      pose proof (nth_error_size (annot_size size) selected) as bound.
      unfold annot_size in bound |- *. lia. }
    destruct (later a.(aa_arg) smaller) as [[a' step]|]; [|exact None].
    pose (pre := firstn narg args). pose (suffix := skipn (S narg) args).
    refine (Some (existT _ (mkApps (tFix mfix idx)
      (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) a' :: suffix)) _)).
    rewrite shape, (head_argument_split args narg a selected).
    refine (dn_fix_arg Σ Γ mfix idx pre a suffix a' narg fn unfolding _ rel step).
    unfold pre. rewrite length_firstn.
    apply Nat.min_l. pose proof (nth_error_Some_length selected). lia.
Defined.

(** A Quot.mk spine is recognised syntactically: a constant of kind QuotMk
    applied to exactly three nodes. The view is transparent so that the
    reduct of a quotient step computes. *)
Definition quot_mk_spine_view (h : term) (margs : list app_annot) :
  option (∑ mk u' decl' m1 m2 m3,
    (lookup_constant Σ mk = Some decl') × (decl'.(cst_quot) = Some QuotMk) ×
    (h = tConst mk u') × (margs = [m1; m2; m3])).
Proof.
  destruct h.
  all: tryif lazymatch goal with
    | |- context [tConst _ _ = tConst _ _] => idtac
    | _ => fail end then idtac else exact None.
  destruct (lookup_constant Σ k) as [decl'|] eqn:lookup; [|exact None].
  destruct (cst_quot decl') as [[]|] eqn:kind; [exact None| |exact None|exact None|exact None].
  destruct margs as [|m1 [|m2 [|m3 [|m4 margs]]]]; [exact None|exact None|exact None| |exact None].
  refine (Some _). exists k, ui, decl', m1, m2, m3.
  exact (lookup, (kind, (eq_refl, eq_refl))).
Defined.

(** A quotient eliminator spine (Quot.lift with six nodes, Quot.ind with
    five) contracts when its matched argument is a Quot.mk spine (for
    Quot.lift, one whose node [a] has a relevant stored codomain) and the
    schema instance exposes the function's domain; otherwise the weak head
    search continues in the matched argument, which must be relevant. *)
Definition quot_computational_step Γ t
    (later : forall u, size u < size t -> computational_head_step_result Γ u) :
    computational_head_step_result Γ t.
Proof.
  destruct (decompose_app t) as [h args] eqn:spine.
  destruct h.
  all: tryif lazymatch goal with
    | [ spine : decompose_app ?source = (tConst _ _, _) |- _ ] => idtac
    | _ => fail end then idtac else exact None.
  destruct (lookup_constant Σ k) as [decl|] eqn:lookup; [|exact None].
  assert (declared : declared_constant Σ k decl).
  { apply declared_constant_from_gen. exact (lookup_constant_declared_gen lookup). }
  assert (shape : t = mkApps (tConst k ui) args).
  { pose proof (mkApps_decompose_app t) as shape. now rewrite spine in shape. }
  destruct (cst_quot decl) as [[]|] eqn:kind; [exact None|exact None| | |exact None].
  - destruct args as [|n1 [|n2 [|n3 [|n4 [|n5 [|n6 [|n7 args]]]]]]];
      [exact None|exact None|exact None|exact None|exact None|exact None| |exact None].
    destruct (Classes.eq_dec (relevance_of_sort n6.(aa_sdom)) Relevant) as [rel|]; [|exact None].
    assert (smaller : size n6.(aa_arg) < size t).
    { rewrite shape, size_mkApps. cbn. unfold annot_size. lia. }
    destruct (quot_mk_spine_view (decompose_app n6.(aa_arg)).1 (decompose_app n6.(aa_arg)).2)
      as [(mk & u' & decl' & m1 & m2 & m3 & lookup' & kind' & eh & em)|].
    + destruct (Bool.bool_dec (Sort.is_propositional m3.(aa_scod)) false) as [rel3|]; [|exact None].
      destruct (quot_function_domain decl.(cst_type) ui n1 n2 n3) as [D|] eqn:domain; [|exact None].
      destruct D.
      all: tryif lazymatch goal with
        | [ domain : quot_function_domain _ _ _ _ _ = Some (tProd _ _ _ _ _) |- _ ] => idtac
        | _ => fail end then idtac else exact None.
      assert (mkSpine : n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3]).
      { pose proof (mkApps_decompose_app n6.(aa_arg)) as mkSpine. rewrite eh, em in mkSpine. exact mkSpine. }
      lazymatch goal with
      | [ domain : quot_function_domain _ _ _ _ _ = Some (tProd ?na ?sA ?sB ?A ?B) |- _ ] =>
          refine (Some (existT _ (tApp na sA sB A B n4.(aa_arg) m3.(aa_arg)) _))
      end.
      rewrite shape.
      exact (dn_quot_lift Σ Γ k ui decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 _ _ _ _ _ declared kind
        (declared_constant_from_gen (lookup_constant_declared_gen lookup')) kind' mkSpine rel rel3 domain).
    + destruct (later n6.(aa_arg) smaller) as [[a' step]|]; [|exact None].
      refine (Some (existT _ (mkApps (tConst k ui)
        [n1; n2; n3; n4; n5; mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod) a']) _)).
      rewrite shape. exact (dn_quot_lift_arg Σ Γ k ui decl n1 n2 n3 n4 n5 n6 a' declared kind rel step).
  - destruct args as [|n1 [|n2 [|n3 [|n4 [|n5 [|n6 args]]]]]];
      [exact None|exact None|exact None|exact None|exact None| |exact None].
    destruct (Classes.eq_dec (relevance_of_sort n5.(aa_sdom)) Relevant) as [rel|]; [|exact None].
    assert (smaller : size n5.(aa_arg) < size t).
    { rewrite shape, size_mkApps. cbn. unfold annot_size. lia. }
    destruct (quot_mk_spine_view (decompose_app n5.(aa_arg)).1 (decompose_app n5.(aa_arg)).2)
      as [(mk & u' & decl' & m1 & m2 & m3 & lookup' & kind' & eh & em)|].
    + destruct (quot_function_domain decl.(cst_type) ui n1 n2 n3) as [D|] eqn:domain; [|exact None].
      destruct D.
      all: tryif lazymatch goal with
        | [ domain : quot_function_domain _ _ _ _ _ = Some (tProd _ _ _ _ _) |- _ ] => idtac
        | _ => fail end then idtac else exact None.
      assert (mkSpine : n5.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3]).
      { pose proof (mkApps_decompose_app n5.(aa_arg)) as mkSpine. rewrite eh, em in mkSpine. exact mkSpine. }
      destruct (principal_annotsb decl'.(cst_type)@[u'] [m1; m2; m3]) eqn:principal; [|exact None].
      lazymatch goal with
      | [ domain : quot_function_domain _ _ _ _ _ = Some (tProd ?na ?sA ?sB ?A ?B) |- _ ] =>
          refine (Some (existT _ (tApp na sA sB A B n4.(aa_arg) m3.(aa_arg)) _))
      end.
      rewrite shape.
      exact (dn_quot_ind Σ Γ k ui decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 _ _ _ _ _ declared kind
        (declared_constant_from_gen (lookup_constant_declared_gen lookup')) kind' mkSpine principal rel domain).
    + destruct (later n5.(aa_arg) smaller) as [[a' step]|]; [|exact None].
      refine (Some (existT _ (mkApps (tConst k ui)
        [n1; n2; n3; n4; mk_app_annot n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod) a']) _)).
      rewrite shape. exact (dn_quot_ind_arg Σ Γ k ui decl n1 n2 n3 n4 n5 a' declared kind rel step).
Defined.

Definition cofix_projection_step Γ p inst pars s c :
    computational_head_step_result Γ (tProj p inst pars s c).
Proof.
  destruct (decompose_app c) as [h args] eqn:spine. destruct h.
  all: tryif lazymatch goal with
    | [ spine : decompose_app ?source = (tCoFix _ _, _) |- _ ] => idtac
    | _ => fail end then idtac else exact None.
  destruct (unfold_cofix mfix idx) as [[narg fn]|] eqn:unfolding; [|exact None].
  refine (Some (existT _ (tProj p inst pars s (mkApps fn args)) _)).
  pose proof (mkApps_decompose_app c) as shape. rewrite spine in shape. cbn in shape.
  rewrite shape. exact (dn_cofix_proj Σ Γ p inst pars s mfix idx args narg fn unfolding).
Defined.

Definition recursive_computational_head_body Γ t
    (later : forall u, size u < size t -> computational_head_step_result Γ u) :
    computational_head_step_result Γ t.
Proof.
  destruct (direct_head_step Γ t) as [[u step]|].
  - exact (Some (existT _ u step.(shallow_derivation))).
  - destruct (direct_eliminator_step Γ t) as [[u step]|].
    + exact (Some (existT _ u step)).
    + destruct (fix_computational_step Γ t later) as [step|]; [exact (Some step)|].
      destruct (quot_computational_step Γ t later) as [step|]; [exact (Some step)|].
      destruct t.
      all: tryif lazymatch goal with
        | |- computational_head_step_result _ (tUp _ _ _) => idtac
        | |- computational_head_step_result _ (tApp _ _ _ _ _ _ _) => idtac
        | |- computational_head_step_result _ (tProj _ _ _ _ _) => idtac
        | |- computational_head_step_result _ (tCase _ _ _ _) => idtac
        | _ => fail end then idtac else exact None.
      * lazymatch goal with |- computational_head_step_result _ (tUp ?c ?c' ?X) =>
          destruct (normal_sort_eqb Σ c c') eqn:stuck;
          [exact (Some (existT _ X (dn_up_refl Σ Γ c c' X stuck)))|];
          assert (smaller : size X < size (tUp c c' X)) by (cbn; lia);
          destruct X end.
        all: lazymatch goal with
          | |- computational_head_step_result _ (tUp ?c ?c' (tUp ?d ?d' ?X0)) =>
              destruct (Classes.eq_dec d' c) as [same|]; [|exact None]; subst d';
              exact (Some (existT _ _ (dn_up_up Σ Γ d c c' X0 stuck)))
          | |- computational_head_step_result _ (tUp ?c ?c' (tProd ?na ?sA ?sB ?A ?B)) =>
              destruct (normal_sort_eqb Σ c (Sort.sort_of_product sA sB)) eqn:product; [|exact None];
              exact (Some (existT _ _ (dn_up_prod Σ Γ c c' na sA sB A B stuck product)))
          | |- computational_head_step_result _ (tUp ?c ?c' ?X0) =>
              destruct (later X0 smaller) as [[X' step]|]; [|exact None];
              exact (Some (existT _ _ (dn_step_up Σ Γ c c' X0 X' stuck I step)))
          end.
      * destruct (later t3 ltac:(cbn; lia)) as [[u step]|]; [|exact None].
        exact (Some (existT _ _ (dn_step_app Σ Γ na sA sB t1 t2 t3 u t4 step))).
      * match goal with
        | |- computational_head_step_result _ (tCase ?info ?pred ?scrutinee ?branches) =>
            pose (frame := ShallowCase info pred branches)
        end.
        destruct (later t ltac:(cbn; lia)) as [[u step]|]; [|exact None].
        exact (option_map (fun lifted => existT _ _ lifted)
          (lift_eliminator_frame_step Γ frame step)).
      * match goal with
        | |- computational_head_step_result _ (tProj ?pr ?inst ?pars ?sort ?scrutinee) =>
            pose (frame := ShallowProj pr inst pars sort);
            pose (observed := cofix_projection_step Γ pr inst pars sort scrutinee)
        end.
        destruct observed as [step|]; [exact (Some step)|].
        destruct (later t ltac:(cbn; lia)) as [[c' step]|]; [|exact None].
        exact (option_map (fun lifted => existT _ _ lifted)
          (lift_eliminator_frame_step Γ frame step)).
Defined.

Definition recursive_computational_head_step Γ : forall t, computational_head_step_result Γ t :=
  @Fix term (ltof term size)
    (Acc_intro_generator 1000 (well_founded_ltof term size))
    (computational_head_step_result Γ) (recursive_computational_head_body Γ).

(** The operational and typing certificates stay under squash, including
    equality transports needed to align constructor families. *)
Definition computational_head_certificate {Γ t u A}
    (step : normal_derivation Σ (nj_step Γ t u))
    (typed : ∥ typing Σ Γ t A ∥) :
    ∥ C.whred1 Σ Γ t u ∥ *
    ∥ typing Σ Γ u A * cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  split.
  - sq. exact (ComputationalCertification.computational_derivation_certification wfΣ hNorm hInj hHeads step A typed).
  - destruct wfΣ as [w], hNorm as [norm], hInj as [inj], hHeads as [quot], typed as [typed]. apply sq.
    exact (ComputationalCertification.computation_step_sound w norm inj quot step typed).
Defined.

Lemma constructor_instance_at_family Γ ind k inst args inst' indices
 (typed : typing Σ Γ (tConstruct ind k inst args) (tInd ind inst' indices)) :
 normal_form_eqb Σ (normal_instance inst) (normal_instance inst') = true.
Proof.
 destruct wfΣ as [w], hInj as [inj], hNorm as [normalizes].
 destruct (ComputationalSoundness.typing_principal typed) as [A [head [principal chain]]].
 depelim head. cbn [cstr_node_type] in principal, chain.
 destruct (annotated_typing_boundary (wfΣ := w) principal) as [r sorted].
 destruct (annotated_typing_boundary (wfΣ := w) typed) as [r' sortedTarget].
 destruct (property1_ind_injective inj _ _ _ _ _ _ _ _ _ sorted sortedTarget
   (chain_ind_collapse w normalizes inj sorted chain))
   as [md [id [declared [leftInstance [rightInstance [equal arguments]]]]]].
 apply normal_instance_eqb_spec. exact equal.
Qed.

Definition view_head_step {Γ A} (t : term) (typed : ∥ typing Σ Γ t A ∥) :
    option ({ u : term & ∥ C.whred1 Σ Γ t u ∥ *
      ∥ typing Σ Γ u A * cumulSpec0 typing Σ Γ Conv t u A ∥ }).
Proof.
  destruct (recursive_computational_head_step Γ t) as [[u step]|]; [|exact None].
  exact (Some (existT _ u (computational_head_certificate step typed))).
Defined.

Definition view_head_pair_rel Γ A (x y : term * term) : Prop :=
  typed_head_step_rel Γ A (fst x) (fst y) \/
  (fst x = fst y /\ typed_head_step_rel Γ A (snd x) (snd y)).

Lemma view_head_pair_well_founded Γ A s
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (nonproof : Sort.is_sprop s = false) :
    well_founded (view_head_pair_rel Γ A).
Proof.
  intros [t u].
  induction (typed_head_well_founded Γ A s sorted nonproof t)
    as [t earlier_left ih_left] in u |- *.
  induction (typed_head_well_founded Γ A s sorted nonproof u)
    as [u earlier_right ih_right].
  constructor. intros [t' u'] [left|[same right]].
  - exact (ih_left t' left u').
  - cbn in same. subst t'. exact (ih_right u' right).
Qed.

(** When both fields are projections of constructors, expose the right
    field before following the left field into its body. This lets the pair
    meet before an unrelated lookup in the surrounding context. *)
Definition projection_pair_right_step {Γ A} (t u : term)
    (hu : ∥ typing Σ Γ u A ∥) :=
  match t, u with
  | tProj _ _ _ _ (tConstruct _ _ _ _),
    tProj _ _ _ _ (tConstruct _ _ _ _) => view_head_step u hu
  | _, _ => None
  end.

(** Both drivers reduce heads through this loop. The retained driver gives
    projection pairs priority on the right and keeps the left reduction trace
    for certificate descent. The structural fallback ignores that trace. *)
Definition typed_head_stepper := forall Γ t A, ∥ typing Σ Γ t A ∥ ->
  option ({ u : term & ∥ C.whred1 Σ Γ t u ∥ *
    ∥ typing Σ Γ u A * cumulSpec0 typing Σ Γ Conv t u A ∥ }).

Definition ordinary_head_step : typed_head_stepper := fun Γ t A ht => @view_head_step Γ A t ht.

Fixpoint compare_head_pair_mapped
    (F : Type -> Type)
    (map_result : forall P Q, (P -> Q) -> F P -> F Q)
    (pure_result : forall P, P -> F P)
    (head_step : typed_head_stepper) (right_first : bool) Γ source A s
    (compare : forall t u, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
      ∥ C.whred Σ Γ source t ∥ ->
      F (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)))
    {t u} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥)
    (trace : ∥ C.whred Σ Γ source t ∥)
    (accessible : Acc (view_head_pair_rel Γ A) (t, u)) {struct accessible} :
    F (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)).
Proof.
  destruct accessible as [later].
  destruct (eq_dec t u) as [same|different].
  - exact (pure_result _ (ConvSuccess (reflexivity_conversion ht same))).
  - destruct (if right_first then projection_pair_right_step t u hu else None) as [[u' [step judgement]]|].
    + pose (hu' := map_squash fst judgement).
      assert (lower : view_head_pair_rel Γ A (t, u') (t, u)).
      { right. split; [reflexivity|].
        split; [destruct step as [h]|destruct hu' as [h]];
          constructor; exact h. }
      refine (map_result _ _ _ (@compare_head_pair_mapped F map_result pure_result head_step right_first Γ source A s compare t u' ht hu' hAs trace
        (later (t, u') lower))). intros [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact yes|]. now apply cumul_Sym.
      * refine (ConvError (original_error t u e) _).
        intro converted. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact converted|exact judgement.2].
    + destruct (head_step Γ t A ht) as [[t' [step judgement]]|].
      * pose (ht' := map_squash fst judgement).
        assert (lower : view_head_pair_rel Γ A (t', u) (t, u)).
        { left. split; [destruct step as [h]|destruct ht' as [h]];
            constructor; exact h. }
        assert (trace' : ∥ C.whred Σ Γ source t' ∥).
        { sq. exact (PCUICNormalComplete.whred_trans trace
            (C.dn_red_step Σ Γ t t' t' step (C.dn_red_refl Σ Γ t'))). }
        refine (map_result _ _ _ (@compare_head_pair_mapped F map_result pure_result head_step right_first Γ source A s compare t' u ht' hu hAs trace'
          (later (t', u) lower))). intros [yes|e no].
        -- apply ConvSuccess. sq.
          eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
            |exact judgement.2|exact yes].
        -- refine (ConvError (original_error t u e) _).
          intro converted. apply no. sq.
          eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) judgement.1)
            | |exact converted]. now apply cumul_Sym.
      * destruct (head_step Γ u A hu) as [[u' [step judgement]]|].
        -- pose (hu' := map_squash fst judgement).
          assert (lower : view_head_pair_rel Γ A (t, u') (t, u)).
          { right. split; [reflexivity|].
            split; [destruct step as [h]|destruct hu' as [h]];
              constructor; exact h. }
          refine (map_result _ _ _ (@compare_head_pair_mapped F map_result pure_result head_step right_first Γ source A s compare t u' ht hu' hAs trace
            (later (t, u') lower))). intros [yes|e no].
          ++ apply ConvSuccess. sq.
             eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
               |exact yes|]. now apply cumul_Sym.
          ++ refine (ConvError (original_error t u e) _).
             intro converted. apply no. sq.
             eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
               |exact converted|exact judgement.2].
        -- exact (compare t u ht hu trace).
Defined.

Definition compare_head_pair (head_step : typed_head_stepper) (right_first : bool) Γ source A s
    (compare : forall t u, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
      ∥ C.whred Σ Γ source t ∥ ->
      conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥))
    {t u} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥)
    (trace : ∥ C.whred Σ Γ source t ∥)
    (accessible : Acc (view_head_pair_rel Γ A) (t, u)) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥) :=
  @compare_head_pair_mapped (fun P => P) (fun P Q f x => f x) (fun P x => x)
    head_step right_first Γ source A s compare t u ht hu hAs trace accessible.

Definition isconv_with_heads (compare : typed_view_comparator)
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - destruct (Sort.is_sprop s) eqn:proof_sort.
    + apply ConvSuccess. sq. apply cumul_PI; try assumption.
      exists s. split; [exact hAs|]. constructor.
      destruct s; cbn in proof_sort |- *; try discriminate; reflexivity.
    + exact (@compare_head_pair ordinary_head_step false Γ t A s
        (fun t' u' ht' hu' _ => compare Γ t' u' A s ht' hu' hAs)
        t u ht hu hAs (sq (C.dn_red_refl Σ Γ t))
        (Acc_intro_generator 1000
          (view_head_pair_well_founded Γ A s hAs proof_sort) (t, u))).
Defined.

(** The same accessibility loop also supports an incomplete comparison.
    Reaching an unsupported pair returns [None], without a normalization call. *)
Definition try_isconv_with_heads (head_step : typed_head_stepper)
    (compare : typed_view_attempt) : typed_view_attempt.
Proof.
  intros Γ t u A s ht hu hAs.
  destruct (eq_dec t u) as [same|different].
  - exact (Some (ConvSuccess (reflexivity_conversion ht same))).
  - destruct (Sort.is_sprop s) eqn:proof_sort.
    + refine (Some (ConvSuccess _)). sq. apply cumul_PI; try assumption.
      exists s. split; [exact hAs|]. constructor.
      destruct s; cbn in proof_sort |- *; try discriminate; reflexivity.
    + exact (@compare_head_pair_mapped option (fun P Q f x => option_map f x)
        (fun P x => Some x) head_step false Γ t A s
        (fun t' u' ht' hu' _ => compare Γ t' u' A s ht' hu' hAs)
        t u ht hu hAs (sq (C.dn_red_refl Σ Γ t))
        (Acc_intro_generator 1000
          (view_head_pair_well_founded Γ A s hAs proof_sort) (t, u))).
Defined.

(** The structural fallback supports views whose requests have not yet been
    connected to retained premises, such as comparisons at an unexposed type head. *)
Definition view_problem_size (p : view_problem) : nat :=
  Nat.max (size p.(problem_left)) (size p.(problem_right)).

Definition view_problem_lt (p q : view_problem) : Prop :=
  view_problem_size p < view_problem_size q.

Lemma view_problem_well_founded : well_founded view_problem_lt.
Proof. exact (well_founded_ltof _ view_problem_size). Qed.

Definition view_problem_represents (p : view_problem)
    (certificate : @comparison_certificate cf gc Σ) : Prop :=
  match p.(problem_kind) with
  | CompareValue =>
  (exists ns n nA (normal : C.deep_normal Σ p.(problem_context)
    p.(problem_left) n p.(problem_type) nA ns),
    Sort.is_sprop ns = Sort.is_sprop p.(problem_sort) /\
    certificate = pack_comparison_certificate normal)
  \/ exists S, p.(problem_type) = tSort S /\
    exists n (normal : C.deep_type Σ p.(problem_context) p.(problem_left) n S),
      certificate = pack_comparison_certificate normal
  | CompareNeutral =>
    exists n A s (normal : C.deep_neutral Σ p.(problem_context) p.(problem_left) n A s),
      certificate = pack_comparison_certificate normal
  end.

Definition view_problem_supported (p : view_problem) : Prop :=
  ∥ { certificate & view_problem_represents p certificate } ∥.

Definition view_problem_retained_lt :=
  supported_retained_request_lt view_problem_represents.

Lemma view_problem_retained_well_founded : well_founded view_problem_retained_lt.
Proof. exact (supported_retained_request_well_founded view_problem_represents). Qed.

Lemma view_problem_value_supported p :
  p.(problem_kind) = CompareValue -> view_problem_supported p.
Proof.
  intro kind.
  pose proof (problem_left_typed p) as typed.
  pose proof (problem_type_sorted p) as sorted. sq.
  destruct (@C.deep_type_normalization_in cf gc Σ hNorm
    p.(problem_context) p.(problem_left) p.(problem_type) p.(problem_sort)
    typed sorted) as [nA [n normal]].
  exists (pack_comparison_certificate normal).
  unfold view_problem_represents. rewrite kind.
  left. exists p.(problem_sort), n, nA, normal. split; reflexivity.
Qed.

Lemma view_problem_child_supported p q :
  view_problem_retained_lt q p -> view_problem_supported q.
Proof.
  intros [supported selected]. destruct supported as [[certificate represented]].
  destruct (selected certificate represented) as [residual [represented' smaller]].
  exact (sq (existT _ residual represented')).
Qed.

Fixpoint retained_neutral_head Γ (t : term) : option (∥ whne Σ Γ t ∥).
Proof.
  refine (match t as t0 return option (∥ whne Σ Γ t0 ∥) with
    | tRel n => _
    | tApp a s s0 t t0 t1 t2 => _
    | tConst k u => _
    | tCase ci pred c brs => _
    | tProj p u pars s t => _
    | _ => None
    end).
  - destruct (option_map decl_body (nth_error Γ n)) as [[body|]|] eqn:found;
      [exact None| |exact None].
    exact (Some (sq (dn_whne_rel Σ Γ n found))).
  - destruct (retained_neutral_head Γ t1) as [head|]; [|exact None].
    destruct (PCUICNormalSyntax.isFixApp t1) eqn:nonfix; [exact None|].
    destruct (quot_eliminator_headb Σ t1) eqn:plain; [exact None|].
    refine (Some _). sq. exact (dn_whne_app Σ Γ a s s0 t t0 t1 t2 head nonfix plain).
  - destruct (lookup_env Σ k) as [[decl|decl]|] eqn:found; [|exact None|exact None].
    destruct decl.(cst_body) as [body|] eqn:opaque; [exact None|].
    refine (Some _). sq. eapply dn_whne_const; [|exact opaque].
    apply declared_constant_from_gen. exact found.
  - destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:found;
      [|exact None].
    assert (declared : declared_inductive Σ ci.(ci_ind) md id).
    { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
    destruct id.(ind_relevance) eqn:relevance.
    + destruct (retained_neutral_head Γ c) as [head|]; [|exact None].
      refine (Some _). sq. eapply dn_whne_case; eassumption.
    + destruct id.(ind_ctors) as [|cd ctors] eqn:empty; [|exact None].
      destruct brs as [|br brs]; [|exact None].
      refine (Some _). sq. eapply dn_whne_case_empty; eassumption || reflexivity.
  - destruct (retained_neutral_head Γ t) as [head|]; [|exact None].
    refine (Some _). sq. now apply dn_whne_proj.
Defined.

Definition retained_neutral_head_typed {Γ A} t (typed : ∥ typing Σ Γ t A ∥) :
    option (∥ C.whne Σ Γ t ∥).
Proof.
  refine (option_map (fun head => _) (retained_neutral_head Γ t)).
  sq. exact (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads head A typed).
Defined.

Definition computational_fix_head Γ (t : term) : option (∥ whne Σ Γ t ∥).
Proof.
  destruct (decompose_app t) as [h args] eqn:spine.
  destruct h.
  all: tryif lazymatch type of spine with
    | _ = (tFix _ _, _) => idtac | _ => fail end then idtac else exact None.
  pose proof (mkApps_decompose_app t) as shape. rewrite spine in shape. cbn in shape.
  destruct (unfold_fix mfix idx) as [[narg fn]|] eqn:unfolding.
  - destruct (nth_error args narg) as [a|] eqn:argument.
    + destruct a.(aa_sdom) eqn:sort.
      * refine (Some _). rewrite shape. apply sq.
        eapply dn_whne_fix_irrel; [exact unfolding|exact argument|]. rewrite sort. reflexivity.
      * destruct (retained_neutral_head Γ a.(aa_arg)) as [neutral|]; [|exact None].
        refine (Some _). rewrite shape. destruct neutral as [neutral]. apply sq.
        eapply dn_whne_fix_stuck; [exact unfolding| |exact neutral].
        rewrite nth_error_map, argument. reflexivity.
      * destruct (retained_neutral_head Γ a.(aa_arg)) as [neutral|]; [|exact None].
        refine (Some _). rewrite shape. destruct neutral as [neutral]. apply sq.
        eapply dn_whne_fix_stuck; [exact unfolding| |exact neutral].
        rewrite nth_error_map, argument. reflexivity.
    + refine (Some _). rewrite shape. apply sq.
      eapply dn_whne_fix_short; [exact unfolding|]. rewrite nth_error_map, argument. reflexivity.
  - destruct args as [|a args]; [|exact None].
    refine (Some _). rewrite shape. cbn. apply sq. now apply dn_whne_fix_undef.
Defined.

Definition retained_fix_head_typed {Γ A} t (typed : ∥ typing Σ Γ t A ∥) :
    option (∥ C.whne Σ Γ t ∥).
Proof.
  refine (option_map (fun head => _) (computational_fix_head Γ t)).
  sq. exact (ComputationalCertification.computational_derivation_certification wfΣ hNorm hInj hHeads head A typed).
Defined.

Definition retained_cofix_head Γ t : option (∥ C.whnf Σ Γ t ∥).
Proof.
  destruct (decompose_app t) as [h args] eqn:spine. destruct h.
  all: tryif lazymatch type of spine with
    | _ = (tCoFix _ _, _) => idtac | _ => fail end then idtac else exact None.
  refine (Some _). pose proof (mkApps_decompose_app t) as shape.
  rewrite spine in shape. cbn in shape. rewrite shape. apply sq. apply C.dn_whnf_cofix_app.
Defined.

Definition retained_whnf_head {A} Γ (t : term) (typed : ∥ typing Σ Γ t A ∥) : option (∥ C.whnf Σ Γ t ∥).
Proof.
  destruct (retained_cofix_head Γ t) as [cofix_head|]; [exact (Some cofix_head)|].
  destruct (retained_fix_head_typed t typed) as [fix_head|].
  - refine (Some _). destruct fix_head as [fix_head]. apply sq. now apply C.dn_whnf_ne.
  - destruct (retained_neutral_head_typed t typed) as [neutral|].
    + refine (Some _). sq. now apply C.dn_whnf_ne.
    + exact (match t as t0 return option (∥ C.whnf Σ Γ t0 ∥) with
    | tSort s => Some (sq (C.dn_whnf_sort Σ Γ s))
    | tProd a s s0 t1 t2 => Some (sq (C.dn_whnf_prod Σ Γ a s s0 t1 t2))
    | tLambda a s s0 t1 t2 t3 => Some (sq (C.dn_whnf_lambda Σ Γ a s s0 t1 t2 t3))
    | tInd i u l => Some (sq (C.dn_whnf_ind Σ Γ i u l))
    | tConstruct i n u l => Some (sq (C.dn_whnf_construct Σ Γ i n u l))
    | tCoFix m n => Some (sq (C.dn_whnf_cofix Σ Γ m n))
    | tPrim p => Some (sq (C.dn_whnf_prim Σ Γ p))
    | _ => None end).
Defined.

Definition retained_args_covered (p : view_problem) Γ args tel : Prop :=
  forall certificate, view_problem_represents p certificate ->
    exists n (walk : C.deep_args Σ Γ args tel n),
      comparison_certificate_lt (pack_comparison_certificate walk) certificate.

Lemma retained_args_head p Γ na sd B a args tel
    (covered : retained_args_covered p Γ (a :: args) (vass na sd B :: tel))
    (supported : view_problem_supported p)
    (q : view_problem)
    (shape : (q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort), q.(problem_kind))
      = (Γ, a, B, sd, CompareValue)) : view_problem_retained_lt q p.
Proof.
  split; [exact supported|]. intros certificate represented.
  destruct (covered certificate represented) as [n [walk lower]].
  unfold C.deep_args in walk. depelim walk.
  exists (pack_comparison_certificate walk2). split.
  - destruct q as [Γ' a' b' B' sd' kind' ha hb hB]. cbn in shape. noconf shape.
    left. exists sd, na', nA, walk2. split; reflexivity.
  - unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [|exact lower].
    apply comparison_certificate_child_smaller.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto.
Qed.

Lemma retained_args_ass_tail p Γ na sd B a args tel :
  retained_args_covered p Γ (a :: args) (vass na sd B :: tel) ->
  retained_args_covered p Γ args (subst_telescope [a] 0 tel).
Proof.
  intros covered certificate represented.
  destruct (covered certificate represented) as [n [walk lower]].
  unfold C.deep_args in walk. depelim walk.
  exists nargs, walk3.
  unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [|exact lower].
  apply comparison_certificate_child_smaller.
  unfold comparison_certificate_child.
  cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
  cbn [List.In]. auto.
Qed.

Lemma retained_args_def_tail p Γ na sd B b args tel :
  retained_args_covered p Γ args (vdef na sd b B :: tel) ->
  retained_args_covered p Γ args (subst_telescope [b] 0 tel).
Proof.
  intros covered certificate represented.
  destruct (covered certificate represented) as [n [walk lower]].
  unfold C.deep_args in walk. depelim walk.
  eexists. exists walk.
  unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [|exact lower].
  apply comparison_certificate_child_smaller.
  unfold comparison_certificate_child.
  cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
  cbn [List.In]. auto.
Qed.

(** A primitive value's type is a constant or a constant application, never
    an inductive or a product; these refute primitive whnf nodes typed at
    such shapes. *)
Ltac refute_prim_type_node :=
  exfalso; match goal with
  | H : _ = prim_type _ _ |- _ =>
    rewrite ?prim_type_equation_1 in H; rewrite ?prim_type_equation_2 in H;
    rewrite ?prim_type_equation_3 in H; rewrite ?prim_type_equation_4 in H;
    cbn zeta in H; discriminate H
  | H : prim_type _ _ = _ |- _ =>
    rewrite ?prim_type_equation_1 in H; rewrite ?prim_type_equation_2 in H;
    rewrite ?prim_type_equation_3 in H; rewrite ?prim_type_equation_4 in H;
    cbn zeta in H; discriminate H
  end.

Lemma retained_record_whnf_fields Γ t ind md id cd inst params s n nA
    (declared : declared_constructor Σ (ind, 0) md id cd)
    (record : eta_record id = true)
    (normal : C.deep_normal_whnf Σ Γ t n (tInd ind inst params) nA s) :
  exists nf (fields : C.deep_args Σ Γ
    (params ++ record_projections ind md id inst params t)
    (List.rev (cstr_telescope ind md cd inst)) nf),
    comparison_certificate_child (pack_comparison_certificate fields)
      (pack_comparison_certificate normal).
Proof.
  destruct wfΣ as [wellformed].
  pose proof declared as declared_gen.
  unshelve eapply declared_constructor_to_gen in declared_gen; tea.
  unfold C.deep_normal_whnf in normal. depelim normal.
  all: try refute_prim_type_node.
  - pose proof d as dg.
    unshelve eapply declared_constructor_to_gen in dg; tea.
    destruct (declared_inductive_inj (proj1 declared_gen) (proj1 dg)) as [-> ->]. congruence.
  - pose proof d as dg.
    unshelve eapply declared_constructor_to_gen in dg; tea.
    destruct (declared_constructor_inj declared_gen dg) as [-> [-> ->]].
    exists nargs, normal2. apply record_eta_comparison_child.
  - pose proof d as dg.
    unshelve eapply declared_inductive_to_gen in dg; tea.
    destruct (declared_inductive_inj (proj1 declared_gen) dg) as [-> ->]. congruence.
  - exfalso.
    match goal with
    | forbidden : forall i u args mdecl idecl, _ |- _ =>
      specialize (forbidden ind inst params md id eq_refl
        (declared_inductive_from_gen (proj1 declared_gen)))
    end.
    congruence.
Qed.

Lemma retained_record_fields Γ t t' ind md id cd inst params s n nA
    (declared : declared_constructor Σ (ind, 0) md id cd)
    (record : eta_record id = true)
    (normal : C.deep_normal Σ Γ t n (tInd ind inst params) nA s)
    (nonproof : Sort.is_sprop s = false)
    (reduction : ∥ C.whred Σ Γ t t' ∥) (head : ∥ C.whnf Σ Γ t' ∥) :
  exists nf (fields : C.deep_args Σ Γ
    (params ++ record_projections ind md id inst params t')
    (List.rev (cstr_telescope ind md cd inst)) nf),
    comparison_certificate_lt (pack_comparison_certificate fields)
      (pack_comparison_certificate normal).
Proof.
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  pose proof hNorm as normalizes. destruct normalizes as [normalizes].
  pose proof hInj as injective. destruct injective as [injective].
  destruct reduction as [reduction]. destruct head as [head].
  unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
  depelim normal1.
  pose proof (red_from_value_former Γ
    (tInd ind inst params) A' eq_refl normal1_1) as same_type. subst A'.
  depelim normal2.
  assert (same_head : t'0 = t').
  { exact (PCUICNormalComplete.whnf_reduct_unique wellformed normalizes injective
      normal2_1 normal2_2 reduction head). }
  subst t'0.
  destruct (retained_record_whnf_fields _ _ _ _ _ _ _ _ _ _ _
    declared record normal3) as [nf [fields selected]].
  exists nf, fields.
  unfold comparison_certificate_lt. eapply Nat.lt_trans.
  - exact (comparison_certificate_child_smaller _ _ selected).
  - apply comparison_certificate_child_smaller.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto.
Qed.

(** A type already in weak-head normal form does not reduce, so a certificate
    taken at it is a certificate at the SAME type. A value former is one such
    type. A neutral type is the other, and that is the one a comparison at a
    variable headed type meets, which is why the retained inversions below ask
    for weak-head normality rather than for a value former. *)
Lemma whnf_of_value_former Γ A :
  PCUICNormalSyntax.value_former A = true -> ∥ C.whnf Σ Γ A ∥.
Proof.
  destruct A; intro value; try discriminate value; apply sq.
  all: try exact (C.dn_whnf_sort Σ Γ _).
  all: try exact (C.dn_whnf_prod Σ Γ _ _ _ _ _).
  all: try exact (C.dn_whnf_lambda Σ Γ _ _ _ _ _ _).
  all: try exact (C.dn_whnf_ind Σ Γ _ _ _).
  all: try exact (C.dn_whnf_construct Σ Γ _ _ _ _).
  all: try exact (C.dn_whnf_cofix Σ Γ _ _).
  all: try exact (C.dn_whnf_prim Σ Γ _).
Qed.

Lemma red_from_whnf_type {Γ A A'} (w : wf Σ)
    (normalizes : TypingCertificates.DeepNormalizationIn Σ)
    (injective : Property1 Σ) (stable : C.whnf Σ Γ A)
    (red : C.whred Σ Γ A A') : A' = A.
Proof.
  depelim red; [reflexivity|]. exfalso.
  eapply (deep_whnf_nostep w normalizes injective stable). eassumption.
Qed.

Lemma retained_value_head Γ t t' A s n nA
    (normal : C.deep_normal Σ Γ t n A nA s)
    (nonproof : Sort.is_sprop s = false)
    (type_value : ∥ C.whnf Σ Γ A ∥)
    (reduction : ∥ C.whred Σ Γ t t' ∥) (head : ∥ C.whnf Σ Γ t' ∥) :
  exists endpoint : C.deep_normal_whnf Σ Γ t' n A nA s,
    comparison_certificate_lt (pack_comparison_certificate endpoint)
      (pack_comparison_certificate normal).
Proof.
  sq. unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
  depelim normal1.
  pose proof (red_from_whnf_type wfΣ hNorm hInj type_value normal1_1) as same_type. subst A'.
  depelim normal2.
  assert (same_head : t'0 = t').
  { exact (PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
      normal2_1 normal2_2 reduction head). }
  subst t'0. exists normal3.
  apply comparison_certificate_child_smaller.
  unfold comparison_certificate_child.
  cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
  cbn [List.In]. auto.
Qed.

Lemma retained_ind_args Γ t ind inst args md id S s n nA
    (declared : declared_inductive Σ ind md id)
    (normal : C.deep_normal Σ Γ t n (tSort S) nA s)
    (nonproof : Sort.is_sprop s = false)
    (reduction : ∥ C.whred Σ Γ t (tInd ind inst args) ∥) :
  exists nf (walk : C.deep_args Σ Γ args (List.rev (ind_telescope md id inst)) nf),
    comparison_certificate_lt (pack_comparison_certificate walk)
      (pack_comparison_certificate normal).
Proof.
  destruct (retained_value_head Γ t (tInd ind inst args) (tSort S) s n nA
    normal nonproof ltac:(apply whnf_of_value_former; reflexivity) reduction (sq (C.dn_whnf_ind Σ Γ ind inst args)))
    as [endpoint below].
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  pose proof declared as declared_gen.
  unshelve eapply declared_inductive_to_gen in declared_gen; tea.
  unfold C.deep_normal_whnf in endpoint. depelim endpoint.
  - pose proof d as dg. unshelve eapply declared_inductive_to_gen in dg; tea.
    destruct (declared_inductive_inj declared_gen dg) as [-> ->].
    exists nargs, endpoint2.
    unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [|exact below].
    apply comparison_certificate_child_smaller.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto.
  - exfalso.
    match goal with
    | neutral : C.certified_derivation Σ (C.nj_neutral Γ (tInd _ _ _) _ _ _) |- _ =>
      pose proof (PCUICNormalComplete.neutral_not_value_former wellformed _ _ _ _ _ neutral) as invalid
    end.
    discriminate invalid.
Qed.

Lemma retained_type_head Γ t t' S n (normal : C.deep_type Σ Γ t n S)
    (reduction : ∥ C.whred Σ Γ t t' ∥) (head : ∥ C.whnf Σ Γ t' ∥) :
  exists endpoint : C.deep_type_whnf Σ Γ t' n S,
    comparison_certificate_lt (pack_comparison_certificate endpoint)
      (pack_comparison_certificate normal).
Proof.
  sq. unfold C.deep_type in normal. depelim normal. depelim normal1.
  assert (same_head : A' = t').
  { exact (PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
      normal1_1 normal1_2 reduction head). }
  subst A'. exists normal2.
  apply comparison_certificate_child_smaller.
  unfold comparison_certificate_child.
  cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
  cbn [List.In]. auto.
Qed.

Lemma retained_type_ind_args Γ t ind inst args md id S n
    (declared : declared_inductive Σ ind md id)
    (normal : C.deep_type Σ Γ t n S)
    (reduction : ∥ C.whred Σ Γ t (tInd ind inst args) ∥) :
  exists nf (walk : C.deep_args Σ Γ args (List.rev (ind_telescope md id inst)) nf),
    comparison_certificate_lt (pack_comparison_certificate walk)
      (pack_comparison_certificate normal).
Proof.
  destruct (retained_type_head Γ t (tInd ind inst args) S n normal reduction
    (sq (C.dn_whnf_ind Σ Γ ind inst args))) as [endpoint below].
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  pose proof declared as declared_gen.
  unshelve eapply declared_inductive_to_gen in declared_gen; tea.
  unfold C.deep_type_whnf in endpoint. depelim endpoint.
  - pose proof d as dg. unshelve eapply declared_inductive_to_gen in dg; tea.
    destruct (declared_inductive_inj declared_gen dg) as [-> ->].
    exists nargs, endpoint.
    unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [|exact below].
    apply comparison_certificate_child_smaller.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto.
  - exfalso.
    match goal with
    | neutral : C.certified_derivation Σ (C.nj_whne Γ (tInd _ _ _)) |- _ =>
      pose proof (PCUICNormalComplete.whne_not_value_former _ _ neutral) as invalid
    end.
    discriminate invalid.
Qed.

Lemma retained_normal_product_types Γ t na sa sb dom cod S s n nT
    (normal : C.deep_normal Σ Γ t n (tSort S) nT s)
    (nonproof : Sort.is_sprop s = false)
    (reduction : ∥ C.whred Σ Γ t (tProd na sa sb dom cod) ∥) :
  exists nD nC (domain : C.deep_type Σ Γ dom nD sa)
    (codomain : C.deep_type Σ (Γ ,, vass na sa dom) cod nC sb),
    comparison_certificate_lt (pack_comparison_certificate domain)
      (pack_comparison_certificate normal) /\
    comparison_certificate_lt (pack_comparison_certificate codomain)
      (pack_comparison_certificate normal).
Proof.
  destruct (retained_value_head Γ t (tProd na sa sb dom cod) (tSort S) s n nT
    normal nonproof ltac:(apply whnf_of_value_former; reflexivity) reduction (sq (C.dn_whnf_prod Σ Γ na sa sb dom cod)))
    as [endpoint below].
  unfold C.deep_normal_whnf in endpoint. depelim endpoint.
  - do 2 eexists. exists endpoint2, endpoint3. split.
    all: unfold comparison_certificate_lt in *.
    all: eapply Nat.lt_trans; [|exact below].
    all: apply comparison_certificate_child_smaller.
    all: unfold comparison_certificate_child.
    all: cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    all: cbn [List.In]; auto.
  - exfalso.
    pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
    match goal with
    | neutral : C.certified_derivation Σ (C.nj_neutral Γ (tProd _ _ _ _ _) _ _ _) |- _ =>
      pose proof (PCUICNormalComplete.neutral_not_value_former wellformed _ _ _ _ _ neutral) as invalid
    end.
    discriminate invalid.
Qed.

Lemma retained_type_product_types Γ t na sa sb dom cod S n
    (normal : C.deep_type Σ Γ t n S)
    (reduction : ∥ C.whred Σ Γ t (tProd na sa sb dom cod) ∥) :
  exists nD nC (domain : C.deep_type Σ Γ dom nD sa)
    (codomain : C.deep_type Σ (Γ ,, vass na sa dom) cod nC sb),
    comparison_certificate_lt (pack_comparison_certificate domain)
      (pack_comparison_certificate normal) /\
    comparison_certificate_lt (pack_comparison_certificate codomain)
      (pack_comparison_certificate normal).
Proof.
  destruct (retained_type_head Γ t (tProd na sa sb dom cod) S n normal reduction
    (sq (C.dn_whnf_prod Σ Γ na sa sb dom cod))) as [endpoint below].
  unfold C.deep_type_whnf in endpoint. depelim endpoint.
  - do 2 eexists. exists endpoint1, endpoint2. split.
    all: unfold comparison_certificate_lt in *.
    all: eapply Nat.lt_trans; [|exact below].
    all: apply comparison_certificate_child_smaller.
    all: unfold comparison_certificate_child.
    all: cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    all: cbn [List.In]; auto.
  - exfalso.
    match goal with
    | neutral : C.certified_derivation Σ (C.nj_whne Γ (tProd _ _ _ _ _)) |- _ =>
      pose proof (PCUICNormalComplete.whne_not_value_former _ _ neutral) as invalid
    end.
    discriminate invalid.
Qed.

Lemma retained_product_components (p : view_problem) na sa sb dom cod S
    (value_kind : p.(problem_kind) = CompareValue)
    (type_eq : p.(problem_type) = tSort S)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left)
      (tProd na sa sb dom cod) ∥) :
  forall certificate, view_problem_represents p certificate ->
    exists nD nC (domain : C.deep_type Σ p.(problem_context) dom nD sa)
      (codomain : C.deep_type Σ (p.(problem_context) ,, vass na sa dom) cod nC sb),
      comparison_certificate_lt (pack_comparison_certificate domain) certificate /\
      comparison_certificate_lt (pack_comparison_certificate codomain) certificate.
Proof.
  destruct p as [Γ t u A s kind ht hu hAs]. cbn in *. subst kind. subst A.
  intros certificate represented.
  destruct represented as [[ns [n [nT [normal [relevance ->]]]]]|[S' [type_eq' [n [normal ->]]]]].
  - exact (retained_normal_product_types _ _ _ _ _ _ _ _ _ _ _ normal (eq_trans relevance nonproof) trace).
  - cbn in type_eq'. noconf type_eq'.
    exact (retained_type_product_types _ _ _ _ _ _ _ _ _ normal trace).
Qed.

Lemma retained_product_component_lower (p : view_problem) na sa sb dom cod S
    (value_kind : p.(problem_kind) = CompareValue)
    (type_eq : p.(problem_type) = tSort S)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) (tProd na sa sb dom cod) ∥)
    (supported : view_problem_supported p) q
    (component : product_request_component p.(problem_context) na sa sb dom cod q) :
    view_problem_retained_lt q p.
Proof.
  split; [exact supported|]. intros certificate represented.
  destruct (retained_product_components p na sa sb dom cod S value_kind type_eq
    nonproof trace certificate represented) as [nD [nC [domain [codomain [smallerD smallerC]]]]].
  destruct q as [qΓ qt qu qA qs qkind qht qhu qhAs].
  destruct component as [shape|shape]; cbn in shape; noconf shape.
  - exists (pack_comparison_certificate domain). split; [|exact smallerD].
    right. exists sa. split; [reflexivity|]. exists nD, domain. reflexivity.
  - exists (pack_comparison_certificate codomain). split; [|exact smallerC].
    right. exists sb. split; [reflexivity|]. exists nC, codomain. reflexivity.
Qed.

(** The core of a stuck lift in weak-head normal form is a strict request
    below any certificate of the lift: the lift node is dropped. *)
Lemma retained_lift_core_lower (p : view_problem) s s' X S
    (value_kind : p.(problem_kind) = CompareValue)
    (type_eq : p.(problem_type) = tSort S)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (head : ∥ C.whnf Σ p.(problem_context) p.(problem_left) ∥)
    (left_shape : p.(problem_left) = tUp s s' X)
    (supported : view_problem_supported p) q
    (qcontext : q.(problem_context) = p.(problem_context))
    (qleft : q.(problem_left) = X) (qtype : q.(problem_type) = tSort s)
    (qkind : q.(problem_kind) = CompareValue) :
    view_problem_retained_lt q p.
Proof.
  split; [exact supported|]. intros certificate represented.
  destruct wfΣ as [w], hNorm as [norm], hInj as [inj].
  destruct q as [qΓ qt qu qA qs qkind' qht qhu qhAs]. cbn in qcontext, qleft, qtype, qkind. subst.
  destruct p as [Γ t u A sp kind ht hu hAs]. cbn in *. subst kind A t. destruct head as [head].
  destruct represented as [[ns [n [nT [normal [relevance ->]]]]]|[S' [type_eq' [n [normal ->]]]]].
  - destruct (EC.deep_normal_up_core w norm inj _ _ _ _ _ _ _ _ normal
      (eq_trans relevance nonproof) head) as [n0 [core smaller]].
    exists (pack_comparison_certificate core). split; [|exact smaller].
    right. exists s. split; [reflexivity|]. exists n0, core. reflexivity.
  - cbn in type_eq'. noconf type_eq'.
    destruct (EC.deep_type_up_core w norm inj _ _ _ _ _ _ normal head) as [n0 [core smaller]].
    exists (pack_comparison_certificate core). split; [|exact smaller].
    right. exists s. split; [reflexivity|]. exists n0, core. reflexivity.
Qed.

Definition neutral_application_requests j (normal : C.certified_derivation Σ j) : Prop :=
  match j with
  | C.nj_neutral Γ (tApp na sa sb dom cod f arg) _ _ _ =>
      PCUICNormalSyntax.isFixApp f = false -> forall q,
      application_request_component Γ na sa sb dom cod f arg q ->
      exists child, view_problem_represents q child /\
        comparison_certificate_lt child (pack_comparison_certificate normal)
  | _ => True
  end.

Lemma retained_fix_application_requests Γ mfix idx args certificate :
  match mkApps (tFix mfix idx) args with
  | tApp na sa sb dom cod f arg =>
      PCUICNormalSyntax.isFixApp f = false -> forall q,
      application_request_component Γ na sa sb dom cod f arg q ->
      exists child, view_problem_represents q child /\
        comparison_certificate_lt child certificate
  | _ => True
  end.
Proof.
  destruct (mkApps (tFix mfix idx) args) eqn:shape; try exact I.
  intro nonfix. exfalso. unfold PCUICNormalSyntax.isFixApp in nonfix.
  pose proof (f_equal head shape) as heads. rewrite head_mkApps in heads.
  pose proof (head_tapp (mk_app_annot na sA sB t1 t2 t4) t3) as app_head.
  change (head (tApp na sA sB t1 t2 t3 t4) = head t3) in app_head.
  rewrite app_head in heads.
  cbn in heads.
  rewrite <- heads in nonfix. discriminate nonfix.
Qed.

Lemma retained_neutral_application_requests j (normal : C.certified_derivation Σ j) :
  neutral_application_requests j normal.
Proof.
  induction normal; cbn [neutral_application_requests] in *; try exact I.
  - intros nonfix q component.
    destruct q as [qΓ qleft qright qtype qsort qkind qht qhu qhType].
    unfold application_request_component in component. cbn in component.
    destruct component as [shape|[shape|[shape|shape]]]; noconf shape.
    + exists (pack_comparison_certificate normal2). split.
      * exists nf, (tProd na' sA' sB' A' B'), S, normal2. reflexivity.
      * apply comparison_certificate_child_smaller.
        unfold comparison_certificate_child.
        cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
        cbn [List.In]. auto 10.
    + exists (pack_comparison_certificate normal3). split.
      * right. exists sA. split; [reflexivity|]. exists nA, normal3. reflexivity.
      * apply comparison_certificate_child_smaller.
        unfold comparison_certificate_child.
        cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
        cbn [List.In]. auto 10.
    + exists (pack_comparison_certificate normal4). split.
      * right. exists sB. split; [reflexivity|]. exists nB, normal4. reflexivity.
      * apply comparison_certificate_child_smaller.
        unfold comparison_certificate_child.
        cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
        cbn [List.In]. auto 10.
    + exists (pack_comparison_certificate normal5). split.
      * left. exists sA, narg, nA, normal5. split; reflexivity.
      * apply comparison_certificate_child_smaller.
        unfold comparison_certificate_child.
        cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
        cbn [List.In]. auto 10.
  - apply retained_fix_application_requests.
  - destruct t; cbn [neutral_application_requests] in *; try exact I.
    intros nonfix q component.
    destruct (IHnormal1 nonfix q component) as [child [represented smaller]].
    exists child. split; [exact represented|].
    unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
    apply comparison_certificate_child_smaller.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto 10.
Qed.

(** The codomain of a neutral application has a type certificate strictly
    below the application's neutral certificate (TO_REVIEW 1.12, note 32). *)
Definition neutral_codomain_requests j (normal : C.certified_derivation Σ j) : Prop :=
  match j with
  | C.nj_neutral Γ t _ _ _ => forall na sa sb dom cod f arg,
      t = tApp na sa sb dom cod f arg ->
      PCUICNormalSyntax.isFixApp f = false ->
      exists nB (c : C.deep_type Σ (Γ ,, vass na sa dom) cod nB sb),
        comparison_certificate_lt (pack_comparison_certificate c) (pack_comparison_certificate normal)
  | _ => True
  end.

Lemma retained_neutral_codomain_requests j (normal : C.certified_derivation Σ j) :
  neutral_codomain_requests j normal.
Proof.
  induction normal; cbn [neutral_codomain_requests] in *; try exact I.
  all: intros na0 sa0 sb0 dom0 cod0 f0 arg0 shape nonfix; try discriminate shape.
  - injection shape as <- <- <- <- <- <- <-. exists nB, normal4.
    apply comparison_certificate_child_smaller.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto 10.
  - exfalso. unfold PCUICNormalSyntax.isFixApp in nonfix.
    pose proof (f_equal head shape) as heads. rewrite head_mkApps in heads.
    pose proof (head_tapp (mk_app_annot na0 sa0 sb0 dom0 cod0 arg0) f0) as app_head.
    change (head (tApp na0 sa0 sb0 dom0 cod0 f0 arg0) = head f0) in app_head.
    rewrite app_head in heads. cbn in heads.
    rewrite <- heads in nonfix. discriminate nonfix.
  - destruct (IHnormal1 na0 sa0 sb0 dom0 cod0 f0 arg0 shape nonfix) as [nB' [c smaller]].
    exists nB', c. unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
    apply comparison_certificate_child_smaller.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto 10.
Qed.

(** The domain of a neutral application likewise has a type certificate
    strictly below the application's neutral certificate (TO_REVIEW note 37). *)
Definition neutral_domain_requests j (normal : C.certified_derivation Σ j) : Prop :=
  match j with
  | C.nj_neutral Γ t _ _ _ => forall na sa sb dom cod f arg,
      t = tApp na sa sb dom cod f arg ->
      PCUICNormalSyntax.isFixApp f = false ->
      exists nA (c : C.deep_type Σ Γ dom nA sa),
        comparison_certificate_lt (pack_comparison_certificate c) (pack_comparison_certificate normal)
  | _ => True
  end.

Lemma retained_neutral_domain_requests j (normal : C.certified_derivation Σ j) :
  neutral_domain_requests j normal.
Proof.
  induction normal; cbn [neutral_domain_requests] in *; try exact I.
  all: intros na0 sa0 sb0 dom0 cod0 f0 arg0 shape nonfix; try discriminate shape.
  - injection shape as <- <- <- <- <- <- <-. exists nA, normal3.
    apply comparison_certificate_child_smaller.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto 10.
  - exfalso. unfold PCUICNormalSyntax.isFixApp in nonfix.
    pose proof (f_equal head shape) as heads. rewrite head_mkApps in heads.
    pose proof (head_tapp (mk_app_annot na0 sa0 sb0 dom0 cod0 arg0) f0) as app_head.
    change (head (tApp na0 sa0 sb0 dom0 cod0 f0 arg0) = head f0) in app_head.
    rewrite app_head in heads. cbn in heads.
    rewrite <- heads in nonfix. discriminate nonfix.
  - destruct (IHnormal1 na0 sa0 sb0 dom0 cod0 f0 arg0 shape nonfix) as [nA' [c smaller]].
    exists nA', c. unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
    apply comparison_certificate_child_smaller.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto 10.
Qed.


Definition projection_certificate_requests Γ p inst params (ps : sort) c certificate : Prop :=
  (forall md id cd pd, declared_projection Σ p md id cd pd ->
    exists n (walk : C.deep_args Σ Γ params (List.rev (subst_instance inst (ind_params md : context))) n),
      comparison_certificate_lt (pack_comparison_certificate walk) certificate) /\
  (forall q, (q.(problem_kind), q.(problem_context), q.(problem_left)) = (CompareNeutral, Γ, c) ->
    exists child, view_problem_represents q child /\ comparison_certificate_lt child certificate).

Definition neutral_projection_requests j (normal : C.certified_derivation Σ j) : Prop :=
  match j with
  | C.nj_neutral Γ (tProj p inst params ps c) _ _ _ =>
      projection_certificate_requests Γ p inst params ps c (pack_comparison_certificate normal)
  | _ => True
  end.

Lemma retained_fix_projection_requests Γ mfix idx args certificate :
  match mkApps (tFix mfix idx) args with
  | tProj p inst params ps c => projection_certificate_requests Γ p inst params ps c certificate
  | _ => True
  end.
Proof.
  destruct (mkApps (tFix mfix idx) args) eqn:shape; try exact I.
  exfalso. pose proof (f_equal head shape) as heads.
  rewrite head_mkApps in heads. cbn in heads. discriminate heads.
Qed.

Lemma retained_neutral_projection_requests j (normal : C.certified_derivation Σ j) :
  neutral_projection_requests j normal.
Proof.
  induction normal; cbn [neutral_projection_requests] in *; try exact I.
  - split.
    + intros md id cd pd declared.
      pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
      pose proof declared as declared_gen.
      pose proof d as actual_gen.
      unshelve eapply declared_projection_to_gen in declared_gen; tea.
      unshelve eapply declared_projection_to_gen in actual_gen; tea.
      destruct (declared_projection_inj declared_gen actual_gen) as [<- [<- [<- <-]]].
      exists nparams, normal3.
      apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 10.
    + intros q shape. destruct q as [qΓ qleft qright qtype qsort qkind qht qhu qhType].
      cbn in shape. noconf shape.
      exists (pack_comparison_certificate normal4). split.
      * exists nc, _, src, normal4. reflexivity.
      * apply comparison_certificate_child_smaller.
        unfold comparison_certificate_child.
        cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
        cbn [List.In]. auto 10.
  - apply retained_fix_projection_requests.
  - destruct t; cbn [neutral_projection_requests] in *; try exact I.
    destruct IHnormal1 as [parameters scrutinee]. split.
    + intros md id cd pd declared. destruct (parameters md id cd pd declared) as [nP [walk smaller]].
      exists nP, walk.
      unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
      apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
    + intros q shape. destruct (scrutinee q shape) as [child [represented smaller]].
      exists child. split; [exact represented|].
      unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
      apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
Qed.

Lemma retained_normal_represents (q : view_problem) Γ t A ns n nA
    (shape : (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
      (CompareValue, Γ, t, A))
    (normal : C.deep_normal Σ Γ t n A nA ns) :
  view_problem_represents q (pack_comparison_certificate normal).
Proof.
  destruct q as [qΓ qt qu qA qs qkind qht qhu qhAs]. cbn in shape. noconf shape.
  left. exists ns, n, nA, normal. split; [|reflexivity].
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  pose proof hNorm as normalizes. destruct normalizes as [normalizes].
  pose proof hInj as injective. destruct injective as [injective].
  destruct qhAs as [sorted].
  exact (PCUICNormalComplete.sort_is_prop_unique wellformed normalizes injective
    (C.normal_derivation_type_sorting Σ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ normal)) sorted).
Qed.

Lemma comparison_certificate_size_positive (certificate : @comparison_certificate cf gc Σ) :
  0 < comparison_certificate_size certificate.
Proof.
  destruct certificate as [j normal]. destruct normal.
  all: cbv beta iota zeta delta [comparison_certificate_size certified_derivation_size
    C.certified_derivation_rec projT1 projT2].
  all: apply Nat.lt_0_succ.
Qed.

Definition case_scrutinee_component Γ ci pred c id (q : view_problem) : Prop :=
  (id.(ind_relevance) = Relevant /\
    (q.(problem_kind), q.(problem_context), q.(problem_left)) = (CompareNeutral, Γ, c))
  \/ (id.(ind_relevance) = Irrelevant /\
    (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
      (CompareValue, Γ, c, tInd ci.(ci_ind) pred.(puinst) (pred.(pparams) ++ pred.(pindices)))).

Definition case_certificate_requests Γ ci pred c brs certificate : Prop :=
  forall md id, declared_inductive Σ ci.(ci_ind) md id ->
  (exists n (walk : C.deep_args Σ Γ (pred.(pparams) ++ pred.(pindices))
    (List.rev (ind_telescope md id pred.(puinst))) n),
    comparison_certificate_lt (pack_comparison_certificate walk) certificate) /\
  (exists n (ret : C.deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id pred)
    pred.(preturn) n pred.(psort)),
    comparison_certificate_lt (pack_comparison_certificate ret) certificate) /\
  (exists n (branches : C.deep_branches Σ Γ ci md id pred 0 id.(ind_ctors) brs n),
    comparison_certificate_lt (pack_comparison_certificate branches) certificate) /\
  (forall q, case_scrutinee_component Γ ci pred c id q ->
    exists child, view_problem_represents q child /\ comparison_certificate_lt child certificate).

Definition neutral_case_requests j (normal : C.certified_derivation Σ j) : Prop :=
  match j with
  | C.nj_neutral Γ (tCase ci pred c brs) _ _ _ =>
      case_certificate_requests Γ ci pred c brs (pack_comparison_certificate normal)
  | _ => True
  end.

Lemma retained_fix_case_requests Γ mfix idx args certificate :
  match mkApps (tFix mfix idx) args with
  | tCase ci pred c brs => case_certificate_requests Γ ci pred c brs certificate
  | _ => True
  end.
Proof.
  destruct (mkApps (tFix mfix idx) args) eqn:shape; try exact I.
  exfalso. pose proof (f_equal head shape) as heads.
  rewrite head_mkApps in heads. cbn in heads. discriminate heads.
Qed.

Lemma retained_case_branches_transport Γ ci md id pred k ctors ctors' brs brs'
    certificate n (walk : C.deep_branches Σ Γ ci md id pred k ctors' brs' n)
    (ctors_eq : ctors = ctors') (branches_eq : brs = brs')
    (lower : comparison_certificate_lt (pack_comparison_certificate walk) certificate) :
  exists n (branches : C.deep_branches Σ Γ ci md id pred k ctors brs n),
    comparison_certificate_lt (pack_comparison_certificate branches) certificate.
Proof. subst ctors brs. exists n, walk. exact lower. Qed.

Lemma retained_neutral_case_requests j (normal : C.certified_derivation Σ j) :
  neutral_case_requests j normal.
Proof.
  induction normal; cbn [neutral_case_requests] in *; try exact I.
  - intros md id declared.
    pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
    pose proof declared as requested. pose proof d as actual.
    unshelve eapply declared_inductive_to_gen in requested; tea.
    unshelve eapply declared_inductive_to_gen in actual; tea.
    destruct (declared_inductive_inj requested actual) as [<- <-].
    match goal with side : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct side end.
    subst ps.
    repeat split.
    + exists nparams, normal2. apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 12.
    + exists nret, normal4. apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 12.
    + exists nbs, normal5. apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 12.
    + intros q [[relevant shape]|[irrelevant shape]]; [|congruence].
      destruct q as [qΓ qt qu qA qs qkind qht qhu qhAs]. cbn in shape. noconf shape.
      exists (pack_comparison_certificate normal7). split.
      * exists nc, Tc, si, normal7. reflexivity.
      * apply comparison_certificate_child_smaller.
        unfold comparison_certificate_child.
        cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
        cbn [List.In]. auto 12.
  - intros md id declared.
    pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
    pose proof declared as requested. pose proof (C.ic_declared d) as actual.
    unshelve eapply declared_inductive_to_gen in requested; tea.
    unshelve eapply declared_inductive_to_gen in actual; tea.
    destruct (declared_inductive_inj requested actual) as [<- <-].
    match goal with side : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct side end.
    subst ps.
    repeat split.
    + exists nparams, normal3. apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 12.
    + exists nret, normal5. apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 12.
    + eapply retained_case_branches_transport with (walk := normal6).
      * exact (C.ic_one_constructor d).
      * exact (C.ic_one_branch d).
      * apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 12.
    + intros q [[relevant shape]|[irrelevant shape]].
      * pose proof (C.ic_relevance d). congruence.
      * exists (pack_comparison_certificate normal7). split.
        -- exact (retained_normal_represents q _ _ _ _ _ _ shape normal7).
        -- apply comparison_certificate_child_smaller.
           unfold comparison_certificate_child.
           cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
           cbn [List.In]. auto 12.
  - intros md id declared.
    pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
    pose proof declared as requested. pose proof d as actual.
    unshelve eapply declared_inductive_to_gen in requested; tea.
    unshelve eapply declared_inductive_to_gen in actual; tea.
    destruct (declared_inductive_inj requested actual) as [<- <-].
    match goal with side : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct side end.
    subst ps.
    repeat split.
    + exists nparams, normal1. apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 12.
    + exists nret, normal3. apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 12.
    + eapply retained_case_branches_transport with
        (walk := C.dn_branches_nil Σ Γ ci mdecl idecl p 0).
      * exact e.
      * reflexivity.
      * unfold comparison_certificate_lt.
        eapply Nat.le_lt_trans; [exact (comparison_certificate_size_positive
          (pack_comparison_certificate normal1))|].
        apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
        cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
        cbn [List.In]. auto.
    + intros q [[relevant shape]|[irrelevant shape]]; [congruence|].
      exists (pack_comparison_certificate normal4). split.
      * exact (retained_normal_represents q _ _ _ _ _ _ shape normal4).
      * apply comparison_certificate_child_smaller.
        unfold comparison_certificate_child.
        cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
        cbn [List.In]. auto 12.
  - apply retained_fix_case_requests.
  - destruct t; cbn [neutral_case_requests] in *; try exact I.
    intros md id declared.
    destruct (IHnormal1 md id declared) as [params [ret [branches scrutinee]]].
    repeat split.
    + destruct params as [rn [walk smaller]]. exists rn, walk.
      unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
      apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
    + destruct ret as [rn [ret smaller]]. exists rn, ret.
      unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
      apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
    + destruct branches as [rn [branches smaller]]. exists rn, branches.
      unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
      apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
    + intros q component. destruct (scrutinee q component) as [child [represented smaller]].
      exists child. split; [exact represented|].
      unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
      apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
Qed.

(** Branch positions follow the constructor/branch walk, retaining the original
    index and predicate when moving to the tail. *)
Inductive retained_branch_position Γ ci md id pred :
    nat -> list constructor_body -> list (branch term) -> view_problem -> Prop :=
| retained_branch_here k cd ctors br brs q :
    (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
      (CompareValue,
       Γ ,,, (case_branch_type ci.(ci_ind) md id pred br
         (PCUICNormalSyntax.case_predicate_term ci md id pred) k cd).1,
       br.(bbody), (case_branch_type ci.(ci_ind) md id pred br
         (PCUICNormalSyntax.case_predicate_term ci md id pred) k cd).2) ->
    retained_branch_position Γ ci md id pred k (cd :: ctors) (br :: brs) q
| retained_branch_there k cd ctors br brs q :
    retained_branch_position Γ ci md id pred (S k) ctors brs q ->
    retained_branch_position Γ ci md id pred k (cd :: ctors) (br :: brs) q.

Lemma retained_branch_certificate Γ ci md id pred k ctors brs q
    (position : retained_branch_position Γ ci md id pred k ctors brs q) :
  forall n (branches : C.deep_branches Σ Γ ci md id pred k ctors brs n),
    exists child, view_problem_represents q child /\
      comparison_certificate_lt child (pack_comparison_certificate branches).
Proof.
  induction position as [k cd ctors br brs q shape|k cd ctors br brs q position ih].
  - intros n branches. unfold C.deep_branches in branches. depelim branches.
    exists (pack_comparison_certificate branches3). split.
    + exact (retained_normal_represents q _ _ _ _ _ _ shape branches3).
    + apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
  - intros n branches. unfold C.deep_branches in branches. depelim branches.
    destruct (ih _ branches4) as [child [represented smaller]].
    exists child. split; [exact represented|].
    unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
    apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto.
Qed.

Definition retained_branches_covered parent Γ ci md id pred k ctors brs : Prop :=
  forall certificate, view_problem_represents parent certificate ->
    exists n (branches : C.deep_branches Σ Γ ci md id pred k ctors brs n),
      comparison_certificate_lt (pack_comparison_certificate branches) certificate.

Lemma retained_branch_lower parent Γ ci md id pred k ctors brs
    (supported : view_problem_supported parent)
    (covered : retained_branches_covered parent Γ ci md id pred k ctors brs)
    q (selected : retained_branch_position Γ ci md id pred k ctors brs q) :
  view_problem_retained_lt q parent.
Proof.
  split; [exact supported|]. intros certificate represented.
  destruct (covered certificate represented) as [n [branches smaller]].
  destruct (retained_branch_certificate _ _ _ _ _ _ _ _ _ selected n branches)
    as [child [represented' lower]].
  exists child. split; [exact represented'|].
  unfold comparison_certificate_lt in *. exact (Nat.lt_trans _ _ _ lower smaller).
Qed.

Lemma retained_branches_tail parent Γ ci md id pred k cd ctors br brs :
  retained_branches_covered parent Γ ci md id pred k (cd :: ctors) (br :: brs) ->
  retained_branches_covered parent Γ ci md id pred (S k) ctors brs.
Proof.
  intros covered certificate represented.
  destruct (covered certificate represented) as [n [branches smaller]].
  unfold C.deep_branches in branches. depelim branches. exists nbs, branches4.
  unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [|exact smaller].
  apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
  cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
  cbn [List.In]. auto.
Qed.

Definition retained_branch_support parent Γ ci md id pred : branch_walk_support :=
  {| branch_walk_covered := retained_branches_covered parent Γ ci md id pred;
     branch_walk_tail := retained_branches_tail parent Γ ci md id pred |}.

Definition retained_value_branch_compare parent Γ ci md id pred
    (later : forall q, q.(problem_kind) = CompareValue ->
      view_problem_retained_lt q parent -> view_problem_result q)
    (supported : view_problem_supported parent) :
    supported_branch_comparator Γ ci md id pred (retained_branch_support parent Γ ci md id pred).
Proof.
  intros k cd ctors br brs br' covered. cbv zeta. intros hl hr hAs.
  pose (cbty := case_branch_type ci.(ci_ind) md id pred br
    (PCUICNormalSyntax.case_predicate_term ci md id pred) k cd).
  pose (q := {| problem_context := Γ ,,, cbty.1; problem_left := br.(bbody);
    problem_right := br'.(bbody); problem_type := cbty.2; problem_sort := pred.(psort);
    problem_kind := CompareValue; problem_left_typed := hl;
    problem_right_typed := hr; problem_type_sorted := hAs |}).
  exact (later q eq_refl (retained_branch_lower parent Γ ci md id pred k (cd :: ctors) (br :: brs)
    supported covered q (retained_branch_here Γ ci md id pred k cd ctors br brs q eq_refl))).
Defined.

Definition recursive_definition_component Γ Ξ ds (q : view_problem) : Prop :=
  exists d, List.In d ds /\
    ((q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
      (CompareValue, Γ, d.(dtype), tSort d.(dsort))
    \/ (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
      (CompareValue, Γ ,,, Ξ, d.(dbody), lift0 #|Ξ| d.(dtype))).

Definition spine_annotation_component Γ a (q : view_problem) : Prop :=
  (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
    (CompareValue, Γ, a.(aa_dom), tSort a.(aa_sdom))
  \/ (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
    (CompareValue, Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom), a.(aa_cod), tSort a.(aa_scod))
  \/ (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
    (CompareValue, Γ, a.(aa_arg), a.(aa_dom)).

Definition recursive_spine_component Γ args (q : view_problem) : Prop :=
  exists a, List.In a args /\ spine_annotation_component Γ a q.

Definition recursive_definition_requests j (normal : C.certified_derivation Σ j) : Prop :=
  match j with
  | C.nj_mfix Γ Ξ ds _ => forall q, recursive_definition_component Γ Ξ ds q ->
      exists child, view_problem_represents q child /\
        comparison_certificate_lt child (pack_comparison_certificate normal)
  | _ => True
  end.

Lemma retained_recursive_definition_requests j (normal : C.certified_derivation Σ j) :
  recursive_definition_requests j normal.
Proof.
  induction normal; cbn [recursive_definition_requests] in *; try exact I.
  - intros q [d [member component]]. contradiction.
  - intros q [decl [[same|member] component]].
    + subst decl. destruct component as [shape|shape].
      * destruct q as [qΓ qt qu qA qs qkind qht qhu qhAs]. cbn in shape. noconf shape.
        exists (pack_comparison_certificate normal1). split.
        -- right. exists (dsort d). split; [reflexivity|]. exists nty, normal1. reflexivity.
        -- apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
           cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
           cbn [List.In]. auto.
      * exists (pack_comparison_certificate normal2). split.
        -- exact (retained_normal_represents q _ _ _ _ _ _ shape normal2).
        -- apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
           cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
           cbn [List.In]. auto.
    + destruct (IHnormal3 q (ex_intro _ decl (conj member component)))
        as [child [represented smaller]].
      exists child. split; [exact represented|].
      unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
      apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
Qed.

Definition recursive_spine_requests j (normal : C.certified_derivation Σ j) : Prop :=
  match j with
  | C.nj_spine Γ h T args _ T' => forall q, recursive_spine_component Γ args q ->
      exists child, view_problem_represents q child /\
        comparison_certificate_lt child (pack_comparison_certificate normal)
  | _ => True
  end.

Lemma retained_recursive_spine_requests j (normal : C.certified_derivation Σ j) :
  recursive_spine_requests j normal.
Proof.
  induction normal; cbn [recursive_spine_requests] in *; try exact I.
  - intros q [a [member component]]. contradiction.
  - intros q [annot [[same|member] component]].
    + subst annot. destruct component as [shape|[shape|shape]].
      * destruct q as [qΓ qt qu qA qs qkind qht qhu qhAs]. cbn in shape. noconf shape.
        exists (pack_comparison_certificate normal1). split.
        -- right. exists (aa_sdom a). split; [reflexivity|]. exists nA, normal1. reflexivity.
        -- apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
           cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
           cbn [List.In]. auto 10.
      * destruct q as [qΓ qt qu qA qs qkind qht qhu qhAs]. cbn in shape. noconf shape.
        exists (pack_comparison_certificate normal2). split.
        -- right. exists (aa_scod a). split; [reflexivity|]. exists nB, normal2. reflexivity.
        -- apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
           cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
           cbn [List.In]. auto 10.
      * exists (pack_comparison_certificate normal3). split.
        -- exact (retained_normal_represents q _ _ _ _ _ _ shape normal3).
        -- apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
           cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
           cbn [List.In]. auto 10.
    + destruct (IHnormal7 q (ex_intro _ annot (conj member component)))
        as [child [represented smaller]].
      exists child. split; [exact represented|].
      unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
      apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 10.
Qed.

Definition recursive_certificate_requests Γ ds args certificate : Prop :=
  (exists n (walk : C.deep_mfix Σ Γ (fix_context ds) ds n),
    comparison_certificate_lt (pack_comparison_certificate walk) certificate) /\
  (exists h T T' n (walk : C.deep_spine Σ Γ h T args n T'),
    comparison_certificate_lt (pack_comparison_certificate walk) certificate).

Lemma recursive_certificate_requests_weaken Γ ds args child parent
    (bound : comparison_certificate_size child <= comparison_certificate_size parent) :
  recursive_certificate_requests Γ ds args child ->
  recursive_certificate_requests Γ ds args parent.
Proof.
  intros [defs spine]. split.
  - destruct defs as [n [walk smaller]]. exists n, walk.
    unfold comparison_certificate_lt in *. exact (Nat.lt_le_trans _ _ _ smaller bound).
  - destruct spine as [h [T [T' [n [walk smaller]]]]]. exists h, T, T', n, walk.
    unfold comparison_certificate_lt in *. exact (Nat.lt_le_trans _ _ _ smaller bound).
Qed.

Definition neutral_fix_requests j (normal : C.certified_derivation Σ j) : Prop :=
  match j with
  | C.nj_neutral Γ t _ _ _ =>
      match decompose_app t with
      | (tFix ds idx, args) => recursive_certificate_requests Γ ds args (pack_comparison_certificate normal)
      | _ => True
      end
  | _ => True
  end.

Lemma nonfix_application_requests Γ na sa sb D B f a certificate
    (nonfix : PCUICNormalSyntax.isFixApp f = false) :
  match decompose_app (tApp na sa sb D B f a) with
  | (tFix ds idx, args) => recursive_certificate_requests Γ ds args certificate
  | _ => True
  end.
Proof.
  destruct (decompose_app (tApp na sa sb D B f a)) as [h args] eqn:spine.
  destruct h; try exact I. exfalso.
  pose proof (head_tapp (mk_app_annot na sa sb D B a) f) as heads.
  change (head (tApp na sa sb D B f a) = head f) in heads.
  unfold head at 1 in heads. rewrite spine in heads. cbn in heads.
  unfold PCUICNormalSyntax.isFixApp in nonfix. rewrite <- heads in nonfix. discriminate nonfix.
Qed.

Lemma retained_neutral_fix_requests j (normal : C.certified_derivation Σ j) :
  neutral_fix_requests j normal.
Proof.
  induction normal; cbn [neutral_fix_requests] in *; try exact I.
  - apply nonfix_application_requests. exact e.
  - rewrite decompose_app_mkApps by reflexivity. split.
    + exists nds, normal2. apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
    + exists (tFix mfix idx), (dtype decl), A, nargs, normal3.
      apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
  - unfold neutral_fix_requests in *.
    destruct (decompose_app t) as [h args] eqn:spine; destruct h; try exact I.
    eapply recursive_certificate_requests_weaken; [|exact IHnormal1].
    apply Nat.lt_le_incl. apply comparison_certificate_child_smaller.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto.
Qed.

Lemma cofix_head_not_neutral Γ t (neutral : C.whne Σ Γ t) :
  match decompose_app t with (tCoFix ds idx, args) => False | _ => True end.
Proof.
  destruct (decompose_app t) as [h args] eqn:spine. destruct h; try exact I.
  pose proof (mkApps_decompose_app t) as shape. rewrite spine in shape. cbn in shape.
  rewrite shape in neutral. exact (PCUICNormalComplete.whne_not_mkApps_cofix _ _ _ _ neutral).
Qed.

Definition cofix_value_requests j (normal : C.certified_derivation Σ j) : Prop :=
  match j with
  | C.nj_normal_whnf Γ t _ A _ _ =>
      (match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end) ->
      (forall i u params md id, A = tInd i u params ->
        declared_inductive Σ i md id -> eta_record id = false) ->
      match decompose_app t with
      | (tCoFix ds idx, args) => recursive_certificate_requests Γ ds args (pack_comparison_certificate normal)
      | _ => True
      end
  | _ => True
  end.

Lemma retained_cofix_value_requests j (normal : C.certified_derivation Σ j) :
  cofix_value_requests j normal.
Proof.
  induction normal; cbn [cofix_value_requests] in *; try exact I.
  all: try solve [intros nonfunction nonrecord; exact I].
  - intros impossible nonrecord. contradiction.
  - intros nonfunction nonrecord. exfalso.
    specialize (nonrecord ind u params mdecl idecl eq_refl (declared_constructor_inductive' d)).
    congruence.
  - intros nonfunction nonrecord. rewrite decompose_app_mkApps by reflexivity. split.
    + exists nds, normal2. apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
    + exists (tCoFix mfix idx), (dtype decl), T, nargs, normal3.
      apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
  - intros nonfunction nonrecord.
    pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
    pose proof (PCUICNormalComplete.normal_derivation_neutral_whne wellformed normal2) as neutral.
    pose proof (cofix_head_not_neutral Γ t neutral) as forbidden.
    destruct (decompose_app t) as [h args]; destruct h; try exact I. contradiction.
  - intros nonfunction. contradiction.
Qed.

Lemma retained_normal_neutral_head Γ t A s n nA
    (normal : C.deep_normal_whnf Σ Γ t n A nA s)
    (neutral : ∥ C.whne Σ Γ t ∥)
    (nonfunction : match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : forall i u args md id, A = tInd i u args ->
      declared_inductive Σ i md id -> eta_record id = false) :
  exists T S (head : C.deep_neutral Σ Γ t n T S),
    comparison_certificate_child (pack_comparison_certificate head)
      (pack_comparison_certificate normal).
Proof.
  destruct neutral as [neutral].
  unfold C.deep_normal_whnf in normal. depelim normal.
  all: try solve [pose proof (PCUICNormalComplete.whne_not_value_former _ _ neutral) as invalid;
    discriminate invalid].
  all: try solve [contradiction | exfalso; match goal with
    h : C.whne _ _ (tUp _ _ _) |- _ => exact (PCUICNormalComplete.whne_not_up _ _ _ _ h) end].
  - specialize (nonrecord ind u params mdecl idecl eq_refl
      (declared_constructor_inductive' d)). congruence.
  - exfalso.
    exact (PCUICNormalComplete.whne_not_mkApps_cofix _ _ _ _ neutral).
  - exists A', s', normal2.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto.
Qed.

Lemma retained_value_neutral_head Γ t t' A s n nA
    (normal : C.deep_normal Σ Γ t n A nA s)
    (nonproof : Sort.is_sprop s = false)
    (type_value : ∥ C.whnf Σ Γ A ∥)
    (reduction : ∥ C.whred Σ Γ t t' ∥) (neutral : ∥ C.whne Σ Γ t' ∥)
    (nonfunction : match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : forall i u args md id, A = tInd i u args ->
      declared_inductive Σ i md id -> eta_record id = false) :
  exists T S (head : C.deep_neutral Σ Γ t' n T S),
    comparison_certificate_lt (pack_comparison_certificate head)
      (pack_comparison_certificate normal).
Proof.
  assert (whnf : ∥ C.whnf Σ Γ t' ∥).
  { destruct neutral as [h]. exact (sq (C.dn_whnf_ne Σ Γ t' h)). }
  destruct (retained_value_head Γ t t' A s n nA normal nonproof type_value reduction whnf)
    as [endpoint below].
  destruct (retained_normal_neutral_head _ _ _ _ _ _ endpoint neutral nonfunction nonrecord)
    as [T [S [head selected]]].
  exists T, S, head.
  unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [|exact below].
  exact (comparison_certificate_child_smaller _ _ selected).
Qed.

Lemma retained_type_neutral_head Γ t t' S n
    (normal : C.deep_type Σ Γ t n S)
    (reduction : ∥ C.whred Σ Γ t t' ∥) (neutral : ∥ C.whne Σ Γ t' ∥) :
  exists T U (head : C.deep_neutral Σ Γ t' n T U),
    comparison_certificate_lt (pack_comparison_certificate head)
      (pack_comparison_certificate normal).
Proof.
  assert (whnf : ∥ C.whnf Σ Γ t' ∥).
  { destruct neutral as [h]. exact (sq (C.dn_whnf_ne Σ Γ t' h)). }
  destruct (retained_type_head Γ t t' S n normal reduction whnf) as [endpoint below].
  destruct neutral as [neutral]. unfold C.deep_type_whnf in endpoint. depelim endpoint.
  all: try solve [pose proof (PCUICNormalComplete.whne_not_value_former _ _ neutral) as invalid;
    discriminate invalid].
  all: try solve [exfalso; exact (PCUICNormalComplete.whne_not_up _ _ _ _ neutral)].
  exists A', S0, endpoint2.
  unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [|exact below].
  apply comparison_certificate_child_smaller.
  unfold comparison_certificate_child.
  cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
  cbn [List.In]. auto.
Qed.

Lemma retained_request_neutral_head (p : view_problem) t'
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (reduction : ∥ C.whred Σ p.(problem_context) p.(problem_left) t' ∥)
    (neutral : ∥ C.whne Σ p.(problem_context) t' ∥)
    (type_value : p.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
    (nonfunction : p.(problem_kind) = CompareValue ->
      match p.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : p.(problem_kind) = CompareValue ->
      forall i u args md id, p.(problem_type) = tInd i u args ->
      declared_inductive Σ i md id -> eta_record id = false) :
  forall certificate, view_problem_represents p certificate ->
    exists n T S (head : C.deep_neutral Σ p.(problem_context) t' n T S),
      comparison_certificate_size (pack_comparison_certificate head) <=
        comparison_certificate_size certificate.
Proof.
  destruct p as [Γ t u A s kind ht hu hAs]. cbn in *.
  intros certificate represented. destruct kind.
  - destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [normal ->]]]]].
    + destruct (retained_value_neutral_head Γ t t' A ns n nA normal (eq_trans relevance nonproof)
        (type_value eq_refl) reduction neutral (nonfunction eq_refl) (nonrecord eq_refl))
        as [T [S [head smaller]]].
      exists n, T, S, head. exact (Nat.lt_le_incl _ _ smaller).
    + cbn in type_eq. subst A.
      destruct (retained_type_neutral_head Γ t t' S n normal reduction neutral)
        as [T [U [head smaller]]].
      exists n, T, U, head. exact (Nat.lt_le_incl _ _ smaller).
  - destruct represented as [n [T [S [normal ->]]]].
    pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
    pose proof hNorm as normalizes. destruct normalizes as [normalizes].
    pose proof hInj as injective. destruct injective as [injective].
    destruct reduction as [reduction]. destruct neutral as [neutral].
    pose proof (PCUICNormalComplete.normal_derivation_neutral_whne wellformed normal) as original_head.
    assert (same : t = t').
    { exact (PCUICNormalComplete.whnf_reduct_unique wellformed normalizes injective
        (C.dn_red_refl Σ Γ t) (C.dn_whnf_ne Σ Γ t original_head)
        reduction (C.dn_whnf_ne Σ Γ t' neutral)). }
    subst t'. exists n, T, S, normal. apply Nat.le_refl.
Qed.

Lemma retained_application_components (p : view_problem) na sa sb dom cod f arg
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (reduction : ∥ C.whred Σ p.(problem_context) p.(problem_left)
      (tApp na sa sb dom cod f arg) ∥)
    (neutral : ∥ C.whne Σ p.(problem_context) (tApp na sa sb dom cod f arg) ∥)
    (nonfix : PCUICNormalSyntax.isFixApp f = false)
    (type_value : p.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
    (nonfunction : p.(problem_kind) = CompareValue ->
      match p.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : p.(problem_kind) = CompareValue ->
      forall i u args md id, p.(problem_type) = tInd i u args ->
      declared_inductive Σ i md id -> eta_record id = false)
    (supported : view_problem_supported p) q :
  application_request_component p.(problem_context) na sa sb dom cod f arg q ->
  view_problem_retained_lt q p.
Proof.
  intro component. split; [exact supported|]. intros certificate represented.
  destruct (retained_request_neutral_head p _ nonproof reduction neutral
    type_value nonfunction nonrecord certificate represented) as [n [T [S [head bound]]]].
  destruct (retained_neutral_application_requests _ head nonfix q component)
    as [child [represented' smaller]].
  exists child. split; [exact represented'|].
  unfold comparison_certificate_lt in *. exact (Nat.lt_le_trans _ _ _ smaller bound).
Qed.

Lemma retained_projection_components (parent : view_problem) p inst params ps c md id cd pd
    (declared : declared_projection Σ p md id cd pd)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (reduction : ∥ C.whred Σ parent.(problem_context) parent.(problem_left)
      (tProj p inst params ps c) ∥)
    (neutral : ∥ C.whne Σ parent.(problem_context) (tProj p inst params ps c) ∥)
    (type_value : parent.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ parent.(problem_context) parent.(problem_type) ∥)
    (nonfunction : parent.(problem_kind) = CompareValue ->
      match parent.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : parent.(problem_kind) = CompareValue ->
      forall i u args md id, parent.(problem_type) = tInd i u args ->
      declared_inductive Σ i md id -> eta_record id = false)
    (supported : view_problem_supported parent) :
  retained_args_covered parent parent.(problem_context) params
    (List.rev (subst_instance inst (ind_params md : context))) /\
  (forall q, (q.(problem_kind), q.(problem_context), q.(problem_left)) =
    (CompareNeutral, parent.(problem_context), c) -> view_problem_retained_lt q parent).
Proof.
  split.
  - intros certificate represented.
    destruct (retained_request_neutral_head parent _ nonproof reduction neutral
      type_value nonfunction nonrecord certificate represented) as [n [T [S [head bound]]]].
    destruct (retained_neutral_projection_requests _ head) as [parameters scrutinee].
    destruct (parameters md id cd pd declared) as [nP [walk smaller]].
    exists nP, walk. unfold comparison_certificate_lt in *.
    exact (Nat.lt_le_trans _ _ _ smaller bound).
  - intros q shape. split; [exact supported|]. intros certificate represented.
    destruct (retained_request_neutral_head parent _ nonproof reduction neutral
      type_value nonfunction nonrecord certificate represented) as [n [T [S [head bound]]]].
    destruct (retained_neutral_projection_requests _ head) as [parameters scrutinee].
    destruct (scrutinee q shape) as [child [represented' smaller]].
    exists child. split; [exact represented'|]. unfold comparison_certificate_lt in *.
    exact (Nat.lt_le_trans _ _ _ smaller bound).
Qed.

Lemma case_certificate_requests_weaken Γ ci pred c brs child parent
    (bound : comparison_certificate_size child <= comparison_certificate_size parent) :
  case_certificate_requests Γ ci pred c brs child ->
  case_certificate_requests Γ ci pred c brs parent.
Proof.
  intros requests md id declared.
  destruct (requests md id declared) as [params [ret [branches scrutinee]]].
  repeat split.
  - destruct params as [n [walk smaller]]. exists n, walk.
    unfold comparison_certificate_lt in *. exact (Nat.lt_le_trans _ _ _ smaller bound).
  - destruct ret as [n [ret smaller]]. exists n, ret.
    unfold comparison_certificate_lt in *. exact (Nat.lt_le_trans _ _ _ smaller bound).
  - destruct branches as [n [branches smaller]]. exists n, branches.
    unfold comparison_certificate_lt in *. exact (Nat.lt_le_trans _ _ _ smaller bound).
  - intros q shape. destruct (scrutinee q shape) as [certificate [represented smaller]].
    exists certificate. split; [exact represented|].
    unfold comparison_certificate_lt in *. exact (Nat.lt_le_trans _ _ _ smaller bound).
Qed.

Lemma retained_case_requests (parent : view_problem) ci pred c brs
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (reduction : ∥ C.whred Σ parent.(problem_context) parent.(problem_left) (tCase ci pred c brs) ∥)
    (neutral : ∥ C.whne Σ parent.(problem_context) (tCase ci pred c brs) ∥)
    (type_value : parent.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ parent.(problem_context) parent.(problem_type) ∥)
    (nonfunction : parent.(problem_kind) = CompareValue ->
      match parent.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : parent.(problem_kind) = CompareValue ->
      forall i u args md id, parent.(problem_type) = tInd i u args ->
      declared_inductive Σ i md id -> eta_record id = false) :
  forall certificate, view_problem_represents parent certificate ->
    case_certificate_requests parent.(problem_context) ci pred c brs certificate.
Proof.
  intros certificate represented.
  destruct (retained_request_neutral_head parent _ nonproof reduction neutral
    type_value nonfunction nonrecord certificate represented) as [n [T [S [head bound]]]].
  apply (case_certificate_requests_weaken _ _ _ _ _ _ _ bound).
  exact (retained_neutral_case_requests _ head).
Qed.

Lemma retained_case_components (parent : view_problem) ci pred c brs md id
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (reduction : ∥ C.whred Σ parent.(problem_context) parent.(problem_left) (tCase ci pred c brs) ∥)
    (neutral : ∥ C.whne Σ parent.(problem_context) (tCase ci pred c brs) ∥)
    (type_value : parent.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ parent.(problem_context) parent.(problem_type) ∥)
    (nonfunction : parent.(problem_kind) = CompareValue ->
      match parent.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : parent.(problem_kind) = CompareValue ->
      forall i u args md id, parent.(problem_type) = tInd i u args ->
      declared_inductive Σ i md id -> eta_record id = false)
    (supported : view_problem_supported parent) :
  retained_args_covered parent parent.(problem_context) (pred.(pparams) ++ pred.(pindices))
    (List.rev (ind_telescope md id pred.(puinst))) /\
  (forall q, (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
    (CompareValue, parent.(problem_context) ,,, case_predicate_context ci.(ci_ind) md id pred,
      pred.(preturn), tSort pred.(psort)) -> view_problem_retained_lt q parent) /\
  retained_branches_covered parent parent.(problem_context) ci md id pred 0 id.(ind_ctors) brs /\
  (forall q, case_scrutinee_component parent.(problem_context) ci pred c id q ->
    view_problem_retained_lt q parent).
Proof.
  pose (requests := retained_case_requests parent ci pred c brs nonproof reduction neutral
    type_value nonfunction nonrecord).
  refine (conj _ (conj _ (conj _ _))).
  - intros certificate represented.
    exact (proj1 (requests certificate represented md id declared)).
  - intros q shape. split; [exact supported|]. intros certificate represented.
    destruct (proj1 (proj2 (requests certificate represented md id declared)))
      as [n [ret smaller]].
    exists (pack_comparison_certificate ret). split; [|exact smaller].
    destruct q as [qΓ qt qu qA qs qkind qht qhu qhAs]. cbn in shape. noconf shape.
    right. exists pred.(psort). split; [reflexivity|]. exists n, ret. reflexivity.
  - intros certificate represented.
    exact (proj1 (proj2 (proj2 (requests certificate represented md id declared)))).
  - intros q component. split; [exact supported|]. intros certificate represented.
    exact (proj2 (proj2 (proj2 (requests certificate represented md id declared))) q component).
Qed.

Lemma type_whnf_not_cofix Γ t n s (normal : C.deep_type_whnf Σ Γ t n s) :
  match decompose_app t with (tCoFix ds idx, args) => False | _ => True end.
Proof.
  unfold C.deep_type_whnf in normal. depelim normal; try exact I.
  exact (cofix_head_not_neutral _ _ normal1).
Qed.

Definition recursive_walks_covered parent Γ ds args : Prop :=
  forall certificate, view_problem_represents parent certificate ->
    recursive_certificate_requests Γ ds args certificate.

Lemma retained_fix_walks (parent : view_problem) left ds idx args
    (spine : decompose_app left = (tFix ds idx, args))
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (trace : ∥ C.whred Σ parent.(problem_context) parent.(problem_left) left ∥)
    (neutral : ∥ C.whne Σ parent.(problem_context) left ∥)
    (type_value : parent.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ parent.(problem_context) parent.(problem_type) ∥)
    (nonfunction : parent.(problem_kind) = CompareValue ->
      match parent.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : parent.(problem_kind) = CompareValue -> forall i u params md id,
      parent.(problem_type) = tInd i u params -> declared_inductive Σ i md id -> eta_record id = false) :
  recursive_walks_covered parent parent.(problem_context) ds args.
Proof.
  intros certificate represented.
  destruct (retained_request_neutral_head parent left nonproof trace neutral
    type_value nonfunction nonrecord certificate represented) as [n [T [S [head bound]]]].
  pose proof (retained_neutral_fix_requests _ head) as requests.
  unfold neutral_fix_requests in requests. rewrite spine in requests.
  eapply recursive_certificate_requests_weaken; [exact bound|exact requests].
Qed.

Lemma retained_cofix_walks (parent : view_problem) left ds idx args
    (spine : decompose_app left = (tCoFix ds idx, args))
    (value_kind : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (trace : ∥ C.whred Σ parent.(problem_context) parent.(problem_left) left ∥)
    (type_value : ∥ C.whnf Σ parent.(problem_context) parent.(problem_type) ∥)
    (nonfunction : match parent.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : forall i u params md id, parent.(problem_type) = tInd i u params ->
      declared_inductive Σ i md id -> eta_record id = false) :
  recursive_walks_covered parent parent.(problem_context) ds args.
Proof.
  assert (head : ∥ C.whnf Σ parent.(problem_context) left ∥).
  { pose proof (mkApps_decompose_app left) as shape. rewrite spine in shape. cbn in shape.
    apply sq. rewrite shape. apply C.dn_whnf_cofix_app. }
  destruct parent as [Γ t u A s kind ht hu hAs]. cbn in *. subst kind.
  intros certificate represented.
  destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [same [n [normal ->]]]]].
  - destruct (retained_value_head Γ t left A ns n nA normal (eq_trans relevance nonproof)
      type_value trace head) as [endpoint below].
    pose proof (retained_cofix_value_requests _ endpoint nonfunction nonrecord) as requests.
    unfold cofix_value_requests in requests. rewrite spine in requests.
    eapply recursive_certificate_requests_weaken; [apply Nat.lt_le_incl; exact below|exact requests].
  - cbn in same. subst A.
    destruct (retained_type_head Γ t left S n normal trace head) as [endpoint below].
    pose proof (type_whnf_not_cofix _ _ _ _ endpoint) as impossible.
    rewrite spine in impossible. contradiction.
Qed.

Lemma retained_recursive_component_lower parent Γ ds args
    (supported : view_problem_supported parent)
    (covered : recursive_walks_covered parent Γ ds args) q :
  recursive_definition_component Γ (fix_context ds) ds q \/ recursive_spine_component Γ args q ->
  view_problem_retained_lt q parent.
Proof.
  intro component. split; [exact supported|]. intros certificate represented.
  destruct (covered certificate represented) as [defs spine].
  destruct component as [component|component].
  - destruct defs as [n [walk smaller]].
    destruct (retained_recursive_definition_requests _ walk q component) as [child [represented' lower]].
    exists child. split; [exact represented'|].
    unfold comparison_certificate_lt in *. exact (Nat.lt_trans _ _ _ lower smaller).
  - destruct spine as [h [T [T' [n [walk smaller]]]]].
    destruct (retained_recursive_spine_requests _ walk q component) as [child [represented' lower]].
    exists child. split; [exact represented'|].
    unfold comparison_certificate_lt in *. exact (Nat.lt_trans _ _ _ lower smaller).
Qed.

Definition recursive_codomain_requests j (normal : C.certified_derivation Σ j) : Prop :=
  match j with
  | C.nj_spine Γ h T args _ T' => forall a, List.In a args ->
      exists nB (cod : C.deep_type Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom)) a.(aa_cod) nB a.(aa_scod)),
        comparison_certificate_lt (pack_comparison_certificate cod) (pack_comparison_certificate normal)
  | _ => True
  end.

Lemma retained_recursive_codomain_requests j (normal : C.certified_derivation Σ j) :
  recursive_codomain_requests j normal.
Proof.
  induction normal; cbn [recursive_codomain_requests] in *; try exact I.
  - intros a member. contradiction.
  - intros annot [same|member].
    + subst annot. exists nB, normal2.
      apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 10.
    + destruct (IHnormal7 annot member) as [nB' [cod smaller]].
      exists nB', cod.
      unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
      apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 10.
Qed.

(** The codomain of an application in a recursive spine has a type
    certificate below every certificate of the request (TO_REVIEW 1.12,
    note 30). *)
Lemma retained_recursive_codomain_lower parent Γ ds args
    (covered : recursive_walks_covered parent Γ ds args) a (member : List.In a args)
    certificate (represented : view_problem_represents parent certificate) :
  exists nB (cod : C.deep_type Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom)) a.(aa_cod) nB a.(aa_scod)),
    comparison_certificate_lt (pack_comparison_certificate cod) certificate.
Proof.
  destruct (covered certificate represented) as [_ [h [T [T' [n [walk smaller]]]]]].
  destruct (retained_recursive_codomain_requests _ walk a member) as [nB [cod lower]].
  exists nB, cod. unfold comparison_certificate_lt in *. exact (Nat.lt_trans _ _ _ lower smaller).
Qed.

(** The domain of an application in a recursive spine likewise has a type
    certificate below every certificate of the request (TO_REVIEW note 37). *)
Definition recursive_domain_requests j (normal : C.certified_derivation Σ j) : Prop :=
  match j with
  | C.nj_spine Γ h T args _ T' => forall a, List.In a args ->
      exists nA (dom : C.deep_type Σ Γ a.(aa_dom) nA a.(aa_sdom)),
        comparison_certificate_lt (pack_comparison_certificate dom) (pack_comparison_certificate normal)
  | _ => True
  end.

Lemma retained_recursive_domain_requests j (normal : C.certified_derivation Σ j) :
  recursive_domain_requests j normal.
Proof.
  induction normal; cbn [recursive_domain_requests] in *; try exact I.
  - intros a member. contradiction.
  - intros annot [same|member].
    + subst annot. exists nA, normal1.
      apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 10.
    + destruct (IHnormal7 annot member) as [nA0 [dom smaller]].
      exists nA0, dom.
      unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|].
      apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto 10.
Qed.

(** The codomain of an application in a recursive spine has a type
    certificate below every certificate of the request (TO_REVIEW 1.12,
    note 30). *)
Lemma retained_recursive_domain_lower parent Γ ds args
    (covered : recursive_walks_covered parent Γ ds args) a (member : List.In a args)
    certificate (represented : view_problem_represents parent certificate) :
  exists nA (dom : C.deep_type Σ Γ a.(aa_dom) nA a.(aa_sdom)),
    comparison_certificate_lt (pack_comparison_certificate dom) certificate.
Proof.
  destruct (covered certificate represented) as [_ [h [T [T' [n [walk smaller]]]]]].
  destruct (retained_recursive_domain_requests _ walk a member) as [nA [dom lower]].
  exists nA, dom. unfold comparison_certificate_lt in *. exact (Nat.lt_trans _ _ _ lower smaller).
Qed.

Lemma retained_construct_args Γ t ind k inst args md id cd result_inst params s n nA
    (declared : declared_constructor Σ (ind, k) md id cd)
    (nonrecord : eta_record id = false)
    (normal : C.deep_normal Σ Γ t n (tInd ind result_inst params) nA s)
    (nonproof : Sort.is_sprop s = false)
    (reduction : ∥ C.whred Σ Γ t (tConstruct ind k inst args) ∥) :
  exists nf (walk : C.deep_args Σ Γ args
    (List.rev (cstr_telescope ind md cd inst)) nf),
    comparison_certificate_lt (pack_comparison_certificate walk)
      (pack_comparison_certificate normal).
Proof.
  destruct (retained_value_head Γ t (tConstruct ind k inst args)
    (tInd ind result_inst params) s n nA normal nonproof ltac:(apply whnf_of_value_former; reflexivity) reduction
    (sq (C.dn_whnf_construct Σ Γ ind k inst args))) as [endpoint below].
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  pose proof declared as declared_gen.
  unshelve eapply declared_constructor_to_gen in declared_gen; tea.
  unfold C.deep_normal_whnf in endpoint. depelim endpoint.
  - pose proof d as dg. unshelve eapply declared_constructor_to_gen in dg; tea.
    destruct (declared_constructor_inj declared_gen dg) as [-> [-> ->]].
    replace e' with (@eq_refl _ ind) in H by (apply UIP_dec; exact eq_dec).
    cbn in H. subst endpoint0.
    exists nargs, endpoint2.
    unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [|exact below].
    apply comparison_certificate_child_smaller.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto.
  - pose proof d as dg. unshelve eapply declared_constructor_to_gen in dg; tea.
    destruct (declared_inductive_inj (proj1 declared_gen) (proj1 dg)) as [-> ->].
    congruence.
  - exfalso. pose proof (f_equal head e') as invalid_head.
    rewrite head_mkApps in invalid_head. cbn in invalid_head. discriminate invalid_head.
  - exfalso.
    match goal with
    | neutral : C.certified_derivation Σ (C.nj_neutral Γ (tConstruct _ _ _ _) _ _ _) |- _ =>
      pose proof (PCUICNormalComplete.neutral_not_value_former wellformed _ _ _ _ _ neutral) as invalid
    end.
    discriminate invalid.
Qed.

(** ** Refutation without a normal form

    The view never rejected: a comparison it declined went to the deep
    comparator, which normalizes both sides and compares the two forms, and
    that is the one path the measurement still found the normalizer on. But a
    rejection's second field is a PROOF, and the assumed normalization and
    injectivity supply it without computing anything. Two constructors of the
    same nonrecord inductive with different indices normalize to
    [nfConstruct] at their own index, so the comparison of those forms is
    false on the index alone, and the equivalence between that comparison and
    declarative conversion turns a conversion into a contradiction. The
    decision is the syntactic test; the certificates stay in proof arguments
    and nothing is normalized. *)
Lemma construct_normal_form_shape Γ t ind k inst args md id cd result_inst params s n nA
    (declared : declared_constructor Σ (ind, k) md id cd)
    (nonrecord : eta_record id = false)
    (normal : C.deep_normal Σ Γ t n (tInd ind result_inst params) nA s)
    (nonproof : Sort.is_sprop s = false)
    (reduction : ∥ C.whred Σ Γ t (tConstruct ind k inst args) ∥) :
  exists nu nargs, n = nfConstruct ind k nu nargs.
Proof.
  destruct (retained_value_head Γ t (tConstruct ind k inst args)
    (tInd ind result_inst params) s n nA normal nonproof
    ltac:(apply whnf_of_value_former; reflexivity) reduction
    (sq (C.dn_whnf_construct Σ Γ ind k inst args))) as [endpoint below].
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  pose proof declared as declared_gen.
  unshelve eapply declared_constructor_to_gen in declared_gen; tea.
  unfold C.deep_normal_whnf in endpoint. depelim endpoint.
  - pose proof d as dg. unshelve eapply declared_constructor_to_gen in dg; tea.
    destruct (declared_constructor_inj declared_gen dg) as [-> [-> ->]].
    do 2 eexists. reflexivity.
  - pose proof d as dg. unshelve eapply declared_constructor_to_gen in dg; tea.
    destruct (declared_inductive_inj (proj1 declared_gen) (proj1 dg)) as [-> ->].
    congruence.
  - exfalso. pose proof (f_equal head e') as invalid_head.
    rewrite head_mkApps in invalid_head. cbn in invalid_head. discriminate invalid_head.
  - exfalso.
    match goal with
    | neutral : C.certified_derivation Σ (C.nj_neutral Γ (tConstruct _ _ _ _) _ _ _) |- _ =>
      pose proof (PCUICNormalComplete.neutral_not_value_former wellformed _ _ _ _ _ neutral) as invalid
    end.
    discriminate invalid.
Qed.

Lemma eqb_false_neq {A : Type} `{ReflectEq A} (x y : A) :
  eqb x y = false -> x <> y.
Proof.
  intro different. apply neqb. unfold is_true. rewrite different. reflexivity.
Qed.

Lemma distinct_constructors_refuted {Γ ind left_ind right_ind k k' inst inst' args args'
    md id cd cd' result_inst params s}
    (eleft : left_ind = ind) (eright : right_ind = ind)
    (declared : declared_constructor Σ (ind, k) md id cd)
    (declared' : declared_constructor Σ (ind, k') md id cd')
    (nonrecord : eta_record id = false)
    (different : k <> k')
    (nonproof : Sort.is_sprop s = false)
    (hl : ∥ typing Σ Γ (tConstruct left_ind k inst args) (tInd ind result_inst params) ∥)
    (hr : ∥ typing Σ Γ (tConstruct right_ind k' inst' args') (tInd ind result_inst params) ∥)
    (hAs : ∥ typing Σ Γ (tInd ind result_inst params) (tSort s) ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv (tConstruct left_ind k inst args)
    (tConstruct right_ind k' inst' args') (tInd ind result_inst params) ∥ -> False.
Proof.
  subst left_ind right_ind. intro converted.
  (* the section assumptions are copied rather than destructed: the shape
     lemma below is itself stated under them *)
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  pose proof hInj as injective. destruct injective as [injective].
  pose proof hNorm as normalizes. destruct normalizes as [normalizes].
  pose proof hComparison as headInjectivity.
  destruct headInjectivity as [headInjectivity].
  destruct converted as [converted]. destruct hAs as [sorted].
  pose proof hl as typedl. destruct typedl as [typedl].
  pose proof hr as typedr. destruct typedr as [typedr].
  destruct (@C.deep_type_normalization_in cf gc Σ normalizes Γ (tConstruct ind k inst args)
    (tInd ind result_inst params) s typedl sorted) as [nA [n hn]].
  destruct (@C.deep_type_normalization_in cf gc Σ normalizes Γ (tConstruct ind k' inst' args')
    (tInd ind result_inst params) s typedr sorted) as [mA [m hm]].
  pose proof ((certified_normal_comparison_iff_from_injectivity wellformed normalizes
    injective headInjectivity hn hm).2 converted) as equal.
  destruct (construct_normal_form_shape Γ (tConstruct ind k inst args) ind k inst args
    md id cd result_inst params s n nA declared nonrecord hn nonproof
    (sq (C.dn_red_refl Σ Γ (tConstruct ind k inst args)))) as [nu [nargs ->]].
  destruct (construct_normal_form_shape Γ (tConstruct ind k' inst' args') ind k' inst' args'
    md id cd' result_inst params s m mA declared' nonrecord hm nonproof
    (sq (C.dn_red_refl Σ Γ (tConstruct ind k' inst' args')))) as [mu [margs ->]].
  cbn in equal.
  apply andb_true_iff in equal as [equal _].
  apply andb_true_iff in equal as [equal _].
  apply andb_true_iff in equal as [_ indices].
  exact (different (eqb_eq _ _ indices)).
Qed.

Definition decide_positive_type Γ (T : term) :
    option (declarative_positive_type Σ Γ T).
Proof.
  destruct T as [?|?|? ?|s0|? ? ?|? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ? ?|? ?
    |ind u args|? ? ? ?|? ? ? ?|? ? ? ? ?|? ?|? ?|?].
  all: tryif lazymatch goal with
    | |- option (declarative_positive_type _ _ (tSort _)) => idtac
    | |- option (declarative_positive_type _ _ (tInd _ _ _)) => idtac
    | _ => fail
    end then idtac else exact None.
  - exact (Some (dpt_sort Σ Γ s0)).
  - destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
    destruct (eta_record id) eqn:record; [exact None|].
    destruct (eqb (relevance_of_sort (subst_instance u id.(ind_sort))) Relevant)
      eqn:relevant; [|exact None].
    refine (Some (dpt_ind Σ Γ ind u args md id _ record (eqb_eq _ _ relevant))).
    apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

(** A neutral assigned type is also positive when its known sort is relevant.
    Typing and neutral certificates remain under squash; only head recognition
    and the supplied sort contribute to the decision. *)
Definition decide_positive_type_typed {Γ A s}
    (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
    option (∥ declarative_positive_type Σ Γ A ∥).
Proof.
  destruct (decide_positive_type Γ A) as [positive|]; [exact (Some (sq positive))|].
  destruct (Sort.is_sprop s) eqn:nonproof; [exact None|].
  destruct (retained_neutral_head_typed A sorted) as [neutral|]; [|exact None].
  refine (Some _). destruct sorted as [sorted], neutral as [neutral]. apply sq.
  refine (dpt_neutral Σ Γ A s neutral sorted _).
  destruct s; cbn in nonproof |- *; try discriminate; reflexivity.
Defined.

Lemma positive_type_head {Γ A} (positive : ∥ declarative_positive_type Σ Γ A ∥) :
  ∥ C.whnf Σ Γ A ∥ /\
  (match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end) /\
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false).
Proof.
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  destruct positive as [positive].
  destruct positive as [s|i u args md id declared record relevant|A s neutral sorted relevant].
  - split; [exact (sq (C.dn_whnf_sort Σ Γ s))|]. split; [exact I|]. intros; discriminate.
  - split; [exact (sq (C.dn_whnf_ind Σ Γ i u args))|]. split; [exact I|].
    intros i' u' args' md' id' same declared'. injection same as -> -> ->.
    assert (md = md' /\ id = id') as [-> ->].
    { pose proof declared as dg. pose proof declared' as dg'.
      unshelve eapply declared_inductive_to_gen in dg; tea.
      unshelve eapply declared_inductive_to_gen in dg'; tea.
      exact (declared_inductive_inj dg' dg). }
    exact record.
  - split; [exact (sq (C.dn_whnf_ne Σ Γ A neutral))|].
    pose proof (PCUICNormalComplete.whne_not_value_former _ _ neutral) as not_former.
    split.
    + destruct A; cbn in not_former |- *; try discriminate; try exact I.
      exact (PCUICNormalComplete.whne_not_up _ _ _ _ neutral).
    + intros i u args md id same declared. subst A. discriminate not_former.
Qed.

(** The comparison forms reported are the two heads: their arguments were
    never normalized, and the index alone is what refutes the pair. *)
Definition rejected_constructor_error (ind : inductive) k k' inst inst'
    (t u : term) : conversion_error :=
  {| error_left := trans t; error_right := trans u;
     error_left_normal := nfConstruct ind k (normal_instance inst) nfNil;
     error_right_normal := nfConstruct ind k' (normal_instance inst') nfNil |}.

Definition reject_distinct_constructors {Γ t u A s} (hl : ∥ typing Σ Γ t A ∥)
    (hr : ∥ typing Σ Γ u A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    option (conversion_error * (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False)).
Proof.
  destruct (Sort.is_sprop s) eqn:sprop; [exact None|].
  destruct A as [?|?|? ?|?|? ? ?|? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ? ?|? ?
    |ind result_inst params|? ? ? ?|? ? ? ?|? ? ? ? ?|? ?|? ?|?].
  all: tryif lazymatch type of hl with
    | ∥ typing _ _ _ (tInd _ _ _) ∥ => idtac
    | _ => fail
    end then idtac else exact None.
  destruct t as [?|?|? ?|?|? ? ?|? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ? ?|? ?
    |? ? ?|left_ind k inst args|? ? ? ?|? ? ? ? ?|? ?|? ?|?].
  all: tryif lazymatch type of hl with
    | ∥ typing _ _ (tConstruct _ _ _ _) _ ∥ => idtac
    | _ => fail
    end then idtac else exact None.
  destruct u as [?|?|? ?|?|? ? ?|? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ? ?|? ?
    |? ? ?|right_ind k' inst' args'|? ? ? ?|? ? ? ? ?|? ?|? ?|?].
  all: tryif lazymatch type of hr with
    | ∥ typing _ _ (tConstruct _ _ _ _) _ ∥ => idtac
    | _ => fail
    end then idtac else exact None.
  (* [eqb], not [eq_dec]: the derived decision does not reduce *)
  destruct (eqb left_ind ind) eqn:eleft; [|exact None].
  destruct (eqb right_ind ind) eqn:eright; [|exact None].
  destruct (eqb k k') eqn:esame; [exact None|].
  destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
  destruct (eta_record id) eqn:record; [exact None|].
  destruct (nth_error id.(ind_ctors) k) as [cd|] eqn:ctor; [|exact None].
  destruct (nth_error id.(ind_ctors) k') as [cd'|] eqn:ctor'; [|exact None].
  assert (declared : declared_constructor Σ (ind, k) md id cd).
  { split; [|exact ctor]. apply declared_inductive_from_gen.
    now apply lookup_inductive_declared_gen. }
  assert (declared' : declared_constructor Σ (ind, k') md id cd').
  { split; [|exact ctor']. apply declared_inductive_from_gen.
    now apply lookup_inductive_declared_gen. }
  exact (Some (rejected_constructor_error ind k k' inst inst'
      (tConstruct left_ind k inst args) (tConstruct right_ind k' inst' args'),
    distinct_constructors_refuted (eqb_eq _ _ eleft) (eqb_eq _ _ eright)
      declared declared' record (eqb_false_neq _ _ esame) sprop hl hr hAs)).
Defined.

(** *** Two neutrals that cannot agree

    The same assumption refutes a pair outright. At a positive type two
    convertible neutrals AGREE declaratively, and the agreement fixes the
    head's shape, a variable's index and a constant's name. So a pair that
    differs in any of those is refuted, which is the commonest rejection a
    checker performs: a variable against an application, or against another
    variable. *)
Definition shape_rejection_error (t u : term) : conversion_error :=
  {| error_left := trans t; error_right := trans u;
     error_left_normal := nfNil; error_right_normal := nfNil |}.

(** Agreement follows application heads and projection scrutinees. This
    rejects incompatible neutral spines at a positive result type, even when
    an inner head itself has a function or record type. *)
Fixpoint neutral_heads_eqb (t u : term) : bool :=
  match t, u with
  | tRel i, tRel j => eqb i j
  | tConst c _, tConst c' _ => eqb c c'
  | tApp _ _ _ _ _ f _, tApp _ _ _ _ _ g _ => neutral_heads_eqb f g
  | tProj p _ _ _ c, tProj p' _ _ _ c' => eqb p p' && neutral_heads_eqb c c'
  | tCase ci _ _ _, tCase ci' _ _ _ => eqb ci ci'
  | tFix _ i, tFix _ j => eqb i j
  | tCoFix _ i, tCoFix _ j => eqb i j
  | tPrim _, tPrim _ => true
  | _, _ => false
  end.

Definition reject_application_annotations {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥) :
    option (conversion_error * (∥ declarative_neutral_agree Σ Γ t u ∥ -> False)).
Proof.
  refine (match t as t0, u as u0 return
      ∥ typing Σ Γ t0 A ∥ -> ∥ typing Σ Γ u0 A ∥ ->
      option (conversion_error * (∥ declarative_neutral_agree Σ Γ t0 u0 ∥ -> False)) with
    | tApp na sa sb D B f a, tApp na' sa' sb' D' B' g b => fun ht hu => _
    | _, _ => fun _ _ => None
    end ht hu).
  destruct (app_annotations_compatible na sa sb na' sa' sb') eqn:checked;
    [exact None|].
  exact (Some (shape_rejection_error
    (tApp na sa sb D B f a) (tApp na' sa' sb' D' B' g b),
    application_annotations_refuted ht hu checked)).
Defined.

Lemma declarative_neutral_heads_agree {Γ t u}
    (agreement : declarative_neutral_agree Σ Γ t u) :
    neutral_heads_eqb t u = true.
Proof.
  induction agreement; cbn [neutral_heads_eqb];
    rewrite ?eqb_refl; try reflexivity; assumption.
Qed.

Lemma incompatible_neutral_heads_refuted {Γ t u T}
    (positive : declarative_positive_type Σ Γ T)
    (neutral : ∥ C.whne Σ Γ t ∥) (neutral' : ∥ C.whne Σ Γ u ∥)
    (different : neutral_heads_eqb t u = false) :
    ∥ cumulSpec0 typing Σ Γ Conv t u T ∥ -> False.
Proof.
  intro converted.
  pose proof hComparison as injective. destruct injective as [injective].
  destruct neutral as [neutral]. destruct neutral' as [neutral'].
  destruct converted as [converted].
  pose proof (declarative_neutral_heads_agree (declarative_neutral_injectivity
    (comparison_neutral_injectivity injective) Γ t u T positive
    neutral neutral' converted)) as same.
  rewrite different in same. discriminate.
Qed.

Definition reject_distinct_neutral_shapes {Γ t u A s} (hl : ∥ typing Σ Γ t A ∥)
    (hr : ∥ typing Σ Γ u A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    option (conversion_error * (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False)).
Proof.
  destruct (neutral_heads_eqb t u)
    eqn:classes; [exact None|].
  destruct (decide_positive_type_typed hAs) as [positive|]; [|exact None].
  destruct (retained_neutral_head_typed t hl) as [neutral|]; [|exact None].
  destruct (retained_neutral_head_typed u hr) as [neutral'|]; [|exact None].
  refine (Some (shape_rejection_error t u, _)).
  intro converted. destruct positive as [positive].
  exact (incompatible_neutral_heads_refuted positive neutral neutral' classes converted).
Defined.

(** *** Two type formers that cannot agree

    The other half of no-confusion, and the one the view had never used: at a
    sort, two weak-head normal types that are convertible have AGREEING
    constructors, which is exactly what [Property1] supplies. The agreement
    relates two sorts only when their universes compare, two products, and two
    inductives only at the same inductive; its remaining case is a pair of
    neutrals, which is why a type former is required on both sides before any
    refutation. So distinct inductives, a sort against a product, a product
    against an inductive and two incomparable sorts are all refuted here. *)
Definition type_formers_disagree (A B : term) : bool :=
  match A, B with
  | tSort s, tSort s' => negb (normal_sort_eqb Σ s s')
  | tProd na sA sB _ _, tProd na' sA' sB' _ _ =>
      (* only relevance of the stored sorts is compared: a lift moves into a
         codomain ([cumul_up_Prod]) or a domain ([cumul_up_dom]), so
         convertible products may store different sorts (TO_REVIEW note 37) *)
      negb (eqb na.(binder_relevance) na'.(binder_relevance)
        && eqb (relevance_of_sort sA) (relevance_of_sort sA'))
  | tInd i inst _, tInd j inst' _ =>
      negb (eqb i j && normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
  | tSort _, tProd _ _ _ _ _ | tSort _, tInd _ _ _
  | tProd _ _ _ _ _, tSort _ | tProd _ _ _ _ _, tInd _ _ _
  | tInd _ _ _, tSort _ | tInd _ _ _, tProd _ _ _ _ _ => true
  | _, _ => false
  end.

Lemma type_formers_disagree_value_formers {A B} :
  type_formers_disagree A B = true ->
  PCUICNormalSyntax.value_former A = true
  × PCUICNormalSyntax.value_former B = true.
Proof.
  destruct A, B; intro different; cbn in different; try discriminate different.
  all: split; reflexivity.
Qed.

Lemma disagreeing_type_formers_refuted {Γ A B S}
    (different : type_formers_disagree A B = true)
    (hA : ∥ typing Σ Γ A (tSort S) ∥) (hB : ∥ typing Σ Γ B (tSort S) ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv A B (tSort S) ∥ -> False.
Proof.
  intro converted.
  pose proof (type_formers_disagree_value_formers different) as formers.
  pose proof (whnf_of_value_former Γ A formers.1) as stableA.
  pose proof (whnf_of_value_former Γ B formers.2) as stableB.
  pose proof hInj as injective. destruct injective as [injective].
  destruct hA as [hA0]. destruct hB as [hB0]. destruct converted as [conv].
  destruct stableA as [stableA]. destruct stableB as [stableB].
  pose proof (injective Γ Conv A B S S S stableA stableB hA0 hB0 conv) as agreement.
  depelim agreement.
  - cbn in different.
    match goal with
    | h : compare_sort _ Conv ?s ?s' |- _ =>
      pose proof (proj2 (normal_sort_eqb_spec _ s s') h) as equal
    | h : eq_sort _ ?s ?s' |- _ =>
      pose proof (proj2 (normal_sort_eqb_spec _ s s') h) as equal
    end.
    rewrite equal in different. discriminate different.
  - (* two products agree on the binder's relevance and on the relevance
       of the domain sorts *)
    cbn in different.
    match goal with h : eq_binder_annot _ _ |- _ =>
      unfold eq_binder_annot in h; rewrite h in different end.
    match goal with h : relevance_of_sort _ = relevance_of_sort _ |- _ => rewrite h in different end.
    rewrite !eqb_refl in different. discriminate different.
  - unfold type_formers_disagree in different. rewrite eqb_refl in different.
    match type of different with
    | context [normal_form_eqb ?phi ?n ?n'] =>
      assert (equal : normal_form_eqb phi n n' = true)
        by (apply normal_instance_eqb_spec; assumption);
      rewrite equal in different
    end.
    discriminate different.
  - match goal with h : C.whne Σ Γ A |- _ =>
      pose proof (PCUICNormalComplete.whne_not_value_former _ _ h) as invalid end.
    rewrite formers.1 in invalid. discriminate invalid.
  - (* two lifts are not compared as type formers *)
    cbn in different. discriminate different.
Qed.

Definition reject_disagreeing_types {Γ t u A} (hl : ∥ typing Σ Γ t A ∥)
    (hr : ∥ typing Σ Γ u A ∥) :
    option (conversion_error * (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False)).
Proof.
  destruct A as [?|?|? ?|S|? ? ?|? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ? ?|? ?
    |? ? ?|? ? ? ?|? ? ? ?|? ? ? ? ?|? ?|? ?|?].
  all: tryif lazymatch type of hl with
    | ∥ typing _ _ _ (tSort _) ∥ => idtac
    | _ => fail
    end then idtac else exact None.
  destruct (type_formers_disagree t u) eqn:different; [|exact None].
  exact (Some (shape_rejection_error t u,
    disagreeing_type_formers_refuted different hl hr)).
Defined.

(** A neutral type cannot agree with a sort, product or inductive head.
    The decision reads only the two heads; injectivity is used in its proof. *)
Lemma value_former_neutral_refuted {Γ A B S}
    (former : PCUICNormalSyntax.value_former A = true)
    (neutral : ∥ C.whne Σ Γ B ∥)
    (hA : ∥ typing Σ Γ A (tSort S) ∥) (hB : ∥ typing Σ Γ B (tSort S) ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv A B (tSort S) ∥ -> False.
Proof.
  intro converted.
  pose proof hInj as injective. destruct injective as [injective].
  destruct neutral as [neutral], hA as [hA], hB as [hB], converted as [converted].
  destruct (whnf_of_value_former Γ A former) as [stable].
  pose proof (PCUICNormalComplete.whne_not_value_former _ _ neutral) as not_former.
  pose proof (injective Γ Conv A B S S S stable (C.dn_whnf_ne Σ Γ B neutral)
    hA hB converted) as agreement.
  depelim agreement; cbn in not_former; try discriminate not_former.
  all: try solve [exfalso; exact (PCUICNormalComplete.whne_not_up _ _ _ _ neutral)].
  match goal with
  | left_neutral : C.whne Σ Γ A |- _ =>
      pose proof (PCUICNormalComplete.whne_not_value_former _ _ left_neutral) as invalid
  end.
  rewrite former in invalid. discriminate invalid.
Qed.

Definition reject_mixed_type_heads {Γ t u A} (hl : ∥ typing Σ Γ t A ∥)
    (hr : ∥ typing Σ Γ u A ∥) :
    option (conversion_error * (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False)).
Proof.
  destruct A as [i|v|v xs|S|us us' ut|na sa sb dom cod|na sa sb dom cod body
    |na sb val ty body out|na sa sb dom cod f arg|c inst|ind inst args
    |ind k inst args|ci pred c brs|pr inst params ps c|ds idx|ds idx|prim].
  all: tryif lazymatch type of hl with
    | ∥ typing _ _ _ (tSort _) ∥ => idtac
    | _ => fail end then idtac else exact None.
  destruct (PCUICNormalSyntax.value_former t) eqn:left_former.
  - destruct (retained_neutral_head_typed u hr) as [neutral|]; [|exact None].
    exact (Some (shape_rejection_error t u, value_former_neutral_refuted left_former neutral hl hr)).
  - destruct (PCUICNormalSyntax.value_former u) eqn:right_former; [|exact None].
    destruct (retained_neutral_head_typed t hl) as [neutral|]; [|exact None].
    refine (Some (shape_rejection_error t u, _)). intro converted.
    apply (value_former_neutral_refuted right_former neutral hr hl).
    destruct converted as [converted]. apply sq. now apply cumul_Sym.
Defined.

(** Both halves of no-confusion, neutral heads and type formers. *)
Definition reject_incompatible_heads {Γ t u A s} (hl : ∥ typing Σ Γ t A ∥)
    (hr : ∥ typing Σ Γ u A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    option (conversion_error * (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False)) :=
  match reject_distinct_neutral_shapes hl hr hAs with
  | Some refuted => Some refuted
  | None =>
      match reject_disagreeing_types hl hr with
      | Some refuted => Some refuted
      | None => reject_mixed_type_heads hl hr
      end
  end.

(** A computationally independent head comparison. It decides reflexivity,
    sort comparison and the established no-confusion cases; other pairs stay
    undecided so that callers can continue with congruence or eta. *)
Definition try_head_shapes : typed_view_attempt.
Proof.
  intros Γ t u A s ht hu hAs.
  destruct (try_sort_conversion ht hu) as [answer|]; [exact (Some answer)|].
  destruct (reject_distinct_constructors ht hu hAs) as [[error no]|];
    [exact (Some (ConvError error no))|].
  destruct (reject_incompatible_heads ht hu hAs) as [[error no]|];
    [exact (Some (ConvError error no))|].
  exact None.
Defined.

Definition try_isconv_head : typed_view_attempt :=
  try_isconv_with_heads ordinary_head_step try_head_shapes.

Theorem try_isconv_head_correct {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) result :
  try_isconv_head Γ t u A s ht hu hAs = Some result ->
  (conversion_answer result = true <~> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof. intro computed. apply conversion_result_iff. Qed.

(** Refute incompatible heads before invoking the supplied complete comparator. *)
Definition isconv_or_refute (complete : typed_view_comparator)
    {Γ t u A s} (hl : ∥ typing Σ Γ t A ∥) (hr : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥) :=
  match reject_distinct_constructors hl hr hAs with
  | Some (error, refutation) => ConvError error refutation
  | None =>
      match reject_incompatible_heads hl hr hAs with
      | Some (error, refutation) => ConvError error refutation
      | None => complete _ _ _ _ _ hl hr hAs
      end
  end.

(** ** Refutation through a neutral application

    A congruence whose component is refuted cannot in general conclude, but a
    NEUTRAL application can: at a positive type the comparison assumption
    gives head and argument conversions from the pair's, so a refuted head or
    argument refutes the application. The type's positivity and both sides'
    neutrality are decided; the injectivity appears only in the refutation. *)

Lemma neutral_app_components {Γ na na' sa sa' sb sb' A A' B B' f g a b T}
    (sortsA : compare_sort Σ Conv sa sa')
    (positive : declarative_positive_type Σ Γ T)
    (neutral : ∥ C.whne Σ Γ (tApp na sa sb A B f a) ∥)
    (neutral' : ∥ C.whne Σ Γ (tApp na' sa' sb' A' B' g b) ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv
      (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b) T ∥) :
  (∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ *
   ∥ Chain Σ (Γ ,, vass na sa A) B B' ∥) *
  (∥ cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb A B) ∥ *
   ∥ cumulSpec0 typing Σ Γ Conv a b A ∥).
Proof.
  pose proof hComparison as injective. destruct injective as [injective].
  destruct neutral as [neutral]. destruct neutral' as [neutral'].
  destruct converted as [converted].
  pose proof wfΣ as [w]. pose proof hInj as [inj]. pose proof hNorm as [normalizes].
  pose proof (cumul_typing w _ _ _ _ _ converted) as [typedL typedR].
  pose proof (app_domain wfΣ (sq typedL)) as [hA].
  pose proof (app_domain wfΣ (sq typedR)) as [hA'].
  pose proof (declarative_neutral_injectivity
    (comparison_neutral_injectivity injective) Γ _ _ T positive
    neutral neutral' converted) as agreement.
  depelim agreement. refine ((sq _, sq _), (sq _, sq _)); try assumption.
  (* the agreement relates the domains up to lifts; at equal domain sorts the
     chain is a conversion *)
  eapply (chain_conversion_at_sort w normalizes inj injective); try eassumption.
  exact (proj2 (normal_sort_eqb_spec _ _ _) sortsA).
Qed.

Definition typed_neutral_head_reader := forall Γ t T,
  ∥ typing Σ Γ t T ∥ -> option (∥ C.whne Σ Γ t ∥).
Definition ordinary_neutral_reader : typed_neutral_head_reader :=
  fun Γ t T typed => retained_neutral_head_typed t typed.

Definition refute_neutral_app (recognize : typed_neutral_head_reader) {Γ na na' sa sa' sb sb' A A' B B' f g a b T}
    (sortsA : compare_sort Σ Conv sa sa')
    (positive_hint : option (∥ declarative_positive_type Σ Γ T ∥))
    (hl : ∥ typing Σ Γ (tApp na sa sb A B f a) T ∥)
    (hr : ∥ typing Σ Γ (tApp na' sa' sb' A' B' g b) T ∥)
    (neutral : ∥ C.whne Σ Γ (tApp na sa sb A B f a) ∥)
    (component : ((∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ *
       ∥ Chain Σ (Γ ,, vass na sa A) B B' ∥) *
      (∥ cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb A B) ∥ *
       ∥ cumulSpec0 typing Σ Γ Conv a b A ∥)) -> False) :
    option (∥ cumulSpec0 typing Σ Γ Conv (tApp na sa sb A B f a)
      (tApp na' sa' sb' A' B' g b) T ∥ -> False).
Proof.
  destruct positive_hint as [positive|]; [|exact None].
  destruct (recognize Γ (tApp na' sa' sb' A' B' g b) T hr)
    as [neutral'|]; [|exact None].
  refine (Some _). intro converted. destruct positive as [positive].
  exact (component (neutral_app_components sortsA positive neutral neutral' converted)).
Defined.

(** A neutral match and a neutral projection carry their scrutinee the same
    way: the agreement's case for the head hands back the scrutinee
    conversion, at the LEFT node's own scrutinee type for a projection, and at
    the left predicate's parameters with SOME indices for a match, which
    [conv_retarget] reads at the type the view compares at. *)
Lemma neutral_conversion_agreement {Γ t u A}
    (positive : declarative_positive_type Σ Γ A)
    (neutral : ∥ C.whne Σ Γ t ∥) (neutral' : ∥ C.whne Σ Γ u ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv t u A ∥) :
  ∥ declarative_neutral_agree Σ Γ t u ∥.
Proof.
  destruct hComparison as [injective], neutral as [neutral], neutral' as [neutral'],
    converted as [converted]. apply sq.
  exact (declarative_neutral_injectivity
    (comparison_neutral_injectivity injective) Γ t u A positive neutral neutral' converted).
Qed.

Lemma case_scrutinee_of_agreement {Γ ci ci' p p' c c' brs brs'}
    (einfo : ci' = ci)
    (hc : ∥ typing Σ Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥)
    (agreement : ∥ declarative_neutral_agree Σ Γ
      (tCase ci p c brs) (tCase ci' p' c' brs') ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥.
Proof.
  subst ci'.
  pose proof wfΣ as wellformed. destruct wellformed as [w].
  destruct agreement as [agreement].
  destruct hc as [typed].
  depelim agreement. apply sq.
  eapply (conv_retarget (wfΣ := w)); [eassumption|exact typed].
Qed.

Lemma case_parameters_of_agreement {Γ ci ci' p p' c c' brs brs' md id}
    (einfo : ci' = ci)
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (agreement : ∥ declarative_neutral_agree Σ Γ
      (tCase ci p c brs) (tCase ci' p' c' brs') ∥) :
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))) ∥.
Proof.
  subst ci'.
  pose proof wfΣ as wellformed. destruct wellformed as [w].
  destruct agreement as [agreement].
  destruct (declarative_neutral_case_left agreement)
    as [pr [sc [bs [typs [indices [mdecl [idecl
      [same [hd2 [sorts [pred [scrut brsrel]]]]]]]]]]]].
  noconf same.
  assert (he : mdecl = md /\ idecl = id).
  { pose proof declared as h1. pose proof hd2 as h2.
    unshelve eapply declared_inductive_to_gen in h1; tea.
    unshelve eapply declared_inductive_to_gen in h2; tea.
    destruct (declared_inductive_inj h2 h1) as [-> ->]. now split. }
  destruct he as [-> ->].
  pose proof pred.1 as walk.
  apply sq.
  exact (cumul_ctx_inst_impl (cumul' := typed_cumul (Σ := Σ)) walk
    (fun a a' A0 cc => (cc, cumul_typing w _ Conv a a' A0 cc))).
Qed.

Lemma case_returns_of_agreement {Γ ci ci' p p' c c' brs brs' md id T}
    (einfo : ci' = ci)
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (hl : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hret : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p'.(preturn) (tSort p.(psort)) ∥)
    (agreement : ∥ declarative_neutral_agree Σ Γ
      (tCase ci p c brs) (tCase ci' p' c' brs') ∥) :
    ∥ cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) p'.(preturn) (tSort p.(psort)) ∥.
Proof.
  subst ci'.
  pose proof (case_return wfΣ declared hl) as [left].
  destruct hret as [right].
  pose proof (case_predicate_cache wfΣ declared hl) as cache.
  destruct cache as [cache].
  destruct agreement as [agreement].
  depelim agreement.
  destruct wfΣ as [w], hNorm as [normalizes], hInj as [injective],
    hComparison as [heads].
  apply sq.
  match goal with
  | pred : chain_predicate _ _ _ _ _ |- _ => pose proof pred.2.2.2 as chain
  end.
  rewrite <- (case_predicate_context_eq cache) in chain.
  exact (chain_conversion_at_sort w normalizes injective heads chain left right
    (normal_sort_eqb_refl _ _)).
Qed.

Lemma case_branches_of_agreement {Γ ci ci' p p' c c' brs brs'}
    (einfo : ci' = ci)
    (agreement : ∥ declarative_neutral_agree Σ Γ
      (tCase ci p c brs) (tCase ci' p' c' brs') ∥) :
    ∥ ∑ typs, cumul_branches
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p brs brs' typs ∥.
Proof.
  subst ci'.
  destruct agreement as [agreement].
  depelim agreement. apply sq. eexists. eassumption.
Qed.

Lemma neutral_case_scrutinee {Γ ci ci' p p' c c' brs brs' T}
    (einfo : ci' = ci)
    (positive : declarative_positive_type Σ Γ T)
    (neutral : ∥ C.whne Σ Γ (tCase ci p c brs) ∥)
    (neutral' : ∥ C.whne Σ Γ (tCase ci' p' c' brs') ∥)
    (hc : ∥ typing Σ Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv
      (tCase ci p c brs) (tCase ci' p' c' brs') T ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥.
Proof.
  exact (case_scrutinee_of_agreement einfo hc
    (neutral_conversion_agreement positive neutral neutral' converted)).
Qed.

Lemma neutral_proj_scrutinee {Γ pj pj' inst inst' pars pars' ps ps' c c' T}
    (family : pj' = pj)
    (positive : declarative_positive_type Σ Γ T)
    (neutral : ∥ C.whne Σ Γ (tProj pj inst pars ps c) ∥)
    (neutral' : ∥ C.whne Σ Γ (tProj pj' inst' pars' ps' c') ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv (tProj pj inst pars ps c)
      (tProj pj' inst' pars' ps' c') T ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv c c' (tInd pj.(proj_ind) inst pars) ∥.
Proof.
  subst pj'.
  pose proof hComparison as injective. destruct injective as [injective].
  destruct neutral as [neutral]. destruct neutral' as [neutral'].
  destruct converted as [converted].
  pose proof (declarative_neutral_injectivity
    (comparison_neutral_injectivity injective) Γ _ _ T positive
    neutral neutral' converted) as agreement.
  depelim agreement. apply sq. assumption.
Qed.

(** The agreement for a match also hands back the predicate relation, whose
    first component is the walk over the parameters and indices the view
    compares. So a refuted parameter refutes the pair of matches. *)
Lemma neutral_case_parameters {Γ ci ci' p p' c c' brs brs' md id T}
    (einfo : ci' = ci)
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (positive : declarative_positive_type Σ Γ T)
    (neutral : ∥ C.whne Σ Γ (tCase ci p c brs) ∥)
    (neutral' : ∥ C.whne Σ Γ (tCase ci' p' c' brs') ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv
      (tCase ci p c brs) (tCase ci' p' c' brs') T ∥) :
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))) ∥.
Proof.
  exact (case_parameters_of_agreement einfo declared
    (neutral_conversion_agreement positive neutral neutral' converted)).
Qed.

Definition refute_neutral_case_parameters (recognize : typed_neutral_head_reader) {Γ ci ci' p p' c c' brs brs' md id T}
    (positive_hint : option (∥ declarative_positive_type Σ Γ T ∥))
    (einfo : ci' = ci)
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (hr : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥)
    (neutral : ∥ C.whne Σ Γ (tCase ci p c brs) ∥)
    (no : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))) ∥ -> False) :
    option (∥ cumulSpec0 typing Σ Γ Conv
      (tCase ci p c brs) (tCase ci' p' c' brs') T ∥ -> False).
Proof.
  destruct positive_hint as [positive|]; [|exact None].
  destruct (recognize Γ (tCase ci' p' c' brs') T hr)
    as [neutral'|]; [|exact None].
  refine (Some _). intro converted. destruct positive as [positive].
  exact (no (neutral_case_parameters einfo declared positive neutral neutral' converted)).
Defined.

Definition refute_neutral_case (recognize : typed_neutral_head_reader) {Γ ci ci' p p' c c' brs brs' T}
    (positive_hint : option (∥ declarative_positive_type Σ Γ T ∥))
    (einfo : ci' = ci)
    (hr : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥)
    (neutral : ∥ C.whne Σ Γ (tCase ci p c brs) ∥)
    (hc : ∥ typing Σ Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥)
    (no : ∥ cumulSpec0 typing Σ Γ Conv c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥ -> False) :
    option (∥ cumulSpec0 typing Σ Γ Conv
      (tCase ci p c brs) (tCase ci' p' c' brs') T ∥ -> False).
Proof.
  destruct positive_hint as [positive|]; [|exact None].
  destruct (recognize Γ (tCase ci' p' c' brs') T hr)
    as [neutral'|]; [|exact None].
  refine (Some _). intro converted. destruct positive as [positive].
  exact (no (neutral_case_scrutinee einfo positive neutral neutral' hc converted)).
Defined.

(** Return and branch conversion are also components of neutral case agreement.
    The return is moved from the cached context to the declared context. *)
Lemma neutral_case_returns {Γ ci ci' p p' c c' brs brs' md id T}
    (einfo : ci' = ci)
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (hl : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (positive : declarative_positive_type Σ Γ T)
    (neutral : ∥ C.whne Σ Γ (tCase ci p c brs) ∥)
    (neutral' : ∥ C.whne Σ Γ (tCase ci' p' c' brs') ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv
      (tCase ci p c brs) (tCase ci' p' c' brs') T ∥)
    (hret : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p'.(preturn) (tSort p.(psort)) ∥) :
    ∥ cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) p'.(preturn) (tSort p.(psort)) ∥.
Proof.
  exact (case_returns_of_agreement einfo declared hl hret
    (neutral_conversion_agreement positive neutral neutral' converted)).
Qed.

Lemma neutral_case_branches {Γ ci ci' p p' c c' brs brs' T}
    (einfo : ci' = ci)
    (positive : declarative_positive_type Σ Γ T)
    (neutral : ∥ C.whne Σ Γ (tCase ci p c brs) ∥)
    (neutral' : ∥ C.whne Σ Γ (tCase ci' p' c' brs') ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv
      (tCase ci p c brs) (tCase ci' p' c' brs') T ∥) :
    ∥ ∑ typs, cumul_branches
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p brs brs' typs ∥.
Proof.
  exact (case_branches_of_agreement einfo
    (neutral_conversion_agreement positive neutral neutral' converted)).
Qed.

Definition refute_neutral_case_returns (recognize : typed_neutral_head_reader) {Γ ci ci' p p' c c' brs brs' md id T}
    (positive_hint : option (∥ declarative_positive_type Σ Γ T ∥))
    (einfo : ci' = ci)
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (hl : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hr : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥)
    (neutral : ∥ C.whne Σ Γ (tCase ci p c brs) ∥)
    (hret : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p'.(preturn) (tSort p.(psort)) ∥)
    (no : ∥ cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) p'.(preturn) (tSort p.(psort)) ∥ -> False) :
    option (∥ cumulSpec0 typing Σ Γ Conv
      (tCase ci p c brs) (tCase ci' p' c' brs') T ∥ -> False).
Proof.
  destruct positive_hint as [positive|]; [|exact None].
  destruct (recognize Γ (tCase ci' p' c' brs') T hr)
    as [neutral'|]; [|exact None].
  refine (Some _). intro converted. destruct positive as [positive].
  exact (no (neutral_case_returns einfo declared hl positive neutral neutral' converted hret)).
Defined.

Definition refute_neutral_case_branches (recognize : typed_neutral_head_reader) {Γ ci ci' p p' c c' brs brs' T}
    (positive_hint : option (∥ declarative_positive_type Σ Γ T ∥))
    (einfo : ci' = ci)
    (hr : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥)
    (neutral : ∥ C.whne Σ Γ (tCase ci p c brs) ∥)
    (no : ∥ ∑ typs, cumul_branches
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p brs brs' typs ∥ -> False) :
    option (∥ cumulSpec0 typing Σ Γ Conv
      (tCase ci p c brs) (tCase ci' p' c' brs') T ∥ -> False).
Proof.
  destruct positive_hint as [positive|]; [|exact None].
  destruct (recognize Γ (tCase ci' p' c' brs') T hr)
    as [neutral'|]; [|exact None].
  refine (Some _). intro converted. destruct positive as [positive].
  exact (no (neutral_case_branches einfo positive neutral neutral' converted)).
Defined.

(** The agreement for a projection also hands back the walk over the node's
    PARAMETERS, at the left node's instance, which is the telescope the view
    compares them along. So a refuted parameter refutes the pair. *)
Lemma neutral_proj_parameters {Γ pj pj' inst inst' pars pars' ps ps' c c' md id T}
    (family : pj' = pj)
    (declared : declared_inductive Σ pj.(proj_ind) md id)
    (positive : declarative_positive_type Σ Γ T)
    (neutral : ∥ C.whne Σ Γ (tProj pj inst pars ps c) ∥)
    (neutral' : ∥ C.whne Σ Γ (tProj pj' inst' pars' ps' c') ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv (tProj pj inst pars ps c)
      (tProj pj' inst' pars' ps' c') T ∥) :
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ pars pars'
      (List.rev (subst_instance inst md.(ind_params))) ∥.
Proof.
  subst pj'.
  pose proof wfΣ as wellformed. destruct wellformed as [w].
  pose proof hComparison as injective. destruct injective as [injective].
  destruct neutral as [neutral]. destruct neutral' as [neutral'].
  destruct converted as [converted].
  destruct (declarative_neutral_proj_left (declarative_neutral_injectivity
    (comparison_neutral_injectivity injective) Γ _ _ T positive
    neutral neutral' converted))
    as [u2 [pars2 [ps2 [c2 [mdecl [idecl [cdecl [pdecl
      [same [hd2 [sorts [instances [walk scrut]]]]]]]]]]]]].
  noconf same.
  assert (he : mdecl = md /\ idecl = id).
  { pose proof declared as h1. pose proof (proj1 (proj1 hd2)) as h2.
    unshelve eapply declared_inductive_to_gen in h1; tea.
    unshelve eapply declared_inductive_to_gen in h2; tea.
    destruct (declared_inductive_inj h2 h1) as [-> ->]. now split. }
  destruct he as [-> ->].
  apply sq.
  exact (cumul_ctx_inst_impl (cumul' := typed_cumul (Σ := Σ)) walk
    (fun a a' A0 cc => (cc, cumul_typing w _ Conv a a' A0 cc))).
Qed.

Definition refute_neutral_proj_parameters (recognize : typed_neutral_head_reader)
    {Γ pj pj' inst inst' pars pars' ps ps' c c' md id T}
    (positive_hint : option (∥ declarative_positive_type Σ Γ T ∥))
    (family : pj' = pj)
    (declared : declared_inductive Σ pj.(proj_ind) md id)
    (hr : ∥ typing Σ Γ (tProj pj' inst' pars' ps' c') T ∥)
    (neutral : ∥ C.whne Σ Γ (tProj pj inst pars ps c) ∥)
    (no : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ pars pars'
      (List.rev (subst_instance inst md.(ind_params))) ∥ -> False) :
    option (∥ cumulSpec0 typing Σ Γ Conv (tProj pj inst pars ps c)
      (tProj pj' inst' pars' ps' c') T ∥ -> False).
Proof.
  destruct positive_hint as [positive|]; [|exact None].
  destruct (recognize Γ (tProj pj' inst' pars' ps' c') T hr)
    as [neutral'|]; [|exact None].
  refine (Some _). intro converted. destruct positive as [positive].
  exact (no (neutral_proj_parameters family declared positive neutral neutral' converted)).
Defined.

Definition refute_neutral_proj (recognize : typed_neutral_head_reader) {Γ pj pj' inst inst' pars pars' ps ps' c c' T}
    (positive_hint : option (∥ declarative_positive_type Σ Γ T ∥))
    (family : pj' = pj)
    (hr : ∥ typing Σ Γ (tProj pj' inst' pars' ps' c') T ∥)
    (neutral : ∥ C.whne Σ Γ (tProj pj inst pars ps c) ∥)
    (no : ∥ cumulSpec0 typing Σ Γ Conv c c' (tInd pj.(proj_ind) inst pars) ∥ -> False) :
    option (∥ cumulSpec0 typing Σ Γ Conv (tProj pj inst pars ps c)
      (tProj pj' inst' pars' ps' c') T ∥ -> False).
Proof.
  destruct positive_hint as [positive|]; [|exact None].
  destruct (recognize Γ (tProj pj' inst' pars' ps' c') T hr)
    as [neutral'|]; [|exact None].
  refine (Some _). intro converted. destruct positive as [positive].
  exact (no (neutral_proj_scrutinee family positive neutral neutral' converted)).
Defined.

Lemma retained_function_whnf_body Γ t na sA sB A B s n nA
    (normal : C.deep_normal_whnf Σ Γ t n (tProd na sA sB A B) nA s) :
  exists nf nB (body : C.deep_normal Σ (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    nf B nB sB),
    comparison_certificate_child (pack_comparison_certificate body)
      (pack_comparison_certificate normal).
Proof.
  unfold C.deep_normal_whnf in normal. depelim normal.
  all: try refute_prim_type_node.
  - exists nf, nB, normal3. apply function_eta_comparison_child.
  - contradiction.
Qed.

Lemma retained_function_body Γ t t' na sA sB A B s n nA
    (normal : C.deep_normal Σ Γ t n (tProd na sA sB A B) nA s)
    (nonproof : Sort.is_sprop s = false)
    (reduction : ∥ C.whred Σ Γ t t' ∥) (head : ∥ C.whnf Σ Γ t' ∥) :
  exists nf nB (body : C.deep_normal Σ (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t') (tRel 0))
    nf B nB sB),
    comparison_certificate_lt (pack_comparison_certificate body)
      (pack_comparison_certificate normal).
Proof.
  sq. unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
  depelim normal1.
  pose proof (red_from_value_former Γ
    (tProd na sA sB A B) A' eq_refl normal1_1) as same_type.
  subst A'.
  depelim normal2.
  assert (same_head : t'0 = t').
  { exact (PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
      normal2_1 normal2_2 reduction head). }
  subst t'0.
  destruct (retained_function_whnf_body _ _ _ _ _ _ _ _ _ _ normal3)
    as [nf [nB [body selected]]].
  exists nf, nB, body.
  unfold comparison_certificate_lt.
  eapply Nat.lt_trans.
  - exact (comparison_certificate_child_smaller _ _ selected).
  - apply comparison_certificate_child_smaller.
    unfold comparison_certificate_child.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
    cbn [List.In]. auto.
Qed.

Definition retained_telescope_support Γ (parent : view_problem) : telescope_walk_support :=
  {| telescope_covered := retained_args_covered parent Γ;
     telescope_ass_tail := retained_args_ass_tail parent Γ;
     telescope_def_tail := retained_args_def_tail parent Γ |}.

Definition retained_prefix_comparator Γ (parent : view_problem)
    (supported : view_problem_supported parent)
    (later : forall q, q.(problem_kind) = CompareValue ->
      view_problem_retained_lt q parent -> view_problem_result q) :
    supported_prefix_comparator Γ (retained_telescope_support Γ parent).
Proof.
  intros na a a' B sd args tel covered ha hb hB.
  pose (q := {| problem_context := Γ; problem_left := a; problem_right := a';
    problem_type := B; problem_kind := CompareValue; problem_sort := sd;
    problem_left_typed := ha; problem_right_typed := hb; problem_type_sorted := hB |}).
  exact (later q eq_refl (retained_args_head parent Γ na sd B a args tel covered supported q eq_refl)).
Defined.

Definition compare_retained_value_telescope Γ (parent : view_problem)
    (supported : view_problem_supported parent)
    (later : forall q, q.(problem_kind) = CompareValue ->
      view_problem_retained_lt q parent -> view_problem_result q)
    (tel : context) (args args' : list term)
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
    (covered : retained_args_covered parent Γ args tel) :
    conversion_result (∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥) :=
  isconv_supported_telescope_result Γ (retained_telescope_support Γ parent)
    (retained_prefix_comparator Γ parent supported later) tel args args' hwf hleft hright covered.

Definition isconv_retained_telescope_result Γ (parent : view_problem)
    (supported : view_problem_supported parent)
    (later : forall q, view_problem_retained_lt q parent -> view_problem_result q)
    (tel : context) (args args' : list term)
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
    (covered : retained_args_covered parent Γ args tel) :
    conversion_result (∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥) :=
  compare_retained_value_telescope Γ parent supported (fun q _ lower => later q lower)
    tel args args' hwf hleft hright covered.

(** Recursive prefixes can have function types. Their failures therefore
    refute head agreement until the complete spine reaches a positive type. *)
Definition recursive_comparison_result := neutral_comparison_result.

Lemma recursive_application_components {Γ na sa sb D B f a na' sa' sb' D' B' g b}
    (agreement : ∥ declarative_neutral_agree Σ Γ
      (tApp na sa sb D B f a) (tApp na' sa' sb' D' B' g b) ∥) :
  ((∥ Chain Σ Γ D D' ∥) *
   (∥ Chain Σ (Γ ,, vass na sa D) B B' ∥)) *
  ((∥ declarative_neutral_agree Σ Γ f g ∥) *
   (∥ cumulSpec0 typing Σ Γ Conv a b D ∥)).
Proof.
  assert (parts : ∥
    (Chain Σ Γ D D') ×
    (Chain Σ (Γ ,, vass na sa D) B B') ×
    (declarative_neutral_agree Σ Γ f g) ×
    (cumulSpec0 typing Σ Γ Conv a b D) ∥).
  { destruct agreement as [agreement].
    destruct (declarative_neutral_app_left agreement)
      as [na0 [sa0 [sb0 [D0 [B0 [g0 [b0 [same [names [sortA [sortB [dom [cod [head [arg heads]]]]]]]]]]]]]]].
    noconf same. exact (sq (dom, (cod, (heads, arg)))). }
  refine ((_, _), (_, _)); destruct parts as [parts]; apply sq.
  - exact parts.1.
  - exact parts.2.1.
  - exact parts.2.2.1.
  - exact parts.2.2.2.
Qed.

(** The agreement relates the codomains up to lifts only; typed at one sort
    in the left binder's context they convert (TO_REVIEW 1.12, note 28). *)
(** The agreement relates the domains up to lifts only (TO_REVIEW note 37);
    typed at one sort they convert. *)
Lemma recursive_application_domains {Γ na sa sb D B f a na' sa' sb' D' B' g b}
    (hD : ∥ typing Σ Γ D (tSort sa) ∥) (hD' : ∥ typing Σ Γ D' (tSort sa) ∥)
    (agreement : ∥ declarative_neutral_agree Σ Γ
      (tApp na sa sb D B f a) (tApp na' sa' sb' D' B' g b) ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv D D' (tSort sa) ∥.
Proof.
  destruct (fst (fst (recursive_application_components agreement))) as [chain].
  destruct hD as [hD], hD' as [hD'].
  destruct wfΣ as [w], hNorm as [normalizes], hInj as [injective],
    hComparison as [heads].
  exact (sq (chain_conversion_at_sort w normalizes injective heads chain hD hD'
    (normal_sort_eqb_refl _ _))).
Qed.

Lemma recursive_application_codomains {Γ na sa sb D B f a na' sa' sb' D' B' g b}
    (hB : ∥ typing Σ (Γ ,, vass na sa D) B (tSort sb) ∥)
    (hB' : ∥ typing Σ (Γ ,, vass na sa D) B' (tSort sb) ∥)
    (agreement : ∥ declarative_neutral_agree Σ Γ
      (tApp na sa sb D B f a) (tApp na' sa' sb' D' B' g b) ∥) :
  ∥ cumulSpec0 typing Σ (Γ ,, vass na sa D) Conv B B' (tSort sb) ∥.
Proof.
  destruct (snd (fst (recursive_application_components agreement))) as [chain].
  destruct hB as [hB], hB' as [hB'].
  destruct wfΣ as [w], hNorm as [normalizes], hInj as [injective],
    hComparison as [heads].
  exact (sq (chain_conversion_at_sort w normalizes injective heads chain hB hB'
    (normal_sort_eqb_refl _ _))).
Qed.

(** The agreement relates the definitions' types up to lifts only (TO_REVIEW
    note 37); typed at sorts the frames identify, they convert. *)
Lemma recursive_chain_types_at {Γ fixc ds ds'}
    (frames : recursive_frames_agree ds ds' = true)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    (chain : All2 (fun d d' =>
      Chain Σ Γ d.(dtype) d'.(dtype) ×
      cumulSpec0 typing Σ (Γ ,,, fixc) Conv d.(dbody) d'.(dbody)
        (lift0 #|fixc| d.(dtype)) ×
      Box (d.(rarg) = d'.(rarg)) ×
      Box (eq_binder_annot d.(dname) d'.(dname)) ×
      Box (relevance_of_sort d.(dsort) = relevance_of_sort d'.(dsort))) ds ds') :
  ∥ All2 (fun d d' =>
      cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)) ×
      cumulSpec0 typing Σ (Γ ,,, fixc) Conv d.(dbody) d'.(dbody)
        (lift0 #|fixc| d.(dtype)) ×
      Box (d.(rarg) = d'.(rarg)) ×
      Box (eq_binder_annot d.(dname) d'.(dname)) ×
      Box (compare_sort Σ Conv d.(dsort) d'.(dsort))) ds ds' ∥.
Proof.
  revert frames htypes htypes'.
  induction chain as [|d d' ds ds' [link [body [rarg [annot _]]]] rest IH];
    intros frames htypes htypes'.
  - exact (sq All2_nil).
  - pose proof (ehead := recursive_frames_head frames).
    pose proof (etail := recursive_frames_tail frames).
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (htype' := def_type_moved wfΣ ehead htype
      (def_type_typing (head_squash htypes').1)).
    destruct (IH etail (head_squash htypes).2 (head_squash htypes').2) as [r].
    destruct ehead as [[_ [_ esorts]]].
    destruct htype as [hA], htype' as [hB].
    destruct wfΣ as [w], hNorm as [normalizes], hInj as [injective],
      hComparison as [heads].
    apply sq. refine (All2_cons (_, (body, (rarg, (annot, _)))) r).
    + exact (chain_conversion_at_sort w normalizes injective heads link hA hB
        (normal_sort_eqb_refl _ _)).
    + now constructor.
Qed.

Lemma recursive_chain_types {Γ ds ds'}
    (frames : recursive_frames_agree ds ds' = true)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    (chain : chain_mfixpoint Σ Γ ds ds') :
  ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    (compare_sort Σ Conv) Γ ds ds' ∥.
Proof. exact (recursive_chain_types_at frames htypes htypes' chain). Qed.

Lemma recursive_fix_agreement {Γ ds ds' idx idx'} (eidx : idx' = idx)
    (frames : recursive_frames_agree ds ds' = true)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    (agreement : ∥ declarative_neutral_agree Σ Γ (tFix ds idx) (tFix ds' idx') ∥) :
  ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    (compare_sort Σ Conv) Γ ds ds' ∥.
Proof.
  subst idx'. destruct agreement as [agreement].
  destruct (declarative_neutral_fix_left agreement) as [other [same relation]].
  noconf same. exact (recursive_chain_types frames htypes htypes' relation).
Qed.

Lemma recursive_cofix_agreement {Γ ds ds' idx idx'} (eidx : idx' = idx)
    (frames : recursive_frames_agree ds ds' = true)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    (agreement : ∥ declarative_neutral_agree Σ Γ (tCoFix ds idx) (tCoFix ds' idx') ∥) :
  ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    (compare_sort Σ Conv) Γ ds ds' ∥.
Proof.
  subst idx'. destruct agreement as [agreement].
  destruct (declarative_neutral_cofix_left agreement) as [other [same relation]].
  noconf same. exact (recursive_chain_types frames htypes htypes' relation).
Qed.

Definition retained_opaque_head_typed {Γ A} t (typed : ∥ typing Σ Γ t A ∥) :
    option (∥ declarative_opaque_head Σ Γ t ∥).
Proof.
  destruct (decompose_app t) as [h args] eqn:spine.
  destruct (match h with tCoFix _ _ => true | _ => false end) eqn:iscofix.
  - destruct h; try discriminate iscofix.
    refine (Some _). pose proof (mkApps_decompose_app t) as shape.
    rewrite spine in shape. cbn in shape. rewrite shape. apply sq. apply doh_cofix.
  - destruct (match t with tPrim _ => true | _ => false end) eqn:isprim.
    { clear spine. destruct t as [| | | | | | | | | | | | | | | |prim]; try discriminate isprim.
      exact (Some (sq (doh_prim Σ Γ prim))). }
    destruct (retained_fix_head_typed t typed) as [head|].
    + refine (Some _). destruct head as [head]. exact (sq (doh_neutral Σ Γ t head)).
    + refine (option_map (fun head => _) (retained_neutral_head_typed t typed)).
      destruct head as [head]. exact (sq (doh_neutral Σ Γ t head)).
Defined.

Definition finish_recursive_comparison {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥)
    (answer : recursive_comparison_result Γ t u A) :
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)).
Proof.
  destruct answer as [yes|[e no]]; [exact (Some (ConvSuccess yes))|].
  destruct (decide_positive_type_typed hAs) as [positive|]; [|exact None].
  destruct (retained_opaque_head_typed t ht) as [head|]; [|exact None].
  destruct (retained_opaque_head_typed u hu) as [head'|]; [|exact None].
  refine (Some (ConvError (original_error t u e) _)). intro converted. apply no.
  destruct positive as [positive].
  destruct hComparison as [injective], head as [head], head' as [head'], converted as [converted].
  exact (sq (comparison_neutral_injectivity injective Γ t u A positive head head' converted)).
Defined.

Lemma arguments_tapp na sa sb D B f a :
  arguments (tApp na sa sb D B f a) = arguments f ++ [mk_app_annot na sa sb D B a].
Proof.
  assert (acc : forall t trail, (decompose_app_rec t trail).2 = arguments t ++ trail).
  { intros t. induction t; intro trail; try reflexivity.
    cbn [decompose_app_rec]. rewrite IHt3.
    unfold arguments, decompose_app. cbn [decompose_app_rec]. rewrite !IHt3.
    rewrite List.app_nil_r, <- List.app_assoc. reflexivity. }
  unfold arguments, decompose_app at 1. cbn [decompose_app_rec]. apply acc.
Qed.

Definition recursive_domain_comparator Γ args : Type :=
  forall a b, List.In a args ->
    ∥ typing Σ Γ a.(aa_dom) (tSort a.(aa_sdom)) ∥ ->
    ∥ typing Σ Γ b (tSort a.(aa_sdom)) ∥ ->
    ∥ typing Σ Γ (tSort a.(aa_sdom)) (tSort (Sort.super a.(aa_sdom))) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv a.(aa_dom) b (tSort a.(aa_sdom)) ∥).

Definition recursive_codomain_comparator Γ args : Type :=
  forall a b, List.In a args ->
    ∥ typing Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom)) a.(aa_cod) (tSort a.(aa_scod)) ∥ ->
    ∥ typing Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom)) b (tSort a.(aa_scod)) ∥ ->
    ∥ typing Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
      (tSort a.(aa_scod)) (tSort (Sort.super a.(aa_scod))) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
      Conv a.(aa_cod) b (tSort a.(aa_scod)) ∥).

Definition recursive_argument_comparator Γ args : Type :=
  forall a b, List.In a args ->
    ∥ typing Σ Γ a.(aa_arg) a.(aa_dom) ∥ -> ∥ typing Σ Γ b a.(aa_dom) ∥ ->
    ∥ typing Σ Γ a.(aa_dom) (tSort a.(aa_sdom)) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv a.(aa_arg) b a.(aa_dom) ∥).

(** Recursive application prefixes are traversed structurally. Their annotated
    components use the retained spine premises; the bare head uses its retained
    block walk. No normalization of a prefix is requested. *)
Fixpoint compare_recursive_spine Γ args
    (compareD : recursive_domain_comparator Γ args)
    (compareC : recursive_codomain_comparator Γ args)
    (compareA : recursive_argument_comparator Γ args) (block : forall t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
      ∥ typing Σ Γ A (tSort s) ∥ -> option (recursive_comparison_result Γ t u A))
    (t u A : term) s (included : forall a, List.In a (arguments t) -> List.In a args)
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) {struct t} :
    option (recursive_comparison_result Γ t u A).
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (Some (inl (reflexivity_conversion ht same))).
  - destruct t.
    all: tryif lazymatch type of ht with
      | ∥ typing _ _ (tApp _ _ _ _ _ _ _) _ ∥ => idtac
      | ∥ typing _ _ (tFix _ _) _ ∥ => idtac
      | ∥ typing _ _ (tCoFix _ _) _ ∥ => idtac
      | _ => fail end then idtac else exact None.
    + destruct u.
      all: tryif lazymatch type of hu with
        | ∥ typing _ _ (tApp _ _ _ _ _ _ _) _ ∥ => idtac
        | _ => fail end then idtac else exact None.
      pose (annot := mk_app_annot na sA sB t1 t2 t4).
      assert (member : List.In annot args).
      { apply included. rewrite arguments_tapp. apply in_or_app. right. now left. }
      assert (prefix : forall a, List.In a (arguments t3) -> List.In a args).
      { intros a member'. apply included. rewrite arguments_tapp. apply in_or_app. now left. }
      destruct (binder_sorts_agree na sA sB na0 sA0 sB0)
        as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|] eqn:annotations.
      2: { destruct (app_annotations_compatible na sA sB na0 sA0 sB0) eqn:compatible;
        [exact None|].
        exact (Some (inr (shape_rejection_error
        (tApp na sA sB t1 t2 t3 t4) (tApp na0 sA0 sB0 u1 u2 u3 u4),
        application_annotations_refuted ht hu compatible))). }
      destruct (compareD annot u1 member
        (app_domain wfΣ ht) (app_right_domain wfΣ hu sortsA wsA)
        (sort_of_sort_typing (typing_context ht) wsA)) as [domains|e no];
        [|exact (Some (inr (e, fun agree => no (recursive_application_domains (app_domain wfΣ ht) (app_right_domain wfΣ hu sortsA wsA) agree))))].
      destruct (compareC annot u2 member
        (app_codomain wfΣ ht)
        (app_right_codomain wfΣ hu (app_binder wfΣ ht) annots sortsA sortsB wsB domains)
        (sort_of_sort_typing (typing_context (app_codomain wfΣ ht)) wsB))
        as [codomains|e no];
        [|exact (Some (inr (e, fun agree => no (recursive_application_codomains (app_codomain wfΣ ht) (app_right_codomain wfΣ hu (app_binder wfΣ ht) annots sortsA sortsB wsB domains) agree))))].
      destruct (compare_recursive_spine Γ args compareD compareC compareA block t3 u3 (tProd na sA sB t1 t2)
        (Sort.sort_of_product sA sB) prefix
        (app_head wfΣ ht)
        (app_right_head wfΣ hu (app_binder wfΣ ht) (app_codomain wfΣ ht)
          annots sortsA wsA' sortsB wsB' domains codomains)
        (app_product_sorting wfΣ ht)) as [[heads|[e no]]|];
        [|exact (Some (inr (e, fun agree => no (fst (snd (recursive_application_components agree))))))
         |exact None].
      destruct (compareA annot u4 member (app_argument wfΣ ht)
        (app_right_argument wfΣ hu (app_domain wfΣ ht) domains)
        (app_domain wfΣ ht)) as [arguments|e no];
        [|exact (Some (inr (e, fun agree => no (snd (snd (recursive_application_components agree))))))].
      exact (Some (inl (app_conversion wfΣ ht annots sortsA wsA' sortsB wsB'
        domains codomains heads arguments))).
    + (* the bare head: its refutation is a refutation of the pair *)
      exact (block (tFix mfix idx) u A s ht hu hAs).
    + exact (block (tCoFix mfix idx) u A s ht hu hAs).
Defined.

Definition compare_structural_recursive_block (compare : typed_view_comparator) Γ
    t u A s (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    option (recursive_comparison_result Γ t u A).
Proof.
  destruct t.
  all: tryif lazymatch type of ht with
    | ∥ typing _ _ (tFix _ _) _ ∥ => idtac
    | ∥ typing _ _ (tCoFix _ _) _ ∥ => idtac
    | _ => fail end then idtac else exact None.
  - destruct u.
    all: tryif lazymatch type of hu with
      | ∥ typing _ _ (tFix _ _) _ ∥ => idtac
      | _ => fail end then idtac else exact None.
    destruct (Nat.eq_dec idx0 idx) as [eidx|]; [|exact None].
    destruct (recursive_frames_agree mfix mfix0) eqn:frames; [|exact None].
    destruct (compare_recursive_definitions Γ mfix mfix0 unrestricted_definition_support
      (fun _ _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
      (fun _ _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
      I frames (fix_block_context_wf wfΣ ht)
      (map_squash fst (fix_block_data wfΣ ht))
      (map_squash fst (fix_block_data_at wfΣ eidx hu))
      (map_squash snd (fix_block_data wfΣ ht))
      (map_squash snd (fix_block_data_at wfΣ eidx hu))) as [defs|[e no]].
    + exact (Some (inl (fix_conversion wfΣ eidx ht hu defs))).
    + exact (Some (inr (e, fun agree => no (recursive_fix_agreement eidx frames (map_squash fst (fix_block_data wfΣ ht)) (map_squash fst (fix_block_data_at wfΣ eidx hu)) agree)))).
  - destruct u.
    all: tryif lazymatch type of hu with
      | ∥ typing _ _ (tCoFix _ _) _ ∥ => idtac
      | _ => fail end then idtac else exact None.
    destruct (Nat.eq_dec idx0 idx) as [eidx|]; [|exact None].
    destruct (recursive_frames_agree mfix mfix0) eqn:frames; [|exact None].
    destruct (compare_recursive_definitions Γ mfix mfix0 unrestricted_definition_support
      (fun _ _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
      (fun _ _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
      I frames (cofix_block_context_wf wfΣ ht)
      (map_squash fst (cofix_block_data wfΣ ht))
      (map_squash fst (cofix_block_data_at wfΣ eidx hu))
      (map_squash snd (cofix_block_data wfΣ ht))
      (map_squash snd (cofix_block_data_at wfΣ eidx hu))) as [defs|[e no]].
    + exact (Some (inl (cofix_conversion wfΣ eidx ht hu defs))).
    + exact (Some (inr (e, fun agree => no (recursive_cofix_agreement eidx frames (map_squash fst (cofix_block_data wfΣ ht)) (map_squash fst (cofix_block_data_at wfΣ eidx hu)) agree)))).
Defined.

Definition compare_structural_recursive_spine (compare : typed_view_comparator)
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)).
Proof.
  destruct (match (decompose_app t).1 with tFix _ _ | tCoFix _ _ => true | _ => false end);
    [|exact None].
  destruct (decide_positive_type_typed hAs) as [positive|]; [|exact None].
  destruct (retained_opaque_head_typed t ht) as [head|]; [|exact None].
  destruct (retained_opaque_head_typed u hu) as [head'|]; [|exact None].
  destruct (compare_recursive_spine Γ (arguments t)
    (fun _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
    (fun _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
    (fun _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
    (compare_structural_recursive_block compare Γ)
    t u A s (fun _ member => member) ht hu hAs) as [answer|]; [|exact None].
  exact (finish_recursive_comparison ht hu hAs answer).
Defined.

Definition recursive_eta_problem_result (p : recursive_eta_type_problem Σ) : Type :=
  forall t u, ∥ typing Σ p.(eta_context) t p.(eta_type) ∥ ->
    ∥ typing Σ p.(eta_context) u p.(eta_type) ∥ ->
    option (conversion_result (∥ cumulSpec0 typing Σ p.(eta_context) Conv t u p.(eta_type) ∥)).

(** Expose one type step, carrying the same terms to its reduct. Accessibility
    permits further reduction even when substitution increases the type size. *)
Definition compare_recursive_eta_type_step (compare : typed_view_comparator)
    (p : recursive_eta_type_problem Σ)
    (later : forall q, recursive_eta_problem_step q p -> recursive_eta_problem_result q) :
    recursive_eta_problem_result p.
Proof.
  destruct p as [Γ A s hAs]. intros t u ht hu. cbn in *.
  destruct (view_head_step A hAs) as [[A' [step judgement]]|].
  - pose (sorted := map_squash fst judgement).
    pose (converted := map_squash snd judgement).
    assert (ht' : ∥ typing Σ Γ t A' ∥).
    { destruct ht as [typed], sorted as [sorted], converted as [converted].
      apply sq. eapply type_Conv; eassumption. }
    assert (hu' : ∥ typing Σ Γ u A' ∥).
    { destruct hu as [typed], sorted as [sorted], converted as [converted].
      apply sq. eapply type_Conv; eassumption. }
    pose (q := {| eta_context := Γ; eta_type := A'; eta_sort := s; eta_sorted := sorted |}).
    destruct (later q ltac:(unfold recursive_eta_problem_step; exact (eta_type_reduction _ _ _ step))
      t u ht' hu') as [[yes|e no]|].
    + refine (Some (ConvSuccess _)).
      destruct wfΣ as [w], ht as [typed], yes as [yes].
      exact (sq (conversion_retype w yes typed)).
    + refine (Some (ConvError (original_error t u e) _)). intro conversion. apply no.
      destruct wfΣ as [w], ht' as [typed], conversion as [conversion].
      exact (sq (conversion_retype w conversion typed)).
    + exact None.
  - exact (compare_structural_recursive_spine compare ht hu hAs).
Defined.

Definition compare_structural_recursive_eta_body (compare : typed_view_comparator)
    (p : recursive_eta_type_problem Σ)
    (later : forall q, recursive_eta_problem_step q p -> recursive_eta_problem_result q) :
    recursive_eta_problem_result p.
Proof.
  destruct p as [Γ A s hAs]. intros t u ht hu. cbn in *.
  destruct A.
  all: tryif lazymatch type of hAs with
    | ∥ typing _ _ (tProd _ _ _ _ _) _ ∥ => idtac
    | _ => fail end then idtac else exact (compare_recursive_eta_type_step compare _ later t u ht hu).
  pose (q := {| eta_context := Γ ,, vass na sA A1; eta_type := A2; eta_sort := sB;
    eta_sorted := eta_codomain wfΣ hAs |}).
  destruct (later q ltac:(unfold recursive_eta_problem_step; apply eta_type_codomain)
    (tApp na sA sB (lift0 1 A1) (lift 1 1 A2) (lift0 1 t) (tRel 0))
    (tApp na sA sB (lift0 1 A1) (lift 1 1 A2) (lift0 1 u) (tRel 0))
    (eta_expansion_typing wfΣ hAs ht) (eta_expansion_typing wfΣ hAs hu)) as [[bodies|e no]|].
  - exact (Some (ConvSuccess (eta_fun_conversion wfΣ hAs ht hu bodies))).
  - refine (Some (ConvError (original_error t u e) _)). intro converted.
    exact (no (eta_fun_conversion_inverse wfΣ hAs ht hu converted)).
  - exact None.
Defined.

Definition compare_structural_recursive_eta (compare : typed_view_comparator) (A : term)
    Γ t u s (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)) :=
  @Fix (recursive_eta_type_problem Σ) recursive_eta_problem_step
    (Acc_intro_generator 1000 (recursive_eta_problem_well_founded wfΣ hNorm hInj))
    recursive_eta_problem_result (compare_structural_recursive_eta_body compare)
    {| eta_context := Γ; eta_type := A; eta_sort := s; eta_sorted := hAs |} t u ht hu.

Definition isconv_structural_recursive_step (compare : typed_view_comparator)
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)).
Proof.
  destruct (match (decompose_app t).1 with tFix _ _ | tCoFix _ _ => true | _ => false end);
    [|exact None].
  destruct (retained_opaque_head_typed t ht) as [head|]; [|exact None].
  destruct (retained_opaque_head_typed u hu) as [head'|]; [|exact None].
  exact (compare_structural_recursive_eta compare A Γ t u s ht hu hAs).
Defined.

(** The complete comparator is a parameter: the driver above passes the one
    that refutes a pair by its heads before normalizing anything. *)
Definition isconv_view_step (compare : typed_view_comparator)
    (deep : typed_view_comparator)
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (isconv_structural_recursive_step compare ht hu hAs) as [answer|]; [exact answer|].
  destruct (conversion_viewc hAs t u) as
    [same|irrel
    |p inst pars ps ind inst' args arg left_eq family selected instances
    |p inst pars ps ind inst' args arg right_eq family selected instances
    |sl sr left_eq right_eq
    |na sA sB dom cod type_eq
    |na sA sB dom cod f a na' sA' sB' dom' cod' f' a'
     left_eq right_eq annots sortsA wsA wsA' sortsB wsB wsB'
    |na sA sB dom cod na' sA' sB' dom' cod'
     left_eq right_eq annots sortsA wsA wsA' sortsB wsB wsB'
    |ind inst args md id cd type_eq declared record
    |ind inst args ind' inst' args' md id left_eq right_eq family declared
     instances
    |ind k inst args ind' k' inst' args' md id cd left_eq right_eq family index
     declared instances
    |na sB b B x T na' sB' b' B' x' T' left_eq right_eq ename esort ebody
     ecodom
    |ci p c brs ci' p' c' brs' md id left_eq right_eq einfo eframe ebranches
     declared
    |ci p c brs ci' p' c' brs' md id left_eq right_eq einfo einst esorts ebrs
     declared
    |ci p c brs ci' p' c' brs' md id left_eq right_eq einfo einst esorts
     ebranches declared
    |pj inst pars ps c pj' inst' pars' ps' c' md id cd pd left_eq right_eq
     family einst declared sorts ws'
    |knc inst knc' inst' decl left_eq right_eq family declared instances
    |mfix idx mfix' idx' left_eq right_eq eidx frames
    |mfix idx mfix' idx' left_eq right_eq eidx frames|].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - apply ConvSuccess. sq. apply cumul_PI; assumption.
  - (* the projected field, on the left *)
    subst t.
      pose proof (hstep := proj_iota_reduct wfΣ hInj hHeads hNorm family selected instances ht).
      destruct (compare _ _ _ _ _
        (map_squash fst hstep) hu hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact hstep.2|exact yes].
      * refine (ConvError (original_error
          (tProj p inst pars ps (tConstruct ind 0 inst' args)) u e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) hstep.1)
          | |exact conv].
        now apply cumul_Sym.
  - (* the projected field, on the right *)
    subst u.
      pose proof (hstep := proj_iota_reduct wfΣ hInj hHeads hNorm family selected instances hu).
      destruct (compare _ _ _ _ _
        ht (map_squash fst hstep) hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact yes|].
        now apply cumul_Sym.
      * refine (ConvError (original_error t
          (tProj p inst pars ps (tConstruct ind 0 inst' args)) e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact conv|exact hstep.2].
  - subst t u. exact (compare_sort_conversion ht hu).
  - (* eta: compare the two applications to a fresh variable *)
    subst A.
      destruct (compare _ _ _ _ _
        (eta_expansion_typing wfΣ hAs ht) (eta_expansion_typing wfΣ hAs hu)
        (eta_codomain wfΣ hAs)) as [bodies|e no].
      * exact (ConvSuccess (eta_fun_conversion wfΣ hAs ht hu bodies)).
      * (* a refuted pair of bodies refutes the pair: the two expansions are
           the two sides applied to the same variable, so no eta rule and no
           deep comparison are needed to carry the refutation back *)
        refine (ConvError (original_error t u e) _).
        intro converted.
        exact (no (eta_fun_conversion_inverse wfΣ hAs ht hu converted)).
  - subst t u.
    destruct (reject_distinct_neutral_shapes ht hu hAs) as [[e no]|];
      [exact (ConvError e no)|].
    pose (fallback := fun _ : unit => deep _ _ _ _ _ ht hu hAs).
    exact (compare_application_components ht hu annots sortsA wsA wsA' sortsB wsB wsB'
      (fun q _ => compare _ _ _ _ _ q.(problem_left_typed)
        q.(problem_right_typed) q.(problem_type_sorted))
      (fun e no => (match retained_neutral_head_typed (tApp na sA sB dom cod f a) ht with
          | Some neutral => match refute_neutral_app ordinary_neutral_reader sortsA (decide_positive_type_typed hAs) ht hu neutral (fun parts => no (fst (fst parts))) with
            | Some refutation => ConvError (original_error (tApp na sA sB dom cod f a) (tApp na' sA' sB' dom' cod' f' a') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end))
      (* the agreement relates the codomains only up to lifts, so a refuted
         codomain conversion does not refute the neutral pair *)
      (fun _ _ => fallback tt)
      (fun e no => (match retained_neutral_head_typed (tApp na sA sB dom cod f a) ht with
          | Some neutral => match refute_neutral_app ordinary_neutral_reader sortsA (decide_positive_type_typed hAs) ht hu neutral (fun parts => no (fst (snd parts))) with
            | Some refutation => ConvError (original_error (tApp na sA sB dom cod f a) (tApp na' sA' sB' dom' cod' f' a') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end))
      (fun e no => (match retained_neutral_head_typed (tApp na sA sB dom cod f a) ht with
          | Some neutral => match refute_neutral_app ordinary_neutral_reader sortsA (decide_positive_type_typed hAs) ht hu neutral (fun parts => no (snd (snd parts))) with
            | Some refutation => ConvError (original_error (tApp na sA sB dom cod f a) (tApp na' sA' sB' dom' cod' f' a') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end))).
  - subst t u.
    exact (compare_product_components ht hu annots sortsA wsA wsA' sortsB wsB wsB'
      (fun q _ => compare _ _ _ _ _ q.(problem_left_typed)
        q.(problem_right_typed) q.(problem_type_sorted))).
  - (* record eta: walk parameters and fields together, so a later field's
       type may depend on the earlier fields' comparisons *)
    subst A.
      destruct (isconv_telescope_result Γ
        (fun a b B sB ha hb hBs =>
          compare _ _ _ _ _ ha hb hBs)
        (List.rev (cstr_telescope ind md cd inst))
        (args ++ PCUICCumulativitySpec.record_projections ind md id inst args t)
        (args ++ PCUICCumulativitySpec.record_projections ind md id inst args u)
        (record_eta_telescope_wf wfΣ declared ht)
        (record_eta_walk wfΣ declared record ht)
        (record_eta_walk wfΣ declared record hu)) as [walk|e no];
        [| refine (ConvError (original_error t u e) _); intro converted;
           exact (no (record_eta_conversion_walk_inverse wfΣ declared record ht hu converted))
         ].
      exact (ConvSuccess (record_eta_conversion_walk wfΣ declared record ht hu walk)).
  - (* congruence: walk the two inductive nodes' arguments *)
    subst t u.
      destruct (isconv_telescope_result Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (List.rev (ind_telescope md id inst)) args args'
        (ind_telescope_wf wfΣ declared ht)
        (map_squash snd (ind_node_data wfΣ declared ht))
        (ind_right_arguments wfΣ family declared instances ht hu)) as [walk|e no];
        [|refine (ConvError (original_error (tInd ind inst args) (tInd ind' inst' args') e) _);
          intro converted; exact (no (ind_node_arguments_moved wfΣ hInj hHeads family declared
            ht hu converted))
         ].
      exact (ConvSuccess
        (ind_conversion wfΣ family declared ht hu instances (map_squash (fun w => cumul_ctx_inst_impl w
          (fun _ _ _ d => d.1)) walk))).
  - (* congruence: walk the two constructor nodes' arguments *)
    subst t u.
      destruct (isconv_telescope_result Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (List.rev (cstr_telescope ind md cd inst)) args args'
        (construct_telescope_wf wfΣ declared ht)
        (map_squash snd (construct_node_data wfΣ declared ht))
        (construct_right_arguments wfΣ family index declared instances ht hu))
        as [walk|e no].
    + exact (ConvSuccess
        (construct_conversion wfΣ family index declared ht hu instances (map_squash (fun w => cumul_ctx_inst_impl w
          (fun _ _ _ d => d.1)) walk))).
    + destruct (eta_record id) eqn:nonrecord; [exact (deep _ _ _ _ _ ht hu hAs)|].
      destruct (Sort.is_sprop s) eqn:nonproof; [exact (deep _ _ _ _ _ ht hu hAs)|].
      refine (ConvError (original_error
        (tConstruct ind k inst args) (tConstruct ind' k' inst' args') e) _).
      intro converted. apply no.
      exact (construct_arguments_conversion_inverse wfΣ hInj hHeads hNorm hComparison
        family index declared nonrecord nonproof ht hu hAs converted).
  - (* congruence: the two lets' definitions, rather than a step that would
       copy them into every occurrence of the bound variable *)
    subst t u.
      destruct (compare _ _ _ _ _
        (letin_type_typing wfΣ ht)
        (letin_right_type_typing wfΣ esort hu)
        (letin_type_sorting wfΣ ht)) as [types|];
        [|exact (deep _ _ _ _ _ ht hu hAs)].
      destruct (compare _ _ _ _ _
        (letin_definition_typing wfΣ ht)
        (letin_right_definition_moved wfΣ esort ht hu types)
        (letin_type_typing wfΣ ht)) as [defs|];
        [|exact (deep _ _ _ _ _ ht hu hAs)].
      exact (ConvSuccess (letin_conversion wfΣ ename esort ebody ecodom ht hu
        defs types)).
  - (* congruence: the two matches differ only in the scrutinee *)
    subst t u.
    pose (fallback := fun _ : unit => deep _ _ _ _ _ ht hu hAs).
      destruct (isconv_telescope_result Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (List.rev (ind_telescope md id p.(puinst)))
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (case_telescope_wf wfΣ declared ht)
        (case_parameters wfΣ declared ht)
        (case_right_parameters wfΣ einfo (instance_comparison_refl (pred_frame_inst eframe)) declared ht hu))
        as [indices|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_parameters ordinary_neutral_reader (decide_positive_type_typed hAs) einfo declared hu neutral no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      destruct (compare _ _ _ _ _
        (case_scrutinee wfΣ declared ht)
        (case_right_scrutinee_moved wfΣ einfo (instance_comparison_refl (pred_frame_inst eframe))
          declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices))
        (case_scrutinee_sorting wfΣ declared ht)) as [scrutinees|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case ordinary_neutral_reader (decide_positive_type_typed hAs) einfo hu neutral (case_scrutinee wfΣ declared ht) no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      destruct (isconv_return Γ (case_predicate_context ci.(ci_ind) md id p)
        p.(psort) p.(preturn) p'.(preturn)
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (fun e => case_returns_refl wfΣ e declared ht)
        (case_return wfΣ declared ht)
        (case_right_return wfΣ einfo eframe declared hu)
        (case_return_sorting wfΣ declared ht)) as [returns|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_returns ordinary_neutral_reader (decide_positive_type_typed hAs) einfo declared ht hu neutral (case_right_return wfΣ einfo eframe declared hu) no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      destruct (isconv_branches Γ ci md id p p' eframe
        (case_predicate_cache wfΣ declared ht)
        (case_return wfΣ declared ht)
        (case_right_return wfΣ einfo eframe declared hu)
        returns
        (fun Δ a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        0 id.(ind_ctors) brs brs' ebranches
        (case_branches_declared declared
          (case_branches_judgements (map_squash (fun d => d.2.2.2)
            (case_node_data wfΣ declared ht))))
        (case_right_branches wfΣ einfo declared hu)) as [branches|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_branches ordinary_neutral_reader (decide_positive_type_typed hAs) einfo hu neutral no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      exact (ConvSuccess (case_node_conversion wfΣ einfo eframe
        declared ht hu indices scrutinees returns branches)).
  - (* congruence: the two predicates' PARAMETERS differ, which moves their
       contexts; the branches are the same list *)
    subst t u.
    pose (fallback := fun _ : unit => deep _ _ _ _ _ ht hu hAs).
      destruct (isconv_telescope_result Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (List.rev (ind_telescope md id p.(puinst)))
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (case_telescope_wf wfΣ declared ht)
        (case_parameters wfΣ declared ht)
        (case_right_parameters wfΣ einfo einst declared ht hu)) as [indices|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_parameters ordinary_neutral_reader (decide_positive_type_typed hAs) einfo declared hu neutral no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      destruct (compare _ _ _ _ _
        (case_scrutinee wfΣ declared ht)
        (case_right_scrutinee_moved wfΣ einfo einst declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices))
        (case_scrutinee_sorting wfΣ declared ht)) as [scrutinees|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case ordinary_neutral_reader (decide_positive_type_typed hAs) einfo hu neutral (case_scrutinee wfΣ declared ht) no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      destruct (isconv_return Γ (case_predicate_context ci.(ci_ind) md id p)
        p.(psort) p.(preturn) p'.(preturn)
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (fun e => case_returns_refl wfΣ e declared ht)
        (case_return wfΣ declared ht)
        (case_right_return_frame wfΣ einfo einst esorts declared ht hu indices)
        (case_return_sorting wfΣ declared ht)) as [returns|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_returns ordinary_neutral_reader (decide_positive_type_typed hAs) einfo declared ht hu neutral (case_right_return_frame wfΣ einfo einst esorts declared ht hu indices) no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      exact (ConvSuccess (case_frame_node_conversion wfΣ einfo einst esorts
        declared ht hu indices scrutinees returns
        (case_branches_same wfΣ ebrs declared ht))).
  - (* congruence: the PARAMETERS differ and the return reads nothing of the
       predicate's context, so the branch BODIES are walked too *)
    subst t u.
    pose (fallback := fun _ : unit => deep _ _ _ _ _ ht hu hAs).
      destruct (isconv_telescope_result Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (List.rev (ind_telescope md id p.(puinst)))
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (case_telescope_wf wfΣ declared ht)
        (case_parameters wfΣ declared ht)
        (case_right_parameters wfΣ einfo einst declared ht hu)) as [indices|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_parameters ordinary_neutral_reader (decide_positive_type_typed hAs) einfo declared hu neutral no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      destruct (compare _ _ _ _ _
        (case_scrutinee wfΣ declared ht)
        (case_right_scrutinee_moved wfΣ einfo einst declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices))
        (case_scrutinee_sorting wfΣ declared ht)) as [scrutinees|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case ordinary_neutral_reader (decide_positive_type_typed hAs) einfo hu neutral (case_scrutinee wfΣ declared ht) no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      destruct (isconv_return Γ (case_predicate_context ci.(ci_ind) md id p)
        p.(psort) p.(preturn) p'.(preturn)
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (fun e => case_returns_refl wfΣ e declared ht)
        (case_return wfΣ declared ht)
        (case_right_return_frame wfΣ einfo einst esorts declared ht hu indices)
        (case_return_sorting wfΣ declared ht)) as [returns|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_returns ordinary_neutral_reader (decide_positive_type_typed hAs) einfo declared ht hu neutral (case_right_return_frame wfΣ einfo einst esorts declared ht hu indices) no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      destruct (isconv_branches_params Γ ci md id p p' c c' brs brs' A
        einst esorts ht (case_node_moved einfo hu) indices returns
        (fun Δ a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        0 id.(ind_ctors) brs brs' ebranches
        (case_branches_declared declared
          (case_branches_judgements (map_squash (fun d => d.2.2.2)
            (case_node_data wfΣ declared ht))))
        (case_right_branches wfΣ einfo declared hu)) as [branches|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_branches ordinary_neutral_reader (decide_positive_type_typed hAs) einfo hu neutral no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      exact (ConvSuccess (case_frame_node_conversion wfΣ einfo einst esorts
        declared ht hu indices scrutinees returns branches)).
  - (* congruence: walk a projection's parameters, then its scrutinee *)
    subst t u.
    destruct (reject_distinct_neutral_shapes ht hu hAs) as [[e no]|];
      [exact (ConvError e no)|].
    pose (fallback := fun _ : unit => deep _ _ _ _ _ ht hu hAs).
      destruct (isconv_telescope_result Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (List.rev (subst_instance inst md.(ind_params))) pars pars'
        (proj_telescope_wf wfΣ declared ht)
        (map_squash (fun d => d.2.2.2.1) (proj_node_data wfΣ declared ht))
        (proj_right_parameters wfΣ family einst declared ht hu)) as [walk|e no];
        [|exact (match retained_neutral_head_typed (tProj pj inst pars ps c) ht with
          | Some neutral => match refute_neutral_proj_parameters ordinary_neutral_reader (decide_positive_type_typed hAs) family (proj1 (proj1 declared)) hu neutral no with
            | Some refutation => ConvError (original_error (tProj pj inst pars ps c) (tProj pj' inst' pars' ps' c') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      destruct (compare _ _ _ _ _
        (proj_scrutinee wfΣ declared ht)
        (proj_right_scrutinee wfΣ family einst declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk))
        (proj_scrutinee_sorting wfΣ declared ht)) as [scrutinees|e no];
        [|exact (match retained_neutral_head_typed (tProj pj inst pars ps c) ht with
          | Some neutral => match refute_neutral_proj ordinary_neutral_reader (decide_positive_type_typed hAs) family hu neutral no with
            | Some refutation => ConvError (original_error (tProj pj inst pars ps c) (tProj pj' inst' pars' ps' c') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)].
      exact (ConvSuccess (proj_conversion wfΣ family einst declared ht hu
        sorts ws' (map_squash (fun w => cumul_ctx_inst_impl w
          (fun _ _ _ d => d.1)) walk) scrutinees)).
  - (* congruence: one constant at two instances the constraints identify *)
    subst t u.
    exact (ConvSuccess (const_conversion wfΣ family declared ht hu instances)).
  - subst t u.
    destruct (compare_structural_recursive_block compare Γ _ _ _ _ ht hu hAs) as [answer|];
      [|exact (deep _ _ _ _ _ ht hu hAs)].
    destruct (finish_recursive_comparison ht hu hAs answer) as [result|];
      [exact result|exact (deep _ _ _ _ _ ht hu hAs)].
  - subst t u.
    destruct (compare_structural_recursive_block compare Γ _ _ _ _ ht hu hAs) as [answer|];
      [|exact (deep _ _ _ _ _ ht hu hAs)].
    destruct (finish_recursive_comparison ht hu hAs answer) as [result|];
      [exact result|exact (deep _ _ _ _ _ ht hu hAs)].
  - exact (deep _ _ _ _ _ ht hu hAs).
Defined.

Definition view_problem_body_using (complete : typed_view_comparator)
    (p : view_problem)
    (later : forall q, view_problem_lt q p -> view_problem_result q) :
    view_problem_result p.
Proof.
  pose (compare := (fun Γ t u A s ht hu hAs =>
      isconv_with_heads
        (fun Γ' t' u' A' s' ht' hu' hAs' =>
          let q := {| problem_context := Γ'; problem_left := t'; problem_right := u';
            problem_type := A'; problem_kind := CompareValue; problem_sort := s'; problem_left_typed := ht';
            problem_right_typed := hu'; problem_type_sorted := hAs' |} in
          match lt_dec (view_problem_size q) (view_problem_size p) with
          | left lower => later q lower
          | right _ => isconv_or_refute complete ht' hu' hAs'
          end) ht hu hAs) : typed_view_comparator).
  exact (isconv_view_step compare
    (fun Γ' t' u' A' s' hl hr hBs => isconv_or_refute complete hl hr hBs)
    p.(problem_left_typed) p.(problem_right_typed) p.(problem_type_sorted)).
Defined.

Definition solve_view_problem_using (complete : typed_view_comparator) :
    forall p, view_problem_result p :=
  @Fix _ view_problem_lt (Acc_intro_generator 1000 view_problem_well_founded)
    view_problem_result (view_problem_body_using complete).

Definition isconv_view_well_founded_using (complete : typed_view_comparator) :
    typed_view_comparator :=
  fun Γ t u A s ht hu hAs =>
    isconv_with_heads
      (fun Γ' t' u' A' s' ht' hu' hAs' =>
        solve_view_problem_using complete
          {| problem_context := Γ'; problem_left := t'; problem_right := u';
            problem_type := A'; problem_kind := CompareValue; problem_sort := s'; problem_left_typed := ht';
            problem_right_typed := hu'; problem_type_sorted := hAs' |}) ht hu hAs.

Definition structural_guard_attempt (complete : typed_view_comparator) : typed_view_attempt :=
  complete_view_attempt (isconv_view_well_founded_using complete).

(** A singleton's executable view keeps declaration data separate from typing.
    Input typing supplies the remaining case constraints under squash. *)
Record singleton_case_view (ci : case_info) (p : predicate term) (brs : list (branch term)) := {
  sc_mdecl : mutual_inductive_body;
  sc_idecl : one_inductive_body;
  sc_cdecl : constructor_body;
  sc_branch : branch term;
  sc_declared : declared_inductive Σ ci.(ci_ind) sc_mdecl sc_idecl;
  sc_relevance : sc_idecl.(ind_relevance) = Irrelevant;
  sc_elimination : forall s, is_allowed_ind_elimination sc_idecl.(ind_kelim) s;
  sc_one_constructor : sc_idecl.(ind_ctors) = [sc_cdecl];
  sc_one_branch : brs = [sc_branch]
}.
Arguments sc_mdecl {ci p brs} _.
Arguments sc_idecl {ci p brs} _.
Arguments sc_cdecl {ci p brs} _.
Arguments sc_branch {ci p brs} _.
Arguments sc_declared {ci p brs} _.
Arguments sc_relevance {ci p brs} _.
Arguments sc_elimination {ci p brs} _.
Arguments sc_one_constructor {ci p brs} _.
Arguments sc_one_branch {ci p brs} _.

Definition singleton_case_dec ci p brs : option (singleton_case_view ci p brs).
Proof.
  destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup; [|exact None].
  destruct id.(ind_relevance) eqn:relevance; [exact None|].
  destruct id.(ind_ctors) as [|cd cds] eqn:constructors; [exact None|].
  destruct cds; [|exact None].
  destruct brs as [|br brs]; [exact None|]. destruct brs; [|exact None].
  destruct id.(ind_kelim) as [[| |]|] eqn:elimination;
    [exact None|exact None| |exact None].
  refine (Some {| sc_mdecl := md; sc_idecl := id; sc_cdecl := cd; sc_branch := br;
    sc_declared := _; sc_relevance := relevance; sc_elimination := _;
    sc_one_constructor := constructors; sc_one_branch := eq_refl |}).
  - apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
  - intro s. rewrite elimination. reflexivity.
Defined.

Definition singleton_guard_context Γ {ci p brs} (d : singleton_case_view ci p brs) :=
  Γ ,,, (case_branch_result ci d.(sc_mdecl) d.(sc_idecl) p d.(sc_branch) d.(sc_cdecl)).1.
Definition singleton_guard_left {ci p brs} (d : singleton_case_view ci p brs) c :=
  case_comparison_left ci d.(sc_mdecl) d.(sc_idecl) p d.(sc_branch) d.(sc_cdecl) p.(pindices) c.
Definition singleton_guard_right {ci p brs} (d : singleton_case_view ci p brs) :=
  (case_branch_result ci d.(sc_mdecl) d.(sc_idecl) p d.(sc_branch) d.(sc_cdecl)).2.
Definition singleton_reduct {ci p brs} (d : singleton_case_view ci p brs) c :=
  let cbty := case_branch_result ci d.(sc_mdecl) d.(sc_idecl) p d.(sc_branch) d.(sc_cdecl) in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let args := List.rev (make_projections ci_br c p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
    (cstr_branch_context ci.(ci_ind) d.(sc_mdecl) d.(sc_cdecl)) cbty.1 cbty.1) in
  iota_red 0 p args d.(sc_branch).

Lemma singleton_source_constraints (w : wf Σ) {Γ ci p c brs T} (d : singleton_case_view ci p brs)
    (typed : typing Σ Γ (tCase ci p c brs) T) :
    normal_case_constraints Σ ci p p.(psort) d.(sc_mdecl) d.(sc_idecl) *
    eq_context_upto_names d.(sc_branch).(bcontext)
      (cstr_branch_context ci.(ci_ind) d.(sc_mdecl) d.(sc_cdecl)).
Proof.
  destruct (ComputationalSoundness.annotated_case_parts typed) as [ps [md [id [declared [hp [hc [side branches]]]]]]].
  assert (md = d.(sc_mdecl) /\ id = d.(sc_idecl)) as [-> ->].
  { pose proof declared as hg. pose proof d.(sc_declared) as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'). intuition congruence. }
  split.
  - destruct side. subst ps. constructor; assumption || reflexivity.
  - destruct branches as [_ hall].
    assert (ctor : nth_error d.(sc_idecl).(ind_ctors) 0 = Some d.(sc_cdecl)).
    { rewrite d.(sc_one_constructor). reflexivity. }
    assert (branch : nth_error brs 0 = Some d.(sc_branch)).
    { exact (f_equal (fun bs => nth_error bs 0) d.(sc_one_branch)). }
    exact (All2i_nth_error hall ctor branch).1.
Qed.

Definition singleton_computational_data (w : wf Σ) {Γ ci p c brs T} (d : singleton_case_view ci p brs)
    (typed : typing Σ Γ (tCase ci p c brs) T) : irrelevant_case_data Σ Γ ci p c brs :=
  {| ic_mdecl := d.(sc_mdecl); ic_idecl := d.(sc_idecl); ic_cdecl := d.(sc_cdecl);
     ic_branch := d.(sc_branch); ic_declared := d.(sc_declared); ic_relevance := d.(sc_relevance);
     ic_elimination := d.(sc_elimination); ic_one_constructor := d.(sc_one_constructor);
     ic_one_branch := d.(sc_one_branch); ic_constraints := (singleton_source_constraints w d typed).1;
     ic_branch_context := (singleton_source_constraints w d typed).2 |}.

Lemma singleton_guard_typing {Γ ci p c brs T} (d : singleton_case_view ci p brs)
    (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥) :
    ∥ typing Σ (singleton_guard_context Γ d) (singleton_guard_left d c) (tSort p.(psort)) ∥ *
    ∥ typing Σ (singleton_guard_context Γ d) (singleton_guard_right d) (tSort p.(psort)) ∥ *
    ∥ typing Σ (singleton_guard_context Γ d) (tSort p.(psort)) (tSort (Sort.super p.(psort))) ∥.
Proof.
  assert (parts : ∥ typing Σ (singleton_guard_context Γ d) (singleton_guard_left d c) (tSort p.(psort)) *
    typing Σ (singleton_guard_context Γ d) (singleton_guard_right d) (tSort p.(psort)) ∥).
  { destruct wfΣ as [w], typed as [typed]. apply sq.
    pose proof (ComputationalCertification.certification_case_data_typing_from_source w
      (singleton_computational_data w d typed) typed) as data.
    exact data.2.2.2.2. }
  split; [split|].
  - exact (map_squash fst parts).
  - exact (map_squash snd parts).
  - destruct wfΣ as [w], parts as [[left right]]. apply sq.
    exact (type_Sort Σ _ _ (typing_wf_local left) (typing_wf_sort w left)).
Defined.

Lemma singleton_case_metadata_unique {Γ ci p c brs}
    (d : singleton_case_view ci p brs) (certified : C.irrelevant_case_data Σ Γ ci p c brs) :
  (certified.(C.ic_mdecl), certified.(C.ic_idecl), certified.(C.ic_cdecl), certified.(C.ic_branch)) =
  (d.(sc_mdecl), d.(sc_idecl), d.(sc_cdecl), d.(sc_branch)).
Proof.
  destruct wfΣ as [w].
  pose proof certified.(C.ic_declared) as actual.
  pose proof d.(sc_declared) as selected.
  unshelve eapply declared_inductive_to_gen in actual; tea.
  unshelve eapply declared_inductive_to_gen in selected; tea.
  destruct (declared_inductive_inj actual selected) as [same_md same_id].
  assert (same_cd : certified.(C.ic_cdecl) = d.(sc_cdecl)).
  { pose proof certified.(C.ic_one_constructor) as actual_cd.
    rewrite <- same_id in actual_cd. rewrite d.(sc_one_constructor) in actual_cd.
    now injection actual_cd. }
  assert (same_br : certified.(C.ic_branch) = d.(sc_branch)).
  { pose proof (eq_trans (eq_sym certified.(C.ic_one_branch)) d.(sc_one_branch)) as same.
    now injection same. }
  now rewrite same_md, same_id, same_cd, same_br.
Qed.

Definition singleton_guard_problem {Γ ci p c brs T} (d : singleton_case_view ci p brs)
    (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥) : view_problem :=
  {| problem_context := singleton_guard_context Γ d;
     problem_left := singleton_guard_left d c; problem_right := singleton_guard_right d;
     problem_type := tSort p.(psort); problem_sort := Sort.super p.(psort);
     problem_kind := CompareValue;
     problem_left_typed := (singleton_guard_typing d typed).1.1;
     problem_right_typed := (singleton_guard_typing d typed).1.2;
     problem_type_sorted := (singleton_guard_typing d typed).2 |}.

Lemma singleton_guard_certificates {Γ ci p c brs T}
    (d : singleton_case_view ci p brs) (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (certified : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
    (left : C.deep_type Σ (C.ic_context certified) (C.ic_left certified) nl certified.(C.ic_sort))
    (right : C.deep_type Σ (C.ic_context certified) (C.ic_right certified) nr certified.(C.ic_sort)) :
  exists (left' : C.deep_type Σ (singleton_guard_context Γ d) (singleton_guard_left d c) nl p.(psort))
    (right' : C.deep_type Σ (singleton_guard_context Γ d) (singleton_guard_right d) nr p.(psort)),
    comparison_certificate_size (pack_comparison_certificate left') =
      comparison_certificate_size (pack_comparison_certificate left) /\
    comparison_certificate_size (pack_comparison_certificate right') =
      comparison_certificate_size (pack_comparison_certificate right).
Proof.
  pose proof (singleton_case_metadata_unique d certified) as same.
  pose proof (singleton_guard_typing d typed).1.1 as [target_left].
  pose proof (singleton_guard_typing d typed).1.2 as [target_right].
  pose proof certified.(C.ic_left_typing) as source_left.
  destruct d, certified. cbn in same. noconf same.
  cbn [singleton_guard_context singleton_guard_left singleton_guard_right C.ic_context C.ic_left C.ic_right] in *.
  destruct wfΣ as [w], hNorm as [normalizes], hInj as [injective].
  pose proof (PCUICNormalComplete.sort_of_type_unique w normalizes injective source_left target_left) as sorts.
  apply normal_sort_eqb_spec in sorts.
  destruct (deep_type_reindex_sort w _ _ _ _ _ left target_left sorts) as [left' same_left].
  destruct (deep_type_reindex_sort w _ _ _ _ _ right target_right sorts) as [right' same_right].
  exists left', right'. split; assumption.
Qed.

(** Guard requests retain the two type certificates from the singleton
    reduction or neutral certificate, including universe transport. *)
Definition singleton_guard_bound Γ t (bound : nat) : Prop :=
  match t with
  | tCase ci p c brs => forall (d : singleton_case_view ci p brs) T
      (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥),
      exists nl nr
        (left : C.deep_type Σ (singleton_guard_context Γ d) (singleton_guard_left d c) nl p.(psort))
        (right : C.deep_type Σ (singleton_guard_context Γ d) (singleton_guard_right d) nr p.(psort)),
        comparison_certificate_size (pack_comparison_certificate left) +
          comparison_certificate_size (pack_comparison_certificate right) < bound
  | _ => True
  end.

Lemma singleton_guard_bound_weaken Γ t small large :
  singleton_guard_bound Γ t small -> small <= large -> singleton_guard_bound Γ t large.
Proof.
  destruct t; cbn [singleton_guard_bound]; try exact (fun _ _ => I).
  intros covered lower d T typed. destruct (covered d T typed) as [nl [nr [left [right bound]]]].
  exists nl, nr, left, right. lia.
Qed.

Lemma singleton_guard_bound_recursive Γ ds idx args bound :
  singleton_guard_bound Γ (mkApps (tFix ds idx) args) bound /\
  singleton_guard_bound Γ (mkApps (tCoFix ds idx) args) bound.
Proof.
  split.
  all: match goal with |- singleton_guard_bound _ ?t _ => destruct t eqn:shape end.
  all: try exact I.
  all: exfalso; pose proof (f_equal head shape) as heads;
    rewrite head_mkApps in heads; cbn in heads; discriminate heads.
Qed.

Lemma singleton_guard_bound_pair {Γ ci p c brs}
    (data : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
    (left : C.deep_type Σ (C.ic_context data) (C.ic_left data) nl data.(C.ic_sort))
    (right : C.deep_type Σ (C.ic_context data) (C.ic_right data) nr data.(C.ic_sort)) bound :
  comparison_certificate_size (pack_comparison_certificate left) +
    comparison_certificate_size (pack_comparison_certificate right) < bound ->
  singleton_guard_bound Γ (tCase ci p c brs) bound.
Proof.
  intros lower d T typed.
  destruct (singleton_guard_certificates d typed data nl nr left right)
    as [left' [right' [same_left same_right]]].
  exists nl, nr, left', right'. now rewrite same_left, same_right.
Qed.

Lemma singleton_case_declared_irrelevant {ci p brs md id}
    (d : singleton_case_view ci p brs) (declared : declared_inductive Σ ci.(ci_ind) md id) :
    id.(ind_relevance) = Irrelevant.
Proof.
  destruct wfΣ as [w].
  pose proof d.(sc_declared) as selected.
  unshelve eapply declared_inductive_to_gen in selected; tea.
  unshelve eapply declared_inductive_to_gen in declared; tea.
  destruct (declared_inductive_inj selected declared) as [_ ->]. exact d.(sc_relevance).
Qed.

Definition singleton_guard_requests j (normal : C.certified_derivation Σ j) : Prop :=
  let bound := comparison_certificate_size (pack_comparison_certificate normal) in
  match j with
  | C.nj_step Γ t _ | C.nj_whne Γ t | C.nj_whnf Γ t
  | C.nj_red_type Γ t _ _ | C.nj_red_term Γ t _ _ _
  | C.nj_type Γ t _ _ | C.nj_neutral Γ t _ _ _ => singleton_guard_bound Γ t bound
  | C.nj_red Γ t u => forall extra, singleton_guard_bound Γ u extra ->
      singleton_guard_bound Γ t (bound + extra)
  | C.nj_normal Γ t _ _ _ s => Sort.is_sprop s = false -> singleton_guard_bound Γ t bound
  | _ => True
  end.

Lemma retained_singleton_guard_requests j (normal : C.certified_derivation Σ j) :
  singleton_guard_requests j normal.
Proof.
  induction normal; cbn [singleton_guard_requests] in *; try exact I.
  all: try solve [apply (proj1 (singleton_guard_bound_recursive _ _ _ _ _))].
  all: try solve [apply (proj2 (singleton_guard_bound_recursive _ _ _ _ _))].
  all: try solve [intro impossible; discriminate impossible].
  all: try solve [intros selected T0 typed;
    match goal with declared : declared_inductive _ _ _ _ |- _ =>
      pose proof (singleton_case_declared_irrelevant selected declared); congruence
    end].
  all: try solve [intros selected T0 typed;
    pose proof selected.(sc_one_branch) as impossible; discriminate impossible].
  all: try solve [intros selected T0 typed;
    match goal with empty : ?brs = [] |- _ =>
      pose proof (eq_trans (eq_sym empty) selected.(sc_one_branch)) as impossible;
      discriminate impossible
    end].
  all: try solve [
    match goal with
    | left : C.certified_derivation Σ (C.nj_type (C.ic_context ?data) (C.ic_left ?data) ?nl _),
      right : C.certified_derivation Σ (C.nj_type (C.ic_context ?data) (C.ic_right ?data) ?nr _) |- _ =>
      eapply (singleton_guard_bound_pair data nl nr left right)
    end;
    cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2]; lia].
  - intros extra endpoint. eapply singleton_guard_bound_weaken; [exact endpoint|].
    cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2]. lia.
  - intros extra endpoint. eapply singleton_guard_bound_weaken; [exact IHnormal1|].
    cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2]. lia.
  - eapply singleton_guard_bound_weaken; [exact IHnormal|].
    cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2]. lia.
  - eapply singleton_guard_bound_weaken; [exact (IHnormal1 _ IHnormal2)|].
    cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2]. lia.
  - eapply singleton_guard_bound_weaken; [exact (IHnormal1 _ IHnormal2)|].
    cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2]. lia.
  - eapply singleton_guard_bound_weaken; [exact IHnormal1|].
    cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2]. lia.
  - intro nonproof. eapply singleton_guard_bound_weaken; [exact IHnormal2|].
    cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2]. lia.
  - eapply singleton_guard_bound_weaken; [exact IHnormal1|].
    cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
      certified_derivation_size C.certified_derivation_rec projT1 projT2]. lia.
Qed.

Lemma singleton_guard_bound_request {Γ ci p c brs T}
    (d : singleton_case_view ci p brs)
    (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥) bound :
  singleton_guard_bound Γ (tCase ci p c brs) bound ->
  exists certificate, view_problem_represents (singleton_guard_problem d typed) certificate /\
    comparison_certificate_size certificate < bound.
Proof.
  intros covered. destruct (covered d T typed) as [nl [nr [left [right smaller]]]].
  exists (pack_comparison_certificate left). split; [|lia].
  right. exists p.(psort). split; [reflexivity|]. exists nl, left. reflexivity.
Qed.

Lemma singleton_contraction_certificate {Γ ci p c brs T} (d : singleton_case_view ci p brs)
    (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (fields : constructor_fields_are_proofs d.(sc_cdecl) = true)
    (guard : ∥ cumulSpec0 typing Σ (singleton_guard_context Γ d) Conv
      (singleton_guard_left d c) (singleton_guard_right d) (tSort p.(psort)) ∥) :
    ∥ C.whred1 Σ Γ (tCase ci p c brs) (singleton_reduct d c) ∥ *
    ∥ typing Σ Γ (singleton_reduct d c) T *
      cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (singleton_reduct d c) T ∥.
Proof.
  split.
  - destruct wfΣ as [w], hInj as [inj], hNorm as [normalizes], hComparison as [comparison], typed as [typed], guard as [guard].
    apply sq.
    pose (raw := singleton_computational_data w d typed).
    pose (parts := ComputationalCertification.certification_case_data_typing_from_source w raw typed).
    pose (certified := ComputationalCertification.certified_case_data raw parts).
    pose (left := C.ic_left_typing certified). pose (right := C.ic_right_typing certified).
    pose (sorted := type_Sort Σ _ _ (typing_wf_local left) (typing_wf_sort w left)).
    destruct (@C.deep_type_normalization_in cf gc Σ normalizes _ _ _ _ left sorted) as [nS [nl normal_left]].
    destruct (@C.deep_type_normalization_in cf gc Σ normalizes _ _ _ _ right sorted) as [mS [nr normal_right]].
    pose (hl := PCUICNormalComplete.deep_normal_sort_type w normal_left).
    pose (hr := PCUICNormalComplete.deep_normal_sort_type w normal_right).
    exact (C.dn_iota_irrel Σ Γ ci p c brs certified nl nr hl hr
      (normal_case_guard_intro _ _ _ _ fields
      (PCUICNormalComplete.type_comparison_complete_of_conversion w normalizes inj
        (joint_steps_certified_neutral_app w normalizes inj comparison) guard _ _ _ _ hl hr))).
  - destruct wfΣ as [w], typed as [typed], guard as [guard]. apply sq.
    pose (raw := singleton_computational_data w d typed).
    pose proof (ComputationalSoundness.irrelevant_iota_step_comparison_sound w raw fields guard typed) as converted.
    exact ((cumul_typing w _ _ _ _ _ converted).2, converted).
Defined.

(** A guard decision is supplied independently of head reduction. An
    undecided guard does not contract the match or certify it as neutral. *)
Definition guarded_case_head_step_using (compare_guard : typed_view_attempt) : typed_head_stepper.
Proof.
  intros Γ t T typed.
  refine (match t as t0 return ∥ typing Σ Γ t0 T ∥ ->
      option ({ u : term & ∥ C.whred1 Σ Γ t0 u ∥ *
        ∥ typing Σ Γ u T * cumulSpec0 typing Σ Γ Conv t0 u T ∥ }) with
    | tCase ci p c brs => fun typed => _
    | _ => fun _ => None
    end typed).
  destruct (singleton_case_dec ci p brs) as [data|]; [|exact None].
  destruct (constructor_fields_are_proofs data.(sc_cdecl)) eqn:fields; [|exact None].
  destruct (singleton_guard_typing data typed) as [[left right] sorted].
  destruct (compare_guard _ _ _ _ _ left right sorted) as [[guard|e no]|];
    [|exact None|exact None].
  exact (Some (existT _ (singleton_reduct data c)
    (singleton_contraction_certificate data typed fields guard))).
Defined.

Definition head_frame_type (frame : shallow_frame) : term :=
  match frame with
  | ShallowApp na sa sb A B _ => tProd na sa sb A B
  | ShallowProj pr inst pars _ => tInd pr.(proj_ind) inst pars
  | ShallowCase ci p _ => tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))
  end.

Lemma head_frame_focus_typing {Γ frame c T}
    (typed : ∥ typing Σ Γ (plug_frame frame c) T ∥) :
    ∥ typing Σ Γ c (head_frame_type frame) ∥.
Proof.
  destruct frame; cbn in *.
  - exact (app_head wfΣ typed).
  - destruct wfΣ as [w], typed as [typed]. apply sq.
    destruct (PCUICAnnotatedProjection.annotated_projection_inversion typed)
      as [md [id [cd [pd [hd [cu [hc rest]]]]]]]. exact hc.
  - destruct typed as [typed]. apply sq.
    destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [hd [hp [hc rest]]]]]]. exact hc.
Qed.

Lemma head_frame_judgement {Γ frame c c' T}
    (typed : ∥ typing Σ Γ (plug_frame frame c) T ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv c c' (head_frame_type frame) ∥) :
    ∥ typing Σ Γ (plug_frame frame c') T *
      cumulSpec0 typing Σ Γ Conv (plug_frame frame c) (plug_frame frame c') T ∥.
Proof.
  destruct wfΣ as [w], typed as [typed], converted as [converted]. apply sq.
  assert (conv : cumulSpec0 typing Σ Γ Conv (plug_frame frame c) (plug_frame frame c') T).
  { destruct frame; cbn in *.
    - exact (ComputationalSoundness.app_head_comparison_sound w typed converted).
    - apply (ComputationalSoundness.projection_scrutinee_comparison_sound w typed).
      intros A hc. exact (conversion_retype w converted hc).
    - apply (ComputationalSoundness.case_scrutinee_comparison_sound w typed).
      intros A hc. exact (conversion_retype w converted hc). }
  exact ((cumul_typing w _ _ _ _ _ conv).2, conv).
Qed.

Definition lift_guarded_head_step {Γ frame c c' T}
    (typed : ∥ typing Σ Γ (plug_frame frame c) T ∥)
    (step : ∥ C.whred1 Σ Γ c c' ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv c c' (head_frame_type frame) ∥) :
    option (∥ C.whred1 Σ Γ (plug_frame frame c) (plug_frame frame c') ∥ *
      ∥ typing Σ Γ (plug_frame frame c') T *
        cumulSpec0 typing Σ Γ Conv (plug_frame frame c) (plug_frame frame c') T ∥).
Proof.
  refine (match frame as f return ∥ typing Σ Γ (plug_frame f c) T ∥ ->
      ∥ cumulSpec0 typing Σ Γ Conv c c' (head_frame_type f) ∥ ->
      option (∥ C.whred1 Σ Γ (plug_frame f c) (plug_frame f c') ∥ *
        ∥ typing Σ Γ (plug_frame f c') T *
          cumulSpec0 typing Σ Γ Conv (plug_frame f c) (plug_frame f c') T ∥) with
    | ShallowApp na sa sb A B a => fun typed converted => Some (_, head_frame_judgement typed converted)
    | ShallowProj pr inst pars s => fun typed converted => Some (_, head_frame_judgement typed converted)
    | ShallowCase ci p brs => fun typed converted => _
    end typed converted).
  - destruct step as [step]. exact (sq (C.dn_step_app Σ Γ na sa sb A B c c' a step)).
  - destruct step as [step]. exact (sq (C.dn_step_proj Σ Γ pr inst pars s c c' step)).
  - destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup; [|exact None].
    destruct id.(ind_relevance) eqn:relevance; [|exact None].
    refine (Some (_, head_frame_judgement typed converted)).
    pose proof (head_frame_focus_typing (frame := ShallowCase ci p brs) typed) as focus.
    destruct focus as [focus], step as [step]. apply sq.
    refine (C.dn_step_case Σ Γ ci p c c' brs _ md id _ relevance focus step).
    apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

Definition guarded_search_result Γ t := forall T, ∥ typing Σ Γ t T ∥ ->
  option ({ u : term & ∥ C.whred1 Σ Γ t u ∥ *
    ∥ typing Σ Γ u T * cumulSpec0 typing Σ Γ Conv t u T ∥ }).

Definition guarded_fix_argument_step Γ t
    (later : forall u, size u < size t -> guarded_search_result Γ u) : guarded_search_result Γ t.
Proof.
  intros T typed.
  destruct (decompose_app t) as [h args] eqn:spine. destruct h.
  all: tryif lazymatch goal with
    | [ spine : decompose_app ?source = (tFix _ _, _) |- _ ] => idtac
    | _ => fail end then idtac else exact None.
  destruct (unfold_fix mfix idx) as [[narg fn]|] eqn:unfolding; [|exact None].
  destruct (nth_error args narg) as [a|] eqn:selected; [|exact None].
  destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Relevant) as [rel|]; [|exact None].
  assert (shape : t = mkApps (tFix mfix idx) args).
  { pose proof (mkApps_decompose_app t) as shape. now rewrite spine in shape. }
  assert (argument : ∥ typing Σ Γ a.(aa_arg) a.(aa_dom) * typing Σ Γ a.(aa_dom) (tSort a.(aa_sdom)) ∥).
  { destruct typed as [typed]. apply sq. rewrite shape in typed.
    exact (ComputationalSoundness.annotated_mkApps_argument typed selected). }
  assert (smaller : size a.(aa_arg) < size t).
  { rewrite shape, size_mkApps.
    pose proof (nth_error_size (annot_size size) selected) as bound.
    unfold annot_size in bound |- *. lia. }
  destruct (later a.(aa_arg) smaller a.(aa_dom) (map_squash fst argument)) as [[a' [step judgement]]|];
    [|exact None].
  pose (pre := firstn narg args). pose (suffix := skipn (S narg) args).
  pose (target := mkApps (tFix mfix idx)
    (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) a' :: suffix)).
  refine (Some (existT _ target (_, _))).
  - destruct step as [step], argument as [[ha hA]]. apply sq.
    rewrite shape, (head_argument_split args narg a selected). unfold target.
    refine (C.dn_fix_arg Σ Γ mfix idx pre a suffix a' narg fn a.(aa_dom) unfolding _ ha _ step).
    + unfold pre. rewrite length_firstn. apply Nat.min_l.
      pose proof (nth_error_Some_length selected). lia.
    + exists a.(aa_sdom). exact (hA, box rel).
  - destruct wfΣ as [w], typed as [typed], judgement as [[ha' converted]]. apply sq.
    rewrite shape, (head_argument_split args narg a selected) in typed |- *.
    assert (conv : cumulSpec0 typing Σ Γ Conv
      (mkApps (tFix mfix idx) (pre ++ a :: suffix)) target T).
    { apply (ComputationalSoundness.mkApps_argument_comparison_sound w typed).
      intros A ha. exact (conversion_retype w converted ha). }
    exact ((cumul_typing w _ _ _ _ _ conv).2, conv).
Defined.

(** The guarded search descends into the relevant matched argument of a
    quotient eliminator spine, as it does into the recursive argument of a
    fixpoint; the contraction itself is performed by the ordinary step. *)
Definition guarded_quot_argument_step Γ t
    (later : forall u, size u < size t -> guarded_search_result Γ u) : guarded_search_result Γ t.
Proof.
  intros T typed.
  destruct (decompose_app t) as [h args] eqn:spine. destruct h.
  all: tryif lazymatch goal with
    | [ spine : decompose_app ?source = (tConst _ _, _) |- _ ] => idtac
    | _ => fail end then idtac else exact None.
  destruct (lookup_constant Σ k) as [decl|] eqn:lookup; [|exact None].
  assert (declared : declared_constant Σ k decl).
  { apply declared_constant_from_gen. exact (lookup_constant_declared_gen lookup). }
  assert (shape : t = mkApps (tConst k ui) args).
  { pose proof (mkApps_decompose_app t) as shape. now rewrite spine in shape. }
  destruct (cst_quot decl) as [[]|] eqn:kind; [exact None|exact None| | |exact None].
  - destruct args as [|n1 [|n2 [|n3 [|n4 [|n5 [|n6 [|n7 args]]]]]]];
      [exact None|exact None|exact None|exact None|exact None|exact None| |exact None].
    destruct (Classes.eq_dec (relevance_of_sort n6.(aa_sdom)) Relevant) as [rel|]; [|exact None].
    assert (argument : ∥ typing Σ Γ n6.(aa_arg) n6.(aa_dom) * typing Σ Γ n6.(aa_dom) (tSort n6.(aa_sdom)) ∥).
    { destruct typed as [typed]. apply sq. rewrite shape in typed.
      exact (ComputationalSoundness.annotated_mkApps_argument typed (n := 5) eq_refl). }
    assert (smaller : size n6.(aa_arg) < size t).
    { rewrite shape, size_mkApps. cbn. unfold annot_size. lia. }
    destruct (later n6.(aa_arg) smaller n6.(aa_dom) (map_squash fst argument)) as [[a' [step judgement]]|];
      [|exact None].
    refine (Some (existT _ (mkApps (tConst k ui)
      [n1; n2; n3; n4; n5; mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod) a']) (_, _))).
    + destruct step as [step], argument as [[ha hA]]. apply sq. rewrite shape.
      refine (C.dn_quot_lift_arg Σ Γ k ui decl n1 n2 n3 n4 n5 n6 a' n6.(aa_dom) declared kind ha _ step).
      exists n6.(aa_sdom). exact (hA, box rel).
    + destruct wfΣ as [w], typed as [typed], judgement as [[ha' converted]]. apply sq.
      rewrite shape in typed |- *.
      assert (conv : cumulSpec0 typing Σ Γ Conv (mkApps (tConst k ui) [n1; n2; n3; n4; n5; n6])
        (mkApps (tConst k ui)
          [n1; n2; n3; n4; n5; mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod) a']) T).
      { apply (ComputationalSoundness.mkApps_argument_comparison_sound w
          (pre := [n1; n2; n3; n4; n5]) (suffix := []) typed).
        intros A ha. exact (conversion_retype w converted ha). }
      exact ((cumul_typing w _ _ _ _ _ conv).2, conv).
  - destruct args as [|n1 [|n2 [|n3 [|n4 [|n5 [|n6 args]]]]]];
      [exact None|exact None|exact None|exact None|exact None| |exact None].
    destruct (Classes.eq_dec (relevance_of_sort n5.(aa_sdom)) Relevant) as [rel|]; [|exact None].
    assert (argument : ∥ typing Σ Γ n5.(aa_arg) n5.(aa_dom) * typing Σ Γ n5.(aa_dom) (tSort n5.(aa_sdom)) ∥).
    { destruct typed as [typed]. apply sq. rewrite shape in typed.
      exact (ComputationalSoundness.annotated_mkApps_argument typed (n := 4) eq_refl). }
    assert (smaller : size n5.(aa_arg) < size t).
    { rewrite shape, size_mkApps. cbn. unfold annot_size. lia. }
    destruct (later n5.(aa_arg) smaller n5.(aa_dom) (map_squash fst argument)) as [[a' [step judgement]]|];
      [|exact None].
    refine (Some (existT _ (mkApps (tConst k ui)
      [n1; n2; n3; n4; mk_app_annot n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod) a']) (_, _))).
    + destruct step as [step], argument as [[ha hA]]. apply sq. rewrite shape.
      refine (C.dn_quot_ind_arg Σ Γ k ui decl n1 n2 n3 n4 n5 a' n5.(aa_dom) declared kind ha _ step).
      exists n5.(aa_sdom). exact (hA, box rel).
    + destruct wfΣ as [w], typed as [typed], judgement as [[ha' converted]]. apply sq.
      rewrite shape in typed |- *.
      assert (conv : cumulSpec0 typing Σ Γ Conv (mkApps (tConst k ui) [n1; n2; n3; n4; n5])
        (mkApps (tConst k ui)
          [n1; n2; n3; n4; mk_app_annot n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod) a']) T).
      { apply (ComputationalSoundness.mkApps_argument_comparison_sound w
          (pre := [n1; n2; n3; n4]) (suffix := []) typed).
        intros A ha. exact (conversion_retype w converted ha). }
      exact ((cumul_typing w _ _ _ _ _ conv).2, conv).
Defined.

Definition head_frame_allows_step (frame : shallow_frame) : bool :=
  match frame with
  | ShallowCase ci _ _ =>
      match lookup_inductive Σ ci.(ci_ind) with
      | Some (_, id) => match id.(ind_relevance) with Relevant => true | Irrelevant => false end
      | None => false
      end
  | _ => true
  end.

Definition guarded_head_search_body_using (compare_guard : typed_view_attempt) Γ t
    (later : forall u, size u < size t -> guarded_search_result Γ u) : guarded_search_result Γ t.
Proof.
  intros T typed.
  destruct (guarded_case_head_step_using compare_guard Γ t T typed) as [step|]; [exact (Some step)|].
  destruct (guarded_fix_argument_step Γ t later T typed) as [step|]; [exact (Some step)|].
  destruct (guarded_quot_argument_step Γ t later T typed) as [step|]; [exact (Some step)|].
  destruct t.
  1-4: exact None.
  1: {
    rename s into c, s' into c', t into X.
    destruct (normal_sort_eqb Σ c c') eqn:stuck; [exact None|].
    assert (notup : match X with tUp _ _ _ => False | _ => True end + True) by (destruct X; try (left; exact I); right; exact I).
    destruct notup as [notup|]; [|exact None].
    pose proof (map_squash (fun h => fst (PCUICConversionBoundary.inversion_tUp h)) typed) as typedX.
    destruct (later X ltac:(cbn; lia) (tSort c) typedX) as [[X' [step judgement]]|]; [|exact None].
    refine (Some (existT _ (tUp c c' X') (_, _))).
    - destruct step as [step]. apply sq. refine (C.dn_step_up Σ Γ c c' X X' stuck _ step). clear -notup. destruct X; try exact I; exact notup.
    - destruct wfΣ as [w], typed as [typed], judgement as [[hX' converted]]. apply sq.
      destruct (PCUICConversionBoundary.inversion_tUp typed) as [hX [ws' leq]].
      assert (conv : cumulSpec0 typing Σ Γ Conv (tUp c c' X) (tUp c c' X') (tSort c')).
      { pose proof (typing_wf_sort w hX) as wsc. apply cumul_Up; first [assumption|reflexivity]. }
      pose proof (conversion_retype w conv typed) as conv'.
      exact ((cumul_typing w _ _ _ _ _ conv').2, conv'). }
  all: tryif lazymatch type of typed with
    | ∥ typing _ _ (tApp _ _ _ _ _ _ _) _ ∥ => idtac
    | ∥ typing _ _ (tProj _ _ _ _ _) _ ∥ => idtac
    | ∥ typing _ _ (tCase _ _ _ _) _ ∥ => idtac
    | _ => fail end then idtac else exact None.
  all: match type of typed with
    | ∥ typing _ _ (tApp ?na ?sa ?sb ?A ?B ?f ?a) _ ∥ =>
        pose (frame := ShallowApp na sa sb A B a); pose (focus := f)
    | ∥ typing _ _ (tProj ?pr ?inst ?pars ?s ?c) _ ∥ =>
        pose (frame := ShallowProj pr inst pars s); pose (focus := c)
    | ∥ typing _ _ (tCase ?ci ?p ?c ?brs) _ ∥ =>
        pose (frame := ShallowCase ci p brs); pose (focus := c)
    end.
  all: refine (if head_frame_allows_step frame then _ else None).
  all: destruct (later focus ltac:(unfold focus; cbn; lia) (head_frame_type frame)
    (head_frame_focus_typing (frame := frame) typed)) as [[u [step judgement]]|]; [|exact None].
  all: exact (option_map (fun lifted => existT _ (plug_frame frame u) lifted)
    (lift_guarded_head_step (frame := frame) (c := focus) typed step (map_squash snd judgement))).
Defined.

Definition guarded_head_search_using (compare_guard : typed_view_attempt) Γ :=
  @Fix term (ltof term size) (Acc_intro_generator 1000 (well_founded_ltof term size))
    (guarded_search_result Γ) (guarded_head_search_body_using compare_guard Γ).

(** Ordinary reduction searches the spine once. If it finds no step, the
    guard search walks the same spine without restarting ordinary reduction
    at each prefix. *)
Definition guarded_head_step_using (compare_guard : typed_view_attempt) : typed_head_stepper :=
  fun Γ t T typed =>
    match view_head_step t typed with
    | Some step => Some step
    | None => guarded_head_search_using compare_guard Γ t T typed
    end.

Lemma singleton_stuck_certificate {Γ ci p c brs T} (d : singleton_case_view ci p brs)
    (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (different : constructor_fields_are_proofs d.(sc_cdecl) = true -> ∥ cumulSpec0 typing Σ (singleton_guard_context Γ d) Conv
      (singleton_guard_left d c) (singleton_guard_right d) (tSort p.(psort)) ∥ -> False) :
    ∥ C.whne Σ Γ (tCase ci p c brs) ∥.
Proof.
  destruct wfΣ as [w], hInj as [inj], hNorm as [normalizes], hComparison as [comparison], typed as [typed].
  apply sq.
  pose (raw := singleton_computational_data w d typed).
  pose (parts := ComputationalCertification.certification_case_data_typing_from_source w raw typed).
  pose (certified := ComputationalCertification.certified_case_data raw parts).
  pose (left := C.ic_left_typing certified). pose (right := C.ic_right_typing certified).
  pose (sorted := type_Sort Σ _ _ (typing_wf_local left) (typing_wf_sort w left)).
  destruct (@C.deep_type_normalization_in cf gc Σ normalizes _ _ _ _ left sorted) as [nS [nl normal_left]].
  destruct (@C.deep_type_normalization_in cf gc Σ normalizes _ _ _ _ right sorted) as [mS [nr normal_right]].
  assert (unequal : normal_case_guard Σ (C.ic_cdecl certified) nl nr = false).
  { change (constructor_fields_are_proofs d.(sc_cdecl) && normal_form_eqb Σ nl nr = false).
    destruct (constructor_fields_are_proofs d.(sc_cdecl)) eqn:fields; [|reflexivity].
    cbn. destruct (normal_form_eqb Σ nl nr) eqn:equal; [|reflexivity]. exfalso. apply (different eq_refl). apply sq.
    exact ((certified_normal_comparison_iff_from_injectivity w normalizes inj comparison
      normal_left normal_right).1 equal). }
  exact (C.dn_whne_case_irrel Σ Γ ci p c brs certified nl nr
    (PCUICNormalComplete.deep_normal_sort_type w normal_left)
    (PCUICNormalComplete.deep_normal_sort_type w normal_right) unequal).
Qed.

Definition guarded_singleton_neutral_using (compare_guard : typed_view_attempt) Γ t T
    (typed : ∥ typing Σ Γ t T ∥) : option (∥ C.whne Σ Γ t ∥).
Proof.
  refine (match t as t0 return ∥ typing Σ Γ t0 T ∥ -> option (∥ C.whne Σ Γ t0 ∥) with
    | tCase ci p c brs => fun typed => _
    | _ => fun _ => None
    end typed).
  destruct (singleton_case_dec ci p brs) as [data|]; [|exact None].
  destruct (constructor_fields_are_proofs data.(sc_cdecl)) eqn:fields.
  2: { refine (Some (singleton_stuck_certificate data typed _)). intros impossible _. congruence. }
  destruct (singleton_guard_typing data typed) as [[left right] sorted].
  destruct (compare_guard _ _ _ _ _ left right sorted) as [[guard|e no]|];
    [exact None| |exact None].
  exact (Some (singleton_stuck_certificate data typed (fun _ => no))).
Defined.

Definition guarded_neutral_result Γ t := forall T, ∥ typing Σ Γ t T ∥ -> option (∥ C.whne Σ Γ t ∥).

Definition guarded_fix_neutral Γ t
    (later : forall u, size u < size t -> guarded_neutral_result Γ u) : guarded_neutral_result Γ t.
Proof.
  intros T typed.
  destruct (decompose_app t) as [h args] eqn:spine. destruct h.
  all: tryif lazymatch goal with
    | [ spine : decompose_app ?source = (tFix _ _, _) |- _ ] => idtac
    | _ => fail end then idtac else exact None.
  destruct (unfold_fix mfix idx) as [[narg fn]|] eqn:unfolding; [|exact None].
  destruct (nth_error args narg) as [a|] eqn:selected; [|exact None].
  assert (shape : t = mkApps (tFix mfix idx) args).
  { pose proof (mkApps_decompose_app t) as shape. now rewrite spine in shape. }
  assert (argument : ∥ typing Σ Γ a.(aa_arg) a.(aa_dom) ∥).
  { destruct typed as [typed]. apply sq. rewrite shape in typed.
    exact (ComputationalSoundness.annotated_mkApps_argument typed selected).1. }
  assert (smaller : size a.(aa_arg) < size t).
  { rewrite shape, size_mkApps. pose proof (nth_error_size (annot_size size) selected) as bound.
    unfold annot_size in bound |- *. lia. }
  destruct (later a.(aa_arg) smaller a.(aa_dom) argument) as [head|]; [|exact None].
  refine (Some _). destruct head as [head]. apply sq. rewrite shape.
  refine (C.dn_whne_fix_stuck Σ Γ mfix idx args narg fn a.(aa_arg) unfolding _ head).
  rewrite nth_error_map, selected. reflexivity.
Defined.

(** The matched argument of a quotient eliminator is a neutral position: the
    eliminator head is a constant spine of five (four) nodes, which has no
    position of its own, so a guard under the argument is found there. *)
Lemma quot_eliminator_headb_head f :
  quot_eliminator_headb Σ f = true -> exists c u, head f = tConst c u.
Proof.
  unfold quot_eliminator_headb, head. destruct (decompose_app f) as [h l]. cbn.
  destruct h; cbn; try discriminate. intros _. eexists _, _. reflexivity.
Qed.
Lemma quot_eliminator_headb_nonfix f :
  quot_eliminator_headb Σ f = true -> PCUICNormalSyntax.isFixApp f = false.
Proof.
  intro elim. destruct (quot_eliminator_headb_head f elim) as [c [u heads]].
  unfold PCUICNormalSyntax.isFixApp. rewrite heads. reflexivity.
Qed.
Lemma quot_eliminator_headb_mkApps c u l :
  quot_eliminator_headb Σ (mkApps (tConst c u) l) =
  match quot_kind_of Σ (tConst c u) with
  | Some QuotLift => #|l| =? 5 | Some QuotInd => #|l| =? 4 | _ => false end.
Proof. unfold quot_eliminator_headb. rewrite decompose_app_mkApps; reflexivity. Qed.
Lemma mkApps_tApp_inv h args na sa sb A B f a :
  isApp h = false -> mkApps h args = tApp na sa sb A B f a ->
  exists args', args = args' ++ [mk_app_annot na sa sb A B a] /\ f = mkApps h args'.
Proof.
  intros nonapp. destruct args as [|x args _] using rev_ind.
  - cbn. intro same. subst h. discriminate nonapp.
  - rewrite mkApps_app. cbn. unfold mkApp. intro same.
    injection same as e1 e2 e3 e4 e5 e6 e7. subst.
    exists args. split; [|reflexivity]. destruct x. reflexivity.
Qed.
Lemma quot_eliminator_whne_irrel Γ f na sa sb A B a Tq :
  quot_eliminator_headb Σ f = true -> typing Σ Γ a Tq -> is_irrelevant typing Σ Γ Tq ->
  C.whne Σ Γ (tApp na sa sb A B f a).
Proof.
  intros elim ha irr.
  destruct (quot_eliminator_headb_inv f elim)
    as [c [u [decl [d [[n1 [n2 [n3 [n4 [n5 [ef k]]]]]]|[n1 [n2 [n3 [n4 [ef k]]]]]]]]]]; subst f.
  - exact (C.dn_whne_quot_lift_irrel Σ Γ c u decl n1 n2 n3 n4 n5 (mk_app_annot na sa sb A B a) Tq d k ha irr).
  - exact (C.dn_whne_quot_ind_irrel Σ Γ c u decl n1 n2 n3 n4 (mk_app_annot na sa sb A B a) Tq d k ha irr).
Qed.
Lemma eliminator_head_no_step Γ f f' :
  quot_eliminator_headb Σ f = true -> C.certified_derivation Σ (C.nj_step Γ f f') -> False.
Proof.
  intros elim step. destruct wfΣ as [w].
  destruct (quot_eliminator_headb_inv f elim)
    as [c [u [decl [d [[n1 [n2 [n3 [n4 [n5 [ef k]]]]]]|[n1 [n2 [n3 [n4 [ef k]]]]]]]]]]; subst f.
  all: destruct (PCUICNormalComplete.normal_derivation_step_quot _ step c u _ decl eq_refl d
    (fun d' hd' => PCUICNormalComplete.declared_constant_unique w d hd')
    (PCUICNormalComplete.quot_constant_body w d k))
    as [m [[[hk hm]|[hk hm]] [arg [[hnth _] _]]]]; subst m; cbn in hnth; first [discriminate hnth|congruence].
Qed.
(** A Quot.mk spine is stuck: a bodyless constant spine steps only through
    the quotient eliminator rules, whose kinds differ from QuotMk. *)
Lemma quot_mk_spine_no_step Γ a a' :
  C.certified_derivation Σ (C.nj_step Γ a a') -> quot_mk_spineb Σ a = false.
Proof.
  intro step. destruct (quot_mk_spineb Σ a) eqn:spine; [exfalso|reflexivity].
  destruct wfΣ as [w]. unfold quot_mk_spineb in spine.
  pose proof (mkApps_decompose_app a) as shape.
  destruct (decompose_app a) as [h l]. cbn in shape.
  destruct h; try discriminate spine. unfold quot_kind_of in spine.
  destruct (lookup_constant Σ k) as [decl|] eqn:lookup; [|discriminate spine].
  destruct (cst_quot decl) as [[]|] eqn:kind; try discriminate spine.
  assert (d : declared_constant Σ k decl).
  { apply declared_constant_from_gen. exact (lookup_constant_declared_gen lookup). }
  rewrite shape in step.
  destruct (PCUICNormalComplete.normal_derivation_step_quot _ step k ui l decl eq_refl d
    (fun d' hd' => PCUICNormalComplete.declared_constant_unique w d hd')
    (PCUICNormalComplete.quot_constant_body w d kind))
    as [m [[[hk hm]|[hk hm]] _]]; congruence.
Qed.

Lemma relevant_argument_nonproof Γ a A sA Targ :
  typing Σ Γ a A -> typing Σ Γ A (tSort sA) -> typing Σ Γ a Targ ->
  is_relevant typing Σ Γ Targ -> Sort.is_sprop sA = false.
Proof.
  intros argument sorted inferred [s [sortedT [relevance]]].
  destruct wfΣ as [w], hNorm as [norm], hInj as [inj].
  pose proof (PCUICNormalComplete.chain_sort_indices w norm inj
    (typing_unique w Γ _ _ _ inferred argument) sortedT sorted) as sorts.
  destruct s, sA; cbn in sorts; try contradiction; try reflexivity; cbv in relevance; discriminate.
Qed.
Lemma sprop_irrelevant (s : sort) : Sort.is_sprop s = true -> isSortRel s Irrelevant.
Proof. destruct s; intro proof; [reflexivity|discriminate proof|discriminate proof]. Qed.

(** A quotient eliminator applied to its matched argument is neutral when the
    argument is a proof, or when the argument is neutral and not a [Quot.mk]
    spine; the argument is searched by the measured recursion. *)
Definition guarded_quot_neutral Γ na sa sb A B f a
    (elim : quot_eliminator_headb Σ f = true)
    (later : forall u, size u < size (tApp na sa sb A B f a) -> guarded_neutral_result Γ u) :
    guarded_neutral_result Γ (tApp na sa sb A B f a).
Proof.
  intros T typed.
  assert (argument : ∥ typing Σ Γ a A * typing Σ Γ A (tSort sa) ∥).
  { destruct typed as [typed]. apply sq.
    exact (ComputationalSoundness.annotated_mkApps_argument
      (f := f) (args := [mk_app_annot na sa sb A B a]) (n := 0) typed eq_refl). }
  destruct (Sort.is_sprop sa) eqn:sprop.
  { refine (Some _). destruct argument as [[ha hA]]. apply sq.
    exact (quot_eliminator_whne_irrel Γ f na sa sb A B a A elim ha (existT _ sa (hA, box (sprop_irrelevant sa sprop)))). }
  (* the eliminator is stuck unless the argument is a [Quot.mk] spine, with
     principal annotations for [Quot.ind] *)
  destruct (quot_eliminator_stuckb (Σ := Σ) f a) eqn:mk; [exact None|].
  destruct (later a ltac:(cbn; lia) A (map_squash fst argument)) as [head|]; [|exact None].
  refine (Some _). destruct head as [head]. destruct wfΣ as [w]. apply sq.
  exact (quot_eliminator_whne_stuck w Γ f na sa sb A B a elim head mk).
Defined.

Definition guarded_neutral_body_using (compare_guard : typed_view_attempt) Γ t
    (later : forall u, size u < size t -> guarded_neutral_result Γ u) : guarded_neutral_result Γ t.
Proof.
  intros T typed.
  destruct (retained_neutral_head_typed t typed) as [head|]; [exact (Some head)|].
  destruct (retained_fix_head_typed t typed) as [head|]; [exact (Some head)|].
  destruct (guarded_singleton_neutral_using compare_guard Γ t T typed) as [head|]; [exact (Some head)|].
  destruct (guarded_fix_neutral Γ t later T typed) as [head|]; [exact (Some head)|].
  destruct t.
  all: tryif lazymatch type of typed with
    | ∥ typing _ _ (tApp _ _ _ _ _ _ _) _ ∥ => idtac
    | ∥ typing _ _ (tProj _ _ _ _ _) _ ∥ => idtac
    | ∥ typing _ _ (tCase _ _ _ _) _ ∥ => idtac
    | _ => fail end then idtac else
      first [exact (retained_neutral_head_typed _ typed)|exact None].
  - destruct (PCUICNormalSyntax.isFixApp t3) eqn:nonfix; [exact None|].
    destruct (quot_eliminator_headb Σ t3) eqn:elim.
    { exact (guarded_quot_neutral Γ na sA sB t1 t2 t3 t4 elim later T typed). }
    destruct (later t3 ltac:(cbn; lia) _ (app_head wfΣ typed)) as [head|]; [|exact None].
    refine (Some _). destruct head as [head]. apply sq.
    exact (C.dn_whne_app Σ Γ na sA sB t1 t2 t3 t4 head nonfix elim).
  - match type of typed with
    | ∥ typing _ _ (tCase ?ci ?p ?c ?brs) _ ∥ =>
      pose (info := ci); pose (pred := p); pose (branches := brs);
      pose (frame := ShallowCase ci p brs)
    end.
    destruct (lookup_inductive Σ info.(ci_ind)) as [[md id]|] eqn:lookup; [|exact None].
    destruct id.(ind_relevance) eqn:relevance; [|exact None].
    pose (focus := head_frame_focus_typing (frame := frame) typed).
    destruct (later t ltac:(cbn; lia) _ focus) as [head|]; [|exact None].
    refine (Some _). destruct head as [head], focus as [focus]. apply sq.
    refine (C.dn_whne_case Σ Γ info pred t branches _ md id _ relevance focus head).
    apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
  - match type of typed with
    | ∥ typing _ _ (tProj ?pr ?inst ?pars ?s ?c) _ ∥ =>
      pose (frame := ShallowProj pr inst pars s)
    end.
    destruct (later t ltac:(cbn; lia) _ (head_frame_focus_typing (frame := frame) typed))
      as [head|]; [|exact None].
    refine (Some _). destruct head as [head]. apply sq.
    match type of typed with
    | ∥ typing _ _ (tProj ?pr ?inst ?pars ?s _) _ ∥ =>
      exact (C.dn_whne_proj Σ Γ pr inst pars s t head)
    end.
Defined.

Definition guarded_neutral_head_typed_using (compare_guard : typed_view_attempt)
    {Γ T} t (typed : ∥ typing Σ Γ t T ∥) : option (∥ C.whne Σ Γ t ∥) :=
  match retained_neutral_head_typed t typed with
  | Some head => Some head
  | None => @Fix term (ltof term size) (Acc_intro_generator 1000 (well_founded_ltof term size))
      (guarded_neutral_result Γ) (guarded_neutral_body_using compare_guard Γ) t T typed
  end.

Definition guarded_whnf_head_body (compare_guard : typed_view_attempt)
    {T} Γ t (typed : ∥ typing Σ Γ t T ∥) : option (∥ C.whnf Σ Γ t ∥) :=
  match retained_whnf_head Γ t typed with
  | Some head => Some head
  | None => option_map (map_squash (fun head => C.dn_whnf_ne Σ Γ t head))
      (guarded_neutral_head_typed_using compare_guard t typed)
  end.

(** A stuck lift is weak-head normal when its core is a sort, an inductive
    type or a neutral type; the neutral core is recognized through the guard
    positions under the lift ([rgp_up]). *)
Definition guarded_whnf_head_using (compare_guard : typed_view_attempt)
    {T} Γ t (typed : ∥ typing Σ Γ t T ∥) : option (∥ C.whnf Σ Γ t ∥) :=
  match t return ∥ typing Σ Γ t T ∥ -> option (∥ C.whnf Σ Γ t ∥) with
  | tUp c c' X0 => fun typed =>
    match normal_sort_eqb Σ c c' as b return normal_sort_eqb Σ c c' = b -> option (∥ C.whnf Σ Γ (tUp c c' X0) ∥) with
    | true => fun _ => None
    | false => fun stuck =>
      match X0 return ∥ typing Σ Γ (tUp c c' X0) T ∥ -> option (∥ C.whnf Σ Γ (tUp c c' X0) ∥) with
      | tSort k => fun _ => Some (sq (C.dn_whnf_up_sort Σ Γ c c' k stuck))
      | tInd i u args => fun _ => Some (sq (C.dn_whnf_up_ind Σ Γ c c' i u args stuck))
      | X0 => fun typed => option_map (map_squash (C.dn_whnf_up_ne Σ Γ c c' X0 stuck))
          (guarded_neutral_head_typed_using compare_guard X0
            (map_squash (fun h => fst (PCUICConversionBoundary.inversion_tUp h)) typed))
      end typed
    end eq_refl
  | t => fun typed => guarded_whnf_head_body compare_guard Γ t typed
  end typed.

(** An executable comparison attempt with no computational normalizer.
    Guarded head reduction uses the independent ordinary-head attempt for its
    guards. Congruence and eta not decided by this interface remain [None]. *)
Definition try_isconv_term_view : typed_view_attempt :=
  try_isconv_with_heads (guarded_head_step_using try_isconv_head) try_head_shapes.

Theorem try_isconv_term_view_correct {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) result :
  try_isconv_term_view Γ t u A s ht hu hAs = Some result ->
  (conversion_answer result = true <~> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof. intro computed. apply conversion_result_iff. Qed.


Definition guarded_opaque_head_using (compare_guard : typed_view_attempt)
    {Γ A} t (typed : ∥ typing Σ Γ t A ∥) : option (∥ declarative_opaque_head Σ Γ t ∥) :=
  match retained_opaque_head_typed t typed with
  | Some head => Some head
  | None => option_map (map_squash (fun head => doh_neutral Σ Γ t head))
      (guarded_neutral_head_typed_using compare_guard t typed)
  end.

(** Neutral assigned types may themselves contain a stuck singleton match.
    Their positivity uses the same guard cache as source-head recognition. *)
Definition decide_positive_type_typed_using (guards : typed_view_attempt) {Γ A s}
    (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
    option (∥ declarative_positive_type Σ Γ A ∥).
Proof.
 destruct (decide_positive_type_typed sorted) as [positive|]; [exact (Some positive)|].
 destruct (Sort.is_sprop s) eqn:nonproof; [exact None|].
 destruct (guarded_neutral_head_typed_using guards A sorted) as [neutral|]; [|exact None].
 refine (Some _). destruct sorted as [sorted], neutral as [neutral]. apply sq.
 refine (dpt_neutral Σ Γ A s neutral sorted _).
 destruct s; cbn in nonproof |- *; try discriminate; reflexivity.
Defined.

(** Guard positions follow the operational head search. A fixpoint's selected
    argument is included only when it is relevant. *)
Lemma decompose_app_mkApp f a :
  decompose_app (mkApp a f) = (head f, arguments f ++ [a]).
Proof.
  pose proof (head_tapp a f) as heads.
  pose proof (arguments_mkApps f [a]) as args.
  change (arguments (mkApp a f) = arguments f ++ [a]) in args.
  unfold head, arguments in *. destruct (decompose_app (mkApp a f)), (decompose_app f).
  cbn in *. congruence.
Qed.

Lemma stepping_fix_prefix_argument Γ ds idx args narg fn f' a selected
    (unfolding : unfold_fix ds idx = Some (narg, fn))
    (step : C.whred1 Σ Γ (mkApps (tFix ds idx) args) f')
    (at_full : nth_error (args ++ [a]) narg = Some selected) :
  nth_error args narg = Some selected.
Proof.
  destruct (nth_error args narg) as [old|] eqn:at_prefix.
  - rewrite nth_error_app1 in at_full.
    + congruence.
    + exact (nth_error_Some_length at_prefix).
  - exfalso. destruct wfΣ as [w], hNorm as [hn], hInj as [hi].
    eapply (PCUICNormalComplete.deep_whnf_nostep w hn hi); [|exact step].
    apply C.dn_whnf_ne. eapply C.dn_whne_fix_short; [exact unfolding|].
    now rewrite nth_error_map, at_prefix.
Qed.

(** The core of a stuck lift in weak-head normal form is never a lift. *)
Definition lift_free_core (A : term) : bool := match A with tUp _ _ _ => false | _ => true end.

Inductive retained_guard_position (Γ : context) : term -> term -> Prop :=
| rgp_here ci p c brs : retained_guard_position Γ (tCase ci p c brs) (tCase ci p c brs)
| rgp_app na sa sb A B f a q : PCUICNormalSyntax.isFixApp f = false -> retained_guard_position Γ f q ->
    retained_guard_position Γ (tApp na sa sb A B f a) q
| rgp_proj pr inst pars s c q : retained_guard_position Γ c q ->
    retained_guard_position Γ (tProj pr inst pars s c) q
| rgp_case ci p c brs md id q : declared_inductive Σ ci.(ci_ind) md id ->
    id.(ind_relevance) = Relevant -> retained_guard_position Γ c q ->
    retained_guard_position Γ (tCase ci p c brs) q
| rgp_fix t ds idx args narg fn a Targ q :
    decompose_app t = (tFix ds idx, args) ->
    unfold_fix ds idx = Some (narg, fn) -> nth_error args narg = Some a ->
    ∥ typing Σ Γ a.(aa_arg) Targ * is_relevant typing Σ Γ Targ ∥ ->
    retained_guard_position Γ a.(aa_arg) q -> retained_guard_position Γ t q
| rgp_quot na sa sb A B f a Targ q : quot_eliminator_headb Σ f = true ->
    ∥ typing Σ Γ a Targ * is_relevant typing Σ Γ Targ ∥ ->
    retained_guard_position Γ a q -> retained_guard_position Γ (tApp na sa sb A B f a) q
| rgp_up s s' A q : normal_sort_eqb Σ s s' = false -> lift_free_core A = true -> retained_guard_position Γ A q ->
    retained_guard_position Γ (tUp s s' A) q.
Derive Signature for retained_guard_position.

Lemma retained_guard_position_head Γ t q (located : retained_guard_position Γ t q) :
  match head t with tCase _ _ _ _ | tProj _ _ _ _ _ | tFix _ _ | tConst _ _ | tUp _ _ _ => True | _ => False end.
Proof.
  induction located; try exact I.
  - pose proof (head_tapp (mk_app_annot na sa sb A B a) f) as heads.
    change (head (tApp na sa sb A B f a) = head f) in heads. now rewrite heads.
  - unfold head. match goal with E : decompose_app _ = _ |- _ => rewrite E end. exact I.
  - pose proof (head_tapp (mk_app_annot na sa sb A B a) f) as heads.
    change (head (tApp na sa sb A B f a) = head f) in heads. rewrite heads.
    destruct (quot_eliminator_headb_head f H) as [c [u hf]]. rewrite hf. exact I.
Qed.
Lemma retained_guard_position_const_spine Γ t q (located : retained_guard_position Γ t q) :
  forall cq uq argsq, t = mkApps (tConst cq uq) argsq ->
  exists j, j < #|argsq| /\ quot_eliminator_headb Σ (mkApps (tConst cq uq) (firstn j argsq)) = true.
Proof.
  induction located; intros cq uq argsq shape.
  all: try solve [destruct argsq as [|x argsq _] using rev_ind; [discriminate shape|];
    rewrite mkApps_app in shape; cbn in shape; unfold mkApp in shape; discriminate shape].
  - destruct (mkApps_tApp_inv (tConst cq uq) _ _ _ _ _ _ _ _ eq_refl (eq_sym shape)) as [args' [-> ->]].
    destruct (IHlocated cq uq args' eq_refl) as [j [lower prefix]].
    exists j. split; [rewrite length_app; cbn; lia|].
    rewrite firstn_app, (proj2 (Nat.sub_0_le j #|args'|)) by lia. cbn. rewrite app_nil_r. exact prefix.
  - exfalso. rewrite shape, decompose_app_mkApps in H by reflexivity. discriminate H.
  - destruct (mkApps_tApp_inv (tConst cq uq) _ _ _ _ _ _ _ _ eq_refl (eq_sym shape)) as [args' [-> ->]].
    exists #|args'|. split; [rewrite length_app; cbn; lia|].
    rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. rewrite app_nil_r. exact H.
Qed.
Lemma no_position_in_eliminator_head Γ f q :
  quot_eliminator_headb Σ f = true -> retained_guard_position Γ f q -> False.
Proof.
  intros elim located.
  pose proof (mkApps_decompose_app f) as shape.
  destruct (decompose_app f) as [h l] eqn:spine. cbn in shape. subst f.
  unfold quot_eliminator_headb in elim. rewrite spine in elim.
  destruct h; try discriminate elim.
  destruct (retained_guard_position_const_spine _ _ _ located k ui l eq_refl) as [j [lower prefix]].
  rewrite quot_eliminator_headb_mkApps in prefix.
  destruct (quot_kind_of Σ (tConst k ui)) as [[]|]; try discriminate elim.
  all: apply Nat.eqb_eq in elim, prefix; rewrite firstn_length_le in prefix by lia; lia.
Qed.
Lemma no_position_in_quot_mk Γ mk u decl l q :
  declared_constant Σ mk decl -> decl.(cst_quot) = Some QuotMk ->
  retained_guard_position Γ (mkApps (tConst mk u) l) q -> False.
Proof.
  intros d k located. destruct wfΣ as [w].
  destruct (retained_guard_position_const_spine _ _ _ located mk u l eq_refl) as [j [_ prefix]].
  rewrite quot_eliminator_headb_mkApps, (PCUICNormalComplete.quot_kind_of_declared w d), k in prefix.
  discriminate prefix.
Qed.

(** Avoid the measured search on spines with no possible guard position. *)
Fixpoint retained_guard_candidate t : bool :=
  match t with
  | tCase _ _ _ _ | tFix _ _ | tConst _ _ => true
  | tApp _ _ _ _ _ f _ => retained_guard_candidate f
  | tProj _ _ _ _ c => retained_guard_candidate c
  | tUp _ _ A => retained_guard_candidate A
  | _ => false
  end.
Lemma retained_guard_candidate_mkApps f args :
  retained_guard_candidate (mkApps f args) = retained_guard_candidate f.
Proof.
  induction args in f |- *; cbn; [reflexivity|]. rewrite IHargs. destruct a. reflexivity.
Qed.
Lemma retained_guard_position_candidate Γ t query
    (located : retained_guard_position Γ t query) :
  retained_guard_candidate t = true.
Proof.
  induction located; try exact eq_refl; try assumption.
  - rewrite (decompose_app_inv H), retained_guard_candidate_mkApps. reflexivity.
  - cbn. destruct (quot_eliminator_headb_head f H) as [c [u hf]]. unfold head in hf.
    rewrite (mkApps_decompose_app f), retained_guard_candidate_mkApps, hf. reflexivity.
Qed.
Lemma retained_guard_position_fix Γ t q (located : retained_guard_position Γ t q) :
  forall ds idx args, decompose_app t = (tFix ds idx, args) ->
    exists narg fn a Targ,
      unfold_fix ds idx = Some (narg, fn) /\ nth_error args narg = Some a /\
      ∥ typing Σ Γ a.(aa_arg) Targ * is_relevant typing Σ Γ Targ ∥ /\
      retained_guard_position Γ a.(aa_arg) q.
Proof.
  induction located; intros ds' idx' args' spine; try discriminate spine.
  - exfalso. match goal with E : PCUICNormalSyntax.isFixApp _ = false |- _ => rename E into nonfix end.
    unfold PCUICNormalSyntax.isFixApp in nonfix.
    pose proof (head_tapp (mk_app_annot na sa sb A B a) f) as heads.
    change (head (tApp na sa sb A B f a) = head f) in heads.
    unfold head at 1 in heads. rewrite spine in heads. cbn in heads.
    rewrite <- heads in nonfix. discriminate nonfix.
  - rewrite H in spine. inversion spine; subst.
    exists narg, fn, a, Targ. auto.
  - exfalso. pose proof (quot_eliminator_headb_nonfix f H) as nonfix.
    unfold PCUICNormalSyntax.isFixApp in nonfix.
    pose proof (head_tapp (mk_app_annot na sa sb A B a) f) as heads.
    change (head (tApp na sa sb A B f a) = head f) in heads.
    unfold head at 1 in heads. rewrite spine in heads. cbn in heads.
    rewrite <- heads in nonfix. discriminate nonfix.
Qed.

Definition singleton_spine_bound Γ t bound : Prop :=
  forall query, retained_guard_position Γ t query -> singleton_guard_bound Γ query bound.
Lemma singleton_spine_bound_weaken Γ t small large :
  singleton_spine_bound Γ t small -> small <= large -> singleton_spine_bound Γ t large.
Proof.
 intros covered lower query located. eapply singleton_guard_bound_weaken; [exact (covered query located)|exact lower].
Qed.
Definition singleton_spine_requests j (normal : C.certified_derivation Σ j) : Prop :=
  let bound := comparison_certificate_size (pack_comparison_certificate normal) in
  match j with
  | C.nj_step Γ t _ | C.nj_whne Γ t | C.nj_whnf Γ t
  | C.nj_red_type Γ t _ _ | C.nj_red_term Γ t _ _ _
  | C.nj_type Γ t _ _ | C.nj_neutral Γ t _ _ _ => singleton_spine_bound Γ t bound
  | C.nj_red Γ t u => forall extra, singleton_spine_bound Γ u extra ->
      singleton_spine_bound Γ t (bound + extra)
  | C.nj_normal Γ t _ _ _ s => Sort.is_sprop s = false -> singleton_spine_bound Γ t bound
  | _ => True
  end.
Local Ltac guard_spine_size :=
  cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
    certified_derivation_size C.certified_derivation_rec projT1 projT2]; lia.
Local Ltac inherit_spine_guard :=
  match goal with
  | ih : singleton_spine_bound ?G ?t ?small |- singleton_spine_bound ?G ?t ?large =>
    eapply singleton_spine_bound_weaken; [exact ih|guard_spine_size]
  end.
Lemma retained_singleton_spine_requests j (normal : C.certified_derivation Σ j) :
  singleton_spine_requests j normal.
Proof.
  induction normal; cbn [singleton_spine_requests] in *; try exact I.
  all: try solve [intro impossible; discriminate impossible].
  all: try solve [inherit_spine_guard].
  all: try solve [intro nonproof; inherit_spine_guard].
  all: try solve [intros extra endpoint; inherit_spine_guard].
  all: try solve [match goal with
    | path : forall extra, singleton_spine_bound ?G ?u extra -> singleton_spine_bound ?G ?t _,
      endpoint : singleton_spine_bound ?G ?u _ |- singleton_spine_bound ?G ?t _ =>
      eapply singleton_spine_bound_weaken; [exact (path _ endpoint)|guard_spine_size]
    end].
  all: match goal with
    | |- singleton_spine_bound _ _ (comparison_certificate_size (pack_comparison_certificate ?cert)) =>
      pose proof (retained_singleton_guard_requests _ cert) as root
    end.
  all: intros query located.
  all: try solve [pose proof (retained_guard_position_head _ _ _ located) as impossible;
    rewrite ?head_mkApps in impossible; cbn in impossible; contradiction].
  all: tryif match goal with located : retained_guard_position _ (mkApps (tFix _ _) _) _ |- _ => idtac end
    then (match goal with located : retained_guard_position ?G (mkApps (tFix ?ds ?idx) ?args) ?q |- _ =>
        assert (spine : decompose_app (mkApps (tFix ds idx) args) = (tFix ds idx, args))
          by (apply decompose_app_mkApps; reflexivity);
        pose proof (retained_guard_position_fix _ _ _ located ds idx args spine) as selection;
        clear located spine;
        destruct selection as [narg0 [fn0 [a0 [Targ0 [unfolding [selected [argument located]]]]]]]
      end)
    else depelim located.
  all: try exact root.
  all: try solve [exfalso; destruct wfΣ as [w]; multimatch goal with
    | d : declared_constant _ _ ?decl, e : cst_quot ?decl = Some QuotLift, located : retained_guard_position _ _ _ |- _ =>
      exact (no_position_in_eliminator_head _ _ _ (PCUICNormalComplete.quot_eliminator_headb_lift w d e) located)
    | d : declared_constant _ _ ?decl, e : cst_quot ?decl = Some QuotInd, located : retained_guard_position _ _ _ |- _ =>
      exact (no_position_in_eliminator_head _ _ _ (PCUICNormalComplete.quot_eliminator_headb_ind w d e) located)
    | elim : quot_eliminator_headb _ _ = true, located : retained_guard_position _ _ _ |- _ =>
      exact (no_position_in_eliminator_head _ _ _ elim located)
    | elim : quot_eliminator_headb _ ?f = true, step : C.certified_derivation _ (C.nj_step _ ?f _) |- _ =>
      exact (eliminator_head_no_step _ _ _ elim step)
    | spine : aa_arg ?n = mkApps (tConst ?mk _) _, d : declared_constant _ ?mk ?decl, k : cst_quot ?decl = Some QuotMk,
      located : retained_guard_position _ (aa_arg ?n) _ |- _ =>
      rewrite spine in located; exact (no_position_in_quot_mk _ _ _ _ _ _ d k located)
    end].
  all: try solve [exfalso; destruct wfΣ as [w], hNorm as [hn], hInj as [hi]; match goal with
    rel : ∥ typing _ _ ?a ?Targ * is_relevant _ _ _ ?Targ ∥, inferred : typing _ _ ?a ?Tq, irr : is_irrelevant _ _ _ ?Tq |- _ =>
      destruct rel as [[ha relevant]];
      exact (PCUICNormalComplete.term_relevance_unique w hn hi ha inferred relevant irr) end].
  all: try solve [match goal with
    located : retained_guard_position _ ?a ?q, rel : ∥ typing _ _ ?a ?Targ * is_relevant _ _ _ ?Targ ∥,
    ih : Sort.is_sprop ?sA = false -> singleton_spine_bound _ ?a _,
    argument : C.certified_derivation _ (C.nj_normal _ ?a _ ?A _ ?sA),
    domain : C.certified_derivation _ (C.nj_type _ ?A _ ?sA) |- _ =>
      destruct rel as [[inferred relevant]];
      eapply singleton_guard_bound_weaken;
        [exact (ih (relevant_argument_nonproof _ _ _ _ _ (normal_derivation_typing _ _ argument)
          (normal_derivation_type_sorting _ _ domain) inferred relevant) q located)|guard_spine_size] end].
  all: try solve [match goal with located : retained_guard_position _ _ _ |- _ =>
    pose proof (retained_guard_position_head _ _ _ located) as impossible;
    rewrite ?head_mkApps in impossible; cbn in impossible; contradiction end].
  all: try solve [cbn in *; discriminate].
  all: try solve [match goal with
    ih : singleton_spine_bound ?G ?t ?small, pos : retained_guard_position ?G ?t ?q |- singleton_guard_bound ?G ?q _ =>
      eapply singleton_guard_bound_weaken; [exact (ih q pos)|guard_spine_size]
    end].
  all: try match goal with data : C.irrelevant_case_data _ _ _ _ _ _ |- _ =>
    pose proof data.(C.ic_declared) as data_declared;
    pose proof data.(C.ic_relevance) as data_irrelevant
    end.
  all: try solve [exfalso; destruct wfΣ as [w]; multimatch goal with
    first : declared_inductive _ _ _ _, second : declared_inductive _ _ _ _ |- _ =>
      pose proof first as aa; pose proof second as bb;
      unshelve eapply declared_inductive_to_gen in aa; tea;
      unshelve eapply declared_inductive_to_gen in bb; tea;
      destruct (declared_inductive_inj aa bb) as [_ same]; congruence
    end].
  all: try rewrite decompose_app_mkApps in * by reflexivity.
  all: try discriminate.
  all: try (assert (same : Some (narg0, fn0) = Some (narg, fn)) by congruence;
    inversion same; subst narg0 fn0; clear same).
  all: try (assert (same : a0 = a) by congruence; subst a0).
  all: try solve [congruence].
  - pose proof e0 as constructor. unfold is_constructor in constructor.
    rewrite nth_error_map, e1 in constructor. cbn in constructor.
    pose proof (retained_guard_position_head _ _ _ located) as impossible.
    exfalso. clear -constructor impossible.
    destruct a as [an sa sb A B arg]. cbn in constructor, impossible.
    destruct arg; cbn [isConstruct_app] in constructor, impossible; contradiction || discriminate.
  - rewrite nth_error_app2 in selected by lia.
    rewrite <- e0, Nat.sub_diag in selected. cbn in selected. inversion selected; subst a0.
    eapply singleton_guard_bound_weaken; [exact (IHnormal _ located)|guard_spine_size].
  - change (decompose_app (mkApp (mk_app_annot na sA sB A B a) f) = (tFix ds idx, args)) in H.
    rewrite decompose_app_mkApp in H. unfold head, arguments in H.
    destruct (decompose_app f) as [h prefix] eqn:spine. cbn in H. inversion H; subst h args.
    pose proof (decompose_app_inv spine) as shape.
    assert (in_prefix : nth_error prefix narg = Some a0).
    { eapply stepping_fix_prefix_argument; [exact H0| |exact H1]. now rewrite <- shape. }
    eapply singleton_guard_bound_weaken; [apply IHnormal|guard_spine_size].
    exact (rgp_fix Γ f ds idx prefix narg fn a0 Targ query spine H0 in_prefix H2 located).
  - exfalso. pose proof e as nonfix. unfold PCUICNormalSyntax.isFixApp in nonfix.
    pose proof (head_tapp (mk_app_annot na sA sB A B a) f) as heads.
    change (head (tApp na sA sB A B f a) = head f) in heads.
    unfold head at 1 in heads. rewrite H in heads. cbn in heads.
    rewrite <- heads in nonfix. discriminate nonfix.
  - cbn in H. noconf H. congruence.
  - pose proof e0 as missing. rewrite nth_error_map, selected in missing. discriminate missing.
  - assert (same : a = a0.(aa_arg)).
    { pose proof e0 as found. rewrite nth_error_map, selected in found. inversion found. reflexivity. }
    rewrite <- same in located.
    eapply singleton_guard_bound_weaken; [exact (IHnormal _ located)|guard_spine_size].
  - destruct argument as [[ha relevant]]. exfalso. destruct wfΣ as [w], hNorm as [hn], hInj as [hi].
    exact (PCUICNormalComplete.term_relevance_unique w hn hi ha t relevant i).
Qed.

Lemma singleton_spine_problem_lower (parent : view_problem) {ci pred c brs T}
    (d : singleton_case_view ci pred brs)
    (located : retained_guard_position parent.(problem_context) parent.(problem_left) (tCase ci pred c brs))
    (typed : ∥ typing Σ parent.(problem_context) (tCase ci pred c brs) T ∥)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_supported parent) :
  view_problem_retained_lt (singleton_guard_problem d typed) parent.
Proof.
  destruct parent as [Γ t u A s kind ht hu hAs]. cbn in *.
  split; [exact supported|]. intros certificate represented.
  destruct kind; cbn [view_problem_represents] in represented.
  - destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [normal ->]]]]].
    + apply (singleton_guard_bound_request).
      exact (retained_singleton_spine_requests _ normal (eq_trans relevance nonproof) _ located).
    + apply (singleton_guard_bound_request).
      exact (retained_singleton_spine_requests _ normal _ located).
  - destruct represented as [n [B [sB [normal ->]]]].
    apply (singleton_guard_bound_request).
    exact (retained_singleton_spine_requests _ normal _ located).
Qed.
Record retained_guard_query Γ source := {
  rq_ci : case_info;
  rq_predicate : predicate term;
  rq_scrutinee : term;
  rq_branches : list (branch term);
  rq_view : singleton_case_view rq_ci rq_predicate rq_branches;
  rq_type : term;
  rq_typed : ∥ typing Σ Γ (tCase rq_ci rq_predicate rq_scrutinee rq_branches) rq_type ∥;
  rq_position : retained_guard_position Γ source (tCase rq_ci rq_predicate rq_scrutinee rq_branches)
}.

Global Arguments rq_ci {Γ source} _.
Global Arguments rq_predicate {Γ source} _.
Global Arguments rq_scrutinee {Γ source} _.
Global Arguments rq_branches {Γ source} _.
Global Arguments rq_view {Γ source} _.
Global Arguments rq_type {Γ source} _.
Global Arguments rq_typed {Γ source} _.
Global Arguments rq_position {Γ source} _.

Definition lift_retained_guard_query Γ source focus
    (lift_position : forall query, retained_guard_position Γ focus query -> retained_guard_position Γ source query)
    (q : retained_guard_query Γ focus) : retained_guard_query Γ source :=
  {| rq_ci := q.(rq_ci); rq_predicate := q.(rq_predicate); rq_scrutinee := q.(rq_scrutinee);
     rq_branches := q.(rq_branches); rq_view := q.(rq_view); rq_type := q.(rq_type);
     rq_typed := q.(rq_typed); rq_position := lift_position _ q.(rq_position) |}.

Definition find_fix_argument_query Γ t
    (later : forall u, size u < size t -> forall T, ∥ typing Σ Γ u T ∥ -> option (retained_guard_query Γ u))
    T (typed : ∥ typing Σ Γ t T ∥) : option (retained_guard_query Γ t).
Proof.
  destruct (decompose_app t) as [h args] eqn:spine. destruct h.
  all: tryif lazymatch goal with
    | [ spine : decompose_app ?source = (tFix _ _, _) |- _ ] => idtac
    | _ => fail end then idtac else exact None.
  destruct (unfold_fix mfix idx) as [[narg fn]|] eqn:unfolding; [|exact None].
  destruct (nth_error args narg) as [a|] eqn:selected; [|exact None].
  destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Relevant) as [rel|]; [|exact None].
  assert (shape : t = mkApps (tFix mfix idx) args).
  { exact (decompose_app_inv spine). }
  assert (argument : ∥ typing Σ Γ a.(aa_arg) a.(aa_dom) * typing Σ Γ a.(aa_dom) (tSort a.(aa_sdom)) ∥).
  { destruct typed as [typed]. apply sq. rewrite shape in typed.
    exact (ComputationalSoundness.annotated_mkApps_argument typed selected). }
  assert (smaller : size a.(aa_arg) < size t).
  { rewrite shape, size_mkApps.
    pose proof (nth_error_size (annot_size size) selected) as bound.
    unfold annot_size in bound |- *. lia. }
  refine (option_map (lift_retained_guard_query Γ t a.(aa_arg) _)
    (later a.(aa_arg) smaller a.(aa_dom) (map_squash fst argument))).
  intros query pos. refine (rgp_fix Γ t mfix idx args narg fn a a.(aa_dom) query spine unfolding selected _ pos).
  destruct argument as [[ha hA]]. exact (sq (ha, existT _ a.(aa_sdom) (hA, box rel))).
Defined.

Definition find_retained_guard_query_body Γ t
    (later : forall u, size u < size t -> forall T, ∥ typing Σ Γ u T ∥ -> option (retained_guard_query Γ u))
    T (typed : ∥ typing Σ Γ t T ∥) : option (retained_guard_query Γ t).
Proof.
  refine (match t as source return
    (forall u, size u < size source -> forall U, ∥ typing Σ Γ u U ∥ -> option (retained_guard_query Γ u)) ->
    ∥ typing Σ Γ source T ∥ -> option (retained_guard_query Γ source) with
    | tApp na sa sb A B f a => fun later typed => _
    | tProj pr inst pars s c => fun later typed => _
    | tCase ci p c brs => fun later typed => _
    | tUp s s' A => fun later typed =>
      (if normal_sort_eqb Σ s s' as b return normal_sort_eqb Σ s s' = b -> option (retained_guard_query Γ (tUp s s' A))
       then fun _ => None
       else fun stuck =>
         (if lift_free_core A as b return lift_free_core A = b -> option (retained_guard_query Γ (tUp s s' A))
          then fun core => option_map (lift_retained_guard_query Γ _ A
            (fun query pos => rgp_up Γ s s' A query stuck core pos))
            (later A ltac:(cbn; lia) (tSort s)
              (map_squash (fun h => fst (PCUICConversionBoundary.inversion_tUp h)) typed))
          else fun _ => None) eq_refl) eq_refl
    | _ => fun _ _ => None
    end later typed).
  - destruct (PCUICNormalSyntax.isFixApp f) eqn:nonfix.
    + exact (find_fix_argument_query Γ _ later T typed).
    + destruct (quot_eliminator_headb Σ f) eqn:elim.
      * destruct (Classes.eq_dec (relevance_of_sort sa) Relevant) as [rel|]; [|exact None].
        assert (smaller : size a < size (tApp na sa sb A B f a)) by (cbn; lia).
        assert (relevant : ∥ typing Σ Γ a A * is_relevant typing Σ Γ A ∥).
        { destruct typed as [typed]. apply sq.
          destruct (ComputationalSoundness.annotated_mkApps_argument
            (f := f) (args := [mk_app_annot na sa sb A B a]) (n := 0) typed eq_refl) as [ha hA].
          exact (ha, existT _ sa (hA, box rel)). }
        exact (option_map (lift_retained_guard_query Γ _ a
          (fun query pos => rgp_quot Γ na sa sb A B f a A query elim relevant pos))
          (later a smaller A (map_squash fst relevant))).
      * refine (option_map (lift_retained_guard_query Γ _ f
          (fun query pos => rgp_app Γ na sa sb A B f a query nonfix pos))
          (later f _ (head_frame_type (ShallowApp na sa sb A B a))
            (head_frame_focus_typing (frame := ShallowApp na sa sb A B a) typed))).
        cbn. lia.
  - destruct (singleton_case_dec ci p brs) as [selected|].
    + exact (Some {| rq_ci := ci; rq_predicate := p; rq_scrutinee := c;
        rq_branches := brs; rq_view := selected; rq_type := T; rq_typed := typed;
        rq_position := rgp_here Γ ci p c brs |}).
    + destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup; [|exact None].
      destruct id.(ind_relevance) eqn:relevance; [|exact None].
      assert (declared : declared_inductive Σ ci.(ci_ind) md id).
      { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
      refine (option_map (lift_retained_guard_query Γ _ c
        (fun query pos => rgp_case Γ ci p c brs md id query declared relevance pos))
        (later c _ (head_frame_type (ShallowCase ci p brs))
          (head_frame_focus_typing (frame := ShallowCase ci p brs) typed))).
      cbn. lia.
  - refine (option_map (lift_retained_guard_query Γ _ c
      (fun query pos => rgp_proj Γ pr inst pars s c query pos))
      (later c _ (head_frame_type (ShallowProj pr inst pars s))
        (head_frame_focus_typing (frame := ShallowProj pr inst pars s) typed))).
    cbn. lia.
Defined.
Definition find_retained_guard_query Γ t T (typed : ∥ typing Σ Γ t T ∥) :
    option (retained_guard_query Γ t) :=
  if retained_guard_candidate t then
    @Fix term (ltof term size) (Acc_intro_generator 1000 (well_founded_ltof term size))
      (fun source => forall U, ∥ typing Σ Γ source U ∥ -> option (retained_guard_query Γ source))
      (find_retained_guard_query_body Γ) t T typed
  else None.


Lemma opaque_agreement_refuted {Γ t u A}
    (positive : ∥ declarative_positive_type Σ Γ A ∥)
    (head : ∥ declarative_opaque_head Σ Γ t ∥)
    (head' : ∥ declarative_opaque_head Σ Γ u ∥)
    (no : ∥ declarative_neutral_agree Σ Γ t u ∥ -> False) :
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False.
Proof.
  intro converted. apply no.
  destruct hComparison as [injective], positive as [positive], head as [head],
    head' as [head'], converted as [converted]. apply sq.
  exact (comparison_neutral_injectivity injective Γ t u A positive head head' converted).
Qed.

Definition try_finish_neutral_comparison_using (compare_guard : typed_view_attempt)
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥)
    (answer : neutral_comparison_result Γ t u A) :
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)).
Proof.
  destruct answer as [yes|[error no]]; [exact (Some (ConvSuccess yes))|].
  destruct (decide_positive_type_typed hAs) as [positive|]; [|exact None].
  destruct (guarded_opaque_head_using compare_guard t ht) as [head|]; [|exact None].
  destruct (guarded_opaque_head_using compare_guard u hu) as [head'|]; [|exact None].
  exact (Some (ConvError (original_error t u error)
    (opaque_agreement_refuted positive head head' no))).
Defined.

(** ** Congruence in attempt shape

    An undecided component leaves the comparison undecided. Codomain
    requests are issued after domain conversion has transported their typing
    into the common binder context. *)

Definition try_compare_product_components
    {Γ na sa sb dom cod na' sa' sb' dom' cod' T}
    (hl : ∥ typing Σ Γ (tProd na sa sb dom cod) T ∥)
    (hr : ∥ typing Σ Γ (tProd na' sa' sb' dom' cod') T ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (compare : forall q, product_request_component Γ na sa sb dom cod q ->
      option (view_problem_result q)) :
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv
      (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') T ∥)).
Proof.
  pose (qD := {| problem_context := Γ; problem_left := dom; problem_right := dom';
    problem_type := tSort sa; problem_sort := Sort.super sa; problem_kind := CompareValue;
    problem_left_typed := prod_domain wfΣ hl;
    problem_right_typed := prod_right_domain wfΣ hr sortsA wsA;
    problem_type_sorted := sort_of_sort_typing (typing_context hl) wsA |}).
  destruct (compare qD ltac:(left; reflexivity)) as [[domains|e no]|].
  2: { exact (Some (ConvError
         (original_error (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') e)
         (fun converted => no (prod_domains_conversion_inverse hl hr sortsA converted)))). }
  2: { exact None. }
  pose (qC := {| problem_context := Γ ,, vass na sa dom;
    problem_left := cod; problem_right := cod';
    problem_type := tSort sb; problem_sort := Sort.super sb; problem_kind := CompareValue;
    problem_left_typed := prod_codomain wfΣ hl;
    problem_right_typed := prod_right_codomain wfΣ hr (prod_binder wfΣ hl)
      annots sortsA sortsB wsB domains;
    problem_type_sorted := sort_of_sort_typing (typing_context (prod_codomain wfΣ hl)) wsB |}).
  destruct (compare qC ltac:(right; reflexivity)) as [[codomains|e no]|].
  2: { exact (Some (ConvError
         (original_error (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') e)
         (fun converted => no (prod_codomains_conversion_inverse hl hr annots sortsA sortsB converted)))). }
  2: { exact None. }
  exact (Some (ConvSuccess (prod_conversion wfΣ hl annots sortsA wsA' sortsB wsB' domains codomains))).
Defined.

(** A total attempt yields a complete comparator. The totality proof is
    consulted only in the impossible [None] branch. Totality of the retained
    congruence attempt is proved in [PCUICSafeConversionAttemptTotal]. *)
Definition attempt_total (attempt : typed_view_attempt) : Prop :=
  forall Γ t u A s (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥), attempt Γ t u A s ht hu hAs <> None.

Definition total_comparator_of_attempt (attempt : typed_view_attempt)
    (total : attempt_total attempt) : typed_view_comparator :=
  fun Γ t u A s ht hu hAs =>
    match attempt Γ t u A s ht hu hAs as o
      return (o <> None -> conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥))
    with
    | Some result => fun _ => result
    | None => fun undecided => False_rect _ (undecided eq_refl)
    end (total Γ t u A s ht hu hAs).

(** Where the attempt answers, the comparator built from it gives that answer,
    whatever the totality proof is. *)
Lemma total_comparator_of_attempt_answers attempt total {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) result :
  attempt Γ t u A s ht hu hAs = Some result ->
  total_comparator_of_attempt attempt total Γ t u A s ht hu hAs = result.
Proof.
  intro computed. unfold total_comparator_of_attempt.
  generalize (total Γ t u A s ht hu hAs). rewrite computed. reflexivity.
Qed.

Definition try_finish_retained_view_result_using (compare_guard : typed_view_attempt) p
    (result : retained_view_result p) : option (view_problem_result p) :=
  match result with
  | RetainedDecision decision => Some decision
  | RetainedHeadMismatch _ error no =>
      try_finish_neutral_comparison_using compare_guard p.(problem_left_typed)
        p.(problem_right_typed) p.(problem_type_sorted) (inr (error, no))
  end.

(** Legacy callers require a conversion verdict even when the available
    head mismatch cannot refute conversion at the assigned type. *)
Definition finish_retained_view_result_with_guards_using (complete : typed_view_comparator) (compare_guard : typed_view_attempt) p
    (result : retained_view_result p) : view_problem_result p :=
  match try_finish_retained_view_result_using compare_guard p result with
  | Some decision => decision
  | None => complete _ _ _ _ _ p.(problem_left_typed) p.(problem_right_typed) p.(problem_type_sorted)
  end.

Definition retained_mfix_covered parent Γ Ξ ds : Prop :=
  forall certificate, view_problem_represents parent certificate ->
    exists n (walk : C.deep_mfix Σ Γ Ξ ds n),
      comparison_certificate_lt (pack_comparison_certificate walk) certificate.

Lemma retained_mfix_type_lower parent Γ Ξ d ds q
    (supported : view_problem_supported parent)
    (covered : retained_mfix_covered parent Γ Ξ (d :: ds))
    (shape : (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
      (CompareValue, Γ, d.(dtype), tSort d.(dsort))) : view_problem_retained_lt q parent.
Proof.
  split; [exact supported|]. intros certificate represented.
  destruct (covered certificate represented) as [n [walk smaller]].
  destruct (retained_recursive_definition_requests _ walk q
    (ex_intro _ d (conj (or_introl eq_refl) (or_introl shape)))) as [child [represented' lower]].
  exists child. split; [exact represented'|]. unfold comparison_certificate_lt in *.
  exact (Nat.lt_trans _ _ _ lower smaller).
Qed.

Lemma retained_mfix_body_lower parent Γ Ξ d ds q
    (supported : view_problem_supported parent)
    (covered : retained_mfix_covered parent Γ Ξ (d :: ds))
    (shape : (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
      (CompareValue, Γ ,,, Ξ, d.(dbody), lift0 #|Ξ| d.(dtype))) : view_problem_retained_lt q parent.
Proof.
  split; [exact supported|]. intros certificate represented.
  destruct (covered certificate represented) as [n [walk smaller]].
  destruct (retained_recursive_definition_requests _ walk q
    (ex_intro _ d (conj (or_introl eq_refl) (or_intror shape)))) as [child [represented' lower]].
  exists child. split; [exact represented'|]. unfold comparison_certificate_lt in *.
  exact (Nat.lt_trans _ _ _ lower smaller).
Qed.

Lemma retained_mfix_tail parent Γ Ξ d ds :
  retained_mfix_covered parent Γ Ξ (d :: ds) -> retained_mfix_covered parent Γ Ξ ds.
Proof.
  intros covered certificate represented.
  destruct (covered certificate represented) as [n [walk smaller]].
  unfold C.deep_mfix in walk. depelim walk. exists nds, walk3.
  unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [|exact smaller].
  apply comparison_certificate_child_smaller. unfold comparison_certificate_child.
  cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
  cbn [List.In]. auto.
Qed.

Definition retained_definition_support Γ Ξ parent : definition_walk_support :=
  {| definitions_covered := retained_mfix_covered parent Γ Ξ;
     definitions_tail := retained_mfix_tail parent Γ Ξ |}.

Definition compare_recursive_block parent
    (later : forall q, q.(problem_kind) = CompareValue ->
      view_problem_retained_lt q parent -> view_problem_result q)
    (supported : view_problem_supported parent) Γ ds args
    (covered : recursive_walks_covered parent Γ ds args) :
    forall t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
      ∥ typing Σ Γ A (tSort s) ∥ -> option (recursive_comparison_result Γ t u A).
Proof.
  intros t u A s ht hu hAs.
  pose (fallback := @None (recursive_comparison_result Γ t u A)).
  destruct (congruence_view Γ A t u) as
    [v_same|v_irrel
    |v_p v_inst v_pars v_ps v_ind v_inst' v_args v_arg v_left_eq v_family v_selected v_instances
    |v_p v_inst v_pars v_ps v_ind v_inst' v_args v_arg v_right_eq v_family v_selected v_instances
    |v_sl v_sr v_left_eq v_right_eq
    |v_na v_sA v_sB v_dom v_cod v_type_eq
    |v_na v_sA v_sB v_dom v_cod v_f v_a v_na' v_sA' v_sB' v_dom' v_cod' v_f' v_a'
     v_left_eq v_right_eq v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    |v_na v_sA v_sB v_dom v_cod v_na' v_sA' v_sB' v_dom' v_cod'
     v_left_eq v_right_eq v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    |v_ind v_inst v_args v_md v_id v_cd v_type_eq v_declared v_record
    |v_ind v_inst v_args v_ind' v_inst' v_args' v_md v_id v_left_eq v_right_eq v_family v_declared
     v_instances
    |v_ind v_k v_inst v_args v_ind' v_k' v_inst' v_args' v_md v_id v_cd v_left_eq v_right_eq v_family v_index
     v_declared v_instances
    |v_na v_sB v_b v_B v_x v_T v_na' v_sB' v_b' v_B' v_x' v_T' v_left_eq v_right_eq v_ename v_esort v_ebody
     v_ecodom
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_eframe v_ebranches
     v_declared
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_einst v_esorts v_ebrs
     v_declared
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_einst v_esorts
     v_ebranches v_declared
    |v_pj v_inst v_pars v_ps v_c v_pj' v_inst' v_pars' v_ps' v_c' v_md v_id v_cd v_pd v_left_eq v_right_eq
     v_family v_einst v_declared v_sorts v_ws'
    |v_knc v_inst v_knc' v_inst' v_decl v_left_eq v_right_eq v_family v_declared v_instances
    |v_mfix v_idx v_mfix' v_idx' v_left_eq v_right_eq v_eidx v_frames
    |v_mfix v_idx v_mfix' v_idx' v_left_eq v_right_eq v_eidx v_frames|].
  all: tryif lazymatch goal with
    | _ : ?l = tFix _ _, _ : ?r = tFix _ _ |- _ => idtac
    | _ : ?l = tCoFix _ _, _ : ?r = tCoFix _ _ |- _ => idtac
    | _ => fail end then idtac else exact fallback.
  - (* congruence: the two blocks' declared TYPES, then their bodies *)
    subst t u.
      destruct (eqb (tFix v_mfix 0) (tFix ds 0)) eqn:equal_block; [|exact fallback].
      assert (same : v_mfix = ds).
      { pose proof (eqb_eq _ _ equal_block) as same_head. noconf same_head. reflexivity. }
      assert (defs_covered : retained_mfix_covered parent Γ (fix_context v_mfix) v_mfix).
      { intros certificate represented. rewrite same. exact (proj1 (covered certificate represented)). }
      destruct (compare_recursive_definitions Γ v_mfix v_mfix'
        (retained_definition_support Γ (fix_context v_mfix) parent)
        (fun d d' rest hcover htype htype' hsort =>
          let q := {| problem_context := Γ; problem_left := d.(dtype); problem_right := d'.(dtype);
            problem_type := tSort d.(dsort); problem_sort := Sort.super d.(dsort); problem_kind := CompareValue;
            problem_left_typed := htype; problem_right_typed := htype'; problem_type_sorted := hsort |} in later q eq_refl
            (retained_mfix_type_lower parent Γ (fix_context v_mfix) d rest q supported hcover eq_refl))
        (fun d d' rest hcover hbody hbody' hsort =>
          let q := {| problem_context := Γ ,,, fix_context v_mfix;
            problem_left := d.(dbody); problem_right := d'.(dbody);
            problem_type := lift0 #|fix_context v_mfix| d.(dtype); problem_sort := d.(dsort);
            problem_kind := CompareValue;
            problem_left_typed := hbody; problem_right_typed := hbody'; problem_type_sorted := hsort |} in later q eq_refl
            (retained_mfix_body_lower parent Γ (fix_context v_mfix) d rest q supported hcover eq_refl))
        defs_covered v_frames (fix_block_context_wf wfΣ ht)
        (map_squash fst (fix_block_data wfΣ ht))
        (map_squash fst (fix_block_data_at wfΣ v_eidx hu))
        (map_squash snd (fix_block_data wfΣ ht))
        (map_squash snd (fix_block_data_at wfΣ v_eidx hu))) as [defs|[e no]].
      + exact (Some (inl (fix_conversion wfΣ v_eidx ht hu defs))).
      + exact (Some (inr (e, fun agreement => no (recursive_fix_agreement v_eidx v_frames (map_squash fst (fix_block_data wfΣ ht)) (map_squash fst (fix_block_data_at wfΣ v_eidx hu)) agreement)))).
  - (* congruence: the same for a cofixpoint block *)
    subst t u.
      destruct (eqb (tFix v_mfix 0) (tFix ds 0)) eqn:equal_block; [|exact fallback].
      assert (same : v_mfix = ds).
      { pose proof (eqb_eq _ _ equal_block) as same_head. noconf same_head. reflexivity. }
      assert (defs_covered : retained_mfix_covered parent Γ (fix_context v_mfix) v_mfix).
      { intros certificate represented. rewrite same. exact (proj1 (covered certificate represented)). }
      destruct (compare_recursive_definitions Γ v_mfix v_mfix'
        (retained_definition_support Γ (fix_context v_mfix) parent)
        (fun d d' rest hcover htype htype' hsort =>
          let q := {| problem_context := Γ; problem_left := d.(dtype); problem_right := d'.(dtype);
            problem_type := tSort d.(dsort); problem_sort := Sort.super d.(dsort); problem_kind := CompareValue;
            problem_left_typed := htype; problem_right_typed := htype'; problem_type_sorted := hsort |} in later q eq_refl
            (retained_mfix_type_lower parent Γ (fix_context v_mfix) d rest q supported hcover eq_refl))
        (fun d d' rest hcover hbody hbody' hsort =>
          let q := {| problem_context := Γ ,,, fix_context v_mfix;
            problem_left := d.(dbody); problem_right := d'.(dbody);
            problem_type := lift0 #|fix_context v_mfix| d.(dtype); problem_sort := d.(dsort);
            problem_kind := CompareValue;
            problem_left_typed := hbody; problem_right_typed := hbody'; problem_type_sorted := hsort |} in later q eq_refl
            (retained_mfix_body_lower parent Γ (fix_context v_mfix) d rest q supported hcover eq_refl))
        defs_covered v_frames (cofix_block_context_wf wfΣ ht)
        (map_squash fst (cofix_block_data wfΣ ht))
        (map_squash fst (cofix_block_data_at wfΣ v_eidx hu))
        (map_squash snd (cofix_block_data wfΣ ht))
        (map_squash snd (cofix_block_data_at wfΣ v_eidx hu))) as [defs|[e no]].
      + exact (Some (inl (cofix_conversion wfΣ v_eidx ht hu defs))).
      + exact (Some (inr (e, fun agreement => no (recursive_cofix_agreement v_eidx v_frames (map_squash fst (cofix_block_data wfΣ ht)) (map_squash fst (cofix_block_data_at wfΣ v_eidx hu)) agreement)))).
Defined.

Definition compare_retained_recursive_step (p : view_problem)
    (later : forall q, q.(problem_kind) = CompareValue ->
      view_problem_retained_lt q p -> view_problem_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (type_value : p.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
    (nonfunction : p.(problem_kind) = CompareValue ->
      match p.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : p.(problem_kind) = CompareValue -> forall i u params md id,
      p.(problem_type) = tInd i u params -> declared_inductive Σ i md id -> eta_record id = false)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    option (neutral_comparison_result p.(problem_context) left right p.(problem_type)).
Proof.
  destruct (decompose_app left) as [h args] eqn:spine. destruct h.
  all: tryif lazymatch type of spine with
    | _ = (tFix _ _, _) => idtac
    | _ = (tCoFix _ _, _) => idtac
    | _ => fail end then idtac else exact None.
  - destruct (retained_fix_head_typed left hl) as [head|]; [|exact None].
    pose (covered := retained_fix_walks p left mfix idx args spine nonproof trace head
      type_value nonfunction nonrecord).
    pose (compareD := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context); problem_left := a.(aa_dom); problem_right := b;
        problem_type := tSort a.(aa_sdom); problem_sort := Sort.super a.(aa_sdom); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q eq_refl (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_introl eq_refl)))))) : recursive_domain_comparator p.(problem_context) args).
    pose (compareC := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context) ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom);
        problem_left := a.(aa_cod); problem_right := b; problem_type := tSort a.(aa_scod);
        problem_sort := Sort.super a.(aa_scod); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q eq_refl (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_intror (or_introl eq_refl))))))) : recursive_codomain_comparator p.(problem_context) args).
    pose (compareA := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context); problem_left := a.(aa_arg); problem_right := b;
        problem_type := a.(aa_dom); problem_sort := a.(aa_sdom); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q eq_refl (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_intror (or_intror eq_refl))))))) : recursive_argument_comparator p.(problem_context) args).
    assert (included : forall a, List.In a (arguments left) -> List.In a args).
    { unfold arguments. rewrite spine. exact (fun _ h => h). }
    destruct (compare_recursive_spine p.(problem_context) args compareD compareC compareA
      (compare_recursive_block p later supported p.(problem_context) mfix args covered)
      left right p.(problem_type) p.(problem_sort) included hl hr p.(problem_type_sorted))
      as [answer|]; [exact (Some answer)|exact None].
  - destruct p.(problem_kind) eqn:value; [|exact None].
    pose (covered := retained_cofix_walks p left mfix idx args spine value nonproof trace
      (type_value eq_refl) (nonfunction eq_refl) (nonrecord eq_refl)).
    pose (compareD := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context); problem_left := a.(aa_dom); problem_right := b;
        problem_type := tSort a.(aa_sdom); problem_sort := Sort.super a.(aa_sdom); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q eq_refl (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_introl eq_refl)))))) : recursive_domain_comparator p.(problem_context) args).
    pose (compareC := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context) ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom);
        problem_left := a.(aa_cod); problem_right := b; problem_type := tSort a.(aa_scod);
        problem_sort := Sort.super a.(aa_scod); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q eq_refl (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_intror (or_introl eq_refl))))))) : recursive_codomain_comparator p.(problem_context) args).
    pose (compareA := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context); problem_left := a.(aa_arg); problem_right := b;
        problem_type := a.(aa_dom); problem_sort := a.(aa_sdom); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q eq_refl (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_intror (or_intror eq_refl))))))) : recursive_argument_comparator p.(problem_context) args).
    assert (included : forall a, List.In a (arguments left) -> List.In a args).
    { unfold arguments. rewrite spine. exact (fun _ h => h). }
    destruct (compare_recursive_spine p.(problem_context) args compareD compareC compareA
      (compare_recursive_block p later supported p.(problem_context) mfix args covered)
      left right p.(problem_type) p.(problem_sort) included hl hr p.(problem_type_sorted))
      as [answer|]; [exact (Some answer)|exact None].
Defined.

Definition isconv_retained_recursive_step_using
    (complete : typed_view_comparator) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> view_problem_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (type_value : p.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
    (nonfunction : p.(problem_kind) = CompareValue ->
      match p.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : p.(problem_kind) = CompareValue -> forall i u params md id,
      p.(problem_type) = tInd i u params -> declared_inductive Σ i md id -> eta_record id = false)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv left right p.(problem_type) ∥)).
Proof.
  destruct (compare_retained_recursive_step p (fun q _ lower => later q lower) supported nonproof
    type_value nonfunction nonrecord hl hr trace) as [answer|]; [|exact None].
  refine (Some _).
  destruct (finish_recursive_comparison hl hr p.(problem_type_sorted) answer) as [result|];
    [exact result|exact (isconv_or_refute complete hl hr p.(problem_type_sorted))].
Defined.

Lemma application_head_conversion_of_agreement {Γ na sa sb D B f a na' sa' sb' D' B' g b}
    (agreement : ∥ declarative_neutral_agree Σ Γ
      (tApp na sa sb D B f a) (tApp na' sa' sb' D' B' g b) ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb D B) ∥.
Proof. destruct agreement as [agreement]. depelim agreement. apply sq. assumption. Qed.

Lemma projection_head_conversion_of_agreement {Γ pj pj' inst inst' pars pars' ps ps' c c'}
    (family : pj' = pj)
    (agreement : ∥ declarative_neutral_agree Σ Γ
      (tProj pj inst pars ps c) (tProj pj' inst' pars' ps' c') ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv c c' (tInd pj.(proj_ind) inst pars) ∥.
Proof. subst pj'. destruct agreement as [agreement]. depelim agreement. apply sq. assumption. Qed.

Lemma projection_heads_of_agreement {Γ pj pj' inst inst' pars pars' ps ps' c c'}
    (family : pj' = pj)
    (agreement : ∥ declarative_neutral_agree Σ Γ
      (tProj pj inst pars ps c) (tProj pj' inst' pars' ps' c') ∥) :
  ∥ declarative_neutral_agree Σ Γ c c' ∥.
Proof. subst pj'. destruct agreement as [agreement]. apply sq.
  exact (declarative_neutral_proj_head_agreement agreement).
Qed.

Lemma projection_parameters_of_agreement {Γ pj pj' inst inst' pars pars' ps ps' c c' md id}
    (family : pj' = pj) (declared : declared_inductive Σ pj.(proj_ind) md id)
    (agreement : ∥ declarative_neutral_agree Σ Γ
      (tProj pj inst pars ps c) (tProj pj' inst' pars' ps' c') ∥) :
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ pars pars'
      (List.rev (subst_instance inst md.(ind_params))) ∥.
Proof.
  subst pj'. destruct agreement as [agreement].
  pose proof wfΣ as wellformed. destruct wellformed as [w].
  destruct (declarative_neutral_proj_left agreement)
    as [u2 [pars2 [ps2 [c2 [mdecl [idecl [cdecl [pdecl
      [same [hd2 [sorts [instances [walk scrut]]]]]]]]]]]]].
  noconf same.
  assert (mdecl = md /\ idecl = id) as [-> ->].
  { pose proof declared as h1. pose proof (proj1 (proj1 hd2)) as h2.
    unshelve eapply declared_inductive_to_gen in h1; tea.
    unshelve eapply declared_inductive_to_gen in h2; tea.
    exact (declared_inductive_inj h1 h2). }
  apply sq. exact (cumul_ctx_inst_impl (cumul' := typed_cumul (Σ := Σ)) walk
    (fun a a' A0 cc => (cc, cumul_typing w _ Conv a a' A0 cc))).
Qed.

(** Compare the components of a retained neutral without turning failure of
    head agreement into failure of conversion at its possibly eta type. *)
Definition compare_retained_neutral_step_with_guards
    (compare_guard : typed_view_attempt) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> retained_view_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (type_value : p.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
    (nonfunction : p.(problem_kind) = CompareValue ->
      match p.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : p.(problem_kind) = CompareValue -> forall i u args md id,
      p.(problem_type) = tInd i u args -> declared_inductive Σ i md id -> eta_record id = false)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    option (neutral_comparison_result p.(problem_context) left right p.(problem_type)).
Proof.
  destruct p as [Γ t u A s kind ht hu hAs]. cbn in *.
  destruct (compare_retained_recursive_step
    {| problem_context := Γ; problem_left := t; problem_right := u;
      problem_type := A; problem_sort := s; problem_kind := kind;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
    (fun q value lower => retained_value_decision q value (later q lower))
    supported nonproof type_value nonfunction nonrecord hl hr
    trace) as [[yes|[error no]]|];
    [exact (Some (inl yes))|exact (Some (inr (original_error left right error, no)))|].
  destruct (neutral_heads_eqb left right) eqn:heads_match.
  2: { refine (Some (inr (shape_rejection_error left right, _))).
    intros [agreement]. pose proof (declarative_neutral_heads_agree agreement) as same.
    rewrite heads_match in same. discriminate same. }
  destruct (reject_application_annotations hl hr) as [[error no]|];
    [exact (Some (inr (error, no)))|].
  destruct (congruence_view Γ A left right) as
    [v_same|v_irrel
    |v_p v_inst v_pars v_ps v_ind v_inst' v_args v_arg v_left_eq v_family v_selected v_instances
    |v_p v_inst v_pars v_ps v_ind v_inst' v_args v_arg v_right_eq v_family v_selected v_instances
    |v_sl v_sr v_left_eq v_right_eq
    |v_na v_sA v_sB v_dom v_cod v_type_eq
    |v_na v_sA v_sB v_dom v_cod v_f v_a v_na' v_sA' v_sB' v_dom' v_cod' v_f' v_a'
     v_left_eq v_right_eq v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    |v_na v_sA v_sB v_dom v_cod v_na' v_sA' v_sB' v_dom' v_cod'
     v_left_eq v_right_eq v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    |v_ind v_inst v_args v_md v_id v_cd v_type_eq v_declared v_record
    |v_ind v_inst v_args v_ind' v_inst' v_args' v_md v_id v_left_eq v_right_eq v_family v_declared
     v_instances
    |v_ind v_k v_inst v_args v_ind' v_k' v_inst' v_args' v_md v_id v_cd v_left_eq v_right_eq v_family v_index
     v_declared v_instances
    |v_na v_sB v_b v_B v_x v_T v_na' v_sB' v_b' v_B' v_x' v_T' v_left_eq v_right_eq v_ename v_esort v_ebody
     v_ecodom
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_eframe v_ebranches
     v_declared
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_einst v_esorts v_ebrs
     v_declared
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_einst v_esorts
     v_ebranches v_declared
    |v_pj v_inst v_pars v_ps v_c v_pj' v_inst' v_pars' v_ps' v_c' v_md v_id v_cd v_pd v_left_eq v_right_eq
     v_family v_einst v_declared v_sorts v_ws'
    |v_knc v_inst v_knc' v_inst' v_decl v_left_eq v_right_eq v_family v_declared v_instances
    |v_mfix v_idx v_mfix' v_idx' v_left_eq v_right_eq v_eidx v_frames
    |v_mfix v_idx v_mfix' v_idx' v_left_eq v_right_eq v_eidx v_frames|].
  all: tryif lazymatch goal with
    | _ : ?l = tApp _ _ _ _ _ _ _, _ : ?r = tApp _ _ _ _ _ _ _ |- _ => idtac
    | _ : ?l = tCase _ _ _ _, _ : ?r = tCase _ _ _ _ |- _ => idtac
    | _ : ?l = tProj _ _ _ _ _, _ : ?r = tProj _ _ _ _ _ |- _ => idtac
    | _ : ?l = tConst _ _, _ : ?r = tConst _ _ |- _ => idtac
    | _ => fail end then idtac else exact None.
  - subst left right.
    destruct (PCUICNormalSyntax.isFixApp v_f) eqn:nonfix; [exact None|].
    destruct (guarded_neutral_head_typed_using compare_guard
      (tApp v_na v_sA v_sB v_dom v_cod v_f v_a) hl) as [neutral|]; [|exact None].
    pose (parent := {| problem_context := Γ;
      problem_left := t; problem_right := u;
      problem_type := A; problem_sort := s; problem_kind := kind;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
    pose (select := retained_application_components parent v_na v_sA v_sB v_dom v_cod v_f v_a
      nonproof trace neutral nonfix type_value nonfunction nonrecord supported).
    pose (qD := {| problem_context := Γ; problem_left := v_dom; problem_right := v_dom';
      problem_type := tSort v_sA; problem_sort := Sort.super v_sA; problem_kind := CompareValue;
      problem_left_typed := app_domain wfΣ hl;
      problem_right_typed := app_right_domain wfΣ hr v_sortsA v_wsA;
      problem_type_sorted := sort_of_sort_typing (typing_context hl) v_wsA |}).
    destruct (retained_value_decision qD eq_refl (later qD (select qD ltac:(right; left; reflexivity))))
      as [domains|e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (recursive_application_domains qD.(problem_left_typed) qD.(problem_right_typed) agreement)). }
    pose (qC := {| problem_context := Γ ,, vass v_na v_sA v_dom;
      problem_left := v_cod; problem_right := v_cod';
      problem_type := tSort v_sB; problem_sort := Sort.super v_sB; problem_kind := CompareValue;
      problem_left_typed := app_codomain wfΣ hl;
      problem_right_typed := app_right_codomain wfΣ hr (app_binder wfΣ hl) v_annots
        v_sortsA v_sortsB v_wsB domains;
      problem_type_sorted := sort_of_sort_typing (typing_context (app_codomain wfΣ hl)) v_wsB |}).
    destruct (retained_value_decision qC eq_refl (later qC (select qC ltac:(right; right; left; reflexivity))))
      as [codomains|e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (recursive_application_codomains qC.(problem_left_typed) qC.(problem_right_typed) agreement)). }
    pose (qH := {| problem_context := Γ; problem_left := v_f; problem_right := v_f';
      problem_type := tProd v_na v_sA v_sB v_dom v_cod;
      problem_sort := Sort.sort_of_product v_sA v_sB; problem_kind := CompareNeutral;
      problem_left_typed := app_head wfΣ hl;
      problem_right_typed := app_right_head wfΣ hr (app_binder wfΣ hl) (app_codomain wfΣ hl)
        v_annots v_sortsA v_wsA' v_sortsB v_wsB' domains codomains;
      problem_type_sorted := app_product_sorting wfΣ hl |}).
    destruct (later qH (select qH ltac:(left; reflexivity))) as [decision|head_kind e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (fst (snd (recursive_application_components agreement)))). }
    destruct decision as [heads|e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (application_head_conversion_of_agreement agreement)). }
    pose (qA := {| problem_context := Γ; problem_left := v_a; problem_right := v_a';
      problem_type := v_dom; problem_sort := v_sA; problem_kind := CompareValue;
      problem_left_typed := app_argument wfΣ hl;
      problem_right_typed := app_right_argument wfΣ hr (app_domain wfΣ hl) domains;
      problem_type_sorted := app_domain wfΣ hl |}).
    destruct (retained_value_decision qA eq_refl (later qA (select qA ltac:(right; right; right; reflexivity))))
      as [arguments|e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (snd (snd (recursive_application_components agreement)))). }
    exact (Some (inl (app_conversion wfΣ hl v_annots v_sortsA v_wsA' v_sortsB v_wsB'
      domains codomains heads arguments))).
  - subst left right.
      destruct (guarded_neutral_head_typed_using compare_guard (tCase v_ci v_p v_c v_brs) hl)
        as [neutral|]; [|exact None].
      pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := kind;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
      pose (components := retained_case_components parent v_ci v_p v_c v_brs v_md v_id
        v_declared nonproof trace neutral type_value nonfunction nonrecord supported).
      pose (parameters := proj1 components).
      pose (returns_lower := proj1 (proj2 components)).
      pose (branches_covered := proj1 (proj2 (proj2 components))).
      pose (scrutinee := proj2 (proj2 (proj2 components))).
      pose (branch_compare := retained_value_branch_compare parent Γ v_ci v_md v_id v_p
        (fun q value lower => retained_value_decision q value (later q lower)) supported).

      destruct (compare_retained_value_telescope Γ parent supported
        (fun q value lower => retained_value_decision q value (later q lower))
        (List.rev (ind_telescope v_md v_id v_p.(puinst)))
        (v_p.(pparams) ++ v_p.(pindices)) (v_p'.(pparams) ++ v_p'.(pindices))
        (case_telescope_wf wfΣ v_declared hl)
        (case_parameters wfΣ v_declared hl)
        (case_right_parameters wfΣ v_einfo (instance_comparison_refl (pred_frame_inst v_eframe)) v_declared hl hr)
        parameters) as [indices|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_parameters_of_agreement v_einfo v_declared agreement))].
      pose (qS := {| problem_context := Γ; problem_left := v_c; problem_right := v_c';
        problem_type := tInd v_ci.(ci_ind) v_p.(puinst) (v_p.(pparams) ++ v_p.(pindices));
        problem_sort := subst_instance_sort v_p.(puinst) v_id.(ind_sort);
        problem_kind := match v_id.(ind_relevance) with Relevant => CompareNeutral | Irrelevant => CompareValue end;
        problem_left_typed := (case_scrutinee wfΣ v_declared hl);
        problem_right_typed := (case_right_scrutinee_moved wfΣ v_einfo (instance_comparison_refl (pred_frame_inst v_eframe))
          v_declared hl hr
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices));
        problem_type_sorted := (case_scrutinee_sorting wfΣ v_declared hl) |}).
      destruct (try_finish_retained_view_result_using compare_guard qS
        (later qS (scrutinee qS ltac:(unfold case_scrutinee_component;
        destruct v_id.(ind_relevance) eqn:rel; [left|right]; split; reflexivity)))) as [decision|]; [|exact None].
      destruct decision as [scrutinees|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_scrutinee_of_agreement v_einfo (case_scrutinee wfΣ v_declared hl) agreement))].
      pose (qR := {| problem_context := Γ ,,, case_predicate_context v_ci.(ci_ind) v_md v_id v_p;
        problem_left := v_p.(preturn); problem_right := v_p'.(preturn);
        problem_type := tSort v_p.(psort); problem_sort := Sort.super v_p.(psort);
        problem_kind := CompareValue;
        problem_left_typed := (case_return wfΣ v_declared hl);
        problem_right_typed := (case_right_return wfΣ v_einfo v_eframe v_declared hr);
        problem_type_sorted := (case_return_sorting wfΣ v_declared hl) |}).
      destruct (retained_value_decision qR eq_refl (later qR (returns_lower qR eq_refl))) as [returns|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_returns_of_agreement v_einfo v_declared hl (problem_right_typed qR) agreement))].
      destruct (isconv_supported_branches Γ v_ci v_md v_id v_p v_p' v_eframe
        (case_predicate_cache wfΣ v_declared hl)
        (case_return wfΣ v_declared hl)
        (case_right_return wfΣ v_einfo v_eframe v_declared hr)
        returns (retained_branch_support parent Γ v_ci v_md v_id v_p)
        branch_compare
        0 v_id.(ind_ctors) v_brs v_brs' v_ebranches
        (case_branches_declared v_declared
          (case_branches_judgements (map_squash (fun d => d.2.2.2)
            (case_node_data wfΣ v_declared hl))))
        (case_right_branches wfΣ v_einfo v_declared hr) branches_covered) as [branches|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_branches_of_agreement v_einfo agreement))].
      exact (Some (inl (case_node_conversion wfΣ v_einfo v_eframe
        v_declared hl hr indices scrutinees returns branches))).
  - subst left right.
      destruct (guarded_neutral_head_typed_using compare_guard (tCase v_ci v_p v_c v_brs) hl)
        as [neutral|]; [|exact None].
      pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := kind;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
      pose (components := retained_case_components parent v_ci v_p v_c v_brs v_md v_id
        v_declared nonproof trace neutral type_value nonfunction nonrecord supported).
      pose (parameters := proj1 components).
      pose (returns_lower := proj1 (proj2 components)).
      pose (branches_covered := proj1 (proj2 (proj2 components))).
      pose (scrutinee := proj2 (proj2 (proj2 components))).


      destruct (compare_retained_value_telescope Γ parent supported
        (fun q value lower => retained_value_decision q value (later q lower))
        (List.rev (ind_telescope v_md v_id v_p.(puinst)))
        (v_p.(pparams) ++ v_p.(pindices)) (v_p'.(pparams) ++ v_p'.(pindices))
        (case_telescope_wf wfΣ v_declared hl)
        (case_parameters wfΣ v_declared hl)
        (case_right_parameters wfΣ v_einfo v_einst v_declared hl hr) parameters)
as [indices|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_parameters_of_agreement v_einfo v_declared agreement))].
      pose (qS := {| problem_context := Γ; problem_left := v_c; problem_right := v_c';
        problem_type := tInd v_ci.(ci_ind) v_p.(puinst) (v_p.(pparams) ++ v_p.(pindices));
        problem_sort := subst_instance_sort v_p.(puinst) v_id.(ind_sort);
        problem_kind := match v_id.(ind_relevance) with Relevant => CompareNeutral | Irrelevant => CompareValue end;
        problem_left_typed := (case_scrutinee wfΣ v_declared hl);
        problem_right_typed := (case_right_scrutinee_moved wfΣ v_einfo v_einst v_declared hl hr
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices));
        problem_type_sorted := (case_scrutinee_sorting wfΣ v_declared hl) |}).
      destruct (try_finish_retained_view_result_using compare_guard qS
        (later qS (scrutinee qS ltac:(unfold case_scrutinee_component;
        destruct v_id.(ind_relevance) eqn:rel; [left|right]; split; reflexivity)))) as [decision|]; [|exact None].
      destruct decision as [scrutinees|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_scrutinee_of_agreement v_einfo (case_scrutinee wfΣ v_declared hl) agreement))].
      pose (qR := {| problem_context := Γ ,,, case_predicate_context v_ci.(ci_ind) v_md v_id v_p;
        problem_left := v_p.(preturn); problem_right := v_p'.(preturn);
        problem_type := tSort v_p.(psort); problem_sort := Sort.super v_p.(psort);
        problem_kind := CompareValue;
        problem_left_typed := (case_return wfΣ v_declared hl);
        problem_right_typed := (case_right_return_frame wfΣ v_einfo v_einst v_esorts v_declared hl hr indices);
        problem_type_sorted := (case_return_sorting wfΣ v_declared hl) |}).
      destruct (retained_value_decision qR eq_refl (later qR (returns_lower qR eq_refl))) as [returns|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_returns_of_agreement v_einfo v_declared hl (problem_right_typed qR) agreement))].
      exact (Some (inl (case_frame_node_conversion wfΣ v_einfo v_einst v_esorts
        v_declared hl hr indices scrutinees returns
        (case_branches_same wfΣ v_ebrs v_declared hl)))).
  - subst left right.
      destruct (guarded_neutral_head_typed_using compare_guard (tCase v_ci v_p v_c v_brs) hl)
        as [neutral|]; [|exact None].
      pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := kind;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
      pose (components := retained_case_components parent v_ci v_p v_c v_brs v_md v_id
        v_declared nonproof trace neutral type_value nonfunction nonrecord supported).
      pose (parameters := proj1 components).
      pose (returns_lower := proj1 (proj2 components)).
      pose (branches_covered := proj1 (proj2 (proj2 components))).
      pose (scrutinee := proj2 (proj2 (proj2 components))).
      pose (branch_compare := retained_value_branch_compare parent Γ v_ci v_md v_id v_p
        (fun q value lower => retained_value_decision q value (later q lower)) supported).

      destruct (compare_retained_value_telescope Γ parent supported
        (fun q value lower => retained_value_decision q value (later q lower))
        (List.rev (ind_telescope v_md v_id v_p.(puinst)))
        (v_p.(pparams) ++ v_p.(pindices)) (v_p'.(pparams) ++ v_p'.(pindices))
        (case_telescope_wf wfΣ v_declared hl)
        (case_parameters wfΣ v_declared hl)
        (case_right_parameters wfΣ v_einfo v_einst v_declared hl hr) parameters)
as [indices|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_parameters_of_agreement v_einfo v_declared agreement))].
      pose (qS := {| problem_context := Γ; problem_left := v_c; problem_right := v_c';
        problem_type := tInd v_ci.(ci_ind) v_p.(puinst) (v_p.(pparams) ++ v_p.(pindices));
        problem_sort := subst_instance_sort v_p.(puinst) v_id.(ind_sort);
        problem_kind := match v_id.(ind_relevance) with Relevant => CompareNeutral | Irrelevant => CompareValue end;
        problem_left_typed := (case_scrutinee wfΣ v_declared hl);
        problem_right_typed := (case_right_scrutinee_moved wfΣ v_einfo v_einst v_declared hl hr
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices));
        problem_type_sorted := (case_scrutinee_sorting wfΣ v_declared hl) |}).
      destruct (try_finish_retained_view_result_using compare_guard qS
        (later qS (scrutinee qS ltac:(unfold case_scrutinee_component;
        destruct v_id.(ind_relevance) eqn:rel; [left|right]; split; reflexivity)))) as [decision|]; [|exact None].
      destruct decision as [scrutinees|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_scrutinee_of_agreement v_einfo (case_scrutinee wfΣ v_declared hl) agreement))].
      pose (qR := {| problem_context := Γ ,,, case_predicate_context v_ci.(ci_ind) v_md v_id v_p;
        problem_left := v_p.(preturn); problem_right := v_p'.(preturn);
        problem_type := tSort v_p.(psort); problem_sort := Sort.super v_p.(psort);
        problem_kind := CompareValue;
        problem_left_typed := (case_return wfΣ v_declared hl);
        problem_right_typed := (case_right_return_frame wfΣ v_einfo v_einst v_esorts v_declared hl hr indices);
        problem_type_sorted := (case_return_sorting wfΣ v_declared hl) |}).
      destruct (retained_value_decision qR eq_refl (later qR (returns_lower qR eq_refl))) as [returns|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_returns_of_agreement v_einfo v_declared hl (problem_right_typed qR) agreement))].
      destruct (isconv_supported_branches_params Γ v_ci v_md v_id v_p v_p' v_c v_c' v_brs v_brs' A
        v_einst v_esorts hl (case_node_moved v_einfo hr) indices returns
        (retained_branch_support parent Γ v_ci v_md v_id v_p) branch_compare
        0 v_id.(ind_ctors) v_brs v_brs' v_ebranches
        (case_branches_declared v_declared
          (case_branches_judgements (map_squash (fun d => d.2.2.2)
            (case_node_data wfΣ v_declared hl))))
        (case_right_branches wfΣ v_einfo v_declared hr) branches_covered) as [branches|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_branches_of_agreement v_einfo agreement))].
      exact (Some (inl (case_frame_node_conversion wfΣ v_einfo v_einst v_esorts
        v_declared hl hr indices scrutinees returns branches))).
  - subst left right.
    destruct (guarded_neutral_head_typed_using compare_guard
      (tProj v_pj v_inst v_pars v_ps v_c) hl) as [neutral|]; [|exact None].
    pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
      problem_type := A; problem_sort := s; problem_kind := kind;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
    pose (components := retained_projection_components parent v_pj v_inst v_pars v_ps v_c
      v_md v_id v_cd v_pd v_declared nonproof trace neutral
      type_value nonfunction nonrecord supported).
    pose (parameters := proj1 components).
    pose (select := proj2 components).
    destruct (compare_retained_value_telescope Γ parent supported
      (fun q value lower => retained_value_decision q value (later q lower))
      (List.rev (subst_instance v_inst (ind_params v_md : context))) v_pars v_pars'
      (proj_telescope_wf wfΣ v_declared hl)
      (map_squash (fun d => d.2.2.2.1) (proj_node_data wfΣ v_declared hl))
      (proj_right_parameters wfΣ v_family v_einst v_declared hl hr) parameters)
      as [walk|e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (projection_parameters_of_agreement v_family (proj1 (proj1 v_declared)) agreement)). }
    pose (q := {| problem_context := Γ; problem_left := v_c; problem_right := v_c';
      problem_type := tInd v_pj.(proj_ind) v_inst v_pars;
      problem_sort := subst_instance_sort v_inst v_id.(ind_sort); problem_kind := CompareNeutral;
      problem_left_typed := proj_scrutinee wfΣ v_declared hl;
      problem_right_typed := proj_right_scrutinee wfΣ v_family v_einst v_declared hl hr
        (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk);
      problem_type_sorted := proj_scrutinee_sorting wfΣ v_declared hl |}).
    destruct (later q (select q eq_refl)) as [decision|head_kind e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (projection_heads_of_agreement v_family agreement)). }
    destruct decision as [scrutinees|e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (projection_head_conversion_of_agreement v_family agreement)). }
    exact (Some (inl (proj_conversion wfΣ v_family v_einst v_declared hl hr v_sorts v_ws'
      (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk) scrutinees))).
  - subst left right. exact (Some (inl (const_conversion wfΣ v_family v_declared hl hr v_instances))).
Defined.

Definition compare_retained_neutral_step_using (complete : typed_view_comparator) :=
  compare_retained_neutral_step_with_guards (structural_guard_attempt complete).
Global Arguments compare_retained_neutral_step_using _ _ _ _ _ _ _ _ {left right} _ _ _.

Definition compare_retained_neutral_with_guards
    (compare_guard : typed_view_attempt) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> retained_view_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (type_value : p.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
    (nonfunction : p.(problem_kind) = CompareValue ->
      match p.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : p.(problem_kind) = CompareValue -> forall i u args md id,
      p.(problem_type) = tInd i u args -> declared_inductive Σ i md id -> eta_record id = false) :
    option (neutral_comparison_result p.(problem_context) p.(problem_left) p.(problem_right) p.(problem_type)) :=
  compare_retained_neutral_step_with_guards compare_guard p later supported nonproof
    type_value nonfunction nonrecord p.(problem_left_typed) p.(problem_right_typed)
    (sq (C.dn_red_refl Σ p.(problem_context) p.(problem_left))).

Definition isconv_retained_neutral_step_with_guards_using
    (complete : typed_view_comparator) (compare_guard : typed_view_attempt) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> view_problem_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (type_value : p.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
    (nonfunction : p.(problem_kind) = CompareValue ->
      match p.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : p.(problem_kind) = CompareValue -> forall i u args md id,
      p.(problem_type) = tInd i u args -> declared_inductive Σ i md id -> eta_record id = false)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv left right p.(problem_type) ∥).
Proof.
  destruct (compare_retained_neutral_step_with_guards compare_guard p
    (fun q lower => RetainedDecision (later q lower)) supported nonproof
    type_value nonfunction nonrecord hl hr trace) as [answer|].
  - destruct (try_finish_neutral_comparison_using compare_guard
      hl hr p.(problem_type_sorted) answer) as [decision|];
      [exact decision|exact (isconv_view_well_founded_using complete _ _ _ _ _ hl hr p.(problem_type_sorted))].
  - exact (isconv_view_well_founded_using complete _ _ _ _ _ hl hr p.(problem_type_sorted)).
Defined.

Definition isconv_retained_neutral_step_using (complete : typed_view_comparator) :=
  isconv_retained_neutral_step_with_guards_using complete (structural_guard_attempt complete).
Global Arguments isconv_retained_neutral_step_using _ _ _ _ _ _ _ _ {left right} _ _ _.

Definition isconv_retained_construct_step_using
    (complete : typed_view_comparator) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> view_problem_result q)
    (supported : view_problem_supported p)
    (value_kind : p.(problem_kind) = CompareValue)
    ind result_inst params (type_eq : p.(problem_type) = tInd ind result_inst params)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥)
    (nonproof : Sort.is_sprop p.(problem_sort) = false) :
    conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv
      left right p.(problem_type) ∥).
Proof.
  destruct p as [Γ t u A s kind ht hu hAs]. cbn in *. subst kind. subst A.
  pose (fallback := isconv_view_well_founded_using complete Γ left right
    (tInd ind result_inst params) s hl hr hAs).
  destruct (congruence_view Γ (tInd ind result_inst params) left right) as
    [v_same|v_irrel
    |v_p v_inst v_pars v_ps v_ind v_inst' v_args v_arg v_left_eq v_family v_selected v_instances
    |v_p v_inst v_pars v_ps v_ind v_inst' v_args v_arg v_right_eq v_family v_selected v_instances
    |v_sl v_sr v_left_eq v_right_eq
    |v_na v_sA v_sB v_dom v_cod v_type_eq
    |v_na v_sA v_sB v_dom v_cod v_f v_a v_na' v_sA' v_sB' v_dom' v_cod' v_f' v_a'
     v_left_eq v_right_eq v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    |v_na v_sA v_sB v_dom v_cod v_na' v_sA' v_sB' v_dom' v_cod'
     v_left_eq v_right_eq v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    |v_ind v_inst v_args v_md v_id v_cd v_type_eq v_declared v_record
    |v_ind v_inst v_args v_ind' v_inst' v_args' v_md v_id v_left_eq v_right_eq v_family v_declared
     v_instances
    |v_ind v_k v_inst v_args v_ind' v_k' v_inst' v_args' v_md v_id v_cd v_left_eq v_right_eq v_family v_index
     v_declared v_instances
    |v_na v_sB v_b v_B v_x v_T v_na' v_sB' v_b' v_B' v_x' v_T' v_left_eq v_right_eq v_ename v_esort v_ebody
     v_ecodom
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_eframe v_ebranches
     v_declared
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_einst v_esorts v_ebrs
     v_declared
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_einst v_esorts
     v_ebranches v_declared
    |v_pj v_inst v_pars v_ps v_c v_pj' v_inst' v_pars' v_ps' v_c' v_md v_id v_cd v_pd v_left_eq v_right_eq
     v_family v_einst v_declared v_sorts v_ws'
    |v_knc v_inst v_knc' v_inst' v_decl v_left_eq v_right_eq v_family v_declared v_instances
    |v_mfix v_idx v_mfix' v_idx' v_left_eq v_right_eq v_eidx v_frames
    |v_mfix v_idx v_mfix' v_idx' v_left_eq v_right_eq v_eidx v_frames|].
  all: tryif lazymatch goal with
    | _ : ?l = tConstruct _ _ _ _, _ : ?r = tConstruct _ _ _ _ |- _ => idtac
    | _ => fail
    end then idtac else exact fallback.
  subst left right.
  destruct (eq_dec ind v_ind) as [family|different]; [|exact fallback].
  destruct (eta_record v_id) eqn:nonrecord; [exact fallback|].
  pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := tInd ind result_inst params; problem_kind := CompareValue; problem_sort := s;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
  assert (covered : retained_args_covered parent Γ v_args
    (List.rev (cstr_telescope v_ind v_md v_cd v_inst))).
  { rewrite <- family in *. clear family.
    intros certificate represented.
    destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [type_normal ->]]]]];
      [|discriminate type_eq].
    exact (retained_construct_args Γ t ind v_k v_inst v_args v_md v_id v_cd
      result_inst params ns n nA v_declared nonrecord normal (eq_trans relevance nonproof) trace). }
  destruct (isconv_retained_telescope_result Γ parent supported later
    (List.rev (cstr_telescope v_ind v_md v_cd v_inst)) v_args v_args'
    (construct_telescope_wf wfΣ v_declared hl)
    (map_squash snd (construct_node_data wfΣ v_declared hl))
    (construct_right_arguments wfΣ v_family v_index v_declared v_instances hl hr)
    covered) as [walk|e no].
  - exact (ConvSuccess (construct_conversion wfΣ v_family v_index v_declared hl hr
      v_instances (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk))).
  - refine (ConvError (original_error
      (tConstruct v_ind v_k v_inst v_args)
      (tConstruct v_ind' v_k' v_inst' v_args') e) _).
    intro converted. apply no.
    exact (construct_arguments_conversion_inverse wfΣ hInj hHeads hNorm hComparison
      v_family v_index v_declared nonrecord nonproof hl hr hAs converted).
Defined.

Lemma retained_normal_endpoint Γ t t' A ns n nA
    (normal : C.deep_normal Σ Γ t n A nA ns)
    (nonproof : Sort.is_sprop ns = false)
    (trace : C.whred Σ Γ t t') (head : C.whnf Σ Γ t') :
  exists endpoint : C.deep_normal Σ Γ t' n A nA ns,
    comparison_certificate_size (pack_comparison_certificate endpoint) <=
      comparison_certificate_size (pack_comparison_certificate normal).
Proof.
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  pose proof hNorm as normalizes. destruct normalizes as [normalizes].
  pose proof hInj as injective. destruct injective as [injective].
  unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
  depelim normal2.
  assert (same : t'0 = t').
  { exact (PCUICNormalComplete.whnf_reduct_unique wellformed normalizes injective
      normal2_1 normal2_2 trace head). }
  subst t'0.
  pose (typed := C.normal_derivation_typing Σ _ normal3).
  pose (sorted := C.normal_derivation_type_sorting Σ _
    (C.deep_normal_whnf_boundary Σ _ _ _ _ _ _ normal3)).
  exists (C.dn_normal_red Σ Γ t' t' A A' n nA ns normal1
    (C.dn_red_term Σ Γ t' t' A' ns sorted typed (C.dn_red_refl Σ Γ t')
      normal2_2 (cumul_Refl typing Σ Γ Conv t' A' typed)) normal3 e).
  pose proof (comparison_certificate_size_positive (pack_comparison_certificate normal2_1)) as positive.
  cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_size
    certified_derivation_size C.certified_derivation_rec projT1 projT2] in positive |- *. lia.
Qed.

Lemma retained_term_residual Γ t u A ns n nA
    (normal : C.deep_normal Σ Γ t n A nA ns)
    (nonproof : Sort.is_sprop ns = false)
    (step : C.whred1 Σ Γ t u)
    (converted : cumulSpec0 typing Σ Γ Conv t u A) :
  exists residual : C.deep_normal Σ Γ u n A nA ns,
    comparison_certificate_lt (pack_comparison_certificate residual)
      (pack_comparison_certificate normal).
Proof.
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  pose proof hNorm as normalizes. destruct normalizes as [normalizes].
  pose proof hInj as injective. destruct injective as [injective].
  unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
  depelim normal2.
  depelim normal2_1.
  - exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wellformed normalizes injective normal2_2 step).
  - pose proof (PCUICNormalComplete.weak_head_step_unique wellformed _ _ _ _ normal2_1_1 step) as same.
    subst u0.
    assert (converted' : cumulSpec0 typing Σ Γ Conv t u A').
    { eapply (conv_retarget (wfΣ := wellformed)); [exact converted|assumption]. }
    pose (target := (cumul_typing wellformed _ _ _ _ _ converted').2).
    assert (tail_conv : cumulSpec0 typing Σ Γ Conv u t' A').
    { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wellformed) target)| |exact c].
      now apply cumul_Sym. }
    exists (C.dn_normal_red Σ Γ u t' A A' n nA ns normal1
      (C.dn_red_term Σ Γ u t' A' ns t1 target normal2_1_2 normal2_2 tail_conv) normal3 e).
    unfold comparison_certificate_lt.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_size
      certified_derivation_size C.certified_derivation_rec projT1 projT2]. lia.
Qed.

Lemma retained_type_term_residual Γ t u s n
    (normal : C.deep_type Σ Γ t n s)
    (step : C.whred1 Σ Γ t u)
    (converted : cumulSpec0 typing Σ Γ Conv t u (tSort s)) :
  exists residual : C.deep_type Σ Γ u n s,
    comparison_certificate_lt (pack_comparison_certificate residual)
      (pack_comparison_certificate normal).
Proof.
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  pose proof hNorm as normalizes. destruct normalizes as [normalizes].
  pose proof hInj as injective. destruct injective as [injective].
  unfold C.deep_type in normal. depelim normal. depelim normal1. depelim normal1_1.
  - exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wellformed normalizes injective normal1_2 step).
  - pose proof (PCUICNormalComplete.weak_head_step_unique wellformed _ _ _ _ normal1_1_1 step) as same.
    subst u0.
    pose (target := (cumul_typing wellformed _ _ _ _ _ converted).2).
    assert (tail_conv : cumulSpec0 typing Σ Γ Conv u A' (tSort s)).
    { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wellformed) target)| |exact c].
      now apply cumul_Sym. }
    exists (C.dn_type_red Σ Γ u A' n s
      (C.dn_red_type Σ Γ u A' s target normal1_1_2 normal1_2 tail_conv) normal2).
    unfold comparison_certificate_lt.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_size
      certified_derivation_size C.certified_derivation_rec projT1 projT2]. lia.
Qed.

Lemma retained_type_residual Γ t A A1 ns ps n nA
    (normal : C.deep_normal Σ Γ t n A nA ns)
    (nonproof : Sort.is_sprop ns = false)
    (step : C.whred1 Σ Γ A A1)
    (sorted : typing Σ Γ A (tSort ps))
    (target : typing Σ Γ A1 (tSort ps))
    (converted : cumulSpec0 typing Σ Γ Conv A A1 (tSort ps)) :
  exists residual : C.deep_normal Σ Γ t n A1 nA ns,
    comparison_certificate_lt (pack_comparison_certificate residual)
      (pack_comparison_certificate normal).
Proof.
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  pose proof hNorm as normalizes. destruct normalizes as [normalizes].
  pose proof hInj as injective. destruct injective as [injective].
  unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
  depelim normal1.
  pose proof (PCUICNormalComplete.sort_of_type_unique wellformed normalizes injective t0 sorted) as sorts.
  assert (target_ns : typing Σ Γ A1 (tSort ns)).
  { exact (typing_sort_move (typing_wf_sort wellformed target) (typing_wf_sort wellformed t0)
      (compare_sort_sym' sorts) (typing_wf_local target) target). }
  assert (converted_ns : cumulSpec0 typing Σ Γ Conv A A1 (tSort ns)).
  { eapply cumul_Cumul; [exact converted| |].
    - apply type_Sort; [exact (typing_wf_local t0)|exact (typing_wf_sort wellformed t0)].
    - apply cumul_Sort; try exact (typing_wf_local t0);
        try exact (typing_wf_sort wellformed t0); try exact (typing_wf_sort wellformed sorted).
      exact (compare_sort_sym' sorts). }
  depelim normal1_1.
  - exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wellformed normalizes injective normal1_2 step).
  - pose proof (PCUICNormalComplete.weak_head_step_unique wellformed _ _ _ _ normal1_1_1 step) as same.
    subst u.
    assert (tail_conv : cumulSpec0 typing Σ Γ Conv A1 A' (tSort ns)).
    { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wellformed) target_ns)| |exact c].
      now apply cumul_Sym. }
    exists (C.dn_normal_red Σ Γ t t' A1 A' n nA ns
      (C.dn_red_type Σ Γ A1 A' ns target_ns normal1_1_2 normal1_2 tail_conv)
      normal2 normal3 e).
    unfold comparison_certificate_lt.
    cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_size
      certified_derivation_size C.certified_derivation_rec projT1 projT2]. lia.
Qed.

Lemma sort_relevance_sprop {a b : sort} :
  relevance_of_sort a = relevance_of_sort b -> Sort.is_sprop a = Sort.is_sprop b.
Proof. destruct a, b; cbn; intro e; try reflexivity; discriminate e. Qed.

(** A value at a stuck lift is normalized at the lifted type
    ([dn_normal_at_up]); reading it there is a strictly smaller certificate,
    at the lifted type's own sort, of the same relevance (TO_REVIEW note 32). *)
Lemma retained_lift_peel_residual Γ t s s' Y n nA ns
    (normal : C.deep_normal Σ Γ t n (tUp s s' Y) nA ns)
    (nonproof : Sort.is_sprop ns = false)
    (stuck : C.whnf Σ Γ (tUp s s' Y)) :
  exists nA' (residual : C.deep_normal Σ Γ t n Y nA' s),
    relevance_of_sort ns = relevance_of_sort s /\
    comparison_certificate_lt (pack_comparison_certificate residual)
      (pack_comparison_certificate normal).
Proof.
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  pose proof hNorm as normalizes. destruct normalizes as [normalizes].
  pose proof hInj as injective. destruct injective as [injective].
  unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
  depelim normal1.
  depelim normal1_1.
  2: { exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wellformed normalizes injective stuck normal1_1_1). }
  depelim normal3; try (cbn in *; contradiction).
  all: try solve [exfalso; cbn in *; congruence].
  all: try solve [exfalso; match goal with H : tUp _ _ _ = prim_type _ _ |- _ =>
    first [rewrite prim_type_equation_1 in H | rewrite prim_type_equation_2 in H
          | rewrite prim_type_equation_3 in H | rewrite prim_type_equation_4 in H | idtac];
    cbn zeta in H; discriminate H end].
  depelim normal2.
  destruct (inversion_tUp t2) as [hY [ws' leq]].
  assert (wY : { wY : C.whnf Σ Γ Y & certified_derivation_size _ wY <= certified_derivation_size _ normal3_1 }).
  { clear -normal3_1. depelim normal3_1.
    all: try solve [exfalso; exact (PCUICNormalInjectivity.deep_whne_not_up Σ Γ _ _ _ normal3_1)].
    all: try solve [exfalso; match goal with
      | H : tUp _ _ _ = mkApps _ ?l |- _ => clear -H;
          destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
      end].
    all: first
      [ match goal with h : EC.C.certified_derivation Σ (EC.C.nj_whne _ _) |- _ =>
          exists (C.dn_whnf_ne Σ Γ _ h) end
      | exists (C.dn_whnf_ind Σ Γ _ _ _)
      | exists (C.dn_whnf_sort Σ Γ _) ].
    all: cbv beta iota zeta delta [certified_derivation_size C.certified_derivation_rec]; lia. }
  destruct wY as [wY wYsize].
  assert (ch : Chain Σ Γ (tUp s s' Y) Y).
  { apply chain_lower; [exact hY|exact ws'|exact leq|apply chain_nil]. }
  assert (tY : typing Σ Γ t Y).
  { exact (type_chain_with_sortings ch (chain_target_sortings_of wellformed ch) _ t3). }
  pose proof (conv_retarget (wfΣ := wellformed) c0 tY) as cY.
  assert (rel : relevance_of_sort ns = relevance_of_sort s).
  { rewrite (PCUICConversionBoundary.compare_sort_relevance (proj1 (normal_sort_eqb_spec _ _ _) e)).
    symmetry. exact (leq_relevance_eq leq). }
  assert (nonproof_s : Sort.is_sprop s = false).
  { rewrite <- (sort_relevance_sprop rel). exact nonproof. }
  exists nA0.
  exists (C.dn_normal_red Σ Γ t t' Y Y n nA0 s
    (C.dn_red_type Σ Γ Y Y s hY (C.dn_red_refl Σ Γ Y) wY (cumul_Refl typing Σ Γ Conv Y (tSort s) hY))
    (C.dn_red_term Σ Γ t t' Y s hY tY normal2_1 normal2_2 cY) normal3_2 nonproof_s).
  split; [exact rel|].
  unfold comparison_certificate_lt.
  cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_size
    certified_derivation_size C.certified_derivation_rec projT1 projT2] in *.
  lia.
Qed.

Definition expose_retained_problem_type_with_guards
    (compare_guard : typed_view_attempt) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> view_problem_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv
      left right p.(problem_type) ∥)).
Proof.
  destruct p as [Γ t u A s kind ht hu hAs]. cbn in *.
  destruct kind; [|exact None].
  destruct (guarded_whnf_head_using compare_guard Γ left hl) as [head|]; [|exact None].
  destruct (guarded_head_step_using compare_guard Γ A (tSort s) hAs) as [[A1 [step judgement]]|]; [|exact None].
  pose (sorted := map_squash fst judgement).
  pose (converted := map_squash snd judgement).
  assert (ht1 : ∥ typing Σ Γ left A1 ∥).
  { pose proof hl as actual. destruct actual as [actual].
    pose proof sorted as target. destruct target as [target].
    pose proof converted as conv. destruct conv as [conv].
    apply sq. eapply type_Conv; [exact actual|exact target|exact conv]. }
  assert (hu1 : ∥ typing Σ Γ right A1 ∥).
  { pose proof hr as actual. destruct actual as [actual].
    pose proof sorted as target. destruct target as [target].
    pose proof converted as conv. destruct conv as [conv].
    apply sq. eapply type_Conv; [exact actual|exact target|exact conv]. }
  pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := A; problem_sort := s; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
  pose (q := {| problem_context := Γ; problem_left := left; problem_right := right;
    problem_type := A1; problem_sort := s; problem_kind := CompareValue;
    problem_left_typed := ht1; problem_right_typed := hu1; problem_type_sorted := sorted |}).
  assert (lower : view_problem_retained_lt q parent).
  { split; [exact supported|]. intros certificate represented.
    destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [eqA [n [type_normal ->]]]]].
    - pose proof step as actual_step. destruct actual_step as [actual_step].
      pose proof hAs as actual_sorted. destruct actual_sorted as [actual_sorted].
      pose proof sorted as actual_target. destruct actual_target as [actual_target].
      pose proof converted as actual_conv. destruct actual_conv as [actual_conv].
      pose proof trace as actual_trace. destruct actual_trace as [actual_trace].
      pose proof head as actual_head. destruct actual_head as [actual_head].
      destruct (retained_normal_endpoint Γ t left A ns n nA normal (eq_trans relevance nonproof)
        actual_trace actual_head) as [endpoint bound].
      destruct (retained_type_residual Γ left A A1 ns s n nA endpoint (eq_trans relevance nonproof)
        actual_step actual_sorted actual_target actual_conv) as [residual smaller].
      exists (pack_comparison_certificate residual). split.
      2: { unfold comparison_certificate_lt in *. exact (Nat.lt_le_trans _ _ _ smaller bound). }
      left. exists ns, n, nA, residual. split; [exact relevance|reflexivity].
    - cbn in eqA. subst A. destruct step as [actual_step].
      pose proof (PCUICNormalComplete.step_not_value_former _ _ _ actual_step) as invalid.
      discriminate invalid. }
  destruct (later q lower) as [yes|e no].
  - refine (Some (ConvSuccess _)).
    pose proof hAs as initial_sorted. destruct initial_sorted as [initial_sorted].
    pose proof converted as type_conv. destruct type_conv as [type_conv].
    destruct yes as [yes]. apply sq.
    eapply cumul_Cumul; [exact yes|exact initial_sorted|]. now apply cumul_Sym.
  - refine (Some (ConvError (original_error left right e) _)).
    intro converted_at_source. apply no.
    destruct wfΣ as [wellformed]. destruct ht1 as [typed_at_target].
    destruct converted_at_source as [converted_at_source]. apply sq.
    exact (conversion_retype wellformed converted_at_source typed_at_target).
Defined.

Definition expose_retained_problem_type_using (complete : typed_view_comparator) :=
  expose_retained_problem_type_with_guards (structural_guard_attempt complete).
Global Arguments expose_retained_problem_type_using _ _ _ _ _ {left right} _ _ _.

(** The certificate driver retains the source request while head reduction
    changes its visible syntax. Congruence and eta select the corresponding
    normalization premises, even when substitution grows the exposed child. *)
(** The type heads the retained driver dispatches on: eta needs a product and
    record eta needs an inductive, and a sort is where two types meet. Every
    other head is either a type redex, which the exposure above steps,
    or stuck. *)
Definition dispatched_type_head (A : term) : bool :=
  match A with
  | tSort _ | tProd _ _ _ _ _ | tInd _ _ _ => true
  | _ => false
  end.

(** A stuck lift is not dispatched either: its values are compared at the
    type it lifts ([dn_normal_at_up]), which the retained steps below do not
    read, so such a problem goes to the complete comparator. *)
Definition lifted_type_head (A : term) : bool :=
  match A with tUp _ _ _ => true | _ => false end.

Lemma undispatched_not_product {A : term} :
  dispatched_type_head A = false -> lifted_type_head A = false ->
  match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end.
Proof.
  destruct A; cbn; intros undispatched unlifted;
    try discriminate undispatched; try discriminate unlifted; exact I.
Qed.

Lemma undispatched_not_inductive {A : term} :
  dispatched_type_head A = false ->
  forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false.
Proof.
  destruct A; intro undispatched; try discriminate undispatched.
  all: intros ind0 inst0 args0 md0 id0 impossible; discriminate impossible.
Qed.

(** A comparison at a type head the driver does not dispatch on. The retained
    congruence never reads that head: the order it decreases is the left
    term's own certificate, and only eta and record eta need the type. So the
    two retained steps run here exactly as they do for a neutral request, once
    the type is known to be in weak-head normal form. A type that is not even
    that is left to the structural driver. *)
Definition isconv_retained_stuck_step_with_guards_using
    (complete : typed_view_comparator) (compare_guard : typed_view_attempt) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> view_problem_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (undispatched : dispatched_type_head p.(problem_type) = false)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv
      left right p.(problem_type) ∥).
Proof.
  pose (fallback := isconv_view_well_founded_using complete p.(problem_context)
    left right p.(problem_type) p.(problem_sort) hl hr p.(problem_type_sorted)).
  destruct (lifted_type_head p.(problem_type)) eqn:unlifted; [exact fallback|].
  destruct (guarded_whnf_head_using compare_guard p.(problem_context) p.(problem_type)
    p.(problem_type_sorted)) as [stable|]; [|exact fallback].
  destruct (isconv_retained_recursive_step_using complete p later supported nonproof
    (fun _ => stable) (fun _ => undispatched_not_product undispatched unlifted)
    (fun _ => undispatched_not_inductive undispatched) hl hr trace)
    as [answer|]; [exact answer|].
  exact (isconv_retained_neutral_step_with_guards_using complete compare_guard p later supported nonproof
    (fun _ => stable) (fun _ => undispatched_not_product undispatched unlifted)
    (fun _ => undispatched_not_inductive undispatched) hl hr trace).
Defined.

Definition isconv_retained_stuck_step_using (complete : typed_view_comparator) :=
  isconv_retained_stuck_step_with_guards_using complete (structural_guard_attempt complete).
Global Arguments isconv_retained_stuck_step_using _ _ _ _ _ _ {left right} _ _ _.

Definition retained_view_problem_body_with_guards_using
    (complete : typed_view_comparator) (compare_guard : typed_view_attempt) (p : view_problem)
    (recurse : forall q, view_problem_retained_lt q p ->
      view_problem_supported q -> view_problem_result q)
    (supported : view_problem_supported p) : view_problem_result p.
Proof.
  pose (later := fun q lower => recurse q lower (view_problem_child_supported p q lower)).
  destruct p as [Γ t u A s kind ht hu hAs].
  destruct (eq_dec t u) as [same|different];
    [exact (ConvSuccess (reflexivity_conversion ht same))|].
  destruct (Sort.is_sprop s) eqn:nonproof.
  - exact (isconv_view_well_founded_using complete Γ t u A s ht hu hAs).
  - refine (@compare_head_pair (guarded_head_step_using compare_guard) true Γ t A s _ t u ht hu hAs
      (sq (C.dn_red_refl Σ Γ t))
      (Acc_intro_generator 1000 (view_head_pair_well_founded Γ A s hAs nonproof) (t, u))).
    intros t' u' ht' hu' trace.
    destruct (expose_retained_problem_type_with_guards compare_guard
      {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := kind;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
      later supported nonproof ht' hu' trace) as [answer|]; [exact answer|].
    pose (exposed_fallback := fun _ : unit => isconv_view_well_founded_using complete Γ t' u' A s ht' hu' hAs).
    destruct (reject_incompatible_heads ht' hu' hAs) as [[error no]|];
      [exact (ConvError error no)|].
    destruct kind.
    2: {
      destruct (isconv_retained_recursive_step_using complete
        {| problem_context := Γ; problem_left := t; problem_right := u;
          problem_type := A; problem_sort := s; problem_kind := CompareNeutral;
          problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
        later supported nonproof
        ltac:(intro impossible; discriminate impossible)
        ltac:(intro impossible; discriminate impossible)
        ltac:(intro impossible; discriminate impossible) ht' hu' trace) as [answer|]; [exact answer|].
      refine (isconv_retained_neutral_step_with_guards_using complete compare_guard
        {| problem_context := Γ; problem_left := t; problem_right := u;
          problem_type := A; problem_sort := s; problem_kind := CompareNeutral;
          problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
        later supported nonproof _ _ _ ht' hu' trace).
      all: intro impossible; discriminate impossible. }
    destruct (dispatched_type_head A) eqn:dispatched.
    2: { exact (isconv_retained_stuck_step_with_guards_using complete compare_guard
      {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu;
        problem_type_sorted := hAs |}
      later supported nonproof dispatched ht' hu' trace). }
    destruct A as [n|id|n xs|s0|us us' ut|na sa sb dom cod|na sa sb dom cod body
      |na sb val ty body out|na sa sb dom cod fn arg|kn inst|ind inst args
      |ind k inst args|ci pred scrut brs|pr inst params ps scrut|ds idx|ds idx|prim].
    all: try discriminate dispatched.
    + destruct (isconv_retained_recursive_step_using complete
        {| problem_context := Γ; problem_left := t; problem_right := u;
          problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
          problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
        later supported nonproof ltac:(intros _; apply whnf_of_value_former; reflexivity) (fun _ => I)
        ltac:(intros _ ni nu np md id impossible declared; discriminate impossible)
        ht' hu' trace) as [answer|]; [exact answer|].
      destruct (congruence_view Γ (tSort s0) t' u') as
    [same|irrel
    |p inst pars ps ind inst' args arg left_eq family selected instances
    |p inst pars ps ind inst' args arg right_eq family selected instances
    |sl sr left_eq right_eq
    |na sA sB dom cod type_eq
    |na sA sB dom cod f a na' sA' sB' dom' cod' f' a'
     left_eq right_eq annots sortsA wsA wsA' sortsB wsB wsB'
    |na sA sB dom cod na' sA' sB' dom' cod'
     left_eq right_eq annots sortsA wsA wsA' sortsB wsB wsB'
    |ind inst args md id cd type_eq declared record
    |ind inst args ind' inst' args' md id left_eq right_eq family declared
     instances
    |ind k inst args ind' k' inst' args' md id cd left_eq right_eq family index
     declared instances
    |na sB b B x T na' sB' b' B' x' T' left_eq right_eq ename esort ebody
     ecodom
    |ci p c brs ci' p' c' brs' md id left_eq right_eq einfo eframe ebranches
     declared
    |ci p c brs ci' p' c' brs' md id left_eq right_eq einfo einst esorts ebrs
     declared
    |ci p c brs ci' p' c' brs' md id left_eq right_eq einfo einst esorts
     ebranches declared
    |pj inst pars ps c pj' inst' pars' ps' c' md id cd pd left_eq right_eq
     family einst declared sorts ws'
    |knc inst knc' inst' decl left_eq right_eq family declared instances
    |mfix idx mfix' idx' left_eq right_eq eidx frames
    |mfix idx mfix' idx' left_eq right_eq eidx frames|].
      all: tryif lazymatch goal with
        | left_eq : ?left = tApp _ _ _ _ _ _ _, right_eq : ?right = tApp _ _ _ _ _ _ _ |- _ => idtac
        | left_eq : ?left = tCase _ _ _ _, right_eq : ?right = tCase _ _ _ _ |- _ => idtac
        | left_eq : ?left = tProj _ _ _ _ _, right_eq : ?right = tProj _ _ _ _ _ |- _ => idtac
        | left_eq : ?left = tProd _ _ _ _ _, right_eq : ?right = tProd _ _ _ _ _ |- _ => idtac
        | left_eq : ?left = tInd _ _ _, right_eq : ?right = tInd _ _ _ |- _ => idtac
        | _ => fail
        end then idtac else exact (exposed_fallback tt).
      * refine (isconv_retained_neutral_step_with_guards_using complete compare_guard
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact ltac:(intros _; apply whnf_of_value_former; reflexivity).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
      * subst t' u'.
        pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
          problem_type := tSort s0; problem_kind := CompareValue; problem_sort := s;
          problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
        exact (compare_product_components ht' hu' annots sortsA wsA wsA' sortsB wsB wsB'
          (fun q component => later q (retained_product_component_lower parent
            na sA sB dom cod s0 eq_refl eq_refl nonproof trace supported q component))).
      * subst t' u'.
      pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := tSort s0; problem_kind := CompareValue; problem_sort := s;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
      assert (covered : retained_args_covered parent Γ args (List.rev (ind_telescope md id inst))).
      { intros certificate represented.
        destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [type_normal ->]]]]].
        - exact (retained_ind_args Γ t ind inst args md id s0 ns n nA
            declared normal (eq_trans relevance nonproof) trace).
        - cbn in type_eq. noconf type_eq.
          exact (retained_type_ind_args Γ t ind inst args md id s0 n declared type_normal trace). }
      destruct (isconv_retained_telescope_result Γ parent supported later
        (List.rev (ind_telescope md id inst)) args args'
        (ind_telescope_wf wfΣ declared ht')
        (map_squash snd (ind_node_data wfΣ declared ht'))
        (ind_right_arguments wfΣ family declared instances ht' hu') covered)
        as [walk|e no];
        [| (* a refuted argument refutes the two nodes: at a sort the type
              former agreement IS the walk over the arguments *)
           refine (ConvError (original_error (tInd ind inst args)
             (tInd ind' inst' args') e) _); intro converted;
           exact (no (ind_node_arguments_moved wfΣ hInj hHeads family declared
             ht' hu' converted))
         ].
      exact (ConvSuccess (ind_conversion wfΣ family declared ht' hu' instances
        (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk))).
      * refine (isconv_retained_neutral_step_with_guards_using complete compare_guard
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact ltac:(intros _; apply whnf_of_value_former; reflexivity).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
      * refine (isconv_retained_neutral_step_with_guards_using complete compare_guard
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact ltac:(intros _; apply whnf_of_value_former; reflexivity).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
      * refine (isconv_retained_neutral_step_with_guards_using complete compare_guard
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact ltac:(intros _; apply whnf_of_value_former; reflexivity).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
      * refine (isconv_retained_neutral_step_with_guards_using complete compare_guard
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact ltac:(intros _; apply whnf_of_value_former; reflexivity).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
    + destruct (guarded_whnf_head_using compare_guard Γ t' ht') as [head|]; [|exact (exposed_fallback tt)].
    pose (q := {| problem_context := Γ ,, vass na sa dom;
      problem_left := tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 t') (tRel 0);
      problem_right := tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 u') (tRel 0);
      problem_type := cod; problem_kind := CompareValue; problem_sort := sb;
      problem_left_typed := eta_expansion_typing wfΣ hAs ht';
      problem_right_typed := eta_expansion_typing wfΣ hAs hu';
      problem_type_sorted := eta_codomain wfΣ hAs |}).
    assert (lower : view_problem_retained_lt q
      {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := tProd na sa sb dom cod; problem_kind := CompareValue; problem_sort := s;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
    { split; [exact supported|]. intros certificate represented.
    destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [type_normal ->]]]]];
      [|discriminate type_eq].
      destruct (retained_function_body Γ t t' na sa sb dom cod ns n nA
        normal (eq_trans relevance nonproof) trace head) as [nf [nB [body smaller]]].
      exists (pack_comparison_certificate body). split; [|exact smaller].
      left. exists sb, nf, nB, body. split; reflexivity. }
    destruct (later q lower) as [bodies|e no].
      * exact (ConvSuccess (eta_fun_conversion wfΣ hAs ht' hu' bodies)).
      * refine (ConvError (original_error t' u' e) _).
        intro converted.
        exact (no (eta_fun_conversion_inverse wfΣ hAs ht' hu' converted)).
    + destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact (exposed_fallback tt)].
      destruct (eta_record id) eqn:record.
      2: {
        pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
          problem_type := tInd ind inst args; problem_kind := CompareValue; problem_sort := s;
          problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
        assert (nonrecord_type : forall ni nu npars md' id', tInd ind inst args = tInd ni nu npars ->
          declared_inductive Σ ni md' id' -> eta_record id' = false).
        { intros ni nu npars md' id' same actual. noconf same.
          pose proof wfΣ as wellformed; destruct wellformed as [wellformed].
          pose proof actual as dg; unshelve eapply declared_inductive_to_gen in dg; tea.
          pose proof (lookup_inductive_declared_gen lookup) as expected.
          destruct (declared_inductive_inj expected dg) as [_ ->]; exact record. }
        destruct (isconv_retained_recursive_step_using complete parent later supported nonproof
          ltac:(intros _; apply whnf_of_value_former; reflexivity) (fun _ => I) (fun _ => nonrecord_type) ht' hu' trace)
          as [answer|]; [exact answer|].
        destruct t' as [n|v|n xs|S|us us' ut|na sa sb D B|na sa sb D B b|na sb b D x T
          |na sa sb D B f arg|kn vi|i vi xs|i k vi xs|ci p c brs|pj vi pars ps c|ds idx|ds idx|prim].
        all: tryif lazymatch type of ht' with
          | ∥ typing _ _ (tApp _ _ _ _ _ _ _) _ ∥ => idtac
          | ∥ typing _ _ (tCase _ _ _ _) _ ∥ => idtac
          | ∥ typing _ _ (tProj _ _ _ _ _) _ ∥ => idtac
          | _ => fail
          end then idtac else exact
            (isconv_retained_construct_step_using complete parent later supported eq_refl
              ind inst args eq_refl ht' hu' trace nonproof).
        all: refine (isconv_retained_neutral_step_with_guards_using complete compare_guard parent later supported nonproof
          _ _ _ ht' hu' trace).
        all: try exact ltac:(intros _; apply whnf_of_value_former; reflexivity).
        all: try exact (fun _ => I).
        all: intros _ ni nu npars md' id' same declared.
        all: cbn in same; noconf same.
        all: pose proof wfΣ as wellformed; destruct wellformed as [wellformed].
        all: pose proof declared as dg; unshelve eapply declared_inductive_to_gen in dg; tea.
        all: pose proof (lookup_inductive_declared_gen lookup) as expected.
        all: destruct (declared_inductive_inj expected dg) as [_ ->]; exact record. }

      destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor; [|exact (exposed_fallback tt)].
      assert (declared : declared_constructor Σ (ind, 0) md id cd).
      { split; [|exact ctor]. apply declared_inductive_from_gen.
        now apply lookup_inductive_declared_gen. }
      destruct (guarded_whnf_head_using compare_guard Γ t' ht') as [head|]; [|exact (exposed_fallback tt)].
      pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := tInd ind inst args; problem_kind := CompareValue; problem_sort := s;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
      assert (covered : retained_args_covered parent Γ
        (args ++ record_projections ind md id inst args t')
        (List.rev (cstr_telescope ind md cd inst))).
      { intros certificate represented.
    destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [type_normal ->]]]]];
      [|discriminate type_eq].
        exact (retained_record_fields Γ t t' ind md id cd inst args ns n nA
          declared record normal (eq_trans relevance nonproof) trace head). }
      destruct (isconv_retained_telescope_result Γ parent supported later
        (List.rev (cstr_telescope ind md cd inst))
        (args ++ record_projections ind md id inst args t')
        (args ++ record_projections ind md id inst args u')
        (record_eta_telescope_wf wfΣ declared ht')
        (record_eta_walk wfΣ declared record ht')
        (record_eta_walk wfΣ declared record hu') covered) as [walk|e no];
        [| refine (ConvError (original_error t' u' e) _); intro converted;
           exact (no (record_eta_conversion_walk_inverse wfΣ declared record ht' hu' converted))
         ].
      exact (ConvSuccess (record_eta_conversion_walk wfΣ declared record ht' hu' walk)).

Defined.

Definition view_problem_after_left_step (parent : view_problem) u
    (typed : ∥ typing Σ parent.(problem_context) u parent.(problem_type) ∥) : view_problem :=
  {| problem_context := parent.(problem_context); problem_left := u;
     problem_right := parent.(problem_right); problem_type := parent.(problem_type);
     problem_sort := parent.(problem_sort); problem_kind := CompareValue;
     problem_left_typed := typed; problem_right_typed := parent.(problem_right_typed);
     problem_type_sorted := parent.(problem_type_sorted) |}.

Lemma view_problem_after_left_step_lower parent u
    (typed : ∥ typing Σ parent.(problem_context) u parent.(problem_type) ∥)
    (step : ∥ C.whred1 Σ parent.(problem_context) parent.(problem_left) u ∥)
    (converted : ∥ cumulSpec0 typing Σ parent.(problem_context) Conv
      parent.(problem_left) u parent.(problem_type) ∥)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_supported parent) :
  view_problem_retained_lt (view_problem_after_left_step parent u typed) parent.
Proof.
  destruct parent as [Γ t v A s kind ht hv hAs]. cbn in *.
  split; [exact supported|]. intros certificate represented.
  destruct step as [actual_step], converted as [actual_conversion].
  destruct kind; cbn [view_problem_represents] in represented.
  - destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [normal ->]]]]].
    + destruct (retained_term_residual Γ t u A ns n nA normal
        (eq_trans relevance nonproof) actual_step actual_conversion) as [residual smaller].
      exists (pack_comparison_certificate residual). split; [|exact smaller].
      left. exists ns, n, nA, residual. split; [exact relevance|reflexivity].
    + cbn in type_eq. subst A.
      destruct (retained_type_term_residual Γ t u S n normal actual_step actual_conversion)
        as [residual smaller].
      exists (pack_comparison_certificate residual). split; [|exact smaller].
      right. exists S. split; [reflexivity|]. exists n, residual. reflexivity.
  - destruct represented as [n [B [sB [normal ->]]]]. exfalso.
    destruct wfΣ as [w], hNorm as [normalizes], hInj as [injective].
    exact (PCUICNormalComplete.deep_whnf_nostep w normalizes injective
      (C.dn_whnf_ne Σ Γ t (PCUICNormalComplete.normal_derivation_neutral_whne w normal)) actual_step).
Qed.

(** Reuse the residual certificate after a certified left head step, and
    transport either comparison verdict back to the original source. *)
Definition compare_retained_left_step (parent : view_problem)
    (later : forall q, view_problem_retained_lt q parent -> retained_view_result q)
    (supported : view_problem_supported parent)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) u
    (step : ∥ C.whred1 Σ parent.(problem_context) parent.(problem_left) u ∥)
    (judgement : ∥ typing Σ parent.(problem_context) u parent.(problem_type) *
      cumulSpec0 typing Σ parent.(problem_context) Conv parent.(problem_left) u parent.(problem_type) ∥) :
    view_problem_result parent.
Proof.
  pose (target := map_squash fst judgement).
  pose (converted := map_squash snd judgement).
  pose (residual := view_problem_after_left_step parent u target).
  pose (lower := view_problem_after_left_step_lower parent u target step converted nonproof supported).
  destruct (retained_value_decision residual eq_refl (later residual lower)) as [yes|e no].
  - refine (ConvSuccess _).
    pose proof parent.(problem_left_typed) as source.
    destruct wfΣ as [w], source as [source], converted as [converted], yes as [yes]. apply sq.
    eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) source)|exact converted|exact yes].
  - refine (ConvError (original_error parent.(problem_left) parent.(problem_right) e) _).
    intro conversion. apply no.
    destruct wfΣ as [w], target as [target], converted as [converted], conversion as [conversion]. apply sq.
    eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) target)| |exact conversion].
    now apply cumul_Sym.
Defined.

(** Direct left contractions resume the retained driver without repeating
    the search along a neutral spine. Projection steps stay in the paired head
    loop, which preserves their right-first optimization. *)
Definition compare_retained_ordinary_source (parent : view_problem)
    (later : forall q, view_problem_retained_lt q parent -> retained_view_result q)
    (supported : view_problem_supported parent)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) :
    option (view_problem_result parent).
Proof.
  destruct (direct_head_step parent.(problem_context) parent.(problem_left))
    as [[u step]|]; [|exact None].
  pose (certified := computational_head_certificate step.(shallow_derivation) parent.(problem_left_typed)).
  exact (Some (compare_retained_left_step parent later supported nonproof u certified.1 certified.2)).
Defined.

(** Retain a certified guard verdict for subsequent head tests. The query
    includes the context and assigned type; another query uses the caller's
    guard attempt. Sort annotations do not occur in the conversion verdict. *)
Definition cached_guard_attempt (query : view_problem) (answer : view_problem_result query)
    (otherwise : typed_view_attempt) : typed_view_attempt.
Proof.
  intros Γ t u A s ht hu hAs.
  destruct (@eq_dec context (ReflectEq_EqDec eqb_ctx) query.(problem_context) Γ) as [sameΓ|];
    [|exact (otherwise Γ t u A s ht hu hAs)].
  destruct (eq_dec query.(problem_left) t) as [sameL|];
    [|exact (otherwise Γ t u A s ht hu hAs)].
  destruct (eq_dec query.(problem_right) u) as [sameR|];
    [|exact (otherwise Γ t u A s ht hu hAs)].
  destruct (eq_dec query.(problem_type) A) as [sameA|];
    [|exact (otherwise Γ t u A s ht hu hAs)].
  destruct answer as [yes|error no].
  - refine (Some (ConvSuccess _)). subst Γ t u A. exact yes.
  - refine (Some (ConvError error _)). subst Γ t u A. exact no.
Defined.

(** Singleton guards recurse on their retained type certificates. A successful
    guard contracts the source and resumes comparison on its smaller residual. *)
Definition inspect_retained_guard_source (compare_guard : typed_view_attempt) (parent : view_problem)
    (later : forall q, view_problem_retained_lt q parent -> retained_view_result q)
    (supported : view_problem_supported parent)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) :
  option (view_problem_result parent + typed_view_attempt).
Proof.
  destruct (find_retained_guard_query parent.(problem_context) parent.(problem_left)
    parent.(problem_type) parent.(problem_left_typed)) as [located|]; [|exact None].
  pose (query := singleton_guard_problem located.(rq_view) located.(rq_typed)).
  pose (lower := singleton_spine_problem_lower parent located.(rq_view) located.(rq_position)
    located.(rq_typed) nonproof supported).
  pose (answer := retained_value_decision query eq_refl (later query lower)).
  pose (guards := cached_guard_attempt query answer compare_guard).
  destruct (guarded_head_search_using guards parent.(problem_context) parent.(problem_left)
    parent.(problem_type) parent.(problem_left_typed)) as [[u [step judgement]]|].
  - exact (Some (inl (compare_retained_left_step parent later supported nonproof u step judgement))).
  - exact (Some (inr guards)).
Defined.

(** Type guards descend through the source's retained type normalization.
    Reducing the assigned type preserves the terms being compared. *)
Lemma retained_type_guard_lower (parent : view_problem) {ci pred c brs T}
    (d : singleton_case_view ci pred brs)
    (located : retained_guard_position parent.(problem_context) parent.(problem_type) (tCase ci pred c brs))
    (typed : ∥ typing Σ parent.(problem_context) (tCase ci pred c brs) T ∥)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_supported parent) :
  view_problem_retained_lt (singleton_guard_problem d typed) parent.
Proof.
  destruct parent as [Γ t u A s kind ht hu hAs]. cbn in *. subst kind.
  split; [exact supported|]. intros certificate represented.
  destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [normal ->]]]]].
  - unfold C.deep_normal in normal. depelim normal.
    + pose proof (retained_singleton_spine_requests _ normal1 _ located) as covered.
      destruct (singleton_guard_bound_request d typed _ covered) as [guard [rep smaller]].
      exists guard. split; [exact rep|].
      unfold comparison_certificate_lt.
      cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
        certified_derivation_size C.certified_derivation_rec projT1 projT2] in smaller |- *. lia.
    + cbn in relevance. congruence.
  - cbn in type_eq. subst A.
    pose proof (retained_guard_position_head _ _ _ located) as impossible. contradiction.
Qed.

Definition view_problem_after_type_step (parent : view_problem) A
    (left : ∥ typing Σ parent.(problem_context) parent.(problem_left) A ∥)
    (right : ∥ typing Σ parent.(problem_context) parent.(problem_right) A ∥)
    (sorted : ∥ typing Σ parent.(problem_context) A (tSort parent.(problem_sort)) ∥) : view_problem :=
  {| problem_context := parent.(problem_context); problem_left := parent.(problem_left);
     problem_right := parent.(problem_right); problem_type := A; problem_sort := parent.(problem_sort);
     problem_kind := CompareValue; problem_left_typed := left; problem_right_typed := right;
     problem_type_sorted := sorted |}.

Lemma view_problem_after_type_step_lower parent A left right sorted
    (step : ∥ C.whred1 Σ parent.(problem_context) parent.(problem_type) A ∥)
    (converted : ∥ cumulSpec0 typing Σ parent.(problem_context) Conv parent.(problem_type) A
      (tSort parent.(problem_sort)) ∥)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_supported parent) :
  view_problem_retained_lt (view_problem_after_type_step parent A left right sorted) parent.
Proof.
  destruct parent as [Γ t u B s kind ht hu hBs]. cbn in *. subst kind.
  split; [exact supported|]. intros certificate represented.
  destruct step as [step], converted as [converted], sorted as [target], hBs as [source].
  destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [normal ->]]]]].
  - destruct (retained_type_residual Γ t B A ns s n nA normal
      (eq_trans relevance nonproof) step source target converted) as [residual smaller].
    exists (pack_comparison_certificate residual). split; [|exact smaller].
    left. exists ns, n, nA, residual. split; [exact relevance|reflexivity].
  - cbn in type_eq. subst B.
    pose proof (PCUICNormalComplete.step_not_value_former _ _ _ step) as impossible.
    discriminate impossible.
Qed.

Definition inspect_retained_type_guard (compare_guard : typed_view_attempt)
    (parent : view_problem)
    (later : forall q, view_problem_retained_lt q parent -> retained_view_result q)
    (supported : view_problem_supported parent)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) :
    option (view_problem_result parent + typed_view_attempt).
Proof.
  destruct parent.(problem_kind) eqn:value; [|exact None].
  destruct (guarded_whnf_head_using compare_guard parent.(problem_context) parent.(problem_left)
    parent.(problem_left_typed)) as [left_head|]; [|exact None].
  destruct (guarded_whnf_head_using compare_guard parent.(problem_context) parent.(problem_right)
    parent.(problem_right_typed)) as [right_head|]; [|exact None].
  destruct (find_retained_guard_query parent.(problem_context) parent.(problem_type)
    (tSort parent.(problem_sort)) parent.(problem_type_sorted)) as [located|]; [|exact None].
  destruct located as [ci pred c brs data T typed position].
  pose (query := singleton_guard_problem data typed).
  pose (lower := retained_type_guard_lower parent data position
    typed value nonproof supported).
  pose (answer := retained_value_decision query eq_refl (later query lower)).
  pose (guards := cached_guard_attempt query answer compare_guard).
  destruct (guarded_head_search_using guards parent.(problem_context)
    parent.(problem_type) (tSort parent.(problem_sort)) parent.(problem_type_sorted))
    as [[A [step judgement]]|]; [|exact (Some (inr guards))].
  pose (sorted := map_squash fst judgement).
  pose (converted := map_squash snd judgement).
  assert (left : ∥ typing Σ parent.(problem_context) parent.(problem_left) A ∥).
  { pose proof parent.(problem_left_typed) as [subject].
    pose proof sorted as [target]. pose proof converted as [conversion]. apply sq.
    eapply type_Conv; [exact subject|exact target|exact conversion]. }
  assert (right : ∥ typing Σ parent.(problem_context) parent.(problem_right) A ∥).
  { pose proof parent.(problem_right_typed) as [subject].
    pose proof sorted as [target]. pose proof converted as [conversion]. apply sq.
    eapply type_Conv; [exact subject|exact target|exact conversion]. }
  pose (residual := view_problem_after_type_step parent A left right sorted).
  pose (smaller := view_problem_after_type_step_lower parent A left right sorted
    step converted value nonproof supported).
  destruct (retained_value_decision residual eq_refl (later residual smaller)) as [yes|e no].
  - refine (Some (inl (ConvSuccess _))).
    pose proof parent.(problem_left_typed) as [subject].
    destruct wfΣ as [w], yes as [yes]. apply sq.
    exact (conversion_retype w yes subject).
  - refine (Some (inl (ConvError (original_error parent.(problem_left) parent.(problem_right) e) _))).
    intro conversion. apply no.
    destruct wfΣ as [w], left as [subject], conversion as [conversion]. apply sq.
    exact (conversion_retype w conversion subject).
Defined.


(** Neutral requests retain failures of head agreement even at eta types.
    Value requests turn those failures into nonconversion only at positive types. *)
Definition compare_retained_source_with_guards_using
    (complete : typed_view_comparator) (compare_guard : typed_view_attempt) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> retained_view_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false) : retained_view_result p.
Proof.
  pose (fallback := fun _ : unit => RetainedDecision
    (retained_view_problem_body_with_guards_using complete compare_guard p
      (fun q lower _ => finish_retained_view_result_with_guards_using complete compare_guard q (later q lower)) supported)).
  destruct p.(problem_kind) eqn:kind.
    + destruct (guarded_opaque_head_using compare_guard
        p.(problem_left) p.(problem_left_typed)) as [head|]; [|exact (fallback tt)].
      destruct (guarded_opaque_head_using compare_guard
        p.(problem_right) p.(problem_right_typed)) as [head'|]; [|exact (fallback tt)].
      destruct (decide_positive_type_typed p.(problem_type_sorted)) as [positive|];
        [|exact (fallback tt)].
      destruct (compare_retained_neutral_with_guards compare_guard p later supported nonproof
        (fun _ => proj1 (positive_type_head positive))
        (fun _ => proj1 (proj2 (positive_type_head positive)))
        (fun _ => proj2 (proj2 (positive_type_head positive))))
        as [[yes|[error no]]|]; [| |exact (fallback tt)].
      * exact (RetainedDecision (ConvSuccess yes)).
      * exact (RetainedDecision (ConvError error (opaque_agreement_refuted positive head head' no))).
    + destruct (compare_retained_neutral_with_guards compare_guard p later supported nonproof
        ltac:(intro impossible; rewrite kind in impossible; discriminate impossible)
        ltac:(intro impossible; rewrite kind in impossible; discriminate impossible)
        ltac:(intro impossible; rewrite kind in impossible; discriminate impossible))
        as [[yes|[error no]]|]; [| |exact (fallback tt)].
      * exact (RetainedDecision (ConvSuccess yes)).
      * exact (RetainedHeadMismatch kind error no).
Defined.

Definition compare_retained_at_type_using
    (complete : typed_view_comparator) (compare_guard : typed_view_attempt) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> retained_view_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false) : retained_view_result p.
Proof.
  destruct (inspect_retained_type_guard compare_guard p later supported nonproof)
    as [[answer|guards]|].
  - exact (RetainedDecision answer).
  - exact (compare_retained_source_with_guards_using complete guards p later supported nonproof).
  - exact (compare_retained_source_with_guards_using complete compare_guard p later supported nonproof).
Defined.

Definition retained_view_problem_body_with_heads_and_guards_using
    (complete : typed_view_comparator) (compare_guard : typed_view_attempt) (p : view_problem)
    (recurse : forall q, view_problem_retained_lt q p ->
      view_problem_supported q -> retained_view_result q)
    (supported : view_problem_supported p) : retained_view_result p.
Proof.
  pose (later := fun q lower => recurse q lower (view_problem_child_supported p q lower)).
  pose (fallback := fun _ : unit => RetainedDecision
    (retained_view_problem_body_with_guards_using complete compare_guard p
      (fun q lower _ => finish_retained_view_result_with_guards_using complete compare_guard q (later q lower)) supported)).
  destruct (eq_dec p.(problem_left) p.(problem_right)) as [same|different].
  - exact (RetainedDecision (ConvSuccess (reflexivity_conversion p.(problem_left_typed) same))).
  - destruct (Sort.is_sprop p.(problem_sort)) eqn:nonproof; [exact (fallback tt)|].
    destruct (compare_retained_ordinary_source p later supported nonproof) as [answer|];
      [exact (RetainedDecision answer)|].
    destruct (inspect_retained_guard_source compare_guard
      p later supported nonproof) as [[answer|cached_guards]|].
    + exact (RetainedDecision answer).
    + exact (compare_retained_at_type_using complete cached_guards p later supported nonproof).
    + exact (compare_retained_at_type_using complete compare_guard
        p later supported nonproof).
Defined.

Definition solve_retained_view_problem_with_guards_using (complete : typed_view_comparator)
    (compare_guard : typed_view_attempt) : forall p, view_problem_supported p -> retained_view_result p :=
  @Fix _ view_problem_retained_lt
    (Acc_intro_generator 1000 view_problem_retained_well_founded)
    (fun p => view_problem_supported p -> retained_view_result p)
    (retained_view_problem_body_with_heads_and_guards_using complete compare_guard).

Definition isconv_view_retained_with_guards_using (complete : typed_view_comparator)
    (compare_guard : typed_view_attempt) : typed_view_comparator :=
  fun Γ t u A s ht hu hAs =>
    let p := {| problem_context := Γ; problem_left := t; problem_right := u;
      problem_type := A; problem_kind := CompareValue; problem_sort := s;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
    retained_value_decision p eq_refl
      (solve_retained_view_problem_with_guards_using complete compare_guard p (view_problem_value_supported p eq_refl)).

Definition isconv_view_retained_using (complete : typed_view_comparator) :=
  isconv_view_retained_with_guards_using complete (structural_guard_attempt complete).

(** Head reduction and singleton guards on both sides retain a pair of
    certificates. A guard replaces its source certificate with its two type
    children; ordinary steps replace only the source that took the step. *)
Definition swap_view_problem (p : view_problem) : view_problem :=
  {| problem_context := p.(problem_context); problem_left := p.(problem_right);
     problem_right := p.(problem_left); problem_type := p.(problem_type);
     problem_sort := p.(problem_sort); problem_kind := p.(problem_kind);
     problem_left_typed := p.(problem_right_typed); problem_right_typed := p.(problem_left_typed);
     problem_type_sorted := p.(problem_type_sorted) |}.
Lemma swap_view_problem_involutive p : swap_view_problem (swap_view_problem p) = p.
Proof. destruct p; reflexivity. Qed.
Definition view_problem_forest_represents p certificates : Prop :=
  exists left right, certificates = [left; right] /\
    view_problem_represents p left /\ view_problem_represents (swap_view_problem p) right.
Definition view_problem_forest_supported p :=
  ∥ { certificates & view_problem_forest_represents p certificates } ∥.
Definition view_problem_forest_lt := supported_retained_forest_request_lt view_problem_forest_represents.
Lemma view_problem_forest_well_founded : well_founded view_problem_forest_lt.
Proof. exact (supported_retained_forest_request_well_founded view_problem_forest_represents). Qed.
Lemma view_problem_forest_supported_value p (value : p.(problem_kind) = CompareValue) :
  view_problem_forest_supported p.
Proof.
  pose proof (view_problem_value_supported p value) as left.
  pose proof (view_problem_value_supported (swap_view_problem p) value) as right.
  destruct left as [[l hl]], right as [[r hr]]. exact (sq (existT _ [l;r] (ex_intro _ l (ex_intro _ r (conj eq_refl (conj hl hr)))))).
Qed.
Lemma view_problem_forest_swap p certificates :
  view_problem_forest_represents p certificates ->
  view_problem_forest_represents (swap_view_problem p) (List.rev certificates).
Proof.
 intros [l [r [-> [hl hr]]]]. exists r, l. split; [reflexivity|]. split; [exact hr|].
 now rewrite swap_view_problem_involutive.
Qed.
Lemma view_problem_forest_swap_lower child parent :
  view_problem_forest_lt child (swap_view_problem parent) ->
  view_problem_forest_lt (swap_view_problem child) parent.
Proof.
 intros [supported selected]. split.
 - destruct supported as [[cert represented]].
   pose proof (view_problem_forest_swap _ _ represented) as reversed.
   rewrite swap_view_problem_involutive in reversed. exact (sq (existT _ _ reversed)).
 - intros certificates represented.
   destruct (selected _ (view_problem_forest_swap _ _ represented)) as [next [rep lower]].
   pose proof (view_problem_forest_swap _ _ rep) as reversed.
   destruct rep as [l [r [-> rep]]].
   destruct represented as [pl [pr [-> parent_rep]]].
   exists [r;l]. split; [exact reversed|].
   unfold comparison_forest_lt in *. cbn [comparison_forest_size List.rev List.app] in *. lia.
Qed.

Lemma singleton_spine_guard_pair (parent : view_problem) {ci pred c brs T}
    (d : singleton_case_view ci pred brs)
    (located : retained_guard_position parent.(problem_context) parent.(problem_left) (tCase ci pred c brs))
    (typed : ∥ typing Σ parent.(problem_context) (tCase ci pred c brs) T ∥)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) certificate
    (represented : view_problem_represents parent certificate) :
  exists left right,
    view_problem_forest_represents (singleton_guard_problem d typed) [left; right] /\
    comparison_certificate_size left + comparison_certificate_size right < comparison_certificate_size certificate.
Proof.
  assert (covered : singleton_spine_bound parent.(problem_context) parent.(problem_left)
    (comparison_certificate_size certificate)).
  { destruct parent as [Γ t u A s kind ht hu hAs]. cbn in *.
    destruct kind; cbn [view_problem_represents] in represented.
    - destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [normal ->]]]]].
      + exact (retained_singleton_spine_requests _ normal (eq_trans relevance nonproof)).
      + exact (retained_singleton_spine_requests _ normal).
    - destruct represented as [n [B [sB [normal ->]]]].
      exact (retained_singleton_spine_requests _ normal). }
  destruct (covered _ located d T typed) as [nl [nr [left [right smaller]]]].
  exists (pack_comparison_certificate left), (pack_comparison_certificate right). split; [|exact smaller].
  do 2 eexists. split; [reflexivity|]. split; right; exists pred.(psort); split; [reflexivity| |reflexivity|].
  - exists nl, left. reflexivity.
  - exists nr, right. reflexivity.
Qed.
Lemma singleton_spine_guard_forest_lower (parent : view_problem) {ci pred c brs T}
    (d : singleton_case_view ci pred brs)
    (located : retained_guard_position parent.(problem_context) parent.(problem_left) (tCase ci pred c brs))
    (typed : ∥ typing Σ parent.(problem_context) (tCase ci pred c brs) T ∥)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_forest_supported parent) :
  view_problem_forest_lt (singleton_guard_problem d typed) parent.
Proof.
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct (singleton_spine_guard_pair parent d located typed nonproof l hl) as [gl [gr [rep smaller]]].
 exists [gl;gr]. split; [exact rep|].
 unfold comparison_forest_lt, comparison_forest_size. cbn. lia.
Qed.
Lemma view_problem_forest_parent_swap_lower child parent :
  view_problem_forest_lt child (swap_view_problem parent) -> view_problem_forest_lt child parent.
Proof.
 intros [supported selected]. split.
 - destruct supported as [[cert represented]].
   pose proof (view_problem_forest_swap _ _ represented) as reversed.
   rewrite swap_view_problem_involutive in reversed. exact (sq (existT _ _ reversed)).
 - intros certificates represented.
   destruct (selected _ (view_problem_forest_swap _ _ represented)) as [next [rep lower]].
   exists next. split; [exact rep|]. destruct represented as [l [r [-> represented]]].
   unfold comparison_forest_lt in *. cbn [comparison_forest_size List.rev List.app] in *. lia.
Qed.
Lemma view_problem_forest_left_supported p : view_problem_forest_supported p -> view_problem_supported p.
Proof.
 intros [[cert [l [r [shape [hl hr]]]]]]. exact (sq (existT _ l hl)).
Qed.
Lemma view_problem_forest_child_supported child parent :
  view_problem_forest_lt child parent -> view_problem_forest_supported child.
Proof.
 intros [[[cert rep]] selected]. destruct (selected cert rep) as [next [rep' smaller]].
 exact (sq (existT _ next rep')).
Qed.
Lemma forest_after_left_step_lower parent u typed
    (step : ∥ C.whred1 Σ parent.(problem_context) parent.(problem_left) u ∥)
    (converted : ∥ cumulSpec0 typing Σ parent.(problem_context) Conv parent.(problem_left) u parent.(problem_type) ∥)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (value : parent.(problem_kind) = CompareValue)
    (supported : view_problem_forest_supported parent) :
  view_problem_forest_lt (view_problem_after_left_step parent u typed) parent.
Proof.
 pose proof (view_problem_after_left_step_lower parent u typed step converted nonproof
   (view_problem_forest_left_supported parent supported)) as lower.
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct lower as [_ lower]. destruct (lower l hl) as [next [rep smaller]].
 exists [next;r]. split.
 - exists next, r. split; [reflexivity|]. split; [exact rep|].
   destruct parent as [Γ t v A s kind ht hu hAs]; cbn in *. subst kind. exact hr.
 - unfold comparison_forest_lt, comparison_certificate_lt in *. cbn [comparison_forest_size]. lia.
Qed.

Definition inspect_bilateral_right_guard (otherwise : typed_view_attempt) (parent : view_problem)
    (later : forall q, q.(problem_kind) = CompareValue -> view_problem_forest_lt q parent -> view_problem_result q)
    (supported : view_problem_forest_supported parent)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) :
  option (({ u : term & ∥ C.whred1 Σ parent.(problem_context) parent.(problem_right) u ∥ *
    ∥ typing Σ parent.(problem_context) u parent.(problem_type) *
      cumulSpec0 typing Σ parent.(problem_context) Conv parent.(problem_right) u parent.(problem_type) ∥ }) +
    typed_view_attempt).
Proof.
 destruct (find_retained_guard_query parent.(problem_context) parent.(problem_right)
   parent.(problem_type) parent.(problem_right_typed)) as [found|]; [|exact None].
 pose (query := singleton_guard_problem found.(rq_view) found.(rq_typed)).
 assert (lower : view_problem_forest_lt query parent).
 { apply (view_problem_forest_parent_swap_lower query parent).
   eapply (singleton_spine_guard_forest_lower (swap_view_problem parent)); [exact found.(rq_position)|exact nonproof|].
   destruct supported as [[cert represented]]. exact (sq (existT _ _ (view_problem_forest_swap _ _ represented))). }
 pose (answer := match otherwise query.(problem_context) query.(problem_left) query.(problem_right)
   query.(problem_type) query.(problem_sort) query.(problem_left_typed) query.(problem_right_typed)
   query.(problem_type_sorted) with
   | Some known => known
   | None => later query eq_refl lower
   end).
 pose (guards := cached_guard_attempt query answer otherwise).
 destruct (guarded_head_search_using guards parent.(problem_context)
   parent.(problem_right) parent.(problem_type) parent.(problem_right_typed)) as [step|].
 - exact (Some (inl step)).
 - exact (Some (inr guards)).
Defined.
Definition swap_view_decision p (answer : view_problem_result (swap_view_problem p)) : view_problem_result p.
Proof.
 destruct answer as [yes|error no].
 - apply ConvSuccess. destruct wfΣ as [w], yes as [yes]. apply sq. now apply cumul_Sym.
 - refine (ConvError {| error_left := trans p.(problem_left); error_right := trans p.(problem_right);
     error_left_normal := error.(error_right_normal); error_right_normal := error.(error_left_normal) |} _).
   intros [converted]. apply no. destruct wfΣ as [w]. apply sq. now apply cumul_Sym.
Defined.
Definition compare_forest_left_step parent
    (later : forall q, q.(problem_kind) = CompareValue -> view_problem_forest_lt q parent -> view_problem_result q)
    (value : parent.(problem_kind) = CompareValue)
    (supported : view_problem_forest_supported parent)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) u
    (step : ∥ C.whred1 Σ parent.(problem_context) parent.(problem_left) u ∥)
    (judgement : ∥ typing Σ parent.(problem_context) u parent.(problem_type) *
      cumulSpec0 typing Σ parent.(problem_context) Conv parent.(problem_left) u parent.(problem_type) ∥) :
    view_problem_result parent.
Proof.
 pose (target := map_squash fst judgement).
 pose (converted := map_squash snd judgement).
 pose (residual := view_problem_after_left_step parent u target).
 pose (lower := forest_after_left_step_lower parent u target step converted nonproof value supported).
 destruct (later residual eq_refl lower) as [yes|e no].
 - refine (ConvSuccess _).
   pose proof parent.(problem_left_typed) as source.
   destruct wfΣ as [w], source as [source], converted as [converted], yes as [yes]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) source)|exact converted|exact yes].
 - refine (ConvError (original_error parent.(problem_left) parent.(problem_right) e) _).
   intro conversion. apply no.
   destruct wfΣ as [w], target as [target], converted as [converted], conversion as [conversion]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) target)| |exact conversion].
   now apply cumul_Sym.
Defined.
Definition compare_forest_right_step parent
    (later : forall q, q.(problem_kind) = CompareValue -> view_problem_forest_lt q parent -> view_problem_result q)
    (value : parent.(problem_kind) = CompareValue)
    (supported : view_problem_forest_supported parent)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) u
    (step : ∥ C.whred1 Σ parent.(problem_context) parent.(problem_right) u ∥)
    (judgement : ∥ typing Σ parent.(problem_context) u parent.(problem_type) *
      cumulSpec0 typing Σ parent.(problem_context) Conv parent.(problem_right) u parent.(problem_type) ∥) :
    view_problem_result parent.
Proof.
 apply swap_view_decision. refine (compare_forest_left_step (swap_view_problem parent) _ value _ nonproof u step judgement).
 - intros q v lower. apply swap_view_decision.
   refine (later (swap_view_problem q) v (view_problem_forest_swap_lower q parent lower)).
 - destruct supported as [[cert represented]]. exact (sq (existT _ _ (view_problem_forest_swap _ _ represented))).
Defined.
Definition inspect_bilateral_left_guard (otherwise : typed_view_attempt) parent
    (later : forall q, q.(problem_kind) = CompareValue -> view_problem_forest_lt q parent -> view_problem_result q)
    (supported : view_problem_forest_supported parent)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) :=
  inspect_bilateral_right_guard otherwise (swap_view_problem parent)
    (fun q value lower => later q value (view_problem_forest_parent_swap_lower q parent lower))
    (match supported with sq evidence => sq (existT _ _ (view_problem_forest_swap _ _ (projT2 evidence))) end) nonproof.

Lemma sprop_relevance (s : sort) : Sort.is_sprop s = true -> relevance_of_sort s = Irrelevant.
Proof. destruct s; cbn; intro eq; try discriminate; reflexivity. Qed.
Definition function_body_problem (parent : view_problem) na sa sb dom cod
    (shape : parent.(problem_type) = tProd na sa sb dom cod) : view_problem.
Proof.
 refine {| problem_context := parent.(problem_context) ,, vass na sa dom;
   problem_left := tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 parent.(problem_left)) (tRel 0);
   problem_right := tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 parent.(problem_right)) (tRel 0);
   problem_type := cod; problem_sort := sb; problem_kind := CompareValue;
   problem_left_typed := _; problem_right_typed := _; problem_type_sorted := _ |}.
 - pose proof parent.(problem_left_typed) as typed. pose proof parent.(problem_type_sorted) as sorted.
   rewrite shape in typed, sorted. exact (eta_expansion_typing wfΣ sorted typed).
 - pose proof parent.(problem_right_typed) as typed. pose proof parent.(problem_type_sorted) as sorted.
   rewrite shape in typed, sorted. exact (eta_expansion_typing wfΣ sorted typed).
 - pose proof parent.(problem_type_sorted) as sorted. rewrite shape in sorted.
   exact (eta_codomain wfΣ sorted).
Defined.
Lemma forest_function_body_lower parent na sa sb dom cod shape
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (left_head : ∥ C.whnf Σ parent.(problem_context) parent.(problem_left) ∥)
    (right_head : ∥ C.whnf Σ parent.(problem_context) parent.(problem_right) ∥)
    (supported : view_problem_forest_supported parent) :
  view_problem_forest_lt (function_body_problem parent na sa sb dom cod shape) parent.
Proof.
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct parent as [Γ t u A s kind ht hu hs]. cbn in *. subst A kind.
 destruct hl as [[sl [nl [nAl [normalL [relL ->]]]]]|[S [impossible rest]]]; [|discriminate impossible].
 destruct hr as [[sr [nr [nAr [normalR [relR ->]]]]]|[S [impossible rest]]]; [|discriminate impossible].
 destruct (retained_function_body Γ t t na sa sb dom cod sl nl nAl
   normalL (eq_trans relL nonproof) (sq (C.dn_red_refl Σ Γ t)) left_head) as [bl [bAl [bodyL smallL]]].
 destruct (retained_function_body Γ u u na sa sb dom cod sr nr nAr
   normalR (eq_trans relR nonproof) (sq (C.dn_red_refl Σ Γ u)) right_head) as [br [bAr [bodyR smallR]]].
 exists [pack_comparison_certificate bodyL; pack_comparison_certificate bodyR]. split.
 - do 2 eexists. split; [reflexivity|]. split; left.
   + exists sb, bl, bAl, bodyL. split; reflexivity.
   + exists sb, br, bAr, bodyR. split; reflexivity.
 - unfold comparison_forest_lt, comparison_certificate_lt in *.
   cbn [comparison_forest_size]. rewrite !Nat.add_0_r.
   exact (Nat.add_lt_mono _ _ _ _ smallL smallR).
Qed.
Definition compare_bilateral_function (guards : typed_view_attempt) (parent : view_problem) na sa sb dom cod
    (shape : parent.(problem_type) = tProd na sa sb dom cod)
    (later : forall q, q.(problem_kind) = CompareValue -> view_problem_forest_lt q parent -> view_problem_result q)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_forest_supported parent) : option (view_problem_result parent).
Proof.
 destruct (guarded_whnf_head_using guards parent.(problem_context)
   parent.(problem_left) parent.(problem_left_typed)) as [hl|]; [|exact None].
 destruct (guarded_whnf_head_using guards parent.(problem_context)
   parent.(problem_right) parent.(problem_right_typed)) as [hr|]; [|exact None].
 pose (query := function_body_problem parent na sa sb dom cod shape).
 destruct (later query eq_refl (forest_function_body_lower parent na sa sb dom cod shape value nonproof hl hr supported))
   as [bodies|error no].
 - refine (Some (ConvSuccess _)).
   pose proof parent.(problem_left_typed) as ht. pose proof parent.(problem_right_typed) as hu.
   pose proof parent.(problem_type_sorted) as hs. rewrite shape in ht, hu, hs.
   pose proof (eta_fun_conversion wfΣ hs ht hu bodies) as converted.
   now rewrite <- shape in converted.
 - refine (Some (ConvError (original_error parent.(problem_left) parent.(problem_right) error) _)).
   intro converted. apply no.
   pose proof parent.(problem_left_typed) as ht. pose proof parent.(problem_right_typed) as hu.
   pose proof parent.(problem_type_sorted) as hs. rewrite shape in ht, hu, hs, converted.
   exact (eta_fun_conversion_inverse wfΣ hs ht hu converted).
Defined.
Definition try_bilateral_function guards parent later value nonproof supported :=
 match parent.(problem_type) as A return parent.(problem_type) = A -> option (view_problem_result parent) with
 | tProd na sa sb dom cod => fun shape => compare_bilateral_function guards parent na sa sb dom cod shape
     later value nonproof supported
 | _ => fun _ => None
 end eq_refl.
Lemma type_spine_guard_pair (parent : view_problem) {ci pred c brs T}
    (d : singleton_case_view ci pred brs)
    (located : retained_guard_position parent.(problem_context) parent.(problem_type) (tCase ci pred c brs))
    (typed : ∥ typing Σ parent.(problem_context) (tCase ci pred c brs) T ∥)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) certificate
    (represented : view_problem_represents parent certificate) :
  exists left right,
    view_problem_forest_represents (singleton_guard_problem d typed) [left; right] /\
    comparison_certificate_size left + comparison_certificate_size right < comparison_certificate_size certificate.
Proof.
 destruct parent as [Γ t u A s kind ht hu hs]. cbn in *. subst kind.
 destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [normal ->]]]]].
 - unfold C.deep_normal in normal. depelim normal.
   + pose proof (retained_singleton_spine_requests _ normal1 _ located) as covered.
     destruct (covered d T typed) as [nl [nr [left [right smaller]]]].
     exists (pack_comparison_certificate left), (pack_comparison_certificate right). split.
     * do 2 eexists. split; [reflexivity|]. split; right; exists pred.(psort); split; [reflexivity| |reflexivity|].
       -- exists nl, left. reflexivity.
       -- exists nr, right. reflexivity.
     * cbv beta iota zeta delta [comparison_certificate_size pack_comparison_certificate
         certified_derivation_size C.certified_derivation_rec projT1 projT2] in smaller |- *. lia.
   + cbn in relevance. congruence.
 - cbn in type_eq. subst A.
   pose proof (retained_guard_position_head _ _ _ located) as impossible. contradiction.
Qed.
Lemma type_spine_guard_forest_lower parent {ci pred c brs T}
    (d : singleton_case_view ci pred brs)
    (located : retained_guard_position parent.(problem_context) parent.(problem_type) (tCase ci pred c brs))
    (typed : ∥ typing Σ parent.(problem_context) (tCase ci pred c brs) T ∥)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_forest_supported parent) :
  view_problem_forest_lt (singleton_guard_problem d typed) parent.
Proof.
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct (type_spine_guard_pair parent d located typed value nonproof l hl) as [gl [gr [rep smaller]]].
 exists [gl;gr]. split; [exact rep|]. unfold comparison_forest_lt. cbn [comparison_forest_size]. lia.
Qed.
Lemma forest_after_type_step_lower (parent : view_problem) A left right sorted
    (step : ∥ C.whred1 Σ parent.(problem_context) parent.(problem_type) A ∥)
    (converted : ∥ cumulSpec0 typing Σ parent.(problem_context) Conv parent.(problem_type) A
      (tSort parent.(problem_sort)) ∥)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_forest_supported parent) :
  view_problem_forest_lt (view_problem_after_type_step parent A left right sorted) parent.
Proof.
 pose proof (view_problem_forest_left_supported _ supported) as supportL.
 assert (supportR : view_problem_supported (swap_view_problem parent)).
 { destruct supported as [[cert rep]]. destruct rep as [l [r [eq [hl hr]]]]. exact (sq (existT _ r hr)). }
 pose proof (view_problem_after_type_step_lower parent A left right sorted step converted value nonproof supportL) as lowerL.
 pose proof (view_problem_after_type_step_lower (swap_view_problem parent) A right left sorted
   step converted value nonproof supportR) as lowerR.
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct lowerL as [_ lowerL], lowerR as [_ lowerR].
 destruct (lowerL _ hl) as [nl [repL smallL]], (lowerR _ hr) as [nr [repR smallR]].
 exists [nl;nr]. split.
 - exists nl, nr. split; [reflexivity|]. split; [exact repL|exact repR].
 - unfold comparison_forest_lt, comparison_certificate_lt in *. cbn [comparison_forest_size].
   rewrite !Nat.add_0_r. exact (Nat.add_lt_mono _ _ _ _ smallL smallR).
Qed.
Definition inspect_bilateral_type_guard (compare_guard : typed_view_attempt)
        (parent : view_problem)
    (later : forall q, q.(problem_kind) = CompareValue -> view_problem_forest_lt q parent -> view_problem_result q)
    (value : parent.(problem_kind) = CompareValue)
    (supported : view_problem_forest_supported parent)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) :
    option (view_problem_result parent + typed_view_attempt).
Proof.
 destruct (guarded_whnf_head_using compare_guard parent.(problem_context) parent.(problem_left)
   parent.(problem_left_typed)) as [left_head|]; [|exact None].
 destruct (guarded_whnf_head_using compare_guard parent.(problem_context) parent.(problem_right)
   parent.(problem_right_typed)) as [right_head|]; [|exact None].
 destruct (find_retained_guard_query parent.(problem_context) parent.(problem_type)
   (tSort parent.(problem_sort)) parent.(problem_type_sorted)) as [found|]; [|exact None].
 pose (query := singleton_guard_problem found.(rq_view) found.(rq_typed)).
 pose (lower := type_spine_guard_forest_lower parent found.(rq_view) found.(rq_position)
   found.(rq_typed) value nonproof supported).
 pose (answer := later query eq_refl lower).
 pose (guards := cached_guard_attempt query answer compare_guard).
 destruct (guarded_head_search_using guards parent.(problem_context)
   parent.(problem_type) (tSort parent.(problem_sort)) parent.(problem_type_sorted))
   as [[A [step judgement]]|]; [|exact (Some (inr guards))].
 pose (sorted := map_squash fst judgement).
 pose (converted := map_squash snd judgement).
 assert (left : ∥ typing Σ parent.(problem_context) parent.(problem_left) A ∥).
 { pose proof parent.(problem_left_typed) as [subject].
   pose proof sorted as [target]. pose proof converted as [conversion]. apply sq.
   eapply type_Conv; [exact subject|exact target|exact conversion]. }
 assert (right : ∥ typing Σ parent.(problem_context) parent.(problem_right) A ∥).
 { pose proof parent.(problem_right_typed) as [subject].
   pose proof sorted as [target]. pose proof converted as [conversion]. apply sq.
   eapply type_Conv; [exact subject|exact target|exact conversion]. }
 pose (residual := view_problem_after_type_step parent A left right sorted).
 pose (smaller := forest_after_type_step_lower parent A left right sorted step converted value nonproof supported).
 destruct (later residual eq_refl smaller) as [yes|error no].
 - refine (Some (inl (ConvSuccess _))).
   pose proof parent.(problem_left_typed) as [subject]. destruct wfΣ as [w], yes as [yes]. apply sq.
   exact (conversion_retype w yes subject).
 - refine (Some (inl (ConvError (original_error parent.(problem_left) parent.(problem_right) error) _))).
   intro conversion. apply no.
   destruct wfΣ as [w], left as [subject], conversion as [conversion]. apply sq.
   exact (conversion_retype w conversion subject).
Defined.
Definition bilateral_ordinary_head_step {Γ A} t (typed : ∥ typing Σ Γ t A ∥) :=
  match retained_whnf_head Γ t typed with
  | Some _ => None
  | None => view_head_step t typed
  end.

Lemma forest_components_lower (child parent : view_problem)
    (supported : view_problem_forest_supported parent)
    (left : view_problem_retained_lt child parent)
    (right : view_problem_retained_lt (swap_view_problem child) (swap_view_problem parent)) :
  view_problem_forest_lt child parent.
Proof.
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct left as [_ selectL], right as [_ selectR].
 destruct (selectL l hl) as [l' [hl' smallL]].
 destruct (selectR r hr) as [r' [hr' smallR]].
 exists [l';r']. split.
 - exists l', r'. split; [reflexivity|]. exact (conj hl' hr').
 - unfold comparison_forest_lt, comparison_certificate_lt in *.
   cbn [comparison_forest_size]. rewrite !Nat.add_0_r.
   exact (Nat.add_lt_mono _ _ _ _ smallL smallR).
Qed.

Definition compare_bilateral_product_codomain (parent : view_problem)
    na sa sb dom cod cod' S
    (shape : parent.(problem_type) = tSort S)
    (left_shape : parent.(problem_left) = tProd na sa sb dom cod)
    (right_shape : parent.(problem_right) = tProd na sa sb dom cod')
    (later : forall q, q.(problem_kind) = CompareValue -> view_problem_forest_lt q parent -> view_problem_result q)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_forest_supported parent) : view_problem_result parent.
Proof.
 set (Γ := parent.(problem_context)).
 pose proof parent.(problem_left_typed) as ht. rewrite left_shape, shape in ht.
 pose proof parent.(problem_right_typed) as hu. rewrite right_shape, shape in hu.
 assert (traceL : ∥ C.whred Σ Γ parent.(problem_left) (tProd na sa sb dom cod) ∥).
 { rewrite <- left_shape. exact (sq (C.dn_red_refl Σ Γ _)). }
 assert (traceR : ∥ C.whred Σ Γ parent.(problem_right) (tProd na sa sb dom cod') ∥).
 { rewrite <- right_shape. exact (sq (C.dn_red_refl Σ Γ _)). }
 pose (sorted := prod_codomain wfΣ ht).
 assert (wellB : wf_sort Σ sb).
 { destruct wfΣ as [w], sorted as [h]. exact (typing_wf_sort w h). }
 pose (query := {| problem_context := Γ ,, vass na sa dom; problem_left := cod;
   problem_right := cod'; problem_type := tSort sb; problem_sort := Sort.super sb;
   problem_kind := CompareValue; problem_left_typed := prod_codomain wfΣ ht;
   problem_right_typed := prod_codomain wfΣ hu;
   problem_type_sorted := sort_of_sort_typing (typing_context (prod_codomain wfΣ ht)) wellB |}).
 assert (lower : view_problem_forest_lt query parent).
 { apply (forest_components_lower query parent supported).
   - exact (retained_product_component_lower parent na sa sb dom cod S
       value shape nonproof traceL
       (view_problem_forest_left_supported parent supported) query (or_intror eq_refl)).
   - exact (retained_product_component_lower (swap_view_problem parent) na sa sb dom cod' S
       value shape nonproof traceR
       (ltac:(destruct supported as [[cert represented]]; destruct represented as [l [r [eq [hl hr]]]]; exact (sq (existT _ r hr))))
       (swap_view_problem query) (or_intror eq_refl)). }
 destruct (later query eq_refl lower) as [bodies|error no].
 - apply ConvSuccess. rewrite left_shape, right_shape, shape.
   assert (wellA : wf_sort Σ sa).
   { pose proof (prod_domain wfΣ ht) as [h]. destruct wfΣ as [w]. exact (typing_wf_sort w h). }
   exact (prod_conversion wfΣ ht eq_refl ltac:(reflexivity) wellA
     ltac:(reflexivity) wellB (reflexivity_conversion (prod_domain wfΣ ht) eq_refl) bodies).
 - refine (ConvError (original_error (tProd na sa sb dom cod) (tProd na sa sb dom cod') error) _). intro converted. rewrite left_shape, right_shape, shape in converted.
   exact (no (prod_codomains_conversion_inverse ht hu eq_refl ltac:(reflexivity) ltac:(reflexivity) converted)).
Defined.
Definition compare_bilateral_product_domain (parent : view_problem)
    na sa sb dom dom' cod S
    (shape : parent.(problem_type) = tSort S)
    (left_shape : parent.(problem_left) = tProd na sa sb dom cod)
    (right_shape : parent.(problem_right) = tProd na sa sb dom' cod)
    (later : forall q, q.(problem_kind) = CompareValue -> view_problem_forest_lt q parent -> view_problem_result q)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_forest_supported parent) : view_problem_result parent.
Proof.
 set (Γ := parent.(problem_context)).
 pose proof parent.(problem_left_typed) as ht. rewrite left_shape, shape in ht.
 pose proof parent.(problem_right_typed) as hu. rewrite right_shape, shape in hu.
 assert (traceL : ∥ C.whred Σ Γ parent.(problem_left) (tProd na sa sb dom cod) ∥).
 { rewrite <- left_shape. exact (sq (C.dn_red_refl Σ Γ _)). }
 assert (traceR : ∥ C.whred Σ Γ parent.(problem_right) (tProd na sa sb dom' cod) ∥).
 { rewrite <- right_shape. exact (sq (C.dn_red_refl Σ Γ _)). }
 assert (wellA : wf_sort Σ sa).
 { pose proof (prod_domain wfΣ ht) as [h]. destruct wfΣ as [w]. exact (typing_wf_sort w h). }
 pose (query := {| problem_context := Γ; problem_left := dom;
   problem_right := dom'; problem_type := tSort sa; problem_sort := Sort.super sa;
   problem_kind := CompareValue; problem_left_typed := prod_domain wfΣ ht;
   problem_right_typed := prod_domain wfΣ hu;
   problem_type_sorted := sort_of_sort_typing (typing_context (prod_domain wfΣ ht)) wellA |}).
 assert (lower : view_problem_forest_lt query parent).
 { apply (forest_components_lower query parent supported).
   - exact (retained_product_component_lower parent na sa sb dom cod S
       value shape nonproof traceL
       (view_problem_forest_left_supported parent supported) query (or_introl eq_refl)).
   - exact (retained_product_component_lower (swap_view_problem parent) na sa sb dom' cod S
       value shape nonproof traceR
       (ltac:(destruct supported as [[cert [l [r [eq [hl hr]]]]]]; exact (sq (existT _ r hr))))
       (swap_view_problem query) (or_introl eq_refl)). }
 destruct (later query eq_refl lower) as [domains|error no].
 - apply ConvSuccess. rewrite left_shape, right_shape, shape.
   assert (wellB : wf_sort Σ sb).
   { pose proof (prod_codomain wfΣ ht) as [h]. destruct wfΣ as [w]. exact (typing_wf_sort w h). }
   exact (prod_conversion wfΣ ht eq_refl ltac:(reflexivity) wellA
     ltac:(reflexivity) wellB domains (reflexivity_conversion (prod_codomain wfΣ ht) eq_refl)).
 - refine (ConvError (original_error (tProd na sa sb dom cod) (tProd na sa sb dom' cod) error) _).
   intro converted. rewrite left_shape, right_shape, shape in converted. exact (no (prod_domains_conversion_inverse ht hu ltac:(reflexivity) converted)).
Defined.

Definition try_bilateral_product (parent : view_problem)
    (later : forall q, q.(problem_kind) = CompareValue -> view_problem_forest_lt q parent -> view_problem_result q)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_forest_supported parent) : option (view_problem_result parent).
Proof.
 refine (match parent.(problem_type) as A return parent.(problem_type) = A -> _ with
 | tSort s0 => fun shape => _
 | _ => fun _ => None
 end eq_refl).
 refine (match parent.(problem_left) as t return parent.(problem_left) = t -> _ with
 | tProd na sa sb dom cod => fun left_shape => _
 | _ => fun _ => None
 end eq_refl).
 refine (match parent.(problem_right) as t return parent.(problem_right) = t -> _ with
 | tProd na' sa' sb' dom' cod' => fun right_shape => _
 | _ => fun _ => None
 end eq_refl).
 destruct (eq_dec (na, sa, sb) (na', sa', sb')) as [same|]; [|exact None].
 destruct (eq_dec dom dom') as [domains|different].
 - assert (aligned : parent.(problem_right) = tProd na sa sb dom cod').
   { injection same as <- <- <-. subst dom'. exact right_shape. }
   exact (Some (compare_bilateral_product_codomain parent na sa sb dom cod cod' s0
     shape left_shape aligned later value nonproof supported)).
 - destruct (eq_dec cod cod') as [codomains|]; [|exact None].
   assert (aligned : parent.(problem_right) = tProd na sa sb dom' cod).
   { injection same as <- <- <-. subst cod'. exact right_shape. }
   exact (Some (compare_bilateral_product_domain parent na sa sb dom dom' cod s0
     shape left_shape aligned later value nonproof supported)).
Defined.
Lemma neutral_application_component_lower (parent : view_problem)
    na sa sb dom cod f arg
    (neutral : parent.(problem_kind) = CompareNeutral)
    (shape : parent.(problem_left) = tApp na sa sb dom cod f arg)
    (nonfix : PCUICNormalSyntax.isFixApp f = false)
    (supported : view_problem_supported parent) q
    (component : application_request_component parent.(problem_context) na sa sb dom cod f arg q) :
  view_problem_retained_lt q parent.
Proof.
 split; [exact supported|]. intros certificate represented.
 destruct parent as [Γ t u A s kind ht hu hs]. cbn in *. subst kind t.
 destruct represented as [n [T [S [head ->]]]].
 exact (retained_neutral_application_requests _ head nonfix q component).
Qed.

Definition compare_bilateral_aligned_application
    (parent : view_problem) na sa sb dom cod f arg f' arg'
    (left_shape : parent.(problem_left) = tApp na sa sb dom cod f arg)
    (right_shape : parent.(problem_right) = tApp na sa sb dom cod f' arg')
    (select : forall q,
      application_request_component parent.(problem_context) na sa sb dom cod f arg q ->
      application_request_component parent.(problem_context) na sa sb dom cod f' arg' (swap_view_problem q) ->
      view_problem_forest_lt q parent)
    (later : forall q, view_problem_forest_lt q parent -> retained_view_result q) :
  neutral_comparison_result parent.(problem_context) parent.(problem_left) parent.(problem_right) parent.(problem_type).
Proof.
 set (Γ := parent.(problem_context)).
 pose proof parent.(problem_left_typed) as ht. rewrite left_shape in ht.
 pose proof parent.(problem_right_typed) as hu. rewrite right_shape in hu.
 pose (qH := {| problem_context := Γ; problem_left := f; problem_right := f';
   problem_type := tProd na sa sb dom cod;
   problem_sort := Sort.sort_of_product sa sb; problem_kind := CompareNeutral;
   problem_left_typed := app_head wfΣ ht; problem_right_typed := app_head wfΣ hu;
   problem_type_sorted := app_product_sorting wfΣ ht |}).
 destruct (later qH (select qH (or_introl eq_refl) (or_introl eq_refl)))
   as [[heads|error no]|head_kind error no].
 2: { refine (inr (original_error (tApp na sa sb dom cod f arg) (tApp na sa sb dom cod f' arg') error, _)).
      intro agreement. rewrite left_shape, right_shape in agreement. exact (no (application_head_conversion_of_agreement agreement)). }
 2: { refine (inr (original_error (tApp na sa sb dom cod f arg) (tApp na sa sb dom cod f' arg') error, _)).
      intro agreement. rewrite left_shape, right_shape in agreement. exact (no (fst (snd (recursive_application_components agreement)))). }
 pose (qA := {| problem_context := Γ; problem_left := arg; problem_right := arg';
   problem_type := dom; problem_sort := sa; problem_kind := CompareValue;
   problem_left_typed := app_argument wfΣ ht; problem_right_typed := app_argument wfΣ hu;
   problem_type_sorted := app_domain wfΣ ht |}).
 destruct (retained_value_decision qA eq_refl
   (later qA (select qA (or_intror (or_intror (or_intror eq_refl)))
     (or_intror (or_intror (or_intror eq_refl)))))) as [arguments|error no].
 2: { refine (inr (original_error (tApp na sa sb dom cod f arg) (tApp na sa sb dom cod f' arg') error, _)).
      intro agreement. rewrite left_shape, right_shape in agreement. exact (no (snd (snd (recursive_application_components agreement)))). }
 apply inl. rewrite left_shape, right_shape.
 assert (wellA : wf_sort Σ sa).
 { pose proof (app_domain wfΣ ht) as [h]. destruct wfΣ as [w]. exact (typing_wf_sort w h). }
 assert (wellB : wf_sort Σ sb).
 { pose proof (app_codomain wfΣ ht) as [h]. destruct wfΣ as [w]. exact (typing_wf_sort w h). }
 exact (app_conversion wfΣ ht eq_refl ltac:(reflexivity) wellA ltac:(reflexivity) wellB
   (reflexivity_conversion (app_domain wfΣ ht) eq_refl)
   (reflexivity_conversion (app_codomain wfΣ ht) eq_refl) heads arguments).
Defined.

Definition try_bilateral_neutral_application (parent : view_problem)
    (later : forall q, view_problem_forest_lt q parent -> retained_view_result q)
    (neutral : parent.(problem_kind) = CompareNeutral)
    (supported : view_problem_forest_supported parent) : option (retained_view_result parent).
Proof.
 refine (match parent.(problem_left) as t return parent.(problem_left) = t -> _ with
 | tApp na sa sb dom cod f arg => fun left_shape => _
 | _ => fun _ => None
 end eq_refl).
 refine (match parent.(problem_right) as t return parent.(problem_right) = t -> _ with
 | tApp na' sa' sb' dom' cod' f' arg' => fun right_shape => _
 | _ => fun _ => None
 end eq_refl).
 destruct (eq_dec (na, sa, sb, dom, cod) (na', sa', sb', dom', cod')) as [same|]; [|exact None].
 assert (aligned : parent.(problem_right) = tApp na sa sb dom cod f' arg').
 { injection same as <- <- <- <- <-. exact right_shape. }
 destruct (PCUICNormalSyntax.isFixApp f) eqn:nonfix; [exact None|].
 destruct (PCUICNormalSyntax.isFixApp f') eqn:nonfix'; [exact None|].
 assert (select : forall q,
   application_request_component parent.(problem_context) na sa sb dom cod f arg q ->
   application_request_component parent.(problem_context) na sa sb dom cod f' arg' (swap_view_problem q) ->
   view_problem_forest_lt q parent).
 { intros q left right. apply (forest_components_lower q parent supported).
   - exact (neutral_application_component_lower parent na sa sb dom cod f arg
       neutral left_shape nonfix (view_problem_forest_left_supported parent supported) q left).
   - refine (neutral_application_component_lower (swap_view_problem parent) na sa sb dom cod f' arg'
       neutral aligned nonfix' _ (swap_view_problem q) right).
     destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 destruct (compare_bilateral_aligned_application parent na sa sb dom cod f arg f' arg'
   left_shape aligned select later) as [yes|[error no]].
 - exact (Some (RetainedDecision (ConvSuccess yes))).
 - exact (Some (RetainedHeadMismatch neutral error no)).
Defined.
Definition compare_bilateral_value_application
    (guards : typed_view_attempt) (parent : view_problem)
    na sa sb dom cod f arg f' arg'
    (left_shape : parent.(problem_left) = tApp na sa sb dom cod f arg)
    (right_shape : parent.(problem_right) = tApp na sa sb dom cod f' arg')
    (later : forall q, view_problem_forest_lt q parent -> retained_view_result q)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_forest_supported parent) : option (view_problem_result parent).
Proof.
 destruct (PCUICNormalSyntax.isFixApp f) eqn:nonfix; [exact None|].
 destruct (PCUICNormalSyntax.isFixApp f') eqn:nonfix'; [exact None|].
 destruct (decide_positive_type_typed parent.(problem_type_sorted))
   as [positive|]; [|exact None].
 pose proof parent.(problem_left_typed) as ht. rewrite left_shape in ht.
 pose proof parent.(problem_right_typed) as hu. rewrite right_shape in hu.
 destruct (guarded_neutral_head_typed_using guards _ ht)
   as [neutralL|]; [|exact None].
 destruct (guarded_neutral_head_typed_using guards _ hu)
   as [neutralR|]; [|exact None].
 pose (positive_head := positive_type_head positive).
 pose (type_head := proj1 positive_head).
 pose (nonfunction := proj1 (proj2 positive_head)).
 pose (nonrecord := proj2 (proj2 positive_head)).
 assert (traceL : ∥ C.whred Σ parent.(problem_context) parent.(problem_left)
   (tApp na sa sb dom cod f arg) ∥).
 { rewrite <- left_shape. exact (sq (C.dn_red_refl Σ _ _)). }
 assert (traceR : ∥ C.whred Σ parent.(problem_context) parent.(problem_right)
   (tApp na sa sb dom cod f' arg') ∥).
 { rewrite <- right_shape. exact (sq (C.dn_red_refl Σ _ _)). }
 assert (select : forall q,
   application_request_component parent.(problem_context) na sa sb dom cod f arg q ->
   application_request_component parent.(problem_context) na sa sb dom cod f' arg' (swap_view_problem q) ->
   view_problem_forest_lt q parent).
 { intros q left right. apply (forest_components_lower q parent supported).
   - exact (retained_application_components parent na sa sb dom cod f arg
       nonproof traceL neutralL nonfix (fun _ => type_head) (fun _ => nonfunction) (fun _ => nonrecord)
       (view_problem_forest_left_supported parent supported) q left).
   - refine (retained_application_components (swap_view_problem parent)
       na sa sb dom cod f' arg' nonproof traceR neutralR nonfix'
       (fun _ => type_head) (fun _ => nonfunction) (fun _ => nonrecord) _ (swap_view_problem q) right).
     destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 destruct (compare_bilateral_aligned_application parent na sa sb dom cod f arg f' arg'
   left_shape right_shape select later) as [yes|[error no]].
 - exact (Some (ConvSuccess yes)).
 - refine (Some (ConvError error _)). intro converted. apply no.
   destruct positive as [positive].
   rewrite <- left_shape in neutralL. rewrite <- right_shape in neutralR.
   exact (neutral_conversion_agreement positive neutralL neutralR converted).
Defined.

Definition try_bilateral_value_application (guards : typed_view_attempt) (parent : view_problem)
    (later : forall q, view_problem_forest_lt q parent -> retained_view_result q)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (supported : view_problem_forest_supported parent) : option (view_problem_result parent).
Proof.
 refine (match parent.(problem_left) as t return parent.(problem_left) = t -> _ with
 | tApp na sa sb dom cod f arg => fun left_shape => _
 | _ => fun _ => None
 end eq_refl).
 refine (match parent.(problem_right) as t return parent.(problem_right) = t -> _ with
 | tApp na' sa' sb' dom' cod' f' arg' => fun right_shape => _
 | _ => fun _ => None
 end eq_refl).
 destruct (eq_dec (na, sa, sb, dom, cod) (na', sa', sb', dom', cod')) as [same|]; [|exact None].
 assert (aligned : parent.(problem_right) = tApp na sa sb dom cod f' arg').
 { injection same as <- <- <- <- <-. exact right_shape. }
 exact (compare_bilateral_value_application guards parent na sa sb dom cod f arg f' arg'
   left_shape aligned later value nonproof supported).
Defined.

Definition bilateral_heads_body
    (finish : typed_view_attempt -> typed_view_comparator) parent
    (recurse : forall q, view_problem_forest_lt q parent ->
      view_problem_forest_supported q -> typed_view_attempt -> retained_view_result q)
    (value : parent.(problem_kind) = CompareValue)
    (supported : view_problem_forest_supported parent)
    (guards : typed_view_attempt) : view_problem_result parent.
Proof.
 pose (later_retained := fun retained_guards q lower =>
   recurse q lower (view_problem_forest_child_supported q parent lower) retained_guards).
 pose (later := fun retained_guards q v lower =>
   retained_value_decision q v (later_retained retained_guards q lower)).
 destruct (eq_dec parent.(problem_left) parent.(problem_right)) as [same|different].
 - exact (ConvSuccess (reflexivity_conversion parent.(problem_left_typed) same)).
 - destruct (Sort.is_sprop parent.(problem_sort)) eqn:nonproof.
   + apply ConvSuccess. pose proof parent.(problem_left_typed) as ht.
     pose proof parent.(problem_right_typed) as hu. pose proof parent.(problem_type_sorted) as hs.
     destruct ht as [ht], hu as [hu], hs as [hs]. apply sq. apply cumul_PI; try assumption.
     exists parent.(problem_sort). exact (hs, box (sprop_relevance _ nonproof)).
   + pose (finish_heads := fun retained_guards =>
       match try_head_shapes _ _ _ _ _ parent.(problem_left_typed) parent.(problem_right_typed) parent.(problem_type_sorted) with
       | Some answer => answer
       | None => match try_bilateral_function retained_guards parent (later retained_guards)
           value nonproof supported with
         | Some answer => answer
         | None => match try_bilateral_product parent (later retained_guards) value nonproof supported with
           | Some answer => answer
           | None => match try_bilateral_value_application retained_guards parent
               (later_retained retained_guards) value nonproof supported with
             | Some answer => answer
             | None => finish retained_guards _ _ _ _ _ parent.(problem_left_typed)
                 parent.(problem_right_typed) parent.(problem_type_sorted)
             end
           end
         end
       end).
     pose (continue := fun retained_guards =>
       match inspect_bilateral_type_guard retained_guards parent (later retained_guards)
           value supported nonproof with
       | Some (inl answer) => answer
       | Some (inr type_guards) => finish_heads type_guards
       | None => finish_heads retained_guards
       end).
     destruct (bilateral_ordinary_head_step parent.(problem_left) parent.(problem_left_typed))
       as [[u [step judgement]]|].
     { exact (compare_forest_left_step parent (later guards) value supported nonproof u step judgement). }
     destruct (bilateral_ordinary_head_step parent.(problem_right) parent.(problem_right_typed))
       as [[u [step judgement]]|].
     { exact (compare_forest_right_step parent (later guards) value supported nonproof u step judgement). }
     destruct (inspect_bilateral_left_guard guards parent (later guards) supported nonproof)
       as [[step|left_guards]|].
     * destruct step as [u [step judgement]]. exact (compare_forest_left_step parent (later guards) value supported nonproof u step judgement).
     * destruct (inspect_bilateral_right_guard left_guards parent (later left_guards) supported nonproof)
         as [[[u [step judgement]]|both_guards]|].
       -- exact (compare_forest_right_step parent (later left_guards) value supported nonproof u step judgement).
       -- exact (continue both_guards).
       -- exact (continue left_guards).
     * destruct (inspect_bilateral_right_guard guards parent (later guards) supported nonproof)
         as [[[u [step judgement]]|right_guards]|].
       -- exact (compare_forest_right_step parent (later guards) value supported nonproof u step judgement).
       -- exact (continue right_guards).
       -- exact (continue guards).
Defined.
Definition bilateral_problems_body
    (finish : typed_view_attempt -> typed_view_comparator) (parent : view_problem)
    (recurse : forall q, view_problem_forest_lt q parent ->
      view_problem_forest_supported q -> typed_view_attempt -> retained_view_result q)
    (supported : view_problem_forest_supported parent)
    (guards : typed_view_attempt) : retained_view_result parent.
Proof.
 destruct parent.(problem_kind) eqn:kind.
 - exact (RetainedDecision (bilateral_heads_body finish parent recurse kind supported guards)).
 - destruct (eq_dec parent.(problem_left) parent.(problem_right)) as [same|different].
   + exact (RetainedDecision (ConvSuccess (reflexivity_conversion parent.(problem_left_typed) same))).
   + destruct (neutral_heads_eqb parent.(problem_left) parent.(problem_right)) eqn:heads.
     2: { refine (RetainedHeadMismatch kind (shape_rejection_error parent.(problem_left) parent.(problem_right)) _).
          intros [agreement]. pose proof (declarative_neutral_heads_agree agreement) as equal.
          rewrite heads in equal. discriminate equal. }
     destruct (try_bilateral_neutral_application parent
       (fun q lower => recurse q lower (view_problem_forest_child_supported q parent lower) guards)
       kind supported) as [answer|]; [exact answer|].
     exact (RetainedDecision (finish guards _ _ _ _ _ parent.(problem_left_typed)
       parent.(problem_right_typed) parent.(problem_type_sorted))).
Defined.

Definition solve_bilateral_problems_using (finish : typed_view_attempt -> typed_view_comparator) :=
 @Fix _ view_problem_forest_lt
   (Acc_intro_generator 1000 view_problem_forest_well_founded)
   (fun p => view_problem_forest_supported p -> typed_view_attempt -> retained_view_result p)
   (bilateral_problems_body finish).

Definition solve_bilateral_heads_using (finish : typed_view_attempt -> typed_view_comparator)
    parent (value : parent.(problem_kind) = CompareValue)
    (supported : view_problem_forest_supported parent) (guards : typed_view_attempt) : view_problem_result parent :=
  retained_value_decision parent value
    (solve_bilateral_problems_using finish parent supported guards).

Definition guard_attempt_or_else (first otherwise : typed_view_attempt) : typed_view_attempt :=
  fun Γ t u A s ht hu hAs =>
    match first Γ t u A s ht hu hAs with
    | Some answer => Some answer
    | None => otherwise Γ t u A s ht hu hAs
    end.

Definition isconv_view_bilateral_with_guards_using (complete : typed_view_comparator)
    (initial_guards : typed_view_attempt) : typed_view_comparator :=
  fun Γ t u A s ht hu hAs =>
    let p := {| problem_context := Γ; problem_left := t; problem_right := u;
      problem_type := A; problem_kind := CompareValue; problem_sort := s;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
    solve_bilateral_heads_using
      (fun guards => isconv_view_retained_with_guards_using complete
        (guard_attempt_or_else guards (structural_guard_attempt complete))) p eq_refl
      (view_problem_forest_supported_value p eq_refl) initial_guards.

Definition isconv_view_bilateral_using (complete : typed_view_comparator) : typed_view_comparator :=
  isconv_view_bilateral_with_guards_using complete (fun _ _ _ _ _ _ _ _ => None).

Record origin_view_problem : Type := {
  origin_request : view_problem;
  request_origin : view_problem_origin origin_request
}.
Definition origin_forest_represents (p : origin_view_problem) certificates : Prop :=
 exists left right, certificates = [left;right] /\
   view_problem_represents p.(origin_request) left /\
   view_problem_represents (origin_problem p.(request_origin)) right.
Definition origin_forest_supported p := ∥ { certificates & origin_forest_represents p certificates } ∥.
Definition origin_forest_lt := supported_retained_forest_request_lt origin_forest_represents.
Lemma origin_forest_well_founded : well_founded origin_forest_lt.
Proof. exact (supported_retained_forest_request_well_founded origin_forest_represents). Qed.
Lemma origin_forest_components_lower child parent
    (supported : origin_forest_supported parent)
    (left : view_problem_retained_lt child.(origin_request) parent.(origin_request))
    (right : view_problem_retained_lt (origin_problem child.(request_origin))
      (origin_problem parent.(request_origin))) : origin_forest_lt child parent.
Proof.
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct left as [_ selectL], right as [_ selectR].
 destruct (selectL l hl) as [l' [hl' smallL]].
 destruct (selectR r hr) as [r' [hr' smallR]].
 exists [l';r']. split.
 - exists l',r'. split; [reflexivity|]. exact (conj hl' hr').
 - unfold comparison_forest_lt, comparison_certificate_lt in *.
   cbn [comparison_forest_size]. rewrite !Nat.add_0_r.
   exact (Nat.add_lt_mono _ _ _ _ smallL smallR).
Qed.
Lemma origin_forest_supported_value p
    (value : p.(origin_request).(problem_kind) = CompareValue) : origin_forest_supported p.
Proof.
 pose proof (view_problem_value_supported p.(origin_request) value) as [[left hl]].
 pose proof (view_problem_value_supported (origin_problem p.(request_origin)) value) as [[right hr]].
 exact (sq (existT _ [left;right] (ex_intro _ left (ex_intro _ right (conj eq_refl (conj hl hr)))))).
Qed.
Lemma origin_forest_child_supported child parent : origin_forest_lt child parent -> origin_forest_supported child.
Proof.
 intros [[[cert rep]] selected]. destruct (selected cert rep) as [next [rep' lower]].
 exact (sq (existT _ next rep')).
Qed.
Lemma origin_typed_common {p} (origin : view_problem_origin p) :
  ∥ typing Σ p.(problem_context) p.(problem_right) origin.(origin_type) ∥.
Proof.
 pose proof p.(problem_right_typed) as [right].
 pose proof origin.(origin_right_typed) as [own].
 pose proof origin.(origin_contexts) as [contexts].
 destruct wfΣ as [w]. apply sq.
 exact (EC.ctx_moves_typing w contexts own).
Qed.
Lemma origin_sorted_common {p} (origin : view_problem_origin p) :
  ∥ typing Σ p.(problem_context) origin.(origin_type) (tSort origin.(origin_sort)) ∥.
Proof.
 pose proof p.(problem_right_typed) as [right].
 pose proof origin.(origin_type_sorted) as [sorted].
 pose proof origin.(origin_contexts) as [contexts].
 destruct wfΣ as [w]. apply sq.
 exact (EC.ctx_moves_typing w contexts sorted).
Qed.
Lemma origin_relevance {p} (origin : view_problem_origin p) :
  Sort.is_sprop origin.(origin_sort) = Sort.is_sprop p.(problem_sort).
Proof.
 pose proof p.(problem_right_typed) as [right].
 pose proof p.(problem_type_sorted) as [sorted].
 pose proof (origin_typed_common origin) as [own].
 pose proof (origin_sorted_common origin) as [own_sorted].
 destruct wfΣ as [w], hNorm as [normalizes], hInj as [injective].
 (* the two sorts of one term's types agree on relevance only *)
 pose proof (PCUICNormalComplete.chain_sort_indices w normalizes injective
   (typing_unique w _ _ _ _ own right) own_sorted sorted) as relevance.
 destruct origin.(origin_sort), p.(problem_sort); cbv in relevance |- *;
   try reflexivity; discriminate relevance.
Qed.
Lemma origin_conversion_common {p} (origin : view_problem_origin p) u
    (converted : ∥ cumulSpec0 typing Σ origin.(origin_context) Conv
      p.(problem_right) u origin.(origin_type) ∥) :
  ∥ cumulSpec0 typing Σ p.(problem_context) Conv p.(problem_right) u p.(problem_type) ∥.
Proof.
 pose proof p.(problem_right_typed) as [right].
 pose proof origin.(origin_contexts) as [contexts].
 destruct converted as [converted], wfΣ as [w]. apply sq.
 exact (conversion_retype w
   (EC.ctx_moves_cumul w contexts converted) right).
Qed.

Lemma view_problem_represents_same_left (p q : view_problem)
    (same : (p.(problem_kind), p.(problem_context), p.(problem_left), p.(problem_type), p.(problem_sort)) =
      (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort))) certificate :
  view_problem_represents p certificate -> view_problem_represents q certificate.
Proof.
 destruct p as [Γ t u A s k ht hu hs], q as [Δ v w B r l hv hw hr]. cbn in same.
 injection same as -> -> -> -> ->. exact (fun h => h).
Qed.
Lemma application_origin_component_intrinsic Δ na sa sb dom cod f arg q origin :
  application_origin_component Δ na sa sb dom cod f arg q origin ->
  application_request_component Δ na sa sb dom cod f arg (origin_problem origin).
Proof. exact (fun h => h). Qed.
Definition origin_after_right_step (parent : origin_view_problem) u
    (own : ∥ typing Σ parent.(request_origin).(origin_context) u parent.(request_origin).(origin_type) ∥)
    (converted : ∥ cumulSpec0 typing Σ parent.(request_origin).(origin_context) Conv
      parent.(origin_request).(problem_right) u parent.(request_origin).(origin_type) ∥) : origin_view_problem.
Proof.
 pose (p := parent.(origin_request)). pose (origin := parent.(request_origin)).
 pose (common := origin_conversion_common origin u converted).
 assert (typed : ∥ typing Σ p.(problem_context) u p.(problem_type) ∥).
 { destruct common as [common], wfΣ as [w]. exact (sq (cumul_typing w _ Conv _ _ _ common).2). }
 pose (q := {| problem_context := p.(problem_context); problem_left := p.(problem_left);
   problem_right := u; problem_type := p.(problem_type); problem_sort := p.(problem_sort);
   problem_kind := CompareValue; problem_left_typed := p.(problem_left_typed);
   problem_right_typed := typed; problem_type_sorted := p.(problem_type_sorted) |}).
 refine {| origin_request := q;
   request_origin := @Build_view_problem_origin q origin.(origin_context) origin.(origin_type)
     origin.(origin_sort) own origin.(origin_type_sorted) origin.(origin_contexts) origin.(origin_sorts) |}.
Defined.
Lemma origin_after_right_step_lower parent u own converted
    (step : ∥ C.whred1 Σ parent.(request_origin).(origin_context)
      parent.(origin_request).(problem_right) u ∥)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) :
  origin_forest_lt (origin_after_right_step parent u own converted) parent.
Proof.
 pose (p := parent.(origin_request)). pose (origin := parent.(request_origin)).
 assert (right_supported : view_problem_supported (origin_problem origin)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 assert (right_nonproof : Sort.is_sprop origin.(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 pose proof (view_problem_after_left_step_lower (origin_problem origin)
   u own step converted right_nonproof right_supported) as [_ select].
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct (select r hr) as [r' [hr' smaller]].
 exists [l;r']. split.
 - exists l,r'. split; [reflexivity|]. split.
   + refine (view_problem_represents_same_left p _ _ l hl).
     change ((p.(problem_kind), p.(problem_context), p.(problem_left), p.(problem_type), p.(problem_sort)) =
       (CompareValue, p.(problem_context), p.(problem_left), p.(problem_type), p.(problem_sort))).
     change (p.(problem_kind) = CompareValue) in value. rewrite value. reflexivity.
   + refine (view_problem_represents_same_left _ _ _ r' hr').
     reflexivity.
 - unfold comparison_forest_lt, comparison_certificate_lt in *.
   cbn [comparison_forest_size]. lia.
Qed.
Definition origin_after_left_step (parent : origin_view_problem) u
    (typed : ∥ typing Σ parent.(origin_request).(problem_context) u parent.(origin_request).(problem_type) ∥) :
    origin_view_problem :=
 let q := view_problem_after_left_step parent.(origin_request) u typed in
 {| origin_request := q;
    request_origin := @Build_view_problem_origin q parent.(request_origin).(origin_context)
      parent.(request_origin).(origin_type) parent.(request_origin).(origin_sort)
      parent.(request_origin).(origin_right_typed) parent.(request_origin).(origin_type_sorted)
      parent.(request_origin).(origin_contexts) parent.(request_origin).(origin_sorts) |}.
Lemma origin_after_left_step_lower parent u typed
    (step : ∥ C.whred1 Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) u ∥)
    (converted : ∥ cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
      parent.(origin_request).(problem_left) u parent.(origin_request).(problem_type) ∥)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) : origin_forest_lt (origin_after_left_step parent u typed) parent.
Proof.
 assert (left_supported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
 pose proof (view_problem_after_left_step_lower parent.(origin_request)
   u typed step converted nonproof left_supported) as [_ select].
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct (select l hl) as [l' [hl' smaller]].
 exists [l';r]. split.
 - exists l',r. split; [reflexivity|]. split; [exact hl'|].
   refine (view_problem_represents_same_left _ _ _ r hr).
   change ((parent.(origin_request).(problem_kind), parent.(request_origin).(origin_context),
       parent.(origin_request).(problem_right), parent.(request_origin).(origin_type), parent.(request_origin).(origin_sort)) =
       (CompareValue, parent.(request_origin).(origin_context), parent.(origin_request).(problem_right),
        parent.(request_origin).(origin_type), parent.(request_origin).(origin_sort))).
   rewrite value. reflexivity.
 - unfold comparison_forest_lt, comparison_certificate_lt in *.
   cbn [comparison_forest_size]. lia.
Qed.
Lemma product_request_value Γ na sa sb dom cod (q : view_problem) :
  product_request_component Γ na sa sb dom cod q -> q.(problem_kind) = CompareValue.
Proof.
 intros [same|same]; apply (f_equal (fun x => fst (fst (fst x)))) in same; exact same.
Qed.
Definition compare_origin_products (parent : origin_view_problem)
    na sa sb dom cod na' sa' sb' dom' cod' S S'
    (type_shape : parent.(origin_request).(problem_type) = tSort S)
    (own_shape : parent.(request_origin).(origin_type) = tSort S')
    (left_shape : parent.(origin_request).(problem_left) = tProd na sa sb dom cod)
    (right_shape : parent.(origin_request).(problem_right) = tProd na' sa' sb' dom' cod')
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> retained_view_result child.(origin_request)) :
  view_problem_result parent.(origin_request).
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite left_shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
 assert (left_supported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
 assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 assert (traceL : ∥ C.whred Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) (tProd na sa sb dom cod) ∥).
 { rewrite <- left_shape. exact (sq (C.dn_red_refl Σ _ _)). }
 assert (traceR : ∥ C.whred Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) (tProd na' sa' sb' dom' cod') ∥).
 { rewrite <- right_shape. exact (sq (C.dn_red_refl Σ _ _)). }
 assert (select : forall q (o : view_problem_origin q),
   product_request_component parent.(origin_request).(problem_context) na sa sb dom cod q ->
   product_origin_component parent.(request_origin).(origin_context) na' sa' sb' dom' cod' q o ->
   origin_forest_lt {| origin_request := q; request_origin := o |} parent).
 { intros q o left right. apply (origin_forest_components_lower _ parent supported).
   - exact (retained_product_component_lower parent.(origin_request) na sa sb dom cod S
       value type_shape nonproof traceL left_supported q left).
   - exact (retained_product_component_lower (origin_problem parent.(request_origin))
       na' sa' sb' dom' cod' S' value own_shape own_nonproof traceR right_supported
       (origin_problem o) (product_origin_component_intrinsic _ _ _ _ _ _ q o right)). }
 pose (answer := compare_product_components_with_origins ht hu own parent.(request_origin).(origin_contexts)
   annots sortsA wsA wsA' sortsB wsB wsB'
   (fun q o left right => retained_value_decision q (product_request_value _ _ _ _ _ _ q left)
     (later {| origin_request := q; request_origin := o |} (select q o left right)))).
 destruct answer as [yes|error no].
 - apply ConvSuccess. rewrite left_shape, right_shape. exact yes.
 - refine (ConvError error _). intro converted. apply no. now rewrite <- left_shape, <- right_shape.
Defined.
Definition try_origin_products (parent : origin_view_problem)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> retained_view_result child.(origin_request)) :
  option (view_problem_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_type) as T return
   parent.(origin_request).(problem_type) = T -> _ with
 | tSort s0 => fun type_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as T return
   parent.(request_origin).(origin_type) = T -> _ with
 | tSort s1 => fun own_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_left) as t return
   parent.(origin_request).(problem_left) = t -> _ with
 | tProd na sa sb dom cod => fun left_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return
   parent.(origin_request).(problem_right) = t -> _ with
 | tProd na' sa' sb' dom' cod' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 destruct (binder_sorts_agree na sa sb na' sa' sb')
   as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|]; [|exact None].
 exact (Some (compare_origin_products parent na sa sb dom cod na' sa' sb' dom' cod' s0 s1
   type_shape own_shape left_shape right_shape annots sortsA wsA wsA' sortsB wsB wsB'
   value nonproof supported later)).
Defined.

Definition compare_origin_left_step parent
    (later : forall child, origin_forest_lt child parent -> retained_view_result child.(origin_request))
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) u
    (step : ∥ C.whred1 Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) u ∥)
    (judgement : ∥ typing Σ parent.(origin_request).(problem_context) u parent.(origin_request).(problem_type) *
      cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
        parent.(origin_request).(problem_left) u parent.(origin_request).(problem_type) ∥) :
  view_problem_result parent.(origin_request).
Proof.
 pose (typed := map_squash fst judgement). pose (converted := map_squash snd judgement).
 pose (child := origin_after_left_step parent u typed).
 destruct (retained_value_decision child.(origin_request) eq_refl
   (later child (origin_after_left_step_lower parent u typed step converted value nonproof supported))) as [yes|error no].
 - apply ConvSuccess. destruct wfΣ as [w], converted as [converted], yes as [yes].
   pose proof parent.(origin_request).(problem_left_typed) as [subject]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) subject)|exact converted|exact yes].
 - refine (ConvError (original_error parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) error) _).
   intro yes. apply no. destruct wfΣ as [w], typed as [subject], converted as [converted], yes as [yes]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) subject)| |exact yes]. now apply cumul_Sym.
Defined.
Definition compare_origin_right_step parent
    (later : forall child, origin_forest_lt child parent -> retained_view_result child.(origin_request))
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) u
    (step : ∥ C.whred1 Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) u ∥)
    (judgement : ∥ typing Σ parent.(request_origin).(origin_context) u parent.(request_origin).(origin_type) *
      cumulSpec0 typing Σ parent.(request_origin).(origin_context) Conv
        parent.(origin_request).(problem_right) u parent.(request_origin).(origin_type) ∥) :
  view_problem_result parent.(origin_request).
Proof.
 pose (typed := map_squash fst judgement). pose (converted := map_squash snd judgement).
 pose (child := origin_after_right_step parent u typed converted).
 destruct (retained_value_decision child.(origin_request) eq_refl
   (later child (origin_after_right_step_lower parent u typed converted step value nonproof supported))) as [yes|error no].
 - apply ConvSuccess. pose proof (origin_conversion_common parent.(request_origin) u converted) as [common].
   destruct wfΣ as [w], yes as [yes]. pose proof parent.(origin_request).(problem_left_typed) as [subject]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) subject)|exact yes|]. now apply cumul_Sym.
 - refine (ConvError (original_error parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) error) _).
   intro yes. apply no. pose proof (origin_conversion_common parent.(request_origin) u converted) as [common].
   destruct wfΣ as [w], yes as [yes]. pose proof parent.(origin_request).(problem_left_typed) as [subject]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) subject)|exact yes|exact common].
Defined.

Definition compare_neutral_application_with_origins
    {Γ na sa sb dom cod f a na' sa' sb' dom' cod' f' a' T}
    (hl : ∥ typing Σ Γ (tApp na sa sb dom cod f a) T ∥)
    (hr : ∥ typing Σ Γ (tApp na' sa' sb' dom' cod' f' a') T ∥)
    {Δ R} (own : ∥ typing Σ Δ (tApp na' sa' sb' dom' cod' f' a') R ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (compare : forall q (origin : view_problem_origin q),
      application_request_component Γ na sa sb dom cod f a q ->
      application_origin_component Δ na' sa' sb' dom' cod' f' a' q origin -> retained_view_result q)
: neutral_comparison_result Γ
      (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T.
Proof.
  pose (qD := {| problem_context := Γ; problem_left := dom; problem_right := dom';
    problem_type := tSort sa; problem_sort := Sort.super sa; problem_kind := CompareValue;
    problem_left_typed := app_domain wfΣ hl;
    problem_right_typed := app_right_domain wfΣ hr sortsA wsA;
    problem_type_sorted := sort_of_sort_typing (typing_context hl) wsA |}).
  pose (oD := @Build_view_problem_origin qD
    (Δ)
    (tSort sa')
    (Sort.super sa')
    (app_domain wfΣ own)
    (sort_of_sort_typing (typing_context (app_domain wfΣ own)) wsA')
    (contexts) (origin_sorts_super sortsA)).
  destruct (retained_value_decision qD eq_refl (compare qD oD ltac:(right; left; reflexivity) ltac:(right; left; reflexivity))) as [domains|e no]; [|exact (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (recursive_application_domains qD.(problem_left_typed) qD.(problem_right_typed) agreement)))].
  pose (qC := {| problem_context := Γ ,, vass na sa dom;
    problem_left := cod; problem_right := cod';
    problem_type := tSort sb; problem_sort := Sort.super sb; problem_kind := CompareValue;
    problem_left_typed := app_codomain wfΣ hl;
    problem_right_typed := app_right_codomain wfΣ hr (app_binder wfΣ hl) annots
      sortsA sortsB wsB domains;
    problem_type_sorted := sort_of_sort_typing (typing_context (app_codomain wfΣ hl)) wsB |}).
  pose (oC := @Build_view_problem_origin qC
    (Δ ,, vass na' sa' dom')
    (tSort sb')
    (Sort.super sb')
    (app_codomain wfΣ own)
    (sort_of_sort_typing (typing_context (app_codomain wfΣ own)) wsB')
    (origin_contexts_vass Γ Δ na na' sa sa' dom dom' contexts (typing_context (app_codomain wfΣ hl)) (typing_context (app_codomain wfΣ own)) (map_squash chain_of_conversion domains)) (origin_sorts_super sortsB)).
  destruct (retained_value_decision qC eq_refl (compare qC oC ltac:(right; right; left; reflexivity) ltac:(right; right; left; reflexivity))) as [codomains|e no]; [|exact (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (recursive_application_codomains qC.(problem_left_typed) qC.(problem_right_typed) agreement)))].
  pose (qH := {| problem_context := Γ; problem_left := f; problem_right := f';
    problem_type := tProd na sa sb dom cod;
    problem_sort := Sort.sort_of_product sa sb; problem_kind := CompareNeutral;
    problem_left_typed := app_head wfΣ hl;
    problem_right_typed := app_right_head wfΣ hr (app_binder wfΣ hl) (app_codomain wfΣ hl)
      annots sortsA wsA' sortsB wsB' domains codomains;
    problem_type_sorted := app_product_sorting wfΣ hl |}).
  pose (oH := @Build_view_problem_origin qH
    (Δ)
    (tProd na' sa' sb' dom' cod')
    (Sort.sort_of_product sa' sb')
    (app_head wfΣ own)
    (app_product_sorting wfΣ own)
    (contexts) (origin_sorts_product sortsA sortsB)).
  destruct (compare qH oH ltac:(left; reflexivity) ltac:(left; reflexivity)) as [decision|neutral e no].
  2: { exact (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (fst (snd (recursive_application_components agreement))))). }
  destruct decision as [heads|e no]; [|exact (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (application_head_conversion_of_agreement agreement)))].
  pose (qA := {| problem_context := Γ; problem_left := a; problem_right := a';
    problem_type := dom; problem_sort := sa; problem_kind := CompareValue;
    problem_left_typed := app_argument wfΣ hl;
    problem_right_typed := app_right_argument wfΣ hr (app_domain wfΣ hl) domains;
    problem_type_sorted := app_domain wfΣ hl |}).
  pose (oA := @Build_view_problem_origin qA
    (Δ)
    (dom')
    (sa')
    (app_argument wfΣ own)
    (app_domain wfΣ own)
    (contexts) (origin_sorts_compare sortsA)).
  destruct (retained_value_decision qA eq_refl (compare qA oA ltac:(right; right; right; reflexivity) ltac:(right; right; right; reflexivity))) as [arguments|e no];
    [|exact (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (snd (snd (recursive_application_components agreement)))))].
  exact (inl (app_conversion wfΣ hl annots sortsA wsA' sortsB wsB'
    domains codomains heads arguments)).
Defined.

Lemma origin_side_application_lower (parent : view_problem) na sa sb dom cod f arg
    (shape : parent.(problem_left) = tApp na sa sb dom cod f arg)
    (neutral : ∥ C.whne Σ parent.(problem_context) (tApp na sa sb dom cod f arg) ∥)
    (nonfix : PCUICNormalSyntax.isFixApp f = false)
    (nonproof : parent.(problem_kind) = CompareValue -> Sort.is_sprop parent.(problem_sort) = false)
    (positive : parent.(problem_kind) = CompareValue ->
      ∥ declarative_positive_type Σ parent.(problem_context) parent.(problem_type) ∥)
    (supported : view_problem_supported parent) q
    (component : application_request_component parent.(problem_context) na sa sb dom cod f arg q) :
  view_problem_retained_lt q parent.
Proof.
 destruct parent.(problem_kind) eqn:kind.
 - destruct (positive_type_head (positive eq_refl)) as [head [nonfunction nonrecord]].
   assert (trace : ∥ C.whred Σ parent.(problem_context) parent.(problem_left) (tApp na sa sb dom cod f arg) ∥).
   { rewrite <- shape. exact (sq (C.dn_red_refl Σ _ _)). }
   exact (retained_application_components parent na sa sb dom cod f arg
     (nonproof eq_refl) trace neutral nonfix (fun _ => head) (fun _ => nonfunction) (fun _ => nonrecord) supported q component).
 - exact (neutral_application_component_lower parent na sa sb dom cod f arg kind shape nonfix supported q component).
Qed.
Lemma origin_application_select parent na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
    (left_shape : parent.(origin_request).(problem_left) = tApp na sa sb dom cod f arg)
    (right_shape : parent.(origin_request).(problem_right) = tApp na' sa' sb' dom' cod' f' arg')
    (neutralL : ∥ C.whne Σ parent.(origin_request).(problem_context) (tApp na sa sb dom cod f arg) ∥)
    (neutralR : ∥ C.whne Σ parent.(request_origin).(origin_context) (tApp na' sa' sb' dom' cod' f' arg') ∥)
    (nonfix : PCUICNormalSyntax.isFixApp f = false) (nonfix' : PCUICNormalSyntax.isFixApp f' = false)
    (nonproof : parent.(origin_request).(problem_kind) = CompareValue ->
      Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (positive : parent.(origin_request).(problem_kind) = CompareValue ->
      ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
    (own_positive : parent.(origin_request).(problem_kind) = CompareValue ->
      ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
    (supported : origin_forest_supported parent) q (origin : view_problem_origin q)
    (left : application_request_component parent.(origin_request).(problem_context) na sa sb dom cod f arg q)
    (right : application_origin_component parent.(request_origin).(origin_context) na' sa' sb' dom' cod' f' arg' q origin) :
  origin_forest_lt {| origin_request := q; request_origin := origin |} parent.
Proof.
 apply (origin_forest_components_lower _ parent supported).
 - refine (origin_side_application_lower parent.(origin_request) na sa sb dom cod f arg left_shape neutralL
     nonfix nonproof positive _ q left).
   destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)).
 - refine (origin_side_application_lower (origin_problem parent.(request_origin)) na' sa' sb' dom' cod' f' arg'
     right_shape neutralR nonfix' _ own_positive _ (origin_problem origin)
     (application_origin_component_intrinsic _ _ _ _ _ _ _ _ q origin right)).
   + intro value. change (Sort.is_sprop parent.(request_origin).(origin_sort) = false).
     rewrite origin_relevance. exact (nonproof value).
   + destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)).
Qed.
Lemma origin_supported_neutrals parent
    (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
    (supported : origin_forest_supported parent) :
  ∥ C.whne Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥ /\
  ∥ C.whne Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥.
Proof.
 destruct parent as [p origin]. destruct p as [Γ t u A s kind ht hu hs]. cbn in neutral. subst kind.
 destruct origin as [Δ R sr own sorted related].
 destruct supported as [[cert [l [r [eq [hl hr]]]]]].
 change (exists n T S (normal : C.deep_neutral Σ Γ t n T S), l = pack_comparison_certificate normal) in hl.
 change (exists n T S (normal : C.deep_neutral Σ Δ u n T S), r = pack_comparison_certificate normal) in hr.
 destruct hl as [n [T [S [normal _]]]], hr as [n' [T' [S' [normal' _]]]].
 destruct wfΣ as [w]. split; apply sq; exact (PCUICNormalComplete.normal_derivation_neutral_whne w normal)
   || exact (PCUICNormalComplete.normal_derivation_neutral_whne w normal').
Qed.
Definition try_origin_neutral_application (parent : origin_view_problem)
    (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> retained_view_result child.(origin_request)) :
  option (retained_view_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_left) as t return parent.(origin_request).(problem_left) = t -> _ with
 | tApp na sa sb dom cod f arg => fun left_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return parent.(origin_request).(problem_right) = t -> _ with
 | tApp na' sa' sb' dom' cod' f' arg' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 destruct (binder_sorts_agree na sa sb na' sa' sb')
   as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|]; [|exact None].
 destruct (PCUICNormalSyntax.isFixApp f) eqn:nonfix; [exact None|].
 destruct (PCUICNormalSyntax.isFixApp f') eqn:nonfix'; [exact None|].
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite left_shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
 assert (neutralL : ∥ C.whne Σ parent.(origin_request).(problem_context) (tApp na sa sb dom cod f arg) ∥).
 { rewrite <- left_shape. exact (proj1 (origin_supported_neutrals parent neutral supported)). }
 assert (neutralR : ∥ C.whne Σ parent.(request_origin).(origin_context) (tApp na' sa' sb' dom' cod' f' arg') ∥).
 { rewrite <- right_shape. exact (proj2 (origin_supported_neutrals parent neutral supported)). }
 assert (impossible : parent.(origin_request).(problem_kind) = CompareValue -> False).
 { intro value. rewrite neutral in value. discriminate value. }
 pose (select := origin_application_select parent na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
   left_shape right_shape neutralL neutralR nonfix nonfix'
   (fun value => False_rect _ (impossible value))
   (fun value => False_rect _ (impossible value))
   (fun value => False_rect _ (impossible value)) supported).
 destruct (compare_neutral_application_with_origins ht hu own parent.(request_origin).(origin_contexts)
   annots sortsA wsA wsA' sortsB wsB wsB'
   (fun q origin left right => later {| origin_request := q; request_origin := origin |}
      (select q origin left right))) as [yes|[error no]].
 - refine (Some (RetainedDecision (ConvSuccess _))). rewrite left_shape, right_shape. exact yes.
 - refine (Some (RetainedHeadMismatch neutral error _)).
   intro agreement. apply no. now rewrite <- left_shape, <- right_shape.
Defined.

Definition compare_origin_value_application (guards : typed_view_attempt) (parent : origin_view_problem)
    na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
    (left_shape : parent.(origin_request).(problem_left) = tApp na sa sb dom cod f arg)
    (right_shape : parent.(origin_request).(problem_right) = tApp na' sa' sb' dom' cod' f' arg')
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> retained_view_result child.(origin_request)) :
  option (view_problem_result parent.(origin_request)).
Proof.
 destruct (PCUICNormalSyntax.isFixApp f) eqn:nonfix; [exact None|].
 destruct (PCUICNormalSyntax.isFixApp f') eqn:nonfix'; [exact None|].
 destruct (decide_positive_type_typed parent.(origin_request).(problem_type_sorted))
   as [positive|]; [|exact None].
 destruct (decide_positive_type_typed parent.(request_origin).(origin_type_sorted))
   as [own_positive|]; [|exact None].
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite left_shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
 destruct (guarded_neutral_head_typed_using guards _ ht)
   as [neutralL|]; [|exact None].
 destruct (guarded_neutral_head_typed_using guards _ own)
   as [neutralOwn|]; [|exact None].
 destruct (guarded_neutral_head_typed_using guards _ hu)
   as [neutralCommon|]; [|exact None].
 pose (select := origin_application_select parent na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
   left_shape right_shape neutralL neutralOwn nonfix nonfix'
   (fun _ => nonproof) (fun _ => positive) (fun _ => own_positive) supported).
 destruct (compare_neutral_application_with_origins ht hu own parent.(request_origin).(origin_contexts)
   annots sortsA wsA wsA' sortsB wsB wsB'
   (fun q origin left right => later {| origin_request := q; request_origin := origin |}
      (select q origin left right))) as [yes|[error no]].
 - refine (Some (ConvSuccess _)). rewrite left_shape, right_shape. exact yes.
 - refine (Some (ConvError error _)). intro converted. apply no.
   destruct positive as [positive]. rewrite left_shape, right_shape in converted.
   exact (neutral_conversion_agreement positive neutralL neutralCommon converted).
Defined.
Definition try_origin_value_application (guards : typed_view_attempt) (parent : origin_view_problem)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> retained_view_result child.(origin_request)) :
  option (view_problem_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_left) as t return parent.(origin_request).(problem_left) = t -> _ with
 | tApp na sa sb dom cod f arg => fun left_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return parent.(origin_request).(problem_right) = t -> _ with
 | tApp na' sa' sb' dom' cod' f' arg' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 destruct (binder_sorts_agree na sa sb na' sa' sb')
   as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|]; [|exact None].
 exact (compare_origin_value_application guards parent na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
   left_shape right_shape annots sortsA wsA wsA' sortsB wsB wsB' value nonproof supported later).
Defined.

Definition origin_own_request (p : view_problem) : origin_view_problem :=
 {| origin_request := p; request_origin := view_problem_own_origin p |}.
Lemma origin_own_represents p certificates :
 view_problem_forest_represents p certificates -> origin_forest_represents (origin_own_request p) certificates.
Proof.
 intros [l [r [-> [hl hr]]]]. exists l,r. split; [reflexivity|]. split; [exact hl|].
 exact (view_problem_represents_same_left (swap_view_problem p) _ eq_refl r hr).
Qed.
Lemma origin_left_guard_lower parent {ci pred c brs T} (d : singleton_case_view ci pred brs)
    (located : retained_guard_position parent.(origin_request).(problem_context)
      parent.(origin_request).(problem_left) (tCase ci pred c brs))
    (typed : ∥ typing Σ parent.(origin_request).(problem_context) (tCase ci pred c brs) T ∥)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) :
  origin_forest_lt (origin_own_request (singleton_guard_problem d typed)) parent.
Proof.
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct (singleton_spine_guard_pair parent.(origin_request) d located typed nonproof l hl)
   as [gl [gr [represented smaller]]].
 exists [gl;gr]. split; [exact (origin_own_represents _ _ represented)|].
 unfold comparison_forest_lt. cbn [comparison_forest_size]. lia.
Qed.
Lemma origin_right_guard_lower parent {ci pred c brs T} (d : singleton_case_view ci pred brs)
    (located : retained_guard_position parent.(request_origin).(origin_context)
      parent.(origin_request).(problem_right) (tCase ci pred c brs))
    (typed : ∥ typing Σ parent.(request_origin).(origin_context) (tCase ci pred c brs) T ∥)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) :
  origin_forest_lt (origin_own_request (singleton_guard_problem d typed)) parent.
Proof.
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct (singleton_spine_guard_pair (origin_problem parent.(request_origin))
   d located typed own_nonproof r hr) as [gl [gr [represented smaller]]].
 exists [gl;gr]. split; [exact (origin_own_represents _ _ represented)|].
 unfold comparison_forest_lt. cbn [comparison_forest_size]. lia.
Qed.
Definition inspect_origin_left_guard (otherwise : typed_view_attempt) parent
    (later : forall child, origin_forest_lt child parent -> retained_view_result child.(origin_request))
    (supported : origin_forest_supported parent)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false) :
 option (({ u : term & ∥ C.whred1 Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) u ∥ *
   ∥ typing Σ parent.(origin_request).(problem_context) u parent.(origin_request).(problem_type) *
     cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv parent.(origin_request).(problem_left) u
       parent.(origin_request).(problem_type) ∥ }) + typed_view_attempt).
Proof.
 destruct (find_retained_guard_query parent.(origin_request).(problem_context) parent.(origin_request).(problem_left)
   parent.(origin_request).(problem_type) parent.(origin_request).(problem_left_typed)) as [found|]; [|exact None].
 pose (query := singleton_guard_problem found.(rq_view) found.(rq_typed)).
 pose (child := origin_own_request query).
 pose (lower := origin_left_guard_lower parent found.(rq_view) found.(rq_position) found.(rq_typed) nonproof supported).
 pose (answer := match otherwise query.(problem_context) query.(problem_left) query.(problem_right) query.(problem_type)
   query.(problem_sort) query.(problem_left_typed) query.(problem_right_typed) query.(problem_type_sorted) with
 | Some known => known | None => retained_value_decision query eq_refl (later child lower) end).
 pose (guards := cached_guard_attempt query answer otherwise).
 destruct (guarded_head_search_using guards parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) parent.(origin_request).(problem_type) parent.(origin_request).(problem_left_typed))
   as [step|]; [exact (Some (inl step))|exact (Some (inr guards))].
Defined.
Definition inspect_origin_right_guard (otherwise : typed_view_attempt) parent
    (later : forall child, origin_forest_lt child parent -> retained_view_result child.(origin_request))
    (supported : origin_forest_supported parent)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false) :
 option (({ u : term & ∥ C.whred1 Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) u ∥ *
   ∥ typing Σ parent.(request_origin).(origin_context) u parent.(request_origin).(origin_type) *
     cumulSpec0 typing Σ parent.(request_origin).(origin_context) Conv parent.(origin_request).(problem_right) u
       parent.(request_origin).(origin_type) ∥ }) + typed_view_attempt).
Proof.
 destruct (find_retained_guard_query parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)
   parent.(request_origin).(origin_type) parent.(request_origin).(origin_right_typed)) as [found|]; [|exact None].
 pose (query := singleton_guard_problem found.(rq_view) found.(rq_typed)).
 pose (child := origin_own_request query).
 pose (lower := origin_right_guard_lower parent found.(rq_view) found.(rq_position) found.(rq_typed) nonproof supported).
 pose (answer := match otherwise query.(problem_context) query.(problem_left) query.(problem_right) query.(problem_type)
   query.(problem_sort) query.(problem_left_typed) query.(problem_right_typed) query.(problem_type_sorted) with
 | Some known => known | None => retained_value_decision query eq_refl (later child lower) end).
 pose (guards := cached_guard_attempt query answer otherwise).
 destruct (guarded_head_search_using guards parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) parent.(request_origin).(origin_type) parent.(request_origin).(origin_right_typed))
   as [step|]; [exact (Some (inl step))|exact (Some (inr guards))].
Defined.
Definition origin_value_body (finish : typed_view_attempt -> typed_view_comparator) parent
    (recurse : forall child, origin_forest_lt child parent -> origin_forest_supported child ->
      typed_view_attempt -> retained_view_result child.(origin_request))
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (supported : origin_forest_supported parent) (guards : typed_view_attempt) :
  view_problem_result parent.(origin_request).
Proof.
 pose (later := fun retained_guards child lower => recurse child lower (origin_forest_child_supported child parent lower) retained_guards).
 destruct (eq_dec parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)) as [same|different].
 - exact (ConvSuccess (reflexivity_conversion parent.(origin_request).(problem_left_typed) same)).
 - destruct (Sort.is_sprop parent.(origin_request).(problem_sort)) eqn:nonproof.
   + apply ConvSuccess. pose proof parent.(origin_request).(problem_left_typed) as [ht].
     pose proof parent.(origin_request).(problem_right_typed) as [hu].
     pose proof parent.(origin_request).(problem_type_sorted) as [hs]. apply sq.
     apply cumul_PI; try assumption. exists parent.(origin_request).(problem_sort).
     exact (hs, box (sprop_relevance _ nonproof)).
   + destruct (bilateral_ordinary_head_step _
       parent.(origin_request).(problem_left_typed)) as [[u [step judgement]]|].
     { exact (compare_origin_left_step parent (later guards) value nonproof supported u step judgement). }
     destruct (bilateral_ordinary_head_step _
       parent.(request_origin).(origin_right_typed)) as [[u [step judgement]]|].
     { exact (compare_origin_right_step parent (later guards) value nonproof supported u step judgement). }
     pose (finish_heads := fun retained_guards =>
       match try_head_shapes _ _ _ _ _ parent.(origin_request).(problem_left_typed)
           parent.(origin_request).(problem_right_typed) parent.(origin_request).(problem_type_sorted) with
       | Some answer => answer
       | None => match try_origin_products parent value nonproof supported (later retained_guards) with
         | Some answer => answer
         | None => match try_origin_value_application retained_guards parent value nonproof supported (later retained_guards) with
           | Some answer => answer
           | None => finish retained_guards _ _ _ _ _ parent.(origin_request).(problem_left_typed)
               parent.(origin_request).(problem_right_typed) parent.(origin_request).(problem_type_sorted)
           end
         end
       end).
     destruct (inspect_origin_left_guard guards parent (later guards) supported nonproof) as [[step|left_guards]|].
     * destruct step as [u [step judgement]].
       exact (compare_origin_left_step parent (later guards) value nonproof supported u step judgement).
     * destruct (inspect_origin_right_guard left_guards parent (later left_guards) supported nonproof)
         as [[[u [step judgement]]|both_guards]|].
       -- exact (compare_origin_right_step parent (later left_guards) value nonproof supported u step judgement).
       -- exact (finish_heads both_guards).
       -- exact (finish_heads left_guards).
     * destruct (inspect_origin_right_guard guards parent (later guards) supported nonproof)
         as [[[u [step judgement]]|right_guards]|].
       -- exact (compare_origin_right_step parent (later guards) value nonproof supported u step judgement).
       -- exact (finish_heads right_guards).
       -- exact (finish_heads guards).
Defined.
Definition origin_problems_body (finish : typed_view_attempt -> typed_view_comparator) parent
    (recurse : forall child, origin_forest_lt child parent -> origin_forest_supported child ->
      typed_view_attempt -> retained_view_result child.(origin_request))
    (supported : origin_forest_supported parent) (guards : typed_view_attempt) :
  retained_view_result parent.(origin_request).
Proof.
 destruct parent.(origin_request).(problem_kind) eqn:kind.
 - exact (RetainedDecision (origin_value_body finish parent recurse kind supported guards)).
 - destruct (eq_dec parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)) as [same|different].
   + exact (RetainedDecision (ConvSuccess (reflexivity_conversion parent.(origin_request).(problem_left_typed) same))).
   + destruct (neutral_heads_eqb parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)) eqn:heads.
     2: { refine (RetainedHeadMismatch kind
       (shape_rejection_error parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)) _).
       intros [agreement]. pose proof (declarative_neutral_heads_agree agreement) as same.
       rewrite heads in same. discriminate same. }
     destruct (try_origin_neutral_application parent kind supported
       (fun child lower => recurse child lower (origin_forest_child_supported child parent lower) guards))
       as [answer|]; [exact answer|].
     exact (RetainedDecision (finish guards _ _ _ _ _ parent.(origin_request).(problem_left_typed)
       parent.(origin_request).(problem_right_typed) parent.(origin_request).(problem_type_sorted))).
Defined.
Definition solve_origin_problems_using (finish : typed_view_attempt -> typed_view_comparator) :=
 @Fix _ origin_forest_lt (Acc_intro_generator 1000 origin_forest_well_founded)
   (fun p => origin_forest_supported p -> typed_view_attempt -> retained_view_result p.(origin_request))
   (origin_problems_body finish).

Definition isconv_view_origins_using (complete : typed_view_comparator) : typed_view_comparator :=
  fun Γ t u A s ht hu hAs =>
    let p := {| problem_context := Γ; problem_left := t; problem_right := u;
      problem_type := A; problem_sort := s; problem_kind := CompareValue;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
    let request := {| origin_request := p; request_origin := view_problem_own_origin p |} in
    retained_value_decision p eq_refl
      (solve_origin_problems_using (fun guards => isconv_view_bilateral_with_guards_using complete guards)
        request (origin_forest_supported_value request eq_refl) (fun _ _ _ _ _ _ _ _ => None)).

(** Component recursion uses retained certificate premises. Head reduction has
    its own accessibility proof, so neither beta nor zeta needs to decrease
    the size of the syntax. The right term is reduced independently and is
    never used to bound component recursion. *)
Definition try_retained_prefix_comparator Γ (parent : view_problem)
    (supported : view_problem_supported parent)
    (later : forall q, view_problem_retained_lt q parent -> option (retained_view_result q)) :
    attempt_supported_prefix_comparator Γ (retained_telescope_support Γ parent).
Proof.
  intros na a a' B sd args tel covered ha hb hB.
  pose (q := {| problem_context := Γ; problem_left := a; problem_right := a';
    problem_type := B; problem_kind := CompareValue; problem_sort := sd;
    problem_left_typed := ha; problem_right_typed := hb; problem_type_sorted := hB |}).
  exact (option_map (retained_value_decision q eq_refl)
    (later q (retained_args_head parent Γ na sd B a args tel covered supported q eq_refl))).
Defined.

Definition try_compare_retained_value_telescope Γ (parent : view_problem)
    (supported : view_problem_supported parent)
    (later : forall q, q.(problem_kind) = CompareValue ->
      view_problem_retained_lt q parent -> option (view_problem_result q))
    (tel : context) (args args' : list term)
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
    (covered : retained_args_covered parent Γ args tel) :
    option (conversion_result (∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥)).
Proof.
  refine (try_supported_telescope_result Γ (retained_telescope_support Γ parent)
    _ tel args args' hwf hleft hright covered).
  intros na a a' B sd rest tail cover ha hb hB.
  pose (q := {| problem_context := Γ; problem_left := a; problem_right := a';
    problem_type := B; problem_kind := CompareValue; problem_sort := sd;
    problem_left_typed := ha; problem_right_typed := hb; problem_type_sorted := hB |}).
  exact (later q eq_refl (retained_args_head parent Γ na sd B a rest tail cover supported q eq_refl)).
Defined.

Section TryFixpointDefinitions.
Context (Γ : context).

Definition try_supported_definition_type_comparator (support : definition_walk_support) : Type :=
  forall (d d' : def sort term) (ds : mfixpoint), support.(definitions_covered) (d :: ds) ->
    ∥ typing Σ Γ d.(dtype) (tSort d.(dsort)) ∥ ->
    ∥ typing Σ Γ d'.(dtype) (tSort d.(dsort)) ∥ ->
    ∥ typing Σ Γ (tSort d.(dsort)) (tSort (Sort.super d.(dsort))) ∥ ->
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)) ∥)).

Fixpoint try_isconv_def_types_result (support : definition_walk_support)
    (compare : try_supported_definition_type_comparator support)
    (ds ds' : mfixpoint) (covered : support.(definitions_covered) ds)
    (frames : recursive_frames_agree ds ds' = true)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    {struct ds} :
    option ((∥ definition_type_relation Γ ds ds' ∥
    + (conversion_error * (∥ All2 (fun d d' =>
        cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
        ds ds' ∥ -> False)))).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (Some (inl (sq All2_nil))).
  - discriminate frames.
  - discriminate frames.
  - pose proof (ehead := recursive_frames_head frames).
    pose proof (etail := recursive_frames_tail frames).
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (htype' := def_type_typing (head_squash htypes').1).
    destruct (compare d d' ds covered htype (def_type_moved wfΣ ehead htype htype')
      (def_sort_typing wfΣ htype)) as [attempt_component_0|]; [|exact None].
    destruct attempt_component_0
      as [conv|e no];
      [|exact (Some (inr (e, fun block => no (all2_head_squash block).1)))].
    destruct (try_isconv_def_types_result support compare ds ds'
      (support.(definitions_tail) d ds covered) etail (head_squash htypes).2
      (head_squash htypes').2) as [attempt_component_1|]; [|exact None].
    destruct attempt_component_1 as [rest|[etail' no]];
      [|exact (Some (inr (etail', fun block => no (all2_head_squash block).2)))].
    refine (Some (inl _)).
    destruct (def_type_relation ehead conv (def_type_moved wfΣ ehead htype htype')) as [c].
    destruct rest as [r].
    exact (sq (All2_cons c r)).
Defined.

End TryFixpointDefinitions.

Section TryFixpointBodies.
Context (Γ : context) (mfix mfix' : mfixpoint)
  (ccfix : ∥ cumul_ctx Σ (Γ ,,, fix_context mfix)
    (Γ ,,, fix_context mfix') ∥)
  (hwfix : ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥)
  (elen : #|fix_context mfix'| = #|fix_context mfix|).


Definition try_supported_definition_body_comparator (support : definition_walk_support) : Type :=
  forall (d d' : def sort term) (ds : mfixpoint), support.(definitions_covered) (d :: ds) ->
    ∥ typing Σ (Γ ,,, fix_context mfix) d.(dbody) (lift0 #|fix_context mfix| d.(dtype)) ∥ ->
    ∥ typing Σ (Γ ,,, fix_context mfix) d'.(dbody) (lift0 #|fix_context mfix| d.(dtype)) ∥ ->
    ∥ typing Σ (Γ ,,, fix_context mfix) (lift0 #|fix_context mfix| d.(dtype)) (tSort d.(dsort)) ∥ ->
    option (conversion_result (∥ cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv d.(dbody) d'.(dbody)
      (lift0 #|fix_context mfix| d.(dtype)) ∥)).

Fixpoint try_isconv_def_bodies_result (support : definition_walk_support)
    (compare : try_supported_definition_body_comparator support)
    (ds ds' : mfixpoint)
    (covered : support.(definitions_covered) ds)
    (frames : recursive_frames_agree ds ds' = true)
    (relation : ∥ definition_type_relation Γ ds ds' ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix) Γ) ds ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix') Γ) ds' ∥)
    {struct ds} :
    option ((∥ definition_body_relation Γ mfix ds ds' ∥
    + (conversion_error * (∥ All2 (fun d d' =>
        cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv d.(dbody) d'.(dbody)
          (lift0 #|fix_context mfix| d.(dtype))) ds ds' ∥ -> False)))).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (Some (inl (sq All2_nil))).
  - discriminate frames.
  - discriminate frames.
  - pose proof (ehead := recursive_frames_head frames).
    pose proof (etail := recursive_frames_tail frames).
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (hbody := def_body_typing (head_squash hbodies).1).
    pose proof (types := map_squash (fun x => x.1)
      (all2_head_squash relation).1).
    destruct (compare d d' ds covered hbody
      (def_body_moved wfΣ ehead ccfix hwfix elen htype hbody types
        (def_body_typing (head_squash hbodies').1))
      (def_lifted_sorting wfΣ hbody htype)) as [attempt_component_0|]; [|exact None].
    destruct attempt_component_0 as [conv|e no];
      [|exact (Some (inr (e, fun block => no (all2_head_squash block).1)))].
    destruct (try_isconv_def_bodies_result support compare ds ds'
      (support.(definitions_tail) d ds covered) etail
      (all2_head_squash relation).2 (head_squash htypes).2
      (head_squash hbodies).2 (head_squash hbodies').2) as [attempt_component_1|]; [|exact None].
    destruct attempt_component_1 as [rest|[etail' no]];
      [|exact (Some (inr (etail', fun block => no (all2_head_squash block).2)))].
    refine (Some (inl _)).
    destruct (def_comparison_types ehead types conv) as [c].
    destruct rest as [r].
    exact (sq (All2_cons c r)).
Defined.

End TryFixpointBodies.

Definition try_compare_recursive_definitions Γ mfix mfix' support
    (compare_types : try_supported_definition_type_comparator Γ support)
    (compare_bodies : try_supported_definition_body_comparator Γ mfix support)
    (covered : support.(definitions_covered) mfix)
    (frames : recursive_frames_agree mfix mfix' = true)
    (hwfix : ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ∥) :
    option (((∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_sort Σ Conv) Γ mfix mfix' ∥) +
    (conversion_error * (∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_sort Σ Conv) Γ mfix mfix' ∥ -> False)))).
Proof.
  destruct (try_isconv_def_types_result Γ support compare_types mfix mfix' covered frames htypes htypes') as [attempt_component_0|]; [|exact None].
    destruct attempt_component_0
    as [relation|[e no]].
  2: exact (Some (inr (e, fun block => no (map_squash
       (fun r => All2_impl r (fun d d' c => c.1)) block)))).
  destruct (try_isconv_def_bodies_result Γ mfix mfix'
    (fix_contexts_conv wfΣ hwfix relation) hwfix (recursive_frames_length frames)
    support compare_bodies mfix mfix' covered frames relation htypes hbodies hbodies') as [attempt_component_1|]; [|exact None].
    destruct attempt_component_1
    as [defs|[e no]].
  - exact (Some (inl defs)).
  - exact (Some (inr (e, fun block => no (map_squash
      (fun r => All2_impl r (fun d d' c => c.2.1)) block)))).
Defined.

Definition try_supported_branch_comparator Γ ci md id p (support : branch_walk_support) : Type :=
  forall k cd ctors br brs br',
    support.(branch_walk_covered) k (cd :: ctors) (br :: brs) ->
    let cbty := case_branch_type ci.(ci_ind) md id p br
      (PCUICNormalSyntax.case_predicate_term ci md id p) k cd in
    ∥ typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 ∥ ->
    ∥ typing Σ (Γ ,,, cbty.1) br'.(bbody) cbty.2 ∥ ->
    ∥ typing Σ (Γ ,,, cbty.1) cbty.2 (tSort p.(psort)) ∥ ->
    option (conversion_result (∥ cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv br.(bbody) br'.(bbody) cbty.2 ∥)).

Section TryCaseBranches.
Context (Γ : context) (ci : case_info) (md : mutual_inductive_body)
  (id : one_inductive_body) (p p' : predicate term)
  (eframe : pred_frame p' = pred_frame p)
  (cache : ∥ eq_context_upto_names p.(pcontext)
    (ind_predicate_context ci.(ci_ind) md id) ∥)
  (hL : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p.(preturn) (tSort p.(psort)) ∥)
  (hR : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p'.(preturn) (tSort p.(psort)) ∥)
  (returns : ∥ cumulSpec0 typing Σ
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
    p.(preturn) p'.(preturn) (tSort p.(psort)) ∥).


Fixpoint try_isconv_supported_branches (support : branch_walk_support)
    (compare : try_supported_branch_comparator Γ ci md id p support) (n : nat)
    (ctors : list constructor_body) (brs brs' : list (branch term))
    (econtexts : map bcontext brs' = map bcontext brs)
    (hleft : ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) n ctors brs ∥)
    (hright : ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p')) n ctors brs' ∥)
    (covered : support.(branch_walk_covered) n ctors brs)
    {struct brs} :
    option (conversion_result (∥ ∑ typs, All3 (cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥)).
Proof.
  destruct brs as [|br brs]; destruct brs' as [|br' brs'].
  - exact (Some (ConvSuccess (sq (existT _ [] All3_nil)))).
  - discriminate econtexts.
  - discriminate econtexts.
  - destruct ctors as [|cdecl ctors].
    { exfalso. destruct hleft as [hleft]. depelim hleft. }
    pose proof (ehead := f_equal
      (fun l => match l with [] => br.(bcontext) | x :: _ => x end) econtexts).
    pose proof (etail := f_equal
      (fun l => match l with [] => @nil _ | _ :: r => r end) econtexts).
    cbn in ehead, etail.
    pose proof (hdecl := map_squash fst (all2i_head_squash hleft).1).
    pose proof (hjudge := map_squash snd (all2i_head_squash hleft).1).
    pose proof (hbody := (branch_body_typing hjudge).1).
    pose proof (hsort := (branch_body_typing hjudge).2.1).
    pose proof (hcontext := (branch_body_typing hjudge).2.2).
    destruct (compare n cdecl ctors br brs br' covered hbody
      (branch_body_moved_frame wfΣ eframe ehead hdecl cache hL hR returns
        hcontext (branch_context_wf hjudge) hsort
        (branch_body_typing (all2i_head_squash hright).1).1)
      hsort) as [attempt_component_0|]; [|exact None].
    destruct attempt_component_0 as [bodies|e no].
    2: { refine (Some (ConvError e _)). intro converted.
      destruct (branch_comparisons_cons_inverse converted).1 as [[ty head]].
      exact (no (branch_body_conversion_inverse wfΣ hjudge (sq head))). }
    destruct (try_isconv_supported_branches support compare (S n) ctors brs brs' etail
      (all2i_head_squash hleft).2 (all2i_head_squash hright).2
      (support.(branch_walk_tail) n cdecl ctors br brs covered)) as [attempt_component_1|]; [|exact None].
    destruct attempt_component_1 as [rest|e no];
      [|exact (Some (ConvError e (fun converted =>
          no (branch_comparisons_cons_inverse converted).2)))].
    refine (Some (ConvSuccess _)).
    destruct (branch_comparison wfΣ ehead bodies hcontext) as [c].
    destruct rest as [[typs r]].
    exact (sq (existT _ (_ :: typs) (All3_cons c r))).
Defined.

End TryCaseBranches.

Section TryCaseBranchesParams.
Context (Γ : context) (ci : case_info) (md : mutual_inductive_body)
  (id : one_inductive_body) (p p' : predicate term) (c c' : term)
  (brs0 brs0' : list (branch term)) (A : term)
  (einst : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)) (esorts : compare_sort Σ Conv p.(psort) p'.(psort))
  (ht : ∥ typing Σ Γ (tCase ci p c brs0) A ∥)
  (hu : ∥ typing Σ Γ (tCase ci p' c' brs0') A ∥)
  (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))) ∥)
  (returns : ∥ cumulSpec0 typing Σ
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
      p.(preturn) p'.(preturn) (tSort p.(psort)) ∥).


Fixpoint try_isconv_supported_branches_params (support : branch_walk_support)
    (compare : try_supported_branch_comparator Γ ci md id p support) (n : nat)
    (ctors : list constructor_body) (brs brs' : list (branch term))
    (econtexts : #|brs'| = #|brs|)
    (hleft : ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p))
        n ctors brs ∥)
    (hright : ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p'))
        n ctors brs' ∥)
    (covered : support.(branch_walk_covered) n ctors brs)
    {struct brs} :
    option (conversion_result (∥ ∑ typs, All3 (cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥)).
Proof.
  destruct brs as [|br brs]; destruct brs' as [|br' brs'].
  - exact (Some (ConvSuccess (sq (existT _ [] All3_nil)))).
  - discriminate econtexts.
  - discriminate econtexts.
  - destruct ctors as [|cdecl ctors].
    { exfalso. destruct hleft as [hleft]. depelim hleft. }
    pose proof (etail := f_equal Nat.pred econtexts).
    cbn in etail.
    pose proof (hdecl := map_squash fst (all2i_head_squash hleft).1).
    pose proof (hjudge := map_squash snd (all2i_head_squash hleft).1).
    pose proof (hbody := (branch_body_typing hjudge).1).
    pose proof (hsort := (branch_body_typing hjudge).2.1).
    pose proof (hcontext := (branch_body_typing hjudge).2.2).
    destruct (compare n cdecl ctors br brs br' covered hbody
      (branch_body_moved_dep wfΣ hInj hHeads hNorm einst esorts hdecl ht hu indices returns
        hjudge (all2i_head_squash hright).1
        (branch_body_typing (all2i_head_squash hright).1).1)
      hsort) as [attempt_component_0|]; [|exact None].
    destruct attempt_component_0 as [bodies|e no].
    2: { refine (Some (ConvError e _)). intro converted.
      destruct (branch_comparisons_cons_inverse converted).1 as [[ty head]].
      exact (no (branch_body_conversion_inverse wfΣ hjudge (sq head))). }
    destruct (try_isconv_supported_branches_params support compare (S n) ctors brs brs' etail
      (all2i_head_squash hleft).2 (all2i_head_squash hright).2
      (support.(branch_walk_tail) n cdecl ctors br brs covered)) as [attempt_component_1|]; [|exact None].
    destruct attempt_component_1 as [rest|e no];
      [|exact (Some (ConvError e (fun converted =>
          no (branch_comparisons_cons_inverse converted).2)))].
    refine (Some (ConvSuccess _)).
    destruct (branch_comparison_alpha bodies hcontext
      (branch_body_typing (all2i_head_squash hright).1).2.2) as [cmp].
    destruct rest as [[typs r]].
    exact (sq (existT _ (_ :: typs) (All3_cons cmp r))).
Defined.

End TryCaseBranchesParams.

Definition try_recursive_domain_comparator Γ args : Type :=
  forall a b, List.In a args ->
    ∥ typing Σ Γ a.(aa_dom) (tSort a.(aa_sdom)) ∥ ->
    ∥ typing Σ Γ b (tSort a.(aa_sdom)) ∥ ->
    ∥ typing Σ Γ (tSort a.(aa_sdom)) (tSort (Sort.super a.(aa_sdom))) ∥ ->
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv a.(aa_dom) b (tSort a.(aa_sdom)) ∥)).

Definition try_recursive_codomain_comparator Γ args : Type :=
  forall a b, List.In a args ->
    ∥ typing Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom)) a.(aa_cod) (tSort a.(aa_scod)) ∥ ->
    ∥ typing Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom)) b (tSort a.(aa_scod)) ∥ ->
    ∥ typing Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
      (tSort a.(aa_scod)) (tSort (Sort.super a.(aa_scod))) ∥ ->
    option (conversion_result (∥ cumulSpec0 typing Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
      Conv a.(aa_cod) b (tSort a.(aa_scod)) ∥)).

Definition try_recursive_argument_comparator Γ args : Type :=
  forall a b, List.In a args ->
    ∥ typing Σ Γ a.(aa_arg) a.(aa_dom) ∥ -> ∥ typing Σ Γ b a.(aa_dom) ∥ ->
    ∥ typing Σ Γ a.(aa_dom) (tSort a.(aa_sdom)) ∥ ->
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv a.(aa_arg) b a.(aa_dom) ∥)).

(** Recursive application prefixes are traversed structurally. Their annotated
    components use the retained spine premises; the bare head uses its retained
    block walk. No normalization of a prefix is requested. *)

Fixpoint try_compare_recursive_spine Γ args
    (compareD : try_recursive_domain_comparator Γ args)
    (compareC : try_recursive_codomain_comparator Γ args)
    (compareA : try_recursive_argument_comparator Γ args) (block : forall t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
      ∥ typing Σ Γ A (tSort s) ∥ -> option (recursive_comparison_result Γ t u A))
    (t u A : term) s (included : forall a, List.In a (arguments t) -> List.In a args)
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) {struct t} :
    option (recursive_comparison_result Γ t u A).
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (Some (inl (reflexivity_conversion ht same))).
  - destruct t.
    all: tryif lazymatch type of ht with
      | ∥ typing _ _ (tApp _ _ _ _ _ _ _) _ ∥ => idtac
      | ∥ typing _ _ (tFix _ _) _ ∥ => idtac
      | ∥ typing _ _ (tCoFix _ _) _ ∥ => idtac
      | _ => fail end then idtac else exact None.
    + destruct u.
      all: tryif lazymatch type of hu with
        | ∥ typing _ _ (tApp _ _ _ _ _ _ _) _ ∥ => idtac
        | _ => fail end then idtac else exact None.
      pose (annot := mk_app_annot na sA sB t1 t2 t4).
      assert (member : List.In annot args).
      { apply included. rewrite arguments_tapp. apply in_or_app. right. now left. }
      assert (prefix : forall a, List.In a (arguments t3) -> List.In a args).
      { intros a member'. apply included. rewrite arguments_tapp. apply in_or_app. now left. }
      destruct (binder_sorts_agree na sA sB na0 sA0 sB0)
        as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|] eqn:annotations.
      2: { destruct (app_annotations_compatible na sA sB na0 sA0 sB0) eqn:compatible;
        [exact None|].
        exact (Some (inr (shape_rejection_error
        (tApp na sA sB t1 t2 t3 t4) (tApp na0 sA0 sB0 u1 u2 u3 u4),
        application_annotations_refuted ht hu compatible))). }
      destruct (compareD annot u1 member
        (app_domain wfΣ ht) (app_right_domain wfΣ hu sortsA wsA)
        (sort_of_sort_typing (typing_context ht) wsA)) as [attempt_component_0|]; [|exact None].
    destruct attempt_component_0 as [domains|e no];
        [|exact (Some (inr (e, fun agree => no (recursive_application_domains (app_domain wfΣ ht) (app_right_domain wfΣ hu sortsA wsA) agree))))].
      destruct (compareC annot u2 member
        (app_codomain wfΣ ht)
        (app_right_codomain wfΣ hu (app_binder wfΣ ht) annots sortsA sortsB wsB domains)
        (sort_of_sort_typing (typing_context (app_codomain wfΣ ht)) wsB)) as [attempt_component_1|]; [|exact None].
    destruct attempt_component_1
        as [codomains|e no];
        [|exact (Some (inr (e, fun agree => no (recursive_application_codomains (app_codomain wfΣ ht) (app_right_codomain wfΣ hu (app_binder wfΣ ht) annots sortsA sortsB wsB domains) agree))))].
      destruct (try_compare_recursive_spine Γ args compareD compareC compareA block t3 u3 (tProd na sA sB t1 t2)
        (Sort.sort_of_product sA sB) prefix
        (app_head wfΣ ht)
        (app_right_head wfΣ hu (app_binder wfΣ ht) (app_codomain wfΣ ht)
          annots sortsA wsA' sortsB wsB' domains codomains)
        (app_product_sorting wfΣ ht)) as [[heads|[e no]]|];
        [|exact (Some (inr (e, fun agree => no (fst (snd (recursive_application_components agree))))))
         |exact None].
      destruct (compareA annot u4 member (app_argument wfΣ ht)
        (app_right_argument wfΣ hu (app_domain wfΣ ht) domains)
        (app_domain wfΣ ht)) as [attempt_component_2|]; [|exact None].
    destruct attempt_component_2 as [arguments|e no];
        [|exact (Some (inr (e, fun agree => no (snd (snd (recursive_application_components agree))))))].
      exact (Some (inl (app_conversion wfΣ ht annots sortsA wsA' sortsB wsB'
        domains codomains heads arguments))).
    + (* the bare head: its refutation is a refutation of the pair *)
      exact (block (tFix mfix idx) u A s ht hu hAs).
    + exact (block (tCoFix mfix idx) u A s ht hu hAs).
Defined.

Definition try_retained_value_branch_compare parent Γ ci md id pred
    (later : forall q, q.(problem_kind) = CompareValue ->
      view_problem_retained_lt q parent -> option (view_problem_result q))
    (supported : view_problem_supported parent) :
    try_supported_branch_comparator Γ ci md id pred (retained_branch_support parent Γ ci md id pred).
Proof.
  intros k cd ctors br brs br' covered. cbv zeta. intros hl hr hAs.
  pose (cbty := case_branch_type ci.(ci_ind) md id pred br
    (PCUICNormalSyntax.case_predicate_term ci md id pred) k cd).
  pose (q := {| problem_context := Γ ,,, cbty.1; problem_left := br.(bbody);
    problem_right := br'.(bbody); problem_type := cbty.2; problem_sort := pred.(psort);
    problem_kind := CompareValue; problem_left_typed := hl;
    problem_right_typed := hr; problem_type_sorted := hAs |}).
  exact (later q eq_refl (retained_branch_lower parent Γ ci md id pred k (cd :: ctors) (br :: brs)
    supported covered q (retained_branch_here Γ ci md id pred k cd ctors br brs q eq_refl))).
Defined.

(** Neutral agreement relates definitions' and predicates' sorts by relevance
    only (TO_REVIEW note 37), so the metadata filter checks no more. *)
Fixpoint recursive_frames_relevant (ds ds' : mfixpoint) : bool :=
  match ds, ds' with
  | [], [] => true
  | d :: ds, d' :: ds' =>
      eqb d.(rarg) d'.(rarg) &&
      eqb d.(dname).(binder_relevance) d'.(dname).(binder_relevance) &&
      eqb (relevance_of_sort d.(dsort)) (relevance_of_sort d'.(dsort)) &&
      recursive_frames_relevant ds ds'
  | _, _ => false
  end.

Lemma recursive_frames_conversion Γ ds ds'
    (related : chain_mfixpoint Σ Γ ds ds') : recursive_frames_relevant ds ds' = true.
Proof.
  unfold chain_mfixpoint in related.
  set (fixc := fix_context ds) in related. clearbody fixc.
  induction related as [|x y xs ys parts rest IHrelated];
    cbn [recursive_frames_relevant]; [reflexivity|].
  destruct parts as [types [bodies [[rarg] [[annot] [sorts]]]]].
  unfold eq_binder_annot in annot.
  rewrite IHrelated, !andb_true_r, !andb_true_iff.
  repeat split; lazymatch goal with
  | |- (?a == ?b) = true => destruct (eqb_spec a b) as [|n]; [reflexivity|exfalso; apply n]
  | |- is_true (?a == ?b) => destruct (eqb_spec a b) as [|n]; [reflexivity|exfalso; apply n]
  end; first [exact rarg|exact annot|exact sorts|match goal with |- ?g => fail 100 g end].
Qed.

Definition neutral_metadata_agree (t u : term) : bool :=
  match t, u with
  | tConst _ v, tConst _ v' => normal_form_eqb Σ (normal_instance v) (normal_instance v')
  | tCase _ p _ _, tCase _ p' _ _ =>
      normal_form_eqb Σ (normal_instance p.(puinst)) (normal_instance p'.(puinst)) &&
      eqb (relevance_of_sort p.(psort)) (relevance_of_sort p'.(psort))
  | tProj _ v _ s _, tProj _ v' _ s' _ =>
      normal_form_eqb Σ (normal_instance v) (normal_instance v') && normal_sort_eqb Σ s s'
  | tFix ds idx, tFix ds' idx' | tCoFix ds idx, tCoFix ds' idx' =>
      eqb idx idx' && recursive_frames_relevant ds ds'
  | _, _ => true
  end.
Lemma neutral_metadata_conversion Γ t u (related : declarative_neutral_agree Σ Γ t u) :
  neutral_metadata_agree t u = true.
Proof.
  destruct related; cbn [neutral_metadata_agree]; try reflexivity.
  - now apply normal_instance_eqb_spec.
  - apply andb_true_iff. split.
    + apply normal_instance_eqb_spec.
      match goal with h : chain_predicate _ _ _ _ _ |- _ => exact (unbox h.2.1) end.
    + match goal with h : relevance_of_sort _ = relevance_of_sort _ |- _ => rewrite h end.
      apply eqb_refl.
  - apply andb_true_iff. split; [now apply normal_instance_eqb_spec|now apply normal_sort_eqb_spec].
  - rewrite eqb_refl. cbn. eapply recursive_frames_conversion; eassumption.
  - rewrite eqb_refl. cbn. eapply recursive_frames_conversion; eassumption.
Qed.

Definition reject_neutral_metadata Γ t u :
    option (conversion_error * (∥ declarative_neutral_agree Σ Γ t u ∥ -> False)).
Proof.
  destruct (neutral_metadata_agree t u) eqn:checked; [exact None|].
  refine (Some (shape_rejection_error t u, _)).
  intros [related]. pose proof (neutral_metadata_conversion Γ t u related) as agrees.
  rewrite checked in agrees. discriminate agrees.
Defined.

Definition try_compare_recursive_block parent
    (later : forall q, q.(problem_kind) = CompareValue ->
      view_problem_retained_lt q parent -> option (view_problem_result q))
    (supported : view_problem_supported parent) Γ ds args
    (covered : recursive_walks_covered parent Γ ds args) :
    forall t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
      ∥ typing Σ Γ A (tSort s) ∥ -> option (recursive_comparison_result Γ t u A).
Proof.
  intros t u A s ht hu hAs.
  destruct (reject_neutral_metadata Γ t u) as [[error no]|];
    [exact (Some (inr (error, no)))|].
  pose (fallback := @None (recursive_comparison_result Γ t u A)).
  destruct (congruence_view Γ A t u) as
    [v_same|v_irrel
    |v_p v_inst v_pars v_ps v_ind v_inst' v_args v_arg v_left_eq v_family v_selected v_instances
    |v_p v_inst v_pars v_ps v_ind v_inst' v_args v_arg v_right_eq v_family v_selected v_instances
    |v_sl v_sr v_left_eq v_right_eq
    |v_na v_sA v_sB v_dom v_cod v_type_eq
    |v_na v_sA v_sB v_dom v_cod v_f v_a v_na' v_sA' v_sB' v_dom' v_cod' v_f' v_a'
     v_left_eq v_right_eq v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    |v_na v_sA v_sB v_dom v_cod v_na' v_sA' v_sB' v_dom' v_cod'
     v_left_eq v_right_eq v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    |v_ind v_inst v_args v_md v_id v_cd v_type_eq v_declared v_record
    |v_ind v_inst v_args v_ind' v_inst' v_args' v_md v_id v_left_eq v_right_eq v_family v_declared
     v_instances
    |v_ind v_k v_inst v_args v_ind' v_k' v_inst' v_args' v_md v_id v_cd v_left_eq v_right_eq v_family v_index
     v_declared v_instances
    |v_na v_sB v_b v_B v_x v_T v_na' v_sB' v_b' v_B' v_x' v_T' v_left_eq v_right_eq v_ename v_esort v_ebody
     v_ecodom
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_eframe v_ebranches
     v_declared
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_einst v_esorts v_ebrs
     v_declared
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_einst v_esorts
     v_ebranches v_declared
    |v_pj v_inst v_pars v_ps v_c v_pj' v_inst' v_pars' v_ps' v_c' v_md v_id v_cd v_pd v_left_eq v_right_eq
     v_family v_einst v_declared v_sorts v_ws'
    |v_knc v_inst v_knc' v_inst' v_decl v_left_eq v_right_eq v_family v_declared v_instances
    |v_mfix v_idx v_mfix' v_idx' v_left_eq v_right_eq v_eidx v_frames
    |v_mfix v_idx v_mfix' v_idx' v_left_eq v_right_eq v_eidx v_frames|].
  all: tryif lazymatch goal with
    | _ : ?l = tFix _ _, _ : ?r = tFix _ _ |- _ => idtac
    | _ : ?l = tCoFix _ _, _ : ?r = tCoFix _ _ |- _ => idtac
    | _ => fail end then idtac else exact fallback.
  - (* congruence: the two blocks' declared TYPES, then their bodies *)
    subst t u.
      destruct (eqb (tFix v_mfix 0) (tFix ds 0)) eqn:equal_block; [|exact fallback].
      assert (same : v_mfix = ds).
      { pose proof (eqb_eq _ _ equal_block) as same_head. noconf same_head. reflexivity. }
      assert (defs_covered : retained_mfix_covered parent Γ (fix_context v_mfix) v_mfix).
      { intros certificate represented. rewrite same. exact (proj1 (covered certificate represented)). }
      destruct (try_compare_recursive_definitions Γ v_mfix v_mfix'
        (retained_definition_support Γ (fix_context v_mfix) parent)
        (fun d d' rest hcover htype htype' hsort =>
          let q := {| problem_context := Γ; problem_left := d.(dtype); problem_right := d'.(dtype);
            problem_type := tSort d.(dsort); problem_sort := Sort.super d.(dsort); problem_kind := CompareValue;
            problem_left_typed := htype; problem_right_typed := htype'; problem_type_sorted := hsort |} in later q eq_refl
            (retained_mfix_type_lower parent Γ (fix_context v_mfix) d rest q supported hcover eq_refl))
        (fun d d' rest hcover hbody hbody' hsort =>
          let q := {| problem_context := Γ ,,, fix_context v_mfix;
            problem_left := d.(dbody); problem_right := d'.(dbody);
            problem_type := lift0 #|fix_context v_mfix| d.(dtype); problem_sort := d.(dsort);
            problem_kind := CompareValue;
            problem_left_typed := hbody; problem_right_typed := hbody'; problem_type_sorted := hsort |} in later q eq_refl
            (retained_mfix_body_lower parent Γ (fix_context v_mfix) d rest q supported hcover eq_refl))
        defs_covered v_frames (fix_block_context_wf wfΣ ht)
        (map_squash fst (fix_block_data wfΣ ht))
        (map_squash fst (fix_block_data_at wfΣ v_eidx hu))
        (map_squash snd (fix_block_data wfΣ ht))
        (map_squash snd (fix_block_data_at wfΣ v_eidx hu))) as [attempt_component_0|]; [|exact None].
    destruct attempt_component_0 as [defs|[e no]].
      + exact (Some (inl (fix_conversion wfΣ v_eidx ht hu defs))).
      + exact (Some (inr (e, fun agreement => no (recursive_fix_agreement v_eidx v_frames (map_squash fst (fix_block_data wfΣ ht)) (map_squash fst (fix_block_data_at wfΣ v_eidx hu)) agreement)))).
  - (* congruence: the same for a cofixpoint block *)
    subst t u.
      destruct (eqb (tFix v_mfix 0) (tFix ds 0)) eqn:equal_block; [|exact fallback].
      assert (same : v_mfix = ds).
      { pose proof (eqb_eq _ _ equal_block) as same_head. noconf same_head. reflexivity. }
      assert (defs_covered : retained_mfix_covered parent Γ (fix_context v_mfix) v_mfix).
      { intros certificate represented. rewrite same. exact (proj1 (covered certificate represented)). }
      destruct (try_compare_recursive_definitions Γ v_mfix v_mfix'
        (retained_definition_support Γ (fix_context v_mfix) parent)
        (fun d d' rest hcover htype htype' hsort =>
          let q := {| problem_context := Γ; problem_left := d.(dtype); problem_right := d'.(dtype);
            problem_type := tSort d.(dsort); problem_sort := Sort.super d.(dsort); problem_kind := CompareValue;
            problem_left_typed := htype; problem_right_typed := htype'; problem_type_sorted := hsort |} in later q eq_refl
            (retained_mfix_type_lower parent Γ (fix_context v_mfix) d rest q supported hcover eq_refl))
        (fun d d' rest hcover hbody hbody' hsort =>
          let q := {| problem_context := Γ ,,, fix_context v_mfix;
            problem_left := d.(dbody); problem_right := d'.(dbody);
            problem_type := lift0 #|fix_context v_mfix| d.(dtype); problem_sort := d.(dsort);
            problem_kind := CompareValue;
            problem_left_typed := hbody; problem_right_typed := hbody'; problem_type_sorted := hsort |} in later q eq_refl
            (retained_mfix_body_lower parent Γ (fix_context v_mfix) d rest q supported hcover eq_refl))
        defs_covered v_frames (cofix_block_context_wf wfΣ ht)
        (map_squash fst (cofix_block_data wfΣ ht))
        (map_squash fst (cofix_block_data_at wfΣ v_eidx hu))
        (map_squash snd (cofix_block_data wfΣ ht))
        (map_squash snd (cofix_block_data_at wfΣ v_eidx hu))) as [attempt_component_1|]; [|exact None].
    destruct attempt_component_1 as [defs|[e no]].
      + exact (Some (inl (cofix_conversion wfΣ v_eidx ht hu defs))).
      + exact (Some (inr (e, fun agreement => no (recursive_cofix_agreement v_eidx v_frames (map_squash fst (cofix_block_data wfΣ ht)) (map_squash fst (cofix_block_data_at wfΣ v_eidx hu)) agreement)))).
Defined.

Definition try_compare_retained_recursive_step (p : view_problem)
    (later : forall q, q.(problem_kind) = CompareValue ->
      view_problem_retained_lt q p -> option (view_problem_result q))
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (type_value : p.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
    (nonfunction : p.(problem_kind) = CompareValue ->
      match p.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : p.(problem_kind) = CompareValue -> forall i u params md id,
      p.(problem_type) = tInd i u params -> declared_inductive Σ i md id -> eta_record id = false)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    option (neutral_comparison_result p.(problem_context) left right p.(problem_type)).
Proof.
  destruct (decompose_app left) as [h args] eqn:spine. destruct h.
  all: tryif lazymatch type of spine with
    | _ = (tFix _ _, _) => idtac
    | _ = (tCoFix _ _, _) => idtac
    | _ => fail end then idtac else exact None.
  - destruct (retained_fix_head_typed left hl) as [head|]; [|exact None].
    pose (covered := retained_fix_walks p left mfix idx args spine nonproof trace head
      type_value nonfunction nonrecord).
    pose (compareD := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context); problem_left := a.(aa_dom); problem_right := b;
        problem_type := tSort a.(aa_sdom); problem_sort := Sort.super a.(aa_sdom); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q eq_refl (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_introl eq_refl)))))) : try_recursive_domain_comparator p.(problem_context) args).
    pose (compareC := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context) ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom);
        problem_left := a.(aa_cod); problem_right := b; problem_type := tSort a.(aa_scod);
        problem_sort := Sort.super a.(aa_scod); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q eq_refl (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_intror (or_introl eq_refl))))))) : try_recursive_codomain_comparator p.(problem_context) args).
    pose (compareA := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context); problem_left := a.(aa_arg); problem_right := b;
        problem_type := a.(aa_dom); problem_sort := a.(aa_sdom); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q eq_refl (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_intror (or_intror eq_refl))))))) : try_recursive_argument_comparator p.(problem_context) args).
    assert (included : forall a, List.In a (arguments left) -> List.In a args).
    { unfold arguments. rewrite spine. exact (fun _ h => h). }
    destruct (try_compare_recursive_spine p.(problem_context) args compareD compareC compareA
      (try_compare_recursive_block p later supported p.(problem_context) mfix args covered)
      left right p.(problem_type) p.(problem_sort) included hl hr p.(problem_type_sorted))
      as [answer|]; [exact (Some answer)|exact None].
  - destruct p.(problem_kind) eqn:value; [|exact None].
    pose (covered := retained_cofix_walks p left mfix idx args spine value nonproof trace
      (type_value eq_refl) (nonfunction eq_refl) (nonrecord eq_refl)).
    pose (compareD := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context); problem_left := a.(aa_dom); problem_right := b;
        problem_type := tSort a.(aa_sdom); problem_sort := Sort.super a.(aa_sdom); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q eq_refl (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_introl eq_refl)))))) : try_recursive_domain_comparator p.(problem_context) args).
    pose (compareC := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context) ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom);
        problem_left := a.(aa_cod); problem_right := b; problem_type := tSort a.(aa_scod);
        problem_sort := Sort.super a.(aa_scod); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q eq_refl (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_intror (or_introl eq_refl))))))) : try_recursive_codomain_comparator p.(problem_context) args).
    pose (compareA := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context); problem_left := a.(aa_arg); problem_right := b;
        problem_type := a.(aa_dom); problem_sort := a.(aa_sdom); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q eq_refl (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_intror (or_intror eq_refl))))))) : try_recursive_argument_comparator p.(problem_context) args).
    assert (included : forall a, List.In a (arguments left) -> List.In a args).
    { unfold arguments. rewrite spine. exact (fun _ h => h). }
    destruct (try_compare_recursive_spine p.(problem_context) args compareD compareC compareA
      (try_compare_recursive_block p later supported p.(problem_context) mfix args covered)
      left right p.(problem_type) p.(problem_sort) included hl hr p.(problem_type_sorted))
      as [answer|]; [exact (Some answer)|exact None].
Defined.

(** Typed case caches identify their binder names with the declaration.
    When the computational components are identical, only universe instances
    and the predicate sort remain to compare. *)
Definition try_case_annotation_agreement {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥) :
    option (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  refine (match t as t0, u as u0 return
    ∥ typing Σ Γ t0 A ∥ -> ∥ typing Σ Γ u0 A ∥ ->
      option (∥ cumulSpec0 typing Σ Γ Conv t0 u0 A ∥) with
  | tCase ci p c brs, tCase ci' p' c' brs' => fun ht hu => _
  | _, _ => fun _ _ => None end ht hu).
  destruct (eqb ci' ci) eqn:family; [|exact None].
  destruct (eqb p'.(pparams) p.(pparams)) eqn:pars; [|exact None].
  destruct (eqb p'.(pindices) p.(pindices)) eqn:indices; [|exact None].
  destruct (eqb p'.(preturn) p.(preturn)) eqn:returns; [|exact None].
  destruct (eqb c' c) eqn:scrutinee; [|exact None].
  destruct (eqb brs' brs) eqn:branches; [|exact None].
  destruct (normal_sort_eqb Σ p.(psort) p'.(psort)) eqn:sorts; [|exact None].
  destruct (instance_agree p.(puinst) p'.(puinst)) as [instances|]; [|exact None].
  destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup; [|exact None].
  assert (declared : declared_inductive Σ ci.(ci_ind) md id).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  exact (Some (case_annotation_node_conversion wfΣ (eqb_eq _ _ family) declared ht hu
    (eqb_eq _ _ pars) (eqb_eq _ _ indices) (eqb_eq _ _ returns)
    (eqb_eq _ _ scrutinee) (eqb_eq _ _ branches)
    (proj1 (normal_sort_eqb_spec Σ p.(psort) p'.(psort)) sorts) instances)).
Defined.

Definition try_retained_neutral
    (compare_guard : typed_view_attempt) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> option (retained_view_result q))
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (type_value : p.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
    (nonfunction : p.(problem_kind) = CompareValue ->
      match p.(problem_type) with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
    (nonrecord : p.(problem_kind) = CompareValue -> forall i u args md id,
      p.(problem_type) = tInd i u args -> declared_inductive Σ i md id -> eta_record id = false)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    option (neutral_comparison_result p.(problem_context) left right p.(problem_type)).
Proof.
  destruct (try_case_annotation_agreement hl hr) as [converted|];
    [exact (Some (inl converted))|].
  destruct p as [Γ t u A s kind ht hu hAs]. cbn in *.
  destruct (reject_neutral_metadata Γ left right) as [[error no]|];
    [exact (Some (inr (error, no)))|].
  destruct (try_compare_retained_recursive_step
    {| problem_context := Γ; problem_left := t; problem_right := u;
      problem_type := A; problem_sort := s; problem_kind := kind;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
    (fun q value lower => option_map (retained_value_decision q value) (later q lower))
    supported nonproof type_value nonfunction nonrecord hl hr
    trace) as [[yes|[error no]]|];
    [exact (Some (inl yes))|exact (Some (inr (original_error left right error, no)))|].
  destruct (neutral_heads_eqb left right) eqn:heads_match.
  2: { refine (Some (inr (shape_rejection_error left right, _))).
    intros [agreement]. pose proof (declarative_neutral_heads_agree agreement) as same.
    rewrite heads_match in same. discriminate same. }
  destruct (reject_application_annotations hl hr) as [[error no]|];
    [exact (Some (inr (error, no)))|].
  destruct (congruence_view Γ A left right) as
    [v_same|v_irrel
    |v_p v_inst v_pars v_ps v_ind v_inst' v_args v_arg v_left_eq v_family v_selected v_instances
    |v_p v_inst v_pars v_ps v_ind v_inst' v_args v_arg v_right_eq v_family v_selected v_instances
    |v_sl v_sr v_left_eq v_right_eq
    |v_na v_sA v_sB v_dom v_cod v_type_eq
    |v_na v_sA v_sB v_dom v_cod v_f v_a v_na' v_sA' v_sB' v_dom' v_cod' v_f' v_a'
     v_left_eq v_right_eq v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    |v_na v_sA v_sB v_dom v_cod v_na' v_sA' v_sB' v_dom' v_cod'
     v_left_eq v_right_eq v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    |v_ind v_inst v_args v_md v_id v_cd v_type_eq v_declared v_record
    |v_ind v_inst v_args v_ind' v_inst' v_args' v_md v_id v_left_eq v_right_eq v_family v_declared
     v_instances
    |v_ind v_k v_inst v_args v_ind' v_k' v_inst' v_args' v_md v_id v_cd v_left_eq v_right_eq v_family v_index
     v_declared v_instances
    |v_na v_sB v_b v_B v_x v_T v_na' v_sB' v_b' v_B' v_x' v_T' v_left_eq v_right_eq v_ename v_esort v_ebody
     v_ecodom
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_eframe v_ebranches
     v_declared
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_einst v_esorts v_ebrs
     v_declared
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_einst v_esorts
     v_ebranches v_declared
    |v_pj v_inst v_pars v_ps v_c v_pj' v_inst' v_pars' v_ps' v_c' v_md v_id v_cd v_pd v_left_eq v_right_eq
     v_family v_einst v_declared v_sorts v_ws'
    |v_knc v_inst v_knc' v_inst' v_decl v_left_eq v_right_eq v_family v_declared v_instances
    |v_mfix v_idx v_mfix' v_idx' v_left_eq v_right_eq v_eidx v_frames
    |v_mfix v_idx v_mfix' v_idx' v_left_eq v_right_eq v_eidx v_frames|].
  all: tryif lazymatch goal with
    | _ : ?l = tApp _ _ _ _ _ _ _, _ : ?r = tApp _ _ _ _ _ _ _ |- _ => idtac
    | _ : ?l = tCase _ _ _ _, _ : ?r = tCase _ _ _ _ |- _ => idtac
    | _ : ?l = tProj _ _ _ _ _, _ : ?r = tProj _ _ _ _ _ |- _ => idtac
    | _ : ?l = tConst _ _, _ : ?r = tConst _ _ |- _ => idtac
    | _ => fail end then idtac else exact None.
  - subst left right.
    destruct (PCUICNormalSyntax.isFixApp v_f) eqn:nonfix; [exact None|].
    destruct (guarded_neutral_head_typed_using compare_guard
      (tApp v_na v_sA v_sB v_dom v_cod v_f v_a) hl) as [neutral|]; [|exact None].
    pose (parent := {| problem_context := Γ;
      problem_left := t; problem_right := u;
      problem_type := A; problem_sort := s; problem_kind := kind;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
    pose (select := retained_application_components parent v_na v_sA v_sB v_dom v_cod v_f v_a
      nonproof trace neutral nonfix type_value nonfunction nonrecord supported).
    pose (qD := {| problem_context := Γ; problem_left := v_dom; problem_right := v_dom';
      problem_type := tSort v_sA; problem_sort := Sort.super v_sA; problem_kind := CompareValue;
      problem_left_typed := app_domain wfΣ hl;
      problem_right_typed := app_right_domain wfΣ hr v_sortsA v_wsA;
      problem_type_sorted := sort_of_sort_typing (typing_context hl) v_wsA |}).
    destruct (option_map (retained_value_decision qD eq_refl) (later qD (select qD ltac:(right; left; reflexivity)))) as [attempt_component_0|]; [|exact None].
    destruct attempt_component_0
      as [domains|e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (recursive_application_domains qD.(problem_left_typed) qD.(problem_right_typed) agreement)). }
    pose (qC := {| problem_context := Γ ,, vass v_na v_sA v_dom;
      problem_left := v_cod; problem_right := v_cod';
      problem_type := tSort v_sB; problem_sort := Sort.super v_sB; problem_kind := CompareValue;
      problem_left_typed := app_codomain wfΣ hl;
      problem_right_typed := app_right_codomain wfΣ hr (app_binder wfΣ hl) v_annots
        v_sortsA v_sortsB v_wsB domains;
      problem_type_sorted := sort_of_sort_typing (typing_context (app_codomain wfΣ hl)) v_wsB |}).
    destruct (option_map (retained_value_decision qC eq_refl) (later qC (select qC ltac:(right; right; left; reflexivity)))) as [attempt_component_1|]; [|exact None].
    destruct attempt_component_1
      as [codomains|e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (recursive_application_codomains qC.(problem_left_typed) qC.(problem_right_typed) agreement)). }
    pose (qH := {| problem_context := Γ; problem_left := v_f; problem_right := v_f';
      problem_type := tProd v_na v_sA v_sB v_dom v_cod;
      problem_sort := Sort.sort_of_product v_sA v_sB; problem_kind := CompareNeutral;
      problem_left_typed := app_head wfΣ hl;
      problem_right_typed := app_right_head wfΣ hr (app_binder wfΣ hl) (app_codomain wfΣ hl)
        v_annots v_sortsA v_wsA' v_sortsB v_wsB' domains codomains;
      problem_type_sorted := app_product_sorting wfΣ hl |}).
    destruct (later qH (select qH ltac:(left; reflexivity))) as [attempt_component_2|]; [|exact None].
    destruct attempt_component_2 as [decision|head_kind e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (fst (snd (recursive_application_components agreement)))). }
    destruct decision as [heads|e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (application_head_conversion_of_agreement agreement)). }
    pose (qA := {| problem_context := Γ; problem_left := v_a; problem_right := v_a';
      problem_type := v_dom; problem_sort := v_sA; problem_kind := CompareValue;
      problem_left_typed := app_argument wfΣ hl;
      problem_right_typed := app_right_argument wfΣ hr (app_domain wfΣ hl) domains;
      problem_type_sorted := app_domain wfΣ hl |}).
    destruct (option_map (retained_value_decision qA eq_refl) (later qA (select qA ltac:(right; right; right; reflexivity)))) as [attempt_component_3|]; [|exact None].
    destruct attempt_component_3
      as [arguments|e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (snd (snd (recursive_application_components agreement)))). }
    exact (Some (inl (app_conversion wfΣ hl v_annots v_sortsA v_wsA' v_sortsB v_wsB'
      domains codomains heads arguments))).
  - subst left right.
      destruct (guarded_neutral_head_typed_using compare_guard (tCase v_ci v_p v_c v_brs) hl)
        as [neutral|]; [|exact None].
      pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := kind;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
      pose (components := retained_case_components parent v_ci v_p v_c v_brs v_md v_id
        v_declared nonproof trace neutral type_value nonfunction nonrecord supported).
      pose (parameters := proj1 components).
      pose (returns_lower := proj1 (proj2 components)).
      pose (branches_covered := proj1 (proj2 (proj2 components))).
      pose (scrutinee := proj2 (proj2 (proj2 components))).
      pose (branch_compare := try_retained_value_branch_compare parent Γ v_ci v_md v_id v_p
        (fun q value lower => option_map (retained_value_decision q value) (later q lower)) supported).

      destruct (try_compare_retained_value_telescope Γ parent supported
        (fun q value lower => option_map (retained_value_decision q value) (later q lower))
        (List.rev (ind_telescope v_md v_id v_p.(puinst)))
        (v_p.(pparams) ++ v_p.(pindices)) (v_p'.(pparams) ++ v_p'.(pindices))
        (case_telescope_wf wfΣ v_declared hl)
        (case_parameters wfΣ v_declared hl)
        (case_right_parameters wfΣ v_einfo (instance_comparison_refl (pred_frame_inst v_eframe)) v_declared hl hr)
        parameters) as [attempt_component_4|]; [|exact None].
    destruct attempt_component_4 as [indices|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_parameters_of_agreement v_einfo v_declared agreement))].
      pose (qS := {| problem_context := Γ; problem_left := v_c; problem_right := v_c';
        problem_type := tInd v_ci.(ci_ind) v_p.(puinst) (v_p.(pparams) ++ v_p.(pindices));
        problem_sort := subst_instance_sort v_p.(puinst) v_id.(ind_sort);
        problem_kind := match v_id.(ind_relevance) with Relevant => CompareNeutral | Irrelevant => CompareValue end;
        problem_left_typed := (case_scrutinee wfΣ v_declared hl);
        problem_right_typed := (case_right_scrutinee_moved wfΣ v_einfo (instance_comparison_refl (pred_frame_inst v_eframe))
          v_declared hl hr
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices));
        problem_type_sorted := (case_scrutinee_sorting wfΣ v_declared hl) |}).
      destruct (later qS (scrutinee qS ltac:(unfold case_scrutinee_component;
        destruct v_id.(ind_relevance) eqn:rel; [left|right]; split; reflexivity))) as [attempt_component_5|]; [|exact None].
    destruct (try_finish_retained_view_result_using compare_guard qS
        attempt_component_5) as [decision|]; [|exact None].
      destruct decision as [scrutinees|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_scrutinee_of_agreement v_einfo (case_scrutinee wfΣ v_declared hl) agreement))].
      pose (qR := {| problem_context := Γ ,,, case_predicate_context v_ci.(ci_ind) v_md v_id v_p;
        problem_left := v_p.(preturn); problem_right := v_p'.(preturn);
        problem_type := tSort v_p.(psort); problem_sort := Sort.super v_p.(psort);
        problem_kind := CompareValue;
        problem_left_typed := (case_return wfΣ v_declared hl);
        problem_right_typed := (case_right_return wfΣ v_einfo v_eframe v_declared hr);
        problem_type_sorted := (case_return_sorting wfΣ v_declared hl) |}).
      destruct (option_map (retained_value_decision qR eq_refl) (later qR (returns_lower qR eq_refl))) as [attempt_component_6|]; [|exact None].
    destruct attempt_component_6 as [returns|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_returns_of_agreement v_einfo v_declared hl (problem_right_typed qR) agreement))].
      destruct (try_isconv_supported_branches Γ v_ci v_md v_id v_p v_p' v_eframe
        (case_predicate_cache wfΣ v_declared hl)
        (case_return wfΣ v_declared hl)
        (case_right_return wfΣ v_einfo v_eframe v_declared hr)
        returns (retained_branch_support parent Γ v_ci v_md v_id v_p)
        branch_compare
        0 v_id.(ind_ctors) v_brs v_brs' v_ebranches
        (case_branches_declared v_declared
          (case_branches_judgements (map_squash (fun d => d.2.2.2)
            (case_node_data wfΣ v_declared hl))))
        (case_right_branches wfΣ v_einfo v_declared hr) branches_covered) as [attempt_component_7|]; [|exact None].
    destruct attempt_component_7 as [branches|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_branches_of_agreement v_einfo agreement))].
      exact (Some (inl (case_node_conversion wfΣ v_einfo v_eframe
        v_declared hl hr indices scrutinees returns branches))).
  - subst left right.
      destruct (guarded_neutral_head_typed_using compare_guard (tCase v_ci v_p v_c v_brs) hl)
        as [neutral|]; [|exact None].
      pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := kind;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
      pose (components := retained_case_components parent v_ci v_p v_c v_brs v_md v_id
        v_declared nonproof trace neutral type_value nonfunction nonrecord supported).
      pose (parameters := proj1 components).
      pose (returns_lower := proj1 (proj2 components)).
      pose (branches_covered := proj1 (proj2 (proj2 components))).
      pose (scrutinee := proj2 (proj2 (proj2 components))).


      destruct (try_compare_retained_value_telescope Γ parent supported
        (fun q value lower => option_map (retained_value_decision q value) (later q lower))
        (List.rev (ind_telescope v_md v_id v_p.(puinst)))
        (v_p.(pparams) ++ v_p.(pindices)) (v_p'.(pparams) ++ v_p'.(pindices))
        (case_telescope_wf wfΣ v_declared hl)
        (case_parameters wfΣ v_declared hl)
        (case_right_parameters wfΣ v_einfo v_einst v_declared hl hr) parameters) as [attempt_component_8|]; [|exact None].
    destruct attempt_component_8
as [indices|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_parameters_of_agreement v_einfo v_declared agreement))].
      pose (qS := {| problem_context := Γ; problem_left := v_c; problem_right := v_c';
        problem_type := tInd v_ci.(ci_ind) v_p.(puinst) (v_p.(pparams) ++ v_p.(pindices));
        problem_sort := subst_instance_sort v_p.(puinst) v_id.(ind_sort);
        problem_kind := match v_id.(ind_relevance) with Relevant => CompareNeutral | Irrelevant => CompareValue end;
        problem_left_typed := (case_scrutinee wfΣ v_declared hl);
        problem_right_typed := (case_right_scrutinee_moved wfΣ v_einfo v_einst v_declared hl hr
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices));
        problem_type_sorted := (case_scrutinee_sorting wfΣ v_declared hl) |}).
      destruct (later qS (scrutinee qS ltac:(unfold case_scrutinee_component;
        destruct v_id.(ind_relevance) eqn:rel; [left|right]; split; reflexivity))) as [attempt_component_9|]; [|exact None].
    destruct (try_finish_retained_view_result_using compare_guard qS
        attempt_component_9) as [decision|]; [|exact None].
      destruct decision as [scrutinees|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_scrutinee_of_agreement v_einfo (case_scrutinee wfΣ v_declared hl) agreement))].
      pose (qR := {| problem_context := Γ ,,, case_predicate_context v_ci.(ci_ind) v_md v_id v_p;
        problem_left := v_p.(preturn); problem_right := v_p'.(preturn);
        problem_type := tSort v_p.(psort); problem_sort := Sort.super v_p.(psort);
        problem_kind := CompareValue;
        problem_left_typed := (case_return wfΣ v_declared hl);
        problem_right_typed := (case_right_return_frame wfΣ v_einfo v_einst v_esorts v_declared hl hr indices);
        problem_type_sorted := (case_return_sorting wfΣ v_declared hl) |}).
      destruct (option_map (retained_value_decision qR eq_refl) (later qR (returns_lower qR eq_refl))) as [attempt_component_10|]; [|exact None].
    destruct attempt_component_10 as [returns|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_returns_of_agreement v_einfo v_declared hl (problem_right_typed qR) agreement))].
      exact (Some (inl (case_frame_node_conversion wfΣ v_einfo v_einst v_esorts
        v_declared hl hr indices scrutinees returns
        (case_branches_same wfΣ v_ebrs v_declared hl)))).
  - subst left right.
      destruct (guarded_neutral_head_typed_using compare_guard (tCase v_ci v_p v_c v_brs) hl)
        as [neutral|]; [|exact None].
      pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := kind;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
      pose (components := retained_case_components parent v_ci v_p v_c v_brs v_md v_id
        v_declared nonproof trace neutral type_value nonfunction nonrecord supported).
      pose (parameters := proj1 components).
      pose (returns_lower := proj1 (proj2 components)).
      pose (branches_covered := proj1 (proj2 (proj2 components))).
      pose (scrutinee := proj2 (proj2 (proj2 components))).
      pose (branch_compare := try_retained_value_branch_compare parent Γ v_ci v_md v_id v_p
        (fun q value lower => option_map (retained_value_decision q value) (later q lower)) supported).

      destruct (try_compare_retained_value_telescope Γ parent supported
        (fun q value lower => option_map (retained_value_decision q value) (later q lower))
        (List.rev (ind_telescope v_md v_id v_p.(puinst)))
        (v_p.(pparams) ++ v_p.(pindices)) (v_p'.(pparams) ++ v_p'.(pindices))
        (case_telescope_wf wfΣ v_declared hl)
        (case_parameters wfΣ v_declared hl)
        (case_right_parameters wfΣ v_einfo v_einst v_declared hl hr) parameters) as [attempt_component_11|]; [|exact None].
    destruct attempt_component_11
as [indices|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_parameters_of_agreement v_einfo v_declared agreement))].
      pose (qS := {| problem_context := Γ; problem_left := v_c; problem_right := v_c';
        problem_type := tInd v_ci.(ci_ind) v_p.(puinst) (v_p.(pparams) ++ v_p.(pindices));
        problem_sort := subst_instance_sort v_p.(puinst) v_id.(ind_sort);
        problem_kind := match v_id.(ind_relevance) with Relevant => CompareNeutral | Irrelevant => CompareValue end;
        problem_left_typed := (case_scrutinee wfΣ v_declared hl);
        problem_right_typed := (case_right_scrutinee_moved wfΣ v_einfo v_einst v_declared hl hr
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices));
        problem_type_sorted := (case_scrutinee_sorting wfΣ v_declared hl) |}).
      destruct (later qS (scrutinee qS ltac:(unfold case_scrutinee_component;
        destruct v_id.(ind_relevance) eqn:rel; [left|right]; split; reflexivity))) as [attempt_component_12|]; [|exact None].
    destruct (try_finish_retained_view_result_using compare_guard qS
        attempt_component_12) as [decision|]; [|exact None].
      destruct decision as [scrutinees|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_scrutinee_of_agreement v_einfo (case_scrutinee wfΣ v_declared hl) agreement))].
      pose (qR := {| problem_context := Γ ,,, case_predicate_context v_ci.(ci_ind) v_md v_id v_p;
        problem_left := v_p.(preturn); problem_right := v_p'.(preturn);
        problem_type := tSort v_p.(psort); problem_sort := Sort.super v_p.(psort);
        problem_kind := CompareValue;
        problem_left_typed := (case_return wfΣ v_declared hl);
        problem_right_typed := (case_right_return_frame wfΣ v_einfo v_einst v_esorts v_declared hl hr indices);
        problem_type_sorted := (case_return_sorting wfΣ v_declared hl) |}).
      destruct (option_map (retained_value_decision qR eq_refl) (later qR (returns_lower qR eq_refl))) as [attempt_component_13|]; [|exact None].
    destruct attempt_component_13 as [returns|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_returns_of_agreement v_einfo v_declared hl (problem_right_typed qR) agreement))].
      destruct (try_isconv_supported_branches_params Γ v_ci v_md v_id v_p v_p' v_c v_c' v_brs v_brs' A
        v_einst v_esorts hl (case_node_moved v_einfo hr) indices returns
        (retained_branch_support parent Γ v_ci v_md v_id v_p) branch_compare
        0 v_id.(ind_ctors) v_brs v_brs' v_ebranches
        (case_branches_declared v_declared
          (case_branches_judgements (map_squash (fun d => d.2.2.2)
            (case_node_data wfΣ v_declared hl))))
        (case_right_branches wfΣ v_einfo v_declared hr) branches_covered) as [attempt_component_14|]; [|exact None].
    destruct attempt_component_14 as [branches|e no];
        [| refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))); intro agreement;
           exact (no (case_branches_of_agreement v_einfo agreement))].
      exact (Some (inl (case_frame_node_conversion wfΣ v_einfo v_einst v_esorts
        v_declared hl hr indices scrutinees returns branches))).
  - subst left right.
    destruct (guarded_neutral_head_typed_using compare_guard
      (tProj v_pj v_inst v_pars v_ps v_c) hl) as [neutral|]; [|exact None].
    pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
      problem_type := A; problem_sort := s; problem_kind := kind;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
    pose (components := retained_projection_components parent v_pj v_inst v_pars v_ps v_c
      v_md v_id v_cd v_pd v_declared nonproof trace neutral
      type_value nonfunction nonrecord supported).
    pose (parameters := proj1 components).
    pose (select := proj2 components).
    destruct (try_compare_retained_value_telescope Γ parent supported
      (fun q value lower => option_map (retained_value_decision q value) (later q lower))
      (List.rev (subst_instance v_inst (ind_params v_md : context))) v_pars v_pars'
      (proj_telescope_wf wfΣ v_declared hl)
      (map_squash (fun d => d.2.2.2.1) (proj_node_data wfΣ v_declared hl))
      (proj_right_parameters wfΣ v_family v_einst v_declared hl hr) parameters) as [attempt_component_15|]; [|exact None].
    destruct attempt_component_15
      as [walk|e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (projection_parameters_of_agreement v_family (proj1 (proj1 v_declared)) agreement)). }
    pose (q := {| problem_context := Γ; problem_left := v_c; problem_right := v_c';
      problem_type := tInd v_pj.(proj_ind) v_inst v_pars;
      problem_sort := subst_instance_sort v_inst v_id.(ind_sort); problem_kind := CompareNeutral;
      problem_left_typed := proj_scrutinee wfΣ v_declared hl;
      problem_right_typed := proj_right_scrutinee wfΣ v_family v_einst v_declared hl hr
        (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk);
      problem_type_sorted := proj_scrutinee_sorting wfΣ v_declared hl |}).
    destruct (later q (select q eq_refl)) as [attempt_component_16|]; [|exact None].
    destruct attempt_component_16 as [decision|head_kind e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (projection_heads_of_agreement v_family agreement)). }
    destruct decision as [scrutinees|e no].
    2: { refine (Some (inr (original_error parent.(problem_left) parent.(problem_right) e, _))).
      intro agreement. exact (no (projection_head_conversion_of_agreement v_family agreement)). }
    exact (Some (inl (proj_conversion wfΣ v_family v_einst v_declared hl hr v_sorts v_ws'
      (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk) scrutinees))).
  - subst left right. exact (Some (inl (const_conversion wfΣ v_family v_declared hl hr v_instances))).
Defined.

Definition try_retained_construct_step
    (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> option (retained_view_result q))
    (supported : view_problem_supported p)
    (value_kind : p.(problem_kind) = CompareValue)
    ind result_inst params (type_eq : p.(problem_type) = tInd ind result_inst params)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥)
    (nonproof : Sort.is_sprop p.(problem_sort) = false) :
    option (conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv
      left right p.(problem_type) ∥)).
Proof.
  destruct p as [Γ t u A s kind ht hu hAs]. cbn in *. subst kind. subst A.
  pose (fallback := @None (conversion_result (∥ cumulSpec0 typing Σ Γ Conv left right (tInd ind result_inst params) ∥))).
  destruct (congruence_view Γ (tInd ind result_inst params) left right) as
    [v_same|v_irrel
    |v_p v_inst v_pars v_ps v_ind v_inst' v_args v_arg v_left_eq v_family v_selected v_instances
    |v_p v_inst v_pars v_ps v_ind v_inst' v_args v_arg v_right_eq v_family v_selected v_instances
    |v_sl v_sr v_left_eq v_right_eq
    |v_na v_sA v_sB v_dom v_cod v_type_eq
    |v_na v_sA v_sB v_dom v_cod v_f v_a v_na' v_sA' v_sB' v_dom' v_cod' v_f' v_a'
     v_left_eq v_right_eq v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    |v_na v_sA v_sB v_dom v_cod v_na' v_sA' v_sB' v_dom' v_cod'
     v_left_eq v_right_eq v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    |v_ind v_inst v_args v_md v_id v_cd v_type_eq v_declared v_record
    |v_ind v_inst v_args v_ind' v_inst' v_args' v_md v_id v_left_eq v_right_eq v_family v_declared
     v_instances
    |v_ind v_k v_inst v_args v_ind' v_k' v_inst' v_args' v_md v_id v_cd v_left_eq v_right_eq v_family v_index
     v_declared v_instances
    |v_na v_sB v_b v_B v_x v_T v_na' v_sB' v_b' v_B' v_x' v_T' v_left_eq v_right_eq v_ename v_esort v_ebody
     v_ecodom
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_eframe v_ebranches
     v_declared
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_einst v_esorts v_ebrs
     v_declared
    |v_ci v_p v_c v_brs v_ci' v_p' v_c' v_brs' v_md v_id v_left_eq v_right_eq v_einfo v_einst v_esorts
     v_ebranches v_declared
    |v_pj v_inst v_pars v_ps v_c v_pj' v_inst' v_pars' v_ps' v_c' v_md v_id v_cd v_pd v_left_eq v_right_eq
     v_family v_einst v_declared v_sorts v_ws'
    |v_knc v_inst v_knc' v_inst' v_decl v_left_eq v_right_eq v_family v_declared v_instances
    |v_mfix v_idx v_mfix' v_idx' v_left_eq v_right_eq v_eidx v_frames
    |v_mfix v_idx v_mfix' v_idx' v_left_eq v_right_eq v_eidx v_frames|].
  all: tryif lazymatch goal with
    | _ : ?l = tConstruct _ _ _ _, _ : ?r = tConstruct _ _ _ _ |- _ => idtac
    | _ => fail
    end then idtac else exact fallback.
  subst left right.
  destruct (eq_dec ind v_ind) as [family|different]; [|exact fallback].
  destruct (eta_record v_id) eqn:nonrecord; [exact fallback|].
  pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := tInd ind result_inst params; problem_kind := CompareValue; problem_sort := s;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
  assert (covered : retained_args_covered parent Γ v_args
    (List.rev (cstr_telescope v_ind v_md v_cd v_inst))).
  { rewrite <- family in *. clear family.
    intros certificate represented.
    destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [type_normal ->]]]]];
      [|discriminate type_eq].
    exact (retained_construct_args Γ t ind v_k v_inst v_args v_md v_id v_cd
      result_inst params ns n nA v_declared nonrecord normal (eq_trans relevance nonproof) trace). }
  destruct (try_compare_retained_value_telescope Γ parent supported (fun q value lower => option_map (retained_value_decision q value) (later q lower))
    (List.rev (cstr_telescope v_ind v_md v_cd v_inst)) v_args v_args'
    (construct_telescope_wf wfΣ v_declared hl)
    (map_squash snd (construct_node_data wfΣ v_declared hl))
    (construct_right_arguments wfΣ v_family v_index v_declared v_instances hl hr)
    covered) as [[walk|e no]|]; [| |exact None].
  - exact (Some (ConvSuccess (construct_conversion wfΣ v_family v_index v_declared hl hr
      v_instances (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk)))).
  - refine (Some (ConvError (original_error
      (tConstruct v_ind v_k v_inst v_args)
      (tConstruct v_ind' v_k' v_inst' v_args') e) _)).
    intro converted. apply no.
    exact (construct_arguments_conversion_inverse wfΣ hInj hHeads hNorm hComparison
      v_family v_index v_declared nonrecord nonproof hl hr hAs converted).
Defined.


Definition try_retained_function (guards : typed_view_attempt) (p : view_problem)
    na sa sb dom cod (shape : p.(problem_type) = tProd na sa sb dom cod)
    (later : forall q, view_problem_retained_lt q p -> option (retained_view_result q))
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (value : p.(problem_kind) = CompareValue)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv left right p.(problem_type) ∥)).
Proof.
  destruct p as [Γ t u A s kind ht hu hs]. cbn in *. subst A kind.
  destruct (guarded_whnf_head_using guards Γ left hl) as [head|]; [|exact None].
  pose (q := {| problem_context := Γ ,, vass na sa dom;
    problem_left := tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 left) (tRel 0);
    problem_right := tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 right) (tRel 0);
    problem_type := cod; problem_kind := CompareValue; problem_sort := sb;
    problem_left_typed := eta_expansion_typing wfΣ hs hl;
    problem_right_typed := eta_expansion_typing wfΣ hs hr;
    problem_type_sorted := eta_codomain wfΣ hs |}).
  assert (lower : view_problem_retained_lt q
    {| problem_context := Γ; problem_left := t; problem_right := u;
      problem_type := tProd na sa sb dom cod; problem_kind := CompareValue; problem_sort := s;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |}).
  { split; [exact supported|]. intros certificate represented.
    destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [type_normal ->]]]]];
      [|discriminate type_eq].
    destruct (retained_function_body Γ t left na sa sb dom cod ns n nA
      normal (eq_trans relevance nonproof) trace head) as [nf [nB [body smaller]]].
    exists (pack_comparison_certificate body). split; [|exact smaller].
    left. exists sb, nf, nB, body. split; reflexivity. }
  destruct (option_map (retained_value_decision q eq_refl) (later q lower)) as [[bodies|e no]|];
    [| |exact None].
  - exact (Some (ConvSuccess (eta_fun_conversion wfΣ hs hl hr bodies))).
  - exact (Some (ConvError (original_error left right e)
      (fun converted => no (eta_fun_conversion_inverse wfΣ hs hl hr converted)))).
Defined.

Definition try_retained_record (guards : typed_view_attempt) (p : view_problem)
    ind inst args md id cd (shape : p.(problem_type) = tInd ind inst args)
    (declared : declared_constructor Σ (ind, 0) md id cd) (record : eta_record id = true)
    (later : forall q, view_problem_retained_lt q p -> option (retained_view_result q))
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (value : p.(problem_kind) = CompareValue)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv left right p.(problem_type) ∥)).
Proof.
  destruct p as [Γ t u A s kind ht hu hs]. cbn in *. subst A kind.
  destruct (guarded_whnf_head_using guards Γ left hl) as [head|]; [|exact None].
  pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := tInd ind inst args; problem_kind := CompareValue; problem_sort := s;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hs |}).
  assert (covered : retained_args_covered parent Γ
    (args ++ record_projections ind md id inst args left)
    (List.rev (cstr_telescope ind md cd inst))).
  { intros certificate represented.
    destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [type_normal ->]]]]];
      [|discriminate type_eq].
    exact (retained_record_fields Γ t left ind md id cd inst args ns n nA
      declared record normal (eq_trans relevance nonproof) trace head). }
  destruct (try_supported_telescope_result Γ (retained_telescope_support Γ parent)
    (try_retained_prefix_comparator Γ parent supported later)
    (List.rev (cstr_telescope ind md cd inst))
    (args ++ record_projections ind md id inst args left)
    (args ++ record_projections ind md id inst args right)
    (record_eta_telescope_wf wfΣ declared hl)
    (record_eta_walk wfΣ declared record hl)
    (record_eta_walk wfΣ declared record hr) covered) as [[walk|e no]|]; [| |exact None].
  - exact (Some (ConvSuccess (record_eta_conversion_walk wfΣ declared record hl hr walk))).
  - exact (Some (ConvError (original_error left right e)
      (fun converted => no (record_eta_conversion_walk_inverse wfΣ declared record hl hr converted)))).
Defined.

Definition try_expose_retained_problem_type
    (compare_guard : typed_view_attempt) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> option (retained_view_result q))
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv
      left right p.(problem_type) ∥)).
Proof.
  destruct p as [Γ t u A s kind ht hu hAs]. cbn in *.
  destruct kind; [|exact None].
  destruct (guarded_whnf_head_using compare_guard Γ left hl) as [head|]; [|exact None].
  destruct (guarded_head_step_using compare_guard Γ A (tSort s) hAs) as [[A1 [step judgement]]|]; [|exact None].
  pose (sorted := map_squash fst judgement).
  pose (converted := map_squash snd judgement).
  assert (ht1 : ∥ typing Σ Γ left A1 ∥).
  { pose proof hl as actual. destruct actual as [actual].
    pose proof sorted as target. destruct target as [target].
    pose proof converted as conv. destruct conv as [conv].
    apply sq. eapply type_Conv; [exact actual|exact target|exact conv]. }
  assert (hu1 : ∥ typing Σ Γ right A1 ∥).
  { pose proof hr as actual. destruct actual as [actual].
    pose proof sorted as target. destruct target as [target].
    pose proof converted as conv. destruct conv as [conv].
    apply sq. eapply type_Conv; [exact actual|exact target|exact conv]. }
  pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := A; problem_sort := s; problem_kind := CompareValue;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
  pose (q := {| problem_context := Γ; problem_left := left; problem_right := right;
    problem_type := A1; problem_sort := s; problem_kind := CompareValue;
    problem_left_typed := ht1; problem_right_typed := hu1; problem_type_sorted := sorted |}).
  assert (lower : view_problem_retained_lt q parent).
  { split; [exact supported|]. intros certificate represented.
    destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [eqA [n [type_normal ->]]]]].
    - pose proof step as actual_step. destruct actual_step as [actual_step].
      pose proof hAs as actual_sorted. destruct actual_sorted as [actual_sorted].
      pose proof sorted as actual_target. destruct actual_target as [actual_target].
      pose proof converted as actual_conv. destruct actual_conv as [actual_conv].
      pose proof trace as actual_trace. destruct actual_trace as [actual_trace].
      pose proof head as actual_head. destruct actual_head as [actual_head].
      destruct (retained_normal_endpoint Γ t left A ns n nA normal (eq_trans relevance nonproof)
        actual_trace actual_head) as [endpoint bound].
      destruct (retained_type_residual Γ left A A1 ns s n nA endpoint (eq_trans relevance nonproof)
        actual_step actual_sorted actual_target actual_conv) as [residual smaller].
      exists (pack_comparison_certificate residual). split.
      2: { unfold comparison_certificate_lt in *. exact (Nat.lt_le_trans _ _ _ smaller bound). }
      left. exists ns, n, nA, residual. split; [exact relevance|reflexivity].
    - cbn in eqA. subst A. destruct step as [actual_step].
      pose proof (PCUICNormalComplete.step_not_value_former _ _ _ actual_step) as invalid.
      discriminate invalid. }
  destruct (option_map (retained_value_decision q eq_refl) (later q lower))
    as [[yes|e no]|]; [| |exact None].
  - refine (Some (ConvSuccess _)).
    pose proof hAs as initial_sorted. destruct initial_sorted as [initial_sorted].
    pose proof converted as type_conv. destruct type_conv as [type_conv].
    destruct yes as [yes]. apply sq.
    eapply cumul_Cumul; [exact yes|exact initial_sorted|]. now apply cumul_Sym.
  - refine (Some (ConvError (original_error left right e) _)).
    intro converted_at_source. apply no.
    destruct wfΣ as [wellformed]. destruct ht1 as [typed_at_target].
    destruct converted_at_source as [converted_at_source]. apply sq.
    exact (conversion_retype wellformed converted_at_source typed_at_target).
Defined.


Definition try_retained_ind (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> option (retained_view_result q))
    (supported : view_problem_supported p)
    (value : p.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    S0 (type_shape : p.(problem_type) = tSort S0)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv left right p.(problem_type) ∥)).
Proof.
  destruct p as [Γ t u A s kind ht hu hAs]. cbn in *. subst A kind.
  destruct (congruence_view Γ (tSort S0) left right) as
    [| | | | | | | | | ind inst args ind' inst' args' md id left_shape right_shape family declared instances| | | | | | | | | | ].
  all: tryif lazymatch goal with
    | _ : ?l = tInd _ _ _, _ : ?r = tInd _ _ _ |- _ => idtac
    | _ => fail end then idtac else exact None.
  subst left right.
  pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := tSort S0; problem_kind := CompareValue; problem_sort := s;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
  assert (covered : retained_args_covered parent Γ args (List.rev (ind_telescope md id inst))).
  { intros certificate represented.
    destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [type_normal ->]]]]].
    - exact (retained_ind_args Γ t ind inst args md id S0 ns n nA
        declared normal (eq_trans relevance nonproof) trace).
    - cbn in type_eq. noconf type_eq.
      exact (retained_type_ind_args Γ t ind inst args md id S0 n declared type_normal trace). }
  destruct (try_compare_retained_value_telescope Γ parent supported
    (fun q value lower => option_map (retained_value_decision q value) (later q lower))
    (List.rev (ind_telescope md id inst)) args args'
    (ind_telescope_wf wfΣ declared hl)
    (map_squash snd (ind_node_data wfΣ declared hl))
    (ind_right_arguments wfΣ family declared instances hl hr) covered)
    as [[walk|e no]|]; [| |exact None].
  - exact (Some (ConvSuccess (ind_conversion wfΣ family declared hl hr instances
      (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk)))).
  - exact (Some (ConvError (original_error (tInd ind inst args) (tInd ind' inst' args') e)
      (fun converted => no (ind_node_arguments_moved wfΣ hInj hHeads family declared hl hr converted)))).
Defined.

Definition try_compare_retained_left_step (parent : view_problem)
    (later : forall q, view_problem_retained_lt q parent -> option (retained_view_result q))
    (supported : view_problem_supported parent)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) u
    (step : ∥ C.whred1 Σ parent.(problem_context) parent.(problem_left) u ∥)
    (judgement : ∥ typing Σ parent.(problem_context) u parent.(problem_type) *
      cumulSpec0 typing Σ parent.(problem_context) Conv parent.(problem_left) u parent.(problem_type) ∥) :
    option (view_problem_result parent).
Proof.
  pose (target := map_squash fst judgement).
  pose (converted := map_squash snd judgement).
  pose (residual := view_problem_after_left_step parent u target).
  pose (lower := view_problem_after_left_step_lower parent u target step converted nonproof supported).
  destruct (option_map (retained_value_decision residual eq_refl) (later residual lower)) as [attempt_component_0|]; [|exact None].
    destruct attempt_component_0 as [yes|e no].
  - refine (Some (ConvSuccess _)).
    pose proof parent.(problem_left_typed) as source.
    destruct wfΣ as [w], source as [source], converted as [converted], yes as [yes]. apply sq.
    eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) source)|exact converted|exact yes].
  - refine (Some (ConvError (original_error parent.(problem_left) parent.(problem_right) e) _)).
    intro conversion. apply no.
    destruct wfΣ as [w], target as [target], converted as [converted], conversion as [conversion]. apply sq.
    eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) target)| |exact conversion].
    now apply cumul_Sym.
Defined.

Definition try_cache_retained_source_guard (guards : typed_view_attempt) (parent : view_problem)
    (later : forall q, view_problem_retained_lt q parent -> option (retained_view_result q))
    (supported : view_problem_supported parent)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) : typed_view_attempt.
Proof.
  destruct (find_retained_guard_query parent.(problem_context) parent.(problem_left)
    parent.(problem_type) parent.(problem_left_typed)) as [located|]; [|exact guards].
  pose (query := singleton_guard_problem located.(rq_view) located.(rq_typed)).
  destruct (guards _ _ _ _ _ query.(problem_left_typed) query.(problem_right_typed)
    query.(problem_type_sorted)) as [known|]; [exact (cached_guard_attempt query known guards)|].
  pose (lower := singleton_spine_problem_lower parent located.(rq_view) located.(rq_position)
    located.(rq_typed) nonproof supported).
  destruct (option_map (retained_value_decision query eq_refl) (later query lower))
    as [answer|]; [exact (cached_guard_attempt query answer guards)|exact guards].
Defined.

Definition try_cache_retained_type_guard (guards : typed_view_attempt) (parent : view_problem)
    (later : forall q, view_problem_retained_lt q parent -> option (retained_view_result q))
    (supported : view_problem_supported parent)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) : typed_view_attempt.
Proof.
  destruct (find_retained_guard_query parent.(problem_context) parent.(problem_type)
    (tSort parent.(problem_sort)) parent.(problem_type_sorted)) as [located|]; [|exact guards].
  pose (query := singleton_guard_problem located.(rq_view) located.(rq_typed)).
  destruct (guards _ _ _ _ _ query.(problem_left_typed) query.(problem_right_typed)
    query.(problem_type_sorted)) as [known|]; [exact (cached_guard_attempt query known guards)|].
  pose (lower := retained_type_guard_lower parent located.(rq_view) located.(rq_position)
    located.(rq_typed) value nonproof supported).
  destruct (option_map (retained_value_decision query eq_refl) (later query lower))
    as [answer|]; [exact (cached_guard_attempt query answer guards)|exact guards].
Defined.

Definition try_retained_value_step (guards : typed_view_attempt) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> option (retained_view_result q))
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (value : p.(problem_kind) = CompareValue)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv left right p.(problem_type) ∥)).
Proof.
  destruct (try_case_annotation_agreement hl hr) as [converted|];
    [exact (Some (ConvSuccess converted))|].
  destruct (try_head_shapes _ _ _ _ _ hl hr p.(problem_type_sorted)) as [answer|]; [exact (Some answer)|].
  pose (retained_guards := try_cache_retained_type_guard guards p later supported value nonproof).
  destruct (try_expose_retained_problem_type retained_guards p later supported nonproof hl hr trace)
    as [answer|]; [exact (Some answer)|].
  destruct (dispatched_type_head p.(problem_type)) eqn:dispatched.
  2: { destruct (lifted_type_head p.(problem_type)) eqn:unlifted; [exact None|].
       destruct (guarded_whnf_head_using retained_guards p.(problem_context) p.(problem_type)
         p.(problem_type_sorted)) as [stable|]; [|exact None].
       exact (match try_retained_neutral retained_guards p later supported nonproof
         (fun _ => stable) (fun _ => undispatched_not_product dispatched unlifted)
         (fun _ => undispatched_not_inductive dispatched) hl hr trace with
       | Some result => try_finish_neutral_comparison_using retained_guards hl hr p.(problem_type_sorted) result
       | None => None end). }
  refine (match p.(problem_type) as A return p.(problem_type) = A -> _ with
  | tProd na sa sb dom cod => fun shape => _
  | tSort s0 => fun shape => _
  | tInd ind inst args => fun shape => _
  | _ => fun _ => None end eq_refl).
  - destruct (try_retained_ind p later supported value nonproof s0 shape hl hr trace)
      as [answer|]; [exact (Some answer)|].
    destruct (congruence_view p.(problem_context) (tSort s0) left right) as
      [| | | | | | |na sa sb dom cod na' sa' sb' dom' cod'
        left_shape right_shape annots sortsA wsA wsA' sortsB wsB wsB'
       | | | | | | | | | | | |].
    8: { subst left right.
         pose (select := retained_product_component_lower p na sa sb dom cod s0
           value shape nonproof trace supported).
         refine (try_compare_product_components hl hr annots sortsA wsA wsA' sortsB wsB wsB'
           (fun q component => option_map
             (retained_value_decision q (product_request_value _ _ _ _ _ _ q component))
             (later q (select q component)))). }
    all: refine (match try_retained_neutral retained_guards p later supported nonproof
        _ _ _ hl hr trace with
      | Some result => try_finish_neutral_comparison_using retained_guards hl hr p.(problem_type_sorted) result
      | None => None end).
    all: try exact ltac:(intros _; rewrite shape; exact I).
    all: try exact ltac:(intros _; rewrite shape; apply whnf_of_value_former; reflexivity).
    all: intros _ ni nu npars nmd nid impossible declared; rewrite shape in impossible; discriminate impossible.
  - exact (try_retained_function retained_guards p na sa sb dom cod shape later supported nonproof value hl hr trace).
  - destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
    destruct (eta_record id) eqn:record.
    + destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor; [|exact None].
      assert (declared : declared_constructor Σ (ind, 0) md id cd).
      { split; [|exact ctor]. apply declared_inductive_from_gen.
        now apply lookup_inductive_declared_gen. }
      exact (try_retained_record retained_guards p ind inst args md id cd shape declared record
        later supported nonproof value hl hr trace).
    + destruct (try_retained_construct_step p later
        supported value ind inst args shape hl hr trace nonproof)
        as [answer|]; [exact (Some answer)|].
      refine (match try_retained_neutral retained_guards p later supported nonproof
        _ _ _ hl hr trace with
      | Some result => try_finish_neutral_comparison_using retained_guards hl hr p.(problem_type_sorted) result
      | None => None end).
      * intros _. rewrite shape. apply whnf_of_value_former; reflexivity.
      * intros _. rewrite shape. exact I.
      * intros _ ni nu npars md' id' same actual. rewrite shape in same. noconf same.
        pose proof wfΣ as [w]. pose proof actual as dg.
        unshelve eapply declared_inductive_to_gen in dg; tea.
        pose proof (lookup_inductive_declared_gen lookup) as expected.
        destruct (declared_inductive_inj expected dg) as [_ ->]. exact record.
Defined.

Definition try_retained_problem_body (p : view_problem)
    (recurse : forall q, view_problem_retained_lt q p ->
      view_problem_supported q -> typed_view_attempt -> option (retained_view_result q))
    (supported : view_problem_supported p) (guards : typed_view_attempt) : option (retained_view_result p).
Proof.
  pose (later := fun retained_guards q lower =>
    recurse q lower (view_problem_child_supported p q lower) retained_guards).
  destruct (eq_dec p.(problem_left) p.(problem_right)) as [same|different].
  { exact (Some (RetainedDecision (ConvSuccess (reflexivity_conversion p.(problem_left_typed) same)))). }
  destruct p.(problem_kind) eqn:kind.
  - destruct (Sort.is_sprop p.(problem_sort)) eqn:nonproof.
    + refine (Some (RetainedDecision (ConvSuccess _))). pose proof p.(problem_left_typed) as [ht].
      pose proof p.(problem_right_typed) as [hu]. pose proof p.(problem_type_sorted) as [hs]. apply sq.
      apply cumul_PI; try assumption. exists p.(problem_sort). exact (hs, box (sprop_relevance _ nonproof)).
    + pose (compare_heads := fun retained_guards =>
        @compare_head_pair_mapped option (fun P Q f x => option_map f x)
        (fun P x => Some x) (guarded_head_step_using retained_guards) true
        p.(problem_context) p.(problem_left) p.(problem_type) p.(problem_sort)
        (fun left right hl hr trace => try_retained_value_step retained_guards p (later retained_guards) supported
          nonproof kind hl hr trace)
        p.(problem_left) p.(problem_right) p.(problem_left_typed) p.(problem_right_typed)
        p.(problem_type_sorted) (sq (C.dn_red_refl Σ _ _))
        (Acc_intro_generator 1000
          (view_head_pair_well_founded _ _ _ p.(problem_type_sorted) nonproof)
          (p.(problem_left), p.(problem_right)))).
      destruct (match p.(problem_left), p.(problem_right) with
        | tProj _ _ _ _ (tConstruct _ _ _ _), tProj _ _ _ _ (tConstruct _ _ _ _) => true
        | _, _ => false end) eqn:projection_pair.
      { exact (option_map (fun answer => RetainedDecision answer) (compare_heads guards)). }
      destruct (bilateral_ordinary_head_step _ p.(problem_left_typed)) as [[u [step judgement]]|].
      { exact (option_map (fun answer => RetainedDecision answer)
          (try_compare_retained_left_step p (later guards) supported nonproof u step judgement)). }
      pose (retained_guards := try_cache_retained_source_guard guards p (later guards) supported nonproof).
      destruct (guarded_head_search_using retained_guards p.(problem_context) p.(problem_left)
        p.(problem_type) p.(problem_left_typed)) as [[u [step judgement]]|].
      { exact (option_map (fun answer => RetainedDecision answer)
          (try_compare_retained_left_step p (later retained_guards) supported nonproof u step judgement)). }
      exact (option_map (fun answer => RetainedDecision answer) (compare_heads retained_guards)).
  - destruct (Sort.is_sprop p.(problem_sort)) eqn:nonproof; [exact None|].
    destruct (try_retained_neutral guards p (later guards) supported nonproof
      ltac:(intro impossible; rewrite kind in impossible; discriminate impossible)
      ltac:(intro impossible; rewrite kind in impossible; discriminate impossible)
      ltac:(intro impossible; rewrite kind in impossible; discriminate impossible)
      p.(problem_left_typed) p.(problem_right_typed) (sq (C.dn_red_refl Σ _ _)))
      as [[yes|[error no]]|]; [| |exact None].
    + exact (Some (RetainedDecision (ConvSuccess yes))).
    + exact (Some (RetainedHeadMismatch kind error no)).
Defined.

Definition try_solve_view_problem :=
  @Fix _ view_problem_retained_lt
    (Acc_intro_generator 1000 view_problem_retained_well_founded)
    (fun p => view_problem_supported p -> typed_view_attempt -> option (retained_view_result p))
    try_retained_problem_body.

Definition try_product_components_with_origins
    {Γ na sa sb dom cod na' sa' sb' dom' cod' T}
    (hl : ∥ typing Σ Γ (tProd na sa sb dom cod) T ∥)
    (hr : ∥ typing Σ Γ (tProd na' sa' sb' dom' cod') T ∥)
    {Δ R} (own : ∥ typing Σ Δ (tProd na' sa' sb' dom' cod') R ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (compare : forall q (origin : view_problem_origin q),
      product_request_component Γ na sa sb dom cod q ->
      product_origin_component Δ na' sa' sb' dom' cod' q origin -> option (view_problem_result q)) :
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv
      (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') T ∥)).
Proof.
  pose (qD := {| problem_context := Γ; problem_left := dom; problem_right := dom';
    problem_type := tSort sa; problem_sort := Sort.super sa; problem_kind := CompareValue;
    problem_left_typed := prod_domain wfΣ hl;
    problem_right_typed := prod_right_domain wfΣ hr sortsA wsA;
    problem_type_sorted := sort_of_sort_typing (typing_context hl) wsA |}).
  pose (oD := @Build_view_problem_origin qD Δ (tSort sa') (Sort.super sa')
    (prod_domain wfΣ own) (sort_of_sort_typing (typing_context (prod_domain wfΣ own)) wsA') contexts (origin_sorts_super sortsA)).
  destruct (compare qD oD ltac:(left; reflexivity) ltac:(left; reflexivity)) as [[domains|e no]|]; [| |exact None].
  2: { refine (Some (ConvError (original_error (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') e) _)).
       intro converted. exact (no (prod_domains_conversion_inverse hl hr sortsA converted)). }
  pose (qC := {| problem_context := Γ ,, vass na sa dom;
    problem_left := cod; problem_right := cod';
    problem_type := tSort sb; problem_sort := Sort.super sb; problem_kind := CompareValue;
    problem_left_typed := prod_codomain wfΣ hl;
    problem_right_typed := prod_right_codomain wfΣ hr (prod_binder wfΣ hl)
      annots sortsA sortsB wsB domains;
    problem_type_sorted := sort_of_sort_typing (typing_context (prod_codomain wfΣ hl)) wsB |}).
  pose (oC := @Build_view_problem_origin qC (Δ ,, vass na' sa' dom') (tSort sb') (Sort.super sb')
    (prod_codomain wfΣ own) (sort_of_sort_typing (typing_context (prod_codomain wfΣ own)) wsB')
    (origin_contexts_vass Γ Δ na na' sa sa' dom dom' contexts (typing_context (prod_codomain wfΣ hl)) (typing_context (prod_codomain wfΣ own)) (map_squash chain_of_conversion domains)) (origin_sorts_super sortsB)).
  destruct (compare qC oC ltac:(right; reflexivity) ltac:(right; reflexivity)) as [[codomains|e no]|]; [| |exact None].
  2: { refine (Some (ConvError (original_error (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') e) _)).
       intro converted. exact (no (prod_codomains_conversion_inverse hl hr annots sortsA sortsB converted)). }
  exact (Some (ConvSuccess (prod_conversion wfΣ hl annots sortsA wsA' sortsB wsB' domains codomains))).
Defined.

Definition try_compare_origin_products (parent : origin_view_problem)
    na sa sb dom cod na' sa' sb' dom' cod' S S'
    (type_shape : parent.(origin_request).(problem_type) = tSort S)
    (own_shape : parent.(request_origin).(origin_type) = tSort S')
    (left_shape : parent.(origin_request).(problem_left) = tProd na sa sb dom cod)
    (right_shape : parent.(origin_request).(problem_right) = tProd na' sa' sb' dom' cod')
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite left_shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
 assert (left_supported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
 assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 assert (traceL : ∥ C.whred Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) (tProd na sa sb dom cod) ∥).
 { rewrite <- left_shape. exact (sq (C.dn_red_refl Σ _ _)). }
 assert (traceR : ∥ C.whred Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) (tProd na' sa' sb' dom' cod') ∥).
 { rewrite <- right_shape. exact (sq (C.dn_red_refl Σ _ _)). }
 assert (select : forall q (o : view_problem_origin q),
   product_request_component parent.(origin_request).(problem_context) na sa sb dom cod q ->
   product_origin_component parent.(request_origin).(origin_context) na' sa' sb' dom' cod' q o ->
   origin_forest_lt {| origin_request := q; request_origin := o |} parent).
 { intros q o left right. apply (origin_forest_components_lower _ parent supported).
   - exact (retained_product_component_lower parent.(origin_request) na sa sb dom cod S
       value type_shape nonproof traceL left_supported q left).
   - exact (retained_product_component_lower (origin_problem parent.(request_origin))
       na' sa' sb' dom' cod' S' value own_shape own_nonproof traceR right_supported
       (origin_problem o) (product_origin_component_intrinsic _ _ _ _ _ _ q o right)). }
 pose (answer := try_product_components_with_origins ht hu own parent.(request_origin).(origin_contexts)
   annots sortsA wsA wsA' sortsB wsB wsB'
   (fun q o left right => option_map (retained_value_decision q (product_request_value _ _ _ _ _ _ q left))
     (later {| origin_request := q; request_origin := o |} (select q o left right)))).
 destruct answer as [[yes|error no]|]; [| |exact None].
 - refine (Some (ConvSuccess _)). rewrite left_shape, right_shape. exact yes.
 - refine (Some (ConvError error _)). intro converted. apply no. now rewrite <- left_shape, <- right_shape.
Defined.

Definition try_application_components_with_origins
    {Γ na sa sb dom cod f a na' sa' sb' dom' cod' f' a' T}
    (hl : ∥ typing Σ Γ (tApp na sa sb dom cod f a) T ∥)
    (hr : ∥ typing Σ Γ (tApp na' sa' sb' dom' cod' f' a') T ∥)
    {Δ R} (own : ∥ typing Σ Δ (tApp na' sa' sb' dom' cod' f' a') R ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (compare : forall q (origin : view_problem_origin q),
      application_request_component Γ na sa sb dom cod f a q ->
      application_origin_component Δ na' sa' sb' dom' cod' f' a' q origin -> option (retained_view_result q))
: option (neutral_comparison_result Γ
      (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T).
Proof.
  pose (qD := {| problem_context := Γ; problem_left := dom; problem_right := dom';
    problem_type := tSort sa; problem_sort := Sort.super sa; problem_kind := CompareValue;
    problem_left_typed := app_domain wfΣ hl;
    problem_right_typed := app_right_domain wfΣ hr sortsA wsA;
    problem_type_sorted := sort_of_sort_typing (typing_context hl) wsA |}).
  pose (oD := @Build_view_problem_origin qD
    (Δ)
    (tSort sa')
    (Sort.super sa')
    (app_domain wfΣ own)
    (sort_of_sort_typing (typing_context (app_domain wfΣ own)) wsA')
    (contexts) (origin_sorts_super sortsA)).
  destruct (option_map (retained_value_decision qD eq_refl) (compare qD oD ltac:(right; left; reflexivity) ltac:(right; left; reflexivity))) as [[domains|e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (recursive_application_domains qD.(problem_left_typed) qD.(problem_right_typed) agreement)))). }
  pose (qC := {| problem_context := Γ ,, vass na sa dom;
    problem_left := cod; problem_right := cod';
    problem_type := tSort sb; problem_sort := Sort.super sb; problem_kind := CompareValue;
    problem_left_typed := app_codomain wfΣ hl;
    problem_right_typed := app_right_codomain wfΣ hr (app_binder wfΣ hl) annots
      sortsA sortsB wsB domains;
    problem_type_sorted := sort_of_sort_typing (typing_context (app_codomain wfΣ hl)) wsB |}).
  pose (oC := @Build_view_problem_origin qC
    (Δ ,, vass na' sa' dom')
    (tSort sb')
    (Sort.super sb')
    (app_codomain wfΣ own)
    (sort_of_sort_typing (typing_context (app_codomain wfΣ own)) wsB')
    (origin_contexts_vass Γ Δ na na' sa sa' dom dom' contexts (typing_context (app_codomain wfΣ hl)) (typing_context (app_codomain wfΣ own)) (map_squash chain_of_conversion domains)) (origin_sorts_super sortsB)).
  destruct (option_map (retained_value_decision qC eq_refl) (compare qC oC ltac:(right; right; left; reflexivity) ltac:(right; right; left; reflexivity))) as [[codomains|e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (recursive_application_codomains qC.(problem_left_typed) qC.(problem_right_typed) agreement)))). }
  pose (qH := {| problem_context := Γ; problem_left := f; problem_right := f';
    problem_type := tProd na sa sb dom cod;
    problem_sort := Sort.sort_of_product sa sb; problem_kind := CompareNeutral;
    problem_left_typed := app_head wfΣ hl;
    problem_right_typed := app_right_head wfΣ hr (app_binder wfΣ hl) (app_codomain wfΣ hl)
      annots sortsA wsA' sortsB wsB' domains codomains;
    problem_type_sorted := app_product_sorting wfΣ hl |}).
  pose (oH := @Build_view_problem_origin qH
    (Δ)
    (tProd na' sa' sb' dom' cod')
    (Sort.sort_of_product sa' sb')
    (app_head wfΣ own)
    (app_product_sorting wfΣ own)
    (contexts) (origin_sorts_product sortsA sortsB)).
  destruct (compare qH oH ltac:(left; reflexivity) ltac:(left; reflexivity)) as [[decision|neutral e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (fst (snd (recursive_application_components agreement)))))). }
  destruct decision as [heads|e no]; [|exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (application_head_conversion_of_agreement agreement))))].
  pose (qA := {| problem_context := Γ; problem_left := a; problem_right := a';
    problem_type := dom; problem_sort := sa; problem_kind := CompareValue;
    problem_left_typed := app_argument wfΣ hl;
    problem_right_typed := app_right_argument wfΣ hr (app_domain wfΣ hl) domains;
    problem_type_sorted := app_domain wfΣ hl |}).
  pose (oA := @Build_view_problem_origin qA
    (Δ)
    (dom')
    (sa')
    (app_argument wfΣ own)
    (app_domain wfΣ own)
    (contexts) (origin_sorts_compare sortsA)).
  destruct (option_map (retained_value_decision qA eq_refl) (compare qA oA ltac:(right; right; right; reflexivity) ltac:(right; right; right; reflexivity))) as [[arguments|e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (snd (snd (recursive_application_components agreement)))))). }
  exact (Some (inl (app_conversion wfΣ hl annots sortsA wsA' sortsB wsB'
    domains codomains heads arguments))).
Defined.


Definition try_compare_origin_value_application (guards : typed_view_attempt) (parent : origin_view_problem)
    na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
    (left_shape : parent.(origin_request).(problem_left) = tApp na sa sb dom cod f arg)
    (right_shape : parent.(origin_request).(problem_right) = tApp na' sa' sb' dom' cod' f' arg')
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 destruct (PCUICNormalSyntax.isFixApp f) eqn:nonfix; [exact None|].
 destruct (PCUICNormalSyntax.isFixApp f') eqn:nonfix'; [exact None|].
 destruct (decide_positive_type_typed_using guards parent.(origin_request).(problem_type_sorted))
   as [positive|]; [|exact None].
 destruct (decide_positive_type_typed_using guards parent.(request_origin).(origin_type_sorted))
   as [own_positive|]; [|exact None].
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite left_shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
 destruct (guarded_neutral_head_typed_using guards _ ht)
   as [neutralL|]; [|exact None].
 destruct (guarded_neutral_head_typed_using guards _ own)
   as [neutralOwn|]; [|exact None].
 destruct (guarded_neutral_head_typed_using guards _ hu)
   as [neutralCommon|]; [|exact None].
 pose (select := origin_application_select parent na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
   left_shape right_shape neutralL neutralOwn nonfix nonfix'
   (fun _ => nonproof) (fun _ => positive) (fun _ => own_positive) supported).
 destruct (try_application_components_with_origins ht hu own parent.(request_origin).(origin_contexts)
   annots sortsA wsA wsA' sortsB wsB wsB'
   (fun q origin left right => later {| origin_request := q; request_origin := origin |}
      (select q origin left right))) as [[yes|[error no]]|]; [| |exact None].
 - refine (Some (ConvSuccess _)). rewrite left_shape, right_shape. exact yes.
 - refine (Some (ConvError error _)). intro converted. apply no.
   destruct positive as [positive]. rewrite left_shape, right_shape in converted.
   exact (neutral_conversion_agreement positive neutralL neutralCommon converted).
Defined.

Definition try_origin_value_application_optional (guards : typed_view_attempt) (parent : origin_view_problem)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_left) as t return parent.(origin_request).(problem_left) = t -> _ with
 | tApp na sa sb dom cod f arg => fun left_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return parent.(origin_request).(problem_right) = t -> _ with
 | tApp na' sa' sb' dom' cod' f' arg' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 destruct (binder_sorts_agree na sa sb na' sa' sb')
   as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|]; [|exact None].
 exact (try_compare_origin_value_application guards parent na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
   left_shape right_shape annots sortsA wsA wsA' sortsB wsB wsB' value nonproof supported later).
Defined.

Definition try_compare_origin_left_step parent
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) u
    (step : ∥ C.whred1 Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) u ∥)
    (judgement : ∥ typing Σ parent.(origin_request).(problem_context) u parent.(origin_request).(problem_type) *
      cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
        parent.(origin_request).(problem_left) u parent.(origin_request).(problem_type) ∥) :
  option (view_problem_result parent.(origin_request)).
Proof.
 pose (typed := map_squash fst judgement). pose (converted := map_squash snd judgement).
 pose (child := origin_after_left_step parent u typed).
 destruct (option_map (retained_value_decision child.(origin_request) eq_refl)
   (later child (origin_after_left_step_lower parent u typed step converted value nonproof supported))) as [[yes|error no]|]; [| |exact None].
 - refine (Some (ConvSuccess _)). destruct wfΣ as [w], converted as [converted], yes as [yes].
   pose proof parent.(origin_request).(problem_left_typed) as [subject]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) subject)|exact converted|exact yes].
 - refine (Some (ConvError (original_error parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) error) _)).
   intro yes. apply no. destruct wfΣ as [w], typed as [subject], converted as [converted], yes as [yes]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) subject)| |exact yes]. now apply cumul_Sym.
Defined.

Definition try_compare_origin_right_step parent
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) u
    (step : ∥ C.whred1 Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) u ∥)
    (judgement : ∥ typing Σ parent.(request_origin).(origin_context) u parent.(request_origin).(origin_type) *
      cumulSpec0 typing Σ parent.(request_origin).(origin_context) Conv
        parent.(origin_request).(problem_right) u parent.(request_origin).(origin_type) ∥) :
  option (view_problem_result parent.(origin_request)).
Proof.
 pose (typed := map_squash fst judgement). pose (converted := map_squash snd judgement).
 pose (child := origin_after_right_step parent u typed converted).
 destruct (option_map (retained_value_decision child.(origin_request) eq_refl)
   (later child (origin_after_right_step_lower parent u typed converted step value nonproof supported))) as [[yes|error no]|]; [| |exact None].
 - refine (Some (ConvSuccess _)). pose proof (origin_conversion_common parent.(request_origin) u converted) as [common].
   destruct wfΣ as [w], yes as [yes]. pose proof parent.(origin_request).(problem_left_typed) as [subject]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) subject)|exact yes|]. now apply cumul_Sym.
 - refine (Some (ConvError (original_error parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) error) _)).
   intro yes. apply no. pose proof (origin_conversion_common parent.(request_origin) u converted) as [common].
   destruct wfΣ as [w], yes as [yes]. pose proof parent.(origin_request).(problem_left_typed) as [subject]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) subject)|exact yes|exact common].
Defined.

Definition try_inspect_origin_left_guard (otherwise : typed_view_attempt) parent
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (supported : origin_forest_supported parent)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false) :
 option (({ u : term & ∥ C.whred1 Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) u ∥ *
   ∥ typing Σ parent.(origin_request).(problem_context) u parent.(origin_request).(problem_type) *
     cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv parent.(origin_request).(problem_left) u
       parent.(origin_request).(problem_type) ∥ }) + typed_view_attempt).
Proof.
 destruct (find_retained_guard_query parent.(origin_request).(problem_context) parent.(origin_request).(problem_left)
   parent.(origin_request).(problem_type) parent.(origin_request).(problem_left_typed)) as [found|]; [|exact None].
 pose (query := singleton_guard_problem found.(rq_view) found.(rq_typed)).
 pose (child := origin_own_request query).
 pose (lower := origin_left_guard_lower parent found.(rq_view) found.(rq_position) found.(rq_typed) nonproof supported).
 pose (answer := match otherwise query.(problem_context) query.(problem_left) query.(problem_right) query.(problem_type)
   query.(problem_sort) query.(problem_left_typed) query.(problem_right_typed) query.(problem_type_sorted) with
 | Some known => Some known
 | None => option_map (retained_value_decision query eq_refl) (later child lower) end).
 destruct answer as [answer|]; [|exact None].
 pose (guards := cached_guard_attempt query answer otherwise).
 destruct (guarded_head_search_using guards parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) parent.(origin_request).(problem_type) parent.(origin_request).(problem_left_typed))
   as [step|]; [exact (Some (inl step))|exact (Some (inr guards))].
Defined.

Definition try_inspect_origin_right_guard (otherwise : typed_view_attempt) parent
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (supported : origin_forest_supported parent)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false) :
 option (({ u : term & ∥ C.whred1 Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) u ∥ *
   ∥ typing Σ parent.(request_origin).(origin_context) u parent.(request_origin).(origin_type) *
     cumulSpec0 typing Σ parent.(request_origin).(origin_context) Conv parent.(origin_request).(problem_right) u
       parent.(request_origin).(origin_type) ∥ }) + typed_view_attempt).
Proof.
 destruct (find_retained_guard_query parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)
   parent.(request_origin).(origin_type) parent.(request_origin).(origin_right_typed)) as [found|]; [|exact None].
 pose (query := singleton_guard_problem found.(rq_view) found.(rq_typed)).
 pose (child := origin_own_request query).
 pose (lower := origin_right_guard_lower parent found.(rq_view) found.(rq_position) found.(rq_typed) nonproof supported).
 pose (answer := match otherwise query.(problem_context) query.(problem_left) query.(problem_right) query.(problem_type)
   query.(problem_sort) query.(problem_left_typed) query.(problem_right_typed) query.(problem_type_sorted) with
 | Some known => Some known
 | None => option_map (retained_value_decision query eq_refl) (later child lower) end).
 destruct answer as [answer|]; [|exact None].
 pose (guards := cached_guard_attempt query answer otherwise).
 destruct (guarded_head_search_using guards parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) parent.(request_origin).(origin_type) parent.(request_origin).(origin_right_typed))
   as [step|]; [exact (Some (inl step))|exact (Some (inr guards))].
Defined.

(** Function bodies retain each source's own product and binder context.
    Conversion relates their annotations; guard queries beneath eta expansion
    descend on the original certificates. *)
Lemma retained_function_body_lower parent na sa sb dom cod shape
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (head : ∥ C.whnf Σ parent.(problem_context) parent.(problem_left) ∥)
    (supported : view_problem_supported parent) :
  view_problem_retained_lt (function_body_problem parent na sa sb dom cod shape) parent.
Proof.
 split; [exact supported|]. intros certificate represented.
 destruct parent as [Γ t u A s kind ht hu hs]. cbn in *. subst A kind.
 destruct represented as [[sl [nl [nAl [normal [rel ->]]]]]|[S [impossible rest]]];
   [|discriminate impossible].
 destruct (retained_function_body Γ t t na sa sb dom cod sl nl nAl
   normal (eq_trans rel nonproof) (sq (C.dn_red_refl Σ Γ t)) head)
   as [body [bodyType [derivation smaller]]].
 exists (pack_comparison_certificate derivation). split; [|exact smaller].
 left. exists sb, body, bodyType, derivation. split; reflexivity.
Qed.

(** Two types of one term are related only up to lifts: the request's type
    and the origin's own type are joined by a chain (TO_REVIEW 1.12, note 32). *)
Lemma origin_assigned_type_chain {p} (origin : view_problem_origin p) :
 ∥ Chain Σ p.(problem_context) p.(problem_type) origin.(origin_type) ∥.
Proof.
 pose proof p.(problem_right_typed) as [right].
 pose proof (origin_typed_common origin) as [own].
 destruct wfΣ as [w]. exact (sq (typing_unique w _ _ _ _ right own)).
Qed.

Lemma prod_sort_of_typing {Γ na sa sb A B S} :
 wf Σ -> typing Σ Γ (tProd na sa sb A B) (tSort S) ->
 compare_sort Σ Conv S (Sort.sort_of_product sa sb).
Proof.
 intros w h.
 assert (parts : lift_typing typing Σ Γ (j_vass_s na A sa) ×
   typing Σ (Γ ,, vass na sa A) B (tSort sb)).
 { (* the components do not depend on the type, which lifts may change *)
   clear -h. remember (tSort S) as T eqn:type. clear type.
   depind h; eauto. }
 destruct parts as [hA hB], hNorm as [normalizes], hInj as [injective].
 exact (sort_of_type_compare w normalizes injective h (type_Prod _ _ _ _ _ _ _ hA hB)).
Qed.

Lemma origin_function_components parent na sa sb dom cod na' sa' sb' dom' cod'
    (shape : parent.(origin_request).(problem_type) = tProd na sa sb dom cod)
    (own_shape : parent.(request_origin).(origin_type) = tProd na' sa' sb' dom' cod') :
 (∥ Chain Σ parent.(origin_request).(problem_context) dom dom' ∥) *
 (∥ Chain Σ (parent.(origin_request).(problem_context) ,, vass na sa dom) cod cod' ∥).
Proof.
 pose proof parent.(origin_request).(problem_type_sorted) as [sorted]. rewrite shape in sorted.
 pose proof (origin_assigned_type_chain parent.(request_origin)) as [chained].
 rewrite shape, own_shape in chained.
 destruct wfΣ as [w], hNorm as [normalizes], hInj as [injective].
 destruct (chain_product_collapse w normalizes injective sorted chained) as [domains _].
 split; apply sq.
 - exact domains.
 - exact (chain_product_codomains w normalizes injective sorted chained).
Qed.

(** At equal domain sorts the chained domains convert. *)
Lemma origin_function_domains parent na sa sb dom cod na' sa' sb' dom' cod'
    (shape : parent.(origin_request).(problem_type) = tProd na sa sb dom cod)
    (own_shape : parent.(request_origin).(origin_type) = tProd na' sa' sb' dom' cod')
    (sortsA : compare_sort Σ Conv sa sa') :
 ∥ cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv dom dom' (tSort sa) ∥.
Proof.
 pose proof (origin_function_components parent na sa sb dom cod na' sa' sb' dom' cod' shape own_shape).1
   as [domains].
 pose proof parent.(origin_request).(problem_type_sorted) as sorted. rewrite shape in sorted.
 pose proof (origin_sorted_common parent.(request_origin)) as ownSorted. rewrite own_shape in ownSorted.
 pose proof (prod_domain wfΣ sorted) as [hA]. pose proof (prod_domain wfΣ ownSorted) as [hA'].
 destruct wfΣ as [w], hNorm as [normalizes], hInj as [injective], hComparison as [heads].
 exact (sq (chain_conversion_at_sort w normalizes injective heads domains hA hA'
   (proj2 (normal_sort_eqb_spec _ _ _) sortsA))).
Qed.

(** Eta expansions of one function at two chained products convert at the
    left codomain: the codomains are compared up to lifts. *)
Lemma eta_expansion_chained {Γ na sa sb A B na' sa' sb' A' B' u s s'}
    (sorted : ∥ typing Σ Γ (tProd na sa sb A B) (tSort s) ∥)
    (ownSorted : ∥ typing Σ Γ (tProd na' sa' sb' A' B') (tSort s') ∥)
    (typed : ∥ typing Σ Γ u (tProd na sa sb A B) ∥)
    (ownTyped : ∥ typing Σ Γ u (tProd na' sa' sb' A' B') ∥)
    (annots : eq_binder_annot na na')
    (domains : ∥ Chain Σ Γ A A' ∥)
    (codomains : ∥ Chain Σ (Γ ,, vass na sa A) B B' ∥) :
 ∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv
   (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0))
   (tApp na' sa' sb' (lift0 1 A') (lift 1 1 B') (lift0 1 u) (tRel 0)) B ∥.
Proof.
 pose proof (eta_expansion_typing wfΣ sorted typed) as [body].
 destruct wfΣ as [w], sorted as [sorted0], ownSorted as [ownSorted0], ownTyped as [ownTyped0],
   domains as [domains0], codomains as [codomains0].
 pose proof (inv := inversion_tApp (wfΣ := w) body).
 pose proof (typing_wf_local (inversion_tProd (wfΣ := w) sorted0).2) as hwext.
 pose proof (typing_wf_local sorted0) as hwΓ.
 pose proof (PCUICWeakeningTyp.weakening Σ Γ [vass na sa A] _ _ w hwext ownTyped0) as hf'.
 pose proof (PCUICWeakeningTyp.weakening Σ Γ [vass na sa A] _ _ w hwext ownSorted0) as hP'.
 cbn in hf', hP'.
 pose proof (inversion_tProd (wfΣ := w) hP') as [hj' hB'].
 pose proof (chain_weakening w (Γ' := []) (Γ'' := [vass na sa A]) hwext domains0) as domainLift.
 pose proof (chain_weakening w (Γ' := [vass na sa A]) (Γ'' := [vass na sa A]) hwext codomains0) as codomainLift.
 cbn in domainLift, codomainLift.
 apply sq. eapply (conv_retarget (wfΣ := w)); [|exact body].
 exact (EC.app_chain_conversion w hf' hj' hB' inv.1 inv.2.1 annots
   domainLift codomainLift
   (cumul_Refl typing Σ _ Conv _ _ inv.2.2.1) (cumul_Refl typing Σ _ Conv _ _ inv.2.2.2)).
Qed.

Definition origin_function_annotation parent na sa sb dom cod na' sa' sb' dom' cod'
    (shape : parent.(origin_request).(problem_type) = tProd na sa sb dom cod)
    (own_shape : parent.(request_origin).(origin_type) = tProd na' sa' sb' dom' cod')
    (annots : eq_binder_annot na na')
    (sortsA : relevance_of_sort sa = relevance_of_sort sa') :
 ∥ cumulSpec0 typing Σ (parent.(origin_request).(problem_context) ,, vass na sa dom) Conv
   (tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 parent.(origin_request).(problem_right)) (tRel 0))
   (tApp na' sa' sb' (lift0 1 dom') (lift 1 1 cod') (lift0 1 parent.(origin_request).(problem_right)) (tRel 0)) cod ∥.
Proof.
 pose proof parent.(origin_request).(problem_type_sorted) as sorted.
 pose proof parent.(origin_request).(problem_right_typed) as typed. rewrite shape in sorted, typed.
 pose proof (origin_sorted_common parent.(request_origin)) as ownSorted. rewrite own_shape in ownSorted.
 pose proof (origin_typed_common parent.(request_origin)) as ownTyped. rewrite own_shape in ownTyped.
 exact (eta_expansion_chained sorted ownSorted typed ownTyped annots
   (origin_function_components parent na sa sb dom cod na' sa' sb' dom' cod' shape own_shape).1
   (origin_function_components parent na sa sb dom cod na' sa' sb' dom' cod' shape own_shape).2).
Qed.

Definition origin_function_body (parent : origin_view_problem) na sa sb dom cod na' sa' sb' dom' cod'
    (shape : parent.(origin_request).(problem_type) = tProd na sa sb dom cod)
    (own_shape : parent.(request_origin).(origin_type) = tProd na' sa' sb' dom' cod')
    (annots : eq_binder_annot na na')
    (sortsA : relevance_of_sort sa = relevance_of_sort sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : relevance_of_sort sb = relevance_of_sort sb') (wsB' : wf_sort Σ sb') : origin_view_problem.
Proof.
 pose (p := parent.(origin_request)).
 pose (base := function_body_problem p na sa sb dom cod shape).
 pose (annotation := origin_function_annotation parent na sa sb dom cod na' sa' sb' dom' cod' shape own_shape
   annots sortsA).
 assert (rightTyped : ∥ typing Σ (p.(problem_context) ,, vass na sa dom)
   (tApp na' sa' sb' (lift0 1 dom') (lift 1 1 cod') (lift0 1 p.(problem_right)) (tRel 0)) cod ∥).
 { destruct annotation as [annotation], wfΣ as [w]. exact (sq (cumul_typing w _ Conv _ _ _ annotation).2). }
 pose (q := {| problem_context := base.(problem_context); problem_left := base.(problem_left);
   problem_right := tApp na' sa' sb' (lift0 1 dom') (lift 1 1 cod') (lift0 1 p.(problem_right)) (tRel 0);
   problem_type := cod; problem_sort := sb; problem_kind := CompareValue;
   problem_left_typed := base.(problem_left_typed); problem_right_typed := rightTyped;
   problem_type_sorted := base.(problem_type_sorted) |}).
 refine {| origin_request := q; request_origin := @Build_view_problem_origin q
   (parent.(request_origin).(origin_context) ,, vass na' sa' dom') cod' sb' _ _ _ sortsB |}.
 - pose proof parent.(request_origin).(origin_right_typed) as typed.
   pose proof parent.(request_origin).(origin_type_sorted) as sorted. rewrite own_shape in typed, sorted.
   exact (eta_expansion_typing wfΣ sorted typed).
 - pose proof parent.(request_origin).(origin_type_sorted) as sorted. rewrite own_shape in sorted.
   exact (eta_codomain wfΣ sorted).
 - pose proof parent.(request_origin).(origin_type_sorted) as sorted. rewrite own_shape in sorted.
   exact (origin_contexts_vass _ _ na na' sa sa' dom dom' parent.(request_origin).(origin_contexts)
     (typing_context base.(problem_left_typed)) (typing_context (eta_codomain wfΣ sorted))
     (origin_function_components parent na sa sb dom cod na' sa' sb' dom' cod' shape own_shape).1).
Defined.

Lemma origin_function_body_lower parent na sa sb dom cod na' sa' sb' dom' cod' shape own_shape
    annots sortsA wsA wsA' sortsB wsB'
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (left_head : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
    (right_head : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
    (supported : origin_forest_supported parent) :
  origin_forest_lt (origin_function_body parent na sa sb dom cod na' sa' sb' dom' cod' shape own_shape
    annots sortsA wsA wsA' sortsB wsB') parent.
Proof.
 assert (left_supported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
 assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 apply (origin_forest_components_lower _ parent supported).
 - pose proof (retained_function_body_lower parent.(origin_request) na sa sb dom cod shape
     value nonproof left_head left_supported) as [support select].
   split; [exact support|]. intros certificate represented.
   destruct (select certificate represented) as [child [rep smaller]].
   exists child. split; [|exact smaller].
   eapply view_problem_represents_same_left; [|exact rep]. reflexivity.
 - pose proof (retained_function_body_lower (origin_problem parent.(request_origin))
     na' sa' sb' dom' cod' own_shape value own_nonproof right_head right_supported) as [support select].
   split; [exact support|]. intros certificate represented.
   destruct (select certificate represented) as [child [rep smaller]].
   exists child. split; [|exact smaller].
   eapply view_problem_represents_same_left; [|exact rep]. reflexivity.
Qed.

Definition try_compare_origin_function (guards : typed_view_attempt) parent na sa sb dom cod na' sa' sb' dom' cod'
    (shape : parent.(origin_request).(problem_type) = tProd na sa sb dom cod)
    (own_shape : parent.(request_origin).(origin_type) = tProd na' sa' sb' dom' cod')
    (annots : eq_binder_annot na na')
    (sortsA : relevance_of_sort sa = relevance_of_sort sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : relevance_of_sort sb = relevance_of_sort sb') (wsB' : wf_sort Σ sb')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 destruct (guarded_whnf_head_using guards parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) parent.(origin_request).(problem_left_typed)) as [hl|]; [|exact None].
 destruct (guarded_whnf_head_using guards parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) parent.(request_origin).(origin_right_typed)) as [hr|]; [|exact None].
 pose (query := origin_function_body parent na sa sb dom cod na' sa' sb' dom' cod' shape own_shape
   annots sortsA wsA wsA' sortsB wsB').
 destruct (later query (origin_function_body_lower parent na sa sb dom cod na' sa' sb' dom' cod' shape own_shape
   annots sortsA wsA wsA' sortsB wsB' value nonproof hl hr supported)) as [answer|]; [|exact None].
 pose proof parent.(origin_request).(problem_left_typed) as ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu.
 pose proof parent.(origin_request).(problem_type_sorted) as hs. rewrite shape in ht, hu, hs.
 pose (annotation := origin_function_annotation parent na sa sb dom cod na' sa' sb' dom' cod' shape own_shape
   annots sortsA).
 destruct (retained_value_decision query.(origin_request) eq_refl answer) as [bodies|error no].
 - refine (Some (ConvSuccess _)). rewrite shape.
   apply (eta_fun_conversion wfΣ hs ht hu).
   destruct bodies as [bodies], annotation as [annotation], wfΣ as [w].
   pose proof (eta_expansion_typing (Σ := Σ) (sq w) hs ht) as [bodyTyped]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) bodyTyped)|exact bodies|].
   now apply cumul_Sym.
 - refine (Some (ConvError (original_error parent.(origin_request).(problem_left)
     parent.(origin_request).(problem_right) error) _)).
   intro converted. apply no. rewrite shape in converted.
   pose proof (eta_fun_conversion_inverse wfΣ hs ht hu converted) as [bodyConv].
   destruct annotation as [annotation], wfΣ as [w].
   pose proof (eta_expansion_typing (Σ := Σ) (sq w) hs ht) as [bodyTyped]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := w) bodyTyped)|exact bodyConv|exact annotation].
Defined.

Definition try_origin_function_optional (guards : typed_view_attempt) (parent : origin_view_problem)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_type) as T return parent.(origin_request).(problem_type) = T -> _ with
 | tProd na sa sb dom cod => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as T return parent.(request_origin).(origin_type) = T -> _ with
 | tProd na' sa' sb' dom' cod' => fun own_shape => _ | _ => fun _ => None end eq_refl).
 destruct (binder_relevance_agree na sa sb na' sa' sb')
   as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|]; [|exact None].
 exact (try_compare_origin_function guards parent na sa sb dom cod na' sa' sb' dom' cod' shape own_shape
   annots sortsA wsA wsA' sortsB wsB' value nonproof supported later).
Defined.

(** A right argument keeps its original assigned type, even after the common
    telescope has been moved by preceding conversions. *)
Record retained_argument (parent : view_problem) (Γ : context) (target : term) : Type := {
  retained_argument_type : term;
  retained_argument_sort : sort;
  retained_argument_typed : ∥ typing Σ Γ target retained_argument_type ∥;
  retained_argument_sorted : ∥ typing Σ Γ retained_argument_type (tSort retained_argument_sort) ∥;
  retained_argument_lower : forall q,
    (q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort), q.(problem_kind)) =
    (Γ, target, retained_argument_type, retained_argument_sort, CompareValue) ->
    view_problem_retained_lt q parent
}.

Arguments retained_argument_type {parent Γ target} _.
Arguments retained_argument_sort {parent Γ target} _.
Arguments retained_argument_typed {parent Γ target} _.
Arguments retained_argument_sorted {parent Γ target} _.
Arguments retained_argument_lower {parent Γ target} _ _ _.

Fixpoint find_retained_argument_prefix parent Γ target wanted Δ tel s args
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s Δ Δ ∥)
    (hwf : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥)
    (typed : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥)
    (covered : retained_args_covered parent Γ args (subst_telescope s 0 tel))
    (supported : view_problem_supported parent) {struct tel} :
  option (sigT (fun argument : retained_argument parent Γ target =>
    normal_sort_eqb Σ wanted argument.(retained_argument_sort) = true)).
Proof.
 destruct tel as [|decl tel]; [exact None|].
 pose (support := retained_telescope_support Γ parent).
 pose proof (current := ctx_inst_cons_move typed).
 pose proof (cover := telescope_covered_cons_move support s decl tel args covered).
 destruct decl as [na [body|] T sd].
 - refine (find_retained_argument_prefix parent Γ target wanted (Δ ,, vdef na sd body T) tel
     (subst0 s body :: s) args
     (prefix_extend_def wfΣ hsub (prefix_head_let hwf))
     (prefix_tail_wf hwf) (ctx_inst_prefix_move (ctx_inst_def_tail current)) _ supported).
   exact (telescope_covered_prefix_move support (subst0 s body) s tel args
     (retained_args_def_tail parent Γ na sd (subst0 s T) (subst0 s body)
       args (subst_telescope s 1 tel) cover)).
 - destruct args as [|a args].
   { exfalso. destruct current as [missing]. depelim missing. }
   pose (ha := ctx_inst_ass_head current).
   destruct (eqb a target && normal_sort_eqb Σ wanted sd) eqn:same.
   + destruct (andb_prop _ _ same) as [sameTerm sameSort].
     refine (Some (existT _ {| retained_argument_type := subst0 s T;
       retained_argument_sort := sd; retained_argument_typed := _;
       retained_argument_sorted := prefix_left_sorting wfΣ hsub (prefix_head_sorted hwf);
       retained_argument_lower := _ |} sameSort)).
     * now rewrite <- (eqb_eq _ _ sameTerm).
     * intros q shape. apply (retained_args_head parent Γ na sd (subst0 s T) a args
         (subst_telescope s 1 tel) cover supported q).
       now rewrite (eqb_eq _ _ sameTerm).
   + assert (reflected : ∥ cumulSpec0 typing Σ Γ Conv a a (subst0 s T) ∥).
     { destruct ha as [ha]. exact (sq (cumul_Refl typing Σ Γ Conv a _ ha)). }
     refine (find_retained_argument_prefix parent Γ target wanted (Δ ,, vass na sd T) tel
       (a :: s) args (prefix_extend hsub ha ha reflected) (prefix_tail_wf hwf)
       (ctx_inst_prefix_move (ctx_inst_ass_tail current)) _ supported).
     exact (telescope_covered_prefix_move support a s tel args
       (retained_args_ass_tail parent Γ na sd (subst0 s T) a args
         (subst_telescope s 1 tel) cover)).
Defined.

Definition find_retained_argument parent Γ target wanted tel args
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (typed : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (covered : retained_args_covered parent Γ args tel)
    (supported : view_problem_supported parent) :
  option (sigT (fun argument : retained_argument parent Γ target =>
    normal_sort_eqb Σ wanted argument.(retained_argument_sort) = true)).
Proof.
 refine (find_retained_argument_prefix parent Γ target wanted [] tel [] args
   conv_subslet2_empty hwf (ctx_inst_empty_move typed) _ supported).
 rewrite subst_telescope_empty. exact covered.
Defined.

Definition try_origin_prefix_comparator (parent : origin_view_problem)
    ownTel ownArgs
    (ownWf : ∥ wf_local Σ (parent.(request_origin).(origin_context) ,,, List.rev ownTel) ∥)
    (ownTyped : ∥ ctx_inst (typing Σ) parent.(request_origin).(origin_context) ownArgs ownTel ∥)
    (ownCovered : retained_args_covered (origin_problem parent.(request_origin))
      parent.(request_origin).(origin_context) ownArgs ownTel)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  attempt_supported_prefix_comparator parent.(origin_request).(problem_context)
    (retained_telescope_support parent.(origin_request).(problem_context) parent.(origin_request)).
Proof.
 intros na a a' B sd args tel covered ha hb hB.
 assert (left_supported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
 assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 destruct (find_retained_argument (origin_problem parent.(request_origin))
   parent.(request_origin).(origin_context) a' sd ownTel ownArgs ownWf ownTyped ownCovered right_supported)
   as [[argument sameSort]|]; [|exact None].
 pose (q := {| problem_context := parent.(origin_request).(problem_context);
   problem_left := a; problem_right := a'; problem_type := B; problem_sort := sd;
   problem_kind := CompareValue; problem_left_typed := ha;
   problem_right_typed := hb; problem_type_sorted := hB |}).
 pose (origin := @Build_view_problem_origin q parent.(request_origin).(origin_context)
   argument.(retained_argument_type) argument.(retained_argument_sort)
   argument.(retained_argument_typed) argument.(retained_argument_sorted)
   parent.(request_origin).(origin_contexts) (origin_sorts_compare (origin_sorts_eqb sameSort))).
 pose (child := {| origin_request := q; request_origin := origin |}).
 assert (lower : origin_forest_lt child parent).
 { apply (origin_forest_components_lower child parent supported).
   - exact (retained_args_head parent.(origin_request) _ na sd B a args tel covered left_supported q eq_refl).
   - exact (argument.(retained_argument_lower) (origin_problem origin) eq_refl). }
 exact (option_map (retained_value_decision q eq_refl) (later child lower)).
Defined.

Lemma retained_constructor_arguments parent ind k inst args md id cd result_inst params
    (shape : parent.(problem_left) = tConstruct ind k inst args)
    (type_shape : parent.(problem_type) = tInd ind result_inst params)
    (declared : declared_constructor Σ (ind,k) md id cd)
    (nonrecord : eta_record id = false)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) :
  retained_args_covered parent parent.(problem_context) args
    (List.rev (cstr_telescope ind md cd inst)).
Proof.
 intros certificate represented.
 destruct parent as [Γ t u A s kind ht hu hs]. cbn in *. subst t A kind.
 destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq rest]]];
   [|discriminate type_eq].
 exact (retained_construct_args Γ _ ind k inst args md id cd result_inst params ns n nA
   declared nonrecord normal (eq_trans relevance nonproof) (sq (C.dn_red_refl Σ Γ _))).
Qed.

Definition try_compare_origin_constructor parent ind k inst args inst' args' md id cd result_inst params own_inst own_params
    (shape : parent.(origin_request).(problem_left) = tConstruct ind k inst args)
    (right_shape : parent.(origin_request).(problem_right) = tConstruct ind k inst' args')
    (type_shape : parent.(origin_request).(problem_type) = tInd ind result_inst params)
    (own_shape : parent.(request_origin).(origin_type) = tInd ind own_inst own_params)
    (declared : declared_constructor Σ (ind,k) md id cd)
    (nonrecord : eta_record id = false)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
 pose (covered := retained_constructor_arguments parent.(origin_request) ind k inst args md id cd
   result_inst params shape type_shape declared nonrecord value nonproof).
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 pose (ownCovered := retained_constructor_arguments (origin_problem parent.(request_origin)) ind k inst' args' md id cd
   own_inst own_params right_shape own_shape declared nonrecord value own_nonproof).
 destruct (try_supported_telescope_result parent.(origin_request).(problem_context)
   (retained_telescope_support parent.(origin_request).(problem_context) parent.(origin_request))
   (try_origin_prefix_comparator parent (List.rev (cstr_telescope ind md cd inst')) args'
     (construct_telescope_wf wfΣ declared own) (map_squash snd (construct_node_data wfΣ declared own))
     ownCovered supported later)
   (List.rev (cstr_telescope ind md cd inst)) args args'
   (construct_telescope_wf wfΣ declared ht) (map_squash snd (construct_node_data wfΣ declared ht))
   (construct_right_arguments wfΣ eq_refl eq_refl declared instances ht hu) covered)
   as [[walk|error no]|]; [| |exact None].
 - refine (Some (ConvSuccess _)). rewrite shape, right_shape.
   exact (construct_conversion wfΣ eq_refl eq_refl declared ht hu instances
     (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk)).
 - refine (Some (ConvError (original_error parent.(origin_request).(problem_left)
     parent.(origin_request).(problem_right) error) _)).
   intro converted. apply no. rewrite shape, right_shape in converted.
   exact (construct_arguments_conversion_inverse wfΣ hInj hHeads hNorm hComparison eq_refl eq_refl
     declared nonrecord nonproof ht hu parent.(origin_request).(problem_type_sorted) converted).
Defined.

Definition try_origin_constructor_optional (parent : origin_view_problem)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_left) as t return
   parent.(origin_request).(problem_left) = t -> _ with
 | tConstruct ind k inst args => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return
   parent.(origin_request).(problem_right) = t -> _ with
 | tConstruct ind' k' inst' args' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_type) as T return
   parent.(origin_request).(problem_type) = T -> _ with
 | tInd result_ind result_inst params => fun type_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as T return
   parent.(request_origin).(origin_type) = T -> _ with
 | tInd own_ind own_inst own_params => fun own_shape => _ | _ => fun _ => None end eq_refl).
 destruct (eqb ind' ind) eqn:family; [|exact None].
 destruct (eqb k' k) eqn:index; [|exact None].
 destruct (eqb result_ind ind) eqn:result_family; [|exact None].
 destruct (eqb own_ind ind) eqn:own_family; [|exact None].
 destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
 destruct (nth_error id.(ind_ctors) k) as [cd|] eqn:ctor; [|exact None].
 destruct (eta_record id) eqn:nonrecord; [exact None|].
 destruct (instance_agree inst inst') as [instances|]; [|exact None].
 assert (declared : declared_constructor Σ (ind,k) md id cd).
 { split; [|exact ctor]. apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
 refine (try_compare_origin_constructor parent ind k inst args inst' args' md id cd
   result_inst params own_inst own_params shape _ _ _ declared nonrecord instances value nonproof supported later).
 - now rewrite <- (eqb_eq _ _ family), <- (eqb_eq _ _ index).
 - now rewrite <- (eqb_eq _ _ result_family).
 - now rewrite <- (eqb_eq _ _ own_family).
Defined.

Lemma retained_inductive_arguments parent ind inst args md id S0
    (shape : parent.(problem_left) = tInd ind inst args)
    (type_shape : parent.(problem_type) = tSort S0)
    (declared : declared_inductive Σ ind md id)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false) :
  retained_args_covered parent parent.(problem_context) args
    (List.rev (ind_telescope md id inst)).
Proof.
 intros certificate represented.
 destruct parent as [Γ t u A s kind ht hu hs]. cbn in *. subst t A kind.
 destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq [n [normal ->]]]]].
 - exact (retained_ind_args Γ _ ind inst args md id S0 ns n nA declared normal
     (eq_trans relevance nonproof) (sq (C.dn_red_refl Σ Γ _))).
 - cbn in type_eq. noconf type_eq.
   exact (retained_type_ind_args Γ _ ind inst args md id S0 n declared normal
     (sq (C.dn_red_refl Σ Γ _))).
Qed.

Definition try_compare_origin_inductive parent ind inst args inst' args' md id S0 S1
    (shape : parent.(origin_request).(problem_left) = tInd ind inst args)
    (right_shape : parent.(origin_request).(problem_right) = tInd ind inst' args')
    (type_shape : parent.(origin_request).(problem_type) = tSort S0)
    (own_shape : parent.(request_origin).(origin_type) = tSort S1)
    (declared : declared_inductive Σ ind md id)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
 pose (covered := retained_inductive_arguments parent.(origin_request) ind inst args md id S0
   shape type_shape declared value nonproof).
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 pose (ownCovered := retained_inductive_arguments (origin_problem parent.(request_origin)) ind inst' args' md id S1
   right_shape own_shape declared value own_nonproof).
 destruct (try_supported_telescope_result parent.(origin_request).(problem_context)
   (retained_telescope_support parent.(origin_request).(problem_context) parent.(origin_request))
   (try_origin_prefix_comparator parent (List.rev (ind_telescope md id inst')) args'
     (ind_telescope_wf wfΣ declared own) (map_squash snd (ind_node_data wfΣ declared own))
     ownCovered supported later)
   (List.rev (ind_telescope md id inst)) args args'
   (ind_telescope_wf wfΣ declared ht) (map_squash snd (ind_node_data wfΣ declared ht))
   (ind_right_arguments wfΣ eq_refl declared instances ht hu) covered)
   as [[walk|error no]|]; [| |exact None].
 - refine (Some (ConvSuccess _)). rewrite shape, right_shape.
   exact (ind_conversion wfΣ eq_refl declared ht hu instances
     (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk)).
 - refine (Some (ConvError (original_error parent.(origin_request).(problem_left)
     parent.(origin_request).(problem_right) error) _)).
   intro converted. apply no. rewrite shape, right_shape in converted.
   exact (ind_node_arguments_moved wfΣ hInj hHeads eq_refl declared ht hu converted).
Defined.

Definition try_origin_inductive_optional (parent : origin_view_problem)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_left) as t return
   parent.(origin_request).(problem_left) = t -> _ with
 | tInd ind inst args => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return
   parent.(origin_request).(problem_right) = t -> _ with
 | tInd ind' inst' args' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_type) as T return
   parent.(origin_request).(problem_type) = T -> _ with
 | tSort S0 => fun type_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as T return
   parent.(request_origin).(origin_type) = T -> _ with
 | tSort S1 => fun own_shape => _ | _ => fun _ => None end eq_refl).
 destruct (eqb ind' ind) eqn:family; [|exact None].
 destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
 destruct (instance_agree inst inst') as [instances|]; [|exact None].
 assert (declared : declared_inductive Σ ind md id).
 { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
 refine (try_compare_origin_inductive parent ind inst args inst' args' md id S0 S1
   shape _ type_shape own_shape declared instances value nonproof supported later).
 now rewrite <- (eqb_eq _ _ family).
Defined.

Lemma retained_record_arguments parent ind inst args md id cd
    (shape : parent.(problem_type) = tInd ind inst args)
    (declared : declared_constructor Σ (ind,0) md id cd)
    (record : eta_record id = true)
    (value : parent.(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(problem_sort) = false)
    (head : ∥ C.whnf Σ parent.(problem_context) parent.(problem_left) ∥) :
  retained_args_covered parent parent.(problem_context)
    (args ++ record_projections ind md id inst args parent.(problem_left))
    (List.rev (cstr_telescope ind md cd inst)).
Proof.
 intros certificate represented.
 destruct parent as [Γ t u A s kind ht hu hs]. cbn in *. subst A kind.
 destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [type_eq rest]]];
   [|discriminate type_eq].
 exact (retained_record_fields Γ t t ind md id cd inst args ns n nA declared record normal
   (eq_trans relevance nonproof) (sq (C.dn_red_refl Σ Γ t)) head).
Qed.

Definition try_compare_origin_record (guards : typed_view_attempt) parent ind inst args inst' args' md id cd
    (shape : parent.(origin_request).(problem_type) = tInd ind inst args)
    (own_shape : parent.(request_origin).(origin_type) = tInd ind inst' args')
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (declared : declared_constructor Σ (ind,0) md id cd)
    (record : eta_record id = true)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 destruct (guarded_whnf_head_using guards parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) parent.(origin_request).(problem_left_typed)) as [hl|]; [|exact None].
 destruct (guarded_whnf_head_using guards parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) parent.(request_origin).(origin_right_typed)) as [hr|]; [|exact None].
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite own_shape in own.
 pose (covered := retained_record_arguments parent.(origin_request) ind inst args md id cd
   shape declared record value nonproof hl).
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 pose (ownCovered := retained_record_arguments (origin_problem parent.(request_origin)) ind inst' args' md id cd
   own_shape declared record value own_nonproof hr).
 pose (leftArgs := args ++ record_projections ind md id inst args parent.(origin_request).(problem_left)).
 pose (rightArgs := args ++ record_projections ind md id inst args parent.(origin_request).(problem_right)).
 pose (ownArgs := args' ++ record_projections ind md id inst' args' parent.(origin_request).(problem_right)).
 pose proof (origin_typed_common parent.(request_origin)) as commonOwn. rewrite own_shape in commonOwn.
 assert (parameters : ∥ cumul_ctx_inst (fun Δ a b T => cumulSpec0 typing Σ Δ Conv a b T)
   parent.(origin_request).(problem_context) args args' (List.rev (ind_telescope md id inst)) ∥).
 { pose proof parent.(origin_request).(problem_type_sorted) as [sorted]. rewrite shape in sorted.
   pose proof (origin_sorted_common parent.(request_origin)) as [ownSorted]. rewrite own_shape in ownSorted.
   pose proof parent.(origin_request).(problem_right_typed) as [right]. rewrite shape in right.
   destruct commonOwn as [commonOwn'].
   pose proof hNorm as [normalizes]. pose proof hInj as [injective]. destruct wfΣ as [w].
   pose proof (ComputationalSoundness.typing_ind_types_comparison w normalizes injective
     right commonOwn' sorted) as converted.
   exact (ind_node_conv_walk_at hInj hHeads w (proj1 declared) sorted
     (cumul_typing w _ Conv _ _ _ converted).2 converted). }
 pose (annotations := record_eta_annotations wfΣ declared record hu commonOwn instances parameters).
 pose (commonWalk := record_eta_walk wfΣ declared record hu).
 pose (ownCommonWalk := telescope_change_right wfΣ _ rightArgs rightArgs ownArgs _
   (map_squash (fun walk => cumul_ctx_inst_refl_typed walk) commonWalk) annotations).
 pose (rightTyped := telescope_right_typing wfΣ _ rightArgs ownArgs _
   (record_eta_telescope_wf wfΣ declared ht) ownCommonWalk).

 destruct (try_supported_telescope_result parent.(origin_request).(problem_context)
   (retained_telescope_support parent.(origin_request).(problem_context) parent.(origin_request))
   (try_origin_prefix_comparator parent (List.rev (cstr_telescope ind md cd inst')) ownArgs
     (record_eta_telescope_wf wfΣ declared own) (record_eta_walk wfΣ declared record own)
     ownCovered supported later)
   (List.rev (cstr_telescope ind md cd inst)) leftArgs ownArgs
   (record_eta_telescope_wf wfΣ declared ht) (record_eta_walk wfΣ declared record ht)
   rightTyped covered)
   as [[walk|error no]|]; [| |exact None].
 - refine (Some (ConvSuccess _)).
   pose proof (record_eta_conversion_walk wfΣ declared record ht hu
     (telescope_change_right wfΣ _ leftArgs ownArgs rightArgs _ walk
       (conversion_pairs_sym _ _ _ annotations))) as converted.
   now rewrite <- shape in converted.
 - refine (Some (ConvError (original_error parent.(origin_request).(problem_left)
     parent.(origin_request).(problem_right) error) _)).
   intro converted. apply no. rewrite shape in converted.
   exact (telescope_change_right wfΣ _ leftArgs rightArgs ownArgs _
     (record_eta_conversion_walk_inverse wfΣ declared record ht hu converted) annotations).
Defined.

Definition try_origin_record_optional (guards : typed_view_attempt) (parent : origin_view_problem)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_type) as T return
   parent.(origin_request).(problem_type) = T -> _ with
 | tInd ind inst args => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as T return
   parent.(request_origin).(origin_type) = T -> _ with
 | tInd ind' inst' args' => fun own_shape => _ | _ => fun _ => None end eq_refl).
 destruct (eqb ind' ind) eqn:family; [|exact None].
 destruct (instance_agree inst inst') as [instances|]; [|exact None].
 assert (own_shape' : parent.(request_origin).(origin_type) = tInd ind inst' args').
 { now rewrite own_shape, (eqb_eq _ _ family). }
 destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
 destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor; [|exact None].
 destruct (eta_record id) eqn:record; [|exact None].
 assert (declared : declared_constructor Σ (ind,0) md id cd).
 { split; [|exact ctor]. apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
 exact (try_compare_origin_record guards parent ind inst args inst' args' md id cd shape own_shape' instances
   declared record value nonproof supported later).
Defined.

Lemma origin_contexts_same_extension {Γ Δ} Ξ
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (local : ∥ wf_local Σ (Γ ,,, Ξ) ∥) :
  ∥ EC.ctx_moves (Σ := Σ) (Γ ,,, Ξ) (Δ ,,, Ξ) ∥.
Proof.
 destruct wfΣ as [w], contexts as [contexts], local as [local]. apply sq.
 pose proof contexts as [[_ [back _]] _].
 exact (EC.ctx_moves_same_extension Ξ contexts (back.1 Ξ local)).
Qed.

Lemma positive_neutral_context_conversion {Γ Δ t A s}
 (typed : ∥ typing Σ Γ t A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (neutral : ∥ TypingCertificates.whne Σ Γ t ∥)
 (positive : ∥ declarative_positive_type Σ Γ A ∥)
 (nonproof : Sort.is_sprop s = false)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) (target_wf : ∥ wf_local Σ Δ ∥) :
 ∥ TypingCertificates.whne Σ Δ t ∥.
Proof.
 pose proof (positive_type_head positive) as [type_value [nonfunction nonrecord]].
 pose proof hNorm as [normalizes]. pose proof typed as [source]. pose proof sorted as [source_type].
 destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ normalizes Γ t A s source source_type)
   as [nA [n normal]].
 destruct (retained_value_neutral_head Γ t t A s n nA normal nonproof
   type_value (sq (TypingCertificates.dn_red_refl Σ Γ t)) neutral nonfunction nonrecord)
   as [T [S [head smaller]]].
 destruct wfΣ as [w], hInj as [inj], hComparison as [comparison], contexts as [contexts], target_wf as [target_wf].
 pose proof (joint_comparison_induction w normalizes inj comparison (PCUICNormalRenaming.nf_size n)).1 as types.
 assert (bridge : normal_ctx_bridge Σ Γ Δ).
 { exact (EC.ctx_moves_bridge contexts). }
 apply sq. exact (certified_neutral_whne_bridge w normalizes inj head (PCUICNormalRenaming.nf_size n) types Δ bridge target_wf (Nat.le_refl _)).
Qed.

Lemma origin_neutral_common parent
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
    (neutral : ∥ C.whne Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥) :
    ∥ C.whne Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_right) ∥.
Proof.
 eapply positive_neutral_context_conversion;
   [exact parent.(request_origin).(origin_right_typed)|exact parent.(request_origin).(origin_type_sorted)
   |exact neutral|exact positive| | |exact (typing_context parent.(origin_request).(problem_right_typed))].
 - rewrite origin_relevance. exact nonproof.
 - pose proof parent.(request_origin).(origin_contexts) as [contexts].
   pose proof (typing_context parent.(origin_request).(problem_right_typed)) as [common].
   pose proof (typing_context parent.(request_origin).(origin_right_typed)) as [own].
   destruct wfΣ as [w]. exact (sq (EC.ctx_moves_sym contexts)).
Qed.

Definition finish_origin_retained_result (parent : origin_view_problem)
 (nonproof : parent.(origin_request).(problem_kind) = CompareNeutral -> Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (positive : parent.(origin_request).(problem_kind) = CompareNeutral ->
  ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (own_positive : parent.(origin_request).(problem_kind) = CompareNeutral ->
  ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (supported : origin_forest_supported parent) (answer : retained_view_result parent.(origin_request)) :
 view_problem_result parent.(origin_request).
Proof.
 destruct answer as [decision|kind error no]; [exact decision|].
 refine (ConvError error _). intro converted. apply no.
 pose proof (origin_supported_neutrals parent kind supported) as [left ownRight].
 pose proof (origin_neutral_common parent (nonproof kind) (own_positive kind) ownRight) as right.
 pose proof (positive kind) as [positiveType].
 exact (neutral_conversion_agreement positiveType left right converted).
Defined.
Lemma case_scrutinee_positive {Γ ci p c brs T md id}
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
 (relevant : id.(ind_relevance) = Relevant) :
 ∥ declarative_positive_type Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥.
Proof.
 pose proof (case_node_data wfΣ declared typed) as [[ret [scrutinee [side branches]]]].
 destruct side as [eq_npars wf_pred cons wf_pctx conv_pctx allowed_elim
    elim_relevance ind_inst not_cofinite no_eta indices_eq sort_eq].
 destruct wfΣ as [w]. apply sq. eapply dpt_ind; [exact declared|exact no_eta|].
 rewrite relevance_subst_eq.
 rewrite <- relevant. exact (ind_relevance_compat (on_declared_inductive declared).2).
Qed.
Lemma case_scrutinee_nonproof {Γ ci p c brs T md id}
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
 (relevant : id.(ind_relevance) = Relevant) :
 Sort.is_sprop (subst_instance_sort p.(puinst) id.(ind_sort)) = false.
Proof.
 assert (rel : relevance_of_sort (subst_instance_sort p.(puinst) id.(ind_sort)) = Relevant).
 { rewrite relevance_subst_eq, <- relevant. destruct wfΣ as [w].
   exact (ind_relevance_compat (on_declared_inductive declared).2). }
 destruct (subst_instance_sort p.(puinst) id.(ind_sort)); try reflexivity; discriminate rel.
Qed.

Section OriginCaseBranches.
Context (parent : origin_view_problem) (ci : case_info) (md : mutual_inductive_body)
  (id : one_inductive_body) (p p' : predicate term) (c c' : term)
  (sourceBranches sourceBranches' : list (branch term)).
Let Γ := parent.(origin_request).(problem_context).
Let Δ := parent.(request_origin).(origin_context).
Context
  (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
  (sorts : compare_sort Σ Conv p.(psort) p'.(psort))
  (ht : ∥ typing Σ Γ (tCase ci p c sourceBranches) parent.(origin_request).(problem_type) ∥)
  (hu : ∥ typing Σ Γ (tCase ci p' c' sourceBranches') parent.(origin_request).(problem_type) ∥)
  (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))) ∥)
  (returns : ∥ cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) p'.(preturn) (tSort p.(psort)) ∥)
  (supported : origin_forest_supported parent)
  (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))).

Fixpoint try_origin_case_branches n ctors brs brs'
    (lengths : #|brs'| = #|brs|)
    (hleft : ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
      (PCUICNormalSyntax.case_predicate_term ci md id p)) n ctors brs ∥)
    (hright : ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
      (PCUICNormalSyntax.case_predicate_term ci md id p')) n ctors brs' ∥)
    (hown : ∥ All2i (branch_judgement (Σ := Σ) Δ ci md id p' p'.(psort)
      (PCUICNormalSyntax.case_predicate_term ci md id p')) n ctors brs' ∥)
    (covered : retained_branches_covered parent.(origin_request) Γ ci md id p n ctors brs)
    (ownCovered : retained_branches_covered (origin_problem parent.(request_origin)) Δ ci md id p' n ctors brs')
    {struct brs} :
  option (conversion_result (∥ ∑ typs, All3 (cumul_branch
    (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥)).
Proof.
 destruct brs as [|br brs]; destruct brs' as [|br' brs'].
 - exact (Some (ConvSuccess (sq (existT _ [] All3_nil)))).
 - discriminate lengths.
 - discriminate lengths.
 - destruct ctors as [|cd ctors].
   { exfalso. destruct hleft as [missing]. depelim missing. }
   pose (declared := map_squash fst (all2i_head_squash hleft).1).
   pose (judgeL := map_squash snd (all2i_head_squash hleft).1).
   pose (judgeR := (all2i_head_squash hright).1).
   pose (judgeOwn := (all2i_head_squash hown).1).
   pose (cbty := case_branch_type ci.(ci_ind) md id p br (PCUICNormalSyntax.case_predicate_term ci md id p) n cd).
   pose (ownCbty := case_branch_type ci.(ci_ind) md id p' br' (PCUICNormalSyntax.case_predicate_term ci md id p') n cd).
   pose (q := {| problem_context := Γ ,,, cbty.1; problem_left := br.(bbody);
     problem_right := br'.(bbody); problem_type := cbty.2; problem_sort := p.(psort);
     problem_kind := CompareValue; problem_left_typed := (branch_body_typing judgeL).1;
     problem_right_typed := branch_body_moved_dep wfΣ hInj hHeads hNorm instances sorts declared ht hu indices returns
       judgeL judgeR (branch_body_typing judgeR).1;
     problem_type_sorted := (branch_body_typing judgeL).2.1 |}).
   assert (contexts : ∥ EC.ctx_moves (Σ := Σ) (Γ ,,, cbty.1) (Δ ,,, ownCbty.1) ∥).
   { destruct declared as [declared].
     pose proof (case_branch_ctx_conv wfΣ instances declared
       (branch_body_typing judgeL).2.2 (branch_body_typing judgeR).2.2
       (branch_context_wf judgeL) (branch_context_wf judgeR) ht hu indices) as [branches].
     pose proof (origin_contexts_same_extension ownCbty.1 parent.(request_origin).(origin_contexts)
       (branch_context_wf judgeR)) as [extended].
     pose proof (branch_context_wf judgeL) as [wfLeft].
     pose proof (branch_context_wf judgeR) as [wfRight].
     destruct wfΣ as [w]. apply sq.
     exact (EC.ctx_moves_trans (EC.ctx_moves_of_conv w wfLeft wfRight branches) extended). }
   pose (origin := @Build_view_problem_origin q (Δ ,,, ownCbty.1) ownCbty.2 p'.(psort)
     (branch_body_typing judgeOwn).1 (branch_body_typing judgeOwn).2.1 contexts (origin_sorts_compare sorts)).
   pose (child := {| origin_request := q; request_origin := origin |}).
   assert (lower : origin_forest_lt child parent).
   { assert (left_supported : view_problem_supported parent.(origin_request)).
     { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
     assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
     { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
     apply (origin_forest_components_lower child parent supported).
     - exact (retained_branch_lower parent.(origin_request) Γ ci md id p n (cd :: ctors) (br :: brs)
         left_supported covered q (retained_branch_here Γ ci md id p n cd ctors br brs q eq_refl)).
     - exact (retained_branch_lower (origin_problem parent.(request_origin)) Δ ci md id p' n
         (cd :: ctors) (br' :: brs') right_supported ownCovered (origin_problem origin)
         (retained_branch_here Δ ci md id p' n cd ctors br' brs' (origin_problem origin) eq_refl)). }
   destruct (option_map (retained_value_decision q eq_refl) (later child lower))
     as [[bodies|error no]|]; [| |exact None].
   2: { refine (Some (ConvError error _)). intro converted.
        destruct (branch_comparisons_cons_inverse converted).1 as [[ty head]].
        exact (no (branch_body_conversion_inverse wfΣ judgeL (sq head))). }
   destruct (try_origin_case_branches (S n) ctors brs brs' (f_equal Nat.pred lengths)
     (all2i_head_squash hleft).2 (all2i_head_squash hright).2 (all2i_head_squash hown).2
     (retained_branches_tail _ _ _ _ _ _ _ _ _ _ _ covered)
     (retained_branches_tail _ _ _ _ _ _ _ _ _ _ _ ownCovered))
     as [[rest|error no]|]; [| |exact None].
   2: { exact (Some (ConvError error (fun converted => no (branch_comparisons_cons_inverse converted).2))). }
   refine (Some (ConvSuccess _)).
   destruct (branch_comparison_alpha bodies (branch_body_typing judgeL).2.2
     (branch_body_typing judgeR).2.2) as [compared].
   destruct rest as [[types tail]].
   exact (sq (existT _ (_ :: types) (All3_cons compared tail))).
Defined.
End OriginCaseBranches.

Definition try_compare_origin_cases (guards : typed_view_attempt) parent ci p c brs p' c' brs' md id
    (shape : parent.(origin_request).(problem_left) = tCase ci p c brs)
    (right_shape : parent.(origin_request).(problem_right) = tCase ci p' c' brs')
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (sorts : compare_sort Σ Conv p.(psort) p'.(psort))
    (lengths : #|brs'| = #|brs|)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (positive : parent.(origin_request).(problem_kind) = CompareValue ->
      ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
    (own_positive : parent.(origin_request).(problem_kind) = CompareValue ->
      ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
    (neutralL : ∥ C.whne Σ parent.(origin_request).(problem_context) (tCase ci p c brs) ∥)
    (neutralOwn : ∥ C.whne Σ parent.(request_origin).(origin_context) (tCase ci p' c' brs') ∥)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (recursive_comparison_result parent.(origin_request).(problem_context)
    parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) parent.(origin_request).(problem_type)).
Proof.
 pose (Γ := parent.(origin_request).(problem_context)).
 pose (Δ := parent.(request_origin).(origin_context)).
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
 assert (left_supported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
 assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 assert (traceL : ∥ C.whred Σ Γ parent.(origin_request).(problem_left) (tCase ci p c brs) ∥).
 { rewrite <- shape. exact (sq (C.dn_red_refl Σ _ _)). }
 assert (traceR : ∥ C.whred Σ Δ parent.(origin_request).(problem_right) (tCase ci p' c' brs') ∥).
 { rewrite <- right_shape. exact (sq (C.dn_red_refl Σ _ _)). }
 pose (components := retained_case_components parent.(origin_request) ci p c brs md id declared nonproof
   traceL neutralL (fun v => (proj1 (positive_type_head (positive v))))
   (fun v => (proj1 (proj2 (positive_type_head (positive v)))))
   (fun v => (proj2 (proj2 (positive_type_head (positive v))))) left_supported).
 pose (ownComponents := retained_case_components (origin_problem parent.(request_origin)) ci p' c' brs' md id
   declared own_nonproof traceR neutralOwn (fun v => (proj1 (positive_type_head (own_positive v))))
   (fun v => (proj1 (proj2 (positive_type_head (own_positive v)))))
   (fun v => (proj2 (proj2 (positive_type_head (own_positive v))))) right_supported).
 destruct (try_supported_telescope_result Γ (retained_telescope_support Γ parent.(origin_request))
   (try_origin_prefix_comparator parent (List.rev (ind_telescope md id p'.(puinst)))
     (p'.(pparams) ++ p'.(pindices)) (case_telescope_wf wfΣ declared own)
     (case_parameters wfΣ declared own) (proj1 ownComponents) supported later)
   (List.rev (ind_telescope md id p.(puinst)))
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (case_telescope_wf wfΣ declared ht) (case_parameters wfΣ declared ht)
   (case_right_parameters wfΣ eq_refl instances declared ht hu) (proj1 components))
   as [[indices|error no]|]; [| |exact None].
 2: { refine (Some (inr (error, _))). intro agreement. rewrite shape, right_shape in agreement.
      exact (no (case_parameters_of_agreement eq_refl declared agreement)). }
 pose (qS := {| problem_context := Γ; problem_left := c; problem_right := c';
   problem_type := tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices));
   problem_sort := subst_instance_sort p.(puinst) id.(ind_sort);
   problem_kind := match id.(ind_relevance) with Relevant => CompareNeutral | Irrelevant => CompareValue end;
   problem_left_typed := case_scrutinee wfΣ declared ht;
   problem_right_typed := case_right_scrutinee_moved wfΣ eq_refl instances declared ht hu
     (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) indices);
   problem_type_sorted := case_scrutinee_sorting wfΣ declared ht |}).
 pose (originS := @Build_view_problem_origin qS Δ
   (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)))
   (subst_instance_sort p'.(puinst) id.(ind_sort)) (case_scrutinee wfΣ declared own)
   (case_scrutinee_sorting wfΣ declared own) parent.(request_origin).(origin_contexts) (origin_sorts_instances instances _)).
 pose (childS := {| origin_request := qS; request_origin := originS |}).
 assert (lowerS : origin_forest_lt childS parent).
 { apply (origin_forest_components_lower childS parent supported).
   - apply ((proj2 (proj2 (proj2 components))) qS). unfold case_scrutinee_component.
     destruct id.(ind_relevance); [left|right]; split; reflexivity.
   - apply ((proj2 (proj2 (proj2 ownComponents))) (origin_problem originS)). unfold case_scrutinee_component.
     destruct id.(ind_relevance); [left|right]; split; reflexivity. }
 destruct (later childS lowerS) as [answer|]; [|exact None].
 assert (scrutinee_nonproof : qS.(problem_kind) = CompareNeutral -> Sort.is_sprop qS.(problem_sort) = false).
 { cbn [qS]. destruct id.(ind_relevance) eqn:relevant; [|discriminate].
   intros _. exact (case_scrutinee_nonproof declared ht relevant). }
 assert (scrutinee_positive : qS.(problem_kind) = CompareNeutral ->
   ∥ declarative_positive_type Σ Γ qS.(problem_type) ∥).
 { cbn [qS]. destruct id.(ind_relevance) eqn:relevant; [|discriminate].
   intros _. exact (case_scrutinee_positive declared ht relevant). }
 assert (own_scrutinee_positive : qS.(problem_kind) = CompareNeutral ->
   ∥ declarative_positive_type Σ Δ originS.(origin_type) ∥).
 { cbn [qS originS]. destruct id.(ind_relevance) eqn:relevant; [|discriminate].
   intros _. exact (case_scrutinee_positive declared own relevant). }
 destruct (finish_origin_retained_result childS scrutinee_nonproof scrutinee_positive own_scrutinee_positive
   (origin_forest_child_supported childS parent lowerS) answer) as [scrutinees|error no].
 2: { refine (Some (inr (error, _))). intro agreement. rewrite shape, right_shape in agreement.
      exact (no (case_scrutinee_of_agreement eq_refl (case_scrutinee wfΣ declared ht) agreement)). }
 pose (qR := {| problem_context := Γ ,,, case_predicate_context ci.(ci_ind) md id p;
   problem_left := p.(preturn); problem_right := p'.(preturn); problem_type := tSort p.(psort);
   problem_sort := Sort.super p.(psort); problem_kind := CompareValue;
   problem_left_typed := case_return wfΣ declared ht;
   problem_right_typed := case_right_return_frame wfΣ eq_refl instances sorts declared ht hu indices;
   problem_type_sorted := case_return_sorting wfΣ declared ht |}).
 assert (returnContexts : ∥ EC.ctx_moves (Σ := Σ)
   (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
   (Δ ,,, case_predicate_context ci.(ci_ind) md id p') ∥).
 { pose proof (case_predicate_ctx_conv wfΣ instances declared ht hu indices) as [predicates].
   pose proof (case_return wfΣ declared ht) as [left].
   pose proof (case_return wfΣ declared hu) as [right].
   pose proof (origin_contexts_same_extension _ parent.(request_origin).(origin_contexts)
     (typing_context (case_return wfΣ declared hu))) as [extended].
   destruct wfΣ as [w]. apply sq.
   exact (EC.ctx_moves_trans (EC.ctx_moves_of_conv w (typing_wf_local left) (typing_wf_local right) predicates) extended). }
 pose (originR := @Build_view_problem_origin qR
   (Δ ,,, case_predicate_context ci.(ci_ind) md id p') (tSort p'.(psort)) (Sort.super p'.(psort))
   (case_return wfΣ declared own) (case_return_sorting wfΣ declared own) returnContexts (origin_sorts_super sorts)).
 pose (childR := {| origin_request := qR; request_origin := originR |}).
 assert (lowerR : origin_forest_lt childR parent).
 { apply (origin_forest_components_lower childR parent supported).
   - exact ((proj1 (proj2 components)) qR eq_refl).
   - exact ((proj1 (proj2 ownComponents)) (origin_problem originR) eq_refl). }
 destruct (option_map (retained_value_decision qR eq_refl) (later childR lowerR)) as [[returns|error no]|];
   [| |exact None].
 2: { refine (Some (inr (error, _))). intro agreement. rewrite shape, right_shape in agreement.
      exact (no (case_returns_of_agreement eq_refl declared ht (problem_right_typed qR) agreement)). }
 destruct (try_origin_case_branches parent ci md id p p' c c' brs brs' instances sorts ht hu indices returns
   supported later 0 id.(ind_ctors) brs brs' lengths
   (case_branches_declared declared (case_right_branches wfΣ eq_refl declared ht))
   (case_right_branches wfΣ eq_refl declared hu) (case_right_branches wfΣ eq_refl declared own)
   (proj1 (proj2 (proj2 components))) (proj1 (proj2 (proj2 ownComponents)))) as [[branches|error no]|]; [| |exact None].
 2: { refine (Some (inr (error, _))). intro agreement. rewrite shape, right_shape in agreement.
      exact (no (case_branches_of_agreement eq_refl agreement)). }
 refine (Some (inl _)). rewrite shape, right_shape.
 exact (case_frame_node_conversion wfΣ eq_refl instances sorts declared ht hu indices scrutinees returns branches).
Defined.

Definition try_origin_case_optional (guards : typed_view_attempt) (parent : origin_view_problem)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (retained_view_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_left) as t return parent.(origin_request).(problem_left) = t -> _ with
 | tCase ci p c brs => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return parent.(origin_request).(problem_right) = t -> _ with
 | tCase ci' p' c' brs' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 destruct (eqb ci' ci) eqn:info; [|exact None].
 assert (right_canonical : parent.(origin_request).(problem_right) = tCase ci p' c' brs').
 { now rewrite <- (eqb_eq _ _ info). }
 destruct (instance_agree p.(puinst) p'.(puinst)) as [instances|]; [|exact None].
 destruct (normal_sort_eqb Σ p.(psort) p'.(psort)) eqn:sorts; [|exact None].
 destruct (eqb #|brs'| #|brs|) eqn:lengths; [|exact None].
 destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup; [|exact None].
 assert (declared : declared_inductive Σ ci.(ci_ind) md id).
 { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
 destruct (Sort.is_sprop parent.(origin_request).(problem_sort)) eqn:nonproof; [exact None|].
 pose (sorts_proof := proj1 (normal_sort_eqb_spec Σ p.(psort) p'.(psort)) sorts).
 pose (lengths_proof := eqb_eq _ _ lengths).
 destruct parent.(origin_request).(problem_kind) eqn:kind.
 - destruct (decide_positive_type_typed_using guards parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
   destruct (decide_positive_type_typed_using guards parent.(request_origin).(origin_type_sorted)) as [own_positive|]; [|exact None].
   pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite shape in ht.
   pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_canonical in hu.
   pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_canonical in own.
   destruct (guarded_neutral_head_typed_using guards _ ht) as [neutralL|]; [|exact None].
   destruct (guarded_neutral_head_typed_using guards _ own) as [neutralOwn|]; [|exact None].
   pose (neutralCommon := origin_neutral_common parent nonproof own_positive ltac:(now rewrite right_canonical)).
   destruct (try_compare_origin_cases guards parent ci p c brs p' c' brs' md id shape right_canonical declared
     instances sorts_proof lengths_proof nonproof (fun _ => positive) (fun _ => own_positive)
     neutralL neutralOwn supported later) as [[yes|[error no]]|]; [| |exact None].
   + exact (Some (RetainedDecision (ConvSuccess yes))).
   + refine (Some (RetainedDecision (ConvError error _))). intro converted. apply no.
     destruct positive as [positive]. rewrite shape, right_canonical in converted |- *.
     rewrite right_canonical in neutralCommon.
     exact (neutral_conversion_agreement positive neutralL neutralCommon converted).
 - assert (impossible : parent.(origin_request).(problem_kind) = CompareValue -> False).
   { intro value. rewrite kind in value. discriminate value. }
   pose proof (proj1 (origin_supported_neutrals parent kind supported)) as neutralL.
   pose proof (proj2 (origin_supported_neutrals parent kind supported)) as neutralOwn.
   rewrite shape in neutralL. rewrite right_canonical in neutralOwn.
   destruct (try_compare_origin_cases guards parent ci p c brs p' c' brs' md id shape right_canonical declared
     instances sorts_proof lengths_proof nonproof
     (fun v => False_rect _ (impossible v)) (fun v => False_rect _ (impossible v))
     neutralL neutralOwn supported later) as [[yes|[error no]]|]; [| |exact None].
   + exact (Some (RetainedDecision (ConvSuccess yes))).
   + exact (Some (RetainedHeadMismatch kind error no)).
Defined.

Definition origin_after_left_type_step (parent : origin_view_problem) A
    (left : ∥ typing Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) A ∥)
    (right : ∥ typing Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_right) A ∥)
    (sorted : ∥ typing Σ parent.(origin_request).(problem_context) A (tSort parent.(origin_request).(problem_sort)) ∥) :
  origin_view_problem.
Proof.
 pose (q := view_problem_after_type_step parent.(origin_request) A left right sorted).
 refine {| origin_request := q;
   request_origin := @Build_view_problem_origin q parent.(request_origin).(origin_context)
     parent.(request_origin).(origin_type) parent.(request_origin).(origin_sort)
     parent.(request_origin).(origin_right_typed) parent.(request_origin).(origin_type_sorted)
     parent.(request_origin).(origin_contexts) parent.(request_origin).(origin_sorts) |}.
Defined.

Lemma origin_after_left_type_step_lower parent A left right sorted
    (step : ∥ C.whred1 Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) A ∥)
    (converted : ∥ cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
      parent.(origin_request).(problem_type) A (tSort parent.(origin_request).(problem_sort)) ∥)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) :
  origin_forest_lt (origin_after_left_type_step parent A left right sorted) parent.
Proof.
 assert (left_supported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
 pose proof (view_problem_after_type_step_lower parent.(origin_request) A left right sorted step converted
   value nonproof left_supported) as [_ select].
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct (select l hl) as [l' [represented smaller]].
 exists [l';r]. split.
 - exists l',r. split; [reflexivity|]. split; [exact represented|].
   destruct parent as [[Γ t u B s kind ht hu hs] [Δ R sr own sortedOwn contexts]].
   cbn in value. subst kind. exact hr.
 - unfold comparison_forest_lt, comparison_certificate_lt in *. cbn [comparison_forest_size]. lia.
Qed.

Definition origin_after_right_type_step parent A
    (typed : ∥ typing Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) A ∥)
    (sorted : ∥ typing Σ parent.(request_origin).(origin_context) A
      (tSort parent.(request_origin).(origin_sort)) ∥) : origin_view_problem :=
  {| origin_request := parent.(origin_request);
     request_origin := @Build_view_problem_origin parent.(origin_request) parent.(request_origin).(origin_context)
       A parent.(request_origin).(origin_sort) typed sorted parent.(request_origin).(origin_contexts) parent.(request_origin).(origin_sorts) |}.

Lemma origin_after_right_type_step_lower parent A typed sorted
    (step : ∥ C.whred1 Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) A ∥)
    (converted : ∥ cumulSpec0 typing Σ parent.(request_origin).(origin_context) Conv
      parent.(request_origin).(origin_type) A (tSort parent.(request_origin).(origin_sort)) ∥)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) :
  origin_forest_lt (origin_after_right_type_step parent A typed sorted) parent.
Proof.
 assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 pose proof (view_problem_after_type_step_lower (origin_problem parent.(request_origin)) A typed typed sorted
   step converted value own_nonproof right_supported) as [_ select].
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct (select r hr) as [r' [represented smaller]].
 exists [l;r']. split.
 - exists l,r'. split; [reflexivity|]. split; [exact hl|].
   destruct parent as [[Γ t u B s kind ht hu hs] [Δ R sr own sortedOwn contexts]].
   cbn in value. subst kind. exact represented.
 - unfold comparison_forest_lt, comparison_certificate_lt in *. cbn [comparison_forest_size]. lia.
Qed.

Lemma origin_left_type_guard_lower parent {ci pred c brs T} (d : singleton_case_view ci pred brs)
    (located : retained_guard_position parent.(origin_request).(problem_context)
      parent.(origin_request).(problem_type) (tCase ci pred c brs))
    (typed : ∥ typing Σ parent.(origin_request).(problem_context) (tCase ci pred c brs) T ∥)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) :
  origin_forest_lt (origin_own_request (singleton_guard_problem d typed)) parent.
Proof.
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct (type_spine_guard_pair parent.(origin_request) d located typed value nonproof l hl)
   as [gl [gr [represented smaller]]].
 exists [gl;gr]. split; [exact (origin_own_represents _ _ represented)|].
 unfold comparison_forest_lt. cbn [comparison_forest_size]. lia.
Qed.
Lemma origin_right_type_guard_lower parent {ci pred c brs T} (d : singleton_case_view ci pred brs)
    (located : retained_guard_position parent.(request_origin).(origin_context)
      parent.(request_origin).(origin_type) (tCase ci pred c brs))
    (typed : ∥ typing Σ parent.(request_origin).(origin_context) (tCase ci pred c brs) T ∥)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) :
  origin_forest_lt (origin_own_request (singleton_guard_problem d typed)) parent.
Proof.
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct (type_spine_guard_pair (origin_problem parent.(request_origin))
   d located typed value own_nonproof r hr) as [gl [gr [represented smaller]]].
 exists [gl;gr]. split; [exact (origin_own_represents _ _ represented)|].
 unfold comparison_forest_lt. cbn [comparison_forest_size]. lia.
Qed.
Definition try_origin_type_steps_cached (guards : typed_view_attempt) parent
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 destruct (guarded_head_step_using guards parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) (tSort parent.(origin_request).(problem_sort))
   parent.(origin_request).(problem_type_sorted)) as [[A [step judgement]]|].
 - pose (sorted := map_squash fst judgement). pose (converted := map_squash snd judgement).
   assert (left : ∥ typing Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) A ∥).
   { pose proof parent.(origin_request).(problem_left_typed) as [subject].
     pose proof sorted as [target]. pose proof converted as [conversion]. apply sq.
     exact (type_Conv Σ _ _ _ _ _ subject target conversion). }
   assert (right : ∥ typing Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_right) A ∥).
   { pose proof parent.(origin_request).(problem_right_typed) as [subject].
     pose proof sorted as [target]. pose proof converted as [conversion]. apply sq.
     exact (type_Conv Σ _ _ _ _ _ subject target conversion). }
   pose (child := origin_after_left_type_step parent A left right sorted).
   destruct (option_map (retained_value_decision child.(origin_request) eq_refl)
     (later child (origin_after_left_type_step_lower parent A left right sorted step converted value nonproof supported)))
     as [[yes|error no]|]; [| |exact None].
   + refine (Some (ConvSuccess _)).
     destruct wfΣ as [w], yes as [yes]. pose proof parent.(origin_request).(problem_left_typed) as [source]. apply sq.
     exact (conversion_retype w yes source).
   + refine (Some (ConvError error _)). intro conversion. apply no.
     destruct wfΣ as [w], conversion as [conversion], left as [left]. apply sq.
     exact (conversion_retype w conversion left).
 - destruct (guarded_head_step_using guards parent.(request_origin).(origin_context)
     parent.(request_origin).(origin_type) (tSort parent.(request_origin).(origin_sort))
     parent.(request_origin).(origin_type_sorted)) as [[A [step judgement]]|]; [|exact None].
   pose (sorted := map_squash fst judgement). pose (converted := map_squash snd judgement).
   assert (typed : ∥ typing Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) A ∥).
   { pose proof parent.(request_origin).(origin_right_typed) as [subject].
     pose proof sorted as [target]. pose proof converted as [conversion]. apply sq.
     exact (type_Conv Σ _ _ _ _ _ subject target conversion). }
   pose (child := origin_after_right_type_step parent A typed sorted).
   exact (option_map (retained_value_decision parent.(origin_request) value)
     (later child (origin_after_right_type_step_lower parent A typed sorted step converted value nonproof supported))).
Defined.

Definition try_origin_type_guards (otherwise : typed_view_attempt) parent
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
    typed_view_attempt.
Proof.
 destruct (find_retained_guard_query parent.(origin_request).(problem_context) parent.(origin_request).(problem_type)
   (tSort parent.(origin_request).(problem_sort)) parent.(origin_request).(problem_type_sorted)) as [found|].
 - pose (query := singleton_guard_problem found.(rq_view) found.(rq_typed)).
   pose (child := origin_own_request query).
   pose (lower := origin_left_type_guard_lower parent found.(rq_view) found.(rq_position) found.(rq_typed)
     value nonproof supported).
   pose (answer := match otherwise query.(problem_context) query.(problem_left) query.(problem_right) query.(problem_type)
     query.(problem_sort) query.(problem_left_typed) query.(problem_right_typed) query.(problem_type_sorted) with
     | Some known => Some known
     | None => option_map (retained_value_decision query eq_refl) (later child lower) end).
   pose (leftGuards := match answer with Some answer => cached_guard_attempt query answer otherwise | None => otherwise end).
   exact leftGuards.
 - exact otherwise.
Defined.

Definition try_origin_own_type_guards (otherwise : typed_view_attempt) parent
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
    typed_view_attempt.
Proof.
 destruct (find_retained_guard_query parent.(request_origin).(origin_context) parent.(request_origin).(origin_type)
   (tSort parent.(request_origin).(origin_sort)) parent.(request_origin).(origin_type_sorted)) as [found|].
 - pose (query := singleton_guard_problem found.(rq_view) found.(rq_typed)).
   pose (child := origin_own_request query).
   pose (lower := origin_right_type_guard_lower parent found.(rq_view) found.(rq_position) found.(rq_typed)
     value nonproof supported).
   pose (answer := match otherwise query.(problem_context) query.(problem_left) query.(problem_right) query.(problem_type)
     query.(problem_sort) query.(problem_left_typed) query.(problem_right_typed) query.(problem_type_sorted) with
     | Some known => Some known
     | None => option_map (retained_value_decision query eq_refl) (later child lower) end).
   exact (match answer with Some answer => cached_guard_attempt query answer otherwise | None => otherwise end).
 - exact otherwise.
Defined.

Definition try_origin_type_steps (guards : typed_view_attempt) parent
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
    option (view_problem_result parent.(origin_request)) :=
 match try_origin_type_steps_cached guards parent value nonproof supported later with
 | Some answer => Some answer
 | None =>
   let guards := try_origin_type_guards guards parent value nonproof supported later in
   let guards := try_origin_own_type_guards guards parent value nonproof supported later in
   try_origin_type_steps_cached guards parent value nonproof supported later
 end.

(** When the origin's own type is a stuck lift, the right value is read at
    the lifted type, at its own sort, which keeps the relevance; the right
    certificate is then the body of its [dn_normal_at_up], strictly smaller
    (TO_REVIEW note 32, ruling f1+peel). *)
Definition origin_peel_lift parent s s' Y
    (own_shape : parent.(request_origin).(origin_type) = tUp s s' Y) : origin_view_problem.
Proof.
 pose proof parent.(request_origin).(origin_type_sorted) as sorted. rewrite own_shape in sorted.
 assert (parts : ∥ typing Σ parent.(request_origin).(origin_context) Y (tSort s) × wf_sort Σ s'
   × leq_sort (global_ext_constraints Σ) s s' ∥).
 { destruct sorted as [sorted]. exact (sq (inversion_tUp sorted)). }
 refine {| origin_request := parent.(origin_request);
   request_origin := @Build_view_problem_origin parent.(origin_request)
     parent.(request_origin).(origin_context) Y s _ _ parent.(request_origin).(origin_contexts) _ |}.
 - pose proof parent.(request_origin).(origin_right_typed) as typed. rewrite own_shape in typed.
   destruct typed as [typed], parts as [[hY [ws' leq]]], wfΣ as [w]. apply sq.
   exact (type_chain_with_sortings (chain_lower hY ws' leq (chain_nil Σ _ Y))
     (chain_target_sortings_of w _) _ typed).
 - destruct parts as [[hY _]]. exact (sq hY).
 - pose proof parent.(request_origin).(origin_sorts) as sorts.
   destruct parts as [[hY [ws' leq]]].
   destruct wfΣ as [w], hNorm as [normalizes], hInj as [injective].
   destruct sorted as [sorted].
   pose proof (sort_of_type_compare w normalizes injective sorted (type_Up _ _ _ _ _ hY ws' leq)) as up.
   rewrite sorts. rewrite (PCUICConversionBoundary.compare_sort_relevance up). symmetry. exact (leq_relevance_eq leq).
Defined.

Lemma origin_peel_lift_lower parent s s' Y own_shape
    (stuck : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) :
  origin_forest_lt (origin_peel_lift parent s s' Y own_shape) parent.
Proof.
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct parent as [[Γ t u B sp kind ht hu hs] [Δ R sr own sortedOwn contexts sorts]].
 cbn in value, own_shape, stuck, own_nonproof. subst kind R.
 destruct stuck as [stuck].
 unfold view_problem_represents in hr. cbn in hr.
 destruct hr as [[ns [n [nA [normal [rel ->]]]]]|[S [impossible _]]]; [|discriminate impossible].
 destruct (retained_lift_peel_residual Δ u s s' Y n nA ns normal (eq_trans rel own_nonproof) stuck)
   as [nA' [residual [rel' smaller]]].
 exists [l; pack_comparison_certificate residual]. split.
 - exists l, (pack_comparison_certificate residual). split; [reflexivity|]. split; [exact hl|].
   unfold view_problem_represents. cbn. left.
   exists s, n, nA', residual. split; reflexivity.
 - unfold comparison_forest_lt, comparison_certificate_lt in *. cbn [comparison_forest_size]. lia.
Qed.

Definition try_origin_peel_lift (guards : typed_view_attempt) parent
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
    option (view_problem_result parent.(origin_request)).
Proof.
 refine (match parent.(request_origin).(origin_type) as T return parent.(request_origin).(origin_type) = T -> _ with
 | tUp s s' Y => fun own_shape => _ | _ => fun _ => None end eq_refl).
 destruct (guarded_whnf_head_using guards parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) parent.(request_origin).(origin_type_sorted)) as [stuck|]; [|exact None].
 exact (option_map (retained_value_decision parent.(origin_request) value)
   (later (origin_peel_lift parent s s' Y own_shape)
     (origin_peel_lift_lower parent s s' Y own_shape stuck value nonproof supported))).
Defined.

(** The common type may itself be a stuck lift: then both values are read
    at the lifted type, at its own sort, and the left certificate is the body
    of its [dn_normal_at_up], strictly smaller (TO_REVIEW note 32). *)
Definition origin_peel_common_lift parent s s' X
    (type_shape : parent.(origin_request).(problem_type) = tUp s s' X) : origin_view_problem.
Proof.
 pose proof parent.(origin_request).(problem_type_sorted) as sorted. rewrite type_shape in sorted.
 assert (parts : ∥ typing Σ parent.(origin_request).(problem_context) X (tSort s) × wf_sort Σ s'
   × leq_sort (global_ext_constraints Σ) s s' ∥).
 { destruct sorted as [sorted]. exact (sq (inversion_tUp sorted)). }
 assert (retype : forall v, ∥ typing Σ parent.(origin_request).(problem_context) v parent.(origin_request).(problem_type) ∥ ->
   ∥ typing Σ parent.(origin_request).(problem_context) v X ∥).
 { intros v typed. rewrite type_shape in typed.
   destruct typed as [typed], parts as [[hX [ws' leq]]], wfΣ as [w]. apply sq.
   exact (type_chain_with_sortings (chain_lower hX ws' leq (chain_nil Σ _ X))
     (chain_target_sortings_of w _) _ typed). }
 pose (q := {| problem_context := parent.(origin_request).(problem_context);
   problem_left := parent.(origin_request).(problem_left);
   problem_right := parent.(origin_request).(problem_right);
   problem_type := X; problem_sort := s; problem_kind := CompareValue;
   problem_left_typed := retype _ parent.(origin_request).(problem_left_typed);
   problem_right_typed := retype _ parent.(origin_request).(problem_right_typed);
   problem_type_sorted := map_squash (fun h => fst h) parts |}).
 refine {| origin_request := q;
   request_origin := @Build_view_problem_origin q parent.(request_origin).(origin_context)
     parent.(request_origin).(origin_type) parent.(request_origin).(origin_sort)
     parent.(request_origin).(origin_right_typed) parent.(request_origin).(origin_type_sorted)
     parent.(request_origin).(origin_contexts) _ |}.
 cbn. rewrite <- parent.(request_origin).(origin_sorts).
 destruct parts as [[hX [ws' leq]]].
 destruct wfΣ as [w], hNorm as [normalizes], hInj as [injective].
 destruct sorted as [sorted].
 pose proof (sort_of_type_compare w normalizes injective sorted (type_Up _ _ _ _ _ hX ws' leq)) as up.
 rewrite (PCUICConversionBoundary.compare_sort_relevance up). exact (leq_relevance_eq leq).
Defined.

Lemma origin_peel_common_lift_lower parent s s' X type_shape
    (stuck : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent) :
  origin_forest_lt (origin_peel_common_lift parent s s' X type_shape) parent.
Proof.
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct parent as [[Γ t u B sp kind ht hu hs] [Δ R sr own sortedOwn contexts sorts]].
 cbn in value, type_shape, stuck, nonproof. subst kind B.
 destruct stuck as [stuck].
 unfold view_problem_represents in hl. cbn in hl.
 destruct hl as [[ns [n [nA [normal [rel ->]]]]]|[S [impossible _]]]; [|discriminate impossible].
 destruct (retained_lift_peel_residual Γ t s s' X n nA ns normal (eq_trans rel nonproof) stuck)
   as [nA' [residual [rel' smaller]]].
 exists [pack_comparison_certificate residual; r]. split.
 - exists (pack_comparison_certificate residual), r. split; [reflexivity|]. split; [|exact hr].
   unfold view_problem_represents. cbn. left.
   exists s, n, nA', residual. split; reflexivity.
 - unfold comparison_forest_lt, comparison_certificate_lt in *. cbn [comparison_forest_size]. lia.
Qed.

Definition try_origin_peel_common_lift (guards : typed_view_attempt) parent
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
    option (view_problem_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_type) as T return parent.(origin_request).(problem_type) = T -> _ with
 | tUp s s' X => fun type_shape => _ | _ => fun _ => None end eq_refl).
 destruct (guarded_whnf_head_using guards parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) parent.(origin_request).(problem_type_sorted)) as [stuck|]; [|exact None].
 pose (child := origin_peel_common_lift parent s s' X type_shape).
 destruct (option_map (retained_value_decision child.(origin_request) eq_refl)
   (later child (origin_peel_common_lift_lower parent s s' X type_shape stuck value nonproof supported)))
   as [[yes|error no]|]; [| |exact None].
 - refine (Some (ConvSuccess _)).
   destruct wfΣ as [w], yes as [yes]. pose proof parent.(origin_request).(problem_left_typed) as [source]. apply sq.
   exact (conversion_retype w yes source).
 - refine (Some (ConvError error _)). intro conversion. apply no.
   pose proof child.(origin_request).(problem_left_typed) as [left].
   destruct wfΣ as [w], conversion as [conversion]. apply sq.
   exact (conversion_retype w conversion left).
Defined.

(** The neutral congruence families share positivity and head evidence.
    Neutral mode retains disagreement even at an eta type; value mode turns
    it into a refutation only after establishing positivity. *)
Record origin_neutral_frame (parent : origin_view_problem) : Type := {
  origin_frame_nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false;
  origin_frame_positive : parent.(origin_request).(problem_kind) = CompareValue ->
    ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥;
  origin_frame_own_positive : parent.(origin_request).(problem_kind) = CompareValue ->
    ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥;
  origin_frame_left : ∥ C.whne Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥;
  origin_frame_own_right : ∥ C.whne Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥;
  origin_frame_common_right : parent.(origin_request).(problem_kind) = CompareValue ->
    ∥ C.whne Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_right) ∥
}.
Arguments origin_frame_nonproof {parent} _.
Arguments origin_frame_positive {parent} _ _.
Arguments origin_frame_own_positive {parent} _ _.
Arguments origin_frame_left {parent} _.
Arguments origin_frame_own_right {parent} _.
Arguments origin_frame_common_right {parent} _ _.

Definition try_origin_neutral_frame (guards : typed_view_attempt) parent (supported : origin_forest_supported parent) :
  option (origin_neutral_frame parent).
Proof.
 destruct (Sort.is_sprop parent.(origin_request).(problem_sort)) eqn:nonproof; [exact None|].
 destruct parent.(origin_request).(problem_kind) eqn:kind.
 - destruct (decide_positive_type_typed_using guards parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
   destruct (decide_positive_type_typed_using guards parent.(request_origin).(origin_type_sorted)) as [own_positive|]; [|exact None].
   destruct (guarded_neutral_head_typed_using guards _ parent.(origin_request).(problem_left_typed)) as [left|]; [|exact None].
   destruct (guarded_neutral_head_typed_using guards _ parent.(request_origin).(origin_right_typed)) as [own_right|]; [|exact None].
   pose (common_right := origin_neutral_common parent nonproof own_positive own_right).
   exact (Some {| origin_frame_nonproof := nonproof; origin_frame_positive := fun _ => positive;
     origin_frame_own_positive := fun _ => own_positive; origin_frame_left := left;
     origin_frame_own_right := own_right; origin_frame_common_right := fun _ => common_right |}).
 - assert (impossible : parent.(origin_request).(problem_kind) = CompareValue -> False).
   { intro value. rewrite kind in value. discriminate value. }
   refine (Some {| origin_frame_nonproof := nonproof;
     origin_frame_positive := fun v => False_rect _ (impossible v);
     origin_frame_own_positive := fun v => False_rect _ (impossible v);
     origin_frame_left := proj1 (origin_supported_neutrals parent kind supported);
     origin_frame_own_right := proj2 (origin_supported_neutrals parent kind supported);
     origin_frame_common_right := fun v => False_rect _ (impossible v) |}).
Defined.

Definition finish_origin_neutral_result parent (frame : origin_neutral_frame parent)
    (answer : recursive_comparison_result parent.(origin_request).(problem_context)
      parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) parent.(origin_request).(problem_type)) :
  retained_view_result parent.(origin_request).
Proof.
 destruct answer as [yes|[error no]]; [exact (RetainedDecision (ConvSuccess yes))|].
 destruct parent.(origin_request).(problem_kind) eqn:kind.
 - refine (RetainedDecision (ConvError error _)). intro converted. apply no.
   pose proof (frame.(origin_frame_positive) kind) as [positive].
   exact (neutral_conversion_agreement positive frame.(origin_frame_left)
     (frame.(origin_frame_common_right) kind) converted).
 - exact (RetainedHeadMismatch kind error no).
Defined.

Definition try_compare_origin_projection parent p inst pars ps c inst' pars' ps' c' md id cd pd
    (shape : parent.(origin_request).(problem_left) = tProj p inst pars ps c)
    (right_shape : parent.(origin_request).(problem_right) = tProj p inst' pars' ps' c')
    (declared : declared_projection Σ p md id cd pd)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (sorts : compare_sort Σ Conv ps ps') (ws' : wf_sort Σ ps')
    (frame : origin_neutral_frame parent)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (recursive_comparison_result parent.(origin_request).(problem_context)
    parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) parent.(origin_request).(problem_type)).
Proof.
 pose (Γ := parent.(origin_request).(problem_context)).
 pose (Δ := parent.(request_origin).(origin_context)).
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
 assert (left_supported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
 assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact frame.(origin_frame_nonproof). }
 pose proof frame.(origin_frame_left) as neutralL. rewrite shape in neutralL.
 pose proof frame.(origin_frame_own_right) as neutralOwn. rewrite right_shape in neutralOwn.
 assert (traceL : ∥ C.whred Σ Γ parent.(origin_request).(problem_left) (tProj p inst pars ps c) ∥).
 { rewrite <- shape. exact (sq (C.dn_red_refl Σ _ _)). }
 assert (traceR : ∥ C.whred Σ Δ parent.(origin_request).(problem_right) (tProj p inst' pars' ps' c') ∥).
 { rewrite <- right_shape. exact (sq (C.dn_red_refl Σ _ _)). }
 pose (components := retained_projection_components parent.(origin_request) p inst pars ps c md id cd pd
   declared frame.(origin_frame_nonproof) traceL neutralL
   (fun v => proj1 (positive_type_head (frame.(origin_frame_positive) v)))
   (fun v => proj1 (proj2 (positive_type_head (frame.(origin_frame_positive) v))))
   (fun v => proj2 (proj2 (positive_type_head (frame.(origin_frame_positive) v)))) left_supported).
 pose (ownComponents := retained_projection_components (origin_problem parent.(request_origin)) p inst' pars' ps' c' md id cd pd
   declared own_nonproof traceR neutralOwn
   (fun v => proj1 (positive_type_head (frame.(origin_frame_own_positive) v)))
   (fun v => proj1 (proj2 (positive_type_head (frame.(origin_frame_own_positive) v))))
   (fun v => proj2 (proj2 (positive_type_head (frame.(origin_frame_own_positive) v)))) right_supported).
 destruct (try_supported_telescope_result Γ (retained_telescope_support Γ parent.(origin_request))
   (try_origin_prefix_comparator parent (List.rev (subst_instance inst' (ind_params md : context))) pars'
     (proj_telescope_wf wfΣ declared own) (map_squash (fun d => d.2.2.2.1) (proj_node_data wfΣ declared own))
     (proj1 ownComponents) supported later)
   (List.rev (subst_instance inst (ind_params md : context))) pars pars'
   (proj_telescope_wf wfΣ declared ht) (map_squash (fun d => d.2.2.2.1) (proj_node_data wfΣ declared ht))
   (proj_right_parameters wfΣ eq_refl instances declared ht hu) (proj1 components))
   as [[walk|error no]|]; [| |exact None].
 2: { refine (Some (inr (error, _))). intro agreement. rewrite shape, right_shape in agreement.
      exact (no (projection_parameters_of_agreement eq_refl (proj1 (proj1 declared)) agreement)). }
 pose (q := {| problem_context := Γ; problem_left := c; problem_right := c';
   problem_type := tInd p.(proj_ind) inst pars; problem_sort := subst_instance_sort inst id.(ind_sort);
   problem_kind := CompareNeutral; problem_left_typed := proj_scrutinee wfΣ declared ht;
   problem_right_typed := proj_right_scrutinee wfΣ eq_refl instances declared ht hu
     (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk);
   problem_type_sorted := proj_scrutinee_sorting wfΣ declared ht |}).
 pose (origin := @Build_view_problem_origin q Δ (tInd p.(proj_ind) inst' pars')
   (subst_instance_sort inst' id.(ind_sort)) (proj_scrutinee wfΣ declared own)
   (proj_scrutinee_sorting wfΣ declared own) parent.(request_origin).(origin_contexts) (origin_sorts_instances instances _)).
 pose (child := {| origin_request := q; request_origin := origin |}).
 assert (lower : origin_forest_lt child parent).
 { apply (origin_forest_components_lower child parent supported).
   - exact (proj2 components q eq_refl).
   - exact (proj2 ownComponents (origin_problem origin) eq_refl). }
 destruct (later child lower) as [[decision|kind error no]|]; [| |exact None].
 2: { refine (Some (inr (error, _))). intro agreement. rewrite shape, right_shape in agreement.
      exact (no (projection_heads_of_agreement eq_refl agreement)). }
 destruct decision as [scrutinees|error no].
 2: { refine (Some (inr (error, _))). intro agreement. rewrite shape, right_shape in agreement.
      exact (no (projection_head_conversion_of_agreement eq_refl agreement)). }
 refine (Some (inl _)). rewrite shape, right_shape.
 exact (proj_conversion wfΣ eq_refl instances declared ht hu sorts ws'
   (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk) scrutinees).
Defined.

Definition try_origin_projection_optional (guards : typed_view_attempt) (parent : origin_view_problem)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (retained_view_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_left) as t return parent.(origin_request).(problem_left) = t -> _ with
 | tProj p inst pars ps c => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return parent.(origin_request).(problem_right) = t -> _ with
 | tProj p' inst' pars' ps' c' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 destruct (eqb p' p) eqn:field; [|exact None].
 assert (right_canonical : parent.(origin_request).(problem_right) = tProj p inst' pars' ps' c').
 { now rewrite <- (eqb_eq _ _ field). }
 destruct (instance_agree inst inst') as [instances|]; [|exact None].
 destruct (normal_sort_eqb Σ ps ps') eqn:sorts; [|exact None].
 destruct (wf_sort_dec (Σ := Σ) ps') as [ws'|]; [|exact None].
 destruct (lookup_inductive Σ p.(proj_ind)) as [[md id]|] eqn:lookup; [|exact None].
 destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor; [|exact None].
 destruct (nth_error id.(ind_projs) p.(proj_arg)) as [pd|] eqn:projection; [|exact None].
 destruct (eqb p.(proj_npars) md.(ind_npars)) eqn:npars; [|exact None].
 assert (declared : declared_projection Σ p md id cd pd).
 { split; [split; [|exact ctor]|split; [exact projection|exact (eq_sym (eqb_eq _ _ npars))]].
   apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
 destruct (try_origin_neutral_frame guards parent supported) as [frame|]; [|exact None].
 exact (option_map (finish_origin_neutral_result parent frame)
   (try_compare_origin_projection parent p inst pars ps c inst' pars' ps' c' md id cd pd
     shape right_canonical declared instances (proj1 (normal_sort_eqb_spec Σ ps ps') sorts) ws'
     frame supported later)).
Defined.

(** Paired requests preserve the original certificates on both sides through
    head and assigned-type reduction, guards, and supported component walks.
    The remaining congruence uses the retained attempt with the accumulated
    guard cache. *)
Section OriginRecursiveDefinitions.
Context (parent : origin_view_problem) (Γ Δ : context)
  (supported : origin_forest_supported parent)
  (leftSupported : view_problem_supported parent.(origin_request))
  (rightSupported : view_problem_supported (origin_problem parent.(request_origin)))
  (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))).
Section Types.
Context (Ξ Ξ' : context) (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥).
Fixpoint try_origin_def_types (ds ds' : mfixpoint)
    (covered : retained_mfix_covered parent.(origin_request) Γ Ξ ds)
    (ownCovered : retained_mfix_covered (origin_problem parent.(request_origin)) Δ Ξ' ds')
    (frames : recursive_frames_agree ds ds' = true)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    (ownTypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Δ) ds' ∥)
    {struct ds} :
    option ((∥ definition_type_relation Γ ds ds' ∥
    + (conversion_error * (∥ All2 (fun d d' =>
        cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
        ds ds' ∥ -> False)))).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (Some (inl (sq All2_nil))).
  - discriminate frames.
  - discriminate frames.
  - pose proof (ehead := recursive_frames_head frames).
    pose proof (etail := recursive_frames_tail frames).
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (htype' := def_type_typing (head_squash htypes').1).
    pose (q := {| problem_context := Γ; problem_left := d.(dtype); problem_right := d'.(dtype);
      problem_type := tSort d.(dsort); problem_sort := Sort.super d.(dsort); problem_kind := CompareValue;
      problem_left_typed := htype; problem_right_typed := def_type_moved wfΣ ehead htype htype';
      problem_type_sorted := def_sort_typing wfΣ htype |}).
    pose (ownType := def_type_typing (head_squash ownTypes).1).
    pose (origin := @Build_view_problem_origin q Δ (tSort d'.(dsort)) (Sort.super d'.(dsort))
      ownType (def_sort_typing wfΣ ownType) contexts (origin_sorts_super (origin_sorts_eqb (recursive_frames_sorts frames)))).
    pose (child := {| origin_request := q; request_origin := origin |}).
    assert (lower : origin_forest_lt child parent).
    { apply (origin_forest_components_lower child parent supported).
      - exact (retained_mfix_type_lower parent.(origin_request) Γ Ξ d ds q leftSupported covered eq_refl).
      - exact (retained_mfix_type_lower (origin_problem parent.(request_origin)) Δ Ξ' d' ds'
          (origin_problem origin) rightSupported ownCovered eq_refl). }
    destruct (option_map (retained_value_decision q eq_refl) (later child lower)) as [attempt_component_0|]; [|exact None].
    destruct attempt_component_0
      as [conv|e no];
      [|exact (Some (inr (e, fun block => no (all2_head_squash block).1)))].
    destruct (try_origin_def_types ds ds'
      (retained_mfix_tail _ _ _ _ _ covered) (retained_mfix_tail _ _ _ _ _ ownCovered)
      etail (head_squash htypes).2 (head_squash htypes').2 (head_squash ownTypes).2) as [attempt_component_1|]; [|exact None].
    destruct attempt_component_1 as [rest|[etail' no]];
      [|exact (Some (inr (etail', fun block => no (all2_head_squash block).2)))].
    refine (Some (inl _)).
    destruct (def_type_relation ehead conv (def_type_moved wfΣ ehead htype htype')) as [c].
    destruct rest as [r].
    exact (sq (All2_cons c r)).
Defined.

End Types.
Section Bodies.
Context (mfix mfix' : mfixpoint)
  (ccfix : ∥ cumul_ctx Σ (Γ ,,, fix_context mfix) (Γ ,,, fix_context mfix') ∥)
  (hwfix : ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥)
  (elen : #|fix_context mfix'| = #|fix_context mfix|)
  (bodyContexts : ∥ EC.ctx_moves (Σ := Σ) (Γ ,,, fix_context mfix) (Δ ,,, fix_context mfix') ∥).
Fixpoint try_origin_def_bodies (ds ds' : mfixpoint)
    (covered : retained_mfix_covered parent.(origin_request) Γ (fix_context mfix) ds)
    (ownCovered : retained_mfix_covered (origin_problem parent.(request_origin)) Δ (fix_context mfix') ds')
    (frames : recursive_frames_agree ds ds' = true)
    (relation : ∥ definition_type_relation Γ ds ds' ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix) Γ) ds ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix') Γ) ds' ∥)
    (ownTypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Δ) ds' ∥)
    (ownBodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Δ) ds' ∥)
    {struct ds} :
    option ((∥ definition_body_relation Γ mfix ds ds' ∥
    + (conversion_error * (∥ All2 (fun d d' =>
        cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv d.(dbody) d'.(dbody)
          (lift0 #|fix_context mfix| d.(dtype))) ds ds' ∥ -> False)))).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (Some (inl (sq All2_nil))).
  - discriminate frames.
  - discriminate frames.
  - pose proof (ehead := recursive_frames_head frames).
    pose proof (etail := recursive_frames_tail frames).
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (hbody := def_body_typing (head_squash hbodies).1).
    pose proof (types := map_squash (fun x => x.1)
      (all2_head_squash relation).1).
    pose (q := {| problem_context := Γ ,,, fix_context mfix;
      problem_left := d.(dbody); problem_right := d'.(dbody);
      problem_type := lift0 #|fix_context mfix| d.(dtype); problem_sort := d.(dsort);
      problem_kind := CompareValue; problem_left_typed := hbody;
      problem_right_typed := def_body_moved wfΣ ehead ccfix hwfix elen htype hbody types
        (def_body_typing (head_squash hbodies').1);
      problem_type_sorted := def_lifted_sorting wfΣ hbody htype |}).
    pose (ownBody := def_body_typing (head_squash ownBodies).1).
    pose (ownType := def_type_typing (head_squash ownTypes).1).
    pose (origin := @Build_view_problem_origin q (Δ ,,, fix_context mfix')
      (lift0 #|fix_context mfix'| d'.(dtype)) d'.(dsort)
      ownBody (def_lifted_sorting wfΣ ownBody ownType) bodyContexts (origin_sorts_compare (origin_sorts_eqb (recursive_frames_sorts frames)))).
    pose (child := {| origin_request := q; request_origin := origin |}).
    assert (lower : origin_forest_lt child parent).
    { apply (origin_forest_components_lower child parent supported).
      - exact (retained_mfix_body_lower parent.(origin_request) Γ (fix_context mfix) d ds q
          leftSupported covered eq_refl).
      - exact (retained_mfix_body_lower (origin_problem parent.(request_origin)) Δ (fix_context mfix') d' ds'
          (origin_problem origin) rightSupported ownCovered eq_refl). }
    destruct (option_map (retained_value_decision q eq_refl) (later child lower)) as [attempt_component_0|]; [|exact None].
    destruct attempt_component_0 as [conv|e no];
      [|exact (Some (inr (e, fun block => no (all2_head_squash block).1)))].
    destruct (try_origin_def_bodies ds ds'
      (retained_mfix_tail _ _ _ _ _ covered) (retained_mfix_tail _ _ _ _ _ ownCovered)
      etail (all2_head_squash relation).2 (head_squash htypes).2
      (head_squash hbodies).2 (head_squash hbodies').2 (head_squash ownTypes).2 (head_squash ownBodies).2) as [attempt_component_1|]; [|exact None].
    destruct attempt_component_1 as [rest|[etail' no]];
      [|exact (Some (inr (etail', fun block => no (all2_head_squash block).2)))].
    refine (Some (inl _)).
    destruct (def_comparison_types ehead types conv) as [c].
    destruct rest as [r].
    exact (sq (All2_cons c r)).
Defined.

End Bodies.
End OriginRecursiveDefinitions.

Definition try_origin_recursive_definitions (parent : origin_view_problem) Γ Δ ds ds'
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (covered : retained_mfix_covered parent.(origin_request) Γ (fix_context ds) ds)
    (ownCovered : retained_mfix_covered (origin_problem parent.(request_origin)) Δ (fix_context ds') ds')
    (frames : recursive_frames_agree ds ds' = true)
    (hwfix : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
    (hwfix' : ∥ wf_local Σ (Γ ,,, fix_context ds') ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds') Γ) ds' ∥)
    (ownTypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Δ) ds' ∥)
    (ownBodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds') Δ) ds' ∥) :
    option ((∥ cumul_mfixpoint (fun Ξ t u A => cumulSpec0 typing Σ Ξ Conv t u A)
      (compare_sort Σ Conv) Γ ds ds' ∥) +
    (conversion_error * (∥ cumul_mfixpoint (fun Ξ t u A => cumulSpec0 typing Σ Ξ Conv t u A)
      (compare_sort Σ Conv) Γ ds ds' ∥ -> False))).
Proof.
 assert (leftSupported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
 assert (rightSupported : view_problem_supported (origin_problem parent.(request_origin))).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 destruct (try_origin_def_types parent Γ Δ supported leftSupported rightSupported later
   (fix_context ds) (fix_context ds') contexts ds ds' covered ownCovered frames htypes htypes' ownTypes)
   as [[relation|[error no]]|]; [| |exact None].
 2: { exact (Some (inr (error, fun block => no (map_squash
        (fun r => All2_impl r (fun d d' c => c.1)) block)))). }
 pose (cc := recursive_contexts_conv wfΣ hwfix relation).
 assert (bodyContexts : ∥ EC.ctx_moves (Σ := Σ) (Γ ,,, fix_context ds) (Δ ,,, fix_context ds') ∥).
 { destruct cc as [cc].
   pose proof (origin_contexts_same_extension (fix_context ds') contexts hwfix') as [extended].
   destruct hwfix as [hwfix]. destruct hwfix' as [hwfix']. destruct wfΣ as [w]. apply sq.
   exact (EC.ctx_moves_trans (EC.ctx_moves_of_conv w hwfix hwfix' cc) extended). }
 assert (ccumul : ∥ cumul_ctx Σ (Γ ,,, fix_context ds) (Γ ,,, fix_context ds') ∥).
 { destruct cc as [cc]. exact (sq (conv_ctx_cumul_ctx cc)). }
 destruct (try_origin_def_bodies parent Γ Δ supported leftSupported rightSupported later ds ds'
   ccumul hwfix (recursive_frames_length frames) bodyContexts ds ds' covered ownCovered
   frames relation htypes hbodies hbodies' ownTypes ownBodies) as [[defs|[error no]]|]; [| |exact None].
 - exact (Some (inl defs)).
 - exact (Some (inr (error, fun block => no (map_squash
      (fun r => All2_impl r (fun d d' c => c.2.1)) block)))).
Defined.

Definition try_origin_recursive_block (parent : origin_view_problem)
    Γ Δ ds ds' args args'
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (covered : recursive_walks_covered parent.(origin_request) Γ ds args)
    (ownCovered : recursive_walks_covered (origin_problem parent.(request_origin)) Δ ds' args')
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
    forall t u A s R sr, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
      ∥ typing Σ Γ A (tSort s) ∥ -> ∥ typing Σ Δ u R ∥ -> ∥ typing Σ Δ R (tSort sr) ∥ ->
      option (recursive_comparison_result Γ t u A).
Proof.
 intros t u A s R sr ht hu hAs own ownSort.
 destruct (reject_neutral_metadata Γ t u) as [[error no]|];
   [exact (Some (inr (error, no)))|].
 refine (match t as t0, u as u0 return
   ∥ typing Σ Γ t0 A ∥ -> ∥ typing Σ Γ u0 A ∥ -> ∥ typing Σ Δ u0 R ∥ ->
   option (recursive_comparison_result Γ t0 u0 A) with
 | tFix block idx, tFix block' idx' => fun ht hu own => _
 | tCoFix block idx, tCoFix block' idx' => fun ht hu own => _
 | _, _ => fun _ _ _ => None end ht hu own).
 - destruct (eqb idx' idx) eqn:indices; [|exact None].
   destruct (recursive_frames_agree block block') eqn:frames; [|exact None].
   destruct (eqb (tFix block 0) (tFix ds 0)) eqn:sameL; [|exact None].
   destruct (eqb (tFix block' 0) (tFix ds' 0)) eqn:sameR; [|exact None].
   assert (eidx : idx' = idx) by exact (eqb_eq _ _ indices).
   assert (sameBlock : block = ds).
   { pose proof (eqb_eq _ _ sameL) as e. noconf e. reflexivity. }
   assert (sameBlock' : block' = ds').
   { pose proof (eqb_eq _ _ sameR) as e. noconf e. reflexivity. }
   assert (defs : retained_mfix_covered parent.(origin_request) Γ (fix_context block) block).
   { intros cert rep. rewrite sameBlock. exact (proj1 (covered cert rep)). }
   assert (ownDefs : retained_mfix_covered (origin_problem parent.(request_origin)) Δ (fix_context block') block').
   { intros cert rep. rewrite sameBlock'. exact (proj1 (ownCovered cert rep)). }
   destruct (try_origin_recursive_definitions parent Γ Δ block block' supported later contexts defs ownDefs frames
     (fix_block_context_wf wfΣ ht) (fix_block_context_wf wfΣ hu)
     (map_squash fst (fix_block_data wfΣ ht)) (map_squash fst (fix_block_data wfΣ hu))
     (map_squash snd (fix_block_data wfΣ ht)) (map_squash snd (fix_block_data wfΣ hu))
     (map_squash fst (fix_block_data wfΣ own)) (map_squash snd (fix_block_data wfΣ own)))
     as [[related|[error no]]|]; [| |exact None].
   + exact (Some (inl (fix_conversion wfΣ eidx ht hu related))).
   + exact (Some (inr (error, fun agreement => no (recursive_fix_agreement eidx frames (map_squash fst (fix_block_data wfΣ ht)) (map_squash fst (fix_block_data wfΣ hu)) agreement)))).
 - destruct (eqb idx' idx) eqn:indices; [|exact None].
   destruct (recursive_frames_agree block block') eqn:frames; [|exact None].
   destruct (eqb (tFix block 0) (tFix ds 0)) eqn:sameL; [|exact None].
   destruct (eqb (tFix block' 0) (tFix ds' 0)) eqn:sameR; [|exact None].
   assert (eidx : idx' = idx) by exact (eqb_eq _ _ indices).
   assert (sameBlock : block = ds).
   { pose proof (eqb_eq _ _ sameL) as e. noconf e. reflexivity. }
   assert (sameBlock' : block' = ds').
   { pose proof (eqb_eq _ _ sameR) as e. noconf e. reflexivity. }
   assert (defs : retained_mfix_covered parent.(origin_request) Γ (fix_context block) block).
   { intros cert rep. rewrite sameBlock. exact (proj1 (covered cert rep)). }
   assert (ownDefs : retained_mfix_covered (origin_problem parent.(request_origin)) Δ (fix_context block') block').
   { intros cert rep. rewrite sameBlock'. exact (proj1 (ownCovered cert rep)). }
   destruct (try_origin_recursive_definitions parent Γ Δ block block' supported later contexts defs ownDefs frames
     (cofix_block_context_wf wfΣ ht) (cofix_block_context_wf wfΣ hu)
     (map_squash fst (cofix_block_data wfΣ ht)) (map_squash fst (cofix_block_data wfΣ hu))
     (map_squash snd (cofix_block_data wfΣ ht)) (map_squash snd (cofix_block_data wfΣ hu))
     (map_squash fst (cofix_block_data wfΣ own)) (map_squash snd (cofix_block_data wfΣ own)))
     as [[related|[error no]]|]; [| |exact None].
   + exact (Some (inl (cofix_conversion wfΣ eidx ht hu related))).
   + exact (Some (inr (error, fun agreement => no (recursive_cofix_agreement eidx frames (map_squash fst (cofix_block_data wfΣ ht)) (map_squash fst (cofix_block_data wfΣ hu)) agreement)))).
Defined.

Lemma positive_whnf_context_conversion {Γ Δ t A s}
 (typed : ∥ typing Σ Γ t A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (head : ∥ TypingCertificates.whnf Σ Γ t ∥)
 (positive : ∥ declarative_positive_type Σ Γ A ∥) (nonproof : Sort.is_sprop s = false)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) (target_wf : ∥ wf_local Σ Δ ∥) :
 ∥ TypingCertificates.whnf Σ Δ t ∥.
Proof.
 destruct head as [head]. unfold TypingCertificates.whnf in head. depelim head.
 - apply (map_squash (TypingCertificates.dn_whnf_ne Σ Δ _)).
   eapply (positive_neutral_context_conversion);
     [exact typed|exact sorted|constructor; eassumption|exact positive|exact nonproof|exact contexts|exact target_wf].
 - exact (sq (TypingCertificates.dn_whnf_sort Σ Δ _)).
 - exact (sq (TypingCertificates.dn_whnf_prod Σ Δ _ _ _ _ _)).
 - exact (sq (TypingCertificates.dn_whnf_lambda Σ Δ _ _ _ _ _ _)).
 - exact (sq (TypingCertificates.dn_whnf_ind Σ Δ _ _ _)).
 - exact (sq (TypingCertificates.dn_whnf_construct Σ Δ _ _ _ _)).
 - exact (sq (TypingCertificates.dn_whnf_cofix Σ Δ _ _)).
 - exact (sq (TypingCertificates.dn_whnf_prim Σ Δ _)).
 - exact (sq (TypingCertificates.dn_whnf_cofix_app Σ Δ _ _ _)).
 - (* a stuck lift of a neutral code: the code is neutral at its sort *)
   destruct typed as [typed], wfΣ as [w].
   destruct (PCUICConversionBoundary.inversion_tUp typed) as [code [_ _]].
   pose proof (type_Sort Σ Γ _ (typing_wf_local code) (typing_wf_sort w code)) as codeSorted.
   match goal with h : C.certified_derivation Σ (C.nj_whne Γ _) |- _ =>
     rename h into inner end.
   destruct (positive_neutral_context_conversion (sq code) (sq codeSorted) (sq inner)
     (sq (dpt_sort Σ Γ _)) ltac:(match goal with |- Sort.is_sprop (Sort.super ?k) = _ =>
       destruct k; reflexivity end) contexts target_wf) as [neutral].
   exact (sq (TypingCertificates.dn_whnf_up_ne Σ Δ _ _ _ e neutral)).
 - exact (sq (TypingCertificates.dn_whnf_up_ind Σ Δ _ _ _ _ _ e)).
 - exact (sq (TypingCertificates.dn_whnf_up_sort Σ Δ _ _ _ e)).
Qed.

(** ** Chains between application codomains

    Two applications whose codomain sorts differ but agree in relevance are
    compared through a chain between their codomains under the left binder
    (TO_REVIEW 1.12, note 30). The chain comparison walks both codomains to
    weak-head normal form. It splits two products into a domain request and
    a chain between the codomains, and it compares two other types through
    their cores, the codomains of their outer stuck lifts. *)
Record el_state := {
  el_context : context; el_own : context;
  el_left : term; el_right : term;
  el_left_sort : sort; el_right_sort : sort;
  el_left_typed : ∥ typing Σ el_context el_left (tSort el_left_sort) ∥;
  el_own_typed : ∥ typing Σ el_own el_right (tSort el_right_sort) ∥;
  el_contexts : ∥ EC.ctx_moves (Σ := Σ) el_context el_own ∥ }.

Definition el_represents (st : el_state) (certs : list (@comparison_certificate cf gc Σ)) : Prop :=
  exists nl nr (l : C.deep_type Σ st.(el_context) st.(el_left) nl st.(el_left_sort))
    (r : C.deep_type Σ st.(el_own) st.(el_right) nr st.(el_right_sort)),
    certs = [pack_comparison_certificate l; pack_comparison_certificate r].

Definition el_lt := supported_retained_forest_request_lt el_represents.

Definition el_below (st : el_state) (parent : origin_view_problem) : Prop :=
  forall certs, origin_forest_represents parent certs ->
    exists certs', el_represents st certs' /\ comparison_forest_lt certs' certs.

Definition el_result (st : el_state) :=
  conversion_result (∥ Chain Σ st.(el_context) st.(el_left) st.(el_right) ∥).

Lemma el_right_common st :
  ∥ typing Σ st.(el_context) st.(el_right) (tSort st.(el_right_sort)) ∥.
Proof.
  pose proof st.(el_left_typed) as [l]. pose proof st.(el_own_typed) as [o].
  pose proof st.(el_contexts) as [c]. destruct wfΣ as [w]. apply sq.
  exact (EC.ctx_moves_typing w c o).
Qed.

Lemma el_own_conversion st u
    (converted : ∥ cumulSpec0 typing Σ st.(el_own) Conv st.(el_right) u (tSort st.(el_right_sort)) ∥) :
  ∥ cumulSpec0 typing Σ st.(el_context) Conv st.(el_right) u (tSort st.(el_right_sort)) ∥.
Proof.
  pose proof st.(el_left_typed) as [l]. pose proof st.(el_contexts) as [c].
  destruct converted as [converted], wfΣ as [w]. apply sq.
  exact (EC.ctx_moves_cumul w c converted).
Qed.

Lemma el_own_whnf st (head : ∥ C.whnf Σ st.(el_context) st.(el_right) ∥) :
  ∥ C.whnf Σ st.(el_own) st.(el_right) ∥.
Proof.
  pose proof (el_right_common st) as typed. pose proof st.(el_own_typed) as [o].
  pose proof typed as [t]. destruct wfΣ as [w].
  eapply (positive_whnf_context_conversion typed
    (sort_of_sort_typing (typing_context typed) (typing_wf_sort w t)) head
    (sq (dpt_sort Σ _ _))); [|exact st.(el_contexts)|exact (sq (typing_wf_local o))].
  destruct st.(el_right_sort); reflexivity.
Qed.

Lemma el_supported st parent (supported : origin_forest_supported parent)
    (below : el_below st parent) : ∥ { certs & el_represents st certs } ∥.
Proof.
  destruct supported as [[certs represented]].
  destruct (below certs represented) as [certs' [represented' _]].
  exact (sq (existT _ certs' represented')).
Qed.

Lemma el_below_lower child st parent (lower : el_lt child st) (below : el_below st parent) :
  el_below child parent.
Proof.
  intros certs represented.
  destruct (below certs represented) as [certs' [represented' smaller]].
  destruct lower as [_ measured].
  destruct (measured certs' represented') as [certs'' [represented'' smaller']].
  exists certs''. split; [exact represented''|].
  unfold comparison_forest_lt in *. lia.
Qed.

Lemma el_request_lower (child : origin_view_problem) st parent
    (supported : origin_forest_supported parent) (below : el_below st parent)
    (measured : forall certs, el_represents st certs -> exists certs',
      origin_forest_represents child certs' /\
      comparison_forest_size certs' <= comparison_forest_size certs) :
  origin_forest_lt child parent.
Proof.
  split; [exact supported|]. intros certs represented.
  destruct (below certs represented) as [certs' [represented' smaller]].
  destruct (measured certs' represented') as [certs'' [represented'' smaller']].
  exists certs''. split; [exact represented''|]. unfold comparison_forest_lt in *. lia.
Qed.

Lemma el_step_lower st st' parent (supported : origin_forest_supported parent)
    (below : el_below st parent)
    (measured : forall certs, el_represents st certs -> exists certs',
      el_represents st' certs' /\ comparison_forest_lt certs' certs) :
  el_lt st' st.
Proof. split; [exact (el_supported st parent supported below)|exact measured]. Qed.

(** One weak-head step of either side. *)
Definition el_step_left st u (typed : ∥ typing Σ st.(el_context) u (tSort st.(el_left_sort)) ∥) : el_state :=
  {| el_context := st.(el_context); el_own := st.(el_own); el_left := u; el_right := st.(el_right);
     el_left_sort := st.(el_left_sort); el_right_sort := st.(el_right_sort);
     el_left_typed := typed; el_own_typed := st.(el_own_typed); el_contexts := st.(el_contexts) |}.

Definition el_step_right st u (typed : ∥ typing Σ st.(el_own) u (tSort st.(el_right_sort)) ∥) : el_state :=
  {| el_context := st.(el_context); el_own := st.(el_own); el_left := st.(el_left); el_right := u;
     el_left_sort := st.(el_left_sort); el_right_sort := st.(el_right_sort);
     el_left_typed := st.(el_left_typed); el_own_typed := typed; el_contexts := st.(el_contexts) |}.

Lemma el_step_left_measured st u typed
    (step : ∥ C.whred1 Σ st.(el_context) st.(el_left) u ∥)
    (converted : ∥ cumulSpec0 typing Σ st.(el_context) Conv st.(el_left) u (tSort st.(el_left_sort)) ∥)
    certs :
  el_represents st certs -> exists certs',
    el_represents (el_step_left st u typed) certs' /\ comparison_forest_lt certs' certs.
Proof.
  intros [nl [nr [l [r ->]]]]. destruct step as [step], converted as [converted].
  destruct (retained_type_term_residual _ _ _ _ _ l step converted) as [residual smaller].
  exists [pack_comparison_certificate residual; pack_comparison_certificate r]. split.
  - exists nl, nr, residual, r. reflexivity.
  - unfold comparison_forest_lt, comparison_certificate_lt in *. cbn [comparison_forest_size]. lia.
Qed.

Lemma el_step_right_measured st u typed
    (step : ∥ C.whred1 Σ st.(el_own) st.(el_right) u ∥)
    (converted : ∥ cumulSpec0 typing Σ st.(el_own) Conv st.(el_right) u (tSort st.(el_right_sort)) ∥)
    certs :
  el_represents st certs -> exists certs',
    el_represents (el_step_right st u typed) certs' /\ comparison_forest_lt certs' certs.
Proof.
  intros [nl [nr [l [r ->]]]]. destruct step as [step], converted as [converted].
  destruct (retained_type_term_residual _ _ _ _ _ r step converted) as [residual smaller].
  exists [pack_comparison_certificate l; pack_comparison_certificate residual]. split.
  - exists nl, nr, l, residual. reflexivity.
  - unfold comparison_forest_lt, comparison_certificate_lt in *. cbn [comparison_forest_size]. lia.
Qed.

(** A weak-head normal type, recognizing the stuck lifts. *)
Definition el_whnf (guards : typed_view_attempt) Γ X s
    (typed : ∥ typing Σ Γ X (tSort s) ∥) : option (∥ C.whnf Σ Γ X ∥) :=
  guarded_whnf_head_using guards Γ X typed.

(** The requests of the chain comparison: the domains of two products, and
    the cores of two other weak-head normal types. *)
Definition el_domain_state {Γ Δ na sa sb A B na' sa' sb' A' B' sX sY}
    (hX : ∥ typing Σ Γ (tProd na sa sb A B) (tSort sX) ∥)
    (hYo : ∥ typing Σ Δ (tProd na' sa' sb' A' B') (tSort sY) ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) : el_state :=
  {| el_context := Γ; el_own := Δ; el_left := A; el_right := A';
     el_left_sort := sa; el_right_sort := sa';
     el_left_typed := prod_domain wfΣ hX; el_own_typed := prod_domain wfΣ hYo;
     el_contexts := contexts |}.

Lemma el_domain_measured {Γ Δ na sa sb A B na' sa' sb' A' B' sX sY} hX hYo contexts certs :
  el_represents (Build_el_state Γ Δ (tProd na sa sb A B) (tProd na' sa' sb' A' B') sX sY hX hYo contexts) certs ->
  exists certs', el_represents
    (@el_domain_state Γ Δ na sa sb A B na' sa' sb' A' B' sX sY hX hYo contexts) certs' /\
    comparison_forest_lt certs' certs.
Proof.
  intros [nl [nr [l [r ->]]]].
  pose proof wfΣ as [w]. pose proof hNorm as [norm]. pose proof hInj as [inj].
  destruct (EC.deep_type_prod_parts w norm inj _ _ _ _ _ _ _ _ l) as [nA [dA [nB [dB [lA _]]]]].
  destruct (EC.deep_type_prod_parts w norm inj _ _ _ _ _ _ _ _ r) as [nA' [dA' [nB' [dB' [lA' _]]]]].
  exists [pack_comparison_certificate dA; pack_comparison_certificate dA']. split.
  - exists nA, nA', dA, dA'. reflexivity.
  - unfold comparison_forest_lt. cbn [comparison_forest_size].
    apply Nat.add_lt_mono; [exact lA|]. apply Nat.add_lt_mono_r. exact lA'.
Qed.

Definition el_codomain_state {Γ Δ na sa sb A B na' sa' sb' A' B' sX sY}
    (hX : ∥ typing Σ Γ (tProd na sa sb A B) (tSort sX) ∥)
    (hY : ∥ typing Σ Γ (tProd na' sa' sb' A' B') (tSort sY) ∥)
    (hYo : ∥ typing Σ Δ (tProd na' sa' sb' A' B') (tSort sY) ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) (annots : eq_binder_annot na na')
    (domains : ∥ Chain Σ Γ A A' ∥) : el_state :=
  {| el_context := Γ ,, vass na sa A; el_own := Δ ,, vass na' sa' A';
     el_left := B; el_right := B'; el_left_sort := sb; el_right_sort := sb';
     el_left_typed := prod_codomain wfΣ hX; el_own_typed := prod_codomain wfΣ hYo;
     el_contexts := origin_contexts_vass Γ Δ na na' sa sa' A A' contexts (typing_context (prod_codomain wfΣ hX)) (typing_context (prod_codomain wfΣ hYo)) domains |}.

Lemma el_codomain_measured {Γ Δ na sa sb A B na' sa' sb' A' B' sX sY} hX hY hYo contexts
    annots domains certs :
  el_represents (Build_el_state Γ Δ (tProd na sa sb A B) (tProd na' sa' sb' A' B') sX sY hX hYo contexts) certs ->
  exists certs', el_represents
    (@el_codomain_state Γ Δ na sa sb A B na' sa' sb' A' B' sX sY hX hY hYo contexts annots domains) certs' /\
    comparison_forest_lt certs' certs.
Proof.
  intros [nl [nr [l [r ->]]]].
  pose proof wfΣ as [w]. pose proof hNorm as [norm]. pose proof hInj as [inj].
  destruct (EC.deep_type_prod_parts w norm inj _ _ _ _ _ _ _ _ l) as [nA [dA [nB [dB [_ lB]]]]].
  destruct (EC.deep_type_prod_parts w norm inj _ _ _ _ _ _ _ _ r) as [nA' [dA' [nB' [dB' [_ lB']]]]].
  exists [pack_comparison_certificate dB; pack_comparison_certificate dB']. split.
  - exists nB, nB', dB, dB'. reflexivity.
  - unfold comparison_forest_lt. cbn [comparison_forest_size].
    apply Nat.add_lt_mono; [exact lB|]. apply Nat.add_lt_mono_r. exact lB'.
Qed.

Definition el_core_request {Γ Δ X Y sX sY}
    (hX : ∥ typing Σ Γ X (tSort sX) ∥) (hY : ∥ typing Σ Γ Y (tSort sY) ∥)
    (hYo : ∥ typing Σ Δ Y (tSort sY) ∥) (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (sorts : compare_sort Σ Conv (EC.core_sort X sX) (EC.core_sort Y sY))
    (ws : wf_sort Σ (EC.core_sort X sX)) (ws' : wf_sort Σ (EC.core_sort Y sY)) :
    origin_view_problem :=
  let q := {| problem_context := Γ; problem_left := lift_core X; problem_right := lift_core Y;
    problem_type := tSort (EC.core_sort X sX); problem_sort := Sort.super (EC.core_sort X sX);
    problem_kind := CompareValue;
    problem_left_typed := map_squash EC.core_typing hX;
    problem_right_typed := retarget_sort wfΣ (map_squash EC.core_typing hY) sorts ws;
    problem_type_sorted := sort_of_sort_typing (typing_context hX) ws |} in
  {| origin_request := q;
     request_origin := @Build_view_problem_origin q Δ
       (tSort (EC.core_sort Y sY)) (Sort.super (EC.core_sort Y sY))
       (map_squash EC.core_typing hYo) (sort_of_sort_typing (typing_context hYo) ws') contexts (origin_sorts_super sorts) |}.

Lemma el_core_lower {Γ Δ X Y sX sY} hX hY hYo contexts sorts ws ws'
    (wX : ∥ C.whnf Σ Γ X ∥) (wYo : ∥ C.whnf Σ Δ Y ∥)
    (pX : is_prod X = false) (pY : is_prod Y = false) certs :
  el_represents (Build_el_state Γ Δ X Y sX sY hX hYo contexts) certs ->
  exists certs', origin_forest_represents
    (@el_core_request Γ Δ X Y sX sY hX hY hYo contexts sorts ws ws') certs' /\
    comparison_forest_size certs' <= comparison_forest_size certs.
Proof.
  intros [nl [nr [l [r ->]]]].
  pose proof wfΣ as [w]. pose proof hNorm as [norm]. pose proof hInj as [inj].
  destruct wX as [wX], wYo as [wYo].
  destruct (EC.deep_type_core w norm inj Γ X X nl sX l (C.dn_red_refl Σ Γ X) wX pX)
    as [n0 [core le]].
  destruct (EC.deep_type_core w norm inj Δ Y Y nr sY r (C.dn_red_refl Σ Δ Y) wYo pY)
    as [n1 [core' le']].
  exists [pack_comparison_certificate core; pack_comparison_certificate core']. split.
  - exists (pack_comparison_certificate core), (pack_comparison_certificate core').
    split; [reflexivity|]. split.
    + right. exists (EC.core_sort X sX). split; [reflexivity|]. exists n0, core. reflexivity.
    + right. exists (EC.core_sort Y sY). split; [reflexivity|]. exists n1, core'. reflexivity.
  - cbn [comparison_forest_size]. apply Nat.add_le_mono; [exact le|].
    apply Nat.add_le_mono; [exact le'|reflexivity].
Qed.

Lemma el_common_whnf st (head : ∥ C.whnf Σ st.(el_own) st.(el_right) ∥) :
  ∥ C.whnf Σ st.(el_context) st.(el_right) ∥.
Proof.
  pose proof st.(el_own_typed) as typed. pose proof typed as [o].
  pose proof st.(el_left_typed) as [l]. pose proof st.(el_contexts) as [contexts].
  destruct wfΣ as [w].
  eapply (positive_whnf_context_conversion typed
    (sort_of_sort_typing (typing_context typed) (typing_wf_sort w o)) head
    (sq (dpt_sort Σ _ _))).
  - destruct st.(el_right_sort); reflexivity.
  - exact (sq (EC.ctx_moves_sym contexts)).
  - exact (sq (typing_wf_local l)).
Qed.

(** Guard queries met by the chain comparison lie under the certificates of
    its state (TO_REVIEW 1.12, note 31). *)
Lemma el_type_guard_bound Γ X n S (normal : C.deep_type Σ Γ X n S) :
  singleton_spine_bound Γ X (comparison_certificate_size (pack_comparison_certificate normal)).
Proof. exact (retained_singleton_spine_requests _ normal). Qed.

Definition el_guards_bounded st Γ' t : Prop :=
  forall certs, el_represents st certs ->
    exists bound, singleton_spine_bound Γ' t bound /\ bound <= comparison_forest_size certs.

Lemma el_left_guards_bounded st : el_guards_bounded st st.(el_context) st.(el_left).
Proof.
  intros certs [nl [nr [l [r ->]]]]. eexists. split; [exact (el_type_guard_bound _ _ _ _ l)|].
  cbn [comparison_forest_size]. lia.
Qed.

Lemma el_right_guards_bounded st : el_guards_bounded st st.(el_own) st.(el_right).
Proof.
  intros certs [nl [nr [l [r ->]]]]. eexists. split; [exact (el_type_guard_bound _ _ _ _ r)|].
  cbn [comparison_forest_size]. lia.
Qed.

Lemma el_guard_lower st parent (supported : origin_forest_supported parent)
    (below : el_below st parent) Γ' t (bounded : el_guards_bounded st Γ' t)
    (found : retained_guard_query Γ' t) :
  origin_forest_lt (origin_own_request (singleton_guard_problem found.(rq_view) found.(rq_typed))) parent.
Proof.
  split; [exact supported|]. intros certs represented.
  destruct (below certs represented) as [certs' [rep' smaller']].
  destruct (bounded certs' rep') as [bound [covered le]].
  destruct (covered _ found.(rq_position) found.(rq_view) _ found.(rq_typed))
    as [nl [nr [left [right smaller]]]].
  exists [pack_comparison_certificate left; pack_comparison_certificate right]. split.
  - apply origin_own_represents.
    do 2 eexists. split; [reflexivity|].
    split; right; exists found.(rq_predicate).(psort); (split; [reflexivity|]).
    + exists nl, left. reflexivity.
    + exists nr, right. reflexivity.
  - unfold comparison_forest_lt in *. cbn [comparison_forest_size] in *. lia.
Qed.

Section ElCompare.
Context (guards : typed_view_attempt) (parent : origin_view_problem)
  (supported : origin_forest_supported parent)
  (later : forall child, origin_forest_lt child parent ->
    option (retained_view_result child.(origin_request))).

(** A guard query met in the chain comparison is answered by the parent's
    recursion and cached (TO_REVIEW 1.12, note 31). *)
Definition el_discover (otherwise : typed_view_attempt) Γ' t T (typed : ∥ typing Σ Γ' t T ∥)
    (lower : forall found : retained_guard_query Γ' t,
      origin_forest_lt (origin_own_request (singleton_guard_problem found.(rq_view) found.(rq_typed))) parent) :
    typed_view_attempt :=
  match find_retained_guard_query Γ' t T typed with
  | Some found =>
    let query := singleton_guard_problem found.(rq_view) found.(rq_typed) in
    let answer := match otherwise query.(problem_context) query.(problem_left) query.(problem_right)
        query.(problem_type) query.(problem_sort) query.(problem_left_typed)
        query.(problem_right_typed) query.(problem_type_sorted) with
      | Some known => Some known
      | None => option_map (retained_value_decision query eq_refl) (later _ (lower found)) end in
    match answer with Some answer => cached_guard_attempt query answer otherwise | None => otherwise end
  | None => otherwise
  end.

Definition el_state_guards (st : el_state) (below : el_below st parent) : typed_view_attempt :=
  let g := el_discover guards st.(el_context) st.(el_left) _ st.(el_left_typed)
    (el_guard_lower st parent supported below _ _ (el_left_guards_bounded st)) in
  el_discover g st.(el_own) st.(el_right) _ st.(el_own_typed)
    (el_guard_lower st parent supported below _ _ (el_right_guards_bounded st)).

Definition el_cores {Γ Δ X Y sX sY}
    (hX : ∥ typing Σ Γ X (tSort sX) ∥) (hY : ∥ typing Σ Γ Y (tSort sY) ∥)
    (hYo : ∥ typing Σ Δ Y (tSort sY) ∥) (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (below : el_below (Build_el_state Γ Δ X Y sX sY hX hYo contexts) parent)
    (wX : ∥ C.whnf Σ Γ X ∥) (wY : ∥ C.whnf Σ Γ Y ∥) (wYo : ∥ C.whnf Σ Δ Y ∥)
    (pX : is_prod X = false) (pY : is_prod Y = false) :
    option (conversion_result (∥ Chain Σ Γ X Y ∥)).
Proof.
  destruct (normal_sort_eqb Σ (EC.core_sort X sX) (EC.core_sort Y sY)) eqn:sorts.
  2: { apply Some. apply (@ConvError _ (shape_rejection_error X Y)). intros [chain].
       pose proof hX as [hX0]. pose proof hY as [hY0]. pose proof wX as [wX0]. pose proof wY as [wY0].
       pose proof wfΣ as [w]. pose proof hNorm as [norm]. pose proof hInj as [inj].
       pose proof (EC.chain_cores w norm inj hX0 wX0 wY0 pX
         (EC.core_typing hX0) (EC.core_typing hY0) chain) as [e _].
       congruence. }
  assert (sorts' : compare_sort Σ Conv (EC.core_sort X sX) (EC.core_sort Y sY))
    by now apply normal_sort_eqb_spec.
  assert (ws : wf_sort Σ (EC.core_sort X sX))
    by (pose proof hX as [h]; pose proof wfΣ as [w]; exact (typing_wf_sort w (EC.core_typing h))).
  assert (ws' : wf_sort Σ (EC.core_sort Y sY))
    by (pose proof hYo as [h]; pose proof wfΣ as [w]; exact (typing_wf_sort w (EC.core_typing h))).
  pose (child := @el_core_request Γ Δ X Y sX sY hX hY hYo contexts sorts' ws ws').
  assert (lowerK : origin_forest_lt child parent).
  { apply (el_request_lower child (Build_el_state Γ Δ X Y sX sY hX hYo contexts) parent supported below).
    exact (el_core_lower hX hY hYo contexts sorts' ws ws' wX wYo pX pY). }
  destruct (option_map (retained_value_decision child.(origin_request) eq_refl) (later child lowerK))
    as [[cores|e no]|]; [| |exact None].
  - apply Some, ConvSuccess. pose proof cores as [cores0]. pose proof hX as [hX0]. pose proof hY as [hY0].
    apply sq. apply (EC.chain_core_left hX0), (EC.chain_core_right hY0).
    eapply chain_cons; [exists (EC.core_sort X sX); exact cores0|apply chain_nil].
  - apply Some. apply (@ConvError _ (original_error X Y e)). intros [chain]. apply no.
    pose proof hX as [hX0]. pose proof hY as [hY0]. pose proof wX as [wX0]. pose proof wY as [wY0].
    pose proof wfΣ as [w]. pose proof hNorm as [norm]. pose proof hInj as [inj].
    apply sq. exact (snd (EC.chain_cores w norm inj hX0 wX0 wY0 pX
      (EC.core_typing hX0) (EC.core_typing hY0) chain)).
Defined.

Definition el_products {Γ Δ na sa sb A B na' sa' sb' A' B' sX sY}
    (hX : ∥ typing Σ Γ (tProd na sa sb A B) (tSort sX) ∥)
    (hYo : ∥ typing Σ Δ (tProd na' sa' sb' A' B') (tSort sY) ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (below : el_below (Build_el_state Γ Δ (tProd na sa sb A B) (tProd na' sa' sb' A' B')
      sX sY hX hYo contexts) parent)
    (recurse : forall st', el_lt st' (Build_el_state Γ Δ (tProd na sa sb A B)
      (tProd na' sa' sb' A' B') sX sY hX hYo contexts) -> option (el_result st')) :
    option (conversion_result (∥ Chain Σ Γ (tProd na sa sb A B) (tProd na' sa' sb' A' B') ∥)).
Proof.
  pose (st := Build_el_state Γ Δ (tProd na sa sb A B) (tProd na' sa' sb' A' B') sX sY hX hYo contexts).
  pose proof (el_right_common st) as hY. cbn in hY.
  destruct (eq_binder_annot_dec na na') as [annots|different].
  2: { apply Some. apply (@ConvError _ (shape_rejection_error (tProd na sa sb A B) (tProd na' sa' sb' A' B'))).
       intros [chain]. apply different.
       pose proof hX as [hX0]. pose proof hY as [hY0].
       pose proof wfΣ as [w]. pose proof hNorm as [norm]. pose proof hInj as [inj].
       exact (fst (EC.chain_products_domains w norm inj hX0 hY0 chain)). }
  pose (std := @el_domain_state Γ Δ na sa sb A B na' sa' sb' A' B' sX sY hX hYo contexts).
  assert (smallerD : el_lt std st).
  { exact (el_step_lower st std parent supported below
      (el_domain_measured hX hYo contexts)). }
  destruct (recurse std smallerD) as [[domains|e no]|]; [| |exact None].
  2: { apply Some. apply (@ConvError _ (original_error (tProd na sa sb A B) (tProd na' sa' sb' A' B') e)).
       intros [chain]. apply no.
       pose proof hX as [hX0]. pose proof hY as [hY0].
       pose proof wfΣ as [w]. pose proof hNorm as [norm]. pose proof hInj as [inj].
       exact (sq (snd (snd (EC.chain_products_domains w norm inj hX0 hY0 chain)))). }
  pose (st' := @el_codomain_state Γ Δ na sa sb A B na' sa' sb' A' B' sX sY hX hY hYo contexts
    annots domains).
  assert (smaller : el_lt st' st).
  { exact (el_step_lower st st' parent supported below
      (el_codomain_measured hX hY hYo contexts annots domains)). }
  destruct (recurse st' smaller) as [[codomains|e no]|]; [| |exact None].
  - apply Some, ConvSuccess.
    pose proof (el_right_common st') as [hB']. cbn in hB'.
    pose proof codomains as [codomains0]. pose proof domains as [domains0].
    pose proof hX as [hX0]. pose proof hY as [hY0].
    pose proof wfΣ as [w]. pose proof hNorm as [norm]. pose proof hInj as [inj].
    pose proof hComparison as [comp].
    exact (sq (EC.product_chain_lifted w norm inj comp hX0 hY0 annots domains0 hB' codomains0)).
  - apply Some. apply (@ConvError _ (original_error (tProd na sa sb A B) (tProd na' sa' sb' A' B') e)).
    intros [chain]. apply no.
    pose proof hX as [hX0].
    pose proof wfΣ as [w]. pose proof hNorm as [norm]. pose proof hInj as [inj].
    exact (sq (EC.chain_products_codomains w norm inj hX0 chain)).
Defined.

Definition el_dispatch (st : el_state) (below : el_below st parent)
    (wX : ∥ C.whnf Σ st.(el_context) st.(el_left) ∥)
    (wY : ∥ C.whnf Σ st.(el_context) st.(el_right) ∥)
    (recurse : forall st', el_lt st' st -> option (el_result st')) : option (el_result st).
Proof.
  pose proof (el_own_whnf st wY) as wYo.
  pose proof (el_right_common st) as hY.
  destruct st as [Γ Δ X Y sX sY hX hYo contexts]. unfold el_result.
  cbn [el_context el_own el_left el_right el_left_sort el_right_sort] in *.
  destruct (is_prod X) eqn:pX, (is_prod Y) eqn:pY.
  2,3: apply Some; apply (@ConvError _ (shape_rejection_error X Y)); intros [chain];
     pose proof hX as [hX0]; pose proof wX as [wX0]; pose proof wY as [wY0];
     pose proof wfΣ as [w]; pose proof hNorm as [norm]; pose proof hInj as [inj];
     exact (EC.chain_prod_core_absurd w norm inj hX0 wX0 wY0
       ltac:(rewrite pX, pY; discriminate) chain).
  2: exact (el_cores hX hY hYo contexts below wX wY wYo pX pY).
  destruct X; try discriminate pX. destruct Y; try discriminate pY.
  exact (el_products hX hYo contexts below recurse).
Defined.

Fixpoint el_compare (st : el_state) (below : el_below st parent)
    (accessible : Acc el_lt st) {struct accessible} : option (el_result st).
Proof.
  destruct accessible as [lower].
  pose (recurse := fun st' (smaller : el_lt st' st) =>
    el_compare st' (el_below_lower st' st parent smaller below) (lower st' smaller)).
  pose (g := el_state_guards st below).
  destruct (guarded_head_step_using g st.(el_context) st.(el_left) _ st.(el_left_typed))
    as [[u [step both]]|].
  { pose (typed := map_squash fst both). pose (converted := map_squash snd both).
    assert (smaller : el_lt (el_step_left st u typed) st)
      by exact (el_step_lower st _ parent supported below
        (el_step_left_measured st u typed step converted)).
    destruct (recurse _ smaller) as [[chain|e no]|]; [| |exact None].
    - apply Some, ConvSuccess. pose proof chain as [chain0]. pose proof converted as [c].
      apply sq. exact (EC.chain_step_left c chain0).
    - apply Some. apply (@ConvError _ (original_error st.(el_left) st.(el_right) e)).
      intros [chain]. apply no. pose proof converted as [c]. apply sq.
      cbn [el_step_left el_context el_left el_right].
      eapply EC.chain_step_left; [eapply cumul_Sym; exact c|exact chain]. }
  destruct (guarded_head_step_using g st.(el_own) st.(el_right) _ st.(el_own_typed))
    as [[u [step both]]|].
  { pose (typed := map_squash fst both).
    pose (converted := el_own_conversion st u (map_squash snd both)).
    assert (smaller : el_lt (el_step_right st u typed) st)
      by exact (el_step_lower st _ parent supported below
        (el_step_right_measured st u typed step (map_squash snd both))).
    destruct (recurse _ smaller) as [[chain|e no]|]; [| |exact None].
    - apply Some, ConvSuccess. pose proof chain as [chain0]. pose proof converted as [c].
      apply sq. exact (EC.chain_step_right c chain0).
    - apply Some. apply (@ConvError _ (original_error st.(el_left) st.(el_right) e)).
      intros [chain]. apply no. pose proof converted as [c]. apply sq.
      cbn [el_step_right el_context el_left el_right].
      eapply EC.chain_step_right; [eapply cumul_Sym; exact c|exact chain]. }
  destruct (el_whnf g st.(el_context) st.(el_left) _ st.(el_left_typed)) as [wX|]; [|exact None].
  destruct (el_whnf g st.(el_own) st.(el_right) _ st.(el_own_typed)) as [wY|]; [|exact None].
  exact (el_dispatch st below wX (el_common_whnf st wY) recurse).
Defined.
End ElCompare.

Definition try_recursive_application_with_origins
    {Γ na sa sb dom cod f a na' sa' sb' dom' cod' f' a' T}
    (hl : ∥ typing Σ Γ (tApp na sa sb dom cod f a) T ∥)
    (hr : ∥ typing Σ Γ (tApp na' sa' sb' dom' cod' f' a') T ∥)
    {Δ R} (own : ∥ typing Σ Δ (tApp na' sa' sb' dom' cod' f' a') R ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    args args'
    (member : List.In (mk_app_annot na sa sb dom cod a) args)
    (member' : List.In (mk_app_annot na' sa' sb' dom' cod' a') args')
    (compare : forall q (origin : view_problem_origin q),
      recursive_spine_component Γ args q ->
      recursive_spine_component Δ args' (origin_problem origin) -> option (retained_view_result q))
    (compareHead : ∥ typing Σ Γ f (tProd na sa sb dom cod) ∥ ->
      ∥ typing Σ Γ f' (tProd na sa sb dom cod) ∥ ->
      ∥ typing Σ Δ f' (tProd na' sa' sb' dom' cod') ∥ ->
      option (recursive_comparison_result Γ f f' (tProd na sa sb dom cod)))
: option (neutral_comparison_result Γ
      (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T).
Proof.
  pose (qD := {| problem_context := Γ; problem_left := dom; problem_right := dom';
    problem_type := tSort sa; problem_sort := Sort.super sa; problem_kind := CompareValue;
    problem_left_typed := app_domain wfΣ hl;
    problem_right_typed := app_right_domain wfΣ hr sortsA wsA;
    problem_type_sorted := sort_of_sort_typing (typing_context hl) wsA |}).
  pose (oD := @Build_view_problem_origin qD
    (Δ)
    (tSort sa')
    (Sort.super sa')
    (app_domain wfΣ own)
    (sort_of_sort_typing (typing_context (app_domain wfΣ own)) wsA')
    (contexts) (origin_sorts_super sortsA)).
  destruct (option_map (retained_value_decision qD eq_refl) (compare qD oD ltac:(exists (mk_app_annot na sa sb dom cod a); split; [exact member|left; reflexivity])
      ltac:(exists (mk_app_annot na' sa' sb' dom' cod' a'); split; [exact member'|left; reflexivity]))) as [[domains|e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (recursive_application_domains qD.(problem_left_typed) qD.(problem_right_typed) agreement)))). }
  pose (qC := {| problem_context := Γ ,, vass na sa dom;
    problem_left := cod; problem_right := cod';
    problem_type := tSort sb; problem_sort := Sort.super sb; problem_kind := CompareValue;
    problem_left_typed := app_codomain wfΣ hl;
    problem_right_typed := app_right_codomain wfΣ hr (app_binder wfΣ hl) annots
      sortsA sortsB wsB domains;
    problem_type_sorted := sort_of_sort_typing (typing_context (app_codomain wfΣ hl)) wsB |}).
  pose (oC := @Build_view_problem_origin qC
    (Δ ,, vass na' sa' dom')
    (tSort sb')
    (Sort.super sb')
    (app_codomain wfΣ own)
    (sort_of_sort_typing (typing_context (app_codomain wfΣ own)) wsB')
    (origin_contexts_vass Γ Δ na na' sa sa' dom dom' contexts (typing_context (app_codomain wfΣ hl)) (typing_context (app_codomain wfΣ own)) (map_squash chain_of_conversion domains)) (origin_sorts_super sortsB)).
  destruct (option_map (retained_value_decision qC eq_refl) (compare qC oC ltac:(exists (mk_app_annot na sa sb dom cod a); split; [exact member|right; left; reflexivity])
      ltac:(exists (mk_app_annot na' sa' sb' dom' cod' a'); split; [exact member'|right; left; reflexivity]))) as [[codomains|e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (recursive_application_codomains qC.(problem_left_typed) qC.(problem_right_typed) agreement)))). }
  pose (qH := {| problem_context := Γ; problem_left := f; problem_right := f';
    problem_type := tProd na sa sb dom cod;
    problem_sort := Sort.sort_of_product sa sb; problem_kind := CompareNeutral;
    problem_left_typed := app_head wfΣ hl;
    problem_right_typed := app_right_head wfΣ hr (app_binder wfΣ hl) (app_codomain wfΣ hl)
      annots sortsA wsA' sortsB wsB' domains codomains;
    problem_type_sorted := app_product_sorting wfΣ hl |}).
  pose (oH := @Build_view_problem_origin qH
    (Δ)
    (tProd na' sa' sb' dom' cod')
    (Sort.sort_of_product sa' sb')
    (app_head wfΣ own)
    (app_product_sorting wfΣ own)
    (contexts) (origin_sorts_product sortsA sortsB)).
  destruct (compareHead qH.(problem_left_typed) qH.(problem_right_typed) oH.(origin_right_typed))
    as [[heads|[e no]]|]; [| |exact None].
  2: { exact (Some (inr (e, fun agreement => no (fst (snd (recursive_application_components agreement)))))). }
  pose (qA := {| problem_context := Γ; problem_left := a; problem_right := a';
    problem_type := dom; problem_sort := sa; problem_kind := CompareValue;
    problem_left_typed := app_argument wfΣ hl;
    problem_right_typed := app_right_argument wfΣ hr (app_domain wfΣ hl) domains;
    problem_type_sorted := app_domain wfΣ hl |}).
  pose (oA := @Build_view_problem_origin qA
    (Δ)
    (dom')
    (sa')
    (app_argument wfΣ own)
    (app_domain wfΣ own)
    (contexts) (origin_sorts_compare sortsA)).
  destruct (option_map (retained_value_decision qA eq_refl) (compare qA oA ltac:(exists (mk_app_annot na sa sb dom cod a); split; [exact member|right; right; reflexivity])
      ltac:(exists (mk_app_annot na' sa' sb' dom' cod' a'); split; [exact member'|right; right; reflexivity]))) as [[arguments|e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (snd (snd (recursive_application_components agreement)))))). }
  exact (Some (inl (app_conversion wfΣ hl annots sortsA wsA' sortsB wsB'
    domains codomains heads arguments))).
Defined.

Lemma app_annotations_compatible_parts {na sa sb na' sa' sb'}
    (compatible : app_annotations_compatible na sa sb na' sa' sb' = true) :
  eq_binder_annot na na' * (relevance_of_sort sa = relevance_of_sort sa').
Proof.
  unfold app_annotations_compatible in compatible.
  destruct (eq_binder_annot_dec na na') as [annots|]; [|discriminate].
  destruct (eqb_spec (relevance_of_sort sa) (relevance_of_sort sa')) as [rel|]; [|discriminate].
  exact (annots, rel).
Qed.

(** Two applications whose codomains are chained under the left binder, at
    sorts that may differ (TO_REVIEW 1.12, note 30). *)
Lemma chained_app_conversion {Γ na na' sa sa' sb sb' A A' B B' f f' a a' T}
    (ht : ∥ typing Σ Γ (tApp na sa sb A B f a) T ∥)
    (hu : ∥ typing Σ Γ (tApp na' sa' sb' A' B' f' a') T ∥)
    (annots : eq_binder_annot na na')
    (domains : ∥ Chain Σ Γ A A' ∥)
    (codomains : ∥ Chain Σ (Γ ,, vass na sa A) B B' ∥)
    (heads : ∥ cumulSpec0 typing Σ Γ Conv f f' (tProd na sa sb A B) ∥)
    (arguments : ∥ cumulSpec0 typing Σ Γ Conv a a' A ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv
      (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' f' a') T ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h]. destruct hu as [h'].
  destruct domains as [cA]. destruct codomains as [cB].
  destruct heads as [cf']. destruct arguments as [ca].
  pose proof (inv := inversion_tApp (wfΣ := w) h).
  pose proof (inv' := inversion_tApp (wfΣ := w) h').
  apply sq. eapply (conv_retarget (wfΣ := w)); [|exact h].
  exact (EC.app_chain_conversion w inv'.2.2.1 inv'.1 inv'.2.1 inv.1 inv.2.1
    annots cA cB cf' ca).
Qed.

Definition try_chained_application_with_origins
    {Γ na sa sb dom cod f a na' sa' sb' dom' cod' f' a' T}
    (hl : ∥ typing Σ Γ (tApp na sa sb dom cod f a) T ∥)
    (hr : ∥ typing Σ Γ (tApp na' sa' sb' dom' cod' f' a') T ∥)
    {Δ R} (own : ∥ typing Σ Δ (tApp na' sa' sb' dom' cod' f' a') R ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (relA : relevance_of_sort sa = relevance_of_sort sa')
    args args'
    (member : List.In (mk_app_annot na sa sb dom cod a) args)
    (member' : List.In (mk_app_annot na' sa' sb' dom' cod' a') args')
    (compare : forall q (origin : view_problem_origin q),
      recursive_spine_component Γ args q ->
      recursive_spine_component Δ args' (origin_problem origin) -> option (retained_view_result q))
    (elCompareD : ∥ typing Σ Γ dom (tSort sa) ∥ -> ∥ typing Σ Δ dom' (tSort sa') ∥ ->
      ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥ ->
      option (conversion_result (∥ Chain Σ Γ dom dom' ∥)))
    (elCompare : ∥ typing Σ (Γ ,, vass na sa dom) cod (tSort sb) ∥ ->
      ∥ typing Σ (Δ ,, vass na' sa' dom') cod' (tSort sb') ∥ ->
      ∥ EC.ctx_moves (Σ := Σ) (Γ ,, vass na sa dom) (Δ ,, vass na' sa' dom') ∥ ->
      option (conversion_result (∥ Chain Σ (Γ ,, vass na sa dom) cod cod' ∥)))
    (compareHead : ∥ typing Σ Γ f (tProd na sa sb dom cod) ∥ ->
      ∥ typing Σ Γ f' (tProd na sa sb dom cod) ∥ ->
      ∥ typing Σ Δ f' (tProd na' sa' sb' dom' cod') ∥ ->
      option (recursive_comparison_result Γ f f' (tProd na sa sb dom cod)))
: option (neutral_comparison_result Γ
      (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T).
Proof.
  destruct (elCompareD (app_domain wfΣ hl) (app_domain wfΣ own) contexts)
    as [[domains|e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (fst (fst (recursive_application_components agreement)))))). }
  destruct (elCompare (app_codomain wfΣ hl) (app_codomain wfΣ own)
      (origin_contexts_vass Γ Δ na na' sa sa' dom dom' contexts (typing_context (app_codomain wfΣ hl)) (typing_context (app_codomain wfΣ own)) domains)) as [[codomains|e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (snd (fst (recursive_application_components agreement)))))). }
  assert (headR : ∥ typing Σ Γ f' (tProd na sa sb dom cod) ∥).
  { pose proof wfΣ as [w]. pose proof hNorm as [norm]. pose proof hInj as [inj].
    pose proof hComparison as [comp].
    pose proof (app_product_sorting wfΣ hl) as [hP]. pose proof (app_product_sorting wfΣ hr) as [hP'].
    pose proof (app_head wfΣ hr) as [hf']. pose proof domains as [domains0].
    pose proof codomains as [codomains0].
    pose proof (typing_context (app_codomain wfΣ hl)) as [wfl].
    pose proof (app_codomain wfΣ hr) as [hBr].
    pose proof (EC.ctx_moves_typing w (EC.ctx_moves_vass_chain w (EC.ctx_moves_refl (typing_wf_local hf'))
      wfl (typing_wf_local hBr) domains0) hBr) as hB'.
    pose proof (chain_sym (EC.product_chain_lifted w norm inj comp hP hP' annots domains0 hB' codomains0)) as ch.
    exact (sq (type_chain_with_sortings ch (chain_target_sortings_of w ch) f' hf')). }
  destruct (compareHead (app_head wfΣ hl) headR (app_head wfΣ own))
    as [[heads|[e no]]|]; [| |exact None].
  2: { exact (Some (inr (e, fun agreement => no (fst (snd (recursive_application_components agreement)))))). }
  assert (argR : ∥ typing Σ Γ a' dom ∥).
  { pose proof wfΣ as [w]. pose proof domains as [domains0]. pose proof (app_argument wfΣ hr) as [ha'].
    exact (sq (chain_retype w (chain_sym domains0) ha')). }
  pose (qA := {| problem_context := Γ; problem_left := a; problem_right := a';
    problem_type := dom; problem_sort := sa; problem_kind := CompareValue;
    problem_left_typed := app_argument wfΣ hl;
    problem_right_typed := argR;
    problem_type_sorted := app_domain wfΣ hl |}).
  pose (oA := @Build_view_problem_origin qA
    (Δ)
    (dom')
    (sa')
    (app_argument wfΣ own)
    (app_domain wfΣ own)
    (contexts) relA).
  destruct (option_map (retained_value_decision qA eq_refl) (compare qA oA ltac:(exists (mk_app_annot na sa sb dom cod a); split; [exact member|right; right; reflexivity])
      ltac:(exists (mk_app_annot na' sa' sb' dom' cod' a'); split; [exact member'|right; right; reflexivity]))) as [[arguments|e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (snd (snd (recursive_application_components agreement)))))). }
  exact (Some (inl (chained_app_conversion hl hr annots domains codomains heads arguments))).
Defined.

(** The neutral application path, with codomains at different sorts
    compared up to lifts (TO_REVIEW 1.12, note 32). The right head is
    retyped at the left product, in both contexts. *)
Definition try_chained_application_components_with_origins
    {Γ na sa sb dom cod f a na' sa' sb' dom' cod' f' a' T}
    (hl : ∥ typing Σ Γ (tApp na sa sb dom cod f a) T ∥)
    (hr : ∥ typing Σ Γ (tApp na' sa' sb' dom' cod' f' a') T ∥)
    {Δ R} (own : ∥ typing Σ Δ (tApp na' sa' sb' dom' cod' f' a') R ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (relA : relevance_of_sort sa = relevance_of_sort sa')
    (compare : forall q (origin : view_problem_origin q),
      application_request_component Γ na sa sb dom cod f a q ->
      application_origin_component Δ na' sa' sb' dom' cod' f' a' q origin -> option (retained_view_result q))
    (elCompareD : ∥ typing Σ Γ dom (tSort sa) ∥ -> ∥ typing Σ Δ dom' (tSort sa') ∥ ->
      ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥ ->
      option (conversion_result (∥ Chain Σ Γ dom dom' ∥)))
    (elCompare : ∥ typing Σ (Γ ,, vass na sa dom) cod (tSort sb) ∥ ->
      ∥ typing Σ (Δ ,, vass na' sa' dom') cod' (tSort sb') ∥ ->
      ∥ EC.ctx_moves (Σ := Σ) (Γ ,, vass na sa dom) (Δ ,, vass na' sa' dom') ∥ ->
      option (conversion_result (∥ Chain Σ (Γ ,, vass na sa dom) cod cod' ∥)))
: option (neutral_comparison_result Γ
      (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') T).
Proof.
  destruct (elCompareD (app_domain wfΣ hl) (app_domain wfΣ own) contexts)
    as [[domains|e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (fst (fst (recursive_application_components agreement)))))). }
  destruct (elCompare (app_codomain wfΣ hl) (app_codomain wfΣ own)
      (origin_contexts_vass Γ Δ na na' sa sa' dom dom' contexts (typing_context (app_codomain wfΣ hl)) (typing_context (app_codomain wfΣ own)) domains)) as [[codomains|e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (snd (fst (recursive_application_components agreement)))))). }
  assert (headR : ∥ typing Σ Γ f' (tProd na sa sb dom cod) ∥).
  { pose proof wfΣ as [w]. pose proof hNorm as [norm]. pose proof hInj as [inj].
    pose proof hComparison as [comp].
    pose proof (app_product_sorting wfΣ hl) as [hP]. pose proof (app_product_sorting wfΣ hr) as [hP'].
    pose proof (app_head wfΣ hr) as [hf']. pose proof domains as [domains0].
    pose proof codomains as [codomains0].
    pose proof (typing_context (app_codomain wfΣ hl)) as [wfl].
    pose proof (app_codomain wfΣ hr) as [hBr].
    pose proof (EC.ctx_moves_typing w (EC.ctx_moves_vass_chain w (EC.ctx_moves_refl (typing_wf_local hf'))
      wfl (typing_wf_local hBr) domains0) hBr) as hB'.
    pose proof (chain_sym (EC.product_chain_lifted w norm inj comp hP hP' annots domains0 hB' codomains0)) as ch.
    exact (sq (type_chain_with_sortings ch (chain_target_sortings_of w ch) f' hf')). }
  assert (headOwn : ∥ typing Σ Δ f' (tProd na sa sb dom cod) ∥).
  { pose proof wfΣ as [w]. pose proof headR as [h]. pose proof hl as [l]. pose proof own as [o].
    pose proof contexts as [c]. apply sq.
    exact (EC.ctx_moves_typing w (EC.ctx_moves_sym c) h). }
  assert (productOwn : ∥ typing Σ Δ (tProd na sa sb dom cod) (tSort (Sort.sort_of_product sa sb)) ∥).
  { pose proof wfΣ as [w]. pose proof (app_product_sorting wfΣ hl) as [h]. pose proof hl as [l].
    pose proof own as [o]. pose proof contexts as [c]. apply sq.
    exact (EC.ctx_moves_typing w (EC.ctx_moves_sym c) h). }
  pose (qH := {| problem_context := Γ; problem_left := f; problem_right := f';
    problem_type := tProd na sa sb dom cod;
    problem_sort := Sort.sort_of_product sa sb; problem_kind := CompareNeutral;
    problem_left_typed := app_head wfΣ hl;
    problem_right_typed := headR;
    problem_type_sorted := app_product_sorting wfΣ hl |}).
  pose (oH := @Build_view_problem_origin qH
    (Δ)
    (tProd na sa sb dom cod)
    (Sort.sort_of_product sa sb)
    headOwn productOwn
    (contexts) (origin_sorts_refl _)).
  destruct (compare qH oH ltac:(left; reflexivity) ltac:(left; reflexivity)) as [[decision|neutral e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (fst (snd (recursive_application_components agreement)))))). }
  destruct decision as [heads|e no]; [|exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (application_head_conversion_of_agreement agreement))))].
  assert (argR : ∥ typing Σ Γ a' dom ∥).
  { pose proof wfΣ as [w]. pose proof domains as [domains0]. pose proof (app_argument wfΣ hr) as [ha'].
    exact (sq (chain_retype w (chain_sym domains0) ha')). }
  pose (qA := {| problem_context := Γ; problem_left := a; problem_right := a';
    problem_type := dom; problem_sort := sa; problem_kind := CompareValue;
    problem_left_typed := app_argument wfΣ hl;
    problem_right_typed := argR;
    problem_type_sorted := app_domain wfΣ hl |}).
  pose (oA := @Build_view_problem_origin qA
    (Δ)
    (dom')
    (sa')
    (app_argument wfΣ own)
    (app_domain wfΣ own)
    (contexts) relA).
  destruct (option_map (retained_value_decision qA eq_refl) (compare qA oA ltac:(right; right; right; reflexivity) ltac:(right; right; right; reflexivity))) as [[arguments|e no]|]; [| |exact None].
  2: { exact (Some (inr (original_error (tApp na sa sb dom cod f a) (tApp na' sa' sb' dom' cod' f' a') e, fun agreement => no (snd (snd (recursive_application_components agreement)))))). }
  exact (Some (inl (chained_app_conversion hl hr annots domains codomains heads arguments))).
Defined.

(** The codomains of a neutral application pair lie strictly below the
    pair's neutral certificates (TO_REVIEW 1.12, note 32). *)
Lemma neutral_codomain_el_below (parent : origin_view_problem)
    na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
    (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
    (left_shape : parent.(origin_request).(problem_left) = tApp na sa sb dom cod f arg)
    (right_shape : parent.(origin_request).(problem_right) = tApp na' sa' sb' dom' cod' f' arg')
    (nonfix : PCUICNormalSyntax.isFixApp f = false) (nonfix' : PCUICNormalSyntax.isFixApp f' = false)
    hB hB' contexts :
  el_below {| el_context := parent.(origin_request).(problem_context) ,, vass na sa dom;
    el_own := parent.(request_origin).(origin_context) ,, vass na' sa' dom';
    el_left := cod; el_right := cod'; el_left_sort := sb; el_right_sort := sb';
    el_left_typed := hB; el_own_typed := hB'; el_contexts := contexts |} parent.
Proof.
  intros certs [lc [rc [-> [repL repR]]]].
  unfold view_problem_represents in repL. rewrite neutral, left_shape in repL.
  unfold view_problem_represents, origin_problem in repR.
  cbn [problem_kind problem_context problem_left] in repR. rewrite neutral, right_shape in repR.
  destruct repL as [n [T [S [normal ->]]]], repR as [n' [T' [S' [normal' ->]]]].
  destruct (retained_neutral_codomain_requests _ normal _ _ _ _ _ _ _ eq_refl nonfix) as [nB [cB smallB]].
  destruct (retained_neutral_codomain_requests _ normal' _ _ _ _ _ _ _ eq_refl nonfix') as [nB' [cB' smallB']].
  exists [pack_comparison_certificate cB; pack_comparison_certificate cB']. split.
  - exists nB, nB', cB, cB'. reflexivity.
  - unfold comparison_forest_lt, comparison_certificate_lt in *.
    cbn [comparison_forest_size]. rewrite !Nat.add_0_r.
    exact (Nat.add_lt_mono _ _ _ _ smallB smallB').
Qed.

Lemma neutral_domain_el_below (parent : origin_view_problem)
    na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
    (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
    (left_shape : parent.(origin_request).(problem_left) = tApp na sa sb dom cod f arg)
    (right_shape : parent.(origin_request).(problem_right) = tApp na' sa' sb' dom' cod' f' arg')
    (nonfix : PCUICNormalSyntax.isFixApp f = false) (nonfix' : PCUICNormalSyntax.isFixApp f' = false)
    hA hA' contexts :
  el_below {| el_context := parent.(origin_request).(problem_context);
    el_own := parent.(request_origin).(origin_context);
    el_left := dom; el_right := dom'; el_left_sort := sa; el_right_sort := sa';
    el_left_typed := hA; el_own_typed := hA'; el_contexts := contexts |} parent.
Proof.
  intros certs [lc [rc [-> [repL repR]]]].
  unfold view_problem_represents in repL. rewrite neutral, left_shape in repL.
  unfold view_problem_represents, origin_problem in repR.
  cbn [problem_kind problem_context problem_left] in repR. rewrite neutral, right_shape in repR.
  destruct repL as [n [T [S [normal ->]]]], repR as [n' [T' [S' [normal' ->]]]].
  destruct (retained_neutral_domain_requests _ normal _ _ _ _ _ _ _ eq_refl nonfix) as [nB [cB smallB]].
  destruct (retained_neutral_domain_requests _ normal' _ _ _ _ _ _ _ eq_refl nonfix') as [nB' [cB' smallB']].
  exists [pack_comparison_certificate cB; pack_comparison_certificate cB']. split.
  - exists nB, nB', cB, cB'. reflexivity.
  - unfold comparison_forest_lt, comparison_certificate_lt in *.
    cbn [comparison_forest_size]. rewrite !Nat.add_0_r.
    exact (Nat.add_lt_mono _ _ _ _ smallB smallB').
Qed.

(** The product path, with codomains at different sorts compared up to
    lifts (TO_REVIEW 1.12, note 32). Both products are typed at the
    parent's sort, so their Chain gives their conversion there. *)
Definition try_chained_product_components_with_origins
    {Γ na sa sb dom cod na' sa' sb' dom' cod' S}
    (hl : ∥ typing Σ Γ (tProd na sa sb dom cod) (tSort S) ∥)
    (hr : ∥ typing Σ Γ (tProd na' sa' sb' dom' cod') (tSort S) ∥)
    {Δ R} (own : ∥ typing Σ Δ (tProd na' sa' sb' dom' cod') R ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (relA : relevance_of_sort sa = relevance_of_sort sa')
    (compare : forall q (origin : view_problem_origin q),
      product_request_component Γ na sa sb dom cod q ->
      product_origin_component Δ na' sa' sb' dom' cod' q origin -> option (view_problem_result q))
    (elCompareD : ∥ typing Σ Γ dom (tSort sa) ∥ -> ∥ typing Σ Δ dom' (tSort sa') ∥ ->
      ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥ ->
      option (conversion_result (∥ Chain Σ Γ dom dom' ∥)))
    (elCompare : ∥ typing Σ (Γ ,, vass na sa dom) cod (tSort sb) ∥ ->
      ∥ typing Σ (Δ ,, vass na' sa' dom') cod' (tSort sb') ∥ ->
      ∥ EC.ctx_moves (Σ := Σ) (Γ ,, vass na sa dom) (Δ ,, vass na' sa' dom') ∥ ->
      option (conversion_result (∥ Chain Σ (Γ ,, vass na sa dom) cod cod' ∥))) :
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv
      (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') (tSort S) ∥)).
Proof.
  destruct (elCompareD (prod_domain wfΣ hl) (prod_domain wfΣ own) contexts)
    as [[domains|e no]|]; [| |exact None].
  2: { refine (Some (ConvError (original_error (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') e) _)).
       intro converted. exact (no (fst (prod_components_conversion_inverse wfΣ hInj hl hr converted))). }
  destruct (elCompare (prod_codomain wfΣ hl) (prod_codomain wfΣ own)
      (origin_contexts_vass Γ Δ na na' sa sa' dom dom' contexts (typing_context (prod_codomain wfΣ hl)) (typing_context (prod_codomain wfΣ own)) domains)) as [[codomains|e no]|]; [| |exact None].
  2: { refine (Some (ConvError (original_error (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') e) _)).
       intro converted. exact (no (snd (prod_components_conversion_inverse wfΣ hInj hl hr converted))). }
  refine (Some (ConvSuccess _)).
  pose proof wfΣ as [w]. pose proof hNorm as [norm]. pose proof hInj as [inj].
  pose proof hComparison as [comp].
  pose proof (typing_context (prod_codomain wfΣ hl)) as [wfl].
  pose proof (prod_codomain wfΣ hr) as [hBr].
  destruct hl as [hP], hr as [hP'], domains as [domains0], codomains as [codomains0].
  pose proof (EC.ctx_moves_typing w (EC.ctx_moves_vass_chain w (EC.ctx_moves_refl (typing_wf_local hP))
    wfl (typing_wf_local hBr) domains0) hBr) as hB'.
  exact (sq (chain_conversion_at_sort w norm inj comp
    (EC.product_chain_lifted w norm inj comp hP hP' annots domains0 hB' codomains0)
    hP hP' (normal_sort_eqb_refl _ _))).
Defined.

(** The codomains of a product pair lie strictly below the pair's value
    certificates (TO_REVIEW 1.12, note 32). *)
Lemma product_codomain_el_below (parent : origin_view_problem)
    na sa sb dom cod na' sa' sb' dom' cod' S S'
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (type_shape : parent.(origin_request).(problem_type) = tSort S)
    (own_shape : parent.(request_origin).(origin_type) = tSort S')
    (left_shape : parent.(origin_request).(problem_left) = tProd na sa sb dom cod)
    (right_shape : parent.(origin_request).(problem_right) = tProd na' sa' sb' dom' cod')
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    hB hB' contexts :
  el_below {| el_context := parent.(origin_request).(problem_context) ,, vass na sa dom;
    el_own := parent.(request_origin).(origin_context) ,, vass na' sa' dom';
    el_left := cod; el_right := cod'; el_left_sort := sb; el_right_sort := sb';
    el_left_typed := hB; el_own_typed := hB'; el_contexts := contexts |} parent.
Proof.
  intros certs [lc [rc [-> [repL repR]]]].
  assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
  { rewrite origin_relevance. exact nonproof. }
  assert (traceL : ∥ C.whred Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) (tProd na sa sb dom cod) ∥).
  { rewrite <- left_shape. exact (sq (C.dn_red_refl Σ _ _)). }
  assert (traceR : ∥ C.whred Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) (tProd na' sa' sb' dom' cod') ∥).
  { rewrite <- right_shape. exact (sq (C.dn_red_refl Σ _ _)). }
  destruct (retained_product_components parent.(origin_request) na sa sb dom cod S
    value type_shape nonproof traceL lc repL) as [nD [nB [_ [cB [_ smallB]]]]].
  destruct (retained_product_components (origin_problem parent.(request_origin)) na' sa' sb' dom' cod' S'
    value own_shape own_nonproof traceR rc repR) as [nD' [nB' [_ [cB' [_ smallB']]]]].
  exists [pack_comparison_certificate cB; pack_comparison_certificate cB']. split.
  - exists nB, nB', cB, cB'. reflexivity.
  - unfold comparison_forest_lt, comparison_certificate_lt in *.
    cbn [comparison_forest_size]. rewrite !Nat.add_0_r.
    exact (Nat.add_lt_mono _ _ _ _ smallB smallB').
Qed.

Lemma product_domain_el_below (parent : origin_view_problem)
    na sa sb dom cod na' sa' sb' dom' cod' S S'
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (type_shape : parent.(origin_request).(problem_type) = tSort S)
    (own_shape : parent.(request_origin).(origin_type) = tSort S')
    (left_shape : parent.(origin_request).(problem_left) = tProd na sa sb dom cod)
    (right_shape : parent.(origin_request).(problem_right) = tProd na' sa' sb' dom' cod')
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    hA hA' contexts :
  el_below {| el_context := parent.(origin_request).(problem_context);
    el_own := parent.(request_origin).(origin_context);
    el_left := dom; el_right := dom'; el_left_sort := sa; el_right_sort := sa';
    el_left_typed := hA; el_own_typed := hA'; el_contexts := contexts |} parent.
Proof.
  intros certs [lc [rc [-> [repL repR]]]].
  assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
  { rewrite origin_relevance. exact nonproof. }
  assert (traceL : ∥ C.whred Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) (tProd na sa sb dom cod) ∥).
  { rewrite <- left_shape. exact (sq (C.dn_red_refl Σ _ _)). }
  assert (traceR : ∥ C.whred Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) (tProd na' sa' sb' dom' cod') ∥).
  { rewrite <- right_shape. exact (sq (C.dn_red_refl Σ _ _)). }
  destruct (retained_product_components parent.(origin_request) na sa sb dom cod S
    value type_shape nonproof traceL lc repL) as [nB [nC [cB [_ [smallB _]]]]].
  destruct (retained_product_components (origin_problem parent.(request_origin)) na' sa' sb' dom' cod' S'
    value own_shape own_nonproof traceR rc repR) as [nB' [nC' [cB' [_ [smallB' _]]]]].
  exists [pack_comparison_certificate cB; pack_comparison_certificate cB']. split.
  - exists nB, nB', cB, cB'. reflexivity.
  - unfold comparison_forest_lt, comparison_certificate_lt in *.
    cbn [comparison_forest_size]. rewrite !Nat.add_0_r.
    exact (Nat.add_lt_mono _ _ _ _ smallB smallB').
Qed.

Definition try_compare_origin_chained_products (parent : origin_view_problem)
    na sa sb dom cod na' sa' sb' dom' cod' S S'
    (type_shape : parent.(origin_request).(problem_type) = tSort S)
    (own_shape : parent.(request_origin).(origin_type) = tSort S')
    (left_shape : parent.(origin_request).(problem_left) = tProd na sa sb dom cod)
    (right_shape : parent.(origin_request).(problem_right) = tProd na' sa' sb' dom' cod')
    (annots : eq_binder_annot na na')
    (relA : relevance_of_sort sa = relevance_of_sort sa')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite left_shape, type_shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape, type_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
 assert (left_supported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
 assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 assert (traceL : ∥ C.whred Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) (tProd na sa sb dom cod) ∥).
 { rewrite <- left_shape. exact (sq (C.dn_red_refl Σ _ _)). }
 assert (traceR : ∥ C.whred Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) (tProd na' sa' sb' dom' cod') ∥).
 { rewrite <- right_shape. exact (sq (C.dn_red_refl Σ _ _)). }
 assert (select : forall q (o : view_problem_origin q),
   product_request_component parent.(origin_request).(problem_context) na sa sb dom cod q ->
   product_origin_component parent.(request_origin).(origin_context) na' sa' sb' dom' cod' q o ->
   origin_forest_lt {| origin_request := q; request_origin := o |} parent).
 { intros q o left right. apply (origin_forest_components_lower _ parent supported).
   - exact (retained_product_component_lower parent.(origin_request) na sa sb dom cod S
       value type_shape nonproof traceL left_supported q left).
   - exact (retained_product_component_lower (origin_problem parent.(request_origin))
       na' sa' sb' dom' cod' S' value own_shape own_nonproof traceR right_supported
       (origin_problem o) (product_origin_component_intrinsic _ _ _ _ _ _ q o right)). }
 pose (answer := try_chained_product_components_with_origins ht hu own parent.(request_origin).(origin_contexts)
   annots relA
   (fun q o left right => option_map (retained_value_decision q (product_request_value _ _ _ _ _ _ q left))
     (later {| origin_request := q; request_origin := o |} (select q o left right)))
   (fun hA hA' cc => el_compare (fun _ _ _ _ _ _ _ _ => None) parent supported later _
      (product_domain_el_below parent na sa sb dom cod na' sa' sb' dom' cod' S S'
         value type_shape own_shape left_shape right_shape nonproof hA hA' cc)
      (supported_retained_forest_request_well_founded el_represents _))
   (fun hB hB' cc => el_compare (fun _ _ _ _ _ _ _ _ => None) parent supported later _
      (product_codomain_el_below parent na sa sb dom cod na' sa' sb' dom' cod' S S'
         value type_shape own_shape left_shape right_shape nonproof hB hB' cc)
      (supported_retained_forest_request_well_founded el_represents _))).
 destruct answer as [[yes|error no]|]; [| |exact None].
 - refine (Some (ConvSuccess _)). rewrite left_shape, right_shape, type_shape. exact yes.
 - refine (Some (ConvError error _)). intro converted. apply no.
   now rewrite <- left_shape, <- right_shape, <- type_shape.
Defined.

Definition try_origin_products_optional (parent : origin_view_problem)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_type) as T return
   parent.(origin_request).(problem_type) = T -> _ with
 | tSort s0 => fun type_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as T return
   parent.(request_origin).(origin_type) = T -> _ with
 | tSort s1 => fun own_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_left) as t return
   parent.(origin_request).(problem_left) = t -> _ with
 | tProd na sa sb dom cod => fun left_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return
   parent.(origin_request).(problem_right) = t -> _ with
 | tProd na' sa' sb' dom' cod' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 destruct (binder_sorts_agree na sa sb na' sa' sb')
   as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|].
 2: { destruct (app_annotations_compatible na sa sb na' sa' sb') eqn:compatible; [|exact None].
      destruct (app_annotations_compatible_parts compatible) as [annots relA].
      exact (try_compare_origin_chained_products parent na sa sb dom cod na' sa' sb' dom' cod' s0 s1
        type_shape own_shape left_shape right_shape annots relA value nonproof supported later). }
 exact (try_compare_origin_products parent na sa sb dom cod na' sa' sb' dom' cod' s0 s1
   type_shape own_shape left_shape right_shape annots sortsA wsA wsA' sortsB wsB wsB'
   value nonproof supported later).
Defined.

Definition try_origin_neutral_application_optional (parent : origin_view_problem)
    (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (retained_view_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_left) as t return parent.(origin_request).(problem_left) = t -> _ with
 | tApp na sa sb dom cod f arg => fun left_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return parent.(origin_request).(problem_right) = t -> _ with
 | tApp na' sa' sb' dom' cod' f' arg' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 destruct (binder_sorts_agree na sa sb na' sa' sb')
   as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|].
 2: {
 destruct (app_annotations_compatible na sa sb na' sa' sb') eqn:compatible; [|exact None].
 destruct (app_annotations_compatible_parts compatible) as [annots relA].
 destruct (PCUICNormalSyntax.isFixApp f) eqn:nonfix; [exact None|].
 destruct (PCUICNormalSyntax.isFixApp f') eqn:nonfix'; [exact None|].
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite left_shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
 assert (neutralL : ∥ C.whne Σ parent.(origin_request).(problem_context) (tApp na sa sb dom cod f arg) ∥).
 { rewrite <- left_shape. exact (proj1 (origin_supported_neutrals parent neutral supported)). }
 assert (neutralR : ∥ C.whne Σ parent.(request_origin).(origin_context) (tApp na' sa' sb' dom' cod' f' arg') ∥).
 { rewrite <- right_shape. exact (proj2 (origin_supported_neutrals parent neutral supported)). }
 assert (impossible : parent.(origin_request).(problem_kind) = CompareValue -> False).
 { intro value. rewrite neutral in value. discriminate value. }
 pose (select := origin_application_select parent na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
   left_shape right_shape neutralL neutralR nonfix nonfix'
   (fun value => False_rect _ (impossible value))
   (fun value => False_rect _ (impossible value))
   (fun value => False_rect _ (impossible value)) supported).
 destruct (try_chained_application_components_with_origins ht hu own parent.(request_origin).(origin_contexts)
   annots relA
   (fun q origin left right => later {| origin_request := q; request_origin := origin |}
      (select q origin left right))
   (fun hA hA' cc => el_compare (fun _ _ _ _ _ _ _ _ => None) parent supported later _
      (neutral_domain_el_below parent na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
         neutral left_shape right_shape nonfix nonfix' hA hA' cc)
      (supported_retained_forest_request_well_founded el_represents _))
   (fun hB hB' cc => el_compare (fun _ _ _ _ _ _ _ _ => None) parent supported later _
      (neutral_codomain_el_below parent na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
         neutral left_shape right_shape nonfix nonfix' hB hB' cc)
      (supported_retained_forest_request_well_founded el_represents _)))
   as [[yes|[error no]]|]; [| |exact None].
 - refine (Some (RetainedDecision (ConvSuccess _))). rewrite left_shape, right_shape. exact yes.
 - refine (Some (RetainedHeadMismatch neutral error _)).
   intro agreement. apply no. now rewrite <- left_shape, <- right_shape.
}
 destruct (PCUICNormalSyntax.isFixApp f) eqn:nonfix; [exact None|].
 destruct (PCUICNormalSyntax.isFixApp f') eqn:nonfix'; [exact None|].
 pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite left_shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
 assert (neutralL : ∥ C.whne Σ parent.(origin_request).(problem_context) (tApp na sa sb dom cod f arg) ∥).
 { rewrite <- left_shape. exact (proj1 (origin_supported_neutrals parent neutral supported)). }
 assert (neutralR : ∥ C.whne Σ parent.(request_origin).(origin_context) (tApp na' sa' sb' dom' cod' f' arg') ∥).
 { rewrite <- right_shape. exact (proj2 (origin_supported_neutrals parent neutral supported)). }
 assert (impossible : parent.(origin_request).(problem_kind) = CompareValue -> False).
 { intro value. rewrite neutral in value. discriminate value. }
 pose (select := origin_application_select parent na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
   left_shape right_shape neutralL neutralR nonfix nonfix'
   (fun value => False_rect _ (impossible value))
   (fun value => False_rect _ (impossible value))
   (fun value => False_rect _ (impossible value)) supported).
 destruct (try_application_components_with_origins ht hu own parent.(request_origin).(origin_contexts)
   annots sortsA wsA wsA' sortsB wsB wsB'
   (fun q origin left right => later {| origin_request := q; request_origin := origin |}
      (select q origin left right))) as [[yes|[error no]]|]; [| |exact None].
 - refine (Some (RetainedDecision (ConvSuccess _))). rewrite left_shape, right_shape. exact yes.
 - refine (Some (RetainedHeadMismatch neutral error _)).
   intro agreement. apply no. now rewrite <- left_shape, <- right_shape.
Defined.

Fixpoint try_origin_recursive_spine Γ Δ args args'
    (compare : forall q (origin : view_problem_origin q),
      recursive_spine_component Γ args q -> recursive_spine_component Δ args' (origin_problem origin) ->
      option (retained_view_result q))
    (elCompareD : forall na sa sb dom cod a na' sa' sb' dom' cod' a',
      List.In (mk_app_annot na sa sb dom cod a) args ->
      List.In (mk_app_annot na' sa' sb' dom' cod' a') args' ->
      ∥ typing Σ Γ dom (tSort sa) ∥ -> ∥ typing Σ Δ dom' (tSort sa') ∥ ->
      ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥ ->
      option (conversion_result (∥ Chain Σ Γ dom dom' ∥)))
    (elCompare : forall na sa sb dom cod a na' sa' sb' dom' cod' a',
      List.In (mk_app_annot na sa sb dom cod a) args ->
      List.In (mk_app_annot na' sa' sb' dom' cod' a') args' ->
      ∥ typing Σ (Γ ,, vass na sa dom) cod (tSort sb) ∥ ->
      ∥ typing Σ (Δ ,, vass na' sa' dom') cod' (tSort sb') ∥ ->
      ∥ EC.ctx_moves (Σ := Σ) (Γ ,, vass na sa dom) (Δ ,, vass na' sa' dom') ∥ ->
      option (conversion_result (∥ Chain Σ (Γ ,, vass na sa dom) cod cod' ∥)))
    (block : forall t u A s R sr, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
      ∥ typing Σ Γ A (tSort s) ∥ -> ∥ typing Σ Δ u R ∥ -> ∥ typing Σ Δ R (tSort sr) ∥ ->
      option (recursive_comparison_result Γ t u A))
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (t u A : term) s R sr
    (included : forall a, List.In a (arguments t) -> List.In a args)
    (included' : forall a, List.In a (arguments u) -> List.In a args')
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥)
    (own : ∥ typing Σ Δ u R ∥) (ownSort : ∥ typing Σ Δ R (tSort sr) ∥) {struct t} :
    option (recursive_comparison_result Γ t u A).
Proof.
 destruct (eq_dec t u) as [same|different].
 - exact (Some (inl (reflexivity_conversion ht same))).
 - destruct t.
   all: tryif lazymatch type of ht with
     | ∥ typing _ _ (tApp _ _ _ _ _ _ _) _ ∥ => idtac
     | ∥ typing _ _ (tFix _ _) _ ∥ => idtac
     | ∥ typing _ _ (tCoFix _ _) _ ∥ => idtac
     | _ => fail end then idtac else exact None.
   + destruct u.
     all: tryif lazymatch type of hu with
       | ∥ typing _ _ (tApp _ _ _ _ _ _ _) _ ∥ => idtac
       | _ => fail end then idtac else exact None.
     assert (member : List.In (mk_app_annot na sA sB t1 t2 t4) args).
     { apply included. rewrite arguments_tapp. apply in_or_app. right. now left. }
     assert (member' : List.In (mk_app_annot na0 sA0 sB0 u1 u2 u4) args').
     { apply included'. rewrite arguments_tapp. apply in_or_app. right. now left. }
     assert (prefix : forall a, List.In a (arguments t3) -> List.In a args).
     { intros a h. apply included. rewrite arguments_tapp. apply in_or_app. now left. }
     assert (prefix' : forall a, List.In a (arguments u3) -> List.In a args').
     { intros a h. apply included'. rewrite arguments_tapp. apply in_or_app. now left. }
     destruct (binder_sorts_agree na sA sB na0 sA0 sB0)
       as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|] eqn:annotations.
     2: { destruct (app_annotations_compatible na sA sB na0 sA0 sB0) eqn:compatible.
       1: { destruct (app_annotations_compatible_parts compatible) as [annots relA].
         exact (try_chained_application_with_origins ht hu own contexts annots relA
           args args' member member' compare (elCompareD _ _ _ _ _ _ _ _ _ _ _ _ member member') (elCompare _ _ _ _ _ _ _ _ _ _ _ _ member member')
           (fun headL headR headOwn => try_origin_recursive_spine Γ Δ args args' compare elCompareD elCompare block contexts
             t3 u3 (tProd na sA sB t1 t2) (Sort.sort_of_product sA sB)
             (tProd na0 sA0 sB0 u1 u2) (Sort.sort_of_product sA0 sB0)
             prefix prefix' headL headR (app_product_sorting wfΣ ht) headOwn (app_product_sorting wfΣ own))). }
       exact (Some (inr (shape_rejection_error
       (tApp na sA sB t1 t2 t3 t4) (tApp na0 sA0 sB0 u1 u2 u3 u4),
       application_annotations_refuted ht hu compatible))). }
     exact (try_recursive_application_with_origins ht hu own contexts
       annots sortsA wsA wsA' sortsB wsB wsB' args args' member member' compare
       (fun headL headR headOwn => try_origin_recursive_spine Γ Δ args args' compare elCompareD elCompare block contexts
         t3 u3 (tProd na sA sB t1 t2) (Sort.sort_of_product sA sB)
         (tProd na0 sA0 sB0 u1 u2) (Sort.sort_of_product sA0 sB0)
         prefix prefix' headL headR (app_product_sorting wfΣ ht) headOwn (app_product_sorting wfΣ own))).
   + exact (block (tFix mfix idx) u A s R sr ht hu hAs own ownSort).
   + exact (block (tCoFix mfix idx) u A s R sr ht hu hAs own ownSort).
Defined.

Definition try_compare_origin_recursive_walks (guards : typed_view_attempt) parent ds args ds' args'
    (spine : arguments parent.(origin_request).(problem_left) = args)
    (spine' : arguments parent.(origin_request).(problem_right) = args')
    (covered : recursive_walks_covered parent.(origin_request) parent.(origin_request).(problem_context) ds args)
    (ownCovered : recursive_walks_covered (origin_problem parent.(request_origin)) parent.(request_origin).(origin_context) ds' args')
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
    option (recursive_comparison_result parent.(origin_request).(problem_context)
      parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) parent.(origin_request).(problem_type)).
Proof.
 assert (leftSupported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
 assert (rightSupported : view_problem_supported (origin_problem parent.(request_origin))).
 { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 assert (included : forall a, List.In a (arguments parent.(origin_request).(problem_left)) -> List.In a args).
 { rewrite spine. exact (fun _ h => h). }
 assert (included' : forall a, List.In a (arguments parent.(origin_request).(problem_right)) -> List.In a args').
 { rewrite spine'. exact (fun _ h => h). }
 refine (try_origin_recursive_spine _ _ args args' _ _ _
   (try_origin_recursive_block parent _ _ ds ds' args args' parent.(request_origin).(origin_contexts)
     covered ownCovered supported later)
   parent.(request_origin).(origin_contexts) _ _ _ _ _ _ included included'
   parent.(origin_request).(problem_left_typed) parent.(origin_request).(problem_right_typed)
   parent.(origin_request).(problem_type_sorted) parent.(request_origin).(origin_right_typed)
   parent.(request_origin).(origin_type_sorted)).
 - intros q origin component ownComponent.
   apply (later {| origin_request := q; request_origin := origin |}).
   apply (origin_forest_components_lower _ parent supported).
   + exact (retained_recursive_component_lower parent.(origin_request) _ ds args leftSupported covered q (or_intror component)).
   + exact (retained_recursive_component_lower (origin_problem parent.(request_origin)) _ ds' args' rightSupported ownCovered
       (origin_problem origin) (or_intror ownComponent)).
 - intros na sa sb dom cod a na' sa' sb' dom' cod' a' member member' hA hA' contexts.
   pose (st := {| el_context := _; el_own := _; el_left := dom; el_right := dom';
     el_left_sort := sa; el_right_sort := sa';
     el_left_typed := hA; el_own_typed := hA'; el_contexts := contexts |}).
   assert (below : el_below st parent).
   { intros certs [l [r [-> [hl hr]]]].
     destruct (retained_recursive_domain_lower _ _ ds args covered _ member l hl) as [nA [cA smallA]].
     destruct (retained_recursive_domain_lower _ _ ds' args' ownCovered _ member' r hr)
       as [nA' [cA' smallA']].
     exists [pack_comparison_certificate cA; pack_comparison_certificate cA']. split.
     - exists nA, nA', cA, cA'. reflexivity.
     - unfold comparison_forest_lt, comparison_certificate_lt in *.
       cbn [comparison_forest_size]. rewrite !Nat.add_0_r.
       exact (Nat.add_lt_mono _ _ _ _ smallA smallA'). }
   exact (el_compare guards parent supported later st below
     (supported_retained_forest_request_well_founded el_represents st)).
 - intros na sa sb dom cod a na' sa' sb' dom' cod' a' member member' hB hB' contexts.
   pose (st := {| el_context := _; el_own := _; el_left := cod; el_right := cod';
     el_left_sort := sb; el_right_sort := sb';
     el_left_typed := hB; el_own_typed := hB'; el_contexts := contexts |}).
   assert (below : el_below st parent).
   { intros certs [l [r [-> [hl hr]]]].
     destruct (retained_recursive_codomain_lower _ _ ds args covered _ member l hl) as [nB [cB smallB]].
     destruct (retained_recursive_codomain_lower _ _ ds' args' ownCovered _ member' r hr)
       as [nB' [cB' smallB']].
     exists [pack_comparison_certificate cB; pack_comparison_certificate cB']. split.
     - exists nB, nB', cB, cB'. reflexivity.
     - unfold comparison_forest_lt, comparison_certificate_lt in *.
       cbn [comparison_forest_size]. rewrite !Nat.add_0_r.
       exact (Nat.add_lt_mono _ _ _ _ smallB smallB'). }
   exact (el_compare guards parent supported later st below
     (supported_retained_forest_request_well_founded el_represents st)).
Defined.

Definition try_origin_recursive_optional (guards : typed_view_attempt) parent
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
    option (retained_view_result parent.(origin_request)).
Proof.
 destruct (decompose_app parent.(origin_request).(problem_left)) as [head args] eqn:spine.
 destruct (decompose_app parent.(origin_request).(problem_right)) as [head' args'] eqn:spine'.
 assert (argsL : arguments parent.(origin_request).(problem_left) = args).
 { unfold arguments. now rewrite spine. }
 assert (argsR : arguments parent.(origin_request).(problem_right) = args').
 { unfold arguments. now rewrite spine'. }
 refine (match head as h, head' as h' return
   decompose_app parent.(origin_request).(problem_left) = (h,args) ->
   decompose_app parent.(origin_request).(problem_right) = (h',args') -> _ with
 | tFix ds idx, tFix ds' idx' => fun spine spine' => _
 | tCoFix ds idx, tCoFix ds' idx' => fun spine spine' => _
 | _, _ => fun _ _ => None end spine spine').
 - destruct (try_origin_neutral_frame guards parent supported) as [frame|]; [|exact None].
   pose (covered := retained_fix_walks parent.(origin_request) _ ds idx args spine frame.(origin_frame_nonproof)
     (sq (C.dn_red_refl Σ _ _)) frame.(origin_frame_left)
     (fun v => proj1 (positive_type_head (frame.(origin_frame_positive) v)))
     (fun v => proj1 (proj2 (positive_type_head (frame.(origin_frame_positive) v))))
     (fun v => proj2 (proj2 (positive_type_head (frame.(origin_frame_positive) v))))).
   assert (ownNonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
   { rewrite origin_relevance. exact frame.(origin_frame_nonproof). }
   pose (ownCovered := retained_fix_walks (origin_problem parent.(request_origin)) _ ds' idx' args' spine' ownNonproof
     (sq (C.dn_red_refl Σ _ _)) frame.(origin_frame_own_right)
     (fun v => proj1 (positive_type_head (frame.(origin_frame_own_positive) v)))
     (fun v => proj1 (proj2 (positive_type_head (frame.(origin_frame_own_positive) v))))
     (fun v => proj2 (proj2 (positive_type_head (frame.(origin_frame_own_positive) v))))).
   exact (option_map (finish_origin_neutral_result parent frame)
     (try_compare_origin_recursive_walks guards parent ds args ds' args' argsL argsR covered ownCovered supported later)).
 - destruct parent.(origin_request).(problem_kind) eqn:value; [|exact None].
   destruct (Sort.is_sprop parent.(origin_request).(problem_sort)) eqn:nonproof; [exact None|].
   destruct (decide_positive_type_typed_using guards parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
   destruct (decide_positive_type_typed_using guards parent.(request_origin).(origin_type_sorted)) as [ownPositive|]; [|exact None].
   pose (covered := retained_cofix_walks parent.(origin_request) _ ds idx args spine value nonproof
     (sq (C.dn_red_refl Σ _ _)) (proj1 (positive_type_head positive))
     (proj1 (proj2 (positive_type_head positive))) (proj2 (proj2 (positive_type_head positive)))).
   assert (ownNonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
   { rewrite origin_relevance. exact nonproof. }
   pose (ownCovered := retained_cofix_walks (origin_problem parent.(request_origin)) _ ds' idx' args' spine' value ownNonproof
     (sq (C.dn_red_refl Σ _ _)) (proj1 (positive_type_head ownPositive))
     (proj1 (proj2 (positive_type_head ownPositive))) (proj2 (proj2 (positive_type_head ownPositive)))).
   destruct (try_compare_origin_recursive_walks guards parent ds args ds' args' argsL argsR covered ownCovered supported later)
     as [[yes|[error no]]|]; [| |exact None].
   + exact (Some (RetainedDecision (ConvSuccess yes))).
   + destruct (guarded_opaque_head_using guards _ parent.(origin_request).(problem_left_typed)) as [opaque|]; [|exact None].
     destruct (guarded_opaque_head_using guards _ parent.(origin_request).(problem_right_typed)) as [opaque'|]; [|exact None].
     exact (Some (RetainedDecision (ConvError error (opaque_agreement_refuted positive opaque opaque' no)))).
Defined.

Lemma neutral_source_head_tag Γ t (neutral : TypingCertificates.whne Σ Γ t) : source_head_tag t = 6.
Proof.
 pose proof (PCUICNormalComplete.normal_derivation_whne_value _ neutral) as [former cofixHead].
 destruct t; cbn [PCUICNormalSyntax.value_former source_head_tag] in *; try discriminate former;
   try solve [exfalso; exact (PCUICNormalSound.certified_whne_not_up _ _ _ _ _ neutral)];
   rewrite ?cofixHead; reflexivity.
Qed.
Lemma cofix_source_head_tag ds idx args : source_head_tag (mkApps (tCoFix ds idx) args) = 5.
Proof.
 assert (cofixHead : PCUICNormalSyntax.head_cofix (mkApps (tCoFix ds idx) args) = true).
 { unfold PCUICNormalSyntax.head_cofix. rewrite head_mkApps. reflexivity. }
 destruct args as [|a args]; [reflexivity|].
 rewrite (mkApps_nonempty (tCoFix ds idx) (a :: args) a ltac:(discriminate)) in cofixHead |- *.
 cbn [source_head_tag mkApp] in *. now rewrite cofixHead.
Qed.
Lemma positive_normal_head_tag Γ t n A nA s
 (normal : TypingCertificates.deep_normal_whnf Σ Γ t n A nA s)
 (positive : ∥ declarative_positive_type Σ Γ A ∥) : source_head_tag t = form_head_tag n.
Proof.
 pose proof (positive_type_head positive) as [stable [nonfunction nonrecord]].
 unfold TypingCertificates.deep_normal_whnf in normal. depelim normal; try reflexivity.
 - contradiction.
 - exfalso. specialize (nonrecord ind u params mdecl idecl eq_refl (declared_constructor_inductive' d)). congruence.
 - apply cofix_source_head_tag.
 - pose proof wfΣ as [w].
   pose proof (PCUICNormalComplete.normal_derivation_neutral_whne w normal2) as neutral.
   rewrite (neutral_source_head_tag _ _ neutral).
   pose proof (PCUICNormalSound.normal_derivation_neutral_nf Σ _ normal2) as neutralForm.
   destruct n; cbn [neutral_nf form_head_tag] in *; try reflexivity; discriminate neutralForm.
 - (* a lifted type is not positive *)
   cbn in nonfunction. contradiction.
Qed.
Lemma positive_head_tags_agree Γ t u A s
 (typed : ∥ typing Σ Γ t A ∥) (typed' : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) (nonproof : Sort.is_sprop s = false)
 (positive : ∥ declarative_positive_type Σ Γ A ∥)
 (head : ∥ TypingCertificates.whnf Σ Γ t ∥) (head' : ∥ TypingCertificates.whnf Σ Γ u ∥)
 (converted : ∥ cumulSpec0 typing Σ Γ Conv t u A ∥) : source_head_tag t = source_head_tag u.
Proof.
 pose proof wfΣ as [w]. pose proof hInj as [inj]. pose proof hNorm as [norm]. pose proof hComparison as [comp].
 destruct typed as [typed], typed' as [typed'], sorted as [sorted], converted as [converted].
 destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ norm Γ t A s typed sorted) as [nA [n normal]].
 destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ norm Γ u A s typed' sorted) as [mA [m normal']].
 pose proof (positive_type_head positive) as [typeHead _].
 destruct (retained_value_head _ _ _ _ _ _ _ normal nonproof typeHead (sq (TypingCertificates.dn_red_refl Σ Γ t)) head) as [endpoint below].
 destruct (retained_value_head _ _ _ _ _ _ _ normal' nonproof typeHead (sq (TypingCertificates.dn_red_refl Σ Γ u)) head') as [endpoint' below'].
 rewrite (positive_normal_head_tag _ _ _ _ _ _ endpoint positive), (positive_normal_head_tag _ _ _ _ _ _ endpoint' positive).
 apply (form_head_tag_eqb Σ).
 exact ((certified_normal_comparison_iff_from_injectivity w norm inj comp normal normal').2 converted).
Qed.
Lemma origin_whnf_common (parent : origin_view_problem)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (head : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥) :
 ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_right) ∥.
Proof.
 eapply positive_whnf_context_conversion;
   [exact parent.(request_origin).(origin_right_typed)|exact parent.(request_origin).(origin_type_sorted)
   |exact head|exact positive| | |exact (typing_context parent.(origin_request).(problem_right_typed))].
 - rewrite (origin_relevance parent.(request_origin)). exact nonproof.
 - pose proof parent.(request_origin).(origin_contexts) as [contexts].
   pose proof (typing_context parent.(origin_request).(problem_right_typed)) as [common].
   pose proof (typing_context parent.(request_origin).(origin_right_typed)) as [own].
   destruct wfΣ as [w]. exact (sq (EC.ctx_moves_sym contexts)).
Qed.
Definition try_origin_head_rejection (guards : typed_view_attempt) (parent : origin_view_problem)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false) : option (view_problem_result parent.(origin_request)).
Proof.
 destruct (eqb (source_head_tag parent.(origin_request).(problem_left))
   (source_head_tag parent.(origin_request).(problem_right))) eqn:tags; [exact None|].
 destruct (decide_positive_type_typed_using guards parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
 destruct (decide_positive_type_typed_using guards parent.(request_origin).(origin_type_sorted)) as [ownPositive|]; [|exact None].
 destruct (guarded_whnf_head_using guards _ _ parent.(origin_request).(problem_left_typed)) as [head|]; [|exact None].
 destruct (guarded_whnf_head_using guards _ _ parent.(request_origin).(origin_right_typed)) as [ownHead|]; [|exact None].
 refine (Some (ConvError (shape_rejection_error parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)) _)).
 intro converted. apply (eqb_false_neq _ _ tags).
 eapply positive_head_tags_agree;
   [exact parent.(origin_request).(problem_left_typed)|exact parent.(origin_request).(problem_right_typed)
   |exact parent.(origin_request).(problem_type_sorted)|exact nonproof|exact positive|exact head
   |exact (origin_whnf_common parent nonproof ownPositive ownHead)|exact converted].
Defined.

Lemma origin_opaque_common (parent : origin_view_problem)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (positive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (head : ∥ declarative_opaque_head Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥) :
 ∥ declarative_opaque_head Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_right) ∥.
Proof.
 destruct head as [head]. depelim head.
 - apply (map_squash (doh_neutral Σ _ _)).
   exact (origin_neutral_common parent nonproof positive (sq w)).
 - change (parent.(origin_request).(problem_right) = mkApps (tCoFix defs idx) args) in H.
   rewrite H. exact (sq (doh_cofix Σ _ _ _ _)).
 - change (parent.(origin_request).(problem_right) = tPrim p) in H.
   rewrite H. exact (sq (doh_prim Σ _ _)).
Qed.
Definition reject_origin_neutral_agreement (parent : origin_view_problem) :
 option (conversion_error * (∥ declarative_neutral_agree Σ parent.(origin_request).(problem_context)
  parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) ∥ -> False)).
Proof.
 destruct (reject_neutral_metadata parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)) as [refuted|]; [exact (Some refuted)|].
 destruct (reject_application_annotations parent.(origin_request).(problem_left_typed)
   parent.(origin_request).(problem_right_typed)) as [refuted|]; [exact (Some refuted)|].
 destruct (neutral_heads_eqb parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)) eqn:heads; [exact None|].
 refine (Some (shape_rejection_error parent.(origin_request).(problem_left) parent.(origin_request).(problem_right), _)).
 intros [agreement]. pose proof (declarative_neutral_heads_agree agreement) as same.
 rewrite heads in same. discriminate same.
Defined.
Definition try_origin_neutral_rejection (guards : typed_view_attempt) (parent : origin_view_problem)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false) : option (retained_view_result parent.(origin_request)).
Proof.
 destruct (reject_origin_neutral_agreement parent) as [[error no]|]; [|exact None].
 destruct parent.(origin_request).(problem_kind) eqn:kind.
 - destruct (decide_positive_type_typed_using guards parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
   destruct (decide_positive_type_typed_using guards parent.(request_origin).(origin_type_sorted)) as [ownPositive|]; [|exact None].
   destruct (guarded_opaque_head_using guards _ parent.(origin_request).(problem_left_typed)) as [head|]; [|exact None].
   destruct (guarded_opaque_head_using guards _ parent.(request_origin).(origin_right_typed)) as [ownHead|]; [|exact None].
   exact (Some (RetainedDecision (ConvError error (opaque_agreement_refuted positive head
     (origin_opaque_common parent nonproof ownPositive ownHead) no)))).
 - exact (Some (RetainedHeadMismatch kind error no)).
Defined.

(** Leaves can be compared in their common typing context without reading
    either assigned type or reconstructing a guard cache. *)
Definition try_origin_leaf (parent : origin_view_problem) : option (retained_view_result parent.(origin_request)).
Proof.
 destruct (try_sort_conversion parent.(origin_request).(problem_left_typed)
   parent.(origin_request).(problem_right_typed)) as [answer|];
   [exact (Some (RetainedDecision answer))|].
 refine (match parent.(origin_request).(problem_left) as t return
   parent.(origin_request).(problem_left) = t -> _ with
 | tConst name inst => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return
   parent.(origin_request).(problem_right) = t -> _ with
 | tConst name' inst' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 destruct (eqb name' name) eqn:same; [|exact None].
 destruct (instance_agree inst inst') as [instances|]; [|exact None].
 destruct (lookup_env Σ name) as [[decl|md]|] eqn:lookup; [|exact None|exact None].
 assert (declared : declared_constant Σ name decl).
 { apply declared_constant_from_gen. exact lookup. }
 pose proof parent.(origin_request).(problem_left_typed) as left. rewrite shape in left.
 pose proof parent.(origin_request).(problem_right_typed) as right. rewrite right_shape in right.
 refine (Some (RetainedDecision (ConvSuccess _))).
 rewrite shape, right_shape.
 exact (const_conversion wfΣ (eqb_eq _ _ same) declared left right instances).
Defined.

(** Switching a value request to neutral comparison keeps its sources and
    contexts. Extracting the original neutral certificates supplies strict
    descent on both sides. *)
Definition neutral_problem (p : view_problem) : view_problem :=
 {| problem_context := p.(problem_context); problem_left := p.(problem_left); problem_right := p.(problem_right);
    problem_type := p.(problem_type); problem_sort := p.(problem_sort); problem_kind := CompareNeutral;
    problem_left_typed := p.(problem_left_typed); problem_right_typed := p.(problem_right_typed);
    problem_type_sorted := p.(problem_type_sorted) |}.
Lemma neutral_problem_lower (p : view_problem)
 (value : p.(problem_kind) = CompareValue) (nonproof : Sort.is_sprop p.(problem_sort) = false)
 (supported : view_problem_supported p) (positive : ∥ declarative_positive_type Σ p.(problem_context) p.(problem_type) ∥)
 (neutral : ∥ TypingCertificates.whne Σ p.(problem_context) p.(problem_left) ∥) :
 view_problem_retained_lt (neutral_problem p) p.
Proof.
 split; [exact supported|]. intros cert represented.
 destruct p as [Γ t u A s kind ht hu hs]. cbn in *. subst kind.
 pose proof (positive_type_head positive) as [stable [nonfunction nonrecord]].
 destruct represented as [[sr [n [nA [normal [relevance ->]]]]]|[S [shape [n [normal ->]]]]].
 - destruct (retained_value_neutral_head Γ t t A sr n nA normal
     (eq_trans relevance nonproof) stable (sq (TypingCertificates.dn_red_refl Σ Γ t)) neutral nonfunction nonrecord)
     as [T [S [head smaller]]].
   exists (pack_comparison_certificate head). split; [|exact smaller].
   exists n,T,S,head. reflexivity.
 - cbn in shape. subst A.
   destruct (retained_type_neutral_head Γ t t S n normal
     (sq (TypingCertificates.dn_red_refl Σ Γ t)) neutral) as [T [U [head smaller]]].
   exists (pack_comparison_certificate head). split; [|exact smaller].
   exists n,T,U,head. reflexivity.
Qed.
Definition origin_neutral_problem (p : origin_view_problem) : origin_view_problem :=
 {| origin_request := neutral_problem p.(origin_request);
    request_origin := @Build_view_problem_origin (neutral_problem p.(origin_request))
      p.(request_origin).(origin_context) p.(request_origin).(origin_type) p.(request_origin).(origin_sort)
      p.(request_origin).(origin_right_typed) p.(request_origin).(origin_type_sorted) p.(request_origin).(origin_contexts) p.(request_origin).(origin_sorts) |}.
Lemma origin_neutral_problem_lower (p : origin_view_problem)
 (value : p.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop p.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported p)
 (positive : ∥ declarative_positive_type Σ p.(origin_request).(problem_context) p.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ p.(request_origin).(origin_context) p.(request_origin).(origin_type) ∥)
 (left : ∥ TypingCertificates.whne Σ p.(origin_request).(problem_context) p.(origin_request).(problem_left) ∥)
 (right : ∥ TypingCertificates.whne Σ p.(request_origin).(origin_context) p.(origin_request).(problem_right) ∥) :
 origin_forest_lt (origin_neutral_problem p) p.
Proof.
 assert (supportedL : view_problem_supported p.(origin_request)).
 { destruct supported as [[cert [l [r [same [hl hr]]]]]]. exact (sq (existT _ l hl)). }
 assert (supportedR : view_problem_supported (origin_problem p.(request_origin))).
 { destruct supported as [[cert [l [r [same [hl hr]]]]]]. exact (sq (existT _ r hr)). }
 apply (origin_forest_components_lower (origin_neutral_problem p) p supported).
 - exact (neutral_problem_lower _ value nonproof supportedL positive left).
 - change (view_problem_retained_lt (neutral_problem (origin_problem p.(request_origin))) (origin_problem p.(request_origin))).
   eapply neutral_problem_lower; [exact value| |exact supportedR|exact ownPositive|exact right].
   cbn. rewrite (origin_relevance p.(request_origin)). exact nonproof.
Qed.
(** ** Two stuck lifts at a sort: equal source and target sorts, and the
    cores compared at the source sort as a strict request. *)
Definition try_origin_lifts_optional (guards : typed_view_attempt) (parent : origin_view_problem)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
 refine (match parent.(origin_request).(problem_type) as T return
   parent.(origin_request).(problem_type) = T -> _ with
 | tSort S0 => fun type_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as T return
   parent.(request_origin).(origin_type) = T -> _ with
 | tSort S1 => fun own_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_left) as l return
   parent.(origin_request).(problem_left) = l -> _ with
 | tUp s s' X => fun left_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as r return
   parent.(origin_request).(problem_right) = r -> _ with
 | tUp t t' Y => fun right_shape => _ | _ => fun _ => None end eq_refl).
 destruct (guarded_whnf_head_using guards _ _ parent.(origin_request).(problem_left_typed)) as [headL|]; [|exact None].
 destruct (guarded_whnf_head_using guards _ _ parent.(request_origin).(origin_right_typed)) as [headOwn|]; [|exact None].
 assert (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_type) ∥) by (rewrite own_shape; exact (sq (dpt_sort Σ _ _))).
 pose proof (origin_whnf_common parent nonproof ownPositive headOwn) as headR.
 pose proof parent.(origin_request).(problem_left_typed) as hl. rewrite left_shape, type_shape in hl.
 pose proof parent.(origin_request).(problem_right_typed) as hr. rewrite right_shape, type_shape in hr.
 pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape, own_shape in own.
 pose proof headL as wl. rewrite left_shape in wl.
 pose proof headR as wr. rewrite right_shape in wr.
 destruct (normal_sort_eqb Σ s t && normal_sort_eqb Σ s' t') eqn:agree.
 2: { refine (Some (ConvError (shape_rejection_error (tUp s s' X) (tUp t t' Y)) _)).
      intro converted. rewrite left_shape, right_shape, type_shape in converted.
      destruct wfΣ as [w], hNorm as [norm], hInj as [inj], converted as [c], hl as [tl], hr as [tr],
        wl as [wl], wr as [wr].
      destruct (EC.stuck_lifts_conversion w norm inj tl tr wl wr c) as [[e e'] _].
      rewrite e, e' in agree. discriminate agree. }
 apply andb_prop in agree. destruct agree as [eS eS'].
 assert (sorts : compare_sort Σ Conv s t) by (apply (normal_sort_eqb_spec Σ); exact eS).
 pose (hX := map_squash (fun h => fst (PCUICConversionBoundary.inversion_tUp h)) hl).
 pose (hY := map_squash (fun h => fst (PCUICConversionBoundary.inversion_tUp h)) hr).
 pose (ownY := map_squash (fun h => fst (PCUICConversionBoundary.inversion_tUp h)) own).
 assert (ws : wf_sort Σ s) by (destruct wfΣ as [w], hX as [h]; exact (typing_wf_sort w h)).
 assert (wt : wf_sort Σ t) by (destruct wfΣ as [w], ownY as [h]; exact (typing_wf_sort w h)).
 pose (q := {| problem_context := parent.(origin_request).(problem_context);
   problem_left := X; problem_right := Y;
   problem_type := tSort s; problem_sort := Sort.super s; problem_kind := CompareValue;
   problem_left_typed := hX;
   problem_right_typed := retarget_sort wfΣ hY sorts ws;
   problem_type_sorted := sort_of_sort_typing (typing_context hX) ws |}).
 pose (o := @Build_view_problem_origin q parent.(request_origin).(origin_context) (tSort t) (Sort.super t)
   ownY (sort_of_sort_typing (typing_context ownY) wt) parent.(request_origin).(origin_contexts)
   (origin_sorts_super sorts)).
 assert (left_supported : view_problem_supported parent.(origin_request)).
 { destruct supported as [[cert [l [r [eq [hl' hr']]]]]]. exact (sq (existT _ l hl')). }
 assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
 { destruct supported as [[cert [l [r [eq [hl' hr']]]]]]. exact (sq (existT _ r hr')). }
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite origin_relevance. exact nonproof. }
 assert (lower : origin_forest_lt {| origin_request := q; request_origin := o |} parent).
 { apply (origin_forest_components_lower _ parent supported).
   - exact (retained_lift_core_lower parent.(origin_request) s s' X S0 value type_shape nonproof
       headL left_shape left_supported q eq_refl eq_refl eq_refl eq_refl).
   - exact (retained_lift_core_lower (origin_problem parent.(request_origin)) t t' Y S1 value own_shape
       own_nonproof headOwn right_shape right_supported (origin_problem o) eq_refl eq_refl eq_refl eq_refl). }
 destruct (later _ lower) as [answer|]; [|exact None].
 destruct (retained_value_decision q eq_refl answer) as [cores|e no].
 - refine (Some (ConvSuccess _)). rewrite left_shape, right_shape, type_shape.
   destruct wfΣ as [w], cores as [cores], hl as [tl], hr as [tr].
   destruct (PCUICConversionBoundary.inversion_tUp tl) as [tX [ws' ls]].
   destruct (PCUICConversionBoundary.inversion_tUp tr) as [tY [wt' lt]].
   assert (sorts' : compare_sort Σ Conv s' t') by (apply (normal_sort_eqb_spec Σ); exact eS').
   apply sq. eapply (conversion_retype w); [|exact tl].
   eapply cumul_Up; try eassumption; exact (typing_wf_sort w tY).
 - refine (Some (ConvError (original_error (tUp s s' X) (tUp t t' Y) e) _)).
   intro converted. apply no. rewrite left_shape, right_shape, type_shape in converted.
   destruct wfΣ as [w], hNorm as [norm], hInj as [inj], converted as [c], hl as [tl], hr as [tr],
     wl as [wl], wr as [wr].
   exact (sq (snd (EC.stuck_lifts_conversion w norm inj tl tr wl wr c))).
Defined.

Definition try_origin_value_neutral (guards : typed_view_attempt) (parent : origin_view_problem)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
 option (view_problem_result parent.(origin_request)).
Proof.
 destruct (decide_positive_type_typed_using guards parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
 destruct (decide_positive_type_typed_using guards parent.(request_origin).(origin_type_sorted)) as [ownPositive|]; [|exact None].
 destruct (guarded_neutral_head_typed_using guards _ parent.(origin_request).(problem_left_typed)) as [left|]; [|exact None].
 destruct (guarded_neutral_head_typed_using guards _ parent.(request_origin).(origin_right_typed)) as [right|]; [|exact None].
 pose (child := origin_neutral_problem parent).
 pose (lower := origin_neutral_problem_lower parent value nonproof supported positive ownPositive left right).
 destruct (later child lower) as [answer|]; [|exact None].
 exact (Some (finish_origin_retained_result child (fun _ => nonproof)
    (fun _ => positive) (fun _ => ownPositive) (origin_forest_child_supported child parent lower) answer)).
Defined.

(** Stopped value heads share the accumulated source guard cache. Assigned
    type guards are added before reductions, congruence and eta are tried. *)

(** ** Primitive literals: the typed attempt checker compares two literals componentwise. *)


(** ** Typing facts about literals, squashed *)

Lemma prim_hyps_of {Γ p T} (h : ∥ typing Σ Γ (tPrim p) T ∥) :
  ∥ ∑ c cd, primitive_constant Σ (prim_val_tag p) = Some c × declared_constant Σ c cd ×
     primitive_invariants (prim_val_tag p) cd × primitive_typing_hyps typing Σ Γ p ×
     typing Σ Γ (tPrim p) (prim_type p c) ∥.
Proof.
  destruct wfΣ as [w], h as [h].
  destruct (inversion_tPrim (wfΣ := w) h) as (c & cd & wfΓ & hc & hd & hinv & hyps).
  apply sq. exists c, cd. repeat split; try assumption.
  exact (type_Prim _ _ _ _ _ wfΓ hc hd hinv hyps).
Qed.

Lemma prim_array_hyps {Γ a T} (h : ∥ typing Σ Γ (tPrim (primArray; primArrayModel a)) T ∥) :
  ∥ wf_universe Σ a.(array_universe) × typing Σ Γ a.(array_type) (tSort (sType a.(array_universe))) ×
    typing Σ Γ a.(array_default) a.(array_type) × All (fun v => typing Σ Γ v a.(array_type)) a.(array_value) ∥.
Proof.
  destruct (prim_hyps_of h) as [(c & cd & hc & hd & hinv & hyps & ht)].
  depelim hyps. apply sq. repeat split; assumption.
Qed.

Lemma prim_array_universe_wf {Γ a T} (h : ∥ typing Σ Γ (tPrim (primArray; primArrayModel a)) T ∥) :
  wf_sort Σ (sType a.(array_universe)).
Proof. destruct (prim_array_hyps h) as [[wfl _]]. exact wfl. Qed.

Lemma prim_array_type_typed {Γ a T} (h : ∥ typing Σ Γ (tPrim (primArray; primArrayModel a)) T ∥) :
  ∥ typing Σ Γ a.(array_type) (tSort (sType a.(array_universe))) ∥.
Proof. destruct (prim_array_hyps h) as [[_ [ht _]]]. exact (sq ht). Qed.

Lemma prim_array_default_typed {Γ a T} (h : ∥ typing Σ Γ (tPrim (primArray; primArrayModel a)) T ∥) :
  ∥ typing Σ Γ a.(array_default) a.(array_type) ∥.
Proof. destruct (prim_array_hyps h) as [[_ [_ [hd _]]]]. exact (sq hd). Qed.

Lemma prim_array_value_typed {Γ a T} (h : ∥ typing Σ Γ (tPrim (primArray; primArrayModel a)) T ∥)
  v (hin : In v a.(array_value)) : ∥ typing Σ Γ v a.(array_type) ∥.
Proof.
  destruct (prim_array_hyps h) as [[_ [_ [_ hv]]]]. clear -hv hin.
  induction hv as [|x xs px pxs IH]; [destruct hin|].
  destruct hin as [<-|hin]; [exact (sq px)|exact (IH hin)].
Qed.

Lemma retype_by_conv {Γ t A A' s} (ht : ∥ typing Σ Γ t A' ∥)
  (c : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort s) ∥) (hA : ∥ typing Σ Γ A (tSort s) ∥) :
  ∥ typing Σ Γ t A ∥.
Proof.
  destruct ht as [ht], c as [c], hA as [hA]. apply sq.
  exact (type_Conv _ _ _ _ _ _ ht hA (cumul_Sym typing Σ Γ Conv _ _ _ c)).
Qed.

Lemma universe_eqb_sorts {u u'} (e : normal_universe_eqb Σ u u' = true) :
  compare_sort Σ Conv (sType u) (sType u').
Proof. rewrite compare_sort_type. exact (proj1 (normal_universe_eqb_spec _ _ _) e). Qed.

Lemma prim_refl_conversion {Γ p T} (ht : ∥ typing Σ Γ (tPrim p) T ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv (tPrim p) (tPrim p) T ∥.
Proof. destruct ht as [ht]. exact (sq (cumul_Refl _ _ _ _ _ _ ht)). Qed.

(** ** Agreement of convertible literals *)

Lemma prim_conversion_agreement {Γ p p' A}
  (positive : ∥ declarative_positive_type Σ Γ A ∥)
  (converted : ∥ cumulSpec0 typing Σ Γ Conv (tPrim p) (tPrim p') A ∥) :
  ∥ cumul_prims (fun Δ t u B => cumulSpec0 typing Σ Δ Conv t u B) (compare_universe Σ Conv) Γ p p' ∥.
Proof.
  destruct hComparison as [injective], positive as [positive], converted as [converted].
  destruct (declarative_neutral_prim_left (comparison_neutral_injectivity injective Γ _ _ A
    positive (doh_prim Σ Γ p) (doh_prim Σ Γ p') converted)) as (p'' & e & prims).
  noconf e. exact (sq prims).
Qed.

Lemma prim_tag_mismatch {Γ p p' A}
  (positive : ∥ declarative_positive_type Σ Γ A ∥)
  (different : prim_val_tag p <> prim_val_tag p')
  (converted : ∥ cumulSpec0 typing Σ Γ Conv (tPrim p) (tPrim p') A ∥) : False.
Proof.
  destruct (prim_conversion_agreement positive converted) as [prims].
  destruct prims; apply different; reflexivity.
Qed.

Lemma prim_scalar_mismatch {Γ p p' A}
  (positive : ∥ declarative_positive_type Σ Γ A ∥)
  (different : p <> p')
  (scalar : match p.π2 with primArrayModel _ => False | _ => True end)
  (converted : ∥ cumulSpec0 typing Σ Γ Conv (tPrim p) (tPrim p') A ∥) : False.
Proof.
  destruct (prim_conversion_agreement positive converted) as [prims].
  destruct prims; try (exact (different eq_refl)). exact scalar.
Qed.

Lemma prim_array_universe_mismatch {Γ a a' A}
  (positive : ∥ declarative_positive_type Σ Γ A ∥)
  (neq : normal_universe_eqb Σ a.(array_universe) a'.(array_universe) = false)
  (converted : ∥ cumulSpec0 typing Σ Γ Conv (tPrim (primArray; primArrayModel a))
    (tPrim (primArray; primArrayModel a')) A ∥) : False.
Proof.
  destruct (prim_conversion_agreement positive converted) as [prims].
  depelim prims.
  assert (same : normal_universe_eqb Σ a.(array_universe) a'.(array_universe) = true).
  { apply (proj2 (normal_universe_eqb_spec _ _ _)). assumption. }
  rewrite same in neq. discriminate neq.
Qed.

Lemma prim_array_conversion {Γ a a' T}
  (ht : ∥ typing Σ Γ (tPrim (primArray; primArrayModel a)) T ∥)
  (hu : ∥ typing Σ Γ (tPrim (primArray; primArrayModel a')) T ∥)
  (eU : normal_universe_eqb Σ a.(array_universe) a'.(array_universe) = true)
  (convT : ∥ cumulSpec0 typing Σ Γ Conv a.(array_type) a'.(array_type) (tSort (sType a.(array_universe))) ∥)
  (convD : ∥ cumulSpec0 typing Σ Γ Conv a.(array_default) a'.(array_default) a.(array_type) ∥)
  (convV : ∥ All2 (fun v w => cumulSpec0 typing Σ Γ Conv v w a.(array_type)) a.(array_value) a'.(array_value) ∥) :
  ∥ cumulSpec0 typing Σ Γ Conv (tPrim (primArray; primArrayModel a)) (tPrim (primArray; primArrayModel a')) T ∥.
Proof.
  destruct wfΣ as [w], convT as [convT], convD as [convD], convV as [convV].
  destruct (prim_hyps_of ht) as [(c & cd & hc & hd & hinv & hyps & hpt)].
  destruct (prim_hyps_of hu) as [(c' & cd' & hc' & hd' & hinv' & hyps' & hpt')].
  destruct ht as [ht]. apply sq.
  refine (conversion_retype w (cumul_Prim typing Σ Γ Conv _ _ c cd (typing_wf_local ht) hc hd hinv hyps hyps' _) ht).
  constructor; [|exact convT|exact convD|exact convV].
  unfold compare_universe. exact (proj1 (normal_universe_eqb_spec _ _ _) eU).
Qed.

Lemma prim_array_conversion_inverse {Γ a a' A}
  (positive : ∥ declarative_positive_type Σ Γ A ∥)
  (converted : ∥ cumulSpec0 typing Σ Γ Conv (tPrim (primArray; primArrayModel a))
    (tPrim (primArray; primArrayModel a')) A ∥) :
  ((∥ cumulSpec0 typing Σ Γ Conv a.(array_type) a'.(array_type) (tSort (sType a.(array_universe))) ∥) *
   (∥ cumulSpec0 typing Σ Γ Conv a.(array_default) a'.(array_default) a.(array_type) ∥)) *
  (∥ All2 (fun v w => cumulSpec0 typing Σ Γ Conv v w a.(array_type)) a.(array_value) a'.(array_value) ∥).
Proof.
  assert (components : ∥ cumulSpec0 typing Σ Γ Conv a.(array_type) a'.(array_type) (tSort (sType a.(array_universe))) ×
    cumulSpec0 typing Σ Γ Conv a.(array_default) a'.(array_default) a.(array_type) ×
    All2 (fun v w => cumulSpec0 typing Σ Γ Conv v w a.(array_type)) a.(array_value) a'.(array_value) ∥).
  { destruct (prim_conversion_agreement positive converted) as [prims]. depelim prims.
    apply sq. repeat split; assumption. }
  split; [split|]; destruct components as [[cT [cD cV]]]; apply sq; assumption.
Qed.

(** ** Lowering the components of an array literal *)

Definition prim_array_request_component Γ (a : array_model term) (q : view_problem) : Prop :=
  (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort)) =
    (CompareValue, Γ, a.(array_type), tSort (sType a.(array_universe)), Sort.super (sType a.(array_universe))) \/
  (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort)) =
    (CompareValue, Γ, a.(array_default), a.(array_type), sType a.(array_universe)) \/
  exists v, In v a.(array_value) /\
    (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort)) =
      (CompareValue, Γ, v, a.(array_type), sType a.(array_universe)).

Definition prim_array_origin_component Δ (a : array_model term) (q : view_problem)
    (origin : view_problem_origin q) : Prop :=
  (q.(problem_kind), origin.(origin_context), q.(problem_right), origin.(origin_type), origin.(origin_sort)) =
    (CompareValue, Δ, a.(array_type), tSort (sType a.(array_universe)), Sort.super (sType a.(array_universe))) \/
  (q.(problem_kind), origin.(origin_context), q.(problem_right), origin.(origin_type), origin.(origin_sort)) =
    (CompareValue, Δ, a.(array_default), a.(array_type), sType a.(array_universe)) \/
  exists v, In v a.(array_value) /\
    (q.(problem_kind), origin.(origin_context), q.(problem_right), origin.(origin_type), origin.(origin_sort)) =
      (CompareValue, Δ, v, a.(array_type), sType a.(array_universe)).

Lemma prim_array_origin_component_intrinsic Δ a q origin :
  prim_array_origin_component Δ a q origin ->
  prim_array_request_component Δ a (origin_problem origin).
Proof.
  intros [e|[e|[v [hv e]]]]; [left|right; left|right; right; exists v; split; [exact hv|]]; exact e.
Qed.

Lemma retained_prims_members j (walk : C.certified_derivation Σ j) :
  forall Γ A nA s vs n, j = C.nj_prims Γ A nA s vs n -> forall v, In v vs ->
  exists nv (cert : C.deep_normal Σ Γ v nv A nA s),
    comparison_certificate_lt (pack_comparison_certificate cert) (pack_comparison_certificate walk).
Proof.
  induction walk; intros Γ0 A0 nA0 s0 vs0 n0 shape x hin; try discriminate shape.
  - injection shape as <- <- <- <- <- <-. destruct hin.
  - injection shape as <- <- <- <- <- <-. destruct hin as [<-|hin].
    + exists nv, walk1. apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
    + destruct (IHwalk2 _ _ _ _ _ _ eq_refl x hin) as [nv' [cert smaller]].
      exists nv', cert. unfold comparison_certificate_lt in *.
      eapply Nat.lt_trans; [exact smaller|].
      apply comparison_certificate_child_smaller.
      unfold comparison_certificate_child.
      cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
      cbn [List.In]. auto.
Qed.

Lemma retained_prim_array_components Γ t a A s n nA
  (normal : C.deep_normal Σ Γ t n A nA s) (nonproof : Sort.is_sprop s = false)
  (type_value : ∥ C.whnf Σ Γ A ∥)
  (notprod : match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end)
  (nonrecord : forall i u args md id, A = tInd i u args -> declared_inductive Σ i md id -> eta_record id = false)
  (reduction : ∥ C.whred Σ Γ t (tPrim (primArray; primArrayModel a)) ∥) :
  exists nTy nDef nVals (ty : C.deep_type Σ Γ a.(array_type) nTy (sType a.(array_universe)))
    (def : C.deep_normal Σ Γ a.(array_default) nDef a.(array_type) nTy (sType a.(array_universe)))
    (vals : C.deep_prims Σ Γ a.(array_type) nTy (sType a.(array_universe)) a.(array_value) nVals),
    comparison_certificate_lt (pack_comparison_certificate ty) (pack_comparison_certificate normal) /\
    comparison_certificate_lt (pack_comparison_certificate def) (pack_comparison_certificate normal) /\
    comparison_certificate_lt (pack_comparison_certificate vals) (pack_comparison_certificate normal).
Proof.
  destruct (retained_value_head Γ t _ A s n nA normal nonproof type_value reduction
    (sq (C.dn_whnf_prim Σ Γ _))) as [endpoint below].
  pose proof wfΣ as wellformed. destruct wellformed as [wellformed].
  unfold C.deep_normal_whnf in endpoint. depelim endpoint.
  all: try (exfalso; exact notprod).
  all: pose proof hNorm as [normalizes]; pose proof hInj as [injective].
  all: try (exfalso; match goal with h : _ ;;; _ |- tPrim _ : tInd _ _ _ |- _ =>
    destruct (annotated_typing_boundary (wfΣ := wellformed) h) as [r sortedI];
    exact (PCUICNormalComplete.prim_not_at_ind wellformed normalizes injective _ _ _ _ _ _ sortedI h) end).
  all: try (exfalso; match goal with
    | h : tPrim _ = mkApps (tCoFix _ _) _ |- _ =>
        pose proof (f_equal PCUICAstUtils.head h) as hh; rewrite PCUICAstUtils.head_mkApps in hh; cbn in hh; discriminate hh
    | h : mkApps (tCoFix _ _) _ = tPrim _ |- _ =>
        pose proof (f_equal PCUICAstUtils.head h) as hh; rewrite PCUICAstUtils.head_mkApps in hh; cbn in hh; discriminate hh end).
  all: try (exfalso; match goal with neutral : C.certified_derivation Σ (C.nj_neutral _ _ _ _ _) |- _ =>
    pose proof (PCUICNormalComplete.neutral_not_value_former wellformed _ _ _ _ _ neutral) as invalid;
    cbn in invalid; discriminate invalid end).
  do 3 eexists. exists endpoint2, endpoint3, endpoint4. repeat split.
  all: unfold comparison_certificate_lt in *.
  all: eapply Nat.lt_trans; [|exact below].
  all: apply comparison_certificate_child_smaller.
  all: unfold comparison_certificate_child.
  all: cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children].
  all: cbn [List.In]; auto.
Qed.

Lemma retained_prim_array_components_of (p : view_problem) a
  (value_kind : p.(problem_kind) = CompareValue)
  (nonproof : Sort.is_sprop p.(problem_sort) = false)
  (positive : ∥ declarative_positive_type Σ p.(problem_context) p.(problem_type) ∥)
  (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) (tPrim (primArray; primArrayModel a)) ∥) :
  forall certificate, view_problem_represents p certificate ->
  exists nTy nDef nVals (ty : C.deep_type Σ p.(problem_context) a.(array_type) nTy (sType a.(array_universe)))
    (def : C.deep_normal Σ p.(problem_context) a.(array_default) nDef a.(array_type) nTy (sType a.(array_universe)))
    (vals : C.deep_prims Σ p.(problem_context) a.(array_type) nTy (sType a.(array_universe)) a.(array_value) nVals),
    comparison_certificate_lt (pack_comparison_certificate ty) certificate /\
    comparison_certificate_lt (pack_comparison_certificate def) certificate /\
    comparison_certificate_lt (pack_comparison_certificate vals) certificate.
Proof.
  destruct (positive_type_head positive) as [type_value [notprod nonrecord]].
  destruct p as [Γ t u A s kind ht hu hAs]. cbn in *. subst kind.
  intros certificate represented.
  destruct represented as [[ns [n [nT [normal [relevance ->]]]]]|[S [type_eq [n [normal ->]]]]].
  - exact (retained_prim_array_components Γ t a A ns n nT normal (eq_trans relevance nonproof)
      type_value notprod nonrecord trace).
  - exfalso.
    destruct (retained_type_head Γ t _ S n normal trace (sq (C.dn_whnf_prim Σ Γ _))) as [endpoint _].
    unfold C.deep_type_whnf in endpoint. depelim endpoint.
    match goal with neutral : C.certified_derivation Σ (C.nj_whne _ _) |- _ =>
      pose proof (PCUICNormalComplete.whne_not_value_former _ _ neutral) as invalid end.
    cbn in invalid. discriminate invalid.
Qed.

Lemma retained_prim_array_component_lower (p : view_problem) a
  (value_kind : p.(problem_kind) = CompareValue)
  (nonproof : Sort.is_sprop p.(problem_sort) = false)
  (positive : ∥ declarative_positive_type Σ p.(problem_context) p.(problem_type) ∥)
  (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) (tPrim (primArray; primArrayModel a)) ∥)
  (supported : view_problem_supported p) q
  (component : prim_array_request_component p.(problem_context) a q) :
  view_problem_retained_lt q p.
Proof.
  split; [exact supported|]. intros certificate represented.
  destruct (retained_prim_array_components_of p a value_kind nonproof positive trace certificate represented)
    as [nTy [nDef [nVals [ty [def [vals [sT [sD sV]]]]]]]].
  destruct q as [qΓ qt qu qA qs qkind qht qhu qhAs].
  destruct component as [shape|[shape|[v [hv shape]]]]; cbn in shape; noconf shape.
  - exists (pack_comparison_certificate ty). split; [|exact sT].
    right. exists (sType a.(array_universe)). split; [reflexivity|]. exists nTy, ty. reflexivity.
  - exists (pack_comparison_certificate def). split; [|exact sD].
    left. exists (sType a.(array_universe)), nDef, nTy, def. split; reflexivity.
  - match goal with hin : In ?x (array_value a) |- _ =>
      destruct (retained_prims_members _ vals _ _ _ _ _ _ eq_refl x hin) as [nv [cert smaller]] end.
    exists (pack_comparison_certificate cert). split.
    2: { unfold comparison_certificate_lt in *. eapply Nat.lt_trans; [exact smaller|exact sV]. }
    left. exists (sType a.(array_universe)), nv, nTy, cert. split; reflexivity.
Qed.

(** ** The literal step of the typed attempt checker *)

Lemma prim_scalar_inj {tag} (m m' : prim_model term tag) :
  @eq prim_val (tag; m) (tag; m') -> m = m'.
Proof.
  intro e. apply Eqdep_dec.inj_pair2_eq_dec in e; [exact e|].
  intros x y. destruct (eq_dec x y); auto.
Qed.

Definition prim_array_request_value Γ a q (c : prim_array_request_component Γ a q) :
  q.(problem_kind) = CompareValue.
Proof.
  destruct c as [e|[e|[v [_ e]]]]; injection e; intros; assumption.
Defined.

Fixpoint compare_prim_values Γ A (vs0 ws0 : list term)
  (compare : forall v w, In v vs0 -> In w ws0 ->
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv v w A ∥)))
  (err : conversion_error) (vs ws : list term) {struct vs} :
  (forall v, In v vs -> In v vs0) -> (forall w, In w ws -> In w ws0) ->
  option (conversion_result (∥ All2 (fun v w => cumulSpec0 typing Σ Γ Conv v w A) vs ws ∥)).
Proof.
  destruct vs as [|v vs]; destruct ws as [|w ws]; intros hv hw.
  - exact (Some (ConvSuccess (sq All2_nil))).
  - refine (Some (ConvError err _)). intros [h]. inversion h.
  - refine (Some (ConvError err _)). intros [h]. inversion h.
  - destruct (compare v w (hv v (or_introl eq_refl)) (hw w (or_introl eq_refl))) as [[head|e no]|]; [| |exact None].
    2: { refine (Some (ConvError e _)). intros [h]. apply no. inversion h; subst.
         match goal with r : cumulSpec0 _ _ _ _ v w _ |- _ => exact (sq r) end. }
    destruct (compare_prim_values Γ A vs0 ws0 compare err vs ws
      (fun x hx => hv x (or_intror hx)) (fun y hy => hw y (or_intror hy))) as [[tail|e no]|]; [| |exact None].
    2: { refine (Some (ConvError e _)). intros [h]. apply no. inversion h; subst.
         match goal with t : All2 _ vs ws |- _ => exact (sq t) end. }
    refine (Some (ConvSuccess _)). destruct head as [head]. destruct tail as [tail].
    exact (sq (All2_cons head tail)).
Defined.

Definition try_compare_origin_prim_array (parent : origin_view_problem) a a'
    (left_shape : parent.(origin_request).(problem_left) = tPrim (primArray; primArrayModel a))
    (right_shape : parent.(origin_request).(problem_right) = tPrim (primArray; primArrayModel a'))
    (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
    (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
    (eU : normal_universe_eqb Σ a.(array_universe) a'.(array_universe) = true)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
  set (Γ := parent.(origin_request).(problem_context)).
  set (Δ := parent.(request_origin).(origin_context)).
  pose (err := {| error_left := trans parent.(origin_request).(problem_left);
                  error_right := trans parent.(origin_request).(problem_right);
                  error_left_normal := nfNil; error_right_normal := nfNil |}).
  pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite left_shape in ht.
  pose proof parent.(origin_request).(problem_right_typed) as hu. rewrite right_shape in hu.
  pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
  assert (left_supported : view_problem_supported parent.(origin_request)).
  { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ l hl)). }
  assert (right_supported : view_problem_supported (origin_problem parent.(request_origin))).
  { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (existT _ r hr)). }
  assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
  { rewrite (origin_relevance parent.(request_origin)). exact nonproof. }
  assert (traceL : ∥ C.whred Σ Γ parent.(origin_request).(problem_left) (tPrim (primArray; primArrayModel a)) ∥).
  { rewrite <- left_shape. exact (sq (C.dn_red_refl Σ _ _)). }
  assert (traceR : ∥ C.whred Σ Δ parent.(origin_request).(problem_right) (tPrim (primArray; primArrayModel a')) ∥).
  { rewrite <- right_shape. exact (sq (C.dn_red_refl Σ _ _)). }
  assert (select : forall q (o : view_problem_origin q),
    prim_array_request_component Γ a q -> prim_array_origin_component Δ a' q o ->
    origin_forest_lt {| origin_request := q; request_origin := o |} parent).
  { intros q o left right. apply (origin_forest_components_lower _ parent supported).
    - exact (retained_prim_array_component_lower parent.(origin_request) a value nonproof positive
        traceL left_supported q left).
    - exact (retained_prim_array_component_lower (origin_problem parent.(request_origin)) a' value
        own_nonproof ownPositive traceR right_supported (origin_problem o)
        (prim_array_origin_component_intrinsic _ _ _ _ right)). }
  pose (wsA := prim_array_universe_wf ht). pose (wsA' := prim_array_universe_wf own).
  pose (qT := {| problem_context := Γ; problem_left := a.(array_type); problem_right := a'.(array_type);
    problem_type := tSort (sType a.(array_universe)); problem_sort := Sort.super (sType a.(array_universe));
    problem_kind := CompareValue;
    problem_left_typed := prim_array_type_typed ht;
    problem_right_typed := retarget_sort wfΣ (prim_array_type_typed hu) (universe_eqb_sorts eU) wsA;
    problem_type_sorted := sort_of_sort_typing (typing_context ht) wsA |}).
  pose (oT := @Build_view_problem_origin qT Δ (tSort (sType a'.(array_universe))) (Sort.super (sType a'.(array_universe)))
    (prim_array_type_typed own) (sort_of_sort_typing (typing_context own) wsA') parent.(request_origin).(origin_contexts) (origin_sorts_super (universe_eqb_sorts eU))).
  destruct (later {| origin_request := qT; request_origin := oT |}
    (select qT oT (or_introl eq_refl) (or_introl eq_refl))) as [resT|]; [|exact None].
  destruct (retained_value_decision qT eq_refl resT) as [convT|eT noT].
  2: { refine (Some (ConvError eT _)). intro converted. rewrite left_shape, right_shape in converted.
       exact (noT (fst (fst (prim_array_conversion_inverse positive converted)))). }
  pose (qD := {| problem_context := Γ; problem_left := a.(array_default); problem_right := a'.(array_default);
    problem_type := a.(array_type); problem_sort := sType a.(array_universe); problem_kind := CompareValue;
    problem_left_typed := prim_array_default_typed ht;
    problem_right_typed := retype_by_conv (prim_array_default_typed hu) convT (prim_array_type_typed ht);
    problem_type_sorted := prim_array_type_typed ht |}).
  pose (oD := @Build_view_problem_origin qD Δ a'.(array_type) (sType a'.(array_universe))
    (prim_array_default_typed own) (prim_array_type_typed own) parent.(request_origin).(origin_contexts) (origin_sorts_compare (universe_eqb_sorts eU))).
  destruct (later {| origin_request := qD; request_origin := oD |}
    (select qD oD (or_intror (or_introl eq_refl)) (or_intror (or_introl eq_refl)))) as [resD|]; [|exact None].
  destruct (retained_value_decision qD eq_refl resD) as [convD|eD noD].
  2: { refine (Some (ConvError eD _)). intro converted. rewrite left_shape, right_shape in converted.
       exact (noD (snd (fst (prim_array_conversion_inverse positive converted)))). }
  destruct (compare_prim_values Γ a.(array_type) a.(array_value) a'.(array_value)
    (fun v w hv hw =>
      let qV := {| problem_context := Γ; problem_left := v; problem_right := w;
          problem_type := a.(array_type); problem_sort := sType a.(array_universe); problem_kind := CompareValue;
          problem_left_typed := prim_array_value_typed ht v hv;
          problem_right_typed := retype_by_conv (prim_array_value_typed hu w hw) convT (prim_array_type_typed ht);
          problem_type_sorted := prim_array_type_typed ht |} in
      let oV := @Build_view_problem_origin qV Δ a'.(array_type) (sType a'.(array_universe))
            (prim_array_value_typed own w hw) (prim_array_type_typed own) parent.(request_origin).(origin_contexts) (origin_sorts_compare (universe_eqb_sorts eU)) in
      option_map (retained_value_decision qV eq_refl)
        (later {| origin_request := qV; request_origin := oV |}
          (select qV oV (or_intror (or_intror (ex_intro _ v (conj hv eq_refl))))
                        (or_intror (or_intror (ex_intro _ w (conj hw eq_refl)))))))
    err a.(array_value) a'.(array_value) (fun _ h => h) (fun _ h => h)) as [[convV|eV noV]|]; [| |exact None].
  2: { refine (Some (ConvError eV _)). intro converted. rewrite left_shape, right_shape in converted.
       exact (noV (snd (prim_array_conversion_inverse positive converted))). }
  refine (Some (ConvSuccess _)). rewrite left_shape, right_shape.
  exact (prim_array_conversion ht hu eU convT convD convV).
Defined.

Definition prim_string_eq_dec (st st' : PrimString.string) : {st = st'} + {st <> st'}.
Proof.
  destruct (prim_string_eqb st st') eqn:same.
  - left. apply prim_string_eqb_spec. exact same.
  - right. intro e. subst st'. rewrite prim_string_eqb_refl in same. discriminate same.
Defined.

Definition bool_dec_eq (b : bool) : {b = true} + {b = false} :=
  if b as b0 return {b0 = true} + {b0 = false} then left eq_refl else right eq_refl.

Definition try_origin_prim_optional (guards : typed_view_attempt) (parent : origin_view_problem)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))) :
  option (view_problem_result parent.(origin_request)).
Proof.
  refine (match parent.(origin_request).(problem_left) as t return
    parent.(origin_request).(problem_left) = t -> _ with
  | tPrim p => fun left_shape => _ | _ => fun _ => None end eq_refl).
  refine (match parent.(origin_request).(problem_right) as t return
    parent.(origin_request).(problem_right) = t -> _ with
  | tPrim p' => fun right_shape => _ | _ => fun _ => None end eq_refl).
  destruct (decide_positive_type_typed_using guards parent.(origin_request).(problem_type_sorted)) as [positive|]; [|exact None].
  destruct (decide_positive_type_typed_using guards parent.(request_origin).(origin_type_sorted)) as [ownPositive|]; [|exact None].
  pose (err := {| error_left := trans parent.(origin_request).(problem_left);
                  error_right := trans parent.(origin_request).(problem_right);
                  error_left_normal := nfNil; error_right_normal := nfNil |}).
  pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite left_shape in ht.
  destruct p as [tag m]; destruct m as [i|fl|st|a]; destruct p' as [tag' m']; destruct m' as [i'|fl'|st'|a'].
  all: try (refine (Some (ConvError err _)); intro converted; rewrite left_shape, right_shape in converted;
    refine (prim_tag_mismatch positive _ converted); intro e; unfold prim_val_tag in e; cbn in e; discriminate e).
  - destruct (ReflectEq.eqb_specT i i') as [same|different].
    + refine (Some (ConvSuccess _)). rewrite left_shape, right_shape.
      subst i'. exact (prim_refl_conversion ht).
    + refine (Some (ConvError err _)). intro converted. rewrite left_shape, right_shape in converted.
      exact (prim_scalar_mismatch positive ltac:(intro e; pose proof (prim_scalar_inj (primIntModel i) (primIntModel i') e) as e'; injection e' as e'; exact (different e')) I converted).
  - destruct (ReflectEq.eqb_specT fl fl') as [same|different].
    + refine (Some (ConvSuccess _)). rewrite left_shape, right_shape.
      subst fl'. exact (prim_refl_conversion ht).
    + refine (Some (ConvError err _)). intro converted. rewrite left_shape, right_shape in converted.
      exact (prim_scalar_mismatch positive ltac:(intro e; pose proof (prim_scalar_inj (primFloatModel fl) (primFloatModel fl') e) as e'; injection e' as e'; exact (different e')) I converted).
  - destruct (prim_string_eq_dec st st') as [same|different].
    + refine (Some (ConvSuccess _)). rewrite left_shape, right_shape. subst st'. exact (prim_refl_conversion ht).
    + refine (Some (ConvError err _)). intro converted. rewrite left_shape, right_shape in converted.
      exact (prim_scalar_mismatch positive ltac:(intro e; pose proof (prim_scalar_inj (primStringModel st) (primStringModel st') e) as e'; injection e' as e'; exact (different e')) I converted).
  - destruct (bool_dec_eq (normal_universe_eqb Σ a.(array_universe) a'.(array_universe))) as [eU|eU].
    + exact (try_compare_origin_prim_array parent a a' left_shape right_shape positive ownPositive eU value nonproof supported later).
    + refine (Some (ConvError err _)). intro converted. rewrite left_shape, right_shape in converted.
      exact (prim_array_universe_mismatch positive eU converted).
Defined.

Definition try_origin_value_heads (finish : typed_view_attempt -> typed_view_attempt)
    (parent : origin_view_problem)
    (later : typed_view_attempt -> forall child, origin_forest_lt child parent ->
      option (retained_view_result child.(origin_request)))
    (supported : origin_forest_supported parent)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (retained_guards : typed_view_attempt) : option (retained_view_result parent.(origin_request)) :=
 let p := parent.(origin_request) in
 let complete := fun retained_guards => finish retained_guards _ _ _ _ _
   p.(problem_left_typed) p.(problem_right_typed) p.(problem_type_sorted) in
let retained_guards := try_origin_type_guards retained_guards parent value nonproof supported (later retained_guards) in
       let retained_guards := try_origin_own_type_guards retained_guards parent value nonproof supported (later retained_guards) in
       option_map (fun answer => RetainedDecision answer)
         (match try_origin_type_steps retained_guards parent value nonproof supported (later retained_guards) with
          | Some answer => Some answer
          | None => match try_origin_peel_lift retained_guards parent value nonproof supported (later retained_guards) with
          | Some answer => Some answer
          | None => match try_origin_peel_common_lift retained_guards parent value nonproof supported (later retained_guards) with
          | Some answer => Some answer
          | None => match try_head_shapes _ _ _ _ _ p.(problem_left_typed) p.(problem_right_typed) p.(problem_type_sorted) with
          | Some answer => Some answer
          | None => match try_origin_neutral_rejection retained_guards parent nonproof with
          | Some answer => Some (retained_value_decision p value answer)
          | None => match try_origin_head_rejection retained_guards parent nonproof with
          | Some answer => Some answer
          | None => match try_origin_value_neutral retained_guards parent value nonproof supported (later retained_guards) with
          | Some answer => Some answer
          | None => match try_origin_products_optional parent value nonproof supported (later retained_guards) with
          | Some answer => Some answer
          | None => match try_origin_lifts_optional retained_guards parent value nonproof supported (later retained_guards) with
          | Some answer => Some answer
          | None => match try_origin_prim_optional retained_guards parent value nonproof supported (later retained_guards) with
          | Some answer => Some answer
          | None => match try_origin_value_application_optional retained_guards parent value nonproof supported
              (later retained_guards) with
            | Some answer => Some answer
            | None => match try_origin_function_optional retained_guards parent value nonproof supported
                (later retained_guards) with
              | Some answer => Some answer
              | None => match try_origin_constructor_optional parent value nonproof supported (later retained_guards) with
                | Some answer => Some answer
                | None => match try_origin_inductive_optional parent value nonproof supported (later retained_guards) with
                  | Some answer => Some answer
                  | None => match try_origin_record_optional retained_guards parent value nonproof supported (later retained_guards) with
                    | Some answer => Some answer
                    | None => match try_origin_case_optional retained_guards parent supported (later retained_guards) with
                      | Some answer => Some (retained_value_decision p value answer)
                      | None => match try_origin_projection_optional retained_guards parent supported (later retained_guards) with
                        | Some answer => Some (retained_value_decision p value answer)
                        | None => match try_origin_recursive_optional retained_guards parent supported (later retained_guards) with
                          | Some answer => Some (retained_value_decision p value answer)
                          | None => complete retained_guards end end
                      end end
                    end
                  end
                end
              end
            end
          end
          end
          end
          end
          end
          end
          end
          end
          end).

Definition try_origin_guard_body (finish : typed_view_attempt -> typed_view_attempt) parent
    (recurse : forall child, origin_forest_lt child parent -> origin_forest_supported child ->
      typed_view_attempt -> option (retained_view_result child.(origin_request)))
    (supported : origin_forest_supported parent) (guards : typed_view_attempt) :
  option (retained_view_result parent.(origin_request)).
Proof.
 pose (p := parent.(origin_request)).
 pose (later := fun retained_guards child lower =>
   recurse child lower (origin_forest_child_supported child parent lower) retained_guards).
 pose (complete := fun retained_guards => finish retained_guards _ _ _ _ _
   p.(problem_left_typed) p.(problem_right_typed) p.(problem_type_sorted)).
 destruct (eq_dec p.(problem_left) p.(problem_right)) as [same|different].
 { exact (Some (RetainedDecision (ConvSuccess (reflexivity_conversion p.(problem_left_typed) same)))). }
 destruct (try_origin_leaf parent) as [answer|]; [exact (Some answer)|].
 destruct parent.(origin_request).(problem_kind) eqn:kind.
 - destruct (Sort.is_sprop p.(problem_sort)) eqn:nonproof.
   + refine (Some (RetainedDecision (ConvSuccess _))).
     pose proof p.(problem_left_typed) as [ht]. pose proof p.(problem_right_typed) as [hu].
     pose proof p.(problem_type_sorted) as [hs]. apply sq. apply cumul_PI; try assumption.
     exists p.(problem_sort). exact (hs, box (sprop_relevance _ nonproof)).
   + pose (left_step := fun retained_guards u step judgement =>
       option_map (fun answer => RetainedDecision answer)
         (try_compare_origin_left_step parent (later retained_guards) kind nonproof supported u step judgement)).
     pose (right_step := fun retained_guards u step judgement =>
       option_map (fun answer => RetainedDecision answer)
         (try_compare_origin_right_step parent (later retained_guards) kind nonproof supported u step judgement)).
     pose (finish_heads := fun retained_guards =>
       try_origin_value_heads finish parent later supported kind nonproof retained_guards).
     destruct (match p.(problem_left), p.(problem_right) with
       | tProj _ _ _ _ (tConstruct _ _ _ _), tProj _ _ _ _ (tConstruct _ _ _ _) => true
       | _, _ => false end) eqn:projection_pair.
     { destruct (view_head_step _ parent.(request_origin).(origin_right_typed))
         as [[u [step judgement]]|];
         [exact (right_step guards u step judgement)|exact (finish_heads guards)]. }
     destruct (bilateral_ordinary_head_step _ p.(problem_left_typed)) as [[u [step judgement]]|].
     { exact (left_step guards u step judgement). }
     destruct (bilateral_ordinary_head_step _ parent.(request_origin).(origin_right_typed)) as [[u [step judgement]]|].
     { exact (right_step guards u step judgement). }
     destruct (try_inspect_origin_left_guard guards parent (later guards) supported nonproof)
       as [[[u [step judgement]]|left_guards]|].
     * exact (left_step guards u step judgement).
     * destruct (try_inspect_origin_right_guard left_guards parent (later left_guards) supported nonproof)
         as [[[u [step judgement]]|both_guards]|].
       -- exact (right_step left_guards u step judgement).
       -- exact (finish_heads both_guards).
       -- exact (finish_heads left_guards).
     * destruct (try_inspect_origin_right_guard guards parent (later guards) supported nonproof)
         as [[[u [step judgement]]|right_guards]|].
       -- exact (right_step guards u step judgement).
       -- exact (finish_heads right_guards).
       -- exact (finish_heads guards).
 - destruct (Sort.is_sprop p.(problem_sort)) eqn:nonproof.
   { refine (Some (RetainedDecision (ConvSuccess _))).
     pose proof p.(problem_left_typed) as [ht]. pose proof p.(problem_right_typed) as [hu].
     pose proof p.(problem_type_sorted) as [hs]. apply sq. apply cumul_PI; try assumption.
     exists p.(problem_sort). exact (hs, box (sprop_relevance _ nonproof)). }
   destruct (try_origin_neutral_rejection guards parent nonproof) as [answer|];
     [exact (Some answer)|].
   destruct (neutral_heads_eqb p.(problem_left) p.(problem_right)) eqn:heads.
   + destruct (try_origin_neutral_application_optional parent kind supported (later guards))
       as [answer|]; [exact (Some answer)|].
     destruct (try_origin_case_optional guards parent supported (later guards)) as [answer|];
       [exact (Some answer)|].
     destruct (try_origin_projection_optional guards parent supported (later guards)) as [answer|];
       [exact (Some answer)|].
     destruct (try_origin_recursive_optional guards parent supported (later guards)) as [answer|];
       [exact (Some answer)|].
     exact (option_map (fun answer => RetainedDecision answer) (complete guards)).
   + refine (Some (RetainedHeadMismatch kind
       (shape_rejection_error p.(problem_left) p.(problem_right)) _)).
     intros [agreement]. pose proof (declarative_neutral_heads_agree agreement) as same.
     change (neutral_heads_eqb p.(problem_left) p.(problem_right) = true) in same.
     rewrite heads in same. discriminate same.
Defined.

Definition try_solve_origin_guards (finish : typed_view_attempt -> typed_view_attempt) :=
 @Fix _ origin_forest_lt (Acc_intro_generator 1000 origin_forest_well_founded)
   (fun p => origin_forest_supported p -> typed_view_attempt -> option (retained_view_result p.(origin_request)))
   (try_origin_guard_body finish).


(** Either source can provide the retained descent. A comparison left
    undecided in the first orientation is retried with the sources reversed;
    each run has its own certificate accessibility proof. *)
Definition try_retained_comparison_with_guards (guards : typed_view_attempt) : typed_view_attempt :=
  fun Γ t u A s ht hu hAs =>
    let p := {| problem_context := Γ; problem_left := t; problem_right := u;
      problem_type := A; problem_kind := CompareValue; problem_sort := s;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
    match try_solve_view_problem p (view_problem_value_supported p eq_refl) guards with
    | Some answer => Some (retained_value_decision p eq_refl answer)
    | None => option_map (swap_view_decision p)
        (option_map (retained_value_decision (swap_view_problem p) eq_refl)
          (try_solve_view_problem (swap_view_problem p)
            (view_problem_value_supported (swap_view_problem p) eq_refl) guards))
    end.

(** Try retained congruence first. When its one-sided requests cannot decide
    a guard, recurse on the paired original certificates on both sides. *)
Definition try_isconv_term_view_congruence : typed_view_attempt :=
  fun Γ t u A s ht hu hAs =>
    match try_retained_comparison_with_guards try_isconv_head Γ t u A s ht hu hAs with
    | Some answer => Some answer
    | None =>
      let p := {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      let request := origin_own_request p in
      option_map (retained_value_decision p eq_refl)
        (try_solve_origin_guards try_retained_comparison_with_guards request
          (origin_forest_supported_value request eq_refl) try_isconv_head)
    end.

Theorem try_isconv_term_view_congruence_correct {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) result :
  try_isconv_term_view_congruence Γ t u A s ht hu hAs = Some result ->
  (conversion_answer result = true <~> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof. intro computed. apply conversion_result_iff. Qed.

(** Compare reflexive inputs before inspecting their context, type or sort.
    Otherwise reduce heads using certified accessibility and compare their
    components through the retained-certificate order. *)
Definition isconv_term_view_using (complete : typed_view_comparator)
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - destruct (try_sort_conversion ht hu) as [answer|]; [exact answer|].
    exact (if match t, u with
      | tProd _ _ _ _ _, tProd _ _ _ _ _ => true
      | tApp _ _ _ _ _ _ _, tApp _ _ _ _ _ _ _ => true
      | _, _ => false end
      then isconv_view_origins_using complete Γ t u A s ht hu hAs
      else isconv_view_bilateral_using complete Γ t u A s ht hu hAs).
Defined.

Definition isconv_template_view_using (complete : typed_view_comparator)
    {Γ A v w} (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
    conversion_result (∥ translated_conversion left right ∥) :=
  isconv_term_view_using complete left.(translation_typing)
    right.(translation_typing) left.(translation_sorted).

Theorem isconv_term_view_using_iff complete {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view_using complete ht hu hAs) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. apply conversion_result_iff. Qed.

(** A corollary of the result type, like the one above: it holds whether or
    not the callback is ever reached, so it is not evidence that it is not. *)
Theorem isconv_term_view_using_answer_independent complete complete' {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view_using complete ht hu hAs) =
  conversion_answer (isconv_term_view_using complete' ht hu hAs).
Proof. apply conversion_result_answer_agrees. Qed.


End Views.

Arguments shallow_derivation {cf gc Σ Γ t u} _.
Arguments shallow_elementary {cf gc Σ Γ t u} _.
Arguments ViewReflexive {cf gc Σ Γ A t u} _.
Arguments ViewProof {cf gc Σ Γ A t u} _.
Arguments ViewProjLeft {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjRight {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewSort {cf gc Σ Γ A t u} _ _ _ _.
Arguments ViewEta {cf gc Σ Γ A t u} _ _ _ _ _ _.
Arguments ViewApp {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProd {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewLetIn {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewRecord {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _.
Arguments ViewInd {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewConstruct {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCase {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCaseFrame {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCaseFrameBody {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjection {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewConst {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _ _ _.
Arguments ViewFix {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _.
Arguments ViewCoFix {cf gc Σ Γ A t u} _ _ _ _ _ _ _ _.
Arguments ViewDeep {cf gc Σ Γ A t u}.
