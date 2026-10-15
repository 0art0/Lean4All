(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Conversion by a view and shallow reduction

    Reflexivity and SProp proof irrelevance conclude immediately. Otherwise
    the view exposes certified computational head steps on either side. The
    recursive driver reduces both heads using accessibility from deep
    normalization at every call. Applications, projections, products,
    argument walks, cases, recursive blocks and eta follow the retained-certificate
    order, even when reduction expands their syntax. Other views use the structural driver
    and its complete deep-comparison fallback. *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSize PCUICPosition PCUICReflect PCUICEquality
  PCUICCtxInst PCUICContextSubst PCUICGlobalEnv PCUICConversionBoundary
  PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICClosedTyp
  PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICOnFreeVars PCUICAlphaAdmissible.
From MetaRocq.PCUIC Require PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr
  PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalSound
  PCUICNormalInjectivity PCUICComputationalNormalSound PCUICComputationalNormalComparison
  PCUICDeepNormalDeterminism PCUICNormalComplete PCUICComputationalNormalCertification
  PCUICNormalComparisonEquivalence.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Export PCUICSafeConversion.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence PCUICConstructorComparison PCUICRecursiveEtaOrder.
From MetaRocq.SafeChecker Require Export PCUICCertifiedComparisonOrder.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From Stdlib Require Import Init.Wf Arith.Wf_nat Logic.Eqdep_dec.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Views.
Context {cf : checker_flags} {Σ : global_env_ext}.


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

(** The reducer's focus is a position in each surrounding frame.  Keeping
    this correspondence explicit lets the eventual comparison order use the
    same positions for reduction under a spine and for congruence descent. *)
Definition shallow_frame_choice (frame : shallow_frame) : choice :=
  match frame with
  | ShallowApp _ _ _ _ _ _ => app_l
  | ShallowProj _ _ _ _ => proj_c
  | ShallowCase _ _ _ => case_c
  end.

Fixpoint plug_frames (frames : list shallow_frame) (t : term) : term :=
  match frames with
  | [] => t
  | frame :: rest => plug_frames rest (plug_frame frame t)
  end.

Fixpoint shallow_frames_position (frames : list shallow_frame) : position :=
  match frames with
  | [] => []
  | frame :: rest => shallow_frames_position rest ++ [shallow_frame_choice frame]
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

(** Keep the frame stack while several direct head redexes are contracted at
    the same focus.  The fuel counts contractions, not searches down the
    spine.  If a contraction exposes a redex in a surrounding frame, the
    caller can start another search on the resulting term. *)
Fixpoint shallow_direct_steps_at (fuel : nat) Γ (frames : list shallow_frame)
    (t : term) :
    option ({ u : term & whred Σ Γ (plug_frames frames t) u }) :=
  match fuel with
  | 0 => None
  | S fuel =>
      match direct_head_step Γ t with
      | None => None
      | Some (existT t' step) =>
          match lift_frames_step Γ frames step with
          | None => None
          | Some lifted =>
              match (match t' with
                     | tLetIn _ _ _ _ _ _ => shallow_direct_steps_at fuel Γ frames t'
                     | tApp _ _ _ _ _ (tLambda _ _ _ _ _ _) _ =>
                         shallow_direct_steps_at fuel Γ frames t'
                     | _ => None
                     end) with
              | Some (existT u rest) =>
                  Some (existT _ u
                    (dn_red_step Σ Γ _ _ _ lifted.(shallow_derivation) rest))
              | None => Some (existT _ (plug_frames frames t')
                  (dn_red_step Σ Γ _ _ _ lifted.(shallow_derivation)
                    (dn_red_refl Σ Γ _)))
              end
          end
      end
  end.

Fixpoint shallow_head_steps_at (fuel : nat) Γ (frames : list shallow_frame)
    (t : term) {struct t} :
    option ({ u : term & whred Σ Γ (plug_frames frames t) u }) :=
  match shallow_direct_steps_at fuel Γ frames t with
  | Some result => Some result
  | None =>
      match t as t0 return
          option ({ u : term & whred Σ Γ (plug_frames frames t0) u }) with
      | tApp na sA sB A B f a =>
          shallow_head_steps_at fuel Γ (ShallowApp na sA sB A B a :: frames) f
      | tProj p inst pars s c =>
          shallow_head_steps_at fuel Γ (ShallowProj p inst pars s :: frames) c
      | tCase ci p c brs =>
          shallow_head_steps_at fuel Γ (ShallowCase ci p brs :: frames) c
      | _ => None
      end
  end.

Definition shallow_head_steps fuel Γ (t : term) :
    option ({ u : term & whred Σ Γ t u }) :=
  shallow_head_steps_at fuel Γ [] t.

Inductive conversion_view (Γ : context) (A t u : term) : Type :=
| ViewReflexive : t = u -> conversion_view Γ A t u
| ViewProof : ∥ is_irrelevant typing Σ Γ A ∥ -> conversion_view Γ A t u
| ViewReduceLeft : forall t', whred Σ Γ t t' -> conversion_view Γ A t u
| ViewReduceRight : forall u', whred Σ Γ u u' -> conversion_view Γ A t u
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
    ind_telescope md id inst' = ind_telescope md id inst ->
    conversion_view Γ A t u
(** Two saturated constructor nodes of the same constructor, walked along its
    own telescope: the block's parameters and the constructor's arguments. *)
| ViewConstruct : forall ind k inst args ind' k' inst' args' md id cd,
    t = tConstruct ind k inst args -> u = tConstruct ind' k' inst' args' ->
    ind' = ind -> k' = k ->
    declared_constructor Σ (ind, k) md id cd ->
    cmp_universe_instance (compare_universe Σ Conv) inst inst' ->
    cstr_telescope ind md cd inst' = cstr_telescope ind md cd inst ->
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
    ci' = ci -> p'.(puinst) = p.(puinst) -> p'.(psort) = p.(psort) ->
    brs' = brs ->
    declared_inductive Σ ci.(ci_ind) md id ->
    conversion_view Γ A t u
(** The same, with the branch BODIES walked as well. That needs the two branch
    types related, which the parameters' difference leaves only convertible;
    the relation holds, and what proves it is the INJECTIVITY this view already
    assumes, read at the two constructor nodes' own conclusions. *)
| ViewCaseFrameBody : forall ci p c brs ci' p' c' brs' md id,
    t = tCase ci p c brs -> u = tCase ci' p' c' brs' ->
    ci' = ci -> p'.(puinst) = p.(puinst) -> p'.(psort) = p.(psort) ->
    map bcontext brs' = map bcontext brs ->
    declared_inductive Σ ci.(ci_ind) md id ->
    conversion_view Γ A t u
(** Two projection nodes of the same field: the stored PARAMETERS are walked
    along the declared parameter context and the scrutinees are compared. *)
| ViewProjection : forall p inst pars ps c p' inst' pars' ps' c' md id cd pd,
    t = tProj p inst pars ps c -> u = tProj p' inst' pars' ps' c' ->
    p' = p -> inst' = inst ->
    declared_projection Σ p md id cd pd ->
    compare_sort Σ Conv ps ps' -> wf_sort Σ ps' ->
    conversion_view Γ A t u
(** Two occurrences of one constant at instances that agree modulo the
    constraints. Syntactically equal instances make the two terms equal, which
    reflexivity settles, so this is the only congruence whose instance
    comparison is the semantic one. *)
| ViewConst : forall c inst c' inst' decl,
    t = tConst c inst -> u = tConst c' inst' ->
    c' = c ->
    declared_constant Σ c decl ->
    cmp_universe_instance (compare_universe Σ Conv) inst inst' ->
    conversion_view Γ A t u
(** Two blocks of definitions that agree on everything but their BODIES: the
    pair a checker meets when one body has taken a step the other has not.
    Then the block's context is the same on both sides and only the bodies are
    compared. *)
| ViewFix : forall mfix idx mfix' idx',
    t = tFix mfix idx -> u = tFix mfix' idx' ->
    idx' = idx -> map def_frame mfix' = map def_frame mfix ->
    conversion_view Γ A t u
| ViewCoFix : forall mfix idx mfix' idx',
    t = tCoFix mfix idx -> u = tCoFix mfix' idx' ->
    idx' = idx -> map def_frame mfix' = map def_frame mfix ->
    conversion_view Γ A t u
| ViewDeep : conversion_view Γ A t u.
Arguments ViewReflexive {Γ A t u} _.
Arguments ViewProof {Γ A t u} _.
Arguments ViewReduceLeft {Γ A t u} _ _.
Arguments ViewReduceRight {Γ A t u} _ _.
Arguments ViewProjLeft {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjRight {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewSort {Γ A t u} _ _ _ _.
Arguments ViewEta {Γ A t u} _ _ _ _ _ _.
Arguments ViewApp {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProd {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewLetIn {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewRecord {Γ A t u} _ _ _ _ _ _ _ _ _.
Arguments ViewInd {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewConstruct {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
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

(** Prefer literal instance equality: it proves both conditions without
    normalizing the instance or comparing the telescope. *)
Definition instance_telescope_agree (telescope : Instance.t -> context)
    (inst inst' : Instance.t) :
    option (cmp_universe_instance (compare_universe Σ Conv) inst inst'
      × telescope inst' = telescope inst).
Proof.
  destruct (eq_dec inst' inst) as [same|different].
  - exact (Some (instance_comparison_refl same,
      f_equal telescope same)).
  - destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
      eqn:instances; [|exact None].
    destruct (eqb (telescope inst') (telescope inst)) eqn:telescopes;
      [|exact None].
    apply normal_instance_eqb_spec in instances.
    apply eqb_eq in telescopes.
    exact (Some (instances, telescopes)).
Defined.

(** Two inductive nodes descend if they name the same declared block, their
    instances agree modulo the ambient constraints, and the instantiated
    argument telescopes are syntactically equal. *)
Definition congruence_ind Γ A ind inst args ind' inst' args' :
    conversion_view Γ A (tInd ind inst args) (tInd ind' inst' args').
Proof.
  destruct (eq_dec ind' ind) as [family|]; [|exact ViewDeep].
  destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact ViewDeep].
  destruct (instance_telescope_agree (ind_telescope md id) inst inst')
    as [[instances telescopes]|]; [|exact ViewDeep].
  refine (ViewInd ind inst args ind' inst' args' md id eq_refl eq_refl family _
    instances telescopes).
  apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

(** Constructor congruence has the same instance and telescope checks. *)
Definition congruence_construct Γ A ind k inst args ind' k' inst' args' :
    conversion_view Γ A
      (tConstruct ind k inst args) (tConstruct ind' k' inst' args').
Proof.
  destruct (eq_dec ind' ind) as [family|]; [|exact ViewDeep].
  destruct (eq_dec k' k) as [index|]; [|exact ViewDeep].
  destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact ViewDeep].
  destruct (nth_error id.(ind_ctors) k) as [cd|] eqn:ctor; [|exact ViewDeep].
  destruct (instance_telescope_agree (cstr_telescope ind md cd) inst inst')
    as [[instances telescopes]|]; [|exact ViewDeep].
  refine (ViewConstruct ind k inst args ind' k' inst' args' md id cd
    eq_refl eq_refl family index _ instances telescopes).
  - split; [|exact ctor].
    apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

(** The predicate is compared only by its FRAME and the branches only by their
    CONTEXTS, so the returns and the bodies may differ and the walk compares
    them. Both comparisons use the BOOLEAN equality: a predicate's frame and a
    branch context each carry a context, whose [eq_dec] is derived through an
    opaque reflection proof and does not reduce. *)
Definition congruence_case Γ A ci p c brs ci' p' c' brs' :
    conversion_view Γ A (tCase ci p c brs) (tCase ci' p' c' brs').
Proof.
  destruct (eqb ci' ci) eqn:einfo; [|exact ViewDeep].
  destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup;
    [|exact ViewDeep].
  assert (declared : declared_inductive Σ ci.(ci_ind) md id).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  destruct (eqb (pred_frame p') (pred_frame p)) eqn:eframe.
  - destruct (eqb (map bcontext brs') (map bcontext brs)) eqn:ebranches;
      [|exact ViewDeep].
    exact (ViewCase ci p c brs ci' p' c' brs' md id eq_refl eq_refl
      (eqb_eq _ _ einfo) (eqb_eq _ _ eframe) (eqb_eq _ _ ebranches) declared).
  - (* the frames differ: the parameters are walked instead, which moves the
       predicate's context, so the branches have to be the same list *)
    destruct (eqb p'.(puinst) p.(puinst)) eqn:einst; [|exact ViewDeep].
    destruct (eqb p'.(psort) p.(psort)) eqn:esorts; [|exact ViewDeep].
    destruct (eqb brs' brs) eqn:ebrs.
    + exact (ViewCaseFrame ci p c brs ci' p' c' brs' md id eq_refl eq_refl
        (eqb_eq _ _ einfo) (eqb_eq _ _ einst) (eqb_eq _ _ esorts)
        (eqb_eq _ _ ebrs) declared).
    + (* the bodies differ too: they can be walked when the return reads
         nothing of the predicate's context *)
      destruct (eqb (map bcontext brs') (map bcontext brs)) eqn:ebranches;
        [|exact ViewDeep].
      exact (ViewCaseFrameBody ci p c brs ci' p' c' brs' md id eq_refl eq_refl
        (eqb_eq _ _ einfo) (eqb_eq _ _ einst) (eqb_eq _ _ esorts)
        (eqb_eq _ _ ebranches) declared).
Defined.

Definition congruence_proj Γ A p inst pars ps c p' inst' pars' ps' c' :
    conversion_view Γ A (tProj p inst pars ps c) (tProj p' inst' pars' ps' c').
Proof.
  destruct (eqb p' p) eqn:family; [|exact ViewDeep].
  destruct (eq_dec inst' inst) as [einst|]; [|exact ViewDeep].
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
  destruct (eqb (map def_frame mfix') (map def_frame mfix)) eqn:frames;
    [|exact ViewDeep].
  exact (ViewFix mfix idx mfix' idx' eq_refl eq_refl eidx (eqb_eq _ _ frames)).
Defined.

Definition congruence_cofix Γ A mfix idx mfix' idx' :
    conversion_view Γ A (tCoFix mfix idx) (tCoFix mfix' idx').
Proof.
  destruct (eq_dec idx' idx) as [eidx|]; [|exact ViewDeep].
  destruct (eqb (map def_frame mfix') (map def_frame mfix)) eqn:frames;
    [|exact ViewDeep].
  exact (ViewCoFix mfix idx mfix' idx' eq_refl eq_refl eidx
    (eqb_eq _ _ frames)).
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

(** Head steps first, as a kernel does: congruence is for terms that are
    stuck, and a redex is cheaper to reduce than to decompose. *)
Definition reduction_steps_view Γ A t u : conversion_view Γ A t u :=
  match shallow_head_steps 8 Γ t with
  | Some (existT t' h) => ViewReduceLeft t' h
  | None => match shallow_head_steps 8 Γ u with
    | Some (existT u' h) => ViewReduceRight u' h
    | None => iota_view Γ A t u end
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
    [exact (reduction_steps_view Γ A _ _)|].
  destruct (eqb na'.(binder_relevance) na.(binder_relevance)) eqn:erel;
    [|exact (reduction_steps_view Γ A _ _)].
  destruct (eqb sB' sB) eqn:esort;
    [|exact (reduction_steps_view Γ A _ _)].
  destruct (eqb x' x) eqn:ebody;
    [|exact (reduction_steps_view Γ A _ _)].
  destruct (eqb T' T) eqn:ecodom;
    [|exact (reduction_steps_view Γ A _ _)].
  exact (ViewLetIn na sB b B x T na' sB' b' B' x' T' eq_refl eq_refl
    (eq_sym (eqb_eq _ _ erel)) (eqb_eq _ _ esort) (eqb_eq _ _ ebody)
    (eqb_eq _ _ ecodom)).
Defined.

Definition reduction_view Γ A t u : conversion_view Γ A t u :=
  match t as t0, u as u0 return conversion_view Γ A t0 u0 with
  | tLetIn na sB b B x T, tLetIn na' sB' b' B' x' T' =>
      congruence_letin Γ A na sB b B x T na' sB' b' B' x' T'
  | t0, u0 => reduction_steps_view Γ A t0 u0
  end.

(** Equality is checked before inspecting the type or looking for reductions.
    Equality of the Template views alone does not justify this branch. *)
Definition conversion_viewc {Γ A s}
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) (t u : term) : conversion_view Γ A t u.
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ViewReflexive same).
  - destruct s.
    + apply ViewProof. sq. exists sSProp. exact (hAs, eq_refl).
    + exact (reduction_view Γ A t u).
    + exact (reduction_view Γ A t u).
Defined.

Definition reflexivity_conversion {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (same : t = u) :
    ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. subst u. sq. now apply cumul_Refl. Defined.

Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥).

(** The step itself stays computational: it is built from syntax and costs no
    assumption.  What it JUSTIFIES is a proposition, which is where the
    injectivity assumption is used and therefore erased. *)
Definition shallow_step_sound {Γ t u A} (h : shallow_step Γ t u)
    (ht : ∥ typing Σ Γ t A ∥) :
    ∥ typing Σ Γ u A * cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  sq.
  pose proof (ComputationalSoundness.normal_derivation_elementary_reduction_sound
    wfΣ hInj _ h.(shallow_derivation) h.(shallow_elementary) A ht) as hc.
  exact ((cumul_typing wfΣ _ _ _ _ _ hc).2, hc).
Defined.

(** This reducer consumes accessibility derived from certified deep
    normalization. Its execution follows only the shallow step search; the
    accessibility proof and the certified conversion premises are erased. *)
Definition typed_head_step_rel Γ A (x y : term) : Prop :=
  inhabited (C.whred1 Σ Γ y x) /\ inhabited (typing Σ Γ x A).

Fixpoint shallow_head_closure_certified {Γ t A}
    (typed : ∥ typing Σ Γ t A ∥)
    (accessible : Acc (typed_head_step_rel Γ A) t)
    {struct accessible} :
    { u : term & whred Σ Γ t u * ∥ typing Σ Γ u A ∥ *
      (shallow_head_step Γ u = None) }.
Proof.
  destruct accessible as [later].
  destruct (shallow_head_step Γ t) as [[u step]|] eqn:computed.
  - pose (next_typed := map_squash fst (shallow_step_sound step typed)).
    assert (certified : typed_head_step_rel Γ A u t).
    { split.
      - sq. constructor. exact
        (ComputationalCertification.computational_derivation_certification
          wfΣ hInj step.(shallow_derivation) A typed).
      - destruct next_typed as [next]. constructor. exact next. }
    destruct (@shallow_head_closure_certified Γ u A next_typed (later u certified))
      as [v [[red typed_v] stopped]].
    exists v. split; [split|]; [|exact typed_v|exact stopped].
    exact (dn_red_step Σ Γ t u v step.(shallow_derivation) red).
  - exists t. split; [split|]; [apply dn_red_refl|exact typed|exact computed].
Defined.

Definition shallow_steps_sound {Γ t u A} (h : whred Σ Γ t u)
    (ht : ∥ typing Σ Γ t A ∥) :
    ∥ typing Σ Γ u A * cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  sq. exact (ComputationalComparison.comp_whred_comparison_sound wfΣ hInj h ht).
Defined.

(** Sorts compare directly under the universe constraints at the canonical
    right-hand type. A type transported by conversion uses the fallback. *)
Definition sort_conversion {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥)
    (canonical : A = tSort (Sort.super sr))
    (equal : normal_sort_eqb Σ sl sr = true) :
    ∥ cumulSpec0 typing Σ Γ Conv (tSort sl) (tSort sr) A ∥.
Proof.
  subst A. sq. apply cumul_Sort.
  - exact (typing_wf_local ht).
  - exact (typing_sort_wf wfΣ ht).
  - exact (typing_sort_wf wfΣ hu).
  - apply normal_sort_eqb_spec in equal. exact equal.
Defined.

Definition check_sort_conversion {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥) :
    option (∥ cumulSpec0 typing Σ Γ Conv (tSort sl) (tSort sr) A ∥).
Proof.
  destruct (eq_dec A (tSort (Sort.super sr))) as [canonical|other]; [|exact None].
  destruct (normal_sort_eqb Σ sl sr) eqn:equal; [|exact None].
  exact (Some (sort_conversion ht hu canonical equal)).
Defined.

Context (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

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
    option (conversion_result (∥ cumul_ctx_inst (typed_cumul (Σ := Σ))
      Γ args args' (subst_telescope s 0 tel) ∥)).
Proof.
  destruct tel as [|decl tel].
  - exact (Some (ConvSuccess (cumul_ctx_inst_done hleft hright))).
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
            args (subst_telescope s 1 tel) coveredc))) as [[rest|e no]|];
        [| refine (Some (ConvError e _)); intro converted; apply no;
           exact (cumul_ctx_inst_prefix_unmove
             (cumul_ctx_inst_def_rest (cumul_ctx_inst_cons_unmove converted)))
         |exact None].
      refine (Some (ConvSuccess (cumul_ctx_inst_cons_move _))).
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_def _ _ na sd (subst s 0 body) (subst s 0 T)
        _ _ _ r)).
    + destruct args as [|a args]; [exact None|].
      destruct args' as [|a' args']; [exact None|].
      pose proof (hT := prefix_head_sorted hwf).
      pose proof (ha := ctx_inst_ass_head hleftc).
      destruct (compare na a a' (subst s 0 T) sd args
        (subst_telescope s 1 tel) coveredc ha
        (prefix_right_head wfΣ hsub hT (ctx_inst_ass_head hrightc))
        (prefix_left_sorting wfΣ hsub hT)) as [conv|e no];
        [| refine (Some (ConvError e _)); intro converted; apply no;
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
            (subst_telescope s 1 tel) coveredc))) as [[rest|e no]|];
        [| refine (Some (ConvError e _)); intro converted; apply no;
           exact (cumul_ctx_inst_prefix_unmove
             (cumul_ctx_inst_ass_rest (cumul_ctx_inst_cons_unmove converted)))
         |exact None].
      refine (Some (ConvSuccess (cumul_ctx_inst_cons_move _))).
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
    option (conversion_result (∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥)).
Proof.
  refine (option_map (fun result =>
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
    option (conversion_result (∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥)) :=
  isconv_supported_telescope_result unrestricted_telescope_support
    (fun _ a b B sB _ _ _ ha hb hBs => compare a b B sB ha hb hBs)
    tel args args' hwf hleft hright I.

End PrefixWalk.

(** ** The definitions of a block, compared pairwise

    The two blocks agree on their FRAMES, the recursive argument, the sort and
    the name's relevance, and their declared TYPES and bodies are compared.
    The walk is a plain lockstep recursion on the left list with no measure
    beyond it: nothing is substituted. The frames are carried as an EQUALITY
    of the two blocks' frame lists rather than as a pairwise relation, because
    the proof of a decided equality does not compute and so must never be
    matched on; each step projects the head's and the tail's equations out of
    it.

    It runs in two passes, since a body is checked under the block's own
    types, lifted: the TYPES first, whose comparisons the two blocks'
    contexts' relation is built from, and the bodies after. *)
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
      × d.(rarg) = d'.(rarg)
      × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds ds'.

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
    (frames : map def_frame ds' = map def_frame ds)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    {struct ds} :
    option (∥ definition_type_relation Γ ds ds' ∥
    + (conversion_error * (∥ All2 (fun d d' =>
        cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
        ds ds' ∥ -> False))).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (Some (inl (sq All2_nil))).
  - exact None.
  - exact None.
  - pose proof (ehead := f_equal
      (fun l => match l with [] => def_frame d' | x :: _ => x end) frames).
    pose proof (etail := f_equal
      (fun l => match l with [] => @nil _ | _ :: r => r end) frames).
    cbn in ehead, etail.
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (htype' := def_type_typing (head_squash htypes').1).
    destruct (compare d d' ds covered htype (def_type_moved ehead htype')
      (def_sort_typing wfΣ htype))
      as [conv|e no];
      [|exact (Some (inr (e, fun block => no (all2_head_squash block).1)))].
    destruct (isconv_def_types_result support compare ds ds'
      (support.(definitions_tail) d ds covered) etail (head_squash htypes).2
      (head_squash htypes').2) as [[rest|[etail' no]]|];
      [|exact (Some (inr (etail', fun block => no (all2_head_squash block).2)))
       |exact None].
    refine (Some (inl _)).
    destruct (def_type_relation ehead conv htype') as [c].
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
    (frames : map def_frame ds' = map def_frame ds)
    (relation : ∥ definition_type_relation Γ ds ds' ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix) Γ) ds ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix') Γ) ds' ∥)
    {struct ds} :
    option (∥ definition_body_relation Γ mfix ds ds' ∥
    + (conversion_error * (∥ All2 (fun d d' =>
        cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv d.(dbody) d'.(dbody)
          (lift0 #|fix_context mfix| d.(dtype))) ds ds' ∥ -> False))).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (Some (inl (sq All2_nil))).
  - exact None.
  - exact None.
  - pose proof (ehead := f_equal
      (fun l => match l with [] => def_frame d' | x :: _ => x end) frames).
    pose proof (etail := f_equal
      (fun l => match l with [] => @nil _ | _ :: r => r end) frames).
    cbn in ehead, etail.
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (hbody := def_body_typing (head_squash hbodies).1).
    pose proof (types := map_squash (fun x => x.1)
      (all2_head_squash relation).1).
    destruct (compare d d' ds covered hbody
      (def_body_moved wfΣ ehead ccfix hwfix elen htype hbody types
        (def_body_typing (head_squash hbodies').1))
      (def_lifted_sorting wfΣ hbody htype)) as [conv|e no];
      [|exact (Some (inr (e, fun block => no (all2_head_squash block).1)))].
    destruct (isconv_def_bodies_result support compare ds ds'
      (support.(definitions_tail) d ds covered) etail
      (all2_head_squash relation).2 (head_squash htypes).2
      (head_squash hbodies).2 (head_squash hbodies').2) as [[rest|[etail' no]]|];
      [|exact (Some (inr (etail', fun block => no (all2_head_squash block).2)))
       |exact None].
    refine (Some (inl _)).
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
    (frames : map def_frame mfix' = map def_frame mfix)
    (hwfix : ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ∥) :
    option ((∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_sort Σ Conv) Γ mfix mfix' ∥) +
    (conversion_error * (∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
      (compare_sort Σ Conv) Γ mfix mfix' ∥ -> False))).
Proof.
  destruct (isconv_def_types_result Γ support compare_types mfix mfix' covered frames htypes htypes')
    as [[relation|[e no]]|].
  2: exact (Some (inr (e, fun block => no (map_squash
       (fun r => All2_impl r (fun d d' c => c.1)) block)))).
  2: exact None.
  destruct (isconv_def_bodies_result Γ mfix mfix'
    (fix_contexts_conv wfΣ hwfix relation) hwfix (frames_fix_context_length frames)
    support compare_bodies mfix mfix' covered frames relation htypes hbodies hbodies')
    as [[defs|[e no]]|].
  - exact (Some (inl defs)).
  - exact (Some (inr (e, fun block => no (map_squash
      (fun r => All2_impl r (fun d d' c => c.2.1)) block)))).
  - exact None.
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

Fixpoint isconv_branches (compare : branch_comparator) (n : nat)
    (ctors : list constructor_body) (brs brs' : list (branch term))
    (econtexts : map bcontext brs' = map bcontext brs)
    (hleft : ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
        left_motive) n ctors brs ∥)
    (hright : ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
        right_motive) n ctors brs' ∥)
    {struct brs} :
    option (conversion_result (∥ ∑ typs, All3 (cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥)).
Proof.
  destruct brs as [|br brs]; destruct brs' as [|br' brs'].
  - exact (Some (ConvSuccess (sq (existT _ [] All3_nil)))).
  - exact None.
  - exact None.
  - destruct ctors as [|cdecl ctors]; [exact None|].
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
    destruct (compare _ br.(bbody) br'.(bbody)
      (case_branch_type ci.(ci_ind) md id p br left_motive n cdecl).2 p.(psort)
      hbody
      (branch_body_moved_frame wfΣ eframe ehead hdecl cache hL hR returns
        hcontext (branch_context_wf hjudge) hsort
        (branch_body_typing (all2i_head_squash hright).1).1)
      hsort) as [bodies|e no].
    2: { refine (Some (ConvError e _)). intro converted.
      destruct (branch_comparisons_cons_inverse converted).1 as [[ty head]].
      exact (no (branch_body_conversion_inverse wfΣ hjudge (sq head))). }
    destruct (isconv_branches compare (S n) ctors brs brs' etail
      (all2i_head_squash hleft).2 (all2i_head_squash hright).2) as [[rest|e no]|];
      [|exact (Some (ConvError e (fun converted =>
          no (branch_comparisons_cons_inverse converted).2)))|exact None].
    refine (Some (ConvSuccess _)).
    destruct (branch_comparison wfΣ ehead bodies hcontext) as [c].
    destruct rest as [[typs r]].
    exact (sq (existT _ (_ :: typs) (All3_cons c r))).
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
  (einst : p'.(puinst) = p.(puinst)) (esorts : p'.(psort) = p.(psort))
  (ht : ∥ typing Σ Γ (tCase ci p c brs0) A ∥)
  (hu : ∥ typing Σ Γ (tCase ci p' c' brs0') A ∥)
  (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))) ∥)
  (returns : ∥ cumulSpec0 typing Σ
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
      p.(preturn) p'.(preturn) (tSort p.(psort)) ∥).

Fixpoint isconv_branches_params (compare : branch_comparator Γ) (n : nat)
    (ctors : list constructor_body) (brs brs' : list (branch term))
    (econtexts : map bcontext brs' = map bcontext brs)
    (hleft : ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p))
        n ctors brs ∥)
    (hright : ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p'))
        n ctors brs' ∥)
    {struct brs} :
    option (conversion_result (∥ ∑ typs, All3 (cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥)).
Proof.
  destruct brs as [|br brs]; destruct brs' as [|br' brs'].
  - exact (Some (ConvSuccess (sq (existT _ [] All3_nil)))).
  - exact None.
  - exact None.
  - destruct ctors as [|cdecl ctors]; [exact None|].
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
    destruct (compare _ br.(bbody) br'.(bbody)
      (case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) n cdecl).2
      p.(psort) hbody
      (branch_body_moved_dep wfΣ hInj einst esorts hdecl ht hu indices returns
        hjudge (all2i_head_squash hright).1
        (branch_body_typing (all2i_head_squash hright).1).1)
      hsort) as [bodies|e no].
    2: { refine (Some (ConvError e _)). intro converted.
      destruct (branch_comparisons_cons_inverse converted).1 as [[ty head]].
      exact (no (branch_body_conversion_inverse wfΣ hjudge (sq head))). }
    destruct (isconv_branches_params compare (S n) ctors brs brs' etail
      (all2i_head_squash hleft).2 (all2i_head_squash hright).2) as [[rest|e no]|];
      [|exact (Some (ConvError e (fun converted =>
          no (branch_comparisons_cons_inverse converted).2)))|exact None].
    refine (Some (ConvSuccess _)).
    destruct (branch_comparison wfΣ ehead bodies hcontext) as [cmp].
    destruct rest as [[typs r]].
    exact (sq (existT _ (_ :: typs) (All3_cons cmp r))).
Defined.
End CaseBranchesParams.

Definition typed_view_comparator : Type :=
  forall Γ t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
    ∥ typing Σ Γ A (tSort s) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).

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
  pose (qD := {| problem_context := Γ; problem_left := dom; problem_right := dom';
    problem_type := tSort sa; problem_sort := Sort.super sa; problem_kind := CompareValue;
    problem_left_typed := app_domain wfΣ hl;
    problem_right_typed := app_right_domain wfΣ hr sortsA wsA;
    problem_type_sorted := sort_of_sort_typing (typing_context hl) wsA |}).
  destruct (compare qD ltac:(right; left; reflexivity)) as [domains|e no]; [|exact (domain_failure e no)].
  pose (qC := {| problem_context := Γ ,, vass na sa dom;
    problem_left := cod; problem_right := cod';
    problem_type := tSort sb; problem_sort := Sort.super sb; problem_kind := CompareValue;
    problem_left_typed := app_codomain wfΣ hl;
    problem_right_typed := app_right_codomain wfΣ hr (app_binder wfΣ hl) annots
      sortsA sortsB wsB domains;
    problem_type_sorted := sort_of_sort_typing (typing_context (app_codomain wfΣ hl)) wsB |}).
  destruct (compare qC ltac:(right; right; left; reflexivity)) as [codomains|e no]; [|exact (codomain_failure e no)].
  pose (qH := {| problem_context := Γ; problem_left := f; problem_right := f';
    problem_type := tProd na sa sb dom cod;
    problem_sort := Sort.sort_of_product sa sb; problem_kind := CompareNeutral;
    problem_left_typed := app_head wfΣ hl;
    problem_right_typed := app_right_head wfΣ hr (app_binder wfΣ hl) (app_codomain wfΣ hl)
      annots sortsA wsA' sortsB wsB' domains codomains;
    problem_type_sorted := app_product_sorting wfΣ hl |}).
  destruct (compare qH ltac:(left; reflexivity)) as [heads|e no]; [|exact (head_failure e no)].
  pose (qA := {| problem_context := Γ; problem_left := a; problem_right := a';
    problem_type := dom; problem_sort := sa; problem_kind := CompareValue;
    problem_left_typed := app_argument wfΣ hl;
    problem_right_typed := app_right_argument wfΣ hr (app_domain wfΣ hl) domains;
    problem_type_sorted := app_domain wfΣ hl |}).
  destruct (compare qA ltac:(right; right; right; reflexivity)) as [arguments|e no];
    [|exact (argument_failure e no)].
  exact (ConvSuccess (app_conversion wfΣ hl annots sortsA wsA' sortsB wsB'
    domains codomains heads arguments)).
Defined.

Definition product_request_component Γ na sa sb dom cod (q : view_problem) : Prop :=
  (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
    (CompareValue, Γ, dom, tSort sa) \/
  (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
    (CompareValue, Γ ,, vass na sa dom, cod, tSort sb).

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
  pose (qD := {| problem_context := Γ; problem_left := dom; problem_right := dom';
    problem_type := tSort sa; problem_sort := Sort.super sa; problem_kind := CompareValue;
    problem_left_typed := prod_domain wfΣ hl;
    problem_right_typed := prod_right_domain wfΣ hr sortsA wsA;
    problem_type_sorted := sort_of_sort_typing (typing_context hl) wsA |}).
  destruct (compare qD ltac:(left; reflexivity)) as [domains|e no].
  2: { refine (ConvError (original_error (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') e) _).
       intro converted. exact (no (fst (prod_components_conversion_inverse wfΣ hInj hl hr converted))). }
  pose (qC := {| problem_context := Γ ,, vass na sa dom;
    problem_left := cod; problem_right := cod';
    problem_type := tSort sb; problem_sort := Sort.super sb; problem_kind := CompareValue;
    problem_left_typed := prod_codomain wfΣ hl;
    problem_right_typed := prod_right_codomain wfΣ hr (prod_binder wfΣ hl)
      annots sortsA sortsB wsB domains;
    problem_type_sorted := sort_of_sort_typing (typing_context (prod_codomain wfΣ hl)) wsB |}).
  destruct (compare qC ltac:(right; reflexivity)) as [codomains|e no].
  2: { refine (ConvError (original_error (tProd na sa sb dom cod) (tProd na' sa' sb' dom' cod') e) _).
       intro converted. exact (no (snd (prod_components_conversion_inverse wfΣ hInj hl hr converted))). }
  exact (ConvSuccess (prod_conversion wfΣ hl annots sortsA wsA' sortsB wsB' domains codomains)).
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
      destruct t.
      all: tryif lazymatch goal with
        | |- computational_head_step_result _ (tApp _ _ _ _ _ _ _) => idtac
        | |- computational_head_step_result _ (tProj _ _ _ _ _) => idtac
        | |- computational_head_step_result _ (tCase _ _ _ _) => idtac
        | _ => fail end then idtac else exact None.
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
  - sq. exact (ComputationalCertification.computational_derivation_certification wfΣ hInj step A typed).
  - destruct wfΣ as [w], hInj as [inj], typed as [typed]. apply sq.
    exact (ComputationalCertification.computation_step_sound w inj step typed).
Defined.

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

Fixpoint compare_head_pair (head_step : typed_head_stepper) (right_first : bool) Γ source A s
    (compare : forall t u, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
      ∥ C.whred Σ Γ source t ∥ ->
      conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥))
    {t u} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥)
    (trace : ∥ C.whred Σ Γ source t ∥)
    (accessible : Acc (view_head_pair_rel Γ A) (t, u)) {struct accessible} :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct accessible as [later].
  destruct (eq_dec t u) as [same|different].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - destruct (if right_first then projection_pair_right_step t u hu else None) as [[u' [step judgement]]|].
    + pose (hu' := map_squash fst judgement).
      assert (lower : view_head_pair_rel Γ A (t, u') (t, u)).
      { right. split; [reflexivity|].
        split; [destruct step as [h]|destruct hu' as [h]];
          constructor; exact h. }
      destruct (@compare_head_pair head_step right_first Γ source A s compare t u' ht hu' hAs trace
        (later (t, u') lower)) as [yes|e no].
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
        destruct (@compare_head_pair head_step right_first Γ source A s compare t' u ht' hu hAs trace'
          (later (t', u) lower)) as [yes|e no].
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
          destruct (@compare_head_pair head_step right_first Γ source A s compare t u' ht hu' hAs trace
            (later (t, u') lower)) as [yes|e no].
          ++ apply ConvSuccess. sq.
             eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
               |exact yes|]. now apply cumul_Sym.
          ++ refine (ConvError (original_error t u e) _).
             intro converted. apply no. sq.
             eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
               |exact converted|exact judgement.2].
        -- exact (compare t u ht hu trace).
Defined.

Definition isconv_with_heads (compare : typed_view_comparator)
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - destruct (Sort.is_sprop s) eqn:proof_sort.
    + apply ConvSuccess. sq. apply cumul_PI; try assumption.
      exists s. split; [exact hAs|].
      destruct s; cbn in proof_sort |- *; try discriminate; reflexivity.
    + exact (@compare_head_pair ordinary_head_step false Γ t A s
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
    (certificate : @comparison_certificate cf Σ) : Prop :=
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
  destruct (@C.deep_type_normalization_in cf Σ hNorm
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
    destruct (C.isFixApp t1) eqn:nonfix; [exact None|].
    refine (Some _). sq. exact (dn_whne_app Σ Γ a s s0 t t0 t1 t2 head nonfix).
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
    wfΣ hInj head A typed).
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
  sq. exact (ComputationalCertification.computational_derivation_certification wfΣ hInj head A typed).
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
  pose proof (PCUICNormalComplete.red_from_value_former Γ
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
  PCUICNormalComplete.value_former A = true -> ∥ C.whnf Σ Γ A ∥.
Proof.
  destruct A; intro value; try discriminate value; apply sq.
  all: try exact (C.dn_whnf_sort Σ Γ _).
  all: try exact (C.dn_whnf_prod Σ Γ _ _ _ _ _).
  all: try exact (C.dn_whnf_lambda Σ Γ _ _ _ _ _ _).
  all: try exact (C.dn_whnf_ind Σ Γ _ _ _).
  all: try exact (C.dn_whnf_construct Σ Γ _ _ _ _).
  all: try exact (C.dn_whnf_cofix Σ Γ _ _).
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

Definition neutral_application_requests j (normal : C.certified_derivation Σ j) : Prop :=
  match j with
  | C.nj_neutral Γ (tApp na sa sb dom cod f arg) _ _ _ =>
      C.isFixApp f = false -> forall q,
      application_request_component Γ na sa sb dom cod f arg q ->
      exists child, view_problem_represents q child /\
        comparison_certificate_lt child (pack_comparison_certificate normal)
  | _ => True
  end.

Lemma retained_fix_application_requests Γ mfix idx args certificate :
  match mkApps (tFix mfix idx) args with
  | tApp na sa sb dom cod f arg =>
      C.isFixApp f = false -> forall q,
      application_request_component Γ na sa sb dom cod f arg q ->
      exists child, view_problem_represents q child /\
        comparison_certificate_lt child certificate
  | _ => True
  end.
Proof.
  destruct (mkApps (tFix mfix idx) args) eqn:shape; try exact I.
  intro nonfix. exfalso. unfold C.isFixApp in nonfix.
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
      * exists nf, Tf, S, normal2. reflexivity.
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
      * exists nc, Tc, src, normal4. reflexivity.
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

Lemma comparison_certificate_size_positive (certificate : @comparison_certificate cf Σ) :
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
         (C.case_predicate_term ci md id pred) k cd).1,
       br.(bbody), (case_branch_type ci.(ci_ind) md id pred br
         (C.case_predicate_term ci md id pred) k cd).2) ->
    retained_branch_position Γ ci md id pred k (cd :: ctors) (br :: brs) q
| retained_branch_there k cd ctors br brs q :
    retained_branch_position Γ ci md id pred (S k) ctors brs q ->
    retained_branch_position Γ ci md id pred k (cd :: ctors) (br :: brs) q.

Fixpoint retained_branch_position_dec Γ ci md id pred k ctors brs q {struct brs} :
    option (retained_branch_position Γ ci md id pred k ctors brs q).
Proof.
  destruct brs as [|br brs]; [exact None|].
  destruct ctors as [|cd ctors]; [exact None|].
  destruct q.(problem_kind) eqn:value; [|exact None].
  pose (cbty := case_branch_type ci.(ci_ind) md id pred br
    (C.case_predicate_term ci md id pred) k cd).
  destruct (eq_dec (q.(problem_context), q.(problem_left), q.(problem_type))
    (Γ ,,, cbty.1, br.(bbody), cbty.2)) as [shape|different].
  - refine (Some (retained_branch_here Γ ci md id pred k cd ctors br brs q _)).
    rewrite value.
    exact (f_equal (fun x : context * term * term => (CompareValue, x.1.1, x.1.2, x.2)) shape).
  - destruct (retained_branch_position_dec Γ ci md id pred (S k) ctors brs q)
      as [selected|]; [|exact None].
    exact (Some (retained_branch_there Γ ci md id pred k cd ctors br brs q selected)).
Defined.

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
    + destruct (IHnormal4 q (ex_intro _ annot (conj member component)))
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
    (nonfix : C.isFixApp f = false) :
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
  unfold C.isFixApp in nonfix. rewrite <- heads in nonfix. discriminate nonfix.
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
      (match A with tProd _ _ _ _ _ => False | _ => True end) ->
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
Qed.

Lemma retained_normal_neutral_head Γ t A s n nA
    (normal : C.deep_normal_whnf Σ Γ t n A nA s)
    (neutral : ∥ C.whne Σ Γ t ∥)
    (nonfunction : match A with tProd _ _ _ _ _ => False | _ => True end)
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
  - contradiction.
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
    (nonfunction : match A with tProd _ _ _ _ _ => False | _ => True end)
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
  exists (tSort s'), S0, endpoint2.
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
      match p.(problem_type) with tProd _ _ _ _ _ => False | _ => True end)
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
    (nonfix : C.isFixApp f = false)
    (type_value : p.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
    (nonfunction : p.(problem_kind) = CompareValue ->
      match p.(problem_type) with tProd _ _ _ _ _ => False | _ => True end)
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
      match parent.(problem_type) with tProd _ _ _ _ _ => False | _ => True end)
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
      match parent.(problem_type) with tProd _ _ _ _ _ => False | _ => True end)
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
      match parent.(problem_type) with tProd _ _ _ _ _ => False | _ => True end)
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
      match parent.(problem_type) with tProd _ _ _ _ _ => False | _ => True end)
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
    (nonfunction : match parent.(problem_type) with tProd _ _ _ _ _ => False | _ => True end)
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
  destruct (@C.deep_type_normalization_in cf Σ normalizes Γ (tConstruct ind k inst args)
    (tInd ind result_inst params) s typedl sorted) as [nA [n hn]].
  destruct (@C.deep_type_normalization_in cf Σ normalizes Γ (tConstruct ind k' inst' args')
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
  destruct T as [?|?|? ?|s0|? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ? ?|? ?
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
  destruct A as [?|?|? ?|?|? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ? ?|? ?
    |ind result_inst params|? ? ? ?|? ? ? ?|? ? ? ? ?|? ?|? ?|?].
  all: tryif lazymatch type of hl with
    | ∥ typing _ _ _ (tInd _ _ _) ∥ => idtac
    | _ => fail
    end then idtac else exact None.
  destruct t as [?|?|? ?|?|? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ? ?|? ?
    |? ? ?|left_ind k inst args|? ? ? ?|? ? ? ? ?|? ?|? ?|?].
  all: tryif lazymatch type of hl with
    | ∥ typing _ _ (tConstruct _ _ _ _) _ ∥ => idtac
    | _ => fail
    end then idtac else exact None.
  destruct u as [?|?|? ?|?|? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ? ?|? ?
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
  | _, _ => false
  end.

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

Definition reject_distinct_neutral_shapes {Γ t u A} (hl : ∥ typing Σ Γ t A ∥)
    (hr : ∥ typing Σ Γ u A ∥) :
    option (conversion_error * (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False)).
Proof.
  destruct (neutral_heads_eqb t u)
    eqn:classes; [exact None|].
  destruct (decide_positive_type Γ A) as [positive|]; [|exact None].
  destruct (retained_neutral_head_typed t hl) as [neutral|]; [|exact None].
  destruct (retained_neutral_head_typed u hr) as [neutral'|]; [|exact None].
  exact (Some (shape_rejection_error t u,
    incompatible_neutral_heads_refuted positive neutral neutral' classes)).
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
  | tProd _ _ _ _ _, tProd _ _ _ _ _ => false
  | tInd i _ _, tInd j _ _ => negb (eqb i j)
  | tSort _, tProd _ _ _ _ _ | tSort _, tInd _ _ _
  | tProd _ _ _ _ _, tSort _ | tProd _ _ _ _ _, tInd _ _ _
  | tInd _ _ _, tSort _ | tInd _ _ _, tProd _ _ _ _ _ => true
  | _, _ => false
  end.

Lemma type_formers_disagree_value_formers {A B} :
  type_formers_disagree A B = true ->
  PCUICNormalComplete.value_former A = true
  × PCUICNormalComplete.value_former B = true.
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
  - cbn in different. discriminate different.
  - cbn in different. rewrite eqb_refl in different. discriminate different.
  - match goal with h : C.whne Σ Γ A |- _ =>
      pose proof (PCUICNormalComplete.whne_not_value_former _ _ h) as invalid end.
    rewrite formers.1 in invalid. discriminate invalid.
Qed.

Definition reject_disagreeing_types {Γ t u A} (hl : ∥ typing Σ Γ t A ∥)
    (hr : ∥ typing Σ Γ u A ∥) :
    option (conversion_error * (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False)).
Proof.
  destruct A as [?|?|? ?|S|? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ?|? ? ? ? ? ? ?|? ?
    |? ? ?|? ? ? ?|? ? ? ?|? ? ? ? ?|? ?|? ?|?].
  all: tryif lazymatch type of hl with
    | ∥ typing _ _ _ (tSort _) ∥ => idtac
    | _ => fail
    end then idtac else exact None.
  destruct (type_formers_disagree t u) eqn:different; [|exact None].
  exact (Some (shape_rejection_error t u,
    disagreeing_type_formers_refuted different hl hr)).
Defined.

(** Both halves of no-confusion, neutral heads and type formers. *)
Definition reject_incompatible_heads {Γ t u A} (hl : ∥ typing Σ Γ t A ∥)
    (hr : ∥ typing Σ Γ u A ∥) :
    option (conversion_error * (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False)) :=
  match reject_distinct_neutral_shapes hl hr with
  | Some refuted => Some refuted
  | None => reject_disagreeing_types hl hr
  end.

(** The deep comparator, unless the pair is refuted by its heads alone. *)
Definition isconv_term_or_refute (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (hl : ∥ typing Σ Γ t A ∥) (hr : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥) :=
  match reject_distinct_constructors hl hr hAs with
  | Some (error, refutation) => ConvError error refutation
  | None =>
      match reject_incompatible_heads hl hr with
      | Some (error, refutation) => ConvError error refutation
      | None => isconv_term wfΣ hInj hNorm hComparison normalize hl hr hAs
      end
  end.

(** ** Refutation through a neutral application

    A congruence whose component is refuted cannot in general conclude, but a
    NEUTRAL application can: at a positive type the comparison assumption
    gives head and argument conversions from the pair's, so a refuted head or
    argument refutes the application. The type's positivity and both sides'
    neutrality are decided; the injectivity appears only in the refutation. *)

Lemma neutral_app_components {Γ na na' sa sa' sb sb' A A' B B' f g a b T}
    (positive : declarative_positive_type Σ Γ T)
    (neutral : ∥ C.whne Σ Γ (tApp na sa sb A B f a) ∥)
    (neutral' : ∥ C.whne Σ Γ (tApp na' sa' sb' A' B' g b) ∥)
    (converted : ∥ cumulSpec0 typing Σ Γ Conv
      (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b) T ∥) :
  (∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ *
   ∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ∥) *
  (∥ cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb A B) ∥ *
   ∥ cumulSpec0 typing Σ Γ Conv a b A ∥).
Proof.
  pose proof hComparison as injective. destruct injective as [injective].
  destruct neutral as [neutral]. destruct neutral' as [neutral'].
  destruct converted as [converted].
  pose proof (declarative_neutral_injectivity
    (comparison_neutral_injectivity injective) Γ _ _ T positive
    neutral neutral' converted) as agreement.
  depelim agreement. refine ((sq _, sq _), (sq _, sq _)); assumption.
Qed.

Definition typed_neutral_head_reader := forall Γ t T,
  ∥ typing Σ Γ t T ∥ -> option (∥ C.whne Σ Γ t ∥).
Definition ordinary_neutral_reader : typed_neutral_head_reader :=
  fun Γ t T typed => retained_neutral_head_typed t typed.

Definition refute_neutral_app (recognize : typed_neutral_head_reader) {Γ na na' sa sa' sb sb' A A' B B' f g a b T}
    (hl : ∥ typing Σ Γ (tApp na sa sb A B f a) T ∥)
    (hr : ∥ typing Σ Γ (tApp na' sa' sb' A' B' g b) T ∥)
    (neutral : ∥ C.whne Σ Γ (tApp na sa sb A B f a) ∥)
    (component : ((∥ cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ∥ *
       ∥ cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ∥) *
      (∥ cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb A B) ∥ *
       ∥ cumulSpec0 typing Σ Γ Conv a b A ∥)) -> False) :
    option (∥ cumulSpec0 typing Σ Γ Conv (tApp na sa sb A B f a)
      (tApp na' sa' sb' A' B' g b) T ∥ -> False).
Proof.
  destruct (decide_positive_type Γ T) as [positive|]; [|exact None].
  destruct (recognize Γ (tApp na' sa' sb' A' B' g b) T hr)
    as [neutral'|]; [|exact None].
  exact (Some (fun converted =>
    component (neutral_app_components positive neutral neutral' converted))).
Defined.

(** A neutral match and a neutral projection carry their scrutinee the same
    way: the agreement's case for the head hands back the scrutinee
    conversion, at the LEFT node's own scrutinee type for a projection, and at
    the left predicate's parameters with SOME indices for a match, which
    [conv_retarget] reads at the type the view compares at. *)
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
  subst ci'.
  pose proof wfΣ as wellformed. destruct wellformed as [w].
  pose proof hComparison as injective. destruct injective as [injective].
  destruct neutral as [neutral]. destruct neutral' as [neutral'].
  destruct converted as [converted]. destruct hc as [typed].
  pose proof (declarative_neutral_injectivity
    (comparison_neutral_injectivity injective) Γ _ _ T positive
    neutral neutral' converted) as agreement.
  depelim agreement. apply sq.
  eapply (conv_retarget (wfΣ := w)); [eassumption|exact typed].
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
  subst ci'.
  pose proof wfΣ as wellformed. destruct wellformed as [w].
  pose proof hComparison as injective. destruct injective as [injective].
  destruct neutral as [neutral]. destruct neutral' as [neutral'].
  destruct converted as [converted].
  destruct (declarative_neutral_case_left (declarative_neutral_injectivity
    (comparison_neutral_injectivity injective) Γ _ _ T positive
    neutral neutral' converted))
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

Definition refute_neutral_case_parameters (recognize : typed_neutral_head_reader) {Γ ci ci' p p' c c' brs brs' md id T}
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
  destruct (decide_positive_type Γ T) as [positive|]; [|exact None].
  destruct (recognize Γ (tCase ci' p' c' brs') T hr)
    as [neutral'|]; [|exact None].
  exact (Some (fun converted =>
    no (neutral_case_parameters einfo declared positive neutral neutral' converted))).
Defined.

Definition refute_neutral_case (recognize : typed_neutral_head_reader) {Γ ci ci' p p' c c' brs brs' T}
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
  destruct (decide_positive_type Γ T) as [positive|]; [|exact None].
  destruct (recognize Γ (tCase ci' p' c' brs') T hr)
    as [neutral'|]; [|exact None].
  exact (Some (fun converted =>
    no (neutral_case_scrutinee einfo positive neutral neutral' hc converted))).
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
      (tCase ci p c brs) (tCase ci' p' c' brs') T ∥) :
    ∥ cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) p'.(preturn) (tSort p.(psort)) ∥.
Proof.
  subst ci'.
  pose proof (case_predicate_cache wfΣ declared hl) as cache.
  destruct cache as [cache].
  pose proof hComparison as injective. destruct injective as [injective].
  destruct neutral as [neutral]. destruct neutral' as [neutral'].
  destruct converted as [converted].
  pose proof (declarative_neutral_injectivity
    (comparison_neutral_injectivity injective) Γ _ _ T positive
    neutral neutral' converted) as agreement.
  depelim agreement. apply sq.
  rewrite (case_predicate_context_eq cache).
  match goal with
  | pred : cumul_predicate _ _ _ _ _ _ _ |- _ => exact pred.2.2.2
  end.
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
  subst ci'.
  pose proof hComparison as injective. destruct injective as [injective].
  destruct neutral as [neutral]. destruct neutral' as [neutral'].
  destruct converted as [converted].
  pose proof (declarative_neutral_injectivity
    (comparison_neutral_injectivity injective) Γ _ _ T positive
    neutral neutral' converted) as agreement.
  depelim agreement. apply sq. eexists. eassumption.
Qed.

Definition refute_neutral_case_returns (recognize : typed_neutral_head_reader) {Γ ci ci' p p' c c' brs brs' md id T}
    (einfo : ci' = ci)
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (hl : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (hr : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥)
    (neutral : ∥ C.whne Σ Γ (tCase ci p c brs) ∥)
    (no : ∥ cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      Conv p.(preturn) p'.(preturn) (tSort p.(psort)) ∥ -> False) :
    option (∥ cumulSpec0 typing Σ Γ Conv
      (tCase ci p c brs) (tCase ci' p' c' brs') T ∥ -> False).
Proof.
  destruct (decide_positive_type Γ T) as [positive|]; [|exact None].
  destruct (recognize Γ (tCase ci' p' c' brs') T hr)
    as [neutral'|]; [|exact None].
  exact (Some (fun converted =>
    no (neutral_case_returns einfo declared hl positive neutral neutral' converted))).
Defined.

Definition refute_neutral_case_branches (recognize : typed_neutral_head_reader) {Γ ci ci' p p' c c' brs brs' T}
    (einfo : ci' = ci)
    (hr : ∥ typing Σ Γ (tCase ci' p' c' brs') T ∥)
    (neutral : ∥ C.whne Σ Γ (tCase ci p c brs) ∥)
    (no : ∥ ∑ typs, cumul_branches
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p brs brs' typs ∥ -> False) :
    option (∥ cumulSpec0 typing Σ Γ Conv
      (tCase ci p c brs) (tCase ci' p' c' brs') T ∥ -> False).
Proof.
  destruct (decide_positive_type Γ T) as [positive|]; [|exact None].
  destruct (recognize Γ (tCase ci' p' c' brs') T hr)
    as [neutral'|]; [|exact None].
  exact (Some (fun converted =>
    no (neutral_case_branches einfo positive neutral neutral' converted))).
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
    (family : pj' = pj)
    (declared : declared_inductive Σ pj.(proj_ind) md id)
    (hr : ∥ typing Σ Γ (tProj pj' inst' pars' ps' c') T ∥)
    (neutral : ∥ C.whne Σ Γ (tProj pj inst pars ps c) ∥)
    (no : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ pars pars'
      (List.rev (subst_instance inst md.(ind_params))) ∥ -> False) :
    option (∥ cumulSpec0 typing Σ Γ Conv (tProj pj inst pars ps c)
      (tProj pj' inst' pars' ps' c') T ∥ -> False).
Proof.
  destruct (decide_positive_type Γ T) as [positive|]; [|exact None].
  destruct (recognize Γ (tProj pj' inst' pars' ps' c') T hr)
    as [neutral'|]; [|exact None].
  exact (Some (fun converted =>
    no (neutral_proj_parameters family declared positive neutral neutral' converted))).
Defined.

Definition refute_neutral_proj (recognize : typed_neutral_head_reader) {Γ pj pj' inst inst' pars pars' ps ps' c c' T}
    (family : pj' = pj)
    (hr : ∥ typing Σ Γ (tProj pj' inst' pars' ps' c') T ∥)
    (neutral : ∥ C.whne Σ Γ (tProj pj inst pars ps c) ∥)
    (no : ∥ cumulSpec0 typing Σ Γ Conv c c' (tInd pj.(proj_ind) inst pars) ∥ -> False) :
    option (∥ cumulSpec0 typing Σ Γ Conv (tProj pj inst pars ps c)
      (tProj pj' inst' pars' ps' c') T ∥ -> False).
Proof.
  destruct (decide_positive_type Γ T) as [positive|]; [|exact None].
  destruct (recognize Γ (tProj pj' inst' pars' ps' c') T hr)
    as [neutral'|]; [|exact None].
  exact (Some (fun converted =>
    no (neutral_proj_scrutinee family positive neutral neutral' converted))).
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
  pose proof (PCUICNormalComplete.red_from_value_former Γ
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
    (later : forall q, view_problem_retained_lt q parent -> view_problem_result q) :
    supported_prefix_comparator Γ (retained_telescope_support Γ parent).
Proof.
  intros na a a' B sd args tel covered ha hb hB.
  pose (q := {| problem_context := Γ; problem_left := a; problem_right := a';
    problem_type := B; problem_kind := CompareValue; problem_sort := sd;
    problem_left_typed := ha; problem_right_typed := hb; problem_type_sorted := hB |}).
  exact (later q (retained_args_head parent Γ na sd B a args tel covered supported q eq_refl)).
Defined.

Definition isconv_retained_telescope_result Γ (parent : view_problem)
    (supported : view_problem_supported parent)
    (later : forall q, view_problem_retained_lt q parent -> view_problem_result q)
    (tel : context) (args args' : list term)
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
    (covered : retained_args_covered parent Γ args tel) :
    option (conversion_result (∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥)) :=
  isconv_supported_telescope_result Γ (retained_telescope_support Γ parent)
    (retained_prefix_comparator Γ parent supported later) tel args args' hwf hleft hright covered.

(** Recursive prefixes can have function types. Their failures therefore
    refute head agreement until the complete spine reaches a positive type. *)
Definition recursive_comparison_result Γ t u A : Type :=
  (∥ cumulSpec0 typing Σ Γ Conv t u A ∥) +
  (conversion_error * (∥ declarative_neutral_agree Σ Γ t u ∥ -> False)).

Lemma recursive_application_components {Γ na sa sb D B f a na' sa' sb' D' B' g b}
    (agreement : ∥ declarative_neutral_agree Σ Γ
      (tApp na sa sb D B f a) (tApp na' sa' sb' D' B' g b) ∥) :
  ((∥ cumulSpec0 typing Σ Γ Conv D D' (tSort sa) ∥) *
   (∥ cumulSpec0 typing Σ (Γ ,, vass na sa D) Conv B B' (tSort sb) ∥)) *
  ((∥ declarative_neutral_agree Σ Γ f g ∥) *
   (∥ cumulSpec0 typing Σ Γ Conv a b D ∥)).
Proof.
  assert (parts : ∥
    (cumulSpec0 typing Σ Γ Conv D D' (tSort sa)) ×
    (cumulSpec0 typing Σ (Γ ,, vass na sa D) Conv B B' (tSort sb)) ×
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

Lemma recursive_fix_agreement {Γ ds ds' idx idx'} (eidx : idx' = idx)
    (agreement : ∥ declarative_neutral_agree Σ Γ (tFix ds idx) (tFix ds' idx') ∥) :
  ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    (compare_sort Σ Conv) Γ ds ds' ∥.
Proof.
  subst idx'. destruct agreement as [agreement].
  destruct (declarative_neutral_fix_left agreement) as [other [same relation]].
  noconf same. exact (sq relation).
Qed.

Lemma recursive_cofix_agreement {Γ ds ds' idx idx'} (eidx : idx' = idx)
    (agreement : ∥ declarative_neutral_agree Σ Γ (tCoFix ds idx) (tCoFix ds' idx') ∥) :
  ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    (compare_sort Σ Conv) Γ ds ds' ∥.
Proof.
  subst idx'. destruct agreement as [agreement].
  destruct (declarative_neutral_cofix_left agreement) as [other [same relation]].
  noconf same. exact (sq relation).
Qed.

Definition retained_opaque_head_typed {Γ A} t (typed : ∥ typing Σ Γ t A ∥) :
    option (∥ declarative_opaque_head Σ Γ t ∥).
Proof.
  destruct (decompose_app t) as [h args] eqn:spine.
  destruct (match h with tCoFix _ _ => true | _ => false end) eqn:iscofix.
  - destruct h; try discriminate iscofix.
    refine (Some _). pose proof (mkApps_decompose_app t) as shape.
    rewrite spine in shape. cbn in shape. rewrite shape. apply sq. apply doh_cofix.
  - destruct (retained_fix_head_typed t typed) as [head|].
    + refine (Some _). destruct head as [head]. exact (sq (doh_neutral Σ Γ t head)).
    + refine (option_map (fun head => _) (retained_neutral_head_typed t typed)).
      destruct head as [head]. exact (sq (doh_neutral Σ Γ t head)).
Defined.

Definition finish_recursive_comparison {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (answer : recursive_comparison_result Γ t u A) :
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)).
Proof.
  destruct answer as [yes|[e no]]; [exact (Some (ConvSuccess yes))|].
  destruct (decide_positive_type Γ A) as [positive|]; [|exact None].
  destruct (retained_opaque_head_typed t ht) as [head|]; [|exact None].
  destruct (retained_opaque_head_typed u hu) as [head'|]; [|exact None].
  refine (Some (ConvError (original_error t u e) _)). intro converted. apply no.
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
        as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|]; [|exact None].
      destruct (compareD annot u1 member
        (app_domain wfΣ ht) (app_right_domain wfΣ hu sortsA wsA)
        (sort_of_sort_typing (typing_context ht) wsA)) as [domains|e no];
        [|exact (Some (inr (e, fun agree => no (fst (fst (recursive_application_components agree))))))].
      destruct (compareC annot u2 member
        (app_codomain wfΣ ht)
        (app_right_codomain wfΣ hu (app_binder wfΣ ht) annots sortsA sortsB wsB domains)
        (sort_of_sort_typing (typing_context (app_codomain wfΣ ht)) wsB))
        as [codomains|e no];
        [|exact (Some (inr (e, fun agree => no (snd (fst (recursive_application_components agree))))))].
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
    destruct (eqb (map def_frame mfix0) (map def_frame mfix)) eqn:frames; [|exact None].
    destruct (compare_recursive_definitions Γ mfix mfix0 unrestricted_definition_support
      (fun _ _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
      (fun _ _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
      I (eqb_eq _ _ frames) (fix_block_context_wf wfΣ ht)
      (map_squash fst (fix_block_data wfΣ ht))
      (map_squash fst (fix_block_data_at wfΣ eidx hu))
      (map_squash snd (fix_block_data wfΣ ht))
      (map_squash snd (fix_block_data_at wfΣ eidx hu))) as [[defs|[e no]]|].
    + exact (Some (inl (fix_conversion wfΣ eidx ht hu defs))).
    + exact (Some (inr (e, fun agree => no (recursive_fix_agreement eidx agree)))).
    + exact None.
  - destruct u.
    all: tryif lazymatch type of hu with
      | ∥ typing _ _ (tCoFix _ _) _ ∥ => idtac
      | _ => fail end then idtac else exact None.
    destruct (Nat.eq_dec idx0 idx) as [eidx|]; [|exact None].
    destruct (eqb (map def_frame mfix0) (map def_frame mfix)) eqn:frames; [|exact None].
    destruct (compare_recursive_definitions Γ mfix mfix0 unrestricted_definition_support
      (fun _ _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
      (fun _ _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
      I (eqb_eq _ _ frames) (cofix_block_context_wf wfΣ ht)
      (map_squash fst (cofix_block_data wfΣ ht))
      (map_squash fst (cofix_block_data_at wfΣ eidx hu))
      (map_squash snd (cofix_block_data wfΣ ht))
      (map_squash snd (cofix_block_data_at wfΣ eidx hu))) as [[defs|[e no]]|].
    + exact (Some (inl (cofix_conversion wfΣ eidx ht hu defs))).
    + exact (Some (inr (e, fun agree => no (recursive_cofix_agreement eidx agree)))).
    + exact None.
Defined.

Definition compare_structural_recursive_spine (compare : typed_view_comparator)
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)).
Proof.
  destruct (match (decompose_app t).1 with tFix _ _ | tCoFix _ _ => true | _ => false end);
    [|exact None].
  destruct (decide_positive_type Γ A) as [positive|]; [|exact None].
  destruct (retained_opaque_head_typed t ht) as [head|]; [|exact None].
  destruct (retained_opaque_head_typed u hu) as [head'|]; [|exact None].
  destruct (compare_recursive_spine Γ (arguments t)
    (fun _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
    (fun _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
    (fun _ _ _ ha hb hs => compare _ _ _ _ _ ha hb hs)
    (compare_structural_recursive_block compare Γ)
    t u A s (fun _ member => member) ht hu hAs) as [answer|]; [|exact None].
  exact (finish_recursive_comparison ht hu answer).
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
      apply sq. eapply type_Cumul; eassumption. }
    assert (hu' : ∥ typing Σ Γ u A' ∥).
    { destruct hu as [typed], sorted as [sorted], converted as [converted].
      apply sq. eapply type_Cumul; eassumption. }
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
    [same|irrel|t' step|u' step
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
     instances telescopes
    |ind k inst args ind' k' inst' args' md id cd left_eq right_eq family index
     declared instances telescopes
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
  - pose proof (hstep := shallow_steps_sound step ht).
      destruct (compare _ _ _ _ _
        (map_squash fst hstep) hu hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact hstep.2|exact yes].
      * refine (ConvError (original_error t u e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) hstep.1)
          | |exact conv].
        now apply cumul_Sym.
  - pose proof (hstep := shallow_steps_sound step hu).
      destruct (compare _ _ _ _ _
        ht (map_squash fst hstep) hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact yes|].
        now apply cumul_Sym.
      * refine (ConvError (original_error t u e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact conv|exact hstep.2].
  - (* the projected field, on the left *)
    subst t.
      pose proof (hstep := proj_iota_reduct wfΣ hInj family selected instances ht).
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
      pose proof (hstep := proj_iota_reduct wfΣ hInj family selected instances hu).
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
  - subst t u. destruct (check_sort_conversion ht hu) as [hc|].
    + exact (ConvSuccess hc).
    + exact (deep _ _ _ _ _ ht hu hAs).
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
    destruct (reject_distinct_neutral_shapes ht hu) as [[e no]|];
      [exact (ConvError e no)|].
    pose (fallback := fun _ : unit => deep _ _ _ _ _ ht hu hAs).
    exact (compare_application_components ht hu annots sortsA wsA wsA' sortsB wsB wsB'
      (fun q _ => compare _ _ _ _ _ q.(problem_left_typed)
        q.(problem_right_typed) q.(problem_type_sorted))
      (fun e no => (match retained_neutral_head_typed (tApp na sA sB dom cod f a) ht with
          | Some neutral => match refute_neutral_app ordinary_neutral_reader ht hu neutral (fun parts => no (fst (fst parts))) with
            | Some refutation => ConvError (original_error (tApp na sA sB dom cod f a) (tApp na' sA' sB' dom' cod' f' a') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end))
      (fun e no => (match retained_neutral_head_typed (tApp na sA sB dom cod f a) ht with
          | Some neutral => match refute_neutral_app ordinary_neutral_reader ht hu neutral (fun parts => no (snd (fst parts))) with
            | Some refutation => ConvError (original_error (tApp na sA sB dom cod f a) (tApp na' sA' sB' dom' cod' f' a') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end))
      (fun e no => (match retained_neutral_head_typed (tApp na sA sB dom cod f a) ht with
          | Some neutral => match refute_neutral_app ordinary_neutral_reader ht hu neutral (fun parts => no (fst (snd parts))) with
            | Some refutation => ConvError (original_error (tApp na sA sB dom cod f a) (tApp na' sA' sB' dom' cod' f' a') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end))
      (fun e no => (match retained_neutral_head_typed (tApp na sA sB dom cod f a) ht with
          | Some neutral => match refute_neutral_app ordinary_neutral_reader ht hu neutral (fun parts => no (snd (snd parts))) with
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
        (record_eta_walk wfΣ declared record hu)) as [[walk|e no]|];
        [| refine (ConvError (original_error t u e) _); intro converted;
           exact (no (record_eta_conversion_walk_inverse wfΣ declared record ht hu converted))
         |exact (deep _ _ _ _ _ ht hu hAs)].
      exact (ConvSuccess (record_eta_conversion_walk wfΣ declared record ht hu walk)).
  - (* congruence: walk the two inductive nodes' arguments *)
    subst t u.
      destruct (isconv_telescope_result Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (List.rev (ind_telescope md id inst)) args args'
        (ind_telescope_wf wfΣ declared ht)
        (map_squash snd (ind_node_data wfΣ declared ht))
        (ctx_inst_move (f_equal (@List.rev context_decl) (eq_sym telescopes))
           (map_squash snd (ind_right_data wfΣ family declared hu)))) as [[walk|e no]|];
        [|refine (ConvError (original_error (tInd ind inst args) (tInd ind' inst' args') e) _);
          intro converted; exact (no (ind_node_arguments_moved wfΣ hInj family declared
            ht hu converted))
         |exact (deep _ _ _ _ _ ht hu hAs)].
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
        (ctx_inst_move (f_equal (@List.rev context_decl) (eq_sym telescopes))
           (map_squash snd (construct_right_data wfΣ family index declared hu))))
        as [[walk|e no]|]; [| |exact (deep _ _ _ _ _ ht hu hAs)].
    + exact (ConvSuccess
        (construct_conversion wfΣ family index declared ht hu instances (map_squash (fun w => cumul_ctx_inst_impl w
          (fun _ _ _ d => d.1)) walk))).
    + destruct (eta_record id) eqn:nonrecord; [exact (deep _ _ _ _ _ ht hu hAs)|].
      destruct (Sort.is_sprop s) eqn:nonproof; [exact (deep _ _ _ _ _ ht hu hAs)|].
      refine (ConvError (original_error
        (tConstruct ind k inst args) (tConstruct ind' k' inst' args') e) _).
      intro converted. apply no.
      exact (construct_arguments_conversion_inverse wfΣ hInj hNorm hComparison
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
        (case_right_parameters wfΣ einfo (pred_frame_inst eframe) declared hu))
        as [[indices|e no]|];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_parameters ordinary_neutral_reader einfo declared hu neutral no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)|exact (fallback tt)].
      destruct (compare _ _ _ _ _
        (case_scrutinee wfΣ declared ht)
        (case_right_scrutinee_moved wfΣ einfo (pred_frame_inst eframe)
          declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices))
        (case_scrutinee_sorting wfΣ declared ht)) as [scrutinees|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case ordinary_neutral_reader einfo hu neutral (case_scrutinee wfΣ declared ht) no with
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
          | Some neutral => match refute_neutral_case_returns ordinary_neutral_reader einfo declared ht hu neutral no with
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
        (case_right_branches wfΣ einfo declared hu)) as [[branches|e no]|];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_branches ordinary_neutral_reader einfo hu neutral no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)|exact (fallback tt)].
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
        (case_right_parameters wfΣ einfo einst declared hu)) as [[indices|e no]|];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_parameters ordinary_neutral_reader einfo declared hu neutral no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)|exact (fallback tt)].
      destruct (compare _ _ _ _ _
        (case_scrutinee wfΣ declared ht)
        (case_right_scrutinee_moved wfΣ einfo einst declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices))
        (case_scrutinee_sorting wfΣ declared ht)) as [scrutinees|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case ordinary_neutral_reader einfo hu neutral (case_scrutinee wfΣ declared ht) no with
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
          | Some neutral => match refute_neutral_case_returns ordinary_neutral_reader einfo declared ht hu neutral no with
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
        (case_right_parameters wfΣ einfo einst declared hu)) as [[indices|e no]|];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_parameters ordinary_neutral_reader einfo declared hu neutral no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)|exact (fallback tt)].
      destruct (compare _ _ _ _ _
        (case_scrutinee wfΣ declared ht)
        (case_right_scrutinee_moved wfΣ einfo einst declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices))
        (case_scrutinee_sorting wfΣ declared ht)) as [scrutinees|e no];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case ordinary_neutral_reader einfo hu neutral (case_scrutinee wfΣ declared ht) no with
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
          | Some neutral => match refute_neutral_case_returns ordinary_neutral_reader einfo declared ht hu neutral no with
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
        (case_right_branches wfΣ einfo declared hu)) as [[branches|e no]|];
        [|exact (match retained_neutral_head_typed (tCase ci p c brs) ht with
          | Some neutral => match refute_neutral_case_branches ordinary_neutral_reader einfo hu neutral no with
            | Some refutation => ConvError (original_error (tCase ci p c brs) (tCase ci' p' c' brs') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)|exact (fallback tt)].
      exact (ConvSuccess (case_frame_node_conversion wfΣ einfo einst esorts
        declared ht hu indices scrutinees returns branches)).
  - (* congruence: walk a projection's parameters, then its scrutinee *)
    subst t u.
    destruct (reject_distinct_neutral_shapes ht hu) as [[e no]|];
      [exact (ConvError e no)|].
    pose (fallback := fun _ : unit => deep _ _ _ _ _ ht hu hAs).
      destruct (isconv_telescope_result Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (List.rev (subst_instance inst md.(ind_params))) pars pars'
        (proj_telescope_wf wfΣ declared ht)
        (map_squash (fun d => d.2.2.2.1) (proj_node_data wfΣ declared ht))
        (map_squash (fun d => d.2.2)
          (proj_right_data wfΣ family einst declared hu))) as [[walk|e no]|];
        [|exact (match retained_neutral_head_typed (tProj pj inst pars ps c) ht with
          | Some neutral => match refute_neutral_proj_parameters ordinary_neutral_reader family (proj1 (proj1 declared)) hu neutral no with
            | Some refutation => ConvError (original_error (tProj pj inst pars ps c) (tProj pj' inst' pars' ps' c') e) refutation
            | None => fallback tt
            end
          | None => fallback tt
          end)|exact (fallback tt)].
      destruct (compare _ _ _ _ _
        (proj_scrutinee wfΣ declared ht)
        (proj_right_scrutinee wfΣ family einst declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk))
        (proj_scrutinee_sorting wfΣ declared ht)) as [scrutinees|e no];
        [|exact (match retained_neutral_head_typed (tProj pj inst pars ps c) ht with
          | Some neutral => match refute_neutral_proj ordinary_neutral_reader family hu neutral no with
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
    destruct (finish_recursive_comparison ht hu answer) as [result|];
      [exact result|exact (deep _ _ _ _ _ ht hu hAs)].
  - subst t u.
    destruct (compare_structural_recursive_block compare Γ _ _ _ _ ht hu hAs) as [answer|];
      [|exact (deep _ _ _ _ _ ht hu hAs)].
    destruct (finish_recursive_comparison ht hu answer) as [result|];
      [exact result|exact (deep _ _ _ _ _ ht hu hAs)].
  - exact (deep _ _ _ _ _ ht hu hAs).
Defined.

Definition view_problem_body (normalize : normalization_function (Σ := Σ))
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
          | right _ => isconv_term_or_refute normalize ht' hu' hAs'
          end) ht hu hAs) : typed_view_comparator).
  exact (isconv_view_step compare
    (fun Γ' t' u' A' s' hl hr hBs => isconv_term_or_refute normalize hl hr hBs)
    p.(problem_left_typed) p.(problem_right_typed) p.(problem_type_sorted)).
Defined.

Definition solve_view_problem (normalize : normalization_function (Σ := Σ)) :
    forall p, view_problem_result p :=
  @Fix _ view_problem_lt (Acc_intro_generator 1000 view_problem_well_founded)
    view_problem_result (view_problem_body normalize).

Definition isconv_view_well_founded (normalize : normalization_function (Σ := Σ)) :
    typed_view_comparator :=
  fun Γ t u A s ht hu hAs =>
    isconv_with_heads
      (fun Γ' t' u' A' s' ht' hu' hAs' =>
        solve_view_problem normalize
          {| problem_context := Γ'; problem_left := t'; problem_right := u';
            problem_type := A'; problem_kind := CompareValue; problem_sort := s'; problem_left_typed := ht';
            problem_right_typed := hu'; problem_type_sorted := hAs' |}) ht hu hAs.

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

Lemma singleton_contraction_certificate {Γ ci p c brs T} (d : singleton_case_view ci p brs)
    (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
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
    destruct (@C.deep_type_normalization_in cf Σ normalizes _ _ _ _ left sorted) as [nS [nl normal_left]].
    destruct (@C.deep_type_normalization_in cf Σ normalizes _ _ _ _ right sorted) as [mS [nr normal_right]].
    pose (hl := PCUICNormalComplete.deep_normal_sort_type w normal_left).
    pose (hr := PCUICNormalComplete.deep_normal_sort_type w normal_right).
    exact (C.dn_iota_irrel Σ Γ ci p c brs certified nl nr hl hr
      (PCUICNormalComplete.type_comparison_complete_of_conversion w normalizes inj
        (joint_steps_certified_neutral_app w normalizes inj comparison) guard _ _ _ _ hl hr)).
  - destruct wfΣ as [w], typed as [typed], guard as [guard]. apply sq.
    pose (raw := singleton_computational_data w d typed).
    pose proof (ComputationalSoundness.irrelevant_iota_step_comparison_sound w raw guard typed) as converted.
    exact ((cumul_typing w _ _ _ _ _ converted).2, converted).
Defined.

(** The guard uses the structural driver, whose head steps do not invoke this
    function. Thus guarded reduction introduces no recursive checker cycle. *)
Definition guarded_case_head_step (normalize : normalization_function (Σ := Σ)) : typed_head_stepper.
Proof.
  intros Γ t T typed.
  refine (match t as t0 return ∥ typing Σ Γ t0 T ∥ ->
      option ({ u : term & ∥ C.whred1 Σ Γ t0 u ∥ *
        ∥ typing Σ Γ u T * cumulSpec0 typing Σ Γ Conv t0 u T ∥ }) with
    | tCase ci p c brs => fun typed => _
    | _ => fun _ => None
    end typed).
  destruct (singleton_case_dec ci p brs) as [data|]; [|exact None].
  destruct (singleton_guard_typing data typed) as [[left right] sorted].
  destruct (isconv_view_well_founded normalize _ _ _ _ _ left right sorted) as [guard|e no];
    [|exact None].
  exact (Some (existT _ (singleton_reduct data c)
    (singleton_contraction_certificate data typed guard))).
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
    + exists a.(aa_sdom). exact (hA, rel).
  - destruct wfΣ as [w], typed as [typed], judgement as [[ha' converted]]. apply sq.
    rewrite shape, (head_argument_split args narg a selected) in typed |- *.
    assert (conv : cumulSpec0 typing Σ Γ Conv
      (mkApps (tFix mfix idx) (pre ++ a :: suffix)) target T).
    { apply (ComputationalSoundness.mkApps_argument_comparison_sound w typed).
      intros A ha. exact (conversion_retype w converted ha). }
    exact ((cumul_typing w _ _ _ _ _ conv).2, conv).
Defined.

Definition guarded_head_search_body (normalize : normalization_function (Σ := Σ)) Γ t
    (later : forall u, size u < size t -> guarded_search_result Γ u) : guarded_search_result Γ t.
Proof.
  intros T typed.
  destruct (guarded_case_head_step normalize Γ t T typed) as [step|]; [exact (Some step)|].
  destruct (guarded_fix_argument_step Γ t later T typed) as [step|]; [exact (Some step)|].
  destruct t.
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
  all: destruct (later focus ltac:(unfold focus; cbn; lia) (head_frame_type frame)
    (head_frame_focus_typing (frame := frame) typed)) as [[u [step judgement]]|]; [|exact None].
  all: exact (option_map (fun lifted => existT _ (plug_frame frame u) lifted)
    (lift_guarded_head_step (frame := frame) (c := focus) typed step (map_squash snd judgement))).
Defined.

Definition guarded_head_search (normalize : normalization_function (Σ := Σ)) Γ :=
  @Fix term (ltof term size) (Acc_intro_generator 1000 (well_founded_ltof term size))
    (guarded_search_result Γ) (guarded_head_search_body normalize Γ).

(** Ordinary reduction searches the spine once. If it finds no step, the
    guard search walks the same spine without restarting ordinary reduction
    at each prefix. *)
Definition guarded_head_step (normalize : normalization_function (Σ := Σ)) : typed_head_stepper :=
  fun Γ t T typed =>
    match view_head_step t typed with
    | Some step => Some step
    | None => guarded_head_search normalize Γ t T typed
    end.

Lemma singleton_stuck_certificate {Γ ci p c brs T} (d : singleton_case_view ci p brs)
    (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
    (different : ∥ cumulSpec0 typing Σ (singleton_guard_context Γ d) Conv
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
  destruct (@C.deep_type_normalization_in cf Σ normalizes _ _ _ _ left sorted) as [nS [nl normal_left]].
  destruct (@C.deep_type_normalization_in cf Σ normalizes _ _ _ _ right sorted) as [mS [nr normal_right]].
  assert (unequal : normal_form_eqb Σ nl nr = false).
  { destruct (normal_form_eqb Σ nl nr) eqn:equal; [|reflexivity]. exfalso. apply different. apply sq.
    exact ((certified_normal_comparison_iff_from_injectivity w normalizes inj comparison
      normal_left normal_right).1 equal). }
  exact (C.dn_whne_case_irrel Σ Γ ci p c brs certified nl nr
    (PCUICNormalComplete.deep_normal_sort_type w normal_left)
    (PCUICNormalComplete.deep_normal_sort_type w normal_right) unequal).
Qed.

Definition guarded_singleton_neutral (normalize : normalization_function (Σ := Σ)) Γ t T
    (typed : ∥ typing Σ Γ t T ∥) : option (∥ C.whne Σ Γ t ∥).
Proof.
  refine (match t as t0 return ∥ typing Σ Γ t0 T ∥ -> option (∥ C.whne Σ Γ t0 ∥) with
    | tCase ci p c brs => fun typed => _
    | _ => fun _ => None
    end typed).
  destruct (singleton_case_dec ci p brs) as [data|]; [|exact None].
  destruct (singleton_guard_typing data typed) as [[left right] sorted].
  destruct (isconv_view_well_founded normalize _ _ _ _ _ left right sorted) as [guard|e no];
    [exact None|].
  exact (Some (singleton_stuck_certificate data typed no)).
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

Definition guarded_neutral_body (normalize : normalization_function (Σ := Σ)) Γ t
    (later : forall u, size u < size t -> guarded_neutral_result Γ u) : guarded_neutral_result Γ t.
Proof.
  intros T typed.
  destruct (guarded_singleton_neutral normalize Γ t T typed) as [head|]; [exact (Some head)|].
  destruct (guarded_fix_neutral Γ t later T typed) as [head|]; [exact (Some head)|].
  destruct t.
  all: tryif lazymatch type of typed with
    | ∥ typing _ _ (tApp _ _ _ _ _ _ _) _ ∥ => idtac
    | ∥ typing _ _ (tProj _ _ _ _ _) _ ∥ => idtac
    | ∥ typing _ _ (tCase _ _ _ _) _ ∥ => idtac
    | _ => fail end then idtac else
      first [exact (retained_neutral_head_typed _ typed)|exact None].
  - destruct (C.isFixApp t3) eqn:nonfix; [exact None|].
    destruct (later t3 ltac:(cbn; lia) _ (app_head wfΣ typed)) as [head|]; [|exact None].
    refine (Some _). destruct head as [head]. apply sq.
    exact (C.dn_whne_app Σ Γ na sA sB t1 t2 t3 t4 head nonfix).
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

Definition guarded_neutral_head_typed (normalize : normalization_function (Σ := Σ))
    {Γ T} t (typed : ∥ typing Σ Γ t T ∥) : option (∥ C.whne Σ Γ t ∥) :=
  match retained_neutral_head_typed t typed with
  | Some head => Some head
  | None => @Fix term (ltof term size) (Acc_intro_generator 1000 (well_founded_ltof term size))
      (guarded_neutral_result Γ) (guarded_neutral_body normalize Γ) t T typed
  end.

Definition guarded_neutral_reader (normalize : normalization_function (Σ := Σ)) : typed_neutral_head_reader :=
  fun Γ t T typed => guarded_neutral_head_typed normalize t typed.

Definition guarded_whnf_head (normalize : normalization_function (Σ := Σ))
    {T} Γ t (typed : ∥ typing Σ Γ t T ∥) : option (∥ C.whnf Σ Γ t ∥) :=
  match retained_whnf_head Γ t typed with
  | Some head => Some head
  | None => option_map (map_squash (fun head => C.dn_whnf_ne Σ Γ t head))
      (guarded_neutral_head_typed normalize t typed)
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
    (later : forall q, view_problem_retained_lt q parent -> view_problem_result q)
    (supported : view_problem_supported parent) Γ ds args
    (covered : recursive_walks_covered parent Γ ds args) :
    forall t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
      ∥ typing Σ Γ A (tSort s) ∥ -> option (recursive_comparison_result Γ t u A).
Proof.
  intros t u A s ht hu hAs.
  pose (fallback := @None (recursive_comparison_result Γ t u A)).
  destruct (congruence_view Γ A t u) as
    [v_same|v_irrel|v_t' v_step|v_u' v_step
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
     v_instances v_telescopes
    |v_ind v_k v_inst v_args v_ind' v_k' v_inst' v_args' v_md v_id v_cd v_left_eq v_right_eq v_family v_index
     v_declared v_instances v_telescopes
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
            problem_left_typed := htype; problem_right_typed := htype'; problem_type_sorted := hsort |} in later q
            (retained_mfix_type_lower parent Γ (fix_context v_mfix) d rest q supported hcover eq_refl))
        (fun d d' rest hcover hbody hbody' hsort =>
          let q := {| problem_context := Γ ,,, fix_context v_mfix;
            problem_left := d.(dbody); problem_right := d'.(dbody);
            problem_type := lift0 #|fix_context v_mfix| d.(dtype); problem_sort := d.(dsort);
            problem_kind := CompareValue;
            problem_left_typed := hbody; problem_right_typed := hbody'; problem_type_sorted := hsort |} in later q
            (retained_mfix_body_lower parent Γ (fix_context v_mfix) d rest q supported hcover eq_refl))
        defs_covered v_frames (fix_block_context_wf wfΣ ht)
        (map_squash fst (fix_block_data wfΣ ht))
        (map_squash fst (fix_block_data_at wfΣ v_eidx hu))
        (map_squash snd (fix_block_data wfΣ ht))
        (map_squash snd (fix_block_data_at wfΣ v_eidx hu))) as [[defs|[e no]]|].
      + exact (Some (inl (fix_conversion wfΣ v_eidx ht hu defs))).
      + exact (Some (inr (e, fun agreement => no (recursive_fix_agreement v_eidx agreement)))).
      + exact fallback.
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
            problem_left_typed := htype; problem_right_typed := htype'; problem_type_sorted := hsort |} in later q
            (retained_mfix_type_lower parent Γ (fix_context v_mfix) d rest q supported hcover eq_refl))
        (fun d d' rest hcover hbody hbody' hsort =>
          let q := {| problem_context := Γ ,,, fix_context v_mfix;
            problem_left := d.(dbody); problem_right := d'.(dbody);
            problem_type := lift0 #|fix_context v_mfix| d.(dtype); problem_sort := d.(dsort);
            problem_kind := CompareValue;
            problem_left_typed := hbody; problem_right_typed := hbody'; problem_type_sorted := hsort |} in later q
            (retained_mfix_body_lower parent Γ (fix_context v_mfix) d rest q supported hcover eq_refl))
        defs_covered v_frames (cofix_block_context_wf wfΣ ht)
        (map_squash fst (cofix_block_data wfΣ ht))
        (map_squash fst (cofix_block_data_at wfΣ v_eidx hu))
        (map_squash snd (cofix_block_data wfΣ ht))
        (map_squash snd (cofix_block_data_at wfΣ v_eidx hu))) as [[defs|[e no]]|].
      + exact (Some (inl (cofix_conversion wfΣ v_eidx ht hu defs))).
      + exact (Some (inr (e, fun agreement => no (recursive_cofix_agreement v_eidx agreement)))).
      + exact fallback.
Defined.

Definition isconv_retained_recursive_step
    (normalize : normalization_function (Σ := Σ)) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> view_problem_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (type_value : p.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
    (nonfunction : p.(problem_kind) = CompareValue ->
      match p.(problem_type) with tProd _ _ _ _ _ => False | _ => True end)
    (nonrecord : p.(problem_kind) = CompareValue -> forall i u params md id,
      p.(problem_type) = tInd i u params -> declared_inductive Σ i md id -> eta_record id = false)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv left right p.(problem_type) ∥)).
Proof.
  destruct (decompose_app left) as [h args] eqn:spine. destruct h.
  all: tryif lazymatch type of spine with
    | _ = (tFix _ _, _) => idtac
    | _ = (tCoFix _ _, _) => idtac
    | _ => fail end then idtac else exact None.
  - destruct (retained_fix_head_typed left hl) as [head|]; [|exact None].
    pose (covered := retained_fix_walks p left mfix idx args spine nonproof trace head
      type_value nonfunction nonrecord).
    refine (Some _).
    pose (compareD := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context); problem_left := a.(aa_dom); problem_right := b;
        problem_type := tSort a.(aa_sdom); problem_sort := Sort.super a.(aa_sdom); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_introl eq_refl)))))) : recursive_domain_comparator p.(problem_context) args).
    pose (compareC := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context) ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom);
        problem_left := a.(aa_cod); problem_right := b; problem_type := tSort a.(aa_scod);
        problem_sort := Sort.super a.(aa_scod); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_intror (or_introl eq_refl))))))) : recursive_codomain_comparator p.(problem_context) args).
    pose (compareA := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context); problem_left := a.(aa_arg); problem_right := b;
        problem_type := a.(aa_dom); problem_sort := a.(aa_sdom); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_intror (or_intror eq_refl))))))) : recursive_argument_comparator p.(problem_context) args).
    assert (included : forall a, List.In a (arguments left) -> List.In a args).
    { unfold arguments. rewrite spine. exact (fun _ h => h). }
    destruct (compare_recursive_spine p.(problem_context) args compareD compareC compareA
      (compare_recursive_block p later supported p.(problem_context) mfix args covered)
      left right p.(problem_type) p.(problem_sort) included hl hr p.(problem_type_sorted))
      as [answer|].
    + destruct (finish_recursive_comparison hl hr answer) as [result|];
        [exact result|exact (isconv_term_or_refute normalize hl hr p.(problem_type_sorted))].
    + exact (isconv_term_or_refute normalize hl hr p.(problem_type_sorted)).
  - destruct p.(problem_kind) eqn:value; [|exact None].
    pose (covered := retained_cofix_walks p left mfix idx args spine value nonproof trace
      (type_value eq_refl) (nonfunction eq_refl) (nonrecord eq_refl)).
    refine (Some _).
    pose (compareD := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context); problem_left := a.(aa_dom); problem_right := b;
        problem_type := tSort a.(aa_sdom); problem_sort := Sort.super a.(aa_sdom); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_introl eq_refl)))))) : recursive_domain_comparator p.(problem_context) args).
    pose (compareC := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context) ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom);
        problem_left := a.(aa_cod); problem_right := b; problem_type := tSort a.(aa_scod);
        problem_sort := Sort.super a.(aa_scod); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_intror (or_introl eq_refl))))))) : recursive_codomain_comparator p.(problem_context) args).
    pose (compareA := (fun a b member ht hu hAs =>
      let q := {| problem_context := p.(problem_context); problem_left := a.(aa_arg); problem_right := b;
        problem_type := a.(aa_dom); problem_sort := a.(aa_sdom); problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
      later q (retained_recursive_component_lower p p.(problem_context) mfix args supported covered q
        (or_intror (ex_intro _ a (conj member (or_intror (or_intror eq_refl))))))) : recursive_argument_comparator p.(problem_context) args).
    assert (included : forall a, List.In a (arguments left) -> List.In a args).
    { unfold arguments. rewrite spine. exact (fun _ h => h). }
    destruct (compare_recursive_spine p.(problem_context) args compareD compareC compareA
      (compare_recursive_block p later supported p.(problem_context) mfix args covered)
      left right p.(problem_type) p.(problem_sort) included hl hr p.(problem_type_sorted))
      as [answer|].
    + destruct (finish_recursive_comparison hl hr answer) as [result|];
        [exact result|exact (isconv_term_or_refute normalize hl hr p.(problem_type_sorted))].
    + exact (isconv_term_or_refute normalize hl hr p.(problem_type_sorted)).
Defined.

Definition isconv_retained_neutral_step
    (normalize : normalization_function (Σ := Σ)) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> view_problem_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (type_value : p.(problem_kind) = CompareValue ->
      ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
    (nonfunction : p.(problem_kind) = CompareValue ->
      match p.(problem_type) with tProd _ _ _ _ _ => False | _ => True end)
    (nonrecord : p.(problem_kind) = CompareValue -> forall i u args md id,
      p.(problem_type) = tInd i u args -> declared_inductive Σ i md id -> eta_record id = false)
    {left right}
    (hl : ∥ typing Σ p.(problem_context) left p.(problem_type) ∥)
    (hr : ∥ typing Σ p.(problem_context) right p.(problem_type) ∥)
    (trace : ∥ C.whred Σ p.(problem_context) p.(problem_left) left ∥) :
    conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv left right p.(problem_type) ∥).
Proof.
  destruct p as [Γ t u A s kind ht hu hAs]. cbn in *.
  pose (fallback := fun _ : unit => isconv_view_well_founded normalize Γ left right A s hl hr hAs).
  destruct (congruence_view Γ A left right) as
    [v_same|v_irrel|v_t' v_step|v_u' v_step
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
     v_instances v_telescopes
    |v_ind v_k v_inst v_args v_ind' v_k' v_inst' v_args' v_md v_id v_cd v_left_eq v_right_eq v_family v_index
     v_declared v_instances v_telescopes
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
    | _ => fail
    end then idtac else exact (fallback tt).
  - subst left right.
  destruct (C.isFixApp v_f) eqn:nonfix; [exact (fallback tt)|].
  destruct (guarded_neutral_head_typed normalize (tApp v_na v_sA v_sB v_dom v_cod v_f v_a) hl)
    as [neutral|]; [|exact (fallback tt)].
  pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := A; problem_sort := s; problem_kind := kind;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
  pose (select := retained_application_components parent v_na v_sA v_sB v_dom v_cod v_f v_a
    nonproof trace neutral nonfix type_value nonfunction nonrecord supported).
  exact (compare_application_components hl hr v_annots v_sortsA v_wsA v_wsA' v_sortsB v_wsB v_wsB'
    (fun q component => later q (select q component))
    (fun e no => match refute_neutral_app (guarded_neutral_reader normalize) hl hr neutral (fun parts => no (fst (fst parts))) with
      | Some refutation => ConvError (original_error
          (tApp v_na v_sA v_sB v_dom v_cod v_f v_a)
          (tApp v_na' v_sA' v_sB' v_dom' v_cod' v_f' v_a') e) refutation
      | None => (fallback tt)
      end)
    (fun e no => match refute_neutral_app (guarded_neutral_reader normalize) hl hr neutral (fun parts => no (snd (fst parts))) with
      | Some refutation => ConvError (original_error
          (tApp v_na v_sA v_sB v_dom v_cod v_f v_a)
          (tApp v_na' v_sA' v_sB' v_dom' v_cod' v_f' v_a') e) refutation
      | None => (fallback tt)
      end)
    (fun e no => match refute_neutral_app (guarded_neutral_reader normalize) hl hr neutral (fun parts => no (fst (snd parts))) with
      | Some refutation => ConvError (original_error
          (tApp v_na v_sA v_sB v_dom v_cod v_f v_a)
          (tApp v_na' v_sA' v_sB' v_dom' v_cod' v_f' v_a') e) refutation
      | None => (fallback tt)
      end)
    (fun e no => match refute_neutral_app (guarded_neutral_reader normalize) hl hr neutral (fun parts => no (snd (snd parts))) with
      | Some refutation => ConvError (original_error
          (tApp v_na v_sA v_sB v_dom v_cod v_f v_a)
          (tApp v_na' v_sA' v_sB' v_dom' v_cod' v_f' v_a') e) refutation
      | None => (fallback tt)
      end)).
  - subst left right.
      pose (case_fallback := fun _ : unit => isconv_term_or_refute normalize hl hr hAs).
      destruct (guarded_neutral_head_typed normalize (tCase v_ci v_p v_c v_brs) hl)
        as [neutral|]; [|exact (case_fallback tt)].
      pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := kind;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
      pose (components := retained_case_components parent v_ci v_p v_c v_brs v_md v_id
        v_declared nonproof trace neutral type_value nonfunction nonrecord supported).
      pose (parameters := proj1 components).
      pose (returns_lower := proj1 (proj2 components)).
      pose (branches_covered := proj1 (proj2 (proj2 components))).
      pose (scrutinee := proj2 (proj2 (proj2 components))).
      pose (branch_compare := (fun Δ a b B sB ha hb hBs =>
        let q := {| problem_context := Γ ,,, Δ; problem_left := a; problem_right := b;
          problem_type := B; problem_sort := sB; problem_kind := CompareValue;
          problem_left_typed := ha; problem_right_typed := hb; problem_type_sorted := hBs |} in
        match retained_branch_position_dec Γ v_ci v_md v_id v_p 0 v_id.(ind_ctors) v_brs q with
        | Some selected => later q (retained_branch_lower parent Γ v_ci v_md v_id v_p 0
            v_id.(ind_ctors) v_brs supported branches_covered q selected)
        | None => isconv_term_or_refute normalize ha hb hBs
        end) : branch_comparator Γ).

      destruct (isconv_retained_telescope_result Γ parent supported later
        (List.rev (ind_telescope v_md v_id v_p.(puinst)))
        (v_p.(pparams) ++ v_p.(pindices)) (v_p'.(pparams) ++ v_p'.(pindices))
        (case_telescope_wf wfΣ v_declared hl)
        (case_parameters wfΣ v_declared hl)
        (case_right_parameters wfΣ v_einfo (pred_frame_inst v_eframe) v_declared hr)
        parameters) as [[indices|e no]|];
        [| exact (match refute_neutral_case_parameters (guarded_neutral_reader normalize) v_einfo v_declared hr neutral no with
           | Some refutation => ConvError (original_error
               (tCase v_ci v_p v_c v_brs) (tCase v_ci' v_p' v_c' v_brs') e) refutation
           | None => case_fallback tt
           end)
         |exact (case_fallback tt)].
      pose (qS := {| problem_context := Γ; problem_left := v_c; problem_right := v_c';
        problem_type := tInd v_ci.(ci_ind) v_p.(puinst) (v_p.(pparams) ++ v_p.(pindices));
        problem_sort := subst_instance_sort v_p.(puinst) v_id.(ind_sort);
        problem_kind := match v_id.(ind_relevance) with Relevant => CompareNeutral | Irrelevant => CompareValue end;
        problem_left_typed := (case_scrutinee wfΣ v_declared hl);
        problem_right_typed := (case_right_scrutinee_moved wfΣ v_einfo (pred_frame_inst v_eframe)
          v_declared hl hr
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices));
        problem_type_sorted := (case_scrutinee_sorting wfΣ v_declared hl) |}).
      destruct (later qS (scrutinee qS ltac:(unfold case_scrutinee_component;
        destruct v_id.(ind_relevance) eqn:rel; [left|right]; split; reflexivity)))
        as [scrutinees|e no];
        [|exact (match refute_neutral_case (guarded_neutral_reader normalize) v_einfo hr neutral
            (case_scrutinee wfΣ v_declared hl) no with
          | Some refutation => ConvError (original_error
              (tCase v_ci v_p v_c v_brs) (tCase v_ci' v_p' v_c' v_brs') e) refutation
          | None => case_fallback tt
          end)].
      pose (qR := {| problem_context := Γ ,,, case_predicate_context v_ci.(ci_ind) v_md v_id v_p;
        problem_left := v_p.(preturn); problem_right := v_p'.(preturn);
        problem_type := tSort v_p.(psort); problem_sort := Sort.super v_p.(psort);
        problem_kind := CompareValue;
        problem_left_typed := (case_return wfΣ v_declared hl);
        problem_right_typed := (case_right_return wfΣ v_einfo v_eframe v_declared hr);
        problem_type_sorted := (case_return_sorting wfΣ v_declared hl) |}).
      destruct (later qR (returns_lower qR eq_refl)) as [returns|e no];
        [|exact (match refute_neutral_case_returns (guarded_neutral_reader normalize) v_einfo v_declared hl hr neutral no with
          | Some refutation => ConvError (original_error (tCase v_ci v_p v_c v_brs) (tCase v_ci' v_p' v_c' v_brs') e) refutation
          | None => case_fallback tt
          end)].
      destruct (isconv_branches Γ v_ci v_md v_id v_p v_p' v_eframe
        (case_predicate_cache wfΣ v_declared hl)
        (case_return wfΣ v_declared hl)
        (case_right_return wfΣ v_einfo v_eframe v_declared hr)
        returns
        branch_compare
        0 v_id.(ind_ctors) v_brs v_brs' v_ebranches
        (case_branches_declared v_declared
          (case_branches_judgements (map_squash (fun d => d.2.2.2)
            (case_node_data wfΣ v_declared hl))))
        (case_right_branches wfΣ v_einfo v_declared hr)) as [[branches|e no]|];
        [|exact (match refute_neutral_case_branches (guarded_neutral_reader normalize) v_einfo hr neutral no with
          | Some refutation => ConvError (original_error (tCase v_ci v_p v_c v_brs) (tCase v_ci' v_p' v_c' v_brs') e) refutation
          | None => case_fallback tt
          end)|exact (case_fallback tt)].
      exact (ConvSuccess (case_node_conversion wfΣ v_einfo v_eframe
        v_declared hl hr indices scrutinees returns branches)).
  - subst left right.
      pose (case_fallback := fun _ : unit => isconv_term_or_refute normalize hl hr hAs).
      destruct (guarded_neutral_head_typed normalize (tCase v_ci v_p v_c v_brs) hl)
        as [neutral|]; [|exact (case_fallback tt)].
      pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := kind;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
      pose (components := retained_case_components parent v_ci v_p v_c v_brs v_md v_id
        v_declared nonproof trace neutral type_value nonfunction nonrecord supported).
      pose (parameters := proj1 components).
      pose (returns_lower := proj1 (proj2 components)).
      pose (branches_covered := proj1 (proj2 (proj2 components))).
      pose (scrutinee := proj2 (proj2 (proj2 components))).
      pose (branch_compare := (fun Δ a b B sB ha hb hBs =>
        let q := {| problem_context := Γ ,,, Δ; problem_left := a; problem_right := b;
          problem_type := B; problem_sort := sB; problem_kind := CompareValue;
          problem_left_typed := ha; problem_right_typed := hb; problem_type_sorted := hBs |} in
        match retained_branch_position_dec Γ v_ci v_md v_id v_p 0 v_id.(ind_ctors) v_brs q with
        | Some selected => later q (retained_branch_lower parent Γ v_ci v_md v_id v_p 0
            v_id.(ind_ctors) v_brs supported branches_covered q selected)
        | None => isconv_term_or_refute normalize ha hb hBs
        end) : branch_comparator Γ).

      destruct (isconv_retained_telescope_result Γ parent supported later
        (List.rev (ind_telescope v_md v_id v_p.(puinst)))
        (v_p.(pparams) ++ v_p.(pindices)) (v_p'.(pparams) ++ v_p'.(pindices))
        (case_telescope_wf wfΣ v_declared hl)
        (case_parameters wfΣ v_declared hl)
        (case_right_parameters wfΣ v_einfo v_einst v_declared hr) parameters)
as [[indices|e no]|];
        [| exact (match refute_neutral_case_parameters (guarded_neutral_reader normalize) v_einfo v_declared hr neutral no with
           | Some refutation => ConvError (original_error
               (tCase v_ci v_p v_c v_brs) (tCase v_ci' v_p' v_c' v_brs') e) refutation
           | None => case_fallback tt
           end)
         |exact (case_fallback tt)].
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
        destruct v_id.(ind_relevance) eqn:rel; [left|right]; split; reflexivity)))
        as [scrutinees|e no];
        [|exact (match refute_neutral_case (guarded_neutral_reader normalize) v_einfo hr neutral
            (case_scrutinee wfΣ v_declared hl) no with
          | Some refutation => ConvError (original_error
              (tCase v_ci v_p v_c v_brs) (tCase v_ci' v_p' v_c' v_brs') e) refutation
          | None => case_fallback tt
          end)].
      pose (qR := {| problem_context := Γ ,,, case_predicate_context v_ci.(ci_ind) v_md v_id v_p;
        problem_left := v_p.(preturn); problem_right := v_p'.(preturn);
        problem_type := tSort v_p.(psort); problem_sort := Sort.super v_p.(psort);
        problem_kind := CompareValue;
        problem_left_typed := (case_return wfΣ v_declared hl);
        problem_right_typed := (case_right_return_frame wfΣ v_einfo v_einst v_esorts v_declared hl hr indices);
        problem_type_sorted := (case_return_sorting wfΣ v_declared hl) |}).
      destruct (later qR (returns_lower qR eq_refl)) as [returns|e no];
        [|exact (match refute_neutral_case_returns (guarded_neutral_reader normalize) v_einfo v_declared hl hr neutral no with
          | Some refutation => ConvError (original_error (tCase v_ci v_p v_c v_brs) (tCase v_ci' v_p' v_c' v_brs') e) refutation
          | None => case_fallback tt
          end)].
      exact (ConvSuccess (case_frame_node_conversion wfΣ v_einfo v_einst v_esorts
        v_declared hl hr indices scrutinees returns
        (case_branches_same wfΣ v_ebrs v_declared hl))).
  - subst left right.
      pose (case_fallback := fun _ : unit => isconv_term_or_refute normalize hl hr hAs).
      destruct (guarded_neutral_head_typed normalize (tCase v_ci v_p v_c v_brs) hl)
        as [neutral|]; [|exact (case_fallback tt)].
      pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := kind;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
      pose (components := retained_case_components parent v_ci v_p v_c v_brs v_md v_id
        v_declared nonproof trace neutral type_value nonfunction nonrecord supported).
      pose (parameters := proj1 components).
      pose (returns_lower := proj1 (proj2 components)).
      pose (branches_covered := proj1 (proj2 (proj2 components))).
      pose (scrutinee := proj2 (proj2 (proj2 components))).
      pose (branch_compare := (fun Δ a b B sB ha hb hBs =>
        let q := {| problem_context := Γ ,,, Δ; problem_left := a; problem_right := b;
          problem_type := B; problem_sort := sB; problem_kind := CompareValue;
          problem_left_typed := ha; problem_right_typed := hb; problem_type_sorted := hBs |} in
        match retained_branch_position_dec Γ v_ci v_md v_id v_p 0 v_id.(ind_ctors) v_brs q with
        | Some selected => later q (retained_branch_lower parent Γ v_ci v_md v_id v_p 0
            v_id.(ind_ctors) v_brs supported branches_covered q selected)
        | None => isconv_term_or_refute normalize ha hb hBs
        end) : branch_comparator Γ).

      destruct (isconv_retained_telescope_result Γ parent supported later
        (List.rev (ind_telescope v_md v_id v_p.(puinst)))
        (v_p.(pparams) ++ v_p.(pindices)) (v_p'.(pparams) ++ v_p'.(pindices))
        (case_telescope_wf wfΣ v_declared hl)
        (case_parameters wfΣ v_declared hl)
        (case_right_parameters wfΣ v_einfo v_einst v_declared hr) parameters)
as [[indices|e no]|];
        [| exact (match refute_neutral_case_parameters (guarded_neutral_reader normalize) v_einfo v_declared hr neutral no with
           | Some refutation => ConvError (original_error
               (tCase v_ci v_p v_c v_brs) (tCase v_ci' v_p' v_c' v_brs') e) refutation
           | None => case_fallback tt
           end)
         |exact (case_fallback tt)].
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
        destruct v_id.(ind_relevance) eqn:rel; [left|right]; split; reflexivity)))
        as [scrutinees|e no];
        [|exact (match refute_neutral_case (guarded_neutral_reader normalize) v_einfo hr neutral
            (case_scrutinee wfΣ v_declared hl) no with
          | Some refutation => ConvError (original_error
              (tCase v_ci v_p v_c v_brs) (tCase v_ci' v_p' v_c' v_brs') e) refutation
          | None => case_fallback tt
          end)].
      pose (qR := {| problem_context := Γ ,,, case_predicate_context v_ci.(ci_ind) v_md v_id v_p;
        problem_left := v_p.(preturn); problem_right := v_p'.(preturn);
        problem_type := tSort v_p.(psort); problem_sort := Sort.super v_p.(psort);
        problem_kind := CompareValue;
        problem_left_typed := (case_return wfΣ v_declared hl);
        problem_right_typed := (case_right_return_frame wfΣ v_einfo v_einst v_esorts v_declared hl hr indices);
        problem_type_sorted := (case_return_sorting wfΣ v_declared hl) |}).
      destruct (later qR (returns_lower qR eq_refl)) as [returns|e no];
        [|exact (match refute_neutral_case_returns (guarded_neutral_reader normalize) v_einfo v_declared hl hr neutral no with
          | Some refutation => ConvError (original_error (tCase v_ci v_p v_c v_brs) (tCase v_ci' v_p' v_c' v_brs') e) refutation
          | None => case_fallback tt
          end)].
      destruct (isconv_branches_params Γ v_ci v_md v_id v_p v_p' v_c v_c' v_brs v_brs' A
        v_einst v_esorts hl (case_node_moved v_einfo hr) indices returns
        branch_compare
        0 v_id.(ind_ctors) v_brs v_brs' v_ebranches
        (case_branches_declared v_declared
          (case_branches_judgements (map_squash (fun d => d.2.2.2)
            (case_node_data wfΣ v_declared hl))))
        (case_right_branches wfΣ v_einfo v_declared hr)) as [[branches|e no]|];
        [|exact (match refute_neutral_case_branches (guarded_neutral_reader normalize) v_einfo hr neutral no with
          | Some refutation => ConvError (original_error (tCase v_ci v_p v_c v_brs) (tCase v_ci' v_p' v_c' v_brs') e) refutation
          | None => case_fallback tt
          end)|exact (case_fallback tt)].
      exact (ConvSuccess (case_frame_node_conversion wfΣ v_einfo v_einst v_esorts
        v_declared hl hr indices scrutinees returns branches)).
  - subst left right.
    destruct (guarded_neutral_head_typed normalize (tProj v_pj v_inst v_pars v_ps v_c) hl)
      as [neutral|]; [|exact (fallback tt)].
    pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
      problem_type := A; problem_sort := s; problem_kind := kind;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
    pose (components := retained_projection_components parent v_pj v_inst v_pars v_ps v_c
      v_md v_id v_cd v_pd v_declared nonproof trace neutral type_value nonfunction nonrecord supported).
    pose (covered := proj1 components).
    pose (select := proj2 components).
    destruct (isconv_retained_telescope_result Γ parent supported later
      (List.rev (subst_instance v_inst v_md.(ind_params))) v_pars v_pars'
      (proj_telescope_wf wfΣ v_declared hl)
      (map_squash (fun d => d.2.2.2.1) (proj_node_data wfΣ v_declared hl))
      (map_squash (fun d => d.2.2) (proj_right_data wfΣ v_family v_einst v_declared hr))
      covered) as [[walk|e no]|];
      [| exact (match refute_neutral_proj_parameters (guarded_neutral_reader normalize) v_family
           (proj1 (proj1 v_declared)) hr neutral no with
         | Some refutation => ConvError (original_error
             (tProj v_pj v_inst v_pars v_ps v_c)
             (tProj v_pj' v_inst' v_pars' v_ps' v_c') e) refutation
         | None => (fallback tt)
         end)
       |exact (fallback tt)].
    pose (q := {| problem_context := Γ; problem_left := v_c; problem_right := v_c';
      problem_type := tInd v_pj.(proj_ind) v_inst v_pars;
      problem_sort := subst_instance_sort v_inst v_id.(ind_sort); problem_kind := CompareNeutral;
      problem_left_typed := proj_scrutinee wfΣ v_declared hl;
      problem_right_typed := proj_right_scrutinee wfΣ v_family v_einst v_declared hl hr
        (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk);
      problem_type_sorted := proj_scrutinee_sorting wfΣ v_declared hl |}).
    destruct (later q (select q eq_refl)) as [scrutinees|e no];
      [|exact (match refute_neutral_proj (guarded_neutral_reader normalize) v_family hr neutral no with
        | Some refutation => ConvError (original_error
            (tProj v_pj v_inst v_pars v_ps v_c)
            (tProj v_pj' v_inst' v_pars' v_ps' v_c') e) refutation
        | None => (fallback tt)
        end)].
    exact (ConvSuccess (proj_conversion wfΣ v_family v_einst v_declared hl hr v_sorts v_ws'
      (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk) scrutinees)).

Defined.

Definition isconv_retained_construct_step
    (normalize : normalization_function (Σ := Σ)) (p : view_problem)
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
  pose (fallback := isconv_view_well_founded normalize Γ left right
    (tInd ind result_inst params) s hl hr hAs).
  destruct (congruence_view Γ (tInd ind result_inst params) left right) as
    [v_same|v_irrel|v_t' v_step|v_u' v_step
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
     v_instances v_telescopes
    |v_ind v_k v_inst v_args v_ind' v_k' v_inst' v_args' v_md v_id v_cd v_left_eq v_right_eq v_family v_index
     v_declared v_instances v_telescopes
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
    (ctx_inst_move (f_equal (@List.rev context_decl) (eq_sym v_telescopes))
      (map_squash snd (construct_right_data wfΣ v_family v_index v_declared hr)))
    covered) as [[walk|e no]|]; [| |exact fallback].
  - exact (ConvSuccess (construct_conversion wfΣ v_family v_index v_declared hl hr
      v_instances (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk))).
  - refine (ConvError (original_error
      (tConstruct v_ind v_k v_inst v_args)
      (tConstruct v_ind' v_k' v_inst' v_args') e) _).
    intro converted. apply no.
    exact (construct_arguments_conversion_inverse wfΣ hInj hNorm hComparison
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

Definition expose_retained_problem_type
    (normalize : normalization_function (Σ := Σ)) (p : view_problem)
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
  destruct (guarded_whnf_head normalize Γ left hl) as [head|]; [|exact None].
  destruct (guarded_head_step normalize Γ A (tSort s) hAs) as [[A1 [step judgement]]|]; [|exact None].
  pose (sorted := map_squash fst judgement).
  pose (converted := map_squash snd judgement).
  assert (ht1 : ∥ typing Σ Γ left A1 ∥).
  { pose proof hl as actual. destruct actual as [actual].
    pose proof sorted as target. destruct target as [target].
    pose proof converted as conv. destruct conv as [conv].
    apply sq. eapply type_Cumul; [exact actual|exact target|exact conv]. }
  assert (hu1 : ∥ typing Σ Γ right A1 ∥).
  { pose proof hr as actual. destruct actual as [actual].
    pose proof sorted as target. destruct target as [target].
    pose proof converted as conv. destruct conv as [conv].
    apply sq. eapply type_Cumul; [exact actual|exact target|exact conv]. }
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

Lemma undispatched_not_product {A : term} :
  dispatched_type_head A = false ->
  match A with tProd _ _ _ _ _ => False | _ => True end.
Proof. destruct A; cbn; intro undispatched; try discriminate undispatched; exact I. Qed.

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
Definition isconv_retained_stuck_step
    (normalize : normalization_function (Σ := Σ)) (p : view_problem)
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
  pose (fallback := isconv_view_well_founded normalize p.(problem_context)
    left right p.(problem_type) p.(problem_sort) hl hr p.(problem_type_sorted)).
  destruct (guarded_whnf_head normalize p.(problem_context) p.(problem_type)
    p.(problem_type_sorted)) as [stable|]; [|exact fallback].
  destruct (isconv_retained_recursive_step normalize p later supported nonproof
    (fun _ => stable) (fun _ => undispatched_not_product undispatched)
    (fun _ => undispatched_not_inductive undispatched) hl hr trace)
    as [answer|]; [exact answer|].
  exact (isconv_retained_neutral_step normalize p later supported nonproof
    (fun _ => stable) (fun _ => undispatched_not_product undispatched)
    (fun _ => undispatched_not_inductive undispatched) hl hr trace).
Defined.

Definition retained_view_problem_body
    (normalize : normalization_function (Σ := Σ)) (p : view_problem)
    (recurse : forall q, view_problem_retained_lt q p ->
      view_problem_supported q -> view_problem_result q)
    (supported : view_problem_supported p) : view_problem_result p.
Proof.
  pose (later := fun q lower => recurse q lower (view_problem_child_supported p q lower)).
  destruct p as [Γ t u A s kind ht hu hAs].
  destruct (eq_dec t u) as [same|different];
    [exact (ConvSuccess (reflexivity_conversion ht same))|].
  destruct (Sort.is_sprop s) eqn:nonproof.
  - exact (isconv_view_well_founded normalize Γ t u A s ht hu hAs).
  - refine (@compare_head_pair (guarded_head_step normalize) true Γ t A s _ t u ht hu hAs
      (sq (C.dn_red_refl Σ Γ t))
      (Acc_intro_generator 1000 (view_head_pair_well_founded Γ A s hAs nonproof) (t, u))).
    intros t' u' ht' hu' trace.
    destruct (expose_retained_problem_type normalize
      {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := kind;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
      later supported nonproof ht' hu' trace) as [answer|]; [exact answer|].
    pose (exposed_fallback := fun _ : unit => isconv_view_well_founded normalize Γ t' u' A s ht' hu' hAs).
    destruct (reject_incompatible_heads ht' hu') as [[error no]|];
      [exact (ConvError error no)|].
    destruct kind.
    2: {
      destruct (isconv_retained_recursive_step normalize
        {| problem_context := Γ; problem_left := t; problem_right := u;
          problem_type := A; problem_sort := s; problem_kind := CompareNeutral;
          problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
        later supported nonproof
        ltac:(intro impossible; discriminate impossible)
        ltac:(intro impossible; discriminate impossible)
        ltac:(intro impossible; discriminate impossible) ht' hu' trace) as [answer|]; [exact answer|].
      refine (isconv_retained_neutral_step normalize
        {| problem_context := Γ; problem_left := t; problem_right := u;
          problem_type := A; problem_sort := s; problem_kind := CompareNeutral;
          problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
        later supported nonproof _ _ _ ht' hu' trace).
      all: intro impossible; discriminate impossible. }
    destruct (dispatched_type_head A) eqn:dispatched.
    2: { exact (isconv_retained_stuck_step normalize
      {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := CompareValue;
        problem_left_typed := ht; problem_right_typed := hu;
        problem_type_sorted := hAs |}
      later supported nonproof dispatched ht' hu' trace). }
    destruct A as [n|id|n xs|s0|na sa sb dom cod|na sa sb dom cod body
      |na sb val ty body out|na sa sb dom cod fn arg|kn inst|ind inst args
      |ind k inst args|ci pred scrut brs|pr inst params ps scrut|ds idx|ds idx|prim].
    all: try discriminate dispatched.
    + destruct (isconv_retained_recursive_step normalize
        {| problem_context := Γ; problem_left := t; problem_right := u;
          problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
          problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
        later supported nonproof ltac:(intros _; apply whnf_of_value_former; reflexivity) (fun _ => I)
        ltac:(intros _ ni nu np md id impossible declared; discriminate impossible)
        ht' hu' trace) as [answer|]; [exact answer|].
      destruct (congruence_view Γ (tSort s0) t' u') as
    [same|irrel|next_left step|next_right step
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
     instances telescopes
    |ind k inst args ind' k' inst' args' md id cd left_eq right_eq family index
     declared instances telescopes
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
      * refine (isconv_retained_neutral_step normalize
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
        (ctx_inst_move (f_equal (@List.rev context_decl) (eq_sym telescopes))
          (map_squash snd (ind_right_data wfΣ family declared hu'))) covered)
        as [[walk|e no]|];
        [| (* a refuted argument refutes the two nodes: at a sort the type
              former agreement IS the walk over the arguments *)
           refine (ConvError (original_error (tInd ind inst args)
             (tInd ind' inst' args') e) _); intro converted;
           exact (no (ind_node_arguments_moved wfΣ hInj family declared
             ht' hu' converted))
         |exact (exposed_fallback tt)].
      exact (ConvSuccess (ind_conversion wfΣ family declared ht' hu' instances
        (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk))).
      * refine (isconv_retained_neutral_step normalize
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact ltac:(intros _; apply whnf_of_value_former; reflexivity).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
      * refine (isconv_retained_neutral_step normalize
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact ltac:(intros _; apply whnf_of_value_former; reflexivity).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
      * refine (isconv_retained_neutral_step normalize
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact ltac:(intros _; apply whnf_of_value_former; reflexivity).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
      * refine (isconv_retained_neutral_step normalize
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact ltac:(intros _; apply whnf_of_value_former; reflexivity).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
    + destruct (guarded_whnf_head normalize Γ t' ht') as [head|]; [|exact (exposed_fallback tt)].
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
        destruct (isconv_retained_recursive_step normalize parent later supported nonproof
          ltac:(intros _; apply whnf_of_value_former; reflexivity) (fun _ => I) (fun _ => nonrecord_type) ht' hu' trace)
          as [answer|]; [exact answer|].
        destruct t' as [n|v|n xs|S|na sa sb D B|na sa sb D B b|na sb b D x T
          |na sa sb D B f arg|kn vi|i vi xs|i k vi xs|ci p c brs|pj vi pars ps c|ds idx|ds idx|prim].
        all: tryif lazymatch type of ht' with
          | ∥ typing _ _ (tApp _ _ _ _ _ _ _) _ ∥ => idtac
          | ∥ typing _ _ (tCase _ _ _ _) _ ∥ => idtac
          | ∥ typing _ _ (tProj _ _ _ _ _) _ ∥ => idtac
          | _ => fail
          end then idtac else exact
            (isconv_retained_construct_step normalize parent later supported eq_refl
              ind inst args eq_refl ht' hu' trace nonproof).
        all: refine (isconv_retained_neutral_step normalize parent later supported nonproof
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
      destruct (guarded_whnf_head normalize Γ t' ht') as [head|]; [|exact (exposed_fallback tt)].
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
        (record_eta_walk wfΣ declared record hu') covered) as [[walk|e no]|];
        [| refine (ConvError (original_error t' u' e) _); intro converted;
           exact (no (record_eta_conversion_walk_inverse wfΣ declared record ht' hu' converted))
         |exact (exposed_fallback tt)].
      exact (ConvSuccess (record_eta_conversion_walk wfΣ declared record ht' hu' walk)).

Defined.

Definition solve_retained_view_problem (normalize : normalization_function (Σ := Σ)) :
    forall p, view_problem_supported p -> view_problem_result p :=
  @Fix _ view_problem_retained_lt
    (Acc_intro_generator 1000 view_problem_retained_well_founded)
    (fun p => view_problem_supported p -> view_problem_result p)
    (retained_view_problem_body normalize).

Definition isconv_view_retained (normalize : normalization_function (Σ := Σ)) :
    typed_view_comparator :=
  fun Γ t u A s ht hu hAs =>
    let p := {| problem_context := Γ; problem_left := t; problem_right := u;
      problem_type := A; problem_kind := CompareValue; problem_sort := s;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |} in
    solve_retained_view_problem normalize p (view_problem_value_supported p eq_refl).

(** Compare reflexive inputs before inspecting their context, type or sort.
    Otherwise reduce heads using certified accessibility and compare their
    components through the retained-certificate order. *)
Definition isconv_term_view (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - exact (isconv_view_retained normalize Γ t u A s ht hu hAs).
Defined.

Definition isconv_template_view (normalize : normalization_function (Σ := Σ))
    {Γ A v w} (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
    conversion_result (∥ translated_conversion left right ∥) :=
  isconv_term_view normalize left.(translation_typing)
    right.(translation_typing) left.(translation_sorted).

(** Reflexive inputs do not evaluate the normalization backend. *)
Theorem isconv_term_view_reflexive normalize {Γ t A s}
    (ht hu : ∥ typing Σ Γ t A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view normalize ht hu hAs) = true.
Proof.
  unfold isconv_term_view.
  destruct (eq_dec t t) as [same|different]; [reflexivity|congruence].
Qed.

Theorem isconv_term_view_iff normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view normalize ht hu hAs) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. apply conversion_result_iff. Qed.

Theorem isconv_term_view_proof normalize {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort sSProp) ∥) :
  conversion_answer (isconv_term_view normalize ht hu hAs) = true.
Proof.
  apply isconv_term_view_iff. sq. apply cumul_PI; try assumption.
  exists sSProp. exact (hAs, eq_refl).
Qed.

(** Rejection is exactly the absence of declarative conversion. *)
Theorem isconv_term_view_rejection_iff normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view normalize ht hu hAs) = false) <~>
  (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False).
Proof. apply conversion_result_rejection_iff. Qed.

Theorem isconv_template_view_iff normalize {Γ A v w}
    (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
  (conversion_answer (isconv_template_view normalize left right) = true) <~>
  ∥ translated_conversion left right ∥.
Proof. apply conversion_result_iff. Qed.

(** Checking the translations decides conversion of the original PCUIC terms. *)
Theorem isconv_translated_terms_view_iff normalize {Γ t u A s}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) (hAs : typing Σ Γ A (tSort s)) :
  (conversion_answer (isconv_template_view normalize
    (translate_typed ht hAs) (translate_typed hu hAs)) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. apply conversion_result_iff. Qed.

Theorem isconv_term_view_agrees normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view normalize ht hu hAs) =
  conversion_answer (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
Proof. apply conversion_result_answer_agrees. Qed.

End Views.

Arguments shallow_derivation {cf Σ Γ t u} _.
Arguments shallow_elementary {cf Σ Γ t u} _.
Arguments ViewReflexive {cf Σ Γ A t u} _.
Arguments ViewProof {cf Σ Γ A t u} _.
Arguments ViewReduceLeft {cf Σ Γ A t u} _ _.
Arguments ViewReduceRight {cf Σ Γ A t u} _ _.
Arguments ViewProjLeft {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjRight {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewSort {cf Σ Γ A t u} _ _ _ _.
Arguments ViewEta {cf Σ Γ A t u} _ _ _ _ _ _.
Arguments ViewApp {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProd {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewLetIn {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewRecord {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _.
Arguments ViewInd {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewConstruct {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCase {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCaseFrame {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCaseFrameBody {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjection {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewConst {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _.
Arguments ViewFix {cf Σ Γ A t u} _ _ _ _ _ _ _ _.
Arguments ViewCoFix {cf Σ Γ A t u} _ _ _ _ _ _ _ _.
Arguments ViewDeep {cf Σ Γ A t u}.
