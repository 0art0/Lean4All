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
  PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr
  PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalSound
  PCUICNormalInjectivity PCUICComputationalNormalSound PCUICComputationalNormalComparison
  PCUICDeepNormalDeterminism PCUICNormalComplete PCUICComputationalNormalCertification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Export PCUICSafeConversion.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence PCUICComparisonOrder.
From MetaRocq.SafeChecker Require Export PCUICCertifiedComparisonOrder.
From Stdlib Require Import Init.Wf Arith.Wf_nat Logic.Eqdep_dec.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Views.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The nonproof normalization constructor exposes a weak-head reduction and
    leaves a deep normalization certificate at its weak-head endpoint. *)
Lemma deep_normal_head_certificate {Γ t n A nA s}
    (normal : deep_normal Σ Γ t n A nA s)
    (nonproof : Sort.is_sprop s = false) :
    {u : term & whred Σ Γ t u * whnf Σ Γ u *
      {A' : term & deep_normal_whnf Σ Γ u n A' nA s}}.
Proof.
  unfold deep_normal in normal. depelim normal; [|discriminate nonproof].
  match goal with
  | h : normal_derivation Σ (nj_red_term _ _ _ _ _) |- _ =>
      depelim h
  end.
  exists t'. split; [split; [exact normal2_1|exact normal2_2]|].
  exists A'. exact normal3.
Defined.

(** Determinism and the impossibility of stepping from a weak-head normal
    form turn any certified terminating path into accessibility for every
    computational weak-head step from its source. *)
Definition weak_head_accessibility_statement (j : normalization_judgment) :
    Type :=
  match j with
  | nj_red Γ t u => whnf Σ Γ u ->
      Acc (fun x y => inhabited (whred1 Σ Γ y x)) t
  | _ => unit
  end.

Lemma normal_derivation_weak_head_accessible (wfΣ : wf Σ) j
    (h : normal_derivation Σ j) : weak_head_accessibility_statement j.
Proof.
  induction h; cbn [weak_head_accessibility_statement] in *; try exact tt.
  - intro normal. constructor. intros successor [step].
    exfalso. exact (PCUICDeepNormalDeterminism.deep_whnf_nostep wfΣ normal step).
  - intro normal. constructor. intros successor [step].
    pose proof (PCUICDeepNormalDeterminism.weak_head_step_unique
      wfΣ _ _ _ _ h1 step) as same.
    subst successor. exact (IHh2 normal).
Qed.

Lemma deep_normal_weak_head_accessible (wfΣ : wf Σ) {Γ t n A nA s}
    (normal : deep_normal Σ Γ t n A nA s)
    (nonproof : Sort.is_sprop s = false) :
    Acc (fun x y => inhabited (whred1 Σ Γ y x)) t.
Proof.
  destruct (deep_normal_head_certificate normal nonproof)
    as [u [[red head] [A' deep]]].
  exact (normal_derivation_weak_head_accessible wfΣ _ red head).
Qed.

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

Lemma shallow_frame_focus_valid frame t :
  validpos (plug_frame frame t) [shallow_frame_choice frame] = true.
Proof. destruct frame; reflexivity. Qed.

Lemma shallow_frame_focus_atpos frame t :
  atpos (plug_frame frame t) [shallow_frame_choice frame] = t.
Proof. destruct frame; reflexivity. Qed.

Lemma shallow_frame_focus_below_root frame t :
  posR (exist [shallow_frame_choice frame]
    (shallow_frame_focus_valid frame t)) (root_pos (plug_frame frame t)).
Proof. apply immediate_child_posR. Qed.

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

Lemma shallow_frames_focus_atpos frames t :
  atpos (plug_frames frames t) (shallow_frames_position frames) = t.
Proof.
  induction frames as [|frame rest ih] in t |- *; cbn; [reflexivity|].
  rewrite poscat_atpos, ih. exact (shallow_frame_focus_atpos frame t).
Qed.

Lemma shallow_frames_focus_valid frames t :
  validpos (plug_frames frames t) (shallow_frames_position frames) = true.
Proof.
  induction frames as [|frame rest ih] in t |- *; cbn; [reflexivity|].
  apply poscat_valid.
  - exact (ih (plug_frame frame t)).
  - rewrite shallow_frames_focus_atpos.
    exact (shallow_frame_focus_valid frame t).
Qed.

Lemma shallow_frames_focus_below_root frame rest t :
  posR
    (exist (shallow_frames_position (frame :: rest))
      (shallow_frames_focus_valid (frame :: rest) t))
    (root_pos (plug_frames (frame :: rest) t)).
Proof.
  unfold posR. cbn.
  destruct (shallow_frames_position rest); constructor.
Qed.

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
    store. The view stores the decidable syntax instead, and the loop builds
    the certificate under the squash. Only a redex at the TOP of a side is
    recognized, since a redex under a spine would need the step record. *)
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
(** Eta exposes case and recursive heads at function types. Applications keep
    these signals while eta consumes the result's products; neutral head
    comparison itself does not restart eta. *)
Definition case_side (t : term) : bool :=
  match head t with tCase _ _ _ _ => true | _ => false end.

Definition recursive_side (t : term) : bool :=
  match head t with tFix _ _ | tCoFix _ _ => true | _ => false end.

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
  destruct (record_expand id t u) eqn:expandable;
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

(** At a fixed type, head reduction and descent to a position form a
    lexicographic order.  A head step may expose a new tree of positions;
    position descent keeps the term fixed. *)
Definition focused_term := { t : term & pos t }.

Definition focused_head_position_rel Γ A (x y : focused_term) : Prop :=
  typed_head_step_rel Γ A (projT1 x) (projT1 y) \/
  (projT1 x = projT1 y /\
   positionR (proj1_sig (projT2 x)) (proj1_sig (projT2 y))).

Lemma focused_head_position_well_founded Γ A s
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (nonproof : Sort.is_sprop s = false) :
    well_founded (focused_head_position_rel Γ A).
Proof.
  intros [t p].
  pose proof (typed_head_well_founded Γ A s sorted nonproof t) as head.
  induction head as [t earlier ih] in p |- *.
  induction (posR_Acc t p) as [p children ihp].
  constructor. intros [u q] step.
  destruct step as [step|[same child]].
  - exact (ih u step q).
  - cbn in same, child. subst u. exact (ihp q child).
Qed.

Lemma shallow_step_focused_head Γ A {t u}
    (step : shallow_step Γ t u)
    (typed : ∥ typing Σ Γ t A ∥) (p : pos t) (q : pos u) :
    focused_head_position_rel Γ A (existT _ u q) (existT _ t p).
Proof.
  left. split.
  - sq. constructor. exact
      (ComputationalCertification.computational_derivation_certification
        wfΣ hInj step.(shallow_derivation) A typed).
  - destruct (map_squash fst (shallow_step_sound step typed)) as [h].
    constructor. exact h.
Qed.

Lemma shallow_frames_focused_child Γ A frame rest t :
  focused_head_position_rel Γ A
    (existT _ (plug_frames (frame :: rest) t)
      (exist (shallow_frames_position (frame :: rest))
        (shallow_frames_focus_valid (frame :: rest) t)))
    (existT _ (plug_frames (frame :: rest) t)
      (root_pos (plug_frames (frame :: rest) t))).
Proof.
  right. split; [reflexivity|].
  exact (shallow_frames_focus_below_root frame rest t).
Qed.

(** The two sides can make independent head steps and position descents.
    This is the fixed-context, fixed-type part of the comparison order. *)
Definition focused_pair_rel Γ A
    (x y : focused_term * focused_term) : Prop :=
  focused_head_position_rel Γ A (fst x) (fst y) \/
  (fst x = fst y /\
   focused_head_position_rel Γ A (snd x) (snd y)).

Lemma focused_pair_well_founded Γ A s
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (nonproof : Sort.is_sprop s = false) :
    well_founded (focused_pair_rel Γ A).
Proof.
  intros [left right].
  pose proof (focused_head_position_well_founded Γ A s sorted nonproof left)
    as left_accessible.
  induction left_accessible as [left earlier_left ih_left] in right |- *.
  pose proof (focused_head_position_well_founded Γ A s sorted nonproof right)
    as right_accessible.
  induction right_accessible as [right earlier_right ih_right].
  constructor. intros [left' right'] step.
  destruct step as [step|[same step]].
  - exact (ih_left left' step right').
  - cbn in same. subst left'. exact (ih_right right' step).
Qed.

(** A focus may enter a binder and thereby change its local context and
    comparison type. These are metadata of the position, so their change does
    not reset the order on the enclosing terms. *)
Definition view_focus_metadata := context * term * sort.

Definition certified_view_order Γ A :=
  @comparison_pair_step term (fun t => t) (typed_head_step_rel Γ A)
    view_focus_metadata.

Lemma certified_view_order_well_founded Γ A s
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (nonproof : Sort.is_sprop s = false) :
    well_founded (certified_view_order Γ A).
Proof.
  exact (@comparison_pair_well_founded term (fun t : term => t)
    (typed_head_step_rel Γ A) view_focus_metadata
    (typed_head_well_founded Γ A s sorted nonproof)).
Qed.

Lemma certified_view_order_left_head Γ A {t u}
    (step : shallow_step Γ t u)
    (typed : ∥ typing Σ Γ t A ∥)
    (p : pos t) (q : pos u)
    (before after : view_focus_metadata)
    (right : @located_comparison term (fun t => t)
      view_focus_metadata) :
    certified_view_order Γ A
      ((existT _ u q, after), right)
      ((existT _ t p, before), right).
Proof.
  left. exact (shallow_step_focused_head Γ A step typed p q).
Qed.

Lemma certified_view_order_left_frame Γ A frame rest t
    (before after : view_focus_metadata)
    (right : @located_comparison term (fun t => t)
      view_focus_metadata) :
    certified_view_order Γ A
      ((existT _ (plug_frames (frame :: rest) t)
          (exist (shallow_frames_position (frame :: rest))
            (shallow_frames_focus_valid (frame :: rest) t)), after), right)
      ((existT _ (plug_frames (frame :: rest) t)
          (root_pos (plug_frames (frame :: rest) t)), before), right).
Proof.
  left. exact (shallow_frames_focused_child Γ A frame rest t).
Qed.

Definition transparent_typed_head_accessible Γ A s
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (nonproof : Sort.is_sprop s = false) t :
    Acc (typed_head_step_rel Γ A) t :=
  Acc_intro_generator 1000 (typed_head_well_founded Γ A s sorted nonproof) t.

(** Retain the caller's translated terms in error reports after head reduction. *)
Definition original_error t u (e : conversion_error) : conversion_error :=
  {| error_left := trans t; error_right := trans u;
     error_left_normal := e.(error_left_normal);
     error_right_normal := e.(error_right_normal) |}.

(** ** A telescope walked with the two substitutions it builds

    This is the walk without the restriction the one above carries. The state
    is the DECLARED telescope together with the prefix already consumed and the
    two substitutions built from the two argument lists, related by
    [conv_subslet2]. Each side's head type is read off its own substitution, so
    the two tails stay where they are and only the right endpoint's HEAD is
    moved, by the substitution congruence along the relation the earlier
    comparisons built. The relation is extended by each step's own comparison.

    The measure is fuel again: the telescope is consumed one declaration at a
    time, but what the recursion passes is a substituted telescope. *)
Section PrefixWalk.
Context (Γ : context).

Definition prefix_comparator : Type :=
  forall a b B sB, ∥ typing Σ Γ a B ∥ -> ∥ typing Σ Γ b B ∥ ->
    ∥ typing Σ Γ B (tSort sB) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv a b B ∥).

Fixpoint isconv_prefix (compare : prefix_comparator) (fuel : nat)
    (Δ tel : context) (s s' args args' : list term)
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hwf : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ∥)
    {struct fuel} :
    option (∥ cumul_ctx_inst (typed_cumul (Σ := Σ))
      Γ args args' (subst_telescope s 0 tel) ∥).
Proof.
  destruct fuel as [|fuel]; [exact None|].
  destruct tel as [|decl tel].
  - exact (Some (cumul_ctx_inst_done hleft hright)).
  - pose proof (hleftc := ctx_inst_cons_move hleft).
    pose proof (hrightc := ctx_inst_cons_move hright).
    destruct decl as [na [body|] T sd].
    + (* a let consumes no argument and contributes its body on each side *)
      destruct (isconv_prefix compare fuel (Δ ,, vdef na sd body T) tel
        (subst0 s body :: s) (subst0 s' body :: s') args args'
        (prefix_extend_def wfΣ hsub (prefix_head_let hwf))
        (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_def_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_def_tail hrightc))) as [rest|];
        [|exact None].
      refine (Some (cumul_ctx_inst_cons_move _)).
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_def _ _ na sd (subst s 0 body) (subst s 0 T)
        _ _ _ r)).
    + destruct args as [|a args]; [exact None|].
      destruct args' as [|a' args']; [exact None|].
      pose proof (hT := prefix_head_sorted hwf).
      pose proof (ha := ctx_inst_ass_head hleftc).
      destruct (compare a a' (subst s 0 T) sd ha
        (prefix_right_head wfΣ hsub hT (ctx_inst_ass_head hrightc))
        (prefix_left_sorting wfΣ hsub hT)) as [conv|e no]; [|exact None].
      destruct (isconv_prefix compare fuel (Δ ,, vass na sd T) tel
        (a :: s) (a' :: s') args args'
        (prefix_extend hsub ha (ctx_inst_ass_head hrightc) conv)
        (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_ass_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hrightc))) as [rest|];
        [|exact None].
      refine (Some (cumul_ctx_inst_cons_move _)).
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      destruct (prefix_typed_step ha
        (prefix_right_head wfΣ hsub hT (ctx_inst_ass_head hrightc)) conv) as [c].
      exact (sq (cumul_ctx_inst_ass _ _ na sd (subst s 0 T) a a' _ _ _ c r)).
Defined.

(** The walk as a declared telescope's consumer: the prefix is empty and the
    two substitutions start empty, so the two sides' walks are the declared
    one and nothing needs moving yet. *)
Definition isconv_telescope (compare : prefix_comparator) (fuel : nat)
    (tel : context) (args args' : list term)
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥) :
    option (∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥) :=
  option_map cumul_ctx_inst_empty_move
    (isconv_prefix compare fuel [] tel [] [] args args'
      conv_subslet2_empty hwf
      (ctx_inst_empty_move hleft) (ctx_inst_empty_move hright)).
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
Section FixpointDefinitions.
Context (Γ types : context).

Definition definition_comparator : Type :=
  forall a b B sB, ∥ typing Σ (Γ ,,, types) a B ∥ ->
    ∥ typing Σ (Γ ,,, types) b B ∥ ->
    ∥ typing Σ (Γ ,,, types) B (tSort sB) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ (Γ ,,, types) Conv a b B ∥).

(** The first pass: the declared TYPES, compared in the ambient context at
    the sort the LEFT definition stores. Their comparisons are what the two
    blocks' CONTEXTS' relation is built from, so they all have to be in hand
    before any body is looked at. *)
Definition type_comparator : Type :=
  forall a b B sB, ∥ typing Σ Γ a B ∥ -> ∥ typing Σ Γ b B ∥ ->
    ∥ typing Σ Γ B (tSort sB) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv a b B ∥).

Fixpoint isconv_def_types (compare : type_comparator) (ds ds' : mfixpoint)
    (frames : map def_frame ds' = map def_frame ds)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    {struct ds} :
    option (∥ All2 (fun d d' =>
      (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
      × (typing Σ Γ d'.(dtype) (tSort d.(dsort)))
      × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds ds' ∥).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (Some (sq All2_nil)).
  - exact None.
  - exact None.
  - pose proof (ehead := f_equal
      (fun l => match l with [] => def_frame d' | x :: _ => x end) frames).
    pose proof (etail := f_equal
      (fun l => match l with [] => @nil _ | _ :: r => r end) frames).
    cbn in ehead, etail.
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (htype' := def_type_typing (head_squash htypes').1).
    destruct (compare d.(dtype) d'.(dtype) (tSort d.(dsort))
      (Sort.super d.(dsort)) htype (def_type_moved ehead htype')
      (def_sort_typing wfΣ htype)) as [conv|e no]; [|exact None].
    destruct (isconv_def_types compare ds ds' etail (head_squash htypes).2
      (head_squash htypes').2) as [rest|]; [|exact None].
    refine (Some _).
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

Fixpoint isconv_def_bodies
    (compare : definition_comparator Γ (fix_context mfix))
    (ds ds' : mfixpoint)
    (frames : map def_frame ds' = map def_frame ds)
    (relation : ∥ All2 (fun d d' =>
      (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
      × (typing Σ Γ d'.(dtype) (tSort d.(dsort)))
      × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds ds' ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix) Γ) ds ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix') Γ) ds' ∥)
    {struct ds} :
    option (∥ All2 (fun d d' =>
      cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort))
      × cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv d.(dbody) d'.(dbody)
          (lift0 #|fix_context mfix| d.(dtype))
      × d.(rarg) = d'.(rarg)
      × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds ds' ∥).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (Some (sq All2_nil)).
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
    destruct (compare d.(dbody) d'.(dbody)
      (lift0 #|fix_context mfix| d.(dtype)) d.(dsort) hbody
      (def_body_moved wfΣ ehead ccfix hwfix elen htype hbody types
        (def_body_typing (head_squash hbodies').1))
      (def_lifted_sorting wfΣ hbody htype)) as [conv|e no]; [|exact None].
    destruct (isconv_def_bodies compare ds ds' etail
      (all2_head_squash relation).2 (head_squash htypes).2
      (head_squash hbodies).2 (head_squash hbodies').2) as [rest|];
      [|exact None].
    refine (Some _).
    destruct (def_comparison_types ehead types conv) as [c].
    destruct rest as [r].
    exact (sq (All2_cons c r)).
Defined.
End FixpointBodies.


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
    option (∥ cumulSpec0 typing Σ (Γ ,,, Δ) Conv r r' (tSort ps) ∥).
Proof.
  destruct (eqb r' r) eqn:ereturn.
  - exact (Some (same (eqb_eq _ _ ereturn))).
  - destruct (compare r r' (tSort ps) (Sort.super ps) hL hR hs) as [c|_ _].
    + exact (Some c).
    + exact None.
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
    option (∥ ∑ typs, All3 (cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥).
Proof.
  destruct brs as [|br brs]; destruct brs' as [|br' brs'].
  - exact (Some (sq (existT _ [] All3_nil))).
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
      hsort) as [bodies|e no]; [|exact None].
    destruct (isconv_branches compare (S n) ctors brs brs' etail
      (all2i_head_squash hleft).2 (all2i_head_squash hright).2) as [rest|];
      [|exact None].
    refine (Some _).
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
    option (∥ ∑ typs, All3 (cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥).
Proof.
  destruct brs as [|br brs]; destruct brs' as [|br' brs'].
  - exact (Some (sq (existT _ [] All3_nil))).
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
      hsort) as [bodies|e no]; [|exact None].
    destruct (isconv_branches_params compare (S n) ctors brs brs' etail
      (all2i_head_squash hleft).2 (all2i_head_squash hright).2) as [rest|];
      [|exact None].
    refine (Some _).
    destruct (branch_comparison wfΣ ehead bodies hcontext) as [cmp].
    destruct rest as [[typs r]].
    exact (sq (existT _ (_ :: typs) (All3_cons cmp r))).
Defined.
End CaseBranchesParams.


Definition typed_view_comparator : Type :=
  forall Γ t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
    ∥ typing Σ Γ A (tSort s) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).

Definition isconv_view_step (compare : typed_view_comparator)
    (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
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
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
  - (* eta: compare the two applications to a fresh variable *)
    subst A.
      destruct (compare _ _ _ _ _
        (eta_expansion_typing wfΣ hAs ht) (eta_expansion_typing wfΣ hAs hu)
        (eta_codomain wfΣ hAs)) as [bodies|e no].
      * exact (ConvSuccess (eta_fun_conversion wfΣ hAs ht hu bodies)).
      * exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
  - (* congruence: descend into the two applications *)
    subst t u.
      destruct (compare _ _ _ _ _
        (app_domain wfΣ ht) (app_right_domain wfΣ hu sortsA wsA)
        (sort_of_sort_typing (typing_context ht) wsA)) as [domains|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (compare _ _ _ _ _
        (app_codomain wfΣ ht)
        (app_right_codomain wfΣ hu (app_binder wfΣ ht) annots sortsA sortsB wsB domains)
        (sort_of_sort_typing (typing_context (app_codomain wfΣ ht)) wsB))
        as [codomains|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (compare _ _ _ _ _
        (app_head wfΣ ht)
        (app_right_head wfΣ hu (app_binder wfΣ ht) (app_codomain wfΣ ht)
          annots sortsA wsA' sortsB wsB' domains codomains)
        (app_product_sorting wfΣ ht)) as [heads|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (compare _ _ _ _ _
        (app_argument wfΣ ht)
        (app_right_argument wfΣ hu (app_domain wfΣ ht) domains)
        (app_domain wfΣ ht)) as [arguments|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (app_conversion wfΣ ht annots sortsA wsA' sortsB wsB'
        domains codomains heads arguments)).
  - (* congruence: descend into the two products *)
    subst t u.
      destruct (compare _ _ _ _ _
        (prod_domain wfΣ ht) (prod_right_domain wfΣ hu sortsA wsA)
        (sort_of_sort_typing (typing_context ht) wsA)) as [domains|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (compare _ _ _ _ _
        (prod_codomain wfΣ ht)
        (prod_right_codomain wfΣ hu (prod_binder wfΣ ht)
          annots sortsA sortsB wsB domains)
        (sort_of_sort_typing (typing_context (prod_codomain wfΣ ht)) wsB))
        as [codomains|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (prod_conversion wfΣ ht annots sortsA wsA' sortsB wsB'
        domains codomains)).
  - (* record eta: walk parameters and fields together, so a later field's
       type may depend on the earlier fields' comparisons *)
    subst A.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
          compare _ _ _ _ _ ha hb hBs)
        (S #|List.rev (cstr_telescope ind md cd inst)|)
        (List.rev (cstr_telescope ind md cd inst))
        (args ++ PCUICCumulativitySpec.record_projections ind md id inst args t)
        (args ++ PCUICCumulativitySpec.record_projections ind md id inst args u)
        (record_eta_telescope_wf wfΣ declared ht)
        (record_eta_walk wfΣ declared record ht)
        (record_eta_walk wfΣ declared record hu)) as [walk|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (record_eta_conversion_walk wfΣ declared record ht hu walk)).
  - (* congruence: walk the two inductive nodes' arguments *)
    subst t u.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (S #|List.rev (ind_telescope md id inst)|)
        (List.rev (ind_telescope md id inst)) args args'
        (ind_telescope_wf wfΣ declared ht)
        (map_squash snd (ind_node_data wfΣ declared ht))
        (ctx_inst_move (f_equal (@List.rev context_decl) (eq_sym telescopes))
           (map_squash snd (ind_right_data wfΣ family declared hu)))) as [walk|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess
        (ind_conversion wfΣ family declared ht hu instances (map_squash (fun w => cumul_ctx_inst_impl w
          (fun _ _ _ d => d.1)) walk))).
  - (* congruence: walk the two constructor nodes' arguments *)
    subst t u.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (S #|List.rev (cstr_telescope ind md cd inst)|)
        (List.rev (cstr_telescope ind md cd inst)) args args'
        (construct_telescope_wf wfΣ declared ht)
        (map_squash snd (construct_node_data wfΣ declared ht))
        (ctx_inst_move (f_equal (@List.rev context_decl) (eq_sym telescopes))
           (map_squash snd (construct_right_data wfΣ family index declared hu))))
        as [walk|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess
        (construct_conversion wfΣ family index declared ht hu instances (map_squash (fun w => cumul_ctx_inst_impl w
          (fun _ _ _ d => d.1)) walk))).
  - (* congruence: the two lets' definitions, rather than a step that would
       copy them into every occurrence of the bound variable *)
    subst t u.
      destruct (compare _ _ _ _ _
        (letin_type_typing wfΣ ht)
        (letin_right_type_typing wfΣ esort hu)
        (letin_type_sorting wfΣ ht)) as [types|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (compare _ _ _ _ _
        (letin_definition_typing wfΣ ht)
        (letin_right_definition_moved wfΣ esort ht hu types)
        (letin_type_typing wfΣ ht)) as [defs|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (letin_conversion wfΣ ename esort ebody ecodom ht hu
        defs types)).
  - (* congruence: the two matches differ only in the scrutinee *)
    subst t u.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (S #|List.rev (ind_telescope md id p.(puinst))|)
        (List.rev (ind_telescope md id p.(puinst)))
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (case_telescope_wf wfΣ declared ht)
        (case_parameters wfΣ declared ht)
        (case_right_parameters wfΣ einfo (pred_frame_inst eframe) declared hu))
        as [indices|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (compare _ _ _ _ _
        (case_scrutinee wfΣ declared ht)
        (case_right_scrutinee_moved wfΣ einfo (pred_frame_inst eframe)
          declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices))
        (case_scrutinee_sorting wfΣ declared ht)) as [scrutinees|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_return Γ (case_predicate_context ci.(ci_ind) md id p)
        p.(psort) p.(preturn) p'.(preturn)
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (fun e => case_returns_refl wfΣ e declared ht)
        (case_return wfΣ declared ht)
        (case_right_return wfΣ einfo eframe declared hu)
        (case_return_sorting wfΣ declared ht)) as [returns|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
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
        (case_right_branches wfΣ einfo declared hu)) as [branches|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (case_node_conversion wfΣ einfo eframe
        declared ht hu indices scrutinees returns branches)).
  - (* congruence: the two predicates' PARAMETERS differ, which moves their
       contexts; the branches are the same list *)
    subst t u.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (S #|List.rev (ind_telescope md id p.(puinst))|)
        (List.rev (ind_telescope md id p.(puinst)))
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (case_telescope_wf wfΣ declared ht)
        (case_parameters wfΣ declared ht)
        (case_right_parameters wfΣ einfo einst declared hu)) as [indices|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (compare _ _ _ _ _
        (case_scrutinee wfΣ declared ht)
        (case_right_scrutinee_moved wfΣ einfo einst declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices))
        (case_scrutinee_sorting wfΣ declared ht)) as [scrutinees|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_return Γ (case_predicate_context ci.(ci_ind) md id p)
        p.(psort) p.(preturn) p'.(preturn)
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (fun e => case_returns_refl wfΣ e declared ht)
        (case_return wfΣ declared ht)
        (case_right_return_frame wfΣ einfo einst esorts declared ht hu indices)
        (case_return_sorting wfΣ declared ht)) as [returns|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (case_frame_node_conversion wfΣ einfo einst esorts
        declared ht hu indices scrutinees returns
        (case_branches_same wfΣ ebrs declared ht))).
  - (* congruence: the PARAMETERS differ and the return reads nothing of the
       predicate's context, so the branch BODIES are walked too *)
    subst t u.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (S #|List.rev (ind_telescope md id p.(puinst))|)
        (List.rev (ind_telescope md id p.(puinst)))
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (case_telescope_wf wfΣ declared ht)
        (case_parameters wfΣ declared ht)
        (case_right_parameters wfΣ einfo einst declared hu)) as [indices|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (compare _ _ _ _ _
        (case_scrutinee wfΣ declared ht)
        (case_right_scrutinee_moved wfΣ einfo einst declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices))
        (case_scrutinee_sorting wfΣ declared ht)) as [scrutinees|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_return Γ (case_predicate_context ci.(ci_ind) md id p)
        p.(psort) p.(preturn) p'.(preturn)
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (fun e => case_returns_refl wfΣ e declared ht)
        (case_return wfΣ declared ht)
        (case_right_return_frame wfΣ einfo einst esorts declared ht hu indices)
        (case_return_sorting wfΣ declared ht)) as [returns|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_branches_params Γ ci md id p p' c c' brs brs' A
        einst esorts ht (case_node_moved einfo hu) indices returns
        (fun Δ a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        0 id.(ind_ctors) brs brs' ebranches
        (case_branches_declared declared
          (case_branches_judgements (map_squash (fun d => d.2.2.2)
            (case_node_data wfΣ declared ht))))
        (case_right_branches wfΣ einfo declared hu)) as [branches|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (case_frame_node_conversion wfΣ einfo einst esorts
        declared ht hu indices scrutinees returns branches)).
  - (* congruence: walk a projection's parameters, then its scrutinee *)
    subst t u.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        (S #|List.rev (subst_instance inst md.(ind_params))|)
        (List.rev (subst_instance inst md.(ind_params))) pars pars'
        (proj_telescope_wf wfΣ declared ht)
        (map_squash (fun d => d.2.2.2.1) (proj_node_data wfΣ declared ht))
        (map_squash (fun d => d.2.2)
          (proj_right_data wfΣ family einst declared hu))) as [walk|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (compare _ _ _ _ _
        (proj_scrutinee wfΣ declared ht)
        (proj_right_scrutinee wfΣ family einst declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk))
        (proj_scrutinee_sorting wfΣ declared ht)) as [scrutinees|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (proj_conversion wfΣ family einst declared ht hu
        sorts ws' (map_squash (fun w => cumul_ctx_inst_impl w
          (fun _ _ _ d => d.1)) walk) scrutinees)).
  - (* congruence: one constant at two instances the constraints identify *)
    subst t u.
    exact (ConvSuccess (const_conversion wfΣ family declared ht hu instances)).
  - (* congruence: the two blocks' declared TYPES, then their bodies *)
    subst t u.
      destruct (isconv_def_types Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        mfix mfix' frames
        (map_squash fst (fix_block_data wfΣ ht))
        (map_squash fst (fix_block_data_at wfΣ eidx hu))) as [relation|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_def_bodies Γ mfix mfix'
        (fix_contexts_conv wfΣ (fix_block_context_wf wfΣ ht) relation)
        (fix_block_context_wf wfΣ ht) (frames_fix_context_length frames)
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        mfix mfix' frames relation
        (map_squash fst (fix_block_data wfΣ ht))
        (map_squash snd (fix_block_data wfΣ ht))
        (map_squash snd (fix_block_data_at wfΣ eidx hu))) as [defs|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (fix_conversion wfΣ eidx ht hu defs)).
  - (* congruence: the same for a cofixpoint block *)
    subst t u.
      destruct (isconv_def_types Γ
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        mfix mfix' frames
        (map_squash fst (cofix_block_data wfΣ ht))
        (map_squash fst (cofix_block_data_at wfΣ eidx hu))) as [relation|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_def_bodies Γ mfix mfix'
        (fix_contexts_conv wfΣ (cofix_block_context_wf wfΣ ht) relation)
        (cofix_block_context_wf wfΣ ht) (frames_fix_context_length frames)
        (fun a b B sB ha hb hBs =>
           compare _ _ _ _ _ ha hb hBs)
        mfix mfix' frames relation
        (map_squash fst (cofix_block_data wfΣ ht))
        (map_squash snd (cofix_block_data wfΣ ht))
        (map_squash snd (cofix_block_data_at wfΣ eidx hu))) as [defs|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (cofix_conversion wfΣ eidx ht hu defs)).
  - exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
Defined.

(** Head reduction carries its operational evidence propositionally. This
    also permits projection iota, whose typing evidence comes from [wfΣ]. *)
Definition projection_head_certificate {Γ p inst pars s ind inst' args arg A}
    (family : ind = p.(proj_ind))
    (selected : nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg)
    (instances : normal_form_eqb Σ (normal_instance inst) (normal_instance inst') = true)
    (typed : ∥ typing Σ Γ (tProj p inst pars s (tConstruct ind 0 inst' args)) A ∥) :
    ∥ C.whred1 Σ Γ (tProj p inst pars s (tConstruct ind 0 inst' args)) arg ∥.
Proof.
  sq. subst ind.
  exact (ComputationalCertification.computational_derivation_certification
    wfΣ hInj (dn_proj Σ Γ p inst pars s args inst' arg selected instances) A typed).
Qed.

Definition view_head_step {Γ A} (t : term) (typed : ∥ typing Σ Γ t A ∥) :
    option ({ u : term & ∥ C.whred1 Σ Γ t u ∥ *
      ∥ typing Σ Γ u A * cumulSpec0 typing Σ Γ Conv t u A ∥ }).
Proof.
  destruct (shallow_head_step Γ t) as [[u step]|].
  - refine (Some (existT _ u (_, shallow_step_sound step typed))).
    sq. exact (ComputationalCertification.computational_derivation_certification
      wfΣ hInj step.(shallow_derivation) A typed).
  - refine (match t as t0 return ∥ typing Σ Γ t0 A ∥ ->
      option ({ u : term & ∥ C.whred1 Σ Γ t0 u ∥ *
        ∥ typing Σ Γ u A * cumulSpec0 typing Σ Γ Conv t0 u A ∥ }) with
    | tProj p inst pars s (tConstruct ind k inst' args) => fun typed => _
    | _ => fun _ => None
    end typed).
    destruct (eq_dec ind p.(proj_ind)) as [family|]; [|exact None].
    destruct k as [|k]; [|exact None].
    destruct (nth_error args (p.(proj_npars) + p.(proj_arg))) as [arg|]
      eqn:selected; [|exact None].
    destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
      eqn:instances; [|exact None].
    exact (Some (existT _ arg
      (projection_head_certificate family selected instances typed,
       proj_iota_reduct wfΣ hInj family selected instances typed))).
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

(** Check reflexivity after each contraction, before attempting another
    lookup or unfolding. Both reduction directions use certified accessibility. *)
Fixpoint compare_head_pair (compare : typed_view_comparator)
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥)
    (accessible : Acc (view_head_pair_rel Γ A) (t, u)) {struct accessible} :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct accessible as [later].
  destruct (eq_dec t u) as [same|different].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - destruct (view_head_step t ht) as [[t' [step judgement]]|].
    + pose (ht' := map_squash fst judgement).
      assert (lower : view_head_pair_rel Γ A (t', u) (t, u)).
      { left. split; [destruct step as [h]|destruct ht' as [h]];
          constructor; exact h. }
      destruct (@compare_head_pair compare Γ t' u A s ht' hu hAs
        (later (t', u) lower)) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact judgement.2|exact yes].
      * refine (ConvError (original_error t u e) _).
        intro converted. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) judgement.1)
          | |exact converted]. now apply cumul_Sym.
    + destruct (view_head_step u hu) as [[u' [step judgement]]|].
      * pose (hu' := map_squash fst judgement).
        assert (lower : view_head_pair_rel Γ A (t, u') (t, u)).
        { right. split; [reflexivity|].
          split; [destruct step as [h]|destruct hu' as [h]];
            constructor; exact h. }
        destruct (@compare_head_pair compare Γ t u' A s ht hu' hAs
          (later (t, u') lower)) as [yes|e no].
        -- apply ConvSuccess. sq.
           eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
             |exact yes|]. now apply cumul_Sym.
        -- refine (ConvError (original_error t u e) _).
           intro converted. apply no. sq.
           eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
             |exact converted|exact judgement.2].
      * exact (compare Γ t u A s ht hu hAs).
Defined.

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

(** Retain the left reduction path for the certificate descent proof. *)
Fixpoint compare_head_pair_retained Γ source A s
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
  - destruct (projection_pair_right_step t u hu) as [[u' [step judgement]]|].
    + pose (hu' := map_squash fst judgement).
      assert (lower : view_head_pair_rel Γ A (t, u') (t, u)).
      { right. split; [reflexivity|].
        split; [destruct step as [h]|destruct hu' as [h]];
          constructor; exact h. }
      destruct (@compare_head_pair_retained Γ source A s compare t u' ht hu' hAs trace
        (later (t, u') lower)) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact yes|]. now apply cumul_Sym.
      * refine (ConvError (original_error t u e) _).
        intro converted. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact converted|exact judgement.2].
    + destruct (view_head_step t ht) as [[t' [step judgement]]|].
      * pose (ht' := map_squash fst judgement).
        assert (lower : view_head_pair_rel Γ A (t', u) (t, u)).
        { left. split; [destruct step as [h]|destruct ht' as [h]];
            constructor; exact h. }
        assert (trace' : ∥ C.whred Σ Γ source t' ∥).
        { sq. exact (PCUICNormalComplete.whred_trans trace
            (C.dn_red_step Σ Γ t t' t' step (C.dn_red_refl Σ Γ t'))). }
        destruct (@compare_head_pair_retained Γ source A s compare t' u ht' hu hAs trace'
          (later (t', u) lower)) as [yes|e no].
        -- apply ConvSuccess. sq.
          eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
            |exact judgement.2|exact yes].
        -- refine (ConvError (original_error t u e) _).
          intro converted. apply no. sq.
          eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) judgement.1)
            | |exact converted]. now apply cumul_Sym.
      * destruct (view_head_step u hu) as [[u' [step judgement]]|].
        -- pose (hu' := map_squash fst judgement).
          assert (lower : view_head_pair_rel Γ A (t, u') (t, u)).
          { right. split; [reflexivity|].
            split; [destruct step as [h]|destruct hu' as [h]];
              constructor; exact h. }
          destruct (@compare_head_pair_retained Γ source A s compare t u' ht hu' hAs trace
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
    + exact (compare_head_pair compare ht hu hAs
        (Acc_intro_generator 1000
          (view_head_pair_well_founded Γ A s hAs proof_sort) (t, u))).
Defined.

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

(** The structural fallback supports views whose requests have not yet been
    connected to retained premises, such as comparisons at an unexposed type head. *)
Definition view_problem_size (p : view_problem) : nat :=
  Nat.max (size p.(problem_left)) (size p.(problem_right)).

Definition view_problem_lt (p q : view_problem) : Prop :=
  view_problem_size p < view_problem_size q.

Lemma view_problem_well_founded : well_founded view_problem_lt.
Proof. exact (well_founded_ltof _ view_problem_size). Qed.

Definition view_problem_result (p : view_problem) : Type :=
  conversion_result (∥ cumulSpec0 typing Σ p.(problem_context) Conv
    p.(problem_left) p.(problem_right) p.(problem_type) ∥).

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

Lemma retained_args_cons_move p Γ prefix decl tel args :
  retained_args_covered p Γ args (subst_telescope prefix 0 (decl :: tel)) ->
  retained_args_covered p Γ args
    (map_decl (subst prefix 0) decl :: subst_telescope prefix 1 tel).
Proof. rewrite <- subst_telescope_cons. exact (fun h => h). Qed.

Lemma retained_args_prefix_move p Γ a prefix tel args :
  retained_args_covered p Γ args
    (subst_telescope [a] 0 (subst_telescope prefix 1 tel)) ->
  retained_args_covered p Γ args (subst_telescope (a :: prefix) 0 tel).
Proof.
  pose proof (e := subst_app_telescope [a] prefix 0 tel). cbn in e.
  rewrite e. exact (fun h => h).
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

Lemma retained_value_head Γ t t' A s n nA
    (normal : C.deep_normal Σ Γ t n A nA s)
    (nonproof : Sort.is_sprop s = false)
    (type_value : PCUICNormalComplete.value_former A = true)
    (reduction : ∥ C.whred Σ Γ t t' ∥) (head : ∥ C.whnf Σ Γ t' ∥) :
  exists endpoint : C.deep_normal_whnf Σ Γ t' n A nA s,
    comparison_certificate_lt (pack_comparison_certificate endpoint)
      (pack_comparison_certificate normal).
Proof.
  sq. unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
  depelim normal1.
  pose proof (PCUICNormalComplete.red_from_value_former Γ A A'
    type_value normal1_1) as same_type. subst A'.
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
    normal nonproof eq_refl reduction (sq (C.dn_whnf_ind Σ Γ ind inst args)))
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
    normal nonproof eq_refl reduction (sq (C.dn_whnf_prod Σ Γ na sa sb dom cod)))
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

Definition application_request_component Γ na sa sb dom cod f arg (q : view_problem) : Prop :=
  (q.(problem_kind), q.(problem_context), q.(problem_left)) = (CompareNeutral, Γ, f)
  \/ (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
      (CompareValue, Γ, dom, tSort sa)
  \/ (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type)) =
      (CompareValue, Γ ,, vass na sa dom, cod, tSort sb)
  \/ (q.(problem_kind), q.(problem_context), q.(problem_left), q.(problem_type), q.(problem_sort)) =
      (CompareValue, Γ, arg, dom, sa).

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
    (type_value : PCUICNormalComplete.value_former A = true)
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
      PCUICNormalComplete.value_former p.(problem_type) = true)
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
      PCUICNormalComplete.value_former p.(problem_type) = true)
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
      PCUICNormalComplete.value_former parent.(problem_type) = true)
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
      PCUICNormalComplete.value_former parent.(problem_type) = true)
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
      PCUICNormalComplete.value_former parent.(problem_type) = true)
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
    (type_value : parent.(problem_kind) = CompareValue -> PCUICNormalComplete.value_former parent.(problem_type) = true)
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
    (type_value : PCUICNormalComplete.value_former parent.(problem_type) = true)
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
    (tInd ind result_inst params) s n nA normal nonproof eq_refl reduction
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

Fixpoint isconv_retained_prefix Γ (parent : view_problem)
    (supported : view_problem_supported parent)
    (later : forall q, view_problem_retained_lt q parent -> view_problem_result q)
    (fuel : nat)
    (Δ tel : context) (s s' args args' : list term)
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hwf : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ∥)
    (covered : retained_args_covered parent Γ args (subst_telescope s 0 tel))
    {struct fuel} :
    option (∥ cumul_ctx_inst (typed_cumul (Σ := Σ))
      Γ args args' (subst_telescope s 0 tel) ∥).
Proof.
  destruct fuel as [|fuel]; [exact None|].
  destruct tel as [|decl tel].
  - exact (Some (cumul_ctx_inst_done hleft hright)).
  - pose proof (hleftc := ctx_inst_cons_move hleft).
    pose proof (hrightc := ctx_inst_cons_move hright).
    pose proof (coveredc := retained_args_cons_move parent Γ s decl tel args covered).
    destruct decl as [na [body|] T sd].
    + (* a let consumes no argument and contributes its body on each side *)
      destruct (isconv_retained_prefix Γ parent supported later fuel (Δ ,, vdef na sd body T) tel
        (subst0 s body :: s) (subst0 s' body :: s') args args'
        (prefix_extend_def wfΣ hsub (prefix_head_let hwf))
        (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_def_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_def_tail hrightc))
        (retained_args_prefix_move parent Γ (subst0 s body) s tel args
          (retained_args_def_tail parent Γ na sd (subst0 s T) (subst0 s body)
            args (subst_telescope s 1 tel) coveredc))) as [rest|];
        [|exact None].
      refine (Some (cumul_ctx_inst_cons_move _)).
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_def _ _ na sd (subst s 0 body) (subst s 0 T)
        _ _ _ r)).
    + destruct args as [|a args]; [exact None|].
      destruct args' as [|a' args']; [exact None|].
      pose proof (hT := prefix_head_sorted hwf).
      pose proof (ha := ctx_inst_ass_head hleftc).
      pose (q := {| problem_context := Γ; problem_left := a; problem_right := a';
        problem_type := subst s 0 T; problem_kind := CompareValue; problem_sort := sd;
        problem_left_typed := ha;
        problem_right_typed := prefix_right_head wfΣ hsub hT (ctx_inst_ass_head hrightc);
        problem_type_sorted := prefix_left_sorting wfΣ hsub hT |}).
      destruct (later q (retained_args_head parent Γ na sd (subst0 s T)
        a args (subst_telescope s 1 tel) coveredc supported q eq_refl)) as [conv|e no]; [|exact None].
      destruct (isconv_retained_prefix Γ parent supported later fuel (Δ ,, vass na sd T) tel
        (a :: s) (a' :: s') args args'
        (prefix_extend hsub ha (ctx_inst_ass_head hrightc) conv)
        (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_ass_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hrightc))
        (retained_args_prefix_move parent Γ a s tel args
          (retained_args_ass_tail parent Γ na sd (subst0 s T) a args
            (subst_telescope s 1 tel) coveredc))) as [rest|];
        [|exact None].
      refine (Some (cumul_ctx_inst_cons_move _)).
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      destruct (prefix_typed_step ha
        (prefix_right_head wfΣ hsub hT (ctx_inst_ass_head hrightc)) conv) as [c].
      exact (sq (cumul_ctx_inst_ass _ _ na sd (subst s 0 T) a a' _ _ _ c r)).
Defined.

Definition isconv_retained_telescope Γ (parent : view_problem)
    (supported : view_problem_supported parent)
    (later : forall q, view_problem_retained_lt q parent -> view_problem_result q)
    (tel : context) (args args' : list term)
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
    (covered : retained_args_covered parent Γ args tel) :
    option (∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥).
Proof.
  refine (option_map cumul_ctx_inst_empty_move
    (isconv_retained_prefix Γ parent supported later (S #|tel|) [] tel [] [] args args'
      conv_subslet2_empty hwf (ctx_inst_empty_move hleft) (ctx_inst_empty_move hright) _)).
  rewrite subst_telescope_empty. exact covered.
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
          | right _ => isconv_term wfΣ hInj hNorm hComparison normalize ht' hu' hAs'
          end) ht hu hAs) : typed_view_comparator).
  exact (isconv_view_step compare normalize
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

Fixpoint isconv_retained_def_types Γ Ξ parent
    (supported : view_problem_supported parent)
    (later : forall q, view_problem_retained_lt q parent -> view_problem_result q)
    (ds ds' : mfixpoint) (covered : retained_mfix_covered parent Γ Ξ ds)
    (frames : map def_frame ds' = map def_frame ds)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    {struct ds} :
    option (∥ All2 (fun d d' =>
      (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
      × (typing Σ Γ d'.(dtype) (tSort d.(dsort)))
      × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds ds' ∥).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (Some (sq All2_nil)).
  - exact None.
  - exact None.
  - pose proof (ehead := f_equal
      (fun l => match l with [] => def_frame d' | x :: _ => x end) frames).
    pose proof (etail := f_equal
      (fun l => match l with [] => @nil _ | _ :: r => r end) frames).
    cbn in ehead, etail.
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (htype' := def_type_typing (head_squash htypes').1).
    pose (q := {| problem_context := Γ; problem_left := d.(dtype); problem_right := d'.(dtype);
      problem_type := tSort d.(dsort); problem_sort := Sort.super d.(dsort); problem_kind := CompareValue;
      problem_left_typed := htype; problem_right_typed := def_type_moved ehead htype';
      problem_type_sorted := def_sort_typing wfΣ htype |}).
    destruct (later q (retained_mfix_type_lower parent Γ Ξ d ds q supported covered eq_refl)) as [conv|e no]; [|exact None].
    destruct (isconv_retained_def_types Γ Ξ parent supported later ds ds'
      (retained_mfix_tail parent Γ Ξ d ds covered) etail (head_squash htypes).2
      (head_squash htypes').2) as [rest|]; [|exact None].
    refine (Some _).
    destruct (def_type_relation ehead conv htype') as [c].
    destruct rest as [r].
    exact (sq (All2_cons c r)).
Defined.

Fixpoint isconv_retained_def_bodies Γ mfix mfix' parent
    (supported : view_problem_supported parent)
    (later : forall q, view_problem_retained_lt q parent -> view_problem_result q)
    (ccfix : ∥ cumul_ctx Σ (Γ ,,, fix_context mfix) (Γ ,,, fix_context mfix') ∥)
    (hwfix : ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥)
    (elen : #|fix_context mfix'| = #|fix_context mfix|)
    (ds ds' : mfixpoint)
    (covered : retained_mfix_covered parent Γ (fix_context mfix) ds)
    (frames : map def_frame ds' = map def_frame ds)
    (relation : ∥ All2 (fun d d' =>
      (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
      × (typing Σ Γ d'.(dtype) (tSort d.(dsort)))
      × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds ds' ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix) Γ) ds ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix') Γ) ds' ∥)
    {struct ds} :
    option (∥ All2 (fun d d' =>
      cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort))
      × cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv d.(dbody) d'.(dbody)
          (lift0 #|fix_context mfix| d.(dtype))
      × d.(rarg) = d'.(rarg)
      × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds ds' ∥).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (Some (sq All2_nil)).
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
    pose (q := {| problem_context := Γ ,,, fix_context mfix;
      problem_left := d.(dbody); problem_right := d'.(dbody);
      problem_type := lift0 #|fix_context mfix| d.(dtype); problem_sort := d.(dsort);
      problem_kind := CompareValue; problem_left_typed := hbody;
      problem_right_typed := def_body_moved wfΣ ehead ccfix hwfix elen htype hbody types
        (def_body_typing (head_squash hbodies').1);
      problem_type_sorted := def_lifted_sorting wfΣ hbody htype |}).
    destruct (later q (retained_mfix_body_lower parent Γ (fix_context mfix) d ds q
      supported covered eq_refl)) as [conv|e no]; [|exact None].
    destruct (isconv_retained_def_bodies Γ mfix mfix' parent supported later ccfix hwfix elen ds ds'
      (retained_mfix_tail parent Γ (fix_context mfix) d ds covered) etail
      (all2_head_squash relation).2 (head_squash htypes).2
      (head_squash hbodies).2 (head_squash hbodies').2) as [rest|];
      [|exact None].
    refine (Some _).
    destruct (def_comparison_types ehead types conv) as [c].
    destruct rest as [r].
    exact (sq (All2_cons c r)).
Defined.

Definition compare_recursive_block (normalize : normalization_function (Σ := Σ)) parent
    (later : forall q, view_problem_retained_lt q parent -> view_problem_result q)
    (supported : view_problem_supported parent) Γ ds args
    (covered : recursive_walks_covered parent Γ ds args) : type_comparator Γ.
Proof.
  intros t u A s ht hu hAs.
  pose (fallback := isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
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
      destruct (isconv_retained_def_types Γ (fix_context v_mfix) parent supported later
        v_mfix v_mfix' defs_covered v_frames
        (map_squash fst (fix_block_data wfΣ ht))
        (map_squash fst (fix_block_data_at wfΣ v_eidx hu))) as [relation|];
        [|exact (fallback)].
      destruct (isconv_retained_def_bodies Γ v_mfix v_mfix' parent supported later
        (fix_contexts_conv wfΣ (fix_block_context_wf wfΣ ht) relation)
        (fix_block_context_wf wfΣ ht) (frames_fix_context_length v_frames)
        v_mfix v_mfix' defs_covered v_frames relation
        (map_squash fst (fix_block_data wfΣ ht))
        (map_squash snd (fix_block_data wfΣ ht))
        (map_squash snd (fix_block_data_at wfΣ v_eidx hu))) as [defs|];
        [|exact (fallback)].
      exact (ConvSuccess (fix_conversion wfΣ v_eidx ht hu defs)).
  - (* congruence: the same for a cofixpoint block *)
    subst t u.
      destruct (eqb (tFix v_mfix 0) (tFix ds 0)) eqn:equal_block; [|exact fallback].
      assert (same : v_mfix = ds).
      { pose proof (eqb_eq _ _ equal_block) as same_head. noconf same_head. reflexivity. }
      assert (defs_covered : retained_mfix_covered parent Γ (fix_context v_mfix) v_mfix).
      { intros certificate represented. rewrite same. exact (proj1 (covered certificate represented)). }
      destruct (isconv_retained_def_types Γ (fix_context v_mfix) parent supported later
        v_mfix v_mfix' defs_covered v_frames
        (map_squash fst (cofix_block_data wfΣ ht))
        (map_squash fst (cofix_block_data_at wfΣ v_eidx hu))) as [relation|];
        [|exact (fallback)].
      destruct (isconv_retained_def_bodies Γ v_mfix v_mfix' parent supported later
        (fix_contexts_conv wfΣ (cofix_block_context_wf wfΣ ht) relation)
        (cofix_block_context_wf wfΣ ht) (frames_fix_context_length v_frames)
        v_mfix v_mfix' defs_covered v_frames relation
        (map_squash fst (cofix_block_data wfΣ ht))
        (map_squash snd (cofix_block_data wfΣ ht))
        (map_squash snd (cofix_block_data_at wfΣ v_eidx hu))) as [defs|];
        [|exact (fallback)].
      exact (ConvSuccess (cofix_conversion wfΣ v_eidx ht hu defs)).
Defined.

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
    (compareA : recursive_argument_comparator Γ args) (block : type_comparator Γ)
    (t u A : term) s (included : forall a, List.In a (arguments t) -> List.In a args)
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) {struct t} :
    option (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (Some (reflexivity_conversion ht same)).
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
        (sort_of_sort_typing (typing_context ht) wsA)) as [domains|e no]; [|exact None].
      destruct (compareC annot u2 member
        (app_codomain wfΣ ht)
        (app_right_codomain wfΣ hu (app_binder wfΣ ht) annots sortsA sortsB wsB domains)
        (sort_of_sort_typing (typing_context (app_codomain wfΣ ht)) wsB))
        as [codomains|e no]; [|exact None].
      destruct (compare_recursive_spine Γ args compareD compareC compareA block t3 u3 (tProd na sA sB t1 t2)
        (Sort.sort_of_product sA sB) prefix
        (app_head wfΣ ht)
        (app_right_head wfΣ hu (app_binder wfΣ ht) (app_codomain wfΣ ht)
          annots sortsA wsA' sortsB wsB' domains codomains)
        (app_product_sorting wfΣ ht)) as [heads|]; [|exact None].
      destruct (compareA annot u4 member (app_argument wfΣ ht)
        (app_right_argument wfΣ hu (app_domain wfΣ ht) domains)
        (app_domain wfΣ ht)) as [arguments|e no]; [|exact None].
      exact (Some (app_conversion wfΣ ht annots sortsA wsA' sortsB wsB'
        domains codomains heads arguments)).
    + destruct (block (tFix mfix idx) u A s ht hu hAs) as [yes|e no];
        [exact (Some yes)|exact None].
    + destruct (block (tCoFix mfix idx) u A s ht hu hAs) as [yes|e no];
        [exact (Some yes)|exact None].
Defined.

Definition isconv_retained_recursive_step
    (normalize : normalization_function (Σ := Σ)) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> view_problem_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (type_value : p.(problem_kind) = CompareValue -> PCUICNormalComplete.value_former p.(problem_type) = true)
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
      (compare_recursive_block normalize p later supported p.(problem_context) mfix args covered)
      left right p.(problem_type) p.(problem_sort) included hl hr p.(problem_type_sorted)) as [yes|].
    + exact (ConvSuccess yes).
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize hl hr p.(problem_type_sorted)).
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
      (compare_recursive_block normalize p later supported p.(problem_context) mfix args covered)
      left right p.(problem_type) p.(problem_sort) included hl hr p.(problem_type_sorted)) as [yes|].
    + exact (ConvSuccess yes).
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize hl hr p.(problem_type_sorted)).
Defined.

Definition isconv_retained_neutral_step
    (normalize : normalization_function (Σ := Σ)) (p : view_problem)
    (later : forall q, view_problem_retained_lt q p -> view_problem_result q)
    (supported : view_problem_supported p)
    (nonproof : Sort.is_sprop p.(problem_sort) = false)
    (type_value : p.(problem_kind) = CompareValue -> PCUICNormalComplete.value_former p.(problem_type) = true)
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
  pose (fallback := isconv_view_well_founded normalize Γ left right A s hl hr hAs).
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
    end then idtac else exact fallback.
  - subst left right.
  destruct (C.isFixApp v_f) eqn:nonfix; [exact fallback|].
  destruct (retained_neutral_head_typed (tApp v_na v_sA v_sB v_dom v_cod v_f v_a) hl)
    as [neutral|]; [|exact fallback].
  pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := A; problem_sort := s; problem_kind := kind;
    problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
  pose (select := retained_application_components parent v_na v_sA v_sB v_dom v_cod v_f v_a
    nonproof trace neutral nonfix type_value nonfunction nonrecord supported).
  pose (qD := {| problem_context := Γ; problem_left := v_dom; problem_right := v_dom';
    problem_type := tSort v_sA; problem_sort := Sort.super v_sA; problem_kind := CompareValue;
    problem_left_typed := app_domain wfΣ hl;
    problem_right_typed := app_right_domain wfΣ hr v_sortsA v_wsA;
    problem_type_sorted := sort_of_sort_typing (typing_context hl) v_wsA |}).
  destruct (later qD (select qD ltac:(right; left; reflexivity))) as [domains|e no]; [|exact fallback].
  pose (qC := {| problem_context := Γ ,, vass v_na v_sA v_dom;
    problem_left := v_cod; problem_right := v_cod';
    problem_type := tSort v_sB; problem_sort := Sort.super v_sB; problem_kind := CompareValue;
    problem_left_typed := app_codomain wfΣ hl;
    problem_right_typed := app_right_codomain wfΣ hr (app_binder wfΣ hl) v_annots
      v_sortsA v_sortsB v_wsB domains;
    problem_type_sorted := sort_of_sort_typing (typing_context (app_codomain wfΣ hl)) v_wsB |}).
  destruct (later qC (select qC ltac:(right; right; left; reflexivity))) as [codomains|e no]; [|exact fallback].
  pose (qH := {| problem_context := Γ; problem_left := v_f; problem_right := v_f';
    problem_type := tProd v_na v_sA v_sB v_dom v_cod;
    problem_sort := Sort.sort_of_product v_sA v_sB; problem_kind := CompareNeutral;
    problem_left_typed := app_head wfΣ hl;
    problem_right_typed := app_right_head wfΣ hr (app_binder wfΣ hl) (app_codomain wfΣ hl)
      v_annots v_sortsA v_wsA' v_sortsB v_wsB' domains codomains;
    problem_type_sorted := app_product_sorting wfΣ hl |}).
  destruct (later qH (select qH ltac:(left; reflexivity))) as [heads|e no]; [|exact fallback].
  pose (qA := {| problem_context := Γ; problem_left := v_a; problem_right := v_a';
    problem_type := v_dom; problem_sort := v_sA; problem_kind := CompareValue;
    problem_left_typed := app_argument wfΣ hl;
    problem_right_typed := app_right_argument wfΣ hr (app_domain wfΣ hl) domains;
    problem_type_sorted := app_domain wfΣ hl |}).
  destruct (later qA (select qA ltac:(right; right; right; reflexivity))) as [arguments|e no]; [|exact fallback].
  exact (ConvSuccess (app_conversion wfΣ hl v_annots v_sortsA v_wsA' v_sortsB v_wsB'
    domains codomains heads arguments)).
  - subst left right.
      pose (case_fallback := isconv_term wfΣ hInj hNorm hComparison normalize hl hr hAs).
      destruct (retained_neutral_head_typed (tCase v_ci v_p v_c v_brs) hl)
        as [neutral|]; [|exact case_fallback].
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
        | None => isconv_term wfΣ hInj hNorm hComparison normalize ha hb hBs
        end) : branch_comparator Γ).

      destruct (isconv_retained_telescope Γ parent supported later
        (List.rev (ind_telescope v_md v_id v_p.(puinst)))
        (v_p.(pparams) ++ v_p.(pindices)) (v_p'.(pparams) ++ v_p'.(pindices))
        (case_telescope_wf wfΣ v_declared hl)
        (case_parameters wfΣ v_declared hl)
        (case_right_parameters wfΣ v_einfo (pred_frame_inst v_eframe) v_declared hr) parameters) as [indices|];
        [|exact case_fallback].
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
        destruct v_id.(ind_relevance) eqn:rel; [left|right]; split; reflexivity))) as [scrutinees|];
        [|exact case_fallback].
      pose (qR := {| problem_context := Γ ,,, case_predicate_context v_ci.(ci_ind) v_md v_id v_p;
        problem_left := v_p.(preturn); problem_right := v_p'.(preturn);
        problem_type := tSort v_p.(psort); problem_sort := Sort.super v_p.(psort);
        problem_kind := CompareValue;
        problem_left_typed := (case_return wfΣ v_declared hl);
        problem_right_typed := (case_right_return wfΣ v_einfo v_eframe v_declared hr);
        problem_type_sorted := (case_return_sorting wfΣ v_declared hl) |}).
      destruct (later qR (returns_lower qR eq_refl)) as [returns|];
        [|exact case_fallback].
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
        (case_right_branches wfΣ v_einfo v_declared hr)) as [branches|];
        [|exact case_fallback].
      exact (ConvSuccess (case_node_conversion wfΣ v_einfo v_eframe
        v_declared hl hr indices scrutinees returns branches)).
  - subst left right.
      pose (case_fallback := isconv_term wfΣ hInj hNorm hComparison normalize hl hr hAs).
      destruct (retained_neutral_head_typed (tCase v_ci v_p v_c v_brs) hl)
        as [neutral|]; [|exact case_fallback].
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
        | None => isconv_term wfΣ hInj hNorm hComparison normalize ha hb hBs
        end) : branch_comparator Γ).

      destruct (isconv_retained_telescope Γ parent supported later
        (List.rev (ind_telescope v_md v_id v_p.(puinst)))
        (v_p.(pparams) ++ v_p.(pindices)) (v_p'.(pparams) ++ v_p'.(pindices))
        (case_telescope_wf wfΣ v_declared hl)
        (case_parameters wfΣ v_declared hl)
        (case_right_parameters wfΣ v_einfo v_einst v_declared hr) parameters) as [indices|];
        [|exact case_fallback].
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
        destruct v_id.(ind_relevance) eqn:rel; [left|right]; split; reflexivity))) as [scrutinees|];
        [|exact case_fallback].
      pose (qR := {| problem_context := Γ ,,, case_predicate_context v_ci.(ci_ind) v_md v_id v_p;
        problem_left := v_p.(preturn); problem_right := v_p'.(preturn);
        problem_type := tSort v_p.(psort); problem_sort := Sort.super v_p.(psort);
        problem_kind := CompareValue;
        problem_left_typed := (case_return wfΣ v_declared hl);
        problem_right_typed := (case_right_return_frame wfΣ v_einfo v_einst v_esorts v_declared hl hr indices);
        problem_type_sorted := (case_return_sorting wfΣ v_declared hl) |}).
      destruct (later qR (returns_lower qR eq_refl)) as [returns|];
        [|exact case_fallback].
      exact (ConvSuccess (case_frame_node_conversion wfΣ v_einfo v_einst v_esorts
        v_declared hl hr indices scrutinees returns
        (case_branches_same wfΣ v_ebrs v_declared hl))).
  - subst left right.
      pose (case_fallback := isconv_term wfΣ hInj hNorm hComparison normalize hl hr hAs).
      destruct (retained_neutral_head_typed (tCase v_ci v_p v_c v_brs) hl)
        as [neutral|]; [|exact case_fallback].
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
        | None => isconv_term wfΣ hInj hNorm hComparison normalize ha hb hBs
        end) : branch_comparator Γ).

      destruct (isconv_retained_telescope Γ parent supported later
        (List.rev (ind_telescope v_md v_id v_p.(puinst)))
        (v_p.(pparams) ++ v_p.(pindices)) (v_p'.(pparams) ++ v_p'.(pindices))
        (case_telescope_wf wfΣ v_declared hl)
        (case_parameters wfΣ v_declared hl)
        (case_right_parameters wfΣ v_einfo v_einst v_declared hr) parameters) as [indices|];
        [|exact case_fallback].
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
        destruct v_id.(ind_relevance) eqn:rel; [left|right]; split; reflexivity))) as [scrutinees|];
        [|exact case_fallback].
      pose (qR := {| problem_context := Γ ,,, case_predicate_context v_ci.(ci_ind) v_md v_id v_p;
        problem_left := v_p.(preturn); problem_right := v_p'.(preturn);
        problem_type := tSort v_p.(psort); problem_sort := Sort.super v_p.(psort);
        problem_kind := CompareValue;
        problem_left_typed := (case_return wfΣ v_declared hl);
        problem_right_typed := (case_right_return_frame wfΣ v_einfo v_einst v_esorts v_declared hl hr indices);
        problem_type_sorted := (case_return_sorting wfΣ v_declared hl) |}).
      destruct (later qR (returns_lower qR eq_refl)) as [returns|];
        [|exact case_fallback].
      destruct (isconv_branches_params Γ v_ci v_md v_id v_p v_p' v_c v_c' v_brs v_brs' A
        v_einst v_esorts hl (case_node_moved v_einfo hr) indices returns
        branch_compare
        0 v_id.(ind_ctors) v_brs v_brs' v_ebranches
        (case_branches_declared v_declared
          (case_branches_judgements (map_squash (fun d => d.2.2.2)
            (case_node_data wfΣ v_declared hl))))
        (case_right_branches wfΣ v_einfo v_declared hr)) as [branches|];
        [|exact case_fallback].
      exact (ConvSuccess (case_frame_node_conversion wfΣ v_einfo v_einst v_esorts
        v_declared hl hr indices scrutinees returns branches)).
  - subst left right.
    destruct (retained_neutral_head_typed (tProj v_pj v_inst v_pars v_ps v_c) hl)
      as [neutral|]; [|exact fallback].
    pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
      problem_type := A; problem_sort := s; problem_kind := kind;
      problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
    pose (components := retained_projection_components parent v_pj v_inst v_pars v_ps v_c
      v_md v_id v_cd v_pd v_declared nonproof trace neutral type_value nonfunction nonrecord supported).
    pose (covered := proj1 components).
    pose (select := proj2 components).
    destruct (isconv_retained_telescope Γ parent supported later
      (List.rev (subst_instance v_inst v_md.(ind_params))) v_pars v_pars'
      (proj_telescope_wf wfΣ v_declared hl)
      (map_squash (fun d => d.2.2.2.1) (proj_node_data wfΣ v_declared hl))
      (map_squash (fun d => d.2.2) (proj_right_data wfΣ v_family v_einst v_declared hr))
      covered) as [walk|]; [|exact fallback].
    pose (q := {| problem_context := Γ; problem_left := v_c; problem_right := v_c';
      problem_type := tInd v_pj.(proj_ind) v_inst v_pars;
      problem_sort := subst_instance_sort v_inst v_id.(ind_sort); problem_kind := CompareNeutral;
      problem_left_typed := proj_scrutinee wfΣ v_declared hl;
      problem_right_typed := proj_right_scrutinee wfΣ v_family v_einst v_declared hl hr
        (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk);
      problem_type_sorted := proj_scrutinee_sorting wfΣ v_declared hl |}).
    destruct (later q (select q eq_refl)) as [scrutinees|e no]; [|exact fallback].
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
  destruct (isconv_retained_telescope Γ parent supported later
    (List.rev (cstr_telescope v_ind v_md v_cd v_inst)) v_args v_args'
    (construct_telescope_wf wfΣ v_declared hl)
    (map_squash snd (construct_node_data wfΣ v_declared hl))
    (ctx_inst_move (f_equal (@List.rev context_decl) (eq_sym v_telescopes))
      (map_squash snd (construct_right_data wfΣ v_family v_index v_declared hr)))
    covered) as [walk|]; [|exact fallback].
  exact (ConvSuccess (construct_conversion wfΣ v_family v_index v_declared hl hr
    v_instances (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk))).
Defined.

(** Motive applications expose beta and zeta redexes in the assigned type.
    Detect them from syntax without unfolding a neutral type head. *)
Fixpoint visible_type_redex (A : term) : bool :=
  match A with
  | tLetIn _ _ _ _ _ _ => true
  | tApp _ _ _ _ _ (tLambda _ _ _ _ _ _) _ => true
  | tApp _ _ _ _ _ f _ => visible_type_redex f
  | tProj _ _ _ _ c => visible_type_redex c
  | _ => false
  end.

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
  destruct (retained_whnf_head Γ left hl) as [head|]; [|exact None].
  destruct (visible_type_redex A); [|exact None].
  destruct (view_head_step A hAs) as [[A1 [step judgement]]|]; [|exact None].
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
  - exact (Some (isconv_term wfΣ hInj hNorm hComparison normalize hl hr hAs)).
Defined.

(** The certificate driver retains the source request while head reduction
    changes its visible syntax. Congruence and eta select the corresponding
    normalization premises, even when substitution grows the exposed child. *)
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
  - refine (@compare_head_pair_retained Γ t A s _ t u ht hu hAs
      (sq (C.dn_red_refl Σ Γ t))
      (Acc_intro_generator 1000 (view_head_pair_well_founded Γ A s hAs nonproof) (t, u))).
    intros t' u' ht' hu' trace.
    destruct (expose_retained_problem_type normalize
      {| problem_context := Γ; problem_left := t; problem_right := u;
        problem_type := A; problem_sort := s; problem_kind := kind;
        problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
      later supported nonproof ht' hu' trace) as [answer|]; [exact answer|].
    pose (exposed_fallback := isconv_view_well_founded normalize Γ t' u' A s ht' hu' hAs).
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
    destruct A as [n|id|n xs|s0|na sa sb dom cod|na sa sb dom cod body
      |na sb val ty body out|na sa sb dom cod fn arg|kn inst|ind inst args
      |ind k inst args|ci pred scrut brs|pr inst params ps scrut|ds idx|ds idx|prim].
    all: tryif lazymatch type of ht' with
      | ∥ typing _ _ _ (tSort _) ∥ => idtac
      | ∥ typing _ _ _ (tProd _ _ _ _ _) ∥ => idtac
      | ∥ typing _ _ _ (tInd _ _ _) ∥ => idtac
      | _ => fail
      end then idtac else exact exposed_fallback.
    + destruct (isconv_retained_recursive_step normalize
        {| problem_context := Γ; problem_left := t; problem_right := u;
          problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
          problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
        later supported nonproof (fun _ => eq_refl) (fun _ => I)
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
        end then idtac else exact exposed_fallback.
      * refine (isconv_retained_neutral_step normalize
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact (fun _ => eq_refl).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
      * subst t' u'.
        pose (parent := {| problem_context := Γ; problem_left := t; problem_right := u;
          problem_type := tSort s0; problem_kind := CompareValue; problem_sort := s;
          problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}).
        pose (qD := {| problem_context := Γ; problem_left := dom; problem_right := dom';
          problem_type := tSort sA; problem_kind := CompareValue; problem_sort := Sort.super sA;
          problem_left_typed := prod_domain wfΣ ht';
          problem_right_typed := prod_right_domain wfΣ hu' sortsA wsA;
          problem_type_sorted := sort_of_sort_typing (typing_context ht') wsA |}).
        assert (domain_lower : view_problem_retained_lt qD parent).
        { split; [exact supported|]. intros certificate represented.
          destruct (retained_product_components parent na sA sB dom cod s0
            eq_refl eq_refl nonproof trace certificate represented)
            as [nD [nC [domain [codomain [smaller _]]]]].
          exists (pack_comparison_certificate domain). split; [|exact smaller].
          right. exists sA. split; [reflexivity|]. exists nD, domain. reflexivity. }
        destruct (later qD domain_lower) as [domains|e no]; [|exact exposed_fallback].
        pose (qC := {| problem_context := Γ ,, vass na sA dom;
          problem_left := cod; problem_right := cod';
          problem_type := tSort sB; problem_kind := CompareValue; problem_sort := Sort.super sB;
          problem_left_typed := prod_codomain wfΣ ht';
          problem_right_typed := prod_right_codomain wfΣ hu' (prod_binder wfΣ ht')
            annots sortsA sortsB wsB domains;
          problem_type_sorted := sort_of_sort_typing
            (typing_context (prod_codomain wfΣ ht')) wsB |}).
        assert (codomain_lower : view_problem_retained_lt qC parent).
        { split; [exact supported|]. intros certificate represented.
          destruct (retained_product_components parent na sA sB dom cod s0
            eq_refl eq_refl nonproof trace certificate represented)
            as [nD [nC [domain [codomain [_ smaller]]]]].
          exists (pack_comparison_certificate codomain). split; [|exact smaller].
          right. exists sB. split; [reflexivity|]. exists nC, codomain. reflexivity. }
        destruct (later qC codomain_lower) as [codomains|e no]; [|exact exposed_fallback].
        exact (ConvSuccess (prod_conversion wfΣ ht' annots sortsA wsA' sortsB wsB'
          domains codomains)).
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
      destruct (isconv_retained_telescope Γ parent supported later
        (List.rev (ind_telescope md id inst)) args args'
        (ind_telescope_wf wfΣ declared ht')
        (map_squash snd (ind_node_data wfΣ declared ht'))
        (ctx_inst_move (f_equal (@List.rev context_decl) (eq_sym telescopes))
          (map_squash snd (ind_right_data wfΣ family declared hu'))) covered)
        as [walk|]; [|exact exposed_fallback].
      exact (ConvSuccess (ind_conversion wfΣ family declared ht' hu' instances
        (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk))).
      * refine (isconv_retained_neutral_step normalize
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact (fun _ => eq_refl).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
      * refine (isconv_retained_neutral_step normalize
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact (fun _ => eq_refl).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
      * refine (isconv_retained_neutral_step normalize
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact (fun _ => eq_refl).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
      * refine (isconv_retained_neutral_step normalize
          {| problem_context := Γ; problem_left := t; problem_right := u;
            problem_type := tSort s0; problem_sort := s; problem_kind := CompareValue;
            problem_left_typed := ht; problem_right_typed := hu; problem_type_sorted := hAs |}
          later supported nonproof _ _ _ ht' hu' trace).
        -- exact (fun _ => eq_refl).
        -- exact (fun _ => I).
        -- intros _ ni nu npars nmd nid impossible nd. discriminate impossible.
    + destruct (lambda_side t' || lambda_side u' || case_side t' || case_side u' || recursive_side t' || recursive_side u') eqn:lambda; [|exact exposed_fallback].
    destruct (retained_whnf_head Γ t' ht') as [head|]; [|exact exposed_fallback].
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
      * exact exposed_fallback.
    + destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact exposed_fallback].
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
          (fun _ => eq_refl) (fun _ => I) (fun _ => nonrecord_type) ht' hu' trace)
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
        all: try exact (fun _ => eq_refl).
        all: try exact (fun _ => I).
        all: intros _ ni nu npars md' id' same declared.
        all: cbn in same; noconf same.
        all: pose proof wfΣ as wellformed; destruct wellformed as [wellformed].
        all: pose proof declared as dg; unshelve eapply declared_inductive_to_gen in dg; tea.
        all: pose proof (lookup_inductive_declared_gen lookup) as expected.
        all: destruct (declared_inductive_inj expected dg) as [_ ->]; exact record. }

      destruct (record_expand id t' u' || (record_side t' && record_side u') || case_side t' || case_side u' || recursive_side t' || recursive_side u')
        eqn:expandable; [|exact exposed_fallback].
      destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor; [|exact exposed_fallback].
      assert (declared : declared_constructor Σ (ind, 0) md id cd).
      { split; [|exact ctor]. apply declared_inductive_from_gen.
        now apply lookup_inductive_declared_gen. }
      destruct (retained_whnf_head Γ t' ht') as [head|]; [|exact exposed_fallback].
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
      destruct (isconv_retained_telescope Γ parent supported later
        (List.rev (cstr_telescope ind md cd inst))
        (args ++ record_projections ind md id inst args t')
        (args ++ record_projections ind md id inst args u')
        (record_eta_telescope_wf wfΣ declared ht')
        (record_eta_walk wfΣ declared record ht')
        (record_eta_walk wfΣ declared record hu') covered) as [walk|]; [|exact exposed_fallback].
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

Definition isconv_view_at (_budget : nat) (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  exact (isconv_view_retained normalize Γ t u A s ht hu hAs).
Defined.

(** The numeric argument is retained for existing callers and is ignored.
    Head reduction uses certified accessibility, and congruence uses the
    well-founded driver. *)
Definition isconv_view_head_unbounded (budget : nat)
    (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof. exact (isconv_view_at budget normalize ht hu hAs). Defined.

(** Check reflexivity even before asking typing validity for the type's sort. *)
(** The sort of the common type is supplied by the caller: reading it off a
    typing derivation would make that derivation computational. *)
Definition isconv_term_view (budget : nat) (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - exact (isconv_view_head_unbounded budget normalize ht hu hAs).
Defined.

(** Normalize heads at every recursive comparison without a caller-supplied
    bound. The retained order governs its connected views; the structural
    driver and complete comparator handle the remaining views. *)
Definition isconv_view_head_normalized
    (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  exact (isconv_view_retained normalize Γ t u A s ht hu hAs).
Defined.

Definition isconv_term_view_normalized (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥)
    (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - exact (isconv_view_head_normalized normalize ht hu hAs).
Defined.

Definition isconv_template_view (budget : nat) (normalize : normalization_function (Σ := Σ))
    {Γ A v w} (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
    conversion_result (∥ translated_conversion left right ∥) :=
  isconv_term_view budget normalize left.(translation_typing)
    right.(translation_typing) left.(translation_sorted).

(** These equations hold for an arbitrary backend: the fast branches do not
    evaluate it. The numeric compatibility argument is ignored. *)
Theorem isconv_term_view_reflexive budget normalize {Γ t A s}
    (ht hu : ∥ typing Σ Γ t A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view budget normalize ht hu hAs) = true.
Proof.
  unfold isconv_term_view. destruct (eq_dec t t) as [same|different].
  - reflexivity.
  - exfalso. apply different. reflexivity.
Qed.

Theorem isconv_view_at_proof budget normalize {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort sSProp) ∥) :
  conversion_answer (isconv_view_at budget normalize ht hu hAs) = true.
Proof.
  destruct (isconv_view_at budget normalize ht hu hAs) as [yes|e no];
    [reflexivity|].
  exfalso. apply no. sq. apply cumul_PI; try assumption.
  exists sSProp. exact (hAs, eq_refl).
Qed.

Theorem isconv_term_view_iff budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view budget normalize ht hu hAs) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  split; [apply conversion_result_sound|].
  intro hc. destruct (isconv_term_view budget normalize ht hu hAs) as [yes|e no]; cbn.
  - reflexivity.
  - exfalso. exact (no hc).
Qed.

Theorem isconv_term_view_normalized_iff normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view_normalized normalize ht hu hAs) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  split; [apply conversion_result_sound|].
  intro hc. destruct (isconv_term_view_normalized normalize ht hu hAs)
    as [yes|e no]; cbn.
  - reflexivity.
  - exfalso. exact (no hc).
Qed.

Theorem isconv_term_view_normalized_reflexive normalize {Γ t A s}
    (ht hu : ∥ typing Σ Γ t A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view_normalized normalize ht hu hAs) = true.
Proof.
  unfold isconv_term_view_normalized.
  destruct (eq_dec t t) as [same|different]; [reflexivity|congruence].
Qed.

(** Equivalence also holds when the caller supplies the sort of the common
    type instead of recovering it through typing validity. *)
Theorem isconv_view_at_iff budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_view_at budget normalize ht hu hAs) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  split; [apply conversion_result_sound|].
  intro hc. destruct (isconv_view_at budget normalize ht hu hAs) as [yes|e no]; cbn.
  - reflexivity.
  - exfalso. exact (no hc).
Qed.

(** Rejection is exactly the absence of declarative conversion. *)
Theorem isconv_term_view_rejection_iff budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view budget normalize ht hu hAs) = false) <~>
  (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False).
Proof.
  split; [apply conversion_result_rejects|].
  intro no. destruct (isconv_term_view budget normalize ht hu hAs) as [yes|e rejected]; cbn.
  - exfalso. exact (no yes).
  - reflexivity.
Qed.

Theorem isconv_template_view_iff budget normalize {Γ A v w}
    (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
  (conversion_answer (isconv_template_view budget normalize left right) = true) <~>
  ∥ translated_conversion left right ∥.
Proof.
  exact (isconv_term_view_iff budget normalize
    left.(translation_typing) right.(translation_typing)
    left.(translation_sorted)).
Qed.

(** Fully expanded specification for the Template translations of two
    well-typed PCUIC terms. The right side is the original [cumulSpec0]
    judgment, with no intermediate conversion alias. *)
Theorem isconv_translated_terms_view_iff budget normalize {Γ t u A s}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) (hAs : typing Σ Γ A (tSort s)) :
  (conversion_answer (isconv_template_view budget normalize
    (translate_typed ht hAs) (translate_typed hu hAs)) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. exact (isconv_term_view_iff budget normalize (sq ht) (sq hu) (sq hAs)). Qed.

Theorem isconv_term_view_agrees budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view budget normalize ht hu hAs) =
  conversion_answer (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
Proof.
  destruct (isconv_term_view budget normalize ht hu hAs) as [yes|e no];
    destruct (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs) as [yes'|e' no']; cbn.
  - reflexivity.
  - exfalso. exact (no' yes).
  - exfalso. exact (no yes').
  - reflexivity.
Qed.

Theorem isconv_term_view_normalized_agrees normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view_normalized normalize ht hu hAs) =
  conversion_answer (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
Proof.
  destruct (isconv_term_view_normalized normalize ht hu hAs) as [yes|e no];
    destruct (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)
      as [yes'|e' no']; cbn.
  - reflexivity.
  - exfalso. exact (no' yes).
  - exfalso. exact (no yes').
  - reflexivity.
Qed.

Theorem isconv_term_view_budget_independent first second normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view first normalize ht hu hAs) =
  conversion_answer (isconv_term_view second normalize ht hu hAs).
Proof. rewrite !isconv_term_view_agrees. reflexivity. Qed.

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
