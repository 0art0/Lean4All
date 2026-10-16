(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require Import PCUICEqualityDec PCUICCaseParameters.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Executable Template annotation recovery and checked PCUIC metadata *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICConversionBoundary
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICWfUniverses PCUICCtxInst
  PCUICSubstitution PCUICSubslet PCUICEquality PCUICCases PCUICAnnotatedProjection PCUICGlobalEnv.
From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique PCUICConversionChain.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICLiftSubst PCUICContextSubst.
From MetaRocq.PCUIC Require Import PCUICSize.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp
  PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalInjectivity PCUICNormalCertificate PCUICComputationalNormalComparison.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICSafeConversionComplete PCUICCertifiedHeadExposure
  PCUICGlobalTelescopeClosure TemplateBidirectional TemplateCaseTyping TemplateRecursiveTyping PCUICCacheArguments.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Combining squashed certificates without destructing them in the caller's
    context: the [sq] tactic has to CLEAR a hypothesis to case it, which fails
    once a local definition mentions it, and in this file many do. *)
Definition sq2 {A B C : Type} (f : A -> B -> C) (a : ∥ A ∥) (b : ∥ B ∥) : ∥ C ∥.
Proof. destruct a as [a]. destruct b as [b]. exact (sq (f a b)). Defined.

Definition sq3 {A B C D : Type} (f : A -> B -> C -> D)
    (a : ∥ A ∥) (b : ∥ B ∥) (c : ∥ C ∥) : ∥ D ∥.
Proof.
  destruct a as [a]. destruct b as [b]. destruct c as [c]. exact (sq (f a b c)).
Defined.

Definition sq4 {A B C D E : Type} (f : A -> B -> C -> D -> E)
    (a : ∥ A ∥) (b : ∥ B ∥) (c : ∥ C ∥) (d : ∥ D ∥) : ∥ E ∥.
Proof.
  destruct a as [a]. destruct b as [b]. destruct c as [c]. destruct d as [d].
  exact (sq (f a b c d)).
Defined.


(** Branch on the boolean, keeping opaque reflection proofs in certificates. *)
Definition decide_reflected {P : Prop} {b : bool} (spec : reflect P b) : {P} + {~ P}.
Proof.
  destruct b.
  - left. exact (elimT spec eq_refl).
  - right. intro h. pose proof (introT spec h) as contra. discriminate contra.
Defined.

(** Continue after a successful boolean test, passing its verification only
    to the certificate-producing continuation. *)
Definition when_verified {X : Type} (test : bool) (next : test = true -> option X) : option X.
Proof. destruct test; [exact (next eq_refl)|exact None]. Defined.

(** Read optional data before using its lookup certificate. *)
Definition from_some {X Y : Type} (reading : option X)
    (next : forall value, reading = Some value -> option Y) : option Y.
Proof. destruct reading as [value|]; [exact (next value eq_refl)|exact None]. Defined.

(** ** Completeness is a proposition, and its witness is in the computation

    A completeness statement says that a search does not fail.  Stated as a
    proposition it may be PROVED by opening the squashed certificates the
    search carries, which a Type-valued statement cannot do; and nothing is
    lost by stating it that way, because the result a caller needs sits in
    the computation rather than in the proof.  These two bridges hand it
    back. *)
Definition answers {X : Type} {o : option X} (h : exists x : X, o = Some x) :
    {x : X & o = Some x}.
Proof.
  destruct o as [x|]; [exact (existT _ x eq_refl)|].
  exfalso. destruct h as [y equal]. discriminate equal.
Defined.

Definition answered {X : Type} {o : option X} {P : X -> Prop}
    (h : exists x : X, o = Some x /\ P x) : {x : X & (o = Some x) * P x}.
Proof.
  destruct o as [x|].
  - refine (existT _ x (eq_refl, _)).
    destruct h as [y [equal hy]]. injection equal as same. now subst y.
  - exfalso. destruct h as [y [equal hy]]. discriminate equal.
Defined.

(** This function reads the type determined by the node's annotations. It does
    not validate an arbitrary annotated term. Its correctness lemma requires
    typing, and returns typing at the computed principal type. *)
Definition principal_type (Σ : global_env_ext) (Γ : context) (t : term) : option term :=
  match t with
  | tRel n => option_map (fun d => lift0 (S n) d.(decl_type)) (nth_error Γ n)
  | tSort s => Some (tSort (Sort.super s))
  | tProd _ sA sB _ _ => Some (tSort (Sort.sort_of_product sA sB))
  | tLambda na sA sB A B _ => Some (tProd na sA sB A B)
  | tLetIn _ _ b _ _ B => Some (subst0 [b] B)
  | tApp _ _ _ _ B _ a => Some (subst0 [a] B)
  | tConst c u => option_map (fun d => d.(cst_type)@[u]) (lookup_constant Σ c)
  | tInd ind u _ => option_map (fun mi => tSort mi.2.(ind_sort)@[u]) (lookup_inductive Σ ind)
  | tConstruct ind k u args => option_map (fun mic =>
      cstr_node_type ind mic.1.1 mic.2 u args) (lookup_constructor Σ ind k)
  | tProj p u args _ c => option_map (fun micp =>
      subst0 (c :: List.rev args) micp.2.(proj_type)@[u]) (lookup_projection Σ p)
  | tCase ci p c _ => option_map (fun mi =>
      case_type (case_predicate_context ci.(ci_ind) mi.1 mi.2 p) p p.(pindices) c)
      (lookup_inductive Σ ci.(ci_ind))
  | tFix ds n | tCoFix ds n => option_map dtype (nth_error ds n)
  | _ => None
  end.

Section Principal.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma principal_type_complete {Γ t A} (ht : typing Σ Γ t A) :
  { T : term & (principal_type Σ Γ t = Some T) * typing Σ Γ t T }.
Proof.
  induction ht; cbn [principal_type].
  - eexists. split; [now rw e|]. now eapply type_Rel.
  - eexists. split; [reflexivity|]. now apply type_Sort.
  - eexists. split; [reflexivity|]. now apply type_Prod.
  - eexists. split; [reflexivity|]. now apply type_Lambda.
  - eexists. split; [reflexivity|]. now eapply type_LetIn.
  - eexists. split; [reflexivity|]. now eapply type_App.
  - pose proof (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d) as hd.
    apply declared_constant_lookup_gen in hd. change (lookup_constant Σ cst = Some decl) in hd. eexists. split; [now rw hd|].
    now eapply type_Const.
  - pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d) as hd.
    apply declared_inductive_lookup_gen in hd. change (lookup_inductive Σ ind = Some (mdecl, idecl)) in hd. eexists. split; [now rw hd|].
    now eapply type_Ind.
  - pose proof (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d) as hd.
    apply declared_constructor_lookup_gen in hd. change (lookup_constructor Σ ind i = Some (mdecl, idecl, cdecl)) in hd. eexists. split; [now rw hd|].
    now eapply type_Construct.
  - pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d) as hd.
    apply declared_inductive_lookup_gen in hd. change (lookup_inductive Σ ci.(ci_ind) = Some (mdecl, idecl)) in hd.
    destruct c0. subst indices. eexists. split; [now rw hd|].
    eapply type_Case; try eassumption. now constructor.
  - pose proof (declared_projection_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d) as hd.
    apply declared_projection_lookup_gen in hd. change (lookup_projection Σ p = Some (mdecl, idecl, cdecl, pdecl)) in hd. eexists. split; [now rw hd|].
    now eapply type_Proj.
  - eexists. split; [now rw e|]. now eapply type_Fix.
  - eexists. split; [now rw e|]. now eapply type_CoFix.
  - exact (IHht1 wfΣ).
Qed.

Definition principal_type_typing {Γ t A T} (ht : typing Σ Γ t A)
    (computed : principal_type Σ Γ t = Some T) : typing Σ Γ t T.
Proof.
  destruct (principal_type_complete ht) as [T' [eq ht']].
  rw computed in eq. inversion eq; subst. exact ht'.
Defined.
End Principal.

(** The same at squashed certificates, which is the form the elaborator
    carries: the type [T] is READ from syntax by [principal_type], and the
    certificate only says that the reading is correct. *)
Definition principal_type_typing_sq {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) {Γ t A T} (ht : ∥ typing Σ Γ t A ∥)
    (computed : principal_type Σ Γ t = Some T) : ∥ typing Σ Γ t T ∥.
Proof. sq. exact (principal_type_typing wfΣ ht computed). Defined.

Section HeadReduction.
Context {cf : checker_flags} {Σ : global_env_ext}.

Fixpoint reduce_head (fuel : nat) (Γ : context) (t : term) :
  { u : term & whred Σ Γ t u } :=
  match fuel with
  | 0 => existT _ t (dn_red_refl Σ Γ t)
  | S fuel =>
    match shallow_head_step Γ t with
    | None => existT _ t (dn_red_refl Σ Γ t)
    | Some (existT u step) =>
      match reduce_head fuel Γ u with
      | existT v steps => existT _ v (dn_red_step Σ Γ t u v step.(shallow_derivation) steps)
      end
    end
  end.
End HeadReduction.

(** ** Exposing a type's weak-head form, and reducing cache heads

    Recovery reads sorts, products and inductive heads off the weak-head form
    of a type, and reduces the heads of the hidden caches it rebuilds. Both
    are parameters of the search; the instance used by the checker is
    [principal_head_exposure]. It exposes a type with the certified head
    reduction of the conversion checker, typed at the principal type, and
    reduces a cache term with the shallow head steps of [reduce_head], run to
    the end. Neither is bounded: both terminate by accessibility from
    [DeepNormalizationIn], and neither uses a normalization function. *)
Record annotated_head_exposure {cf : checker_flags} (Σ : global_env_ext) : Type := {
  expose_annotated_head : forall Γ A, ∥ ∑ s : sort, typing Σ Γ A (tSort s) ∥ ->
    { u : term & ∥ exposed_head Σ Γ A u ∥ };
  reduce_cache_head : forall Γ t, typed_term (Σ := Σ) Γ t -> { u : term & whred Σ Γ t u } }.
Arguments expose_annotated_head {cf Σ} _ _ _ _.
Arguments reduce_cache_head {cf Σ} _ _ _ _.
Coercion expose_annotated_head : annotated_head_exposure >-> Funclass.

Section PrincipalHeads.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Lemma principal_type_found {Γ t} (typed : typed_term (Σ := Σ) Γ t) :
  principal_type Σ Γ t <> None.
Proof.
  intro missing. destruct wfΣ as [w]. destruct typed as [[T h]].
  destruct (principal_type_complete w h) as [T' [reading _]]. congruence.
Qed.

Lemma principal_typed {Γ t T} (typed : typed_term (Σ := Σ) Γ t)
    (found : principal_type Σ Γ t = Some T) : ∥ typing Σ Γ t T ∥.
Proof.
  destruct wfΣ as [w]. destruct typed as [[A h]]. exact (sq (principal_type_typing w h found)).
Qed.

Lemma typed_is_type {Γ t T} (typed : ∥ typing Σ Γ t T ∥) :
  ∥ ∑ s : sort, typing Σ Γ T (tSort s) ∥.
Proof.
  destruct wfΣ as [w]. destruct typed as [h]. exact (sq (annotated_typing_boundary (wfΣ := w) h)).
Qed.

Lemma exposed_head_refl {Γ A} (normal : ∥ TypingCertificates.whnf Σ Γ A ∥) :
  ∥ exposed_head Σ Γ A A ∥.
Proof.
  destruct wfΣ as [w]. destruct hInj as [inj]. destruct normal as [normal].
  apply sq. split; [|exact normal].
  intros s hA.
  exact (ComputationalComparison.comp_whred_comparison_sound w inj (dn_red_refl Σ Γ A) hA).
Qed.

(** A type already in head form, read off its syntax: a sort, a product, an
    inductive, or a variable without a body. *)
Definition visible_type_head Γ A : option (∥ TypingCertificates.whnf Σ Γ A ∥) :=
  match A as A0 return option (∥ TypingCertificates.whnf Σ Γ A0 ∥) with
  | tSort s => Some (sq (TypingCertificates.dn_whnf_sort Σ Γ s))
  | tProd na sA sB A' B' => Some (sq (TypingCertificates.dn_whnf_prod Σ Γ na sA sB A' B'))
  | tInd i u args => Some (sq (TypingCertificates.dn_whnf_ind Σ Γ i u args))
  | tRel i =>
      match option_map decl_body (nth_error Γ i) as b
        return option_map decl_body (nth_error Γ i) = b -> _ with
      | Some None => fun lookup => Some (sq (TypingCertificates.dn_whnf_ne Σ Γ _
          (TypingCertificates.dn_whne_rel Σ Γ i lookup)))
      | _ => fun _ => None
      end eq_refl
  | _ => None
  end.

(** Expose a type, typing the head steps at its principal type. A type
    already in head form is returned as it is. *)
Definition principal_exposure Γ A (hA : ∥ ∑ s : sort, typing Σ Γ A (tSort s) ∥) :
    { u : term & ∥ exposed_head Σ Γ A u ∥ }.
Proof.
  destruct (visible_type_head Γ A) as [normal|].
  { exact (existT _ A (exposed_head_refl normal)). }
  destruct (principal_type Σ Γ A) as [T|] eqn:found.
  - refine (certified_head_exposure wfΣ hInj hNorm hComparison Γ A T _ hA).
    apply (principal_typed (Γ := Γ) (t := A)); [|exact found].
    destruct hA as [[s h]]. exact (sq (existT _ (tSort s) h)).
  - exfalso. destruct hA as [[s h]].
    exact (principal_type_found (Γ := Γ) (t := A) (sq (existT _ (tSort s) h)) found).
Defined.

Lemma retype_along_exposure {Γ A T u} (typed : ∥ typing Σ Γ A T ∥)
    (exposed : ∥ exposed_head Σ Γ T u ∥) : ∥ typing Σ Γ A u ∥.
Proof.
  destruct wfΣ as [w]. destruct typed as [h]. destruct exposed as [[convs _]].
  destruct (annotated_typing_boundary (wfΣ := w) h) as [s hT].
  destruct (convs s hT) as [hu conv].
  exact (sq (type_Cumul _ _ _ _ _ _ h hu conv)).
Qed.

(** A typed term's principal type, and the sort that type lives in when the
    exposure of its own principal type is a sort. *)
Definition principal_type_sort Γ t (typed : typed_term (Σ := Σ) Γ t) :
    { T : term & ∥ typing Σ Γ t T ∥ * option ({ s : sort & ∥ typing Σ Γ T (tSort s) ∥ }) }.
Proof.
  destruct (principal_type Σ Γ t) as [T|] eqn:found;
    [|exfalso; exact (principal_type_found typed found)].
  pose proof (principal_typed typed found) as ht.
  exists T. split; [exact ht|].
  pose proof (typed_is_type ht) as hT.
  destruct (principal_type Σ Γ T) as [TT|] eqn:foundT.
  2:{ exfalso. destruct hT as [[s h]].
      exact (principal_type_found (Γ := Γ) (t := T) (sq (existT _ (tSort s) h)) foundT). }
  assert (hTT : ∥ typing Σ Γ T TT ∥).
  { apply (principal_typed (Γ := Γ) (t := T)); [|exact foundT].
    destruct hT as [[s h]]. exact (sq (existT _ (tSort s) h)). }
  destruct (principal_exposure Γ TT (typed_is_type hTT)) as [u exposed].
  refine (match u as u0 return ∥ exposed_head Σ Γ TT u0 ∥ -> _ with
    | tSort s => fun e => Some (existT _ s (retype_along_exposure hTT e))
    | _ => fun _ => None end exposed).
Defined.

(** One shallow step from a typed term is a certified step to a typed term,
    which is what the closure below descends along. *)
Lemma shallow_step_certified {Γ t u A} (step : shallow_step (Σ := Σ) Γ t u)
    (typed : ∥ typing Σ Γ t A ∥) : typed_head_step_rel (Σ := Σ) Γ A u t.
Proof.
  pose proof (shallow_step_sound wfΣ hInj step typed) as [[next _]].
  destruct wfΣ as [w]. destruct hInj as [inj]. destruct typed as [h].
  split; constructor; [|exact next].
  exact (ComputationalCertification.computational_derivation_certification
    w inj step.(shallow_derivation) A h).
Qed.

(** The shallow head steps of [reduce_head], run to the end. *)
Fixpoint cache_closure Γ A t (typed : ∥ typing Σ Γ t A ∥)
    (accessible : Acc (typed_head_step_rel (Σ := Σ) Γ A) t) {struct accessible} :
    { u : term & whred Σ Γ t u } :=
  match shallow_head_step (Σ := Σ) Γ t with
  | Some (existT u step) =>
      match accessible with
      | Acc_intro later =>
          let rest := cache_closure Γ A u (map_squash fst (shallow_step_sound wfΣ hInj step typed))
            (later u (shallow_step_certified step typed)) in
          existT _ rest.π1 (dn_red_step Σ Γ t u rest.π1 step.(shallow_derivation) rest.π2)
      end
  | None => existT _ t (dn_red_refl Σ Γ t)
  end.

(** The closure computes what [reduce_head] computes with enough fuel, so
    every property proved of [reduce_head] at every fuel holds of it. *)
Lemma cache_closure_fuel Γ A t (typed : ∥ typing Σ Γ t A ∥)
    (accessible : Acc (typed_head_step_rel (Σ := Σ) Γ A) t) :
  {k : nat & (cache_closure Γ A t typed accessible).π1 = (reduce_head (Σ := Σ) k Γ t).π1}.
Proof.
  revert t typed accessible. fix IH 3. intros t typed [later].
  cbn [cache_closure].
  destruct (shallow_head_step Γ t) as [[u step]|] eqn:computed; [|exists 0; reflexivity].
  cbn zeta.
  match goal with |- context [cache_closure Γ A u ?next ?acc] =>
    destruct (IH u next acc) as [k same] end.
  exists (S k). cbn [reduce_head]. rw computed.
  destruct (reduce_head k Γ u) as [v steps]. cbn in same |- *. exact same.
Qed.

(** Reduce a cache term's head. Proofs inhabit a proof type and are left as
    they are: their reduction need not terminate under the assumptions. *)
Definition principal_cache_head Γ t (typed : typed_term (Σ := Σ) Γ t) :
    { u : term & whred Σ Γ t u }.
Proof.
  (* A term without a head step is its own reduct; no type is computed. *)
  destruct (shallow_head_step (Σ := Σ) Γ t) as [_|];
    [|exact (existT _ t (dn_red_refl Σ Γ t))].
  destruct (principal_type_sort Γ t typed) as [T [ht [[s hs]|]]];
    [|exact (existT _ t (dn_red_refl Σ Γ t))].
  destruct (Bool.bool_dec (Sort.is_sprop s) false) as [nonproof|_];
    [|exact (existT _ t (dn_red_refl Σ Γ t))].
  exact (cache_closure Γ T t ht
    (Acc_intro_generator 1000 (typed_head_well_founded wfΣ hInj hNorm hComparison Γ T s hs nonproof) t)).
Defined.

Lemma principal_cache_head_fuel Γ t (typed : typed_term (Σ := Σ) Γ t) :
  {k : nat & (principal_cache_head Γ t typed).π1 = (reduce_head (Σ := Σ) k Γ t).π1}.
Proof.
  unfold principal_cache_head.
  destruct (shallow_head_step (Σ := Σ) Γ t) as [_|]; [|exists 0; reflexivity].
  destruct (principal_type_sort Γ t typed) as [T [ht [[s hs]|]]]; [|exists 0; reflexivity].
  destruct (Bool.bool_dec (Sort.is_sprop s) false) as [nonproof|_]; [|exists 0; reflexivity].
  apply cache_closure_fuel.
Qed.

Definition principal_head_exposure : annotated_head_exposure Σ :=
  {| expose_annotated_head := principal_exposure;
     reduce_cache_head := principal_cache_head |}.
End PrincipalHeads.

(** Definition aliases point into the older part of the context. This pass
    follows only local references, without evaluating applications or proof
    bodies, so its bound comes from the context length. *)
Fixpoint local_definition_head (fuel : nat) (Γ : context) (t : term) : term :=
  match fuel, t with
  | S fuel, tRel n =>
      match nth_error Γ n with
      | Some d => match d.(decl_body) with
                  | Some b => local_definition_head fuel Γ (lift0 (S n) b)
                  | None => t
                  end
      | None => t
      end
  | _, _ => t
  end.

Lemma local_definition_head_reduction {cf : checker_flags} {Σ : global_env_ext}
    fuel Γ t : whred Σ Γ t (local_definition_head fuel Γ t).
Proof.
  induction fuel as [|fuel ih] in t |- *; [apply dn_red_refl|].
  destruct t; cbn [local_definition_head]; try apply dn_red_refl.
  destruct (nth_error Γ n) as [d|] eqn:lookup; [|apply dn_red_refl].
  destruct d.(decl_body) as [b|] eqn:body; [|apply dn_red_refl].
  eapply dn_red_step; [|exact (ih _) ].
  apply dn_rel. rw lookup. cbn. now rw body.
Qed.

Definition expose_local_definition {cf : checker_flags} {Σ : global_env_ext}
    fuel Γ t : {u : term & whred Σ Γ t u} :=
  existT _ (local_definition_head fuel Γ t) (local_definition_head_reduction fuel Γ t).

(** A local definition's declared type can retain irrelevant proof indices
    that its value does not use. Read the principal type of its head reduct
    before copying that type into application annotations. The subject stays
    unchanged, and uniqueness of typing justifies the alternate type. *)
Definition definition_principal_type Σ Γ t A :=
  match principal_type Σ Γ (local_definition_head (S #|Γ|) Γ t) with
  | Some B => B
  | None => A
  end.

Definition reduced_principal_type {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥) Γ t A
    (typed : ∥ typing Σ Γ t A ∥) :
    { B : term & ∥ typing Σ Γ t B ∥ }.
Proof.
  exists (definition_principal_type Σ Γ t A).
  destruct wfΣ as [w]. destruct hInj as [inj]. destruct typed as [ht].
  pose (u := local_definition_head (S #|Γ|) Γ t).
  pose proof (red := local_definition_head_reduction (Σ := Σ) (S #|Γ|) Γ t).
  destruct (ComputationalComparison.comp_whred_comparison_sound w inj red ht)
    as [hu converted].
  unfold definition_principal_type.
  fold u.
  destruct (principal_type Σ Γ u) as [B|] eqn:reading.
  - change (∥ typing Σ Γ t B ∥).
    pose proof (principal := principal_type_typing w hu reading).
    apply sq. eapply typing_along_cumul_path; [|exact ht].
    exact (typing_unique_path w Γ u A B hu principal).
  - exact (sq ht).
Defined.

Section HeadCertification.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition normal_head {Γ t n A nA s}
    (h : normal_derivation Σ (nj_normal Γ t n A nA s))
    (nonproof : Sort.is_sprop s = false) : { u : term & whred Σ Γ t u * whnf Σ Γ u }.
Proof.
  depelim h.
  - match goal with hr : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => depelim hr end.
    eexists. split; eassumption.
  - discriminate nonproof.
Defined.

Lemma super_is_not_sprop s : Sort.is_sprop (Sort.super s) = false.
Proof. destruct s; reflexivity. Qed.

Context (wfΣ : ∥ wf Σ ∥) (normalize : annotated_head_exposure Σ).

(** The sort a sort lives at, which is what the normalizer is called with when
    a TYPE is normalized. *)
Definition sort_sorting {Γ A s} (hA : ∥ typing Σ Γ A (tSort s) ∥) :
    ∥ typing Σ Γ (tSort s) (tSort (Sort.super s)) ∥ :=
  sq2 (fun w h => type_Sort Σ Γ s (typing_wf_local h) (typing_wf_sort w h))
    wfΣ hA.

(** Normalizing a type at a sort it is known to live at.  The normalizer is
    called at a sort that is DATA; its certificates are propositions. *)
Definition normalize_at_sort {Γ A s} (hA : ∥ typing Σ Γ A (tSort s) ∥) :
    { u : term & ∥ exposed_head Σ Γ A u ∥ } :=
  normalize Γ A (map_squash (fun h => existT _ s h) hA).
End HeadCertification.

(** Retyping along a head reduction, in certified form: with real
    certificates it produces a real derivation, which is what the theory
    files reason with.  The elaborator uses the squashed form below. *)
Definition transport_reduced_type_cert {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) {Γ t A A'}
    (ht : typing Σ Γ t A) (red : whred Σ Γ A A') : typing Σ Γ t A'.
Proof.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s hA].
  destruct (ComputationalComparison.comp_whred_comparison_sound wfΣ hInj red hA)
    as [hA' conv].
  eapply type_Cumul; eassumption.
Defined.

Section Exposure.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (normalize : annotated_head_exposure Σ).

Definition transport_reduced_type {Γ t A A'}
    (ht : ∥ typing Σ Γ t A ∥) (red : ∥ whred Σ Γ A A' ∥) : ∥ typing Σ Γ t A' ∥ :=
  sq4 (fun w i h r => transport_reduced_type_cert w i h r) wfΣ hInj ht red.

(** Retyping along an exposure, whose certificate carries the conversion at
    every sort of the exposed type. *)
Lemma transport_exposed_type {Γ t A A'}
    (ht : ∥ typing Σ Γ t A ∥) (exposed : ∥ exposed_head Σ Γ A A' ∥) : ∥ typing Σ Γ t A' ∥.
Proof.
  destruct wfΣ as [w]. destruct ht as [h]. destruct exposed as [[convs _]].
  destruct (annotated_typing_boundary (wfΣ := w) h) as [s hA].
  destruct (convs s hA) as [_ conv].
  apply sq. eapply type_Cumul; [exact h|exact (cumul_typing w Γ Conv A A' (tSort s) conv).2|exact conv].
Qed.

(** A computational head reduction to a certified weak-head form is an
    exposure: reduction soundness gives the conversion at each sort. *)
Lemma exposed_head_of_red {Γ A u} (red : whred Σ Γ A u)
    (normal : TypingCertificates.whnf Σ Γ u) : ∥ exposed_head Σ Γ A u ∥.
Proof.
  destruct wfΣ as [w]. destruct hInj as [inj]. apply sq. split; [|exact normal].
  intros s hA. exact (ComputationalComparison.comp_whred_comparison_sound w inj red hA).
Qed.

(** ** Reading a type's sort, and exposing its head

    A sort is READ from syntax and then justified: no sort is ever taken out
    of a derivation, which is what keeps the derivations erasable.
    [principal_type] supplies a term's type, [reduce_head] tries to expose
    its sort, and the total head evaluator handles the remaining cases.
    Its typing witness is propositional, so the evaluator does not need the
    sort as computational input. Deep normalization can then use the sort
    returned by this reader.

    [is_type] is the hypothesis they run on: the term inhabits SOME sort.  It
    never says which, since that is exactly what the reader computes. *)
Definition is_type (Γ : context) (A : term) : Prop :=
  ∥ ∑ s : sort, typing Σ Γ A (tSort s) ∥.

Definition is_type_of_typing {Γ t A} (ht : ∥ typing Σ Γ t A ∥) : is_type Γ A :=
  sq2 (fun w h => annotated_typing_boundary (wfΣ := w) h) wfΣ ht.

Definition sorted_is_type {Γ A s} (hA : ∥ typing Σ Γ A (tSort s) ∥) :
    is_type Γ A :=
  map_squash (fun h => existT _ s h) hA.

Definition read_type_sort (Γ : context) (A : term) (hA : is_type Γ A) :
    option ({ s : sort & ∥ typing Σ Γ A (tSort s) ∥ }).
Proof.
  refine (from_some (principal_type Σ Γ A) _). intros T reading.
  assert (hAT : ∥ typing Σ Γ A T ∥).
  { destruct wfΣ as [w]. destruct hA as [[s hs]].
    exact (sq (principal_type_typing w hs reading)). }
  assert (hT : is_type Γ T).
  { destruct wfΣ as [w]. destruct hAT as [h].
    exact (sq (annotated_typing_boundary (wfΣ := w) h)). }
  (* The exposure takes the typing witness propositionally. It does not need
     to read the sort of T before reducing it. *)
  destruct (normalize Γ T hT) as [u' exposed].
  refine (match u' as u0 return ∥ exposed_head Σ Γ T u0 ∥ ->
      option ({ s : sort & ∥ typing Σ Γ A (tSort s) ∥ }) with
  | tSort s => fun e =>
      Some (existT _ s (transport_exposed_type hAT e))
  | _ => fun _ => None
  end exposed).
Defined.

(** A type's weak-head normal form. *)
Definition expose_type_head (Γ : context) (A : term) (hA : is_type Γ A) :
    option ({ u : term & ∥ exposed_head Σ Γ A u ∥ }) :=
  Some (normalize Γ A hA).

(** Read the assigned type's sort from its annotations. Typing boundaries are
    used only to justify that reading, never to choose the returned sort. *)
Definition computed_assigned_sort {Γ t A}
    (ht : ∥ typing Σ Γ t A ∥) :
    option ({ s : sort & ∥ typing Σ Γ A (tSort s) ∥ }) :=
  read_type_sort Γ A (is_type_of_typing ht).

(** The completeness property of the sort reader, proved from normalization
    in [TemplateAnnotationCompleteness]. *)
Definition SortReaderComplete : Type :=
  forall Γ A (hA : is_type Γ A),
    {result & read_type_sort Γ A hA = Some result}.

(** Exposure always answers. *)
Lemma exposure_of_reader (reads : SortReaderComplete)
    Γ A (hA : is_type Γ A) :
    {result & expose_type_head Γ A hA = Some result}.
Proof. eexists. reflexivity. Qed.

Definition inferred_term (Γ : context) (raw : Ast.term) : Type :=
  { t : term & { A : term &
    ∥ typing Σ Γ t A * template_adaptation raw (trans t) ∥ } }.
Definition sorted_term (Γ : context) (raw : Ast.term) : Type :=
  { t : term & { s : sort &
    ∥ typing Σ Γ t (tSort s) * template_adaptation raw (trans t) ∥ } }.

Definition expose_sort {Γ raw} (inferred : inferred_term Γ raw) :
    option (sorted_term Γ raw).
Proof.
  destruct inferred as [t [A hpf]].
  destruct (expose_type_head Γ A
    (is_type_of_typing (map_squash fst hpf))) as [[u exposed]|]; [|exact None].
  refine (match u as u0 return ∥ exposed_head Σ Γ A u0 ∥ ->
      option (sorted_term Γ raw) with
  | tSort s => fun e => Some (existT _ t (existT _ s _))
  | _ => fun _ => None
  end exposed).
  destruct hpf as [hpf0].
  destruct (transport_exposed_type (sq hpf0.1) e) as [htrans].
  exact (sq (htrans, hpf0.2)).
Defined.

Definition product_term (Γ : context) (raw : Ast.term) : Type :=
  { f : term & { na : aname & { sA : sort & { sB : sort & { A : term & { B : term &
    ∥ ((typing Σ Γ f (tProd na sA sB A B) *
      lift_typing typing Σ Γ (j_vass_s na A sA)) *
      typing Σ (Γ ,, vass na sA A) B (tSort sB)) *
      template_adaptation raw (trans f) ∥ } } } } } }.

Definition expose_product_head {Γ raw} (inferred : inferred_term Γ raw) :
    option (product_term Γ raw).
Proof.
  destruct inferred as [t [A hpf]].
  destruct (expose_type_head Γ A
    (is_type_of_typing (map_squash fst hpf))) as [[u exposed]|]; [|exact None].
  refine (match u as u0 return ∥ exposed_head Σ Γ A u0 ∥ ->
      option (product_term Γ raw) with
  | tProd na sA sB D C => fun e => _
  | _ => fun _ => None
  end exposed).
  refine (Some (existT _ t (existT _ na (existT _ sA (existT _ sB
    (existT _ D (existT _ C _))))))).
  destruct (transport_exposed_type (map_squash fst hpf) e) as [hf].
  destruct hpf as [hpf0]. destruct e as [[convs normal]].
  destruct wfΣ as [wfΣ'].
  destruct (annotated_typing_boundary (wfΣ := wfΣ') hpf0.1) as [s hA].
  destruct (convs s hA) as [hp conv].
  exact (sq (((hf, annotated_prod_decl hp), recovered_product_codom hp), hpf0.2)).
Defined.

(** Computational caches need not retain the unreduced domain or codomain of the
    inferred product. In particular, an unused let can mention the inductive
    being declared even though its reduct does not. Reduce these hidden caches
    before copying them into an application. The subject and its erasure are
    unchanged; product congruence justifies the new assigned type. *)
Definition normalize_cache_head Γ C (hC : is_type Γ C) :
    { C' : term & ∥ exposed_head Σ Γ C C' ∥ } :=
  normalize Γ C hC.

Definition normalized_cache Γ C s : Type :=
  { C' : term & ∥ (typing Σ Γ C' (tSort s) *
    cumulSpec0 typing Σ Γ Conv C C' (tSort s)) * TypingCertificates.whnf Σ Γ C' ∥ }.

(** Rebuild neutral cache subterms, then expose the resulting type's head.
    Head normality is checked again because reducing a subterm may expose a
    redex in the rebuilt application. *)
Definition cache_typed {Γ U s} (hU : ∥ typing Σ Γ U (tSort s) ∥) : typed_term (Σ := Σ) Γ U :=
  map_squash (fun h => existT _ (tSort s) h) hU.

Definition normalize_cache_subterms (depth : nat) Γ C U s
    (hp : ∥ typing Σ Γ U (tSort s) *
      cumulSpec0 typing Σ Γ Conv C U (tSort s) ∥) : normalized_cache Γ C s.
Proof.
  pose (U' := reduce_cache_argument wfΣ hInj (reduce_cache_head normalize) depth Γ U
    (cache_typed (map_squash fst hp))).
  assert (rebuilt : ∥ typing Σ Γ U' (tSort s) *
    cumulSpec0 typing Σ Γ Conv U U' (tSort s) ∥).
  { pose proof wfΣ as [w]. pose proof hInj as [inj]. destruct hp as [[typed converted]].
    exact (sq (reduce_cache_argument_sound wfΣ hInj _ w inj depth Γ U _ _ typed)). }
  destruct (normalize_cache_head Γ U' (sorted_is_type (map_squash fst rebuilt)))
    as [U'' exposed'].
  exists U''. destruct wfΣ as [w]. destruct hInj as [inj].
  destruct hp as [[typed converted]]. destruct rebuilt as [[typed' rebuilt_conversion]].
  destruct exposed' as [[red' normal']].
  destruct (red' s typed') as [typed'' final_conversion].
  apply sq. split; [split|exact normal'].
  * exact typed''.
  * pose proof (closed := wf_local_closed_context (wfΣ := w) (typing_wf_local typed)).
    eapply cumul_Trans; [exact closed|exact converted|].
    eapply cumul_Trans; [exact closed|exact rebuilt_conversion|exact final_conversion].
Defined.

(** Head reduction is repeated down a product's domain and codomain. Depth
    bounds this traversal; head evaluation itself has a total fallback. *)
Fixpoint normalize_cache_products (depth : nat) Γ C s
    (hC : ∥ typing Σ Γ C (tSort s) ∥) {struct depth} : normalized_cache Γ C s.
Proof.
  destruct (normalize_cache_head Γ C (sorted_is_type hC)) as [C' exposed].
  assert (head : ∥ typing Σ Γ C' (tSort s) *
    cumulSpec0 typing Σ Γ Conv C C' (tSort s) ∥).
  { destruct wfΣ as [w]. destruct hInj as [inj].
    destruct hC as [hC0]. destruct exposed as [[red normal]].
    exact (sq (red s hC0)). }
  destruct depth as [|depth].
  - exists C'. exact (sq2 pair head (map_squash snd exposed)).
  - refine (match C' as U return
      ∥ typing Σ Γ U (tSort s) * cumulSpec0 typing Σ Γ Conv C U (tSort s) ∥ ->
      ∥ TypingCertificates.whnf Σ Γ U ∥ -> normalized_cache Γ C s with
    | tProd na sA sB A B => fun hp normal => _
    | tInd ind inst args => fun hp normal => _
    | U => fun hp normal => normalize_cache_subterms depth Γ C U s hp
    end head (map_squash snd exposed)).
    + assert (hA : ∥ typing Σ Γ A (tSort sA) ∥).
      { destruct hp as [[typed conv]]. exact (sq (unlift_TypUniv (annotated_prod_decl typed))). }
      assert (hB : ∥ typing Σ (Γ ,, vass na sA A) B (tSort sB) ∥).
      { destruct hp as [[typed conv]]. exact (sq (recovered_product_codom typed)). }
      destruct (normalize_cache_products depth Γ A sA hA) as [A' pA].
      destruct (normalize_cache_products depth (Γ ,, vass na sA A) B sB hB)
        as [B' pB].
      exists (tProd na sA sB A' B').
      destruct wfΣ as [w]. destruct hp as [[typed converted]].
      destruct pA as [[[typedA domains] normalA]].
      destruct pB as [[[typedB codomains] normalB]].
      pose proof (decl := annotated_prod_decl typed).
      assert (products : cumulSpec0 typing Σ Γ Conv (tProd na sA sB A B)
          (tProd na sA sB A' B') (tSort (Sort.sort_of_product sA sB))).
      { eapply cumul_Prod; try reflexivity.
        - exact (typing_wf_sort w typedA).
        - exact (typing_wf_sort w typedB).
        - exact decl.
        - exact domains.
        - exact codomains. }
      assert (natural : typing Σ Γ (tProd na sA sB A B)
        (tSort (Sort.sort_of_product sA sB))).
      { apply type_Prod; [exact decl|exact (recovered_product_codom typed)]. }
      pose proof (products' := conversion_along_cumul_path Γ Conv _ _ _ _
        (typing_unique_path w Γ _ _ _ natural typed) products).
      apply sq. split; [split|apply TypingCertificates.dn_whnf_prod].
      * exact (cumul_typing w Γ Conv _ _ _ products').2.
      * eapply cumul_Trans; [|exact converted|exact products'].
        exact (wf_local_closed_context (wfΣ := w) (typing_wf_local typed)).
    + exists (tInd ind inst (map_typed Γ
        (reduce_cache_argument wfΣ hInj (reduce_cache_head normalize) depth Γ) args
        (typed_ind_members (cache_typed (map_squash fst hp))))).
      pose proof wfΣ as [w]. pose proof hInj as [inj].
      destruct hp as [[typed converted]].
      destruct (typed_ind_arguments _ _ _ _ _ typed) as [md [id [declared [instance inputs]]]].
      pose proof (natural := type_Ind Σ Γ _ _ _ md id
        (typing_wf_local typed) declared instance inputs).
      assert (arguments : cumul_ctx_inst
        (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A) Γ args
        (map_typed Γ (reduce_cache_argument wfΣ hInj (reduce_cache_head normalize) depth Γ) args
          (typed_ind_members (cache_typed (map_squash fst (sq (typed, converted))))))
        (List.rev (ind_telescope md id inst))).
      { apply (map_typed_spines wfΣ hInj _ depth Γ _ _ inputs).
        intros t' typed' T' h'. exact (reduce_cache_argument_sound wfΣ hInj _ w inj depth Γ _ _ _ h').2. }
      assert (nodes : cumulSpec0 typing Σ Γ Conv (tInd ind inst args)
        (tInd ind inst (map_typed Γ
          (reduce_cache_argument wfΣ hInj (reduce_cache_head normalize) depth Γ) args
          (typed_ind_members (cache_typed (map_squash fst (sq (typed, converted)))))))
        (tSort id.(ind_sort)@[inst])).
      { eapply cumul_Ind; try eassumption; try reflexivity. exact (typing_wf_local typed). }
      pose proof (nodes' := conversion_along_cumul_path Γ Conv _ _ _ _
        (typing_unique_path w Γ _ _ _ natural typed) nodes).
      apply sq. split; [split|apply TypingCertificates.dn_whnf_ind].
      * exact (cumul_typing w Γ Conv _ _ _ nodes').2.
      * eapply cumul_Trans; [|exact converted|exact nodes'].
        exact (wf_local_closed_context (wfΣ := w) (typing_wf_local typed)).

Defined.

Definition normalize_product_caches {Γ raw}
    (product : product_term Γ raw) : product_term Γ raw.
Proof.
  destruct product as [f [na [sA [sB [A [B hp]]]]]].
  assert (hA : ∥ typing Σ Γ A (tSort sA) ∥).
  { destruct hp as [[[[hf hA] hB] readback]]. exact (sq (unlift_TypUniv hA)). }
  destruct (normalize_cache_products (size A) Γ A sA hA)
    as [A' domain].
  assert (hB : ∥ typing Σ (Γ ,, vass na sA A) B (tSort sB) ∥).
  { destruct hp as [[[[hf hA0] hB0] readback]]. exact (sq hB0). }
  destruct (normalize_cache_products (size B) (Γ ,, vass na sA A) B sB hB)
    as [B' cache].
  refine (existT _ f (existT _ na (existT _ sA (existT _ sB
    (existT _ A' (existT _ B' _)))))).
  (* Keep conversion evidence opaque when clients inspect the returned caches. *)
  abstract (
    destruct hp as [[[[hf hA0] hB0] readback]];
    destruct domain as [[[hA' domains] normalA]];
    destruct cache as [[[hB' codomains] normal]];
    destruct wfΣ as [w]; destruct hInj as [inj];
    assert (products : cumulSpec0 typing Σ Γ Conv (tProd na sA sB A B)
      (tProd na sA sB A' B') (tSort (Sort.sort_of_product sA sB))) by
      (eapply cumul_Prod; try reflexivity;
       [exact (typing_wf_sort w hA') | exact (typing_wf_sort w hB0)
       | exact hA0 | exact domains | exact codomains]);
    pose proof (new_product := (cumul_typing w Γ Conv _ _ _ products).2);
    assert (hf' : typing Σ Γ f (tProd na sA sB A' B')) by
      (eapply type_Cumul; [exact hf | exact new_product | exact products]);
    exact (sq (((hf', annotated_prod_decl new_product),
      recovered_product_codom new_product), readback))).
Defined.

Definition expose_product {Γ raw} (inferred : inferred_term Γ raw) :
    option (product_term Γ raw) :=
  option_map (normalize_product_caches)
    (expose_product_head inferred).

Lemma normalize_product_caches_subject Γ raw (product : product_term Γ raw) :
  (normalize_product_caches product).π1 = product.π1.
Proof.
  destruct product as [f [na [sA [sB [A [B hp]]]]]].
  unfold normalize_product_caches. destruct normalize_cache_products. destruct normalize_cache_products. reflexivity.
Qed.

Lemma normalize_product_caches_codomain_normal Γ raw (product : product_term Γ raw) :
  let result := normalize_product_caches product in
  ∥ TypingCertificates.whnf Σ (Γ ,, vass product.π2.π1 product.π2.π2.π1 product.π2.π2.π2.π2.π1)
      result.π2.π2.π2.π2.π2.π1 ∥.
Proof.
  destruct product as [f [na [sA [sB [A [B hp]]]]]].
  unfold normalize_product_caches. destruct normalize_cache_products as [A' domain].
  destruct normalize_cache_products as [B' cache].
  cbn. exact (map_squash snd cache).
Qed.

Lemma normalize_product_caches_codomain_conversion Γ raw (product : product_term Γ raw) :
  ∥ cumulSpec0 typing Σ
      (Γ ,, vass product.π2.π1 product.π2.π2.π1 product.π2.π2.π2.π2.π1)
      Conv product.π2.π2.π2.π2.π2.π1
      (normalize_product_caches product).π2.π2.π2.π2.π2.π1
      (tSort product.π2.π2.π2.π1) ∥.
Proof.
  destruct product as [f [na [sA [sB [A [B hp]]]]]].
  unfold normalize_product_caches. destruct normalize_cache_products as [A' domain].
  destruct normalize_cache_products as [B' cache].
  cbn. exact (map_squash (fun certificate => certificate.1.2) cache).
Qed.

Lemma normalize_product_caches_domain_normal Γ raw (product : product_term Γ raw) :
  ∥ TypingCertificates.whnf Σ Γ (normalize_product_caches product).π2.π2.π2.π2.π1 ∥.
Proof.
  destruct product as [f [na [sA [sB [A [B hp]]]]]].
  unfold normalize_product_caches. destruct normalize_cache_products as [A' domain].
  destruct normalize_cache_products as [B' cache].
  cbn. exact (map_squash snd domain).
Qed.

Lemma normalize_product_caches_domain_conversion Γ raw (product : product_term Γ raw) :
  ∥ cumulSpec0 typing Σ Γ Conv product.π2.π2.π2.π2.π1
      (normalize_product_caches product).π2.π2.π2.π2.π1
      (tSort product.π2.π2.π1) ∥.
Proof.
  destruct product as [f [na [sA [sB [A [B hp]]]]]].
  unfold normalize_product_caches. destruct normalize_cache_products as [A' domain].
  destruct normalize_cache_products as [B' cache].
  cbn. exact (map_squash (fun certificate => certificate.1.2) domain).
Qed.
End Exposure.

Section Checking.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).

Definition checked_term (Γ : context) (raw : Ast.term) (A : term) : Type :=
  { t : term & ∥ typing Σ Γ t A * template_adaptation raw (trans t) ∥ }.

Definition align_type_sort {Γ A s s'} (hA : ∥ typing Σ Γ A (tSort s) ∥)
    (hs' : wf_sort Σ s') (equal : normal_sort_eqb Σ s s' = true) :
    ∥ typing Σ Γ A (tSort s') ∥.
Proof.
  destruct wfΣ as [wfΣ']. destruct hA as [hA'].
  apply sq. eapply type_Cumul; [exact hA'| |].
  - apply type_Sort; [exact (typing_wf_local hA')|exact hs'].
  - apply cumul_Sort;
      [exact (typing_wf_local hA')|exact (typing_wf_sort wfΣ' hA')|exact hs'|].
    now apply normal_sort_eqb_spec.
Defined.

(** The sort a sort lives at, which is what the conversion checker is called
    with when two TYPES are compared. *)
Definition sort_of_sort {Γ A s} (hA : ∥ typing Σ Γ A (tSort s) ∥) :
    ∥ typing Σ Γ (tSort s) (tSort (Sort.super s)) ∥.
Proof.
  destruct wfΣ as [wfΣ']. destruct hA as [hA'].
  apply sq. apply type_Sort;
    [exact (typing_wf_local hA')|exact (typing_wf_sort wfΣ' hA')].
Defined.

(** Equality of the inferred and expected types succeeds without reduction or
    normalization. Otherwise sorts are exposed and the safe comparator checks
    conversion before constructing a type conversion. *)
Definition check_inferred {Γ raw A s} (expected : ∥ typing Σ Γ A (tSort s) ∥)
    (inferred : inferred_term (Σ := Σ) Γ raw) :
    option (checked_term Γ raw A).
Proof.
  destruct inferred as [t [I hpf]].
  destruct (Classes.eq_dec I A) as [same|different].
  - refine (Some (existT _ t _)). rw -same. exact hpf.
  - destruct (computed_assigned_sort wfΣ normalize
      (map_squash fst hpf)) as [[sI hI']|]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ sI s) _). intro equal.
    (* the expected sort's well-formedness is DECIDED on the syntax, not read
       out of the expected typing: that typing is a proposition, so a proof
       taken from it would block every statement about this function from
       computing. *)
    destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [hs|invalid]; [|exact None].
    pose proof (hIA := align_type_sort hI' hs equal).
    destruct (isconv_term_view wfΣ hInj hNorm hComparison
      hIA expected (sort_of_sort expected)) as [conv|error no]; [|exact None].
    refine (Some (existT _ t _)).
    destruct hpf as [hpf]. destruct conv as [conv]. destruct expected as [expected'].
    exact (sq (type_Cumul _ _ _ _ _ _ hpf.1 expected' conv, hpf.2)).
Defined.
End Checking.

(** The universe graph decides implication of constraints. Proofs of the graph
    specification are confined to the two certificate fields. *)
Section ConstraintDecision.
Import UnivLoopChecking.UnivLoopChecking UnivConstraintType.ConstraintType Clauses.FLS.

Definition computational_constraints_dec ϕ cstrs :
    {valid_constraints ϕ cstrs} + {~ valid_constraints ϕ cstrs}.
Proof.
  set (levels := LevelSet.union (univ_constraints_levels ϕ) (univ_constraints_levels cstrs)).
  set (uctx := (LevelSet.remove Level.lzero levels, ϕ)).
  assert (hc : global_uctx_invariants uctx).
  { red. split.
    - intros hin. now apply LevelSet.remove_spec in hin.
    - red. cbn. subst levels.
      eapply (declared_univ_cstrs_levels_subset (univ_constraints_levels ϕ)).
      all: try solve [lsets | reflexivity].
      intros cl hin. apply declared_univ_cstr_levels_spec.
      intros l; rw univ_constraints_levels_spec. exists cl; split => //. }
  destruct (push_uctx init_model uctx) as [model|] eqn:pushed.
  - assert (spec : check_constraints_gen (checkb model) cstrs <-> valid_constraints ϕ cstrs).
    { assert (hm : model_of_uctx model uctx) by now apply push_uctx_init_model_sat.
      assert (hcs : global_uctx_invariants (uctx.1, cstrs)).
      { cbn. red. cbn. split.
        - lsets.
        - red. cbn. rw levelset_add_remove /levels levelset_add_union.
          eapply (declared_univ_cstrs_levels_subset (univ_constraints_levels cstrs)).
          all: try solve [lsets | reflexivity].
          apply declared_univ_cstrs_levels_spec. }
      exact (check_constraints_spec model uctx hc hm cstrs hcs). }
    destruct (check_constraints_gen (checkb model) cstrs) eqn:checked.
    + left. now apply spec.
    + right. intro valid. apply spec in valid. discriminate valid.
  - left. red. intros v sat.
    apply (push_uctx_init_model_unsat hc) in pushed.
    exfalso. apply pushed. now exists v.
Defined.

End ConstraintDecision.
Close Scope levels_scope.

Section Instances.
Context {cf : checker_flags} {Σ : global_env_ext}.
Definition instance_dec (univs : universes_decl) (u : Instance.t) :
    {consistent_instance_ext Σ univs u} + {~ consistent_instance_ext Σ univs u}.
Proof.
  unfold consistent_instance_ext, consistent_instance. destruct univs as [|[levels constraints]].
  - exact (Nat.eq_dec #|u| 0).
  - destruct (forallb (fun l => LevelSet.subset (Universe.levels l) (global_ext_levels Σ)) u) eqn:declared.
    + destruct (Nat.eq_dec #|u| #|levels|) as [length|length].
      * destruct (computational_constraints_dec (global_ext_constraints Σ)
          (subst_instance_cstrs u constraints)) as [valid|invalid].
        -- left. repeat split; assumption.
        -- right. intros [_ [_ valid]]. contradiction.
      * right. intros [_ [length' _]]. contradiction.
    + right. intros [declared' _]. discriminate declared'.
Defined.
End Instances.

Section Telescopes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma reverse_subst_telescope σ Δ :
  List.rev (subst_telescope σ 0 Δ) = subst_context σ 0 (List.rev Δ).
Proof.
  pose proof (subst_telescope_subst_context σ 0 (List.rev Δ)) as e.
  rw List.rev_involutive in e. rw e List.rev_involutive. reflexivity.
Qed.

Definition telescope_head {Γ d Δ} (hw : wf_local Σ (Γ ,,, List.rev (d :: Δ))) :
    wf_local Σ (Γ ,, d).
Proof.
  cbn in hw. rw /app_context -app_assoc in hw.
  exact (All_local_env_app_inv hw).1.
Defined.

Definition telescope_argument_context {Γ Δ na A sd arg}
    (hw : wf_local Σ (Γ ,,, List.rev (vass na sd A :: Δ)))
    (ha : typing Σ Γ arg A) : wf_local Σ (Γ ,,, List.rev (subst_telescope [arg] 0 Δ)).
Proof.
  rw reverse_subst_telescope. eapply (substitution_wf_local (wfΣ := wfΣ) (Γ' := [vass na sd A])); [exact (subslet_ass_tip ha)|].
  cbn in hw. rw /app_context -app_assoc in hw. exact hw.
Defined.

Definition telescope_definition_context {Γ Δ na A sd b}
    (hw : wf_local Σ (Γ ,,, List.rev (vdef na sd b A :: Δ))) :
    wf_local Σ (Γ ,,, List.rev (subst_telescope [b] 0 Δ)).
Proof.
  pose proof (hb := unlift_TermTyp (All_local_env_tip (telescope_head hw)).2).
  rw reverse_subst_telescope. eapply (substitution_wf_local (wfΣ := wfΣ) (Γ' := [vdef na sd b A])); [exact (subslet_def_tip hb)|].
  cbn in hw. rw /app_context -app_assoc in hw. exact hw.
Defined.
End Telescopes.

(** ** The same, at squashed certificates

    The elaborator carries propositions, so every certified step above gets a
    wrapper that destructs the squashes and applies it.  The wrappers are the
    only form the elaborator uses; the certified lemmas keep their shape for
    the theory. *)
Section TelescopesSq.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥).

Definition telescope_head_sq {Γ d Δ}
    (hw : ∥ wf_local Σ (Γ ,,, List.rev (d :: Δ)) ∥) : ∥ wf_local Σ (Γ ,, d) ∥.
Proof. sq. exact (telescope_head hw). Defined.

Definition telescope_head_univ {Γ Δ na A sd}
    (hw : ∥ wf_local Σ (Γ ,,, List.rev (vass na sd A :: Δ)) ∥) :
    ∥ typing Σ Γ A (tSort sd) ∥.
Proof. sq. exact (unlift_TypUniv (All_local_env_tip (telescope_head hw)).2). Defined.

Definition telescope_argument_context_sq {Γ Δ na A sd arg}
    (hw : ∥ wf_local Σ (Γ ,,, List.rev (vass na sd A :: Δ)) ∥)
    (ha : ∥ typing Σ Γ arg A ∥) :
    ∥ wf_local Σ (Γ ,,, List.rev (subst_telescope [arg] 0 Δ)) ∥.
Proof. sq. exact (telescope_argument_context wfΣ hw ha). Defined.

Definition cons_abs_sq {Γ na s A} (hwΓ : ∥ wf_local Σ Γ ∥)
    (hA : ∥ typing Σ Γ A (tSort s) ∥)
    (rel : relevance_of_sort s = na.(binder_relevance)) :
    ∥ wf_local Σ (Γ ,, vass na s A) ∥.
Proof. sq. exact (localenv_cons_abs hwΓ (recovered_assumption hA rel)). Defined.

Definition cons_def_sq {Γ na s b A} (hwΓ : ∥ wf_local Σ Γ ∥)
    (hA : ∥ typing Σ Γ A (tSort s) ∥)
    (rel : relevance_of_sort s = na.(binder_relevance))
    (hb : ∥ typing Σ Γ b A ∥) : ∥ wf_local Σ (Γ ,, vdef na s b A) ∥.
Proof. sq. exact (localenv_cons_def hwΓ (recovered_definition hA rel hb)). Defined.

Definition telescope_definition_context_sq {Γ Δ na A sd b}
    (hw : ∥ wf_local Σ (Γ ,,, List.rev (vdef na sd b A :: Δ)) ∥) :
    ∥ wf_local Σ (Γ ,,, List.rev (subst_telescope [b] 0 Δ)) ∥.
Proof. sq. exact (telescope_definition_context wfΣ hw). Defined.
End TelescopesSq.

Section ArgumentSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Definition argument_result Γ raw Δ : Type :=
  { args : list term & ∥ ctx_inst (typing Σ) Γ args Δ *
    All2 template_adaptation raw (List.map trans args) ∥ }.

Fixpoint walk_arguments (fuel : nat) Γ (hwΓ : ∥ wf_local Σ Γ ∥) Δ
    (hwΔ : ∥ wf_local Σ (Γ ,,, List.rev Δ) ∥) raw {struct fuel} :
  option (argument_result Γ raw Δ).
Proof.
  destruct Δ as [|[na [b|] A sd] Δ].
  - destruct raw; [|exact None]. refine (Some (existT _ [] _)).
    apply sq. split; constructor.
  - destruct fuel as [|fuel]; [exact None|].
    destruct (walk_arguments fuel Γ hwΓ (subst_telescope [b] 0 Δ)
      (telescope_definition_context_sq wfΣ hwΔ) raw) as [[args hpf]|];
      [|exact None].
    refine (Some (existT _ args _)).
    destruct hpf as [[typed readback]]. apply sq.
    split; [now constructor|exact readback].
  - destruct fuel as [|fuel]; [exact None|]. destruct raw as [|arg raw]; [exact None|].
    destruct (infer Γ hwΓ arg) as [inferred|]; [|exact None].
    pose proof (hA := telescope_head_univ wfΣ hwΔ).
    destruct (check_inferred wfΣ hInj hNorm hComparison normalize hA inferred)
      as [[a hpa]|]; [|exact None].
    destruct (walk_arguments fuel Γ hwΓ (subst_telescope [a] 0 Δ)
      (telescope_argument_context_sq wfΣ hwΔ (map_squash fst hpa)) raw)
      as [[args hpf]|]; [|exact None].
    refine (Some (existT _ (a :: args) _)).
    destruct hpf as [[typed readback]]. destruct hpa as [[ha readback_a]].
    apply sq. split; [now constructor|now constructor].
Defined.
End ArgumentSearch.

Section ApplicationSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Fixpoint apply_arguments Γ (hwΓ : ∥ wf_local Σ Γ ∥) rawf
    (head : inferred_term (Σ := Σ) Γ rawf) rawargs {struct rawargs} :
    option (inferred_term (Σ := Σ) Γ (Ast.mkApps rawf rawargs)).
Proof.
  destruct rawargs as [|arg rawargs].
  - exact (Some head).
  - destruct (expose_product wfΣ hInj normalize head)
      as [[f [na [sA [sB [A [B hprod]]]]]]|]; [|exact None].
    destruct (infer Γ hwΓ arg) as [inferred|]; [|exact None].
    assert (hA : ∥ typing Σ Γ A (tSort sA) ∥).
    { destruct hprod as [[[[hf hA] hB] read_f]]. exact (sq (unlift_TypUniv hA)). }
    destruct (check_inferred wfΣ hInj hNorm hComparison normalize
      hA inferred) as [[a hpa]|]; [|exact None].
    assert (happ : ∥ typing Σ Γ (tApp na sA sB A B f a) (subst0 [a] B) *
      template_adaptation (Ast.mkApps rawf [arg])
        (trans (tApp na sA sB A B f a)) ∥).
    { destruct hprod as [[[[hf hA'] hB] read_f]]. destruct hpa as [[ha read_a]].
      apply sq. split.
      - eapply type_App; eassumption.
      - apply adapt_apps; [exact read_f|]. constructor; [exact read_a|constructor]. }
    destruct (apply_arguments Γ hwΓ (Ast.mkApps rawf [arg])
      (existT _ _ (existT _ _ happ)) rawargs) as [[t [T hpf]]|]; [|exact None].
    refine (Some (existT _ t (existT _ T _))).
    destruct hpf as [[ht' readback]]. apply sq. split; [exact ht'|].
    rw AstUtils.mkApps_app in readback. exact readback.
Defined.
End ApplicationSearch.

Section GlobalHeadSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Definition infer_inductive_head Γ (hwΓ : ∥ wf_local Σ Γ ∥) ind inst :
    option (inferred_term (Σ := Σ) Γ (Ast.tInd ind inst)).
Proof.
  refine (from_some (lookup_inductive Σ ind) _). intros [md id] lookup.
  assert (hd : declared_inductive Σ ind md id).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  destruct (instance_dec (Σ := Σ) md.(ind_universes) inst) as [hu|invalid]; [|exact None].
  pose (Δ := ind_telescope md id inst).
  pose (args := to_extended_list Δ).
  assert (hwΔ : ∥ wf_local Σ (Γ ,,, Δ) ∥).
  { sq. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ hd hu).1. }
  assert (hwΔ' : ∥ wf_local Σ ((Γ ,,, Δ) ,,, List.rev (List.rev Δ)) ∥).
  { sq. rw List.rev_involutive.
    exact (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΔ hd hu).1. }
  destruct (walk_arguments wfΣ hInj hNorm hComparison normalize infer
    #|Δ| (Γ ,,, Δ) hwΔ (List.rev Δ) hwΔ' (List.map trans args))
    as [[args' hpf]|]; [|exact None].
  destruct (computable_eq_dec args' args) as [same|different]; [|exact None].
  assert (typedArgs : ∥ ctx_inst (typing Σ) (Γ ,,, Δ) args (List.rev Δ) ∥).
  { rw -same. exact (map_squash fst hpf). }
  pose (T := tSort id.(ind_sort)@[inst]).
  refine (Some (existT _ (it_mkLambda_or_LetIn Δ T (Sort.super id.(ind_sort)@[inst]) (tInd ind inst args))
    (existT _ (it_type_of_lambda_or_LetIn Δ (T, Sort.super id.(ind_sort)@[inst])).1 _))).
  destruct hwΔ as [hwΔ0]. destruct typedArgs as [typedArgs0]. destruct wfΣ as [wfΣ'].
  assert (hs : wf_sort Σ id.(ind_sort)@[inst]).
  { destruct hwΓ as [hwΓ0].
    exact (conv_boundary_ind_telescope (wfΣ := wfΣ') hwΓ0 hd hu).2. }
  assert (hbody : typing Σ (Γ ,,, Δ) (tInd ind inst args) T).
  { eapply type_Ind; [exact hwΔ0|exact hd|exact hu|exact typedArgs0]. }
  assert (hT : typing Σ (Γ ,,, Δ) T (tSort (Sort.super id.(ind_sort)@[inst]))).
  { apply type_Sort; [exact hwΔ0|exact hs]. }
  apply sq. split.
  - exact (type_annotated_lambda (wfΣ := wfΣ') hbody hT).1.
  - apply adapt_ind_eta. exact (declared_inductive_telescope_closed wfΣ' ind md id inst hd).
Defined.

Definition infer_constructor_head Γ (hwΓ : ∥ wf_local Σ Γ ∥) ind k inst :
    option (inferred_term (Σ := Σ) Γ (Ast.tConstruct ind k inst)).
Proof.
  refine (from_some (lookup_constructor Σ ind k) _). intros [[md id] cd] lookup.
  assert (hd : declared_constructor Σ (ind, k) md id cd).
  { apply declared_constructor_from_gen. now apply lookup_constructor_declared_gen. }
  destruct (instance_dec (Σ := Σ) md.(ind_universes) inst) as [hu|invalid]; [|exact None].
  pose (Δ := cstr_telescope ind md cd inst).
  pose (args := to_extended_list Δ).
  assert (hwΔ : ∥ wf_local Σ (Γ ,,, Δ) ∥).
  { sq. exact (conv_boundary_cstr_telescope (wfΣ := wfΣ) hwΓ hd hu). }
  assert (hwΔ' : ∥ wf_local Σ ((Γ ,,, Δ) ,,, List.rev (List.rev Δ)) ∥).
  { sq. rw List.rev_involutive.
    exact (conv_boundary_cstr_telescope (wfΣ := wfΣ) hwΔ hd hu). }
  destruct (walk_arguments wfΣ hInj hNorm hComparison normalize infer
    #|Δ| (Γ ,,, Δ) hwΔ (List.rev Δ) hwΔ' (List.map trans args))
    as [[args' hpf]|]; [|exact None].
  destruct (computable_eq_dec args' args) as [same|different]; [|exact None].
  assert (typedArgs : ∥ ctx_inst (typing Σ) (Γ ,,, Δ) args (List.rev Δ) ∥).
  { rw -same. exact (map_squash fst hpf). }
  pose (T := cstr_node_type ind md cd inst args).
  refine (Some (existT _ (it_mkLambda_or_LetIn Δ T id.(ind_sort)@[inst] (tConstruct ind k inst args))
    (existT _ (it_type_of_lambda_or_LetIn Δ (T, id.(ind_sort)@[inst])).1 _))).
  destruct hwΔ as [hwΔ0]. destruct typedArgs as [typedArgs0]. destruct wfΣ as [wfΣ'].
  assert (hbody : typing Σ (Γ ,,, Δ) (tConstruct ind k inst args) T).
  { eapply type_Construct; [exact hwΔ0|exact hd|exact hu|exact typedArgs0]. }
  pose proof (hT := conv_boundary_cstr_type_sorting (wfΣ := wfΣ') hwΔ0 hd hu typedArgs0).
  apply sq. split.
  - exact (type_annotated_lambda (wfΣ := wfΣ') hbody hT).1.
  - apply adapt_construct_eta. exact (declared_constructor_telescope_closed wfΣ' ind k md id cd inst hd).
Defined.
Definition infer_saturated_application Γ (hwΓ : ∥ wf_local Σ Γ ∥) rawf rawargs :
    option (inferred_term (Σ := Σ) Γ (Ast.mkApps rawf rawargs)).
Proof.
  refine (match rawf as raw0 return option (inferred_term (Σ := Σ) Γ (Ast.mkApps raw0 rawargs)) with
  | Ast.tInd ind inst => _
  | Ast.tConstruct ind k inst => _
  | _ => None end).
  - refine (from_some (lookup_inductive Σ ind) _). intros [md id] lookup.
    assert (hd : declared_inductive Σ ind md id).
    { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
    destruct (instance_dec (Σ := Σ) md.(ind_universes) inst) as [hu|invalid]; [|exact None].
    pose (Δ := ind_telescope md id inst).
    assert (hwΔ : ∥ wf_local Σ (Γ ,,, List.rev (List.rev Δ)) ∥).
    { sq. rw List.rev_involutive.
      exact (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ hd hu).1. }
    destruct (walk_arguments wfΣ hInj hNorm hComparison normalize infer
      #|Δ| Γ hwΓ (List.rev Δ) hwΔ rawargs) as [[args hpf]|]; [|exact None].
    refine (Some (existT _ (tInd ind inst args)
      (existT _ (tSort id.(ind_sort)@[inst]) _))).
    destruct hpf as [[typed readargs]]. destruct hwΓ as [hwΓ0]. apply sq. split.
    + now eapply type_Ind.
    + apply adapt_apps; [apply adapt_refl|exact readargs].
  - refine (from_some (lookup_constructor Σ ind k) _). intros [[md id] cd] lookup.
    assert (hd : declared_constructor Σ (ind, k) md id cd).
    { apply declared_constructor_from_gen. now apply lookup_constructor_declared_gen. }
    destruct (instance_dec (Σ := Σ) md.(ind_universes) inst) as [hu|invalid]; [|exact None].
    pose (Δ := cstr_telescope ind md cd inst).
    assert (hwΔ : ∥ wf_local Σ (Γ ,,, List.rev (List.rev Δ)) ∥).
    { sq. rw List.rev_involutive.
      exact (conv_boundary_cstr_telescope (wfΣ := wfΣ) hwΓ hd hu). }
    destruct (walk_arguments wfΣ hInj hNorm hComparison normalize infer
      #|Δ| Γ hwΓ (List.rev Δ) hwΔ rawargs) as [[args hpf]|]; [|exact None].
    refine (Some (existT _ (tConstruct ind k inst args)
      (existT _ (cstr_node_type ind md cd inst args) _))).
    destruct hpf as [[typed readargs]]. destruct hwΓ as [hwΓ0]. apply sq. split.
    + now eapply type_Construct.
    + apply adapt_apps; [apply adapt_refl|exact readargs].
Defined.

Definition infer_application Γ (hwΓ : ∥ wf_local Σ Γ ∥) rawf rawargs :
    option (inferred_term (Σ := Σ) Γ (Ast.tApp rawf rawargs)).
Proof.
  refine (when_verified (negb (Ast.isApp rawf)) _). intro canonical.
  apply negb_true_iff in canonical.
  destruct rawargs as [|arg rawargs]; [exact None|].
  assert (same : Ast.mkApps rawf (arg :: rawargs) = Ast.tApp rawf (arg :: rawargs)).
  { unfold Ast.mkApps. destruct rawf; cbn in canonical; try discriminate; reflexivity. }
  destruct (infer_saturated_application Γ hwΓ rawf (arg :: rawargs))
    as [[t [A hpf]]|].
  - refine (Some (existT _ t (existT _ A _))). now rw -same.
  - destruct (infer Γ hwΓ rawf) as [head|]; [|exact None].
    destruct (apply_arguments wfΣ hInj hNorm hComparison normalize infer
      Γ hwΓ rawf head (arg :: rawargs)) as [[t [A hpf]]|]; [|exact None].
    refine (Some (existT _ t (existT _ A _))). now rw -same.
Defined.
End GlobalHeadSearch.

Section MetadataChecking.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).

Definition metadata_result Γ t := { A : term & ∥ typing Σ Γ t A ∥ }.
Definition metadata_sorted Γ t := { s : sort & ∥ typing Σ Γ t (tSort s) ∥ }.

Definition check_metadata_inferred {Γ t A s} (expected : ∥ typing Σ Γ A (tSort s) ∥)
    (inferred : metadata_result Γ t) : option (∥ typing Σ Γ t A ∥).
Proof.
  destruct inferred as [I ht].
  destruct (check_inferred wfΣ hInj hNorm hComparison normalize expected
    (existT _ t (existT _ I (map_squash (fun h => (h, adapt_refl _)) ht))))
    as [[t' hpf]|]; [|exact None].
  destruct (Classes.eq_dec t' t) as [same|different]; [|exact None].
  refine (Some _). rw -same. exact (map_squash fst hpf).
Defined.

Context (validate : forall Γ, ∥ wf_local Σ Γ ∥ -> forall t,
  option (metadata_result Γ t)).

Definition sort_metadata Γ (hw : ∥ wf_local Σ Γ ∥) t : option (metadata_sorted Γ t).
Proof.
  destruct (validate Γ hw t) as [[A ht]|]; [|exact None].
  destruct (expose_type_head normalize Γ A
    (is_type_of_typing wfΣ ht)) as [[u exposed]|]; [|exact None].
  exact (match u as u0 return ∥ exposed_head Σ Γ A u0 ∥ ->
      option (metadata_sorted Γ t) with
  | tSort s => fun e =>
      Some (existT _ s (transport_exposed_type wfΣ ht e))
  | _ => fun _ => None
  end exposed).
Defined.

Definition sort_metadata_at Γ (hw : ∥ wf_local Σ Γ ∥) t s :
    option (∥ typing Σ Γ t (tSort s) ∥).
Proof.
  destruct (sort_metadata Γ hw t) as [[s' ht]|]; [|exact None].
  destruct (Classes.eq_dec s' s) as [same|different].
  - refine (Some _). now rw -same.
  - destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ s' s) _). intro equal.
    exact (Some (align_type_sort wfΣ ht valid equal)).
Defined.

Definition check_metadata Γ (hw : ∥ wf_local Σ Γ ∥) t A :
    option (∥ typing Σ Γ t A ∥).
Proof.
  destruct (sort_metadata Γ hw A) as [[s hA]|]; [|exact None].
  destruct (validate Γ hw t) as [inferred|]; [|exact None].
  exact (check_metadata_inferred hA inferred).
Defined.

Fixpoint validate_context Γ (hw : ∥ wf_local Σ Γ ∥) Δ {struct Δ} :
    option (∥ wf_local Σ (Γ ,,, Δ) ∥).
Proof.
  destruct Δ as [|[na [b|] A sd] Δ].
  - exact (Some hw).
  - destruct (validate_context Γ hw Δ) as [hwΔ|]; [|exact None].
    destruct (sort_metadata_at (Γ ,,, Δ) hwΔ A sd) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sd) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    destruct (validate (Γ ,,, Δ) hwΔ b) as [inferred|]; [|exact None].
    destruct (check_metadata_inferred hA inferred) as [hb|]; [|exact None].
    refine (Some _). destruct hwΔ as [hwΔ0]. destruct hA as [hA0]. destruct hb as [hb0].
    apply sq. change (wf_local Σ ((Γ ,,, Δ) ,, vdef na sd b A)).
    constructor; [exact hwΔ0|exact (recovered_definition hA0 rel hb0)].
  - destruct (validate_context Γ hw Δ) as [hwΔ|]; [|exact None].
    destruct (sort_metadata_at (Γ ,,, Δ) hwΔ A sd) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sd) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    refine (Some _). destruct hwΔ as [hwΔ0]. destruct hA as [hA0].
    apply sq. change (wf_local Σ ((Γ ,,, Δ) ,, vass na sd A)).
    constructor; [exact hwΔ0|exact (recovered_assumption hA0 rel)].
Defined.

Fixpoint validate_arguments (fuel : nat) Γ (hwΓ : ∥ wf_local Σ Γ ∥) Δ
    (hwΔ : ∥ wf_local Σ (Γ ,,, List.rev Δ) ∥) args {struct fuel} :
    option (∥ ctx_inst (typing Σ) Γ args Δ ∥).
Proof.
  destruct Δ as [|[na [b|] A sd] Δ].
  - destruct args; [exact (Some (sq (ctx_inst_nil _ _)))|exact None].
  - destruct fuel as [|fuel]; [exact None|].
    destruct (validate_arguments fuel Γ hwΓ (subst_telescope [b] 0 Δ)
      (telescope_definition_context_sq wfΣ hwΔ) args) as [tail|]; [|exact None].
    refine (Some _). destruct tail as [tail0]. apply sq. now constructor.
  - destruct fuel as [|fuel]; [exact None|]. destruct args as [|arg args]; [exact None|].
    destruct (validate Γ hwΓ arg) as [inferred|]; [|exact None].
    pose proof (hA := telescope_head_univ wfΣ hwΔ).
    destruct (check_metadata_inferred hA inferred) as [ha|]; [|exact None].
    destruct (validate_arguments fuel Γ hwΓ (subst_telescope [arg] 0 Δ)
      (telescope_argument_context_sq wfΣ hwΔ ha) args) as [tail|]; [|exact None].
    refine (Some _). destruct tail as [tail0]. destruct ha as [ha0].
    apply sq. now constructor.
Defined.
End MetadataChecking.

(** Retain the typings already supplied by a dependent argument walk. *)
(** ** Certificates for arguments already checked

    [ctx_inst] types every argument, so each one HAS a type; but the type is
    inside the derivation, which is a proposition here, so it cannot be read
    out.  The type is read from syntax by [principal_type] instead, and the
    derivation only justifies the reading.  [All] over the arguments is data,
    so the squash distributes over it. *)
Definition argument_certificates_typed {cf : checker_flags} {Σ Γ args Δ}
    (typed : ctx_inst (typing Σ) Γ args Δ) :
    All (fun a => ∑ A : term, typing Σ Γ a A) args.
Proof.
  induction typed.
  - constructor.
  - constructor; [now eexists|exact IHtyped].
  - exact IHtyped.
Defined.

Definition All_hd {A} {P : A -> Type} {x l} (h : All P (x :: l)) : P x.
Proof. depelim h. assumption. Defined.

Definition All_tl {A} {P : A -> Type} {x l} (h : All P (x :: l)) : All P l.
Proof. depelim h. assumption. Defined.

Definition all2_hd {A B} {R : A -> B -> Type} {x y l l'}
    (h : All2 R (x :: l) (y :: l')) : R x y.
Proof. depelim h. assumption. Defined.

Definition all2_tl {A B} {R : A -> B -> Type} {x y l l'}
    (h : All2 R (x :: l) (y :: l')) : All2 R l l'.
Proof. depelim h. assumption. Defined.

Fixpoint distribute_squash {A} {P : A -> Type} (l : list A) :
    ∥ All P l ∥ -> All (fun a => ∥ P a ∥) l :=
  match l return ∥ All P l ∥ -> All (fun a => ∥ P a ∥) l with
  | [] => fun _ => All_nil
  | a :: l => fun h => All_cons (map_squash (fun hs => All_hd hs) h)
      (distribute_squash l (map_squash (fun hs => All_tl hs) h))
  end.

Fixpoint read_argument_certificates {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) Γ (args : list term)
    (justified : All (fun a => ∥ ∑ A : term, typing Σ Γ a A ∥) args) :
    option (All (metadata_result (Σ := Σ) Γ) args).
Proof.
  destruct args as [|arg args].
  - exact (Some All_nil).
  - refine (from_some (principal_type Σ Γ arg) _). intros T reading.
    destruct (read_argument_certificates cf Σ wfΣ Γ args (All_tl justified))
      as [tail|]; [|exact None].
    refine (Some (All_cons (existT _ T _) tail)).
    destruct wfΣ as [wfΣ']. destruct (All_hd justified) as [[A hA]].
    exact (sq (principal_type_typing wfΣ' hA reading)).
Defined.

Definition argument_certificates {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) {Γ args Δ} (typed : ∥ ctx_inst (typing Σ) Γ args Δ ∥) :
    option (All (metadata_result (Σ := Σ) Γ) args) :=
  read_argument_certificates wfΣ Γ args
    (distribute_squash args (map_squash argument_certificates_typed typed)).

(** Certificate spines are traversed by transparent functions: the types
    remain data, while typing proofs stay inside the certificate payloads. *)
Fixpoint skip_argument_certificates {A} {P : A -> Type} (n : nat) (args : list A)
    (certificates : All P args) : All P (List.skipn n args).
Proof.
  destruct n as [|n]; [exact certificates|].
  destruct args as [|arg args]; [exact All_nil|].
  exact (skip_argument_certificates A P n args (All_tl certificates)).
Defined.

Fixpoint drop_prefix_certificates {A} {P : A -> Type} (prefix suffix : list A)
    (certificates : All P (prefix ++ suffix)) : All P suffix.
Proof.
  destruct prefix as [|arg prefix]; [exact certificates|].
  exact (drop_prefix_certificates A P prefix suffix (All_tl certificates)).
Defined.

Lemma typed_inductive_arguments {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ind u args T md id}
    (declared : declared_inductive Σ ind md id) (typed : typing Σ Γ (tInd ind u args) T) :
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)).
Proof.
  depind typed.
  - assert (same : mdecl = md /\ idecl = id).
    { pose proof declared as left. pose proof d as right.
      unshelve eapply declared_inductive_to_gen in left; tea.
      unshelve eapply declared_inductive_to_gen in right; tea.
      exact (declared_inductive_inj left right). }
    destruct same as [-> ->]. assumption.
  - eauto.
Qed.

Section KnownArguments.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).

Definition split_argument_certificates Γ arg args
    (certificates : All (metadata_result (Σ := Σ) Γ) (arg :: args)) :
    metadata_result (Σ := Σ) Γ arg * All (metadata_result (Σ := Σ) Γ) args :=
  match certificates in All _ terms return
    match terms with
    | [] => unit
    | head :: tail => metadata_result (Σ := Σ) Γ head * All (metadata_result (Σ := Σ) Γ) tail
    end
  with
  | All_nil => tt
  | All_cons _ _ head tail => (head, tail)
  end.

(** Check existing argument certificates against another telescope. In
    particular, exposed scrutinee indices are never recursively revalidated. *)
Fixpoint check_argument_certificates (fuel : nat) Γ (hwΓ : ∥ wf_local Σ Γ ∥) Δ
    (hwΔ : ∥ wf_local Σ (Γ ,,, List.rev Δ) ∥) args
    (certificates : All (metadata_result (Σ := Σ) Γ) args) {struct fuel} :
    option (∥ ctx_inst (typing Σ) Γ args Δ ∥).
Proof.
  destruct Δ as [|[na [b|] A sd] Δ].
  - destruct args; [exact (Some (sq (ctx_inst_nil _ _)))|exact None].
  - destruct fuel as [|fuel]; [exact None|].
    destruct (check_argument_certificates fuel Γ hwΓ (subst_telescope [b] 0 Δ)
      (telescope_definition_context_sq wfΣ hwΔ) args certificates) as [tail|];
      [|exact None].
    refine (Some _). destruct tail as [tail0]. apply sq. now constructor.
  - destruct fuel as [|fuel]; [exact None|]. destruct args as [|arg args]; [exact None|].
    destruct (split_argument_certificates Γ arg args certificates) as [inferred rest].
    pose proof (hA := telescope_head_univ wfΣ hwΔ).
    destruct (check_metadata_inferred wfΣ hInj hNorm hComparison normalize
      hA inferred) as [ha|]; [|exact None].
    destruct (check_argument_certificates fuel Γ hwΓ (subst_telescope [arg] 0 Δ)
      (telescope_argument_context_sq wfΣ hwΔ ha) args rest) as [tail|]; [|exact None].
    refine (Some _). destruct tail as [tail0]. destruct ha as [ha0].
    apply sq. now constructor.
Defined.
End KnownArguments.

(** Canonical variables are certified by lookup, without examining the types
    stored in their declarations. *)
Fixpoint variable_certificates {cf : checker_flags} {Σ : global_env_ext}
    Γ (hwΓ : ∥ wf_local Σ Γ ∥) args :
    option (All (metadata_result (Σ := Σ) Γ) args).
Proof.
  destruct args as [|arg args]; [exact (Some All_nil)|].
  refine (match arg as a return option (All (metadata_result (Σ := Σ) Γ) (a :: args)) with
    | tRel n => _ | _ => None end).
  refine (from_some (nth_error Γ n) _). intros d lookup.
  destruct (@variable_certificates cf Σ Γ hwΓ args) as [tail|]; [|exact None].
  refine (Some _). constructor; [|exact tail].
  exists (lift0 (S n) d.(decl_type)). sq. now eapply type_Rel.
Defined.

Definition lift_argument_certificates {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) {Γ args} Δ (hwΔ : ∥ wf_local Σ (Γ ,,, Δ) ∥)
    (certificates : All (metadata_result (Σ := Σ) Γ) args) :
    All (metadata_result (Σ := Σ) (Γ ,,, Δ)) (map (lift0 #|Δ|) args).
Proof.
  induction certificates as [|arg args [A typed] tail ih]; cbn.
  - constructor.
  - constructor; [|exact ih].
    exists (lift0 #|Δ| A). sq. exact (weakening Σ Γ Δ arg A wfΣ hwΔ typed).
Defined.

Definition lift_argument_certificates_at {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) {Γ args} Δ (hwΔ : ∥ wf_local Σ (Γ ,,, Δ) ∥)
    n (length : #|Δ| = n)
    (certificates : All (metadata_result (Σ := Σ) Γ) args) :
    All (metadata_result (Σ := Σ) (Γ ,,, Δ)) (map (lift0 n) args).
Proof.
  induction certificates as [|arg args [A typed] tail ih]; cbn.
  - constructor.
  - constructor; [|exact ih].
    exists (lift0 n A). rw -length. sq.
    exact (weakening Σ Γ Δ arg A wfΣ hwΔ typed).
Defined.

Section PredicateCertificates.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).

Definition certify_predicate_context Γ (hwΓ : ∥ wf_local Σ Γ ∥) ind md id u params cache
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : ∥ ctx_inst (typing Σ) Γ params
      (List.rev (subst_instance u md.(ind_params))) ∥)
    (cached : eq_context_upto_names cache (ind_predicate_context ind md id)) :
    option (∥ wf_local Σ
      (Γ ,,, case_predicate_context_gen ind md id params u (forget_types cache)) ∥).
Proof.
  pose (indices := expand_lets_ctx md.(ind_params) id.(ind_indices)).
  pose (Δ := inst_case_context params u indices).
  assert (hwΔ : ∥ wf_local Σ (Γ ,,, Δ) ∥).
  { sq. exact (recovered_index_context_wf wfΣ hwΓ declared instance parameters). }
  destruct (variable_certificates (Γ ,,, Δ) hwΔ (to_extended_list indices))
    as [variables|]; [|exact None].
  destruct (argument_certificates wfΣ parameters) as [params_cert|]; [|exact None].
  pose (lifted := lift_argument_certificates wfΣ Δ hwΔ params_cert).
  pose (certificates := All_app_inv (metadata_result (Σ := Σ) (Γ ,,, Δ))
    (map (lift0 #|Δ|) params) (to_extended_list indices) lifted variables).
  pose (tel := ind_telescope md id u).
  assert (hwTel : ∥ wf_local Σ ((Γ ,,, Δ) ,,, List.rev (List.rev tel)) ∥).
  { rw List.rev_involutive. destruct hwΔ as [hwΔ0].
    exact (map_squash (fun w =>
      (conv_boundary_ind_telescope (wfΣ := w) hwΔ0 declared instance).1) wfΣ). }
  destruct (check_argument_certificates wfΣ hInj hNorm hComparison normalize
    #|tel| (Γ ,,, Δ) hwΔ (List.rev tel) hwTel
    (map (lift0 #|Δ|) params ++ to_extended_list indices) certificates)
    as [arguments|]; [|exact None].
  refine (Some _).
  destruct wfΣ as [wfΣ']. destruct hwΓ as [hwΓ0]. destruct hwΔ as [hwΔ0].
  destruct parameters as [parameters0]. destruct arguments as [arguments0].
  assert (head : typing Σ (Γ ,,, Δ)
    (tInd ind u (map (lift0 #|indices|) params ++ to_extended_list indices))
    (tSort id.(ind_sort)@[u])).
  { assert (size : #|Δ| = #|indices|) by (unfold Δ, inst_case_context; now len).
    rw -size. exact (type_Ind Σ (Γ ,,, Δ) ind u _ md id hwΔ0 declared instance arguments0). }
  exact (sq (recovered_cached_predicate_context_wf wfΣ'
    (recovered_predicate_context_wf wfΣ' hwΓ0 declared instance parameters0 head) cached)).
Defined.
End PredicateCertificates.

Section BranchCertificates.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ Property1 Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).

(** Assemble a branch result type from the retained motive and declaration
    certificates. All checks walk declared telescopes; none traverses the
    annotations of a generated term. *)
Definition certify_case_branch_type Γ (hwΓ : ∥ wf_local Σ Γ ∥) ind md id p
    (parameters : ∥ ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (returns : ∥ typing Σ (Γ ,,, case_predicate_context ind md id p)
      p.(preturn) (tSort p.(psort)) ∥)
    i cd (declared : declared_constructor Σ (ind, i) md id cd)
    br (cached : eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd))
    (hwBranch : ∥ wf_local Σ
      (Γ ,,, case_branch_context ind md p (forget_types br.(bcontext)) cd) ∥) :
    option (∥ typing Σ (Γ ,,, (case_branch_type ind md id p br
      (case_motive (case_predicate_context ind md id p) p) i cd).1)
      (case_branch_type ind md id p br
        (case_motive (case_predicate_context ind md id p) p) i cd).2
      (tSort p.(psort)) ∥).
Proof.
  pose (Δ := case_branch_context ind md p (forget_types br.(bcontext)) cd).
  pose (nargs := #|cd.(cstr_args)|).
  assert (length : #|Δ| = nargs).
  { unfold Δ. rw (case_branch_context_eq cached) inst_case_branch_context_length.
    pose proof (size := All2_length cached). now rw cstr_branch_context_length in size. }
  pose (indices := map (subst (List.rev p.(pparams)) nargs)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) nargs)
      (map (subst_instance p.(puinst)) cd.(cstr_indices)))).
  assert (conclusion : ∥ typing Σ (Γ ,,, Δ)
    (tInd ind p.(puinst) (map (lift0 nargs) p.(pparams) ++ indices))
    (tSort id.(ind_sort)@[p.(puinst)]) ∥).
  { destruct hwBranch as [hwBranch0]. destruct wfΣ as [wfΣ'].
    destruct hwΓ as [hwΓ0]. destruct parameters as [parameters0]. apply sq.
    pose proof (canonical := recovered_branch_conclusion wfΣ' hwΓ0 declared instance parameters0).
    eapply context_cumulativity_typing; [|exact hwBranch0|exact canonical].
    apply conv_ctx_cumul_ctx. unfold Δ. rw (case_branch_context_eq cached).
    apply alpha_names_cc; [now apply inst_case_context_alpha|].
    now rw -(case_branch_context_eq cached). }
  assert (indices_typed : ∥ ctx_inst (typing Σ) (Γ ,,, Δ)
    (map (lift0 nargs) p.(pparams) ++ indices)
    (List.rev (ind_telescope md id p.(puinst))) ∥).
  { sq. exact (typed_inductive_arguments wfΣ (proj1 declared) conclusion). }
  destruct (argument_certificates wfΣ indices_typed) as [all_indices|]; [|exact None].
  pose (index_certificates := drop_prefix_certificates
    (map (lift0 nargs) p.(pparams)) indices all_indices).
  destruct (variable_certificates (Γ ,,, Δ) hwBranch (to_extended_list cd.(cstr_args)))
    as [variables|]; [|exact None].
  destruct (argument_certificates wfΣ parameters) as [params_cert|]; [|exact None].
  pose (lifted := lift_argument_certificates_at wfΣ Δ hwBranch nargs length params_cert).
  pose (known := All_app_inv (metadata_result (Σ := Σ) (Γ ,,, Δ))
    (map (lift0 nargs) p.(pparams)) (to_extended_list cd.(cstr_args)) lifted variables).
  pose (tel := cstr_telescope ind md cd p.(puinst)).
  assert (hwTel : ∥ wf_local Σ ((Γ ,,, Δ) ,,, List.rev (List.rev tel)) ∥).
  { rw List.rev_involutive. destruct hwBranch as [hwBranch0].
    exact (map_squash (fun w =>
      conv_boundary_cstr_telescope (wfΣ := w) hwBranch0 declared instance) wfΣ). }
  destruct (check_argument_certificates wfΣ hInj hNorm hComparison normalize
    #|tel| (Γ ,,, Δ) hwBranch (List.rev tel) hwTel
    (map (lift0 nargs) p.(pparams) ++ to_extended_list cd.(cstr_args)) known)
    as [arguments|]; [|exact None].
  pose (constructor := tConstruct ind i p.(puinst)
    (map (lift0 nargs) p.(pparams) ++ to_extended_list cd.(cstr_args))).
  assert (typed_constructor : ∥ typing Σ (Γ ,,, Δ) constructor
    (cstr_node_type ind md cd p.(puinst)
      (map (lift0 nargs) p.(pparams) ++ to_extended_list cd.(cstr_args))) ∥).
  { exact (sq2 (fun w args => type_Construct Σ (Γ ,,, Δ) ind i p.(puinst) _ md id cd
      w declared instance args) hwBranch arguments). }
  destruct (check_metadata_inferred wfΣ hInj hNorm hComparison normalize
    conclusion (existT _ _ typed_constructor)) as [checked_constructor|]; [|exact None].
  pose (predctx := case_predicate_context ind md id p).
  pose (ptel := lift_context nargs 0 predctx).
  assert (hwPredicate : ∥ wf_local Σ ((Γ ,,, Δ) ,,, List.rev (List.rev ptel)) ∥).
  { rw List.rev_involutive. unfold ptel. rw -length.
    exact (sq3 (fun w ret hb =>
      weakening_wf_local (wfΣ := w) (typing_wf_local ret) hb)
      wfΣ returns hwBranch). }
  assert (known_spine : All (metadata_result (Σ := Σ) (Γ ,,, Δ)) (indices ++ [constructor])).
  { apply All_app_inv; [exact index_certificates|].
    constructor; [|constructor].
    exists (cstr_node_type ind md cd p.(puinst)
      (map (lift0 nargs) p.(pparams) ++ to_extended_list cd.(cstr_args))).
    exact typed_constructor. }
  destruct (check_argument_certificates wfΣ hInj hNorm hComparison normalize
    #|ptel| (Γ ,,, Δ) hwBranch (List.rev ptel) hwPredicate
    (indices ++ [constructor]) known_spine) as [spine|]; [|exact None].
  refine (Some _).
  refine (sq4 (fun wfΣ' returns0 hwBranch0 spine0 => _) wfΣ returns hwBranch spine).
  assert (sorted : typing Σ (Γ ,,, predctx) (tSort p.(psort)) (tSort (Sort.super p.(psort)))).
  { apply type_Sort;
      [exact (typing_wf_local returns0)|exact (typing_wf_sort wfΣ' returns0)]. }
  pose proof (motive := type_annotated_lambda_prod returns0 sorted).
  pose proof (motive_type := type_annotated_prod sorted).
  assert (lifted_motive : typing Σ (Γ ,,, Δ)
    (lift0 nargs (case_motive predctx p))
    (it_mkProd_or_LetIn ptel (Sort.super p.(psort)) (tSort p.(psort)))).
  { pose proof (typed := weakening Σ Γ Δ _ _ wfΣ' hwBranch0 motive).
    rw length lift_it_mkProd_or_LetIn in typed. exact typed. }
  assert (lifted_type : typing Σ (Γ ,,, Δ)
    (it_mkProd_or_LetIn ptel (Sort.super p.(psort)) (tSort p.(psort)))
    (tSort (it_sort_of_prod predctx (Sort.super p.(psort))))).
  { pose proof (typed := weakening Σ Γ Δ _ _ wfΣ' hwBranch0 motive_type).
    rw length lift_it_mkProd_or_LetIn in typed. exact typed. }
  exact (type_app_spine_sort (wfΣ := wfΣ') spine0 lifted_motive lifted_type).
Defined.
End BranchCertificates.

Definition branch_type_checker {cf : checker_flags} {Σ : global_env_ext}
    Γ ind md id p ptm : Type :=
  forall i cd br,
    eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd) ->
    ∥ wf_local Σ (Γ ,,, case_branch_context ind md p (forget_types br.(bcontext)) cd) ∥ ->
    option (∥ typing Σ (Γ ,,, (case_branch_type ind md id p br ptm i cd).1)
      (case_branch_type ind md id p br ptm i cd).2 (tSort p.(psort)) ∥).

Definition metadata_branch_type_checker {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
    (normalize : annotated_head_exposure Σ)
    (validate : forall Γ, ∥ wf_local Σ Γ ∥ -> forall t,
      option (metadata_result (Σ := Σ) Γ t))
    Γ ind md id p ptm : branch_type_checker (Σ := Σ) Γ ind md id p ptm :=
  fun i cd br _ hw => sort_metadata_at wfΣ normalize validate _ hw
    (case_branch_type ind md id p br ptm i cd).2 p.(psort).

Definition declared_branch_type_checker {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
    (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
    (normalize : annotated_head_exposure Σ)
 Γ (hwΓ : ∥ wf_local Σ Γ ∥) ind md id p
    (parameters : ∥ ctx_inst (typing Σ) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (returns : ∥ typing Σ (Γ ,,, case_predicate_context ind md id p)
      p.(preturn) (tSort p.(psort)) ∥) :
    branch_type_checker (Σ := Σ) Γ ind md id p (case_motive (case_predicate_context ind md id p) p).
Proof.
  intros i cd br cached hwBranch.
  refine (from_some (lookup_constructor Σ ind i) _). intros [[md' id'] cd'] lookup.
  destruct (computable_eq_dec ((md', id'), cd') ((md, id), cd)) as [same|different]; [|exact None].
  assert (declared : declared_constructor Σ (ind, i) md id cd).
  { injection same as em ei ec. subst md' id' cd'.
    apply declared_constructor_from_gen. now apply lookup_constructor_declared_gen. }
  exact (certify_case_branch_type wfΣ hInj hNorm hComparison normalize
    Γ hwΓ ind md id p parameters instance returns i cd declared br cached hwBranch).
Defined.

Definition declaration_key (d : context_decl) :=
  (d.(decl_name).(binder_relevance), d.(decl_body), d.(decl_type), d.(decl_sort)).

Lemma declaration_key_sound d d' : declaration_key d = declaration_key d' -> eq_decl_upto_names d d'.
Proof.
  destruct d as [na [b|] A sd], d' as [na' [b'|] A' sd'];
    cbn [declaration_key]; intros [=]; subst; constructor; assumption.
Qed.
Lemma declaration_key_complete d d' : eq_decl_upto_names d d' -> declaration_key d = declaration_key d'.
Proof. intros h. destruct h; unfold eq_binder_annot in e; unfold declaration_key; cbn; now rw e. Qed.

Lemma context_keys_sound Γ Δ : List.map declaration_key Γ = List.map declaration_key Δ ->
    eq_context_upto_names Γ Δ.
Proof.
  induction Γ as [|d Γ ih] in Δ |- *; destruct Δ as [|d' Δ]; cbn; try discriminate.
  - intros _. constructor.
  - intro e. constructor.
    + apply (declaration_key_sound d d'). exact (f_equal (List.hd (declaration_key d)) e).
    + apply ih. exact (f_equal (@List.tl _) e).
Qed.
Lemma context_keys_complete Γ Δ : eq_context_upto_names Γ Δ ->
    List.map declaration_key Γ = List.map declaration_key Δ.
Proof. induction 1; cbn; [reflexivity|]. f_equal; [now apply declaration_key_complete|assumption]. Qed.

Definition context_names_dec Γ Δ : eq_context_upto_names Γ Δ + (eq_context_upto_names Γ Δ -> False).
Proof.
  destruct (decide_reflected (eqb_specT (List.map declaration_key Γ)
    (List.map declaration_key Δ))) as [same|different].
  - left. now apply context_keys_sound.
  - right. intro h. apply different. now apply context_keys_complete.
Defined.

Section CaseShapeChecking.
Context {cf : checker_flags} {Σ : global_env_ext}.
Definition check_case_shape ci (p : predicate term) md id :
    option (case_annotation_constraints (Σ := Σ) ci p p.(psort) md id p.(pindices)).
Proof.
  destruct (Nat.eq_dec md.(ind_npars) ci.(ci_npar)) as [npars|different]; [|exact None].
  refine (when_verified (wf_predicateb md id p) _). intro wfp.
  pose proof (pred := elimP (wf_predicateP md id p) wfp).
  destruct (instance_dec (Σ := Σ) md.(ind_universes) p.(puinst)) as [instance|invalid]; [|exact None].
  destruct (context_names_dec p.(pcontext) (ind_predicate_context ci.(ci_ind) md id)) as [names|invalid]; [|exact None].
  refine (when_verified (is_allowed_ind_elimination id.(ind_kelim) p.(psort)) _). intro elim.
  destruct (Classes.eq_dec (relevance_of_sort p.(psort)) ci.(ci_relevance)) as [rel|invalid]; [|exact None].
  refine (when_verified (negb (isCoFinite md.(ind_finite))) _). intro finite_test.
  assert (finite : isCoFinite md.(ind_finite) = false) by now apply negb_true_iff.
  refine (when_verified (negb (eta_record id)) _). intro eta_test.
  assert (eta : eta_record id = false) by now apply negb_true_iff.
  refine (Some _). constructor; assumption || reflexivity.
Defined.
End CaseShapeChecking.

Section MetadataFamilies.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
Context (validate : forall Γ, ∥ wf_local Σ Γ ∥ -> forall t,
  option (metadata_result (Σ := Σ) Γ t)).
Local Abbreviation sorted_at :=
  (sort_metadata_at wfΣ normalize validate).
Local Abbreviation context_check :=
  (validate_context wfΣ hInj hNorm hComparison normalize validate).
Local Abbreviation checked :=
  (check_metadata_inferred wfΣ hInj hNorm hComparison normalize).

Fixpoint validate_definitions Γ (hwΓ : ∥ wf_local Σ Γ ∥) Ξ
    (hwΞ : ∥ wf_local Σ (Γ ,,, Ξ) ∥) ds {struct ds} :
    option (∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
      All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) ds ∥).
Proof.
  destruct ds as [|d ds].
  - refine (Some _). apply sq. split; constructor.
  - destruct (sorted_at Γ hwΓ d.(dtype) d.(dsort)) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort d.(dsort)) d.(dname).(binder_relevance)) as [rel|invalid]; [|exact None].
    destruct (sorted_at (Γ ,,, Ξ) hwΞ (lift0 #|Ξ| d.(dtype)) d.(dsort)) as [hA'|]; [|exact None].
    destruct (validate (Γ ,,, Ξ) hwΞ d.(dbody)) as [body|]; [|exact None].
    destruct (checked hA' body) as [hb|]; [|exact None].
    destruct (validate_definitions Γ hwΓ Ξ hwΞ ds) as [tail|]; [|exact None].
    refine (Some _). destruct tail as [[types bodies]].
    destruct hA as [hA0]. destruct hA' as [hA0']. destruct hb as [hb0].
    apply sq. split.
    + constructor; [exact (recovered_assumption hA0 rel)|exact types].
    + constructor; [exact (recovered_body hA0' rel hb0)|exact bodies].
Defined.

Definition metadata_branch_condition Γ ci p ps md id ptm i cd br :=
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
  let cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd in
  (wf_local Σ (Γ ,,, cbty.1) *
   (typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 * typing Σ (Γ ,,, cbty.1) cbty.2 (tSort ps))).

Fixpoint validate_branches Γ (hwΓ : ∥ wf_local Σ Γ ∥) ci p ps md id ptm i cds brs
    {struct cds} :
    option (∥ All2i (metadata_branch_condition Γ ci p ps md id ptm) i cds brs ∥).
Proof.
  destruct cds as [|cd cds].
  - destruct brs; [|exact None]. refine (Some _). apply sq. constructor.
  - destruct brs as [|br brs]; [exact None|].
    destruct (context_names_dec br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)) as [names|invalid]; [|exact None].
    pose (cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd).
    destruct (context_check Γ hwΓ cbty.1) as [hwcb|]; [|exact None].
    destruct (sorted_at (Γ ,,, cbty.1) hwcb cbty.2 ps) as [hT|]; [|exact None].
    destruct (validate (Γ ,,, cbty.1) hwcb br.(bbody)) as [inferred|]; [|exact None].
    destruct (checked hT inferred) as [hb|]; [|exact None].
    destruct (validate_branches Γ hwΓ ci p ps md id ptm (S i) cds brs) as [tail|]; [|exact None].
    refine (Some _). destruct tail as [tail0]. destruct hwcb as [hwcb0].
    destruct hT as [hT0]. destruct hb as [hb0].
    exact (sq (All2i_cons (names, (hwcb0, (hb0, hT0))) tail0)).
Defined.
End MetadataFamilies.

Section ParameterContext.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Definition inductive_parameters_wf {Γ ind md id u}
    (hwΓ : wf_local Σ Γ) (hd : declared_inductive Σ ind md id)
    (hu : consistent_instance_ext Σ md.(ind_universes) u) :
    wf_local Σ (Γ ,,, subst_instance u md.(ind_params)).
Proof.
  pose proof (hw := (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ hd hu).1).
  unfold ind_telescope in hw.
  change (wf_local Σ (Γ ,,, map (subst_instance u) (md.(ind_params) ,,, id.(ind_indices)))) in hw.
  rw /app_context map_app -app_assoc in hw.
  exact (All_local_env_app_inv hw).1.
Defined.
End ParameterContext.

Section KernelMetadataSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
(** The kernel's guard predicate is abstract. A checker must receive a decision
    procedure for that predicate, as it receives a certified normalizer. *)
Context (guard_decision : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Local Abbreviation C := (check_metadata_inferred wfΣ hInj hNorm hComparison normalize).

Fixpoint validate_annotations (fuel : nat) Γ (hwΓ : ∥ wf_local Σ Γ ∥) t
    {struct fuel} : option (metadata_result (Σ := Σ) Γ t).
Proof.
  destruct fuel as [|fuel]; [exact None|].
  pose (V := validate_annotations fuel).
  pose (Sorted := sort_metadata_at wfΣ normalize V).
  pose (W := validate_context wfΣ hInj hNorm hComparison normalize V).
  pose (Args := validate_arguments wfΣ hInj hNorm hComparison normalize V).
  refine (match t as t0 return option (metadata_result (Σ := Σ) Γ t0) with
  | tRel n => _
  | tSort s => _
  | tProd na sA sB A B => _
  | tLambda na sA sB A B b => _
  | tLetIn na sd b A body B => _
  | tApp na sA sB A B f a => _
  | tConst c u => _
  | tInd ind u args => _
  | tConstruct ind k u args => _
  | tCase ci p c brs => _
  | tProj p u args s c => _
  | tFix ds n => _
  | tCoFix ds n => _
  | _ => None end).
  - refine (from_some (nth_error Γ n) _). intros d lookup.
    refine (Some (existT _ (lift0 (S n) d.(decl_type)) _)). sq. now eapply type_Rel.
  - destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid]; [|exact None].
    refine (Some (existT _ (tSort (Sort.super s)) _)). sq. now apply type_Sort.
  - destruct (Sorted Γ hwΓ A sA) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    pose proof (hw' := cons_abs_sq wfΣ hwΓ hA rel).
    destruct (Sorted (Γ ,, vass na sA A) hw' B sB) as [hB|]; [|exact None].
    refine (Some (existT _ (tSort (Sort.sort_of_product sA sB)) _)).
    sq. pose proof (hdecl := recovered_assumption hA rel). now apply type_Prod.
  - destruct (Sorted Γ hwΓ A sA) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    pose proof (hw' := cons_abs_sq wfΣ hwΓ hA rel).
    destruct (Sorted (Γ ,, vass na sA A) hw' B sB) as [hB|]; [|exact None].
    destruct (V (Γ ,, vass na sA A) hw' b) as [inferred|]; [|exact None].
    destruct (C hB inferred) as [hb|]; [|exact None].
    refine (Some (existT _ (tProd na sA sB A B) _)). sq.
    pose proof (hdecl := recovered_assumption hA rel). now apply type_Lambda.
  - destruct (Sorted Γ hwΓ A sd) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sd) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    destruct (V Γ hwΓ b) as [inferred|]; [|exact None].
    destruct (C hA inferred) as [hb|]; [|exact None].
    pose proof (hw' := cons_def_sq wfΣ hwΓ hA rel hb).
    destruct (sort_metadata wfΣ normalize V (Γ ,, vdef na sd b A) hw' B)
      as [[sB hB]|]; [|exact None].
    destruct (V (Γ ,, vdef na sd b A) hw' body) as [inferred_body|]; [|exact None].
    destruct (C hB inferred_body) as [hbody|]; [|exact None].
    refine (Some (existT _ (subst0 [b] B) _)). sq.
    pose proof (hdecl := recovered_definition hA rel hb). now eapply type_LetIn.
  - destruct (Sorted Γ hwΓ A sA) as [hA|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    pose proof (hw' := cons_abs_sq wfΣ hwΓ hA rel).
    destruct (Sorted (Γ ,, vass na sA A) hw' B sB) as [hB|]; [|exact None].
    assert (hProd : ∥ typing Σ Γ (tProd na sA sB A B)
      (tSort (Sort.sort_of_product sA sB)) ∥).
    { sq. pose proof (hdecl := recovered_assumption hA rel). now apply type_Prod. }
    destruct (V Γ hwΓ f) as [inferred_f|]; [|exact None].
    destruct (C hProd inferred_f) as [hf|]; [|exact None].
    destruct (V Γ hwΓ a) as [inferred_a|]; [|exact None].
    destruct (C hA inferred_a) as [ha|]; [|exact None].
    refine (Some (existT _ (subst0 [a] B) _)). sq.
    pose proof (hdecl := recovered_assumption hA rel). now eapply type_App.
  - refine (from_some (lookup_constant Σ c) _). intros decl lookup.
    assert (hd : declared_constant Σ c decl).
    { apply declared_constant_from_gen. now apply lookup_constant_declared_gen. }
    destruct (instance_dec (Σ := Σ) decl.(cst_universes) u) as [hu|invalid]; [|exact None].
    refine (Some (existT _ decl.(cst_type)@[u] _)). sq. now eapply type_Const.
  - refine (from_some (lookup_inductive Σ ind) _). intros [md id] lookup.
    assert (hd : declared_inductive Σ ind md id).
    { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
    destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [hu|invalid]; [|exact None].
    pose (Δ := ind_telescope md id u).
    assert (hwΔ : ∥ wf_local Σ (Γ ,,, List.rev (List.rev Δ)) ∥).
    { rw List.rev_involutive.
      exact (sq2 (fun w g =>
        (conv_boundary_ind_telescope (wfΣ := w) g hd hu).1) wfΣ hwΓ). }
    destruct (Args #|Δ| Γ hwΓ (List.rev Δ) hwΔ args) as [typed|]; [|exact None].
    refine (Some (existT _ (tSort id.(ind_sort)@[u]) _)). sq. now eapply type_Ind.
  - refine (from_some (lookup_constructor Σ ind k) _). intros [[md id] cd] lookup.
    assert (hd : declared_constructor Σ (ind,k) md id cd).
    { apply declared_constructor_from_gen. now apply lookup_constructor_declared_gen. }
    destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [hu|invalid]; [|exact None].
    pose (Δ := cstr_telescope ind md cd u).
    assert (hwΔ : ∥ wf_local Σ (Γ ,,, List.rev (List.rev Δ)) ∥).
    { rw List.rev_involutive.
      exact (sq2 (fun w g =>
        conv_boundary_cstr_telescope (wfΣ := w) g hd hu) wfΣ hwΓ). }
    destruct (Args #|Δ| Γ hwΓ (List.rev Δ) hwΔ args) as [typed|]; [|exact None].
    refine (Some (existT _ (cstr_node_type ind md cd u args) _)).
    sq. now eapply type_Construct.
  - refine (from_some (lookup_inductive Σ ci.(ci_ind)) _). intros [md id] lookup.
    assert (hd : declared_inductive Σ ci.(ci_ind) md id).
    { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
    destruct (check_case_shape (Σ := Σ) ci p md id) as [shape|]; [|exact None].
    pose (predctx := case_predicate_context ci.(ci_ind) md id p).
    destruct (W Γ hwΓ predctx) as [hwPred|]; [|exact None].
    destruct (Sorted (Γ ,,, predctx) hwPred p.(preturn) p.(psort)) as [hret|]; [|exact None].
    pose (Δ := ind_telescope md id p.(puinst)).
    assert (hwΔ : ∥ wf_local Σ (Γ ,,, List.rev (List.rev Δ)) ∥).
    { rw List.rev_involutive.
      exact (sq2 (fun w g => (conv_boundary_ind_telescope (wfΣ := w) g hd
        (recovery_case_instance ci p p.(psort) md id p.(pindices) shape)).1)
        wfΣ hwΓ). }
    destruct (Args #|Δ| Γ hwΓ (List.rev Δ) hwΔ (p.(pparams) ++ p.(pindices))) as [typed|]; [|exact None].
    assert (hInd : ∥ typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
      (tSort id.(ind_sort)@[p.(puinst)]) ∥).
    { sq. eapply type_Ind; [exact hwΓ|exact hd|exact (recovery_case_instance ci p p.(psort) md id p.(pindices) shape)|exact typed]. }
    destruct (V Γ hwΓ c) as [inferred|]; [|exact None].
    destruct (C hInd inferred) as [hc|]; [|exact None].
    destruct (decide_reflected (wf_branchesP id brs)) as [wfBrs|invalid]; [|exact None].
    destruct (validate_branches wfΣ hInj hNorm hComparison normalize V
      Γ hwΓ ci p p.(psort) md id (case_motive predctx p) 0 id.(ind_ctors) brs) as [typedBrs|]; [|exact None].
    refine (Some (existT _ (case_type predctx p p.(pindices) c) _)).
    destruct wfΣ as [wfΣ']. destruct hwΓ as [hwΓ0]. destruct hret as [hret0].
    destruct hc as [hc0]. destruct typed as [typed0]. destruct hwPred as [hwPred0].
    destruct typedBrs as [typedBrs0].
    assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
      md id p.(pindices) predctx).
    { destruct shape. constructor; assumption. }
    apply sq.
    eapply type_Case; [exact hd|exact hret0|exact hc0|exact side| |].
    + now constructor.
    + exact (case_type_sorting (wfΣ := wfΣ') hd hret0 side hc0).
  - refine (from_some (lookup_projection Σ p) _). intros [[[md id] cd] pd] lookup.
    destruct (Nat.eq_dec md.(ind_npars) p.(proj_npars)) as [npars|invalid]; [|exact None].
    assert (hd : declared_projection Σ p md id cd pd).
    { apply declared_projection_from_gen. eapply lookup_projection_declared_gen; eassumption. }
    destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [hu|invalid]; [|exact None].
    destruct (Nat.eq_dec #|args| md.(ind_npars)) as [length|invalid]; [|exact None].
    pose (Δ := ind_telescope md id u).
    assert (hwΔ : ∥ wf_local Σ (Γ ,,, List.rev (List.rev Δ)) ∥).
    { rw List.rev_involutive.
      exact (sq2 (fun w g =>
        (conv_boundary_ind_telescope (wfΣ := w) g (proj1 (proj1 hd)) hu).1)
        wfΣ hwΓ). }
    destruct (Args #|Δ| Γ hwΓ (List.rev Δ) hwΔ args) as [typedInd|]; [|exact None].
    assert (hInd : ∥ typing Σ Γ (tInd p.(proj_ind) u args)
      (tSort id.(ind_sort)@[u]) ∥).
    { sq. eapply type_Ind; [exact hwΓ|exact (proj1 (proj1 hd))|exact hu|exact typedInd]. }
    destruct (V Γ hwΓ c) as [inferred|]; [|exact None].
    destruct (C hInd inferred) as [hc|]; [|exact None].
    pose (P := subst_instance u md.(ind_params)).
    assert (hwP : ∥ wf_local Σ (Γ ,,, List.rev (List.rev P)) ∥).
    { rw List.rev_involutive.
      exact (sq2 (fun w g =>
        inductive_parameters_wf w g (proj1 (proj1 hd)) hu) wfΣ hwΓ). }
    destruct (Args #|P| Γ hwΓ (List.rev P) hwP args) as [typedPars|]; [|exact None].
    destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [validSort|invalid]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ (subst_instance_sort u pd.(proj_sort)) s) _). intro equal.
    assert (hT : ∥ typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u])
      (tSort (subst_instance_sort u pd.(proj_sort))) ∥).
    { exact (sq3 (fun w hc0 tp =>
        declared_projection_sorting (wfΣ := w) hd hc0 length tp)
        wfΣ hc typedPars). }
    pose proof (hT' := align_type_sort wfΣ hT validSort equal).
    refine (Some (existT _ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) _)).
    sq. eapply type_Proj;
      [exact hd|exact hu|exact hc|exact length|exact typedPars|exact hT'|].
    now apply normal_sort_eqb_spec.
  - destruct (W Γ hwΓ (fix_context ds)) as [hwΞ|]; [|exact None].
    destruct (validate_definitions wfΣ hInj hNorm hComparison normalize V
      Γ hwΓ (fix_context ds) hwΞ ds) as [hdefs|]; [|exact None].
    destruct (guard_decision Fix Γ ds) as [guarded|invalid]; [|exact None].
    refine (from_some (nth_error ds n) _). intros d lookup.
    refine (when_verified (wf_fixpoint Σ ds) _). intro wfFix.
    refine (Some (existT _ d.(dtype) _)). sq. destruct hdefs as [types bodies].
    now eapply type_Fix.
  - destruct (W Γ hwΓ (fix_context ds)) as [hwΞ|]; [|exact None].
    destruct (validate_definitions wfΣ hInj hNorm hComparison normalize V
      Γ hwΓ (fix_context ds) hwΞ ds) as [hdefs|]; [|exact None].
    destruct (guard_decision CoFix Γ ds) as [guarded|invalid]; [|exact None].
    refine (from_some (nth_error ds n) _). intros d lookup.
    refine (when_verified (wf_cofixpoint Σ ds) _). intro wfFix.
    refine (Some (existT _ d.(dtype) _)). sq. destruct hdefs as [types bodies].
    now eapply type_CoFix.
Defined.
End KernelMetadataSearch.

Section ProjectionSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Definition infer_projection Γ (hwΓ : ∥ wf_local Σ Γ ∥) p rawc :
    option (inferred_term (Σ := Σ) Γ (Ast.tProj p rawc)).
Proof.
  refine (from_some (lookup_projection Σ p) _). intros [[[md id] cd] pd] lookup.
  destruct (Nat.eq_dec md.(ind_npars) p.(proj_npars)) as [npars|invalid]; [|exact None].
  assert (hd : declared_projection Σ p md id cd pd).
  { apply declared_projection_from_gen. eapply lookup_projection_declared_gen; eassumption. }
  destruct (infer Γ hwΓ rawc) as [[c [I hpf]]|]; [|exact None].
  destruct (expose_type_head normalize Γ I
    (is_type_of_typing wfΣ (map_squash fst hpf))) as [[head exposed]|];
    [|exact None].
  refine (match head as head0 return ∥ exposed_head Σ Γ I head0 ∥ ->
    option (inferred_term (Σ := Σ) Γ (Ast.tProj p rawc)) with
  | tInd ind u args => fun e => _
  | _ => fun _ => None end exposed).
  destruct (computable_eq_dec ind p.(proj_ind)) as [same|different]; [|exact None].
  assert (hc' : ∥ typing Σ Γ c (tInd p.(proj_ind) u args) ∥).
  { rw -same.
    exact (transport_exposed_type wfΣ (map_squash fst hpf) e). }
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [hu|invalid]; [|exact None].
  destruct (Nat.eq_dec #|args| md.(ind_npars)) as [length|invalid]; [|exact None].
  pose (P := subst_instance u md.(ind_params)).
  assert (hwP : ∥ wf_local Σ (Γ ,,, List.rev (List.rev P)) ∥).
  { sq. rw List.rev_involutive.
    exact (inductive_parameters_wf wfΣ hwΓ (proj1 (proj1 hd)) hu). }
  assert (hargs : ∥ ctx_inst (typing Σ) Γ args
    (List.rev (ind_telescope md id u)) ∥).
  { sq. destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [headSort headTyped].
    exact (typed_inductive_arguments wfΣ (proj1 (proj1 hd)) headTyped). }
  destruct (argument_certificates wfΣ hargs) as [certificates|]; [|exact None].
  destruct (check_argument_certificates wfΣ hInj hNorm hComparison normalize
    #|P| Γ hwΓ (List.rev P) hwP args certificates) as [typedPars|]; [|exact None].
  refine (Some (existT _ (tProj p u args pd.(proj_sort)@[u] c)
    (existT _ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) _))).
  destruct hpf as [[hc readc]]. destruct hc' as [hc'0]. destruct wfΣ as [wfΣ'].
  destruct typedPars as [typedPars0]. apply sq. split.
  - exact (declared_projection_typing (wfΣ := wfΣ') hd hc'0 length typedPars0).
  - now apply adapt_proj.
Defined.
End ProjectionSearch.

Section CompoundSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).
Context (validate : forall Γ, ∥ wf_local Σ Γ ∥ -> forall t,
  option (metadata_result (Σ := Σ) Γ t)).
Local Abbreviation contexts :=
  (validate_context wfΣ hInj hNorm hComparison normalize validate).

Definition certify_adaptation Γ (hwΓ : ∥ wf_local Σ Γ ∥) raw t
    (readback : template_adaptation raw (trans t)) :
    option (inferred_term (Σ := Σ) Γ raw).
Proof.
  destruct (validate Γ hwΓ t) as [[A ht]|]; [|exact None].
  exact (Some (existT _ t (existT _ A
    (map_squash (fun h => (h, readback)) ht)))).
Defined.

Fixpoint recover_terms Γ (hwΓ : ∥ wf_local Σ Γ ∥) raws :
    option ({ts : list term & ∥ All2 template_adaptation raws (map trans ts) ∥}).
Proof.
  destruct raws as [|raw raws].
  - exact (Some (existT _ [] (sq All2_nil))).
  - destruct (infer Γ hwΓ raw) as [[t [A hpf]]|]; [|exact None].
    destruct (recover_terms Γ hwΓ raws) as [[ts tail]|]; [|exact None].
    refine (Some (existT _ (t :: ts) _)).
    destruct hpf as [[ht readback]]. destruct tail as [tail0].
    exact (sq (All2_cons readback tail0)).
Defined.

Fixpoint recover_branches Γ (hwΓ : ∥ wf_local Σ Γ ∥) (ci : inductive)
    (md : mutual_inductive_body) (p : predicate term)
    (cds : list constructor_body) (raws : list (Ast.branch Ast.term)) {struct cds} :
    option ({brs : list (branch term) &
      ∥ All2 (fun b b' => (Ast.bcontext b = Ast.bcontext b') *
        template_adaptation (Ast.bbody b) (Ast.bbody b')) raws
        (map (fun b => {| Ast.bcontext := map decl_name b.(bcontext); Ast.bbody := trans b.(bbody) |}) brs) ∥}).
Proof.
  destruct cds as [|cd cds].
  - destruct raws; [|exact None]. exact (Some (existT _ [] (sq All2_nil))).
  - destruct raws as [|raw raws]; [exact None|].
    pose (cache := map2 set_binder_name raw.(Ast.bcontext) (cstr_branch_context ci md cd)).
    destruct (computable_eq_dec raw.(Ast.bcontext) (map decl_name cache)) as [names|invalid]; [|exact None].
    pose (Δ := case_branch_context ci md p (map decl_name cache) cd).
    destruct (contexts Γ hwΓ Δ) as [hwΔ|]; [|exact None].
    destruct (infer (Γ ,,, Δ) hwΔ raw.(Ast.bbody)) as [[body [A hpf]]|]; [|exact None].
    destruct (recover_branches Γ hwΓ ci md p cds raws) as [[brs tail]|]; [|exact None].
    refine (Some (existT _ ({| bcontext := cache; bbody := body |} :: brs) _)).
    destruct hpf as [[ht readback]]. destruct tail as [tail0].
    apply sq. constructor; [exact (names, readback)|exact tail0].
Defined.

Fixpoint recover_typed_branches Γ (hwΓ : ∥ wf_local Σ Γ ∥) (ci : case_info)
    (md : mutual_inductive_body) (id : one_inductive_body) (p : predicate term)
    ptm i (cds : list constructor_body) (raws : list (Ast.branch Ast.term))
    (context_certificates : All (fun cd =>
      ∥ constructor_context_certificate (Σ := Σ) Γ ci.(ci_ind) md p cd ∥) cds)
    (sort_branches : branch_type_checker (Σ := Σ) Γ ci.(ci_ind) md id p ptm)
    {struct cds} :
    option ({brs : list (branch term) &
      ∥ All2 (fun b b' => (Ast.bcontext b = Ast.bcontext b') *
        template_adaptation (Ast.bbody b) (Ast.bbody b')) raws
        (map (fun b => {| Ast.bcontext := map decl_name b.(bcontext); Ast.bbody := trans b.(bbody) |}) brs) *
      All2i (metadata_branch_condition (Σ := Σ) Γ ci p p.(psort) md id ptm) i cds brs ∥}).
Proof.
  destruct cds as [|cd cds].
  - destruct raws; [|exact None]. refine (Some (existT _ [] _)).
    apply sq. split; constructor.
  - destruct raws as [|raw raws]; [exact None|].
    destruct (split_case_certificates cd cds context_certificates) as [context_rule rest_rules].
    pose (cache := map2 set_binder_name raw.(Ast.bcontext) (cstr_branch_context ci.(ci_ind) md cd)).
    destruct (computable_eq_dec raw.(Ast.bcontext) (map decl_name cache)) as [names|invalid]; [|exact None].
    destruct (context_names_dec cache (cstr_branch_context ci.(ci_ind) md cd)) as [cached|invalid]; [|exact None].
    pose (br := {| bcontext := cache; bbody := tRel 0 |}).
    pose (cbty := case_branch_type ci.(ci_ind) md id p br ptm i cd).
    pose proof (hwΔ := map_squash
      (fun c : constructor_context_certificate (Σ := Σ) Γ ci.(ci_ind) md p cd =>
        c br cached) context_rule).
    destruct (sort_branches i cd br cached hwΔ) as [hT|]; [|exact None].
    destruct (infer (Γ ,,, cbty.1) hwΔ raw.(Ast.bbody)) as [[body [A hpf]]|]; [|exact None].
    destruct (check_metadata_inferred wfΣ hInj hNorm hComparison normalize
      hT (existT _ A (map_squash fst hpf))) as [hb|]; [|exact None].
    destruct (recover_typed_branches Γ hwΓ ci md id p ptm (S i) cds raws rest_rules sort_branches)
      as [[brs tail]|]; [|exact None].
    refine (Some (existT _ ({| bcontext := cache; bbody := body |} :: brs) _)).
    destruct hpf as [[ht readback]]. destruct tail as [[tail0 typed]].
    destruct hwΔ as [hwΔ0]. destruct hT as [hT0]. destruct hb as [hb0].
    apply sq. split.
    + constructor; [exact (names, readback)|exact tail0].
    + constructor; [exact (cached, (hwΔ0, (hb0, hT0)))|exact typed].
Defined.

Definition infer_case Γ (hwΓ : ∥ wf_local Σ Γ ∥) ci (rawp : Ast.predicate Ast.term) rawc rawbrs :
    option (inferred_term (Σ := Σ) Γ (Ast.tCase ci rawp rawc rawbrs)).
Proof.
  refine (from_some (lookup_inductive Σ ci.(ci_ind)) _). intros [md id] lookup.
  assert (hd : declared_inductive Σ ci.(ci_ind) md id).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  destruct (infer Γ hwΓ rawc) as [[c [I hpf]]|]; [|exact None].
  destruct (expose_type_head normalize Γ I
    (is_type_of_typing wfΣ (map_squash fst hpf))) as [[head exposed]|];
    [|exact None].
  refine (match head as head0 return ∥ exposed_head Σ Γ I head0 ∥ ->
    option (inferred_term (Σ := Σ) Γ (Ast.tCase ci rawp rawc rawbrs)) with
  | tInd ind u args => fun e => _
  | _ => fun _ => None end exposed).
  destruct (computable_eq_dec ind ci.(ci_ind)) as [same|different]; [|exact None].
  assert (headtyped : ∥ typing Σ Γ c (tInd ci.(ci_ind) u args) ∥).
  { rw -same. exact (transport_exposed_type wfΣ (map_squash fst hpf) e). }
  assert (headargs : ∥ ctx_inst (typing Σ) Γ args
    (List.rev (ind_telescope md id u)) ∥).
  { sq. destruct (annotated_typing_boundary (wfΣ := wfΣ) headtyped) as [heads headsorted].
    exact (typed_inductive_arguments wfΣ hd headsorted). }
  destruct (argument_certificates wfΣ headargs) as [headarguments|]; [|exact None].
  destruct (instance_dec (Σ := Σ) md.(ind_universes) rawp.(Ast.puinst)) as [hu|invalid]; [|exact None].
  pose (partel := subst_instance rawp.(Ast.puinst) md.(ind_params)).
  assert (hwPars : ∥ wf_local Σ (Γ ,,, List.rev (List.rev partel)) ∥).
  { sq. rw List.rev_involutive. exact (inductive_parameters_wf wfΣ hwΓ hd hu). }
  destruct (walk_arguments wfΣ hInj hNorm hComparison normalize infer
    #|partel| Γ hwΓ (List.rev partel) hwPars rawp.(Ast.pparams))
    as [[params hparams]|]; [|exact None].
  pose proof (typedParams := map_squash fst hparams).
  pose proof (readparams := map_squash snd hparams).
  pose (cache := map2 set_binder_name rawp.(Ast.pcontext) (ind_predicate_context ci.(ci_ind) md id)).
  destruct (computable_eq_dec rawp.(Ast.pcontext) (map decl_name cache)) as [names|invalid]; [|exact None].
  destruct (context_names_dec cache (ind_predicate_context ci.(ci_ind) md id)) as [cached|invalid]; [|exact None].
  pose (Δ := case_predicate_context_gen ci.(ci_ind) md id params rawp.(Ast.puinst) (map decl_name cache)).
  destruct (certify_predicate_context wfΣ hInj hNorm hComparison normalize
    Γ hwΓ ci.(ci_ind) md id rawp.(Ast.puinst) params cache hd hu typedParams cached)
    as [hwΔ|]; [|exact None].
  destruct (infer (Γ ,,, Δ) hwΔ rawp.(Ast.preturn)) as [inferredret|]; [|exact None].
  destruct (expose_sort wfΣ normalize inferredret)
    as [[ret [ps hpret]]|]; [|exact None].
  pose proof (hret := map_squash fst hpret).
  pose proof (readret := map_squash snd hpret).
  pose (p := {| puinst := rawp.(Ast.puinst); pparams := params; pcontext := cache;
    preturn := ret; psort := ps; pindices := List.skipn ci.(ci_npar) args |}).
  destruct (check_case_shape (Σ := Σ) ci p md id) as [shape|]; [|exact None].
  pose (tel := ind_telescope md id p.(puinst)).
  assert (hwTel : ∥ wf_local Σ (Γ ,,, List.rev (List.rev tel)) ∥).
  { rw List.rev_involutive. destruct hwΓ as [hwΓ0].
    exact (map_squash (fun w => (conv_boundary_ind_telescope (wfΣ := w) hwΓ0 hd
      (recovery_case_instance ci p p.(psort) md id p.(pindices) shape)).1) wfΣ). }
  destruct (argument_certificates wfΣ typedParams) as [params_cert|]; [|exact None].
  pose (certificates := All_app_inv (metadata_result (Σ := Σ) Γ) params
    (List.skipn ci.(ci_npar) args) params_cert (skip_argument_certificates ci.(ci_npar) args headarguments)).
  destruct (check_argument_certificates wfΣ hInj hNorm hComparison normalize
    #|tel| Γ hwΓ (List.rev tel) hwTel (p.(pparams) ++ p.(pindices)) certificates)
    as [typedArgs|]; [|exact None].
  assert (hInd : ∥ typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    (tSort id.(ind_sort)@[p.(puinst)]) ∥).
  { sq. eapply type_Ind; [exact hwΓ|exact hd|exact
      (recovery_case_instance ci p p.(psort) md id p.(pindices) shape)|exact typedArgs]. }
  destruct (check_metadata_inferred wfΣ hInj hNorm hComparison normalize
    hInd (existT _ I (map_squash fst hpf))) as [checkedc|]; [|exact None].
  pose (predctx := case_predicate_context ci.(ci_ind) md id p).
  assert (context_certs : ∥ All (constructor_context_certificate (Σ := Σ) Γ
    ci.(ci_ind) md p) id.(ind_ctors) ∥).
  { sq. exact (recovered_constructor_context_certificates wfΣ (p := p) hwΓ hd hu typedParams). }
  destruct (recover_typed_branches Γ hwΓ ci md id p (case_motive predctx p) 0
    id.(ind_ctors) rawbrs (distribute_squash id.(ind_ctors) context_certs)
    (declared_branch_type_checker wfΣ hInj hNorm hComparison normalize
      Γ hwΓ ci.(ci_ind) md id p typedParams hu hret))
    as [[brs hbrs]|]; [|exact None].
  destruct (decide_reflected (wf_branchesP id brs)) as [wfBrs|invalid]; [|exact None].
  refine (Some (existT _ (tCase ci p c brs)
    (existT _ (case_type predctx p p.(pindices) c) _))).
  destruct wfΣ as [wfΣ']. destruct hwΓ as [hwΓ0]. destruct hpf as [[hc readc]].
  destruct hret as [hret0]. destruct readret as [readret0].
  destruct readparams as [readparams0]. destruct checkedc as [checkedc0].
  destruct typedArgs as [typedArgs0]. destruct hbrs as [[readbrs typedBrs]].
  destruct hwΔ as [hwΔ0]. destruct typedParams as [typedParams0].
  destruct hInd as [hInd0].
  assert (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
    md id p.(pindices) predctx).
  { destruct shape. constructor; assumption. }
  apply sq. split.
  - refine (type_Case Σ Γ ci p c brs p.(pindices) p.(psort) md id hd _ checkedc0 side _ _).
    + exact hret0.
    + now constructor.
    + exact (case_type_sorting (wfΣ := wfΣ') (p := p) hd hret0 side checkedc0).
  - apply adapt_case;
      [reflexivity|exact names|exact readparams0|exact readret0|exact readc|exact readbrs].
Defined.

Definition definition_readback (d : TemplateBasicAst.def Ast.term) (d' : TemplateBasicAst.def Ast.term) :=
  (TemplateBasicAst.dname d = TemplateBasicAst.dname d') *
  ((TemplateBasicAst.rarg d = TemplateBasicAst.rarg d') *
   (template_adaptation (TemplateBasicAst.dtype d) (TemplateBasicAst.dtype d') *
    template_adaptation (TemplateBasicAst.dbody d) (TemplateBasicAst.dbody d'))).
Definition translate_definition (d : def sort term) : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := d.(dname); TemplateBasicAst.dtype := trans d.(dtype);
     TemplateBasicAst.dbody := trans d.(dbody); TemplateBasicAst.rarg := d.(rarg) |}.

Definition definition_type_readback (raw : TemplateBasicAst.def Ast.term) (d : def sort term) :=
  (TemplateBasicAst.dname raw = d.(dname)) *
  ((TemplateBasicAst.rarg raw = d.(rarg)) *
    template_adaptation (TemplateBasicAst.dtype raw) (trans d.(dtype))).

Fixpoint recover_definition_types Γ (hwΓ : ∥ wf_local Σ Γ ∥) raws :
    option ({ds : mfixpoint & ∥ All2 definition_type_readback raws ds *
      All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥}).
Proof.
  destruct raws as [|raw raws].
  - refine (Some (existT _ [] _)). apply sq. split; constructor.
  - destruct (infer Γ hwΓ raw.(TemplateBasicAst.dtype)) as [inferred|]; [|exact None].
    destruct (expose_sort wfΣ normalize inferred)
      as [[A [s hpA]]|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort s) raw.(TemplateBasicAst.dname).(binder_relevance))
      as [rel|invalid]; [|exact None].
    destruct (recover_definition_types Γ hwΓ raws) as [[ds tail]|]; [|exact None].
    refine (Some (existT _ ({| dname := raw.(TemplateBasicAst.dname); dtype := A;
      dsort := s; dbody := tRel 0; rarg := raw.(TemplateBasicAst.rarg) |} :: ds) _)).
    destruct hpA as [[hA readA]]. destruct tail as [[tail0 typed]].
    apply sq. split.
    + constructor; [exact (eq_refl, (eq_refl, readA))|exact tail0].
    + constructor; [exact (recovered_assumption hA rel)|exact typed].
Defined.

(** The recursion is on the DECLARATIONS, which are data: the pairing
    certificate is a proposition now and cannot be recursed on. *)
Fixpoint recover_definition_bodies Γ (hwΓ : ∥ wf_local Σ Γ ∥) Ξ
    (hwΞ : ∥ wf_local Σ (Γ ,,, Ξ) ∥)
    raws ds (types : ∥ All2 definition_type_readback raws ds ∥)
    (typed : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥) {struct ds} :
    option ({out : mfixpoint & ∥ All2 definition_readback raws (map translate_definition out) *
      (All2 recursive_signature ds out *
        (All (on_def_type (lift_typing1 (typing Σ)) Γ) out *
         All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) out)) ∥}).
Proof.
  destruct ds as [|d ds].
  - destruct raws as [|raw raws]; [|exact None].
    refine (Some (existT _ [] _)). apply sq. split; [constructor|].
    split; [constructor|]. split; constructor.
  - destruct raws as [|raw raws]; [exact None|].
    pose proof (headtype := map_squash all2_hd types).
    pose proof (tailtypes := map_squash all2_tl types).
    pose proof (typedHead := map_squash (fun h => (recursive_types_split d ds h).1) typed).
    pose proof (typedTail := map_squash (fun h => (recursive_types_split d ds h).2) typed).
    assert (hA : ∥ typing Σ (Γ ,,, Ξ) (lift0 #|Ξ| d.(dtype)) (tSort d.(dsort)) ∥).
    { sq. exact (recursive_lifted_type wfΣ hwΞ typedHead). }
    destruct (infer (Γ ,,, Ξ) hwΞ raw.(TemplateBasicAst.dbody))
      as [[body [A hpb]]|]; [|exact None].
    destruct (check_metadata_inferred wfΣ hInj hNorm hComparison normalize
      hA (existT _ A (map_squash fst hpb))) as [hb|]; [|exact None].
    destruct (recover_definition_bodies Γ hwΓ Ξ hwΞ raws ds tailtypes typedTail)
      as [[out hout]|]; [|exact None].
    refine (Some (existT _ ({| dname := d.(dname); dtype := d.(dtype); dsort := d.(dsort);
      dbody := body; rarg := d.(rarg) |} :: out) _)).
    destruct hout as [[readout [same [outTypes outBodies]]]].
    destruct headtype as [[names [arguments readA]]]. destruct hpb as [[ht readbody]].
    destruct typedHead as [typedHead0]. destruct hA as [hA0]. destruct hb as [hb0].
    apply sq. split.
    + constructor; [exact (names, (arguments, (readA, readbody)))|exact readout].
    + split.
      * constructor; [repeat split; reflexivity|exact same].
      * split.
        -- constructor; [exact typedHead0|exact outTypes].
        -- constructor;
             [exact (recovered_body hA0 (recursive_declaration_relevance typedHead0) hb0)
             |exact outBodies].
Defined.

Definition infer_recursive (guard_decision : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
    Γ (hwΓ : ∥ wf_local Σ Γ ∥) kind raws n :
    option (inferred_term (Σ := Σ) Γ
      (match kind with Fix => Ast.tFix raws n | CoFix => Ast.tCoFix raws n end)).
Proof.
  destruct (recover_definition_types Γ hwΓ raws) as [[ds hds]|]; [|exact None].
  pose proof (types := map_squash fst hds).
  pose proof (typed := map_squash snd hds).
  assert (hwΞ : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥).
  { sq. exact (recursive_context_certificate wfΣ Γ ds typed hwΓ). }
  destruct (recover_definition_bodies Γ hwΓ (fix_context ds) hwΞ raws ds types typed)
    as [[out hout]|]; [|exact None].
  destruct (guard_decision kind Γ out) as [guarded|invalid]; [|exact None].
  refine (from_some (nth_error out n) _). intros d lookup.
  destruct kind.
  - refine (when_verified (wf_fixpoint Σ out) _). intro valid.
    refine (Some (existT _ (tFix out n) (existT _ d.(dtype) _))).
    destruct hout as [[readback [same [outTypes outBodies]]]].
    destruct hwΓ as [hwΓ0].
    assert (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out).
    { now rw -(recursive_signature_context ds out same). }
    apply sq. split.
    + now eapply type_Fix.
    + now apply adapt_fix.
  - refine (when_verified (wf_cofixpoint Σ out) _). intro valid.
    refine (Some (existT _ (tCoFix out n) (existT _ d.(dtype) _))).
    destruct hout as [[readback [same [outTypes outBodies]]]].
    destruct hwΓ as [hwΓ0].
    assert (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context out) Γ) out).
    { now rw -(recursive_signature_context ds out same). }
    apply sq. split.
    + now eapply type_CoFix.
    + now apply adapt_cofix.
Defined.
End CompoundSearch.

Section TemplateSearch.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
Context (guard_decision : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Local Abbreviation E := (expose_sort wfΣ normalize).
Local Abbreviation C := (check_inferred wfΣ hInj hNorm hComparison normalize).

Fixpoint infer_template (fuel : nat) Γ (hwΓ : ∥ wf_local Σ Γ ∥) raw {struct fuel} :
    option (inferred_term (Σ := Σ) Γ raw).
Proof.
  destruct fuel as [|fuel]; [exact None|].
  pose (I := infer_template fuel).
  refine (match raw as raw0 return option (inferred_term (Σ := Σ) Γ raw0) with
  | Ast.tRel n => _
  | Ast.tSort s => _
  | Ast.tProd na rawA rawB => _
  | Ast.tLambda na rawA rawb => _
  | Ast.tLetIn na rawb rawA rawbody => _
  | Ast.tCast rawt kind rawA => _
  | Ast.tApp rawf rawargs => _
  | Ast.tConst c u => _
  | Ast.tInd ind u => _
  | Ast.tConstruct ind k u => _
  | Ast.tProj p rawc => _
  | Ast.tCase ci p c brs => _
  | Ast.tFix ds n => _
  | Ast.tCoFix ds n => _
  | _ => None end).
  - refine (from_some (nth_error Γ n) _). intros d lookup.
    assert (typed : ∥ typing Σ Γ (tRel n) (lift0 (S n) d.(decl_type)) ∥).
    { sq. now eapply type_Rel. }
    destruct (reduced_principal_type wfΣ hInj Γ (tRel n)
      (lift0 (S n) d.(decl_type)) typed) as [A hA].
    refine (Some (existT _ (tRel n) (existT _ A _))).
    sq. split; [exact hA|apply adapt_refl].
  - destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid]; [|exact None].
    refine (Some (existT _ (tSort s) (existT _ (tSort (Sort.super s)) _))).
    sq. split; [now apply type_Sort|apply adapt_refl].
  - destruct (I Γ hwΓ rawA) as [inferredA|]; [|exact None].
    destruct (E inferredA) as [[A [sA hpA]]|]; [|exact None].
    destruct (I Γ hwΓ rawt) as [inferredt|]; [|exact None].
    destruct (C (map_squash fst hpA) inferredt) as [[t hpt]|]; [|exact None].
    refine (Some (existT _ t (existT _ A _))).
    destruct hpt as [[ht readt]]. apply sq.
    split; [exact ht|now apply adapt_cast].
  - destruct (I Γ hwΓ rawA) as [inferredA|]; [|exact None].
    destruct (E inferredA) as [[A [sA hpA]]|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    pose proof (hw' := cons_abs_sq wfΣ hwΓ (map_squash fst hpA) rel).
    destruct (I (Γ ,, vass na sA A) hw' rawB) as [inferredB|]; [|exact None].
    destruct (E inferredB) as [[B [sB hpB]]|]; [|exact None].
    refine (Some (existT _ (tProd na sA sB A B)
      (existT _ (tSort (Sort.sort_of_product sA sB)) _))).
    destruct hpA as [[hA readA]]. destruct hpB as [[hB readB]]. apply sq. split.
    + pose proof (hdecl := recovered_assumption hA rel). now apply type_Prod.
    + now apply adapt_prod.
  - destruct (I Γ hwΓ rawA) as [inferredA|]; [|exact None].
    destruct (E inferredA) as [[A [sA hpA]]|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    pose proof (hw' := cons_abs_sq wfΣ hwΓ (map_squash fst hpA) rel).
    destruct (I (Γ ,, vass na sA A) hw' rawb) as [[b [B hpb]]|]; [|exact None].
    destruct (computed_assigned_sort wfΣ normalize (map_squash fst hpb))
      as [[sB hB]|]; [|exact None].
    destruct (normalize_cache_products wfΣ hInj normalize (size B)
      (Γ ,, vass na sA A) B sB hB) as [B' cache].
    refine (Some (existT _ (tLambda na sA sB A B' b) (existT _ (tProd na sA sB A B') _))).
    destruct hpA as [[hA readA]]. destruct hpb as [[hb readb]].
    destruct cache as [[[hB' converted] normal]].
    assert (hb' : typing Σ (Γ ,, vass na sA A) b B').
    { eapply type_Cumul; [exact hb|exact hB'|exact converted]. }
    apply sq. split.
    + pose proof (hdecl := recovered_assumption hA rel). now apply type_Lambda.
    + now apply adapt_lambda.
  - destruct (I Γ hwΓ rawA) as [inferredA|]; [|exact None].
    destruct (E inferredA) as [[A [sd hpA]]|]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sd) na.(binder_relevance)) as [rel|invalid]; [|exact None].
    destruct (I Γ hwΓ rawb) as [inferredb|]; [|exact None].
    destruct (C (map_squash fst hpA) inferredb) as [[b hpb]|]; [|exact None].
    pose proof (hw' := cons_def_sq wfΣ hwΓ (map_squash fst hpA) rel (map_squash fst hpb)).
    destruct (I (Γ ,, vdef na sd b A) hw' rawbody) as [[body [B hpbody]]|]; [|exact None].
    destruct (computed_assigned_sort wfΣ normalize (map_squash fst hpbody))
      as [[sB hB]|]; [|exact None].
    destruct (normalize_cache_products wfΣ hInj normalize (size B)
      (Γ ,, vdef na sd b A) B sB hB) as [B' cache].
    refine (Some (existT _ (tLetIn na sd b A body B') (existT _ (subst0 [b] B') _))).
    destruct hpA as [[hA readA]]. destruct hpb as [[hb readb]].
    destruct hpbody as [[hbody readbody]].
    destruct cache as [[[hB' converted] normal]].
    assert (hbody' : typing Σ (Γ ,, vdef na sd b A) body B').
    { eapply type_Cumul; [exact hbody|exact hB'|exact converted]. }
    apply sq. split.
    + pose proof (hdecl := recovered_definition hA rel hb). now eapply type_LetIn.
    + now apply adapt_let.
  - exact (infer_application wfΣ hInj hNorm hComparison normalize I Γ hwΓ rawf rawargs).
  - refine (from_some (lookup_constant Σ c) _). intros decl lookup.
    assert (hd : declared_constant Σ c decl).
    { apply declared_constant_from_gen. now apply lookup_constant_declared_gen. }
    destruct (instance_dec (Σ := Σ) decl.(cst_universes) u) as [hu|invalid]; [|exact None].
    refine (Some (existT _ (tConst c u) (existT _ decl.(cst_type)@[u] _))).
    sq. split; [now eapply type_Const|apply adapt_refl].
  - destruct (infer_saturated_application wfΣ hInj hNorm hComparison normalize
      I Γ hwΓ (Ast.tInd ind u) []) as [saturated|].
    + exact (Some saturated).
    + exact (infer_inductive_head wfΣ hInj hNorm hComparison normalize I Γ hwΓ ind u).
  - destruct (infer_saturated_application wfΣ hInj hNorm hComparison normalize
      I Γ hwΓ (Ast.tConstruct ind k u) []) as [saturated|].
    + exact (Some saturated).
    + exact (infer_constructor_head wfΣ hInj hNorm hComparison normalize I Γ hwΓ ind k u).
  - exact (infer_case wfΣ hInj hNorm hComparison normalize I Γ hwΓ ci p c brs).
  - exact (infer_projection wfΣ hInj hNorm hComparison normalize I Γ hwΓ p rawc).
  - exact (infer_recursive wfΣ hInj hNorm hComparison normalize I guard_decision Γ hwΓ Fix ds n).
  - exact (infer_recursive wfΣ hInj hNorm hComparison normalize I guard_decision Γ hwΓ CoFix ds n).
Defined.
End TemplateSearch.

Section SearchInterface.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ).
Context (guard_decision : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** Fuel bounds annotation search and metadata validation. [None] is an
    unsuccessful search; it is not a certificate of untypability. *)
Definition check_template fuel {Γ} (hwΓ : ∥ wf_local Σ Γ ∥) raw {A s}
    (expected : ∥ typing Σ Γ A (tSort s) ∥) :
    option (checked_term (Σ := Σ) Γ raw A) :=
  match infer_template wfΣ hInj hNorm hComparison normalize guard_decision fuel Γ hwΓ raw with
  | Some inferred => check_inferred wfΣ hInj hNorm hComparison normalize expected inferred
  | None => None
  end.

Definition inferred_annotations {Γ raw} (result : inferred_term (Σ := Σ) Γ raw) : term := result.π1.
Definition inferred_annotations_type {Γ raw} (result : inferred_term (Σ := Σ) Γ raw) : term := result.π2.π1.

Theorem inference_search_sound fuel Γ (hwΓ : ∥ wf_local Σ Γ ∥) raw result :
    infer_template wfΣ hInj hNorm hComparison normalize guard_decision fuel Γ hwΓ raw = Some result ->
    ∥ typing Σ Γ (inferred_annotations result) (inferred_annotations_type result) *
    template_adaptation raw (trans (inferred_annotations result)) ∥.
Proof. intros _. exact result.π2.π2. Qed.

Theorem checking_search_sound fuel Γ (hwΓ : ∥ wf_local Σ Γ ∥) raw A s
    (expected : ∥ typing Σ Γ A (tSort s) ∥) result :
    check_template fuel hwΓ raw expected = Some result ->
    ∥ typing Σ Γ result.π1 A * template_adaptation raw (trans result.π1) ∥.
Proof. intros _. exact result.π2. Qed.

Definition search_for_conversion (fuel : nat) Γ (hwΓ : ∥ wf_local Σ Γ ∥) raw A s
    (expected : ∥ typing Σ Γ A (tSort s) ∥) :
    option ({adapted : Ast.term & ∥ template_adaptation raw adapted ∥ *
      typed_translation (Σ := Σ) Γ A adapted}).
Proof.
  destruct (check_template fuel hwΓ raw expected) as [[t hpf]|]; [|exact None].
  exact (Some (existT _ (trans t)
    (map_squash snd hpf, translate_typed_sq (map_squash fst hpf) expected))).
Defined.
End SearchInterface.
