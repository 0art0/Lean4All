(* Distributed under the terms of the MIT license. *)
(** Uniform source abstractions only inspect the selected parameter slice of
    their recursive family. Comparisons remain typed and proof-irrelevant;
    no syntactic reduction of proof parameters is used. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICPositivityReduction PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedComparisonAbstraction.
Set Default Goal Selector "!".
Lemma uniform_abstraction_owner_absent cmp Σ owner marker u nrec
 (different : owner.(inductive_mind) <> marker.(inductive_mind)) :
 forall parameters Γ source output,
 comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source output ->
 no_ind_occ owner.(inductive_mind) output.
Proof.
 fix descend 5. intros parameters Γ source output checked.
 destruct checked as [parameters Γ t absent|
 parameters Γ args nonproof uniform absent|
 parameters Γ ind ui args outputs nonproof foreign children|
 parameters Γ na sa sb A B A' B' nonproof domain body|
 parameters Γ na sa sb A B b A' b' nonproof domain body|
 parameters Γ t r output nonproof reduced rest|
 parameters Γ s s' A A' nonproof rest|
 parameters Γ T s' f f' nonproof rest]; cbn [no_ind_occ].
 - exact absent.
 - apply/andP. split.
   + apply negb_true_iff. destruct (owner.(inductive_mind) == marker.(inductive_mind)) eqn:same; [apply eqb_eq in same; congruence|reflexivity].
   + apply forallb_skipn. exact (All_forallb _ _ (All_impl absent (fun _ h => MRSquash.unbox h))).
 - apply/andP. split.
   + apply negb_true_iff. destruct (owner.(inductive_mind) == ind.(inductive_mind)) eqn:same; [apply eqb_eq in same; congruence|reflexivity].
   + clear nonproof. revert args outputs children. fix fields 3.
     intros args outputs children. destruct children as [|a b args outputs one rest]; cbn; [reflexivity|].
     apply/andP. split; [exact (descend _ _ _ _ one)|exact (fields _ _ rest)].
 - apply/andP. split; [exact (descend _ _ _ _ domain)|exact (descend _ _ _ _ body)].
 - apply/andP. split; [exact (descend _ _ _ _ domain)|exact (descend _ _ _ _ body)].
 - exact (descend _ _ _ _ rest).
 - exact (descend _ _ _ _ rest).
 - exact (descend _ _ _ _ rest).
Qed.
Module ModelNestedUniformLocality (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedComparisonAbstraction.ModelNestedComparisonAbstraction Z C.
Import L.
Section Slice.
Context (g g' : genv) (owner marker : inductive) (u : Instance.t)
 (formal : list term) (root : nat -> ZFSet)
 (constants : forall c ui v, g.(g_const) c ui v ≡ g'.(g_const) c ui v)
 (outside : genv_agree (fun kn => negb (owner.(inductive_mind) == kn)) g g')
 (formals : All (no_ind_occ owner.(inductive_mind)) formal)
 (slice : forall v args,
   g.(g_ind) owner u v (map (interp g v root) formal ++ args) ≡
   g'.(g_ind) owner u v (map (interp g v root) formal ++ args)).
Lemma uniform_formals_agree v :
 map (interp g v root) formal ≡ map (interp g' v root) formal.
Proof.
 clear slice. induction formals as [|t ts absent rest IH]; cbn; [reflexivity|].
 apply fequal2; [|exact (IH rest)].
 exact (interp_genv_noocc _ _ v t root _ constants outside absent).
Qed.
Lemma uniform_marker_agree :
 genv_agree (fun kn => negb (owner.(inductive_mind) == kn))
   (nested_marker_env g marker owner u formal root)
   (nested_marker_env g' marker owner u formal root).
Proof.
 destruct outside as [hc [hi [hk hb]]].
 split; [intros; apply constants|]. split; [|split; assumption].
 intros ind ui v args away. cbn [nested_marker_env g_ind].
 destruct ((ind == marker) && (ui == u)); [|exact (hi _ _ _ _ away)].
 refine (trans (slice v args) _). apply fequal, fequal2; [apply uniform_formals_agree|reflexivity].
Qed.
Lemma uniform_output_interpretation v E output : no_ind_occ owner.(inductive_mind) output ->
 interp (nested_marker_env g marker owner u formal root) v E output ≡
 interp (nested_marker_env g' marker owner u formal root) v E output.
Proof. apply interp_genv_noocc; [exact constants|exact uniform_marker_agree]. Qed.
End Slice.
Lemma uniform_observation_noocc g g' kn
 (constants : forall c ui v, g.(g_const) c ui v ≡ g'.(g_const) c ui v)
 (outside : genv_agree (fun name => negb (kn == name)) g g') v :
 forall t E values result, no_ind_occ kn t ->
 nested_constructor_observation g v E t values result ↔
 nested_constructor_observation g' v E t values result.
Proof.
 fix traverse 1. intros t E values result absent.
 destruct t; cbn [no_ind_occ] in absent; cbn [nested_constructor_observation];
   try (split; exact (fun bad => bad)).
 - apply andb_prop in absent as [domain body].
   have same := interp_genv_noocc g g' v t1 E kn constants outside domain.
   destruct values as [|x xs]; cbn; [split; exact (fun bad => bad)|].
   have rest := traverse t2 (scons x E) xs result body.
   split; intros [hx tail]; split.
   + exact (transpS (fun A => x ∈ A) same hx).
   + exact (fstS rest tail).
   + exact (transpS (fun A => x ∈ A) (sym same) hx).
   + exact (sndS rest tail).
 - apply andb_prop in absent as [head body].
   apply andb_prop in head as [value type].
   have same := interp_genv_noocc g g' v t1 E kn constants outside value.
   have rest := traverse t3 (scons (interp g v E t1) E) values result body.
   split; intro h.
   + eapply nested_observation_environment; [apply scons_ext; [exact same|intro i; reflexivity]|exact (fstS rest h)].
   + apply (sndS rest). eapply nested_observation_environment;
       [apply scons_ext; [exact (sym same)|intro i; reflexivity]|exact h].
 - apply andb_prop in absent as [away arguments].
   assert (same : map (interp g v E) args ≡ map (interp g' v E) args).
   { apply map_eqS. apply forallb_All in arguments. eapply All_impl; [exact arguments|].
     intros arg free. constructor. exact (interp_genv_noocc g g' v arg E kn constants outside free). }
   split; intros [empty indices]; split; try exact empty.
   + exact (trans (sym same) indices).
   + exact (trans same indices).
Qed.
Lemma uniform_context_agree g g' kn
 (constants : forall c ui v, g.(g_const) c ui v ≡ g'.(g_const) c ui v)
 (outside : genv_agree (fun name => negb (kn == name)) g g') v Γ :
 Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true) Γ ->
 forall E, sat_ctx g v E Γ -> sat_ctx g' v E Γ.
Proof.
 induction 1 as [|[na [b|] ty sort] Γ [type_free body_free] rest IH]; intros E h; cbn in *;
   [exact h| |]; destruct h as [tail [member defined]]; split; [exact (IH _ tail)| |exact (IH _ tail)|].
 - split.
   + exact (transpS (fun A => E 0 ∈ A) (interp_genv_noocc _ _ _ _ _ kn constants outside type_free) member).
   + exact (trans defined (interp_genv_noocc _ _ _ _ _ kn constants outside body_free)).
 - split; [|exact defined].
   exact (transpS (fun A => E 0 ∈ A) (interp_genv_noocc _ _ _ _ _ kn constants outside type_free) member).
Qed.
Section TypedSource.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ}
 (g g' : genv)
 (sound : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 (sound' : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g' Γ  t u A)
 (owner marker : inductive) (u : Instance.t) (nrec : nat)
 (fresh : fresh_global marker.(inductive_mind) Σ.1.(declarations))
 (different : owner.(inductive_mind) <> marker.(inductive_mind))
 (constants : forall c ui v, g.(g_const) c ui v ≡ g'.(g_const) c ui v)
 (outside : genv_agree (fun name => negb (owner.(inductive_mind) == name)) g g').
Theorem uniform_source_interpretation parameters Γ source target T
 (abstraction : comparison_abstract_nested_constructor (convSpec0 typing) Σ owner marker u nrec parameters Γ source target)
 (typed : typing Σ Γ source T) (formals : All (no_ind_occ owner.(inductive_mind)) parameters)
 v E (hv : satisfies v (global_ext_constraints Σ)) (hE : sat_ctx g v E Γ) (hE' : sat_ctx g' v E Γ)
 (slice : forall w args, g.(g_ind) owner u w (map (interp g w E) parameters ++ args) ≡
   g'.(g_ind) owner u w (map (interp g w E) parameters ++ args)) :
 interp g v E source ≡ interp g' v E source.
Proof.
 destruct (nested_comparison_abstraction_interpretation wfΣ hInj hHeads g sound owner marker u nrec fresh
   parameters Γ source target abstraction T typed) as [first].
 destruct (nested_comparison_abstraction_interpretation wfΣ hInj hHeads g' sound' owner marker u nrec fresh
   parameters Γ source target abstraction T typed) as [last].
 refine (trans (first v E hv hE) (trans _ (sym (last v E hv hE')))).
 exact (uniform_output_interpretation g g' owner marker u parameters E constants outside formals slice v E target
   (uniform_abstraction_owner_absent _ _ _ _ _ _ different _ _ _ _ abstraction)).
Qed.
Theorem uniform_source_observation parameters Γ source target T
 (abstraction : comparison_abstract_nested_constructor (convSpec0 typing) Σ owner marker u nrec parameters Γ source target)
 (typed : typing Σ Γ source T) (shape : nested_constructor_telescope owner source)
 (formals : All (no_ind_occ owner.(inductive_mind)) parameters)
 v E values result (hv : satisfies v (global_ext_constraints Σ)) (hE : sat_ctx g v E Γ) (hE' : sat_ctx g' v E Γ)
 (slice : forall w args, g.(g_ind) owner u w (map (interp g w E) parameters ++ args) ≡
   g'.(g_ind) owner u w (map (interp g w E) parameters ++ args)) :
 nested_constructor_observation g v E source values (map (interp g v E) parameters ++ result) ↔
 nested_constructor_observation g' v E source values (map (interp g v E) parameters ++ result).
Proof.
 destruct (nested_comparison_constructor_observation wfΣ hInj hHeads g sound owner marker u nrec fresh
   parameters Γ source target abstraction T typed shape) as [first].
 destruct (nested_comparison_constructor_observation wfΣ hInj hHeads g' sound' owner marker u nrec fresh
   parameters Γ source target abstraction T typed shape) as [last].
 have middle := uniform_observation_noocc (nested_marker_env g marker owner u parameters E)
   (nested_marker_env g' marker owner u parameters E) owner.(inductive_mind) constants
   (uniform_marker_agree g g' owner marker u parameters E constants outside formals slice) v target E values result
   (uniform_abstraction_owner_absent _ _ _ _ _ _ different _ _ _ _ abstraction).
 have indices := fequal (fun ps => ps ++ result) (uniform_formals_agree g g' owner parameters E constants outside formals v).
 split; intro h.
 - exact (transpS (fun xs => nested_constructor_observation g' v E source values xs) (sym indices)
     (sndS (last v E values result hv hE') (fstS middle (fstS (first v E values result hv hE) h)))).
 - exact (sndS (first v E values result hv hE) (sndS middle (fstS (last v E values result hv hE')
     (transpS (fun xs => nested_constructor_observation g' v E source values xs) indices h)))).
Qed.
End TypedSource.
(** Restriction to a prefix is a subset operation, not a decision procedure
    for equality of sets. It preserves every lookup outside the owner. *)
Definition uniform_slice_environment (g : genv) owner u n
 (prefix : valuation -> list ZFSet) : genv :=
 {| g_const := g.(g_const);
    g_ind := fun ind ui v args =>
      if (ind == owner) && (ui == u)
      then ZFcomp (g.(g_ind) ind ui v args) (fun _ => firstn n args ≡ prefix v)
      else g.(g_ind) ind ui v args;
    g_ctor := g.(g_ctor); g_branch := g.(g_branch) |}.
Lemma uniform_slice_outside g owner u n prefix :
 genv_agree (fun name => negb (owner.(inductive_mind) == name)) g
   (uniform_slice_environment g owner u n prefix).
Proof.
 split; [intros; reflexivity|]. split; [|split; intros; reflexivity].
 intros ind ui v args absent. cbn [uniform_slice_environment g_ind].
 destruct (ind == owner) eqn:same; [|reflexivity].
 apply eqb_eq in same. subst ind. rw eqb_refl in absent. discriminate.
Qed.
Lemma uniform_slice_contains g owner u n prefix v args x :
 x ∈ (uniform_slice_environment g owner u n prefix).(g_ind) owner u v args ↔
 x ∈ g.(g_ind) owner u v args ∧ firstn n args ≡ prefix v.
Proof. cbn [uniform_slice_environment g_ind]. rw !eqb_refl. apply ZFincomp. Qed.
Lemma uniform_slice_prefix g owner u n prefix
 (lengths : forall v, n = #|prefix v|) v args :
 g.(g_ind) owner u v (prefix v ++ args) ≡
 (uniform_slice_environment g owner u n prefix).(g_ind) owner u v (prefix v ++ args).
Proof.
 apply ZFext; intros x h.
 - apply (sndS (uniform_slice_contains _ _ _ _ _ _ _ _)). split; [exact h|].
   rw (firstn_app_left _ _ _ (lengths v)). reflexivity.
 - exact (fstS (fstS (uniform_slice_contains _ _ _ _ _ _ _ _) h)).
Qed.
Lemma uniform_slice_small g owner u n prefix v args k :
 g.(g_ind) owner u v args ∈ 𝕍 k ->
 (uniform_slice_environment g owner u n prefix).(g_ind) owner u v args ∈ 𝕍 k.
Proof.
 intro small. cbn [uniform_slice_environment g_ind]. rw !eqb_refl.
 apply setComp_sorting. exact small.
Qed.
End ModelNestedUniformLocality.
