(* Distributed under the terms of the MIT license. *)
(** * Progress of executable comparison components

    These lemmas express each walk's progress in terms of its smaller
    component comparisons. The universal totality theorem must discharge
    those premises by induction over the retained certificates. *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICCtxInst PCUICEquality
  PCUICGlobalEnv PCUICCases PCUICSize PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction
  PCUICNormalComplete PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICSubstCongr.
From MetaRocq.PCUIC Require Import PCUICIndProjCheck.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence PCUICSafeConversionView.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
Section Components.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥) (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Lemma try_recursive_application_with_origins_total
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
    (compare_total : forall q o l r, compare q o l r <> None)
    (head_total : forall l r own, compareHead l r own <> None) :
 try_recursive_application_with_origins wfΣ hInj hNorm hComparison hl hr own contexts annots sortsA wsA wsA' sortsB wsB wsB'
   args args' member member' compare compareHead <> None.
Proof.
 unfold try_recursive_application_with_origins.
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with
   | |- context [compare ?q ?o ?l ?r] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (compare q o l r) as [result|] eqn:computed;
     [|exfalso; exact (compare_total q o l r computed)] end
 | lazymatch goal with
   | |- context [compareHead ?l ?r ?o] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (compareHead l r o) as [result|] eqn:computed;
     [|exfalso; exact (head_total l r o computed)] end
 | lazymatch goal with
   | |- context [retained_value_decision ?q ?v ?answer] =>
     destruct (retained_value_decision q v answer) end
 | progress cbn [option_map]
 | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
 ]); try discriminate.
Qed.
Lemma try_chained_application_with_origins_total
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
    (compare_total : forall q o l r, compare q o l r <> None)
    (elD_total : forall l r c, elCompareD l r c <> None)
    (el_total : forall l r c, elCompare l r c <> None)
    (head_total : forall l r own, compareHead l r own <> None) :
 try_chained_application_with_origins wfΣ hInj hNorm hComparison hl hr own contexts annots relA
   args args' member member' compare elCompareD elCompare compareHead <> None.
Proof.
 unfold try_chained_application_with_origins.
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with
   | |- context [compare ?q ?o ?l ?r] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (compare q o l r) as [result|] eqn:computed;
     [|exfalso; exact (compare_total q o l r computed)] end
 | lazymatch goal with
   | |- context [elCompareD ?l ?r ?c] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (elCompareD l r c) as [result|] eqn:computed;
     [|exfalso; exact (elD_total l r c computed)] end
 | lazymatch goal with
   | |- context [elCompare ?l ?r ?c] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (elCompare l r c) as [result|] eqn:computed;
     [|exfalso; exact (el_total l r c computed)] end
 | lazymatch goal with
   | |- context [compareHead ?l ?r ?o] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (compareHead l r o) as [result|] eqn:computed;
     [|exfalso; exact (head_total l r o computed)] end
 | lazymatch goal with
   | |- context [retained_value_decision ?q ?v ?answer] =>
     destruct (retained_value_decision q v answer) end
 | progress cbn [option_map]
 | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
 ]); try discriminate.
Qed.
End Components.

Section Definitions.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Context (parent : origin_view_problem (Σ := Σ)) (Γ Δ : context)
  (supported : origin_forest_supported parent)
  (leftSupported : view_problem_supported parent.(origin_request))
  (rightSupported : view_problem_supported (origin_problem parent.(request_origin)))
  (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
  (later_total : forall child lower, later child lower <> None)
  (el_total_plain : forall st below accessible,
    el_compare wfΣ hInj hHeads hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent supported later
      st below accessible <> None).

Lemma try_origin_def_chains_total Ξ Ξ' (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) ds ds'
    (covered : retained_mfix_covered parent.(origin_request) Γ Ξ ds)
    (ownCovered : retained_mfix_covered (origin_problem parent.(request_origin)) Δ Ξ' ds')
    (frames : recursive_frames_relevant ds ds' = true)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (ownTypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Δ) ds' ∥) :
 try_origin_def_chains wfΣ hInj hHeads hNorm hComparison parent Γ Δ supported later
   Ξ Ξ' contexts ds ds' covered ownCovered frames htypes ownTypes <> None.
Proof.
 revert ds' covered ownCovered frames htypes ownTypes.
 induction ds as [|d ds IH]; intros ds' covered ownCovered frames htypes ownTypes;
   destruct ds' as [|d' ds']; try discriminate frames.
 - cbn [try_origin_def_chains]. discriminate.
 - cbn [try_origin_def_chains].
   repeat (cbv beta iota zeta; first
   [ lazymatch goal with |- context [el_compare ?w ?i ?h ?n ?c ?g ?p ?sp ?nx ?st ?b ?acc] =>
       let answer := fresh "answer" in let computed := fresh "computed" in
       destruct (el_compare w i h n c g p sp nx st b acc) as [answer|] eqn:computed;
       [|exfalso; exact (el_total_plain st b acc computed)] end
   | lazymatch goal with
     | |- context [try_origin_def_chains ?w ?i ?h ?n ?c ?p ?g ?dd ?sp ?nx ?x ?y ?ctx ?xs ?ys ?cl ?cr ?fr ?ht ?ho] =>
       let answer := fresh "answer" in let computed := fresh "computed" in
       destruct (try_origin_def_chains w i h n c p g dd sp nx x y ctx xs ys cl cr fr ht ho)
         as [answer|] eqn:computed;
       [|exfalso; exact (IH ys cl cr fr ht ho computed)] end
   | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
   ]); discriminate.
Qed.

Section Bodies.
Context (mfix mfix' : mfixpoint)
  (bodyContexts : ∥ EC.ctx_moves (Σ := Σ) (Γ ,,, fix_context mfix) (Δ ,,, fix_context mfix') ∥).
Lemma try_origin_def_chain_bodies_total (ds ds' : mfixpoint)
    (covered : retained_mfix_covered parent.(origin_request) Γ (fix_context mfix) ds)
    (ownCovered : retained_mfix_covered (origin_problem parent.(request_origin)) Δ (fix_context mfix') ds')
    (frames : recursive_frames_relevant ds ds' = true)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) ds ∥)
    (rightBodies : ∥ All2 (fun d d' => typing Σ (Γ ,,, fix_context mfix) d'.(dbody)
      (lift0 #|fix_context mfix| d.(dtype))) ds ds' ∥)
    (ownTypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Δ) ds' ∥)
    (ownBodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Δ) ds' ∥) :
 try_origin_def_chain_bodies wfΣ hInj hNorm parent Γ Δ supported leftSupported rightSupported later
   mfix mfix' bodyContexts ds ds' covered ownCovered frames htypes hbodies rightBodies
   ownTypes ownBodies <> None.
Proof.
 revert ds' covered ownCovered frames htypes hbodies rightBodies ownTypes ownBodies.
 induction ds as [|d ds IH]; intros ds' covered ownCovered frames htypes hbodies rightBodies ownTypes ownBodies;
   destruct ds' as [|d' ds']; try discriminate frames.
 - cbn [try_origin_def_chain_bodies]. discriminate.
 - cbn [try_origin_def_chain_bodies].
   repeat (cbv beta iota zeta; first
   [ lazymatch goal with |- context [later ?child ?lower] =>
       let answer := fresh "answer" in let computed := fresh "computed" in
       destruct (later child lower) as [answer|] eqn:computed;
       [|exfalso; exact (later_total child lower computed)] end
   | lazymatch goal with
     | |- context [try_origin_def_chain_bodies ?w ?i ?n ?p ?g ?dd ?sp ?sl ?sr ?nx ?mf ?mf' ?bc
         ?xs ?ys ?cl ?cr ?fr ?ht ?hb ?rb ?ot ?ob] =>
       let answer := fresh "answer" in let computed := fresh "computed" in
       destruct (try_origin_def_chain_bodies w i n p g dd sp sl sr nx mf mf' bc xs ys cl cr fr ht hb rb ot ob)
         as [answer|] eqn:computed;
       [|exfalso; exact (IH ys cl cr fr ht hb rb ot ob computed)] end
   | lazymatch goal with |- context [retained_value_decision ?q ?value ?answer] =>
       destruct (retained_value_decision q value answer) end
   | progress cbn [option_map]
   | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
   ]); discriminate.
Qed.
End Bodies.
End Definitions.

Section Blocks.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Lemma try_origin_recursive_chains_total (parent : origin_view_problem (Σ := Σ)) Γ Δ ds ds'
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (covered : retained_mfix_covered parent.(origin_request) Γ (fix_context ds) ds)
    (ownCovered : retained_mfix_covered (origin_problem parent.(request_origin)) Δ (fix_context ds') ds')
    (frames : recursive_frames_relevant ds ds' = true)
    (hwfix : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
    (hwfix' : ∥ wf_local Σ (Γ ,,, fix_context ds') ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds') Γ) ds' ∥)
    (ownTypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Δ) ds' ∥)
    (ownBodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds') Δ) ds' ∥)
    (later_total : forall child lower, later child lower <> None)
    (el_total_plain : forall st below accessible,
    el_compare wfΣ hInj hHeads hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent supported later
      st below accessible <> None) :
 try_origin_recursive_chains wfΣ hInj hHeads hNorm hComparison parent Γ Δ ds ds' supported later contexts
   covered ownCovered frames hwfix hwfix' htypes hbodies hbodies' ownTypes ownBodies <> None.
Proof.
 unfold try_origin_recursive_chains.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with
   | |- context [try_origin_def_chains ?w ?i ?h ?n ?c ?p ?g ?dd ?sp ?nx ?x ?y ?ctx ?xs ?ys ?cl ?cr ?fr ?ht ?ho] =>
     let answer := fresh "answer" in let computed := fresh "computed" in
     destruct (try_origin_def_chains w i h n c p g dd sp nx x y ctx xs ys cl cr fr ht ho)
       as [answer|] eqn:computed;
     [|exfalso; revert computed; apply try_origin_def_chains_total; assumption] end
 | lazymatch goal with
   | |- context [try_origin_def_chain_bodies ?w ?i ?n ?p ?g ?dd ?sp ?sl ?sr ?nx ?mf ?mf' ?bc
       ?xs ?ys ?cl ?cr ?fr ?ht ?hb ?rb ?ot ?ob] =>
     let answer := fresh "answer" in let computed := fresh "computed" in
     destruct (try_origin_def_chain_bodies w i n p g dd sp sl sr nx mf mf' bc xs ys cl cr fr ht hb rb ot ob)
       as [answer|] eqn:computed;
     [|exfalso; revert computed; apply try_origin_def_chain_bodies_total; assumption] end
 | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
 ]); discriminate.
Qed.
End Blocks.

Lemma bool_check_progress {X : Type} (b : bool)
    (yes : b = true -> option X) (no : b = false -> option X)
    (progress_yes : forall evidence, yes evidence <> None)
    (progress_no : forall evidence, no evidence <> None) :
    (if b as result return b = result -> option X then yes else no) eq_refl <> None.
Proof. destruct b; [apply progress_yes|apply progress_no]. Qed.

Section Spines.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥) (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Lemma try_origin_recursive_spine_total Γ Δ args args'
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
    (compare_total : forall q o l r, compare q o l r <> None)
    (elD_total : forall na sa sb dom cod a na' sa' sb' dom' cod' a' m m' l r c,
      elCompareD na sa sb dom cod a na' sa' sb' dom' cod' a' m m' l r c <> None)
    (el_total : forall na sa sb dom cod a na' sa' sb' dom' cod' a' m m' l r c,
      elCompare na sa sb dom cod a na' sa' sb' dom' cod' a' m m' l r c <> None)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (t u A : term) s R sr
    (included : forall a, List.In a (arguments t) -> List.In a args)
    (included' : forall a, List.In a (arguments u) -> List.In a args')
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥)
    (own : ∥ typing Σ Δ u R ∥) (ownSort : ∥ typing Σ Δ R (tSort sr) ∥)
    (block_total : forall A s R sr ht hu hs own ownSort,
      block (head t) (head u) A s R sr ht hu hs own ownSort <> None)
    (recursive : match head t with tFix _ _ | tCoFix _ _ => True | _ => False end)
    (same_heads : neutral_heads_eqb t u = true) :
 try_origin_recursive_spine wfΣ hInj hNorm hComparison Γ Δ args args' compare elCompareD elCompare block contexts t u A s R sr
   included included' ht hu hAs own ownSort <> None.
Proof.
 revert u A s R sr included included' ht hu hAs own ownSort block_total recursive same_heads.
 induction t; intros other A0 s0 R0 sr0 included included' ht hu hAs own ownSort block_total recursive same_heads.
 all: try solve [cbn [head decompose_app] in recursive; contradiction].
 - assert (prefixRecursive : match head t3 with tFix _ _ | tCoFix _ _ => True | _ => False end).
   { rewrite <- (head_tapp (mk_app_annot na sA sB t1 t2 t4) t3). exact recursive. }
   cbn [try_origin_recursive_spine].
   destruct (Classes.eq_dec (tApp na sA sB t1 t2 t3 t4) other) as [equal|different]; [discriminate|].
   destruct other; cbn [neutral_heads_eqb] in same_heads; try discriminate same_heads.
   cbn.
   generalize (application_annotations_refuted ht hu).
   intros reject. revert reject.
   destruct (binder_sorts_agree na sA sB na0 sA0 sB0)
     as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|]; intros reject.
   2: { apply bool_check_progress; intros compatible; [|discriminate].
     destruct (app_annotations_compatible_parts compatible) as [annots relA].
     apply try_chained_application_with_origins_total; [exact compare_total|apply elD_total|apply el_total|].
     intros headL headR headOwn. cbv beta.
     eapply IHt3; [|exact prefixRecursive|exact same_heads].
     pose proof (head_tapp (mk_app_annot na sA sB t1 t2 t4) t3) as prefixL.
     change (head (tApp na sA sB t1 t2 t3 t4) = head t3) in prefixL.
     pose proof (head_tapp (mk_app_annot na0 sA0 sB0 other1 other2 other4) other3) as prefixR.
     change (head (tApp na0 sA0 sB0 other1 other2 other3 other4) = head other3) in prefixR.
     rewrite prefixL, prefixR in block_total. exact block_total. }
   apply try_recursive_application_with_origins_total; [exact compare_total|].
   intros headL headR headOwn. cbv beta.
   eapply IHt3; [|exact prefixRecursive|exact same_heads].
   pose proof (head_tapp (mk_app_annot na sA sB t1 t2 t4) t3) as prefixL.
   change (head (tApp na sA sB t1 t2 t3 t4) = head t3) in prefixL.
   pose proof (head_tapp (mk_app_annot na0 sA0 sB0 other1 other2 other4) other3) as prefixR.
   change (head (tApp na0 sA0 sB0 other1 other2 other3 other4) = head other3) in prefixR.
   rewrite prefixL, prefixR in block_total. exact block_total.
 - cbn [try_origin_recursive_spine].
   destruct (Classes.eq_dec (tFix mfix idx) other); [discriminate|].
   destruct other; cbn [neutral_heads_eqb] in same_heads; try discriminate same_heads.
   cbn [head decompose_app] in block_total. apply block_total.
 - cbn [try_origin_recursive_spine].
   destruct (Classes.eq_dec (tCoFix mfix idx) other); [discriminate|].
   destruct other; cbn [neutral_heads_eqb] in same_heads; try discriminate same_heads.
   cbn [head decompose_app] in block_total. apply block_total.
Qed.
End Spines.
Section BareBlocks.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Lemma reject_neutral_metadata_none Γ t u :
 reject_neutral_metadata (Σ := Σ) Γ t u = None -> neutral_metadata_agree (Σ := Σ) t u = true.
Proof.
 unfold reject_neutral_metadata.
 generalize (neutral_metadata_conversion (Σ := Σ) Γ t u).
 intros reflected. revert reflected.
 destruct (neutral_metadata_agree (Σ := Σ) t u) eqn:checked; intros reflected absent;
   [reflexivity|discriminate absent].
Qed.

Lemma boolean_check_progress {X : Type} (b : bool)
    (yes : b = true -> option X) (no : b = false -> option X)
    (checked : b = true) (progress : forall evidence, yes evidence <> None) :
    (if b as result return b = result -> option X then yes else no) eq_refl <> None.
Proof. destruct b; [apply progress|discriminate checked]. Qed.

Lemma try_origin_recursive_block_total (parent : origin_view_problem (Σ := Σ))
    Γ Δ ds ds' args args'
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (covered : recursive_walks_covered parent.(origin_request) Γ ds args)
    (ownCovered : recursive_walks_covered (origin_problem parent.(request_origin)) Δ ds' args')
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None)
    (el_total_plain : forall st below accessible,
    el_compare wfΣ hInj hHeads hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent supported later
      st below accessible <> None)
    (coinductive : bool) idx idx' A s R sr
    (ht : ∥ typing Σ Γ (if coinductive then tCoFix ds idx else tFix ds idx) A ∥)
    (hu : ∥ typing Σ Γ (if coinductive then tCoFix ds' idx' else tFix ds' idx') A ∥)
    (hs : ∥ typing Σ Γ A (tSort s) ∥)
    (own : ∥ typing Σ Δ (if coinductive then tCoFix ds' idx' else tFix ds' idx') R ∥)
    (ownSort : ∥ typing Σ Δ R (tSort sr) ∥) :
 try_origin_recursive_block wfΣ hInj hHeads hNorm hComparison parent Γ Δ ds ds' args args' contexts covered ownCovered supported later
   (if coinductive then tCoFix ds idx else tFix ds idx) (if coinductive then tCoFix ds' idx' else tFix ds' idx')
   A s R sr ht hu hs own ownSort <> None.
Proof.
 unfold try_origin_recursive_block.
 destruct (reject_neutral_metadata Γ (if coinductive then tCoFix ds idx else tFix ds idx)
   (if coinductive then tCoFix ds' idx' else tFix ds' idx')) as [[error no]|] eqn:metadata; [discriminate|].
 pose proof (reject_neutral_metadata_none Γ _ _ metadata) as sameMetadata.
 destruct coinductive; cbn [neutral_metadata_agree] in sameMetadata.
 all: apply andb_true_iff in sameMetadata as [indices frames].
 all: apply eqb_eq in indices; subst idx'.
 all: eapply boolean_check_progress; [apply eqb_refl|intro indexCheck].
 all: eapply boolean_check_progress; [exact frames|intro frameCheck].
 all: eapply boolean_check_progress; [apply eqb_refl|intro leftCheck].
 all: eapply boolean_check_progress; [apply eqb_refl|intro rightCheck].
 all: repeat (cbv beta iota zeta; first
 [ lazymatch goal with
   | |- context [try_origin_recursive_chains ?w ?i ?h ?n ?c ?p ?g ?dd ?xs ?ys ?sp ?nx ?ctx
       ?cl ?cr ?fr ?hw ?hw' ?ht ?hb ?hb' ?ot ?ob] =>
     let answer := fresh "answer" in let computed := fresh "computed" in
     destruct (try_origin_recursive_chains w i h n c p g dd xs ys sp nx ctx cl cr fr hw hw' ht hb hb' ot ob)
       as [answer|] eqn:computed;
     [|exfalso; revert computed; apply try_origin_recursive_chains_total; assumption] end
 | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
 ]); discriminate.
Qed.

Lemma try_compare_origin_recursive_walks_total (guards : typed_view_attempt (Σ := Σ))
    (parent : origin_view_problem (Σ := Σ)) ds args ds' args'
    (spine : arguments parent.(origin_request).(problem_left) = args)
    (spine' : arguments parent.(origin_request).(problem_right) = args')
    (covered : recursive_walks_covered parent.(origin_request) parent.(origin_request).(problem_context) ds args)
    (ownCovered : recursive_walks_covered (origin_problem parent.(request_origin)) parent.(request_origin).(origin_context) ds' args')
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None)
    (el_total : forall st below accessible,
      el_compare wfΣ hInj hHeads hNorm hComparison guards parent supported later st below accessible <> None)
    (el_total_plain : forall st below accessible,
    el_compare wfΣ hInj hHeads hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent supported later
      st below accessible <> None)
    (coinductive : bool) idx idx'
    (leftHead : head parent.(origin_request).(problem_left) =
      if coinductive then tCoFix ds idx else tFix ds idx)
    (rightHead : head parent.(origin_request).(problem_right) =
      if coinductive then tCoFix ds' idx' else tFix ds' idx')
    (same_heads : neutral_heads_eqb parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true) :
 try_compare_origin_recursive_walks wfΣ hInj hHeads hNorm hComparison guards parent ds args ds' args' spine spine' covered ownCovered supported later <> None.
Proof.
 unfold try_compare_origin_recursive_walks.
 eapply try_origin_recursive_spine_total.
 - intros q origin component ownComponent. cbv beta.
   apply (later_total {| origin_request := q; request_origin := origin |}).
 - intros na sa sb dom cod a na' sa' sb' dom' cod' a' m m' l r c. cbv beta zeta.
   lazymatch goal with |- el_compare _ _ _ _ _ _ _ _ _ ?st ?b ?acc <> _ => exact (el_total st b acc) end.
 - intros na sa sb dom cod a na' sa' sb' dom' cod' a' m m' l r c. cbv beta zeta.
   lazymatch goal with |- el_compare _ _ _ _ _ _ _ _ _ ?st ?b ?acc <> _ => exact (el_total st b acc) end.
 - intros A0 s0 R0 sr0 headL headR hs own ownSort. cbv beta.
   revert headL headR own. rewrite leftHead, rightHead. intros headL headR own.
   apply try_origin_recursive_block_total; assumption.
 - rewrite leftHead. destruct coinductive; exact I.
 - exact same_heads.
Qed.
End BareBlocks.

Lemma pair_check_progress {A B X : Type} (pair : A * B)
    (next : forall a b, pair = (a,b) -> option X) a b
    (checked : pair = (a,b)) (progress : forall evidence, next a b evidence <> None) :
    (match pair as actual return pair = actual -> option X with
     | (a,b) => next a b end) eq_refl <> None.
Proof. destruct pair as [x y]. injection checked as -> ->. apply progress. Qed.

Section RecursiveDriver.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Lemma try_origin_recursive_optional_fix_total (guards : typed_view_attempt (Σ := Σ))
    (parent : origin_view_problem (Σ := Σ))
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None)
    (el_total : forall st below accessible,
      el_compare wfΣ hInj hHeads hNorm hComparison guards parent supported later st below accessible <> None)
    (el_total_plain : forall st below accessible,
      el_compare wfΣ hInj hHeads hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent supported later
        st below accessible <> None)
    ds idx args ds' idx' args'
    (leftSpine : decompose_app parent.(origin_request).(problem_left) = (tFix ds idx,args))
    (rightSpine : decompose_app parent.(origin_request).(problem_right) = (tFix ds' idx',args'))
    (same_heads : neutral_heads_eqb parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true)
    (frame_present : try_origin_neutral_frame wfΣ hInj hHeads hNorm hComparison guards parent supported <> None) :
 try_origin_recursive_optional wfΣ hInj hHeads hNorm hComparison guards parent supported later <> None.
Proof.
 unfold try_origin_recursive_optional.
 eapply pair_check_progress; [exact leftSpine|intro leftEvidence].
 eapply pair_check_progress; [exact rightSpine|intro rightEvidence].
 cbv beta iota zeta.
 destruct (try_origin_neutral_frame wfΣ hInj hHeads hNorm hComparison guards parent supported)
   as [frame|] eqn:frameFound; [|exfalso; apply frame_present; reflexivity].
 cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_compare_origin_recursive_walks ?w ?inj ?hd ?norm ?cmp ?g ?p ?xs ?as0 ?ys ?as1 ?argsL ?argsR ?cl ?cr ?support ?next] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_compare_origin_recursive_walks w inj hd norm cmp g p xs as0 ys as1 argsL argsR cl cr support next)
     as [answer|] eqn:computed;
   [cbn [option_map]; discriminate|exfalso;
    eapply (try_compare_origin_recursive_walks_total w inj hd norm cmp g p xs as0 ys as1 argsL argsR cl cr support next
      later_total el_total el_total_plain false idx idx');
    [unfold head; rewrite leftSpine; reflexivity
    |unfold head; rewrite rightSpine; reflexivity
    |exact same_heads|exact computed]]
 end.
Qed.
Lemma value_check_progress {X : Type} (kind : comparison_request_kind)
    (value : kind = CompareValue -> option X) (neutral : kind = CompareNeutral -> option X)
    (checked : kind = CompareValue) (progress : forall evidence, value evidence <> None) :
    (match kind as actual return kind = actual -> option X with
     | CompareValue => value | CompareNeutral => neutral end) eq_refl <> None.
Proof. destruct kind; [apply progress|discriminate checked]. Qed.

Lemma boolean_false_check_progress {X : Type} (b : bool)
    (yes : b = true -> option X) (no : b = false -> option X)
    (checked : b = false) (progress : forall evidence, no evidence <> None) :
    (if b as result return b = result -> option X then yes else no) eq_refl <> None.
Proof. destruct b; [discriminate checked|apply progress]. Qed.
Lemma boolean_true_check_progress {X : Type} (b : bool)
    (yes : b = true -> option X) (no : b = false -> option X)
    (checked : b = true) (progress : forall evidence, yes evidence <> None) :
    (if b as result return b = result -> option X then yes else no) eq_refl <> None.
Proof. destruct b; [apply progress|discriminate checked]. Qed.
Lemma boolean_cases_progress {X : Type} (test : bool)
 (yes : test = true -> option X) (no : test = false -> option X)
 (yes_total : forall e, yes e <> None) (no_total : forall e, no e <> None) :
 (if test as result return test = result -> option X then yes else no) eq_refl <> None.
Proof. destruct test; [apply yes_total|apply no_total]. Qed.
Lemma nonsprop_relevant (s : sort) : Sort.is_sprop s = false -> isSortRel s Relevant.
Proof. destruct s; intro proof; [discriminate proof|reflexivity|reflexivity]. Qed.

Lemma try_origin_recursive_optional_cofix_total (guards : typed_view_attempt (Σ := Σ))
    (parent : origin_view_problem (Σ := Σ))
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None)
    (el_total : forall st below accessible,
      el_compare wfΣ hInj hHeads hNorm hComparison guards parent supported later st below accessible <> None)
    (el_total_plain : forall st below accessible,
      el_compare wfΣ hInj hHeads hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent supported later
        st below accessible <> None)
    ds idx args ds' idx' args'
    (leftSpine : decompose_app parent.(origin_request).(problem_left) = (tCoFix ds idx,args))
    (rightSpine : decompose_app parent.(origin_request).(problem_right) = (tCoFix ds' idx',args'))
    (same_heads : neutral_heads_eqb parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (positive_present : decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards
      parent.(origin_request).(problem_type_sorted) <> None)
    (own_positive_present : decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards
      parent.(request_origin).(origin_type_sorted) <> None)
    (opaque_left_present : guarded_opaque_head_using wfΣ hInj hHeads hNorm hComparison guards _
      parent.(origin_request).(problem_left_typed) <> None)
    (opaque_right_present : guarded_opaque_head_using wfΣ hInj hHeads hNorm hComparison guards _
      parent.(origin_request).(problem_right_typed) <> None) :
 try_origin_recursive_optional wfΣ hInj hHeads hNorm hComparison guards parent supported later <> None.
Proof.
 unfold try_origin_recursive_optional.
 eapply pair_check_progress; [exact leftSpine|intro leftEvidence].
 eapply pair_check_progress; [exact rightSpine|intro rightEvidence].
 cbv beta iota zeta.
 eapply value_check_progress; [exact value|intro kindEvidence].
 eapply boolean_false_check_progress; [exact nonproof|intro sortEvidence].
 destruct (decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards parent.(origin_request).(problem_type_sorted))
   as [positive|]; [|exfalso; apply positive_present; reflexivity].
 destruct (decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards parent.(request_origin).(origin_type_sorted))
   as [ownPositive|]; [|exfalso; apply own_positive_present; reflexivity].
 cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_compare_origin_recursive_walks ?w ?inj ?hd ?norm ?cmp ?g ?p ?xs ?as0 ?ys ?as1 ?argsL ?argsR ?cl ?cr ?support ?next] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_compare_origin_recursive_walks w inj hd norm cmp g p xs as0 ys as1 argsL argsR cl cr support next)
     as [answer|] eqn:computed;
   [|exfalso;
    eapply (try_compare_origin_recursive_walks_total w inj hd norm cmp g p xs as0 ys as1 argsL argsR cl cr support next
      later_total el_total el_total_plain true idx idx');
    [unfold head; rewrite leftSpine; reflexivity
    |unfold head; rewrite rightSpine; reflexivity
    |exact same_heads|exact computed]]
 end.
 destruct answer as [yes|[error no]]; [discriminate|].
 destruct (guarded_opaque_head_using wfΣ hInj hHeads hNorm hComparison guards _ parent.(origin_request).(problem_left_typed));
   [|exfalso; apply opaque_left_present; reflexivity].
 destruct (guarded_opaque_head_using wfΣ hInj hHeads hNorm hComparison guards _ parent.(origin_request).(problem_right_typed));
   [discriminate|exfalso; apply opaque_right_present; reflexivity].
Qed.

End RecursiveDriver.


(** The (argument, declared sort) pairs a telescope walk visits: a local
    definition consumes no argument, an assumption consumes the next one. *)
Fixpoint telescope_arg_sorts (tel : context) (args : list term) : list (term * sort) :=
  match tel, args with
  | {| decl_body := Some _ |} :: tel, args => telescope_arg_sorts tel args
  | {| decl_body := None; decl_sort := sd |} :: tel, a :: args => (a, sd) :: telescope_arg_sorts tel args
  | _, _ => []
  end.

Definition telescope_sorts_related {cf : checker_flags} (Σ : global_env_ext) (d d' : context_decl) : Prop :=
  (decl_body d = None <-> decl_body d' = None) /\ normal_sort_eqb Σ d.(decl_sort) d'.(decl_sort) = true.

Lemma telescope_arg_sorts_related {cf : checker_flags} {Σ : global_env_ext} tel tel' args
    (related : Forall2 (telescope_sorts_related Σ) tel tel') b sd
    (member : List.In (b, sd) (telescope_arg_sorts tel args)) :
  exists sd', List.In (b, sd') (telescope_arg_sorts tel' args) /\ normal_sort_eqb Σ sd sd' = true.
Proof.
 revert args member. induction related as [|d d' tel tel' [bodies sorts] related IH]; intros args member.
 - destruct args; contradiction.
 - destruct d as [na [body|] T s], d' as [na' [body'|] T' s']; cbn in bodies, sorts.
   + exact (IH args member).
   + exfalso. destruct bodies as [_ h]. discriminate (h eq_refl).
   + exfalso. destruct bodies as [h _]. discriminate (h eq_refl).
   + destruct args as [|a args]; [contradiction|].
     destruct member as [same|member].
     * injection same as <- <-. exists s'. split; [now left|exact sorts].
     * destruct (IH args member) as [sd' [m e]]. exists sd'. split; [now right|exact e].
Qed.

Lemma telescope_sorts_instances {cf : checker_flags} {Σ : global_env_ext} {u u'}
    (instances : cmp_universe_instance (compare_universe Σ Conv) u u') (Γ : context) :
  Forall2 (telescope_sorts_related Σ) (subst_instance u Γ) (subst_instance u' Γ).
Proof.
 induction Γ as [|d Γ IH]; constructor; [|exact IH].
 split.
 - destruct d as [na [body|] T s]; cbn; split; discriminate || reflexivity.
 - cbn. apply (proj2 (normal_sort_eqb_spec _ _ _)). exact (PCUICUnivSubstitutionConv.eq_sort_SubstUnivPreserving _  _ _ _ instances).
Qed.

Ltac telescope_sorts_aligned instances :=
  unfold cstr_telescope, ind_telescope;
  repeat first
    [ apply Forall2_rev
    | apply Forall2_app
    | exact (telescope_sorts_instances instances _) ].


(** The (left argument, right argument, declared sort) triples a paired
    telescope walk visits (fields of a cumulative block, TO_REVIEW note 145). *)
Fixpoint telescope_arg_pairs (tel : context) (args args' : list term) : list (term * term * sort) :=
  match tel with
  | [] => []
  | {| decl_body := Some _ |} :: tel => telescope_arg_pairs tel args args'
  | {| decl_body := None; decl_sort := sd |} :: tel =>
    match args, args' with
    | a :: args, b :: args' => (a, b, sd) :: telescope_arg_pairs tel args args'
    | _, _ => []
    end
  end.

Definition telescope_relevance_related (d d' : context_decl) : Prop :=
  (decl_body d = None <-> decl_body d' = None) /\
  relevance_of_sort d.(decl_sort) = relevance_of_sort d'.(decl_sort).

Lemma telescope_field_pairs tel tel' args args' mixedArgs
    (related : Forall2 telescope_relevance_related tel tel')
    (mixed : Forall2 (fun x (p : term * term) => x = fst p \/ x = snd p) mixedArgs (combine args args')) a b sd
    (member : List.In (a, b, sd) (telescope_arg_pairs tel args mixedArgs)) :
  a = b \/ exists sd', List.In (b, sd') (telescope_arg_sorts tel' args') /\
    eqb (relevance_of_sort sd) (relevance_of_sort sd') = true.
Proof.
 revert args args' mixedArgs mixed member.
 induction related as [|d d' tel tel' [bodies sorts] related IH]; intros args args' mixedArgs mixed member.
 - contradiction.
 - destruct d as [na [body|] T s], d' as [na' [body'|] T' s']; cbn in bodies, sorts.
   + exact (IH args args' mixedArgs mixed member).
   + exfalso. destruct bodies as [_ h]. discriminate (h eq_refl).
   + exfalso. destruct bodies as [h _]. discriminate (h eq_refl).
   + destruct args as [|x args]; [contradiction|].
     destruct mixedArgs as [|y mixedArgs]; [contradiction|].
     destruct args' as [|x' args']; [cbn in mixed; inversion mixed|].
     cbn in mixed. inversion mixed as [|? ? ? ? hd tl]; subst.
     destruct member as [same|member].
     * injection same as <- <- <-. destruct hd as [e|e]; cbn in e.
       -- left. now symmetry.
       -- right. exists s'. split; [left; now rewrite e|]. rewrite sorts. apply eqb_refl.
     * destruct (IH args args' mixedArgs tl member) as [e|[sd' [m e]]]; [now left|].
       right. exists sd'. split; [now right|exact e].
Qed.

Lemma telescope_relevance_instances (u u' : Instance.t) (Γ : context) :
  Forall2 telescope_relevance_related (subst_instance u Γ) (subst_instance u' Γ).
Proof.
 induction Γ as [|d Γ IH]; constructor; [|exact IH].
 split.
 - destruct d as [na [body|] T s]; cbn; split; discriminate || reflexivity.
 - cbn. destruct (decl_sort d); reflexivity.
Qed.

Ltac telescope_relevance_aligned :=
  unfold cstr_telescope, ind_telescope;
  repeat first
    [ apply Forall2_rev
    | apply Forall2_app
    | exact (telescope_relevance_instances _ _ _) ].

Lemma mixed_arguments n (args args' : list term) (same : #|args| = #|args'|) :
  Forall2 (fun x (p : term * term) => x = fst p \/ x = snd p)
    (firstn n args ++ skipn n args') (combine args args').
Proof.
 revert n args' same. induction args as [|a args IH]; intros n [|a' args'] same; try discriminate same.
 - destruct n; constructor.
 - destruct n as [|n]; cbn [firstn skipn app combine]; constructor.
   + now right.
   + exact (IH 0 args' ltac:(cbn in same; lia)).
   + now left.
   + apply IH. cbn in same. lia.
Qed.

Section ArgumentLookup.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥).

Lemma find_retained_argument_prefix_total (parent : view_problem (Σ := Σ)) Γ target wanted Δ tel s args
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s Δ Δ ∥)
    (hwf : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥)
    (typed : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥)
    (covered : retained_args_covered parent Γ args (subst_telescope s 0 tel))
    (supported : view_problem_supported parent)
    (member : exists sd', List.In (target, sd') (telescope_arg_sorts tel args) /\
      normal_sort_eqb Σ wanted sd' = true) :
 find_retained_argument_prefix wfΣ parent Γ target wanted Δ tel s args hsub hwf typed covered supported <> None.
Proof.
 revert Δ s args hsub hwf typed covered member.
 induction tel as [|decl tel IH]; intros Δ s args hsub hwf typed covered member.
 - destruct member as [sd' [m _]]. destruct args; contradiction.
 - destruct decl as [na [body|] T sd].
   + cbn [find_retained_argument_prefix]. apply IH. exact member.
   + destruct args as [|a args]; [destruct member as [sd' [m _]]; contradiction|].
     destruct (eqb a target && normal_sort_eqb Σ wanted sd) eqn:checked.
     * cbn [find_retained_argument_prefix].
       eapply boolean_check_progress; [exact checked|intro evidence].
       cbv beta. lazymatch goal with |- context [andb_prop ?x ?y ?z] => destruct (andb_prop x y z) end.
       discriminate.
     * assert (tailMember : exists sd', List.In (target, sd') (telescope_arg_sorts tel args) /\
         normal_sort_eqb Σ wanted sd' = true).
       { destruct member as [sd' [[same|m] e]]; [|now exists sd'].
         exfalso. injection same as <- <-. rewrite eqb_refl, e in checked. discriminate. }
       cbn [find_retained_argument_prefix].
       eapply boolean_false_check_progress; [exact checked|intro evidence].
       apply IH. exact tailMember.
Qed.

Lemma find_retained_argument_total (parent : view_problem (Σ := Σ)) Γ target wanted tel args
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (typed : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (covered : retained_args_covered parent Γ args tel)
    (supported : view_problem_supported parent)
    (member : exists sd', List.In (target, sd') (telescope_arg_sorts tel args) /\
      normal_sort_eqb Σ wanted sd' = true) :
 find_retained_argument wfΣ parent Γ target wanted tel args hwf typed covered supported <> None.
Proof. unfold find_retained_argument. apply find_retained_argument_prefix_total. exact member. Qed.
Lemma find_retained_field_prefix_total (parent : view_problem (Σ := Σ)) Γ target wanted Δ tel s args
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s Δ Δ ∥)
    (hwf : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥)
    (typed : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥)
    (covered : retained_args_covered parent Γ args (subst_telescope s 0 tel))
    (supported : view_problem_supported parent)
    (member : exists sd', List.In (target, sd') (telescope_arg_sorts tel args) /\
      eqb (relevance_of_sort wanted) (relevance_of_sort sd') = true) :
 find_retained_field_prefix wfΣ parent Γ target wanted Δ tel s args hsub hwf typed covered supported <> None.
Proof.
 revert Δ s args hsub hwf typed covered member.
 induction tel as [|decl tel IH]; intros Δ s args hsub hwf typed covered member.
 - destruct member as [sd' [m _]]. destruct args; contradiction.
 - destruct decl as [na [body|] T sd].
   + cbn [find_retained_field_prefix]. apply IH. exact member.
   + destruct args as [|a args]; [destruct member as [sd' [m _]]; contradiction|].
     destruct (eqb a target && eqb (relevance_of_sort wanted) (relevance_of_sort sd)) eqn:checked.
     * cbn [find_retained_field_prefix].
       eapply boolean_check_progress; [exact checked|intro evidence].
       cbv beta. lazymatch goal with |- context [andb_prop ?x ?y ?z] => destruct (andb_prop x y z) end.
       discriminate.
     * assert (tailMember : exists sd', List.In (target, sd') (telescope_arg_sorts tel args) /\
         eqb (relevance_of_sort wanted) (relevance_of_sort sd') = true).
       { destruct member as [sd' [[same|m] e]]; [|now exists sd'].
         exfalso. injection same as <- <-. rewrite eqb_refl, e in checked. discriminate. }
       cbn [find_retained_field_prefix].
       eapply boolean_false_check_progress; [exact checked|intro evidence].
       apply IH. exact tailMember.
Qed.

Lemma find_retained_field_total (parent : view_problem (Σ := Σ)) Γ target wanted tel args
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (typed : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (covered : retained_args_covered parent Γ args tel)
    (supported : view_problem_supported parent)
    (member : exists sd', List.In (target, sd') (telescope_arg_sorts tel args) /\
      eqb (relevance_of_sort wanted) (relevance_of_sort sd') = true) :
 find_retained_field wfΣ parent Γ target wanted tel args hwf typed covered supported <> None.
Proof. unfold find_retained_argument. apply find_retained_field_prefix_total. exact member. Qed.
End ArgumentLookup.

Section Telescopes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥) (Γ : context).
Context (support : telescope_walk_support)
  (compare : attempt_supported_prefix_comparator (Σ := Σ) Γ support)
  (allowed : term -> sort -> Prop)
  (compare_total : forall na a b B sd args tel cover ha hb hB,
    allowed b sd -> compare na a b B sd args tel cover ha hb hB <> None).

Lemma try_supported_prefix_result_total Δ tel s s' args args'
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hwf : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ∥)
    (covered : support.(telescope_covered) args (subst_telescope s 0 tel))
    (included : forall b sd, List.In (b, sd) (telescope_arg_sorts tel args') -> allowed b sd) :
 try_supported_prefix_result wfΣ Γ support compare Δ tel s s' args args' hsub hwf hleft hright covered <> None.
Proof.
 revert Δ s s' args args' hsub hwf hleft hright covered included.
 induction tel as [|decl tel IH]; intros Δ s s' args args' hsub hwf hleft hright covered included.
 - cbn [try_supported_prefix_result]. discriminate.
 - destruct decl as [na [body|] T sd].
   + cbn [try_supported_prefix_result].
     repeat (cbv beta iota zeta; first
     [ lazymatch goal with
       | |- context [try_supported_prefix_result ?w ?g ?sp ?cmp ?delta ?tail ?leftS ?rightS ?leftArgs ?rightArgs
           ?sub ?local ?hl ?hr ?cover] =>
         let answer := fresh "answer" in let computed := fresh "computed" in
         destruct (try_supported_prefix_result w g sp cmp delta tail leftS rightS leftArgs rightArgs sub local hl hr cover)
           as [answer|] eqn:computed;
         [|exfalso; exact (IH delta leftS rightS leftArgs rightArgs sub local hl hr cover included computed)] end
     | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
     ]); discriminate.
   + destruct args as [|a args].
     { exfalso. pose proof (ctx_inst_cons_move hleft) as [missing]. depelim missing. }
     destruct args' as [|a' args'].
     { exfalso. pose proof (ctx_inst_cons_move hright) as [missing]. depelim missing. }
     assert (headIncluded : allowed a' sd) by (apply included; now left).
     assert (tailIncluded : forall x sx, List.In (x, sx) (telescope_arg_sorts tel args') -> allowed x sx).
     { intros x sx member. apply included. now right. }
     cbn [try_supported_prefix_result].
     repeat (cbv beta iota zeta; first
     [ lazymatch goal with
       | |- context [compare ?n ?a0 ?b ?B ?sd0 ?rest ?tail ?cover ?ha ?hb ?hB] =>
         let answer := fresh "answer" in let computed := fresh "computed" in
         destruct (compare n a0 b B sd0 rest tail cover ha hb hB) as [answer|] eqn:computed;
         [|exfalso; exact (compare_total n a0 b B sd0 rest tail cover ha hb hB headIncluded computed)] end
     | lazymatch goal with
       | |- context [try_supported_prefix_result ?w ?g ?sp ?cmp ?delta ?tail ?leftS ?rightS ?leftArgs ?rightArgs
           ?sub ?local ?hl ?hr ?cover] =>
         let answer := fresh "answer" in let computed := fresh "computed" in
         destruct (try_supported_prefix_result w g sp cmp delta tail leftS rightS leftArgs rightArgs sub local hl hr cover)
           as [answer|] eqn:computed;
         [|exfalso; exact (IH delta leftS rightS leftArgs rightArgs sub local hl hr cover tailIncluded computed)] end
     | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
     ]); discriminate.
Qed.

Lemma try_supported_telescope_result_total tel args args'
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
    (covered : support.(telescope_covered) args tel)
    (included : forall b sd, List.In (b, sd) (telescope_arg_sorts tel args') -> allowed b sd) :
 try_supported_telescope_result wfΣ Γ support compare tel args args' hwf hleft hright covered <> None.
Proof.
 unfold try_supported_telescope_result.
 lazymatch goal with
 | |- context [try_supported_prefix_result ?w ?g ?sp ?cmp ?delta ?tail ?leftS ?rightS ?leftArgs ?rightArgs
       ?sub ?local ?hl ?hr ?cover] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_supported_prefix_result w g sp cmp delta tail leftS rightS leftArgs rightArgs sub local hl hr cover)
     as [answer|] eqn:computed;
   [cbn [option_map]; discriminate|exfalso;
    exact (try_supported_prefix_result_total delta tail leftS rightS leftArgs rightArgs sub local hl hr cover included computed)]
 end.
Qed.
End Telescopes.

Section FieldWalks.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥) (Γ : context).
Context (support : telescope_walk_support)
  (compare : attempt_supported_prefix_comparator (Σ := Σ) Γ support)
  (allowed : term -> term -> sort -> Prop)
  (compare_total : forall na a b B sd args tel cover ha hb hB,
    allowed a b sd -> compare na a b B sd args tel cover ha hb hB <> None).

Lemma try_supported_prefix_result_total_paired Δ tel s s' args args'
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hwf : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ∥)
    (covered : support.(telescope_covered) args (subst_telescope s 0 tel))
    (included : forall a b sd, List.In (a, b, sd) (telescope_arg_pairs tel args args') -> allowed a b sd) :
 try_supported_prefix_result wfΣ Γ support compare Δ tel s s' args args' hsub hwf hleft hright covered <> None.
Proof.
 revert Δ s s' args args' hsub hwf hleft hright covered included.
 induction tel as [|decl tel IH]; intros Δ s s' args args' hsub hwf hleft hright covered included.
 - cbn [try_supported_prefix_result]. discriminate.
 - destruct decl as [na [body|] T sd].
   + cbn [try_supported_prefix_result].
     repeat (cbv beta iota zeta; first
     [ lazymatch goal with
       | |- context [try_supported_prefix_result ?w ?g ?sp ?cmp ?delta ?tail ?leftS ?rightS ?leftArgs ?rightArgs
           ?sub ?local ?hl ?hr ?cover] =>
         let answer := fresh "answer" in let computed := fresh "computed" in
         destruct (try_supported_prefix_result w g sp cmp delta tail leftS rightS leftArgs rightArgs sub local hl hr cover)
           as [answer|] eqn:computed;
         [|exfalso; exact (IH delta leftS rightS leftArgs rightArgs sub local hl hr cover included computed)] end
     | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
     ]); discriminate.
   + destruct args as [|a args].
     { exfalso. pose proof (ctx_inst_cons_move hleft) as [missing]. depelim missing. }
     destruct args' as [|a' args'].
     { exfalso. pose proof (ctx_inst_cons_move hright) as [missing]. depelim missing. }
     assert (headIncluded : allowed a a' sd) by (apply included; now left).
     assert (tailIncluded : forall y x sx, List.In (y, x, sx) (telescope_arg_pairs tel args args') -> allowed y x sx).
     { intros y x sx member. apply included. now right. }
     cbn [try_supported_prefix_result].
     repeat (cbv beta iota zeta; first
     [ lazymatch goal with
       | |- context [compare ?n ?a0 ?b ?B ?sd0 ?rest ?tail ?cover ?ha ?hb ?hB] =>
         let answer := fresh "answer" in let computed := fresh "computed" in
         destruct (compare n a0 b B sd0 rest tail cover ha hb hB) as [answer|] eqn:computed;
         [|exfalso; exact (compare_total n a0 b B sd0 rest tail cover ha hb hB headIncluded computed)] end
     | lazymatch goal with
       | |- context [try_supported_prefix_result ?w ?g ?sp ?cmp ?delta ?tail ?leftS ?rightS ?leftArgs ?rightArgs
           ?sub ?local ?hl ?hr ?cover] =>
         let answer := fresh "answer" in let computed := fresh "computed" in
         destruct (try_supported_prefix_result w g sp cmp delta tail leftS rightS leftArgs rightArgs sub local hl hr cover)
           as [answer|] eqn:computed;
         [|exfalso; exact (IH delta leftS rightS leftArgs rightArgs sub local hl hr cover tailIncluded computed)] end
     | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
     ]); discriminate.
Qed.

Lemma try_supported_telescope_result_total_paired tel args args'
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
    (covered : support.(telescope_covered) args tel)
    (included : forall a b sd, List.In (a, b, sd) (telescope_arg_pairs tel args args') -> allowed a b sd) :
 try_supported_telescope_result wfΣ Γ support compare tel args args' hwf hleft hright covered <> None.
Proof.
 unfold try_supported_telescope_result.
 lazymatch goal with
 | |- context [try_supported_prefix_result ?w ?g ?sp ?cmp ?delta ?tail ?leftS ?rightS ?leftArgs ?rightArgs
       ?sub ?local ?hl ?hr ?cover] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_supported_prefix_result w g sp cmp delta tail leftS rightS leftArgs rightArgs sub local hl hr cover)
     as [answer|] eqn:computed;
   [cbn [option_map]; discriminate|exfalso;
    exact (try_supported_prefix_result_total_paired delta tail leftS rightS leftArgs rightArgs sub local hl hr cover included computed)]
 end.
Qed.
End FieldWalks.

Section PairedTelescopes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥).
Context (parent : origin_view_problem (Σ := Σ)) ownTel ownArgs
    (ownWf : ∥ wf_local Σ (parent.(request_origin).(origin_context) ,,, List.rev ownTel) ∥)
    (ownTyped : ∥ ctx_inst (typing Σ) parent.(request_origin).(origin_context) ownArgs ownTel ∥)
    (ownCovered : retained_args_covered (origin_problem parent.(request_origin))
      parent.(request_origin).(origin_context) ownArgs ownTel)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None).

Lemma try_origin_prefix_comparator_total na a b B sd args tel covered ha hb hB
    (member : exists sd', List.In (b, sd') (telescope_arg_sorts ownTel ownArgs) /\
      normal_sort_eqb Σ sd sd' = true) :
 try_origin_prefix_comparator wfΣ parent ownTel ownArgs ownWf ownTyped ownCovered supported later
   na a b B sd args tel covered ha hb hB <> None.
Proof.
 unfold try_origin_prefix_comparator. cbv beta iota zeta.
 lazymatch goal with
 | |- context [find_retained_argument ?w ?p ?g ?target ?wanted ?types ?values ?local ?typed ?cover ?support] =>
   let argument := fresh "argument" in let computed := fresh "computed" in
   destruct (find_retained_argument w p g target wanted types values local typed cover support) as [argument|] eqn:computed;
   [|exfalso; exact (find_retained_argument_total w p g target wanted types values local typed cover support member computed)]
 end.
 destruct argument as [argument sameSort].
 cbv beta iota zeta.
 lazymatch goal with |- context [later ?child ?lower] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (later child lower) as [answer|] eqn:computed;
   [cbn [option_map]; discriminate|exfalso; exact (later_total child lower computed)]
 end.
Qed.

Lemma try_origin_telescope_total tel args args'
    (local : ∥ wf_local Σ (parent.(origin_request).(problem_context) ,,, List.rev tel) ∥)
    (leftTyped : ∥ ctx_inst (typing Σ) parent.(origin_request).(problem_context) args tel ∥)
    (rightTyped : ∥ ctx_inst (typing Σ) parent.(origin_request).(problem_context) args' tel ∥)
    (covered : retained_args_covered parent.(origin_request) parent.(origin_request).(problem_context) args tel)
    (aligned : Forall2 (telescope_sorts_related Σ) tel ownTel)
    (same : args' = ownArgs) :
 try_supported_telescope_result wfΣ parent.(origin_request).(problem_context)
   (retained_telescope_support parent.(origin_request).(problem_context) parent.(origin_request))
   (try_origin_prefix_comparator wfΣ parent ownTel ownArgs ownWf ownTyped ownCovered supported later)
   tel args args' local leftTyped rightTyped covered <> None.
Proof.
 eapply try_supported_telescope_result_total with
   (allowed := fun b sd => exists sd', List.In (b, sd') (telescope_arg_sorts ownTel ownArgs) /\
      normal_sort_eqb Σ sd sd' = true).
 - intros na a b B sd rest tail cover ha hb hB member.
   exact (try_origin_prefix_comparator_total na a b B sd rest tail cover ha hb hB member).
 - intros b sd member. subst args'. exact (telescope_arg_sorts_related tel ownTel ownArgs aligned b sd member).
Qed.
Lemma try_origin_field_comparator_total na a b B sd args tel covered ha hb hB
    (member : a = b \/ exists sd', List.In (b, sd') (telescope_arg_sorts ownTel ownArgs) /\
      eqb (relevance_of_sort sd) (relevance_of_sort sd') = true) :
 try_origin_field_comparator wfΣ parent ownTel ownArgs ownWf ownTyped ownCovered supported later
   na a b B sd args tel covered ha hb hB <> None.
Proof.
 unfold try_origin_field_comparator. cbv beta iota zeta.
 assert (cases : eqb a b = true \/ eqb a b = false) by (destruct (eqb a b); auto).
 destruct cases as [shared|shared].
 { eapply boolean_check_progress; [exact shared|intro evidence]. discriminate. }
 eapply boolean_false_check_progress; [exact shared|intro evidence].
 destruct member as [same|member].
 { exfalso. subst b. rewrite eqb_refl in shared. discriminate shared. }
 lazymatch goal with
 | |- context [find_retained_field ?w ?p ?g ?target ?wanted ?types ?values ?local ?typed ?cover ?support] =>
   let argument := fresh "argument" in let computed := fresh "computed" in
   destruct (find_retained_field w p g target wanted types values local typed cover support) as [argument|] eqn:computed;
   [|exfalso; exact (find_retained_field_total w p g target wanted types values local typed cover support member computed)]
 end.
 destruct argument as [argument sameSort].
 cbv beta iota zeta.
 lazymatch goal with |- context [later ?child ?lower] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (later child lower) as [answer|] eqn:computed;
   [cbn [option_map]; discriminate|exfalso; exact (later_total child lower computed)]
 end.
Qed.

Lemma try_origin_field_telescope_total tel args args'
    (local : ∥ wf_local Σ (parent.(origin_request).(problem_context) ,,, List.rev tel) ∥)
    (leftTyped : ∥ ctx_inst (typing Σ) parent.(origin_request).(problem_context) args tel ∥)
    (rightTyped : ∥ ctx_inst (typing Σ) parent.(origin_request).(problem_context) args' tel ∥)
    (covered : retained_args_covered parent.(origin_request) parent.(origin_request).(problem_context) args tel)
    (aligned : Forall2 telescope_relevance_related tel ownTel)
    (mixed : Forall2 (fun x (p : term * term) => x = fst p \/ x = snd p) args' (combine args ownArgs)) :
 try_supported_telescope_result wfΣ parent.(origin_request).(problem_context)
   (retained_telescope_support parent.(origin_request).(problem_context) parent.(origin_request))
   (try_origin_field_comparator wfΣ parent ownTel ownArgs ownWf ownTyped ownCovered supported later)
   tel args args' local leftTyped rightTyped covered <> None.
Proof.
 eapply try_supported_telescope_result_total_paired with
   (allowed := fun a b sd => a = b \/ exists sd', List.In (b, sd') (telescope_arg_sorts ownTel ownArgs) /\
      eqb (relevance_of_sort sd) (relevance_of_sort sd') = true).
 - intros na a b B sd rest tail cover ha hb hB member.
   exact (try_origin_field_comparator_total na a b B sd rest tail cover ha hb hB member).
 - intros a b sd member. exact (telescope_field_pairs tel ownTel args ownArgs args' aligned mixed a b sd member).
Qed.
End PairedTelescopes.

Section ArgumentHeads.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
  (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Lemma try_compare_origin_constructor_total (parent : origin_view_problem (Σ := Σ)) ind k inst args inst' args' md id cd result_inst params own_inst own_params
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
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None) :
 try_compare_origin_constructor wfΣ hInj hHeads hNorm hComparison parent ind k inst args inst' args' md id cd result_inst params own_inst own_params shape right_shape type_shape own_shape declared nonrecord instances value nonproof supported later <> None.
Proof.
 unfold try_compare_origin_constructor. cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_supported_telescope_result ?w ?g ?support
     (try_origin_prefix_comparator ?w0 ?p ?ownTel ?ownArgs ?ownWf ?ownTyped ?ownCover ?sup ?next)
     ?tel ?leftArgs ?rightArgs ?local ?hl ?hr ?cover] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_supported_telescope_result w g support
     (try_origin_prefix_comparator w0 p ownTel ownArgs ownWf ownTyped ownCover sup next)
     tel leftArgs rightArgs local hl hr cover) as [answer|] eqn:computed;
   [destruct answer; discriminate|exfalso;
    exact (try_origin_telescope_total w0 p ownTel ownArgs ownWf ownTyped ownCover sup next later_total
      tel leftArgs rightArgs local hl hr cover ltac:(telescope_sorts_aligned instances) eq_refl computed)]
 end.
Qed.
Lemma try_compare_origin_constructor_var_total (parent : origin_view_problem (Σ := Σ)) ind k inst args inst' args' md id cd result_inst params own_inst own_params
    (shape : parent.(origin_request).(problem_left) = tConstruct ind k inst args)
    (right_shape : parent.(origin_request).(problem_right) = tConstruct ind k inst' args')
    (type_shape : parent.(origin_request).(problem_type) = tInd ind result_inst params)
    (own_shape : parent.(request_origin).(origin_type) = tInd ind own_inst own_params)
    (declared : declared_constructor Σ (ind,k) md id cd)
    (nonrecord : eta_record id = false)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None) :
 try_compare_origin_constructor_var wfΣ hInj hHeads hNorm hComparison parent ind k inst args inst' args' md id cd result_inst params own_inst own_params shape right_shape type_shape own_shape declared nonrecord value nonproof supported later <> None.
Proof.
 assert (lengths : #|args| = #|args'|).
 { pose proof parent.(origin_request).(problem_left_typed) as ht. rewrite shape in ht.
   pose proof parent.(request_origin).(origin_right_typed) as own. rewrite right_shape in own.
   destruct (construct_node_data wfΣ declared ht) as [[_ wl]].
   destruct (construct_node_data wfΣ declared own) as [[_ wr]].
   rewrite (ctx_inst_length wl), (ctx_inst_length wr). unfold cstr_telescope.
   rewrite !context_assumptions_rev. unfold app_context.
   rewrite !context_assumptions_app, !context_assumptions_subst_instance.
   reflexivity. }
 unfold try_compare_origin_constructor_var. cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_supported_telescope_result ?w ?g ?support
     (try_origin_field_comparator ?w0 ?p ?ownTel ?ownArgs ?ownWf ?ownTyped ?ownCover ?sup ?next)
     ?tel ?leftArgs ?rightArgs ?local ?hl ?hr ?cover] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_supported_telescope_result w g support
     (try_origin_field_comparator w0 p ownTel ownArgs ownWf ownTyped ownCover sup next)
     tel leftArgs rightArgs local hl hr cover) as [answer|] eqn:computed;
   [destruct answer; discriminate|exfalso;
    exact (try_origin_field_telescope_total w0 p ownTel ownArgs ownWf ownTyped ownCover sup next later_total
      tel leftArgs rightArgs local hl hr cover ltac:(telescope_relevance_aligned)
      (mixed_arguments _ _ _ lengths) computed)]
 end.
Qed.
Lemma try_compare_origin_inductive_total (parent : origin_view_problem (Σ := Σ)) ind inst args inst' args' md id S0 S1
    (shape : parent.(origin_request).(problem_left) = tInd ind inst args)
    (right_shape : parent.(origin_request).(problem_right) = tInd ind inst' args')
    (type_shape : parent.(origin_request).(problem_type) = tSort S0)
    (own_shape : parent.(request_origin).(origin_type) = tSort S1)
    (declared : declared_inductive Σ ind md id)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None) :
 try_compare_origin_inductive wfΣ hInj hHeads hNorm hComparison parent ind inst args inst' args' md id S0 S1 shape right_shape type_shape own_shape declared instances value nonproof supported later <> None.
Proof.
 unfold try_compare_origin_inductive. cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_supported_telescope_result ?w ?g ?support
     (try_origin_prefix_comparator ?w0 ?p ?ownTel ?ownArgs ?ownWf ?ownTyped ?ownCover ?sup ?next)
     ?tel ?leftArgs ?rightArgs ?local ?hl ?hr ?cover] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_supported_telescope_result w g support
     (try_origin_prefix_comparator w0 p ownTel ownArgs ownWf ownTyped ownCover sup next)
     tel leftArgs rightArgs local hl hr cover) as [answer|] eqn:computed;
   [destruct answer; discriminate|exfalso;
    exact (try_origin_telescope_total w0 p ownTel ownArgs ownWf ownTyped ownCover sup next later_total
      tel leftArgs rightArgs local hl hr cover ltac:(telescope_sorts_aligned instances) eq_refl computed)]
 end.
Qed.
End ArgumentHeads.

Section Heads.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Lemma option_pair_check_progress {A B X : Type} (test : option (A * B))
 (yes : forall a b, test = Some (a,b) -> option X)
 (no : test = None -> option X) a b
 (checked : test = Some (a,b)) (progress : forall e, yes a b e <> None) :
 (match test as result return test = result -> option X with
 | Some (a,b) => yes a b | None => no end) eq_refl <> None.
Proof. destruct test as [[x y]|]; [injection checked as -> ->; apply progress|discriminate]. Qed.
Lemma singleton_case_dec_total {Γ ci p c brs}
 (data : TypingCertificates.irrelevant_case_data Σ Γ ci p c brs) :
 singleton_case_dec (Σ := Σ) ci p brs <> None.
Proof.
 assert (lookup : lookup_inductive Σ ci.(ci_ind) = Some (data.(TypingCertificates.ic_mdecl),data.(TypingCertificates.ic_idecl))).
 { pose proof data.(TypingCertificates.ic_declared) as declared.
   destruct wfΣ as [w]. unshelve eapply declared_inductive_to_gen in declared; tea.
   destruct declared as [declared found].
   unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen.
   now rewrite declared, found. }
 unfold singleton_case_dec.
 eapply option_pair_check_progress; [exact lookup|intro found].
 destruct data as [md id cd br s declared relevance elimination hc hi ctors branches ht hw hl hr].
 cbn in *. subst brs.
 destruct id as [name indices sort ty typeSort kelim ctors0 projs rel].
 cbn in *. subst rel ctors0.
 destruct kelim as [[| |]|]; cbn in *; try discriminate.
 - specialize (elimination Sort.sProp). discriminate.
 - specialize (elimination Sort.type0). discriminate.
 - specialize (elimination Sort.sSProp). discriminate.
Qed.
(** Only singleton queries reached by this head search need a verdict. *)
Definition neutral_guard_queries_total (guards : typed_view_attempt (Σ := Σ)) Γ t : Prop :=
 forall ci p c brs, retained_guard_position (Σ := Σ) Γ t (tCase ci p c brs) ->
 forall (d : singleton_case_view (Σ := Σ) ci p brs)
   (left : ∥ typing Σ (singleton_guard_context Γ d) (singleton_guard_left d c) (tSort p.(psort)) ∥)
   (right : ∥ typing Σ (singleton_guard_context Γ d) (singleton_guard_right d) (tSort p.(psort)) ∥)
   (sorted : ∥ typing Σ (singleton_guard_context Γ d) (tSort p.(psort)) (tSort (Sort.super p.(psort))) ∥),
 guards _ _ _ _ _ left right sorted <> None.
Lemma neutral_guard_queries_lower guards Γ t u
 (located : forall q, retained_guard_position (Σ := Σ) Γ u q -> retained_guard_position (Σ := Σ) Γ t q)
 (complete : neutral_guard_queries_total guards Γ t) : neutral_guard_queries_total guards Γ u.
Proof. intros ci p c brs position. apply complete. exact (located _ position). Qed.
Lemma guarded_singleton_neutral_total (guards : typed_view_attempt (Σ := Σ))
 {Γ ci p c brs T}
 (guards_total : neutral_guard_queries_total guards Γ (tCase ci p c brs))
 (data : TypingCertificates.irrelevant_case_data Σ Γ ci p c brs)
 (typed : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
 (neutral : TypingCertificates.whne Σ Γ (tCase ci p c brs)) :
 guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ (tCase ci p c brs) T typed <> None.
Proof.
 unfold guarded_singleton_neutral_using.
 destruct (singleton_case_dec ci p brs) as [d|] eqn:recognized;
   [|exfalso; exact (singleton_case_dec_total data recognized)].
 destruct (bool_dec (constructor_fields_are_proofs (sc_cdecl ci p brs d)) true) as [fields|data_fields].
 2: { eapply boolean_false_check_progress;
   [exact (Bool.not_true_is_false _ data_fields)|intro field_check; discriminate]. }
 eapply boolean_check_progress; [exact fields|intro field_check].
 destruct (singleton_guard_typing wfΣ d typed) as [[left right] sorted].
 destruct (guards _ _ _ _ _ left right sorted) as [[equal|error unequal]|] eqn:compared.
 - exfalso.
   pose proof (singleton_contraction_certificate wfΣ hInj hNorm hComparison d typed fields equal).1 as [step].
   destruct wfΣ as [w], hInj as [inj], hNorm as [norm].
   exact (PCUICNormalComplete.deep_whnf_nostep w norm inj (TypingCertificates.dn_whnf_ne Σ Γ _ neutral) step).
 - discriminate.
 - exfalso. exact (guards_total _ _ _ _ (rgp_here Γ ci p c brs) d left right sorted compared).
Qed.
Lemma option_check_progress {A X : Type} (test : option A)
 (yes : forall a, test = Some a -> option X)
 (no : test = None -> option X) a
 (checked : test = Some a) (progress : forall e, yes a e <> None) :
 (match test as result return test = result -> option X with
 | Some a => yes a | None => no end) eq_refl <> None.
Proof. destruct test as [x|]; [injection checked as ->; apply progress|discriminate]. Qed.
Lemma option_none_check_progress {A X : Type} (test : option A)
 (yes : forall a, test = Some a -> option X)
 (no : test = None -> option X)
 (checked : test = None) (progress : forall e, no e <> None) :
 (match test as result return test = result -> option X with
 | Some a => yes a | None => no end) eq_refl <> None.
Proof. destruct test; [discriminate|apply progress]. Qed.
Lemma computational_fix_head_undef_total Γ ds idx
 (unfolding : unfold_fix ds idx = None) :
 computational_fix_head wfΣ hInj hHeads hNorm hComparison Γ (tFix ds idx) <> None.
Proof.
 unfold computational_fix_head.
 eapply (pair_check_progress _ _ (tFix ds idx) []); [change (decompose_app (mkApps (tFix ds idx) []) = (tFix ds idx, [])); apply decompose_app_mkApps; reflexivity|intro spine].
 eapply option_none_check_progress; [exact unfolding|intro unfolded].
 discriminate.
Qed.
Lemma computational_fix_head_short_total Γ ds idx args narg fn
 (unfolding : unfold_fix ds idx = Some (narg,fn))
 (missing : nth_error args narg = None) :
 computational_fix_head wfΣ hInj hHeads hNorm hComparison Γ (mkApps (tFix ds idx) args) <> None.
Proof.
 unfold computational_fix_head.
 eapply (pair_check_progress _ _ (tFix ds idx) args); [apply decompose_app_mkApps; reflexivity|intro spine].
 eapply option_pair_check_progress; [exact unfolding|intro unfolded].
 eapply option_none_check_progress; [exact missing|intro argument].
 discriminate.
Qed.
Lemma computational_fix_head_irrel_total Γ ds idx args narg fn a
 (unfolding : unfold_fix ds idx = Some (narg,fn))
 (selected : nth_error args narg = Some a)
 (irrelevant : a.(aa_sdom) = Sort.sSProp) :
 computational_fix_head wfΣ hInj hHeads hNorm hComparison Γ (mkApps (tFix ds idx) args) <> None.
Proof.
 unfold computational_fix_head.
 eapply (pair_check_progress _ _ (tFix ds idx) args); [apply decompose_app_mkApps; reflexivity|intro spine].
 eapply option_pair_check_progress; [exact unfolding|intro unfolded].
 eapply option_check_progress; [exact selected|intro argument].
 destruct a as [na sa sb A B arg]. cbn in *. subst sa. discriminate.
Qed.
Lemma retained_neutral_head_rel_total Γ i
 (found : option_map decl_body (nth_error Γ i) = Some None) :
 retained_neutral_head wfΣ hInj hHeads hNorm hComparison Γ (tRel i) <> None.
Proof.
 cbn [retained_neutral_head].
 eapply option_check_progress; [exact found|intro looked]. discriminate.
Qed.
Lemma retained_neutral_head_const_total Γ k inst decl
 (declared : declared_constant Σ k decl) (opaque : decl.(cst_body) = None) :
 retained_neutral_head wfΣ hInj hHeads hNorm hComparison Γ (tConst k inst) <> None.
Proof.
 assert (found : lookup_env Σ k = Some (ConstantDecl decl)).
 { destruct wfΣ as [w]. unshelve eapply declared_constant_to_gen in declared; tea. }
 cbn [retained_neutral_head].
 eapply option_check_progress; [exact found|intro looked].
 destruct decl as [ty body univs rel]. cbn in *. subst body. discriminate.
Qed.
Lemma retained_neutral_head_empty_total Γ ci p c brs md id
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (irrelevant : id.(ind_relevance) = Irrelevant) (empty : id.(ind_ctors) = []) (branches : brs = []) :
 retained_neutral_head wfΣ hInj hHeads hNorm hComparison Γ (tCase ci p c brs) <> None.
Proof.
 assert (found : lookup_inductive Σ ci.(ci_ind) = Some (md,id)).
 { destruct wfΣ as [w]. unshelve eapply declared_inductive_to_gen in declared; tea.
   destruct declared as [declared found]. unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen.
   now rewrite declared, found. }
 cbn [retained_neutral_head].
 eapply option_pair_check_progress; [exact found|intro looked].
 destruct id as [name indices sort ty typeSort kelim ctors projs rel]. cbn in *. subst rel ctors brs. discriminate.
Qed.
Lemma retained_neutral_head_typed_total {Γ A} t (typed : ∥ typing Σ Γ t A ∥)
 (recognized : retained_neutral_head wfΣ hInj hHeads hNorm hComparison Γ t <> None) :
 retained_neutral_head_typed wfΣ hInj hHeads hNorm hComparison t typed <> None.
Proof. unfold retained_neutral_head_typed. destruct (retained_neutral_head wfΣ hInj hHeads hNorm hComparison Γ t); [discriminate|contradiction]. Qed.
Lemma retained_fix_head_typed_total {Γ A} t (typed : ∥ typing Σ Γ t A ∥)
 (recognized : computational_fix_head wfΣ hInj hHeads hNorm hComparison Γ t <> None) :
 retained_fix_head_typed wfΣ hInj hHeads hNorm hComparison t typed <> None.
Proof. unfold retained_fix_head_typed. destruct (computational_fix_head wfΣ hInj hHeads hNorm hComparison Γ t); [discriminate|contradiction]. Qed.
Lemma guarded_neutral_body_fix_total (guards : typed_view_attempt (Σ := Σ)) Γ t later T typed
 (recognized : computational_fix_head wfΣ hInj hHeads hNorm hComparison Γ t <> None) :
 guarded_neutral_body_using wfΣ hInj hHeads hNorm hComparison guards Γ t later T typed <> None.
Proof.
 unfold guarded_neutral_body_using.
 destruct (retained_neutral_head_typed wfΣ hInj hHeads hNorm hComparison t typed); [discriminate|].
 destruct (retained_fix_head_typed wfΣ hInj hHeads hNorm hComparison t typed) eqn:result; [discriminate|].
 exfalso. exact (retained_fix_head_typed_total t typed recognized result).
Qed.
Lemma head_declared_inductive_lookup ind md id (declared : declared_inductive Σ ind md id) :
 lookup_inductive Σ ind = Some (md,id).
Proof.
 destruct wfΣ as [w]. unshelve eapply declared_inductive_to_gen in declared; tea.
 destruct declared as [declared found]. unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen.
 now rewrite declared, found.
Qed.
Lemma guarded_fix_neutral_stuck_total Γ ds idx args narg fn a
 (later : forall u, size u < size (mkApps (tFix ds idx) args) -> guarded_neutral_result (Σ := Σ) Γ u)
 (later_total : forall smaller T typed, later a.(aa_arg) smaller T typed <> None)
 T (typed : ∥ typing Σ Γ (mkApps (tFix ds idx) args) T ∥)
 (unfolding : unfold_fix ds idx = Some (narg,fn))
 (selected : nth_error args narg = Some a)
 (neutral : TypingCertificates.whne Σ Γ a.(aa_arg)) :
 guarded_fix_neutral Γ (mkApps (tFix ds idx) args) later T typed <> None.
Proof.
 unfold guarded_fix_neutral.
 eapply (pair_check_progress _ _ (tFix ds idx) args); [apply decompose_app_mkApps; reflexivity|intro spine].
 eapply option_pair_check_progress; [exact unfolding|intro unfolded].
 eapply option_check_progress; [exact selected|intro argument].
 destruct (later a.(aa_arg) _ _ _) eqn:result; [discriminate|].
 exfalso. eapply later_total; exact result.
Qed.
Lemma irrelevant_annotation {Γ ds idx args narg a T Targ}
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (selected : nth_error args narg = Some a)
 (inferred : typing Σ Γ a.(aa_arg) Targ)
 (irrelevant : is_irrelevant typing Σ Γ Targ) : a.(aa_sdom) = Sort.sSProp.
Proof.
 destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
 destruct irrelevant as [s [sortedT [relevance]]].
 destruct wfΣ as [w], hNorm as [norm], hInj as [inj].
 pose proof (PCUICNormalComplete.chain_sort_indices w norm inj
   (typing_unique w Γ _ _ _ inferred argument) sortedT sorted) as sorts.
 destruct s, a.(aa_sdom); cbn in sorts; try contradiction; try reflexivity; cbv in relevance; discriminate.
Qed.
Lemma irrelevant_argument_sprop {Γ a A sA Tq}
 (argument : typing Σ Γ a A) (sorted : typing Σ Γ A (tSort sA))
 (inferred : typing Σ Γ a Tq) (irrelevant : is_irrelevant typing Σ Γ Tq) : Sort.is_sprop sA = true.
Proof.
 destruct irrelevant as [s [sortedT [relevance]]].
 destruct wfΣ as [w], hNorm as [norm], hInj as [inj].
 pose proof (PCUICNormalComplete.chain_sort_indices w norm inj
   (typing_unique w Γ _ _ _ inferred argument) sortedT sorted) as sorts.
 destruct s, sA; cbn in sorts; try contradiction; try reflexivity; cbv in relevance; discriminate.
Qed.
(** The quotient eliminator recognizer answers on every neutral eliminator
    application: a proof argument is certified directly, a stuck argument is
    found by the measured recursion through its guard position. *)
Lemma guarded_quot_neutral_total (guards : typed_view_attempt (Σ := Σ)) Γ na sa sb A B f a
 (elim : quot_eliminator_headb Σ f = true)
 (guards_total : neutral_guard_queries_total guards Γ (tApp na sa sb A B f a))
 (later : forall u, size u < size (tApp na sa sb A B f a) -> guarded_neutral_result (Σ := Σ) Γ u)
 (later_total : forall u smaller T typed, neutral_guard_queries_total guards Γ u -> TypingCertificates.whne Σ Γ u -> later u smaller T typed <> None)
 T (typed : ∥ typing Σ Γ (tApp na sa sb A B f a) T ∥)
 (normal : TypingCertificates.whne Σ Γ (tApp na sa sb A B f a)) :
 guarded_quot_neutral wfΣ Γ na sa sb A B f a elim later T typed <> None.
Proof.
 unfold guarded_quot_neutral.
 pose proof wfΣ as [w]. destruct (quot_eliminator_app_whne_inv w Γ f na sa sb A B a normal elim) as [[head mk]|[Tq [inferred irrelevant]]].
 - eapply boolean_cases_progress; intro sprop; [discriminate|].
   eapply boolean_false_check_progress; [exact mk|intro mk'].
   destruct (later a _ _ _) eqn:result; [discriminate|].
   exfalso. eapply later_total; [|exact head|exact result].
   eapply neutral_guard_queries_lower; [|exact guards_total].
   intros q position. eapply rgp_quot; [exact elim| |exact position].
   destruct typed as [typed].
   destruct (ComputationalSoundness.annotated_mkApps_argument
     (f := f) (args := [mk_app_annot na sa sb A B a]) (n := 0) typed eq_refl) as [argument sorted].
   exact (sq (argument, existT _ sa (sorted, box (nonsprop_relevant sa sprop)))).
 - eapply boolean_cases_progress; intro sprop; [discriminate|].
   exfalso. destruct typed as [typed].
   destruct (ComputationalSoundness.annotated_mkApps_argument
     (f := f) (args := [mk_app_annot na sa sb A B a]) (n := 0) typed eq_refl) as [argument sorted].
   pose proof (irrelevant_argument_sprop argument sorted inferred irrelevant) as proof.
   cbn in proof. congruence.
Qed.
Lemma quot_eliminator_headb_lift_sq {lift u decl n1 n2 n3 n4 n5}
 (d : declared_constant Σ lift decl) (k : decl.(cst_quot) = Some QuotLift) :
 quot_eliminator_headb Σ (mkApps (tConst lift u) [n1; n2; n3; n4; n5]) = true.
Proof. destruct wfΣ as [w]. exact (PCUICNormalComplete.quot_eliminator_headb_lift w d k). Qed.
Lemma quot_eliminator_headb_ind_sq {ind u decl n1 n2 n3 n4}
 (d : declared_constant Σ ind decl) (k : decl.(cst_quot) = Some QuotInd) :
 quot_eliminator_headb Σ (mkApps (tConst ind u) [n1; n2; n3; n4]) = true.
Proof. destruct wfΣ as [w]. exact (PCUICNormalComplete.quot_eliminator_headb_ind w d k). Qed.
Lemma guarded_neutral_body_quot_total (guards : typed_view_attempt (Σ := Σ)) Γ na sa sb A B f a
 (elim : quot_eliminator_headb Σ f = true)
 (guards_total : neutral_guard_queries_total guards Γ (tApp na sa sb A B f a))
 (later : forall u, size u < size (tApp na sa sb A B f a) -> guarded_neutral_result (Σ := Σ) Γ u)
 (later_total : forall u smaller T typed, neutral_guard_queries_total guards Γ u -> TypingCertificates.whne Σ Γ u -> later u smaller T typed <> None)
 T (typed : ∥ typing Σ Γ (tApp na sa sb A B f a) T ∥)
 (normal : TypingCertificates.whne Σ Γ (tApp na sa sb A B f a))
 (ordinary_missing : retained_neutral_head_typed wfΣ hInj hHeads hNorm hComparison (tApp na sa sb A B f a) typed = None) :
 guarded_neutral_body_using wfΣ hInj hHeads hNorm hComparison guards Γ (tApp na sa sb A B f a) later T typed <> None.
Proof.
 unfold guarded_neutral_body_using. rewrite ordinary_missing.
 destruct (retained_fix_head_typed wfΣ hInj hHeads hNorm hComparison _ typed); [discriminate|].
 destruct (guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ _ T typed); [discriminate|].
 destruct (guarded_fix_neutral Γ _ later T typed); [discriminate|].
 eapply boolean_false_check_progress; [exact (quot_eliminator_headb_nonfix f elim)|intro nonfix].
 eapply boolean_true_check_progress; [exact elim|intro elim'].
 eapply guarded_quot_neutral_total; eassumption.
Qed.
Lemma guarded_neutral_body_missing_total (guards : typed_view_attempt (Σ := Σ))
 Γ t (guards_total : neutral_guard_queries_total guards Γ t)
 (later : forall u, size u < size t -> guarded_neutral_result (Σ := Σ) Γ u)
 (later_total : forall u smaller T typed, neutral_guard_queries_total guards Γ u -> TypingCertificates.whne Σ Γ u -> later u smaller T typed <> None)
 T (typed : ∥ typing Σ Γ t T ∥) (normal : TypingCertificates.whne Σ Γ t)
 (ordinary_missing : retained_neutral_head_typed wfΣ hInj hHeads hNorm hComparison t typed = None) :
 guarded_neutral_body_using wfΣ hInj hHeads hNorm hComparison guards Γ t later T typed <> None.
Proof.
 unfold TypingCertificates.whne in normal. depelim normal.
 - exfalso. eapply retained_neutral_head_typed_total; [eapply retained_neutral_head_rel_total; eassumption|exact ordinary_missing].
 - exfalso. eapply retained_neutral_head_typed_total; [eapply retained_neutral_head_const_total; eassumption|exact ordinary_missing].
 - unfold guarded_neutral_body_using. rewrite ordinary_missing.
   destruct (retained_fix_head_typed wfΣ hInj hHeads hNorm hComparison _ typed); [discriminate|].
   destruct (guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ _ T typed); [discriminate|].
   destruct (guarded_fix_neutral Γ _ later T typed); [discriminate|].
   eapply boolean_false_check_progress; [eassumption|intro nonfix].
   eapply boolean_false_check_progress; [eassumption|intro plain].
   destruct (later f _ _ _) eqn:recognized; [discriminate|].
   exfalso. eapply later_total; [|exact normal|exact recognized].
   eapply neutral_guard_queries_lower; [|exact guards_total].
   intros q position. eapply rgp_app; eassumption.
 - unfold guarded_neutral_body_using. rewrite ordinary_missing.
   destruct (retained_fix_head_typed wfΣ hInj hHeads hNorm hComparison _ typed); [discriminate|].
   destruct (guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ _ T typed); [discriminate|].
   destruct (guarded_fix_neutral Γ _ later T typed); [discriminate|].
   eapply option_pair_check_progress; [eapply head_declared_inductive_lookup; eassumption|intro found].
   destruct idecl as [name indices sort ty typeSort kelim ctors projs rel]. cbn in *. subst rel.
   destruct (later c _ _ _) eqn:recognized; [discriminate|].
   exfalso. eapply later_total; [|exact normal|exact recognized].
   eapply neutral_guard_queries_lower; [|exact guards_total].
   intros q position. eapply rgp_case; [exact d|reflexivity|exact position].
 - assert (neutral : TypingCertificates.whne Σ Γ (tCase ci p c brs)) by (econstructor; eassumption).
   unfold guarded_neutral_body_using. rewrite ordinary_missing.
   destruct (retained_fix_head_typed wfΣ hInj hHeads hNorm hComparison _ typed); [discriminate|].
   destruct (guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ _ T typed) eqn:result; [discriminate|].
   exfalso. eapply guarded_singleton_neutral_total; eassumption.
 - exfalso. eapply retained_neutral_head_typed_total;
     [eapply retained_neutral_head_empty_total; eassumption|exact ordinary_missing].
 - unfold guarded_neutral_body_using. rewrite ordinary_missing.
   destruct (retained_fix_head_typed wfΣ hInj hHeads hNorm hComparison _ typed); [discriminate|].
   destruct (guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ _ T typed); [discriminate|].
   destruct (guarded_fix_neutral Γ _ later T typed); [discriminate|].
   destruct (later c _ _ _) eqn:recognized; [discriminate|].
   exfalso. eapply later_total; [|exact normal|exact recognized].
   eapply neutral_guard_queries_lower; [|exact guards_total].
   intros q position. now apply rgp_proj.
 - apply guarded_neutral_body_fix_total. now apply computational_fix_head_undef_total.
 - apply guarded_neutral_body_fix_total. eapply computational_fix_head_short_total; [eassumption|].
   rewrite nth_error_map in e0. destruct (nth_error args narg); [discriminate|reflexivity].
 - destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rewrite nth_error_map, selected in e0. discriminate. }
   rewrite nth_error_map, selected in e0. cbn in e0. injection e0 as <-.
   unfold guarded_neutral_body_using. rewrite ordinary_missing.
   destruct (retained_fix_head_typed wfΣ hInj hHeads hNorm hComparison _ typed) eqn:rawFix; [discriminate|].
   assert (relevant : isSortRel annot.(aa_sdom) Relevant).
   { destruct annot.(aa_sdom) eqn:sort; try reflexivity.
     exfalso. eapply retained_fix_head_typed_total; [|exact rawFix].
     eapply computational_fix_head_irrel_total; eassumption. }
   destruct (guarded_singleton_neutral_using wfΣ hInj hNorm hComparison guards Γ _ T typed); [discriminate|].
   destruct (guarded_fix_neutral Γ _ later T typed) eqn:result; [discriminate|].
   exfalso. eapply guarded_fix_neutral_stuck_total; [|eassumption|eassumption|eassumption|exact result].
   intros lower U typedU. eapply later_total; [|exact normal].
   eapply neutral_guard_queries_lower; [|exact guards_total].
   intros q position. eapply rgp_fix; [apply decompose_app_mkApps; reflexivity|exact e|exact selected| |exact position].
   destruct typed as [typed].
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
   exact (sq (argument, existT _ annot.(aa_sdom) (sorted, box relevant))).
 - apply guarded_neutral_body_fix_total. eapply computational_fix_head_irrel_total; [eassumption|eassumption|].
   destruct typed as [typed]. eapply irrelevant_annotation; eassumption.
 - assert (neutral : TypingCertificates.whne Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]))
     by (eapply TypingCertificates.dn_whne_quot_lift_stuck; eassumption).
   exact (guarded_neutral_body_quot_total guards Γ n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod)
     (mkApps (tConst lift u) [n1; n2; n3; n4; n5]) n6.(aa_arg)
     (quot_eliminator_headb_lift_sq d e) guards_total later later_total T typed neutral ordinary_missing).
 - assert (neutral : TypingCertificates.whne Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]))
     by (eapply TypingCertificates.dn_whne_quot_lift_irrel; eassumption).
   exact (guarded_neutral_body_quot_total guards Γ n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod)
     (mkApps (tConst lift u) [n1; n2; n3; n4; n5]) n6.(aa_arg)
     (quot_eliminator_headb_lift_sq d e) guards_total later later_total T typed neutral ordinary_missing).
 - assert (neutral : TypingCertificates.whne Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]))
     by (eapply TypingCertificates.dn_whne_quot_ind_stuck; eassumption).
   exact (guarded_neutral_body_quot_total guards Γ n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod)
     (mkApps (tConst ind u) [n1; n2; n3; n4]) n5.(aa_arg)
     (quot_eliminator_headb_ind_sq d e) guards_total later later_total T typed neutral ordinary_missing).
 - assert (neutral : TypingCertificates.whne Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]))
     by (eapply TypingCertificates.dn_whne_quot_ind_irrel; eassumption).
   exact (guarded_neutral_body_quot_total guards Γ n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod)
     (mkApps (tConst ind u) [n1; n2; n3; n4]) n5.(aa_arg)
     (quot_eliminator_headb_ind_sq d e) guards_total later later_total T typed neutral ordinary_missing).
Qed.
Lemma guarded_neutral_body_total (guards : typed_view_attempt (Σ := Σ))
 Γ t (guards_total : neutral_guard_queries_total guards Γ t)
 (later : forall u, size u < size t -> guarded_neutral_result (Σ := Σ) Γ u)
 (later_total : forall u smaller T typed, neutral_guard_queries_total guards Γ u -> TypingCertificates.whne Σ Γ u -> later u smaller T typed <> None)
 T (typed : ∥ typing Σ Γ t T ∥) (normal : TypingCertificates.whne Σ Γ t) :
 guarded_neutral_body_using wfΣ hInj hHeads hNorm hComparison guards Γ t later T typed <> None.
Proof.
 destruct (retained_neutral_head_typed wfΣ hInj hHeads hNorm hComparison t typed) eqn:recognized.
 - unfold guarded_neutral_body_using. rewrite recognized. discriminate.
 - eapply guarded_neutral_body_missing_total; eassumption.
Qed.
Lemma guarded_neutral_fix_progress (guards : typed_view_attempt (Σ := Σ))
 Γ t (accessible : Acc (ltof term size) t) :
 neutral_guard_queries_total guards Γ t -> forall T (typed : ∥ typing Σ Γ t T ∥), TypingCertificates.whne Σ Γ t ->
 @Fix_F term (ltof term size) (guarded_neutral_result Γ)
   (guarded_neutral_body_using wfΣ hInj hHeads hNorm hComparison guards Γ) t accessible T typed <> None.
Proof.
 revert t accessible. fix IH 2.
 intros t [accessible] guards_total T typed neutral. cbn [Fix_F].
 eapply guarded_neutral_body_total; [exact guards_total| |exact neutral].
 intros u lower U typedU guardsU neutralU. eapply (IH u (accessible u lower)); eassumption.
Qed.
Theorem guarded_neutral_head_total (guards : typed_view_attempt (Σ := Σ))
 {Γ t T} (guards_total : neutral_guard_queries_total guards Γ t) (typed : ∥ typing Σ Γ t T ∥)
 (neutral : TypingCertificates.whne Σ Γ t) :
 guarded_neutral_head_typed_using wfΣ hInj hHeads hNorm hComparison guards t typed <> None.
Proof.
 unfold guarded_neutral_head_typed_using.
 destruct (retained_neutral_head_typed wfΣ hInj hHeads hNorm hComparison t typed); [discriminate|].
 eapply guarded_neutral_fix_progress; eassumption.
Qed.
Lemma retained_cofix_head_total Γ ds idx args :
 retained_cofix_head (Σ := Σ) Γ (mkApps (tCoFix ds idx) args) <> None.
Proof.
 unfold retained_cofix_head.
 eapply (pair_check_progress _ _ (tCoFix ds idx) args); [apply decompose_app_mkApps; reflexivity|intro spine].
 discriminate.
Qed.
Lemma retained_whnf_value_total {Γ t T} (typed : ∥ typing Σ Γ t T ∥)
 (value : match t with tSort _ | tProd _ _ _ _ _ | tLambda _ _ _ _ _ _ |
   tInd _ _ _ | tConstruct _ _ _ _ | tCoFix _ _ | tPrim _ => True | _ => False end) :
 retained_whnf_head wfΣ hInj hHeads hNorm hComparison Γ t typed <> None.
Proof.
 unfold retained_whnf_head.
 destruct (retained_cofix_head Γ t); [discriminate|].
 destruct (retained_fix_head_typed wfΣ hInj hHeads hNorm hComparison t typed); [discriminate|].
 destruct (retained_neutral_head_typed wfΣ hInj hHeads hNorm hComparison t typed); [discriminate|].
 destruct t; try contradiction; discriminate.
Qed.
Lemma guarded_whnf_head_body_total (guards : typed_view_attempt (Σ := Σ))
 {Γ t T} (guards_total : neutral_guard_queries_total guards Γ t) (typed : ∥ typing Σ Γ t T ∥)
 (normal : TypingCertificates.whnf Σ Γ t) (notup : forall c c' X, t <> tUp c c' X)
 (notupA : forall A s' f, t <> tUpA A s' f) :
 guarded_whnf_head_body wfΣ hInj hHeads hNorm hComparison guards Γ t typed <> None.
Proof.
 unfold guarded_whnf_head_body.
 destruct (retained_whnf_head wfΣ hInj hHeads hNorm hComparison Γ t typed) eqn:raw; [discriminate|].
 unfold TypingCertificates.whnf in normal. depelim normal.
 all: try solve [exfalso; exact (retained_whnf_value_total typed I raw)].
 all: try solve [exfalso; eapply notup; reflexivity].
 all: try solve [exfalso; eapply notupA; reflexivity].
 - destruct (guarded_neutral_head_typed_using wfΣ hInj hHeads hNorm hComparison guards t typed) eqn:recognized; [discriminate|].
   exfalso. eapply guarded_neutral_head_total; eassumption.
 - unfold retained_whnf_head in raw.
 destruct (retained_cofix_head Γ (mkApps (tCoFix mfix idx) args)) eqn:recognized; [discriminate raw|].
 exfalso. exact (retained_cofix_head_total Γ mfix idx args recognized).
Qed.
Lemma bool_false_branch_progress {X : Type} (b : bool) (stuck : b = false)
    (yes : b = true -> option X) (no : b = false -> option X)
    (progress_no : forall evidence, no evidence <> None) :
    (if b as result return b = result -> option X then yes else no) eq_refl <> None.
Proof. destruct b; [discriminate stuck|apply progress_no]. Qed.
Theorem guarded_whnf_head_total (guards : typed_view_attempt (Σ := Σ))
 {Γ t T} (guards_total : neutral_guard_queries_total guards Γ t) (typed : ∥ typing Σ Γ t T ∥)
 (normal : TypingCertificates.whnf Σ Γ t) :
 guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards Γ t typed <> None.
Proof.
 induction t in T, guards_total, typed, normal |- *.
 (* an arity lift: its body is weak-head normal (note 89) *)
 18: { cbn [guarded_whnf_head_using].
   unfold TypingCertificates.whnf in normal. depelim normal.
   all: try solve [exfalso; eapply PCUICNormalComplete.certified_whne_not_upA; eassumption].
   all: try solve [exfalso; match goal with
     | h : mkApps _ ?l = _ |- _ =>
       destruct l using rev_ind; [discriminate|rewrite mkApps_app in h; discriminate]
     | h : _ = mkApps _ ?l |- _ =>
       destruct l using rev_ind; [discriminate|rewrite mkApps_app in h; discriminate] end].
   - intro none. destruct (guarded_whnf_head_using _ _ _ _ _ _ _ _ _) eqn:inner;
       [discriminate none|].
     eapply IHt2; [|eassumption|exact inner].
     eapply neutral_guard_queries_lower; [|exact guards_total].
     intros q pos; apply rgp_upA; exact pos. }
 all: repeat match goal with H : forall _ : term, _ |- _ => clear H end.
 all: try solve [cbv beta iota fix delta [guarded_whnf_head_using];
     eapply guarded_whnf_head_body_total; eauto; intros ? ? ? ?; discriminate].
 cbv beta iota fix delta [guarded_whnf_head_using].
 all: unfold TypingCertificates.whnf in normal; depelim normal.
 all: try solve [exfalso; eapply PCUICNormalSound.certified_whne_not_up; eassumption].
 all: try solve [exfalso; match goal with h : tUp _ _ _ = mkApps _ _ |- _ =>
    eapply PCUICSafeConversionElChains.mkApps_not_up; [|symmetry; exact h];
    let neq := fresh "neq" in intros ? ? ? neq; discriminate neq end].
 all: try solve [exfalso; match goal with h : mkApps _ _ = tUp _ _ _ |- _ =>
    eapply PCUICSafeConversionElChains.mkApps_not_up; [|exact h];
    let neq := fresh "neq" in intros ? ? ? neq; discriminate neq end].
 all: eapply bool_false_branch_progress; [eassumption|intros stuck; cbv beta iota].
 all: try discriminate.
 match goal with h : TypingCertificates.certified_derivation Σ (TypingCertificates.nj_whne _ ?A) |- _ =>
   rename h into neutral; destruct A end; try discriminate;
   try solve [exfalso; eapply PCUICNormalSound.certified_whne_not_up; exact neutral].
 all: cbv beta iota.
 all: match goal with |- option_map _ ?x <> None =>
   destruct x eqn:recognized; [discriminate|exfalso] end.
 all: eapply guarded_neutral_head_total; [|exact neutral|exact recognized].
 all: eapply neutral_guard_queries_lower; [|exact guards_total].
 all: intros q pos; apply rgp_up; [exact stuck|reflexivity|exact pos].
Qed.
Theorem guarded_opaque_head_total (guards : typed_view_attempt (Σ := Σ))
 {Γ t T} (guards_total : neutral_guard_queries_total guards Γ t) (typed : ∥ typing Σ Γ t T ∥)
 (opaque : declarative_opaque_head Σ Γ t) :
 guarded_opaque_head_using wfΣ hInj hHeads hNorm hComparison guards t typed <> None.
Proof.
 unfold guarded_opaque_head_using.
 destruct (retained_opaque_head_typed wfΣ hInj hHeads hNorm hComparison t typed) eqn:raw; [discriminate|].
 destruct opaque as [t neutral|ds idx args|p].
 - destruct (guarded_neutral_head_typed_using wfΣ hInj hHeads hNorm hComparison guards t typed) eqn:recognized; [discriminate|].
   exfalso. eapply guarded_neutral_head_total; eassumption.
 - exfalso. revert raw. unfold retained_opaque_head_typed.
   eapply (pair_check_progress _ _ (tCoFix ds idx) args); [apply decompose_app_mkApps; reflexivity|intro spine].
   discriminate.
 - exfalso. revert raw. unfold retained_opaque_head_typed. cbn. discriminate.
Qed.
Lemma decide_positive_ind_total Γ ind inst args md id
 (declared : declared_inductive Σ ind md id)
 (nonrecord : eta_record id = false)
 (relevant : isSortRel (id.(ind_sort)@[inst]) Relevant) :
 decide_positive_type (Σ := Σ) Γ (tInd ind inst args) <> None.
Proof.
 unfold decide_positive_type.
 eapply option_pair_check_progress; [eapply head_declared_inductive_lookup; exact declared|intro found].
 eapply boolean_false_check_progress; [exact nonrecord|intro recordCheck].
 eapply boolean_check_progress; [rewrite relevant; apply eqb_refl|intro relevanceCheck].
 discriminate.
Qed.
Theorem decide_positive_type_using_total (guards : typed_view_attempt (Σ := Σ))
 {Γ A s} (guards_total : neutral_guard_queries_total guards Γ A) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (positive : declarative_positive_type Σ Γ A) :
 decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards sorted <> None.
Proof.
 destruct positive as [s0|ind inst args md id declared nonrecord relevant|A s0 neutral ownSort relevant].
 - unfold decide_positive_type_typed_using, decide_positive_type_typed. cbn [decide_positive_type]. discriminate.
 - assert (raw : decide_positive_type (Σ := Σ) Γ (tInd ind inst args) <> None)
     by (eapply decide_positive_ind_total; eassumption).
   unfold decide_positive_type_typed_using, decide_positive_type_typed.
   destruct (decide_positive_type Γ (tInd ind inst args)); [discriminate|contradiction].
 - assert (nonproof : Sort.is_sprop s = false).
   { destruct wfΣ as [w], hNorm as [norm], hInj as [inj], sorted as [sorted].
     pose proof (PCUICNormalComplete.sort_of_type_unique w norm inj ownSort sorted) as sorts.
     destruct s0, s; cbn in sorts; try contradiction; try reflexivity;
       cbv in relevant; discriminate. }
   unfold decide_positive_type_typed_using.
   destruct (decide_positive_type_typed wfΣ hInj hHeads hNorm hComparison sorted); [discriminate|].
   eapply boolean_false_check_progress; [exact nonproof|intro relevantSort].
   destruct (guarded_neutral_head_typed_using wfΣ hInj hHeads hNorm hComparison guards A sorted) eqn:recognized; [discriminate|].
   exfalso. eapply guarded_neutral_head_total; eassumption.
Qed.
Lemma kind_check_progress {X : Type} (kind : comparison_request_kind)
 (value : kind = CompareValue -> option X) (neutral : kind = CompareNeutral -> option X)
 (value_total : forall e, value e <> None) (neutral_total : forall e, neutral e <> None) :
 (match kind as actual return kind = actual -> option X with
 | CompareValue => value | CompareNeutral => neutral end) eq_refl <> None.
Proof. destruct kind; [apply value_total|apply neutral_total]. Qed.
Lemma try_origin_neutral_frame_total (guards : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ)) (supported : origin_forest_supported parent)
 (evidence : origin_neutral_frame parent)
 (left_guards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (own_guards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right))
 (type_guards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (own_type_guards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type)) :
 try_origin_neutral_frame wfΣ hInj hHeads hNorm hComparison guards parent supported <> None.
Proof.
 unfold try_origin_neutral_frame.
 eapply boolean_false_check_progress; [exact (origin_frame_nonproof parent evidence)|intro nonproof].
 apply kind_check_progress.
 - intro value.
   destruct (decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards parent.(origin_request).(problem_type_sorted)) eqn:positive.
   2: { exfalso. pose proof ((origin_frame_positive parent evidence) value) as [known]. exact (decide_positive_type_using_total guards type_guards _ known positive). }
   destruct (decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards parent.(request_origin).(origin_type_sorted)) eqn:ownPositive.
   2: { exfalso. pose proof ((origin_frame_own_positive parent evidence) value) as [known]. exact (decide_positive_type_using_total guards own_type_guards _ known ownPositive). }
   destruct (guarded_neutral_head_typed_using wfΣ hInj hHeads hNorm hComparison guards _ parent.(origin_request).(problem_left_typed)) eqn:left.
   2: { exfalso. pose proof (origin_frame_left parent evidence) as [known]. exact (guarded_neutral_head_total guards left_guards _ known left). }
   destruct (guarded_neutral_head_typed_using wfΣ hInj hHeads hNorm hComparison guards _ parent.(request_origin).(origin_right_typed)) eqn:ownRight.
   2: { exfalso. pose proof (origin_frame_own_right parent evidence) as [known]. exact (guarded_neutral_head_total guards own_guards _ known ownRight). }
   discriminate.
 - intro neutral. discriminate.
Qed.
Lemma cached_guard_attempt_preserves (query : view_problem (Σ := Σ)) answer otherwise
 Γ t u A s ht hu hs (known : otherwise Γ t u A s ht hu hs <> None) :
 cached_guard_attempt query answer otherwise Γ t u A s ht hu hs <> None.
Proof.
 unfold cached_guard_attempt.
 repeat match goal with |- context [Classes.eq_dec ?left ?right] =>
   destruct (Classes.eq_dec left right); try exact known end.
 destruct answer; discriminate.
Qed.
Lemma cached_guard_attempt_at_query (query : view_problem (Σ := Σ)) answer otherwise
 s ht hu hs :
 cached_guard_attempt query answer otherwise
   query.(problem_context) query.(problem_left) query.(problem_right) query.(problem_type) s ht hu hs <> None.
Proof.
 unfold cached_guard_attempt.
 repeat match goal with |- context [Classes.eq_dec ?left ?right] =>
   destruct (Classes.eq_dec left right); try contradiction end.
 destruct answer; discriminate.
Qed.
Lemma cached_guard_queries_preserved query answer otherwise Γ t
 (complete : neutral_guard_queries_total otherwise Γ t) :
 neutral_guard_queries_total (cached_guard_attempt query answer otherwise) Γ t.
Proof.
 intros ci p c brs position d left right sorted. apply cached_guard_attempt_preserves.
 exact (complete ci p c brs position d left right sorted).
Qed.
Lemma try_inspect_origin_left_guard_total (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (later_total : forall child lower, later child lower <> None)
 (found : find_retained_guard_query wfΣ
   parent.(origin_request).(problem_context) parent.(origin_request).(problem_left)
   parent.(origin_request).(problem_type) parent.(origin_request).(problem_left_typed) <> None) :
 try_inspect_origin_left_guard wfΣ hInj hHeads hNorm hComparison otherwise parent later supported nonproof <> None.
Proof.
 unfold try_inspect_origin_left_guard.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [query|] eqn:located; [|contradiction].
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (later child lower) as [result|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | progress cbn [option_map]
 | lazymatch goal with |- context [match ?result with _ => _ end] => destruct result end
 ]); discriminate.
Qed.
Lemma try_inspect_origin_right_guard_total (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (later_total : forall child lower, later child lower <> None)
 (found : find_retained_guard_query wfΣ
   parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)
   parent.(request_origin).(origin_type) parent.(request_origin).(origin_right_typed) <> None) :
 try_inspect_origin_right_guard wfΣ hInj hHeads hNorm hComparison otherwise parent later supported nonproof <> None.
Proof.
 unfold try_inspect_origin_right_guard.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [query|] eqn:located; [|contradiction].
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (later child lower) as [result|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | progress cbn [option_map]
 | lazymatch goal with |- context [match ?result with _ => _ end] => destruct result end
 ]); discriminate.
Qed.
End Heads.

Section GuardDiscovery.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Lemma guard_position_app Γ na sa sb A B f a q
 (nonfix : PCUICNormalSyntax.isFixApp f = false)
 (position : retained_guard_position (Σ := Σ) Γ (tApp na sa sb A B f a) q) :
 (quot_eliminator_headb Σ f = false /\ retained_guard_position (Σ := Σ) Γ f q) \/
 (quot_eliminator_headb Σ f = true /\ (exists Targ, ∥ typing Σ Γ a Targ * is_relevant typing Σ Γ Targ ∥)
   /\ retained_guard_position (Σ := Σ) Γ a q).
Proof.
 depelim position.
 - destruct (quot_eliminator_headb Σ f) eqn:elim; [|now left].
   exfalso. exact (no_position_in_eliminator_head Γ f q elim position).
 - exfalso. unfold PCUICNormalSyntax.isFixApp in nonfix.
   pose proof (head_tapp (mk_app_annot na sa sb A B a) f) as heads.
   change (head (tApp na sa sb A B f a) = head f) in heads.
   unfold head at 1 in heads. rewrite H in heads. cbn in heads.
   rewrite <- heads in nonfix. discriminate.
 - right. split; [exact H|split; [now exists Targ|exact position]].
Qed.
Lemma guard_position_proj Γ pr inst pars s c q
 (position : retained_guard_position (Σ := Σ) Γ (tProj pr inst pars s c) q) :
 retained_guard_position (Σ := Σ) Γ c q.
Proof. depelim position; [assumption|discriminate H]. Qed.
Lemma guard_position_case Γ ci p c brs q
 (position : retained_guard_position (Σ := Σ) Γ (tCase ci p c brs) q) :
 q = tCase ci p c brs \/ exists md id, declared_inductive Σ ci.(ci_ind) md id /\
 id.(ind_relevance) = Relevant /\ retained_guard_position (Σ := Σ) Γ c q.
Proof. depelim position; [now left|right; eauto 8|discriminate H]. Qed.
Lemma guard_position_up Γ s s' A q
 (position : retained_guard_position (Σ := Σ) Γ (tUp s s' A) q) :
 retained_guard_position (Σ := Σ) Γ A q.
Proof.
 depelim position; try assumption.
 match goal with h : decompose_app _ = _ |- _ => cbn in h; discriminate h end.
Qed.
Lemma guard_position_up_parts Γ s s' A q
 (position : retained_guard_position (Σ := Σ) Γ (tUp s s' A) q) :
 normal_sort_eqb Σ s s' = false /\ lift_free_core A = true /\ retained_guard_position (Σ := Σ) Γ A q.
Proof.
 depelim position; [|auto].
 match goal with h : decompose_app _ = _ |- _ => cbn in h; discriminate h end.
Qed.
Lemma guard_position_upA Γ T s' f q
 (position : retained_guard_position (Σ := Σ) Γ (tUpA T s' f) q) :
 retained_guard_position (Σ := Σ) Γ f q.
Proof.
 depelim position; try assumption.
 match goal with h : decompose_app _ = _ |- _ => cbn in h; discriminate h end.
Qed.
Definition singleton_guard_term (q : term) : Prop :=
 exists ci p c brs, q = tCase ci p c brs /\ inhabited (singleton_case_view (Σ := Σ) ci p brs).
Lemma singleton_guard_position_unique Γ t q1
 (position1 : retained_guard_position (Σ := Σ) Γ t q1) :
 forall q2, retained_guard_position (Σ := Σ) Γ t q2 ->
 singleton_guard_term q1 -> singleton_guard_term q2 -> q1 = q2.
Proof.
 induction position1; intros q2 position2 view1 view2.
 - destruct (guard_position_case _ _ _ _ _ _ position2) as [same|[md [id [declared [relevant inner]]]]]; [symmetry; exact same|].
   destruct view1 as [ci' [p' [c' [brs' [same [d]]]]]]. injection same as -> -> -> ->.
   pose proof (singleton_case_declared_irrelevant wfΣ d declared). congruence.
 - destruct (guard_position_app _ _ _ _ _ _ _ _ _ H position2) as [[_ inner]|[elim _]].
   + apply IHposition1; assumption.
   + exfalso. exact (no_position_in_eliminator_head _ _ _ elim position1).
 - apply IHposition1; [eapply guard_position_proj; eassumption|exact view1|exact view2].
 - destruct (guard_position_case _ _ _ _ _ _ position2) as [same|[md' [id' [declared [relevant inner]]]]].
   + subst q2. destruct view2 as [ci' [p' [c' [brs' [same [d]]]]]]. injection same as -> -> -> ->.
     pose proof (singleton_case_declared_irrelevant wfΣ d H). congruence.
   + apply IHposition1; assumption.
 - destruct (retained_guard_position_fix (Σ := Σ) Γ t q2 position2 ds idx args H)
     as [narg' [fn' [a' [Targ' [unfolded [selected [typed inner]]]]]]].
   assert (same : Some (narg',fn') = Some (narg,fn)) by congruence. injection same as -> ->.
   assert (a' = a) as -> by congruence.
   apply IHposition1; assumption.
 - destruct (guard_position_app _ _ _ _ _ _ _ _ _ (quot_eliminator_headb_nonfix f H) position2) as [[elim _]|[_ [_ inner]]].
   + congruence.
   + apply IHposition1; assumption.
 - apply IHposition1; [eapply guard_position_up; eassumption|exact view1|exact view2].
 - apply IHposition1; [eapply guard_position_upA; eassumption|exact view1|exact view2].
Qed.
Definition has_singleton_guard Γ t : Prop :=
 exists q, retained_guard_position (Σ := Σ) Γ t q /\ singleton_guard_term q.
Lemma annotated_relevant_argument {Γ t ds idx args narg a T Targ}
 (shape : t = mkApps (tFix ds idx) args) (typed : typing Σ Γ t T)
 (selected : nth_error args narg = Some a)
 (argument : typing Σ Γ a.(aa_arg) Targ)
 (relevant : is_relevant typing Σ Γ Targ) : isSortRel a.(aa_sdom) Relevant.
Proof.
 rewrite shape in typed.
 destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [annotated sorted].
 destruct relevant as [s [sortedT [relevance]]].
 destruct wfΣ as [w], hNorm as [norm], hInj as [inj].
 pose proof (PCUICNormalComplete.chain_sort_indices w norm inj
   (typing_unique w Γ _ _ _ argument annotated) sortedT sorted) as sorts.
 congruence.
Qed.
Lemma find_fix_argument_query_total Γ t ds idx args
 (spine : decompose_app t = (tFix ds idx,args))
 (later : forall u, size u < size t -> forall T, ∥ typing Σ Γ u T ∥ -> option (retained_guard_query (Σ := Σ) Γ u))
 (later_total : forall u lower T typed, has_singleton_guard Γ u -> later u lower T typed <> None)
 T (typed : ∥ typing Σ Γ t T ∥) (guard : has_singleton_guard Γ t) :
 find_fix_argument_query Γ t later T typed <> None.
Proof.
 destruct guard as [q [position singleton]].
 destruct (retained_guard_position_fix Γ t q position ds idx args spine)
   as [narg [fn [a [Targ [unfolded [selected [argument inner]]]]]]].
 assert (relevant : isSortRel a.(aa_sdom) Relevant).
 { destruct typed as [typed], argument as [[argument relevant]].
   eapply annotated_relevant_argument; [exact (decompose_app_inv spine)|eassumption|eassumption|eassumption|eassumption]. }
 unfold find_fix_argument_query.
 eapply (pair_check_progress _ _ (tFix ds idx) args); [exact spine|intro sameSpine].
 eapply option_pair_check_progress; [exact unfolded|intro unfolding].
 eapply option_check_progress; [exact selected|intro selection].
 destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Relevant) as [rel|no]; [|contradiction].
 destruct (later a.(aa_arg) _ _ _) eqn:computed; [discriminate|].
 exfalso. eapply later_total; [exists q; now split|exact computed].
Qed.
Lemma singleton_case_view_dec_total {ci p brs} (d : singleton_case_view (Σ := Σ) ci p brs) :
 singleton_case_dec (Σ := Σ) ci p brs <> None.
Proof.
 unfold singleton_case_dec.
 eapply option_pair_check_progress; [eapply (head_declared_inductive_lookup wfΣ); exact (sc_declared ci p brs d)|intro found].
 destruct d as [md id cd br declared relevance elimination ctors branches]. cbn in *. subst brs.
 destruct id as [name indices sort ty typeSort kelim ctors0 projs rel]. cbn in *. subst rel ctors0.
 destruct kelim as [[| |]|]; cbn in *; try discriminate.
 - specialize (elimination Sort.sProp). discriminate.
 - specialize (elimination Sort.type0). discriminate.
 - specialize (elimination Sort.sSProp). discriminate.
Qed.
Lemma find_retained_guard_query_body_total Γ t
 (later : forall u, size u < size t -> forall T, ∥ typing Σ Γ u T ∥ -> option (retained_guard_query (Σ := Σ) Γ u))
 (later_total : forall u lower T typed, has_singleton_guard Γ u -> later u lower T typed <> None)
 T (typed : ∥ typing Σ Γ t T ∥) (guard : has_singleton_guard Γ t) :
 find_retained_guard_query_body wfΣ Γ t later T typed <> None.
Proof.
 destruct guard as [q [position singleton]].
 pose proof (retained_guard_position_candidate _ _ _ position) as candidate.
 destruct t; cbn [retained_guard_candidate] in candidate; try discriminate.
 - cbn [find_retained_guard_query_body].
   destruct (guard_position_up_parts _ _ _ _ _ position) as [stuck [core inner]].
   eapply bool_false_branch_progress; [exact stuck|intro stuck'].
   eapply bool_check_progress; [intro core'|intro core'; congruence].
   destruct (later t _ _ _) eqn:result; [discriminate|].
   exfalso. eapply later_total; [exists q; split; [exact inner|exact singleton]|exact result].
 - cbn [find_retained_guard_query_body].
   apply boolean_cases_progress.
   + intro fixHead. assert (spine : exists ds idx args, decompose_app (tApp na sA sB t1 t2 t3 t4) = (tFix ds idx,args)).
     { unfold PCUICNormalSyntax.isFixApp, head in fixHead.
       destruct (decompose_app t3) as [h args] eqn:prefix. destruct h; try discriminate.
       exists mfix, idx, (args ++ [mk_app_annot na sA sB t1 t2 t4]).
       change (decompose_app (mkApp (mk_app_annot na sA sB t1 t2 t4) t3) = (tFix mfix idx, args ++ [mk_app_annot na sA sB t1 t2 t4])).
       rewrite decompose_app_mkApp. unfold head, arguments. now rewrite prefix. }
     destruct spine as [ds [idx [args spine]]]. eapply find_fix_argument_query_total; [exact spine|exact later_total|exists q; now split].
   + intro fixHead.
     destruct (guard_position_app _ _ _ _ _ _ _ _ _ fixHead position) as [[plain inner]|[elim [[Targ relevant] inner]]].
     * eapply boolean_false_check_progress; [exact plain|intro plain'].
       destruct (later t3 _ _ _) eqn:result; [discriminate|].
       exfalso. eapply later_total; [exists q; split; [exact inner|exact singleton]|exact result].
     * eapply boolean_true_check_progress; [exact elim|intro elim'].
       destruct (Classes.eq_dec (relevance_of_sort sA) Relevant) as [rel|irrel].
       2: { exfalso. apply irrel. destruct typed as [typed], relevant as [[inferred relevant]].
            destruct (ComputationalSoundness.annotated_mkApps_argument
              (f := t3) (args := [mk_app_annot na sA sB t1 t2 t4]) (n := 0) typed eq_refl) as [argument sorted].
            exact (nonsprop_relevant sA (relevant_argument_nonproof wfΣ hInj hNorm Γ t4 t1 sA Targ argument sorted inferred relevant)). }
       cbn beta. destruct (later t4 _ _ _) eqn:result; [discriminate|].
       exfalso. eapply later_total; [exists q; split; [exact inner|exact singleton]|exact result].
 - exfalso. depelim position. discriminate H.
 - cbn [find_retained_guard_query_body].
   destruct (singleton_case_dec indn p brs) eqn:atHead; [discriminate|].
   destruct (guard_position_case _ _ _ _ _ _ position) as [same|[md [id [declared [relevant inner]]]]].
   + subst q. destruct singleton as [indn' [p' [c' [brs' [same [d]]]]]]. injection same as -> -> -> ->.
     exfalso. exact (singleton_case_view_dec_total d atHead).
   + eapply option_pair_check_progress; [eapply (head_declared_inductive_lookup wfΣ); exact declared|intro found].
     destruct id as [name indices sort ty typeSort kelim ctors projs rel]. cbn in *. subst rel.
     destruct (later t _ _ _) eqn:result; [discriminate|].
     exfalso. eapply later_total; [exists q; now split|exact result].
 - cbn [find_retained_guard_query_body].
   destruct (later t _ _ _) eqn:result; [discriminate|].
   exfalso. eapply later_total; [exists q; split; [eapply guard_position_proj; eassumption|exact singleton]|exact result].
 - exfalso.
   destruct (retained_guard_position_fix Γ (tFix mfix idx) q position mfix idx [] ltac:(reflexivity))
     as [narg [fn [a [Targ [unfolded [selected rest]]]]]].
   destruct narg; discriminate selected.
 - cbn [find_retained_guard_query_body].
   destruct (later t2 _ _ _) eqn:result; [discriminate|].
   exfalso. eapply later_total; [exists q; split; [eapply guard_position_upA; eassumption|exact singleton]|exact result].
Qed.
Lemma find_retained_guard_query_fix_total Γ t (accessible : Acc (ltof term size) t) :
 forall T (typed : ∥ typing Σ Γ t T ∥), has_singleton_guard Γ t ->
 @Fix_F term (ltof term size)
   (fun source => forall U, ∥ typing Σ Γ source U ∥ -> option (retained_guard_query (Σ := Σ) Γ source))
   (find_retained_guard_query_body wfΣ Γ) t accessible T typed <> None.
Proof.
 revert t accessible. fix IH 2. intros t [accessible] T typed guard.
 cbn [Fix_F]. eapply find_retained_guard_query_body_total; [|exact guard].
 intros u lower U typedU guardU. exact (IH u (accessible u lower) U typedU guardU).
Qed.
Theorem find_retained_guard_query_total Γ t T (typed : ∥ typing Σ Γ t T ∥)
 (guard : has_singleton_guard Γ t) : find_retained_guard_query wfΣ Γ t T typed <> None.
Proof.
 pose proof guard as [q [position singleton]].
 pose proof (retained_guard_position_candidate _ _ _ position) as candidate.
 unfold find_retained_guard_query. rewrite candidate.
 eapply find_retained_guard_query_fix_total; exact guard.
Qed.
Lemma singleton_guard_keys_unique Γ ci p c brs
 (d e : singleton_case_view (Σ := Σ) ci p brs) :
 (singleton_guard_context Γ d, singleton_guard_left d c, singleton_guard_right d) =
 (singleton_guard_context Γ e, singleton_guard_left e c, singleton_guard_right e).
Proof.
 destruct d as [md id cd br declared relevance elimination ctors branches].
 destruct e as [md' id' cd' br' declared' relevance' elimination' ctors' branches'].
 assert (same : md = md' /\ id = id').
 { destruct wfΣ as [w].
   unshelve eapply declared_inductive_to_gen in declared; tea.
   unshelve eapply declared_inductive_to_gen in declared'; tea.
   exact (declared_inductive_inj declared' declared). }
 destruct same as [-> ->].
 assert (cd = cd') as -> by congruence. assert (br = br') as -> by congruence.
 reflexivity.
Qed.
Lemma cached_guard_attempt_matches (query : view_problem (Σ := Σ)) answer otherwise Γ t u A s ht hu hs
 (context_matches : query.(problem_context) = Γ)
 (left_matches : query.(problem_left) = t) (right_matches : query.(problem_right) = u)
 (type_matches : query.(problem_type) = A) :
 cached_guard_attempt query answer otherwise Γ t u A s ht hu hs <> None.
Proof.
 subst Γ t u A. apply cached_guard_attempt_at_query.
Qed.
Theorem cached_discovered_guard_complete Γ t (found : retained_guard_query (Σ := Σ) Γ t)
 answer otherwise :
 neutral_guard_queries_total (cached_guard_attempt
   (singleton_guard_problem wfΣ found.(rq_view) found.(rq_typed)) answer otherwise) Γ t.
Proof.
 intros ci p c brs position d left right sorted.
 assert (same : tCase ci p c brs = tCase found.(rq_ci) found.(rq_predicate) found.(rq_scrutinee) found.(rq_branches)).
 { eapply singleton_guard_position_unique; [exact position|exact found.(rq_position)| |].
   - exists ci,p,c,brs. split; [reflexivity|constructor; exact d].
   - exists found.(rq_ci), found.(rq_predicate), found.(rq_scrutinee), found.(rq_branches).
     split; [reflexivity|constructor; exact found.(rq_view)]. }
 destruct found as [ci' p' c' brs' e T typed located]. cbn in same. injection same as -> -> -> ->.
 pose proof (singleton_guard_keys_unique Γ ci' p' c' brs' e d) as keys.
 injection keys as contexts terms results.
 eapply cached_guard_attempt_matches; cbn [singleton_guard_problem]; eassumption || reflexivity.
Qed.
Lemma neutral_guard_queries_absent (guards : typed_view_attempt (Σ := Σ)) Γ t (absent : ~ has_singleton_guard Γ t) :
 neutral_guard_queries_total guards Γ t.
Proof.
 intros ci p c brs position d left right sorted. exfalso. apply absent.
 exists (tCase ci p c brs). split; [exact position|].
 exists ci,p,c,brs. split; [reflexivity|constructor; exact d].
Qed.
Theorem inspect_origin_left_guard_coverage (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (later_total : forall child lower, later child lower <> None) :
 match try_inspect_origin_left_guard wfΣ hInj hHeads hNorm hComparison otherwise parent later supported nonproof with
 | Some (inl _) => True
 | Some (inr guards) => neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left)
 | None => neutral_guard_queries_total otherwise parent.(origin_request).(problem_context) parent.(origin_request).(problem_left)
 end.
Proof.
 unfold try_inspect_origin_left_guard.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [found|] eqn:located.
 2: { apply neutral_guard_queries_absent. intro guard. eapply find_retained_guard_query_total; eassumption. }
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (later child lower) as [result|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | lazymatch goal with |- context [guarded_head_search_using ?w ?inj ?heads ?norm ?comp ?guards ?g ?t ?a ?typed] =>
     let step := fresh "step" in
     destruct (guarded_head_search_using w inj heads norm comp guards g t a typed) as [step|] end
 | progress cbn [option_map]
 ]); try exact I; apply cached_discovered_guard_complete.
Qed.
Theorem inspect_origin_right_guard_coverage (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (later_total : forall child lower, later child lower <> None) :
 match try_inspect_origin_right_guard wfΣ hInj hHeads hNorm hComparison otherwise parent later supported nonproof with
 | Some (inl _) => True
 | Some (inr guards) => neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)
 | None => neutral_guard_queries_total otherwise parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)
 end.
Proof.
 unfold try_inspect_origin_right_guard.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [found|] eqn:located.
 2: { apply neutral_guard_queries_absent. intro guard. eapply find_retained_guard_query_total; eassumption. }
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (later child lower) as [result|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | lazymatch goal with |- context [guarded_head_search_using ?w ?inj ?heads ?norm ?comp ?guards ?g ?t ?a ?typed] =>
     let step := fresh "step" in
     destruct (guarded_head_search_using w inj heads norm comp guards g t a typed) as [step|] end
 | progress cbn [option_map]
 ]); try exact I; apply cached_discovered_guard_complete.
Qed.
Theorem origin_type_guards_coverage (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None) :
 neutral_guard_queries_total
   (try_origin_type_guards wfΣ hInj hNorm otherwise parent value nonproof supported later)
   parent.(origin_request).(problem_context) parent.(origin_request).(problem_type).
Proof.
 unfold try_origin_type_guards.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [found|] eqn:located.
 2: { apply neutral_guard_queries_absent. intro guard. eapply find_retained_guard_query_total; eassumption. }
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (later child lower) as [result|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | progress cbn [option_map]
 ]); apply cached_discovered_guard_complete.
Qed.
Theorem origin_own_type_guards_coverage (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None) :
 neutral_guard_queries_total
   (try_origin_own_type_guards wfΣ hInj hNorm otherwise parent value nonproof supported later)
   parent.(request_origin).(origin_context) parent.(request_origin).(origin_type).
Proof.
 unfold try_origin_own_type_guards.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [found|] eqn:located.
 2: { apply neutral_guard_queries_absent. intro guard. eapply find_retained_guard_query_total; eassumption. }
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (later child lower) as [result|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | progress cbn [option_map]
 ]); apply cached_discovered_guard_complete.
Qed.
Lemma origin_type_guards_preserve (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 Γ t (complete : neutral_guard_queries_total otherwise Γ t) :
 neutral_guard_queries_total
   (try_origin_type_guards wfΣ hInj hNorm otherwise parent value nonproof supported later) Γ t.
Proof.
 unfold try_origin_type_guards.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [found|]; [|exact complete].
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in destruct (later child lower) as [result|] end
 | progress cbn [option_map]
 ]); try exact complete; apply cached_guard_queries_preserved; exact complete.
Qed.
Lemma origin_own_type_guards_preserve (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 Γ t (complete : neutral_guard_queries_total otherwise Γ t) :
 neutral_guard_queries_total
   (try_origin_own_type_guards wfΣ hInj hNorm otherwise parent value nonproof supported later) Γ t.
Proof.
 unfold try_origin_own_type_guards.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [found|]; [|exact complete].
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in destruct (later child lower) as [result|] end
 | progress cbn [option_map]
 ]); try exact complete; apply cached_guard_queries_preserved; exact complete.
Qed.
Lemma inspect_origin_left_guard_preserves (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 Γ t (complete : neutral_guard_queries_total otherwise Γ t) :
 match try_inspect_origin_left_guard wfΣ hInj hHeads hNorm hComparison otherwise parent later supported nonproof with
 | Some (inr guards) => neutral_guard_queries_total guards Γ t
 | _ => True
 end.
Proof.
 unfold try_inspect_origin_left_guard.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [found|]; [|exact I].
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in destruct (later child lower) as [result|] end
 | lazymatch goal with |- context [guarded_head_search_using ?w ?inj ?heads ?norm ?comp ?guards ?g ?t ?a ?typed] =>
     let step := fresh "step" in
     destruct (guarded_head_search_using w inj heads norm comp guards g t a typed) as [step|] end
 | progress cbn [option_map]
 ]); try exact I; apply cached_guard_queries_preserved; exact complete.
Qed.
Lemma inspect_origin_right_guard_preserves (otherwise : typed_view_attempt (Σ := Σ))
 (parent : origin_view_problem (Σ := Σ))
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (supported : origin_forest_supported parent)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 Γ t (complete : neutral_guard_queries_total otherwise Γ t) :
 match try_inspect_origin_right_guard wfΣ hInj hHeads hNorm hComparison otherwise parent later supported nonproof with
 | Some (inr guards) => neutral_guard_queries_total guards Γ t
 | _ => True
 end.
Proof.
 unfold try_inspect_origin_right_guard.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [found|]; [|exact I].
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in destruct (later child lower) as [result|] end
 | lazymatch goal with |- context [guarded_head_search_using ?w ?inj ?heads ?norm ?comp ?guards ?g ?t ?a ?typed] =>
     let step := fresh "step" in
     destruct (guarded_head_search_using w inj heads norm comp guards g t a typed) as [step|] end
 | progress cbn [option_map]
 ]); try exact I; apply cached_guard_queries_preserved; exact complete.
Qed.
End GuardDiscovery.

Section MoreComponents.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Lemma try_product_components_with_origins_total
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
      product_origin_component Δ na' sa' sb' dom' cod' q origin -> option (view_problem_result q))
 (compare_total : forall q o left right, compare q o left right <> None) :
 try_product_components_with_origins wfΣ hInj hNorm hComparison hl hr own contexts annots sortsA wsA wsA' sortsB wsB wsB' compare <> None.
Proof.
 unfold try_product_components_with_origins.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [compare ?q ?o ?l ?r] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (compare q o l r) as [result|] eqn:computed;
     [|exfalso; exact (compare_total q o l r computed)] end
 | lazymatch goal with |- context [match ?result with _ => _ end] => destruct result end
 ]); discriminate.
Qed.
Lemma try_compare_origin_products_total (parent : origin_view_problem)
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
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None) :
 try_compare_origin_products wfΣ hInj hHeads hNorm hComparison parent na sa sb dom cod na' sa' sb' dom' cod' S S'
 type_shape own_shape left_shape right_shape annots sortsA wsA wsA' sortsB wsB wsB' value nonproof supported later <> None.
Proof.
 unfold try_compare_origin_products. cbv beta iota zeta.
 lazymatch goal with |- context [try_product_components_with_origins ?w ?inj ?hl ?hr ?own ?ctx ?annot ?sa ?wa ?wa' ?sb ?wb ?wb' ?compare] =>
   let result := fresh "result" in let computed := fresh "computed" in
   destruct (try_product_components_with_origins w inj hl hr own ctx annot sa wa wa' sb wb wb' compare)
     as [result|] eqn:computed;
   [destruct result; discriminate|exfalso; eapply try_product_components_with_origins_total; [|exact computed]]
 end.
 intros q o left right. cbv beta.
 lazymatch goal with |- context [later ?child ?lower] =>
   let result := fresh "result" in let computed := fresh "computed" in
   destruct (later child lower) as [result|] eqn:computed;
   [discriminate|exfalso; exact (later_total child lower computed)]
 end.
Qed.
Lemma try_compare_origin_projection_total (parent : origin_view_problem (Σ := Σ)) p inst pars ps c inst' pars' ps' c' md id cd pd
    (shape : parent.(origin_request).(problem_left) = tProj p inst pars ps c)
    (right_shape : parent.(origin_request).(problem_right) = tProj p inst' pars' ps' c')
    (declared : declared_projection Σ p md id cd pd)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (sorts : compare_sort Σ Conv ps ps') (ws' : wf_sort Σ ps')
    (frame : origin_neutral_frame parent)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None) :
 try_compare_origin_projection wfΣ hInj hHeads hNorm hComparison parent p inst pars ps c inst' pars' ps' c' md id cd pd
   shape right_shape declared instances sorts ws' frame supported later <> None.
Proof.
 unfold try_compare_origin_projection. cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_supported_telescope_result ?w ?g ?support
     (try_origin_prefix_comparator ?w0 ?p ?ownTel ?ownArgs ?ownWf ?ownTyped ?ownCover ?sup ?next)
     ?tel ?leftArgs ?rightArgs ?local ?hl ?hr ?cover] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_supported_telescope_result w g support
     (try_origin_prefix_comparator w0 p ownTel ownArgs ownWf ownTyped ownCover sup next)
     tel leftArgs rightArgs local hl hr cover) as [answer|] eqn:computed;
   [destruct answer as [walk|error no]; [|discriminate]|exfalso;
    exact (try_origin_telescope_total w0 p ownTel ownArgs ownWf ownTyped ownCover sup next later_total
      tel leftArgs rightArgs local hl hr cover ltac:(telescope_sorts_aligned instances) eq_refl computed)]
 end.
 cbv beta iota zeta.
 lazymatch goal with |- context [later ?child ?lower] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (later child lower) as [answer|] eqn:computed;
   [destruct answer as [[yes|error no]|kind error no]; discriminate|exfalso; exact (later_total child lower computed)]
 end.
Qed.
Lemma try_compare_origin_function_total (guards : typed_view_attempt) (parent : origin_view_problem (Σ := Σ)) na sa sb dom cod na' sa' sb' dom' cod'
    (shape : parent.(origin_request).(problem_type) = tProd na sa sb dom cod)
    (own_shape : parent.(request_origin).(origin_type) = tProd na' sa' sb' dom' cod')
    (annots : eq_binder_annot na na')
    (sortsA : relevance_of_sort sa = relevance_of_sort sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : relevance_of_sort sb = relevance_of_sort sb') (wsB' : wf_sort Σ sb')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (left_head : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (right_head : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (left_guards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (right_guards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)) :
 try_compare_origin_function wfΣ hInj hHeads hNorm hComparison guards parent na sa sb dom cod na' sa' sb' dom' cod' shape own_shape annots sortsA wsA wsA' sortsB wsB' value nonproof supported later <> None.
Proof.
 unfold try_compare_origin_function.
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards _ _ parent.(origin_request).(problem_left_typed)) eqn:left.
 2: { exfalso. destruct left_head as [head]. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison guards left_guards _ head left). }
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards _ _ parent.(request_origin).(origin_right_typed)) eqn:right.
 2: { exfalso. destruct right_head as [head]. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison guards right_guards _ head right). }
 cbv beta iota zeta.
 lazymatch goal with |- context [later ?child ?lower] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (later child lower) as [answer|] eqn:computed;
   [|exfalso; exact (later_total child lower computed)]
 end.
 lazymatch goal with |- context [retained_value_decision ?q ?value ?answer] =>
   destruct (retained_value_decision q value answer); discriminate
 end.
Qed.
Lemma try_compare_origin_record_total (guards : typed_view_attempt) (parent : origin_view_problem (Σ := Σ)) ind inst args inst' args' md id cd
    (shape : parent.(origin_request).(problem_type) = tInd ind inst args)
    (own_shape : parent.(request_origin).(origin_type) = tInd ind inst' args')
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (declared : declared_constructor Σ (ind,0) md id cd)
    (record : eta_record id = true)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (left_head : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (right_head : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (left_guards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (right_guards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)) :
 try_compare_origin_record wfΣ hInj hHeads hNorm hComparison guards parent ind inst args inst' args' md id cd shape own_shape instances declared record value nonproof supported later <> None.
Proof.
 unfold try_compare_origin_record.
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards _ _ parent.(origin_request).(problem_left_typed)) eqn:left.
 2: { exfalso. destruct left_head as [head]. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison guards left_guards _ head left). }
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards _ _ parent.(request_origin).(origin_right_typed)) eqn:right.
 2: { exfalso. destruct right_head as [head]. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison guards right_guards _ head right). }
 cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_supported_telescope_result ?w ?g ?support
     (try_origin_prefix_comparator ?w0 ?p ?ownTel ?ownArgs ?ownWf ?ownTyped ?ownCover ?sup ?next)
     ?tel ?leftArgs ?rightArgs ?local ?hl ?hr ?cover] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_supported_telescope_result w g support
     (try_origin_prefix_comparator w0 p ownTel ownArgs ownWf ownTyped ownCover sup next)
     tel leftArgs rightArgs local hl hr cover) as [answer|] eqn:computed;
   [destruct answer; discriminate|exfalso;
    exact (try_origin_telescope_total w0 p ownTel ownArgs ownWf ownTyped ownCover sup next later_total
      tel leftArgs rightArgs local hl hr cover ltac:(telescope_sorts_aligned instances) eq_refl computed)]
 end.
Qed.
End MoreComponents.

Section CaseBranchProgress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥).
Context (parent : origin_view_problem (Σ := Σ)) (ci : case_info) (md : mutual_inductive_body)
  (id : one_inductive_body) (p p' : predicate term) (c c' : term)
  (sourceBranches sourceBranches' : list (branch term)).
Let Γ := parent.(origin_request).(problem_context).
Let Δ := parent.(request_origin).(origin_context).
Context
  (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
  (relevances : relevance_of_sort p.(psort) = relevance_of_sort p'.(psort))
  (ht : ∥ typing Σ Γ (tCase ci p c sourceBranches) parent.(origin_request).(problem_type) ∥)
  (hu : ∥ typing Σ Γ (tCase ci p' c' sourceBranches') parent.(origin_request).(problem_type) ∥)
  (indices : ∥ conv_ctx_inst (typed_conv (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))) ∥)
  (moved : forall i cdecl br br',
      ∥ declared_constructor Σ (ci.(ci_ind), i) md id cdecl ∥ ->
      ∥ branch_judgement (Σ := Σ) Γ ci md id p p.(psort) (PCUICNormalSyntax.case_predicate_term ci md id p) i cdecl br ∥ ->
      ∥ branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort) (PCUICNormalSyntax.case_predicate_term ci md id p') i cdecl br' ∥ ->
      ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p' br' (PCUICNormalSyntax.case_predicate_term ci md id p') i cdecl).1) br'.(bbody) (case_branch_type ci.(ci_ind) md id p' br' (PCUICNormalSyntax.case_predicate_term ci md id p') i cdecl).2 ∥ ->
      ∥ typing Σ (Γ ,,, (case_branch_type ci.(ci_ind) md id p br (PCUICNormalSyntax.case_predicate_term ci md id p) i cdecl).1) br'.(bbody) (case_branch_type ci.(ci_ind) md id p br (PCUICNormalSyntax.case_predicate_term ci md id p) i cdecl).2 ∥)
  (supported : origin_forest_supported parent)
  (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request))).

Context (later_total : forall child lower, later child lower <> None).
Lemma try_origin_case_branches_total n ctors brs brs'
    (lengths : #|brs'| = #|brs|)
    (hleft : ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
      (PCUICNormalSyntax.case_predicate_term ci md id p)) n ctors brs ∥)
    (hright : ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
      (PCUICNormalSyntax.case_predicate_term ci md id p')) n ctors brs' ∥)
    (hown : ∥ All2i (branch_judgement (Σ := Σ) Δ ci md id p' p'.(psort)
      (PCUICNormalSyntax.case_predicate_term ci md id p')) n ctors brs' ∥)
    (covered : retained_branches_covered parent.(origin_request) Γ ci md id p n ctors brs)
    (ownCovered : retained_branches_covered (origin_problem parent.(request_origin)) Δ ci md id p' n ctors brs')
 :
 try_origin_case_branches wfΣ hInj hNorm parent ci md id p p' c c' sourceBranches sourceBranches'
   instances relevances ht hu indices moved supported later n ctors brs brs' lengths hleft hright hown covered ownCovered <> None.
Proof.
 revert n ctors brs' lengths hleft hright hown covered ownCovered.
 induction brs as [|br brs IH]; intros n ctors brs' lengths hleft hright hown covered ownCovered;
   destruct brs' as [|br' brs']; try discriminate lengths.
 - cbn [try_origin_case_branches]. discriminate.
 - destruct ctors as [|cd ctors].
   { exfalso. destruct hleft as [impossible]. depelim impossible. }
   cbn [try_origin_case_branches].
   repeat (cbv beta iota zeta; first
   [ lazymatch goal with |- context [later ?child ?lower] =>
       let answer := fresh "answer" in let computed := fresh "computed" in
       destruct (later child lower) as [answer|] eqn:computed;
       [|exfalso; exact (later_total child lower computed)] end
   | lazymatch goal with
     | |- context [try_origin_case_branches ?w ?inj ?norm ?parent ?info ?md ?id ?p ?p' ?c ?c' ?src ?src' ?inst ?sorts ?ht ?hu ?indices ?returns ?support ?next ?n ?ctors ?xs ?ys ?len ?hl ?hr ?ho ?cl ?cr] =>
       let answer := fresh "answer" in let computed := fresh "computed" in
       destruct (try_origin_case_branches w inj norm parent info md id p p' c c' src src' inst sorts ht hu indices returns support next n ctors xs ys len hl hr ho cl cr)
         as [answer|] eqn:computed;
       [|exfalso; exact (IH n ctors ys len hl hr ho cl cr computed)] end
   | lazymatch goal with |- context [retained_value_decision ?q ?value ?answer] =>
       destruct (retained_value_decision q value answer) end
   | progress cbn [option_map]
   | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
   ]); discriminate.
Qed.
End CaseBranchProgress.
