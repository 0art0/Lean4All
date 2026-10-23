(* Distributed under the terms of the MIT license. *)
(** Completeness of the head step: two weak head normal forms with their
    certificates are compared by [Untyped.head_step]. Sorts are proved here;
    products, functions (eta), the mismatches answered [false] and the
    default branch (records and neutrals) are the fields of
    [untyped_head_case_obligations], and [head_step_complete] dispatches
    on the shape of the two Template heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardCondition
  PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICAlphaAdmissible PCUICAnnotatedCumulTyping
  PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC Require Import PCUICAstUtils.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalRenaming
  PCUICNormalComplete PCUICNormalReductionComplete PCUICNormalComparisonSteps
  PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalForms PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence PCUICNormalizationCompleteness TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
  TemplateConversionHeadRanks TemplateConversionSimulations PartialFixpoint PartialFixpointGraph
  PCUICCertifiedComparisonOrder.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionStepSoundness UntypedCompleteness UntypedCompletenessSteps.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
Import TemplateConversionSyntactic.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Section Heads.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation body := (Untyped.step declarations universes).
Local Abbreviation exec := (orec_returns body).

(** The data of a head comparison: the two heads, their certificates, the
    induction hypothesis on the left certificate, and the typings. *)
Record head_input := {
 hi_Γ : context; hi_t : term; hi_u : term; hi_A : term; hi_A2 : term; hi_s : sort; hi_s' : sort;
 hi_n : normal_form; hi_n' : normal_form; hi_A' : term; hi_A'' : term;
 hi_nA : normal_form; hi_nA' : normal_form;
 hi_certT : C.certified_derivation Σ (C.nj_normal_whnf hi_Γ hi_t hi_n hi_A' hi_nA hi_s);
 hi_certU : C.certified_derivation Σ (C.nj_normal_whnf hi_Γ hi_u hi_n' hi_A'' hi_nA' hi_s');
 (* The left operand before its weak head reduction, with its certificate:
    a head case may normalise the reduced operand afresh at the product it
    descends with, and relate the forms through this one. *)
 hi_t0 : term;
 hi_cert0 : C.deep_normal Σ hi_Γ hi_t0 hi_n hi_A hi_nA hi_s;
 hi_red : cumulSpec0 typing Σ hi_Γ Conv hi_t0 hi_t hi_A;
 hi_whnf : C.whnf Σ hi_Γ hi_t;
 hi_ih : forall child, task_size child < nf_size hi_n -> @task_progress cf gc Σ declarations child;
 hi_left : typing Σ hi_Γ hi_t hi_A; hi_right : typing Σ hi_Γ hi_u hi_A2;
 hi_sorted : typing Σ hi_Γ hi_A (tSort hi_s); hi_sorted' : typing Σ hi_Γ hi_A2 (tSort hi_s');
 hi_types : cumulSpec0 typing Σ hi_Γ Conv hi_A hi_A2 (tSort hi_s);
 hi_sprop : Sort.is_sprop hi_s = false }.

Definition head_answer (i : head_input) (tree : Untyped.action bool) : Prop :=
 exists answer, exec tree (Some answer) /\
   (∥ cumulSpec0 typing Σ i.(hi_Γ) Conv i.(hi_t) i.(hi_u) i.(hi_A) ∥ -> answer = true).

(** The head pairs [head_step] answers [false] without comparing. *)
Definition head_mismatch (x y : Ast.term) : bool :=
 match x, y with
 | Ast.tSort _, Ast.tSort _ | Ast.tProd _ _ _, Ast.tProd _ _ _ => false
 | Ast.tLambda _ _ _, _ | _, Ast.tLambda _ _ _ => false
 | Ast.tSort _, _ | _, Ast.tSort _ | Ast.tProd _ _ _, _ | _, Ast.tProd _ _ _ => true
 | _, _ => false
 end.

(** The head pairs that reach the default branch. *)
Definition head_plain (x y : Ast.term) : bool :=
 match x, y with
 | Ast.tSort _, _ | _, Ast.tSort _ | Ast.tProd _ _ _, _ | _, Ast.tProd _ _ _
 | Ast.tLambda _ _ _, _ | _, Ast.tLambda _ _ _ => false
 | _, _ => true
 end.

Record untyped_head_case_obligations := {
 case_mismatch : forall i x y, trans i.(hi_t) = x -> trans i.(hi_u) = y -> head_mismatch x y = true ->
   ∥ cumulSpec0 typing Σ i.(hi_Γ) Conv i.(hi_t) i.(hi_u) i.(hi_A) ∥ -> False;
 case_default : forall i x y, trans i.(hi_t) = x -> trans i.(hi_u) = y -> head_plain x y = true ->
   head_answer i (Untyped.bind (Untyped.record_projections declarations (trans_local i.(hi_Γ)) x)
     (fun projs => match projs with
      | Some projections => Untyped.all_conv (trans_local i.(hi_Γ)) (projections [] x) (projections [] y)
      | None => Untyped.neutral (trans_local i.(hi_Γ)) x y end)) }.

(** Two sorts are compared by the universe comparison. *)
(** A neutral certificate is never on a product: every neutral rule has a
    rigid non-product head, and the retyping rule keeps the term. *)
Lemma neutral_not_product j (cert : C.certified_derivation Σ j) :
 forall Γ na sA sB A B n T s, j = C.nj_neutral Γ (tProd na sA sB A B) n T s -> False.
Proof.
 induction cert; intros Γ0 na0 sA0 sB0 A0 B0 n0 T0 s0 shape; try discriminate shape.
 - injection shape as _ spine _ _ _.
   destruct (mkApps_nisApp spine eq_refl) as [head _]. discriminate head.
 - injection shape as -> -> _ _ _. eapply IHcert1. reflexivity.
Qed.

(** The product case: both domains, then both codomains in the left binder's
    context, where the right codomain is retyped by context conversion and
    its certificate re-obtained. *)
Lemma exec_conv Γ' x y answer :
 graph body (untyped_conv Γ' x y) (Some answer) -> exec (Untyped.conv Γ' x y) (Some answer).
Proof. intro g. econstructor; [exact g|constructor]. Qed.

(** The certificate of a product in weak head normal form is a product
    certificate: a product is typed at a sort, so it is neither a function
    nor a record (its type would be a product or an inductive, against
    [Property1]), nor a cofixpoint application, nor neutral. *)
Ltac refute_product_shapes prodL :=
 match goal with
 | h : C.certified_derivation _ (C.nj_neutral _ (tProd _ _ _ _ _) _ _ _) |- _ =>
     exfalso; exact (neutral_not_product _ h _ _ _ _ _ _ _ _ _ eq_refl)
 | e' : tProd _ _ _ _ _ = mkApps (tCoFix _ _) _ |- _ =>
     exfalso; destruct (mkApps_nisApp (eq_sym e') eq_refl) as [head _]; discriminate head
 | ht : typing _ _ (tProd _ _ _ _ _) (tProd _ _ _ _ _), hs : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ =>
     exfalso;
     destruct (property1_product_left hInj _ Conv _ _ _ _ _ _ _ _ _
       (C.dn_whnf_prod _ _ _ _ _ _ _) (C.dn_whnf_sort _ _ _) hs
       (type_Sort _ _ _ (typing_wf_local prodL) (typing_wf_sort wfΣ prodL))
       (ComputationalSoundness.typing_types_comparison wfΣ ht prodL hs)) as (? & ? & ? & ? & ? & shape & _);
     discriminate shape
 | ht : typing _ _ (tProd _ _ _ _ _) (tInd _ _ _) |- _ =>
     exfalso;
     destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [r sortedI];
     destruct (property1_ind_left hInj _ Conv _ _ _ _ _ _ _
       (C.dn_whnf_ind _ _ _ _ _) (C.dn_whnf_sort _ _ _) sortedI
       (type_Sort _ _ _ (typing_wf_local prodL) (typing_wf_sort wfΣ prodL))
       (ComputationalSoundness.typing_types_comparison wfΣ ht prodL sortedI)) as (? & ? & ? & ? & shape & _);
     discriminate shape
 end.

Lemma prods_complete i na A B nb A' B'
 (et : trans i.(hi_t) = Ast.tProd na A B) (eu : trans i.(hi_u) = Ast.tProd nb A' B') :
 head_answer i (if eqb na.(binder_relevance) nb.(binder_relevance) then
   Untyped.and_then (Untyped.conv (trans_local i.(hi_Γ)) A A')
     (fun _ => Untyped.conv (Ast.Env.vass na A :: trans_local i.(hi_Γ)) B B')
   else Untyped.pure (Some false)).
Proof.
 destruct i as [Γ t u A0 A2 s s' n n' AT AU nA nA' certT certU t0 cert0 red stop ih left right sorted sorted' types sprop];
   cbn [hi_Γ hi_t hi_u hi_A] in *.
 destruct (template_trans_product_inv _ _ _ _ et) as (sa & sb & C & D & [[e1 e2] e3]). subst t A B.
 destruct (template_trans_product_inv _ _ _ _ eu) as (sa' & sb' & C' & D' & [[e1 e2] e3]). subst u A' B'.
 destruct (inversion_tProd (wfΣ := wfΣ) left) as [domain codomain].
 destruct (inversion_tProd (wfΣ := wfΣ) right) as [domain' codomain'].
 pose proof (typedC := conv_boundary_vass_typ domain).
 pose proof (typedC' := conv_boundary_vass_typ domain').
 pose proof (prodL := type_Prod _ _ _ _ _ _ _ domain codomain).
 pose proof (prodR := type_Prod _ _ _ _ _ _ _ domain' codomain').
 (* The products' certificates expose the components' certificates. *)
 unfold C.deep_normal_whnf in *.
 depelim certT; try refute_product_shapes prodL.
 depelim certU; try refute_product_shapes prodR.
 (* The relevances. *)
 destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:relevances.
 2:{ exists false. split; [constructor|]. intros [converted]. exfalso.
     destruct (property1_product_injective hInj Γ na nb sa sa' sb sb' C C' D D' _ _ _ prodL prodR
       (conversion_retype wfΣ converted prodL)) as [names _].
     rewrite names in relevances. rewrite eqb_refl in relevances. discriminate relevances. }
 apply eqb_eq in relevances.
 (* The domains. *)
 match type of ih with forall child, task_size child < ?bound -> _ =>
   assert (smallerC : task_size (utask_types Γ C C' sa sa' _ certT2) < bound) end.
 { cbn [task_size nf_size]. lia. }
 destruct (ih (utask_types Γ C C' sa sa' _ certT2) smallerC typedC typedC') as [answerC [graphC correctC]].
 destruct answerC.
 2:{ exists false. split.
     - eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|constructor].
     - intros [converted]. exfalso.
       destruct (property1_product_injective hInj Γ na nb sa sa' sb sb' C C' D D' _ _ _ prodL prodR
         (conversion_retype wfΣ converted prodL)) as (_ & _ & _ & _ & _ & convC & _).
       discriminate (proj2 correctC (sq convC)). }
 destruct (proj1 correctC eq_refl) as [convC].
 (* The right codomain in the left binder's context. *)
 destruct (cumul_typing wfΣ _ _ _ _ _ convC) as [_ typedC'A].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedC) as [ra sortA].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedC') as [ra' sortA'].
 pose proof (sortsA := property1_sort hInj Γ Conv sa sa' ra ra' _
   ltac:(apply C.dn_whnf_sort) ltac:(apply C.dn_whnf_sort) sortA sortA'
   (ComputationalSoundness.typing_types_comparison wfΣ typedC'A typedC' sortA)).
 pose proof (wfΓC := typing_wf_local codomain).
 assert (contexts : conv_ctx Σ (Γ ,, vass na sa C) (Γ ,, vass nb sa' C')).
 { constructor; [exact (cumul_ctx_pb_refl (typing_wf_local left))|].
   exact (all_decls_alpha_vass relevances sortsA (convC, typedC'A)). }
 pose proof (codomain'C := context_conversion_typing (wfΣ := wfΣ) contexts wfΓC codomain').
 destruct (certified_type_normalization wfΣ hNorm _ _ _ codomain'C) as [nD' certD'].
 match type of ih with forall child, task_size child < ?bound -> _ =>
   assert (smallerD : task_size (utask_types (Γ ,, vass na sa C) D D' sb sb' _ certT3) < bound) end.
 { cbn [task_size nf_size]. lia. }
 destruct (ih (utask_types (Γ ,, vass na sa C) D D' sb sb' _ certT3) smallerD codomain codomain'C)
   as [answerD [graphD correctD]].
 exists answerD. split.
 - eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. cbn [Untyped.pure].
   exact (exec_conv _ _ _ _ graphD).
 - intros [converted].
   destruct (property1_product_injective hInj Γ na nb sa sa' sb sb' C C' D D' _ _ _ prodL prodR
     (conversion_retype wfΣ converted prodL)) as (_ & _ & _ & _ & _ & _ & convD).
   exact (proj2 correctD (sq convD)).
Qed.

Lemma sorts_complete i a b (et : trans i.(hi_t) = Ast.tSort a) (eu : trans i.(hi_u) = Ast.tSort b) :
 head_answer i (Untyped.pure (universes.(template_sort_compare) a b)).
Proof.
 destruct i as [Γ t u A A2 s s' n n' A' A'' nA nA' certT certU t0 cert0 red stop ih left right sorted sorted' types sprop];
   cbn [hi_Γ hi_t hi_u hi_A] in *.
 apply template_trans_sort_inv in et, eu. subst t u.
 eexists. split; [constructor|]. intros [converted]. cbn. f_equal.
 apply normal_sort_eqb_spec.
 refine (property1_sort hInj Γ Conv a b _ _ _ (C.dn_whnf_sort _ _ _) (C.dn_whnf_sort _ _ _)
   (type_Sort _ _ _ (typing_wf_local left) (typing_sort_wf wfΣ left))
   (type_Sort _ _ _ (typing_wf_local right) (typing_sort_wf wfΣ right)) _).
 exact (conversion_retype wfΣ converted (type_Sort _ _ _ (typing_wf_local left) (typing_sort_wf wfΣ left))).
Qed.


(** ** The eta case *)

(** Both operands are typed at the product the algorithm descends with (a
    lambda's own type); the child compares the eta bodies under its domain.
    The reduced left operand is normalised afresh at that product: its form
    is the parent's (the certificates agree), a lambda form whose body
    sub-form is that of the eta application; the child's own certificate
    agrees with it in turn, so the child is smaller. *)
Lemma eta_complete i na sa sb C D sp
 (product : typing Σ i.(hi_Γ) (tProd na sa sb C D) (tSort sp))
 (leftP : typing Σ i.(hi_Γ) i.(hi_t) (tProd na sa sb C D))
 (rightP : typing Σ i.(hi_Γ) i.(hi_u) (tProd na sa sb C D)) :
 exists answer,
   exec (Untyped.conv (trans_local (i.(hi_Γ) ,, vass na sa C))
     (trans (eta_body na sa sb C D i.(hi_t))) (trans (eta_body na sa sb C D i.(hi_u)))) (Some answer) /\
   (∥ cumulSpec0 typing Σ i.(hi_Γ) Conv i.(hi_t) i.(hi_u) i.(hi_A) ∥ -> answer = true).
Proof.
 destruct i as [Γ t u A A2 s s' n n' AT AU nA nA' certT certU t0 cert0 red stop ih left right sorted sorted' types sprop];
   cbn [hi_Γ hi_t hi_u hi_A] in *.
 destruct (inversion_tProd (wfΣ := wfΣ) product) as [domain codomain].
 (* The children are typed at the codomain. *)
 pose proof (etaL := eta_body_conversion wfΣ hInj Γ na sa sb C D sp t product leftP).
 pose proof (etaR := eta_body_conversion wfΣ hInj Γ na sa sb C D sp u product rightP).
 destruct (cumul_typing wfΣ _ _ _ _ _ etaL) as [appL bodyL].
 destruct (cumul_typing wfΣ _ _ _ _ _ etaR) as [appR bodyR].
 pose proof (wfΔ := typing_wf_local bodyL).
 (* The reduced left operand, normalised at the product. *)
 pose proof (typesP := ComputationalSoundness.typing_types_comparison wfΣ left leftP sorted).
 destruct (cumul_typing wfΣ _ _ _ _ _ typesP) as [_ sortedP].
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ t _ sp leftP product) as [nP [n2 certF]].
 pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
 pose proof (sizes := normal_form_eqb_size _ _ _
   (comparison_complete_observe wfΣ hNorm hInj happ typesP red cert0 certF)).
 unfold C.deep_normal in certF. depelim certF.
 all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_type _ _ _ _) |- _ =>
   rewrite (sort_sprop_agree wfΣ hInj Γ _ s _ sortedP (C.deep_type_has_type Σ _ _ _ _ h)) in sprop;
   discriminate sprop end).
 (* The product and the operand are already in weak head normal form. *)
 match goal with h : C.certified_derivation _ (C.nj_red_type _ _ _ _) |- _ => depelim h end.
 match goal with h : C.certified_derivation _ (C.nj_red _ (tProd _ _ _ _ _) _) |- _ =>
   pose proof (eP := whnf_whred_identity wfΣ hNorm hInj ltac:(apply C.dn_whnf_prod) h) end.
 subst.
 match goal with h : C.certified_derivation _ (C.nj_red_term _ _ _ _ _) |- _ => depelim h end.
 match goal with h : C.certified_derivation _ (C.nj_red _ t _) |- _ =>
   pose proof (eT := whnf_whred_identity wfΣ hNorm hInj stop h) end.
 subst.
 match goal with h : C.certified_derivation _ (C.nj_normal_whnf _ t _ _ _ _) |- _ => depelim h end.
 (* A neutral operand would have a non-product type. *)
 all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ => idtac end;
   cbn in *; match goal with h : False |- _ => exact h end).
 match goal with h : C.certified_derivation _ (C.nj_normal (_ ,, vass _ _ _) (tApp _ _ _ _ _ _ (tRel 0)) _ _ _ _) |- _ =>
   rename h into certApp end.
 (* The child's certificate, agreeing with the body sub-form. *)
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm (Γ ,, vass na sa C) _ D sb bodyL codomain) as [mD [m certB]].
 match type of certApp with C.certified_derivation _ (C.nj_normal _ _ ?nf _ _ _) =>
   destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size nf))) as [_ [terms _]] end.
 pose proof (sizeB := normal_form_eqb_size _ _ _
   (terms _ (Nat.lt_succ_diag_r _) _ _ _ _ _ _ _ _ _ _ _ _ (normal_ctx_bridge_refl wfΔ) certApp certB etaL)).
 match type of ih with forall child, task_size child < ?bound -> _ =>
   assert (smaller : task_size (utask_values (Γ ,, vass na sa C) _ (eta_body na sa sb C D u) D D sb sb m mD certB) < bound) end.
 { cbn [task_size]. rewrite sizes. cbn [nf_size]. lia. }
 destruct (ih _ smaller bodyL bodyR codomain codomain (cumul_Refl _ _ _ _ _ _ codomain)) as [answer [graph correct]].
 exists answer. split; [exact (exec_conv _ _ _ _ graph)|].
 intros [converted]. apply (proj2 correct).
 destruct (eta_fun_conversion_inverse (sq wfΣ) (sq product) (sq leftP) (sq rightP)
   (sq (conversion_retype wfΣ converted leftP))) as [apps].
 pose proof (closed := wf_local_closed_context (wfΣ := wfΣ) wfΔ).
 apply sq. eapply cumul_Trans; [exact closed|exact (cumul_Sym _ _ _ _ _ _ _ etaL)|].
 eapply cumul_Trans; [exact closed|exact apps|exact etaR].
Qed.

(** The three lambda branches of the head step: the binder is the left
    lambda's when there is one, else the right lambda's. *)
Lemma lambda_complete i (lambda : Ast.isLambda (trans i.(hi_t)) || Ast.isLambda (trans i.(hi_u)) = true) :
 head_answer i (Untyped.head_step declarations universes (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u))).
Proof.
 destruct (Ast.isLambda (trans i.(hi_t))) eqn:leftLambda.
 - destruct (ast_lambda_inv _ leftLambda) as (nb & A' & b' & et).
   destruct (trans_lambda_inv _ _ _ _ et) as (sa & sb & C & B & b & [eT [eC eb]]). subst A' b'.
   pose proof (left := i.(hi_left)). rewrite eT in left.
   destruct (inversion_tLambda (wfΣ := wfΣ) left) as [domain [codomain body]].
   pose proof (atProduct := type_Lambda Σ _ nb C b B sa sb domain codomain body). rewrite <- eT in atProduct.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) atProduct) as [sp product].
   pose proof (rightP := comparable_product wfΣ hInj _ nb sa sb C B _ _ sp _ _ product atProduct i.(hi_left) i.(hi_right)
     (inl (i.(hi_s); i.(hi_types)))).
   destruct (eta_complete i nb sa sb C B sp product atProduct rightP) as [answer [graph correct]].
   exists answer. split; [|exact correct].
   rewrite !eta_body_trans in graph. rewrite et in graph |- *.
   unfold Untyped.head_step. revert graph. destruct (trans i.(hi_u)); intro graph; exact graph.
 - cbn [orb] in lambda. destruct (ast_lambda_inv _ lambda) as (nb & A' & b' & eu).
   destruct (trans_lambda_inv _ _ _ _ eu) as (sa & sb & C & B & b & [eU [eC eb]]). subst A' b'.
   pose proof (right := i.(hi_right)). rewrite eU in right.
   destruct (inversion_tLambda (wfΣ := wfΣ) right) as [domain [codomain body]].
   pose proof (atProduct := type_Lambda Σ _ nb C b B sa sb domain codomain body). rewrite <- eU in atProduct.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) atProduct) as [sp product].
   pose proof (leftP := comparable_product wfΣ hInj _ nb sa sb C B _ _ sp _ _ product atProduct i.(hi_right) i.(hi_left)
     (inl (i.(hi_s); cumul_Sym _ _ _ _ _ _ _ i.(hi_types)))).
   destruct (eta_complete i nb sa sb C B sp product leftP atProduct) as [answer [graph correct]].
   exists answer. split; [|exact correct].
   rewrite !eta_body_trans in graph. rewrite eu in graph |- *.
   unfold Untyped.head_step. revert graph leftLambda. destruct (trans i.(hi_t)); intros graph leftLambda;
     try discriminate leftLambda; exact graph.
Qed.

Theorem head_step_complete (ho : untyped_head_case_obligations) :
 untyped_head_obligations (Σ := Σ) (declarations := declarations).
Proof.
 constructor. intros Γ t0 t u A A2 s s' n n' A' A'' nA nA' cert0 certT certU red stop ih left right sorted sorted' types sprop.
 pose (i := {| hi_Γ := Γ; hi_t := t; hi_u := u; hi_A := A; hi_A2 := A2; hi_s := s; hi_s' := s'; hi_n := n; hi_n' := n';
   hi_A' := A'; hi_A'' := A''; hi_nA := nA; hi_nA' := nA';
   hi_certT := certT; hi_certU := certU; hi_t0 := t0; hi_cert0 := cert0; hi_red := red; hi_whnf := stop; hi_ih := ih;
   hi_left := left; hi_right := right; hi_sorted := sorted; hi_sorted' := sorted'; hi_types := types;
   hi_sprop := sprop |}).
 change (head_answer i (Untyped.head_step declarations universes (trans_local Γ) (trans t) (trans u))).
 destruct (Ast.isLambda (trans t) || Ast.isLambda (trans u)) eqn:lambda;
   [exact (lambda_complete i lambda)|].
 destruct (head_mismatch (trans t) (trans u)) eqn:mismatch.
 { exists false. split; [|intro converted; exfalso; exact (ho.(case_mismatch) i _ _ eq_refl eq_refl mismatch converted)].
   unfold Untyped.head_step. destruct (trans t); destruct (trans u);
     try discriminate lambda; try discriminate mismatch; constructor. }
 unfold Untyped.head_step.
 destruct (trans t) eqn:et; destruct (trans u) eqn:eu; try discriminate lambda; try discriminate mismatch.
 all: try exact (ho.(case_default) i _ _ et eu eq_refl).
 all: try exact (sorts_complete i _ _ et eu).
 all: exact (prods_complete i _ _ _ _ _ _ et eu).
Qed.
End Heads.
