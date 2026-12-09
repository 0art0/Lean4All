(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory.
Require MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedGenericExpansion.
Require MetaRocq.SetModel.Nested.NestedGenericMaterialReduction.
Require MetaRocq.SetModel.Nested.ModelNestedConstructorObservation.

(* ---- run 212: merged from ModelNestedExpandedGuards.v ---- *)
Module ModelNestedExpandedGuards.
(** Result constraints computed from finite source expansion certificates.
    No field membership is consulted by these constraints; positivity itself
    proves that they do not vary with the recursive interpretation. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedPositivityExpansion MetaRocq.SetModel.Nested.NestedGenericExpansion MetaRocq.SetModel.Nested.NestedGenericMaterialReduction MetaRocq.SetModel.Nested.ModelNestedConstructorObservation.
Set Default Goal Selector "!".
Fixpoint expanded_result_absent owner c :=
 match c with
 | nec_result args => forallb (no_ind_occ owner) args
 | nec_field _ _ _ _ rest => expanded_result_absent owner rest
 end.
Lemma generic_expansion_result_absent {cf : checker_flags} {gc : GuardChecker}
 abstracts Σ owner md heads Γ marker u t c :
 generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c ->
 expanded_result_absent owner c.
Proof.
 intro checked. induction checked; cbn; try assumption.
 apply All_forallb. eapply All_impl; [eassumption|].
 intros argument absent. exact (proj2 (andb_prop _ _ absent)).
Qed.
Module ModelNestedExpandedGuards (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedConstructorObservation.ModelNestedConstructorObservation Z C.
Import L.
Fixpoint expanded_result_guard (g : genv) v E c (values result : list ZFSet) : SProp :=
 match c with
 | nec_result args => values ≡ [] ∧ map (interp g v E) args ≡ result
 | nec_field _ _ _ _ rest => match values with
   | [] => FalseS | x :: xs => expanded_result_guard g v (scons x E) rest xs result end
 end.
Fixpoint expanded_constructor_fields (g : genv) v E owner ui c (values : list ZFSet) : SProp :=
 match c with
 | nec_result _ => values ≡ []
 | nec_field _ _ _ field rest => match values with
   | [] => FalseS | x :: xs => x ∈ interp g v E (material_field_term owner ui field) ∧
     expanded_constructor_fields g v (scons x E) owner ui rest xs end
 end.
Lemma expanded_observation_factorization g v owner ui marker u c E values result :
 nested_constructor_observation g v E (material_constructor_term owner ui marker u c) values result ↔
 expanded_constructor_fields g v E owner ui c values ∧ expanded_result_guard g v E c values result.
Proof.
 induction c in E,values |- *; cbn.
 - split; [intros [empty indices]; split; [exact empty|split; assumption]|
     intros [empty [_ indices]]; split; assumption].
 - destruct values as [|x xs]; cbn; [split; [intro bad; destruct bad|intros [bad _]; destruct bad]|].
   split.
   + intros [field rest]. destruct (fstS (IHc _ _) rest) as [fields guard]. split; [split; assumption|exact guard].
   + intros [[field fields] guard]. split; [exact field|]. apply (sndS (IHc _ _)). split; assumption.
Qed.
Lemma expanded_result_guard_agree g g' v owner c :
 (forall name u w, g.(g_const) name u w ≡ g'.(g_const) name u w) ->
 genv_agree (fun name => negb (owner == name)) g g' ->
 expanded_result_absent owner c ->
 forall E values result, expanded_result_guard g v E c values result ↔ expanded_result_guard g' v E c values result.
Proof.
 intros constants agreement absent. induction c in absent |- *; intros E values result; cbn in *.
 - assert (same : map (interp g v E) args ≡ map (interp g' v E) args).
   { apply map_eqS. apply forallb_All in absent. eapply All_impl; [exact absent|].
     intros a free. constructor. exact (interp_genv_noocc g g' v a E owner constants agreement free). }
   split; intros [empty indices]; split; [exact empty| |exact empty|].
   + exact (trans (sym same) indices).
   + exact (trans same indices).
 - destruct values; cbn; [split; exact (fun bad => bad)|]. apply IHc, absent.
Qed.
Theorem generic_expanded_result_guard_independent {cf : checker_flags} {gc : GuardChecker}
 abstracts Σ owner md heads Γ marker u t c
 (checked : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c)
 g g' v E values result :
 (forall name instance w, g.(g_const) name instance w ≡ g'.(g_const) name instance w) ->
 genv_agree (fun name => negb (owner == name)) g g' ->
 expanded_result_guard g v E c values result ↔ expanded_result_guard g' v E c values result.
Proof.
 intros constants agreement. apply (expanded_result_guard_agree g g' v owner c constants agreement).
 exact (generic_expansion_result_absent _ _ _ _ _ _ _ _ _ _ checked).
Qed.
End ModelNestedExpandedGuards.
End ModelNestedExpandedGuards.

(* ---- run 212: host file ModelNestedExpandedSource.v ---- *)
(** Typed source observations survive finite constructor materialization,
    including nested fields, dependent fields and certified reductions. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityReduction PCUICGuardSpecification PCUICAnnotatedSpine PCUICTelescopeWf.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalSound.
From MetaRocq.PCUIC Require Import PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedCumulTyping.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityTransport PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedGenericExpansion
 NestedGenericMaterialReduction.
Import ModelNestedExpandedSource.ModelNestedExpandedGuards.
Module ModelNestedExpandedSource (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedExpandedGuards.ModelNestedExpandedGuards Z C.
Import L.
Set Default Goal Selector "!".
Section Typed.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) {hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ} (g : genv)
 (hconv : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 (owner : kername) (md : mutual_inductive_body)
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body -> one_inductive_body -> constructor_body -> nat -> term -> Type).
(** Material reduction is a typed conversion: binder steps by the safechecker
    theorem, lifts by [conv_Up] and [conv_UpA]. *)
Theorem material_reduction_comparison Γ t u (reduced : material_reduction Σ Γ t u) :
 forall T, Σ ⨾ Γ ⊢ t : T -> Σ ⨾ Γ ⊢ t ≡ u : T.
Proof.
 induction reduced; intros X typed.
 - exact (nested_binder_reduction_comparison (gcc:=gcc) (pst:=@comparison_positivity_stable _ _ gcc) wfΣ hInj hHeads hNorm _ _ _ n _ typed).
 - destruct (inversion_tUp typed) as [hA [hs' hl]].
   pose proof (IHreduced _ hA) as inner.
   assert (hs : wf_sort Σ s) by exact (typing_wf_sort wfΣ hA).
   assert (comparison : convSpec0 typing Σ Γ  (tUp s s' A) (tUp s s' A') (tSort s')).
   { eapply conv_Up; [exact hs|exact hs'|exact hs|exact hs'|apply eq_sort_refl|apply eq_sort_refl|exact hl|exact hl|exact inner]. }
   exact (conversion_retype wfΣ comparison typed).
 - (* the stored arity is compared by reflexivity (TO_REVIEW note 108) *)
   destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
     as (na0 & sA0 & sB0 & A0 & B0 & s0 & sT0 & sU0 & eT & f_typed & T_typed & concl & wf_target & order & up_typed).
   subst T.
   pose proof (IHreduced _ f_typed) as inner.
   assert (comparison : convSpec0 typing Σ Γ (tUpA (tProd na0 sA0 sB0 A0 B0) s' f)
      (tUpA (tProd na0 sA0 sB0 A0 B0) s' f') (arity_up (tProd na0 sA0 sB0 A0 B0) s')).
   { eapply conv_UpA.
     - eapply type_UpA; try eassumption; exact (PCUICTyping.typing_tUpA_relevant typed).
     - eapply type_UpA; try eassumption; try exact (PCUICTyping.typing_tUpA_relevant typed). exact (conv_typing wfΣ _ _ _ _ inner).2.
     - apply conv_Refl. exact T_typed.
     - apply eq_sort_refl.
     - exact inner. }
   exact (conversion_retype wfΣ comparison typed).
 - pose proof (annotated_prod_decl typed) as domain.
   pose proof (inversion_Prod_codom typed) as body.
   pose proof (IHreduced1 _ (unlift_TypUniv domain)) as domain_conversion.
   pose proof (IHreduced2 _ body) as body_conversion.
   assert (comparison : convSpec0 typing Σ Γ  (tProd na sa sb A B) (tProd na sa sb A' B')
      (tSort (Sort.sort_of_product sa sb))).
   { eapply conv_Prod; [reflexivity|apply eq_sort_refl| |apply eq_sort_refl| |exact domain|exact domain_conversion|exact body_conversion].
     - exact (typing_wf_sort wfΣ (unlift_TypUniv domain)).
     - exact (typing_wf_sort wfΣ body). }
   exact (conversion_retype wfΣ comparison typed).
 - pose proof (IHreduced1 _ typed) as first.
   pose proof ((conv_typing wfΣ _  _ _ _ first).2) as typed_next.
   eapply conv_Trans; [exact (typing_closed_context typed)|exact first|now apply IHreduced2].
Qed.
Lemma expanded_source_observation heads Γ marker u source expanded
 (checked : generic_container_expansion_using abstracts Σ owner md heads Γ marker u source expanded) :
 nested_constructor_telescope marker source ->
 forall A, Σ ⨾ Γ ⊢ source : A -> forall v E values result,
 satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 nested_constructor_observation g v E source values result ↔
 nested_constructor_observation g v E
   (material_constructor_term owner (abstract_ind_instance md) marker u expanded) values result.
Proof.
 induction checked as [heads Γ marker u args absent|
   heads Γ marker u na sa sb domain body field rest field_checked rest_checked IH|
   heads Γ marker u na s b A B T selected checked IH|
   heads Γ marker u source reduct selected reduced checked IH]; intros shape ty typed v E values result hv hE.
 - split; exact (fun ready => ready).
 - pose proof (unlift_TypUniv (annotated_prod_decl typed)) as domain_typed.
   pose proof (inversion_Prod_codom typed) as body_typed.
   assert (body_shape : nested_constructor_telescope marker body) by (inversion shape; assumption).
   have compared := material_reduction_comparison _ _ _
     (material_field_reduction Σ owner md abstracts _ _ _ _ field_checked) _ domain_typed.
   destruct (hconv _ _ _ _ compared) as [sound].
   have same := sndS (sound v E hv hE).
   destruct values as [|x xs]; cbn; [split; exact (fun bad => bad)|].
   split; intros [hx tail].
   + assert (extended : sat_ctx g v (scons x E) (vass na sa domain :: Γ)).
     { cbn. split; [exact hE|split; [exact hx|exact ttS]]. }
     split; [exact (transpS (fun A => x ∈ A) same hx)|].
     exact (fstS (IH body_shape _ body_typed v (scons x E) xs result hv extended) tail).
   + have original : x ∈ interp g v E domain := transpS (fun A => x ∈ A) (sym same) hx.
     assert (extended : sat_ctx g v (scons x E) (vass na sa domain :: Γ)).
     { cbn. split; [exact hE|split; [exact original|exact ttS]]. }
     split; [exact original|].
     exact (sndS (IH body_shape _ body_typed v (scons x E) xs result hv extended) tail).
 - assert (reduced : positivity_reduction Σ Γ (tLetIn na s b A B T) (subst [b] 0 B)).
   { eapply pos_red_step; [apply pos_zeta|constructor]. }
   have next_shape := nested_constructor_telescope_reduction Σ Γ marker _ _ reduced shape.
   have next_typed := nested_binder_reduction_typing (gcc:=gcc) (pst:=@comparison_positivity_stable _ _ gcc) wfΣ hInj hHeads hNorm _ _ _ _ (nbr_head _ _ _ _ reduced) typed.
   have first := nested_observation_reduction Σ Γ marker _ _ reduced shape g v E values result.
   have rest := IH next_shape _ next_typed v E values result hv hE.
   split; intro ready; [exact (fstS rest (fstS first ready))|exact (sndS first (sndS rest ready))].
 - have next_shape := nested_constructor_telescope_reduction Σ Γ marker _ _ reduced shape.
   have next_typed := nested_binder_reduction_typing (gcc:=gcc) (pst:=@comparison_positivity_stable _ _ gcc) wfΣ hInj hHeads hNorm _ _ _ _ (nbr_head _ _ _ _ reduced) typed.
   have first := nested_observation_reduction Σ Γ marker _ _ reduced shape g v E values result.
   have rest := IH next_shape _ next_typed v E values result hv hE.
   split; intro ready; [exact (fstS rest (fstS first ready))|exact (sndS first (sndS rest ready))].
Qed.
Theorem expanded_source_guard_factorization heads Γ marker u source expanded
 (checked : generic_container_expansion_using abstracts Σ owner md heads Γ marker u source expanded)
 A (shape : nested_constructor_telescope marker source) (typed : Σ ⨾ Γ ⊢ source : A)
 v E values result (hv : satisfies v (global_ext_constraints Σ)) (hE : sat_ctx g v E Γ) :
 nested_constructor_observation g v E source values result ↔
 expanded_constructor_fields g v E owner (abstract_ind_instance md) expanded values ∧
 expanded_result_guard g v E expanded values result.
Proof.
 have first := expanded_source_observation _ _ _ _ _ _ checked shape _ typed v E values result hv hE.
 have second := expanded_observation_factorization g v owner (abstract_ind_instance md) marker u expanded E values result.
 split; intro ready; [exact (fstS second (fstS first ready))|exact (sndS first (sndS second ready))].
Qed.
(** An actual constructor of any mutual member, using the original telescope
    and result indices. Parameter assignments stay in their source context. *)
Theorem expanded_constructor_fits heads body k cd i expanded
 (found : nth_error body.(ind_ctors) k = Some cd)
 (checked : generic_container_expansion_using abstracts Σ owner md heads md.(ind_params)
   (mkInd owner i) (abstract_ind_instance md)
   (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl owner md i cd)) expanded)
 A (typed : Σ ⨾ md.(ind_params) ⊢
   it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl owner md i cd) : A)
 v pv values indices (count : #|pv| = context_assumptions md.(ind_params))
 (hv : satisfies v (global_ext_constraints Σ))
 (hE : sat_ctx g v (penv g v md pv) md.(ind_params)) :
 ctor_fits g v md body pv indices k values ↔
 expanded_constructor_fields g v (penv g v md pv) owner (abstract_ind_instance md) expanded values ∧
 expanded_result_guard g v (penv g v md pv) expanded values (pv ++ indices).
Proof.
 have first := nested_observation_source_fits g v md body k cd owner i pv values indices found count.
 assert (shape : nested_constructor_telescope (mkInd owner i)
   (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl owner md i cd))).
 { apply nested_constructor_telescope_products. constructor. }
 have second := expanded_source_guard_factorization _ _ _ _ _ _ checked A shape typed
   v (penv g v md pv) values (pv ++ indices) hv hE.
 split; intro ready; [exact (fstS second (sndS first ready))|exact (fstS first (sndS second ready))].
Qed.
(** This equation uses the original constructor values, not an isomorphic
    replacement encoding. It applies to every constructor in the metadata. *)
Definition expanded_family_values body v pv indices expansions x : SProp :=
 exS nat (fun k => exS (list ZFSet) (fun values =>
   x ≡ ctor_val body k values ∧
   match nth_error expansions k with
   | Some expanded =>
     expanded_constructor_fields g v (penv g v md pv) owner (abstract_ind_instance md) expanded values ∧
     expanded_result_guard g v (penv g v md pv) expanded values (pv ++ indices)
   | None => FalseS
   end)).
Theorem expanded_family_source_values heads body i expansions
 (checked : All2 (fun cd expanded =>
   generic_container_expansion_using abstracts Σ owner md heads md.(ind_params)
     (mkInd owner i) (abstract_ind_instance md)
     (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl owner md i cd)) expanded ×
   (∑ A, Σ ⨾ md.(ind_params) ⊢
     it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort) (cstr_concl owner md i cd) : A))
   body.(ind_ctors) expansions)
 v pv indices x (npars : md.(ind_npars) = context_assumptions md.(ind_params))
 (count : #|pv| = md.(ind_npars))
 (hv : satisfies v (global_ext_constraints Σ))
 (hE : sat_ctx g v (penv g v md pv) md.(ind_params)) :
 is_ctor_val g v md body pv indices x ↔ expanded_family_values body v pv indices expansions x.
Proof.
 assert (parameters : #|pv| = context_assumptions md.(ind_params)) by congruence.
 split; intros [k [values [value fits]]].
 - unfold ctor_fits in fits.
   destruct (nth_error body.(ind_ctors) k) as [cd|] eqn:found; [|destruct fits].
   destruct (All2_nth_error_Some k cd checked found) as [expanded [lookup [expansion [A typed]]]].
   exists k,values. split; [exact value|]. rw lookup.
   apply (fstS (expanded_constructor_fits _ _ _ _ _ _ found expansion A typed v pv values indices parameters hv hE)).
   unfold ctor_fits. rw found. exact fits.
 - destruct (nth_error expansions k) as [expanded|] eqn:lookup; [|destruct fits].
   destruct (All2_nth_error_Some_r k expanded checked lookup) as [cd [found [expansion [A typed]]]].
   exists k,values. split; [exact value|].
   exact (sndS (expanded_constructor_fits _ _ _ _ _ _ found expansion A typed v pv values indices parameters hv hE) fits).
Qed.
End Typed.
End ModelNestedExpandedSource.
