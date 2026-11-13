(* Distributed under the terms of the MIT license. *)
(** Types of the actual opaque recursive-bound maps in bounded Nat workers.
    This only checks proposition codes and application typing. It asserts no
    numerical fact from the existence of a Source proof. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic
 PCUICNatPredicates PCUICNatContinuations PCUICNatChoice PCUICNatLiteralShape
 PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICWeakeningTyp PCUICLiftSubst
 PCUICTelescopeType PCUICNatWorkerSignature PCUICAnnotatedSpine PCUICContextSubst
 PCUICCtxInst PCUICSubslet PCUICSubstCongr PCUICClosedTyp PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICInstConv.

Definition arithmetic_worker_recursive_order key order :=
 arithmetic_predicate_call key order (tRel 2) (tRel 3).
Definition arithmetic_worker_recursive_bound key bound :=
 arithmetic_predicate_call key bound (tRel 4) (literal_nat_next key (tRel 2)).
Definition arithmetic_worker_bound_context key bound order zero : context :=
 [vass arithmetic_proof_binder sSProp (arithmetic_worker_recursive_bound key bound);
  vass arithmetic_proof_binder sSProp (arithmetic_worker_recursive_order key order);
  vass arithmetic_proof_binder sSProp
    (arithmetic_predicate_call key bound zero (tRel 1));
  vass arithmetic_binder Sort.type1 (literal_nat_type key);
  vass arithmetic_binder Sort.type1 (literal_nat_type key);
  vass arithmetic_binder Sort.type1 (literal_nat_type key)].
Definition arithmetic_worker_bound_result key bound subtract :=
 arithmetic_predicate_call key bound
  (arithmetic_call key subtract (tRel 5) (tRel 4)) (tRel 3).
Definition arithmetic_worker_bound_signature key bound order subtract zero :=
 it_mkProd_or_LetIn (arithmetic_worker_bound_context key bound order zero)
  sSProp (arithmetic_worker_bound_result key bound subtract).

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (sprop_valid : wf_sort Σ sSProp)
 (bound order subtract zero : term)
 (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key))
 (order_typed : typing Σ [] order (arithmetic_predicate_binary_type key))
 (subtract_typed : typing Σ [] subtract (arithmetic_binary_type key))
 (zero_typed : typing Σ [] zero (literal_nat_type key)).

Lemma arithmetic_worker_bound_context_wf :
 wf_local Σ (arithmetic_worker_bound_context key bound order zero).
Proof.
 pose proof (arithmetic_context view found [] localenv_nil) as x_context.
 pose proof (arithmetic_context view found _ x_context) as y_context.
 pose proof (arithmetic_context view found _ y_context) as fuel_context.
 pose proof (arithmetic_worker_nat_variable _ 1 fuel_context eq_refl) as y.
 assert (positive : typing Σ (skipn 3 (arithmetic_worker_bound_context key bound order zero)) (arithmetic_predicate_call key bound zero (tRel 1)) (tSort sSProp)).
 { eapply (arithmetic_predicate_call_typing view found sprop_valid);[exact fuel_context| | |exact y].
   - exact (arithmetic_predicate_closed_function wfΣ _ _ bound_typed fuel_context).
   - exact (weaken_ctx (wfΣ := wfΣ) _ fuel_context zero_typed). }
 pose proof (arithmetic_proof_context _ _ positive) as hy_context.
 pose proof (arithmetic_worker_nat_variable _ 2 hy_context eq_refl) as y'.
 pose proof (arithmetic_worker_nat_variable _ 3 hy_context eq_refl) as x'.
 assert (ordered : typing Σ (skipn 2 (arithmetic_worker_bound_context key bound order zero)) (arithmetic_worker_recursive_order key order) (tSort sSProp)).
 { unfold arithmetic_worker_recursive_order.
   eapply (arithmetic_predicate_call_typing view found sprop_valid);[exact hy_context| |exact y'|exact x'].
   exact (arithmetic_predicate_closed_function wfΣ _ _ order_typed hy_context). }
 pose proof (arithmetic_proof_context _ _ ordered) as hle_context.
 pose proof (arithmetic_worker_nat_variable _ 4 hle_context eq_refl) as x''.
 pose proof (arithmetic_worker_nat_variable _ 2 hle_context eq_refl) as fuel.
 pose proof (literal_rule_next_typing wfΣ _ key md view (tRel 2) hle_context found fuel) as successor.
 assert (bounded : typing Σ (skipn 1 (arithmetic_worker_bound_context key bound order zero)) (arithmetic_worker_recursive_bound key bound) (tSort sSProp)).
 { unfold arithmetic_worker_recursive_bound.
   eapply (arithmetic_predicate_call_typing view found sprop_valid);[exact hle_context| |exact x''|exact successor].
   exact (arithmetic_predicate_closed_function wfΣ _ _ bound_typed hle_context). }
 exact (arithmetic_proof_context _ _ bounded).
Qed.

Lemma arithmetic_worker_bound_result_sorted :
 typing Σ (arithmetic_worker_bound_context key bound order zero)
  (arithmetic_worker_bound_result key bound subtract) (tSort sSProp).
Proof.
 pose proof arithmetic_worker_bound_context_wf as local.
 pose proof (arithmetic_worker_nat_variable _ 5 local eq_refl) as x.
 pose proof (arithmetic_worker_nat_variable _ 4 local eq_refl) as y.
 pose proof (arithmetic_worker_nat_variable _ 3 local eq_refl) as fuel.
 pose proof (arithmetic_closed_function wfΣ _ _ subtract_typed local) as difference_function.
 pose proof (arithmetic_call_typing view found _ _ _ _ difference_function x y) as difference.
 unfold arithmetic_worker_bound_result.
 eapply (arithmetic_predicate_call_typing view found sprop_valid);[exact local| |exact difference|exact fuel].
 exact (arithmetic_predicate_closed_function wfΣ _ _ bound_typed local).
Qed.

Lemma arithmetic_worker_bound_signature_sorted :
 typing Σ [] (arithmetic_worker_bound_signature key bound order subtract zero) (tSort sSProp).
Proof.
 pose proof arithmetic_worker_bound_context_wf as local.
 pose proof (type_it_mkProd_or_LetIn wfΣ
  (arithmetic_worker_bound_context key bound order zero) []
  (arithmetic_worker_bound_result key bound subtract) sSProp local
  arithmetic_worker_bound_result_sorted) as sorted.
 change (typing Σ [] (arithmetic_worker_bound_signature key bound order subtract zero)
  (tSort (it_sort_of_prod (arithmetic_worker_bound_context key bound order zero) sSProp))) in sorted.
 assert (sorts : it_sort_of_prod (arithmetic_worker_bound_context key bound order zero) sSProp = sSProp).
 { unfold arithmetic_worker_bound_context;rewrite !it_sort_of_prod_cons.
   reflexivity. }
 now rewrite sorts in sorted.
Qed.
(** A typed map can be applied to independently checked arguments. The
    resulting proposition is obtained by genuine dependent substitution. *)
Definition arithmetic_worker_bound_apply mapper arguments :=
 mkApps mapper (app_spine (arithmetic_worker_bound_context key bound order zero)
  sSProp (arithmetic_worker_bound_result key bound subtract) arguments).

Lemma arithmetic_worker_bound_application Γ mapper arguments :
 wf_local Σ Γ ->
 typing Σ [] mapper (arithmetic_worker_bound_signature key bound order subtract zero) ->
 subslet Σ Γ (List.rev arguments) (arithmetic_worker_bound_context key bound order zero) ->
 ∑ sigma, make_context_subst (List.rev (arithmetic_worker_bound_context key bound order zero))
   arguments [] = Some sigma ×
 typing Σ Γ (arithmetic_worker_bound_apply mapper arguments)
  (subst0 sigma (arithmetic_worker_bound_result key bound subtract)).
Proof.
 intros local typed supplied.
 pose proof arithmetic_worker_bound_context_wf as source.
 pose proof (wf_local_weaken (wfΣ := wfΣ) local source) as extended.
 assert (walk : ctx_inst (typing Σ) Γ arguments
  (List.rev (arithmetic_worker_bound_context key bound order zero))).
 { eapply (ctx_inst_of_smash (wfΣ := wfΣ));[exact extended| |exact supplied].
   pose proof (subslet_length supplied) as count.
   rewrite List.length_rev in count.
   change (List.length arguments = 6) in count.
   change (List.length arguments = 6). exact count. }
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local typed) as function.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local arithmetic_worker_bound_signature_sorted) as sorted.
 pose proof (type_app_spine_tel (wfΣ := wfΣ) Γ
  (List.rev (arithmetic_worker_bound_context key bound order zero)) sSProp
  (arithmetic_worker_bound_result key bound subtract) [] arguments mapper (tSort sSProp)) as application.
 rewrite subst_telescope_empty List.rev_involutive subst_empty in application.
 exact (application walk function sorted).
Qed.
(** Independent argument typing, rather than the existence of a proposition
    witness, supplies the dependent call walk. No numerical bound is inferred. *)
Lemma arithmetic_worker_bound_arguments Γ x y fuel hy hle hf :
 wf_local Σ Γ ->
 typing Σ Γ x (literal_nat_type key) ->
 typing Σ Γ y (literal_nat_type key) ->
 typing Σ Γ fuel (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero y) ->
 typing Σ Γ hle (arithmetic_predicate_call key order y x) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound x (literal_nat_next key fuel)) ->
 subslet Σ Γ [hf;hle;hy;fuel;y;x] (arithmetic_worker_bound_context key bound order zero).
Proof.
 intros local tx ty tf thy thle thf.
 assert (one : subslet Σ Γ [x] (List.skipn 5 (arithmetic_worker_bound_context key bound order zero))).
 { constructor;[constructor|exact tx]. }
 assert (two : subslet Σ Γ [y;x] (List.skipn 4 (arithmetic_worker_bound_context key bound order zero))).
 { constructor;[exact one|exact ty]. }
 assert (three : subslet Σ Γ [fuel;y;x] (List.skipn 3 (arithmetic_worker_bound_context key bound order zero))).
 { constructor;[exact two|exact tf]. }
 assert (four : subslet Σ Γ [hy;fuel;y;x] (List.skipn 2 (arithmetic_worker_bound_context key bound order zero))).
 { constructor;[exact three|].
   change (typing Σ Γ hy (subst0 [fuel;y;x] (arithmetic_predicate_call key bound zero (tRel 1)))).
   rewrite (arithmetic_worker_predicate_substitution wfΣ bound bound_typed).
   assert (same : subst0 [fuel;y;x] zero = zero)
    by (rewrite subst0_inst;apply inst_closed0;exact (subject_closed zero_typed)).
   rewrite same. change (typing Σ Γ hy (arithmetic_predicate_call key bound zero (lift0 0 y))).
   now rewrite lift0_p. }
 assert (five : subslet Σ Γ [hle;hy;fuel;y;x] (List.skipn 1 (arithmetic_worker_bound_context key bound order zero))).
 { constructor;[exact four|].
   change (typing Σ Γ hle (subst0 [hy;fuel;y;x] (arithmetic_predicate_call key order (tRel 2) (tRel 3)))).
   rewrite (arithmetic_worker_predicate_substitution wfΣ order order_typed).
   change (typing Σ Γ hle (arithmetic_predicate_call key order (lift0 0 y) (lift0 0 x))).
   now rewrite !lift0_p. }
 constructor;[exact five|].
 change (typing Σ Γ hf (subst0 [hle;hy;fuel;y;x]
  (arithmetic_predicate_call key bound (tRel 4) (literal_nat_next key (tRel 2))))).
 rewrite (arithmetic_worker_predicate_substitution wfΣ bound bound_typed).
 change (typing Σ Γ hf (arithmetic_predicate_call key bound (lift0 0 x)
  (literal_nat_next key (lift0 0 fuel)))).
 now rewrite !lift0_p.
Qed.

Lemma arithmetic_worker_bound_point Γ mapper x y fuel hy hle hf :
 wf_local Σ Γ ->
 typing Σ [] mapper (arithmetic_worker_bound_signature key bound order subtract zero) ->
 subslet Σ Γ [hf;hle;hy;fuel;y;x] (arithmetic_worker_bound_context key bound order zero) ->
 typing Σ Γ (arithmetic_worker_bound_apply mapper [x;y;fuel;hy;hle;hf])
  (arithmetic_predicate_call key bound (arithmetic_call key subtract x y) fuel).
Proof.
 intros local typed supplied.
 destruct (arithmetic_worker_bound_application Γ mapper [x;y;fuel;hy;hle;hf]
  local typed supplied) as [sigma [calculated applied]].
 change (Some [hf;hle;hy;fuel;y;x] = Some sigma) in calculated.
 injection calculated as <-.
 assert (bound_same : subst0 [hf;hle;hy;fuel;y;x] bound = bound).
 { rewrite subst0_inst. apply inst_closed0. exact (subject_closed bound_typed). }
 assert (subtract_same : subst0 [hf;hle;hy;fuel;y;x] subtract = subtract).
 { rewrite subst0_inst. apply inst_closed0. exact (subject_closed subtract_typed). }
 cbn [arithmetic_worker_bound_result arithmetic_predicate_call arithmetic_call
  arithmetic_apply arithmetic_unary_type arithmetic_predicate_unary_type
  literal_nat_type subst0 subst List.map] in applied.
 rw bound_same subtract_same in applied.
 change (typing Σ Γ (arithmetic_worker_bound_apply mapper [x;y;fuel;hy;hle;hf])
  (arithmetic_predicate_call key bound (arithmetic_call key subtract
   (lift0 0 x) (lift0 0 y)) (lift0 0 fuel))) in applied.
 rw !lift0_p in applied.
 exact applied.
Qed.
(** The actual checked bound map supplies a typed opaque argument for the
    recursive worker. No truth is extracted from that argument. *)
Lemma arithmetic_worker_recursive_proof Γ mapper x y fuel hy hle hf :
 wf_local Σ Γ ->
 typing Σ [] mapper (arithmetic_worker_bound_signature key bound order subtract zero) ->
 typing Σ Γ x (literal_nat_type key) -> typing Σ Γ y (literal_nat_type key) ->
 typing Σ Γ fuel (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero y) ->
 typing Σ Γ hle (arithmetic_predicate_call key order y x) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound x (literal_nat_next key fuel)) ->
 typing Σ Γ (arithmetic_worker_bound_apply mapper [x;y;fuel;hy;hle;hf])
  (arithmetic_predicate_call key bound (arithmetic_call key subtract x y) fuel).
Proof.
 intros local typed tx ty tf thy thle thf.
 apply arithmetic_worker_bound_point;[exact local|exact typed|].
 apply arithmetic_worker_bound_arguments;assumption.
Qed.

Definition arithmetic_worker_recursive_call worker mapper x y fuel hy hle hf :=
 arithmetic_worker_application (key := key) bound zero worker
  [y;hy;fuel;arithmetic_call key subtract x y;
   arithmetic_worker_bound_apply mapper [x;y;fuel;hy;hle;hf]].

Lemma arithmetic_worker_recursive_call_typing Γ worker mapper x y fuel hy hle hf :
 wf_local Σ Γ ->
 typing Σ [] worker (arithmetic_worker_signature key bound zero) ->
 typing Σ [] mapper (arithmetic_worker_bound_signature key bound order subtract zero) ->
 typing Σ Γ x (literal_nat_type key) -> typing Σ Γ y (literal_nat_type key) ->
 typing Σ Γ fuel (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero y) ->
 typing Σ Γ hle (arithmetic_predicate_call key order y x) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound x (literal_nat_next key fuel)) ->
 typing Σ Γ (arithmetic_worker_recursive_call worker mapper x y fuel hy hle hf)
  (literal_nat_type key).
Proof.
 intros local worker_typed mapper_typed tx ty tf thy thle thf.
 pose proof (arithmetic_closed_function wfΣ Γ subtract subtract_typed local) as subtract_here.
 pose proof (arithmetic_call_typing view found Γ subtract x y subtract_here tx ty) as difference.
 pose proof (arithmetic_worker_recursive_proof Γ mapper x y fuel hy hle hf
  local mapper_typed tx ty tf thy thle thf) as bounded.
 unfold arithmetic_worker_recursive_call.
 eapply (arithmetic_worker_substituted_application wfΣ view found sprop_valid
  bound zero bound_typed zero_typed);[exact local|exact worker_typed|].
 cbn [List.rev].
 apply (arithmetic_worker_arguments wfΣ bound zero bound_typed zero_typed);
  assumption.
Qed.

(** A checked subtraction result changes the recursive dividend and its
    proposition code while retaining the very same opaque bound proof. *)
Lemma arithmetic_worker_recursive_arguments Γ mapper x y fuel hy hle hf result :
 wf_local Σ Γ ->
 typing Σ [] mapper (arithmetic_worker_bound_signature key bound order subtract zero) ->
 typing Σ Γ x (literal_nat_type key) -> typing Σ Γ y (literal_nat_type key) ->
 typing Σ Γ fuel (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero y) ->
 typing Σ Γ hle (arithmetic_predicate_call key order y x) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound x (literal_nat_next key fuel)) ->
 convSpec0 typing Σ Γ (arithmetic_call key subtract x y) result (literal_nat_type key) ->
 let proof := arithmetic_worker_bound_apply mapper [x;y;fuel;hy;hle;hf] in
 typing Σ Γ proof (arithmetic_predicate_call key bound result fuel) ×
 conv_subslet (Σ := Σ) Γ
  [proof;arithmetic_call key subtract x y;fuel;hy;y] [proof;result;fuel;hy;y]
  (arithmetic_worker_signature_context key bound zero).
Proof.
 intros local mapper_typed tx ty tf thy thle thf converted;cbn zeta.
 pose proof (arithmetic_worker_recursive_proof Γ mapper x y fuel hy hle hf
  local mapper_typed tx ty tf thy thle thf) as bounded.
 pose proof (arithmetic_worker_input_conversion wfΣ view found sprop_valid bound zero bound_typed zero_typed
  Γ y hy fuel (arithmetic_call key subtract x y) result
  (arithmetic_worker_bound_apply mapper [x;y;fuel;hy;hle;hf])
  local ty thy tf converted bounded) as related.
 split;[|exact related].
 pose proof (subslet_ass_inv (conv_subslet_right related)).2 as right.
 change (typing Σ Γ (arithmetic_worker_bound_apply mapper [x;y;fuel;hy;hle;hf])
  (subst0 [result;fuel;hy;y] (arithmetic_predicate_call key bound (tRel 0) (tRel 1)))) in right.
 rewrite (arithmetic_worker_predicate_substitution wfΣ bound bound_typed) in right.
 change (typing Σ Γ (arithmetic_worker_bound_apply mapper [x;y;fuel;hy;hle;hf])
  (arithmetic_predicate_call key bound (lift0 0 result) (lift0 0 fuel))) in right.
 now rewrite !lift0_p in right.
Qed.

(** The positive data handler retains both surrounding proof arguments under
    its binder; only its newly bound order proof is passed to the mapper. *)
Definition arithmetic_worker_positive_handler worker mapper a b fuel hy hf :=
 let x := tNat (mkInd key 0) a in let y := tNat (mkInd key 0) b in
 let f := tNat (mkInd key 0) fuel in
 tLambda arithmetic_proof_binder sSProp Sort.type1
  (arithmetic_predicate_call key order y x) (literal_nat_type key)
  (literal_nat_next key (arithmetic_worker_recursive_call worker mapper x y f
    (lift0 1 hy) (tRel 0) (lift0 1 hf))).

Lemma arithmetic_worker_closed_proof_weaken Γ P A proof :
 typing Σ Γ P (tSort sSProp) -> typing Σ [] A (tSort sSProp) ->
 typing Σ Γ proof A ->
 typing Σ (Γ ,, vass arithmetic_proof_binder sSProp P) (lift0 1 proof) A.
Proof.
 intros source sorted typed.
 pose proof (arithmetic_proof_context Γ P source) as local.
 pose proof (weakening (gcc := gcc) Σ Γ [vass arithmetic_proof_binder sSProp P]
  proof A wfΣ local typed) as weakened.
 now rewrite (lift_closed 1 0 A (subject_closed sorted)) in weakened.
Qed.

Lemma arithmetic_worker_positive_handler_typing Γ worker mapper a b fuel hy hf :
 wf_local Σ Γ ->
 typing Σ [] worker (arithmetic_worker_signature key bound zero) ->
 typing Σ [] mapper (arithmetic_worker_bound_signature key bound order subtract zero) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero (tNat (mkInd key 0) b)) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound (tNat (mkInd key 0) a)
   (literal_nat_next key (tNat (mkInd key 0) fuel))) ->
 typing Σ Γ (arithmetic_worker_positive_handler worker mapper a b fuel hy hf)
  (arithmetic_continuation_type key (arithmetic_predicate_call key order
    (tNat (mkInd key 0) b) (tNat (mkInd key 0) a))).
Proof.
 intros local worker_typed mapper_typed thy thf.
 set (x := tNat (mkInd key 0) a).
 set (y := tNat (mkInd key 0) b).
 set (f := tNat (mkInd key 0) fuel).
 assert (tx : typing Σ [] x (literal_nat_type key)) by exact (type_Nat Σ [] key a md view localenv_nil found).
 assert (ty : typing Σ [] y (literal_nat_type key)) by exact (type_Nat Σ [] key b md view localenv_nil found).
 assert (tf : typing Σ [] f (literal_nat_type key)) by exact (type_Nat Σ [] key fuel md view localenv_nil found).
 pose proof (literal_rule_next_typing wfΣ [] key md view f localenv_nil found tf) as next_typed.
 pose proof (arithmetic_predicate_call_typing view found sprop_valid [] order y x
   localenv_nil order_typed ty tx) as source0.
 pose proof (arithmetic_predicate_call_typing view found sprop_valid [] bound zero y
   localenv_nil bound_typed zero_typed ty) as hy_sorted.
 pose proof (arithmetic_predicate_call_typing view found sprop_valid [] bound x (literal_nat_next key f)
   localenv_nil bound_typed tx next_typed) as hf_sorted.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local source0) as source.
 pose proof (arithmetic_proof_context Γ _ source) as extended.
 pose proof (arithmetic_worker_closed_proof_weaken Γ _ _ hy source hy_sorted thy) as hy_here.
 pose proof (arithmetic_worker_closed_proof_weaken Γ _ _ hf source hf_sorted thf) as hf_here.
 assert (hle : typing Σ (Γ ,, vass arithmetic_proof_binder sSProp
   (arithmetic_predicate_call key order y x)) (tRel 0) (arithmetic_predicate_call key order y x)).
 { pose proof (type_Rel Σ _ 0 (vass arithmetic_proof_binder sSProp
    (arithmetic_predicate_call key order y x)) extended eq_refl) as variable.
   cbn [BasicAst.decl_type] in variable.
   now rewrite (lift_closed 1 0 _ (subject_closed source0)) in variable. }
 unfold arithmetic_worker_positive_handler,arithmetic_continuation_type;cbn zeta.
 apply type_Lambda;[now apply arithmetic_proof_domain| |].
 - exact (literal_rule_type_typing _ key md view extended found).
 - eapply (literal_rule_next_typing wfΣ _ key md view);[exact extended|exact found|].
   apply arithmetic_worker_recursive_call_typing;try assumption;
    now apply type_Nat with (view := view).
Qed.

(** The actual data-valued handler body is exposed separately so context
    conversion can reconcile independently checked proof-domain codes. *)
Lemma arithmetic_worker_positive_body_typing Γ worker mapper a b fuel hy hf :
 wf_local Σ Γ ->
 typing Σ [] worker (arithmetic_worker_signature key bound zero) ->
 typing Σ [] mapper (arithmetic_worker_bound_signature key bound order subtract zero) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero (tNat (mkInd key 0) b)) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound (tNat (mkInd key 0) a)
   (literal_nat_next key (tNat (mkInd key 0) fuel))) ->
 typing Σ (Γ ,, vass arithmetic_proof_binder sSProp
  (arithmetic_predicate_call key order (tNat (mkInd key 0) b) (tNat (mkInd key 0) a)))
  (match arithmetic_worker_positive_handler worker mapper a b fuel hy hf with
   | tLambda _ _ _ _ _ body => body | body => body end)
  (literal_nat_type key).
Proof.
 intros local worker_typed mapper_typed thy thf.
 set (x := tNat (mkInd key 0) a).
 set (y := tNat (mkInd key 0) b).
 set (f := tNat (mkInd key 0) fuel).
 assert (tx : typing Σ [] x (literal_nat_type key)) by exact (type_Nat Σ [] key a md view localenv_nil found).
 assert (ty : typing Σ [] y (literal_nat_type key)) by exact (type_Nat Σ [] key b md view localenv_nil found).
 assert (tf : typing Σ [] f (literal_nat_type key)) by exact (type_Nat Σ [] key fuel md view localenv_nil found).
 pose proof (literal_rule_next_typing wfΣ [] key md view f localenv_nil found tf) as next_typed.
 pose proof (arithmetic_predicate_call_typing view found sprop_valid [] order y x
   localenv_nil order_typed ty tx) as source0.
 pose proof (arithmetic_predicate_call_typing view found sprop_valid [] bound zero y
   localenv_nil bound_typed zero_typed ty) as hy_sorted.
 pose proof (arithmetic_predicate_call_typing view found sprop_valid [] bound x (literal_nat_next key f)
   localenv_nil bound_typed tx next_typed) as hf_sorted.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local source0) as source.
 pose proof (arithmetic_proof_context Γ _ source) as extended.
 pose proof (arithmetic_worker_closed_proof_weaken Γ _ _ hy source hy_sorted thy) as hy_here.
 pose proof (arithmetic_worker_closed_proof_weaken Γ _ _ hf source hf_sorted thf) as hf_here.
 assert (hle : typing Σ (Γ ,, vass arithmetic_proof_binder sSProp
   (arithmetic_predicate_call key order y x)) (tRel 0) (arithmetic_predicate_call key order y x)).
 { pose proof (type_Rel Σ _ 0 (vass arithmetic_proof_binder sSProp
    (arithmetic_predicate_call key order y x)) extended eq_refl) as variable.
   cbn [BasicAst.decl_type] in variable.
   now rewrite (lift_closed 1 0 _ (subject_closed source0)) in variable. }
 cbn [arithmetic_worker_positive_handler].
 eapply (literal_rule_next_typing wfΣ _ key md view);[exact extended|exact found|].
   apply arithmetic_worker_recursive_call_typing;try assumption;
    now apply type_Nat with (view := view).
Qed.

(** The remainder branch returns the recursive result directly. *)
Lemma arithmetic_worker_recursive_body_typing Γ worker mapper a b fuel hy hf :
 wf_local Σ Γ ->
 typing Σ [] worker (arithmetic_worker_signature key bound zero) ->
 typing Σ [] mapper (arithmetic_worker_bound_signature key bound order subtract zero) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero (tNat (mkInd key 0) b)) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound (tNat (mkInd key 0) a)
   (literal_nat_next key (tNat (mkInd key 0) fuel))) ->
 typing Σ (Γ ,, vass arithmetic_proof_binder sSProp
  (arithmetic_predicate_call key order (tNat (mkInd key 0) b) (tNat (mkInd key 0) a)))
  (arithmetic_worker_recursive_call worker mapper
   (tNat (mkInd key 0) a) (tNat (mkInd key 0) b) (tNat (mkInd key 0) fuel)
   (lift0 1 hy) (tRel 0) (lift0 1 hf))
  (literal_nat_type key).
Proof.
 intros local worker_typed mapper_typed thy thf.
 set (x := tNat (mkInd key 0) a).
 set (y := tNat (mkInd key 0) b).
 set (f := tNat (mkInd key 0) fuel).
 assert (tx : typing Σ [] x (literal_nat_type key)) by exact (type_Nat Σ [] key a md view localenv_nil found).
 assert (ty : typing Σ [] y (literal_nat_type key)) by exact (type_Nat Σ [] key b md view localenv_nil found).
 assert (tf : typing Σ [] f (literal_nat_type key)) by exact (type_Nat Σ [] key fuel md view localenv_nil found).
 pose proof (literal_rule_next_typing wfΣ [] key md view f localenv_nil found tf) as next_typed.
 pose proof (arithmetic_predicate_call_typing view found sprop_valid [] order y x
   localenv_nil order_typed ty tx) as source0.
 pose proof (arithmetic_predicate_call_typing view found sprop_valid [] bound zero y
   localenv_nil bound_typed zero_typed ty) as hy_sorted.
 pose proof (arithmetic_predicate_call_typing view found sprop_valid [] bound x (literal_nat_next key f)
   localenv_nil bound_typed tx next_typed) as hf_sorted.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local source0) as source.
 pose proof (arithmetic_proof_context Γ _ source) as extended.
 pose proof (arithmetic_worker_closed_proof_weaken Γ _ _ hy source hy_sorted thy) as hy_here.
 pose proof (arithmetic_worker_closed_proof_weaken Γ _ _ hf source hf_sorted thf) as hf_here.
 assert (hle : typing Σ (Γ ,, vass arithmetic_proof_binder sSProp
   (arithmetic_predicate_call key order y x)) (tRel 0) (arithmetic_predicate_call key order y x)).
 { pose proof (type_Rel Σ _ 0 (vass arithmetic_proof_binder sSProp
    (arithmetic_predicate_call key order y x)) extended eq_refl) as variable.
   cbn [BasicAst.decl_type] in variable.
   now rewrite (lift_closed 1 0 _ (subject_closed source0)) in variable. }
 apply arithmetic_worker_recursive_call_typing;try assumption;
  now apply type_Nat with (view := view).
Qed.

End Typing.
