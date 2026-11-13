(* Distributed under the terms of the MIT license. *)
(** Boolean results of natural comparisons use actual declared constructors.
    Open equations, rather than operation names, authorize computation. *)
From Stdlib Require Import NArith ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICNatRegistration PCUICNatLiteralShape PCUICNatLiteralTyping PCUICNatLiteralSyntax
 PCUICNatArithmetic PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICUnivSubst
 PCUICInstTyp PCUICInstDef PCUICInstConv PCUICSigmaCalculus PCUICWeakeningTyp PCUICLiftSubst.

Inductive natural_boolean_operation := natural_equal | natural_less_equal.
Definition natural_boolean_value operation a b :=
 match operation with natural_equal => NatLit.eqb a b | natural_less_equal => NatLit.leb a b end.
Definition arithmetic_boolean key value := tConstruct (mkInd key 0) (if value then 1 else 0) [] [].
Definition arithmetic_boolean_unary_type key boolean :=
 tProd arithmetic_binder Sort.type1 Sort.type1 (literal_nat_type key) (literal_nat_type boolean).
Definition arithmetic_boolean_binary_type key boolean :=
 tProd arithmetic_binder Sort.type1 Sort.type1 (literal_nat_type key)
   (arithmetic_boolean_unary_type key boolean).
Definition arithmetic_boolean_call key boolean function a b :=
 arithmetic_apply key (literal_nat_type boolean)
  (arithmetic_apply key (arithmetic_boolean_unary_type key boolean) function a) b.

Lemma natural_boolean_zero_zero operation :
 natural_boolean_value operation (NatLit.of_N 0) (NatLit.of_N 0) = true.
Proof. destruct operation;reflexivity. Qed.
Lemma natural_boolean_zero_successor operation b :
 natural_boolean_value operation (NatLit.of_N 0) (NatLit.succ b) =
 match operation with natural_equal => false | natural_less_equal => true end.
Proof.
 destruct operation;unfold natural_boolean_value,NatLit.eqb,NatLit.leb;
 change (N.eqb 0 (N.succ (NatLit.to_N b)) = false) ||
 change (N.leb 0 (N.succ (NatLit.to_N b)) = true).
 - apply N.eqb_neq;apply N.neq_0_succ.
 - apply N.leb_le;apply N.le_0_l.
Qed.
Lemma natural_boolean_successor_zero operation a :
 natural_boolean_value operation (NatLit.succ a) (NatLit.of_N 0) = false.
Proof.
 destruct operation;unfold natural_boolean_value,NatLit.eqb,NatLit.leb;
 change (N.eqb (N.succ (NatLit.to_N a)) 0 = false) ||
 change (N.leb (N.succ (NatLit.to_N a)) 0 = false).
 - apply N.eqb_neq;apply N.neq_succ_0.
 - apply N.leb_gt;apply N.lt_0_succ.
Qed.
Lemma natural_boolean_successors operation a b :
 natural_boolean_value operation (NatLit.succ a) (NatLit.succ b) = natural_boolean_value operation a b.
Proof.
 destruct operation;unfold natural_boolean_value,NatLit.eqb,NatLit.leb;
 change (N.eqb (N.succ (NatLit.to_N a)) (N.succ (NatLit.to_N b)) = N.eqb (NatLit.to_N a) (NatLit.to_N b)) ||
 change (N.leb (N.succ (NatLit.to_N a)) (N.succ (NatLit.to_N b)) = N.leb (NatLit.to_N a) (NatLit.to_N b));
 apply Bool.eq_true_iff_eq.
 - rewrite !N.eqb_eq;split;[apply N.succ_inj|now intros ->].
 - rewrite !N.leb_le;symmetry;apply N.succ_le_mono.
Qed.

Inductive natural_boolean_boundary := boolean_zz | boolean_zs | boolean_sz | boolean_ss.
Definition arithmetic_boolean_first key boundary a :=
 match boundary with boolean_zz | boolean_zs => tNat (mkInd key 0) (NatLit.of_N 0)
 | _ => literal_nat_next key a end.
Definition arithmetic_boolean_second key boundary b :=
 match boundary with boolean_zz | boolean_sz => tNat (mkInd key 0) (NatLit.of_N 0)
 | _ => literal_nat_next key b end.
Definition arithmetic_boolean_boundary_value operation boundary :=
 match boundary with boolean_zz => true | boolean_zs =>
  match operation with natural_equal => false | natural_less_equal => true end
 | _ => false end.
Definition arithmetic_boolean_open_left key boolean function boundary :=
 arithmetic_boolean_call key boolean function (arithmetic_boolean_first key boundary (tRel 1))
  (arithmetic_boolean_second key boundary (tRel 0)).
Definition arithmetic_boolean_open_right key boolean operation function boundary :=
 match boundary with boolean_ss => arithmetic_boolean_call key boolean function (tRel 1) (tRel 0)
 | _ => arithmetic_boolean boolean (arithmetic_boolean_boundary_value operation boundary) end.

Section BooleanTyping.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {boolean bmd}
 (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Lemma arithmetic_boolean_type_typing Γ : wf_local Σ Γ ->
 typing Σ Γ (literal_nat_type boolean) (tSort Sort.type1).
Proof.
 intros local. pose proof (literal_header _ _ _ bview) as header.
 destruct header as (_ & _ & params & free & _ & indices & sort & rest).
 pose proof (literal_declared_body _ _ _ bview bfound) as declared.
 change (typing Σ Γ (tInd (mkInd boolean 0) [] []) (tSort Sort.type1)).
 replace Sort.type1 with (subst_instance [] (literal_body _ _ _ bview).(ind_sort)) by
  (rewrite sort;apply closedu_subst_instance_univ;reflexivity).
 eapply type_Ind;[exact local|exact declared|now apply literal_empty_instance|].
 unfold ind_telescope;rw params indices;constructor.
Qed.

Lemma arithmetic_boolean_typing Γ value : wf_local Σ Γ ->
 typing Σ Γ (arithmetic_boolean boolean value) (literal_nat_type boolean).
Proof.
 intros local. pose proof (literal_header _ _ _ bview) as header.
 destruct header as (_ & _ & params & free & rest).
 destruct value.
 - pose proof (literal_declared_next _ _ _ bview bfound) as declared.
   pose proof (literal_next_view _ _ _ bview) as empty.
   change (PCUICLiteralRegistration.nullary (literal_next _ _ _ bview)) in empty.
   destruct empty as [args indices].
   unfold arithmetic_boolean.
   replace (literal_nat_type boolean) with
    (cstr_node_type (mkInd boolean 0) bmd (literal_next _ _ _ bview) [] []) by
    (unfold cstr_node_type,cstr_node_indices,literal_nat_type;rw params indices;reflexivity).
   eapply type_Construct;[exact local|exact declared|now apply literal_empty_instance|].
   unfold cstr_telescope;rw params args;constructor.
 - destruct (literal_zero_empty _ _ _ bview) as [args indices].
   pose proof (literal_declared_zero _ _ _ bview bfound) as declared.
   unfold arithmetic_boolean.
   replace (literal_nat_type boolean) with
    (cstr_node_type (mkInd boolean 0) bmd (literal_zero _ _ _ bview) [] []) by
    (unfold cstr_node_type,cstr_node_indices,literal_nat_type;rw params indices;reflexivity).
   eapply type_Construct;[exact local|exact declared|now apply literal_empty_instance|].
   unfold cstr_telescope;rw params args;constructor.
Qed.
End BooleanTyping.

Section Comparison.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md boolean bmd}
 (view : literal_nat_rule_view key md) (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Lemma arithmetic_boolean_unary_sorted Γ : wf_local Σ Γ ->
 typing Σ Γ (arithmetic_boolean_unary_type key boolean) (tSort Sort.type1).
Proof.
 intros local. replace (tSort Sort.type1) with (tSort (Sort.sort_of_product Sort.type1 Sort.type1))
  by (rewrite sort_of_product_idem;reflexivity).
 apply type_Prod;[exact (arithmetic_domain view found Γ local)|].
 exact (arithmetic_boolean_type_typing bview bfound _ (arithmetic_context view found Γ local)).
Qed.
Lemma arithmetic_boolean_binary_sorted Γ : wf_local Σ Γ ->
 typing Σ Γ (arithmetic_boolean_binary_type key boolean) (tSort Sort.type1).
Proof.
 intros local. replace (tSort Sort.type1) with (tSort (Sort.sort_of_product Sort.type1 Sort.type1))
  by (rewrite sort_of_product_idem;reflexivity).
 apply type_Prod;[exact (arithmetic_domain view found Γ local)|].
 apply arithmetic_boolean_unary_sorted;exact (arithmetic_context view found Γ local).
Qed.

Lemma arithmetic_boolean_call_typing Γ function a b :
 typing Σ Γ function (arithmetic_boolean_binary_type key boolean) ->
 typing Σ Γ a (literal_nat_type key) -> typing Σ Γ b (literal_nat_type key) ->
 typing Σ Γ (arithmetic_boolean_call key boolean function a b) (literal_nat_type boolean).
Proof.
 intros typed first second. pose proof (typing_wf_local typed) as local.
 change (typing Σ Γ (arithmetic_boolean_call key boolean function a b) ((literal_nat_type boolean){0 := b})).
 apply type_App.
 - exact (arithmetic_domain view found Γ local).
 - exact (arithmetic_boolean_type_typing bview bfound _ (arithmetic_context view found Γ local)).
 - change (typing Σ Γ (arithmetic_apply key (arithmetic_boolean_unary_type key boolean) function a)
      ((arithmetic_boolean_unary_type key boolean){0 := a})).
   apply type_App.
   + exact (arithmetic_domain view found Γ local).
   + apply arithmetic_boolean_unary_sorted;exact (arithmetic_context view found Γ local).
   + exact typed.
   + exact first.
 - exact second.
Qed.
Lemma arithmetic_boolean_call_congruence Γ function a a' b b' :
 typing Σ Γ function (arithmetic_boolean_binary_type key boolean) ->
 convSpec0 typing Σ Γ a a' (literal_nat_type key) ->
 convSpec0 typing Σ Γ b b' (literal_nat_type key) ->
 convSpec0 typing Σ Γ (arithmetic_boolean_call key boolean function a b)
  (arithmetic_boolean_call key boolean function a' b') (literal_nat_type boolean).
Proof.
 intros typed first second. pose proof (typing_wf_local typed) as local.
 change (convSpec0 typing Σ Γ (arithmetic_boolean_call key boolean function a b)
  (arithmetic_boolean_call key boolean function a' b') ((literal_nat_type boolean){0 := b})).
 apply (arithmetic_apply_congruence wfΣ view found).
 - exact (arithmetic_boolean_type_typing bview bfound _ (arithmetic_context view found Γ local)).
 - change (convSpec0 typing Σ Γ
     (arithmetic_apply key (arithmetic_boolean_unary_type key boolean) function a)
     (arithmetic_apply key (arithmetic_boolean_unary_type key boolean) function a')
     ((arithmetic_boolean_unary_type key boolean){0 := a})).
   apply (arithmetic_apply_congruence wfΣ view found).
   + apply arithmetic_boolean_unary_sorted;exact (arithmetic_context view found Γ local).
   + now apply conv_Refl.
   + exact first.
 - exact second.
Qed.
Lemma arithmetic_boolean_closed_function Γ function :
 typing Σ [] function (arithmetic_boolean_binary_type key boolean) -> wf_local Σ Γ ->
 typing Σ Γ function (arithmetic_boolean_binary_type key boolean).
Proof.
 intros typed local. pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
 assert (extended : wf_local Σ ([] ,,, Γ)) by (rewrite app_context_nil_l;exact local).
 pose proof (weakening (gcc := gcc) Σ [] Γ function (arithmetic_boolean_binary_type key boolean)
   wfΣ extended typed) as weakened.
 rewrite app_context_nil_l in weakened. rewrite (lift_closed _ 0 function closed) in weakened.
 cbn [arithmetic_boolean_binary_type arithmetic_boolean_unary_type literal_nat_type lift0 lift] in weakened.
 exact weakened.
Qed.

Record arithmetic_boolean_equations Γ operation function := {
 arithmetic_boolean_zz : convSpec0 typing Σ Γ
  (arithmetic_boolean_call key boolean function (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) (NatLit.of_N 0)))
  (arithmetic_boolean boolean true) (literal_nat_type boolean);
 arithmetic_boolean_zs : forall b, convSpec0 typing Σ Γ
  (arithmetic_boolean_call key boolean function (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) (NatLit.succ b)))
  (arithmetic_boolean boolean (match operation with natural_equal => false | natural_less_equal => true end)) (literal_nat_type boolean);
 arithmetic_boolean_sz : forall a, convSpec0 typing Σ Γ
  (arithmetic_boolean_call key boolean function (tNat (mkInd key 0) (NatLit.succ a)) (tNat (mkInd key 0) (NatLit.of_N 0)))
  (arithmetic_boolean boolean false) (literal_nat_type boolean);
 arithmetic_boolean_ss : forall a b, convSpec0 typing Σ Γ
  (arithmetic_boolean_call key boolean function (tNat (mkInd key 0) (NatLit.succ a)) (tNat (mkInd key 0) (NatLit.succ b)))
  (arithmetic_boolean_call key boolean function (tNat (mkInd key 0) a) (tNat (mkInd key 0) b)) (literal_nat_type boolean)
}.

Theorem arithmetic_boolean_conversion Γ operation function :
 wf_local Σ Γ -> arithmetic_boolean_equations Γ operation function -> forall a b,
 convSpec0 typing Σ Γ (arithmetic_boolean_call key boolean function (tNat (mkInd key 0) a) (tNat (mkInd key 0) b))
  (arithmetic_boolean boolean (natural_boolean_value operation a b)) (literal_nat_type boolean).
Proof.
 intros local [zz zs sz ss] [a]. induction a using N.peano_rect;intros [b];induction b using N.peano_rect.
 - rewrite natural_boolean_zero_zero;exact zz.
 - change (convSpec0 typing Σ Γ (arithmetic_boolean_call key boolean function
     (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) (NatLit.succ (NatLit.of_N b))))
     (arithmetic_boolean boolean (natural_boolean_value operation (NatLit.of_N 0) (NatLit.succ (NatLit.of_N b)))) (literal_nat_type boolean)).
   rewrite natural_boolean_zero_successor;apply zs.
 - change (convSpec0 typing Σ Γ (arithmetic_boolean_call key boolean function
     (tNat (mkInd key 0) (NatLit.succ (NatLit.of_N a))) (tNat (mkInd key 0) (NatLit.of_N 0)))
     (arithmetic_boolean boolean (natural_boolean_value operation (NatLit.succ (NatLit.of_N a)) (NatLit.of_N 0))) (literal_nat_type boolean)).
   rewrite natural_boolean_successor_zero;apply sz.
 - change (convSpec0 typing Σ Γ (arithmetic_boolean_call key boolean function
     (tNat (mkInd key 0) (NatLit.succ (NatLit.of_N a))) (tNat (mkInd key 0) (NatLit.succ (NatLit.of_N b))))
     (arithmetic_boolean boolean (natural_boolean_value operation (NatLit.succ (NatLit.of_N a)) (NatLit.succ (NatLit.of_N b)))) (literal_nat_type boolean)).
   rewrite natural_boolean_successors.
   eapply conv_Trans;[exact (wf_local_closed_context (wfΣ := wfΣ) local)|apply ss|].
   exact (IHa (NatLit.of_N b)).
Qed.
Record arithmetic_open_boolean_equations operation function := {
 arithmetic_open_boolean_cases : forall boundary,
  convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_boolean_open_left key boolean function boundary)
   (arithmetic_boolean_open_right key boolean operation function boundary) (literal_nat_type boolean)
}.
Lemma arithmetic_boolean_open_instantiated operation function Γ a b :
 typing Σ [] function (arithmetic_boolean_binary_type key boolean) -> wf_local Σ Γ ->
 arithmetic_open_boolean_equations operation function -> forall boundary,
 convSpec0 typing Σ Γ
  (arithmetic_boolean_call key boolean function
   (arithmetic_boolean_first key boundary (tNat (mkInd key 0) a))
   (arithmetic_boolean_second key boundary (tNat (mkInd key 0) b)))
  (match boundary with boolean_ss => arithmetic_boolean_call key boolean function
    (tNat (mkInd key 0) a) (tNat (mkInd key 0) b)
   | _ => arithmetic_boolean boolean (arithmetic_boolean_boundary_value operation boundary) end)
  (literal_nat_type boolean).
Proof.
 intros typed local [equations] boundary. pose (a' := tNat (mkInd key 0) a). pose (b' := tNat (mkInd key 0) b).
 assert (first : typing Σ Γ a' (literal_nat_type key)) by (now apply type_Nat with (view := view)).
 assert (second : typing Σ Γ b' (literal_nat_type key)) by (now apply type_Nat with (view := view)).
 pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
 pose proof (convSpec0_inst (wfΣ := wfΣ) local
  (arithmetic_two_substitution (Σ := Σ) Γ a' b' first second) eq_refl (equations boundary)) as converted.
 destruct boundary;cbn [arithmetic_boolean_open_left arithmetic_boolean_open_right
  arithmetic_boolean_first arithmetic_boolean_second arithmetic_boolean_call arithmetic_apply
  arithmetic_boolean_unary_type literal_nat_type literal_nat_next arithmetic_boolean arithmetic_two_subst inst map] in converted |- *;
 rewrite !(inst_closed0 (arithmetic_two_subst a' b') function closed) in converted;exact converted.
Qed.
Lemma arithmetic_open_boolean_instances operation function :
 typing Σ [] function (arithmetic_boolean_binary_type key boolean) ->
 arithmetic_open_boolean_equations operation function -> forall Γ,
 wf_local Σ Γ -> arithmetic_boolean_equations Γ operation function.
Proof.
 intros typed equations Γ local.
 pose proof (arithmetic_boolean_closed_function Γ function typed local) as function_here.
 pose proof (arithmetic_boolean_open_instantiated operation function Γ) as instance.
 assert (native : forall a, typing Σ Γ (tNat (mkInd key 0) a) (literal_nat_type key))
  by (intros;now apply type_Nat with (view := view)).
 assert (expose : forall a, convSpec0 typing Σ Γ (tNat (mkInd key 0) (NatLit.succ a))
   (literal_nat_next key (tNat (mkInd key 0) a)) (literal_nat_type key)).
 { intros. pose proof (literal_rule_conversion wfΣ Γ key md view (NatLit.succ a) local found) as step.
   unfold nat_literal_view in step;rewrite NatLit.pred_view_succ in step;exact step. }
 constructor.
 - exact (instance (NatLit.of_N 0) (NatLit.of_N 0) typed local equations boolean_zz).
 - intro b. eapply conv_Trans;[exact (wf_local_closed_context (wfΣ := wfΣ) local)| |].
   + apply arithmetic_boolean_call_congruence;[exact function_here|apply conv_Refl;apply native|apply expose].
   + exact (instance (NatLit.of_N 0) b typed local equations boolean_zs).
 - intro a. eapply conv_Trans;[exact (wf_local_closed_context (wfΣ := wfΣ) local)| |].
   + apply arithmetic_boolean_call_congruence;[exact function_here|apply expose|apply conv_Refl;apply native].
   + exact (instance a (NatLit.of_N 0) typed local equations boolean_sz).
 - intros a b. eapply conv_Trans;[exact (wf_local_closed_context (wfΣ := wfΣ) local)| |].
   + apply arithmetic_boolean_call_congruence;[exact function_here|apply expose|apply expose].
   + exact (instance a b typed local equations boolean_ss).
Qed.
End Comparison.
