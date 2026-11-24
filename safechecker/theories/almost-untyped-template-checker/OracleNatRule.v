From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses
  PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICComputationalNormalSound PCUICNormalForms PCUICComputationalNormalComparison.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations TemplateConversionSplitNeutrals TemplateConversionTwoContexts.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionFoundations.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedRelevance
  UntypedConversionSoundness UntypedRecordSoundness UntypedNeutralSoundness UntypedCaseSoundness
  UntypedSpineNormal.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require TemplateConversionSplitTypes TemplateConversionVerdicts.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICChainCollapse PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICProductChains.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICQuotReductRetyping PCUICErasureNormalDeterminism.
From MetaRocq.PCUIC Require PCUICLiftTower.
Import TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSyntactic.
From MetaRocq.PCUIC.Conversion Require PCUICTowerNormal PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfAtoms.
From MetaRocq.PCUIC.Conversion Require PCUICErasureNormalDeterminism.
From MetaRocq.UntypedSafeChecker Require UntypedConversionStepSoundness.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfApp.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreeSoundness TemplateConversionEnvironmentModel
 TemplateConversionSimulations.
From MetaRocq.UntypedSafeChecker Require OracleWhnfApplications OracleWhnfCase OracleWhnfQuot OracleWhnfConstant OracleWhnfSteps.
From Equations.Prop Require Import DepElim.
Import TemplateDeltaFreeSource.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfSoundness.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfEvaluator OracleNatSpine.
From MetaRocq.PCUIC Require Import PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatArithmetic PCUICNatBoolean.
From MetaRocq.Common Require NatLit NatRegistration.

(** * The native rule of the weak head evaluator on registered operations

    docs/nat-whnf-rule.md, section 9.8. A registered binary operation applied
    to two arguments is answered by the literal its registered function
    computes on the literals the two arguments evaluate to. The registration
    of an operation is its typing and the conversion of its calls on
    literals; how each operation obtains them is the business of the
    environment summary. *)

Variant op_kind :=
| op_nat (f : NatLit.natlit -> NatLit.natlit -> option NatLit.natlit)
| op_bool (f : NatLit.natlit -> NatLit.natlit -> option bool).

Definition read_literal (ind : inductive) (w : Ast.term) : option NatLit.natlit :=
 match w with
 | Ast.tNat i v => if eqb i ind then Some v else None
 | Ast.tConstruct i 0 [] => if eqb i ind then Some (NatLit.of_N 0) else None
 | Ast.tApp (Ast.tConstruct i 1 []) [Ast.tNat j p] =>
   if eqb i ind && eqb j ind then Some (NatLit.succ p) else None
 | _ => None
 end.

Lemma read_literal_inv ind w v : read_literal ind w = Some v ->
 w = Ast.tNat ind v \/ w = Ast.native_nat_constructor ind v.
Proof.
 unfold read_literal. intro h.
 repeat match type of h with context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate h end.
 all: repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H end.
 all: repeat match goal with H : ?b = true |- _ =>
   match b with
   | eq_inductive ?x ?y => apply (@eqb_eq inductive _ x y) in H
   | eqb ?x ?y => apply (eqb_eq x y) in H
   end end; subst.
 all: injection h as <-.
 all: first [left; reflexivity | right; reflexivity
   | right; unfold Ast.native_nat_constructor; rewrite NatLit.pred_view_succ; reflexivity
   | right; unfold Ast.native_nat_constructor; rewrite NatLit.pred_view_zero; reflexivity].
Qed.

Definition rule_args (w : Ast.term) : option ((kername × Ast.term) × Ast.term) :=
 match w with
 | Ast.tApp (Ast.tConst kn []) [a; b] => Some (kn, a, b)
 | _ => None
 end.

Lemma rule_args_inv w kn a b : rule_args w = Some (kn, a, b) ->
 w = Ast.mkApps (Ast.tConst kn []) [a; b].
Proof.
 unfold rule_args. intro h.
 repeat match type of h with context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate h end.
 injection h as -> -> ->. reflexivity.
Qed.

Section Rule.
Context (ops : kername -> option op_kind) (ind boolean : inductive).

Definition eval_literal (eval : Ast.Env.context -> Ast.term -> option Ast.term) Γ a : option NatLit.natlit :=
 match eval Γ a with Some w => read_literal ind w | None => None end.

Definition nat_rule (eval : Ast.Env.context -> Ast.term -> option Ast.term) (Γ : Ast.Env.context)
  (w : Ast.term) : rule_answer :=
 match rule_args w with
 | Some (kn, a, b) =>
   match ops kn with
   | Some kind =>
     match eval_literal eval Γ a with
     | Some va =>
       match eval_literal eval Γ b with
       | Some vb =>
         match kind with
         | op_nat f =>
           match f va vb with
           | Some r => rule_done (Ast.native_nat_constructor ind r)
           | None => rule_none
           end
         | op_bool f =>
           match f va vb with
           | Some r => rule_done (Ast.tConstruct boolean (if r then 1 else 0) [])
           | None => rule_none
           end
         end
       | None => rule_none
       end
     | None => rule_none
     end
   | None => rule_none
   end
 | None => rule_none
 end.
End Rule.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md} (view : literal_nat_rule_view key md) (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view NatRegistration.LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Local Notation nat := (literal_nat_type key).
Local Notation lit v := (tNat (mkInd key 0) v).

(** The registration of an operation. *)
Definition op_registered (kn : kername) (kind : op_kind) : Type :=
 match kind with
 | op_nat f =>
   (forall Γ, wf_local Σ Γ -> Σ ⨾ Γ ⊢ tConst kn [] : arithmetic_binary_type key) ×
   (forall Γ, wf_local Σ Γ -> forall a b r, f a b = Some r ->
     ∥ Σ ⨾ Γ ⊢ arithmetic_call key (tConst kn []) (lit a) (lit b) ≡ lit r : nat ∥)
 | op_bool f =>
   (forall Γ, wf_local Σ Γ -> Σ ⨾ Γ ⊢ tConst kn [] : arithmetic_boolean_binary_type key boolean) ×
   (forall Γ, wf_local Σ Γ -> forall a b r, f a b = Some r ->
     ∥ Σ ⨾ Γ ⊢ arithmetic_boolean_call key boolean (tConst kn []) (lit a) (lit b) ≡
         arithmetic_boolean boolean r : literal_nat_type boolean ∥)
 end.

Definition ops_registered (ops : kername -> option op_kind) : Prop :=
 forall kn kind, ops kn = Some kind -> ∥ op_registered kn kind ∥.

Lemma coherent Γ t u A : trans t = trans u -> Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ u : A -> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥.
Proof.
 intros same left right.
 exact (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_structural_coherence
   wfΣ hInj hHeads hNorm hComparison same left right (PCUICConversionChain.chain_nil _ _ _)).
Qed.

Lemma eval_literal_sound eval : eval_sound (Σ := Σ) eval -> forall Γ a0 v,
 Σ ⨾ Γ ⊢ a0 : nat -> eval_literal (mkInd key 0) eval (trans_local Γ) (trans a0) = Some v ->
 ∥ Σ ⨾ Γ ⊢ a0 ≡ lit v : nat ∥.
Proof.
 intros sound Γ a0 v typed evaluated. unfold eval_literal in evaluated.
 destruct (eval (trans_local Γ) (trans a0)) as [w|] eqn:answer; [|discriminate].
 pose proof (local := typing_wf_local typed).
 pose proof (sorted := literal_rule_type_typing Γ key md view local found).
 destruct (proj1 (sound (trans_local Γ) (trans a0)) Γ a0 _ _ eq_refl eq_refl typed sorted eq_refl w answer)
   as [[t0 [e conversion]]].
 pose proof (typed0 := (conv_typing wfΣ _ _ _ _ conversion).2).
 pose proof (closed := typing_closed_context (wfΣ := wfΣ) typed).
 pose proof (canonical := literal_rule_conversion wfΣ Γ key md view v local found).
 destruct (conv_typing wfΣ _ _ _ _ canonical) as [typed_lit typed_view].
 destruct (read_literal_inv _ _ _ evaluated) as [shape|shape].
 - destruct (coherent Γ t0 (lit v) nat ltac:(rewrite e; exact shape) typed0 typed_lit) as [same].
   constructor. exact (conv_Trans _ _ _ _ _ _ _ closed conversion same).
 - destruct (coherent Γ t0 (nat_literal_view (mkInd key 0) v) nat
     ltac:(rewrite e, trans_nat_literal_view; exact shape) typed0 typed_view) as [same].
   constructor. refine (conv_Trans _ _ _ _ _ _ _ closed conversion _).
   refine (conv_Trans _ _ _ _ _ _ _ closed same _). apply conv_Sym. exact canonical.
Qed.

Theorem nat_rule_sound ops : ops_registered ops ->
 rule_sound (Σ := Σ) (nat_rule ops (mkInd key 0) (mkInd boolean 0)).
Proof.
 intros registered eval sound Γ t w relevant e. unfold nat_rule.
 destruct (rule_args w) as [[[kn a] b]|] eqn:args; [|exact I].
 apply rule_args_inv in args.
 destruct (ops kn) as [kind|] eqn:op; [|exact I].
 destruct (eval_literal _ eval (trans_local Γ) a) as [va|] eqn:left; [|exact I].
 destruct (eval_literal _ eval (trans_local Γ) b) as [vb|] eqn:right; [|exact I].
 destruct (registered kn kind op) as [evidence].
 destruct relevant as (T & s & typed & sorted & nonprop).
 pose proof (local := typing_wf_local typed).
 pose proof (closed := typing_closed_context (wfΣ := wfΣ) typed).
 rewrite args in e.
 assert (head : forall result F, Σ ⨾ Γ ⊢ tConst kn [] : F -> F = binary_function key result ->
   forall h X, match h with tUp _ _ _ | tUpA _ _ _ | tApp _ _ _ _ _ _ _ => False | _ => True end ->
   Σ ⨾ Γ ⊢ h : X -> trans h = Ast.tConst kn [] ->
   PCUICConversionChain.Chain Σ Γ X (binary_function key result)).
 { intros result F function -> h X plain typedh eh.
   destruct h; try contradiction plain; trans_shape eh. injection eh as -> ->.
   exact (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typedh function). }
 destruct kind as [f|f]; destruct evidence as [function calls];
   destruct (f va vb) as [r|] eqn:computed; try exact I.
 - destruct (binary_spine wfΣ hInj hNorm key key Γ (Ast.tConst kn []) eq_refl I
     (head key _ (function Γ local) eq_refl) t [a; b] T typed e) as [[[a0 [b0 [ta [ea [tb eb]]]]] ch]].
   subst a b.
   destruct (eval_literal_sound eval sound Γ a0 va ta left) as [ca].
   destruct (eval_literal_sound eval sound Γ b0 vb tb right) as [cb].
   destruct (calls Γ local va vb r computed) as [numeric].
   pose proof (call := arithmetic_call_typing view found Γ _ a0 b0 (function Γ local) ta tb).
   pose proof (callT := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym ch) call).
   destruct (coherent Γ t (arithmetic_call key (tConst kn []) a0 b0) T ltac:(rewrite e; reflexivity) typed callT) as [same].
   pose proof (congruence := arithmetic_call_congruence wfΣ view found Γ _ _ _ _ _ (function Γ local) ca cb).
   pose proof (canonical := literal_rule_conversion wfΣ Γ key md view r local found).
   pose proof (total := conv_Trans _ _ _ _ _ _ _ closed congruence
     (conv_Trans _ _ _ _ _ _ _ closed numeric canonical)).
   pose proof (totalT := conv_at wfΣ _ _ _ _ _ total callT).
   intros A typedA. constructor. eexists. split; [apply trans_nat_literal_view|].
   exact (conv_at wfΣ _ _ _ _ _ (conv_Trans _ _ _ _ _ _ _ closed same totalT) typedA).
 - destruct (binary_spine wfΣ hInj hNorm key boolean Γ (Ast.tConst kn []) eq_refl I
     (head boolean _ (function Γ local) eq_refl) t [a; b] T typed e) as [[[a0 [b0 [ta [ea [tb eb]]]]] ch]].
   subst a b.
   destruct (eval_literal_sound eval sound Γ a0 va ta left) as [ca].
   destruct (eval_literal_sound eval sound Γ b0 vb tb right) as [cb].
   destruct (calls Γ local va vb r computed) as [numeric].
   pose proof (congruence := arithmetic_boolean_call_congruence wfΣ view found bview bfound Γ _ _ _ _ _ (function Γ local) ca cb).
   pose proof (call := (conv_typing wfΣ _ _ _ _ congruence).1).
   pose proof (callT := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym ch) call).
   destruct (coherent Γ t (arithmetic_boolean_call key boolean (tConst kn []) a0 b0) T ltac:(rewrite e; reflexivity) typed callT) as [same].
   pose proof (total := conv_Trans _ _ _ _ _ _ _ closed congruence numeric).
   pose proof (totalT := conv_at wfΣ _ _ _ _ _ total callT).
   intros A typedA. constructor. exists (arithmetic_boolean boolean r). split; [destruct r; reflexivity|].
   exact (conv_at wfΣ _ _ _ _ _ (conv_Trans _ _ _ _ _ _ _ closed same totalT) typedA).
Qed.

End Soundness.
