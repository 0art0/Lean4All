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
From MetaRocq.SafeChecker Require TemplateConversionDeltaFreeApplications TemplateConversionDeltaFreeCaseSoundness
 TemplateConversionDeltaFreeQuotSoundness TemplateConversionDeltaFreeConstantSoundness TemplateConversionDeltaFreeSteps.
From Equations.Prop Require Import DepElim.
Import TemplateDeltaFreeSource.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfSoundness.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfEvaluator OracleNatSpine.
From MetaRocq.PCUIC Require PCUICGlobalEnv PCUICNatLiteralView.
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
Context (ops : kername -> option op_kind) (ind boolean : inductive) (depth : nat).

(** A literal is read through successors: when the answer is the successor
    of a term that is not a literal, the argument is evaluated in turn.
    [depth] bounds the number of successors crossed. *)
Fixpoint eval_literal (depth : nat) (eval : Ast.Env.context -> Ast.term -> option Ast.term) Γ a
  : option NatLit.natlit :=
 match depth with
 | 0 => None
 | S depth =>
   match eval Γ a with
   | Some w =>
     match read_literal ind w with
     | Some v => Some v
     | None =>
       match w with
       | Ast.tApp (Ast.tConstruct i 1 []) [x] =>
         if eqb i ind then option_map NatLit.succ (eval_literal depth eval Γ x) else None
       | _ => None
       end
     end
   | None => None
   end
 end.

Definition nat_rule (eval : Ast.Env.context -> Ast.term -> option Ast.term) (Γ : Ast.Env.context)
  (w : Ast.term) : rule_answer :=
 match rule_args w with
 | Some (kn, a, b) =>
   match ops kn with
   | Some kind =>
     match eval_literal depth eval Γ a with
     | Some va =>
       match eval_literal depth eval Γ b with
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

Local Abbreviation nat := (literal_nat_type key).
Local Abbreviation lit v := (tNat (mkInd key 0) v).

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

Lemma bare_next_untyped Γ : forall h T, Σ ⨾ Γ ⊢ h : T ->
 trans h = Ast.tConstruct (mkInd key 0) 1 [] -> False.
Proof.
 induction h; intros T typed e; trans_shape e.
 all: lazymatch type of typed with
 | typing _ _ (tUp _ _ _) _ =>
   destruct (PCUICConversionBoundary.inversion_tUp typed) as [inner _]; exact (IHh _ inner e)
 | typing _ _ (tUpA _ _ _) _ =>
   destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & eP & hg & _);
   exact (IHh2 _ hg e)
 | _ => idtac
 end.
 destruct args as [|a0 args]; [|destruct args; cbn in e; discriminate e].
 cbn in e. injection e as -> -> ->.
 destruct (PCUICAlphaAdmissible.inversion_tConstruct typed) as (md' & body' & ctor' & local & declared & instance & inst).
 pose proof (literal_rule_declared_next _ _ view found) as declared0.
 pose proof (dg := declared). pose proof (dg0 := declared0).
 unshelve eapply declared_constructor_to_gen in dg; tea.
 unshelve eapply declared_constructor_to_gen in dg0; tea.
 destruct (PCUICGlobalEnv.declared_constructor_inj dg dg0) as [? [? ?]]. subst md' body' ctor'.
 clear dg dg0.
 pose proof view.(literal_rule_header _ _) as header.
 destruct header as [_ [_ [params _]]].
 pose proof view.(literal_rule_next_view _ _) as field.
 destruct field as [d args no_body _ _].
 unfold cstr_telescope in inst. rewrite params, args in inst.
 destruct d as [na bo A sd]. cbn in no_body. subst bo. cbn in inst.
 inversion inst.
Qed.

Lemma successor_source Γ : forall t x, Σ ⨾ Γ ⊢ t : nat ->
 trans t = Ast.tApp (Ast.tConstruct (mkInd key 0) 1 []) [x] ->
 ∥ ∑ x0, (Σ ⨾ Γ ⊢ x0 : nat) × (trans x0 = x) ∥.
Proof.
 intros t x typed e. pose proof (local := typing_wf_local typed).
 destruct (PCUICAnnotatedTypingUnique.typing_head_chain typed) as [H [head ch]].
 destruct t; trans_shape e.
 all: lazymatch type of typed with
 | typing _ _ (tUp _ _ _) _ =>
   exfalso; destruct (PCUICConversionBoundary.inversion_tUp typed) as [_ [ws _]];
   inversion head; subst;
   exact (TemplateConversionSimulation.chain_sort_inductive_absurd wfΣ hInj hNorm local ws ch)
 | typing _ _ (tUpA _ _ _) _ =>
   exfalso; destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & eP & hg & hP & hc & ws' & ls & hU);
   inversion head; subst; cbn in ch, hU;
   exact (PCUICChainCollapse.chain_prod_ind_absurd wfΣ hNorm hInj hU ch)
 | typing _ _ (tApp _ _ _ _ _ _ _) _ =>
   exfalso;
   destruct (mkApps_last_inv _ _ (Ast.tConstruct (mkInd key 0) 1 []) [x] (trans_not_empty_app _) eq_refl e) as [l' [el ef]];
   destruct l' as [|y l']; [|destruct l'; discriminate el];
   destruct (PCUICAlphaAdmissible.inversion_tApp typed) as [hj [hB [hf ha]]];
   exact (bare_next_untyped Γ _ _ hf ef)
 | _ => idtac
 end.
 destruct args as [|a0 args]; [discriminate e|]. cbn in e.
   injection e as ei ek eu ex eargs. destruct args; [|discriminate eargs]. clear eargs. subst.
   destruct (PCUICAlphaAdmissible.inversion_tConstruct typed) as (md' & body' & ctor' & _ & declared & instance & inst).
   pose proof (literal_rule_declared_next _ _ view found) as declared0.
   pose proof (dg := declared). pose proof (dg0 := declared0).
   unshelve eapply declared_constructor_to_gen in dg; tea.
   unshelve eapply declared_constructor_to_gen in dg0; tea.
   destruct (PCUICGlobalEnv.declared_constructor_inj dg dg0) as [? [? ?]]. subst md' body' ctor'.
   clear dg dg0.
   pose proof view.(literal_rule_header _ _) as header.
   destruct header as [_ [_ [params _]]].
   pose proof view.(literal_rule_next_view _ _) as field.
   destruct field as [d args no_body indices self].
   destruct d as [na bo A sd]; cbn in no_body, self, args; subst bo.
   pose proof (PCUICConversionBoundary.conv_boundary_cstr_telescope (wfΣ := wfΣ) local declared instance) as fields.
   unfold cstr_telescope in fields, inst. rewrite params, args in fields, inst.
   change (wf_local Σ (Γ ,, vass na sd@[[]] A@[[]])) in fields.
   destruct (All_local_env_tip fields).2 as [_ [s [sorted _]]].
   change (ctx_inst (typing Σ) Γ [a0] [vass na sd@[[]] A@[[]]]) in inst.
   inversion inst; subst. constructor. exists a0. split; [|reflexivity].
   exact (PCUICNatLiteralView.literal_self_argument_back Γ key _
     (literal_self_instance key A self []) _ a0 sorted ltac:(eassumption)).
Qed.

Lemma eval_literal_sound eval : eval_sound (Σ := Σ) eval -> forall depth Γ a0 v,
 Σ ⨾ Γ ⊢ a0 : nat -> eval_literal (mkInd key 0) depth eval (trans_local Γ) (trans a0) = Some v ->
 ∥ Σ ⨾ Γ ⊢ a0 ≡ lit v : nat ∥.
Proof.
 intros sound depth. induction depth as [|depth ih]; intros Γ a0 v typed evaluated; [discriminate evaluated|].
 cbn [eval_literal] in evaluated.
 destruct (eval (trans_local Γ) (trans a0)) as [w|] eqn:answer; [|discriminate].
 pose proof (local := typing_wf_local typed).
 pose proof (sorted := literal_rule_type_typing Γ key md view local found).
 destruct (proj1 (sound (trans_local Γ) (trans a0)) Γ a0 _ _ eq_refl eq_refl typed sorted eq_refl w answer)
   as [[t0 [e conversion]]].
 pose proof (typed0 := (conv_typing wfΣ _ _ _ _ conversion).2).
 pose proof (closed := typing_closed_context (wfΣ := wfΣ) typed).
 destruct (read_literal (mkInd key 0) w) as [v'|] eqn:read.
 - injection evaluated as ->.
   pose proof (canonical := literal_rule_conversion wfΣ Γ key md view v local found).
   destruct (conv_typing wfΣ _ _ _ _ canonical) as [typed_lit typed_view].
   destruct (read_literal_inv _ _ _ read) as [shape|shape].
   + destruct (coherent Γ t0 (lit v) nat ltac:(rewrite e; exact shape) typed0 typed_lit) as [same].
     constructor. exact (conv_Trans _ _ _ _ _ _ _ closed conversion same).
   + destruct (coherent Γ t0 (nat_literal_view (mkInd key 0) v) nat
       ltac:(rewrite e, trans_nat_literal_view; exact shape) typed0 typed_view) as [same].
     constructor. refine (conv_Trans _ _ _ _ _ _ _ closed conversion _).
     refine (conv_Trans _ _ _ _ _ _ _ closed same _). apply conv_Sym. exact canonical.
 - repeat match type of evaluated with context [match ?x with _ => _ end] =>
     destruct x eqn:?; try discriminate evaluated end.
   match goal with h : eqb ?i _ = true |- _ => apply (@eqb_eq inductive _ i) in h; subst i end.
   destruct (successor_source Γ t0 _ typed0 e) as [[x0 [typedx ex]]]. subst.
   match type of evaluated with option_map _ ?r = _ => destruct r as [p|] eqn:inner; [|discriminate evaluated] end.
   cbn in evaluated. injection evaluated as <-.
   destruct (ih Γ x0 p typedx inner) as [cx].
   pose proof (next := arithmetic_successor_congruence wfΣ view found Γ _ _ cx).
   pose proof (typed_next := (conv_typing wfΣ _ _ _ _ next).1).
   destruct (coherent Γ t0 (literal_nat_next key x0) nat ltac:(rewrite e; reflexivity) typed0 typed_next) as [same].
   pose proof (canonical := literal_rule_conversion wfΣ Γ key md view (NatLit.succ p) local found).
   unfold nat_literal_view in canonical. rewrite NatLit.pred_view_succ in canonical.
   constructor. refine (conv_Trans _ _ _ _ _ _ _ closed conversion _).
   refine (conv_Trans _ _ _ _ _ _ _ closed same _).
   refine (conv_Trans _ _ _ _ _ _ _ closed next _). apply conv_Sym. exact canonical.
Qed.

Theorem nat_rule_sound_with_bool ops depth :
 (forall kn f, ops kn = Some (op_bool f) ->
   ∥ ∑ bmd, literal_block_view NatRegistration.LiteralBool boolean bmd *
     (lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) ∥) ->
 ops_registered ops ->
 rule_sound (Σ := Σ) (nat_rule ops (mkInd key 0) (mkInd boolean 0) depth).
Proof.
 intros bool_view registered eval sound Γ t w relevant e. unfold nat_rule.
 destruct (rule_args w) as [[[kn a] b]|] eqn:args; [|exact I].
 apply rule_args_inv in args.
 destruct (ops kn) as [kind|] eqn:op; [|exact I].
 destruct (eval_literal _ depth eval (trans_local Γ) a) as [va|] eqn:left; [|exact I].
 destruct (eval_literal _ depth eval (trans_local Γ) b) as [vb|] eqn:right; [|exact I].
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
   destruct (eval_literal_sound eval sound depth Γ a0 va ta left) as [ca].
   destruct (eval_literal_sound eval sound depth Γ b0 vb tb right) as [cb].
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
 - destruct (bool_view kn f op) as [[bool_body [bool_view_found bool_lookup]]].
   destruct (binary_spine wfΣ hInj hNorm key boolean Γ (Ast.tConst kn []) eq_refl I
     (head boolean _ (function Γ local) eq_refl) t [a; b] T typed e) as [[[a0 [b0 [ta [ea [tb eb]]]]] ch]].
   subst a b.
   destruct (eval_literal_sound eval sound depth Γ a0 va ta left) as [ca].
   destruct (eval_literal_sound eval sound depth Γ b0 vb tb right) as [cb].
   destruct (calls Γ local va vb r computed) as [numeric].
   pose proof (congruence := arithmetic_boolean_call_congruence wfΣ view found bool_view_found bool_lookup Γ _ _ _ _ _ (function Γ local) ca cb).
   pose proof (call := (conv_typing wfΣ _ _ _ _ congruence).1).
   pose proof (callT := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym ch) call).
   destruct (coherent Γ t (arithmetic_boolean_call key boolean (tConst kn []) a0 b0) T ltac:(rewrite e; reflexivity) typed callT) as [same].
   pose proof (total := conv_Trans _ _ _ _ _ _ _ closed congruence numeric).
   pose proof (totalT := conv_at wfΣ _ _ _ _ _ total callT).
   intros A typedA. constructor. exists (arithmetic_boolean boolean r). split; [destruct r; reflexivity|].
   exact (conv_at wfΣ _ _ _ _ _ (conv_Trans _ _ _ _ _ _ _ closed same totalT) typedA).
Qed.

Theorem nat_rule_sound ops depth : ops_registered ops ->
 rule_sound (Σ := Σ) (nat_rule ops (mkInd key 0) (mkInd boolean 0) depth).
Proof.
  apply nat_rule_sound_with_bool.
  intros kn f registered. constructor. exists bmd. exact (bview, bfound).
Qed.

End Soundness.
