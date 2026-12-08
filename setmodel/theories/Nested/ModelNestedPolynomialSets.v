(* Distributed under the terms of the MIT license. *)
(** A parameterized interpretation is needed at every small argument, not
    only at arguments selected by a finite compiler run. Finite constructor
    codes have a small bound before any source environment model is assumed. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint
 NestedPolynomialOpening NestedFiniteTarget ModelNestedPolynomialRealization ModelNestedRose.
Module ModelNestedPolynomialSets (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedPolynomialRealization.ModelNestedPolynomialRealization Z C.
Module Bound := ModelNestedRose.ModelNestedRose Z.
Import L.
Set Default Goal Selector "!".
Lemma polynomial_code_bound n A : A ∈ 𝕍 n ->
 exS ZFSet (fun H => H ∈ 𝕍 n ∧ A ⊂ H ∧
   (forall k, tag k ∈ H) ∧ (forall x y, x ∈ H -> y ∈ H -> ⟨x;y⟩ ∈ H)).
Proof.
 intro small.
 destruct (Bound.union_nat_in_univ n (fun k => setSingl (tag k))) as [T [tags_small tags]].
 - intro k. apply setSingl_sorting,tag_in_univ.
 - destruct (Bound.rose_code_bound n (A ∪ T) (setUnion_typing n small tags_small))
     as [H [bounded [labels [zero [one pairs]]]]].
   exists H. split; [exact bounded|]. split.
   + intros x member. apply labels,inSetUnion. left; exact member.
   + split; [|exact pairs]. intro k. apply labels,inSetUnion. right.
     apply tags. exists k. apply inSetSingl; reflexivity.
Qed.
Lemma polynomial_values_bound A P H fields values :
 (forall a, A a -> a ∈ H) -> (forall a, P a -> a ∈ H) ->
 polynomial_values A P fields values -> all_in (fun a => a ∈ H) values.
Proof.
 intros parameters recursive. induction fields as [|field rest IH] in values |- *;
 destruct values as [|a values]; intros [length each]; cbn.
 - constructor.
 - destruct (eqS_S_0 _ length).
 - constructor.
 - split.
   + have member := each 0 field a eq_refl eq_refl.
     destruct field.(pf_parameter); [apply parameters|apply recursive]; exact member.
   + apply IH. split; [exact (fequal Nat.pred length)|].
     intros q f x found at_value. exact (each (S q) f x found at_value).
Qed.
Lemma polynomial_encoding_bound H :
 tag 0 ∈ H -> (forall x y, x ∈ H -> y ∈ H -> ⟨x;y⟩ ∈ H) ->
 forall values, all_in (fun a => a ∈ H) values -> enc values ∈ H.
Proof.
 intros zero pairs values. induction values as [|a rest IH]; cbn; [intro; exact zero|].
 intros [head tail]. apply pairs; [exact head|exact (IH tail)].
Qed.
Lemma polynomial_lfp_bound templates A H :
 A ⊂ H -> (forall k, tag k ∈ H) ->
 (forall x y, x ∈ H -> y ∈ H -> ⟨x;y⟩ ∈ H) ->
 forall x, nested_lfp (polynomial_operator templates (fun a => a ∈ A)) x -> x ∈ H.
Proof.
 intros labels tags pairs. apply nested_lfp_least.
 intros x [k step]. destruct (nth_error templates k) as [fields|]; [|destruct step].
 destruct step as [values [fit code]]. apply (transpS (fun x => x ∈ H) (sym code)).
 apply pairs; [exact (tags k)|]. apply polynomial_encoding_bound; [exact (tags 0)|exact pairs|].
 exact (polynomial_values_bound _ _ _ _ _ labels (fun _ h => h) fit).
Qed.
Definition polynomial_set n templates A :=
 {x ϵ 𝕍 n ∣ A ∈ 𝕍 n ∧ nested_lfp (polynomial_operator templates (fun a => a ∈ A)) x}.
Lemma polynomial_set_membership n templates A x :
 x ∈ polynomial_set n templates A ↔
 (A ∈ 𝕍 n ∧ nested_lfp (polynomial_operator templates (fun a => a ∈ A)) x).
Proof.
 split; [intro member; exact (sndS (fstS (ZFincomp _ _ _) member))|].
 intros [small member]. apply ZFincomp. split; [|split; assumption].
 destruct (polynomial_code_bound n A small) as [H [bounded [labels [tags pairs]]]].
 exact (ZFuniv_trans _ _ _ (polynomial_lfp_bound templates A H labels tags pairs x member) bounded).
Qed.
Theorem polynomial_set_small n templates A : A ∈ 𝕍 n -> polynomial_set n templates A ∈ 𝕍 n.
Proof.
 intro small. destruct (polynomial_code_bound n A small) as [H [bounded [labels [tags pairs]]]].
 apply (ZFuniv_trans _ _ (𝒫 H)); [|exact (ZFuniv_power _ _ bounded)].
 apply ZFinpower. intros x member.
 exact (polynomial_lfp_bound templates A H labels tags pairs x
   (sndS (fstS (polynomial_set_membership n templates A x) member))).
Qed.
Theorem polynomial_set_universe_independent n m templates A :
 A ∈ 𝕍 n -> A ∈ 𝕍 m -> polynomial_set n templates A ≡ polynomial_set m templates A.
Proof.
 intros small_n small_m. apply ZFext; intros x member.
 - apply polynomial_set_membership. split; [exact small_m|].
   exact (sndS (fstS (polynomial_set_membership n templates A x) member)).
 - apply polynomial_set_membership. split; [exact small_n|].
   exact (sndS (fstS (polynomial_set_membership m templates A x) member)).
Qed.
Theorem polynomial_set_equation n templates A : A ∈ 𝕍 n -> forall x,
 x ∈ polynomial_set n templates A ↔
 polynomial_operator templates (fun a => a ∈ A) (fun a => a ∈ polynomial_set n templates A) x.
Proof.
 intros small x. split.
 - intro member. have step := nested_lfp_unfold _ (polynomial_operator_mono templates _) x
     (sndS (fstS (polynomial_set_membership n templates A x) member)).
   refine (polynomial_operator_mono templates _ _ _ _ x step).
   intros a inside. apply polynomial_set_membership. split; assumption.
 - intro step. apply polynomial_set_membership. split; [exact small|].
   apply nested_lfp_closed; [apply polynomial_operator_mono|].
   refine (polynomial_operator_mono templates _ _ _ _ x step).
   intros a inside. exact (sndS (fstS (polynomial_set_membership n templates A a) inside)).
Qed.
(** Guarded interpretations are small even when their argument is invalid.
    The proof uses a conditional subset of a singleton, not excluded middle. *)
Lemma conditionally_small n S (P : SProp) :
 (forall x, x ∈ S -> P) -> (P -> S ∈ 𝕍 n) -> S ∈ 𝕍 n.
Proof.
 intros inhabited bounded. set (I := {a ϵ oneS ∣ P}).
 assert (index_small : I ∈ 𝕍 n) by (apply setComp_sorting,oneS_in_univ).
 assert (each : forall i, i ∈ I -> S ∈ 𝕍 n).
 { intros i inside. apply bounded. exact (sndS (fstS (ZFincomp _ _ _) inside)). }
 assert (image_small : repl I (fun _ => S) ∈ 𝕍 n).
 { apply repl_in_univ; [exact index_small|exact each]. }
 assert (union_small : ⋃ (repl I (fun _ => S)) ∈ 𝕍 n).
 { apply union_in_univ; [exact image_small|]. intros a inside.
   exact (ZFuniv_trans _ _ _ inside image_small). }
 apply (ZFuniv_trans _ _ (𝒫 (⋃ (repl I (fun _ => S))))); [|apply ZFuniv_power,union_small].
 apply ZFinpower. intros x inside. apply ZFinunion. exists S. split; [|exact inside].
 apply (repl_in I (fun _ => S) ∅). apply ZFincomp. split; [apply empty_in_oneS|exact (inhabited x inside)].
Qed.
Theorem polynomial_set_always_small n templates A : polynomial_set n templates A ∈ 𝕍 n.
Proof.
 apply (conditionally_small n _ (A ∈ 𝕍 n)); [|apply polynomial_set_small].
 intros x member. exact (fstS (fstS (polynomial_set_membership n templates A x) member)).
Qed.
Lemma polynomial_operator_both_mono templates A B P Q : nested_le A B -> nested_le P Q ->
 nested_le (polynomial_operator templates A P) (polynomial_operator templates B Q).
Proof.
 intros parameters recursive x [k step]. exists k.
 destruct (nth_error templates k) as [fields|]; [|exact step].
 destruct step as [values [fit code]]. exists values. split; [|exact code].
 exact (polynomial_values_mono _ _ _ _ _ _ parameters recursive fit).
Qed.
Theorem polynomial_set_covariant n templates A B : B ∈ 𝕍 n -> A ⊂ B ->
 polynomial_set n templates A ⊂ polynomial_set n templates B.
Proof.
 intros small included x member. apply polynomial_set_membership. split; [exact small|].
 have source := sndS (fstS (polynomial_set_membership n templates A x) member).
 refine (nested_container_mono (polynomial_operator templates)
   (polynomial_operator_both_mono templates) _ _ included x source).
Qed.
Theorem polynomial_set_induction n templates A (P : nested_pred ZFSet) :
 (forall x, polynomial_operator templates (fun a => a ∈ A)
   (fun a => a ∈ polynomial_set n templates A ∧ P a) x -> P x) ->
 forall x, x ∈ polynomial_set n templates A -> P x.
Proof.
 intros step x member. destruct (fstS (polynomial_set_membership n templates A x) member) as [small least].
 refine (nested_lfp_ind _ (polynomial_operator_mono templates _) P _ x least).
 intros y fields. apply step. refine (polynomial_operator_mono templates _ _ _ _ y fields).
 intros a [inside predicate]. split; [apply polynomial_set_membership; split; assumption|exact predicate].
Qed.
Theorem completed_polynomial_set {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ)
 (modeled : env_model Σ) target families
 (declared : declared_minductive Σ target (finite_target target families))
 v (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx)))
 parameter self (different : parameter <> self) templates parameter_family family
 (parameter_found : nth_error families parameter = Some parameter_family)
 (found : nth_error families self = Some family)
 (shape : polynomial_copy_shape parameter self templates family) :
 finite_completed Σ target v self ≡
 polynomial_set (lvl (subst_instance_valuation [] v) Sort.type0) templates (finite_completed Σ target v parameter).
Proof.
 have small := finite_completed_family_small Σ wellformed modeled target families declared
   parameter parameter_family parameter_found v valid.
 apply ZFext; intros x member.
 all: have copy := completed_polynomial_copy Σ modeled target families declared v valid
   parameter self different templates family found shape x.
 - apply polynomial_set_membership. split; [exact small|exact (fstS copy member)].
 - exact (sndS copy (sndS (fstS (polynomial_set_membership _ _ _ x) member))).
Qed.
End ModelNestedPolynomialSets.
