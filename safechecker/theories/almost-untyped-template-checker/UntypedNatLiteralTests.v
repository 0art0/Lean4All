(** Compact negative comparisons must not walk the Peano constructor spine.
    These operational controls use the completed Nat metadata fixture. The
    source-typing justification for binary rejection is proved separately by
    [native_disjoint_unrelated]; no registration oracle is assumed here. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst NatLit.
From MetaRocq.PCUIC Require Import PCUICNatRegistrationTests.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICNatRegistrationBridgeTests
 TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateConversionTestFixtures.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import NArith.

Definition binary_nat_family := mkInd nr_nat 0.
Definition binary_nat_large := NatLit.of_N (N.pow 2 4096).
Definition binary_nat_next := NatLit.of_N (N.succ (NatLit.to_N binary_nat_large)).
Definition binary_nat_left := Ast.tNat binary_nat_family binary_nat_large.
Definition binary_nat_right := Ast.tNat binary_nat_family binary_nat_next.

Section AnyDriver.
Context `{driver : template_split_driver tr_declarations template_exact_universes}.

(** This equality is stronger than termination: the entire reference step is
    a return node, with zero inference, WHNF or recursive comparison calls. *)
Example huge_reference_step_no_requests :
 @Untyped.step tr_declarations template_exact_universes driver
   (untyped_conv [] binary_nat_left binary_nat_right) = o_ret (Some false).
Proof. vm_compute. reflexivity. Qed.

Example huge_reference_step_reverse_no_requests :
 @Untyped.step tr_declarations template_exact_universes driver
   (untyped_conv [] binary_nat_right binary_nat_left) = o_ret (Some false).
Proof. vm_compute. reflexivity. Qed.

Example huge_equal_reference_step_no_requests :
 @Untyped.step tr_declarations template_exact_universes driver
   (untyped_conv [] binary_nat_left binary_nat_left) = o_ret (Some true).
Proof. vm_compute. reflexivity. Qed.

Example huge_reference_rejects :
 @untyped_reference_conversion tr_declarations template_exact_universes driver []
   binary_nat_left binary_nat_right ↦ Some false.
Proof.
 apply untyped_graph_value. unfold graph.
 rewrite huge_reference_step_no_requests. constructor.
Qed.

(** Even an arbitrary argument oracle is never run for this compact pair. *)
Example huge_recursive_probe_constant argument_compare :
 @UntypedRecursive.probe_with tr_declarations template_exact_universes driver
   argument_compare [] binary_nat_left binary_nat_right = p_ret None.
Proof. vm_compute. reflexivity. Qed.

(** The recursive entry bypasses both proposal oracles for this pair. *)
Example huge_recursive_step_no_requests argument_compare :
 @UntypedRecursive.step_with tr_declarations template_exact_universes driver
   argument_compare (untyped_conv [] binary_nat_left binary_nat_right) =
 o_ret (Some false).
Proof. vm_compute. reflexivity. Qed.

Example huge_recursive_with_rejects argument_compare :
 @untyped_recursive_conversion_with tr_declarations template_exact_universes driver
   argument_compare [] binary_nat_left binary_nat_right ↦ Some false.
Proof.
 apply untyped_recursive_graph_value_with.
 unfold graph. rewrite huge_recursive_step_no_requests. constructor.
Qed.

Example huge_public_recursive_rejects :
 @untyped_conversion tr_declarations template_exact_universes driver []
   binary_nat_left binary_nat_right ↦ Some false.
Proof.
 unfold untyped_conversion, untyped_recursive_conversion.
 apply huge_recursive_with_rejects.
Qed.
End AnyDriver.
