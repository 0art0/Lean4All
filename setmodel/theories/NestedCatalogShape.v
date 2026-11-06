(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedEnvironmentCatalog NestedCompositionalOpening
 NestedCompositionalShape NestedGenericPositivity NestedParameterViews.
Section Catalog.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body) (recorded : inductive -> option nat).
Lemma environment_catalog_nullary ind u uniform op : environment_catalog Σ owner md recorded ind u uniform = Some op ->
 container_operator_nullary generic_reduction_abstraction Σ owner md ind u uniform op.
Proof. apply catalog_operators_nullary. Qed.
Theorem environment_catalog_view_nullary v base :
 registered_active_view _ Σ owner md (environment_catalog Σ owner md recorded) base v ->
 forall heads shift, incl base heads ->
 nullary_expanded_field (open_compositional_view _ Σ owner md (environment_catalog Σ owner md recorded) heads shift v).
Proof. apply open_compositional_view_nullary. exact environment_catalog_nullary. Qed.
End Catalog.
