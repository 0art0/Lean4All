# Locally nameless environment completeness

`TemplateLNEnvironment.check_environment_complete_accepts` proves general
`SProp` acceptance for the complete environment checker. Its statement takes
the existing mathematical and guard hypotheses directly. The complete checker
uses the reference type comparator at sorted neutral leaves. LN head exposure,
singleton contraction, sorted product comparison and the verified cache
remain on the execution path. [Environment checker](../safechecker/theories/template-typechecker/TemplateLNEnvironment.v)

`TemplateLNReferenceLeaves` replays counted split comparisons in the selected
LN context. After product domains agree, it replays the right codomain under
the left binder. At a neutral leaf it closes both operands at the current
context length and proves the reference verdict agrees with the counted one.
The resulting sorted, head and cumulative contracts supply the prefix checks
used by the environment induction. [Conversion proof](../safechecker/theories/template-typechecker/TemplateLNReferenceLeaves.v)

## Earlier work on the all-LN comparator

The work below concerns the separately callable comparator that executes
neutral leaves using the LN value worker. Its general termination remains a
separate question.

The checker opens both case branches in the telescope instantiated with the left parameters. A right operand can expose a different weak head and encounter a singleton guard there. In the checked count regression the split comparison takes 15 reference steps, the target head 51, and its guard 41. The guard count decreases from the target head, while the enclosing source count cannot justify entry into that head. Use the actual target context and its retained certificates. [Conversion regressions](../safechecker/theories/template-typechecker/TemplateLNConversionTests.v)

`case_definition_operand_decreases` reconstructs a target operand from a certified prefix ending at a relevant local definition. The source allowance pays for the prefix, and the left telescope certificate pays for unfolding the selected definition. The branch provider now also inspects the actual retained target trace. The regression `stored_function_branch_discharges_the_definition_residual` proves that *every* stopped trace for its stored-function application finds the selected variable within the original right certificate’s allowance. Two executable regressions check the complete LN case comparison, the opened branch’s reduction through the selected telescope, and the exact sorted guard verdict. For dependent motives, `sorted_value_carrier_form` derives the stripped carrier’s sort from typing. [Kernel proof](../safechecker/theories/template-typechecker/TemplateLNKernelConversion.v)

For dependent motives, `runtime_ranked_case_definition_motives` also inspects a stopped reduction in the selected telescope. It charges every step and its guard evidence to the original right motive certificate until it reaches a stored definition. `runtime_ranked_case_motive_paths` splits a pair of syntactic products, preserving the original right domain and codomain certificates. Agreement of the domains transports the right codomain under the left binder. A remaining `case_motive_path_pending` identifies a leaf and retains the actual child certificate size at each split. The stored-function regressions rule out this residual for a selected body with a certified canonical head and a carrier reducing to a sort, including when the application occurs under a product binder.

`ranked_sorted_neutral_stop` bounds the stopping witness for an application headed by a local variable at two nodes. Converting its value endpoint to a type can cost one extra node. The discarded carrier-reduction certificate pays for that node in `ranked_sort_value_smaller`, which preserves strict decrease for the entire type request.

## Accessibility across case telescopes

`kernel_insertion_accessibility` transports accessibility of actual checker calls in both directions under insertion. The proof covers ordinary comparisons, sorted comparisons and exposure. It reflects completed child graphs to identify replies before following continuations. `reached_guard_call_path` recovers the recursive-call path from the original exposure to a particular guard, including intervening accepting contractions.

Two executions can read different local definitions before meeting at a common outer head. `replay_accessibility_across_telescopes` transports accessibility once their accepted singleton prefixes and ordinary reductions reach the respective weakenings of that head. `replay_exposure_across_telescopes` also transfers an observed result. The regression `changed_telescope_guard_reaches_a_shared_sort` checks this convergence in the 15/41-call example. Only the target executes the nested guard. Each accepting prefix requires its own observed verdict. Conversely, `convertible_stored_products_have_distinct_outer_heads` checks two stored products that the sorted checker accepts. Their codomains differ by a beta-redex. Both exposures stop at the respective products, and the proof rules out every shared outer head.

`prepared_guard_in_shorter_telescope` reflects a guard prepared at a weakened outer head back below the inserted fields, including any proof fields opened by preparation. Both the exact sorted verdict and accessibility transfer. In the runtime bridge, `sorted_guard_drop_definitions` substitutes and removes consecutive unused definitions from a reached guard, preserving both operand typings and the counted answer’s chain criterion. The remaining exact verdict may be proved in that shorter context. `guard_replay_keeps_the_referenced_definition` checks that strengthening stops at the definition read by an operand.

## Sorted comparison under different product binders

`encoded_prefix_comparison_from_sorted_neutral_leaves` reduces prefix comparison to the neutral worker at two exposed heads. Its proof inducts on the number of calls in the reference sorted comparison. A product domain uses a strictly smaller call. Once its comparison accepts, `split_comparison_context_assumption` relates the right reference binder to the selected left binder, even when the two domain types have different erasures. The codomain uses its own strictly smaller call under that relation. The same induction pays for sorted guards encountered while exposing either operand. This resolves the product step in the split-context proof. The older diagonal proof retains its `counted_product_context_progress` premise.

For the changed-case-telescope route, `ranked_sorted_progress_or_wait` now recurses through exposed products to arbitrary depth. It reconstructs the left product's normal form from the normalized domain and codomain and proves equality of core sizes with the original certificate. Each child is strictly smaller. A pending path ends at a blocked exposure or a pair of nonrigid heads other than two products. Each codomain edge retains the domain agreement needed to type the right codomain under the left binder. The executable regression `sorted_dependent_products_compare_under_two_convertible_binders` checks both verdicts under two successive binders with beta-convertible domains.

The split-context route still needs `split_sorted_neutral_leaves`. This asks for execution and acceptance of related inputs by `compare_neutral_step` after head exposure and the shortcut and ready-head checks. The leaf has a smaller measured neutral call and access to smaller sorted comparisons. Its worker can issue ordinary value comparisons, for example on application arguments or case motives in the selected telescope. The regression `sorted_product_reaches_a_value_comparison_of_indices` proves two actual `partial_lt` edges. The product reaches the sorted codomain call under the left binder. That codomain reaches the ordinary value comparison of the two indices. Both depend on that binder, and reaching the codomain requires a successful comparison of unequal domains. Proving termination of the general neutral children is still open. For an immediate subcase, inspect `counted_split_value_exposed_shortcut`. It closes a generic child whose exposed heads pass the shortcut, but its operand helper currently expects `counted_split_comparisons_below`. The available induction hypothesis is `counted_split_sorted_comparisons_below`. The sorted-guard replay used in `counted_split_operand` is a candidate for weakening that helper’s premise.

## Open work for the all-LN comparator

1. **Discharge the guards reached by a semantic task.** `coupled_certified_head_progress_from_reached_guards` and `encoded_prefix_comparison_from_reached_guards` give a second route to the environment theorem. The induction in `coupled_progress_from_large_operand_guards` supplies all smaller semantic tasks to structural comparison, head exposure of both operands, and eta-carrier inference. This includes changed-telescope motives: after parameter agreement, `case_motive_semantic_descent` gives each selected return certificate a strictly smaller normal form than its enclosing case. `infer_queried_carrier_or_wait` records exposures inside the carrier worker and `semantic_eta_carrier_progress` also handles exposure of the carrier it returns.
2. **Use the target head count on the remaining guard.** `large_operand_guard_progress` retains the actual path from the operand to the prepared request, the proof-field extension, the two submitted terms, and a left guard form at least as large as the original semantic task. Ordinary sorted progress has already been tried. The counted guard comparison costs strictly less than the measured target head. This inequality permits induction within that head execution. Constructing the guard comparison may cross into a changed binder or telescope, where the target count can increase. In particular, related parameters need only give convertible substitutions. Their applications can expose distinct heads, or can require the unresolved guard before convergence. The shared-head transfer requires a witness for each accepting step, and typed suffix strengthening stops when an operand uses the newest definition. A proof for these remaining calls is still required; instantiating the new environment bridge with general head progress would be circular.
3. **Distinguish surviving and erased application frames.** In commit `803dd9332`, `surviving_application_guard_verdict` uses the domain and codomain stored by a surviving neutral application to pay for a singleton guard in function position, even when the certificate records a different function and argument. In `advancing_singleton_application_exposes_a_sort` the guard's left operand encounters another singleton, then exposes a product. The outer guard accepts, and applying the returned constant function yields a sort. The regression proves that this prepared request has no ordinary verdict. For any typed application with a singleton in function position, `application_guard_exceeds_a_sort` gives the left guard form a lower bound of three nodes. A final sort has only one. For an unframed sorted singleton, the left guard form still has size one. For a stopped application with a rejected singleton in function position, `stopped_application_guard_core_bound` bounds both guard forms by the application form.
4. **Keep the certificate-size fallback for other calls.** The stored-definition and syntactic-product providers above still give strict decreases in their original runtime budget. For complex neutral endpoints, `SortedNeutralRebuild` proves the extra stopping witness must cost fewer than four nodes for the stationary-sort reconstruction to decrease. A rejected singleton stop costs at least twelve. The semantic motive bound avoids that reconstruction. Changed-telescope branch comparisons still require their own descent argument.
5. **If using the runtime-rank route, close its remaining request families.** Check `runtime_ranked_case_requirements`, `runtime_ranked_neutral_requirements` and `runtime_ranked_value_requirements` against their consumers. Supply the actual carrier inference/exposure and eta-body edges, movable argument and arity edges, and remaining constructor and value comparisons. Use `coupled_certified_head_progress_from_runtime_rank` once those premises are discharged. `coupled_progress_from_certificates` then reuses reference well-founded induction on the left normal form.

## Validating the complete checker

The validation overlay is `/home/rocq4lean/ln-fas-validation`.

```sh
python3 build.py TemplateLNConversionTests Driver
python3 top.py -batch -l HybridSortedAudit.v
python3 top.py -batch -l HybridEnvironmentAudit.v
```

The two audits print the assumptions of the cached sorted comparison theorem
and the public environment acceptance theorem. The environment audit also
prints the full theorem type. The reports in `hybrid-sorted-audit.log` and
`hybrid-environment-audit.log` both match the 34 declarations in
`runtime-bridge-axioms-before.log`. The product regression exercises accepting and
rejecting indexed types under a binder through the actual cached runner.
