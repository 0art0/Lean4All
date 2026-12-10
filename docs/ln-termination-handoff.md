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

The split-context route still needs `split_sorted_neutral_leaves`. This asks for execution and acceptance of related inputs by `compare_neutral_step` after head exposure and the shortcut and ready-head checks. The leaf has a smaller measured neutral call and access to smaller sorted comparisons. Its worker can issue ordinary value comparisons, for example on application arguments or case motives in the selected telescope. The regression `sorted_product_reaches_a_value_comparison_of_indices` proves two actual `partial_lt` edges. The product reaches the sorted codomain call under the left binder. That codomain reaches the ordinary value comparison of the two indices. Both depend on that binder, and reaching the codomain requires a successful comparison of unequal domains. Proving termination of the general neutral children is still open. `counted_split_value_exposed_shortcut` now needs only smaller sorted calls. Its operand proof uses `split_context_sorted_guard_replay` to replay the guards at each exposed head. The older generic operand interface follows by restricting its hypothesis to sorted calls.

## A recursive-call order under context change

`bounded_call_depth` gives a uniform natural-number bound on the depth of actual `partial_lt` calls, including a continuation only when its preceding reply has a graph. `graph_bounds_call_depth` derives such a bound from an observed execution. `call_after_context_change` permits depth-preserving changes before and after a strict recursive call. It is well-founded and applies to generic comparisons, sorted comparisons, and head exposures. `contextual_call_lt` places a semantic allowance before this operational component in a lexicographic order. `selected_motive_call_decreases` proves that comparing the motives in the selected left telescope decreases the maximum core size of the two parent neutral case forms. It uses rebuilt motive certificates in the actual context of the comparison. `selected_branch_call_decreases` gives the same strict decrease for generic branch-body comparisons under the selected left fields, given typing and bridges to the two original branch contexts.

`kernel_insertion_call_depth` proves that every bound is preserved under context insertion. `exposure_call_depth_across_telescopes` proves the same result for two possibly different ordinary prefixes that reach weakenings of a common outer head. A singleton prefix can add recursive calls before it reaches that head. `changed_telescope_adds_an_ln_guard_call` checks that the source has depth bound one, while unfolding the changed definition on the target issues a sorted guard request and violates that bound.

The selected motive and branch descent lemmas also construct fresh reference work in the selected telescope. The motive work is for sorted comparison. The branch work is for generic value comparison, with a chain relating the two carriers. Both include the exact acceptance criterion. `counted_target_first_guard` combines the observed ordinary prefix and successful guard preparation with a certified target head task. It identifies an actual LN recursive edge and gives the guard strictly smaller reference work than the target head, before any LN guard reply is known. `counted_target_head_replay` reconstructs the executable LN exposure once exact observations are available for the smaller sorted comparisons.

`domain_from_contextual_calls` builds an execution graph if a typed invariant covers every reached recursive call and supplies the local definedness witnesses. `exposure_local_guards_ready` supplies those witnesses for typed relevant head exposure using ordinary head reduction. The target head count supplies a local decrease. A global invariant must also account for a generic comparison that exposes a carrier the corresponding reference comparison never inspects. `generic_comparison_reaches_the_nested_carrier_guard` proves both actual LN call edges from the generic comparison to the carrier exposure and from there to the sorted guard. The counts in `nested_singleton_carrier_guard_exceeds_sorted_comparison_work` are 11 for the reference comparison and 41 for the guard, in the same context. Starting a fresh count at that carrier exposure requires an independent decrease at the transition.

For a certified neutral operand, `ranked_neutral_carrier_calls` charges carrier exposure to the combined size of its retained neutral and carrier certificates. The principal reader attaches a strictly smaller typed head task to each exposure it makes during application and projection carrier inference. Following the inferred result through a continuation uses the witnessed replies to distinguish these internal calls from requests issued after inference. The returned principal carrier also has its own strictly smaller head task. `comparison_queries_returned_carrier` identifies that last exposure as an actual recursive edge of generic comparison when ordinary dispatch reaches it.

`ranked_rebased_neutral_carrier_calls` transfers the carrier bound to the actual inference in a ranked target context when the base declaration types agree and smaller certified head queries can be replayed there. The fallback carrier proof consumes this annotated execution. Each internal call retains its target request and reply and a smaller source certificate.

`selected_eta_body_calls_decrease` normalizes the optimized eta bodies under the actual binder selected by LN. The new forms are strictly smaller than the original function forms. Their typed comparison has a fresh reference work witness. `comparison_calls_selected_eta` connects the body comparison to the original generic request, both when carrier inference returns a product and when a carrier exposure finds it. The regression `generic_comparison_reaches_eta_bodies_under_the_selected_binder` checks both call paths.

On `ln-sprop-well-founded`, `TemplateLNConversionTests` and `Driver` pass in the validation overlay. See `context-fresh-final.log` for the build and `context-fresh-audit.log` for the assumptions of the call-order and target-count results. The order and graph-construction lemmas are closed under the global context. The typed results use only baseline assumptions. The carrier-call checkpoint passed the same build and assumptions check. See `carrier-order-final.log` and `carrier-order-audit.log`. The rebased carrier and selected eta-body proofs use only baseline assumptions as well. See `carrier-eta-final.log` and `carrier-eta-audit.log`. The spine and declared-telescope call proofs passed the same checks. See `spine-order-final.log` and `spine-order-audit.log`.

`ranked_ordinary_neutral_spine_calls`, `ranked_declared_walk_with_calls` and
`ranked_ordinary_inductive_calls` recover smaller retained certificates for
actual neutral application and ordinary inductive index calls. A generic
argument call also retains the carrier chain in the target context.
`ranked_spine_value_call_work` uses that evidence to obtain fresh typed
reference work for the actual argument in that context. The first call
needs no argument reply. Subsequent calls use the earlier accepting replies
already carried by the call edge to type the dependent arguments.
`neutral_application_reaches_its_second_argument_comparison` checks this
continuation in the actual worker.

For a measured exposure, `counted_target_exposure_children` classifies
every actual recursive child. The prepared guard has smaller typed work.
After a witnessed accepting reply and successful contraction, the next
exposure has the same carrier and endpoint with strictly less remaining
work. `counted_target_exposure_domain` constructs the exposure graph from
domains of the sorted guards reachable from it. Reachability uses actual
`partial_lt` paths, including the observed replies needed to enter
continuations. `domain_from_contextual_comparison_calls` incorporates
this result into the global induction criterion. The invariant can pay
for an exposure by supplying its fresh target trace and a smaller state
for each reachable guard. The trace handles the intervening exposure calls.
Ordinary and sorted comparison trees have no local guarded nodes, so this
criterion only requires a decreasing classification of their actual children.
The beta-erasing singleton example also checks the actual edge to exposure
of the contracted application.

The exact counterpart, `exact_from_contextual_comparison_calls`, constructs
an execution with a reply contract. It records that contract at each call
in the actual comparison tree, including continuations after witnessed
replies. For a typed sorted guard, `sorted_reply_exact` requires a Boolean
and acceptance exactly when the submitted types are related by `Chain`.
`counted_target_exposure_exact` uses that criterion to identify each reached
guard's reply with the measured reference trace and recover the exact LN
head. Once the comparison invariant supplies exact replies for typed sorted
requests, `head_progress_from_exact_sorted_replies` gives the certified head
progress required by the all-LN completeness proof. The remaining proof
must establish both descent and local reply preservation for that invariant.

The exposure and comparison readiness proofs passed `TemplateLNConversionTests`
and `Driver`. The assumptions audit found only baseline assumptions.
See `exposure-order-final.log` and `exposure-order-audit.log`.
The exact-reply proofs passed the same build and assumptions check. See
`exact-reply-final.log` and `exact-reply-audit.log`.

## Planning test for repeated context changes

Separate the descent proof at points where normalization certificates are
rebuilt in a selected context. A state retains the request and its evidence
at the last such point, as well as a witness for the current request. Calls
within a segment keep that starting state fixed. A transition that starts a
new segment compares the new starting state with the old one. Include guarded
exposure in the segment and follow a reply continuation only with the
witnessed reply required by `partial_lt`. When using
`exact_from_contextual_comparison_calls`, discharge each reached guard against
the originating comparison as required by its exposure premise.

A sufficient paper argument is a well-founded local order and a
well-founded order on segment starts. For the latter, show that a finite
sequence of local calls followed by a transition to a new segment
strictly decreases from the original segment start. On the extended state,
the lexicographic order then decreases in its local component within a
segment and in its first component when starting a new one. The local
certificate decreases and target trace counts are candidates for the local
order. A common local rank for all supported transitions still has to be
shown.

The test path is a selected motive or branch, a generic comparison in
that telescope, a carrier exposure, a sorted guard, and a second selected
motive or branch reached from the guard comparison. The first selection has
semantic descent, and the fresh target trace pays for each guard within
its exposure. For the second selection, the current case lemmas bound the
child by the normalized forms of its immediate enclosing neutral case.
They give no inequality between those enclosing forms and the semantic
allowance at the start of the segment. Carrier bounds compare retained
derivation sizes and therefore supply no such inequality on their own.
The two numerical counterexamples measure different paths and do not show
that this whole path is realized by one executable example.

Before extending the Rocq induction, prove that a segment ending in a case
selection still has a smaller next starting state. For a first component
based on normal-form core size, let `M` be the maximum of the two operand
form sizes at the old segment start, `G` the maximum at the enclosing
guard case, and `M'` the maximum at the next selected comparison. The case
lemmas give `M' < G`. The missing fact is `M' < M`. One sufficient bridge
would be `G <= M`, but the local lemmas neither establish that inequality
nor require it. A direct proof of `M' < M` could use the specific case
children being compared. A trace built solely from reference work for the
original comparison cannot supply this fact.

There is a restriction on where to look for the second selection. If the
singleton being exposed is unframed and the case itself has a sort as its
carrier, its left guard endpoint erases to a sort. The branch context
weakening of the case's two typings gives a chain from the sort to the
left guard operand. Certified type agreement and
`type_whnf_sort_el_core` identify the stopped head. The right guard head
has a sort as its type, so its erasure is never a lambda. The sorted
residual then finishes with a return for all right head shapes. This
rules out a second selection from that residual. Either guard operand
may still issue recursive requests during exposure. An unframed
singleton with a nonsort carrier, or a singleton under a frame with a
nonsort receiver carrier, still needs a descent argument. The focused
Rocq fixture `SortGuardPlan.v` in the validation directory checks the
typed head restriction and a source extract of `dispatch_residuals`.

The regression `carrier_guard_reaches_a_second_selected_case_motive`
checks the executable path with a nonsort carrier. The first neutral case
comparison selects the left predicate telescope and requests a generic
comparison of two local assumptions. This comparison exposes its carrier,
which has a singleton in function position. The prepared guard compares
two products. The sorted domain comparison of those products compares
two neutral cases and selects the second left predicate telescope. The
test checks both differences in predicate fields and ordinary reduction
of the second right motive by unfolding the selected definition.
Its `partial_lt` witnesses use the observed replies needed to enter
each continuation.

The executable path uses raw syntax. The accompanying lemma
`relative_and_sort_selections_have_equal_core_size` calculates the
bound given PCUIC typing and certificates. For two assumptions typed at
sorts in the first comparison, each retained value form has core size
one. For two motives reducing to stopped sorts at the second selection,
each retained type form has core size one as well. The proof uses
weak-head uniqueness to identify the certified endpoints. Under those
premises, the two maxima are equal. A well-formed PCUIC interpretation
of the concrete executable fixture is still needed to instantiate the
lemma and rule out strict descent for this example. In particular, the
starting comparison must satisfy the typed invariant's carrier premises.
The regression and size lemma checked against the rebuilt kernel in
`TypedShapeSelection.v` in the validation directory.

The certificate calculation for this path is now
`retained_carrier_guard_selected_motives`. A retained relevant value carries
a reduction certificate for its carrier. When the singleton has a retained
guard position in that carrier and both guard heads are products with
stopped case domains, this reduction pays for both guard certificates.
The two domain certificates in turn pay for the two neutral cases. Their
retained children pay for the left predicate telescope and motive and the
original right motive. When a certified prefix reaches a relevant selected
definition within the original right motive's allowance, and the stored
body has a rankable sorted endpoint, the proof reconstructs the right
motive under the selected fields. When the guard context opens only proof
assumptions and definitions, it preserves the initial runtime rank. The
new runtime rank plus both motive certificate sizes is strictly below the
initial rank plus the first value certificate size. This calculation uses
parameter and index agreement, certified heads and lookup evidence. It
requires no execution of the second motive comparison. The concrete raw
regression still needs a typed instance of those premises. General carrier
inference and motive paths without such a prefix remain open.

`retained_carrier_guard_selected_motive_values` gives the certificates
for the generic motive comparison under the same strict inherited
budget. It keeps the rebuilt right motive's value certificate, so this
route can handle a stored body with a neutral endpoint outside
`rankable_sorted_form`. If the left motive's stopped head has no
root lift, its type certificate can be read as a value certificate for
at most four extra nodes. These nodes fit in the budget released
between the carrier reduction and the two stopped domain cases. Typing
uniqueness relates the rebuilt right motive's declared carrier to its
own predicate sort. The theorem obtains fresh measured comparison work
from the two independently sorted motives, with acceptance characterized
by their `Chain`. Its LN replay corollary also uses a chain between the
two predicate sorts to invoke the existing smaller-value observer.
The bounded read of a selected definition on the right is still
required. At a stopped lift on the left, the value rule also needs
stopping evidence inside the endpoint certificate, so the four-node
bound does not cover that case. The focused `MotiveLiftCostFocus.v`
check reconstructs the value with at most four extra nodes plus the
size of its retained stopping certificate. Applying that conversion
in the inherited budget needs a separate bound for this additional
copy of the stop.

`ranked_case_motive_edge_after_scrutinee` also identifies the generic
motive request in the actual neutral-case tail. It uses the observed
acceptance of the scrutinee comparison to enter the continuation and
aligns the encoded context and both operands with the PCUIC motive
typings. This edge uses no reply from the motive comparison.

The kernel and reference leaves compiled in `motive-value-kernel.log`.
`TemplateLNConversionTests` and `Driver` passed in
`motive-value-final.log`. The public assumptions matched the baseline,
and `motive-value-audit.log` reported only baseline assumptions for the
two motive lemmas and the call-edge lemma.

`selected_right_motive_exposure` uses the normalization certificate for
the right motive in the selected left telescope to recover its certified
stopped head and exact LN exposure. It follows the witnessed left exposure
reply to the actual right exposure call. Its remaining premise asks for
exact Boolean replies only for typed sorted guards reachable from that
exposure, with a path back to the generic motive comparison. This result
allows different local definition bodies and arbitrary right motive
reduction. The fresh target work count bounds those guards against the
target head trace. To apply the global induction, each guard still needs
a smaller eligible state relative to the originating comparison.

The kernel and reference leaves compiled in `selected-right-head-kernel.log`.
`TemplateLNConversionTests` and `Driver` passed in
`selected-right-head-final.log`.
`selected-right-head-audit.log` reports only baseline assumptions for the
right operand edge and the selected right motive exposure.

`selected_right_motive_exposure_with_retained_guards` strengthens the
selected-context replay with certificate evidence for both operands of
each reached guard. It follows actual edges through the witnessed left
exposure and accepting singleton replies. Each guard's combined
certificate size is strictly below the right motive's retained type
certificate in the selected context. The opened proof fields preserve
the runtime context rank. This bound is local to the rebuilt right
certificate. Global induction still needs a bound on that certificate
or an independent decrease at the transition into the selected
telescope.

`TemplateLNConversionTests` and `Driver` passed in
`reached-retained-final.log`. `reached-retained-audit.log` records only
baseline assumptions for the two reached-guard results.

The runtime-ranked motive provider can apply the selected-definition
budget directly to head exposure. Even when the rebuilt right value
cannot be converted to a smaller type certificate by
`rankable_sorted_form`, its subject head task and the left type's head
task fit the originating comparison budget. The provider replays both
heads with smaller exact guard observations and discharges rigid head
pairs. Other head pairs and traces without a bounded selected-definition
read still require independent descent. The kernel, conversion tests and Driver passed
in `funded-motive-final.log`. The public theorem and runtime-rank bridge
use only the baseline assumptions (`funded-motive-audit.log`).

The kernel, `TemplateLNConversionTests`, and `Driver` passed in the
validation overlay. See `segment-carrier-final.log` and
`segment-carrier-audit.log` under `ln-fas-validation`. The public
assumptions matched baseline, and the new lemma used only baseline
assumptions.

The measure should include carrier normalization evidence.
`ranked_neutral_value_children` already pays for the stopped neutral and
its inferred carrier certificate from the enclosing value derivation.
Counting only the final carrier form still leaves a gap for framed
guards. The typed lemma
`framed_guard_exceeds_value_and_carrier_core_size` shows that when an
application with a singleton in function position has a sort as its type
and reduces to a sort, its value and final carrier forms each have core
size one. The singleton's left guard form is a product of core size at
least three. The retained reduction derivation can still account for
the guard's operand certificates even when the frame disappears from
the final form.

`selected_definition_retained_heads` gives a shared derivation budget
for exposing a rebuilt operand and its carrier in the selected
telescope. When a certified prefix within the original allowance
reaches a relevant stored definition, the selected telescope pays
for unfolding the definition. The carrier and operand head tasks
come from disjoint parts of the rebuilt value certificate. Their
combined size plus the extended context rank stays strictly below the
original rank, telescope certificate size, and prefix allowance
combined. Both exact head observations then follow from the smaller
typed guard comparisons. Extending this argument to traces without a
bounded prefix to a stored definition remains open.
The full conversion suite, Driver, and the assumptions audit passed.
See `selected-carrier-budget-build.log` and
`selected-carrier-budget-audit.log` in the validation directory.

For a definition read in function position,
`selected_definition_application_prefix` retains the function carrier
task and lifts its certified reduction through the application spine.
The cost of the lifted reduction is the original certificate size plus
the number of arguments times the length of the reduction. Each lifted
step keeps its original certificate, including any singleton guard
evidence. The strict selected-telescope budget for the carrier and
function therefore extends to this prefix with exactly that additional
cost. This accounts for reaching the exposed function under the spine.
The application budget must supply the extra frame cost.
`selected_definition_application_beta_heads` extends the accounting
through a beta step when a retained certificate is available for the
instantiated body applied to the remaining arguments. It adds that
certificate's size and one node for beta plus one node per remaining
argument. The result retains a certificate for the entire application
and strictly bounds its carrier and subject head tasks together.
For an identity body the tail is the argument applied to the remaining
spine. For a body that ignores its binder, the tail is the unlifted
body applied to that spine. When the spine is empty, a certificate
already available in the selected context for the argument or unlifted
body can be reused directly. General dependent substitution
still needs a bound on the instantiated certificate inherited from the
earlier comparison. Even substitution by a relative `tRel i` sends both
indices `0` and `S i` to `i` in the full binder context. The
size-preserving renaming theorem requires an injective map, so this
substitution needs separate certificate evidence.
Validation passed for `TemplateLNConversionTests` and `Driver`
(`retained-beta-final.log`). The assumptions audit found only baseline
assumptions (`retained-beta-audit.log`).

`retained_application_beta_continuation` handles the complementary
case where a relevant application already has a retained normalization
certificate in the selected telescope. It cuts the certified prefix
and framed beta step out of the subject trace. The resulting certificate
types the instantiated body applied to the remaining arguments, with
the same carrier and normal forms. Its size, plus two nodes per removed
step including beta, is bounded by the original certificate size.
This needs no separate normalization of the instantiated body. The
remaining obligation is to obtain a certificate for the application in
the selected telescope within the budget inherited from the earlier
comparison when the used definition changes.
The full conversion regression suite and Driver passed
(`retained-beta-tail-final.log`). Both new results use only baseline
assumptions (`retained-beta-tail-audit.log`).

A structural alternative is to relate segment starts through retained
certificate forests. This requires a representation in which the selected
child can keep its source components and the context support used to
replay them. `origin_forest_components_lower` is a model for lowering two
retained components, but ordinary `ctx_moves` transports typing and
conversion without transporting the size of a certified reduction. The
critical lemma for this alternative would consume a strict part of the old
forest, including support for the changed fields the child uses, and
produce a representation of the actual selected request. That support
has to come from the parent and the witnessed parameter replies. Simply
normalizing in the selected telescope and recording the resulting forest
does not give the requisite decrease. Exact Boolean replies remain a
separate local preservation obligation.

## Open work for the all-LN comparator

1. **Discharge the guards reached by a semantic task.** `coupled_certified_head_progress_from_reached_guards` and `encoded_prefix_comparison_from_reached_guards` give a second route to the environment theorem. The induction in `coupled_progress_from_large_operand_guards` supplies all smaller semantic tasks to structural comparison, head exposure of both operands, and eta-carrier inference. This includes changed-telescope motives: after parameter agreement, `case_motive_semantic_descent` gives each selected return certificate a strictly smaller normal form than its enclosing case. `infer_queried_carrier_or_wait` records exposures inside the carrier worker and `semantic_eta_carrier_progress` also handles exposure of the carrier it returns.
2. **Connect the fresh target counts to the global induction.** `large_operand_guard_progress` retains the actual path from the operand to the prepared request, the proof-field extension, the two submitted terms, and a left guard form at least as large as the original semantic task. Ordinary sorted progress has already been tried. The counted guard comparison costs strictly less than the measured target head, which pays for the guard within that head trace. Selected case motives and branch bodies can start a fresh count after their semantic decrease. A generic comparison can also query a carrier outside its reference trace, even in an unchanged context. The combined order needs to carry the retained certificate budget through that transition and cover the remaining generic neutral children. For relative carriers, `runtime_ranked_relative_carrier` uses the smaller retained declaration context. The new neutral reader bound covers internal application and projection queries and the returned carrier given retained certificates and observations of strictly smaller head tasks. The global invariant still has to make that certificate budget available at every reached comparison and account for the remaining generic neutral children. The selected eta body has semantic descent when the enclosing function certificates and the selected binder views are available.
3. **Distinguish surviving and erased application frames.** In commit `803dd9332`, `surviving_application_guard_verdict` uses the domain and codomain stored by a surviving neutral application to pay for a singleton guard in function position, even when the certificate records a different function and argument. In `advancing_singleton_application_exposes_a_sort` the guard's left operand encounters another singleton, then exposes a product. The outer guard accepts, and applying the returned constant function yields a sort. The regression proves that this prepared request has no ordinary verdict. For any typed application with a singleton in function position, `application_guard_exceeds_a_sort` gives the left guard form a lower bound of three nodes. A final sort has only one. For an unframed sorted singleton, the left guard form still has size one. For a stopped application with a rejected singleton in function position, `stopped_application_guard_core_bound` bounds both guard forms by the application form.
4. **Keep the certificate-size fallback for other calls.** The stored-definition and syntactic-product providers above still give strict decreases in their original runtime budget. For complex neutral endpoints, `SortedNeutralRebuild` proves the extra stopping witness must cost fewer than four nodes for the stationary-sort reconstruction to decrease. A rejected singleton stop costs at least twelve. The semantic motive bound avoids that reconstruction. The semantic branch bound above gives descent once typing and context bridges are available for the selected branch.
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

### Two distinct stored definitions under one selected telescope

`selected_identity_application_budget` handles an application whose
function reduces through one stored definition to the identity lambda
and whose argument reduces through a different stored definition.
The context certificate pays for both retained bodies once, including
the two definition unfoldings. The application spends the two prefix
allowances, one frame node per function step, and one beta node.
The proof constructs a retained application certificate and bounds
its subject and carrier head tasks jointly by that certificate.
`application_operands_have_no_common_head_reduct` proves that the
function and argument of a well-typed application cannot reduce to
the same term. Typing uniqueness would equate the product carrier
with its domain, whose normal-form core size is strictly smaller.
The identity specialization therefore derives the distinct indices
from typing and the two certified prefixes.

`selected_application_contractum_budget` allows an arbitrary lambda
body and trailing application spine. Certified subject reduction
provides typing for the substituted body applied to that spine.
A bounded prefix from this continuation to a selected definition
at an index distinct from the function read then supplies its
retained certificate. The frame surcharge is one node per argument
per function step, and the beta surcharge is one node plus the
length of the trailing spine.

`selected_stored_lambda_application_budget` also covers a read of the
same definition when the function slot stores a syntactic lambda.
The bounded prefix and a single delta step expose the lambda, leaving
the stored body certificate available to fund the beta continuation.
The result still bounds the full application certificate and both
retained head tasks. If exposing the function requires more than this
delta step, the argument needs an independent bound for the longer
function trace or a distinct definition read. Continuations without
a bounded definition read still need an inherited certificate bound.

The private overlay build passed `TemplateLNConversionTests` and
`Driver` (`definition-weights-final.log`). The new theorem uses only
baseline assumptions (`definition-weights-audit.log`).

The generalized contractum budget passed `TemplateLNConversionTests`
and `Driver` (`application-contractum-final.log`). All three audited
lemmas use only baseline assumptions (`application-contractum-audit.log`).

The stored-lambda budget passed `TemplateLNConversionTests` and `Driver`
(`stored-lambda-final.log`). The theorem uses only baseline assumptions
(`stored-lambda-audit.log`).

### Sort continuations without a selected definition read

`retained_syntactic_sort_across_contexts` replays context-independent
beta and zeta steps ending at a sort. The source certificate bounds the
size of the replayed trace and leaves room for the canonical sort
certificate. Typing in the target context validates the replay even
when local definition bodies differ.

`selected_definition_application_sort_budget` uses that bound after beta
reduction of a function reached through a selected definition. Cutting
the prefix and beta step out of the retained source application provides
the source continuation certificate and saves at least two nodes per
removed step. The selected telescope pays for exposing the function
and the inherited source certificate pays for the rebuilt sort
continuation, with explicit costs for framing the function trace and
beta step. The proof requires the source application to reach the same
lambda and the continuation to reach a sort using syntactic steps.
A context-sensitive continuation without a separately funded definition
read still needs a bound.

The private overlay build passed `TemplateLNConversionTests` and `Driver`
(`sort-tail-final.log`). Both new results use only baseline assumptions
(`sort-tail-audit.log`).

### Sort continuations that read changed definitions

`local_sort_replay_prefix` also records local definition reads, including
when the relative is the function of an annotated application spine.
Each read uses the declaration in its own telescope. With `k` pending
arguments, the certified step has size `1 + k` and the trace charges one
further reduction node. Inverting any certified step with a relative
head gives the same size, so the source budget comparison accounts for
the frames as well. The two traces can use different bodies and end at
different sorts.

`retained_local_sort_across_contexts` rebuilds the target certificate
within the retained source certificate size when the target trace's
charge is at most the source trace's charge.
`selected_definition_application_local_sort_budget` uses that replay
after cutting the retained source application at beta. This allows
the continuation to read a changed definition without drawing a
second stored-body certificate from the selected telescope. It still
requires both traces and a proof of the charge inequality. A target
trace with a larger charge still needs budget from the originating
comparison.

The focused `ConvertibleSortCostFocus.v` proof shows that context
conversion alone cannot give the charge inequality. In the source,
`tRel 0` reads a stored sort in a certified reduction of size three.
The target stores the same sort under `n` unused lets. The definition
contexts are convertible, but every certified target reduction to a
stopped head has size at least `3 + 2*n`. The source has a full value
certificate of size at most eleven, while every relevant target value
certificate has size at least `11 + 2*n`. The bound must therefore
account for evidence about the target's stored body.

The private overlay build passed `TemplateLNConversionTests` and `Driver`
(`framed-local-sort-final.log`). Both results use only baseline assumptions
(`framed-local-sort-audit.log`).

### Joint budget for a selected pair of motives

`paired_case_sort_motive_budget` extracts both original motive and
predicate-context certificates from the two neutral cases. It transports
the right motive's typing into the selected left telescope. A source
local replay prefix can end at any term. The retained source trace
bounds the prefix's charge. Given a certified reduction of the right
motive to a sort in the selected telescope, the theorem builds its type
certificate using that endpoint and the transported predicate sort.

The child keeps the selected runtime context and both motive certificates.
The extra replay charge can use the unused part of the left telescope
certificate and the right telescope certificate, which the child no longer
needs. If the size of the certified target reduction plus the selected
context's runtime cost is at most one plus the source prefix charge
and the two telescope certificate sizes,
the joint child budget strictly decreases relative to the two enclosing
case certificates and the initial runtime rank. This allows some target
traces to cost more than their source prefixes. The target needs a
certified reduction to a sort within the joint charge bound. General
head shapes and a proof that arbitrary context changes supply the
required evidence remain open.

The focused `delayed_sort_growth_fits_selected_context` result checks the
charge premise on the target side of the delayed-sort example above. A
source read costs two trace nodes. A target read followed by `n` let
reductions costs `2 + 2*n`. The latter charge plus the target runtime
context cost is at most two plus the target telescope certificate size.
The stored body’s retained trace pays for the extra reductions.

`paired_case_sort_motive_budget_from_definition` derives the charge
inequality when the right motive reaches a relevant definition in the
selected left telescope through a certified prefix of size at most
`S source_cost`. The proof reconstructs a retained value using the
definition’s body certificate. Weak-head endpoint uniqueness then
identifies its subject trace with a trace to the target sort, so the
selected telescope funds the target charge, including work after the
read. A direct reference to the definition has a reflexive prefix and
meets the prefix bound for any source charge. The stored-value
certificate supplies the charged reduction to the target sort.
General motives require a way to fund the target certificate when this
prefix condition fails.

The private overlay build passed `TemplateLNConversionTests` and `Driver`
(`paired-target-final.log`). Both paired budget theorems use only
baseline assumptions (`paired-target-audit.log`).

The private overlay build passed `TemplateLNConversionTests` and `Driver`
(`paired-read-final.log`). The public and new theorem assumptions
passed the baseline audit (`paired-read-audit.log`).

`TemplateLNConversionTests` and `Driver` passed in the private overlay
(`paired-motive-final.log`). The public and new theorem assumptions
passed the baseline audit (`paired-motive-audit.log`).

### Exact generic comparison after a selected definition read

`paired_case_motive_head_budget_from_definition` retains the full rebuilt
right value, including its carrier and stopped endpoint, in the selected
left telescope. The prefix to a relevant definition may use any certified
head rule. Its size must fit the original right motive certificate plus
one. The left telescope's stored body pays for the rest of the right
motive, with no restriction on the resulting head. Smaller exact guard
observations give the LN exposure reply at that head.
`paired_case_motive_expose_with_smaller_guards` uses that budget on the
actual right exposure edge of the selected motive comparison. Each
singleton guard requested while replaying that exposure comes with both
type certificates and a runtime context extended by its proof fields.
Their combined charge is strictly below the originating case-pair
budget, so a smaller exact sorted observation suffices to continue
exposure.
`paired_case_motive_rigid_from_definition` uses that budget for both
exposures. Rigid heads give an exact reply with smaller type observations
alone, regardless of the declared motive sorts or left stopping cost.
For other shapes the result retains the two observed heads.

Each enclosing case certificate has two other certified children even
for empty eliminations. Together with the strict reconstruction bound,
this leaves six nodes to convert the left motive into a value. The
conversion costs up to four nodes when the head stops without a lift.
A stopped lift can also use this budget when its extra stopping
certificate has at most two nodes.
`paired_case_motive_exact_from_definition` then uses smaller generic LN
observations to obtain an exact comparison reply in the selected telescope
when the declared motive sorts are connected by a conversion chain. The
right value keeps its carrier certificate for that comparison. The same
bound tightens the budget used by the retained carrier-guard replay.
`paired_case_motive_exact_from_replayed_definition` derives the prefix
bound from a replay in the selected telescope that costs at most the
retained source prefix. The source prefix can end at any term.
`paired_case_motive_compare_at_body_change` extracts the beta, zeta,
local-read and global-delta prefix from the original right motive's head
certificate.
It keeps the source reduction after the cut, with an exact size equation.
A prefix that replays to a sort yields an exact comparison using smaller
type observations. A changed read belongs to both motive telescopes,
since the base context is shared. Relevance propagates through the
application spine to the selected definition. An unframed changed read
first compares the two observed heads using smaller type observations.
For nonrigid heads it retains both observations and the conditional
comparison using the generic value premises above.
For a framed read, the lemma keeps the prefix in the selected telescope,
the relevant definition, and the original trace after the read with its
exact charge. `replay_retained_carrier_guard_case_motives` applies this
classification inside a retained singleton guard's carrier. It draws on
smaller observations within the enclosing value's budget.

The general descent proof still needs to fund reached guards after framed
reads and other traces with nonsort endpoints. The unframed value argument
requires a small left stopping certificate for lifts and a chain between
the motive sorts.
Repeated context changes still need a global descent invariant.

The focused `convertible_definitions_repeat_application_cost` proof in
`PairedRepeatedReadCost.v` uses convertible contexts that store a sort
identity function, with `n` unused lets around the selected function.
Applying the stored function `k` times has a source reduction certificate
of size `1 + 5*k`. Every certified reduction to a stopped head in the
selected context has size at least `1 + (5 + 3*n)*k`.
`paired_certificates_do_not_bound_expanded_reads` in
`PairedRepeatedBodyCost.v` retains both telescope certificates and both
original value certificates. Their combined size is at most
`fixed + 2*n + 5*k`, with `fixed` independent of `n` and `k`. For
suitable `n` and `k` this sum is strictly below every stopped selected
trace. In `PairedExpandedReadsWithoutGuards.v`, the theorem
`paired_certificates_do_not_bound_expanded_reads_without_guards`
also proves that the selected operand of this same typed example has
no recursive LN exposure descendants.
Reusing the same definition repeats the framed let steps, so an
argument that charges the body delay once needs a way to share the
replay evidence across reads.

`exposure_descendants_after_ordinary_prefix` proves that following an
actual ordinary LN prefix preserves the recursive calls reachable from
exposure. `counted_target_exposure_exact_after_ordinary_prefix` therefore
uses head work and guard evidence for the residual. Each residual guard
is also reachable from the original exposure. The well-founded
comparison bridge `exact_from_contextual_calls_after_ordinary_prefix`
uses the residual certificate while requiring descent from the original
comparison. Repeated ordinary reads can increase the full trace size
without adding recursive guard calls.
When accepted singleton contractions followed by ordinary LN steps reach
a relevant definition in the selected telescope,
`expose_selected_definition_after_accepted_prefix` funds the residual
head and both certificates of each later guard from the telescope alone.
The selected declaration gives the residual its principal type. Each
accepted contraction contributes an actual edge to its continuation,
and ordinary steps preserve its descendant guard requests. The proof
therefore needs no certified reduction of the entire prefix or bound on
its length. The earlier ordinary-prefix result is the specialization
with no singleton contractions. Guards in the prefix still need exact
replies, and residuals other than a selected definition still need an
inherited guard bound.

The focused theorem `selected_definition_first_framed_guard` in
`SelectedFramedGuardFocus.v` covers the first guard in function position.
When the ordinary function and application observations expose the same
case or projection head, adding the application arguments preserves the
guard request. The stored function certificate funds both guard
operands, and the selected telescope funds their runtime context. The
proof places that guard below the actual motive comparison without
charging the application frames. The corollary
`selected_definition_first_framed_guard_reply` in
`SelectedFramedGuardReplyFocus.v` uses that decrease to obtain an exact
reply from smaller type observations. After acceptance and beta, the
telescope can fund the continuation if it reaches a selected definition.
`expose_framed_selected_definition_with_selected_continuation` in
`FramedSelectedContinuationFocus.v` combines these steps. It derives
the first guard reply from smaller type observations. When the guard
rejects or the plan has no reduct, exposure returns the ordinary head.
When the plan contracts and the ordinary continuation reaches a
selected definition, the same telescope budget suffices for exact
exposure. An arbitrary instantiated body still needs an inherited
guard bound.

`expose_second_selected_motive_below_original` in
`NestedReducedCaseDefinitionFocus.v` carries a previously funded guard
pair through another telescope selection. When the two guard product
domains reduce to stopped cases, their retained certificates supply
the case typings and the selected telescope. If the second motive's
accepted singleton prefix and ordinary suffix end at a selected definition, its
later guards are strictly below the original allowance. Their actual
paths compose through the second motive to the original request. The
proof assumes the first guard pair already fits that allowance and
that the second motive call has been reached.

The selected motive provider uses this distinction when the right head
is reachable using ordinary guard replies. The retained left certificate
and selected runtime context fund the left head. Typed right exposure
supplies the stopped head and its conversion without charging the right
trace to the original pair. Rigid heads then give exact comparison. This
covers arbitrarily long ordinary prefixes to a sort, including the
repeated-read example, and other right endpoints that give rigid replies.
When both exposed heads are products, the provider recurses on the
domain and, after domain agreement, on the codomain under the left
binder. The retained left product pays for both children and the added
binder rank. The right motive and its product children can therefore use
ordinary replay even when no bound on their expanded traces is available.
The repeated-selection regression checks that the same singleton guard
remains a child when a beta step precedes its receiver. It also checks
that the guard is a descendant after an accepting singleton contraction
in function position followed by beta.

### Reusing a retained beta continuation

`expose_retained_beta_continuation` covers a selected execution that
reaches the quoted contractum from the original application. It cuts the
original value certificate at the framed beta step and uses the
remaining head task to fund both operands of every later singleton
guard. Actual guard paths compose through the accepted singleton
prefix, the ordinary suffix and the right exposure edge. The original
application certificate and the selected runtime rank supply the
budget.

`expose_ranked_rebased_on_reached_reads` permits replay of that head
task across contexts that agree on the relative reads reached by its
source oracle graph. Typing transport is still required in both
directions, and the proof transports guard evidence separately.
An execution that reaches a different contractum or reads a changed
body after beta still needs a strictly smaller certificate or other
inherited support.

A retained motive type certificate can also fund the continuation directly.
`expose_retained_type_continuation` cuts its certified head reduction at the
contractum using weak-head step uniqueness and reuses the original stopping
certificate. The source certificate supplies the residual typing and the
strict guard budget. The selected LN execution supplies the path to the
residual through accepted singleton contractions and agreement of ordinary
head observations. Replay requires agreement on the local reads it needs.
This route applies to any certified prefix of the retained motive, including
a framed beta step.

`ordinary_after_local_sort_replay_prefix` proves that replay of a typed
beta, zeta, local-definition, or global-delta prefix preserves ordinary
LN head observations. Local and global reads may occur under application
frames. `expose_shared_replay_continuation` reuses the source motive's
certificate when a retained prefix and a selected execution reach terms
with the same erasure and the selected prefix preserves ordinary head
observations. The source certificate supplies the budget. The contexts
must agree on the local reads reached by the residual task.

`expose_shared_beta_argument` specializes this to two lambda bodies whose beta and zeta
prefixes reach their bound variable. Substitution preserves each prefix's
cost, including steps under application frames. The source prefix cuts the
retained application at the supplied argument. The selected prefix gives
the same ordinary LN head observations as that argument, even when LN
batches beta steps. The retained argument task bounds the guard operands
reached from the original selected comparison, provided the contexts agree
on the local reads reached by that task.

`expose_funded_residual_below_request` applies retained replay below any
witnessed exposure in the LN call graph, including a generic carrier.
`expose_retained_value_carrier_below_request` uses the carrier task
already present in a relevant value certificate. When the reached carrier
has the same ordinary head observations as that retained type and its
reached local reads agree, the value certificate pays for its recursive
guards.
`expose_second_retained_motive_below_original` carries a retained
continuation through a second telescope selection. Starting from a funded
guard pair whose product domains expose neutral cases, each side retains
its own telescope and motive with a combined size strictly below that
side's guard certificate. The left case funds the selected runtime
extension. The right certificate can stay in a distinct source context,
with typing transport in both directions. When the selected execution
agrees on ordinary head observations and reached reads, the original
right motive funds the residual. When it reaches a relevant definition
in the selected telescope, that telescope funds the residual directly. In either case
the later guards have actual paths to the original request and stay
below its allowance.

`exact_from_contextual_calls_with_exposure_replay` lets the contextual
induction use either retained exposure replay or the counted reference
trace used as proof evidence. `funded_residual_exposure_graph` connects
the retained task to that induction. It turns a strict budget for each
reached guard pair into contextual descent and uses the induction reply
to replay the exposure. The caller still has to establish eligibility
for those guards and supply retained support for each exposure it
chooses to replay.

The principal carrier reader can retain the result and supporting
certificate of each internal exposure before the LN worker answers it.
`comparison_replays_carrier_inference` follows that annotation after
the generic comparison has reached plain-head dispatch. It obtains
each reply at an actual recursive edge and uses the observed reply
to reach the continuation. `funded_neutral_carrier_calls` uses the
retained neutral and carrier certificates to pay for the guards of
each internal exposure and of the returned carrier, when dispatch
requests its head. All of these guard budgets are measured against
the original comparison. Across different contexts, the proof uses
typing transport in both directions. Once an exposure is an actual
child of the comparison, its proof can replay the source task when its
reached reads agree, or use a funded task in the selected context whose
endpoint quotes to the expected reply. The latter can follow accepting
singleton steps and ordinary head reduction. It carries its own runtime
rank and charges both operands of each new guard to the original
comparison. The selected telescope supplies such a task at a relevant
stored definition, when the expected endpoint agrees. If the target
has no carrier hint, the erased type of the relative head must agree.
When both contexts have the same length and the hints agree, the
target returns the retained principal carrier directly and the same
proof funds its exposure when requested.

`convertible_definitions_can_change_exposure_reply` in
`ChangedCarrierEndpointFocus.v` exhibits convertible contexts where the
same relative has different LN exposure replies. The selected definition
adds an unused let to the codomain. Weak-head evaluation stops at the
product and leaves the let in place. Carrier inference in this case
needs a continuation for the actual product returned by the selected
context.

`comparison_observes_typed_carrier` follows the actual inference
continuation. It gives the head provider the edge from each requested
exposure to the original comparison. Inference uses the typed stopped
head returned by that exposure, so it can instantiate the selected
product's codomain or inspect the selected inductive head. The result
includes the observed carrier, its typing relation to the input, and
the missing-seed criterion when inference returns `None`. When
dispatch requests exposure of the returned carrier, the same provider
receives that edge and supplies its typed head.
`funded_carrier_head_from_selected_definition` can supply such a reply
when the execution reaches a relevant definition in the selected
telescope. The telescope funds the head task and the reached guard
pairs, without an equality premise between source and selected head
quotations. A general proof still needs inherited support for the
carriers requested after instantiating the actual codomain.

The `ChangedCarrierContinuation` regression witnesses the application
inference continuation in two contexts. Exposure returns the stored
product in each context, and the continuation returns its instantiated
codomain, preserving the let that appears in the second product.

`funded_carrier_head_after_accepted_replay` recovers typing and
conversion along witnessed accepting singleton steps. When a supported
ordinary prefix then reaches a relevant selected definition, its
telescope funds the head and the reached guard pairs.

`carrier_codomain_replays_substituted_prefix` identifies the instantiated
codomain returned by the LN worker, proves its typing, and preserves
the exact charge of a supported prefix under substitution. The prefix
may contain beta, zeta, older local reads, and closed global reads,
including application frames. A prefix to an older selected relative
therefore supplies the prefix required by the telescope funding proof.
If the prefix ends at the substituted binder, the replay reaches the
argument. `funded_carrier_head_from_instantiated_argument` uses the
argument's retained type certificate to pay for each reached guard.
It derives the type and conversion at the argument and transfers
ordinary head observations from the instantiated codomain. Guard
registration still needs the actual path to the parent comparison
and eligibility under its inherited budget.

A supported prefix may instead stop at an application of the binder.
Substitution can turn that stopped application into a beta redex. The
framing proof preserves local and global reads and adds one frame node
to each step of the function's prefix. If the function reaches a
lambda whose body replays to its binder,
`funded_carrier_head_from_instantiated_application_argument` follows
the instantiated codomain to the supplied application argument. Its
retained type certificate funds the reached guards within the same
inherited allowance.

`funded_instantiated_codomain_exposure` uses a retained certificate
for the original instantiated codomain when supported prefixes on the
two sides reach terms with the same erasure after substitution. Each
prefix is checked in its own telescope. The original certificate
supplies the residual head task and both certificates of each reached
guard. The selected prefix transfers the exposure to the shared
residual, and replay checks agreement on the local reads it reaches.
The guard callback still needs eligibility below the original
comparison. This case requires an already retained certificate for
the original instantiated codomain.

`carrier_head_from_smaller_reached_guards` obtains the actual typed
head of a carrier without charging its entire normalized certificate
to the originating comparison. It uses ordinary sorted progress when
that resolves a reached singleton guard. For a guard still requiring
comparison, it supplies the actual path and both type certificates to
the eligibility proof, which must give a strictly smaller allowance.
This separates carrier replay from the remaining obligation to fund
such guards after instantiating the codomain of a changed product.

`carrier_head_from_retained_operand_guards` derives a strict allowance
when each unresolved request's quoted operands have retained matches.
A certified prefix can lead to a matching guard in either source context.
Cutting that prefix keeps the source stop and type endpoint within the
original certificate's budget. The first singleton request prepared
after ordinary LN exposure of that residual also identifies a source
guard. The retained task supplies both certificates as soon as the
request is prepared.

Both matches can come from the same retained guard, or one can come
from each original certificate. In the second case the two matched
certificates stay in their respective source contexts, and their strict
individual bounds give a strict bound for the pair. Registration still
requires matching and eligibility evidence for each unresolved guard.

The raw LN regression `substituting_an_index_changes_the_prepared_guard`
exhibits a pending singleton request whose left operand changes when an
index is instantiated. The new operand is the substitution of the old
one, the argument by itself prepares no guard, and the instantiated guard
is an actual exposure child with no ordinary verdict. This tests matching
by literal quotation at the two prepared requests. The example uses raw
syntax, so it leaves the typed support and descent claim open.

The retained guard matcher now allows an explicit erased substitution for
each source certificate. It passes those substitutions and their
equalities to the registration premise, together with the original
source certificates and the strict size bound. With no substitution the
matcher uses the original erasures. Proving that every reached guard has
such an origin, and that these origins are preserved by subsequent
recursive calls, is still required for the contextual induction.

`instantiated_product_exceeds_affine_certificate_bound` in
`TemplateLNConversionTests.v` rules out an affine allowance for the full
instantiated certificate even in a single typed context. A product
codomain with `m` product nodes uses its bound variable `m + 1` times.
Substituting an argument with `n` product nodes yields
`m + n + m * n` product nodes. The original certificates grow linearly
in `m` and `n`, and every certificate for the instantiated codomain
must account for the expanded product tree. The example uses only
products and relative variables. The descent obligation for actual
singleton guards still needs a bound on the support used along each
recursive path.

`TemplateLNKernelConversion`, `TemplateLNEnvironment`,
`TemplateLNConversionTests`, and `Driver` passed with replay through the
application created by substitution (`paired-instantiated-application-final.log`).
The public environment assumptions match the baseline, and the
application-argument funding theorem uses only baseline assumptions.

The conversion tests also passed with the substitution-growth theorem
(`paired-substitution-growth-final.log`). Its assumptions are a subset
of the public baseline (`substitution-certificate-growth-audit.log`).

Kernel conversion, environment checking, the conversion tests, and
`Driver` passed with the distinct-source guard pair
(`paired-distinct-guard-final.log`). The public assumptions match the
baseline, and the second-selection theorem uses only baseline
assumptions (`paired-distinct-guard-audit-status.log`).

Kernel conversion, environment checking, the conversion tests, and
`Driver` passed with shared instantiated codomain replay
(`paired-codomain-pair-final.log`). The public assumptions match the
baseline, and the codomain exposure theorem uses only baseline
assumptions (`paired-codomain-pair-audit-status.log`).

Kernel conversion, environment checking, the conversion tests, and
`Driver` passed with substitution-aware guard matching and the raw
LN regression (`paired-instantiated-guard-support-final.log`).
Public assumptions match the baseline, and the per-guard replay
theorem uses only baseline assumptions
(`paired-instantiated-guard-support-audit-status.log`).


## Completeness from LN certificates

`ln_computation_certificate` follows the LN worker’s request tree. It records
each recursive request with its certificate and continues at the certified
reply. Sorted requests carry exact Boolean replies, including the singleton
guards encountered during exposure. An exposure certificate supplies typed
conversion from the input to the returned head at its assigned type, together
with a weak-head stopping certificate. For a type-valued exposure, the typed
conversion also gives the chain used by cumulativity.

`ln_certificates_exist` is an explicit premise for relevant typed exposures
and typed sorted comparisons under transparent unfolding. Under this premise,
`run_cached_sorted_cumul_complete_from_ln_certificates` gives acceptance for
every declarative raise between well-typed types. The corresponding exactness
theorem also gives a Boolean reply for every such pair, with acceptance
equivalent to a declarative raise. Both theorems use the existing cached LN
conversion entry point, which does not call the reference comparator.
`ln_certificates_iff_debruijn_head_progress` relates certificate existence to
replay of relevant typed de Bruijn head tasks by the transparent LN worker.
Replay gives the typed exposure observations and, through sorted refinement,
the exact comparison observations. `ln_request_certificate_from_graph` builds
a certificate from the resulting graph and exactness of its reached replies.
Conversely, an LN certificate supplies the sorted observations needed to
replay a retained de Bruijn head task; the counted reference guard verdict and
the LN reply agree by the same typed conversion criterion.

The forward implication still needs the theorem that LN replays every typed
de Bruijn head task, including those whose recursive guards follow arbitrary
substitution and telescope selection.

Kernel conversion, environment checking, `Driver`, and the conversion suite
passed with the corrected LN certificate interface and the replay equivalence
(`paired-ln-certificate-equivalence-final.log`). The public assumptions
match the baseline, and the equivalence and cached sorted exactness theorems
use only baseline assumptions
(`paired-ln-certificate-equivalence-audit-status.log`).

### Oracle-enabled call accessibility

`ln_oracle_call_lt` follows a single worker request tree. It reaches the
first recursive request directly and follows later continuations at replies
permitted by `reply_ok`. This includes the continuation after a semantically
accepted singleton guard before the executable guard has an observation.

`ln_oracle_layer_correct` checks the same tree using only the supplied
reply specification. A local guard must have a witness, a recursive request
must be eligible, and every permitted recursive reply must lead to a
correct continuation. A return must satisfy the caller's reply
specification. These checks do not require graphs for any recursive call.

`ln_request_certificate_from_oracle_accessibility` uses `Acc` for the
oracle-enabled call order to turn those local checks into a worker
certificate. The induction obtains the actual child reply, verifies it
against the specification, and uses that reply to justify the next edge.
When the specification implies `sorted_reply_exact`, accessibility and
eligibility at typed sorted roots suffice to derive `ln_certificates_exist`
and exactness of fallback-free cached sorted cumulativity. The proofs
leave local correctness and accessibility as explicit premises.

`ln_sound_oracle_reply` specializes the permitted replies to kernel
soundness and exact sorted comparison. `ln_sound_oracle_layer_correct`
derives return soundness from `kernel_step_sound`. For typed sorted returns,
the remaining local check is that the reply contains a Boolean and accepts
whenever the inputs have a `Chain`. Kernel soundness supplies the converse.
Local guards still need witnesses and recursive requests still need to be
eligible. `ln_certificates_from_sound_oracle_accessibility` uses these checks
and accessibility at typed sorted roots to construct LN certificates.

`ln_sound_oracle_typed_exposure_checks` proves local readiness and child
eligibility for relevant typed exposures when eligibility includes typed
sorted comparisons and relevant typed exposures. The proof types the
ordinary head, the opened singleton guard, and the reduct after a sound
accepting reply.

The soundness-only exposure reply specification is too permissive for
the sorted comparison layer. In the checked fixture
`LNOracleReplyObstructionFocus.v`, a literal sort and the same sort under
two unused lets have a typed conversion chain. Returning both inputs
unchanged satisfies `ln_sound_oracle_reply` at each exposure. The sorted
worker then returns `Some false` on the sort/let head mismatch, contradicting
the layer's acceptance check regardless of eligibility. A semantic oracle
for the sorted layer needs stopping evidence for exposure replies. The
fixture tests permitted semantic replies. Actual LN exposure reduces the
lets.

`ln_stopped_oracle_reply` adds typed weak-head stopping to exposure
replies. For comparisons it requires exact sorted verdicts and a Boolean
verdict for typed generic and neutral operands, with acceptance on the
corresponding declarative relation. The local exposure proof handles
all continuations of a singleton guard. Exact rejection shows the
ordinary head is stopped. An accepting guard with a reduct supplies the
typing of the next exposure and lets its conversion be composed with
the current one.

The sorted layer checks both operand exposures, sort and product
comparisons, and rigid mismatches. An accepted domain comparison supplies
the chain that transports the right codomain typing into the left binder.
A chain between stopped neutral heads supplies declarative neutral
agreement. A mixed inductive and neutral pair returns false because no
sorted chain can connect the heads. For two inductives, the worker checks
arity, family, and masked universes before comparing arguments. Ordinary
and movable argument walks both use accepted semantic replies to align
the substituted types for the next pair of arguments.

The generic value layer handles relevance, the surface shortcut,
disjointness, and both operand exposures. Its residual proofs cover
sorts, products, rigid mismatches, lambda and product eta, and record
eta. Typed carrier inference and exposure justify the worker's choice
between eta and neutral comparison. When both residual heads are
stopped neutrals and eta is excluded, declarative injectivity reduces
generic acceptance to the neutral reply contract.

The neutral layer checks relative and constant pairs, projections,
applications, cases, fixpoints, and cofixpoints. It rejects mismatched
opaque heads or metadata. A stopped projection has a typed stopped
receiver. Sorted neutral roots qualify using their typed stopped cores.
In case comparisons, accepted parameters and indices justify typing the
right motive under the left predicate context. The accepted motive
comparison then justifies typing the right branch bodies under their
left contexts. Accepted recursive signatures serve the same purpose
for fixpoint and cofixpoint bodies.

The generic comparison also checks constructors and primitives. A
movable constructor comparison walks its parameters with the movable
invariant and types its fields against the left parameters. Array
comparison uses the accepted element-type reply to align the types of
the defaults and elements. At positive nonsort carriers, opaque
injectivity reduces generic acceptance to the neutral reply contract.

`ln_certificates_from_typed_oracle_accessibility` derives the local
checks from the existing declarative normalization and injectivity
hypotheses. Its additional premise is accessibility at typed sorted
roots. The call relation includes continuations selected by semantically
accepting singleton guards. The resulting
`run_cached_sorted_cumul_exact_from_typed_oracle_accessibility` gives a
Boolean verdict for the cached LN worker whose acceptance is equivalent
to `Raise`.

The final integrated Rocq build passed `TemplateLNKernelConversion`,
`TemplateLNEnvironment`, `Driver`, and `TemplateLNConversionTests`.
`Print Assumptions` reported the same axioms as the baseline for both
exported theorems.

The production LN conversion policy, `ln_only`, uses that cached worker for
head exposure and cumulative comparison, including the comparison of singleton
guards. Both constant checking and prepared inductive arity checking select
it. Their completeness proofs obtain the worker certificates from accessibility
for the typed declaration prefix and universe extension being checked.
`check_environment_complete_accepts` expresses this as
`ln_environment_accessibility`. The executable policy takes no accessibility
argument.
