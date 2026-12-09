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
