# Conversion benchmarks

From the repository root, after configuring the development:

```sh
opam exec --switch=rocq-dev -- make -C safechecker -f benchmarks/Makefile
```

The target first builds SafeChecker, then compiles `ConversionBenchmarks.v`.
Each labelled timing runs `vm_compute` on a complete conversion call and
checks its verdict. Timings exclude importing dependencies and checking the
final proof. Each evaluation has a 20-second timeout.

The suite covers:

- Acceptance of neutral application spines whose stored binder names differ,
  at 8, 16 and 32 arguments.
- Refutation propagated through 16, 32 and 64 product codomains.
- Acceptance after 8, 16 and 32 nested fixpoint applications whose recursive
  argument needs guarded singleton elimination.
- Acceptance after 8, 16 and 32 tail observations of a cofixpoint.
- Beta chains of length 8, 16 and 32, comparing the deep comparator
  `isconv_term`, run with the concrete total normalizer, against the public
  checker `isconv_term_view`.

The first four groups and the view half of the last group call
`isconv_term_view`, which takes no normalization function. The deep half
supplies `normalization_from_deep_normalization`, so it exercises the
effective backend. Input typing and metatheoretic certificates remain
parameters, as in the checker's computation tests.

This suite is optional and outside `_RocqProject`, so ordinary compilation
has no benchmark timing output. Compare timings on the same machine and switch;
these examples do not measure every checker path or total build time.

## Local results

One run on 2026-10-17 in `rocq-dev`, after `eqb_term` was made to stop at
the first differing field (see below), in VM evaluation seconds:

| Workload | Sizes | Seconds |
| --- | --- | --- |
| Application congruence | 8 / 16 / 32 arguments | 0.027 / 0.003 / 0.009 |
| Product refutation | 16 / 32 / 64 products | 0.005 / 0.012 / 0.034 |
| Guarded fixpoint arguments | 8 / 16 / 32 applications | 0.166 / 0.100 / 0.748 |
| Cofixpoint observations | 8 / 16 / 32 tails | 0.001 / 0.006 / 0.034 |
| Deep comparator, concrete backend | 8 / 16 / 32 beta steps | 0.103 / 0.349 / 2.321 |
| View checker | 8 / 16 / 32 beta steps | rounded to zero at the displayed precision |

All 18 cases returned the expected verdict. Separate probes, outside the
default suite, with the same 20-second limit:

| Workload | Sizes | Seconds |
| --- | --- | --- |
| Application congruence | 64 / 128 / 256 / 512 arguments | 0.053 / 0.091 / 0.326 / 1.28 |
| Deep comparator, concrete backend | 64 beta steps | over 20 |
| View checker | 64 / 128 / 256 beta steps | 0.027 / 0.003 / 0.013 |

### Application spines and `eqb_term`

Earlier the same day, before the change, application congruence took
0.119 / 1.02 / 6.34 seconds at 32 / 64 / 128 arguments and exceeded the
limit at 256. (On 2026-10-15, before the totality proof and the
attempt-based drivers, it was 6.931 seconds at 32.)

The cost came from term equality, not from the comparison itself. The
checker tests the two sides with `eq_dec` at each level of the spine, and
`eqb_term` joined its field comparisons with `andb`. `vm_compute` evaluates
both arguments of `andb` before the call, so each test walked the whole
remaining term even when the first field, here the stored binder name,
already differed. That made the descent quadratic in the size of the term.
`eqb_term` in `pcuic/theories/Syntax/PCUICReflect.v` now writes each
conjunction as `if a then b else false`, which is definitionally the same
function but stops at the first difference. A standalone probe shows the
effect: comparing two full binary trees of depth 22 that differ only at the
root takes 0.488 seconds with `andb` and 0 seconds with `if`.

Application congruence now grows about fourfold per doubling of the number
of arguments. That matches the input: each application node of this
workload stores the remaining function type, so the term itself grows
quadratically with the number of arguments.

The other groups are unchanged at their largest sizes. Two small cases were
slower in this single run (guarded fixpoints at 8, 0.018 to 0.166 seconds;
deep comparator at 16 steps, 0.178 to 0.349 seconds); nothing on their paths
changed, and they were not re-run. None of these workloads targets the worst
case of up to three traversals (one-sided, swapped, paired) for a pair the
first pass leaves undecided. These examples do not establish an asymptotic
bound.
