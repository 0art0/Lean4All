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
- Beta chains of length 8, 16 and 32 using the concrete total normalizer,
  comparing the deep comparator with the public view checker.

The first four groups leave the normalization backend abstract. Their proved
verdicts check that those paths avoid evaluating the fallback. The last group
supplies `normalization_from_deep_normalization`; its deep-comparison calls
exercise the effective backend. Input typing and metatheoretic certificates
remain parameters, as in the checker’s computation tests.

This suite is optional and outside `_RocqProject`, so ordinary compilation
has no benchmark timing output. Compare timings on the same machine and switch;
these examples do not measure every checker path or total build time.

## Local results

One run on 2026-10-15 in `rocq-dev`, in VM evaluation seconds:

| Workload | Sizes | Seconds |
| --- | --- | --- |
| Application congruence | 8 / 16 / 32 arguments | 0.036 / 0.431 / 6.931 |
| Product refutation | 16 / 32 / 64 products | 0.004 / 0.013 / 0.044 |
| Guarded fixpoint arguments | 8 / 16 / 32 applications | 0.014 / 0.096 / 0.691 |
| Cofixpoint observations | 8 / 16 / 32 tails | 0.001 / 0.006 / 0.031 |
| Concrete deep comparison | 8 / 16 / 32 beta steps | 0.113 / 0.246 / 1.612 |
| View checker, concrete backend supplied | 8 / 16 / 32 beta steps | rounded to zero at the displayed precision |

All 18 cases returned the expected verdict. Separate probes at 64 application
arguments and 64 beta steps through the deep comparator exceeded the
20-second limit. The default suite uses smaller sizes for these two groups.
The measurements identify application-spine congruence and deep-normalizer
scaling as further performance work; they do not establish an asymptotic bound.
