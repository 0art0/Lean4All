# Direct conversion benchmarks

After configuring the repository, run:

```sh
opam exec --switch=rocq-dev -- make -C safechecker -f benchmarks/Makefile
```

The optional suite checks raw Template beta chains of length 8, 32, and 128,
through the public split checker's weak-head reduction and conversion requests.
The calls use rocq-partial. Each timing measures construction of a finite call
graph proving the expected result; it includes proof-tactic overhead and is
not a runtime-only benchmark. No depth-limited observer is used.

The former annotated normalization benchmark has been retired with its checker.
Its historical timings are not comparable to these call-graph proof timings.
