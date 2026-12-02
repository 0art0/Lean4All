# Experimental CSLib checker

Build the upstream native pipeline under the repository's Rocq switch, then run
`prototype/fast-checker/build.sh OUTPUT_DIRECTORY`. The script copies the
rewritten extraction and replaces the ordinary LN constant worker in the copy.
The resulting executable runs the upstream sealed Lean importer and its
translation and annotation DAG memoization with
`fast_checker --incremental --ln --lean INPUT.ndjson`.

The experimental worker has no global reduction fuel or arena cap. It uses
declaration-local LN caches, the upstream checked views, registered Nat
arithmetic shortcuts, and checks typed native strings against their canonical
expansion before lowering them to it. Failed or unsupported fast attempts use
the upstream encoded LN worker. Inductive and registered primitive declarations
use the upstream workers. The experimental worker has no correctness proof.

`ROCQ4ALL_PROGRESS_FILE` enables per-declaration JSONL progress.
`ROCQ4ALL_FAST_LOG` records outcomes and fast and fallback times for
ordinary constants. Neither setting changes the checking result.
