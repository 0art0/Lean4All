#!/bin/sh
# Tests of the extracted pipeline (run by `make test`).
#   1. export_tests.exe prints the quoted test environments to tests/*.ndjson
#      (the rocq4all dialect, export/FORMAT.md) and their flags and expected
#      verdicts to tests/manifest (Inputs.v);
#   2. checker.exe runs on each with its flags (--sprop or --prop); an
#      accepted file is run again on its own output (with --rocq: an output
#      is always of the rocq4all dialect), which must be byte-identical (the
#      output is a fixpoint);
#   3. negative tests: files cut in the middle of a line (a cut at a line
#      boundary can be a valid file: one such cut is a positive test), a
#      garbled file, a meta line without format.dialect or with another
#      dialect name or version, a second meta line, a Lean declaration
#      line in a Rocq file are parse errors;
#   4. Lean exports (fixtures/lean): of the files of lean4export 3.1,
#      DirectImport.ndjson and QuotNoSound.ndjson are accepted (and their
#      outputs are fixpoints), as is QuotImport.ndjson (which declares
#      Quot.sound as an axiom); Features.ndjson (with partial and unsafe declarations) is
#      rejected; all are DECLINED under --rocq; a Rocq file is DECLINED
#      under --lean;
#   5. --reprint prints the lean4export files back byte for byte (the
#      string copies in export/theories/LeanTests.v must not drift from
#      them), Features.ndjson to a fixpoint, and a Rocq file identically;
#   6. the crafted Lean exports of fixtures/lean/crafted, against the
#      verdicts of their manifest (the original differential expectations
#      plus documented supported-feature updates, see the manifest);
#   6b. the arithmetic exports of fixtures/lean/oracle, which reach the
#      native weak head evaluator: accepted, and rejected once a literal
#      of a statement is changed;
#      (the same input must reach the table of argument comparisons,
#      argument_memo.ml);
#   7. --bisect names the failing declaration, an accepted Rocq file is
#      reported (stderr) as plain, admissible or neither, an accepted Lean
#      export as admissible (its round trip proved; --explain compares the
#      normal forms anyway, which must agree) or not admissible (the
#      documented exclusions of export/FORMAT.md section 15), and --explain
#      names the reason why the excluded name_clash and quot_named_axiom do
#      not round-trip; --back on every accepted Lean export but these writes
#      a file that is accepted and whose own --back is identical (the normal
#      form is a fixpoint end to end), on the exclusions that do not
#      round-trip it writes nothing, and on a Rocq file it writes the same
#      file as --back on its checked output (the Rocq normal form drops
#      match indices, which the checker requires, so it is not checked
#      again); a run out of stack is DECLINED, and a bad command line is a
#      usage error (3).
#   8. optional, skipped with a message when Lean or lean4export is not
#      available: lean4export's own reader (Export/Parse.lean, compiled
#      here) reads the Lean fixtures and the --back files of the Lean
#      exports (step 7), and, for every Rocq output of step 1, reads
#      its prefix before the first Rocq-only record and its shared records,
#      and fails on the full file with "Unknown export object"
#      (lean_reader.lean; the Lean-reader rule of export/FORMAT.md,
#      section 5).  R4A_LEAN4EXPORT is the lean4export checkout (default
#      $HOME/research/repro/lean4export), R4A_LEAN a lean executable
#      (default: the toolchain of its lean-toolchain under elan, else
#      `lean` on the PATH).
# Every run is wrapped in `timeout ${R4A_TIMEOUT:-300}`; a timeout is a
# failure.  Time and peak memory come from /usr/bin/time when available.
# The stack is raised: the translation of a Lean export recurses deeply
# (natVal 100000 needs more than the default 8 MB).
ulimit -s unlimited 2>/dev/null || true
cd "$(dirname "$0")" || exit 3
rm -rf tests && mkdir -p tests/out
./export_tests.exe tests > /dev/null || exit 3
if [ -x /usr/bin/time ]; then TIME="/usr/bin/time -f %es,%MKB -o tests/out/time"; else TIME=; fi
LIMIT=${R4A_TIMEOUT:-300}
failures=0

fail() { echo "  FAIL: $1"; failures=$((failures + 1)); }

# The command-line flags of a word list: "sprop rocq" -> "--sprop --rocq".
flags_of() { for w in $1; do printf ' --%s' "$w"; done; }

run() { # run NAME FLAGS INPUT OUTPUT: prints the verdict, time and memory
  rm -f tests/out/time "$4"
  # shellcheck disable=SC2046
  verdict=$($TIME timeout "$LIMIT" ./checker.exe $(flags_of "$2") "$3" "$4" \
    < /dev/null 2> tests/out/stderr)
  code=$?
  if [ "$code" -eq 124 ]; then verdict=TIMEOUT
  elif [ -z "$verdict" ]; then verdict="CRASH($code)"; fi
  case "$verdict" in
    ACCEPT) verdict_code=0 ;;
    REJECT) verdict_code=1 ;;
    DECLINED|"PARSE ERROR") verdict_code=2 ;;
    *) verdict_code=-1 ;;
  esac
  usage=$(tail -n 1 tests/out/time 2>/dev/null)
  printf '%-26s %-10s %-12s %s\n' "$1" "$2" "$verdict" "$usage"
  if [ "$code" -ne "$verdict_code" ]; then
    printf 'checker verdict "%s" and exit %s disagree\n' "$verdict" "$code" >&2
    return 3
  fi
  return "$code"
}

expect() { # expect NAME FLAGS VERDICT INPUT
  out=tests/out/$1.out.ndjson
  case "$3" in
    ACCEPT) expected_code=0 ;;
    REJECT) expected_code=1 ;;
    DECLINED|"PARSE ERROR") expected_code=2 ;;
    *) fail "unknown expected verdict $3"; return ;;
  esac
  if result=$(run "$1" "$2" "$4" "$out"); then result_code=0
  else result_code=$?; fi
  echo "$result"
  if [ "$result_code" -ne "$expected_code" ]; then
    fail "expected $3 (exit $expected_code), got exit $result_code"; return
  fi
  case "$result" in
    *" $3 "*) ;;
    *) fail "expected $3"; return ;;
  esac
  if [ "$3" = ACCEPT ]; then
    again=$(echo $(echo "$2" | sed 's/lean//; s/rocq//') rocq) # the output is rocq4all
    if rechecked=$(run "$1 (on output)" "$again" "$out" "$out.2"); then rechecked_code=0
    else rechecked_code=$?; fi
    printf '%s\n' "$rechecked" | sed 's/^/  /'
    if [ "$rechecked_code" -ne 0 ]; then
      fail "output recheck did not ACCEPT with exit 0"; return
    fi
    case "$rechecked" in
      *" ACCEPT "*) ;;
      *) fail "output recheck did not ACCEPT"; return ;;
    esac
    if cmp -s "$out" "$out.2"; then echo "  fixpoint: output identical"
    else fail "output is not a fixpoint"; fi
  fi
}

reprint() { # reprint NAME INPUT OUTPUT: --reprint, exit code 0
  if timeout "$LIMIT" ./checker.exe --reprint "$2" "$3" > /dev/null 2>&1; then :
  else fail "$1: --reprint failed"; fi
}

identical() { # identical NAME INPUT: --reprint gives INPUT back
  reprint "$1" "$2" "tests/out/$1.reprint"
  if cmp -s "$2" "tests/out/$1.reprint"; then printf '%-26s reprint    identical\n' "$1"
  else printf '%-26s reprint    differs\n' "$1"; fail "reprint of $2 is not byte-identical"; fi
}

while read -r name flags verdict; do
  expect "$name" "$flags" "$verdict" "tests/$name.ndjson"
done < tests/manifest

# Cuts.  add.ndjson has two declarations (nat, Nat.add); its first
# declaration line is the rinductive of nat.
add=tests/add.ndjson
first_decl=$(grep -n -m 1 -e '^{"rinductive"' -e '^{"rconst"' $add | cut -d: -f1)
head -n "$first_decl" $add > tests/out/cut_at_line.ndjson
expect cut_at_line sprop ACCEPT tests/out/cut_at_line.ndjson
head -c $(( $(head -n 5 $add | wc -c) + 10 )) $add > tests/out/cut_mid_line.ndjson
expect cut_mid_line sprop "PARSE ERROR" tests/out/cut_mid_line.ndjson
head -c $(( $(wc -c < $add) - 3 )) $add > tests/out/cut_last_line.ndjson
expect cut_last_line sprop "PARSE ERROR" tests/out/cut_last_line.ndjson

# Garbled lines and meta lines.  Without format.dialect the file is
# detected as a Lean export, and fails the Lean parser (or is DECLINED
# under --rocq); with a dialect of another name or version it is detected
# as rocq4all and fails the rocq4all parser.
printf '%s\nnot an environment\n' "$(head -n 1 $add)" > tests/out/garbled.ndjson
expect garbled sprop "PARSE ERROR" tests/out/garbled.ndjson
python3 - "$add" <<'PY'
import json
import sys
from pathlib import Path

header, _, body = Path(sys.argv[1]).read_text().partition('\n')
missing = json.loads(header)
del missing['meta']['format']['dialect']
wrong_version = json.loads(header)
wrong_version['meta']['format']['dialect']['version'] = 'unsupported'
for name, metadata in [('no_dialect', missing), ('dialect_version', wrong_version)]:
    Path('tests/out/' + name + '.ndjson').write_text(json.dumps(metadata) + '\n' + body)
PY
expect no_dialect sprop "PARSE ERROR" tests/out/no_dialect.ndjson
expect no_dialect_rocq rocq DECLINED tests/out/no_dialect.ndjson
expect dialect_version sprop "PARSE ERROR" tests/out/dialect_version.ndjson
sed '1s/"rocq4all"/"lean4"/' $add > tests/out/dialect_name.ndjson
expect dialect_name sprop "PARSE ERROR" tests/out/dialect_name.ndjson
{ head -n 1 $add; cat $add; } > tests/out/two_metas.ndjson
expect two_metas sprop "PARSE ERROR" tests/out/two_metas.ndjson
printf 'not a meta line\n' > tests/out/no_meta.ndjson
expect no_meta sprop "PARSE ERROR" tests/out/no_meta.ndjson
expect no_meta_lean lean "PARSE ERROR" tests/out/no_meta.ndjson

# A Lean declaration in a Rocq file: right after the header, and at the end.
retro=$(grep -n -m 1 '^{"retro"' $add | cut -d: -f1)
lean_def='{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}'
{ head -n "$retro" $add; echo "$lean_def"; } > tests/out/lean_def_after_header.ndjson
expect lean_def_after_header sprop "PARSE ERROR" tests/out/lean_def_after_header.ndjson
{ cat $add; echo "$lean_def"; } > tests/out/lean_def_at_end.ndjson
expect lean_def_at_end sprop "PARSE ERROR" tests/out/lean_def_at_end.ndjson

# Lean exports, detected and forced; the other dialect is DECLINED.
expect lean_PropRec32 "sprop lean" ACCEPT fixtures/lean/PropRec32.ndjson
expect lean_QuotProp32 "sprop lean" ACCEPT fixtures/lean/QuotProp32.ndjson
expect lean_DirectImport sprop ACCEPT fixtures/lean/DirectImport.ndjson
expect lean_QuotNoSound sprop ACCEPT fixtures/lean/QuotNoSound.ndjson
expect lean_QuotNoSound_forced "sprop lean" ACCEPT fixtures/lean/QuotNoSound.ndjson
# Quot.sound is an ordinary axiom (TO_REVIEW 1.10, 1.11).
expect lean_QuotImport sprop ACCEPT fixtures/lean/QuotImport.ndjson
expect lean_Features sprop REJECT fixtures/lean/Features.ndjson
# Genuine nested eliminators, including their constructor computation proofs.
expect lean_NestedPipeline sprop ACCEPT fixtures/lean/NestedPipeline.ndjson
expect lean_NestedPipeline_forced "sprop lean" ACCEPT fixtures/lean/NestedPipeline.ndjson
for f in fixtures/lean/*.ndjson; do
  expect "lean_$(basename "$f" .ndjson)_rocq" rocq DECLINED "$f"
done
expect add_lean lean DECLINED $add
expect add_forced "sprop rocq" ACCEPT $add

# Reprint: lean4export's own files byte for byte, Features.ndjson (keys in
# any order, whitespace, escapes) to a fixpoint, a Rocq file identically.
identical reprint_PropRec32 fixtures/lean/PropRec32.ndjson
identical reprint_QuotProp32 fixtures/lean/QuotProp32.ndjson
identical reprint_DirectImport fixtures/lean/DirectImport.ndjson
identical reprint_QuotImport fixtures/lean/QuotImport.ndjson
identical reprint_QuotNoSound fixtures/lean/QuotNoSound.ndjson
reprint reprint_Features fixtures/lean/Features.ndjson tests/out/Features.reprint
if cmp -s fixtures/lean/Features.ndjson tests/out/Features.reprint; then
  fail "Features.ndjson is expected to change on reprint"
fi
identical reprint_Features_2 tests/out/Features.reprint
identical reprint_add $add
reprint_out=$(timeout "$LIMIT" ./checker.exe --reprint tests/out/no_meta.ndjson 2> /dev/null)
code=$?
printf '%-26s reprint    %s (%d)\n' reprint_no_meta "$reprint_out" "$code"
[ "$code" -eq 2 ] || fail "--reprint of a file that does not parse: exit $code, expected 2"

# Crafted Lean exports: the verdicts of the manifest, and their exit codes.
while read -r name code verdict; do
  case "$name" in '#'*|'') continue ;; esac
  expect "$name" sprop "$verdict" "fixtures/lean/crafted/$name.ndjson"
  timeout "$LIMIT" ./checker.exe "fixtures/lean/crafted/$name.ndjson" > /dev/null 2>&1
  got=$?
  [ "$got" -eq "$code" ] || fail "$name: exit code $got, expected $code"
done < fixtures/lean/crafted/manifest

# Arithmetic on projected operands (fixtures/lean/oracle): these inputs reach
# the native weak head evaluator, which the other inputs do not. The export
# is accepted and the evaluator must have received requests; each variant
# changes one literal of a statement (two for the size cap) and is rejected.
oracle=fixtures/lean/oracle/oracle_arith.ndjson
expect oracle_arith sprop ACCEPT $oracle
oracle_requests=$(ROCQ4ALL_ORACLE_MEMO_STATS=1 timeout "$LIMIT" ./checker.exe --sprop $oracle \
  tests/out/oracle_arith.out 2>&1 > /dev/null | sed -n 's/^ORACLE MEMO requests=\([0-9]*\) .*/\1/p')
printf '%-26s requests   %s\n' oracle_arith "${oracle_requests:-none}"
[ "${oracle_requests:-0}" -gt 0 ] || fail "oracle_arith: the evaluator received no request"
# Isolate argument sharing from the outer inference memo. A successful
# inference hit skips the underlying comparisons altogether. The ordinary
# verdict and oracle checks above still run with the normal cache policy.
argument_stats=$(ROCQ4ALL_LN_DECL_MEMO=0 ROCQ4ALL_ARGUMENT_MEMO_STATS=1 timeout "$LIMIT" ./checker.exe --sprop $oracle \
  tests/out/oracle_arith.out 2>&1 > /dev/null | grep '^ARGUMENT MEMO ')
argument_requests=$(printf '%s\n' "$argument_stats" | sed -n 's/^ARGUMENT MEMO requests=\([0-9]*\) .*/\1/p')
argument_hits=$(printf '%s\n' "$argument_stats" | sed -n 's/.* hits=\([0-9]*\) .*/\1/p')
argument_checked=$(printf '%s\n' "$argument_stats" | sed -n 's/.* checked=\([0-9]*\) .*/\1/p')
printf '%-26s arguments  %s (hits %s, checked %s)\n' oracle_arith "${argument_requests:-none}" \
  "${argument_hits:-none}" "${argument_checked:-none}"
[ "${argument_requests:-0}" -gt 0 ] || fail "oracle_arith: no argument comparison reached the table"
[ "${argument_hits:-0}" -ge 1000 ] || fail "oracle_arith: fewer than 1000 argument comparisons were shared"
case "${ROCQ4ALL_WHNF_MEMO_CHECK:-0}" in
  ''|0) ;;
  *) [ "${argument_checked:-0}" -eq "${argument_hits:-0}" ] \
       || fail "oracle_arith: check mode did not recompute every shared argument comparison" ;;
esac
# Exercise direct inference separately on the same input. In check mode
# every replayed answer must also agree with the freshly inferred type.
inference_stats=$(ROCQ4ALL_LN_DECL_MEMO=1 ROCQ4ALL_LN_DECL_MEMO_STATS=1 timeout "$LIMIT" ./checker.exe --sprop $oracle \
  tests/out/oracle_arith.out 2>&1 > /dev/null | grep '^LN DECL MEMO direct inference ')
inference_hits=$(printf '%s\n' "$inference_stats" | sed -n 's/.* hits=\([0-9]*\) .*/\1/p')
inference_verified=$(printf '%s\n' "$inference_stats" | sed -n 's/.* verified=\([0-9]*\)$/\1/p')
printf '%-26s inference  hits %s (verified %s)\n' oracle_arith "${inference_hits:-none}" "${inference_verified:-none}"
[ "${inference_hits:-0}" -gt 0 ] || fail "oracle_arith: no direct inference was shared"
case "${ROCQ4ALL_WHNF_MEMO_CHECK:-0}" in
  ''|0) ;;
  *) [ "${inference_verified:-0}" -eq "${inference_hits:-0}" ] \
       || fail "oracle_arith: check mode did not verify every direct inference hit" ;;
esac
while read -r name old new old2 new2; do
  sed "s/\"natVal\":\"$old\"}/\"natVal\":\"$new\"}/" $oracle > "tests/out/oracle_$name.ndjson"
  if [ -n "$old2" ]; then
    sed -i "s/\"natVal\":\"$old2\"}/\"natVal\":\"$new2\"}/" "tests/out/oracle_$name.ndjson"
  fi
  if cmp -s $oracle "tests/out/oracle_$name.ndjson"; then fail "oracle_$name: no literal changed"; fi
  expect "oracle_$name" sprop REJECT "tests/out/oracle_$name.ndjson"
done <<'ORACLE'
beq 123456788 123456789
le 223456788 23456788
div 141093 141094
lt 1000004 1000003
pow_mod 698635 698636
mod 654 655
sub 987000 987001
succ 42 43
cap 213 1048576 203 1048565
ORACLE

# --bisect on a checker rejection: the ill-typed constant of bad_ill_typed.
timeout "$LIMIT" ./checker.exe --bisect tests/bad_ill_typed.ndjson > /dev/null 2> tests/out/bisect
bisect=$(grep 'First failing declaration' tests/out/bisect)
printf '%-26s bisect     %s\n' bad_ill_typed "$bisect"
case "$bisect" in
  *"First failing declaration #"*) ;;
  *) fail "--bisect did not name a declaration" ;;
esac

# The report on an accepted Rocq file (stderr, not a verdict): plain
# (eta_heads: only constant bodies are eta-expanded), not plain but
# admissible (unplain_type: a bare inductive in a type; cast_type: a cast
# as a type), not admissible (named_block: a constructor naming its block).
report() { # report NAME EXPECTED
  out=$(timeout "$LIMIT" ./checker.exe "tests/$1.ndjson" 2>&1)
  code=$?
  printf '%-26s report     %s (%d)\n' "$1" "$(echo "$out" | head -n 1 | cut -c1-40)..." "$code"
  case "$out" in
    "$2"*ACCEPT*) [ "$code" -eq 0 ] || fail "$1: exit $code, expected 0" ;;
    *) fail "$1: not reported as $2" ;;
  esac
}
report eta_heads "plain:"
report add "plain:"
report unplain_type "not plain, admissible:"
report cast_type "not plain, admissible:"
report named_block "not plain, not admissible:"
# The report on an accepted Lean export: admissible (consts_admissible,
# constants; imax_mask, a constant also used at the sort mask 2;
# no_recs_nonrec, an inductive type without recursor; recs_admissible,
# parameter-free inductive types with recursors; ctor_bare_head, constructor
# types the view eta-expands; ctor_self_*, constructor types with a chain
# headed by their own block; recursors, inductive types with parameters;
# ctor_param_conv, a constructor parameter of a type convertible to the
# arity's, with its certificate; DirectImport, AppliedProjection,
# ProofRecordEta and record_dep_proj, projections in either form;
# QuotNoSound and quot_primitives, the quotient primitives: the round trip is
# proved; --explain compares the normal forms anyway, which must agree).
lean_report() { # lean_report NAME INPUT EXPECTED
  out=$(timeout "$LIMIT" ./checker.exe --explain "$2" 2>&1)
  code=$?
  printf '%-26s report     %s (%d)\n' "$1" "$(echo "$out" | head -n 1 | cut -c1-40)..." "$code"
  case "$out" in
    "$3"*"agrees:"*ACCEPT*) [ "$code" -eq 0 ] || fail "$1: exit $code, expected 0" ;;
    *) fail "$1: not reported as $3 and agreeing" ;;
  esac
}
lean_report consts_admissible fixtures/lean/crafted/consts_admissible.ndjson "admissible:"
lean_report no_recs_nonrec fixtures/lean/crafted/no_recs_nonrec.ndjson "admissible:"
lean_report imax_mask fixtures/lean/crafted/imax_mask.ndjson "admissible:"
lean_report recs_admissible fixtures/lean/crafted/recs_admissible.ndjson "admissible:"
lean_report ctor_bare_head fixtures/lean/crafted/ctor_bare_head.ndjson "admissible:"
for name in ctor_self_chain ctor_self_let ctor_self_letfun ctor_self_bare; do
  lean_report "$name" "fixtures/lean/crafted/$name.ndjson" "admissible:"
done
lean_report recursors fixtures/lean/crafted/recursors.ndjson "admissible:"
lean_report ctor_param_conv fixtures/lean/crafted/ctor_param_conv.ndjson "admissible:"
lean_report DirectImport fixtures/lean/DirectImport.ndjson "admissible:"
lean_report AppliedProjection ../tools/lean-template-import/tests/AppliedProjection.ndjson "admissible:"
lean_report ProofRecordEta ../tools/lean-template-import/tests/ProofRecordEta.ndjson "admissible:"
lean_report record_dep_proj fixtures/lean/crafted/record_dep_proj.ndjson "admissible:"
lean_report QuotNoSound fixtures/lean/QuotNoSound.ndjson "admissible:"
lean_report quot_primitives fixtures/lean/crafted/quot_primitives.ndjson "admissible:"
lean_report QuotImport fixtures/lean/QuotImport.ndjson "admissible:"
lean_report quot_sound_axiom fixtures/lean/crafted/quot_sound_axiom.ndjson "admissible:"

# Accepted Lean exports that are not admissible (export/FORMAT.md, section
# 15): ctor_proj, a projection in a constructor type (outside the proved
# fragment, round-trips), and the false negatives, which do not round-trip.
no_roundtrip="name_clash quot_named_axiom"
for name in ctor_proj $no_roundtrip; do
  out=$(timeout "$LIMIT" ./checker.exe "fixtures/lean/crafted/$name.ndjson" 2>&1)
  code=$?
  printf '%-26s report     %s (%d)\n' "$name" "$(echo "$out" | head -n 1 | cut -c1-40)..." "$code"
  case "$out" in
    "not admissible:"*ACCEPT) [ "$code" -eq 0 ] || fail "$name: exit $code, expected 0" ;;
    *) fail "$name: not reported as not admissible" ;;
  esac
done

# --explain on Lean exports that do not round-trip: name_clash has no normal
# form; quot_named_axiom declares an axiom Quot.lift, which the read-back
# takes for the quotient primitive.
explain=$(timeout "$LIMIT" ./checker.exe --explain fixtures/lean/crafted/name_clash.ndjson 2>&1)
code=$?
printf '%-26s explain    %s (%d)\n' name_clash "$(echo $explain | cut -c1-60)..." "$code"
case "$explain" in
  *"First differing declaration: input"*"no normal form"*"equal after canon_name"*ACCEPT)
    [ "$code" -eq 0 ] || fail "--explain: exit $code, expected 0" ;;
  *) fail "--explain did not explain name_clash" ;;
esac
explain=$(timeout "$LIMIT" ./checker.exe --explain fixtures/lean/crafted/quot_named_axiom.ndjson 2>&1)
code=$?
printf '%-26s explain    %s (%d)\n' quot_named_axiom "$(echo $explain | cut -c1-60)..." "$code"
case "$explain" in
  "not admissible:"*"First differing declaration: back-translation"*"not the quotient primitive"*ACCEPT)
    [ "$code" -eq 0 ] || fail "--explain: exit $code, expected 0" ;;
  *) fail "--explain did not explain quot_named_axiom" ;;
esac

# --back: the back-translation of an accepted file is accepted, and its own
# back-translation is identical.
back_fixpoint() { # back_fixpoint NAME INPUT
  b=tests/out/$1.back.ndjson
  rm -f "$b" "$b.2"
  timeout "$LIMIT" ./checker.exe --back "$b" "$2" > /dev/null 2>&1
  verdict=$(timeout "$LIMIT" ./checker.exe --back "$b.2" "$b" 2> /dev/null)
  if [ -f "$b" ] && [ "$verdict" = ACCEPT ] && cmp -s "$b" "$b.2"; then
    printf '%-26s back       ACCEPT, fixpoint\n' "$1"
  else
    printf '%-26s back       %s\n' "$1" "$verdict"; fail "--back of $2 is not an accepted fixpoint"
  fi
}
back_fixpoint DirectImport fixtures/lean/DirectImport.ndjson
back_fixpoint QuotNoSound fixtures/lean/QuotNoSound.ndjson
back_fixpoint AppliedProjection ../tools/lean-template-import/tests/AppliedProjection.ndjson
while read -r name code verdict; do
  case "$name" in '#'*|'') continue ;; esac
  case " $no_roundtrip " in *" $name "*) continue ;; esac
  [ "$verdict" = ACCEPT ] && back_fixpoint "$name" "fixtures/lean/crafted/$name.ndjson"
done < fixtures/lean/crafted/manifest
# The false negatives have no back-translation.
for name in $no_roundtrip; do
  b=tests/out/$name.back.ndjson
  rm -f "$b"
  timeout "$LIMIT" ./checker.exe --back "$b" "fixtures/lean/crafted/$name.ndjson" > /dev/null 2>&1
  if [ -f "$b" ]; then
    printf '%-26s back       written\n' "$name"; fail "--back of $name: expected no back-translation"
  else printf '%-26s back       none\n' "$name"; fi
done
# A Rocq file: the --back of the input and of its checked output agree.
back_rocq() { # back_rocq NAME INPUT
  b=tests/out/$1.back.ndjson; o=tests/out/$1.checked.ndjson
  rm -f "$b" "$b.2" "$o"
  verdict=$(timeout "$LIMIT" ./checker.exe --back "$b" "$2" "$o" 2> /dev/null)
  verdict2=$(timeout "$LIMIT" ./checker.exe --back "$b.2" "$o" 2> /dev/null)
  if [ "$verdict" = ACCEPT ] && [ "$verdict2" = ACCEPT ] && [ -f "$b" ] && cmp -s "$b" "$b.2"; then
    printf '%-26s back       ACCEPT, same as on the output\n' "$1"
  else
    printf '%-26s back       %s %s\n' "$1" "$verdict" "$verdict2"; fail "--back of $2 differs from that of its output"
  fi
}
back_rocq add tests/add.ndjson
back_rocq eta_heads tests/eta_heads.ndjson

# Compact literals import, check and report with a 1 MB stack.
small=$( (ulimit -s 1024 && timeout "$LIMIT" ./checker.exe \
  fixtures/lean/crafted/natVal_100000.ndjson 2> /dev/null); echo " ($?)")
small=$(echo $small)
printf '%-26s stack 1MB  %s\n' natVal_100000 "$small"
case "$small" in
  *"ACCEPT"*" (0)"*) ;;
  *) fail "compact natural literals must succeed with a 1 MB stack" ;;
esac

# Usage errors.
for args in "" "--unknown tests/add.ndjson" "--sprop --prop tests/add.ndjson" \
            "--rocq --lean tests/add.ndjson" "tests/add.ndjson --back" "a b c"; do
  # shellcheck disable=SC2086
  ./checker.exe $args > /dev/null 2>&1
  code=$?
  printf '%-26s usage      exit %d\n' "\"$args\"" "$code"
  [ "$code" -eq 3 ] || fail "usage error expected (3)"
done

# Lean-reader conformance (optional).
lean_conformance() {
  l4e=${R4A_LEAN4EXPORT:-$HOME/research/repro/lean4export}
  if [ ! -f "$l4e/Export/Parse.lean" ]; then
    echo "lean reader: skipped (no lean4export at $l4e; set R4A_LEAN4EXPORT)"
    return
  fi
  lean=${R4A_LEAN:-}
  if [ -z "$lean" ] && [ -f "$l4e/lean-toolchain" ]; then
    toolchain=$(sed 's|/|--|; s|:|---|' "$l4e/lean-toolchain")
    candidate=${ELAN_HOME:-$HOME/.elan}/toolchains/$toolchain/bin/lean
    [ -x "$candidate" ] && lean=$candidate
  fi
  [ -z "$lean" ] && lean=$(command -v lean)
  if [ -z "$lean" ]; then
    echo "lean reader: skipped (no lean; set R4A_LEAN)"
    return
  fi
  echo "lean reader: $("$lean" --version | head -n 1), $l4e"
  lib=$(pwd)/tests/out/lean
  mkdir -p "$lib/Export"
  if ! (cd "$l4e" && timeout "$LIMIT" "$lean" --root=. -o "$lib/Export/Parse.olean" \
          Export/Parse.lean) > tests/out/lean.log 2>&1; then
    cat tests/out/lean.log; fail "lean reader: Export/Parse.lean does not compile"; return
  fi
  reader() { LEAN_PATH=$lib timeout "$LIMIT" "$lean" --run lean_reader.lean "$@" < /dev/null; }
  for f in fixtures/lean/DirectImport.ndjson fixtures/lean/QuotImport.ndjson \
           fixtures/lean/QuotNoSound.ndjson \
           tests/out/DirectImport.back.ndjson tests/out/QuotNoSound.back.ndjson \
           tests/out/AppliedProjection.back.ndjson; do
    result=$(reader read "$f")
    printf '%-26s lean read  %s\n' "$(basename "$f" .ndjson)" "$result"
    case "$result" in PARSED*) ;; *) fail "lean reader: $f" ;; esac
  done
  # Extra inner keys of shared records (relevance, proj's ind and npars).
  { head -n 1 tests/add.ndjson
    echo '{"in":1,"str":{"pre":0,"str":"x"}}'
    echo '{"ie":0,"sort":0}'
    echo '{"bvar":0,"ie":1}'
    echo '{"forallE":{"binderInfo":"default","body":1,"name":1,"relevance":"irrelevant","type":0},"ie":2}'
    echo '{"ie":3,"lam":{"binderInfo":"default","body":1,"name":1,"relevance":"irrelevant","type":0}}'
    echo '{"ie":4,"letE":{"body":1,"name":1,"nondep":false,"relevance":"irrelevant","type":0,"value":1}}'
    echo '{"ie":5,"proj":{"idx":0,"ind":1,"npars":2,"struct":1,"typeName":1}}'
  } > tests/out/inner_keys.ndjson
  result=$(reader read tests/out/inner_keys.ndjson)
  printf '%-26s lean read  %s\n' inner_keys "$result"
  case "$result" in PARSED*) ;; *) fail "lean reader: extra inner keys" ;; esac
  while read -r name _; do
    result=$(reader conform "tests/$name.ndjson" "tests/out/$name.lean")
    printf '%-26s lean       %s\n' "$name" "$result"
    case "$result" in ok:*) ;; *) fail "lean reader: $name" ;; esac
  done < tests/manifest
}
lean_conformance

# General importer regressions use only checked-in exports and adversarial
# mutations; optional external Lean/tutorial checks are not requested here.
python3 ../tools/lean-template-import/tests/test_import.py ./checker.exe ||
  fail "general Lean importer: checked exports and malformed compact literals"

# Open-law registration must cover actual Lean bodies and reject impostors,
# including a false dependency of an otherwise well-typed multiplication.
python3 ../tools/lean-template-import/tests/test_verified_arithmetic.py ./checker.exe ||
  fail "verified arithmetic: real Lean and adversarial bodies"

python3 ../tools/lean-template-import/tests/test_verified_boolean_arithmetic.py ./checker.exe ||
  fail "verified Boolean arithmetic: real Lean and adversarial bodies"

python3 ../tools/lean-template-import/tests/test_reducibility_hints.py ./checker.exe || fail "Lean reducibility hint tests"
python3 ../tools/lean-template-import/tests/test_omega_constraint_sharing.py ./checker.exe || fail "Omega constraint sharing tests"
python3 ../tools/lean-template-import/tests/test_projection_order.py ./checker.exe || fail "projection scheduling tests"
python3 ../tools/lean-template-import/tests/test_exposed_projection.py ./checker.exe || fail "exposed projection tests"
python3 ../tools/lean-template-import/tests/test_nat_linear_scheduling.py ./checker.exe || fail "Nat-linear scheduling tests"
python3 ../tools/lean-template-import/tests/test_same_head_congruence.py ./checker.exe || fail "same-head argument congruence tests"

python3 ../tools/lean-template-import/tests/test_verified_numeral_wrappers.py ./checker.exe || fail "checked numeral wrapper tests"
python3 ../tools/lean-template-import/tests/test_computed_scalars.py ./checker.exe || fail "computed scalar operand tests"
python3 ../tools/lean-template-import/tests/test_local_arithmetic.py ./checker.exe || fail "local arithmetic tests"
python3 ../tools/lean-template-import/tests/test_closed_certificates.py ./checker.exe || fail "checked closed certificate tests"
python3 ../tools/lean-template-import/tests/test_context_validation.py ./checker.exe || fail "staged context validation tests"

python3 ../tools/lean-template-import/tests/test_string_literals.py ./checker.exe || fail "string literal node tests"
python3 ../tools/lean-template-import/tests/test_nightly_decision_frames.py ./checker.exe || fail "nightly decision frame tests"

python3 ../tools/lean-template-import/tests/test_fixpoint_proofs.py ./checker.exe ||
    fail "nightly fixpoint proof tests"

python3 ../tools/lean-template-import/tests/test_mutual_import.py ./checker.exe ||
  fail "production mutual-import regression tests"
python3 ../tools/lean-template-import/tests/test_nested_record_recursors.py ./checker.exe ||
  fail "nested record recursor regression tests"
python3 ../tools/lean-template-import/tests/test_verified_division.py ./checker.exe ||
  fail "verified division, remainder and right shift: actual Lean, forged bodies and fallbacks"

python3 ../tools/lean-template-import/tests/test_verified_gcd.py ./checker.exe ||
  fail "verified gcd tests failed"
python3 ../tools/lean-template-import/tests/test_verified_bitwise.py ./checker.exe \
  || fail "verified bitwise runtime checks failed"
python3 ../tools/lean-template-import/tests/test_verified_worker_booleans.py ./checker.exe \
  || fail 'verified worker Boolean conversion tests'
python3 ../tools/lean-template-import/tests/test_native_arithmetic_unfolding.py ./checker.exe \
  || fail 'native arithmetic unfolding checks'

# This builds a temporary extracted validator for open worker equations and
# the actual decision frame; no GMP worker shortcut is granted by the test.
python3 ../tools/lean-template-import/tests/test_verified_worker_equations.py ./checker.exe ||
  fail "verified worker equations: universe scope, actual schemas and forged controls"

# Nat-measure worker certificates remain separate from enabling GMP proposals.
python3 ../tools/lean-template-import/tests/test_verified_measure_worker_equations.py ./checker.exe ||
  fail "verified Nat-measure workers: actual gcd/bitwise entries and forged controls"

echo "failures: $failures"
[ "$failures" -eq 0 ]
