# run 114: re-recorded / re-certified universe queries after the BasicAst re-quote

Untrusted tooling (scratch copies). Recorder = head3.v + body3.v + diag3..7.v + ext3.v, extracted
(`Separate Extraction prepf chku argdgu cvdg fvdg argtu fvtu cffu defmov ntab srt seqb`), driven by
main3.ml (module Rec3), built with run_build4.sh / build4.sh (Rocq extraction ~10 min, ocamlopt ~10 min,
7.7 GB). The born table is built under orc_f (`prepf := @prep orc_f tt`, module init ~10 min);
every conjunct j is then run with oracle refl || cert (RECALL=1: uncertified -> true unless in FALSEF).

chku codes: 0 closure, 1 allb_k (Some Le), 2 ctors lead, 3 red, 4 cons_k, 5 keyb_k (key*10+code;
3 copy_order, 4 s2_key, 5 beta), 6 copies_valid, 7 capb at Le (n12), 8 recb&&caps_closed, 9 origs,
10 full mvp_born_okb_gue at Le := mvp_tab_levels_e d' md0 md T with mvp_acb_n12, 11 raw n12 args
(entry*100+arg), 12 allb, 13 ctorsb, 14 keyb, 15 consb.
DIAG modes: cv (copies validity), arg:<args> (sopenz12 sub-step code), fv:<copies> (field validity codes),
pr:<args>/<copies> (terms), cf (first failing capb sub-check, None vs Le), attr (flip each FALSEF pair).

Certification: mk.sh + runc.sh (mvp_tab_certw phi [(p, wof cs p)], universe-only Rocq), parse.py.
Batch 1: 291 queried pairs (all-true recording) -> 281 true, 10 false. Batch 2: 15 new -> 7 true, 8 false.
Fixed point: cert2.txt = 289 true pairs, false2.txt = 17 false pairs (run3: every uncertified query is in false2).
These replace ok115/C49/C111/r112 certified_pairs (stale after the re-quote).

Outputs: run3.out (all conjuncts, cert2), key1.out (keyb, 1298 s native), attr.out, cf.out, fv.out,
arg1.out, P14.out (Rocq, verified), P15.out (Rocq, verified). Probes: mkp.sh / mkp15.sh + runp.sh.
