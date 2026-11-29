Run 153 re-certification of NEW421 = NEW419 (renamed) ++ P150 (424 pairs) against
global_constraints typing_environment after the merge of fully-annotated-syntax.
Level renaming: PCUICCumulativitySpec.1227/1231/1249/1257/1473 -> .1232/.1236/.1254/.1262/.1506
(the old levels are gone from the new env; all other table levels are still present).
head.v = lines 1-26 of ../r144/c_r144.v (mvp_tab_certw with witness wof); pairs.txt = the 424 pairs,
split in 12 chunks (split -n l/12); each probe: prs := chunk; cres := map (mvp_tab_certw phi [(p, wof cs p)]) prs.
Result: 424 true, 0 false (r_ch_*.txt), 346-~880 s each, ~2.3 GB, 12 in parallel.
