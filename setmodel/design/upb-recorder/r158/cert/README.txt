Run 158 re-certification of the universe table after the upstream rebase of 11-30
(the quoted typing_environment was regenerated with new universe level numbering: 1455 level
occurrences of NEW421 are no longer in cs_U, so NEW421 / orc421 no longer certify anything and
mvp_env_okb_nb [] cs_Sigma is false with orc421).
pairs.txt = P158, the 281 pairs queried by the extracted wrapper gate on cs_Sigma (convSpec0 env,
191 pairs) and by the born arm on the typing top block (148), recorded natively to a fixpoint and
filtered by mvp_tab_certw (12 queried pairs are false and are not in the table).
Certification: same method as r153 (head = ../../r153/cert/head.v.txt), 10 chunks (split -n l/10),
each probe: prs := chunk; cres := map (mvp_tab_certw phi [(p, wof cs p)]) prs; Eval vm_compute.
Result: 281 true, 0 false (r_ch_*.txt), < 10 min each, 10 in parallel.
