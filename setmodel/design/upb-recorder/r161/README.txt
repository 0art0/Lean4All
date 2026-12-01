Run 161 re-certification of the universe table after the upstream rebase of 12-01
(0ae8ed1cb "Record source opacity on constants" shifts the universe levels of Environment.v,
e.g. Environment.8804 -> Environment.8809): with orc158, mvp_env_okb_nb [] cs_Sigma is false
(tests-long/ConvSpecC1.v fails); 16 pairs of P158 no longer certify.
Recording: tests-extracted pipeline with genr.py.txt (adds cs_runo (oracle-parametric gate),
ty_certw, ty_p158 to the extraction) and main.ml.txt (records the pairs queried by the wrapper
gate on cs_Sigma to a fixpoint, certifying each natively): 191 certified queried pairs,
of which 189 in P158 and 2 new; 12 queried pairs are false (gate passes without them).
pairs.txt = P161 (283): the 265 P158 pairs that still certify, the 2 new pairs, and the 16 stale
P158 pairs with Environment.8804 renamed to Environment.8809 (typing-block pairs, kept for the
born arm on the typing top).
Certification: r153 method (head = ../r153/cert/head.v.txt), 10 chunks,
cres := map (mvp_tab_certw phi [(p, wof cs p)]) prs; Eval vm_compute.  Result: 283 true (r_ch_*.txt).
