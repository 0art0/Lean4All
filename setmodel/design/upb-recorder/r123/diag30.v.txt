(* run 123, diag30: the block built under the checking oracle against the block built under the all-true oracle *)
Definition same30 (P P' : PT) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  let '(d1, tg1, md21, ft1, ft21, b1, md1) := P' in
  let bo := b.(bsh_mt).(ind_bodies) in let bo1 := b1.(bsh_mt).(ind_bodies) in
  let diff := filter (fun p : nat * (one_inductive_body * one_inductive_body) => negb (p.2.1 == p.2.2)) (idx (combine bo bo1)) in
  [ "SAME mt_eq=" ^ b28 (b.(bsh_mt) == b1.(bsh_mt)) ^ " bodies=" ^ string_of_nat #|bo| ^ "/" ^ string_of_nat #|bo1|
      ^ " ntab=" ^ string_of_nat #|bsh_T b| ^ "/" ^ string_of_nat #|bsh_T b1|
      ^ " md2_eq=" ^ b28 (md2 == md21) ^ " diff_bodies=" ^ nl29 (map fst diff) ] ++
  firstn 40 (map (fun p : nat * (one_inductive_body * one_inductive_body) =>
     "SAME diff body=" ^ string_of_nat p.1 ^ " name=" ^ p.2.1.(ind_name) ^ " sort_eq=" ^ b28 (p.2.1.(ind_sort) == p.2.2.(ind_sort))
       ^ " indices_eq=" ^ b28 (p.2.1.(ind_indices) == p.2.2.(ind_indices))
       ^ " type_eq=" ^ b28 (p.2.1.(ind_type) == p.2.2.(ind_type))
       ^ " nctors=" ^ string_of_nat #|p.2.1.(ind_ctors)| ^ "/" ^ string_of_nat #|p.2.2.(ind_ctors)|
       ^ " diff_ctors=" ^ nl29 (map fst (filter (fun c : nat * (constructor_body * constructor_body) => negb (c.2.1 == c.2.2))
                                   (idx (combine p.2.1.(ind_ctors) p.2.2.(ind_ctors)))))) diff).
Definition prepuk (kb : bool) (u : sort -> sort -> bool) := @prep (orcu u) kb tt.
