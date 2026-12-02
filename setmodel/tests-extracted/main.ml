(* Driver of the opt-in extracted check (run 154): runs the extracted wrapper gate
   [mvp_env_okb_nb] (oracle orc169, run 169; orc161 in run 161) on the quoted environment [cs_Sigma] of
   tests-long/ConvSpecDefs.v; exit code 0 iff it returns true. *)
let () =
  let t0 = Unix.gettimeofday () in
  let r = CsExt.cs_run () in
  let t1 = Unix.gettimeofday () in
  Printf.printf "mvp_env_okb_nb [] cs_Sigma = %b\nwall %.1f s\n%!" r (t1 -. t0);
  exit (if r then 0 else 1)
