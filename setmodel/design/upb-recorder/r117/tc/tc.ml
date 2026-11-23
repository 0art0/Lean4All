(* run 117: time the unshared compiler [mvp_compile] on the real block (the sub-computation of keyb's beta arm) *)
let () =
  match Rec3.prepf with
  | None -> print_endline "PREP NONE"
  | Some p ->
    let ((((((d, tg), md2), ft), _ft2), _b), _md') = p in
    let t0 = Unix.gettimeofday () in
    let c = NestedMvpCompile.mvp_compile Rec3.r83_hxf d Rec3.kn tg md2 ft in
    let n = Stdlib.List.length (Obj.magic c.PCUICAst.PCUICEnvironment.ind_bodies : Obj.t list) in
    Printf.printf "COMPILE bodies %d (%.1fs)\n%!" n (Unix.gettimeofday () -. t0);
    let t0 = Unix.gettimeofday () in
    let c = NestedMvpCompile.mvp_compile Rec3.r83_hxf d Rec3.kn tg md2 ft in
    let n = Stdlib.List.length (Obj.magic c.PCUICAst.PCUICEnvironment.ind_bodies : Obj.t list) in
    Printf.printf "COMPILE again bodies %d (%.1fs)\n%!" n (Unix.gettimeofday () -. t0)
