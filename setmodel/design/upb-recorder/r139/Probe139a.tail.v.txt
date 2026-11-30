From MetaRocq.SetModel Require Import NestedMvpNonUniform NestedMvpNonUniformCheck2 NestedMvpNpIndSortsB.
(* run 138 native upb recorder: the upb queries of mvp_np_checkb2 (fold env and rest0). *)
Definition mkprep (_ : unit) : global_declarations * mutual_inductive_body :=
  let r := mkb0 rest0 in (r.1, mvp_kk_ren r.2 kn md).
From MetaRocq.SetModel Require Import NestedMvpInferAP NestedMvpConvTmpl NestedMvpConvPTmpl NestedMvpConvRup3.
(* run 139 T1: np_checkb2 under the certified table cert419 + the 4 true pairs of c_r138 (cres = [T;F;F;T;T;T]) *)
Definition NEW4 : list (sort * sort) := [
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.191", 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "MetaRocq.Common.Universes.2081", 0)], mk [(Level.lzero, 0); (Level.level "Stdlib.Lists.List.400", 0)]);
  (mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0)], mk [(Level.lzero, 0); (Level.level "MetaRocq.Common.BasicAst.644", 0); (Level.level "Stdlib.Lists.List.970", 0)]);
  (mk [(Level.level "Stdlib.MSets.MSetInterface.28", 0)], mk [(Level.level "MetaRocq.Common.Universes.2303", 0)]);
  (mk [(Level.level "MetaRocq.Common.Universes.2303", 0)], mk [(Level.level "MetaRocq.Common.Universes.2081", 0)])].
Definition uo423 (s s' : sort) : bool := uo419 s s' || existsb (fun p => (p.1 == s) && (p.2 == s')) NEW4.
Definition orc_t : mvp_orc := orcu uo423.
Time Definition r139a := Eval vm_compute in
  let p := mkprep tt in
  (@mvp_np_checkb2 orc_t p.1 kn p.2, @mvp_np_checkb2 orc_t rest0 kn md).
Print r139a.
