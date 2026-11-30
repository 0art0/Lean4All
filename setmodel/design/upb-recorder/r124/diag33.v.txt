(* r124 T3: the oracle original-sort check on the pre-environment block *)
From MetaRocq.SetModel Require Import NestedMvpOrigSortU.
Definition cso33u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  [ "CSO syn=" ^ b28 (mvp_copy_sorts_okb d' kn tg md2)
    ^ " u=" ^ b28 (mvp_copy_sorts_okb_u (orc := orcu u) d' kn tg md2) ].
