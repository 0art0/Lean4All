From MetaRocq.SetModel Require Import NestedMvpBornL10 NestedMvpBornMt.
Section D24.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition gul10 (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul10 true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
Definition gul10b (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul10b true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
Definition gul11 (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul11 true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
End D24.
Definition gul10u (P : PT) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @gul10 (orcu u) ft ft2 d' kn tg md2 md' b.
Definition gul10bu (P : PT) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @gul10b (orcu u) ft ft2 d' kn tg md2 md' b.
Definition gul11u (P : PT) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @gul11 (orcu u) ft ft2 d' kn tg md2 md' b.
(* ntab; (closure, ctors red, cons, copies_valid, recb, origs, args); (lead d8, allb d8, allb d9);
   (cap gul9, cap gul10, ctors lead gul9, ctors lead gul10);
   (key msh_mt gul9, key bsh_mt gul9, key msh_mt gul10, key bsh_mt gul10); (gul9, gul10, gul10b, gul11) *)
Definition P24 (P : PT) :=
  ((chku P 0 uo, chku P 3 uo, chku P 4 uo, chku P 6 uo, chku P 8 uo, chku P 9 uo, chku P 11 uo),
   (ld8u P uo, al8u P uo, al10u P uo),
   (capfl9u P uo, capfl10u P uo, ct9u P uo, ct10u P uo),
   (kys9u P uo, kys9bu P uo, kys10u P uo, kys10bu P uo),
   (gul9u P uo, gul10u P uo, gul10bu P uo, gul11u P uo)).
