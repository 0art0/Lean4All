From MetaRocq.SetModel Require Import NestedMvpBornL10 NestedMvpBornMt NestedMvpConvD10 NestedMvpBornL11.
Section D25p.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition gul12 (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul12 true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
Definition gul12b (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul12b true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
Definition gul13 (md0 : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul13 true Σ kn tg md (acb15 Σ kn tg md) (fun T => mvp_tab_levels_e Σ md0 md T) b.
End D25p.
Definition gul12u (P : PT) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @gul12 (orcu u) ft ft2 d' kn tg md2 md' b.
Definition gul12bu (P : PT) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @gul12b (orcu u) ft ft2 d' kn tg md2 md' b.
Definition gul13u (P : PT) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @gul13 (orcu u) ft ft2 d' kn tg md2 md' b.
(* ntab; (closure, ctors red, cons, copies_valid, recb, origs, args);
   (allb d10, cap gul12 first failing sub-check per entry, ctors lead gul12);
   (key msh_mt gul12, key bsh_mt gul12b); (gul12, gul12b, gul13) *)
Definition P25 (P : PT) :=
  ((chku P 0 uo, chku P 3 uo, chku P 4 uo, chku P 6 uo, chku P 8 uo, chku P 9 uo, chku P 11 uo),
   (al11u P uo, capfl11u P uo, ct11u P uo),
   (kys11u P uo, kys11bu P uo),
   (gul12u P uo, gul12bu P uo, gul13u P uo)).
