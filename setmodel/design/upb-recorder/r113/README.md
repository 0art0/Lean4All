Run 113 real-env probe P13. Source = first 491 lines of `../r112/q/Q2.v`
(i.e. P8 header + body.v + mid1.v + NEW (139 certified pairs) + Utab/uo),
followed by `P13_tail.v`. Table built under `orc_f` (`P0 := @prep orc_f tt`),
checked under `orcu uo`. prop_checker_flags. 3061 s wall, 4.6 GB RSS.
Output in `P13.out`:
- Eval 1 (2064 s): 78 entries; prep's Le equals `mvp_tab_levels_e d' md' md2 (bsh_T b)`
  (LevelSet.equal true); copy_capb_g_l at Le with acb = mvp_acb_n12 (raw args)
  fails at 14 15 18 26 27 28 30; raw n12 arg failures 26/3 27/1 28/1 30/1.
- Eval 2 (991 s): rechained n12 args fail at the same 4; mvp_rcd_args_eqb
  fails at 28 entries; copy_capb with mvp_acb_n12r: same 7 failures.
