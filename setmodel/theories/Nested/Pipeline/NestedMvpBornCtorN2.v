(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICReflect MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu.
Require MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpLateG.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLeadGx.
Require MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Require MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.Syntax.PCUICClosed.
Require MetaRocq.PCUIC.Typing.PCUICClosedTyp MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningTyp MetaRocq.PCUIC.PCUICAnnotatedCumulTyping.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Require MetaRocq.SetModel.Nested.NestedMvpCapT.

Module NestedMvpBornLeadN2.
(** * Run 125 (L2d): the born lead check at the n2 lead

    The emitted copy of a fixed field reads the switched reduct
    [mvp_red_sw_b2], which may differ from the field even before the first
    born field (it strips an up marker).  The copy lead of the parametric
    constructor typing ([copy_ncc_typed_genlx_f], NestedMvpCtorTyping.v)
    then has to stop at the first field whose reduct changes, earlier than
    the lead of the born route ([mvp_born_first_g]).  Here:
    - [mvp_born_leadb_gy]: the born lead check [mvp_born_leadb_gx]
      (NestedMvpBornLeadGx.v) at an arbitrary lead [gb] (by conversion the
      former one at [gb := mvp_born_first_g bat 0 Tc], [mvp_born_leadb_gy_gx]),
      with its unfolding [mvp_born_leadb_gy_spec];
    - [mvp_born_first_n2 bat fxt fxs]: the first field that is born or whose
      reduct [fxt] or sort [fxs] changes; it is at most the born lead and every
      field before it is non-born with an unchanged reduct
      ([mvp_born_first_n2_le], [mvp_born_first_n2_lt]);
    - [mvp_born_leadb_n2]: the instance at [gb := mvp_born_first_n2]. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICReflect MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Import MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIx MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxK MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpLateG MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLeadGx.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Local Abbreviation bres := (option (mvp_btab * inductive * mvp_key * list term)).

Section BornGY.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).
Context (target : kername).
Context (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (Tc : context).
Context (bat : nat -> term -> bres).

Definition mvp_born_leadb_gy (gb : nat) (bc : one_inductive_body) (c : constructor_body) : bool :=
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  alli (fun i d => (i <=? gb) || negb (mvp_born_betaf target k i d)) 0 Tc &&
  (if g <=? gb then true else
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c) &&
   alli (fun i d => (i <=? gb) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf target k i d ||
      isSome (bat i d.(decl_type)) ||
      mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 Tc)) g1 i d) 0 Tc).

Lemma mvp_born_leadb_gy_gx bc c :
  mvp_born_leadb_gy (mvp_born_first_g bat 0 Tc) bc c = mvp_born_leadb_gx lic lsc target C cmd k Tc bat bc c.
Proof. reflexivity. Qed.

Lemma mvp_born_leadb_gy_spec gb bc c : mvp_born_leadb_gy gb bc c ->
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gb in
  (forall i d, nth_error Tc i = Some d -> gb < i -> mvp_born_betaf target k i d = false) /\
  (gb < g ->
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gb bc c) /\
   (forall i d, nth_error Tc i = Some d -> gb < i -> no_ind_occ C d.(decl_type) ->
      mvp_born_betaf target k i d = false -> bat i d.(decl_type) = None ->
      mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 Tc)) g1 i d)).
Proof.
  rw /mvp_born_leadb_gy. cbv zeta.
  set g := mvp_slead target mvp_ssw k 0 Tc.
  set g1 := Nat.min (mvp_slead target true k 0 Tc) gb.
  have nth : forall (f : nat -> context_decl -> bool) i d, alli f 0 Tc -> nth_error Tc i = Some d -> f i d.
  { intros f i d. have : forall n, alli f n Tc -> nth_error Tc i = Some d -> f (n + i) d; [|by move=> h /(h 0)].
    clear. induction Tc as [|d0 F IH] in i |- *; intros n ha hn; [by destruct i|]. cbn in ha. move/andP: ha => [h1 h2].
    destruct i as [|i]; cbn in hn.
    - case: hn => <-. by rw Nat.add_0_r.
    - rw -Nat.add_succ_comm. exact (IH _ _ h2 hn). }
  move/andP => [h1 h2]. split.
  - intros i d hn hlt. have := nth _ _ _ h1 hn. cbn. destruct (Nat.leb_spec i gb); [lia|]. cbn.
    by destruct mvp_born_betaf.
  - intros hlt. destruct (Nat.leb_spec g gb); [lia|]. move/andP: h2 => [h3 h4]. split; [exact h3|].
    intros i d hn hi ho hbf hb. have := nth _ _ _ h4 hn. cbn. destruct (Nat.leb_spec i gb); [lia|].
    by rw ho hbf hb.
Qed.

Context (fxt : term -> term) (fxs : term -> sort -> sort).

Definition mvp_born_xn2 (q : nat) (d : context_decl) : term :=
  subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)).

Fixpoint mvp_born_first_n2 (q : nat) (F : context) : nat :=
  match F with
  | [] => 0
  | d :: F => match bat q d.(decl_type) with
    | Some _ => 0
    | None => if (fxt (mvp_born_xn2 q d) == mvp_born_xn2 q d) &&
                 (fxs (mvp_born_xn2 q d) d.(decl_sort)@[k.1.2] == d.(decl_sort)@[k.1.2])
              then S (mvp_born_first_n2 (S q) F) else 0
    end
  end.

Lemma mvp_born_first_n2_le q F : mvp_born_first_n2 q F <= mvp_born_first_g bat q F.
Proof.
  induction F as [|d F IH] in q |- *; cbn; [lia|].
  destruct (bat q d.(decl_type)); [lia|]. destruct (_ && _); [|lia]. specialize (IH (S q)). lia.
Qed.

Lemma mvp_born_first_n2_lt q F i d : nth_error F i = Some d -> i < mvp_born_first_n2 q F ->
  bat (q + i) d.(decl_type) = None /\ fxt (mvp_born_xn2 (q + i) d) = mvp_born_xn2 (q + i) d /\
  fxs (mvp_born_xn2 (q + i) d) d.(decl_sort)@[k.1.2] = d.(decl_sort)@[k.1.2].
Proof.
  induction F as [|d0 F IH] in q, i |- *; [by destruct i|]. cbn.
  destruct (bat q d0.(decl_type)) eqn:hb; [lia|].
  destruct (fxt (mvp_born_xn2 q d0) == mvp_born_xn2 q d0) eqn:he; cbn; [|lia].
  destruct (fxs (mvp_born_xn2 q d0) _ == _) eqn:he2; cbn; [|lia].
  destruct i as [|i]; cbn.
  - intros [= <-] _. rw Nat.add_0_r. split; [exact hb|]. split; [exact (eqb_eq _ _ he)|exact (eqb_eq _ _ he2)].
  - intros hn hlt. rw -Nat.add_succ_comm. apply IH; [exact hn|lia].
Qed.

Definition mvp_born_leadb_n2 (bc : one_inductive_body) (c : constructor_body) : bool :=
  mvp_born_leadb_gy (mvp_born_first_n2 0 Tc) bc c.
End BornGY.
End NestedMvpBornLeadN2.

Module NestedMvpFixN2.
(** * Run 125 (D124-1, L2b): the emitted n2 fixed arm as an instance of the
    abstract fixed arm of Section CopyF ([NestedMvpCtorTyping.v]).

    The emitted copy field of a non-born fixed field is the switched reduct
    [mvp_red_sw_b2] at the switched source [mvp_src_sw_b2]
    ([NestedMvpBornNu.v]).  [copy_fix_ok_n2] gives the abstract fixed-arm
    obligation [copy_fix_ok] at this instance from the one at the beta
    instance ([copy_fix_ok_beta]) and a decidable per-field check
    [mvp_fix_n2b]: the switched field is the beta one (term and sort), or it
    is certified ([mvp_red_certb], replayed by [mvp_red_certb_typed]) over a
    field the beta arm keeps. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.Typing.PCUICClosedTyp MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.Typing.PCUICWeakeningTyp MetaRocq.PCUIC.Syntax.PCUICReflect MetaRocq.PCUIC.PCUICAnnotatedCumulTyping.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Import MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpCapT MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3.
Import MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Import PCUICEnvironment.

(** ** The per-field check *)
Section FixN2B.
Context {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.
Context (sb : bool) (Σ : global_declarations) (target : kername).

Definition mvp_fix_n2b (g q : nat) (X : term) (s : sort) : bool :=
  let r := mvp_red_sw_b2 Σ target sb X in
  let σ := mvp_src_sw_b2 Σ target sb X s in
  ((r == mvp_beta_or_b target mvp_ssw X) && (σ == mvp_fix_sort_beta target X s)) ||
  (mvp_red_certb Σ target X && (mvp_beta_or_b target mvp_ssw X == X) && (mvp_fix_sort_beta target X s == s) &&
   ((q <? g) ==> ((r == X) && (σ == s))) &&
   (relevance_of_sort σ == relevance_of_sort s) && (closedn 0 X ==> closedn 0 r)).

End FixN2B.

Lemma arities_env_lookup_fresh (Σ : global_env_ext) target m :
  fresh_global target Σ.1.(declarations) ->
  forall k d, lookup_global Σ.1.(declarations) k = Some d -> lookup_env (arities_env Σ target m).1 k = Some d.
Proof.
  intros ftg k d h. rw /arities_env /lookup_env /=.
  case: (eqb_spec k target) => [e|_]; [|exact h].
  subst k. move: ftg => /fresh_global_iff_lookup_global_None e. congruence.
Qed.

(** ** The discharge *)
Section FixN2.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body) (cps : list nested_body_view).
Context {hup : mvp_up_sound (global_constraints Σ0)} (ftg : fresh_global target Σ0.(declarations)).
Context (k : mvp_key) (kc : list nested_binder) (sb : bool).

Let mt := nested_declaration_block target md.(ind_universes) (mvp_params md)
  (mvp_originals Σ0.(declarations) kn target md) cps.
Let Σt := arities_env (Σ0, md.(ind_universes)) target mt.

Lemma copy_fix_ok_n2 (wfΣt : wf Σt.1) A g L G fb :
  copy_fix_ok Σ0 kn target md cps k kc (fxt := mvp_beta_or_b target mvp_ssw) (fxs := mvp_fix_sort_beta target) A g L G fb ->
  (forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ k.1.1 d.(decl_type) = true -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_fix_n2b sb Σ0.(declarations) target g #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[k.1.2])
       d.(decl_sort)@[k.1.2]) ->
  copy_fix_ok Σ0 kn target md cps k kc (fxt := mvp_red_sw_b2 Σ0.(declarations) target sb)
    (fxs := mvp_src_sw_b2 Σ0.(declarations) target sb) A g L G fb.
Proof.
  intros hfb hfx Ξ1 d Ξ2 Ξc eA hno hfbn hl hw hi1 hi2 hi3.
  have hb := hfb Ξ1 d Ξ2 Ξc eA hno hfbn hl hw hi1 hi2 hi3.
  have hc := hfx Ξ1 d Ξ2 eA hno hfbn.
  move: hb hc. rw /copy_fix_at /mvp_fix_n2b.
  set X := subst _ _ _. set s := d.(decl_sort)@[k.1.2].
  set Γ := ind_params md ,,, (Ξc ++ nested_binders_context kc).
  move=> [[hl1 hl2] [hty [hrel hr0]]] hc. apply Bool.orb_true_elim in hc. destruct hc as [hc|hc].
  { move/andP: hc => [h1 h2]. rw (eqb_eq _ _ h1) (eqb_eq _ _ h2). exact ((hl1, hl2), (hty, (hrel, hr0))). }
  move: hc => /andP [/andP [/andP [/andP [/andP [hcert heb] hes] hlead] hrs] hcl].
  rw (eqb_eq _ _ heb) (eqb_eq _ _ hes) in hty hrel hr0.
  have hs : mvp_up_sound (global_ext_constraints Σt) := mvp_up_sound_ext Σt hup.
  have hlk := arities_env_lookup_fresh (Σ0, md.(ind_universes)) target mt ftg.
  destruct (mvp_red_certb_typed Σt wfΣt Σ0.(declarations) target hlk sb Γ X s hty hcert) as [hrt htr].
  split; [split|split; [exact hrt|split]].
  - intros hq. move: hlead => /implyP h. move: (h (introT (Nat.ltb_spec0 _ _) hq)) => /andP [h1 _]. exact (eqb_eq _ _ h1).
  - intros hq. move: hlead => /implyP h. move: (h (introT (Nat.ltb_spec0 _ _) hq)) => /andP [_ h2]. exact (eqb_eq _ _ h2).
  - rw (eqb_eq _ _ hrs). exact hrel.
  - intros hbX hclX.
    set r := mvp_red_sw_b2 _ _ _ X. set σ := mvp_src_sw_b2 _ _ _ X s.
    have hclr : closedn 0 r := implyP hcl hclX.
    have hwn : wf_local Σt (Γ ,, vass d.(decl_name) σ r).
    { apply localenv_cons_abs; [exact hw|].
      have [_ hlt0] := All_local_env_tip (typing_wf_local (hr0 hbX hclX)).
      exact (lift_typing_resort _ _ _ _ _ _ _ _ _ (eqb_eq _ _ hrs) hlt0 hrt). }
    have h0 := type_Rel Σt _ 0 (vass d.(decl_name) σ r) hwn eq_refl. cbn in h0.
    rw (lift_closed _ _ _ hclr) in h0.
    have hXw := weakening (gcc := gcc) Σt Γ [vass d.(decl_name) σ r] _ _ wfΣt hwn hty.
    rw (lift_closed _ _ _ hclX) in hXw. cbn in hXw.
    exact (snd (mvp_red_certb_typed Σt wfΣt Σ0.(declarations) target hlk sb _ X s hXw hcert) _ h0).
Qed.

End FixN2.
End NestedMvpFixN2.

(* ---- run 212: host file NestedMvpBornCtorN2.v ---- *)
(** * Run 125 (L2d): the emitted copy constructor of a new key is typed

    The emitted born block ([mvp_bshare_bixk_n3]) compiles the copies of
    the table keys with [mvp_copies_T_bixk_n2].  For a NEW key (not in the
    share keys) the copy constructor [mvp_copy_constructor_bixk_n2] is the
    generic constructor of Section CopyF (NestedMvpCtorTyping.v) at
    - the oracle capture test [cso := mvp_cap_sort_okb_u],
    - the reduct [fxt := mvp_red_sw_b2] and its source [fxs := mvp_src_sw_b2],
    - the born override [mvp_born_fb_n3]
    (NestedMvpBornN2Bridge.v).  [born_ctor_typed_n2] types it with
    [copy_ncc_typed_genlx_f]:
    - the fixed arm is the β-form [copy_fix_ok] ([hfix0], given by
      [copy_fix_ok_beta] on the old route) moved to the n2 reduct by the
      per-field check [mvp_fix_n2b] ([copy_fix_ok_n2], NestedMvpFixN2.v);
    - the born fields are discharged by the decidable typing check
      [mvp_born_tyck] in the exact copy context ([copy_born_ok_tyck],
      NestedMvpBornFieldCk.v), whose context relation is carried by the chain
      ([mvp_copy_ctxf_step]);
    - the block body equation is [mvp_block_T_bixk_n2_body] below.
    The lead [g] is a parameter with its obligations; their decidable form
    is the business of the final assembly (T4). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICTyping
  PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
  NestedMutualChecking NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpInfer NestedMvpConv
  NestedMvpLateG NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpCapT
  NestedMvpCtorTyping NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpBornN2Bridge
  NestedMvpBornFieldCk NestedMvpILead NestedMvpCvLead NestedMvpBornOld.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping NestedMvpBornCtorN2.NestedMvpFixN2 NestedMvpBornCtorN2.NestedMvpBornLeadN2.
Import MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.NestedMvpCapTSound.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpLateG.
Import MetaRocq.SetModel.Nested.NestedMvpLateG.NestedMvpS2L.
Set Default Goal Selector "!".

Import PCUICEnvironment.

(** ** The bodies of the emitted copies *)
Section BixN2Body.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key).

Lemma mvp_copies_of_bixk_n2_length T k : #|mvp_copies_of_bixk_n2 sb Σ target md ik keys T k| = mvp_width Σ k.
Proof. rw /mvp_copies_of_bixk_n2 mvp_width_container. destruct (mvp_container Σ k); [apply length_map|reflexivity]. Qed.

Lemma mvp_copies_T_bixk_n2_nth T k cmd b bc : In k (mvp_bkeys T) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc ->
  nth_error (mvp_copies_T_bixk_n2 sb Σ target md ik keys T) (mvp_base_in Σ (mvp_bkeys T) k + b) =
  Some (mvp_copy_body_bixk_n2 sb Σ target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
Proof.
  intros hin hc hb.
  have hw : b < mvp_width Σ k by rw mvp_width_container hc; apply nth_error_Some_length in hb.
  have e : nth_error (mvp_copies_of_bixk_n2 sb Σ target md ik keys T k) b =
    Some (mvp_copy_body_bixk_n2 sb Σ target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc)
    by rw /mvp_copies_of_bixk_n2 hc nth_error_map hb.
  rw -e /mvp_copies_T_bixk_n2. clear e hc hb. generalize (mvp_bkeys T) hin. intros K hK.
  induction K as [|k' K IH]; [destruct hK|]. cbn [map concat mvp_base_in].
  destruct (eqb_spec k k') as [<-|ne].
  - rw nth_error_app_lt //. now rw mvp_copies_of_bixk_n2_length.
  - destruct hK as [->|hK]; [congruence|].
    rw nth_error_app_ge; rw mvp_copies_of_bixk_n2_length; [lia|].
    rw -(IH hK). f_equal. lia.
Qed.

Lemma mvp_block_T_bixk_n2_body univs T k cmd b bc : In k (mvp_bkeys T) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc ->
  ∑ bt, (nth_error (nested_declaration_block target univs (mvp_params md) (mvp_originals Σ kn target md)
           (mvp_copies_T_bixk_n2 sb Σ target md ik keys T)).(ind_bodies)
           (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys T) k + b)) = Some bt) ×
    (bt.(ind_sort) = mvp_cap_sort_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd bc.(ind_sort)@[k.1.2]) ×
    (bt.(ind_indices) = nested_binders_context (mvp_bcaps T k ++ mvp_copy_indices k bc)).
Proof.
  intros hin hc hb. cbn [nested_declaration_block ind_bodies]. rw nth_error_mapi.
  have lo : #|mvp_originals Σ kn target md| = #|md.(ind_bodies)| by rw /mvp_originals length_map.
  rw nth_error_app_ge; [lia|]. rw lo.
  replace (#|md.(ind_bodies)| + _ - #|md.(ind_bodies)|) with (mvp_base_in Σ (mvp_bkeys T) k + b) by lia.
  rw (mvp_copies_T_bixk_n2_nth T k cmd b bc hin hc hb). cbn.
  eexists; split; [reflexivity|split; [apply mvp_cap_sort_u_t|reflexivity]].
Qed.

End BixN2Body.

(** ** The emitted copy constructor of a new key *)
Section BornCtorN2.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (sb : bool) (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Context (ik keys : list mvp_key) (T : mvp_btab).
Let cps := mvp_copies_T_bixk_n2 sb D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let Σt := arities_env Σ target mt.
Let uabs := abstract_ind_instance mt.
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.
Context {lic : context -> list term -> context -> bool} {hlic : mvp_lic_sound Σ0 lic}
  {hlic_of : mvp_lic_le D lic}.
Context {lsc : context -> term -> Sort.t -> bool} {hlsc : mvp_lsc_sound Σ0 lsc}
  {hlsc_of : mvp_lsc_le D lsc}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb D kn target md)
  (hcps0 : md.(ind_bodies) = [] -> cps = []).

Local Abbreviation kcT k := (mvp_bcaps T k).
Local Abbreviation cso := mvp_cap_sort_okb_u.
Local Abbreviation fxt := (mvp_red_sw_b2 D target sb).
Local Abbreviation fxs := (mvp_src_sw_b2 D target sb).

Theorem born_ctor_typed_n2_g (wfΣt : wf Σt.1)
  {cv : context -> Sort.t -> term -> term -> bool} (hcv : mvp_cv_sound Σt cv)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T))
  (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u #|mvp_originals D kn target md| (vc v) =
     nested_field_target target u #|mvp_originals D kn target md| v)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (hF : forall L F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 L F =
     mvp_fields (mvp_copy_field_gbft target md cso fxt (kcT k) (mvp_base_in D (mvp_bkeys T) k) vc fb k.1.1 cmd k) 0 L F)
  (g : nat) (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hglead : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic k.1.1 cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hrf : forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> no_ind_occ k.1.1 d.(decl_type) = false ->
     fb q d.(decl_type) = None ->
     mvp_classify k.1.1 (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) <> mk_fixed)
  (hbg : copy_born_lead (List.rev c.(cstr_args)) fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[k.1.2]) = Some t' -> G Ξ1)
  (hfix0 : copy_fix_ok Σ0 kn target md cps k (kcT k) (fxt:=mvp_beta_or_b target mvp_ssw) (fxs:=mvp_fix_sort_beta target)
     (List.rev c.(cstr_args)) g L G fb)
  (hn2 : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> no_ind_occ k.1.1 d.(decl_type) = true ->
     fb #|Ξ1| d.(decl_type) = None ->
     mvp_fix_n2b sb D target g #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2])
  (hty : forall Ξ1 d Ξ2 v, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> fb #|Ξ1| d.(decl_type) = Some v ->
     mvp_born_tyck Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) vc
       fxt fxs (lookup_env Σt.1) cv fb Ξ1 d v) :
  nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2.
Proof.
  rw /mvp_copy_constructor_bixk_n2 /=.
  rw hF.
  rw mvp_cap_sort_u_t.
  exact (copy_ncc_typed_genlx_f Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue
    k cmd hico hcm hcons (kcT k) mt (fun i b h => existT _ b (h, (eq_refl, eq_refl))) hargs (cso:=cso)
    (mvp_base_in D (mvp_bkeys T) k) vc
    hvc
    (fun b0 bc hb => mvp_block_T_bixk_n2_body sb D kn target md ik keys univs T k cmd b0 bc hk hcm hb)
    (fxt:=fxt) (fxs:=fxs) (csf:=mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k))
    (hcf0:=mvp_copy_sorts_sh_n2_nil sb D target k.1.1 cmd k (kcT k))
    (hcfS:=mvp_copy_sorts_sh_n2_cons sb D target k.1.1 cmd k (kcT k))
    wfΣt hrs hro hlead hcix hbfree0 (mvp_s2_key_okb_l_of lsc target D hlsc_of _ _ _ hs2k) hassum b0 bc j c hb hj g fb (fun _ => True) L G hLlen hGL
    hgs hglead hrf hbg hGb
    (copy_fix_ok_n2 Σ0 kn target md cps ftg k (kcT k) sb wfΣt _ g L G fb hfix0 hn2)
    _ (mvp_copy_ctxf_step Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) vc fxt fxs fb)
    eq_refl
    (copy_born_ok_tyck Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) vc fxt fxs (lookup_env Σt.1) cv wfΣt (fun _ => eq_refl) hcv
       _ fb (fun _ => True) hty)).
Qed.


(** The emitted copy constructor of a NEW key. *)
Corollary born_ctor_typed_n2 (wfΣt : wf Σt.1)
  {cv : context -> Sort.t -> term -> term -> bool} (hcv : mvp_cv_sound Σt cv)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T))
  (hnew : existsb (fun k0 => k == k0) keys = false)
  (hpi : forall q tc, mvp_pi_capb_n2 cso k.1.1 cmd k (kcT k) q tc)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (g : nat) (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hglead : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic k.1.1 cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hrf : forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> no_ind_occ k.1.1 d.(decl_type) = false ->
     fb q d.(decl_type) = None ->
     mvp_classify k.1.1 (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) <> mk_fixed)
  (hbg : copy_born_lead (List.rev c.(cstr_args)) fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[k.1.2]) = Some t' -> G Ξ1)
  (hfix0 : copy_fix_ok Σ0 kn target md cps k (kcT k) (fxt:=mvp_beta_or_b target mvp_ssw) (fxs:=mvp_fix_sort_beta target)
     (List.rev c.(cstr_args)) g L G fb)
  (hn2 : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> no_ind_occ k.1.1 d.(decl_type) = true ->
     fb #|Ξ1| d.(decl_type) = None ->
     mvp_fix_n2b sb D target g #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2])
  (hty : forall Ξ1 d Ξ2 v, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> fb #|Ξ1| d.(decl_type) = Some v ->
     mvp_born_tyck Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
       fxt fxs (lookup_env Σt.1) cv fb Ξ1 d v) :
  nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2.
Proof.
  exact (born_ctor_typed_n2_g wfΣt hcv ue hue k cmd hico hcm hcons hargs hk
    (mvp_view_ccK D md (mvp_bkeys T)) (mvp_view_ccK_target Σ0 kn target md (mvp_bkeys T))
    hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj
    (fun L F => mvp_fields_bixk_n2_gbft sb D target md ik keys T cso k.1.1 cmd k (kcT k) _ 0 L F hnew hpi)
    g L G hLlen hGL hgs hglead hrf hbg hGb hfix0 hn2 hty).
Qed.

(** The emitted copy constructor of an OLD key ([mvp_copy_field_m_sh_n2],
    shared view [mvp_view_c_sh]), when its old base is the table base. *)
Corollary born_ctor_typed_n2_old (wfΣt : wf Σt.1)
  {cv : context -> Sort.t -> term -> term -> bool} (hcv : mvp_cv_sound Σt cv)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T))
  (hold : existsb (fun k0 => k == k0) keys = true)
  (hbase : mvp_base_in D keys k = mvp_base_in D (mvp_bkeys T) k)
  (hpi : forall q tc, mvp_pi_capb_n2 cso k.1.1 cmd k (kcT k) q tc)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (g : nat) (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hglead : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic k.1.1 cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hrf : forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> no_ind_occ k.1.1 d.(decl_type) = false ->
     fb q d.(decl_type) = None ->
     mvp_classify k.1.1 (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) <> mk_fixed)
  (hbg : copy_born_lead (List.rev c.(cstr_args)) fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[k.1.2]) = Some t' -> G Ξ1)
  (hfix0 : copy_fix_ok Σ0 kn target md cps k (kcT k) (fxt:=mvp_beta_or_b target mvp_ssw) (fxs:=mvp_fix_sort_beta target)
     (List.rev c.(cstr_args)) g L G fb)
  (hn2 : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> no_ind_occ k.1.1 d.(decl_type) = true ->
     fb #|Ξ1| d.(decl_type) = None ->
     mvp_fix_n2b sb D target g #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2])
  (hty : forall Ξ1 d Ξ2 v, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> fb #|Ξ1| d.(decl_type) = Some v ->
     mvp_born_tyck Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) (mvp_view_c_sh D md ik keys)
       fxt fxs (lookup_env Σt.1) cv fb Ξ1 d v) :
  nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2.
Proof.
  exact (born_ctor_typed_n2_g wfΣt hcv ue hue k cmd hico hcm hcons hargs hk
    (mvp_view_c_sh D md ik keys) (mvp_view_c_sh_target (ft:=ft) Σ0 kn target md ik keys T)
    hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj
    (fun L F => mvp_fields_bixk_n2_gbft_old sb D target md ik keys T cso k.1.1 cmd k (kcT k) _ 0 L F hold hbase hpi)
    g L G hLlen hGL hgs hglead hrf hbg hGb hfix0 hn2 hty).
Qed.


(** Run 125 (L2a): the index obligation of the emitted copy constructor
    ([copy_ncc_indices_gen_f] at the emitted fixed arm), from its typing
    [hnct] (e.g. [born_ctor_typed_n2_g]) and the lead instance check at a
    lead [g] below which the fixed arm is the identity ([hfx]). *)
Theorem born_ctor_idx_n2_g (wfΣt : wf Σt.1)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u #|mvp_originals D kn target md| (vc v) =
     nested_field_target target u #|mvp_originals D kn target md| v)
  (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (hF : forall L F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 L F =
     mvp_fields (mvp_copy_field_gbft target md cso fxt (kcT k) (mvp_base_in D (mvp_bkeys T) k) vc fb k.1.1 cmd k) 0 L F)
  (g : nat)
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hfbn : forall i d, i < g -> nth_error (List.rev c.(cstr_args)) i = Some d -> fb i d.(decl_type) = None)
  (hfx : forall i d, i < g -> nth_error (List.rev c.(cstr_args)) i = Some d ->
     fxt (subst (List.rev k.2) i d.(decl_type)@[k.1.2]) = subst (List.rev k.2) i d.(decl_type)@[k.1.2] /\
     fxs (subst (List.rev k.2) i d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2] = d.(decl_sort)@[k.1.2])
  (hlr' : mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hnct : nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2) :
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs #|mvp_originals D kn target md|
         (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2))
     (skipn #|mvp_params md| (nested_constructor_result
         (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2))
     (List.rev (lift_context #|nested_constructor_fields target uabs #|mvp_originals D kn target md|
         (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2| 0
       (nested_binders_context (kcT k ++ mvp_copy_indices k bc)))).
Proof.
  move: hnct. rw /mvp_copy_constructor_bixk_n2 /= !hF mvp_cap_sort_u_t => hnct.
  exact (copy_ncc_indices_gen_f Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue
    k cmd hico hcm hcons (kcT k) mt (fun i b h => existT _ b (h, (eq_refl, eq_refl))) hargs (cso:=cso)
    (mvp_base_in D (mvp_bkeys T) k) vc hvc
    (fxt:=fxt) (fxs:=fxs) (csf:=mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k))
    (hcf0:=mvp_copy_sorts_sh_n2_nil sb D target k.1.1 cmd k (kcT k))
    (hcfS:=mvp_copy_sorts_sh_n2_cons sb D target k.1.1 cmd k (kcT k))
    wfΣt hcix hassum b0 bc j c hb hj g fb hgs hfbn hfx hlr' hnct).
Qed.


(** The same at the n2 lead [min slead first_n2]: only the lead instance
    check remains. *)
Corollary born_ctor_idx_n2 (wfΣt : wf Σt.1)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u #|mvp_originals D kn target md| (vc v) =
     nested_field_target target u #|mvp_originals D kn target md| v)
  (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (hF : forall L F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 L F =
     mvp_fields (mvp_copy_field_gbft target md cso fxt (kcT k) (mvp_base_in D (mvp_bkeys T) k) vc fb k.1.1 cmd k) 0 L F)
  (gn := mvp_born_first_n2 k (mvp_bixk_at_n2 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) fxt fxs
     0 (List.rev c.(cstr_args)))
  (g := Nat.min (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) gn)
  (hlr' : mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hnct : nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2) :
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs #|mvp_originals D kn target md|
         (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2))
     (skipn #|mvp_params md| (nested_constructor_result
         (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2))
     (List.rev (lift_context #|nested_constructor_fields target uabs #|mvp_originals D kn target md|
         (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2| 0
       (nested_binders_context (kcT k ++ mvp_copy_indices k bc)))).
Proof.
  apply (born_ctor_idx_n2_g wfΣt ue hue k cmd hico hcm hcons hargs vc hvc hcix hassum b0 bc j c hb hj hF g); [lia| | |exact hlr'|exact hnct].
  - intros i d hi hd.
    have [hn _] := mvp_born_first_n2_lt lic lsc k _ fxt fxs 0 _ i d hd (Nat.lt_le_trans _ _ _ hi (Nat.le_min_r _ _)).
    rw /fb /mvp_born_fb_n3. rw Nat.add_0_l in hn. by rw hn.
  - intros i d hi hd.
    have [_ hx] := mvp_born_first_n2_lt lic lsc k _ fxt fxs 0 _ i d hd (Nat.lt_le_trans _ _ _ hi (Nat.le_min_r _ _)).
    exact hx.
Qed.

End BornCtorN2.
