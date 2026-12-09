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
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosed PCUICClosedTyp PCUICGuardSpecification
  PCUICWeakeningTyp PCUICReflect PCUICAnnotatedCumulTyping.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpInfer NestedMvpBornStrip NestedMvpBornBeta2
  NestedMvpCtorTyping NestedMvpCapT NestedMvpBornChecksN3.
Import MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT.
From Stdlib Require Import ssreflect ssrbool.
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
