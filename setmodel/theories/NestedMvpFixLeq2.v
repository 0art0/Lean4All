(** * Run 128: weaker decidable premises of the copy-body sort obligation

    Two premises of [mvp_born_final_copy_body_check] (NestedMvpBornBodyFinal.v)
    are false on [typing] although the facts the proof extracts from them hold:

    - [mvp_fix_leqb] (NestedMvpFixLeq.v) decides the chain
      [mvp_up_chain (mvp_src_sw_b2 ..) s] on one shape only.  On the fixed
      field 0 (and 1) of [prod] keys whose argument is a lifted
      [typing ..], the chain is the [tUp] spine of the raw field type
      itself (not of its reduct, which carries no lift), and on key 70 the
      [tUp] spine of the reduct has two consecutive lifts whose middle sorts
      differ by an accepted step.  [mvp_up_chainb2] accepts such a spine
      (consecutive lifts joined by equality or by [mvp_upb]);
      [mvp_fix_leqb2] is [mvp_fix_leqb], or that spine check on the raw type
      or on the reduct, anchored at the same source sort.  Old implies new
      ([mvp_fix_leqb2_of]); same conclusion ([mvp_fix_leqb2_leq]).

    - [mvp_copy_orderb] is used only through [mvp_copy_orderb_pi]; its
      [mvp_copy_late_fieldsb] conjunct is never used by the body sorts.
      [mvp_copy_pi_prop] is the conclusion of [mvp_copy_orderb_pi]; it
      follows from [mvp_copy_orderb] and from [mvp_order_gb] (the key order
      that the final acceptance already gives). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect.
From MetaRocq.SetModel Require Import NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedMvpBorn
  NestedMvpBornStrip NestedMvpBornStripC NestedMvpBornBeta2 NestedMvpFixLeq NestedMvpLateG.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Chain2.
Context {orc : mvp_orc}.

(** A [tUp] spine whose consecutive lifts are joined by equality or by an
    accepted step. *)
Fixpoint mvp_up_chainb2 (X : term) (s : sort) : bool :=
  match X with
  | tUp s1 s2 A => ((s2 == s) || mvp_upb s2 s) && mvp_upb s1 s2 && (if mvp_noup A then true else mvp_up_chainb2 A s1)
  | _ => false
  end.

Lemma mvp_up_chain_join s0 s1 s2 : mvp_up_chain s0 s1 -> (s1 == s2) || mvp_upb s1 s2 -> mvp_up_chain s0 s2.
Proof.
  move=> h /orP [e|u].
  - apply eqb_eq in e. by subst s2.
  - exact (mvp_up_chain_step _ _ _ h u).
Qed.

Lemma mvp_up_chainb2_spec X : forall zt zs, mvp_up_chainb2 X zt = true -> mvp_up_src X = Some zs -> mvp_up_chain zs zt.
Proof.
  induction X; intros zt zs; cbn [mvp_up_chainb2 mvp_up_src]; try discriminate.
  move=> /andP [/andP [e hu] h].
  destruct (mvp_up_src X) as [b0|] eqn:eX.
  - intros e'. injection e' as <-.
    have hn : mvp_noup X = false by (destruct X; try discriminate eX; reflexivity).
    rw hn in h. exact (mvp_up_chain_join _ _ _ (mvp_up_chain_step _ _ _ (IHX _ _ h eq_refl) hu) e).
  - intros e'. injection e' as <-. exact (mvp_up_chain_join _ _ _ (mvp_up_chain_step _ _ _ (mvp_up_chain_refl _) hu) e).
Qed.

Definition mvp_up_anchorb (X : term) (s0 s : sort) : bool :=
  match mvp_up_src X with Some s1 => (s1 == s0) && mvp_up_chainb2 X s | None => false end.

Lemma mvp_up_anchorb_spec X s0 s : mvp_up_anchorb X s0 s -> mvp_up_chain s0 s.
Proof.
  rw /mvp_up_anchorb. destruct (mvp_up_src X) as [s1|] eqn:e; [|discriminate].
  move=> /andP [h1 h2]. apply eqb_eq in h1. subst s1. exact (mvp_up_chainb2_spec X s s0 h2 e).
Qed.
End Chain2.

Section FixLeq2.
Context {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.
Context (sb : bool) (Σ : global_declarations) (target : kername).

Definition mvp_fix_leqb2 (X : term) (s : sort) : bool :=
  mvp_fix_leqb sb Σ target X s ||
  (let s0 := mvp_src_sw_b2 Σ target sb X s in
   mvp_up_anchorb X s0 s || mvp_up_anchorb (mvp_ored_b2 Σ target X) s0 s).

Lemma mvp_fix_leqb2_of X s : mvp_fix_leqb sb Σ target X s -> mvp_fix_leqb2 X s.
Proof. rw /mvp_fix_leqb2. by move=> ->. Qed.

Lemma mvp_fix_leqb2_chain X s : mvp_fix_leqb2 X s -> mvp_up_chain (mvp_src_sw_b2 Σ target sb X s) s.
Proof.
  rw /mvp_fix_leqb2. move=> /orP [h|/orP [h|h]].
  - exact (mvp_fix_leqb_chain sb Σ target X s h).
  - exact (mvp_up_anchorb_spec _ _ _ h).
  - exact (mvp_up_anchorb_spec _ _ _ h).
Qed.

Lemma mvp_fix_leqb2_leq {cf : checker_flags} φ (hup : mvp_up_sound φ) X s :
  mvp_fix_leqb2 X s -> leq_sort φ (mvp_src_sw_b2 Σ target sb X s) s.
Proof. intros h. exact (mvp_up_chain_leq φ hup _ _ (mvp_fix_leqb2_chain X s h)). Qed.
End FixLeq2.

(** The pi-domain fact of a container, the only use of [mvp_copy_orderb] in
    the copy-body sort obligation. *)
Definition mvp_copy_pi_prop (Σ : global_declarations) (C : kername) (cmd : mutual_inductive_body) : Prop :=
  forall b c, In b cmd.(ind_bodies) -> In c b.(ind_ctors) ->
  forall Ξ1 d Ξ2 na s1 s2 X b' idx, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
  mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b' idx ->
  mvp_copy_late_termb Σ cmd #|Ξ1| X s1 /\
  exists cb, nth_error cmd.(ind_bodies) b' = Some cb /\ cb.(ind_sort) = s2 /\ Sort.sort_of_product s1 s2 = d.(decl_sort).

Lemma mvp_copy_pi_prop_of_orderb Σ C cmd : mvp_copy_orderb Σ C cmd -> mvp_copy_pi_prop Σ C cmd.
Proof. exact (mvp_copy_orderb_pi Σ C cmd). Qed.

Lemma mvp_copy_pi_prop_of_order_gb {cf : checker_flags} {orc : mvp_orc} {hxf : mvp_hxf} lsc ue Σ target C k cmd :
  mvp_order_gb lsc ue Σ target C k cmd -> mvp_copy_pi_prop Σ C cmd.
Proof. exact (mvp_order_gb_pi lsc ue Σ target C k cmd). Qed.
