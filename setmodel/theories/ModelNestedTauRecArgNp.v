(* Distributed under the terms of the MIT license. *)
(** Run 135 (A4/A5): the recursive-argument premises [hrecarg] and [hrec_lt]
    of the np block record ([ModelNestedTauNiBlockNp]) from the field check
    [mvp_fields_okb] of the source block, as [tau_ni_recarg] and
    [rec_arg_facts] do for the uniform block. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICInductiveRenaming.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget ModelNestedNewInd.

Section RecArgNp.
Context {hxf : mvp_hxf} (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body)
  (fok : mvp_fields_okb rest kn tg md).

Lemma np_field_cases j bj k c q dd Δd ind' u' args' s' : nth_error md.(ind_bodies) j = Some bj ->
  nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = kn ->
  u' = mvp_instance md /\ nth_error (mvp_arities (mvp_npars md) md.(ind_bodies)) ind'.(inductive_ind) = Some #|args'|.
Proof.
  intros hb hk hq hdec hm.
  have hbi := nth_error_In _ _ hb. have hci := nth_error_In _ _ hk.
  assert (h : mvp_field_okb rest kn tg md dd.(decl_type)).
  { move: fok => /forallb_forall /(_ bj hbi) /forallb_forall /(_ c hci) /forallb_forall
      /(_ dd (nth_error_In _ _ hq)). exact. }
  move: h => /andP [_ /orP [/orP [hn|hn]|hn]].
  - exfalso. destruct (decl_type dd) eqn:et; cbn in hn; try discriminate.
    cbn in hdec. injection hdec as _ e1 _ _ _. rewrite -e1 in hm.
    move: hn => /andP [hn _]. by rewrite hm eqb_refl in hn.
  - exfalso. have h := decompose_prods_noocc kn _ _ _ _ _ hn hdec. cbn in h.
    move: h => /andP [h _]. by rewrite hm eqb_refl in h.
  - destruct (decompose_prods_rec_shape _ _ _ _ _ _ _ _ hn hdec) as [ind0 [args0 [e [_ [hlt _]]]]].
    injection e as e1 e2 e3. subst ind0 args0. split; [exact e2|exact hlt].
Qed.

Lemma np_hrecarg j bj k c q dd Δd ind' u' args' s' : nth_error md.(ind_bodies) j = Some bj ->
  nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = kn -> u' = abstract_ind_instance md.
Proof. intros hb hk hq hdec hm. exact (proj1 (np_field_cases j bj k c q dd Δd ind' u' args' s' hb hk hq hdec hm)). Qed.

Lemma np_hrec_lt j bj k c q dd Δd ind' u' args' s' : nth_error md.(ind_bodies) j = Some bj ->
  nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = kn -> ind'.(inductive_ind) < #|md.(ind_bodies)|.
Proof.
  intros hb hk hq hdec hm.
  have hlt := proj2 (np_field_cases j bj k c q dd Δd ind' u' args' s' hb hk hq hdec hm).
  have hs : nth_error (mvp_arities (mvp_npars md) md.(ind_bodies)) (inductive_ind ind') <> None by rewrite hlt.
  apply nth_error_Some in hs. by rewrite /mvp_arities length_map in hs.
Qed.

End RecArgNp.
