(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICReflect MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStripC.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

Module NestedMvpFixLeq.
(** * Run 125 (L2a, rest): the fixed-field sort of the emitted block is below
    the source sort, under a per-field decidable check.

    [mvp_fix_leqb sb Σ target X s] is the boolean whose truth gives
    [leq_sort φ (mvp_src_sw_b2 Σ target sb X s) s] for any [φ] whose
    universe steps are sound ([mvp_up_sound]).  It is the fixed-arm
    hypothesis of [mvp_copy_universes_smaller_ft] ([NestedMvpBornBodyN2])
    at the emitted sort function. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICReflect.
Import MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStripC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Section FixLeq.
Context {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.
Context (sb : bool) (Σ : global_declarations) (target : kername).

Definition mvp_fix_leqb (X : term) (s : sort) : bool :=
  let r := mvp_ored_b2 Σ target X in
  if sb && mvp_up_occ target r then
    match mvp_up_src r with Some _ => mvp_up_chainb r s | None => true end
  else let σ := mvp_osrc_b2 Σ target X s in (σ == s) || mvp_upb σ s.

Lemma mvp_fix_leqb_chain X s : mvp_fix_leqb X s = true -> mvp_up_chain (mvp_src_sw_b2 Σ target sb X s) s.
Proof.
  rw /mvp_fix_leqb /mvp_src_sw_b2.
  destruct (sb && mvp_up_occ target (mvp_ored_b2 Σ target X)).
  - destruct (mvp_up_src _) as [s0|] eqn:es; [|intros _; exact (mvp_up_chain_refl _)].
    intros h. exact (mvp_up_chainb_spec _ _ _ h es).
  - move=> /orP [he|h]; [rw -{2}(eqb_eq _ _ he); exact (mvp_up_chain_refl _)|].
    exact (mvp_up_chain_step _ _ _ (mvp_up_chain_refl _) h).
Qed.

Lemma mvp_fix_leqb_leq {cf : checker_flags} φ (hup : mvp_up_sound φ) X s :
  mvp_fix_leqb X s = true -> leq_sort φ (mvp_src_sw_b2 Σ target sb X s) s.
Proof. intros h. exact (mvp_up_chain_leq φ hup _ _ (mvp_fix_leqb_chain X s h)). Qed.

End FixLeq.
End NestedMvpFixLeq.

(* ---- run 212: host file NestedMvpBornN2Bridge.v ---- *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICWeakeningEnv.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv.
Require MetaRocq.PCUIC.PCUICInductiveRenaming MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMutualChecking.
Require MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpBodyCheck.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpShareChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.
Require MetaRocq.SetModel.Nested.NestedMvpLateG MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIdx.
Require MetaRocq.SetModel.Nested.NestedMvpTyping MetaRocq.SetModel.Nested.NestedSupportedTarget.
Require MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.NestedMvpCapT.
Require MetaRocq.SetModel.Nested.NestedMvpCapT MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBody Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
(** * Run 125 (L2d, first half): the emitted n2 copy fields and sorts are generic

    The emitted born block ([mvp_bshare_bixk_n3]) builds the copy
    constructors of a NEW key with [mvp_copy_constructor_bixk_n2]: the field
    [mvp_copy_field_bixk_n2] and the sorts [mvp_copy_sorts_sh_n2].  They are
    the generic, parametric forms of NestedMvpCtorTyping.v (Section CopyF):
    - the field is [mvp_copy_field_gbft cso fxt] at the reduct
      [fxt := mvp_red_sw_b2] with the born override [mvp_born_fb_n3]
      ([mvp_copy_field_bixk_n2_gbft]), when the product fields agree on the
      capture sort ([hpi], void when there is no product field);
    - each sort is [mvp_copy_sort_sh_ft] at the oracle capture test
      [cso := mvp_cap_sort_okb_u] and the source [fxs := mvp_src_sw_b2]
      ([mvp_copy_sort_sh_n2_ft], by conversion).
    No hypothesis on the fixed arm: the fixed arm of [copy_ncc_typed_genlx_f]
    is discharged by [copy_fix_ok_n2] (NestedMvpFixN2.v). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpInfer
  NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpCapT
  NestedMvpCtorTyping NestedMvpBornChecksN3.
Import MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.NestedMvpCapTSound.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Section N2Bridge.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key) (T : mvp_btab).

(** The sort of a copy field of the emitted block is the parametric one. *)
Lemma mvp_copy_sort_sh_n2_ft C cmd k kc q d :
  mvp_copy_sort_sh_n2 sb Σ target C cmd k kc q d =
  mvp_copy_sort_sh_ft mvp_cap_sort_okb_u (mvp_src_sw_b2 Σ target sb) C cmd k kc q d.
Proof. reflexivity. Qed.

Lemma mvp_copy_sorts_sh_n2_nil C cmd k kc q : mvp_copy_sorts_sh_n2 sb Σ target C cmd k kc q [] = [].
Proof. reflexivity. Qed.

Lemma mvp_copy_sorts_sh_n2_cons C cmd k kc q d L :
  mvp_copy_sorts_sh_n2 sb Σ target C cmd k kc q (d :: L) =
  mvp_set_sort (mvp_copy_sort_sh_ft mvp_cap_sort_okb_u (mvp_src_sw_b2 Σ target sb) C cmd k kc q d) d ::
  mvp_copy_sorts_sh_n2 sb Σ target C cmd k kc (S q) L.
Proof. reflexivity. Qed.

(** The product-field condition: the capture sort of a product field of
    the emitted field (syntactic, [mvp_cap_sort]) is the parametric one. *)
Definition mvp_pi_capb_n2 (cso : sort -> nested_binder -> bool) C cmd (k : mvp_key) (kc : list nested_binder)
    (q : nat) (tc : term) : bool :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_pi _ _ s2 _ _ _ => mvp_cap_sort kc k.1.2 cmd (subst_instance k.1.2 s2) == mvp_cap_sort_t cso kc k.1.2 cmd (subst_instance k.1.2 s2)
  | _ => true
  end.

(** The field of a NEW key of the emitted block is the parametric generic
    field with the born override, at the switched reduct. *)
Lemma mvp_copy_field_bixk_n2_gbft cso C cmd k kc Tc q tc
  (hnew : existsb (fun k0 => k == k0) keys = false)
  (hpi : mvp_pi_capb_n2 cso C cmd k kc q tc) :
  mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc q tc =
  mvp_copy_field_gbft target md cso (mvp_red_sw_b2 Σ target sb) kc (mvp_base_in Σ (mvp_bkeys T) k)
    (mvp_view_ccK Σ md (mvp_bkeys T)) (mvp_born_fb_n3 sb Σ target md T C cmd k kc Tc) C cmd k q tc.
Proof.
  rw /mvp_copy_field_bixk_n2 /mvp_copy_field_gbft /mvp_born_fb_n3.
  destruct (mvp_bixk_at_n2 _ _ _ _ _ _ _ _ _ _ _ _) as [[[[T' ind'] k'] idx]|]; [reflexivity|].
  rw hnew /mvp_copy_field_K_n2 /mvp_copy_field_gft.
  move: hpi. rw /mvp_pi_capb_n2.
  destruct (mvp_classify _ _ _ _ _ _); try reflexivity.
  intros h. have e := eqb_eq _ _ h. cbn. rw e. reflexivity.
Qed.

(** The fields of a copy constructor of a new key, in the form of the
    conclusion of [copy_ncc_typed_genlx_f]. *)
Lemma mvp_fields_bixk_n2_gbft cso C cmd k kc Tc q L F
  (hnew : existsb (fun k0 => k == k0) keys = false)
  (hpi : forall q' tc, mvp_pi_capb_n2 cso C cmd k kc q' tc) :
  mvp_fields (mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc) q L F =
  mvp_fields (mvp_copy_field_gbft target md cso (mvp_red_sw_b2 Σ target sb) kc (mvp_base_in Σ (mvp_bkeys T) k)
    (mvp_view_ccK Σ md (mvp_bkeys T)) (mvp_born_fb_n3 sb Σ target md T C cmd k kc Tc) C cmd k) q L F.
Proof.
  induction L as [|d L IH] in q |- *; cbn; [reflexivity|].
  rw (mvp_copy_field_bixk_n2_gbft cso C cmd k kc Tc q d.(decl_type) hnew (hpi _ _)). f_equal. exact (IH (S q)).
Qed.
(** The field of an OLD key of the emitted block ([mvp_copy_field_m_sh_n2])
    is the parametric generic field with the shared view [mvp_view_c_sh], at
    the switched reduct, when the old base agrees with the table base
    ([hbase]; decidable). *)
Lemma mvp_copy_field_bixk_n2_gbft_old cso C cmd k kc Tc q tc
  (hold : existsb (fun k0 => k == k0) keys = true)
  (hbase : mvp_base_in Σ keys k = mvp_base_in Σ (mvp_bkeys T) k)
  (hpi : mvp_pi_capb_n2 cso C cmd k kc q tc) :
  mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc q tc =
  mvp_copy_field_gbft target md cso (mvp_red_sw_b2 Σ target sb) kc (mvp_base_in Σ (mvp_bkeys T) k)
    (mvp_view_c_sh Σ md ik keys) (mvp_born_fb_n3 sb Σ target md T C cmd k kc Tc) C cmd k q tc.
Proof.
  rw /mvp_copy_field_bixk_n2 /mvp_copy_field_gbft /mvp_born_fb_n3.
  destruct (mvp_bixk_at_n2 _ _ _ _ _ _ _ _ _ _ _ _) as [[[[T' ind'] k'] idx]|]; [reflexivity|].
  rw hold /mvp_copy_field_m_sh_n2 /mvp_copy_field_gft hbase.
  move: hpi. rw /mvp_pi_capb_n2.
  destruct (mvp_classify _ _ _ _ _ _); try reflexivity.
  intros h. have e := eqb_eq _ _ h. cbn. rw e. reflexivity.
Qed.

Lemma mvp_fields_bixk_n2_gbft_old cso C cmd k kc Tc q L F
  (hold : existsb (fun k0 => k == k0) keys = true)
  (hbase : mvp_base_in Σ keys k = mvp_base_in Σ (mvp_bkeys T) k)
  (hpi : forall q' tc, mvp_pi_capb_n2 cso C cmd k kc q' tc) :
  mvp_fields (mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc) q L F =
  mvp_fields (mvp_copy_field_gbft target md cso (mvp_red_sw_b2 Σ target sb) kc (mvp_base_in Σ (mvp_bkeys T) k)
    (mvp_view_c_sh Σ md ik keys) (mvp_born_fb_n3 sb Σ target md T C cmd k kc Tc) C cmd k) q L F.
Proof.
  induction L as [|d L IH] in q |- *; cbn; [reflexivity|].
  rw (mvp_copy_field_bixk_n2_gbft_old cso C cmd k kc Tc q d.(decl_type) hold hbase (hpi _ _)). f_equal. exact (IH (S q)).
Qed.
End N2Bridge.

Module NestedMvpBornBodyN2.
(** * Run 125 (L2a, rest): universe smallness of a copy constructor whose
    field sorts are given by the parametric sort function
    [mvp_copy_sort_sh_ft cso fxs] ([NestedMvpFixT]), for any sorts function
    [csf] with the expected [nth_error] behaviour; the instance at the
    emitted block ([mvp_copy_sorts_sh_n2]).  The fixed arm is a hypothesis:
    the fixed-field sort [fxs X s] is below [s]. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICWeakeningEnv MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.PCUICInductiveRenaming.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpShareChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity MetaRocq.SetModel.Nested.NestedMvpLateG MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIdx MetaRocq.SetModel.Nested.NestedMvpTyping MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.NestedMvpCapT MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBody.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.NestedMvpBornCons MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.NestedMvpBornAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.


Section BodyN2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags}.
Context (cso : sort -> nested_binder -> bool) (fxs : term -> sort -> sort).
Context (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder).
Context (csf : nat -> context -> context)
  (hnth : forall q L i d, nth_error (csf q L) i = Some d ->
    { d0 : context_decl | nth_error L i = Some d0 /\ d = mvp_set_sort (mvp_copy_sort_sh_ft cso fxs C cmd k kc (q + i) d0) d0 }).

Lemma mvp_copy_universes_smaller_ft φ D bc c l f res :
  mvp_copy_orderb D C cmd -> In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  mvp_cap_sorts_okb_t cso kc k.1.2 cmd = false ->
  (forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
     leq_sort φ (fxs (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2]) d.(decl_sort)@[k.1.2]) ->
  Forall (fun a => constructor_arg_smaller φ a (sType l)) (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))) ->
  Forall (fun a => constructor_arg_smaller φ a (mvp_sort_lift kc (sType l)))
    (nested_constructor_universes (nested_parameters_prepend kc
      (mvp_fields f 0 (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) res))).
Proof.
  intros hro hb hc eo hupk hs.
  have hsrc : forall d, In d (List.rev c.(cstr_args)) -> constructor_arg_smaller φ d.(decl_sort)@[k.1.2] (sType l).
  { intros d hd. apply in_rev in hd. apply (proj1 (Forall_forall _ _) hs).
    apply (in_map (subst_instance k.1.2)). exact (in_map decl_sort _ _ hd). }
  rw nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split.
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
    apply In_nth_error in hd as [i hi].
    destruct (hnth _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
    rw mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
    destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
    have hin1 := nth_error_In _ _ hd1.
    rw /mvp_copy_sort_sh_ft. cbn [decl_type decl_sort].
    destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
    + rw /mvp_cap_sort_t eo. apply mvp_arg_smaller_lift_rec. exact (hsrc _ hin1).
    + rw /mvp_cap_sort_t !eo.
      apply nth_error_split in hd1 as (Ξ1 & Ξ2 & eA & el). subst i.
      destruct (mvp_copy_orderb_pi D _ cmd hro bc c hb hc Ξ1 d1 Ξ2 na s1 s2 X b' idx eA hcl) as (_ & cb & _ & _ & hsp).
      apply mvp_arg_smaller_lift_pi. rw -PCUICUnivSubst.product_subst_instance hsp. exact (hsrc _ hin1).
    + apply mvp_arg_smaller_lift_fixed. exact (mvp_arg_smaller_leq _ _ _ _ (hupk i d1 hd1) (hsrc _ hin1)).
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [nb [<- hnb]].
    exact (mvp_sort_lift_cap φ _ l nb hnb).
Qed.

Lemma mvp_copy_universes_smaller_id_ft φ c s f res :
  mvp_cap_sorts_okb_t cso kc k.1.2 cmd = true ->
  (forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
     leq_sort φ (fxs (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2]) d.(decl_sort)@[k.1.2]) ->
  Forall (fun a => constructor_arg_smaller φ a s) (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))) ->
  Forall (fun a => constructor_arg_smaller φ a s) (List.rev (map nb_sort kc)) ->
  Forall (fun a => constructor_arg_smaller φ a s)
    (nested_constructor_universes (nested_parameters_prepend kc
      (mvp_fields f 0 (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) res))).
Proof.
  intros eo hupk hs hcaps.
  have hsrc : forall d, In d (List.rev c.(cstr_args)) -> constructor_arg_smaller φ d.(decl_sort)@[k.1.2] s.
  { intros d hd. apply in_rev in hd. apply (proj1 (Forall_forall _ _) hs).
    apply (in_map (subst_instance k.1.2)). exact (in_map decl_sort _ _ hd). }
  rw nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split; [|exact hcaps].
  apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
  apply In_nth_error in hd as [i hi].
  destruct (hnth _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
  rw mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
  destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
  have hin1 := nth_error_In _ _ hd1.
  rw /mvp_copy_sort_sh_ft. cbn [decl_type decl_sort].
  destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
  - rw /mvp_cap_sort_t eo. exact (hsrc _ hin1).
  - rw eo. exact (hsrc _ hin1).
  - exact (mvp_arg_smaller_leq _ _ _ _ (hupk i d1 hd1) (hsrc _ hin1)).
Qed.

End BodyN2.

Lemma mvp_copy_sorts_sh_n2_nth {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf} sb Σ target C cmd k kc q L i d :
  nth_error (mvp_copy_sorts_sh_n2 sb Σ target C cmd k kc q L) i = Some d ->
  { d0 : context_decl | nth_error L i = Some d0 /\ d = mvp_set_sort (mvp_copy_sort_sh_ft mvp_cap_sort_okb_u (mvp_src_sw_b2 Σ target sb) C cmd k kc (q + i) d0) d0 }.
Proof.
  induction L as [|d0 L IH] in q, i |- *; [rw mvp_copy_sorts_sh_n2_nil; destruct i; discriminate|].
  rw mvp_copy_sorts_sh_n2_cons. destruct i as [|i]; cbn.
  - intros [= <-]. exists d0. now rw Nat.add_0_r.
  - intros h. destruct (IH _ _ h) as [d1 [h1 ->]]. exists d1. split; [exact h1|]. now rw -Nat.add_succ_comm.
Qed.
End NestedMvpBornBodyN2.

Module NestedMvpBodySortsN2.
(** * Run 125 (L2a, rest): the sort check of a body of the emitted block.

    [mvp_copy_body_sorts_n2]: the [check_ind_sorts] obligation of
    [nested_mvp_body_check_of] for the copy body [mvp_copy_body_bixk_n2],
    from the sort check of the container body, the consistency of the key
    instance, soundness of the universe steps, and the per-field decidable
    check [mvp_fix_leqb] ([NestedMvpFixLeq]) on the fixed fields.  It is the
    emitted-block twin of the last bullet of [mvp_born_copy_body_check]
    ([NestedMvpBornBody]). *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICWeakeningEnv MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.PCUIC.Conversion.PCUICUnivSubstitutionConv MetaRocq.PCUIC.PCUICInductiveRenaming.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpShareChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity MetaRocq.SetModel.Nested.NestedMvpLateG MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIdx MetaRocq.SetModel.Nested.NestedMvpTyping MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.NestedMvpCapT MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBody NestedMvpBornN2Bridge.NestedMvpBornBodyN2 NestedMvpBornN2Bridge.NestedMvpFixLeq.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.NestedMvpBornCons MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.NestedMvpBornAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.NestedMvpCapTSound.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Lemma mvp_copy_body_sorts_n2 {cf : checker_flags} {gc : GuardChecker} {pst : PositivityStable}
  {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}
  sb Σd target md ik keys T (Σ0 : global_env) φ' D C cmd k kc bc kelim ctors ctors' fin fin' :
  mvp_up_sound (PCUICLookup.global_ext_constraints (Σ0, φ')) ->
  wf_ext_wk (Σ0, cmd.(ind_universes)) -> consistent_instance_ext (Σ0, φ') cmd.(ind_universes) k.1.2 ->
  mvp_copy_orderb D C cmd -> In bc cmd.(ind_bodies) ->
  Sort.is_propositional bc.(ind_sort) = false ->
  check_ind_sorts (Σ0, cmd.(ind_universes)) kelim ctors (map (fun c => map decl_sort c.(cstr_args)) bc.(ind_ctors)) fin bc.(ind_sort) ->
  (forall c, In c bc.(ind_ctors) -> forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_fix_leqb sb Σd target (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2]) ->
  check_ind_sorts (Σ0, φ') (Some (match kelim with Some e => e | None => IntoAny end)) ctors'
    (map (fun c => nested_constructor_universes (mvp_copy_constructor_bixk_n2 sb Σd target md ik keys T C cmd k kc c).2) bc.(ind_ctors))
    fin' (mvp_cap_sort_u kc k.1.2 cmd bc.(ind_sort)@[k.1.2]).
Proof.
  intros hup wk hcons hro hbI hnp hs0 hfx.
  set Σ := (Σ0, φ').
  have hnp' : Sort.is_propositional bc.(ind_sort)@[k.1.2] = false by (move: hnp; destruct (ind_sort bc)).
  have hupk : forall c, In c bc.(ind_ctors) -> forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
    leq_sort (PCUICLookup.global_ext_constraints Σ)
      (mvp_src_sw_b2 Σd target sb (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2])
      d.(decl_sort)@[k.1.2].
  { intros c hc i d hn. exact (mvp_fix_leqb_leq sb Σd target _ hup _ _ (hfx c hc i d hn)). }
  have hinst := mvp_check_ind_sorts_inst (pst := pst) Σ0 _ _ k.1.2 _ _ ctors' _ _ fin' _ wk hcons hnp hs0.
  have [l' el'] : { l' | bc.(ind_sort)@[k.1.2] = sType l' }.
  { move: hnp. destruct (ind_sort bc) as [| |l0]; try discriminate. intros _. now eexists. }
  have hnth := mvp_copy_sorts_sh_n2_nth (orc := orc) (ft := ft) (ft2 := ft2) (hxf := hxf) sb Σd target C cmd k kc.
  have hcs : forall c, In c bc.(ind_ctors) ->
    Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a (sType l'))
      (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))).
  { intros c hc. move: (hinst). rw el'. intros [_ [hs]]. cbn in hs. rw map_map in hs.
    have h := proj1 (Forall_forall _ _) hs _ (in_map (fun c => map (subst_instance k.1.2) (map decl_sort (cstr_args c))) _ _ hc).
    exact h. }
  rw mvp_cap_sort_u_t.
  destruct (mvp_cap_sorts_okb_t mvp_cap_sort_okb_u kc k.1.2 cmd) eqn:eo.
  - rw /mvp_cap_sort_t eo. rw el' in hinst |- *.
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ (sType l') (sType l') eq_refl eq_refl hinst).
    apply Forall_map. apply Forall_forall. intros c hc. cbn [snd mvp_copy_constructor_bixk_n2].
    apply (mvp_copy_universes_smaller_id_ft mvp_cap_sort_okb_u (mvp_src_sw_b2 Σd target sb) C cmd k kc _ hnth _ c _ _ _ eo (hupk c hc) (hcs c hc)).
    apply Forall_forall. intros a ha. apply in_rev, in_map_iff in ha. destruct ha as [nb [<- hnb]].
    rw -el'. apply (mvp_cap_sort_okb_u_smaller _ _ _ hnp').
    exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) eo bc hbI) nb hnb).
  - rw /mvp_cap_sort_t eo. rw el' in hinst |- *.
    have hp' : Sort.is_propositional (mvp_sort_lift kc (sType l')) = false by rw mvp_sort_lift_univ.
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ (sType l') _ eq_refl hp' hinst).
    apply Forall_map. apply Forall_forall. intros c hc. cbn [snd mvp_copy_constructor_bixk_n2].
    exact (mvp_copy_universes_smaller_ft mvp_cap_sort_okb_u (mvp_src_sw_b2 Σd target sb) C cmd k kc _ hnth _ D bc c l' _ _ hro hbI hc eo (hupk c hc) (hcs c hc)).
Qed.

(** The body check of an emitted copy body, with the sort obligation
    discharged by [mvp_copy_body_sorts_n2]; the other obligations of
    [nested_mvp_body_check_of] are hypotheses (they are the arity, validity,
    parameter, constructor-typing, relevance and index facts of the copy). *)
Lemma mvp_copy_body_check_n2_of {cf : checker_flags} {gc : GuardChecker} {pst : PositivityStable}
  {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}
  sb Σd target md ik keys T (Σ0 : global_env) φ' source univs params originals copies r
  D C cmd k kc bc ctors fin :
  let view := mvp_copy_body_bixk_n2 sb Σd target md ik keys T C cmd k kc bc in
  let mt := nested_declaration_block target univs params originals copies in
  let u := abstract_ind_instance mt in
  nth_error (originals ++ copies) r = Some view ->
  typing (Σ0, φ') [] (ind_type (nested_declaration_body target u #|originals| params r view))
    (tSort (ind_type_sort (nested_declaration_body target u #|originals| params r view))) ->
  All (fun c => nested_constructor_valid source target mt #|originals| (nested_binders_context params) c.2)
    view.(nbv_constructors) ->
  All (fun c => nested_constructor_parameters target u #|originals| params c.2) view.(nbv_constructors) ->
  All (fun c => nested_constructor_typed (arities_env (Σ0, φ') target mt) target u #|originals| r view.(nbv_sort)
    (nested_binders_context params) c.2) view.(nbv_constructors) ->
  mvp_up_sound (PCUICLookup.global_ext_constraints (Σ0, φ')) ->
  wf_ext_wk (Σ0, cmd.(ind_universes)) -> consistent_instance_ext (Σ0, φ') cmd.(ind_universes) k.1.2 ->
  mvp_copy_orderb D C cmd -> In bc cmd.(ind_bodies) ->
  Sort.is_propositional bc.(ind_sort) = false ->
  check_ind_sorts (Σ0, cmd.(ind_universes)) bc.(ind_kelim) ctors (map (fun c => map decl_sort c.(cstr_args)) bc.(ind_ctors)) fin bc.(ind_sort) ->
  (forall c, In c bc.(ind_ctors) -> forall i d, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_fix_leqb sb Σd target (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)@[k.1.2]) ->
  isSortRel view.(nbv_sort) view.(nbv_relevance) ->
  All (fun c => ctx_inst (fun Γ t T => lift_typing typing (arities_env (Σ0, φ') target mt) Γ (TermTyp t T))
     (nested_binders_context params ,,, List.rev (nested_constructor_fields target u #|originals| c.2))
     (skipn #|params| (nested_constructor_result c.2))
     (List.rev (lift_context #|nested_constructor_fields target u #|originals| c.2| 0 (nested_body_indices view))))
    view.(nbv_constructors) ->
  nested_body_check (Σ0, φ') source target mt #|originals| params r view.
Proof.
  intros view mt u hr har hv hp ht hup wk hcons hro hbI hnp hs0 hfx hrel hi.
  apply (nested_mvp_body_check_of (Σ0, φ') source target univs params originals copies r view hr har hv hp ht); [|exact hrel|exact hi].
  cbn [view mvp_copy_body_bixk_n2 nbv_constructors nbv_sort nbv_elimination].
  rw /mvp_elimination !map_map. exact (mvp_copy_body_sorts_n2 sb Σd target md ik keys T Σ0 φ' D C cmd k kc bc _ ctors _ fin _ hup wk hcons hro hbI hnp hs0 hfx).
Qed.
End NestedMvpBodySortsN2.
