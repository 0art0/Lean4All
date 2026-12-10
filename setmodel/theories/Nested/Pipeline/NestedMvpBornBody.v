(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICGuard MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Require MetaRocq.SetModel.Nested.NestedMvpArgsMt MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.
(** * Run 69, item 2.1 (layer B): the body checks of the born block of
    [mvp_bshare].

    - [mvp_bshare_hccl], [mvp_bshare_hkx]: the copy facts of the old keys
      that [mvp_original_ncc_typed_gb] / [mvp_original_ncc_indices_gb]
      ([NestedMvpCtorTyping], run 69) take, from the born capture check
      [mvp_copy_capb_bsh] (instead of the old [mvp_copy_capb], which fails
      on Rose/Box);
    - [mvp_born_original_ncc_typed], [mvp_born_original_ncc_indices]: the
      originals of the born block are typed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax NestedMutualChecking NestedStagedTyping NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpBodyCheck NestedMvpShare NestedMvpShareChecks NestedMvpBorn NestedMvpBornChecks
  NestedMvpBornArity NestedMvpLateG NestedMvpBornIdx NestedMvpTyping NestedSupportedTarget ModelNestedBlockRealization NestedMvpCapT.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.NestedMvpBornCons MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.NestedMvpBornAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornBody.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

(** The capture closure of the old keys, from the born capture check. *)
Lemma mvp_bshare_hccl D kn target md :
  mvp_copy_capb_bsh D kn target md (mvp_bshare D kn target md) -> mvp_caps_closedb D kn target md = true.
Proof.
  rw /mvp_copy_capb_bsh. move/andP => [_ h]. move: h.
  rw /mvp_bshare /mvp_bshare_of. cbn [bsh_sh]. rw mvp_share_ik mvp_caps_closedb_k_eq. done.
Qed.

Lemma mvp_bshare_old_in D kn target md k : In k (mvp_keys D kn target md) ->
  In k (mvp_bkeys (mvp_bshare D kn target md).(bsh_T)).
Proof.
  intros hk. have [E e] := mvp_bshare_pre D kn target md. cbv zeta in e. rw e.
  apply in_or_app. left. rw /mvp_bshare /mvp_bshare_of. cbn [bsh_sh]. by rw mvp_share_keys.
Qed.

Lemma mvp_bshare_old_caps D kn target md k : In k (mvp_keys D kn target md) ->
  mvp_bcaps (mvp_bshare D kn target md).(bsh_T) k = mvp_key_caps D kn target md k.
Proof. intros hk. rw mvp_bshare_T. exact (mvp_keys_born_caps D kn target md k hk). Qed.

(** ** Universe smallness of a copy constructor at any captures [kc]

    Generalisations of [mvp_copy_universes_smaller(_id)] ([NestedMvpBodyCheck])
    from the old copy constructor at [mvp_key_caps] to any constructor whose
    field sorts are [mvp_copy_sorts_sh] at [kc] (any field function [f], so
    the born copies [mvp_copy_constructor_b] included). *)
Lemma mvp_copy_sorts_sh_t_nth cso target C cmd k kc q L i d : nth_error (mvp_copy_sorts_sh_t cso target C cmd k kc q L) i = Some d ->
  { d0 : context_decl | nth_error L i = Some d0 /\ d = mvp_set_sort (mvp_copy_sort_sh_t cso target C cmd k kc (q + i) d0) d0 }.
Proof.
  induction L as [|d0 L IH] in q, i |- *; [destruct i; discriminate|]. destruct i as [|i]; cbn.
  - intros [= <-]. exists d0. now rw Nat.add_0_r.
  - intros h. destruct (IH _ _ h) as [d1 [h1 ->]]. exists d1. split; [exact h1|]. now rw -Nat.add_succ_comm.
Qed.

Lemma mvp_copy_universes_smaller_sh_t {cf : checker_flags} cso φ D target C cmd k kc bc c l f res :
  mvp_copy_orderb D C cmd -> In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  mvp_cap_sorts_okb_t cso kc k.1.2 cmd = false ->
  (forall i d b, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) = Some b ->
     leq_sort φ b d.(decl_sort)@[k.1.2]) ->
  Forall (fun a => constructor_arg_smaller φ a (sType l)) (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))) ->
  Forall (fun a => constructor_arg_smaller φ a (mvp_sort_lift kc (sType l)))
    (nested_constructor_universes (nested_parameters_prepend kc
      (mvp_fields f 0 (mvp_copy_sorts_sh_t cso target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) res))).
Proof.
  intros hro hb hc eo hupk hs.
  have hsrc : forall d, In d (List.rev c.(cstr_args)) -> constructor_arg_smaller φ d.(decl_sort)@[k.1.2] (sType l).
  { intros d hd. apply in_rev in hd. apply (proj1 (Forall_forall _ _) hs).
    apply (in_map (subst_instance k.1.2)). exact (in_map decl_sort _ _ hd). }
  rw nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split.
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
    apply In_nth_error in hd as [i hi].
    destruct (mvp_copy_sorts_sh_t_nth _ _ _ _ _ _ _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
    rw mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
    destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
    have hin1 := nth_error_In _ _ hd1.
    rw /mvp_copy_sort_sh_t. cbn [decl_type decl_sort].
    destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
    + rw /mvp_cap_sort_t eo. apply mvp_arg_smaller_lift_rec. exact (hsrc _ hin1).
    + rw /mvp_cap_sort_t !eo.
      apply nth_error_split in hd1 as (Ξ1 & Ξ2 & eA & el). subst i.
      destruct (mvp_copy_orderb_pi D _ cmd hro bc c hb hc Ξ1 d1 Ξ2 na s1 s2 X b' idx eA hcl) as (_ & cb & _ & _ & hsp).
      apply mvp_arg_smaller_lift_pi. rw -PCUICUnivSubst.product_subst_instance hsp. exact (hsrc _ hin1).
    + apply mvp_arg_smaller_lift_fixed. destruct (mvp_beta_src_b target mvp_ssw _) as [b|] eqn:esrc; [|exact (hsrc _ hin1)].
      exact (mvp_arg_smaller_leq _ _ _ _ (hupk i d1 b hd1 esrc) (hsrc _ hin1)).
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [nb [<- hnb]].
    exact (mvp_sort_lift_cap φ _ l nb hnb).
Qed.

Lemma mvp_copy_universes_smaller_id_sh_t {cf : checker_flags} cso φ target C cmd k kc c s f res :
  mvp_cap_sorts_okb_t cso kc k.1.2 cmd = true ->
  (forall i d b, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) = Some b ->
     leq_sort φ b d.(decl_sort)@[k.1.2]) ->
  Forall (fun a => constructor_arg_smaller φ a s) (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))) ->
  Forall (fun a => constructor_arg_smaller φ a s) (List.rev (map nb_sort kc)) ->
  Forall (fun a => constructor_arg_smaller φ a s)
    (nested_constructor_universes (nested_parameters_prepend kc
      (mvp_fields f 0 (mvp_copy_sorts_sh_t cso target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) res))).
Proof.
  intros eo hupk hs hcaps.
  have hsrc : forall d, In d (List.rev c.(cstr_args)) -> constructor_arg_smaller φ d.(decl_sort)@[k.1.2] s.
  { intros d hd. apply in_rev in hd. apply (proj1 (Forall_forall _ _) hs).
    apply (in_map (subst_instance k.1.2)). exact (in_map decl_sort _ _ hd). }
  rw nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split; [|exact hcaps].
  apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
  apply In_nth_error in hd as [i hi].
  destruct (mvp_copy_sorts_sh_t_nth _ _ _ _ _ _ _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
  rw mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
  destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
  have hin1 := nth_error_In _ _ hd1.
  rw /mvp_copy_sort_sh_t. cbn [decl_type decl_sort].
  destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
  - rw /mvp_cap_sort_t eo. exact (hsrc _ hin1).
  - rw eo. exact (hsrc _ hin1).
  - destruct (mvp_beta_src_b target mvp_ssw _) as [b|] eqn:esrc; [|exact (hsrc _ hin1)].
    exact (mvp_arg_smaller_leq _ _ _ _ (hupk i d1 b hd1 esrc) (hsrc _ hin1)).
Qed.

(** The instances at the syntactic test [mvp_cap_sort_okb] (run 124: the
    proofs above are generic in the capture-sort test [cso]). *)
Lemma mvp_copy_sorts_sh_nth target C cmd k kc q L i d : nth_error (mvp_copy_sorts_sh target C cmd k kc q L) i = Some d ->
  { d0 : context_decl | nth_error L i = Some d0 /\ d = mvp_set_sort (mvp_copy_sort_sh target C cmd k kc (q + i) d0) d0 }.
Proof. rw -mvp_copy_sorts_sh_t_syn. exact (mvp_copy_sorts_sh_t_nth mvp_cap_sort_okb target C cmd k kc q L i d). Qed.

Lemma mvp_copy_universes_smaller_sh {cf : checker_flags} φ D target C cmd k kc bc c l f res :
  mvp_copy_orderb D C cmd -> In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  mvp_cap_sorts_okb kc k.1.2 cmd = false ->
  (forall i d b, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) = Some b ->
     leq_sort φ b d.(decl_sort)@[k.1.2]) ->
  Forall (fun a => constructor_arg_smaller φ a (sType l)) (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))) ->
  Forall (fun a => constructor_arg_smaller φ a (mvp_sort_lift kc (sType l)))
    (nested_constructor_universes (nested_parameters_prepend kc
      (mvp_fields f 0 (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) res))).
Proof. intros. rw -mvp_copy_sorts_sh_t_syn. eapply (@mvp_copy_universes_smaller_sh_t _ mvp_cap_sort_okb); eassumption. Qed.

Lemma mvp_copy_universes_smaller_id_sh {cf : checker_flags} φ target C cmd k kc c s f res :
  mvp_cap_sorts_okb kc k.1.2 cmd = true ->
  (forall i d b, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) = Some b ->
     leq_sort φ b d.(decl_sort)@[k.1.2]) ->
  Forall (fun a => constructor_arg_smaller φ a s) (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))) ->
  Forall (fun a => constructor_arg_smaller φ a s) (List.rev (map nb_sort kc)) ->
  Forall (fun a => constructor_arg_smaller φ a s)
    (nested_constructor_universes (nested_parameters_prepend kc
      (mvp_fields f 0 (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) res))).
Proof. intros. rw -mvp_copy_sorts_sh_t_syn. eapply (@mvp_copy_universes_smaller_id_sh_t _ mvp_cap_sort_okb); eassumption. Qed.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Let b := mvp_bshare D kn target md.
Let ik := b.(bsh_sh).(msh_ik).
Let keys := b.(bsh_sh).(msh_keys).
Let T := b.(bsh_T).
Let cps := mvp_copies_T D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let o := #|mvp_originals D kn target md|.
Let Σt := arities_env Σ target mt.
Let uabs := abstract_ind_instance mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Let wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
Context (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D) (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb D kn target md)
  (hok : mvp_born_okb_bsh D kn target md b).

Let hcpb : mvp_copy_capb_bsh D kn target md b :=
  proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (mvp_born_okb_bsh_inv D kn target md b hok)))))).

Lemma mvp_bshare_hkx k cmd : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  {ue : option LevelSet.t & {mt0 : mutual_inductive_body & mvp_ue_ok ue (global_ext_levels Σ) /\
    mvp_args_capb_mt ue D target md mt0 (mvp_key_caps D kn target md k) k cmd = true /\
    mvp_copy_indices_wb mvp_wx (mvp_copy_cv D) ue D k cmd = true}}.
Proof.
  intros hk hcm.
  have hk' := mvp_bshare_old_in D kn target md k hk.
  have hatl := mvp_bkey_atl D kn target md b k cmd hcpb hk' hcm.
  have [_ [hargs hcix]] := mvp_container_capb_atl_bsh_inv D target md _ _ _ _ _ _ hatl.
  rw (mvp_bshare_old_caps D kn target md k hk) in hargs.
  exists (mvp_bkey_ue D target md T b.(bsh_mt) k cmd), b.(bsh_mt).
  split; [exact (mvp_bkey_hue (orc := orc) (ft := ft) (hxf := hxf) (pst := pst) (gcc := gcc) Σ0 kn target md wfΣ0 hud fkn onI
    T b.(bsh_mt) k cmd hcm)|split; [exact hargs|exact hcix]].
Qed.

Let wfΣt : wf Σt.1 := mvp_born_target_arities_wf_pc (pst := pst) (gcc := gcc) Σ0 kn target md (hup := hup) wfp acc hud fkn ftg onI
  hpa hidx hsrc hok.

Theorem mvp_born_original_ncc_typed {wd : bool} (hord : mvp_order_capb D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md) i bo j c :
  nth_error md.(ind_bodies) i = Some bo -> nth_error bo.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o i bo.(ind_sort) (nested_binders_context (mvp_params md))
    (mvp_original_constructor D kn target md c).2.
Proof.
  exact (mvp_original_ncc_typed_gb (pst := pst) (gcc := gcc) (hup := hup) Σ0 kn target md cps wfΣ0 hud fkn ftg ne
    onI hsrc hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) (mvp_bshare_cps0 D kn target md) (mvp_bshare_cpsa D kn target md) wfΣt hidx hord hsorts
    (mvp_bshare_hccl D kn target md hcpb) mvp_bshare_hkx hcaps hdeps i bo j c).
Qed.

Lemma mvp_born_original_ncc_indices {wd : bool} (hord : mvp_order_capb D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md) i bo j c :
  nth_error md.(ind_bodies) i = Some bo -> nth_error bo.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, List.rev (nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2))
    (skipn #|md.(ind_params)| (nested_constructor_result (mvp_original_constructor D kn target md c).2))
    (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| 0
      bo.(ind_indices))).
Proof.
  exact (mvp_original_ncc_indices_gb (pst := pst) (gcc := gcc) (hup := hup) Σ0 kn target md cps wfΣ0 hud fkn ftg ne
    onI hsrc hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) (mvp_bshare_cps0 D kn target md) (mvp_bshare_cpsa D kn target md) wfΣt hidx hord hsorts
    (mvp_bshare_hccl D kn target md hcpb) mvp_bshare_hkx hcaps hdeps i bo j c).
Qed.


(** ** Item 2.1: the body checks of the born copies *)

Lemma mvp_born_copies_valid :
  All (fun bv => All (fun c => nested_constructor_valid kn target mt o (nested_binders_context (mvp_params md)) c.2)
    bv.(nbv_constructors)) cps.
Proof.
  have hv := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (mvp_born_okb_bsh_inv D kn target md b hok)))))).
  move: hv. rw /mvp_copies_validb_bsh => /andP [_ hc].
  move: hc. rw (mvp_bshare_mt_T Σ0 kn target md) /b /mvp_bshare /mvp_bshare_of. cbn [bsh_mt bsh_cps bsh_sh].
  rw (mvp_share_origs D kn target md). fold D. intros hc.
  apply All_of_In. intros bv hbv. apply All_of_In. intros c hc'.
  apply nested_constructor_validb_spec. rw mvp_params_context_length.
  move: hc => /forallb_forall /(_ bv hbv) /forallb_forall /(_ c hc'). exact.
Qed.

Lemma mvp_born_copy_body_check k cmd b0 bc : In k (mvp_bkeys T) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  nested_body_check Σ kn target mt o (mvp_params md) (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_copy_body_b D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
Proof.
  intros hk hcm hb.
  have hbI := nth_error_In _ _ hb.
  have [hcl [hall [hctors [_ [hkb _]]]]] := mvp_born_okb_bsh_inv D kn target md b hok.
  have hkey := mvp_bshare_hkey (pst := pst) (gcc := gcc) Σ0 kn target md wfΣ0 hud fkn onI hsrc hok.
  have hcons := mvp_bshare_key_consistent (pst := pst) (gcc := gcc) Σ0 kn target md wfΣ0 hud fkn onI hsrc hok k cmd hk hcm.
  have [hico [hro [hs2k hbk]]] := mvp_born_keyb_in D kn target md b k cmd hkb hk hcm.
  have hatl := mvp_bkey_atl D kn target md b k cmd hcpb hk hcm.
  have [_ [hargs0 hcix]] := mvp_container_capb_atl_bsh_inv D target md _ _ _ _ _ _ hatl.
  have [hrfb [hrs hlead0]] := mvp_bkey_atl_inv D target md _ _ _ _ _ _ hatl.
  have hlead := mvp_lead_yb_cvy mvp_yx D k.1.1 cmd hlead0.
  have hargs : mvp_args_capb_mt (mvp_bkey_ue D target md T b.(bsh_mt) k cmd) D target md mt (mvp_bcaps T k) k cmd = true.
  { rw /mt /cps /ik /keys /T /univs -mvp_bshare_mt_T. exact hargs0. }
  have hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args).
  { intros bc' c' hbc hc'. move: (proj1 hico). rw /mvp_icontainer => /andP [_ /forallb_forall /(_ bc' hbc)].
    move=> /andP [_ /forallb_forall hcs]. exact (hcs c' hc'). }
  have hue := mvp_bkey_hue (orc := orc) (ft := ft) (hxf := hxf) (pst := pst) (gcc := gcc) Σ0 kn target md wfΣ0 hud fkn onI T b.(bsh_mt) k cmd hcm.
  have hnp : Sort.is_propositional bc.(ind_sort) = false.
  { move: (proj1 hico). rw /mvp_icontainer => /andP [_ /forallb_forall /(_ bc hbI)] /andP [hp _].
    move: hp. by destruct Sort.is_propositional. }
  have hnd : forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) bc.(ind_ctors).
  { apply forallb_forall. intros c hc. have h := hassum bc c hbI hc. apply forallb_forall. intros d hd.
    exact (proj1 (forallb_forall _ _) h d (proj2 (in_rev _ _) hd)). }
  have ob := Alli_nth_error _ _ _ _ _ _ (onInductives (copy_onI (pst := pst) (gcc := gcc) Σ0 wfΣ0 k cmd hcm)) hb.
  have har := mvp_born_copy_arity_check (pst := pst) (gcc := gcc) Σ0 kn target md (hup := hup) (hpxs := hpxs) wfp acc hud fkn onI hpa hsrc hok
    k cmd b0 bc hk hcm hb.
  have hcps : nth_error cps (mvp_base_in D (mvp_bkeys T) k + b0) = Some (mvp_copy_body_b D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
  { exact (mvp_copies_T_nth D target md ik keys T k cmd b0 bc hk hcm hb). }
  set r := #|md.(ind_bodies)| + _.
  have hr : nth_error (mvp_originals D kn target md ++ cps) r = Some (mvp_copy_body_b D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
  { rw nth_error_app_ge; [rw mvp_originals_length; lia|].
    rw mvp_originals_length /r. replace (_ + _ - _) with (mvp_base_in D (mvp_bkeys T) k + b0) by lia. exact hcps. }
  apply (nested_mvp_body_check_of Σ kn target univs (mvp_params md) _ _ r _ hr).
  - exact (fst har).
  - exact (All_nth_error _ _ _ _ _ mvp_born_copies_valid hcps).
  - exact (All_nth_error _ _ _ _ _ (mvp_born_parameters D kn target md ik keys T) hr).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bc.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (mvp_bshare_ctor_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) Σ0 kn target md wfΣ0 hud fkn ftg onI hblk hpa hidx
      (mvp_bshare_cps0 D kn target md) (mvp_bshare_cpsa D kn target md) hsrc wfΣt hok k cmd b0 bc j c' hk hcm hb hc).
  - cbn [mvp_copy_body_b nbv_constructors nbv_sort nbv_elimination].
    have wk : wf_ext_wk (positivity_criterion := pcuic_positivity_criterion) (Σ0, cmd.(ind_universes)).
    { split; [exact wfp|]. exact (mvp_container_udecl Σ0 wfp k cmd hcm). }
    have hnp' : Sort.is_propositional bc.(ind_sort)@[k.1.2] = false by (move: hnp; destruct (ind_sort bc)).
    have hupk : forall c, In c bc.(ind_ctors) -> forall i d bs, nth_error (List.rev c.(cstr_args)) i = Some d ->
      mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) = Some bs ->
      leq_sort (PCUICLookup.global_ext_constraints Σ) bs d.(decl_sort)@[k.1.2].
    { intros c hc i d bs hn hs.
      destruct (mvp_s2b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type)))) eqn:es2.
      { rw (mvp_beta_src_b_s2 target mvp_ssw _ es2) in hs.
        exact (mvp_up_chain_leq _ (mvp_up_sound_ext Σ hup) _ _
          (mvp_s2_key_okb_up D target mvp_ssw k cmd hs2k bc c i d bs hbI hc hn es2 hs)). }
      rw (mvp_beta_src_b_nos2 target mvp_ssw _ es2) in hs.
      exact (mvp_up_chain_leq _ (mvp_up_sound_ext Σ hup) _ _
        (mvp_beta_key_okb_wyl_up _ _ _ _ _ _ _ _ _ _ _ _ hbk bc c i d bs hbI hc hn hs)). }
    have hinst := mvp_check_ind_sorts_inst (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := gcc)) Σ0 _ _ k.1.2 _ _ [] _ _ Finite _ wk hcons hnp (ind_sorts ob).
    have [l' el'] : { l' | bc.(ind_sort)@[k.1.2] = sType l' }.
    { move: hnp. destruct (ind_sort bc) as [| |l0]; try discriminate. intros _. now eexists. }
    destruct (mvp_cap_sorts_okb (mvp_bcaps T k) k.1.2 cmd) eqn:eo.
    + rw (mvp_cap_sort_id _ _ _ _ eo).
      have hcsorts : Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a bc.(ind_sort)@[k.1.2])
        (List.rev (map nb_sort (mvp_bcaps T k))).
      { apply Forall_forall. intros a ha. apply in_rev, in_map_iff in ha. destruct ha as [nb [<- hnb]].
        apply (mvp_cap_sort_okb_smaller _ _ _ hnp').
        exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) eo bc hbI) nb hnb). }
      rw el' in hinst, hcsorts |- *.
      apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ (sType l') (sType l') eq_refl eq_refl hinst).
      rw map_map. apply Forall_map. apply Forall_forall. intros c hc. cbn [snd mvp_copy_constructor_b].
      apply (mvp_copy_universes_smaller_id_sh _ target k.1.1 cmd k (mvp_bcaps T k) c _ _ _ eo (hupk c hc)); [|exact hcsorts].
      destruct hinst as [_ [hs]]. cbn in hs. rw (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hs.
      exact (proj1 (Forall_forall _ _) hs _
        (in_map (map (subst_instance k.1.2)) _ _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc))).
    + rw /mvp_cap_sort eo. rw el' in hinst |- *.
      have hp' : Sort.is_propositional (mvp_sort_lift (mvp_bcaps T k) (sType l')) = false
        by rw mvp_sort_lift_univ.
      apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ (sType l') _ eq_refl hp' hinst).
      rw map_map. apply Forall_map. apply Forall_forall. intros c hc. cbn [snd mvp_copy_constructor_b].
      apply (mvp_copy_universes_smaller_sh _ D target k.1.1 cmd k (mvp_bcaps T k) bc c l' _ _ hro hbI hc eo (hupk c hc)).
      destruct hinst as [_ [hs]]. cbn in hs. rw (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hs.
      exact (proj1 (Forall_forall _ _) hs _
        (in_map (map (subst_instance k.1.2)) _ _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc))).
  - exact (snd har).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bc.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (born_ctor_idx_any (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx
      (mvp_bshare_cps0 D kn target md) (mvp_bshare_cpsa D kn target md) wfΣt _ hue hkey (mvp_bshare_pre D kn target md)
      k cmd hico hcm hcons hargs hk hcl hall (mvp_born_ctorsb_x_of _ _ D target md (mvp_lic_le_refl D) (mvp_lsc_le_refl D) keys T hctors) hrfb hrs (mvp_order_gb_of _ _ D target _ k cmd hro) hlead hcix (mvp_beta_key_okb_wylx_g_of _ (mvp_lsc0 D) _ _ _ _ _ _ _ _ _ _ hbk) hs2k hassum b0 bc j c' hb hc).
Qed.


Lemma mvp_born_originals_valid :
  All (fun bv => All (fun c => nested_constructor_valid kn target mt o (nested_binders_context (mvp_params md)) c.2)
    bv.(nbv_constructors)) (mvp_originals D kn target md).
Proof.
  have hc := mvp_born_okb_bsh_origs D kn target md b hok.
  move: hc. rw /mvp_origs_validb_bsh (mvp_bshare_mt_T Σ0 kn target md) /b /mvp_bshare /mvp_bshare_of. cbn [bsh_mt bsh_cps bsh_sh].
  rw (mvp_share_origs D kn target md). fold D. intros hc.
  apply All_of_In. intros bv hbv. apply All_of_In. intros c hc'.
  apply nested_constructor_validb_spec. rw mvp_params_context_length.
  move: hc => /forallb_forall /(_ bv hbv) /forallb_forall /(_ c hc'). exact.
Qed.


(** The parameters of the born block are valid (as [mvp_params_valid],
    without its old-gate section hypotheses). *)
Lemma mvp_born_params_valid : nested_binders_valid kn target [] (mvp_params md).
Proof.
  apply nested_binders_valid_of. intros n bd hn. cbn.
  rw /mvp_params -map_rev nth_error_map in hn.
  destruct (nth_error (List.rev md.(ind_params)) n) as [d|] eqn:hd; [|discriminate]. injection hn as <-. cbn.
  have hcl := closed_ctx_rev_nth _ _ _ (mvp_params_closed Σ0 kn md wfΣ0 onI) hd.
  have hin : In d md.(ind_params) by (apply In_rev; exact (nth_error_In _ _ hd)).
  have hfix : nested_map_names (mvp_swap kn target) d.(decl_type) = d.(decl_type).
  { have e := mvp_params_fixed Σ0 kn target md wfΣ0 fkn ftg onI.
    clear -e hin. induction (ind_params md) as [|d' Γ IH]; [destruct hin|].
    cbn in e. injection e as e1 e2. destruct hin as [<-|hin]; [|exact (IH hin e2)].
    destruct d' as [na bo ty srt]; cbn in *. now injection e1. }
  move: hcl. rw /test_decl. destruct d as [na [bo|] ty srt]; cbn in *.
  - exfalso. move: (proj1 (forallb_forall _ _) hpa _ hin). discriminate.
  - move=> hcl. rw hcl /=. apply/andP; split.
    + apply (no_ind_occ_of_fixed (mvp_swap kn target)); [exact hfix|]. rw /mvp_swap eqb_refl. now intros ->.
    + apply (no_ind_occ_of_fixed (mvp_swap kn target)); [exact hfix|]. rw /mvp_swap.
      destruct (eqb_spec target kn) as [->|]; [congruence|]. rw eqb_refl. exact ne.
Qed.

(** The recursive-argument shape of the born block ([nested_mvp_itargetb]):
    the originals as in [mvp_compile_itargetb], the copies from the born
    capture check. *)
Lemma mvp_born_itargetb {w : bool} (hfo : mvp_fields_okb D kn target md) (hdeps : mvp_deps_gokb w D kn target md) :
  nested_mvp_itargetb target univs (mvp_params md) (mvp_originals D kn target md) cps.
Proof.
  rw /nested_mvp_itargetb forallb_app. apply/andP; split.
  - rw /mvp_originals forallb_map. apply forallb_forall. intros bo hb.
    move: (hsrc) => /forallb_forall /(_ bo hb) /andP [hsort hcs].
    rw /nested_mvp_orig_bodyb /mvp_original_body /=. rw hsort /= forallb_map.
    apply forallb_forall. intros c hc.
    move: hdeps => /forallb_forall /(_ bo hb) /forallb_forall /(_ c hc) hd.
    rw /nested_mvp_orig_constructorb /mvp_original_constructor /=. apply/andP; split.
    + exact (mvp_fields_assumption_ctx _ _ _ _ _ _ _).
    + rw (mvp_fields_rec_args_types _ _ _ _ _ _ (List.rev (cstr_args c)));
        [exact (mvp_orig_sorts_types _ _ _ _ _ _ _)|].
      apply (mvp_original_fields_rec_args _ _ _ _ _ _ _ _ [] [] hd); [|intros ? []|intros ? []].
      intros d hd'. apply In_rev in hd'.
      move: hfo => /forallb_forall /(_ bo hb) /forallb_forall /(_ c hc) /forallb_forall /(_ d hd') /andP [h _]. exact h.
  - move: hcpb. rw /mvp_copy_capb_bsh => /andP [/andP [_ hr] _].
    move: hr. rw /b /mvp_bshare /mvp_bshare_of. cbn [bsh_cps bsh_sh]. rw (mvp_share_origs D kn target md). exact.
Qed.

Section BornOriginals.
Context {wd : bool} (hord : mvp_order_capb D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md).

Lemma mvp_born_original_body_check i bo : nth_error md.(ind_bodies) i = Some bo ->
  nested_body_check Σ kn target mt o (mvp_params md) i (mvp_original_body D kn target md bo).
Proof.
  intros hb.
  have hor : nth_error (mvp_originals D kn target md) i = Some (mvp_original_body D kn target md bo).
  { rw /mvp_originals nth_error_map hb. reflexivity. }
  have hr : nth_error (mvp_originals D kn target md ++ cps) i = Some (mvp_original_body D kn target md bo).
  { rw nth_error_app_lt; [rw mvp_originals_length; now apply nth_error_Some_length in hb|]. exact hor. }
  have hnd : forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) bo.(ind_ctors).
  { move: (proj1 (forallb_forall _ _) hsrc bo (nth_error_In _ _ hb)) => /andP [_ h].
    apply forallb_forall. intros c hc. move: (proj1 (forallb_forall _ _) h c hc) => /andP [? _]. done. }
  have hnp : Sort.is_propositional bo.(ind_sort) = false.
  { move: (proj1 (forallb_forall _ _) hsrc bo (nth_error_In _ _ hb)) => /andP [h _].
    destruct (Sort.is_propositional _); [discriminate|reflexivity]. }
  have ob := mvp_source_body Σ0 kn md onI i bo hb.
  have har := mvp_born_original_arity_check (ft := ft) (pst := pst) (gcc := gcc) Σ0 kn target md wfp acc fkn onI hpa hidx i bo hb.
  apply (nested_mvp_body_check_of Σ kn target univs (mvp_params md) _ _ i _ hr).
  - exact (fst har).
  - exact (All_nth_error _ _ _ _ _ mvp_born_originals_valid hor).
  - exact (All_nth_error _ _ _ _ _ (mvp_born_parameters D kn target md ik keys T) hr).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bo.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (mvp_born_original_ncc_typed hord hsorts hcaps hdeps i bo j c' hb hc).
  - cbn [mvp_original_body nbv_constructors nbv_sort nbv_elimination].
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ _ _ hnp hnp (ind_sorts ob)).
    have hsm : Forall (Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a bo.(ind_sort)))
      (ind_cunivs ob).
    { destruct (ind_sorts ob) as [_ [hs]]. move: hs hnp. destruct (ind_sort bo); try discriminate. intros hs _. exact hs. }
    rw (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hsm.
    move: hsm hnp. destruct (ind_sort bo) as [| |l]; try discriminate. intros hsm _.
    rw map_map. apply Forall_map. apply Forall_forall. intros c hc.
    apply (mvp_original_universes_smaller _ D kn target md bo c l hcaps (nth_error_In _ _ hb) hc).
    exact (proj1 (Forall_forall _ _) hsm _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc)).
  - exact (snd har).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bo.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    have hpl : #|mvp_params md| = #|md.(ind_params)| by rw /mvp_params List.length_rev length_map.
    rw (mvp_original_body_indices Σ0 kn target md wfΣ0 fkn onI (mvp_indexed_capb_asmb _ _ _ _ hidx) i bo hb) (mvp_params_context md hpa) hpl.
    exact (mvp_born_original_ncc_indices hord hsorts hcaps hdeps i bo j c' hb hc).
Qed.

(** All bodies of the born block pass [nested_body_check]. *)
Theorem mvp_born_bodies_check : Alli (nested_body_check Σ kn target mt o (mvp_params md)) 0
  (mvp_originals D kn target md ++ cps).
Proof.
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  have hcl := proj1 (mvp_born_okb_bsh_inv D kn target md b hok).
  destruct (lt_dec r o) as [lt|ge].
  - rw nth_error_app_lt // in hr. rw /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bo|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (mvp_born_original_body_check r bo hb).
  - rw nth_error_app_ge in hr; [lia|].
    destruct (mvp_copies_T_in_inv D target md ik keys T _ _ (mvp_born_nodup D target md T hcl) hr)
      as (k & cmd & b0 & bc & [hin hc hb er ev]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0).
    { rw -er. move: ge. rw /o mvp_originals_length. lia. }
    exact (mvp_born_copy_body_check k cmd b0 bc hin hc hb).
Qed.

End BornOriginals.

End BornBody.

(** ** The end-to-end born target (born analogue of
    [mvp_compiled_target_environment_gen]).  Besides the born gate it uses
    the old checks [mvp_fields_okb], [mvp_order_capb], [mvp_copy_sorts_okb],
    [mvp_caps_okb] and [mvp_deps_gokb] (all decidable; they hold on the
    born-accepted test blocks, run 69 probe P1). *)
Theorem mvp_born_target_environment {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}
  {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable} {wd : bool}
  univs retro rest kn target md {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let Σ0 := mk_global_env univs rest retro in
  let b := mvp_bshare rest kn target md in
  let mt := nested_declaration_block target md.(ind_universes) (mvp_params md) (mvp_originals rest kn target md)
    (mvp_copies_T rest target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_T)) in
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest -> fresh_global target rest -> kn <> target ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_source_okb md -> mvp_block_okb md -> forallb is_assumption md.(ind_params) ->
  mvp_indexed_capb rest kn target md ->
  mvp_fields_okb rest kn target md -> mvp_order_capb rest kn target md -> mvp_copy_sorts_okb rest kn target md ->
  mvp_caps_okb rest kn target md -> mvp_deps_gokb wd rest kn target md ->
  mvp_born_okb_bsh rest kn target md b ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((target, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) target mt ×
   (supported_decl target mt /\ plain_decl target mt) ×
   forall sel, iblock_shape mt sel).
Proof.
  intros Σ0 b mt wfp acc hud fkn ftg ne onI hsrc hblk hpa hidx hfo hord hsorts hcaps hdeps hok.
  apply (nested_compiled_target_environment_unstaged univs retro rest kn target md.(ind_universes) (mvp_params md)
    (mvp_originals (hxf := hxf) rest kn target md) (mvp_copies_T (ft := ft) (hxf := hxf) rest target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_T)));
    [exact wfp|exact ftg|exact hud|..].
  - exact (mvp_born_params_valid (pst := pst) (gcc := gcc) (hup := hup) Σ0 kn target md wfp acc hud fkn ftg ne onI hsrc hpa hidx hok).
  - exact (mvp_params_typed Σ0 kn md onI hpa).
  - exact (mvp_born_bodies_check (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) Σ0 kn target md wfp acc hud fkn ftg ne onI
      hsrc hblk hpa hidx hok hord hsorts hcaps hdeps).
  - exact (mvp_born_itargetb Σ0 kn target md hsrc hok hfo hdeps).
Qed.

Module ModelNestedBornInst.
(** * Run 72, item 1: the born block ([mt = bsh_mt]) as an instance of the
    syntactic generic hypotheses of [TContainerG] / [NewIndG]
    ([ModelNestedTauSourceG], [ModelNestedTauNewIndG]).

    - block equations [mt_params], [mt_npars], [mt_univ], [mt_orig],
      [mt_copy] for the explicit born block
      [nested_declaration_block tg md.univs (mvp_params md) (mvp_originals ..)
         (mvp_copies_T .. (mvp_bshare ..).bsh_T)];
    - per-key facts [kx_cu], [kx_args] (converting the born [ue] to
      [global_levels univs]), [kx_ccl], from the born capture check
      [mvp_copy_capb_bsh] (a conjunct of [mvp_born_okb_bsh]).

    [nopi] and [orig_okb] come from [tau_block_okb tg mt] exactly as in the
    old instance ([tau_compile_orig_okb]); they are taken inside the functor
    ([ModelNestedBornReal]).  [kx_real] is the joint born realization. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuard MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpArgsMt MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.NestedMvpBornCons MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.NestedMvpBornAll.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornInst.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Let b := mvp_bshare rest kn tg md.
Let T := b.(bsh_T).
Definition mvp_born_mt : mutual_inductive_body :=
  nested_declaration_block tg md.(ind_universes) (mvp_params md) (mvp_originals rest kn tg md)
    (mvp_copies_T rest tg md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) T).
Let mt := mvp_born_mt.

Lemma born_mt_eq : (mvp_bshare rest kn tg md).(bsh_mt) = mt.
Proof. exact (mvp_bshare_mt_T (mk_global_env ContextSet.empty rest Retroknowledge.empty) kn tg md). Qed.

Lemma born_mt_params : mt.(ind_params) = nested_binders_context (mvp_params md).
Proof. reflexivity. Qed.

Lemma born_mt_npars : mt.(ind_npars) = #|md.(ind_params)|.
Proof. by rw /mt /mvp_born_mt /= /mvp_params List.length_rev length_map. Qed.

Lemma born_mt_univ : mt.(ind_universes) = md.(ind_universes).
Proof. reflexivity. Qed.

Lemma born_mt_orig j bo : nth_error md.(ind_bodies) j = Some bo ->
  nth_error mt.(ind_bodies) j = Some (nested_declaration_body tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_params md) j (mvp_original_body rest kn tg md bo)).
Proof.
  intros hb. cbn [mt mvp_born_mt nested_declaration_block ind_bodies]. rw nth_error_mapi nth_error_app_lt.
  { rw /mvp_originals length_map. now apply nth_error_Some_length in hb. }
  rw /mvp_originals nth_error_map hb. reflexivity.
Qed.

Lemma born_mt_copy k cmd b0 bc : In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc -> bc.(ind_indices) = [] ->
  ∑ B, nth_error mt.(ind_bodies) (#|md.(ind_bodies)| + (mvp_base rest kn tg md k + b0)) = Some B ×
    List.rev B.(ind_indices) = map nested_binder_decl (mvp_key_caps rest kn tg md k).
Proof.
  intros hk hc hb hidx.
  have hk' := mvp_bshare_old_in (ft := ft) (hxf := hxf) rest kn tg md k hk.
  destruct (mvp_block_T_body (hxf := hxf) (ft := ft) rest kn tg md md.(ind_universes) b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) T k cmd b0 bc hk' hc hb)
    as (bt & hbt & _ & hix).
  have eb : mvp_base_in rest (mvp_bkeys T) k = mvp_base rest kn tg md k.
  { have [E e] := mvp_bshare_pre (ft := ft) (hxf := hxf) rest kn tg md. cbv zeta in e. rw /T /b e.
    rw /mvp_bshare /mvp_bshare_of. cbn [bsh_sh]. rw mvp_share_keys. exact (mvp_base_in_app rest _ E k hk). }
  rw eb in hbt. exists bt. split; [exact hbt|].
  rw hix /T (mvp_bshare_old_caps (ft := ft) (hxf := hxf) rest kn tg md k hk) /nested_binders_context /NestedMvpCompile.mvp_copy_indices hidx /=
    app_nil_r List.rev_involutive. reflexivity.
Qed.

Section Gate.
Context (hok : mvp_born_okb_bsh rest kn tg md b).
Let hcpb : mvp_copy_capb_bsh rest kn tg md b :=
  proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (mvp_born_okb_bsh_inv rest kn tg md b hok)))))).

Lemma born_kx_cu k cmd : In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
  closedu_instance 0 k.1.2 = true.
Proof.
  intros hk hcm.
  have hatl := mvp_bkey_atl (ft := ft) (hxf := hxf) rest kn tg md b k cmd hcpb (mvp_bshare_old_in (ft := ft) (hxf := hxf) rest kn tg md k hk) hcm.
  exact (proj1 (mvp_container_capb_atl_bsh_inv (ft := ft) (hxf := hxf) rest tg md _ _ _ _ _ _ hatl)).
Qed.

Lemma born_kx_ccl : mvp_caps_closedb rest kn tg md = true.
Proof. exact (mvp_bshare_hccl (ft := ft) (hxf := hxf) rest kn tg md hcpb). Qed.

(** [kx_args]: the [ue] is the one the born capture check chooses; its
    levels are global as soon as the container levels are (the
    [keys_levels] fact of the old instance, [mvp_key_levels] below). *)
Lemma born_kx_args_lv (G : LevelSet.t) k cmd : In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
  LevelSet.Subset (mvp_levels md cmd) G ->
  sigT (fun ue : option LevelSet.t => mvp_ue_ok ue G /\
    mvp_args_capb_mt ue rest tg md mt (mvp_key_caps rest kn tg md k) k cmd = true).
Proof.
  intros hk hcm hlv.
  have hatl := mvp_bkey_atl (ft := ft) (hxf := hxf) rest kn tg md b k cmd hcpb (mvp_bshare_old_in (ft := ft) (hxf := hxf) rest kn tg md k hk) hcm.
  set ue := mvp_bkey_ue rest tg md _ _ k cmd in hatl.
  have [_ [hargs _]] := mvp_container_capb_atl_bsh_inv (ft := ft) (hxf := hxf) rest tg md _ _ _ _ _ _ hatl.
  rw (mvp_bshare_old_caps (ft := ft) (hxf := hxf) rest kn tg md k hk) born_mt_eq in hargs.
  exists ue. split; [|exact hargs].
  clear hargs hatl. rw /ue /mvp_bkey_ue. by case: mvp_container_capb_atl_bsh.
Qed.
End Gate.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.

Lemma born_kx_args univs retro (wfr : wf (mk_global_env univs rest retro))
  (hud : on_udecl univs md.(ind_universes)) (fkn : fresh_global kn rest)
  (onI : on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md)
  (hok : mvp_born_okb_bsh rest kn tg md b) k cmd :
  In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
  sigT (fun ue : option LevelSet.t => mvp_ue_ok ue (global_levels univs) /\
    mvp_args_capb_mt ue rest tg md mt (mvp_key_caps rest kn tg md k) k cmd = true).
Proof.
  intros hk hcm. apply (born_kx_args_lv hok _ k cmd hk hcm).
  exact (mvp_key_levels (pst := pst) (gcc := gcc) (mk_global_env univs rest retro) kn md wfr hud fkn onI k cmd hcm).
Qed.
End BornInst.
End ModelNestedBornInst.
