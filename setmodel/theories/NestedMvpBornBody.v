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
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpBodyCheck NestedMvpShare NestedMvpShareChecks NestedMvpBorn NestedMvpBornChecks NestedMvpBornKey
  NestedMvpBornCons NestedMvpBornAll NestedMvpBornArity NestedMvpLateG NestedMvpBornLeadX NestedMvpBornIdx NestedMvpTyping NestedSupportedTarget ModelNestedBlockRealization NestedMvpCapT.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornBody.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

(** The capture closure of the old keys, from the born capture check. *)
Lemma mvp_bshare_hccl D kn target md :
  mvp_copy_capb_bsh D kn target md (mvp_bshare D kn target md) -> mvp_caps_closedb D kn target md = true.
Proof.
  rewrite /mvp_copy_capb_bsh. move/andP => [_ h]. move: h.
  rewrite /mvp_bshare /mvp_bshare_of. cbn [bsh_sh]. rewrite mvp_share_ik mvp_caps_closedb_k_eq. done.
Qed.

Lemma mvp_bshare_old_in D kn target md k : In k (mvp_keys D kn target md) ->
  In k (mvp_bkeys (mvp_bshare D kn target md).(bsh_T)).
Proof.
  intros hk. have [E e] := mvp_bshare_pre D kn target md. cbv zeta in e. rewrite e.
  apply in_or_app. left. rewrite /mvp_bshare /mvp_bshare_of. cbn [bsh_sh]. by rewrite mvp_share_keys.
Qed.

Lemma mvp_bshare_old_caps D kn target md k : In k (mvp_keys D kn target md) ->
  mvp_bcaps (mvp_bshare D kn target md).(bsh_T) k = mvp_key_caps D kn target md k.
Proof. intros hk. rewrite mvp_bshare_T. exact (mvp_keys_born_caps D kn target md k hk). Qed.

(** ** Universe smallness of a copy constructor at any captures [kc]

    Generalisations of [mvp_copy_universes_smaller(_id)] ([NestedMvpBodyCheck])
    from the old copy constructor at [mvp_key_caps] to any constructor whose
    field sorts are [mvp_copy_sorts_sh] at [kc] (any field function [f], so
    the born copies [mvp_copy_constructor_b] included). *)
Lemma mvp_copy_sorts_sh_t_nth cso target C cmd k kc q L i d : nth_error (mvp_copy_sorts_sh_t cso target C cmd k kc q L) i = Some d ->
  { d0 : context_decl | nth_error L i = Some d0 /\ d = mvp_set_sort (mvp_copy_sort_sh_t cso target C cmd k kc (q + i) d0) d0 }.
Proof.
  induction L as [|d0 L IH] in q, i |- *; [destruct i; discriminate|]. destruct i as [|i]; cbn.
  - intros [= <-]. exists d0. now rewrite Nat.add_0_r.
  - intros h. destruct (IH _ _ h) as [d1 [h1 ->]]. exists d1. split; [exact h1|]. now rewrite -Nat.add_succ_comm.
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
  rewrite nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split.
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
    apply In_nth_error in hd as [i hi].
    destruct (mvp_copy_sorts_sh_t_nth _ _ _ _ _ _ _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
    rewrite mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
    destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
    have hin1 := nth_error_In _ _ hd1.
    rewrite /mvp_copy_sort_sh_t. cbn [decl_type decl_sort].
    destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
    + rewrite /mvp_cap_sort_t eo. apply mvp_arg_smaller_lift_rec. exact (hsrc _ hin1).
    + rewrite /mvp_cap_sort_t !eo.
      apply nth_error_split in hd1 as (Ξ1 & Ξ2 & eA & el). subst i.
      destruct (mvp_copy_orderb_pi D _ cmd hro bc c hb hc Ξ1 d1 Ξ2 na s1 s2 X b' idx eA hcl) as (_ & cb & _ & _ & hsp).
      apply mvp_arg_smaller_lift_pi. rewrite -PCUICUnivSubst.product_subst_instance hsp. exact (hsrc _ hin1).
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
  rewrite nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split; [|exact hcaps].
  apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
  apply In_nth_error in hd as [i hi].
  destruct (mvp_copy_sorts_sh_t_nth _ _ _ _ _ _ _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
  rewrite mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
  destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
  have hin1 := nth_error_In _ _ hd1.
  rewrite /mvp_copy_sort_sh_t. cbn [decl_type decl_sort].
  destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
  - rewrite /mvp_cap_sort_t eo. exact (hsrc _ hin1).
  - rewrite eo. exact (hsrc _ hin1).
  - destruct (mvp_beta_src_b target mvp_ssw _) as [b|] eqn:esrc; [|exact (hsrc _ hin1)].
    exact (mvp_arg_smaller_leq _ _ _ _ (hupk i d1 b hd1 esrc) (hsrc _ hin1)).
Qed.

(** The instances at the syntactic test [mvp_cap_sort_okb] (run 124: the
    proofs above are generic in the capture-sort test [cso]). *)
Lemma mvp_copy_sorts_sh_nth target C cmd k kc q L i d : nth_error (mvp_copy_sorts_sh target C cmd k kc q L) i = Some d ->
  { d0 : context_decl | nth_error L i = Some d0 /\ d = mvp_set_sort (mvp_copy_sort_sh target C cmd k kc (q + i) d0) d0 }.
Proof. rewrite -mvp_copy_sorts_sh_t_syn. exact (mvp_copy_sorts_sh_t_nth mvp_cap_sort_okb target C cmd k kc q L i d). Qed.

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
Proof. intros. rewrite -mvp_copy_sorts_sh_t_syn. eapply (@mvp_copy_universes_smaller_sh_t _ mvp_cap_sort_okb); eassumption. Qed.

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
Proof. intros. rewrite -mvp_copy_sorts_sh_t_syn. eapply (@mvp_copy_universes_smaller_id_sh_t _ mvp_cap_sort_okb); eassumption. Qed.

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
  rewrite (mvp_bshare_old_caps D kn target md k hk) in hargs.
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
Context {hpxs : mvp_px_sound hxf}.

Lemma mvp_born_copies_valid :
  All (fun bv => All (fun c => nested_constructor_valid kn target mt o (nested_binders_context (mvp_params md)) c.2)
    bv.(nbv_constructors)) cps.
Proof.
  have hv := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (mvp_born_okb_bsh_inv D kn target md b hok)))))).
  move: hv. rewrite /mvp_copies_validb_bsh => /andP [_ hc].
  move: hc. rewrite (mvp_bshare_mt_T Σ0 kn target md) /b /mvp_bshare /mvp_bshare_of. cbn [bsh_mt bsh_cps bsh_sh].
  rewrite (mvp_share_origs D kn target md). fold D. intros hc.
  apply All_of_In. intros bv hbv. apply All_of_In. intros c hc'.
  apply nested_constructor_validb_spec. rewrite mvp_params_context_length.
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
  { rewrite /mt /cps /ik /keys /T /univs -mvp_bshare_mt_T. exact hargs0. }
  have hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args).
  { intros bc' c' hbc hc'. move: (proj1 hico). rewrite /mvp_icontainer => /andP [_ /forallb_forall /(_ bc' hbc)].
    move=> /andP [_ /forallb_forall hcs]. exact (hcs c' hc'). }
  have hue := mvp_bkey_hue (orc := orc) (ft := ft) (hxf := hxf) (pst := pst) (gcc := gcc) Σ0 kn target md wfΣ0 hud fkn onI T b.(bsh_mt) k cmd hcm.
  have hnp : Sort.is_propositional bc.(ind_sort) = false.
  { move: (proj1 hico). rewrite /mvp_icontainer => /andP [_ /forallb_forall /(_ bc hbI)] /andP [hp _].
    move: hp. by destruct Sort.is_propositional. }
  have hnd : forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) bc.(ind_ctors).
  { apply forallb_forall. intros c hc. have h := hassum bc c hbI hc. apply forallb_forall. intros d hd.
    exact (proj1 (forallb_forall _ _) h d (proj2 (in_rev _ _) hd)). }
  have ob := Alli_nth_error _ _ _ _ _ _ (onInductives (copy_onI (pst := pst) (gcc := gcc) Σ0 wfΣ0 k cmd hcm)) hb.
  have har := mvp_born_copy_arity_check (pst := pst) (gcc := gcc) Σ0 kn target md (hup := hup) wfp acc hud fkn onI hpa hsrc hok
    k cmd b0 bc hk hcm hb.
  have hcps : nth_error cps (mvp_base_in D (mvp_bkeys T) k + b0) = Some (mvp_copy_body_b D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
  { exact (mvp_copies_T_nth D target md ik keys T k cmd b0 bc hk hcm hb). }
  set r := #|md.(ind_bodies)| + _.
  have hr : nth_error (mvp_originals D kn target md ++ cps) r = Some (mvp_copy_body_b D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
  { rewrite nth_error_app_ge; [rewrite mvp_originals_length; lia|].
    rewrite mvp_originals_length /r. replace (_ + _ - _) with (mvp_base_in D (mvp_bkeys T) k + b0) by lia. exact hcps. }
  apply (nested_mvp_body_check_of Σ kn target univs (mvp_params md) _ _ r _ hr).
  - exact (fst har).
  - exact (All_nth_error _ _ _ _ _ mvp_born_copies_valid hcps).
  - exact (All_nth_error _ _ _ _ _ (mvp_born_parameters D kn target md ik keys T) hr).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rewrite nth_error_map in hj.
    destruct (nth_error bc.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (mvp_bshare_ctor_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) Σ0 kn target md wfΣ0 hud fkn ftg onI hblk hpa hidx
      (mvp_bshare_cps0 D kn target md) (mvp_bshare_cpsa D kn target md) hsrc wfΣt hok k cmd b0 bc j c' hk hcm hb hc).
  - cbn [mvp_copy_body_b nbv_constructors nbv_sort nbv_elimination].
    have wk : wf_ext_wk (positivity_criterion := pcuic_positivity_criterion) (Σ0, cmd.(ind_universes)).
    { split; [exact wfp|]. exact (weaken_lookup_on_global_env' _ _ _ wfp (declared_minductive_to_gen (wfΣ := wfp) (copy_declared Σ0 k cmd hcm))). }
    have hnp' : Sort.is_propositional bc.(ind_sort)@[k.1.2] = false by (move: hnp; destruct (ind_sort bc)).
    have hupk : forall c, In c bc.(ind_ctors) -> forall i d bs, nth_error (List.rev c.(cstr_args)) i = Some d ->
      mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) = Some bs ->
      leq_sort (PCUICLookup.global_ext_constraints Σ) bs d.(decl_sort)@[k.1.2].
    { intros c hc i d bs hn hs.
      destruct (mvp_s2b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type)))) eqn:es2.
      { rewrite (mvp_beta_src_b_s2 target mvp_ssw _ es2) in hs.
        exact (mvp_up_chain_leq _ (mvp_up_sound_ext Σ hup) _ _
          (mvp_s2_key_okb_up D target mvp_ssw k cmd hs2k bc c i d bs hbI hc hn es2 hs)). }
      rewrite (mvp_beta_src_b_nos2 target mvp_ssw _ es2) in hs.
      exact (mvp_up_chain_leq _ (mvp_up_sound_ext Σ hup) _ _
        (mvp_beta_key_okb_wyl_up _ _ _ _ _ _ _ _ _ _ _ _ hbk bc c i d bs hbI hc hn hs)). }
    have hinst := mvp_check_ind_sorts_inst (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := gcc)) Σ0 _ _ k.1.2 _ _ [] _ _ Finite _ wk hcons hnp (ind_sorts ob).
    have [l' el'] : { l' | bc.(ind_sort)@[k.1.2] = sType l' }.
    { move: hnp. destruct (ind_sort bc) as [| |l0]; try discriminate. intros _. now eexists. }
    destruct (mvp_cap_sorts_okb (mvp_bcaps T k) k.1.2 cmd) eqn:eo.
    + rewrite (mvp_cap_sort_id _ _ _ _ eo).
      have hcsorts : Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a bc.(ind_sort)@[k.1.2])
        (List.rev (map nb_sort (mvp_bcaps T k))).
      { apply Forall_forall. intros a ha. apply in_rev, in_map_iff in ha. destruct ha as [nb [<- hnb]].
        apply (mvp_cap_sort_okb_smaller _ _ _ hnp').
        exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) eo bc hbI) nb hnb). }
      rewrite el' in hinst, hcsorts |- *.
      apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ (sType l') (sType l') eq_refl eq_refl hinst).
      rewrite map_map. apply Forall_map. apply Forall_forall. intros c hc. cbn [snd mvp_copy_constructor_b].
      apply (mvp_copy_universes_smaller_id_sh _ target k.1.1 cmd k (mvp_bcaps T k) c _ _ _ eo (hupk c hc)); [|exact hcsorts].
      destruct hinst as [_ [hs]]. cbn in hs. rewrite (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hs.
      exact (proj1 (Forall_forall _ _) hs _
        (in_map (map (subst_instance k.1.2)) _ _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc))).
    + rewrite /mvp_cap_sort eo. rewrite el' in hinst |- *.
      have hp' : Sort.is_propositional (mvp_sort_lift (mvp_bcaps T k) (sType l')) = false
        by rewrite mvp_sort_lift_univ.
      apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ (sType l') _ eq_refl hp' hinst).
      rewrite map_map. apply Forall_map. apply Forall_forall. intros c hc. cbn [snd mvp_copy_constructor_b].
      apply (mvp_copy_universes_smaller_sh _ D target k.1.1 cmd k (mvp_bcaps T k) bc c l' _ _ hro hbI hc eo (hupk c hc)).
      destruct hinst as [_ [hs]]. cbn in hs. rewrite (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hs.
      exact (proj1 (Forall_forall _ _) hs _
        (in_map (map (subst_instance k.1.2)) _ _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc))).
  - exact (snd har).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rewrite nth_error_map in hj.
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
  move: hc. rewrite /mvp_origs_validb_bsh (mvp_bshare_mt_T Σ0 kn target md) /b /mvp_bshare /mvp_bshare_of. cbn [bsh_mt bsh_cps bsh_sh].
  rewrite (mvp_share_origs D kn target md). fold D. intros hc.
  apply All_of_In. intros bv hbv. apply All_of_In. intros c hc'.
  apply nested_constructor_validb_spec. rewrite mvp_params_context_length.
  move: hc => /forallb_forall /(_ bv hbv) /forallb_forall /(_ c hc'). exact.
Qed.


(** The parameters of the born block are valid (as [mvp_params_valid],
    without its old-gate section hypotheses). *)
Lemma mvp_born_params_valid : nested_binders_valid kn target [] (mvp_params md).
Proof.
  apply nested_binders_valid_of. intros n bd hn. cbn.
  rewrite /mvp_params -map_rev nth_error_map in hn.
  destruct (nth_error (List.rev md.(ind_params)) n) as [d|] eqn:hd; [|discriminate]. injection hn as <-. cbn.
  have hcl := closed_ctx_rev_nth _ _ _ (mvp_params_closed Σ0 kn md wfΣ0 onI) hd.
  have hin : In d md.(ind_params) by (apply In_rev; exact (nth_error_In _ _ hd)).
  have hfix : nested_map_names (mvp_swap kn target) d.(decl_type) = d.(decl_type).
  { have e := mvp_params_fixed Σ0 kn target md wfΣ0 fkn ftg onI.
    clear -e hin. induction (ind_params md) as [|d' Γ IH]; [destruct hin|].
    cbn in e. injection e as e1 e2. destruct hin as [<-|hin]; [|exact (IH hin e2)].
    destruct d' as [na bo ty srt]; cbn in *. now injection e1. }
  move: hcl. rewrite /test_decl. destruct d as [na [bo|] ty srt]; cbn in *.
  - exfalso. move: (proj1 (forallb_forall _ _) hpa _ hin). discriminate.
  - move=> hcl. rewrite hcl /=. apply/andP; split.
    + apply (no_ind_occ_of_fixed (mvp_swap kn target)); [exact hfix|]. rewrite /mvp_swap eqb_refl. now intros ->.
    + apply (no_ind_occ_of_fixed (mvp_swap kn target)); [exact hfix|]. rewrite /mvp_swap.
      destruct (eqb_spec target kn) as [->|]; [congruence|]. rewrite eqb_refl. exact ne.
Qed.

(** The recursive-argument shape of the born block ([nested_mvp_itargetb]):
    the originals as in [mvp_compile_itargetb], the copies from the born
    capture check. *)
Lemma mvp_born_itargetb {w : bool} (hfo : mvp_fields_okb D kn target md) (hdeps : mvp_deps_gokb w D kn target md) :
  nested_mvp_itargetb target univs (mvp_params md) (mvp_originals D kn target md) cps.
Proof.
  rewrite /nested_mvp_itargetb forallb_app. apply/andP; split.
  - rewrite /mvp_originals forallb_map. apply forallb_forall. intros bo hb.
    move: (hsrc) => /forallb_forall /(_ bo hb) /andP [hsort hcs].
    rewrite /nested_mvp_orig_bodyb /mvp_original_body /=. rewrite hsort /= forallb_map.
    apply forallb_forall. intros c hc.
    move: hdeps => /forallb_forall /(_ bo hb) /forallb_forall /(_ c hc) hd.
    rewrite /nested_mvp_orig_constructorb /mvp_original_constructor /=. apply/andP; split.
    + exact (mvp_fields_assumption_ctx _ _ _ _ _ _ _).
    + rewrite (mvp_fields_rec_args_types _ _ _ _ _ _ (List.rev (cstr_args c)));
        [exact (mvp_orig_sorts_types _ _ _ _ _ _ _)|].
      apply (mvp_original_fields_rec_args _ _ _ _ _ _ _ _ [] [] hd); [|intros ? []|intros ? []].
      intros d hd'. apply In_rev in hd'.
      move: hfo => /forallb_forall /(_ bo hb) /forallb_forall /(_ c hc) /forallb_forall /(_ d hd') /andP [h _]. exact h.
  - move: hcpb. rewrite /mvp_copy_capb_bsh => /andP [/andP [_ hr] _].
    move: hr. rewrite /b /mvp_bshare /mvp_bshare_of. cbn [bsh_cps bsh_sh]. rewrite (mvp_share_origs D kn target md). exact.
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
  { rewrite /mvp_originals nth_error_map hb. reflexivity. }
  have hr : nth_error (mvp_originals D kn target md ++ cps) i = Some (mvp_original_body D kn target md bo).
  { rewrite nth_error_app_lt; [rewrite mvp_originals_length; now apply nth_error_Some_length in hb|]. exact hor. }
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
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rewrite nth_error_map in hj.
    destruct (nth_error bo.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (mvp_born_original_ncc_typed hord hsorts hcaps hdeps i bo j c' hb hc).
  - cbn [mvp_original_body nbv_constructors nbv_sort nbv_elimination].
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ _ _ hnp hnp (ind_sorts ob)).
    have hsm : Forall (Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a bo.(ind_sort)))
      (ind_cunivs ob).
    { destruct (ind_sorts ob) as [_ [hs]]. move: hs hnp. destruct (ind_sort bo); try discriminate. intros hs _. exact hs. }
    rewrite (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hsm.
    move: hsm hnp. destruct (ind_sort bo) as [| |l]; try discriminate. intros hsm _.
    rewrite map_map. apply Forall_map. apply Forall_forall. intros c hc.
    apply (mvp_original_universes_smaller _ D kn target md bo c l hcaps (nth_error_In _ _ hb) hc).
    exact (proj1 (Forall_forall _ _) hsm _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc)).
  - exact (snd har).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rewrite nth_error_map in hj.
    destruct (nth_error bo.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    have hpl : #|mvp_params md| = #|md.(ind_params)| by rewrite /mvp_params List.length_rev length_map.
    rewrite (mvp_original_body_indices Σ0 kn target md wfΣ0 fkn onI (mvp_indexed_capb_asmb _ _ _ _ hidx) i bo hb) (mvp_params_context md hpa) hpl.
    exact (mvp_born_original_ncc_indices hord hsorts hcaps hdeps i bo j c' hb hc).
Qed.

(** All bodies of the born block pass [nested_body_check]. *)
Theorem mvp_born_bodies_check : Alli (nested_body_check Σ kn target mt o (mvp_params md)) 0
  (mvp_originals D kn target md ++ cps).
Proof.
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  have hcl := proj1 (mvp_born_okb_bsh_inv D kn target md b hok).
  destruct (lt_dec r o) as [lt|ge].
  - rewrite nth_error_app_lt // in hr. rewrite /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bo|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (mvp_born_original_body_check r bo hb).
  - rewrite nth_error_app_ge in hr; [lia|].
    destruct (mvp_copies_T_in_inv D target md ik keys T _ _ (mvp_born_nodup D target md T hcl) hr)
      as (k & cmd & b0 & bc & [hin hc hb er ev]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0).
    { rewrite -er. move: ge. rewrite /o mvp_originals_length. lia. }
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
