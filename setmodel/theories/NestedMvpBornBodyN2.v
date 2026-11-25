(** * Run 125 (L2a, rest): universe smallness of a copy constructor whose
    field sorts are given by the parametric sort function
    [mvp_copy_sort_sh_ft cso fxs] ([NestedMvpFixT]), for any sorts function
    [csf] with the expected [nth_error] behaviour; the instance at the
    emitted block ([mvp_copy_sorts_sh_n2]).  The fixed arm is a hypothesis:
    the fixed-field sort [fxs X s] is below [s]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICUnivSubstitutionConv PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpBodyCheck NestedMvpShare NestedMvpShareChecks NestedMvpBorn NestedMvpBornChecks NestedMvpBornKey
  NestedMvpBornCons NestedMvpBornAll NestedMvpBornArity NestedMvpLateG NestedMvpBornLeadX NestedMvpBornIdx NestedMvpTyping NestedSupportedTarget ModelNestedBlockRealization NestedMvpCapT NestedMvpFixT NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpBornN2Bridge NestedMvpBornBody.
From Stdlib Require Import ssreflect ssrbool.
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
  rewrite nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split.
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
    apply In_nth_error in hd as [i hi].
    destruct (hnth _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
    rewrite mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
    destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
    have hin1 := nth_error_In _ _ hd1.
    rewrite /mvp_copy_sort_sh_ft. cbn [decl_type decl_sort].
    destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
    + rewrite /mvp_cap_sort_t eo. apply mvp_arg_smaller_lift_rec. exact (hsrc _ hin1).
    + rewrite /mvp_cap_sort_t !eo.
      apply nth_error_split in hd1 as (Ξ1 & Ξ2 & eA & el). subst i.
      destruct (mvp_copy_orderb_pi D _ cmd hro bc c hb hc Ξ1 d1 Ξ2 na s1 s2 X b' idx eA hcl) as (_ & cb & _ & _ & hsp).
      apply mvp_arg_smaller_lift_pi. rewrite -PCUICUnivSubst.product_subst_instance hsp. exact (hsrc _ hin1).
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
  rewrite nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split; [|exact hcaps].
  apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
  apply In_nth_error in hd as [i hi].
  destruct (hnth _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
  rewrite mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
  destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
  have hin1 := nth_error_In _ _ hd1.
  rewrite /mvp_copy_sort_sh_ft. cbn [decl_type decl_sort].
  destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
  - rewrite /mvp_cap_sort_t eo. exact (hsrc _ hin1).
  - rewrite eo. exact (hsrc _ hin1).
  - exact (mvp_arg_smaller_leq _ _ _ _ (hupk i d1 hd1) (hsrc _ hin1)).
Qed.

End BodyN2.

Lemma mvp_copy_sorts_sh_n2_nth {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf} sb Σ target C cmd k kc q L i d :
  nth_error (mvp_copy_sorts_sh_n2 sb Σ target C cmd k kc q L) i = Some d ->
  { d0 : context_decl | nth_error L i = Some d0 /\ d = mvp_set_sort (mvp_copy_sort_sh_ft mvp_cap_sort_okb_u (mvp_src_sw_b2 Σ target sb) C cmd k kc (q + i) d0) d0 }.
Proof.
  induction L as [|d0 L IH] in q, i |- *; [rewrite mvp_copy_sorts_sh_n2_nil; destruct i; discriminate|].
  rewrite mvp_copy_sorts_sh_n2_cons. destruct i as [|i]; cbn.
  - intros [= <-]. exists d0. now rewrite Nat.add_0_r.
  - intros h. destruct (IH _ _ h) as [d1 [h1 ->]]. exists d1. split; [exact h1|]. now rewrite -Nat.add_succ_comm.
Qed.
