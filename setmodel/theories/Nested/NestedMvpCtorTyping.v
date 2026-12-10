(* Distributed under the terms of the MIT license. *)
(** * Typing of the compiled original constructors (route (b), step (b2))

    [ncc_typed] for the original constructors of [mvp_compile]: the
    parameter variables instantiate a closed assumption telescope
    ([ctx_inst_rels], [ctx_inst_params]); leading fields are transported
    from the source [on_cargs]; trailing occurrence fields and the result
    are typed by [type_Ind]. *)
(* Distributed under the terms of the MIT license. *)
(** * Transport of [ctx_inst] over assumption telescopes (milestone G5, phase 4b)

    [ctx_inst_transport]: a map [F] on terms indexed by the de Bruijn depth
    inside the telescope, which sends derivations to derivations (at depth 0)
    and commutes with the single substitutions [subst_telescope] performs,
    transports a [ctx_inst] over an assumption telescope.  Used to move the
    index instances checked in the container ([mvp_inst_check_sound]) to the
    compiled target (universe instance, parameter substitution, renaming,
    weakening).  [ctx_inst_join] glues a parameter part and an index part. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCtxInst PCUICContextSubst.
Set Default Goal Selector "!".

(** [Δ'] is [Δ] mapped by [F] at the telescope depth, both made of assumptions. *)
Definition tele_mapped (F : nat -> term -> term) (Δ Δ' : context) : Prop :=
  #|Δ| = #|Δ'| /\ forall i d d', nth_error Δ i = Some d -> nth_error Δ' i = Some d' ->
    d.(decl_body) = None /\ d'.(decl_body) = None /\ d'.(decl_type) = F i d.(decl_type).

Lemma tele_mapped_subst F t Δ Δ' :
  (forall n T, F n (subst [t] n T) = subst [F 0 t] n (F (S n) T)) ->
  tele_mapped (fun i => F (S i)) Δ Δ' ->
  tele_mapped F (subst_telescope [t] 0 Δ) (subst_telescope [F 0 t] 0 Δ').
Proof.
  intros hc [hl h]. split; [by rw !subst_telescope_length|].
  intros i d d' hd hd'. rw /subst_telescope !nth_error_mapi in hd hd'.
  destruct (nth_error Δ i) as [e|] eqn:he; [|discriminate].
  destruct (nth_error Δ' i) as [e'|] eqn:he'; [|discriminate].
  injection hd as <-. injection hd' as <-. destruct (h i e e' he he') as (b & b' & ty).
  cbn. rw b b' ty Nat.add_0_r hc. now split.
Qed.

Theorem ctx_inst_transport (P Q : context -> term -> term -> Type) Γ Γ' (F : nat -> term -> term)
  (hty : forall t T, P Γ t T -> Q Γ' (F 0 t) (F 0 T))
  (hc : forall t n T, F n (subst [t] n T) = subst [F 0 t] n (F (S n) T)) :
  forall ts Δ Δ', tele_mapped F Δ Δ' -> ctx_inst P Γ ts Δ -> ctx_inst Q Γ' (map (F 0) ts) Δ'.
Proof.
  intros ts Δ Δ' hm ci. induction ci in F, hty, hc, Δ', hm |- *.
  - destruct Δ'; [constructor|]. destruct hm as [hl _]. discriminate.
  - destruct Δ' as [|d' Δ']; [destruct hm as [hl _]; discriminate|].
    destruct (proj2 hm 0 _ d' eq_refl eq_refl) as (_ & hb' & ety). cbn in ety.
    destruct d' as [na' [b'|] T' s']; cbn in hb', ety; [discriminate|]. subst T'.
    cbn. econstructor 2; [apply hty; eassumption|].
    apply (IHci F hty hc). apply tele_mapped_subst; [exact (hc i)|].
    destruct hm as [hl h]. split; [cbn in hl; lia|].
    intros j e e' he he'. exact (h (S j) e e' he he').
  - destruct Δ' as [|d' Δ']; [destruct hm as [hl _]; discriminate|].
    destruct (proj2 hm 0 _ d' eq_refl eq_refl) as (hb & _). discriminate.
Qed.

(** Same telescope shape for a plain [map_decl]. *)
Lemma tele_mapped_mapi (F : nat -> term -> term) Δ :
  (forall d, In d Δ -> d.(decl_body) = None) ->
  tele_mapped F Δ (mapi (fun i d => map_decl (F i) d) Δ).
Proof.
  intros ha. split; [by rw mapi_length|]. intros i d d' hd hd'.
  rw nth_error_mapi hd in hd'. injection hd' as <-.
  have hb := ha d (nth_error_In _ _ hd). cbn. rw hb. now split.
Qed.

(** ** Gluing a parameter part and an index part *)

Lemma context_assumptions_all (Δ : context) : (forall d, In d Δ -> d.(decl_body) = None) -> context_assumptions Δ = #|Δ|.
Proof.
  induction Δ as [|[na [b|] T s] Δ IH]; cbn; intros ha; [reflexivity| |].
  - discriminate (ha _ (or_introl eq_refl)).
  - f_equal. apply IH. intros d hd. exact (ha d (or_intror hd)).
Qed.

Lemma subst_telescope_assumptions s k (Δ : context) : (forall d, In d Δ -> d.(decl_body) = None) ->
  forall d, In d (subst_telescope s k Δ) -> d.(decl_body) = None.
Proof.
  intros ha d hd. rw /subst_telescope in hd.
  apply In_nth_error in hd as [j hj]. rw nth_error_mapi in hj.
  destruct (nth_error Δ j) as [e|] eqn:he; [|discriminate]. injection hj as <-.
  cbn. rw (ha e (nth_error_In _ _ he)). reflexivity.
Qed.

Lemma ctx_inst_join {cf : checker_flags} P Γ ts ts' Δ Δ' :
  ctx_inst P Γ ts Δ -> ctx_inst P Γ ts' (subst_telescope (List.rev ts) 0 Δ') ->
  (forall d, In d Δ -> d.(decl_body) = None) ->
  ctx_inst P Γ (ts ++ ts') (Δ ++ Δ').
Proof.
  intros ci. induction ci in ts', Δ' |- *; cbn; intros ci' ha.
  - by rw subst_telescope_empty in ci'.
  - constructor; [assumption|]. rw subst_telescope_app. apply IHci.
    + have ha' := subst_telescope_assumptions [i] 0 Δ (fun d hd => ha d (or_intror hd)).
      have hl : #|inst| = #|Δ|.
      { rw (ctx_inst_length ci) (context_assumptions_all _ ha') subst_telescope_length. reflexivity. }
      rw subst_app_telescope List.length_rev !Nat.add_0_r in ci'. rw ?subst_telescope_length ?Nat.add_0_r -hl. exact ci'.
    + exact (subst_telescope_assumptions [i] 0 Δ (fun d hd => ha d (or_intror hd))).
  - discriminate (ha _ (or_introl eq_refl)).
Qed.

Lemma assumption_context_rev_In (Δ : context) : assumption_context Δ ->
  forall d, In d (List.rev Δ) -> d.(decl_body) = None.
Proof.
  intros ha d hd. apply In_rev in hd. induction ha as [|na s t Δ ha IH]; [destruct hd|].
  destruct hd as [<-|hd]; [reflexivity|exact (IH hd)].
Qed.

(* Distributed under the terms of the MIT license. *)
(** * Transport of [nested_constructor_typed] along convertible field targets
    (run 16, Decision 3)

    Two constructor views related by [ncv_rel] have the same shape, names,
    sorts and result; each field target of the right view is convertible
    to the one of the left view in any context where the left one is typed.
    Typing of the left view in [Γ] gives typing of the right view in any
    well formed [Γ'] convertible to [Γ]; the field telescopes are related by
    [nconv_ctx], hence convertible as contexts ([nconv_wf]).  This is how
    the copy-field certificate table of the compiler (a reduction replayed
    on the field target) is transported from the frozen run 15 compiler. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICPositivityDefault PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations NestedMutualChecking
  NestedMvpNorm NestedMvpNormPass NestedMvpCompile.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Set Default Goal Selector "!".

Section NctConv.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ) (target : kername) (u : Instance.t) (o : nat).

Definition nfv_conv (f f' : nested_field_view) : Type :=
  forall Γ s, Σ ;;; Γ |- nested_field_target target u o f : tSort s ->
    convSpec0 typing Σ Γ (nested_field_target target u o f) (nested_field_target target u o f') (tSort s).

Inductive ncv_rel : nested_constructor_view -> nested_constructor_view -> Type :=
| ncr_result args : ncv_rel (ncv_result args) (ncv_result args)
| ncr_argument na sA sB f f' r r' : nfv_conv f f' -> ncv_rel r r' ->
    ncv_rel (ncv_argument na sA sB f r) (ncv_argument na sA sB f' r').

Lemma nfv_conv_refl f : nfv_conv f f.
Proof. intros Γ s ht. exact (mvp_nc_refl Σ ht). Qed.

Lemma ncv_rel_refl v : ncv_rel v v.
Proof. induction v; constructor; [exact (nfv_conv_refl _)|assumption]. Qed.

Lemma ncv_rel_result v v' : ncv_rel v v' -> nested_constructor_result v' = nested_constructor_result v.
Proof. induction 1; cbn; [reflexivity|assumption]. Qed.

Lemma ncv_rel_universes v v' : ncv_rel v v' -> nested_constructor_universes v' = nested_constructor_universes v.
Proof. induction 1; cbn; [reflexivity|now f_equal]. Qed.

Lemma ncv_rel_fields_length v v' : ncv_rel v v' ->
  #|nested_constructor_fields target u o v'| = #|nested_constructor_fields target u o v|.
Proof. induction 1; cbn; [reflexivity|now f_equal]. Qed.

Lemma ncv_rel_prepend bs v v' : ncv_rel v v' ->
  ncv_rel (nested_parameters_prepend bs v) (nested_parameters_prepend bs v').
Proof. intros h. induction bs; cbn; [exact h|]. constructor; [exact (nfv_conv_refl _)|exact IHbs]. Qed.

Lemma ncv_rel_mvp_fields F F' (hF : forall q t, nfv_conv (F q t) (F' q t)) q T res :
  ncv_rel (mvp_fields F q T res) (mvp_fields F' q T res).
Proof. induction T in q |- *; cbn; constructor; [exact (hF _ _)|apply IHT]. Qed.

Theorem nct_conv ri s Γ v : nested_constructor_typed Σ target u o ri s Γ v ->
  forall v' Γ', ncv_rel v v' -> wf_local Σ Γ' -> PCUICContextConversionTyp.conv_ctx Σ Γ' Γ ->
  nested_constructor_typed Σ target u o ri s Γ' v'.
Proof.
  induction 1 as [Γ args ht|Γ na sA sB f r hl hr IH]; intros v' Γ' hrel hw hcc; inversion hrel; subst.
  - constructor. exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣ) hcc hw ht).
  - rename X into hf, X0 into hrr.
    pose proof (hT := unlift_TypUniv hl). cbn in hT.
    pose proof (hc := hf Γ sA hT).
    destruct (conv_typing wfΣ _ _ _ _ hc) as [_ hT'].
    pose proof (hl1 := conv_boundary_vass_sort (na' := na) (s' := sA) eq_refl ltac:(reflexivity) hl hT').
    have hl' : lift_typing typing Σ Γ' (j_vass_s na (nested_field_target target u o f') sA).
    { destruct hl1 as [_ [s0 [ht0 he]]]. split; [exact tt|]. exists s0. split; [|exact he].
      exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣ) hcc hw ht0). }
    constructor; [exact hl'|].
    apply IH; [exact hrr|exact (localenv_cons_abs hw hl')|].
    refine (All2_fold_cons _ hcc _).
    refine (all_decls_alpha_vass _ _ _); [reflexivity|reflexivity|].
    pose proof (hc' := PCUICContextConversionTyp.context_conversion_convSpec0 (wfΣ := wfΣ) hcc hw hc).
    destruct (conv_typing wfΣ _ _ _ _ hc') as [hA1 hA2].
    split; [exact (conv_Sym _ _ _ _ _ _ hc')|exact hA1].
Qed.

(** The (reversed) field telescopes of related views are [nconv_ctx]
    related. *)
Lemma ncv_rel_nconv_app Γ v v' : ncv_rel v v' -> forall Δ Δ', nconv_ctx Σ Γ Δ Δ' ->
  nconv_ctx Σ Γ (List.rev (nested_constructor_fields target u o v) ++ Δ)
    (List.rev (nested_constructor_fields target u o v') ++ Δ').
Proof.
  induction 1 as [args|na sA sB f f' r r' hf hr IH]; intros Δ Δ' hc; cbn; [exact hc|].
  rw -!app_assoc. apply IH. cbn. constructor; [exact hc|]. intros ht. exact (hf _ _ ht).
Qed.

Lemma ncv_rel_nconv Γ v v' : ncv_rel v v' ->
  nconv_ctx Σ Γ (List.rev (nested_constructor_fields target u o v)) (List.rev (nested_constructor_fields target u o v')).
Proof. intros h. have := ncv_rel_nconv_app Γ v v' h [] [] (nconv_nil _ _). by rw !app_nil_r. Qed.

End NctConv.

(** * Run 119 (D118-2, first half): the β alternatives at a reference block

    The β alternatives of a key read the sorts and the index telescopes of
    the copies in a compiled block.  [mvp_beta_alt_mt] and what it is built
    on (NestedMvpTarget.v, run 31) take that block [mt] as a value; the
    alternatives of the gate are the instances at [mvp_compile], by
    conversion ([mvp_beta_alt_mt_eq]).

    This file has the inversions of the alternatives at a block given as a
    value, as they are stated in NestedMvpTarget.v for [mvp_compile]:
    [mvp_beta_redlc_indb_mt_inv], [mvp_beta_lcupb_mt_inv],
    [mvp_beta_alt_mt_orb], [mvp_beta_alt_mt_up].  They are read by the
    typing of the constructors of a copy (NestedMvpCtorTyping.v), stated
    there at a reference block whose bodies agree with the generic block in
    sort and indices. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpInfer
  NestedMvpIContainer NestedMvpTarget.
Set Default Goal Selector "!".

Section BetaMt.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (ue : option LevelSet.t) (Σ : global_declarations) (target : kername) (md : mutual_inductive_body)
  (mt : mutual_inductive_body).

Lemma mvp_beta_redlc_indb_mt_inv caps loc o t s : mvp_beta_redlc_indb_mt ue target md mt caps loc o t s = true ->
  ∑ ind u pars, t = tInd ind u pars.
Proof.
  rw /mvp_beta_redlc_indb_mt. intros h. destruct t; cbv beta iota in h; try discriminate.
  do 3 eexists; reflexivity.
Qed.

Lemma mvp_beta_lcupb_mt_inv caps q X s : mvp_beta_lcupb_mt ue Σ target md mt caps q X s = true ->
  ∑ b, mvp_beta_src target X = Some b /\ mvp_up_chain b s /\
       mvp_beta_redlcb_mt ue Σ target md mt caps q X b = true.
Proof.
  rw /mvp_beta_lcupb_mt. destruct mvp_cx; [|discriminate].
  destruct (mvp_beta_src target X) as [b|]; [|discriminate].
  destruct (mvp_lam_body _ _) as [bdy|]; [|discriminate].
  destruct (mvp_upc ue bdy s) as [[b' x]|] eqn:hu; [|discriminate].
  destruct (b' == b) eqn:e; [|discriminate]. apply eqb_eq in e. intros h. subst b'. exists b.
  repeat split; [eapply mvp_upc_chain; exact hu|exact h].
Qed.

Lemma mvp_beta_alt_mt_orb caps k cmd q X s : mvp_beta_alt_mt ue Σ target md mt caps k cmd q X s =
  mvp_beta_alt_r26_mt ue Σ target md mt caps k cmd q X s || mvp_beta_lccopyb_mt ue Σ target md mt caps q X s ||
  (mvp_gx && mvp_beta_lcupb_mt ue Σ target md mt caps q X s).
Proof.
  rw /mvp_beta_alt_mt.
  by case: (mvp_beta_alt_r26_mt _ _ _ _ _ _ _ _ _ _ _); case: (mvp_beta_lccopyb_mt _ _ _ _ _ _ _ _ _); case: mvp_gx.
Qed.

(** The lifts of a lifted β-field accepted by an alternative read at [mt]
    form a chain of accepted lifts ([mvp_beta_alt_up]): the alternative of
    run 9 does not read the block, the others either refuse a lifted field
    or carry the chain. *)
Lemma mvp_beta_alt_mt_up caps k cmd q X s b :
  mvp_beta_alt_mt ue Σ target md mt caps k cmd q X s = true -> mvp_beta_src target X = Some b -> mvp_up_chain b s.
Proof.
  rw mvp_beta_alt_mt_orb. move=> /orP [/orP [h|h]|/andP [_ h]];
    [|intros hs; move: h; rw /mvp_beta_lccopyb_mt hs andb_false_r; discriminate
     |intros hs; destruct (mvp_beta_lcupb_mt_inv _ _ _ _ h) as (b' & hb & hc & _); rw hb in hs; injection hs as <-; exact hc].
  move: h. rw /mvp_beta_alt_r26_mt. move=> /orP [h|h]; [|intros hs; move: h; rw /mvp_beta_ccopyb_mt hs; discriminate].
  move: h. rw /mvp_beta_alt_r10_mt. move=> /orP [h|h]; [|intros hs; move: h; rw /mvp_beta_copyb_mt hs; discriminate].
  intros hs. exact (mvp_beta_alt_up ue Σ target md target caps k cmd q X s b (mvp_beta_alt_of_r9 ue Σ target md target caps k cmd q X s h) hs).
Qed.

End BetaMt.

(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICReflect.
Require MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require Stdlib.ssr.ssreflect.
Require Stdlib.ssr.ssrbool.
(** * Run 124 (D123-1 (c), L2a): the lifted-sort functions over an abstract
    capture-sort test

    The typing chain of the copies (Section Copy of [NestedMvpCtorTyping.v]
    and above) was stated at the syntactic capture test [mvp_cap_sort_okb]
    ([mvp_cap_sort], [mvp_cap_sorts_okb], [mvp_copy_sort_sh],
    [mvp_copy_sorts_sh]).  The emitted block uses the oracle test
    [mvp_cap_sort_okb_u] ([NestedMvpBornIxW.v]).  This file gives the same
    functions over an arbitrary per-binder test [cso]:

    - [mvp_cap_sorts_okb_t cso], [mvp_cap_sort_t cso], [mvp_copy_sort_sh_t cso],
      [mvp_copy_sorts_sh_t cso];
    - the old functions are the instances at [mvp_cap_sort_okb]: by
      conversion for the non-recursive ones ([_syn], [reflexivity]), by
      induction for the list ([mvp_copy_sorts_sh_t_syn]).

    The gate-evaluated definitions of [NestedMvpCompile.v] and
    [NestedMvpShare.v] are untouched.  No property of [cso] is assumed here:
    the soundness of the test is a hypothesis of the consumers that need it. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import NestedMvpIContainer NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Section CapT.
Context (cso : sort -> nested_binder -> bool).

Definition mvp_cap_sorts_okb_t (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (cso bc.(ind_sort)@[ui]) caps) cmd.(ind_bodies).

Definition mvp_cap_sort_t (caps : list nested_binder) (ui : Instance.t) (cmd : mutual_inductive_body) (s : sort) : sort :=
  if mvp_cap_sorts_okb_t caps ui cmd then s else mvp_sort_lift caps s.

Lemma mvp_cap_sort_t_id caps ui cmd s : mvp_cap_sorts_okb_t caps ui cmd = true -> mvp_cap_sort_t caps ui cmd s = s.
Proof. rw /mvp_cap_sort_t. now intros ->. Qed.

Lemma mvp_cap_sort_t_lift caps ui cmd s : mvp_cap_sorts_okb_t caps ui cmd = false ->
  mvp_cap_sort_t caps ui cmd s = mvp_sort_lift caps s.
Proof. rw /mvp_cap_sort_t. now intros ->. Qed.

Lemma mvp_cap_sorts_okb_t_nil ui cmd : mvp_cap_sorts_okb_t [] ui cmd = true.
Proof. rw /mvp_cap_sorts_okb_t. induction (ind_bodies cmd); cbn; auto. Qed.

Context {hxf : mvp_hxf} (target : kername).

Definition mvp_copy_sort_sh_t (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_cap_sort_t kc k.1.2 cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb_t kc k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_cap_sort_t kc k.1.2 cmd (subst_instance k.1.2 s2))
  | mk_fixed =>
    match mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) with
    | Some b => b
    | None => d.(decl_sort)
    end
  end.

Fixpoint mvp_copy_sorts_sh_t (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort_sh_t C cmd k kc q d) d :: mvp_copy_sorts_sh_t C cmd k kc (S q) T
  end.

Lemma mvp_copy_sorts_sh_t_length C cmd k kc q T : #|mvp_copy_sorts_sh_t C cmd k kc q T| = #|T|.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH. Qed.

End CapT.

(** ** The old functions are the instances at the syntactic test *)
Lemma mvp_cap_sorts_okb_t_syn caps ui cmd :
  mvp_cap_sorts_okb_t mvp_cap_sort_okb caps ui cmd = mvp_cap_sorts_okb caps ui cmd.
Proof. reflexivity. Qed.

Lemma mvp_cap_sort_t_syn caps ui cmd s : mvp_cap_sort_t mvp_cap_sort_okb caps ui cmd s = mvp_cap_sort caps ui cmd s.
Proof. reflexivity. Qed.

Lemma mvp_copy_sort_sh_t_syn {hxf : mvp_hxf} target C cmd k kc q d :
  mvp_copy_sort_sh_t mvp_cap_sort_okb target C cmd k kc q d = mvp_copy_sort_sh target C cmd k kc q d.
Proof. reflexivity. Qed.

Lemma mvp_copy_sorts_sh_t_syn {hxf : mvp_hxf} target C cmd k kc q T :
  mvp_copy_sorts_sh_t mvp_cap_sort_okb target C cmd k kc q T = mvp_copy_sorts_sh target C cmd k kc q T.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH. Qed.

Module NestedMvpFixT.
(** * Run 125 (D124-1, L2b): the copy sort over an abstract fixed arm
    [mvp_copy_sort_sh_t cso] ([NestedMvpCtorTyping.v]) gives a fixed field the
    source of its innermost lift ([mvp_beta_src_b]), or its own sort.  The
    emitted born block gives it [mvp_src_sw_b2] ([NestedMvpBornBeta2.v]).
    [mvp_copy_sort_sh_ft cso fxs] takes the fixed arm as an argument
    [fxs : term -> sort -> sort] (the instantiated field type and sort);
    [mvp_copy_sort_sh_t cso] is the instance [fxs := mvp_fix_sort_beta]
    (by conversion). *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICReflect MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Import MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpShare.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section FixT.
Context (cso : sort -> nested_binder -> bool) (fxs : term -> sort -> sort).

Definition mvp_copy_sort_sh_ft (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_cap_sort_t cso kc k.1.2 cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb_t cso kc k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_cap_sort_t cso kc k.1.2 cmd (subst_instance k.1.2 s2))
  | mk_fixed => fxs (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)
  end.

End FixT.

(** The fixed arm of [mvp_copy_sort_sh_t]. *)
Definition mvp_fix_sort_beta {hxf : mvp_hxf} (target : kername) (X : term) (s : sort) : sort :=
  match mvp_beta_src_b target mvp_ssw X with Some b => b | None => s end.

Lemma mvp_copy_sort_sh_ft_beta {hxf : mvp_hxf} cso target C cmd k kc q d :
  mvp_copy_sort_sh_ft cso (mvp_fix_sort_beta target) C cmd k kc q d = mvp_copy_sort_sh_t cso target C cmd k kc q d.
Proof. reflexivity. Qed.
End NestedMvpFixT.

(* run 229: libraries required by the merged module NestedMvpZetaTypingG below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia Equations.Prop.Equations.
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.Typing.PCUICClosedTyp MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWeakeningEnv MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.PCUICSigmaCalculus MetaRocq.PCUIC.PCUICSubslet MetaRocq.PCUIC.PCUICContextSubst MetaRocq.PCUIC.PCUICSubstitution MetaRocq.PCUIC.PCUICTelescopeWf MetaRocq.PCUIC.PCUICAnnotatedSmash MetaRocq.PCUIC.PCUICCtxInst MetaRocq.PCUIC.PCUICTelescopeType.
Require MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping.
Module NestedMvpZetaTypingG.
(* Distributed under the terms of the MIT license. *)
(** * Run 99 (D98-2): the zeta pass keeps a block well formed, at any criterion

    [mvp_zeta_on_inductive_g] is [mvp_zeta_on_inductive]
    (NestedMvpZetaTyping.v) with the input block's criterion [pc] (and its
    stability [pst]) abstracted: the original is stated at the default
    criterion because its typing lemmas were instantiated at
    [comparison_positivity_stable].  The proof is the same text with the
    section's [pst] in place of that instance.  The output criterion stays
    [mvp_triv_pc].  The original file is unchanged. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import Equations.Prop.Equations.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.Typing.PCUICClosedTyp MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWeakeningEnv MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.PCUICSigmaCalculus MetaRocq.PCUIC.PCUICSubslet MetaRocq.PCUIC.PCUICContextSubst MetaRocq.PCUIC.PCUICSubstitution.
Import MetaRocq.PCUIC.PCUICTelescopeType.
Import MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping.

Set Default Goal Selector "!".

Section ZetaOnIndG.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}.
Context (kn : kername) (Σ : global_env_ext) (md md' : mutual_inductive_body).
Let Σa := arities_env Σ kn md.
Context (wfa : wf Σa.1).
Context (hpar : ind_params md' = ind_params md) (huni : ind_universes md' = ind_universes md)
  (har : arities_decl md' = arities_decl md).

Lemma mvp_zeta_on_constructor_g i b b' c cu :
  ind_sort b' = ind_sort b -> ind_relevance b' = ind_relevance b ->
  relevance_of_sort (ind_sort b) = ind_relevance b ->
  on_constructor (lift_typing typing) Σ kn md i b b.(ind_indices) c cu ->
  on_constructor (lift_typing typing) Σ kn md' i b' b.(ind_indices)
    (mvp_zeta_ctor kn md i b c) cu.
Proof.
  intros hs hr hrc oc.
  destruct (on_ctype oc) as [_ [s' [ht hrel]]]. cbn in ht.
  rw (cstr_eq oc) in ht.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σa) (wfΣ := wfa) _ [] _ _ _ ht) as [T1 h1].
  pose proof (hw := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (Σ := Σa) (wfΣ := wfa) _ _ _ _ _ h1).
  rw app_context_nil_l in hw h1.
  pose proof (hw' := mvp_zeta_wf_local Σa wfa (ind_params md) (cstr_args c) [] hw).
  have hcu := mvp_sorts_local_ctx_sorts _ _ _ _ _ (on_cargs oc).
  have hl : #|smash_context [] (cstr_args c)| = context_assumptions (cstr_args c).
  { rw smash_context_length. reflexivity. }
  assert (ear : arities_env Σ kn md' = Σa) by (unfold Σa, arities_env; now rw har).
  constructor.
  - cbn. rw mvp_zeta_smash_assumptions. exact (cstr_args_length oc).
  - rw hpar hs. unfold mvp_ctor_type, cstr_concl, abstract_ind_instance. cbn. rw hpar huni. reflexivity.
  - rw ear hr. split; [exact tt|]. cbn. unfold mvp_ctor_type.
    destruct (cstr_args c) as [|d0 Δ0] eqn:ea.
    + exists s'. split; [|exact hrel]. cbn. rw map_id. unfold cstr_concl in ht. rw ea in ht. exact ht.
    + have hB := mvp_it_body_sort_any (pst := pst) (gcc := gcc) Σa wfa d0 Δ0 _ _ _ _ h1.
      unfold cstr_concl in hB. rw ea in hB.
      have hB' := mvp_zeta_typing (gcc := gcc) (pst := pst) Σa wfa (ind_params md) (d0 :: Δ0) [] _ _ hB.
      have e := mvp_zeta_term_concl (d0 :: Δ0) [] (mkInd kn i) (abstract_ind_instance md) (ind_params md) (cstr_indices c).
      cbn [length Nat.add] in e. rw e mvp_zeta_term_sort in hB'. rw hl.
      exists (it_sort_of_prod (ind_params md) (it_sort_of_prod (smash_context [] (d0 :: Δ0)) (ind_sort b))).
      split.
      * refine (type_it_mkProd_or_LetIn wfa (ind_params md) [] _ _ _ _).
        -- rw app_context_nil_l. exact (wf_local_app_l _ _ _ hw').
        -- rw app_context_nil_l. exact (type_it_mkProd_or_LetIn wfa _ _ _ _ hw' hB').
      * constructor; split; [exact I|]. rw !relevance_it_sort_of_prod. exact hrc.
  - rw ear hpar. cbn. have hs2 := sorts_local_ctx_of_wf_local (Σ := Σa) _ hw'.
    rw mvp_assumption_sorts_smash /= -hcu in hs2. exact hs2.
  - rw ear hpar. cbn. rw hl.
    have hc := mvp_zeta_ctx_inst (gcc := gcc) (pst := pst) Σa wfa (ind_params md) (cstr_args c) [] _ _ hw (on_cindices oc).
    have e := mvp_zeta_tel_lift (cstr_args c) [] (ind_indices b). cbn [length Nat.add] in e.
    rw e in hc. exact hc.
  - exact I.
Qed.

Lemma mvp_zeta_on_body_g i b b' :
  on_ind_body (lift_typing typing) Σ kn md i b -> mvp_zeta_body kn md i b = Some b' ->
  on_ind_body (lift_typing typing) Σ kn md' i b'.
Proof.
  intros ob hb. destruct (mvp_zeta_body_inv _ _ _ _ _ hb) as [hsp [hp ->]].
  refine (@Build_on_ind_body _ _ _ _ _ _ _ _ _ (ind_cunivs ob) _ _ _ _); cbn.
  - rw hpar. exact (ind_arity_eq ob).
  - rw hpar. exact (ind_type_sort_eq ob).
  - exact (onArity ob).
  - apply All2_map_left. refine (All2_impl (onConstructors ob) _).
    intros c cu oc. refine (mvp_zeta_on_constructor_g i b {| ind_name := ind_name b; ind_indices := ind_indices b; ind_sort := ind_sort b; ind_type := ind_type b; ind_type_sort := ind_type_sort b; ind_kelim := ind_kelim b; ind_ctors := map (mvp_zeta_ctor kn md i b) (ind_ctors b); ind_projs := []; ind_relevance := ind_relevance b |} c cu eq_refl eq_refl _ oc).
    exact (ind_relevance_compat ob).
  - exact tt.
  - destruct (ind_sorts ob) as [h1 [h2]]. split; [exact h1|]. constructor.
    destruct (ind_sort b) eqn:es; cbn in hsp |- *; try discriminate; exact h2.
  - exact (ind_relevance_compat ob).
Qed.

End ZetaOnIndG.

Theorem mvp_zeta_on_inductive_g {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}
  kn (Σ : global_env_ext) md md' :
  wf (arities_env Σ kn md).1 ->
  on_inductive (lift_typing typing) Σ kn md -> mvp_zeta_block kn md = Some md' ->
  on_inductive (pc := mvp_triv_pc) (lift_typing typing) Σ kn md'.
Proof.
  intros wfa oi h. pose proof (har := mvp_zeta_arities _ _ _ h).
  destruct (mvp_zeta_block_inv _ _ _ h) as [e1 [e2 [e3 [e4 [e5 [e6 [hpa [hv e7]]]]]]]].
  constructor.
  - apply forall_nth_error_Alli. intros i b' hb'. cbn.
    destruct (mvp_omapi_nth_rev _ _ _ _ e7 _ _ hb') as [b [hb hbb]]. cbn in hbb.
    exact (mvp_zeta_on_body_g kn Σ md md' wfa e4 e5 har i b b'
             (Alli_nth_error _ _ _ _ _ _ (onInductives oi) hb) hbb).
  - rw e4. exact (onParams oi).
  - rw e4 e2. exact (onNpars oi).
  - exact hv.
  - rw e3 e2. exact (onNparsRec oi).
  - right. exact tt.
Qed.
End NestedMvpZetaTypingG.

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosed PCUICClosedTyp PCUICCtxInst PCUICInductiveRenaming
  PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICUnivSubstitutionConv
  PCUICUnivSubstitutionTyp PCUICCompletion PCUICWeakeningTyp PCUICSubstitution PCUICSubslet PCUICInductiveRenamingFacts.
From MetaRocq.PCUIC Require Import PCUICAbstractUniverseIdentity.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICAlphaCase.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.PCUIC Require PCUICTelescopeWf.
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICInstConv.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.SetModel Require Import NestedMvpIContainer.
Import MetaRocq.SetModel.Nested.NestedMvpIContainer.NestedMvpIContainerNpr.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpILead NestedMvpNorm NestedMvpNormPass
  NestedMvpXOracle NestedMvpBetaX NestedMvpShare.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import MetaRocq.SetModel.Nested.NestedMvpBetaX.NestedMvpXOracleTyp.
From MetaRocq.SetModel Require Import NestedMvpLateG.
Import MetaRocq.SetModel.Nested.NestedMvpBetaChain.NestedMvpCapSort.
Import MetaRocq.SetModel.Nested.NestedMvpLateG.NestedMvpS2L.
Import NestedMvpFixT.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
(** Run 127 (D126-1 (c)): an opaque box for the abstract parameter
    substitution fact of Section CopyA, so that proof automation never
    picks it up in place of a direct derivation (the restated old lemmas
    keep their old section-variable dependencies). *)
Record mvp_agbox (P : Type) : Type := mvp_agbx { mvp_agget : P }.
Arguments mvp_agbx {P} _.
Arguments mvp_agget {P} _.

Section WithOrc1.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.


(** ** The identity instantiation of a parameter telescope *)

Lemma subst_rel_lift_shift T n p :
  subst [tRel n] p (lift (S n) (S p) T) = lift n p T.
Proof.
  induction T using term_forall_list_ind in n, p |- *; intros; [|try solve [cbn; autorewrite with map; f_equal; auto; solve_all]..].
  all: try solve [cbn; autorewrite with map; f_equal; auto; solve_all; unfold shiftf; rw ?Nat.add_succ_r; eauto].
  destruct (le_lt_dec (S p) n0).
  - rw (lift_rel_ge n n0 p); [lia|]. rw (lift_rel_ge (S n) n0 (S p)); [lia|].
    rw subst_rel_gt; [cbn; lia|]. f_equal. cbn. lia.
  - destruct (le_lt_dec p n0).
    + assert (n0 = p) by lia. subst.
      rw (lift_rel_lt (S n) p (S p)); [lia|].
      rw (subst_rel_eq _ p 0 (tRel n)); [reflexivity|lia|].
      rw (lift_rel_ge p n 0); [lia|].
      rw (lift_rel_ge n p p); [lia|]. f_equal; lia.
    + rw (lift_rel_lt (S n) n0 (S p)); [lia|]. rw (lift_rel_lt n n0 p); [lia|].
      rw subst_rel_lt //.
Qed.

Lemma subst_context_rel_lift_shift Δ n :
  subst_context [tRel n] 0 (lift_context (S n) 1 Δ) = lift_context n 0 Δ.
Proof.
  rw /subst_context /lift_context fold_context_k_compose.
  apply fold_context_k_ext. intros k t. rw Nat.add_0_r. replace (k + 1) with (S k) by lia.
  apply subst_rel_lift_shift.
Qed.

Lemma assumption_context_snoc Δ d :
  assumption_context (Δ ++ [d]) -> assumption_context Δ /\ decl_body d = None.
Proof.
  induction Δ as [|d' Δ IH]; cbn; intros h; inversion h; subst.
  - split; [constructor|reflexivity].
  - destruct (IH H0). split; [constructor|]; auto.
Qed.

Section Rels.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

(** Run 10, stage 3: soundness of the variable-instance check. *)
Lemma mvp_rel_inst_check_sound Γ rs Δ : wf_local Σ Γ -> mvp_rel_inst_check Γ rs Δ -> ctx_inst (typing Σ) Γ rs Δ.
Proof.
  intros hw. induction rs as [|t rs IH] in Δ |- *.
  - destruct Δ; [intros _; constructor|discriminate].
  - destruct t as [r| | | | | | | | | | | | | | | | | | | ]; try (destruct Δ; discriminate).
    destruct Δ as [|d Δ]; [discriminate|]. cbn [mvp_rel_inst_check].
    move=> /andP [hb h]. destruct (nth_error Γ r) as [d'|] eqn:hn; [|discriminate].
    apply andb_prop in h as [ht h]. apply eqb_eq in ht. destruct d as [na [bo|] ty sd]; [discriminate|]. cbn in ht. subst ty.
    apply ctx_inst_ass; [exact (type_Rel _ _ _ _ hw hn)|exact (IH _ h)].
Qed.

(** Run 11 (C4): soundness of the check of variables below [#|Ξ|]
    further binders. *)
Lemma mvp_rel_inst_check_at_sound Γ Ξ rs Δ : wf_local Σ (Γ ,,, Ξ) ->
  mvp_rel_inst_check_at #|Ξ| Γ rs Δ -> ctx_inst (typing Σ) (Γ ,,, Ξ) rs Δ.
Proof.
  intros hw. induction rs as [|t rs IH] in Δ |- *.
  - destruct Δ; [intros _; constructor|discriminate].
  - destruct t as [r| | | | | | | | | | | | | | | | | | | ]; try (destruct Δ; discriminate).
    destruct Δ as [|d Δ]; [discriminate|]. cbn [mvp_rel_inst_check_at].
    move=> /andP [/andP [hb ho] h]. apply Nat.leb_le in ho.
    destruct (nth_error Γ (r - #|Ξ|)) as [d'|] eqn:hn; [|discriminate].
    have hn' : nth_error (Γ ,,, Ξ) r = Some d' by rw nth_error_app_context_ge.
    apply andb_prop in h as [ht h]. apply eqb_eq in ht. destruct d as [na [bo|] ty sd]; [discriminate|]. cbn in ht. subst ty.
    apply ctx_inst_ass; [exact (type_Rel _ _ _ _ hw hn')|exact (IH _ h)].
Qed.

(** Run 27 (C3): the same with local indices accepted by [loc]. *)
Lemma mvp_rel_inst_check_loc_sound Γ Ξ loc rs Δ : wf_local Σ (Γ ,,, Ξ) ->
  (forall r T, loc r T = true -> Σ ;;; Γ ,,, Ξ |- tRel r : T) ->
  mvp_rel_inst_check_loc loc #|Ξ| Γ rs Δ -> ctx_inst (typing Σ) (Γ ,,, Ξ) rs Δ.
Proof.
  intros hw hloc. induction rs as [|t rs IH] in Δ |- *.
  - destruct Δ; [intros _; constructor|discriminate].
  - destruct t as [r| | | | | | | | | | | | | | | | | | | ]; try (destruct Δ; discriminate).
    destruct Δ as [|d Δ]; [discriminate|]. cbn [mvp_rel_inst_check_loc].
    move=> /andP [/andP [hb hl] h].
    destruct d as [na [bo|] ty sd]; [discriminate|]. cbn [decl_type] in hl.
    apply ctx_inst_ass; [|exact (IH _ h)].
    destruct (loc r ty) eqn:hl'; [exact (hloc _ _ hl')|]. cbn [orb] in hl.
    move: hl => /andP [ho hn]. apply Nat.leb_le in ho.
    destruct (nth_error Γ (r - #|Ξ|)) as [d'|] eqn:hn'; [|discriminate].
    have hn2 : nth_error (Γ ,,, Ξ) r = Some d' by rw nth_error_app_context_ge.
    apply eqb_eq in hn. subst ty. exact (type_Rel _ _ _ _ hw hn2).
Qed.

Lemma ctx_inst_rels Γ0 Δ Ξ :
  assumption_context Δ -> wf_local Σ (Γ0 ,,, Δ ,,, Ξ) ->
  ctx_inst (typing Σ) (Γ0 ,,, Δ ,,, Ξ) (to_extended_list_k Δ #|Ξ|)
    (List.rev (lift_context (#|Δ| + #|Ξ|) 0 Δ)).
Proof.
  revert Γ0; induction Δ as [|d Δ IH] using rev_ind; intros Γ0 ha hw.
  - constructor.
  - destruct (assumption_context_snoc _ _ ha) as [ha' hd].
    destruct d as [na [b|] T s]; cbn in hd; [discriminate|].
    change (Δ ++ [vass na s T]) with (Δ ++ [vass na s T]).
    assert (eΓ : Γ0 ,,, (Δ ++ [vass na s T]) = (Γ0 ,, vass na s T) ,,, Δ).
    { rw /app_context -app_assoc //. }
    rw eΓ in hw |- *.
    rw /to_extended_list_k -/(app_context [vass na s T] Δ).
    rw -/(to_extended_list_k _ _) to_extended_list_k_app_ctx /=.
    change (Δ ++ [vass na s T]) with ([vass na s T] ,,, Δ).
    rw lift_context_app List.rev_app_distr /= length_app /=.
    rw /lift_decl /map_decl /=.
    constructor.
    + have e : lift (#|Δ| + 1 + #|Ξ|) 0 T = lift0 (S (#|Ξ| + #|Δ|)) T by f_equal; lia.
      rw e. replace (#|Δ| + #|Ξ|) with (#|Ξ| + #|Δ|) by lia.
      eapply (type_Rel _ _ _ (vass na s T)); [exact hw|].
      rw /app_context nth_error_app_ge; [lia|].
      rw nth_error_app_ge; [lia|]. now replace (#|Ξ| + #|Δ| - #|Ξ| - #|Δ|) with 0 by lia.
    + rw subst_telescope_subst_context.
      replace (#|Δ| + 1 + #|Ξ|) with (S (#|Δ| + #|Ξ|)) by lia.
      replace (#|Ξ| + #|Δ|) with (#|Δ| + #|Ξ|) by lia.
      rw subst_context_rel_lift_shift. exact (IH _ ha' hw).
Qed.

(** Closed assumption parameters, instantiated by their own variables. *)
Lemma ctx_inst_params Δ Ξ :
  assumption_context Δ -> closed_ctx Δ -> wf_local Σ (Δ ,,, Ξ) ->
  ctx_inst (typing Σ) (Δ ,,, Ξ) (to_extended_list_k Δ #|Ξ|) (List.rev Δ).
Proof.
  intros ha hc hw.
  pose proof (ctx_inst_rels [] Δ Ξ ha) as h. rw app_context_nil_l in h.
  rw closed_ctx_lift in h; [exact hc|]. exact (h hw).
Qed.
End Rels.

(** ** Generic helpers *)

Lemma All2_nth_sig {A B} (R : A -> B -> Type) l l' n x : nth_error l n = Some x -> All2 R l l' ->
  ∑ y, (nth_error l' n = Some y) × R x y.
Proof.
  intros hn h. induction h as [|a b l l' r h IH] in n, hn |- *; [destruct n; discriminate|].
  destruct n as [|n]; cbn in hn |- *; [injection hn as <-; now exists b|exact (IH _ hn)].
Qed.

Lemma sorts_local_ctx_nth (P : global_env_ext -> context -> judgment -> Type) Σ Γ Δ us :
  sorts_local_ctx P Σ Γ Δ us -> forall Ξ1 d Ξ2, List.rev Δ = Ξ1 ++ d :: Ξ2 -> d.(decl_body) = None ->
  P Σ (Γ ,,, List.rev Ξ1) (TypUnivRel d.(decl_type) d.(decl_sort) d.(decl_name).(binder_relevance)).
Proof.
  induction Δ as [|d0 Δ IH] in us |- *; intros h Ξ1 d Ξ2 e hb.
  - cbn in e. destruct Ξ1; discriminate.
  - cbn in e. destruct Ξ2 as [|x Ξ2 _] using rev_ind.
    + apply app_inj_tail in e as [e1 <-]. subst Ξ1. rw List.rev_involutive.
      destruct d0 as [na [b0|] t s]; cbn in hb; [discriminate|]. destruct us as [|u0 us]; [destruct h|].
      exact h.2.1.
    + rw app_comm_cons app_assoc in e. apply app_inj_tail in e as [e1 <-].
      destruct d0 as [na [b0|] t s].
      * exact (IH _ h.1 _ _ _ e1 hb).
      * destruct us as [|u0 us]; [destruct h|]. exact (IH _ h.1 _ _ _ e1 hb).
Qed.

Lemma assumption_fields_none A : forallb is_assumption A -> forall d, In d A -> d.(decl_body) = None.
Proof.
  induction A as [|d0 A IH]; cbn; [easy|]. move/andP => [h0 h] d [<-|hin]; [|exact (IH h d hin)].
  move: h0. rw /is_assumption. destruct (decl_body d0); [discriminate|reflexivity].
Qed.

Lemma nondep_fields_assumption n A : nondep_fields n A -> forall d, In d A -> d.(decl_body) = None.
Proof.
  induction A as [|d0 A IH] in n |- *; cbn; [easy|].
  destruct (decl_body d0) eqn:e; [discriminate|]. move/andP => [_ h] d [<-|hin]; [exact e|].
  exact (IH _ h d hin).
Qed.

Lemma repeat_order_prefix {A} (g : A -> bool) n m Ξ1 d Ξ2 :
  map g (Ξ1 ++ d :: Ξ2) = repeat false n ++ repeat true m -> g d = false ->
  forall e, In e Ξ1 -> g e = false.
Proof.
  induction Ξ1 as [|x Ξ1 IH] in n |- *; [easy|]. intros h hd e hin.
  destruct n as [|n]; cbn in h.
  - exfalso. have hin' : In (g d) (repeat true m). { rw -h. right. apply in_map_iff. exists d. split; [reflexivity|]. apply in_or_app. right. now left. }
    apply repeat_spec in hin'. congruence.
  - injection h as hx h. destruct hin as [<-|hin]; [exact hx|]. exact (IH _ h hd e hin).
Qed.

Lemma mvp_occ_sorts_nth Σ kn target {md} g q Ξ1 d Ξ2 ind k :
  mvp_occ_sorts_okb Σ kn target md g q (Ξ1 ++ d :: Ξ2) ->
  mvp_occurrence Σ kn target md g (q + #|Ξ1|) d.(decl_type) = Some (ind, k) ->
  ∑ cmd bc, (mvp_container Σ k = Some cmd) × (nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc) ×
    (bc.(ind_sort)@[k.1.2] = d.(decl_sort)).
Proof.
  induction Ξ1 as [|x Ξ1 IH] in q |- *; cbn.
  - rw Nat.add_0_r => /andP [h _] ho. rw ho in h.
    destruct (mvp_container Σ k) as [cmd|] eqn:e1; [|discriminate].
    destruct (nth_error (ind_bodies cmd) (inductive_ind ind)) as [bc|] eqn:e2; [|discriminate].
    exists cmd, bc. split; [reflexivity|split; [exact e2|]]. now apply/eqb_spec.
  - move/andP => [_ h] ho. apply (IH (S q) h). now rw Nat.add_succ_comm.
Qed.

Lemma lift_typing_retype {cf : checker_flags} {gc : GuardChecker} (Σ1 Σ2 : global_env_ext) Γ1 Γ2 T T' s r :
  lift_typing typing Σ1 Γ1 (TypUnivRel T s r) -> Σ2 ⨾ Γ2 ⊢ T' : tSort s ->
  lift_typing typing Σ2 Γ2 (TypUnivRel T' s r).
Proof.
  intros [_ [s' [_ hb]]] ht. split; [exact tt|]. cbn in hb. destruct hb as [[e hr]]. subst s'.
  exists s. split; [exact ht|]. now constructor.
Qed.

Lemma relevance_sort_of_product a b : relevance_of_sort (Sort.sort_of_product a b) = relevance_of_sort b.
Proof. by destruct a, b. Qed.

(** G7e (E4): the same with another sort of the same relevance. *)
(** Run 63: index arithmetic of the copy-context invariant, stated with
    no section hypotheses in scope (for [lia]). *)
Lemma mvp_lt_le_false a b : a < b -> b <= a -> False.
Proof. lia. Qed.

Lemma mvp_snoc_ge {X} (l : list X) d g : g <= #|l| -> g <= #|l ++ [d]|.
Proof. rw length_app /=. lia. Qed.

Lemma mvp_snoc_gt {X} (l : list X) d g : g <= #|l| -> #|l ++ [d]| <= g -> False.
Proof. rw length_app /=. lia. Qed.

Lemma mvp_inv_snoc {X Y} (l : list X) (d : X) (c : list Y) (y : Y) (F : nat -> X -> option Y -> Prop) :
  (forall j dj, nth_error l j = Some dj -> F j dj (nth_error c (#|l| - S j))) -> F #|l| d (Some y) ->
  forall j dj, nth_error (l ++ [d]) j = Some dj -> F j dj (nth_error (y :: c) (#|l ++ [d]| - S j)).
Proof.
  intros h hd j dj hj. rw length_app /=.
  destruct (Nat.lt_ge_cases j #|l|) as [hl|hl].
  - rw (nth_error_app1 _ _ hl) in hj. replace (#|l| + 1 - S j) with (S (#|l| - S j)) by lia. exact (h j dj hj).
  - rw (nth_error_app2 _ _ hl) in hj. destruct (j - #|l|) as [|m] eqn:e.
    + cbn in hj. injection hj as <-. replace j with #|l| by lia. replace (#|l| + 1 - S #|l|) with 0 by lia. exact hd.
    + cbn in hj. rw nth_error_nil in hj. discriminate.
Qed.

(** Run 63: no overridden (born) field among the fields [Ξ1]. *)
Definition copy_nb (fb : nat -> term -> option nested_field_view) (Ξ1 : context) : Prop :=
  forall j dj, nth_error Ξ1 j = Some dj -> fb j dj.(decl_type) = None.

Lemma copy_nb_snoc fb (Ξ1 : context) d : copy_nb fb (Ξ1 ++ [d]) -> copy_nb fb Ξ1 /\ fb #|Ξ1| d.(decl_type) = None.
Proof.
  intros h. split.
  - intros j dj hj. apply h. rw nth_error_app1; [exact (nth_error_Some_length hj)|exact hj].
  - apply h. rw nth_error_app2 // Nat.sub_diag. reflexivity.
Qed.

Lemma lift_typing_resort {cf : checker_flags} {gc : GuardChecker} (Σ1 Σ2 : global_env_ext) Γ1 Γ2 T T' s s' r :
  relevance_of_sort s' = relevance_of_sort s ->
  lift_typing typing Σ1 Γ1 (TypUnivRel T s r) -> Σ2 ;;; Γ2 |- T' : tSort s' ->
  lift_typing typing Σ2 Γ2 (TypUnivRel T' s' r).
Proof.
  intros er [_ [s0 [_ hb]]] ht. split; [exact tt|]. cbn in hb. destruct hb as [[e hr]]. subst s0.
  exists s'. split; [exact ht|]. constructor. split; [reflexivity|]. cbn in hr |- *. now rw er.
Qed.

Lemma lift_typing_retype_inst {cf : checker_flags} {gc : GuardChecker} (Σ1 Σ2 : global_env_ext) Γ1 Γ2 T T' s r (u : Instance.t) :
  lift_typing typing Σ1 Γ1 (TypUnivRel T s r) -> Σ2 ⨾ Γ2 ⊢ T' : tSort s@[u] ->
  lift_typing typing Σ2 Γ2 (TypUnivRel T' s@[u] r).
Proof.
  intros [_ [s' [_ hb]]] ht. split; [exact tt|]. cbn in hb. destruct hb as [[e hr]]. subst s'.
  exists s@[u]. split; [exact ht|]. constructor. split; [reflexivity|]. destruct s; exact hr.
Qed.

(** G5: a term judgment (with the sort of its type) carried along a map of
    typings that sends sorts to sorts. *)
Lemma lift_TermTyp_map {cf : checker_flags} {gc : GuardChecker} (Σ1 Σ2 : global_env_ext) Γ1 Γ2 (f : term -> term) t T :
  (forall a A, Σ1 ⨾ Γ1 ⊢ a : A -> Σ2 ⨾ Γ2 ⊢ f a : f A) ->
  (forall s, ∑ s', f (tSort s) = tSort s') ->
  lift_typing typing Σ1 Γ1 (TermTyp t T) -> lift_typing typing Σ2 Γ2 (TermTyp (f t) (f T)).
Proof.
  intros hf hs [ht [s [hT hb]]]. split; [exact (hf _ _ ht)|].
  destruct (hs s) as [s' e]. exists s'. split; [rw -e; exact (hf _ _ hT)|].
  constructor. cbn. split; exact I.
Qed.

Lemma mvp_inst_sorts_rev u (T : context) : List.rev (mvp_inst_sorts u T) = mvp_inst_sorts u (List.rev T).
Proof. rw /mvp_inst_sorts map_rev. reflexivity. Qed.

(** ** Monomorphic transport (for the containers of copies) *)

Section Mono.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.

Lemma mono_wf_ext_wk Σ0 : wf Σ0 -> wf_ext_wk (Σ0, Monomorphic_ctx).
Proof. intros w. split; [exact w|]. intros c hc. cbn in hc. now apply UnivConstraintSet.empty_spec in hc. Qed.

(** Monomorphic typing holds under any universe declaration. *)
Lemma mono_typing_transfer Σ0 φ Γ t T : wf Σ0 ->
  (Σ0, Monomorphic_ctx) ⨾ Γ ⊢ t : T -> (Σ0, φ) ⨾ Γ ⊢ t : T.
Proof.
  intros w h0. have wk := mono_wf_ext_wk Σ0 w.
  have h1 := typing_subst_instance' Σ0 φ Γ t T [] Monomorphic_ctx wk h0 eq_refl.
  specialize (h1 pst gcc).
  have hu : wf_universes (Σ0, Monomorphic_ctx) t && wf_universes (Σ0, Monomorphic_ctx) T
    by exact (typing_wf_universes (Σ := (Σ0, Monomorphic_ctx)) w h0).
  apply andb_and in hu as [hut huT].
  have hG := @abstract_typed_context_identity _ _ _ pst gcc (Σ0, Monomorphic_ctx) Γ wk (typing_wf_local h0).
  have e1 := abstract_term_identity _ t wk hut. have e2 := abstract_term_identity _ T wk huT.
  cbn in hG, e1, e2. rw hG e1 e2 in h1. exact h1.
Qed.

(** A monomorphic declared block's staged typing holds in the full
    environment, under any universe declaration. *)
Lemma mono_complete_typing Σ0 φ C cmd Γ t T : wf Σ0 -> declared_minductive Σ0 C cmd ->
  cmd.(ind_bodies) <> [] ->
  arities_env (Σ0, Monomorphic_ctx) C cmd ⨾ Γ ⊢ t : T -> (Σ0, φ) ⨾ Γ ⊢ t : T.
Proof.
  intros w hd hne ht.
  exact (mono_typing_transfer Σ0 φ Γ t T w (typing_complete (Σ := (Σ0, Monomorphic_ctx)) w hd hne ht)).
Qed.

(** G2: a polymorphic declared block's staged typing, read at a consistent
    instance, holds in the full environment. *)
Lemma poly_complete_typing Σ0 φ C cmd Γ t T u : wf Σ0 -> declared_minductive Σ0 C cmd ->
  cmd.(ind_bodies) <> [] -> consistent_instance_ext (Σ0, φ) cmd.(ind_universes) u ->
  arities_env (Σ0, cmd.(ind_universes)) C cmd ⨾ Γ ⊢ t : T -> (Σ0, φ) ⨾ Γ@[u] ⊢ t@[u] : T@[u].
Proof.
  intros w hd hne hu ht.
  have h := typing_complete (Σ := (Σ0, cmd.(ind_universes))) w hd hne ht.
  exact (typing_subst_instance_decl (Σ0, φ) Γ t T C (InductiveDecl cmd) u w (declared_minductive_to_gen (wfΣ := w) hd) (h pst gcc) hu).
Qed.

(** Closed assumption arguments of sort type form a substitution. *)
Lemma subslet_sorts Σ Γ (l : list term) (ps : context) :
  All2 (fun a p => p.(decl_body) = None × ∑ s, p.(decl_type) = tSort s × Σ ⨾ Γ ⊢ a : tSort s) l ps ->
  subslet Σ Γ l ps.
Proof.
  induction 1 as [|a p l ps [hb [s [hp ha]]] _ IH]; [constructor|].
  destruct p as [na [bd|] ty sp]; cbn in hb, hp; [discriminate|]. subst ty.
  constructor; [exact IH|]. exact ha.
Qed.

(** G6 (B1): closed assumption arguments typed at their (closed) types. *)
Lemma subslet_closed Σ Γ (l : list term) (ps : context) :
  All2 (fun a p => p.(decl_body) = None × closedn 0 p.(decl_type) × Σ ;;; Γ |- a : p.(decl_type)) l ps ->
  subslet Σ Γ l ps.
Proof.
  induction 1 as [|a p l ps [hb [hc ha]] _ IH]; [constructor|].
  destruct p as [na [bd|] ty sp]; cbn in hb, hc, ha; [discriminate|].
  constructor; [exact IH|]. now rw subst_closedn.
Qed.
End Mono.

(** ** The source and target environments *)

(** G5: substituting the identity parameter instance below [i] binders is
    a lift of the free variables (used to read [mvp_index_tele]). *)
Lemma mvp_params_at_nth n d j : j < n -> nth_error (List.rev (mvp_params_at n d)) j = Some (tRel (d + j)).
Proof.
  intros hj. have hl : #|mvp_params_at n d| = n by rw /mvp_params_at length_map length_seq.
  rw (nth_error_rev (List.rev _) j); [rw List.length_rev; Lia.lia|].
  rw List.rev_involutive List.length_rev hl /mvp_params_at nth_error_map nth_error_seq.
  destruct (Nat.ltb_spec (n - S j) n) as [h|h]; [|Lia.lia]. cbn. f_equal. f_equal. Lia.lia.
Qed.

Lemma subst_params_at_lift n d i t : closedn (i + n) t ->
  subst (List.rev (mvp_params_at n d)) i t = lift d i t.
Proof.
  intros hc. rw PCUICSigmaCalculus.subst_inst_aux PCUICSigmaCalculus.lift_rename PCUICSigmaCalculus.rename_inst.
  apply (PCUICInstConv.inst_ext_closed _ _ (i + n)); [|exact hc].
  intros x hx. rw /PCUICSigmaCalculus.up /PCUICSigmaCalculus.ren /PCUICSigmaCalculus.lift_renaming.
  destruct (Nat.leb_spec i x) as [h|h]; [|reflexivity].
  rw /PCUICSigmaCalculus.subst_fn mvp_params_at_nth; [Lia.lia|]. cbn. f_equal. Lia.lia.
Qed.

(** G5: the index context of a copy is the container's index context under
    the key universe instance and the key parameter substitution. *)
Lemma mvp_copy_indices_context (k : mvp_key) b :
  (forall d, In d b.(ind_indices) -> d.(decl_body) = None) ->
  nested_binders_context (mvp_copy_indices k b) = subst_context (List.rev k.2) 0 b.(ind_indices)@[k.1.2].
Proof.
  rw /nested_binders_context /mvp_copy_indices.
  induction (ind_indices b) as [|[na [bd|] T s] I IH]; intros ha; [reflexivity| |].
  { by have := ha _ (or_introl eq_refl). }
  cbn [List.rev]. rw mapi_app map_app List.rev_app_distr IH; [intros d hd; exact (ha d (or_intror hd))|].
  cbn. rw subst_context_snoc. rw List.length_rev Nat.add_0_r Nat.add_0_r.
  f_equal. rw /subst_decl /map_decl /nested_binder_decl /mvp_copy_index_binder /vass. cbn.
  now rw length_map.
Qed.

(** Item 6: the declarations of a lifted or substituted context, read as a telescope. *)
Lemma rev_lift_context_nth g (I : context) i e0 : nth_error (List.rev I) i = Some e0 ->
  nth_error (List.rev (lift_context g 0 I)) i = Some (map_decl (lift g i) e0).
Proof.
  intros he. rw lift_context_alt rev_mapi nth_error_mapi he /=.
  have hm : i < #|I| by rw -List.length_rev; apply nth_error_Some_length in he.
  have -> : Nat.pred #|I| - (Nat.pred #|I| - i) + 0 = i by Lia.lia. reflexivity.
Qed.

Lemma rev_subst_context_nth σ (I : context) i e0 : nth_error (List.rev I) i = Some e0 ->
  nth_error (List.rev (subst_context σ 0 I)) i = Some (map_decl (subst σ i) e0).
Proof.
  intros he. rw subst_context_alt rev_mapi nth_error_mapi he /=.
  have hm : i < #|I| by rw -List.length_rev; apply nth_error_Some_length in he.
  have -> : Nat.pred #|I| - (Nat.pred #|I| - i) + 0 = i by Lia.lia. reflexivity.
Qed.

Lemma mvp_key_indices_nth (k : mvp_key) b i e0 : nth_error (List.rev b.(ind_indices)) i = Some e0 ->
  nth_error (List.rev (mvp_key_indices k b)) i =
  Some (map_decl (subst (List.rev k.2) i) (map_decl_su (subst_instance k.1.2) (subst_instance k.1.2) e0)).
Proof.
  intros he. apply rev_subst_context_nth.
  by rw /subst_instance /subst_instance_context /map_context -map_rev nth_error_map he.
Qed.

Lemma mvp_key_indices_length (k : mvp_key) b : #|mvp_key_indices k b| = #|b.(ind_indices)|.
Proof. by rw /mvp_key_indices subst_context_length subst_instance_length. Qed.

Lemma mvp_key_indices_assumptions (k : mvp_key) b : (forall d, In d b.(ind_indices) -> d.(decl_body) = None) ->
  forall d, In d (List.rev (mvp_key_indices k b)) -> d.(decl_body) = None.
Proof.
  intros h d hd. apply In_nth_error in hd as [i hi].
  destruct (nth_error (List.rev b.(ind_indices)) i) as [e0|] eqn:he.
  - rw (mvp_key_indices_nth k b i e0 he) in hi. injection hi as <-. cbn.
    rw (h e0); [apply in_rev; exact (nth_error_In _ _ he)|reflexivity].
  - exfalso. apply nth_error_None in he. apply nth_error_Some_length in hi.
    rw List.length_rev in he. rw List.length_rev mvp_key_indices_length in hi. Lia.lia.
Qed.

Lemma closed_ctx_subst s k (ctx : context) : closedn_ctx k ctx -> subst_context s k ctx = ctx.
Proof.
  induction ctx as [|d ctx IH] in k |- *; [reflexivity|].
  rw closedn_ctx_cons subst_context_snoc. move/andP => [hc hd].
  rw (IH _ hc). f_equal.
  destruct d as [na [b|] T s']; rw /subst_decl /map_decl; cbn in *;
    rw /test_decl in hd; cbn in hd.
  - move/andP: hd => [hb hT]. rw !subst_closedn //; rw Nat.add_comm //.
  - rw subst_closedn //; rw Nat.add_comm //.
Qed.

(** G5: the [i]-th entry of a closed context read as a telescope is closed
    under [i] binders. *)
Lemma closedn_ctx_rev_nth (I : context) i d : closedn_ctx 0 I -> nth_error (List.rev I) i = Some d ->
  closed_decl i d.
Proof.
  induction I as [|d' I IH] in i |- *; [now destruct i|].
  rw closedn_ctx_cons => /andP [hI hd]. cbn [List.rev].
  destruct (Nat.ltb_spec i #|List.rev I|) as [h|h].
  - rw nth_error_app1 //. exact (IH i hI).
  - rw nth_error_app2 //. destruct (i - #|List.rev I|) as [|m] eqn:e; cbn; [|now destruct m].
    intros [= <-]. rw List.length_rev in h e. have -> : i = #|I| by Lia.lia.
    exact hd.
Qed.

Lemma closed_tele_subst s (J : context) : closedn_ctx 0 J -> subst_telescope s 0 (List.rev J) = List.rev J.
Proof.
  intros hcl. rw /subst_telescope. apply nth_error_ext. intros i. rw nth_error_mapi.
  destruct (nth_error (List.rev J) i) as [d|] eqn:e; [|reflexivity]. cbn. f_equal.
  have hc := closedn_ctx_rev_nth _ _ _ hcl e.
  destruct d as [na [b|] T s']; rw /map_decl /test_decl /= in hc |- *.
  - move/andP: hc => [hb hT]. rw !subst_closedn //; rw Nat.add_0_r //.
  - rw subst_closedn //; rw Nat.add_0_r //.
Qed.

Lemma closed_tele_subst_k s k (J : context) : closedn_ctx 0 J -> subst_telescope s k (List.rev J) = List.rev J.
Proof.
  intros hcl. rw /subst_telescope. apply nth_error_ext. intros i. rw nth_error_mapi.
  destruct (nth_error (List.rev J) i) as [d|] eqn:e; [|reflexivity]. cbn. f_equal.
  have hc := closedn_ctx_rev_nth _ _ _ hcl e.
  destruct d as [na [b|] T s']; rw /map_decl /test_decl /= in hc |- *.
  - move/andP: hc => [hb hT]. rw !subst_closedn //; eapply closed_upwards; eauto; lia.
  - rw subst_closedn //; eapply closed_upwards; eauto; lia.
Qed.

(** G7a: the [i]-th entry of a context closed under [n] variables, read as a
    telescope, is closed under [n + i] variables. *)
Lemma closedn_ctx_rev_nth_k n (I : context) i d : closedn_ctx n I -> nth_error (List.rev I) i = Some d ->
  closed_decl (n + i) d.
Proof.
  induction I as [|d' I IH] in i |- *; [now destruct i|].
  rw closedn_ctx_cons => /andP [hI hd]. cbn [List.rev].
  destruct (Nat.ltb_spec i #|List.rev I|) as [h|h].
  - rw nth_error_app1 //. exact (IH i hI).
  - rw nth_error_app2 //. destruct (i - #|List.rev I|) as [|m] eqn:e; cbn; [|now destruct m].
    intros [= <-]. rw List.length_rev in h e. have -> : i = #|I| by Lia.lia.
    exact hd.
Qed.

(** G7a: a telescope over [n] parameters, instantiated with the parameter
    variables seen from depth [d], is the telescope lifted by [d]. *)
Lemma params_tele_lift n d (J : context) : closedn_ctx n J ->
  subst_telescope (List.rev (mvp_params_at n d)) 0 (List.rev J) = List.rev (lift_context d 0 J).
Proof.
  intros hcl. rw /subst_telescope lift_context_alt rev_mapi. apply nth_error_ext. intros i.
  rw !nth_error_mapi.
  destruct (nth_error (List.rev J) i) as [x|] eqn:e; [|reflexivity]. cbn. f_equal.
  have hi : i < #|J| by rw -List.length_rev; apply nth_error_Some_length in e.
  have hc := closedn_ctx_rev_nth_k _ _ _ _ hcl e.
  have -> : Nat.pred #|J| - (Nat.pred #|J| - i) + 0 = i by Lia.lia.
  rw Nat.add_0_r.
  destruct x as [na [bd|] T s']; rw /lift_decl /map_decl /test_decl /= in hc |- *.
  - move/andP: hc => [hb hT]. rw !subst_params_at_lift //; rw Nat.add_comm //.
  - rw subst_params_at_lift //; rw Nat.add_comm //.
Qed.

(** G6b: a telescope of closed binders followed by a substitution-invariant
    telescope is instantiated argument by argument. *)
Lemma ctx_inst_closed_prefix (P : context -> term -> term -> Type) Γ args (l : list nested_binder) args' Δ' :
  (forall nb, In nb l -> closedn 0 nb.(nb_type)) ->
  (forall s k, subst_telescope s k Δ' = Δ') ->
  All2 (fun a nb => P Γ a nb.(nb_type)) args l ->
  ctx_inst P Γ args' Δ' ->
  ctx_inst P Γ (args ++ args') (map nested_binder_decl l ++ Δ').
Proof.
  intros hcl hΔ h ci. induction h as [|a nb args l r h IH]; cbn; [exact ci|].
  constructor; [exact r|].
  have e : subst_telescope [a] 0 (map nested_binder_decl l ++ Δ') = map nested_binder_decl l ++ Δ'.
  { rw /subst_telescope mapi_app. f_equal.
    - apply nth_error_ext. intros i. rw nth_error_mapi nth_error_map.
      destruct (nth_error l i) as [nb'|] eqn:e; [|reflexivity]. cbn. f_equal.
      rw /map_decl /=. rw subst_closedn; [|reflexivity].
      eapply closed_upwards; [exact (hcl nb' (or_intror (nth_error_In _ _ e)))|lia].
    - have := hΔ [a] (#|map nested_binder_decl l| + 0). rw /subst_telescope. intros e.
      rw -{2}e. apply mapi_ext. intros i x. do 2 f_equal. lia. }
  rw e. apply IH. intros nb' hin. apply hcl. now right.
Qed.

Lemma All2_map_mapi_rec {A B C} (P : B -> C -> Type) (f : A -> B) (g : nat -> A -> C) (l : list A) k :
  (forall p x, nth_error l p = Some x -> P (f x) (g (k + p) x)) -> All2 P (map f l) (mapi_rec g l k).
Proof.
  induction l as [|a l IH] in k |- *; intros h; cbn; constructor.
  - have := h 0 a eq_refl. by rw Nat.add_0_r.
  - apply IH. intros p x hp. have := h (S p) x hp. by rw Nat.add_succ_r.
Qed.

Lemma All2_map_mapi {A B C} (P : B -> C -> Type) (f : A -> B) (g : nat -> A -> C) (l : list A) :
  (forall p x, nth_error l p = Some x -> P (f x) (g p x)) -> All2 P (map f l) (mapi g l).
Proof. intros h. apply All2_map_mapi_rec. exact h. Qed.

Lemma All2_map_seq {A B} (P : A -> B -> Type) (f : nat -> A) (l : list B) : forall s,
  (forall j x, nth_error l j = Some x -> P (f (s + j)) x) -> All2 P (map f (seq s #|l|)) l.
Proof.
  induction l as [|x l IH]; intros s h; cbn; constructor.
  - have := h 0 x eq_refl. rw Nat.add_0_r //.
  - apply IH. intros j y hj. have := h (S j) y hj. rw Nat.add_succ_r //.
Qed.

(** Run 9: every argument of a typed spine is typed. *)
Lemma ctx_inst_in_typed (P : context -> term -> term -> Type) Γ ts Δ a :
  ctx_inst P Γ ts Δ -> In a ts -> exists T, inhabited (P Γ a T).
Proof.
  intros h. induction h; cbn; intros hin.
  - destruct hin.
  - destruct hin as [<-|hin]; [exists t; constructor; assumption|exact (IHh hin)].
  - exact (IHh hin).
Qed.

Lemma ctx_inst_forallb (P : context -> term -> term -> Type) Γ ts Δ (f : term -> bool) :
  (forall t T, P Γ t T -> f t) -> ctx_inst P Γ ts Δ -> forallb f ts.
Proof. intros hf ci. induction ci; cbn; [reflexivity| |exact IHci]. now rw (hf _ _ t0) IHci. Qed.


(** ** G7e (E4): the sort of a copy with captures

    [mvp_sort_lift caps s] is the supremum of a [Type] sort with the
    capture sorts.  The inequalities that [check_ind_sorts] and the field
    typings of the compiled block need are all consequences of the
    supremum construction ([leq_universe_sup_l/_r/_mon] and the least upper
    bound property below); none is decided against the constraint graph. *)
Section SortLift.
Context {cf : checker_flags}.

Definition mvp_univ_lift (caps : list nested_binder) (u : Universe.t) : Universe.t :=
  fold_left (fun a nb => match nb.(nb_sort) with sType w => Universe.sup a w | _ => a end) caps u.

Lemma mvp_sort_lift_univ caps u : mvp_sort_lift caps (sType u) = sType (mvp_univ_lift caps u).
Proof.
  cbn. induction caps as [|nb caps IH] in u |- *; cbn; [reflexivity|].
  destruct nb.(nb_sort) as [| |w]; cbn; apply IH.
Qed.

Lemma mvp_sort_lift_relevance caps s : relevance_of_sort (mvp_sort_lift caps s) = relevance_of_sort s.
Proof. destruct s as [| |u]; try reflexivity. now rw mvp_sort_lift_univ. Qed.

Lemma mvp_cap_sort_relevance caps ui cmd s : relevance_of_sort (mvp_cap_sort caps ui cmd s) = relevance_of_sort s.
Proof. rw /mvp_cap_sort. destruct mvp_cap_sorts_okb; [reflexivity|apply mvp_sort_lift_relevance]. Qed.

Lemma mvp_cap_sort_t_relevance cso caps ui cmd s : relevance_of_sort (mvp_cap_sort_t cso caps ui cmd s) = relevance_of_sort s.
Proof. rw /mvp_cap_sort_t. destruct mvp_cap_sorts_okb_t; [reflexivity|apply mvp_sort_lift_relevance]. Qed.

Lemma leq_universe_sup_lub φ u1 u2 u : leq_universe φ u1 u -> leq_universe φ u2 u ->
  leq_universe φ (Universe.sup u1 u2) u.
Proof. intros H1 H2; unfold_univ_rel. rw val_sup. lia. Qed.

Lemma leq_universe_sup_pi φ y x b w : leq_universe φ (Universe.sup y x) b ->
  leq_universe φ (Universe.sup y (Universe.sup x w)) (Universe.sup b w).
Proof. intros H1; unfold_univ_rel. rw !val_sup. rw val_sup in H1. lia. Qed.

Lemma mvp_univ_lift_le φ caps u : leq_universe φ u (mvp_univ_lift caps u).
Proof.
  induction caps as [|nb caps IH] in u |- *; cbn; [reflexivity|].
  destruct nb.(nb_sort) as [| |w]; try apply IH.
  etransitivity; [apply (leq_universe_sup_l φ u w)|apply IH].
Qed.

Lemma mvp_univ_lift_cap φ caps u nb w : In nb caps -> nb.(nb_sort) = sType w ->
  leq_universe φ w (mvp_univ_lift caps u).
Proof.
  induction caps as [|nb' caps IH] in u |- *; intros [] e; cbn.
  - subst nb'. rw e. etransitivity; [apply (leq_universe_sup_r φ u w)|apply mvp_univ_lift_le].
  - now apply IH.
Qed.

Lemma mvp_univ_lift_lub φ caps u v : leq_universe φ u v ->
  (forall nb w, In nb caps -> nb.(nb_sort) = sType w -> leq_universe φ w v) ->
  leq_universe φ (mvp_univ_lift caps u) v.
Proof.
  induction caps as [|nb caps IH] in u |- *; intros hu hc; cbn; [exact hu|].
  destruct nb.(nb_sort) as [| |w] eqn:e.
  1-2: apply IH; [exact hu|intros nb' w' hin; apply hc; now right].
  apply IH; [|intros nb' w' hin; apply hc; now right].
  apply leq_universe_sup_lub; [exact hu|]. apply (hc nb w); [now left|exact e].
Qed.

Lemma mvp_univ_lift_mon φ caps u u' : leq_universe φ u u' ->
  leq_universe φ (mvp_univ_lift caps u) (mvp_univ_lift caps u').
Proof.
  induction caps as [|nb caps IH] in u, u' |- *; intros hu; cbn; [exact hu|].
  destruct nb.(nb_sort) as [| |w]; try now apply IH.
  apply IH. apply leq_universe_sup_mon; [exact hu|reflexivity].
Qed.

Lemma mvp_univ_lift_pi φ caps y x b : leq_universe φ (Universe.sup y x) b ->
  leq_universe φ (Universe.sup y (mvp_univ_lift caps x)) (mvp_univ_lift caps b).
Proof.
  induction caps as [|nb caps IH] in x, b |- *; intros hu; cbn; [exact hu|].
  destruct nb.(nb_sort) as [| |w]; try now apply IH.
  apply IH. now apply leq_universe_sup_pi.
Qed.

(** The four inequalities, on sorts. *)
Lemma mvp_sort_lift_le φ caps u : leq_sort φ (sType u) (mvp_sort_lift caps (sType u)).
Proof. rw mvp_sort_lift_univ. apply mvp_univ_lift_le. Qed.

Lemma mvp_sort_lift_cap φ caps u nb : In nb caps ->
  constructor_arg_smaller φ nb.(nb_sort) (mvp_sort_lift caps (sType u)).
Proof.
  intros hin. rw mvp_sort_lift_univ. destruct nb.(nb_sort) as [| |w] eqn:e; [now left|now left|].
  right. exact (mvp_univ_lift_cap φ caps u nb w hin e).
Qed.

Lemma mvp_sort_lift_lub φ caps u s : leq_sort φ (sType u) s ->
  Forall (fun nb => constructor_arg_smaller φ nb.(nb_sort) s) caps ->
  leq_sort φ (mvp_sort_lift caps (sType u)) s.
Proof.
  intros hu hc. rw mvp_sort_lift_univ. destruct s as [| |v]; try (cbn in hu; contradiction).
  apply mvp_univ_lift_lub; [exact hu|]. intros nb w hin e.
  move/Forall_forall: hc => /(_ nb hin). rw e. intros [h|h]; [discriminate|exact h].
Qed.

Lemma mvp_sort_lift_mon φ caps u u' : leq_sort φ (sType u) (sType u') ->
  leq_sort φ (mvp_sort_lift caps (sType u)) (mvp_sort_lift caps (sType u')).
Proof. rw !mvp_sort_lift_univ. apply mvp_univ_lift_mon. Qed.

Lemma mvp_sort_lift_pi φ caps s1 x b : leq_sort φ (Sort.sort_of_product s1 (sType x)) (sType b) ->
  leq_sort φ (Sort.sort_of_product s1 (mvp_sort_lift caps (sType x))) (mvp_sort_lift caps (sType b)).
Proof.
  rw !mvp_sort_lift_univ. destruct s1 as [| |y]; cbn.
  1-2: apply mvp_univ_lift_mon.
  apply mvp_univ_lift_pi.
Qed.

(** The same four facts on [constructor_arg_smaller], the form asked by
    [check_ind_sorts]: a field that keeps its sort (P2), a recursive field
    (P4), a recursive product field (P4), and the copy as a field of the
    source block (P3). *)
Lemma mvp_arg_smaller_lift_fixed φ caps a b : constructor_arg_smaller φ a (sType b) ->
  constructor_arg_smaller φ a (mvp_sort_lift caps (sType b)).
Proof.
  intros [h|h]; [now left|right]. destruct a as [| |u]; try (cbn in h; contradiction).
  etransitivity; [exact h|apply mvp_sort_lift_le].
Qed.

Lemma mvp_arg_smaller_lift_rec φ caps a b : constructor_arg_smaller φ a (sType b) ->
  constructor_arg_smaller φ (mvp_sort_lift caps a) (mvp_sort_lift caps (sType b)).
Proof.
  intros [h|h]; [left; now destruct a|]. destruct a as [| |u]; [now left|now left|right].
  exact (mvp_sort_lift_mon φ caps u b h).
Qed.

Lemma mvp_arg_smaller_lift_pi φ caps s1 s2 b : constructor_arg_smaller φ (Sort.sort_of_product s1 s2) (sType b) ->
  constructor_arg_smaller φ (Sort.sort_of_product s1 (mvp_sort_lift caps s2)) (mvp_sort_lift caps (sType b)).
Proof.
  destruct s2 as [| |x]; [left; now destruct s1|left; now destruct s1|].
  intros [h|h]; [now destruct s1|right]. exact (mvp_sort_lift_pi φ caps s1 x b h).
Qed.

Lemma mvp_arg_smaller_lift_lub φ caps a b : constructor_arg_smaller φ a (sType b) ->
  Forall (fun nb => constructor_arg_smaller φ nb.(nb_sort) (sType b)) caps ->
  constructor_arg_smaller φ (mvp_sort_lift caps a) (sType b).
Proof.
  intros [h|h] hc; [left; now destruct a|]. destruct a as [| |u]; [now left|now left|right].
  exact (mvp_sort_lift_lub φ caps u (sType b) h hc).
Qed.

Lemma mvp_sort_lift_wf (Σ : global_env_ext) caps u : wf_sort Σ (sType u) ->
  Forall (fun nb => wf_sort Σ nb.(nb_sort)) caps -> wf_sort Σ (mvp_sort_lift caps (sType u)).
Proof.
  rw mvp_sort_lift_univ. induction caps as [|nb caps IH] in u |- *; intros hu hc; cbn; [exact hu|].
  inversion hc as [|? ? h1 h2]; subst. destruct nb.(nb_sort) as [| |w] eqn:e; try now apply IH.
  apply IH; [|exact h2]. cbn in hu, h1 |- *.
  intros l hl. apply LevelExprSet.union_spec in hl as [hl|hl]; [exact (hu l hl)|exact (h1 l hl)].
Qed.
End SortLift.

(** ** G7e (E3): the declared levels of a block are global levels

    [mvp_lv_block md acc] collects the non-variable levels written in the
    arities and constructor types of [md].  For a well-typed block they are
    levels of the global universe set, so the declared-levels alternative of
    [mvp_ufreeb] implies [wf_universes] ([mvp_ufreeb_wf]). *)
Section Blocks.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.

Lemma mvp_lv_block_sub univs retro decls kn md acc :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro decls ->
  fresh_global kn decls -> on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs decls retro, md.(ind_universes)) kn md ->
  LevelSet.Subset acc (global_levels univs) -> LevelSet.Subset (mvp_lv_block md acc) (global_levels univs).
Proof.
  intros hu hd hf hud onI hacc.
  set Σ : global_env_ext := (mk_global_env univs decls retro, md.(ind_universes)).
  have wfΣ : wf Σ.1 by split; [exact (box hu)|exact hd].
  have wfa := wf_arities_env hu hd hf hud onI.
  rw /mvp_lv_block. have hb := onInductives onI.
  induction hb as [|b n bs o hb IH]; cbn; [exact hacc|].
  rw /mvp_lv_body.
  apply (mvp_lv_sub Σ).
  - destruct (onArity o) as [_ [s' [ht _]]].
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ) wfΣ ht))).
  - have hc := onConstructors o. rw /on_constructors in hc.
    induction hc as [|c cu cs cus o0 hc IHc]; cbn; [exact IH|].
    apply (mvp_lv_sub (arities_env Σ kn md)); [|exact IHc].
    destruct (on_ctype o0) as [_ [s' [ht _]]].
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := arities_env Σ kn md) wfa ht))).
Qed.

(** A declared inductive block of a well-formed environment. *)
Lemma mvp_lv_block_declared univs retro decls kn md acc :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro decls ->
  lookup_global decls kn = Some (InductiveDecl md) ->
  LevelSet.Subset acc (global_levels univs) -> LevelSet.Subset (mvp_lv_block md acc) (global_levels univs).
Proof.
  intros hu hd hl hacc. induction hd as [|rest k d hd IH [hf ud hud og]]; cbn in hl; [discriminate|].
  move: hl. case: eqb_spec => [e|_] hl; [|exact (IH hl)].
  injection hl as ->. cbn in *. exact (mvp_lv_block_sub univs retro rest k md acc hu hd hf hud og hacc).
Qed.
(** The zeta image of a block typed at its own prefix is typed there (with
    the trivial positivity criterion). *)
Lemma mvp_zeta_onI_prefix univs retro decls kn md md' :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro decls ->
  fresh_global kn decls -> on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs decls retro, md.(ind_universes)) kn md ->
  NestedMvpZeta.mvp_zeta_block kn md = Some md' ->
  on_inductive (pc := NestedMvpNormPass.mvp_triv_pc) (lift_typing typing)
    (mk_global_env univs decls retro, md.(ind_universes)) kn md'.
Proof.
  intros hu hd hf hud onI hz.
  have wfa := wf_arities_env hu hd hf hud onI.
  exact (NestedMvpZetaTypingG.mvp_zeta_on_inductive_g (gcc := gcc) (pst := pst) kn _ md md' wfa onI hz).
Qed.

(** Its levels are global levels. *)
Lemma mvp_lv_block_sub_z univs retro decls kn md md' acc :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro decls ->
  fresh_global kn decls -> on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs decls retro, md.(ind_universes)) kn md ->
  NestedMvpZeta.mvp_zeta_block kn md = Some md' ->
  LevelSet.Subset acc (global_levels univs) -> LevelSet.Subset (mvp_lv_block md' acc) (global_levels univs).
Proof.
  intros hu hd hf hud onI hz hacc.
  set Σ : global_env_ext := (mk_global_env univs decls retro, md.(ind_universes)).
  have wfΣ : wf Σ.1 by split; [exact (box hu)|exact hd].
  have wfa := wf_arities_env hu hd hf hud onI.
  have oi1 := NestedMvpZetaTypingG.mvp_zeta_on_inductive_g (gcc := gcc) (pst := pst) kn Σ md md' wfa onI hz.
  have ear : arities_env Σ kn md' = arities_env Σ kn md
    by rw /arities_env (NestedMvpZeta.mvp_zeta_arities _ _ _ hz).
  rw -ear in wfa.
  rw /mvp_lv_block. have hb := onInductives oi1.
  induction hb as [|b n bs o hb IH]; cbn; [exact hacc|].
  rw /mvp_lv_body.
  apply (mvp_lv_sub Σ).
  - destruct (onArity o) as [_ [s' [ht _]]].
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ) wfΣ ht))).
  - have hc := onConstructors o. rw /on_constructors in hc.
    induction hc as [|c cu cs cus o0 hc IHc]; cbn; [exact IH|].
    apply (mvp_lv_sub (arities_env Σ kn md')); [|exact IHc].
    destruct (on_ctype o0) as [_ [s' [ht _]]].
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := arities_env Σ kn md') wfa ht))).
Qed.

(** The same from the declaration of the let-in block. *)
Lemma mvp_lv_block_declared_z univs retro decls kn md md' acc :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro decls ->
  lookup_global decls kn = Some (InductiveDecl md) -> NestedMvpZeta.mvp_zeta_block kn md = Some md' ->
  LevelSet.Subset acc (global_levels univs) -> LevelSet.Subset (mvp_lv_block md' acc) (global_levels univs).
Proof.
  intros hu hd hl hz hacc. induction hd as [|rest k d hd IH [hf ud hud og]]; cbn in hl; [discriminate|].
  move: hl. case: eqb_spec => [e|_] hl; [|exact (IH hl)].
  injection hl as ->. subst k. cbn in *. exact (mvp_lv_block_sub_z univs retro rest kn md md' acc hu hd hf hud og hz hacc).
Qed.

(** Run 196 (A1r): the raw declaration behind a container, as a sigma. *)
Lemma mvp_container_sig (Σd : global_declarations) k cmd : mvp_container Σd k = Some cmd ->
  { c0 | lookup_global Σd k.1.1 = Some (InductiveDecl c0) /\ cmd = NestedMvpZeta.mvp_zeta_gd k.1.1 c0 }.
Proof.
  rw /mvp_container. destruct (lookup_global Σd k.1.1) as [[|c0]|]; try discriminate.
  intros [= <-]. exists c0. split; reflexivity.
Qed.

(** Run 196 (A1r): the universe declaration of a container is well formed
    (the guarded image keeps the universes of the raw declaration). *)
Lemma mvp_container_udecl (Σ0 : global_env) (wfΣ0 : wf Σ0) k cmd :
  mvp_container Σ0.(declarations) k = Some cmd -> on_udecl_prop Σ0 cmd.(ind_universes).
Proof.
  intros hcm. destruct (mvp_container_sig _ k cmd hcm) as [c0 [hl e]].
  have [eu _] := NestedMvpZeta.mvp_zeta_gd_inv k.1.1 c0. rw e eu.
  have hd : declared_minductive Σ0 k.1.1 c0 by unfold declared_minductive; apply lookup_global_Some_if_In; exact hl.
  exact (weaken_lookup_on_global_env' _ _ _ wfΣ0 (declared_minductive_to_gen (wfΣ := wfΣ0) hd)).
Qed.

(** Run 196 (A1r): the zeta image of a declared block is typed at the
    whole environment, with the trivial positivity criterion (typed at the
    prefix where the block is declared, [mvp_zeta_onI_prefix], then
    weakened along the later declarations). *)
Lemma mvp_zeta_onI_declared univs retro decls kn md md' :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro decls ->
  lookup_global decls kn = Some (InductiveDecl md) -> NestedMvpZeta.mvp_zeta_block kn md = Some md' ->
  on_inductive (pc := mvp_triv_pc) (lift_typing typing) (mk_global_env univs decls retro, md.(ind_universes)) kn md'.
Proof.
  intros hu hd hl hz. induction hd as [|rest k d hd IH o]; cbn in hl; [discriminate|].
  have wfr : wf (positivity_criterion := mvp_triv_pc) (mk_global_env univs rest retro).
  { apply (on_global_env_criterion_transfer (pc:=pc)); [intros; exact tt|]. split; [exact (box hu)|exact hd]. }
  have wfe : wf (positivity_criterion := mvp_triv_pc) (mk_global_env univs ((k, d) :: rest) retro).
  { apply (on_global_env_criterion_transfer (pc:=pc)); [intros; exact tt|]. split; [exact (box hu)|now constructor]. }
  have ext : extends (mk_global_env univs rest retro) (mk_global_env univs ((k, d) :: rest) retro).
  { apply strictly_extends_decls_extends_subrel. split; cbn; [reflexivity| |reflexivity]. eexists [_]; reflexivity. }
  apply (weakening_on_global_decl (positivity_criterion := mvp_triv_pc) (positivity_stable := mvp_triv_pst) _ (mk_global_env univs rest retro) _ _ _ (InductiveDecl md')
    (weaken_env_prop_typing (positivity_criterion := mvp_triv_pc)) (weaken_arities_prop_typing (positivity_criterion := mvp_triv_pc)) wfr wfe ext).
  move: hl. destruct (eqb kn k) eqn:ek => hl.
  - injection hl as ->. apply eqb_eq in ek. subst k. destruct o as [hf ud hud og]. cbn in *.
    exact (mvp_zeta_onI_prefix univs retro rest kn md md' hu hd hf hud og hz).
  - exact (IH hl).
Qed.

(** The guarded container image [mvp_zeta_gd] of a declared block is typed
    (trivial positivity) under the universes of the block. *)
Lemma mvp_zeta_gd_onI (Σ0 : global_env) kn c : wf Σ0 -> lookup_global Σ0.(declarations) kn = Some (InductiveDecl c) ->
  on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σ0, c.(ind_universes)) kn (NestedMvpZeta.mvp_zeta_gd kn c).
Proof.
  intros wfΣ0 hl.
  have hraw : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σ0, c.(ind_universes)) kn c.
  { apply (on_global_decl_criterion_transfer (pc:=pc) (pc':=mvp_triv_pc) _ _ kn (InductiveDecl c)); [intros; exact tt|].
    have hd0 : declared_minductive Σ0 kn c by unfold declared_minductive; apply lookup_global_Some_if_In; exact hl.
    exact (on_declared_minductive wfΣ0 hd0). }
  unfold NestedMvpZeta.mvp_zeta_gd. destruct NestedMvpZeta.mvp_has_letb; [|exact hraw].
  destruct (NestedMvpZeta.mvp_zeta_block kn c) as [c'|] eqn:hz; [|exact hraw].
  destruct NestedMvpZeta.zt_block_recarg_okb; [|exact hraw].
  destruct Σ0 as [u d r]. destruct wfΣ0 as [hu hd]. cbn in hl.
  exact (mvp_zeta_onI_declared u r d kn c _ (unbox hu) hd hl hz).
Qed.
End Blocks.

(** Run 60: the arity part of a body view (all the arities environment of
    the compiled block reads from it besides names). *)
Definition mvp_varity (v : nested_body_view) : list nested_binder * list nested_binder * sort :=
  (v.(nbv_captures), v.(nbv_indices), v.(nbv_sort)).

(** Run 117 (T3 / D116-3): a conversion oracle sound in every extension
    [(Σ0, φ)] of an environment: the hypothesis on the oracle of the index
    test.  [mvp_copy_cv] satisfies it in a well-formed environment
    ([mvp_cvx_sound_copy_cv]); so does the certified [mvp_copy_dv8]
    (NestedMvpBornGxS.v). *)
Class mvp_cvx_sound {cf : checker_flags} {gc : GuardChecker} (Σ0 : global_env)
  (cvx : context -> Sort.t -> term -> term -> bool) : Type :=
  mvp_cvx_sound_at : forall φ : universes_decl, mvp_cv_sound (Σ0, φ) cvx.

Lemma mvp_cvx_sound_copy_cv {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0) :
  mvp_cvx_sound Σ0 (mvp_copy_cv Σ0.(declarations)).
Proof.
  intros φ.
  exact (mvp_cv_ext_sound (lookup_global Σ0.(declarations)) mvp_poly_inst (Σ0, φ) wfΣ0 (fun _ => eq_refl)
    (mvp_poly_inst_sound (Σ0, φ)) Σ0.(declarations)).
Qed.
#[local] Hint Extern 0 (mvp_cvx_sound _ (mvp_copy_cv _)) => (eapply mvp_cvx_sound_copy_cv; eassumption) : typeclass_instances.

(** Run 118 (D117-2): the same for the oracle of the lead check.  The
    gate's oracle [mvp_copy_cvy] is sound in every extension of a
    well-formed environment ([mvp_cvx_sound_copy_cvy]); [mvp_cvy_le Σ cvl]
    says that [cvl] accepts whatever [mvp_copy_cvy Σ] accepts. *)
Lemma mvp_cvx_sound_copy_cvy {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0) :
  mvp_cvx_sound Σ0 (mvp_copy_cvy Σ0.(declarations)).
Proof.
  intros φ.
  exact (NestedMvpConvD.mvp_cv_d2_sound (hup := hup) (lookup_global Σ0.(declarations)) mvp_poly_inst (Σ0, φ) wfΣ0
    (fun _ => eq_refl) (mvp_poly_inst_sound (Σ0, φ)) Σ0.(declarations)).
Qed.

Class mvp_cvy_le (Σ : global_declarations) (cvl : context -> Sort.t -> term -> term -> bool) : Prop :=
  mvp_cvy_le_at : forall Γ s T B, mvp_copy_cvy Σ Γ s T B -> cvl Γ s T B.

Lemma mvp_cvy_le_refl (Σ : global_declarations) : mvp_cvy_le Σ (mvp_copy_cvy Σ).
Proof. intros Γ s T B h. exact h. Qed.
#[local] Hint Extern 0 (mvp_cvx_sound _ (mvp_copy_cvy _)) => (eapply mvp_cvx_sound_copy_cvy; eassumption) : typeclass_instances.
#[local] Hint Extern 0 (mvp_cvy_le _ (mvp_copy_cvy _)) => (exact (mvp_cvy_le_refl _)) : typeclass_instances.

(** Run 118 (D117-2, β side): the β-lead test of the β key check
    ([mvp_blead_cvyb], whose oracle [mvp_copy_cvy] is hard-coded) at an
    arbitrary oracle, and the β key check that tries it, lazily, after the
    old one: an accepted key keeps its computation. *)
Definition mvp_blead_cvxb (cvl : context -> Sort.t -> term -> term -> bool) (Σ : global_declarations) (target : kername)
  (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (fun c =>
    mvp_lead_ctorb_at_g (mvp_lead_cvic cvl Σ) k.1.1 cmd (mvp_blead target k 0 (List.rev c.(cstr_args))) bc c)
      bc.(ind_ctors)) cmd.(ind_bodies).

Lemma mvp_blead_cvxb_mono (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (h : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) Σ target k cmd :
  mvp_blead_cvxb cv1 Σ target k cmd -> mvp_blead_cvxb cv2 Σ target k cmd.
Proof.
  rw /mvp_blead_cvxb. move=> /forallb_forall hb. apply forallb_forall => bc hbc.
  move: (hb bc hbc) => /forallb_forall hc. apply forallb_forall => c hc'.
  exact (mvp_lead_ctorb_at_g_mono _ _ (mvp_lead_cvic_mono _ _ h Σ) k.1.1 cmd _ bc c (hc c hc')).
Qed.

Lemma mvp_blead_cvxb_cvy Σ target k cmd : mvp_blead_cvxb (mvp_copy_cvy Σ) Σ target k cmd = mvp_blead_cvyb Σ target k cmd.
Proof. reflexivity. Qed.

Definition mvp_beta_key_okb_wylr (cvl : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t)
  (Σ : global_declarations) (target : kername) (md : mutual_inductive_body) (alt : nat -> term -> Sort.t -> bool)
  (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ target md (mvp_copy_late_lt ue Σ target cmd k A) alt fd m cd k false 0 A)
  then match fd with Some _ => if mvp_extb then mvp_blead_cvxb cvl Σ target k cmd else false | None => false end
  else false.

Definition mvp_beta_key_okb_wylx (cvl : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t)
  (Σ : global_declarations) (target : kername) (md : mutual_inductive_body) (alt : nat -> term -> Sort.t -> bool)
  (fd : option (list term)) (m : nat) (cd : list term) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if mvp_beta_key_okb_wyl ue Σ target md true alt fd m cd k cmd then true
  else mvp_beta_key_okb_wylr cvl ue Σ target md alt fd m cd k cmd.

Lemma mvp_beta_key_okb_wylx_of cvl ue Σ target md alt fd m cd k cmd :
  mvp_beta_key_okb_wyl ue Σ target md true alt fd m cd k cmd = true ->
  mvp_beta_key_okb_wylx cvl ue Σ target md alt fd m cd k cmd = true.
Proof. rw /mvp_beta_key_okb_wylx. by move=> ->. Qed.

Lemma mvp_beta_key_okb_wylx_inv cvl ue Σ target md alt fd m cd k cmd :
  mvp_beta_key_okb_wylx cvl ue Σ target md alt fd m cd k cmd = true ->
  mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ target md (mvp_copy_late_lt ue Σ target cmd k A) alt fd m cd k false 0 A) = true /\
  (mvp_beta_idx_okb_y Σ target true fd k cmd = true \/ mvp_blead_cvxb cvl Σ target k cmd = true).
Proof.
  rw /mvp_beta_key_okb_wylx /mvp_beta_key_okb_wylr.
  destruct (mvp_beta_key_okb_wyl ue Σ target md true alt fd m cd k cmd) eqn:e.
  - move=> _. move: e. rw /mvp_beta_key_okb_wyl. move/andP => [h1 h2]. split; [exact h1|left; exact h2].
  - destruct (mvp_ctors_allb cmd _) eqn:e1; [|discriminate]. destruct fd; [|discriminate]. destruct mvp_extb; [|discriminate].
    intros h. split; [reflexivity|right; exact h].
Qed.

(** Run 119 (D118-4, D118-6): the lead check and the late-field check of
    the copy typing are abstract (NestedMvpLateG.v): an instance check
    [lic] and a sort check [lsc], each sound in every extension of the
    environment.  The checks of run 118 are the instances at
    [mvp_lead_cvic cvl Σ] ([mvp_lic_sound_cvic], [mvp_lic_le_cvic]) and at
    the strict check [mvp_lsc0 Σ] ([mvp_lsc_sound_lsc0]). *)
Class mvp_lic_sound {cf : checker_flags} {gc : GuardChecker} (Σ0 : global_env)
  (lic : context -> list term -> context -> bool) : Type :=
  mvp_lic_sound_at : forall (φ : universes_decl) Γ ts Δ, lic Γ ts Δ -> wf_local (Σ0, φ) Γ ->
    forallb (wf_universes (Σ0, φ)) ts -> forallb (fun d => wf_universes (Σ0, φ) d.(decl_type)) Δ ->
    ctx_inst (fun Γ t T => lift_typing typing (Σ0, φ) Γ (TermTyp t T)) Γ ts Δ.

Lemma mvp_lic_sound_cvic {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0)
  (cvl : context -> Sort.t -> term -> term -> bool) (hcvl : mvp_cvx_sound Σ0 cvl) :
  mvp_lic_sound Σ0 (mvp_lead_cvic cvl Σ0.(declarations)).
Proof.
  intros φ Γ ts Δ hck hwl hu huΔ.
  exact (mvp_inst_check_cvi_sound (lookup_global Σ0.(declarations)) mvp_poly_inst (Σ0, φ) wfΣ0 (fun _ => eq_refl)
    (mvp_poly_inst_sound (Σ0, φ)) _ (hcvl φ) _ _ _ hck hwl hu huΔ).
Qed.

Lemma mvp_lic_le_cvic (Σ : global_declarations) (cvl : context -> Sort.t -> term -> term -> bool)
  (h : mvp_cvy_le Σ cvl) : mvp_lic_le Σ (mvp_lead_cvic cvl Σ).
Proof. intros Γ ts Δ. exact (mvp_lead_cvic_mono _ _ h Σ Γ ts Δ). Qed.

Class mvp_lsc_sound {cf : checker_flags} {gc : GuardChecker} (Σ0 : global_env)
  (lsc : context -> term -> Sort.t -> bool) : Type :=
  mvp_lsc_sound_at : forall (φ : universes_decl) Γ T s, lsc Γ T s -> wf_local (Σ0, φ) Γ ->
    wf_universes (Σ0, φ) T -> (Σ0, φ) ;;; Γ |- T : tSort s.

Lemma mvp_lsc_sound_lsc0 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) : mvp_lsc_sound Σ0 (mvp_lsc0 Σ0.(declarations)).
Proof.
  intros φ Γ T s hc hw hu.
  exact (mvp_check_sound (lookup_global Σ0.(declarations)) mvp_mono_inst (Σ0, φ) (fun _ => eq_refl)
    (mvp_mono_inst_sound (Σ0, φ)) _ _ _ hc hw hu).
Qed.
#[local] Hint Extern 0 (mvp_lic_sound _ (mvp_lead_cvic _ _)) => (eapply mvp_lic_sound_cvic; first [eassumption|typeclasses eauto]) : typeclass_instances.
#[local] Hint Extern 0 (mvp_lic_le _ (mvp_lead_cvic _ _)) => (apply mvp_lic_le_cvic; typeclasses eauto) : typeclass_instances.
#[local] Hint Extern 0 (mvp_lsc_sound _ (mvp_lsc0 _)) => (exact (mvp_lsc_sound_lsc0 _)) : typeclass_instances.
#[local] Hint Extern 0 (mvp_lsc_le _ (mvp_lsc0 _)) => (exact (mvp_lsc_le_refl _)) : typeclass_instances.

(** The β-lead test and the β key check of run 118 are the abstract ones
    at [mvp_lead_cvic cvl Σ]; the key check implies the abstract one at
    any late-field check. *)
Lemma mvp_blead_gb_cvx cvl Σ target k cmd :
  mvp_blead_gb (mvp_lead_cvic cvl Σ) target k cmd = mvp_blead_cvxb cvl Σ target k cmd.
Proof. reflexivity. Qed.

Lemma mvp_beta_key_okb_wylx_g_of_x cvl lsc ue Σ target md alt fd m cd k cmd :
  mvp_beta_key_okb_wylx cvl ue Σ target md alt fd m cd k cmd = true ->
  mvp_beta_key_okb_wylx_g (mvp_lead_cvic cvl Σ) lsc ue Σ target md alt fd m cd k cmd = true.
Proof.
  rw /mvp_beta_key_okb_wylx /mvp_beta_key_okb_wylx_g /mvp_beta_key_okb_wylr /mvp_beta_key_okb_wylr_g.
  destruct (mvp_beta_key_okb_wyl ue Σ target md true alt fd m cd k cmd); [done|].
  destruct (mvp_ctors_allb cmd _) eqn:e1; [|discriminate].
  rw (mvp_late_lt_allb lsc _ _ _ _ _ _ _ _ _ _ e1). exact id.
Qed.

(** Run 136 (in-place weakening): the part of the indexed check read by
    the environment section below, the index telescopes are assumptions.
    Implied by [mvp_indexed_capb] ([mvp_indexed_capb_asmb]) and by its late
    twin [mvp_indexed_capb3] (NestedMvpIndexed3.v). *)
Definition mvp_indexed_asmb (orc' : mvp_orc) (hxf' : mvp_hxf) (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb is_assumption b.(ind_indices)) md.(ind_bodies).

Lemma mvp_indexed_asmb_spec o x md : mvp_indexed_asmb o x md -> forall b, In b md.(ind_bodies) ->
  forallb is_assumption b.(ind_indices).
Proof. move=> /forallb_forall h b hb. exact (h b hb). Qed.

Lemma mvp_indexed_capb_asmb Σ kn target md : mvp_indexed_capb Σ kn target md -> mvp_indexed_asmb orc hxf md.
Proof. intros h. apply/forallb_forall => b hb. exact (mvp_indexed_capb_assumptions _ _ _ _ h b hb). Qed.

Section Env.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).

Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
(* Run 60 (decision F stage 3): the compiled block is generic in its copy
   list [cps]; [mvp_compile] is the instance [cps := mvp_copies] (by
   unfolding), [mvp_compile_born] the instance [cps := mvp_copies_born]. *)
Context (cps : list nested_body_view).
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals Σ0.(declarations) kn target md) cps.
Let Σs := arities_env Σ kn md.
Let Σt := arities_env Σ target mt.
Let sw := mvp_swap kn target.
Local Abbreviation rn := (nested_map_names sw).

Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_asmb orc hxf md).
(* Run 60: the copy list keeps the arity of every old copy (it may change
   their constructors and append copies). *)
Context (hcps0 : md.(ind_bodies) = [] -> cps = [])
  (hcpsa : forall i v, nth_error (mvp_copies Σ0.(declarations) kn target md) i = Some v ->
     ∑ v', (nth_error cps i = Some v') × (mvp_varity v' = mvp_varity v)).

(** The originals of the generic block (as [mvp_compile_original_body]). *)
Lemma mvp_mt_original_body i b : nth_error md.(ind_bodies) i = Some b ->
  nth_error mt.(ind_bodies) i = Some (nested_declaration_body target (mvp_instance md)
    #|mvp_originals Σ0.(declarations) kn target md| (mvp_params md) i (mvp_original_body Σ0.(declarations) kn target md b)).
Proof.
  intros hb. cbn [mt nested_declaration_block ind_bodies]. rw nth_error_mapi nth_error_app_lt.
  { rw /mvp_originals length_map. now apply nth_error_Some_length in hb. }
  rw /mvp_originals nth_error_map hb. reflexivity.
Qed.

(** A body of [mvp_compile] has a body of the generic block at the same
    position with the same sort and indices. *)
Lemma mvp_mt_old_body i b : nth_error (mvp_compile Σ0.(declarations) kn target md).(ind_bodies) i = Some b ->
  ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)).
Proof.
  cbn [mt mvp_compile nested_declaration_block ind_bodies]. rw !nth_error_mapi.
  destruct (i <? #|mvp_originals Σ0.(declarations) kn target md|) eqn:hl; [apply Nat.ltb_lt in hl|apply Nat.ltb_ge in hl].
  - rw !nth_error_app_lt //. destruct nth_error; cbn; [|discriminate]. intros [= <-].
    eexists; split; [reflexivity|split; reflexivity].
  - rw !nth_error_app_ge //. destruct (nth_error (mvp_copies _ _ _ _) _) as [v|] eqn:e; cbn; [|discriminate].
    intros [= <-]. destruct (hcpsa _ _ e) as [v' [e' ha]]. rw e'. cbn.
    eexists; split; [reflexivity|]. move: ha. rw /mvp_varity. intros [= e1 e2 e3].
    cbn [nested_declaration_body ind_sort ind_indices]. rw /nested_body_indices e1 e2 e3. split; reflexivity.
Qed.

Lemma mvp_wf_source : wf Σs.1.
Proof.
  (* Run 125 (c4): generalise before destructing [Σ0], so that the proof
     does not capture the section hypotheses that mention [Σ0] (in
     particular [hcpsa]). *)
  move: wfΣ0 fkn hud onI. rw /Σs /Σ /univs. clear.
  destruct Σ0 as [u d r] eqn:e0. intros [hu hd] fkn' hud' onI'.
  exact (wf_arities_env (unbox hu) hd fkn' hud' onI').
Qed.

(** Run 9, stage 3.  The body of a typed lambda is typed; by induction on
    the derivation, with no well-formedness hypothesis on the environment. *)
Lemma mvp_lambda_body_typed (Σ' : global_env_ext) Γ l T : Σ' ;;; Γ |- l : T ->
  forall na sA sS A B t, l = tLambda na sA sS A B t -> ∑ B', Σ' ;;; Γ ,, vass na sA A |- t : B'.
Proof.
  induction 1; intros na0 sA0 sS0 A0 B0 t0 elam; try discriminate.
  all: try (injection elam as -> -> -> -> -> ->; eexists; eassumption).
  all: eauto.
Qed.

(** D1 (run 37): the body of a typed lift is typed. *)
Lemma mvp_up_body_typed (Σ' : global_env_ext) Γ l T : Σ' ;;; Γ |- l : T ->
  forall s s' b, l = tUp s s' b -> ∑ T', Σ' ;;; Γ |- b : T'.
Proof.
  induction 1; intros s0 s0' b0 eup; try discriminate.
  all: try (injection eup as -> -> ->; eexists; eassumption).
  all: eauto.
Qed.

Lemma mvp_strip_up_typed (Σ' : global_env_ext) Γ a T : Σ' ;;; Γ |- a : T -> ∑ T', Σ' ;;; Γ |- mvp_strip_up a : T'.
Proof.
  induction a in T |- *; intros h; try (exists T; exact h).
  destruct (mvp_up_body_typed _ _ _ _ h _ _ _ eq_refl) as [T' h']. exact (IHa _ h').
Qed.

Lemma lookup_env_fresh k : fresh_global k Σ0.(declarations) -> lookup_env Σ0 k = None.
Proof.
  intros h. apply lookup_global_None. intros hin. apply in_map_iff in hin as [[k' d] [e hin]].
  cbn in e. subst k'. eapply Forall_forall in h; [|exact hin]. cbn in h. now apply h.
Qed.

Lemma mvp_swap_fixes : fixes_names Σ0 sw.
Proof.
  intros k hk. rw /sw /mvp_swap.
  destruct (eqb_spec k kn) as [->|]; [now rw lookup_env_fresh in hk|].
  destruct (eqb_spec k target) as [->|]; [now rw lookup_env_fresh in hk|]. reflexivity.
Qed.

Lemma mvp_params_wf : wf_local Σ md.(ind_params).
Proof. exact (onParams onI). Qed.

Lemma mvp_params_closed : closed_ctx md.(ind_params).
Proof. exact (closed_wf_local (Σ := Σ) wfΣ0 mvp_params_wf). Qed.

Lemma mvp_params_fixed : map_context rn md.(ind_params) = md.(ind_params).
Proof. exact (env_prop_wf_local fixed_env_prop Σ wfΣ0 _ mvp_params_wf sw mvp_swap_fixes). Qed.

Lemma mvp_params_assumption : assumption_context md.(ind_params).
Proof.
  move: hpa. clear. induction (ind_params md) as [|[na [b|] T s] Δ IH]; cbn; [constructor|discriminate|].
  intros h. constructor. now apply IH.
Qed.

Lemma mvp_params_context : nested_binders_context (mvp_params md) = md.(ind_params).
Proof.
  rw /nested_binders_context /mvp_params map_rev List.rev_involutive map_map.
  move: hpa. clear. induction (ind_params md) as [|[na [b|] T s] Δ IH]; cbn; [reflexivity|discriminate|].
  intros h. now rw IH.
Qed.
Lemma mvp_block : md.(ind_finite) = Finite /\ md.(ind_variance) = None /\
  md.(ind_npars_rec) = #|md.(ind_params)|.
Proof. exact (proj1 (mvp_block_okb_spec md) hblk). Qed.

Lemma mvp_rename_fixes : fixes_names Σ0 (mvp_rename kn target).
Proof.
  intros k hk. rw /mvp_rename.
  destruct (eqb_spec k kn) as [->|]; [now rw lookup_env_fresh in hk|reflexivity].
Qed.

(** G4: the index telescope of a source body is well formed after the
    parameters, so it is fixed by both renamings. *)
Lemma mvp_indices_wf i b : nth_error md.(ind_bodies) i = Some b -> wf_local Σ (md.(ind_params) ,,, b.(ind_indices)).
Proof.
  intros hb. pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives onI) hb) as ob.
  destruct (onArity ob) as [_ [s' [ht _]]]. rw (ind_arity_eq ob) in ht.
  have [T1 h1] := PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σ) (wfΣ := wfΣ0) _ [] _ _ _ ht.
  have h2 := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (Σ := Σ) (wfΣ := wfΣ0) _ _ _ _ _ h1.
  by rw app_context_nil_l in h2.
Qed.

Lemma mvp_app_eq_len {A} (l1 l2 m1 m2 : list A) : #|l1| = #|l2| -> l1 ++ m1 = l2 ++ m2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH] in l2 |- *; destruct l2 as [|y l2]; cbn; try discriminate; [reflexivity|].
  intros hl e. injection e as -> e. f_equal. apply IH; [lia|exact e].
Qed.

Lemma mvp_indices_fixed_by f i b : fixes_names Σ0 f -> nth_error md.(ind_bodies) i = Some b ->
  map_context (nested_map_names f) b.(ind_indices) = b.(ind_indices).
Proof.
  intros hf hb. have h := env_prop_wf_local fixed_env_prop Σ wfΣ0 _ (mvp_indices_wf _ _ hb) f hf.
  rw /app_context /map_context map_app in h.
  refine (mvp_app_eq_len _ _ _ _ _ h). now rw length_map.
Qed.

Lemma mvp_indices_fixed i b : nth_error md.(ind_bodies) i = Some b -> map_context rn b.(ind_indices) = b.(ind_indices).
Proof. exact (mvp_indices_fixed_by sw i b mvp_swap_fixes). Qed.

(** The compiled original carries the (renamed, hence unchanged) source
    index telescope. *)
Lemma mvp_original_body_indices i b : nth_error md.(ind_bodies) i = Some b ->
  nested_body_indices (mvp_original_body Σ0.(declarations) kn target md b) = b.(ind_indices).
Proof.
  intros hb. have ha := mvp_indexed_asmb_spec _ _ _ hidx b (nth_error_In _ _ hb).
  rw -(mvp_indices_fixed_by _ _ _ mvp_rename_fixes hb).
  rw /nested_body_indices /= /mvp_original_indices /nested_binders_context map_rev List.rev_involutive map_map.
  move: ha. clear. induction (ind_indices b) as [|[na [bd|] T s] Δ IH]; cbn; [reflexivity|discriminate|].
  intros h. now rw IH.
Qed.

Lemma mvp_npars_eq : md.(ind_npars) = #|md.(ind_params)|.
Proof.
  pose proof (onNparsRec onI). pose proof (onNpars onI).
  pose proof (context_assumptions_length_bound md.(ind_params)). pose proof mvp_block. lia.
Qed.

Lemma mvp_source_body i b : nth_error md.(ind_bodies) i = Some b ->
  on_ind_body (lift_typing typing) Σ kn md i b.
Proof. intros hb. exact (Alli_nth_error _ _ _ _ _ _ (onInductives onI) hb). Qed.

Lemma mvp_rename_arities : rename_mib_agree sw (arities_decl md) (arities_decl mt).
Proof.
  destruct mvp_block as (hf & hv & hr).
  split; cbn [arities_decl ind_finite ind_npars ind_npars_rec ind_params ind_universes ind_variance ind_bodies
    mt mvp_compile nested_declaration_block].
  - now rw hf.
  - rw /mvp_params List.length_rev length_map. now rw mvp_npars_eq.
  - rw /mvp_params List.length_rev length_map. now rw hr.
  - rw mvp_params_context. exact (eq_sym mvp_params_fixed).
  - reflexivity.
  - reflexivity.
  - intros i b. rw nth_error_map. destruct (nth_error (ind_bodies md) i) as [b0|] eqn:hb; [|discriminate].
    intros [= <-]. rw nth_error_map.
    have hc := mvp_mt_original_body _ _ hb.
    cbn [mt nested_declaration_block ind_bodies] in hc. rw hc. cbn [option_map].
    pose proof (mvp_source_body _ _ hb) as ob. have hfx := mvp_indices_fixed _ _ hb.
    have hbi := mvp_original_body_indices _ _ hb.
    rw /arities_body /rename_oib. f_equal. f_equal.
    + transitivity (ind_indices b0); [exact hbi|exact (eq_sym hfx)].
    + rw nested_declaration_body_arity (ind_arity_eq ob) hbi.
      rw !rn_it_mkProd_or_LetIn mvp_params_context hfx.
      cbn. f_equal. exact (eq_sym mvp_params_fixed).
    + rw nested_declaration_body_sort (ind_type_sort_eq ob) hbi.
      rw mvp_params_context. reflexivity.
Qed.
Lemma mvp_swap_kn : sw kn = target.
Proof. by rw /sw /mvp_swap eqb_refl. Qed.

Lemma mvp_swap_to_target k : sw k = target -> k = kn.
Proof. intros h. apply (mvp_swap_injective kn target). fold sw. now rw h mvp_swap_kn. Qed.

Lemma mvp_lookup_target : lookup_env Σ0 target = None.
Proof. exact (lookup_env_fresh _ ftg). Qed.

Lemma mvp_rename_base : rename_agree sw Σ0 Σ0.
Proof.
  apply fresh_rename_agree; [exact wfΣ0|]. intros k hk. rw /sw /mvp_swap in hk.
  destruct (eqb_spec k kn) as [e|]; [subst k; exact (lookup_env_fresh _ fkn)|].
  destruct (eqb_spec k target) as [e|]; [subst k; exact mvp_lookup_target|congruence].
Qed.

Lemma mvp_agree : rename_agree sw Σs.1 Σt.1.
Proof.
  exact (rename_agree_arities_env sw Σ Σ0 kn target md mt mvp_rename_base mvp_swap_kn mvp_lookup_target
    mvp_rename_arities).
Qed.

Lemma mvp_prefix_agree : forall k m m', lookup_env Σs.1 k = Some (InductiveDecl m) ->
  lookup_env Σt.1 (sw k) = Some (InductiveDecl m') -> uniform_prefix (sw k) m' = uniform_prefix k m.
Proof.
  apply (prefix_agree_arities_env sw Σ0 Σ0 kn target md mt).
  - apply prefix_agree_on_fixed. intros k m h. split; [|exact h].
    apply mvp_swap_fixes. now rw h.
  - exact mvp_swap_kn.
  - exact mvp_swap_to_target.
  - exact (rma_npars _ _ _ mvp_rename_arities).
Qed.

Lemma mvp_rec_agree : rename_rec_agree sw Σs.1 Σt.1.
Proof.
  apply (rename_rec_agree_arities sw Σ0 kn target md mt mvp_swap_fixes mvp_swap_kn mvp_swap_to_target).
  - intros hb. rw /mt /nested_declaration_block /= /mvp_originals hb (hcps0 hb).
    reflexivity.
  - exact (rma_finite _ _ _ mvp_rename_arities).
Qed.

Lemma mvp_fresh_target : NoDup (map fst Σt.1.(declarations)).
Proof.
  cbn. constructor.
  - intros hin. apply in_map_iff in hin as [[k' d] [e hin]]. cbn in e. subst k'.
    eapply Forall_forall in ftg; [|exact hin]. now apply ftg.
  - exact (NoDup_on_global_decls _ _ _ _ wfΣ0.2).
Qed.

Lemma mvp_typing_swap Γ t T : Σs ⨾ Γ ⊢ t : T -> Σt ⨾ nested_map_context sw Γ ⊢ rn t : rn T.
Proof.
  exact (typing_rename_inductives sw Σs.1 univs Σt.1 mvp_agree (mvp_swap_injective kn target)
    mvp_prefix_agree mvp_rec_agree mvp_fresh_target Γ t T).
Qed.

Lemma mvp_lift_typing_swap Γ j : lift_typing typing Σs Γ j ->
  lift_typing typing Σt (nested_map_context sw Γ) (judgment_map rn j).
Proof.
  intros h. apply (lt_rn sw Σs.1 univs Σt.1).
  eapply lift_typing_impl; [exact h|]. intros t T ht. exact (ht, mvp_typing_swap _ _ _ ht).
Qed.

Lemma mvp_wf_local_swap Γ : wf_local Σs Γ -> wf_local Σt (nested_map_context sw Γ).
Proof.
  exact (wf_local_rename_inductives sw Σs.1 univs Σt.1 mvp_agree (mvp_swap_injective kn target)
    mvp_prefix_agree mvp_rec_agree mvp_fresh_target Γ).
Qed.
(** *** Universes: the abstract instance acts as the identity *)

Local Abbreviation uabs := (abstract_ind_instance mt).

Lemma mvp_wf_ext_wk : wf_ext_wk Σ.
Proof.
  split; [exact wfΣ0|]. cbn. move: hud. rw /univs. case: (ind_universes md) => [|ctx] h.
  - intros x hx. cbn in hx. now apply UnivConstraintSet.empty_spec in hx.
  - exact (on_udecl_on_udecl_prop Σ0 ctx h).
Qed.

Lemma mvp_sort_id s : wf_sort Σ s -> s@[uabs] = s.
Proof. intros h. exact (abstract_sort_identity Σ s mvp_wf_ext_wk h). Qed.

Lemma mvp_params_inst : md.(ind_params)@[uabs] = md.(ind_params).
Proof. exact (abstract_typed_context_identity Σ _ mvp_wf_ext_wk mvp_params_wf). Qed.

(** G7a: the index telescope of a source body is fixed by the abstract
    instance, and closed over the parameters. *)
Lemma mvp_indices_inst i b : nth_error md.(ind_bodies) i = Some b -> subst_instance uabs b.(ind_indices) = b.(ind_indices).
Proof.
  intros hb. have h := abstract_typed_context_identity Σ _ mvp_wf_ext_wk (mvp_indices_wf _ _ hb).
  rw subst_instance_app_ctx mvp_params_inst /app_context in h. exact (app_inv_tail _ _ _ (h _ _)).
Qed.

Lemma mvp_indices_closed i b : nth_error md.(ind_bodies) i = Some b -> closedn_ctx #|md.(ind_params)| b.(ind_indices).
Proof.
  intros hb. have h := closed_wf_local (Σ := Σ) wfΣ0 (mvp_indices_wf _ _ hb).
  rw closedn_ctx_app in h. exact (proj2 (andb_prop _ _ h)).
Qed.

Lemma mvp_consistent : consistent_instance_ext Σt mt.(ind_universes) uabs.
Proof. exact (abstract_instance_consistent Σ mvp_wf_ext_wk). Qed.

Lemma mvp_target_declared j b : nth_error mt.(ind_bodies) j = Some b ->
  declared_inductive Σt (mkInd target j) (arities_decl mt) (arities_body b).
Proof.
  intros h. split.
  - rw /declared_minductive /lookup_env /=. now left.
  - cbn. rw nth_error_map h. reflexivity.
Qed.

Lemma mvp_params_len : #|mvp_params md| = #|md.(ind_params)|.
Proof. by rw /mvp_params List.length_rev length_map. Qed.

Lemma mvp_type_ind Ξ j b : nth_error mt.(ind_bodies) j = Some b -> b.(ind_indices) = [] ->
  wf_sort Σ b.(ind_sort) -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
  Σt ⨾ md.(ind_params) ,,, Ξ ⊢ tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ|) : tSort b.(ind_sort).
Proof.
  intros hb hi hs hw.
  have hci : ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) (mvp_params_at #|md.(ind_params)| #|Ξ|)
    (List.rev (ind_telescope (arities_decl mt) (arities_body b) uabs)).
  { rw /ind_telescope. cbn [arities_decl arities_body ind_params ind_indices].
    rw hi. change (ind_params mt) with (nested_binders_context (mvp_params md)).
    rw mvp_params_context /app_context app_nil_l mvp_params_inst.
    have e := nested_binders_extended (mvp_params md) #|Ξ|. rw mvp_params_context mvp_params_len in e.
    rw -e. exact (ctx_inst_params Σt _ _ mvp_params_assumption mvp_params_closed hw). }
  have ht := type_Ind Σt _ (mkInd target j) uabs _ _ _ hw (mvp_target_declared _ _ hb) mvp_consistent hci.
  change (ind_sort (arities_body b)) with (ind_sort b) in ht. now rw mvp_sort_id in ht.
Qed.

(** Indexed version: the index arguments instantiate the (universe-instantiated)
    index telescope after the parameters. *)
Lemma mvp_type_iind Ξ j b idx : nth_error mt.(ind_bodies) j = Some b ->
  wf_sort Σ b.(ind_sort) -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
  ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) idx
    (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|Ξ|)) 0 (List.rev b.(ind_indices)@[uabs])) ->
  Σt ⨾ md.(ind_params) ,,, Ξ ⊢ tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ| ++ idx) : tSort b.(ind_sort).
Proof.
  intros hb hs hw hix.
  have hpar : ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) (mvp_params_at #|md.(ind_params)| #|Ξ|)
    (List.rev (subst_instance uabs md.(ind_params))).
  { rw mvp_params_inst.
    have e := nested_binders_extended (mvp_params md) #|Ξ|. rw mvp_params_context mvp_params_len in e.
    rw -e. exact (ctx_inst_params Σt _ _ mvp_params_assumption mvp_params_closed hw). }
  have hci : ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) (mvp_params_at #|md.(ind_params)| #|Ξ| ++ idx)
    (List.rev (ind_telescope (arities_decl mt) (arities_body b) uabs)).
  { rw /ind_telescope. cbn [arities_decl arities_body ind_params ind_indices].
    change (ind_params mt) with (nested_binders_context (mvp_params md)).
    rw mvp_params_context subst_instance_app_ctx /app_context List.rev_app_distr.
    apply ctx_inst_join; [exact hpar|exact hix|].
    rw mvp_params_inst. exact (assumption_context_rev_In _ mvp_params_assumption). }
  have ht := type_Ind Σt _ (mkInd target j) uabs _ _ _ hw (mvp_target_declared _ _ hb) mvp_consistent hci.
  change (ind_sort (arities_body b)) with (ind_sort b) in ht. now rw mvp_sort_id in ht.
Qed.

(** Run 60: the same read off a body of [mvp_compile] (the generic block
    keeps its sort and indices, [mvp_mt_old_body]). *)
Lemma mvp_type_ind_old Ξ j b : nth_error (mvp_compile Σ0.(declarations) kn target md).(ind_bodies) j = Some b -> b.(ind_indices) = [] ->
  wf_sort Σ b.(ind_sort) -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
  Σt ⨾ md.(ind_params) ,,, Ξ ⊢ tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ|) : tSort b.(ind_sort).
Proof.
  intros hb. have [bm [hbm [es ei]]] := mvp_mt_old_body _ _ hb. rw -es -ei. exact (mvp_type_ind Ξ j bm hbm).
Qed.

Lemma mvp_type_iind_old Ξ j b idx : nth_error (mvp_compile Σ0.(declarations) kn target md).(ind_bodies) j = Some b ->
  wf_sort Σ b.(ind_sort) -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
  ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) idx
    (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|Ξ|)) 0 (List.rev (subst_instance uabs b.(ind_indices)))) ->
  Σt ⨾ md.(ind_params) ,,, Ξ ⊢ tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ| ++ idx) : tSort b.(ind_sort).
Proof.
  intros hb. have [bm [hbm [es ei]]] := mvp_mt_old_body _ _ hb. rw -es -ei. exact (mvp_type_iind Ξ j bm idx hbm).
Qed.

Lemma mvp_wf_sort_source Γ T s : Σs ⨾ Γ ⊢ T : tSort s -> wf_sort Σ s.
Proof. intros h. exact (typing_wf_sort mvp_wf_source h). Qed.

Lemma mvp_fixes_target_kn : fixes_names Σs.1 (fun k => if k == target then kn else k).
Proof.
  intros k hk. destruct (eqb_spec k target) as [e|]; [|reflexivity]. subst k. exfalso. apply hk.
  rw /lookup_env /=. destruct (eqb_spec target kn) as [e|_]; [congruence|].
  exact mvp_lookup_target.
Qed.

Lemma mvp_field_rename Γ t s : Σs ⨾ Γ ⊢ t : tSort s ->
  nested_map_names (mvp_rename kn target) t = rn t.
Proof.
  intros h. symmetry. apply mvp_swap_rename.
  exact (proj1 (typing_fixed Σs Γ t (tSort s) _ mvp_wf_source h mvp_fixes_target_kn)).
Qed.

Lemma mvp_params_app Ξ : nested_map_context sw (md.(ind_params) ,,, Ξ) = md.(ind_params) ,,, nested_map_context sw Ξ.
Proof.
  rw /app_context /nested_map_context /map_context map_app. f_equal. exact mvp_params_fixed.
Qed.
Lemma mvp_body_sort_wf i b : nth_error md.(ind_bodies) i = Some b -> wf_sort Σ b.(ind_sort).
Proof.
  intros hb. pose proof (mvp_source_body _ _ hb) as ob.
  destruct (onArity ob) as [_ [s' [ht _]]].
  have hu : is_true (wf_universes Σ (ind_type b)) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ) wfΣ0 ht))).
  rw (ind_arity_eq ob) in hu. destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu)) as [_ hu'].
  clear hu. rename hu' into hu.
  have [_ hu'] := andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu). cbn in hu'.
  now apply/wf_sort_reflect.
Qed.

Lemma mvp_params_wf_target : wf_local Σt md.(ind_params).
Proof.
  have h := PCUICWeakeningEnvTyp.weaken_wf_local Σ Σs.1 _ wfΣ0 (nested_arities_extends Σ kn md) mvp_wf_source mvp_params_wf.
  have h' := mvp_wf_local_swap _ (h gcc). rw /nested_map_context mvp_params_fixed in h'. exact h'.
Qed.

Local Abbreviation D := Σ0.(declarations).
Local Abbreviation o := #|mvp_originals D kn target md|.

Lemma mvp_params_wf_src : wf_local Σs md.(ind_params).
Proof.
  exact (PCUICWeakeningEnvTyp.weaken_wf_local Σ Σs.1 _ wfΣ0 (nested_arities_extends Σ kn md) mvp_wf_source mvp_params_wf).
Qed.

Lemma mvp_src_oki_sound ud u : mvp_src_oki md ud u -> consistent_instance_ext Σs ud u.
Proof.
  rw /mvp_src_oki. exact (mvp_mono_inst_sound Σs ud u).
Qed.

(** *** G4: typing facts of the source constructor conclusion *)

Lemma mvp_concl_typed i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  Σs ⨾ md.(ind_params) ,,, c.(cstr_args) ⊢ cstr_concl kn md i c : tSort b.(ind_sort).
Proof.
  intros hb hj.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  destruct (on_ctype oc) as [_ [s' [ht _]]]. rw (cstr_eq oc) in ht.
  have [T1 h1] := PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σs) (wfΣ := mvp_wf_source) _ [] _ _ _ ht.
  have [T2 h2] := PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σs) (wfΣ := mvp_wf_source) _ _ _ _ _ h1.
  rw app_context_nil_l in h2. rw /cstr_concl in h2 |- *.
  destruct (PCUICAlphaAdmissible.inversion_tInd h2) as (mdecl & idecl & hw & hd & hcons & hci).
  have hd' : declared_inductive Σs (mkInd kn i) (arities_decl md) (arities_body b).
  { split; [rw /declared_minductive /=; now left|]. cbn. rw nth_error_map hb. reflexivity. }
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := mvp_wf_source) hd') (declared_inductive_to_gen (wfΣ := mvp_wf_source) hd)) as [-> ->].
  have ht' := type_Ind Σs _ (mkInd kn i) _ _ _ _ hw hd' hcons hci.
  change (ind_sort (arities_body b)) with (ind_sort b) in ht'.
  change (abstract_ind_instance md) with uabs in ht' |- *.
  rw (mvp_sort_id _ (mvp_body_sort_wf _ _ hb)) in ht'. exact ht'.
Qed.

Lemma mvp_app_eq_len_r {A} (l1 l2 m1 m2 : list A) : #|l1| = #|l2| -> l1 ++ m1 = l2 ++ m2 -> m1 = m2.
Proof. intros hl e. have e1 := mvp_app_eq_len _ _ _ _ hl e. subst l2. exact (app_inv_head _ _ _ e). Qed.

Lemma mvp_cindices_rename i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  map (nested_map_names (mvp_rename kn target)) c.(cstr_indices) = map rn c.(cstr_indices).
Proof.
  intros hb hj. have h := mvp_field_rename _ _ _ (mvp_concl_typed _ _ _ _ hb hj).
  unfold cstr_concl in h. cbn [nested_map_names] in h.
  have h' := f_equal (fun t => match t with tInd _ _ a => a | _ => [] end) h.
  cbn beta iota in h'. rw !map_app in h'.
  refine (mvp_app_eq_len_r _ _ _ _ _ h'). now rw !length_map.
Qed.

Lemma mvp_args_rename i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  forall d, In d (List.rev c.(cstr_args)) -> nested_map_names (mvp_rename kn target) d.(decl_type) = rn d.(decl_type).
Proof.
  intros hb hj d hd.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  have hcI := nth_error_In _ _ hj. have hbI := nth_error_In _ _ hb.
  move: hsrc => /forallb_forall /(_ b hbI) /andP [_ /forallb_forall /(_ c hcI) /andP [hnd _]].
  have hbody := assumption_fields_none _ hnd.
  destruct (in_split _ _ hd) as (Ξ1 & Ξ2 & e).
  have hT := sorts_local_ctx_nth _ _ _ _ _ (on_cargs oc) Ξ1 d Ξ2 e (hbody d hd).
  destruct hT as [_ [s' [hty _]]]. exact (mvp_field_rename _ _ _ hty).
Qed.

(** Before the first genuine occurrence, the compiled fields are the
    swapped source fields. *)
Lemma mvp_leading_fields (A : context) g res q :
  (forall d, In d A -> nested_map_names (mvp_rename kn target) d.(decl_type) = rn d.(decl_type)) ->
  q + #|A| <= g ->
  nested_constructor_fields target uabs o (mvp_fields (mvp_original_field D kn target md g) q A res) =
  map (fun d => vass d.(decl_name) d.(decl_sort) (rn d.(decl_type))) A.
Proof.
  induction A as [|d A IH] in q |- *; intros hr hle; cbn [mvp_fields nested_constructor_fields map]; [reflexivity|].
  f_equal.
  - destruct (mvp_occurrence D kn target md g q d.(decl_type)) as [ik|] eqn:ho.
    + exfalso. have [_ h] := mvp_occurrence_some _ _ _ _ _ _ _ ho. cbn in hle. lia.
    + rw /mvp_original_field ho. change (abstract_ind_instance mt) with (mvp_instance md).
      rw mvp_view_of_term_target. f_equal. apply hr. now left.
  - apply IH; [intros d' hd'; apply hr; now right|cbn in hle; lia].
Qed.

(** G7e (E4): the sort annotations of the fields before the first genuine
    occurrence are unchanged, and a changed annotation has the relevance of
    the source one. *)
Lemma mvp_orig_sorts_lead g q (A : context) : q + #|A| <= g -> mvp_orig_sorts D kn target md g q A = A.
Proof.
  induction A as [|d A IH] in q |- *; intros hle; cbn; [reflexivity|]. rw IH; [cbn in hle; lia|]. f_equal.
  rw /mvp_orig_sort. destruct (mvp_occurrence D kn target md g q d.(decl_type)) as [[ind k]|] eqn:ho; [|apply mvp_set_sort_id].
  exfalso. have [_ h] := mvp_occurrence_some _ _ _ _ _ _ _ ho. cbn in hle. lia.
Qed.

Lemma mvp_orig_sort_relevance g q d :
  relevance_of_sort (mvp_orig_sort D kn target md g q d) = relevance_of_sort d.(decl_sort).
Proof.
  rw /mvp_orig_sort. destruct (mvp_occurrence D kn target md g q d.(decl_type)) as [[ind k]|]; [|reflexivity].
  destruct (mvp_container D k); [|reflexivity]. apply mvp_cap_sort_relevance.
Qed.

Lemma mvp_assumption_swap (Γ : context) : (forall d, In d Γ -> d.(decl_body) = None) ->
  map (fun d => vass d.(decl_name) d.(decl_sort) (rn d.(decl_type))) Γ = nested_map_context sw Γ.
Proof.
  induction Γ as [|[na [bd|] T sd] Γ IH]; cbn; intros h; [reflexivity| |].
  - now specialize (h _ (or_introl eq_refl)).
  - f_equal. apply IH. intros d hd. apply h. now right.
Qed.

(** For a constructor without genuine occurrence, the compiled field
    context is the swapped source field context. *)
Lemma mvp_original_fields_swap i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  #|c.(cstr_args)| <= mvp_first_occ D kn (List.rev c.(cstr_args)) ->
  List.rev (nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2) =
  nested_map_context sw c.(cstr_args).
Proof.
  intros hb hj hle. cbn [snd mvp_original_constructor].
  rw mvp_orig_sorts_lead; [rw List.length_rev; lia|].
  rw (mvp_leading_fields _ _ _ _ (mvp_args_rename _ _ _ _ hb hj)); [rw List.length_rev; cbn; lia|].
  rw map_rev List.rev_involutive. apply mvp_assumption_swap.
  have hcI := nth_error_In _ _ hj. have hbI := nth_error_In _ _ hb.
  move: hsrc => /forallb_forall /(_ b hbI) /andP [_ /forallb_forall /(_ c hcI) /andP [hnd _]].
  intros d hd. apply (assumption_fields_none _ hnd). now apply (in_rev (cstr_args c)) in hd.
Qed.

(** G7a: the compiled fields before the first genuine occurrence are the
    swapped source fields, whatever follows them. *)
Lemma mvp_leading_fields_app (A1 A2 : context) g res q :
  (forall d, In d A1 -> nested_map_names (mvp_rename kn target) d.(decl_type) = rn d.(decl_type)) ->
  q + #|A1| <= g ->
  nested_constructor_fields target uabs o (mvp_fields (mvp_original_field D kn target md g) q (A1 ++ A2) res) =
  map (fun d => vass d.(decl_name) d.(decl_sort) (rn d.(decl_type))) A1 ++
  nested_constructor_fields target uabs o (mvp_fields (mvp_original_field D kn target md g) (q + #|A1|) A2 res).
Proof.
  induction A1 as [|d A1 IH] in q |- *; intros hr hle; cbn [app mvp_fields nested_constructor_fields map length].
  - by rw Nat.add_0_r.
  - have -> : q + S #|A1| = S q + #|A1| by lia. f_equal.
    + destruct (mvp_occurrence D kn target md g q d.(decl_type)) as [ik|] eqn:ho.
      * exfalso. have [_ h] := mvp_occurrence_some _ _ _ _ _ _ _ ho. cbn in hle. lia.
      * rw /mvp_original_field ho. change (abstract_ind_instance mt) with (mvp_instance md).
        rw mvp_view_of_term_target. f_equal. apply hr. now left.
    + apply IH; [intros d' hd'; apply hr; now right|cbn in hle; lia].
Qed.

Lemma mvp_fields_fields_length f q (L : context) res :
  #|nested_constructor_fields target uabs o (mvp_fields f q L res)| = #|L|.
Proof. induction L in q |- *; cbn; [reflexivity|]. now rw IHL. Qed.

Lemma mvp_original_fields_length c :
  #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| = #|c.(cstr_args)|.
Proof. cbn [snd mvp_original_constructor]. by rw mvp_fields_fields_length mvp_orig_sorts_length List.length_rev. Qed.

(** G7a: the compiled field context of an original constructor ends with
    the swapped leading source fields. *)
Lemma mvp_original_fields_prefix i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  mvp_first_occ D kn (List.rev c.(cstr_args)) <= #|c.(cstr_args)| ->
  ∑ Ξr, List.rev (nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2) =
      Ξr ++ nested_map_context sw (List.rev (firstn (mvp_first_occ D kn (List.rev c.(cstr_args))) (List.rev c.(cstr_args)))) ×
    #|Ξr| = #|c.(cstr_args)| - mvp_first_occ D kn (List.rev c.(cstr_args)).
Proof.
  intros hb hj. cbn [snd mvp_original_constructor].
  set (A := List.rev c.(cstr_args)). set (g := mvp_first_occ D kn A). intros hle.
  have hlA : #|A| = #|c.(cstr_args)| by rw /A List.length_rev.
  have hin : forall d, In d (firstn g A) -> In d A.
  { intros d hd. rw -(firstn_skipn g A). apply in_or_app. now left. }
  have eA : mvp_orig_sorts D kn target md g 0 A = firstn g A ++ mvp_orig_sorts D kn target md g g (skipn g A).
  { rw -{1}(firstn_skipn g A) mvp_orig_sorts_app mvp_orig_sorts_lead; [rw List.length_firstn; lia|].
    cbn. rw List.length_firstn. do 2 f_equal. lia. }
  rw eA.
  rw (mvp_leading_fields_app _ _ _ _ 0).
  - intros d hd. exact (mvp_args_rename _ _ _ _ hb hj d (hin d hd)).
  - rw List.length_firstn. lia.
  - rw List.rev_app_distr. eexists. split; [f_equal|].
    + rw -map_rev. apply mvp_assumption_swap.
      have hcI := nth_error_In _ _ hj. have hbI := nth_error_In _ _ hb.
      move: hsrc => /forallb_forall /(_ b hbI) /andP [_ /forallb_forall /(_ c hcI) /andP [hnd _]].
      intros d hd. apply (assumption_fields_none _ hnd). apply hin. now apply in_rev.
    + rw List.length_rev mvp_fields_fields_length mvp_orig_sorts_length length_skipn. lia.
Qed.

(** G7a: the leading source fields are well formed in the source arities
    environment. *)
Lemma mvp_lead_wf_src i b j c g : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  wf_local Σs (md.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))).
Proof.
  intros hb hj. have hwl := typing_wf_local (mvp_concl_typed _ _ _ _ hb hj).
  rw -(List.rev_involutive (cstr_args c)) -{1}(firstn_skipn g (List.rev (cstr_args c))) List.rev_app_distr in hwl.
  rw /app_context -app_assoc in hwl. exact (wf_local_app_l _ (_ ++ _) _ hwl).
Qed.

(** *** The fields of an original constructor *)

(** G5 stage 2: the prefix form of the field context invariant. *)
Lemma mvp_prefix_eq (Ξc Ξ1 : context) g : #|Ξc| = #|Ξ1| -> #|Ξ1| <= g ->
  (∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g Ξ1))) -> Ξc = nested_map_context sw (List.rev Ξ1).
Proof.
  intros hl hle [Ξr e]. have ef : firstn g Ξ1 = Ξ1 by apply List.firstn_all2; lia.
  rw ef in e. subst Ξc. destruct Ξr as [|x Ξr]; [reflexivity|]. exfalso.
  rw length_app /nested_map_context /map_context length_map List.length_rev /= in hl. lia.
Qed.

Lemma mvp_prefix_firstn {X} (Ξ1 T : list X) g : g <= #|Ξ1| -> firstn g (Ξ1 ++ T) = firstn g Ξ1.
Proof. intros hle. rw List.firstn_app. have -> : g - #|Ξ1| = 0 by lia. now rw List.firstn_O app_nil_r. Qed.

Lemma mvp_prefix_cons (Ξc Ξ1 : context) d g x : g <= #|Ξ1| ->
  (∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g Ξ1))) ->
  ∑ Ξr, x :: Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g (Ξ1 ++ [d]))).
Proof. intros hle [Ξr e]. exists (x :: Ξr). rw mvp_prefix_firstn // e. reflexivity. Qed.

(** G6b: a field that is not a genuine occurrence keeps its (renamed) source
    type in the target field context. Captured fields are such fields, so a
    captured variable has the type recorded in the capture telescope. *)
Definition mvp_fix_inv (g : nat) (Ξ1 Ξc : context) : Prop :=
  forall p d, nth_error Ξ1 p = Some d -> mvp_occurrence D kn target md g p d.(decl_type) = None ->
    option_map decl_type (nth_error Ξc (#|Ξ1| - S p)) = Some (nested_map_names (mvp_rename kn target) d.(decl_type)).

Lemma mvp_fix_inv_cons g Ξ1 Ξc d na s ty : mvp_fix_inv g Ξ1 Ξc ->
  (mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = None -> ty = nested_map_names (mvp_rename kn target) d.(decl_type)) ->
  mvp_fix_inv g (Ξ1 ++ [d]) (vass na s ty :: Ξc).
Proof.
  intros h hty p d' hp ho. rw length_app /=.
  destruct (Nat.lt_ge_cases p #|Ξ1|) as [hlt|hge].
  - rw nth_error_app1 // in hp. have -> : #|Ξ1| + 1 - S p = S (#|Ξ1| - S p) by lia. cbn. exact (h p d' hp ho).
  - rw nth_error_app2 // in hp. destruct (p - #|Ξ1|) as [|n] eqn:e; [|destruct n; cbn in hp; discriminate].
    cbn in hp. injection hp as <-.
    have ep : p = #|Ξ1| by lia. subst p. have -> : #|Ξ1| + 1 - S #|Ξ1| = 0 by lia. cbn. f_equal. exact (hty ho).
Qed.

(** Run 45 (D2, step (a)): soundness of the conversion-aware late check,
    in the environment of the source arities. *)
Lemma mvp_late_cv_sound0 : mvp_cv_sound Σs (mvp_late_cv D kn md).
Proof.
  exact (mvp_cv_d2_sound _ _ Σs mvp_wf_source (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) D).
Qed.

(** Run 46: the same for the late oracle at the sixteenth switch
    ([mvp_late_cve]: the entry [mvp_cv_d2u] behind [mvp_ex]). *)
Lemma mvp_late_cv_sound : mvp_cv_sound Σs (mvp_late_cve mvp_ex D kn md).
Proof.
  intros Γ s T B. rw /mvp_late_cve.
  destruct (mvp_late_cv D kn md Γ s T B) eqn:e.
  { intros _. exact (mvp_late_cv_sound0 Γ s T B e). }
  destruct mvp_ex; [|discriminate].
  exact (mvp_cv_d2u_sound _ _ Σs mvp_wf_source (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) D Γ s T B).
Qed.

Lemma mvp_late_cvb_sound Γ T' s : mvp_late_cvb (mvp_late_cve mvp_ex D kn md) D kn md Γ T' s -> wf_local Σs Γ ->
  wf_universes Σs T' -> Σs ;;; Γ |- T' : tSort s.
Proof.
  rw /mvp_late_cvb.
  destruct (mvp_infer_cv (mvp_ext_lookup D kn md) mvp_poly_inst (mvp_late_cve mvp_ex D kn md) Γ T') as [TS|] eqn:hi; [|discriminate].
  intros e hw hu. apply eqb_eq in e. subst TS.
  exact (mvp_infer_cv_sound _ _ Σs mvp_wf_source (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) _
    mvp_late_cv_sound T' Γ _ hi hw hu).
Qed.

Lemma mvp_fields_typed (wfΣt : wf Σt.1) (A : context) (g : nat) (res : nat -> list term) (ri : nat) (s : sort)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σs (md.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> g <= #|Ξ1| ->
     mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = None ->
     mvp_late_fieldb_d mvp_dx (mvp_late_cve mvp_ex D kn md) D kn md (md.(ind_params) ,,, List.rev (firstn g A)) g #|Ξ1| d)
  (hkey : forall Ξ1 d Ξ2 ind k, A = Ξ1 ++ d :: Ξ2 ->
     mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = Some (ind, k) -> In k (mvp_keys D kn target md))
  (hsort : mvp_occ_sorts_okb D kn target md g 0 A)
  (hocc : forall Ξ1 d Ξ2 ind k Ξc, A = Ξ1 ++ d :: Ξ2 ->
     mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = Some (ind, k) -> #|Ξc| = #|Ξ1| ->
     wf_local Σt (md.(ind_params) ,,, Ξc) ->
     (∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A))) -> mvp_fix_inv g Ξ1 Ξc ->
     Σt ⨾ md.(ind_params) ,,, Ξc ⊢ nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| d.(decl_type)) :
       tSort (mvp_orig_sort D kn target md g #|Ξ1| d))
  (hres : forall Ξ, #|Ξ| = #|A| -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
     (#|A| <= g -> Ξ = nested_map_context sw (List.rev A)) ->
     (∑ Ξr, Ξ = Ξr ++ nested_map_context sw (List.rev (firstn g A))) ->
     nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξ) (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  (∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g Ξ1))) -> mvp_fix_inv g Ξ1 Ξc ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξc)
    (mvp_fields (mvp_original_field D kn target md g) #|Ξ1| (mvp_orig_sorts D kn target md g #|Ξ1| T) res).
Proof.
  induction T as [|d T IH]; intros Ξ1 Ξc eA hl hw hinv hfx;
    cbn [mvp_fields mvp_orig_sorts mvp_set_sort decl_name decl_type decl_sort].
  - rw app_nil_r in eA. subst A. apply hres; [exact hl|exact hw|intros hle; exact (mvp_prefix_eq _ _ _ hl hle hinv)|exact hinv].
  - have hT' := hT Ξ1 d T eA.
    have hbd : d.(decl_body) = None. { apply hbody. rw eA. apply in_or_app. right. now left. }
    have hd' : A = (Ξ1 ++ [d]) ++ T by rw eA -app_assoc.
    have el : S #|Ξ1| = #|Ξ1 ++ [d]| by rw length_app /=; lia.
    pose proof hT' as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    destruct (mvp_occurrence D kn target md g #|Ξ1| d.(decl_type)) as [[ind k]|] eqn:ho.
    + have [_ hle] := mvp_occurrence_some _ _ _ _ _ _ _ ho.
      have hpre : ∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A))
        by rw eA mvp_prefix_firstn //.
      have hty' := hocc Ξ1 d T ind k Ξc eA ho hl hw hpre hfx.
      have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ (mvp_orig_sort_relevance g #|Ξ1| d) hT' hty'.
      econstructor.
      * exact hlt.
      * rw el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rw length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- exact (mvp_prefix_cons _ _ _ _ _ hle hinv).
        -- apply mvp_fix_inv_cons; [exact hfx|]. intros hn. rw hn in ho. discriminate.
    + have ef : mvp_original_field D kn target md g #|Ξ1| d.(decl_type) =
        mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) d.(decl_type))
        by rw /mvp_original_field ho.
      have eft : nested_field_target target uabs o
        (mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) d.(decl_type))) = rn d.(decl_type).
      { change (abstract_ind_instance mt) with (mvp_instance md). rw mvp_view_of_term_target.
        exact (mvp_field_rename _ _ _ hty). }
      have hlt : lift_typing typing Σt (md.(ind_params) ,,, Ξc) (j_vass_s d.(decl_name) (rn d.(decl_type)) d.(decl_sort)).
      { destruct (le_lt_dec g #|Ξ1|) as [hge|hgt]; cycle 1.
        - (* leading field: transported from the source [on_cargs] *)
          have eΞ := mvp_prefix_eq Ξc Ξ1 g hl ltac:(lia) hinv.
          have h := mvp_lift_typing_swap _ _ hT'. rw mvp_params_app -eΞ in h.
          cbn [judgment_map option_map j_term j_typ j_univ j_rel] in h. exact h.
        - have efA : firstn g A = firstn g Ξ1 by rw eA mvp_prefix_firstn.
          have hwΓ0 : wf_local Σs (md.(ind_params) ,,, List.rev (firstn g Ξ1)).
          { have hwl := typing_wf_local hty. rw -{1}(firstn_skipn g Ξ1) List.rev_app_distr in hwl.
            rw /app_context -app_assoc in hwl. exact (wf_local_app_l _ (_ ++ _) _ hwl). }
          have huq : forall q, lift0 q (mvp_lower q d.(decl_type)) = d.(decl_type) -> wf_universes Σs (mvp_lower q d.(decl_type)).
          { intros q el'. have h := proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source hty)).
            rw -el' wf_universes_lift in h. exact (h _ _). }
          (* the field is the lift of a type typed in the parameters alone
             (left) or in the leading prefix (right), by the literal late
             check or, behind [mvp_dx], by the conversion-aware one *)
          have hcase : (lift0 #|Ξ1| (mvp_lower #|Ξ1| d.(decl_type)) = d.(decl_type) ×
                         Σs ;;; md.(ind_params) |- mvp_lower #|Ξ1| d.(decl_type) : tSort d.(decl_sort)) +
                       (lift0 (#|Ξ1| - g) (mvp_lower (#|Ξ1| - g) d.(decl_type)) = d.(decl_type) ×
                         Σs ;;; md.(ind_params) ,,, List.rev (firstn g Ξ1) |- mvp_lower (#|Ξ1| - g) d.(decl_type) : tSort d.(decl_sort)).
          { move: (hlate Ξ1 d T eA hge ho). rw /mvp_late_fieldb_d efA.
            destruct (mvp_late_fieldb true D kn md (md.(ind_params) ,,, List.rev (firstn g Ξ1)) g #|Ξ1| d) eqn:hold.
            - intros _. move: hold. rw /mvp_late_fieldb.
              destruct (mvp_late_field0b true D kn md #|Ξ1| d) eqn:hlf0; cbn [orb]; intros hlf; [clear hlf; rename hlf0 into hlf|clear hlf0].
              + destruct (andb_prop _ _ hlf) as [el' hc]. apply eqb_eq in el'. left. split; [exact el'|].
                exact (mvp_check_app_sound _ _ Σs (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) (hup := hup)
                  _ _ _ hc mvp_params_wf_src (huq _ el')).
              + destruct (andb_prop _ _ hlf) as [el' hc]. apply eqb_eq in el'. right. split; [exact el'|].
                exact (mvp_check_app_sound _ _ Σs (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) (hup := hup)
                  _ _ _ hc hwΓ0 (huq _ el')).
            - destruct mvp_dx; [|discriminate].
              destruct (mvp_late_field0_cvb (mvp_late_cve mvp_ex D kn md) D kn md #|Ξ1| d) eqn:hlf0; intros hlf; [clear hlf; rename hlf0 into hlf|clear hlf0].
              + move: hlf. rw /mvp_late_field0_cvb. cbv zeta.
                destruct (lift0 #|Ξ1| (mvp_lower #|Ξ1| d.(decl_type)) == d.(decl_type)) eqn:el'; [|discriminate].
                apply eqb_eq in el'. intros hc. left. split; [exact el'|].
                exact (mvp_late_cvb_sound _ _ _ hc mvp_params_wf_src (huq _ el')).
              + move: hlf. rw /mvp_late_field1_cvb. cbv zeta.
                destruct (lift0 (#|Ξ1| - g) (mvp_lower (#|Ξ1| - g) d.(decl_type)) == d.(decl_type)) eqn:el'; [|discriminate].
                apply eqb_eq in el'. intros hc. right. split; [exact el'|].
                exact (mvp_late_cvb_sound _ _ _ hc hwΓ0 (huq _ el')). }
          destruct hcase as [[el' hs]|[el' hs]].
          + (* late field: inferred in the parameters alone, then weakened *)
            set T' := mvp_lower #|Ξ1| d.(decl_type) in el' hs.
            have h5 := mvp_typing_swap _ _ _ hs. rw /nested_map_context mvp_params_fixed in h5. cbn in h5.
            have h6 := weakening Σt md.(ind_params) Ξc _ _ wfΣt hw h5. cbn in h6.
            rw -el' nested_map_names_lift -hl.
            eapply lift_typing_retype; [exact hT'|]. apply h6. all: try exact _. all: try exact wfΣt.
          + (* G7a late field: inferred in the leading prefix, then weakened
               by the fields after the first genuine occurrence *)
            set T' := mvp_lower (#|Ξ1| - g) d.(decl_type) in el' hs.
            have h5 := mvp_typing_swap _ _ _ hs. rw mvp_params_app in h5.
            destruct hinv as [Ξr eΞ].
            have hlr : #|Ξr| = #|Ξ1| - g.
            { move: hl. rw eΞ length_app /nested_map_context /map_context length_map List.length_rev
                List.length_firstn. lia. }
            have hw1 : wf_local Σt (md.(ind_params) ,,, nested_map_context sw (List.rev (firstn g Ξ1)) ,,, Ξr)
              by move: hw; rw eΞ /app_context app_assoc.
            have h6 := weakening Σt _ Ξr _ _ wfΣt hw1 h5.
            rw -el' nested_map_names_lift -hlr eΞ.
            eapply lift_typing_retype; [exact hT'|]. rw /app_context -app_assoc. exact (h6 _). }
      have es : mvp_orig_sort D kn target md g #|Ξ1| d = d.(decl_sort) by rw /mvp_orig_sort ho.
      rw ef es. econstructor.
      * rw eft. exact hlt.
      * rw eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rw length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- destruct (le_lt_dec g #|Ξ1|) as [hge|hgt]; [exact (mvp_prefix_cons _ _ _ _ _ hge hinv)|].
           exists []. have eΞ := mvp_prefix_eq Ξc Ξ1 g hl ltac:(lia) hinv.
           have ef1 : firstn g (Ξ1 ++ [d]) = Ξ1 ++ [d] by apply List.firstn_all2; rw length_app /=; lia.
           rw ef1 eΞ List.rev_app_distr /nested_map_context /map_context /=. f_equal.
           destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|reflexivity].
        -- apply mvp_fix_inv_cons; [exact hfx|]. intros _. symmetry. exact (mvp_field_rename _ _ _ hty).
Qed.

Lemma mvp_type_ind_src Ξ j b : nth_error md.(ind_bodies) j = Some b -> b.(ind_indices) = [] ->
  wf_local Σs (md.(ind_params) ,,, Ξ) ->
  Σs ⨾ md.(ind_params) ,,, Ξ ⊢ tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ|) : tSort b.(ind_sort).
Proof.
  intros hb hi hw.
  have hci : ctx_inst (typing Σs) (md.(ind_params) ,,, Ξ) (mvp_params_at #|md.(ind_params)| #|Ξ|)
    (List.rev (ind_telescope (arities_decl md) (arities_body b) uabs)).
  { rw /ind_telescope. cbn [arities_decl arities_body ind_params ind_indices].
    rw hi /app_context app_nil_l mvp_params_inst.
    have e := nested_binders_extended (mvp_params md) #|Ξ|. rw mvp_params_context mvp_params_len in e.
    rw -e. exact (ctx_inst_params Σs _ _ mvp_params_assumption mvp_params_closed hw). }
  have hd : declared_inductive Σs (mkInd kn j) (arities_decl md) (arities_body b).
  { split; [rw /declared_minductive /=; now left|]. cbn. rw nth_error_map hb. reflexivity. }
  have hc : consistent_instance_ext Σs (arities_decl md).(ind_universes) uabs
    by exact (abstract_instance_consistent Σ mvp_wf_ext_wk).
  have ht := type_Ind Σs _ (mkInd kn j) uabs _ _ _ hw hd hc hci.
  change (ind_sort (arities_body b)) with (ind_sort b) in ht. rw (mvp_sort_id _ (mvp_body_sort_wf _ _ hb)) in ht. exact ht.
Qed.

(** G7b-1: the same at index arguments (the source analogue of
    [mvp_type_iind]). *)
Lemma mvp_type_iind_src Ξ j b idx : nth_error md.(ind_bodies) j = Some b ->
  wf_local Σs (md.(ind_params) ,,, Ξ) ->
  ctx_inst (typing Σs) (md.(ind_params) ,,, Ξ) idx
    (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|Ξ|)) 0 (List.rev (subst_instance uabs b.(ind_indices)))) ->
  Σs ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ| ++ idx) : tSort b.(ind_sort).
Proof.
  intros hb hw hix.
  have hpar : ctx_inst (typing Σs) (md.(ind_params) ,,, Ξ) (mvp_params_at #|md.(ind_params)| #|Ξ|)
    (List.rev (subst_instance uabs md.(ind_params))).
  { rw mvp_params_inst.
    have e := nested_binders_extended (mvp_params md) #|Ξ|. rw mvp_params_context mvp_params_len in e.
    rw -e. exact (ctx_inst_params Σs _ _ mvp_params_assumption mvp_params_closed hw). }
  have hci : ctx_inst (typing Σs) (md.(ind_params) ,,, Ξ) (mvp_params_at #|md.(ind_params)| #|Ξ| ++ idx)
    (List.rev (ind_telescope (arities_decl md) (arities_body b) uabs)).
  { rw /ind_telescope. cbn [arities_decl arities_body ind_params ind_indices].
    rw subst_instance_app_ctx /app_context List.rev_app_distr.
    apply ctx_inst_join; [exact hpar|exact hix|].
    rw mvp_params_inst. exact (assumption_context_rev_In _ mvp_params_assumption). }
  have hd : declared_inductive Σs (mkInd kn j) (arities_decl md) (arities_body b).
  { split; [rw /declared_minductive /=; now left|]. cbn. rw nth_error_map hb. reflexivity. }
  have hc : consistent_instance_ext Σs (arities_decl md).(ind_universes) uabs
    by exact (abstract_instance_consistent Σ mvp_wf_ext_wk).
  have ht := type_Ind Σs _ (mkInd kn j) uabs _ _ _ hw hd hc hci.
  change (ind_sort (arities_body b)) with (ind_sort b) in ht. rw (mvp_sort_id _ (mvp_body_sort_wf _ _ hb)) in ht. exact ht.
Qed.

(** Weakening an instance of an assumption telescope by a context, for
    plain typing in any environment. *)
Lemma ctx_inst_weaken_typing (Σ' : global_env_ext) (Γ Ξ : context) ts Δ : wf Σ'.1 -> wf_local Σ' (Γ ,,, Ξ) ->
  (forall d, In d Δ -> d.(decl_body) = None) ->
  ctx_inst (typing Σ') Γ ts Δ ->
  ctx_inst (typing Σ') (Γ ,,, Ξ) (map (lift0 #|Ξ|) ts) (mapi (fun i => map_decl (lift #|Ξ| i)) Δ).
Proof.
  intros wfΣ' hw ha ci.
  refine (ctx_inst_transport _ _ _ _ (fun n t => lift #|Ξ| n t) _ _ ts Δ _ (tele_mapped_mapi _ _ ha) ci).
  - intros t0 T0 ht. exact (weakening Σ' Γ Ξ t0 T0 wfΣ' hw ht).
  - intros t0 n T0. have := distr_lift_subst_rec T0 [t0] #|Ξ| n 0. rw !Nat.add_0_r /=.
    intros ->. f_equal. f_equal. lia.
Qed.

Lemma wf_local_decl_universes (Σ' : global_env_ext) (wfΣ' : wf Σ'.1) Γ : wf_local Σ' Γ ->
  forallb (fun d => wf_universes Σ' d.(decl_type)) Γ.
Proof.
  induction 1; cbn; [reflexivity| |].
  all: rw IHX andb_true_r; destruct t0 as [_ [s' [h _]]]; cbn in h;
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ') wfΣ' h))).
Qed.

Lemma rev_lift_context_mapi n (J : context) :
  mapi (fun i => map_decl (lift n i)) (List.rev J) = List.rev (lift_context n 0 J).
Proof.
  apply nth_error_ext. intros m. rw lift_context_alt rev_mapi !nth_error_mapi.
  destruct (nth_error (List.rev J) m) as [x|] eqn:ex; [|reflexivity]. cbn. f_equal.
  have hm : m < #|J| by rw -List.length_rev; apply nth_error_Some_length in ex.
  have -> : Nat.pred #|J| - (Nat.pred #|J| - m) + 0 = m by Lia.lia.
  reflexivity.
Qed.

(** *** The copy constructors (step (b3)) *)

(** G7e (E3): the declared levels of a block and of a container of one of
    its keys are global levels (no level variable is collected, and the
    monomorphic levels of a well-typed declaration are global). *)
Lemma mvp_key_levels k cmd : mvp_container D k = Some cmd ->
  LevelSet.Subset (mvp_levels md cmd) (global_levels Σ0.(universes)).
Proof.
  intros hcm. rw /mvp_levels.
  have [c [hlk ->]] := mvp_container_inv D k cmd hcm.
  move: wfΣ0 hlk onI fkn hud. rw /Σ /univs /D. clear -pst gcc. destruct Σ0 as [u d r]. cbn. intros [hu hd] hlk onI' fkn' hud'.
  apply (mvp_lv_block_sub u r d kn md _ (unbox hu) hd fkn' hud' onI').
  have h0 : LevelSet.Subset (LevelSet.singleton Level.lzero) (global_levels u).
  { intros l hl. apply LevelSet.singleton_spec in hl. subst l. apply global_levels_InSet. }
  destruct (NestedMvpZeta.mvp_zeta_gd_spec k.1.1 c) as [e|[_ [_ hz]]].
  - rw e. exact (mvp_lv_block_declared u r d k.1.1 c _ (unbox hu) hd hlk h0).
  - exact (mvp_lv_block_declared_z u r d k.1.1 c _ _ (unbox hu) hd hlk hz h0).
Qed.

(** Hence the level set of a key, when the declared-levels alternative is
    used, is valid for [mvp_ufreeb_wf]. *)
Lemma mvp_key_hue k cmd : mvp_container D k = Some cmd ->
  mvp_ue_ok (mvp_key_ue D kn k cmd target md) (global_ext_levels Σ).
Proof.
  intros hcm. apply mvp_key_ue_ok. intros l hl. apply LevelSet.union_spec. right.
  exact (mvp_key_levels k cmd hcm l hl).
Qed.

(** Run 9 stage 4 (D1): an occurrence reachable from a typed term is typed
    (in some context): each step goes to a parameter of a typed inductive
    type, or to the body of a lambda parameter. *)
Lemma mvp_reach_typed g q t q2 t2 : mvp_reach D kn g q t q2 t2 ->
  forall Γ T, Σs ;;; Γ |- t : T -> exists Γ2 T2, inhabited (Σs ;;; Γ2 |- t2 : T2).
Proof.
  induction 1 as [q t|q t q1 t1 q2 t2 hs hr IH]; intros Γ T hty.
  - exists Γ, T. constructor. exact hty.
  - destruct hs as (ind & u & args & a & n & -> & _ & ha & hv & ->).
    destruct (PCUICAlphaAdmissible.inversion_tInd hty) as [mdecl [idecl [_ [_ [_ hsp]]]]].
    destruct (ctx_inst_in_typed _ _ _ _ _ hsp (mvp_in_firstn _ _ _ ha)) as [T0 [h0]].
    destruct (mvp_inner_view_inv _ _ _ _ _ _ hv) as [(_ & e & _)|[(_ & _ & _ & na & sA & sS & A & B & e)|[(_ & e & _)|(_ & _ & _ & na & sA & sS & A & B & b & e & e')]]]; subst.
    + exact (IH _ _ h0).
    + destruct (mvp_lambda_body_typed _ _ _ _ h0 _ _ _ _ _ _ eq_refl) as [B' hlb]. exact (IH _ _ hlb).
    + destruct (mvp_strip_up_typed _ _ _ _ h0) as [T' h']. exact (IH _ _ h').
    + destruct (mvp_lambda_body_typed _ _ _ _ h0 _ _ _ _ _ _ eq_refl) as [B' hlb].
      destruct (mvp_strip_up_typed _ _ _ _ hlb) as [T' h']. exact (IH _ _ h').
Qed.

(** G2: the universe instance of a key is consistent: it is the instance of
    a typed occurrence of the container reachable from a source field. *)
Lemma mvp_key_consistent k cmd : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  consistent_instance_ext Σ cmd.(ind_universes) k.1.2.
Proof.
  intros hk hcm.
  destruct (mvp_keys_inv_reach D kn target md k hk) as (b & c & Ξ1 & d & Ξ2 & q & t & ind & args & hb & hc & e & hr & _ & -> & hm & hne).
  destruct (In_nth_error _ _ hb) as [i hi]. destruct (In_nth_error _ _ hc) as [j hj].
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hi))) as [cu [_ oc]].
  move: (hsrc) => /forallb_forall /(_ b hb) /andP [_ /forallb_forall /(_ c hc) /andP [hnd _]].
  have hbody := assumption_fields_none _ hnd.
  have hbd : d.(decl_body) = None by apply hbody; rw e; apply in_or_app; right; now left.
  destruct (sorts_local_ctx_nth _ _ _ _ _ (on_cargs oc) Ξ1 d Ξ2 e hbd) as [_ [s [hty _]]].
  cbn in hty.
  have [Γ0 [T0 [hty0]]] := mvp_reach_typed _ _ _ _ _ hr _ _ hty.
  destruct (PCUICAlphaAdmissible.inversion_tInd hty0) as [mdecl [idecl [_ [[hdm _] [hu _]]]]].
  have hcl : lookup_global D k.1.1 = Some (InductiveDecl cmd).
  { destruct (mvp_keys_ok D kn target md hsrc k hk) as [[cmd' [ec [_ [_ hl]]]] _]. rw hcm in ec.
    injection ec as <-. exact hl. }
  have e' : mdecl = cmd.
  { move: hdm hcl. rw /declared_minductive /lookup_env /= hm.
    move=> [h|h] hl; [injection h as eh _; now elim hne|].
    have h' : declared_minductive Σ0 k.1.1 mdecl by exact h.
    move: (declared_minductive_to_gen (wfΣ := wfΣ0) h'). rw /declared_minductive_gen /lookup_env.
    move: hl. destruct (lookup_global D k.1.1) as [[|cc]|] eqn:e0 => //; intros [= ->] [= ->]. reflexivity. }
  subst mdecl. exact hu.
Qed.

(** G6: a β-reduced lambda key field, checked by [mvp_beta_redb], is a
    product of closed checked domains over a target body. *)
Lemma mvp_closed_typed_target (wfΣt : wf Σt.1) Γ B s : Σ ;;; [] |- B : tSort s -> closedn 0 B ->
  wf_local Σt Γ -> Σt ;;; Γ |- B : tSort s.
Proof.
  intros ht hcl hw.
  have [hf _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
  have h2 : Σs ;;; [] |- B : tSort s.
  { exact (weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rw hf in h5. cbn in h5.
  have hw' : wf_local Σt ([] ,,, Γ) by rw app_context_nil_l.
  have h6 := weakening Σt [] Γ _ _ wfΣt hw' h5.
  rw app_context_nil_l (lift_closed _ _ _ hcl) in h6. exact (h6 _).
Qed.

(** Run 14 (X): the same for a closed term at a closed type. *)
Lemma mvp_closed_typed_target_ty (wfΣt : wf Σt.1) Γ x A : Σ ;;; [] |- x : A -> closedn 0 x -> closedn 0 A ->
  wf_local Σt Γ -> Σt ;;; Γ |- x : A.
Proof.
  intros ht hcx hcA hw.
  have [hf hfA] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
  have h2 : Σs ;;; [] |- x : A.
  { exact (weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rw hf hfA in h5. cbn in h5.
  have hw' : wf_local Σt ([] ,,, Γ) by rw app_context_nil_l.
  have h6 := weakening Σt [] Γ _ _ wfΣt hw' h5.
  rw app_context_nil_l (lift_closed _ _ _ hcx) (lift_closed _ _ _ hcA) in h6. exact (h6 _).
Qed.

(** Run 14 (X): an argument accepted by the closed-argument oracle is typed
    at its domain in every well-formed target context. *)
Lemma mvp_xokb_typed ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (wfΣt : wf Σt.1) fd :
  forall Γ x A, wf_local Σt Γ -> mvp_beta_xok ue D fd x A = true -> Σt ;;; Γ |- x : A.
Proof.
  intros Γ x A hw. destruct fd as [l|]; [|discriminate]. cbn [mvp_beta_xok]. rw /mvp_xokb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [hcu hfree] hcx] _] hcA] hck] _].
  have ht0 : Σ ;;; [] |- x : A.
  { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] x _ hck localenv_nil (mvp_ufreeb_wf Σ ue x hue hfree)). }
  exact (mvp_closed_typed_target_ty wfΣt Γ x A ht0 hcx hcA hw).
Qed.

(** Run 44 (B'): an argument accepted by the open-argument oracle
    [mvp_xoko] at the domains [doms] is typed at its domain in every target
    context that types the variables at the closed entries of [doms]. *)
Lemma mvp_xo_ctx_fixed Γ0 : wf_local Σ Γ0 -> (forall d, In d Γ0 -> d.(decl_body) = None) -> nested_map_context sw Γ0 = Γ0.
Proof.
  intros hw. induction hw as [|Γ1 na s t hw IH ht|Γ1 na s b t hw IH ht]; intros hb.
  - reflexivity.
  - change (nested_map_context sw (Γ1 ,, vass na s t)) with (map_decl rn (vass na s t) :: nested_map_context sw Γ1).
    rw IH; [intros d hd; apply hb; right; exact hd|].
    destruct ht as [_ [s' [ht _]]]. have [hf _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
    cbn in hf. rw /map_decl /= hf. reflexivity.
  - have := hb _ (or_introl eq_refl). discriminate.
Qed.

Lemma mvp_xoko_typed_target ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (wfΣt : wf Σt.1) Γ doms x A :
  wf_local Σt Γ ->
  (forall i B, nth_error doms i = Some B -> closedn 0 B -> Σt ;;; Γ |- tRel i : B) ->
  mvp_xoko D ue doms x A = true -> Σt ;;; Γ |- x : A.
Proof.
  intros hw hinv h.
  destruct (mvp_xoko_typed Σ wfΣ0 D (fun _ => eq_refl) ue hue doms x A h)
    as (n & Γ0 & x0 & em & eb & -> & hcx & hwfu & _ & _ & _ & hcA & _ & hw0 & ht & _ & _).
  have hfix := mvp_xo_ctx_fixed Γ0 hw0 eb.
  have [hf hfA] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
  have h2 : Σs ;;; Γ0 |- x0 : A.
  { exact (weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rw hf hfA hfix in h5.
  have hcl : forall d, In d Γ0 -> closedn 0 d.(decl_type) /\ d.(decl_body) = None.
  { intros d hd. split; [|exact (eb d hd)]. apply (mvp_wfu_closed 0).
    move: hwfu => /forallb_forall hwfu. apply hwfu. rw -em. exact (in_map decl_type _ _ hd). }
  apply (mvp_xo_subst_typed Σt wfΣt Γ Γ0 n x0 A h5 hcx hcA hcl hw).
  intros i d hn. apply hinv; [|exact (proj1 (hcl d (nth_error_In _ _ hn)))].
  have e : nth_error (skipn n doms) i = Some d.(decl_type) by rw -em nth_error_map hn.
  rw nth_error_skipn in e. exact e.
Qed.

(** Run 122 (T2, class c6): the β-field lemmas of the copy section read an
    abstract open-argument oracle [xo] (NestedMvpBetaX.v) through its
    soundness [mvp_xo_sound]; the gate's oracle [mvp_xoko] is an instance
    ([mvp_xoko_sound]).  [mvp_xs_typed_target] is the transport for an
    oracle that types its argument in a compact context of the source
    environment: the typing is moved to the target environment, then to
    any context that types a substitution at the types of the compact
    context. *)
Definition mvp_xo_sound (xo : list term -> term -> term -> bool) : Type :=
  forall (wfΣt : wf Σt.1) Γ doms x A, wf_local Σt Γ ->
  (forall i B, nth_error doms i = Some B -> closedn 0 B -> Σt ;;; Γ |- tRel i : B) ->
  xo doms x A = true -> Σt ;;; Γ |- x : A.

Lemma mvp_xoko_sound ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) : mvp_xo_sound (mvp_xoko D ue).
Proof. intros wfΣt Γ doms x A hw hinv h. exact (mvp_xoko_typed_target ue hue wfΣt Γ doms x A hw hinv h). Qed.

Lemma mvp_xs_typed_target (wfΣt : wf Σt.1) Γ Γ0 σ x0 A :
  Σ ;;; Γ0 |- x0 : A -> wf_local Σ Γ0 -> closedn #|Γ0| x0 -> closedn 0 A ->
  (forall d, In d Γ0 -> closedn 0 d.(decl_type) /\ d.(decl_body) = None) ->
  wf_local Σt Γ -> All2 (fun a d => Σt ;;; Γ |- a : d.(decl_type)) σ Γ0 ->
  Σt ;;; Γ |- subst σ 0 x0 : A.
Proof.
  intros ht hw0 hcx hcA hcl hw hσ.
  have hfix := mvp_xo_ctx_fixed Γ0 hw0 (fun d hd => proj2 (hcl d hd)).
  have [hf hfA] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
  have h2 : Σs ;;; Γ0 |- x0 : A.
  { exact (weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rw hf hfA hfix in h5.
  exact (mvp_xs_subst_typed Σt wfΣt Γ Γ0 σ x0 A h5 hcx hcA hcl hw hσ).
Qed.

Lemma mvp_beta_red_typed ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (wfΣt : wf Σt.1) t :
  forall Ξ s, mvp_beta_redb ue D target md #|Ξ| t s ->
  wf_local Σt (md.(ind_params) ,,, Ξ) -> Σt ;;; md.(ind_params) ,,, Ξ |- t : tSort s.
Proof.
  induction t; intros Ξ s0 h hw; cbn in h; try discriminate.
  - move: h => /andP [/andP [/andP [/andP [/andP [/andP [hcu hfree] hcl] hck] hr] hs] hT].
    have ht0 : Σ ;;; [] |- t1 : tSort sA.
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] t1 _ hck localenv_nil (mvp_ufreeb_wf Σ ue t1 hue hfree)). }
    have hB := mvp_closed_typed_target wfΣt _ _ _ ht0 hcl hw.
    have hlX : lift_typing typing Σt (md.(ind_params) ,,, Ξ) (j_vass_s na t1 sA).
    { split; [exact tt|]. exists sA. split; [exact hB|]. constructor. split; [reflexivity|]. exact (eqb_eq _ _ hr). }
    have hw' : wf_local Σt (md.(ind_params) ,,, (vass na sA t1 :: Ξ)) by apply localenv_cons_abs; [exact hw|exact hlX].
    have hT' := IHt2 (vass na sA t1 :: Ξ) sB hT hw'.
    have es : s0 = Sort.sort_of_product sA sB by move: hs; case: eqb_spec. rw es. apply type_Prod; [exact hlX|exact hT'].
  - move: h => /andP [/andP [/andP [hm hu] hp] hb].
    destruct ind as [mind i]. cbn in hm, hb |- *.
    have em : mind = target by move: hm; case: eqb_spec.
    have eu : ui = mvp_instance md by move: hu; case: eqb_spec.
    have ep : args = mvp_params_at #|md.(ind_params)| #|Ξ| by move: hp; case: eqb_spec.
    subst mind ui args.
    destruct (nth_error md.(ind_bodies) i) as [b|] eqn:e; [|discriminate].
    move: hb => /andP [hsb hi].
    have es : ind_sort b = s0 by move: hsb; case: eqb_spec.
    rw -es.
    have hc := mvp_mt_original_body _ _ e.
    change (mvp_instance md) with uabs.
    apply (mvp_type_ind Ξ i _ hc); [| exact (mvp_body_sort_wf _ _ e) |exact hw].
    transitivity (ind_indices b); [exact (mvp_original_body_indices _ _ e)|by destruct (ind_indices b)].
Qed.

(** Run 9, stage 3 (ML1): the same for a reduct ending in a reference to a
    copy of the compiled block ([mvp_beta_redcb]).
    Run 119 (D118-2): stated at a reference block [mtb] whose bodies agree
    with the generic block in sort and indices ([hmtb]); the statement at
    [mvp_compile] is the instance at [mvp_mt_old_body], below. *)
Lemma mvp_beta_redc_typed_mt (mtb : mutual_inductive_body)
  (hmtb : forall i b, nth_error mtb.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)))
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (wfΣt : wf Σt.1) t :
  forall Ξ s, mvp_beta_redcb_mt ue D target md mtb #|Ξ| t s ->
  wf_local Σt (md.(ind_params) ,,, Ξ) -> Σt ;;; md.(ind_params) ,,, Ξ |- t : tSort s.
Proof.
  induction t; intros Ξ s0 h hw; cbn [mvp_beta_redcb_mt] in h; try discriminate.
  - move: h => /andP [/andP [/andP [/andP [/andP [/andP [hcu hfree] hcl] hck] hr] hs] hT].
    have ht0 : Σ ;;; [] |- t1 : tSort sA.
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] t1 _ hck localenv_nil (mvp_ufreeb_wf Σ ue t1 hue hfree)). }
    have hB := mvp_closed_typed_target wfΣt _ _ _ ht0 hcl hw.
    have hlX : lift_typing typing Σt (md.(ind_params) ,,, Ξ) (j_vass_s na t1 sA).
    { split; [exact tt|]. exists sA. split; [exact hB|]. constructor. split; [reflexivity|]. exact (eqb_eq _ _ hr). }
    have hw' : wf_local Σt (md.(ind_params) ,,, (vass na sA t1 :: Ξ)) by apply localenv_cons_abs; [exact hw|exact hlX].
    have hT' := IHt2 (vass na sA t1 :: Ξ) sB hT hw'.
    have es : s0 = Sort.sort_of_product sA sB by move: hs; case: eqb_spec. rw es. apply type_Prod; [exact hlX|exact hT'].
  - move: h => /andP [/andP [/andP [/andP [/andP [hm hu] hp] hj] hfs] hb].
    destruct ind as [mind i]. cbn [inductive_mind inductive_ind] in hm, hb |- *.
    have em : mind = target by move: hm; case: eqb_spec.
    have eu : ui = mvp_instance md by move: hu; case: eqb_spec.
    have ep : args = mvp_params_at #|md.(ind_params)| #|Ξ| by move: hp; case: eqb_spec.
    subst mind ui args.
    destruct (nth_error mtb.(ind_bodies) i) as [b|] eqn:e; [|discriminate].
    have [bm [em' [esb' eib']]] := hmtb _ _ e. rw -esb' -eib' in hb. clear e esb' eib' b. rename bm into b, em' into e.
    move: hb => /andP [hsb hi].
    have es : ind_sort b = s0 by move: hsb; case: eqb_spec.
    have hws : wf_sort Σ (ind_sort b).
    { rw es. have hwu := mvp_ufreeb_wf Σ ue (tSort s0) hue hfs. cbn in hwu. now apply/wf_sort_reflect. }
    rw -es. change (mvp_instance md) with uabs.
    apply (mvp_type_ind Ξ i _ e); [by destruct (ind_indices b)|exact hws|exact hw].
Qed.

(** Run 11 (C4): the same for a reduct ending in a reference to an
    indexed copy at variables of the capture telescope
    ([mvp_beta_redccb]); the reduct is typed after the captures and the
    binders [Ξ] (earlier fields and products of the reduct). *)
Lemma mvp_beta_redcc_typed_mt (mtb : mutual_inductive_body)
  (hmtb : forall i b, nth_error mtb.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)))
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (wfΣt : wf Σt.1) caps t :
  forall Ξ s, mvp_beta_redccb_mt ue D target md mtb caps #|Ξ| t s ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ nested_binders_context caps)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ nested_binders_context caps) |- t : tSort s.
Proof.
  induction t; intros Ξ s0 h hw; cbn [mvp_beta_redccb_mt] in h; try discriminate.
  - move: h => /andP [/andP [/andP [/andP [/andP [/andP [hcu hfree] hcl] hck] hr] hs] hT].
    have ht0 : Σ ;;; [] |- t1 : tSort sA.
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] t1 _ hck localenv_nil (mvp_ufreeb_wf Σ ue t1 hue hfree)). }
    have hB := mvp_closed_typed_target wfΣt _ _ _ ht0 hcl hw.
    have hlX : lift_typing typing Σt (md.(ind_params) ,,, (Ξ ++ nested_binders_context caps)) (j_vass_s na t1 sA).
    { split; [exact tt|]. exists sA. split; [exact hB|]. constructor. split; [reflexivity|]. exact (eqb_eq _ _ hr). }
    have hw' : wf_local Σt (md.(ind_params) ,,, ((vass na sA t1 :: Ξ) ++ nested_binders_context caps))
      by apply localenv_cons_abs; [exact hw|exact hlX].
    have hT' := IHt2 (vass na sA t1 :: Ξ) sB hT hw'.
    have es : s0 = Sort.sort_of_product sA sB by move: hs; case: eqb_spec. rw es. apply type_Prod; [exact hlX|exact hT'].
  - move: h => /andP [/andP [/andP [/andP [hm hu] hj] hfs] hb].
    destruct ind as [mind i]. cbn [inductive_mind inductive_ind] in hm, hb |- *.
    have em : mind = target by move: hm; case: eqb_spec.
    have eu : ui = mvp_instance md by move: hu; case: eqb_spec.
    subst mind ui.
    destruct (nth_error mtb.(ind_bodies) i) as [b|] eqn:e; [|discriminate].
    have [bm [em' [esb' eib']]] := hmtb _ _ e. rw -esb' -eib' in hb. clear e esb' eib' b. rename bm into b, em' into e.
    move: hb => /andP [/andP [hsb hp] hc].
    have es : ind_sort b = s0 by move: hsb; case: eqb_spec.
    have el : #|Ξ| + #|caps| = #|Ξ ++ nested_binders_context caps|
      by rw length_app /nested_binders_context List.length_rev length_map.
    rw el in hp hc.
    have ep : args = mvp_params_at #|md.(ind_params)| #|Ξ ++ nested_binders_context caps| ++ skipn #|md.(ind_params)| args
      by move: hp; case: eqb_spec.
    rw ep.
    have hws : wf_sort Σ (ind_sort b).
    { rw es. have hwu := mvp_ufreeb_wf Σ ue (tSort s0) hue hfs. cbn in hwu. now apply/wf_sort_reflect. }
    have eC : md.(ind_params) ,,, (Ξ ++ nested_binders_context caps) = (md.(ind_params) ,,, nested_binders_context caps) ,,, Ξ
      by rw /app_context app_assoc.
    have hw2 : wf_local Σt ((md.(ind_params) ,,, nested_binders_context caps) ,,, Ξ) by rw -eC.
    have hci := mvp_rel_inst_check_at_sound Σt _ Ξ _ _ hw2 hc.
    rw -eC in hci.
    rw -es. change (mvp_instance md) with uabs.
    apply (mvp_type_iind (Ξ ++ nested_binders_context caps) i _ _ e hws hw). exact hci.
Qed.

(** The two statements at the compiled block of the gate, as before run 119:
    the instances at [mvp_compile] ([mvp_mt_old_body]). *)
Lemma mvp_beta_redc_typed ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (wfΣt : wf Σt.1) t :
  forall Ξ s, mvp_beta_redcb ue D target md kn #|Ξ| t s ->
  wf_local Σt (md.(ind_params) ,,, Ξ) -> Σt ;;; md.(ind_params) ,,, Ξ |- t : tSort s.
Proof. exact (mvp_beta_redc_typed_mt (mvp_compile D kn target md) mvp_mt_old_body ue hue wfΣt t). Qed.

Lemma mvp_beta_redcc_typed ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (wfΣt : wf Σt.1) caps t :
  forall Ξ s, mvp_beta_redccb ue D target md kn caps #|Ξ| t s ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ nested_binders_context caps)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ nested_binders_context caps) |- t : tSort s.
Proof. exact (mvp_beta_redcc_typed_mt (mvp_compile D kn target md) mvp_mt_old_body ue hue wfΣt caps t). Qed.

Lemma ctx_inst_weaken_ctx (Γ Ξ : context) ts Δ : wf Σt.1 -> wf_local Σt (Γ ,,, Ξ) ->
  (forall d, In d Δ -> d.(decl_body) = None) ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) Γ ts Δ ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) (Γ ,,, Ξ) (map (lift0 #|Ξ|) ts) (mapi (fun i => map_decl (lift #|Ξ| i)) Δ).
Proof.
  intros wfΣt hw ha ci.
  refine (ctx_inst_transport _ _ _ _ (fun n t => lift #|Ξ| n t) _ _ ts Δ _ (tele_mapped_mapi _ _ ha) ci).
  - intros t0 T0 hj. refine (lift_TermTyp_map _ _ _ _ (fun t => lift #|Ξ| 0 t) _ _ _ _ hj).
    + intros a A ht. exact (weakening Σt Γ Ξ a A wfΣt hw ht).
    + intros s. exists s. reflexivity.
  - intros t0 n T0. have := distr_lift_subst_rec T0 [t0] #|Ξ| n 0. rw !Nat.add_0_r /=.
    intros ->. f_equal. f_equal. lia.
Qed.

(** G5: the context reached by a typed constructor view is well formed. *)
Lemma copy_nct_wf ri s Γ view : nested_constructor_typed Σt target uabs o ri s Γ view -> wf_local Σt Γ ->
  wf_local Σt (Γ ,,, List.rev (nested_constructor_fields target uabs o view)).
Proof.
  induction 1 as [Γ0 args hr|Γ0 na sA sB field rest hA hrest IH]; intros hw; cbn [nested_constructor_fields List.rev]; [exact hw|].
  rw /app_context -app_assoc. exact (IH (localenv_cons_abs hw hA)).
Qed.

(** Run 61 (decision F stage 3): the copy section is generic in the key's
    captures [kc], the base offset [base] of its copies in the block, and the
    view function [vc] of their fixed fields; the old copies are the instance
    [kc := mvp_key_caps k], [base := mvp_base k], [vc := mvp_view_c]
    (Section [CopyOld]).  The generic copy field and constructor: *)
(** Run 61: the container fact of a key, packaged in a definition so that
    arithmetic tactics ([lia]) do not pick it up as a section hypothesis
    (which would add it to unrelated lemmas). *)
(** Run 159 (C1): the container fact drops the uniformity conjunct
    ([NestedMvpIContainerNpr]); the old fact implies it. *)
Definition mvp_ico (cmd : mutual_inductive_body) (k : mvp_key) : Prop :=
  mvp_icontainer (mvp_npr_full cmd) /\ cmd.(ind_npars) = #|k.2|.

Definition mvp_copy_field_g (kc : list nested_binder) (base : nat) (vc : nested_field_view -> nested_field_view)
  (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term) : nested_field_view :=
  let m := #|kc| in
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (base + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_cap_sort kc k.1.2 cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    vc (mvp_view_of_term target (mvp_instance md) (mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

(** Run 63: the copy field with an override [fb] (the born fields of
    decision F); [fb = fun _ _ => None] is [mvp_copy_field_g]. *)
Definition mvp_copy_field_gb (kc : list nested_binder) (base : nat) (vc : nested_field_view -> nested_field_view)
  (fb : nat -> term -> option nested_field_view)
  (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term) : nested_field_view :=
  match fb q tc with Some v => v | None => mvp_copy_field_g kc base vc C cmd k q tc end.

Definition mvp_copy_constructor_g (kc : list nested_binder) (base : nat) (vc : nested_field_view -> nested_field_view)
  C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  let m := #|kc| in
  (c.(cstr_name), nested_parameters_prepend kc
     (mvp_fields (mvp_copy_field_g kc base vc C cmd k) 0
       (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

(** Run 124 (L2a): the copy field and constructor over a capture-sort test
    [cso] (the [mk_pi] codomain) and a list of field sorts [csl]; the
    definitions above are the instances at [mvp_cap_sort_okb] and
    [mvp_copy_sorts_sh] by conversion ([_syn]). *)
Definition mvp_copy_field_gt (cso : sort -> nested_binder -> bool) (kc : list nested_binder) (base : nat)
  (vc : nested_field_view -> nested_field_view)
  (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term) : nested_field_view :=
  let m := #|kc| in
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (base + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_cap_sort_t cso kc k.1.2 cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    vc (mvp_view_of_term target (mvp_instance md) (mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

Definition mvp_copy_field_gbt (cso : sort -> nested_binder -> bool) (kc : list nested_binder) (base : nat)
  (vc : nested_field_view -> nested_field_view) (fb : nat -> term -> option nested_field_view)
  (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term) : nested_field_view :=
  match fb q tc with Some v => v | None => mvp_copy_field_gt cso kc base vc C cmd k q tc end.

(** Run 125 (D124-1, L2b): the field over an abstract fixed arm [fxt] (the
    target of a fixed field, a function of its instantiated type);
    [mvp_copy_field_gt] is the instance [fxt := mvp_beta_or_b target mvp_ssw]. *)
Definition mvp_copy_field_gft (cso : sort -> nested_binder -> bool) (fxt : term -> term) (kc : list nested_binder) (base : nat)
  (vc : nested_field_view -> nested_field_view)
  (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term) : nested_field_view :=
  let m := #|kc| in
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (base + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_cap_sort_t cso kc k.1.2 cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    vc (mvp_view_of_term target (mvp_instance md) (fxt (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

Definition mvp_copy_field_gbft (cso : sort -> nested_binder -> bool) (fxt : term -> term) (kc : list nested_binder) (base : nat)
  (vc : nested_field_view -> nested_field_view) (fb : nat -> term -> option nested_field_view)
  (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term) : nested_field_view :=
  match fb q tc with Some v => v | None => mvp_copy_field_gft cso fxt kc base vc C cmd k q tc end.

Lemma mvp_copy_field_gbft_beta cso kc base vc fb C cmd k q tc :
  mvp_copy_field_gbft cso (mvp_beta_or_b target mvp_ssw) kc base vc fb C cmd k q tc =
  mvp_copy_field_gbt cso kc base vc fb C cmd k q tc.
Proof. reflexivity. Qed.

Definition mvp_copy_constructor_gt (cso : sort -> nested_binder -> bool) (csl : nat -> context -> context)
  (kc : list nested_binder) (base : nat) (vc : nested_field_view -> nested_field_view)
  C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  let m := #|kc| in
  (c.(cstr_name), nested_parameters_prepend kc
     (mvp_fields (mvp_copy_field_gt cso kc base vc C cmd k) 0
       (csl 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Lemma mvp_copy_field_gt_syn kc base vc C cmd k q tc :
  mvp_copy_field_gt mvp_cap_sort_okb kc base vc C cmd k q tc = mvp_copy_field_g kc base vc C cmd k q tc.
Proof. reflexivity. Qed.

Lemma mvp_copy_field_gbt_syn kc base vc fb C cmd k q tc :
  mvp_copy_field_gbt mvp_cap_sort_okb kc base vc fb C cmd k q tc = mvp_copy_field_gb kc base vc fb C cmd k q tc.
Proof. reflexivity. Qed.

Lemma mvp_copy_constructor_gt_syn kc base vc C cmd k c :
  mvp_copy_constructor_gt mvp_cap_sort_okb (mvp_copy_sorts_sh target C cmd k kc) kc base vc C cmd k c =
  mvp_copy_constructor_g kc base vc C cmd k c.
Proof. reflexivity. Qed.

Lemma mvp_copy_sorts_sh_length C cmd k kc q T : #|mvp_copy_sorts_sh target C cmd k kc q T| = #|T|.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rw IH. Qed.

Lemma mvp_copy_field_g_old C cmd k q tc :
  mvp_copy_field_g (mvp_key_caps D kn target md k) (mvp_base D kn target md k) (mvp_view_c D kn target md) C cmd k q tc =
  mvp_copy_field_r15 D kn target md C cmd k q tc.
Proof. reflexivity. Qed.

Lemma mvp_copy_constructor_g_old C cmd k c :
  mvp_copy_constructor_g (mvp_key_caps D kn target md k) (mvp_base D kn target md k) (mvp_view_c D kn target md) C cmd k c =
  mvp_copy_constructor_r15 D kn target md C cmd k c.
Proof. rw /mvp_copy_constructor_g /mvp_copy_constructor_r15 mvp_copy_sorts_sh_eq. reflexivity. Qed.

Section Copy.
Context (ue : option LevelSet.t) (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (k : mvp_key) (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (kc : list nested_binder)
  (mt0 : mutual_inductive_body)
  (hmt0 : forall i b, nth_error mt0.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)))
  (hargs : mvp_args_capb_mt ue D target md mt0 kc k cmd = true)
  (mtb : mutual_inductive_body)
  (hmtb : forall i b, nth_error mtb.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices))).
(** Run 119 (D118-2, first half): the β alternatives of the key are read in
    a reference block [mtb] whose bodies agree with [mt] in sort and
    indices ([hmtb]), as [mt0] for the key arguments: [mvp_compile] for
    the present statements ([mvp_mt_old_body]; [mvp_beta_alt_mt] is then
    [mvp_beta_alt] by conversion, [mvp_beta_alt_mt_eq]). *)
(** Run 65 (decision F, option (i)): the key arguments are read in a block
    [mt0] whose bodies agree with [mt] in sort and indices ([hmt0]):
    [mvp_compile] for the old keys ([mvp_mt_old_body]; [hargs] is then
    [mvp_args_capb] by conversion, [mvp_args_capb_mt_eq]), the born block
    for the born ones. *)
Let C := k.1.1.
Let ui := k.1.2.
Let Σc := arities_env (Σ0, cmd.(ind_universes)) C cmd.

(** G6b (S1), layer (c): the capture telescope of the key.  The copies of a
    capturing key live in [params ,,, Γc]: the key arguments are typed there
    ([copy_arg_src]) and the copy fields follow.  For a capture-free key
    [Γc = []]. *)
Local Abbreviation caps := kc (only parsing).
Let Γc : context := nested_binders_context caps.

Lemma copy_caps_ok : mvp_cap_tel_wb ue D mvp_wx caps = true.
Proof. exact (mvp_args_capb_mt_telescope ue D target md mt0 _ _ _ hargs). Qed.

(** Run 127 (D126-1 (c)): from here to [End CopyA] the chain no longer reads
    the argument check [hargs]; it uses only the two facts it was used for,
    as section hypotheses: the capture telescope [hcapsA] and (declared
    below [copy_subslet_tgt_args]) the parameter substitution [hsubA].  The
    lemmas that depend on them carry the suffix [_ag]; after [End CopyA] the
    old names are restated as the instances at [hargs] ([copy_caps_ok],
    [copy_subslet_tgt_args]), with the same statements and implicit
    arguments (checked by a diff of [About] on every name of the module). *)
Section CopyA.
Context (hcapsA : mvp_cap_tel_wb ue D mvp_wx caps = true).

Lemma copy_caps_ok_ag : mvp_cap_tel_wb ue D mvp_wx caps = true.
Proof. exact hcapsA. Qed.


Lemma copy_caps_len : #|Γc| = #|caps|.
Proof. by rw /Γc /nested_binders_context List.length_rev length_map. Qed.

Lemma copy_cap_typed_ag nb : In nb caps ->
  (Σ ;;; [] |- nb.(nb_type) : tSort nb.(nb_sort)) × (closedn 0 nb.(nb_type)) ×
  (relevance_of_sort nb.(nb_sort) = nb.(nb_name).(binder_relevance)).
Proof.
  intros hin. have h := mvp_cap_tel_wb_in ue D _ _ nb copy_caps_ok_ag hin.
  destruct (mvp_cap_binder_wb_inv ue D nb h) as [hcu [hca [hr [[[hfree hck]|[L [eL [hlv [hck|hck]]]]]|[hpx [L [eL [hlv hck]]]]]]]].
  - split; [|split; [exact hca|exact hr]].
    exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] _ _ hck localenv_nil (mvp_ufreeb_wf Σ ue _ hue hfree)).
  - split; [|split; [exact hca|exact hr]].
    have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
    exact (mvp_check_app_sound _ _ Σ (fun _ => eq_refl) (mvp_poly_inst_sound Σ) (hup := hup) [] _ _ hck localenv_nil
             (mvp_levels_wb_wf Σ L _ hL hlv)).
  - (* run 117 (T2): the recorded sort is equal to the inferred one for the oracle *)
    split; [|split; [exact hca|exact hr]].
    have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
    exact (mvp_cap_sort_cvb_sound (lookup_global D) Σ (fun _ => eq_refl) (hup := hup) L _ _ hL hlv hck).
  - (* run 175 (cert 23): the [Prop]-aware level test, at [mvp_px] *)
    split; [|split; [exact hca|exact hr]].
    have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
    exact (mvp_check_app_sound _ _ Σ (fun _ => eq_refl) (mvp_poly_inst_sound Σ) (hup := hup) [] _ _ hck localenv_nil
             (mvp_levels_wbx_wf Σ true L _ (fun _ => mvp_px_ok hpx) hL hlv)).
Qed.

(** Run 124 (D123-1 (c), L2a): from here to the end of [Section Copy] the
    chain is stated over an abstract capture-sort test [cso] and the list of
    the copy field sorts [csl], given by its two equations at the sort
    [mvp_copy_sort_sh_t cso] ([hcsl0], [hcslS]).  The lemmas that mention
    them carry the suffix [_t]; the old names are restated after
    [End CopyT] as the instances at the syntactic test
    ([cso := mvp_cap_sort_okb], [csl := mvp_copy_sorts_sh target C cmd k kc]),
    by conversion. *)

Lemma copy_caps_wf_gen_ag (Σ' : global_env_ext) :
  (forall Γ B s, Σ ;;; [] |- B : tSort s -> closedn 0 B -> wf_local Σ' Γ -> Σ' ;;; Γ |- B : tSort s) ->
  forall Γ, wf_local Σ' Γ -> wf_local Σ' (Γ ,,, Γc).
Proof.
  intros hty.
  have gen : forall cs, (forall nb, In nb cs -> (Σ ;;; [] |- nb.(nb_type) : tSort nb.(nb_sort)) × (closedn 0 nb.(nb_type)) ×
      (relevance_of_sort nb.(nb_sort) = nb.(nb_name).(binder_relevance))) ->
    forall Γ, wf_local Σ' Γ -> wf_local Σ' (Γ ,,, nested_binders_context cs).
  { induction cs as [|b bs IH]; intros hc Γ hw; [exact hw|].
    have e : Γ ,,, nested_binders_context (b :: bs) = (Γ ,, nested_binder_decl b) ,,, nested_binders_context bs.
    { rw /nested_binders_context /app_context /= -app_assoc. reflexivity. }
    rw e. apply IH; [intros nb hin; apply hc; now right|].
    destruct (hc b (or_introl eq_refl)) as [ht [hcl hr]].
    apply localenv_cons_abs; [exact hw|]. split; [exact tt|]. exists b.(nb_sort). split; [exact (hty _ _ _ ht hcl hw)|].
    constructor. split; [reflexivity|exact hr]. }
  exact (gen caps copy_cap_typed_ag).
Qed.

Lemma copy_caps_fixed_ag : nested_map_context sw Γc = Γc.
Proof.
  rw /Γc /nested_binders_context. change (nested_map_context sw (List.rev ?Γ)) with (map (map_decl rn) (List.rev Γ)).
  rw map_rev map_map. f_equal. apply map_ext_in. intros nb hin.
  destruct (copy_cap_typed_ag nb hin) as [ht _]. have [hf _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
  rw /nested_binder_decl /map_decl /= hf. reflexivity.
Qed.

(** Run 196 (A1r): the container is the guarded image [mvp_zeta_gd] of
    the raw declared block [c0]; the image keeps its universes, arities and
    number of bodies ([mvp_zeta_gd_inv]) and is typed with the trivial
    positivity criterion ([mvp_zeta_gd_onI]). *)
Lemma copy_raw_sig : { c0 | lookup_global D C = Some (InductiveDecl c0) /\ cmd = NestedMvpZeta.mvp_zeta_gd C c0 }.
Proof.
  exact (mvp_container_sig D k cmd hcm).
Qed.

Lemma copy_decl_sig : { c0 | declared_minductive Σ0 C c0 /\ c0.(ind_universes) = cmd.(ind_universes) /\
  arities_decl c0 = arities_decl cmd /\ #|c0.(ind_bodies)| = #|cmd.(ind_bodies)| }.
Proof.
  destruct copy_raw_sig as [c0 [hl e]]. exists c0.
  have [eu [_ [_ [el ea]]]] := NestedMvpZeta.mvp_zeta_gd_inv C c0. rw -e in eu el ea.
  split; [unfold declared_minductive; apply lookup_global_Some_if_In; exact hl|].
  split; [exact (eq_sym eu)|split; [exact (eq_sym ea)|exact (eq_sym el)]].
Qed.

Lemma copy_udecl : on_udecl_prop Σ0 cmd.(ind_universes).
Proof.
  exact (mvp_container_udecl Σ0 wfΣ0 k cmd hcm).
Qed.

Lemma copy_icontainer_g : mvp_icontainer (mvp_npr_full cmd) /\ cmd.(ind_npars) = #|k.2|.
Proof. exact hico. Qed.

Lemma copy_onI : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σ0, cmd.(ind_universes)) C cmd.
Proof.
  destruct copy_raw_sig as [c0 [hl e]]. have [eu _] := NestedMvpZeta.mvp_zeta_gd_inv C c0. rw e eu.
  exact (mvp_zeta_gd_onI Σ0 C c0 wfΣ0 hl).
Qed.

Lemma copy_params_closed : closed_ctx cmd.(ind_params).
Proof. exact (closed_wf_local (Σ := (Σ0, cmd.(ind_universes))) wfΣ0 (onParams copy_onI)). Qed.

(** G1 x G2: a container typing in the container's own universe context,
    read at the key instance; the arities environment of the container is
    completed there. *)
Lemma copy_univ_typing Γ t T : cmd.(ind_bodies) <> [] -> Σc ⨾ Γ ⊢ t : T -> (Σ0, cmd.(ind_universes)) ⨾ Γ ⊢ t : T.
Proof.
  intros hne ht. destruct copy_decl_sig as [c0 [hd [eu [ea el]]]].
  have hne0 : c0.(ind_bodies) <> [].
  { intros h0. apply hne. apply List.length_zero_iff_nil. rw -el h0. reflexivity. }
  have ht0 : arities_env (Σ0, cmd.(ind_universes)) C c0 ⨾ Γ ⊢ t : T by rw /arities_env ea; exact ht.
  exact (typing_complete (Σ := (Σ0, cmd.(ind_universes))) wfΣ0 hd hne0 ht0).
Qed.

Lemma copy_univ_inst Γ t T : (Σ0, cmd.(ind_universes)) ⨾ Γ ⊢ t : T -> Σ ⨾ Γ@[ui] ⊢ t@[ui] : T@[ui].
Proof.
  destruct copy_decl_sig as [c0 [hd [eu _]]]. move: hcons. rw -eu. intros hc ht.
  exact (typing_subst_instance_decl Σ Γ t T C (InductiveDecl c0) ui wfΣ0
    (declared_minductive_to_gen (wfΣ := wfΣ0) hd) ht hc).
Qed.

Lemma copy_univ_inst_wf Γ : wf_local (Σ0, cmd.(ind_universes)) Γ -> wf_local Σ Γ@[ui].
Proof.
  destruct copy_decl_sig as [c0 [hd [eu _]]]. move: hcons. rw -eu. intros hc hw.
  exact (wf_local_subst_instance_decl Σ Γ C (InductiveDecl c0) ui wfΣ0
    (declared_minductive_to_gen (wfΣ := wfΣ0) hd) hw hc).
Qed.

(** G2: the container's staged typing, read at the occurrence instance. *)
Lemma copy_inst_typing Γ t T : cmd.(ind_bodies) <> [] -> Σc ⨾ Γ ⊢ t : T -> Σ ⨾ Γ@[ui] ⊢ t@[ui] : T@[ui].
Proof. intros hne ht. exact (copy_univ_inst _ _ _ (copy_univ_typing _ _ _ hne ht)). Qed.

Lemma copy_swap_target : sw target = kn.
Proof. rw /sw /mvp_swap. case: eqb_spec => [h|_]; [congruence|]. now rw eqb_refl. Qed.

Lemma copy_params_src : wf_local Σs md.(ind_params).
Proof.
  exact (PCUICWeakeningEnvTyp.weaken_wf_local Σ Σs.1 _ wfΣ0 (nested_arities_extends Σ kn md) mvp_wf_source mvp_params_wf).
Qed.

Lemma copy_closed_src Γ a T : Σ ⨾ [] ⊢ a : T -> closedn 0 a -> closedn 0 T -> wf_local Σs Γ -> Σs ⨾ Γ ⊢ a : T.
Proof.
  intros ht hca hcT hw.
  have h2 : Σs ;;; [] ,,, [] |- a : T.
  { exact (weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have hw' : wf_local Σs ([] ,,, Γ) by rw app_context_nil_l; exact hw.
  have h3 := weakening_typing (gcc := gcc) (wfΣ := mvp_wf_source) hw' h2.
  rw (lift_closed _ _ _ hca) (lift_closed _ _ _ hcT) /= !app_context_nil_l in h3. exact h3.
Qed.

Lemma copy_caps_wf_src_ag Γ : wf_local Σs Γ -> wf_local Σs (Γ ,,, Γc).
Proof.
  apply copy_caps_wf_gen_ag. intros Γ0 B s ht hcl hw. exact (copy_closed_src _ _ _ ht hcl eq_refl hw).
Qed.

Lemma copy_caps_wf_tgt_ag (wfΣt : wf Σt.1) Γ : wf_local Σt Γ -> wf_local Σt (Γ ,,, Γc).
Proof. apply copy_caps_wf_gen_ag. intros Γ0 B s ht hcl hw. exact (mvp_closed_typed_target wfΣt _ _ _ ht hcl hw). Qed.

Lemma copy_caps_src_ag : wf_local Σs (md.(ind_params) ,,, Γc).
Proof. exact (copy_caps_wf_src_ag _ copy_params_src). Qed.

(** G7b-2: the parameters followed by the capture telescope, in the
    environment of the checks. *)
Lemma copy_params_caps_wf0_ag : wf_local Σ (md.(ind_params) ,,, Γc).
Proof.
  apply (copy_caps_wf_gen_ag Σ); [|exact mvp_params_wf].
  intros Γ B s ht hca hw.
  have h2 : Σ ;;; [] ,,, [] |- B : tSort s by exact ht.
  have hw' : wf_local Σ ([] ,,, Γ) by rw app_context_nil_l; exact hw.
  have h3 := weakening_typing (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ0) hw' h2.
  rw (lift_closed _ _ _ hca) /= !app_context_nil_l in h3. exact h3.
Qed.

(** The key arguments, typed in the source after the capture telescope. *)
(** G7c-1: closed terms of the base environment in any of its contexts. *)
Lemma copy_closed_0 Γ a T : Σ ;;; [] |- a : T -> closedn 0 a -> closedn 0 T -> wf_local Σ Γ -> Σ ;;; Γ |- a : T.
Proof.
  intros ht hca hcT hw.
  have h2 : Σ ;;; [] ,,, [] |- a : T by exact ht.
  have hw' : wf_local Σ ([] ,,, Γ) by rw app_context_nil_l; exact hw.
  have h3 := weakening_typing (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ0) hw' h2.
  rw (lift_closed _ _ _ hca) (lift_closed _ _ _ hcT) /= !app_context_nil_l in h3. exact h3.
Qed.

(** G7c-1: an original body at checked index arguments over any context
    extending the parameters (the G7b-2 argument, context generalised). *)
Lemma copy_iind_src Ξ j b idx :
  nth_error md.(ind_bodies) j = Some b ->
  wf_local Σ (md.(ind_params) ,,, Ξ) -> wf_local Σs (md.(ind_params) ,,, Ξ) ->
  forallb (mvp_cidx_arg_okb ue) idx ->
  mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,, Ξ) idx (List.rev (lift_context #|Ξ| 0 b.(ind_indices))) ->
  map rn idx = idx ×
  Σs ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ| ++ idx) : tSort b.(ind_sort).
Proof.
  intros hb hw0 hws hix hck.
  have hu : forallb (wf_universes Σ) idx.
  { apply forallb_forall. intros t ht. move: (proj1 (forallb_forall _ _) hix t ht) => /andP [_ hf].
    exact (mvp_ufreeb_wf Σ ue t hue hf). }
  have hwI : wf_local Σ (md.(ind_params) ,,, Ξ ,,, lift_context #|Ξ| 0 b.(ind_indices)).
  { exact (weakening_wf_local (Σ := Σ) (wfΣ := wfΣ0) (mvp_indices_wf _ _ hb) hw0). }
  have huΔ : forallb (fun d => wf_universes Σ d.(decl_type)) (List.rev (lift_context #|Ξ| 0 b.(ind_indices))).
  { rw forallb_rev. have h := wf_local_decl_universes Σ wfΣ0 _ hwI.
    rw /app_context forallb_app in h. exact (proj1 (andb_prop _ _ h)). }
  have ci : ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) (md.(ind_params) ,,, Ξ) idx
    (List.rev (lift_context #|Ξ| 0 b.(ind_indices))).
  { exact (mvp_inst_check_sound (lookup_global D) mvp_mono_inst Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) _ _ _ hck
      hw0 hu huΔ). }
  have ci1 : ctx_inst (typing Σ) (md.(ind_params) ,,, Ξ) idx (List.rev (lift_context #|Ξ| 0 b.(ind_indices))).
  { exact (ctx_inst_impl _ _ _ _ _ ci (fun t T h => unlift_TermTyp h)). }
  have hfix : forallb (fun t => rn t == t) idx.
  { refine (ctx_inst_forallb _ _ _ _ _ _ ci1). intros t T ht.
    have [hft _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes. apply/eqb_spec. exact hft. }
  have hfm : map rn idx = idx.
  { rw -{2}(map_id idx). apply map_ext_in. intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hfix t ht). }
  have ci2 : ctx_inst (typing Σs) (md.(ind_params) ,,, Ξ) idx (List.rev (lift_context #|Ξ| 0 b.(ind_indices))).
  { exact (ctx_inst_impl _ _ _ _ _ ci1 (fun t T ht => weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md))). }
  split; [exact hfm|].
  apply (mvp_type_iind_src Ξ j b idx hb hws).
  rw (mvp_indices_inst _ _ hb) (params_tele_lift _ _ _ (mvp_indices_closed _ _ hb)).
  exact ci2.
Qed.

(** Run 35 (S2 leaf with index arguments): the same at index arguments
    accepted by the lift-aware level test and the conversion-aware instance
    check at the copy-side oracle (leaf [clamn_leaf_w] of the telescope
    spec).  The typing of the index arguments lives in [Σ], the environment
    without the block, exactly as above. *)
Lemma copy_iind_src_w Ξ j b idx L :
  nth_error md.(ind_bodies) j = Some b ->
  wf_local Σ (md.(ind_params) ,,, Ξ) -> wf_local Σs (md.(ind_params) ,,, Ξ) ->
  ue = Some L ->
  forallb (fun t => closedu 0 t && mvp_levels_wb L t) idx ->
  mvp_inst_check_cvi (lookup_global D) mvp_poly_inst (mvp_copy_cv D) (md.(ind_params) ,,, Ξ) idx
    (List.rev (lift_context #|Ξ| 0 b.(ind_indices))) ->
  map rn idx = idx ×
  Σs ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ| ++ idx) : tSort b.(ind_sort).
Proof.
  intros hb hw0 hws eL hix hck.
  have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
  have hu : forallb (wf_universes Σ) idx.
  { apply forallb_forall. intros t ht. move: (proj1 (forallb_forall _ _) hix t ht) => /andP [_ hf].
    exact (mvp_levels_wb_wf Σ L _ hL hf). }
  have hwI : wf_local Σ (md.(ind_params) ,,, Ξ ,,, lift_context #|Ξ| 0 b.(ind_indices)).
  { exact (weakening_wf_local (Σ := Σ) (wfΣ := wfΣ0) (mvp_indices_wf _ _ hb) hw0). }
  have huΔ : forallb (fun d => wf_universes Σ d.(decl_type)) (List.rev (lift_context #|Ξ| 0 b.(ind_indices))).
  { rw forallb_rev. have h := wf_local_decl_universes Σ wfΣ0 _ hwI.
    rw /app_context forallb_app in h. exact (proj1 (andb_prop _ _ h)). }
  have hcvs : mvp_cv_sound Σ (mvp_copy_cv D)
    by exact (mvp_cv_ext_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) D).
  have ci : ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) (md.(ind_params) ,,, Ξ) idx
    (List.rev (lift_context #|Ξ| 0 b.(ind_indices))).
  { exact (mvp_inst_check_cvi_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
      _ _ _ hck hw0 hu huΔ). }
  have ci1 : ctx_inst (typing Σ) (md.(ind_params) ,,, Ξ) idx (List.rev (lift_context #|Ξ| 0 b.(ind_indices))).
  { exact (ctx_inst_impl _ _ _ _ _ ci (fun t T h => unlift_TermTyp h)). }
  have hfix : forallb (fun t => rn t == t) idx.
  { refine (ctx_inst_forallb _ _ _ _ _ _ ci1). intros t T ht.
    have [hft _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes. apply/eqb_spec. exact hft. }
  have hfm : map rn idx = idx.
  { rw -{2}(map_id idx). apply map_ext_in. intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hfix t ht). }
  have ci2 : ctx_inst (typing Σs) (md.(ind_params) ,,, Ξ) idx (List.rev (lift_context #|Ξ| 0 b.(ind_indices))).
  { exact (ctx_inst_impl _ _ _ _ _ ci1 (fun t T ht => weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md))). }
  split; [exact hfm|].
  apply (mvp_type_iind_src Ξ j b idx hb hws).
  rw (mvp_indices_inst _ _ hb) (params_tele_lift _ _ _ (mvp_indices_closed _ _ hb)).
  exact ci2.
Qed.

(** G7c-1: what an indexed lambda key argument provides: its shape, its
    closed domain, and its body typed over the captures and the binder. *)
Lemma copy_clam_src_ag a p : mvp_clam_arg_mb ue D target md caps ui a p = true ->
  ∑ na na' sA j bd A idx,
    a = tLambda na sA (Sort.super bd.(ind_sort)) A (tSort bd.(ind_sort))
          (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ idx)) ×
    p.(decl_type)@[ui] = tProd na' sA (Sort.super bd.(ind_sort)) A (tSort bd.(ind_sort)) ×
    na'.(binder_relevance) = na.(binder_relevance) × closedn 0 A × rn A = A × map rn idx = idx ×
    Σ ;;; [] |- A : tSort sA × relevance_of_sort sA = na.(binder_relevance) ×
    nth_error md.(ind_bodies) j = Some bd ×
    Σs ;;; md.(ind_params) ,,, (vass na sA A :: Γc) |-
      tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ idx) : tSort bd.(ind_sort).
Proof.
  intros hc.
  destruct (mvp_clam_arg_mb_inv _ _ _ _ _ _ _ _ hc) as (na & na' & sA & b & j & bd & A & idx & ea & ep & hrel & hcu & hfree & hca & hck & hr & hb & eb & hix & hic).
  subst b.
  have hA0 : Σ ;;; [] |- A : tSort sA.
  { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] A _ hck localenv_nil (mvp_ufreeb_wf Σ ue A hue hfree)). }
  have [hfA _] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have hAs : Σs ;;; md.(ind_params) ,,, Γc |- A : tSort sA := copy_closed_src _ _ _ hA0 hca eq_refl copy_caps_src_ag.
  have hA1 : Σ ;;; md.(ind_params) ,,, Γc |- A : tSort sA := copy_closed_0 _ _ _ hA0 hca eq_refl copy_params_caps_wf0_ag.
  have hws : wf_local Σs (md.(ind_params) ,,, (vass na sA A :: Γc)).
  { apply localenv_cons_abs; [exact copy_caps_src_ag|].
    split; [exact tt|]. exists sA. split; [exact hAs|]. constructor. split; [reflexivity|exact hr]. }
  have hw0 : wf_local Σ (md.(ind_params) ,,, (vass na sA A :: Γc)).
  { apply localenv_cons_abs; [exact copy_params_caps_wf0_ag|].
    split; [exact tt|]. exists sA. split; [exact hA1|]. constructor. split; [reflexivity|exact hr]. }
  have hic' : mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,, (vass na sA A :: Γc)) idx
    (List.rev (lift_context #|vass na sA A :: Γc| 0 bd.(ind_indices))).
  { cbn [length]. rw copy_caps_len. exact hic. }
  have [hfm hI] := copy_iind_src (vass na sA A :: Γc) j bd idx hb hw0 hws hix hic'.
  cbn [length] in hI. rw copy_caps_len in hI.
  exists na, na', sA, j, bd, A, idx.
  repeat split; try assumption.
Qed.

(** The same body in the target environment. *)
Lemma copy_clam_tgt_ag na sA j bd A idx : rn A = A -> map rn idx = idx ->
  Σs ;;; md.(ind_params) ,,, (vass na sA A :: Γc) |-
    tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ idx) : tSort bd.(ind_sort) ->
  Σt ;;; md.(ind_params) ,,, (vass na sA A :: Γc) |-
    tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ idx) : tSort bd.(ind_sort).
Proof.
  intros hfA hfm hI.
  have h := mvp_typing_swap _ _ _ hI.
  have hpars : map rn (mvp_params_at #|md.(ind_params)| (S #|caps|)) = mvp_params_at #|md.(ind_params)| (S #|caps|).
  { rw /mvp_params_at map_map. reflexivity. }
  rw mvp_params_app in h.
  change (nested_map_context sw (vass na sA A :: Γc)) with (vass na sA (rn A) :: nested_map_context sw Γc) in h.
  rw copy_caps_fixed_ag hfA in h.
  cbn [nested_map_names] in h. rw /nested_map_inductive /= map_app mvp_swap_kn hpars hfm in h.
  exact h.
Qed.

(** G7c-3: lambda telescope key arguments [fun x1 .. xn => I_j pars idx].
    [mvp_lam_tele a] is the telescope of the lambdas of [a], innermost
    first. *)
Fixpoint mvp_lam_tele (a : term) : context :=
  match a with
  | tLambda na sA _ A _ t => mvp_lam_tele t ++ [vass na sA A]
  | _ => []
  end.

Lemma copy_map_context_app (Γ1 Γ2 : context) :
  nested_map_context sw (Γ1 ++ Γ2) = nested_map_context sw Γ1 ++ nested_map_context sw Γ2.
Proof. by rw /nested_map_context /map_context map_app. Qed.

Lemma copy_tele_eqb_sort b Y : mvp_tele_eqb (tSort b) Y = true -> Y = tSort b.
Proof. destruct Y; try discriminate. cbn [mvp_tele_eqb]. intros e. apply eqb_eq in e. by subst. Qed.

Lemma copy_tele_eq X : forall Y, mvp_tele_eqb X Y = true ->
  PCUICEquality.eq_term empty_global_env Σs X Y × PCUICEquality.eq_term empty_global_env Σs Y X.
Proof.
  induction X; intros Y; destruct Y; cbn [mvp_tele_eqb]; try discriminate.
  - intros e. apply eqb_eq in e. subst. split; reflexivity.
  - move=> /andP [/andP [/andP [/andP [e1 e2] e3] e4] h].
    apply eqb_eq in e1, e2, e3, e4. subst.
    destruct (IHX2 _ h) as [h1 h2].
    split; constructor; first [reflexivity | exact e4 | exact (eq_sym e4) | exact h1 | exact h2 | idtac].
Qed.

Lemma copy_tele_ok Γ T s : mvp_tele_wb ue D T s = true -> wf_local Σs Γ ->
  (forall b, T = tSort b -> wf_sort Σs b) ->
  (rn T = T) × closedn 0 T × Σs ;;; Γ |- T : tSort s.
Proof.
  rw /mvp_tele_wb. destruct (mvp_tele_okb ue D T s) eqn:h; last first.
  { (* Run 43: the telescope accepted by the conversion-aware inference *)
    intros hi hw _. destruct (mvp_tele_ib_inv _ _ _ _ hi) as (L & eL & hcu & hcl & hcs & hlv & hinf).
    have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
    have hcvs : mvp_cv_sound Σ (mvp_copy_cv D)
      by exact (mvp_cv_ext_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) D).
    have h0 : Σ ;;; [] |- T : tSort s.
    { exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
        T [] _ hinf localenv_nil (mvp_levels_wb_wf Σ L _ hL hlv)). }
    have [hf _] := typing_fixed Σ _ _ _ sw wfΣ0 h0 mvp_swap_fixes.
    split; [exact hf|split; [exact hcl|]]. exact (copy_closed_src _ _ _ h0 hcl eq_refl hw). }
  intros _ hw hb. destruct T; try discriminate.
  - cbn [mvp_tele_okb] in h. apply eqb_eq in h. subst s. split; [reflexivity|split; [reflexivity|]].
    apply type_Sort; [exact hw|exact (hb _ eq_refl)].
  - move: h. rw /mvp_tele_okb => /andP [/andP [/andP [/andP [hcu hfree] hcl] hck] _].
    pose proof (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] _ _ hck localenv_nil (mvp_ufreeb_wf Σ ue _ hue hfree)) as h0.
    have [hf _] := typing_fixed Σ _ _ _ sw wfΣ0 h0 mvp_swap_fixes.
    split; [exact hf|split; [exact hcl|]]. exact (copy_closed_src _ _ _ h0 hcl eq_refl hw).
Qed.

(** Run 43: a lambda domain accepted by [mvp_dom_wb] is a type of the
    environment without the block. *)
Lemma copy_dom_ok A s : mvp_dom_wb ue D A s = true -> Σ ;;; [] |- A : tSort s.
Proof.
  rw /mvp_dom_wb. destruct (mvp_dom_okb ue D A s) eqn:h.
  - intros _. move: h. rw /mvp_dom_okb. move=> /andP [/andP [/andP [hcu hfree] hcl] hck].
    exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] A _ hck localenv_nil (mvp_ufreeb_wf Σ ue A hue hfree)).
  - intros hi. destruct (mvp_dom_ib_inv _ _ _ _ hi) as (L & eL & hcu & hcl & hlv & hinf).
    have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
    have hcvs : mvp_cv_sound Σ (mvp_copy_cv D)
      by exact (mvp_cv_ext_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) D).
    exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
        A [] _ hinf localenv_nil (mvp_levels_wb_wf Σ L _ hL hlv)).
Qed.

Lemma copy_clamn_sort_inv Δ a s : mvp_clamn_spec ue D target md caps Δ a (tSort s) -> mvp_lam_tele a = [].
Proof. intros h. inversion h; reflexivity. Qed.

(** E2 stage 3 (K1): the body [bdy] of the telescope is the block under
    outer lifts; the block is typed at its own sort, which is the source of
    the innermost lift ([mvp_up_src]) or, without a lift, the sort [sT] of
    the telescope type. *)
Lemma copy_clamn_src Δ a T : mvp_clamn_spec ue D target md caps Δ a T ->
  wf_local Σ (md.(ind_params) ,,, (Δ ++ Γc)) -> wf_local Σs (md.(ind_params) ,,, (Δ ++ Γc)) ->
  (rn (rn a) = a) × closedn 0 T ×
  (Σs ;;; md.(ind_params) ,,, (Δ ++ Γc) |- rn a : T) ×
  ∑ bdy sT j bd idx,
    (mvp_lam_body #|mvp_lam_tele a| a = Some bdy) ×
    (mvp_strip_up bdy = tInd (mkInd target j) (mvp_instance md)
       (mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a ++ Δ| + #|caps|) ++ idx)) ×
    (mvp_tele_sort T = Some sT) ×
    (match mvp_up_src bdy with Some b => b | None => sT end = bd.(ind_sort)) ×
    (nested_map_context sw (mvp_lam_tele a) = mvp_lam_tele a) ×
    All (fun d => (d.(decl_body) = None) × closedn 0 d.(decl_type)) (mvp_lam_tele a) ×
    (map rn idx = idx) ×
    Σs ;;; md.(ind_params) ,,, (mvp_lam_tele a ++ Δ ++ Γc) |-
      tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a ++ Δ| + #|caps|) ++ idx) : tSort bd.(ind_sort).
Proof.
  induction 1 as [Δ j bd idx hb hix hic | Δ j bd idx L hb eL hix hic
    | Δ na na' sA sS A B t T' hrel hdom hr hnp heq hB hT hsp IH
    | Δ s1 s2 A hu h1 h2 hsp IH]; intros hw0 hws.
  - have ectx : md.(ind_params) ,,, nested_binders_context caps ,,, Δ = md.(ind_params) ,,, (Δ ++ Γc) by rw /app_context app_assoc.
    have hic' : mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,, (Δ ++ Γc)) idx
      (List.rev (lift_context #|Δ ++ Γc| 0 bd.(ind_indices))).
    { rw length_app copy_caps_len -ectx. exact hic. }
    have [hfm hI] := copy_iind_src (Δ ++ Γc) j bd idx hb hw0 hws hix hic'.
    rw length_app copy_caps_len in hI.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| (#|Δ| + #|caps|)) = mvp_params_at #|md.(ind_params)| (#|Δ| + #|caps|).
    { rw /mvp_params_at map_map. reflexivity. }
    split.
    { cbn [nested_map_names]. rw /nested_map_inductive /= !map_app copy_swap_target ?hpars ?hfm mvp_swap_kn ?hpars ?hfm. reflexivity. }
    split; [reflexivity|]. split.
    { cbn [nested_map_names]. rw /nested_map_inductive /= map_app copy_swap_target hpars hfm. exact hI. }
    exists (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (#|Δ| + #|caps|) ++ idx)), bd.(ind_sort), j, bd, idx.
    cbn [mvp_lam_tele mvp_lam_body length app mvp_strip_up mvp_up_src mvp_tele_sort].
    repeat split; try assumption. constructor.
  - have ectx : md.(ind_params) ,,, nested_binders_context caps ,,, Δ = md.(ind_params) ,,, (Δ ++ Γc) by rw /app_context app_assoc.
    have hic' : mvp_inst_check_cvi (lookup_global D) mvp_poly_inst (mvp_copy_cv D) (md.(ind_params) ,,, (Δ ++ Γc)) idx
      (List.rev (lift_context #|Δ ++ Γc| 0 bd.(ind_indices))).
    { rw length_app copy_caps_len -ectx. exact hic. }
    have [hfm hI] := copy_iind_src_w (Δ ++ Γc) j bd idx L hb hw0 hws eL hix hic'.
    rw length_app copy_caps_len in hI.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| (#|Δ| + #|caps|)) = mvp_params_at #|md.(ind_params)| (#|Δ| + #|caps|).
    { rw /mvp_params_at map_map. reflexivity. }
    split.
    { cbn [nested_map_names]. rw /nested_map_inductive /= !map_app copy_swap_target ?hpars ?hfm mvp_swap_kn ?hpars ?hfm. reflexivity. }
    split; [reflexivity|]. split.
    { cbn [nested_map_names]. rw /nested_map_inductive /= map_app copy_swap_target hpars hfm. exact hI. }
    exists (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (#|Δ| + #|caps|) ++ idx)), bd.(ind_sort), j, bd, idx.
    cbn [mvp_lam_tele mvp_lam_body length app mvp_strip_up mvp_up_src mvp_tele_sort].
    repeat split; try assumption. constructor.
  - have hA0 : Σ ;;; [] |- A : tSort sA := copy_dom_ok _ _ hdom.
    have hca : closedn 0 A = true := proj2 (mvp_dom_wb_closed _ _ _ _ hdom).
    have [hfA _] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
    have hAs : Σs ;;; md.(ind_params) ,,, (Δ ++ Γc) |- A : tSort sA := copy_closed_src _ _ _ hA0 hca eq_refl hws.
    have hA1 : Σ ;;; md.(ind_params) ,,, (Δ ++ Γc) |- A : tSort sA := copy_closed_0 _ _ _ hA0 hca eq_refl hw0.
    have hlA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
      lift_typing typing Σs (md.(ind_params) ,,, (Δ ++ Γc)) (j_vass_s nb A sA).
    { intros nb e. split; [exact tt|]. exists sA. split; [exact hAs|]. constructor. split; [reflexivity|exact (eq_trans hr (eq_sym e))]. }
    have hwA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
      wf_local Σs (md.(ind_params) ,,, (vass nb sA A :: Δ ++ Γc)).
    { intros nb e. apply localenv_cons_abs; [exact hws|exact (hlA nb e)]. }
    have hw0' : wf_local Σ (md.(ind_params) ,,, ((vass na sA A :: Δ) ++ Γc)).
    { apply localenv_cons_abs; [exact hw0|].
      split; [exact tt|]. exists sA. split; [exact hA1|]. constructor. split; [reflexivity|exact hr]. }
    destruct (IH hw0' (hwA na eq_refl)) as (hrr & hcT' & htt & bdy & sT & j & bd & idx & hbody & hstrip & hsort & hsrc0 & hctx & hall & hfm & hI).
    have hwfT : forall b, T' = tSort b -> wf_sort Σs b.
    { intros b e. subst T'. exact (mvp_wf_sort_source _ _ _ htt). }
    have hwfB : forall b, B = tSort b -> wf_sort Σs b.
    { intros b e. subst B. exact (hwfT b (copy_tele_eqb_sort _ _ heq)). }
    have [hfB [hcB hBt]] := copy_tele_ok (md.(ind_params) ,,, (vass na sA A :: Δ ++ Γc)) B sS hB (hwA na eq_refl) hwfB.
    have hTt : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
      Σs ;;; md.(ind_params) ,,, (vass nb sA A :: Δ ++ Γc) |- T' : tSort sS.
    { intros nb e. exact (copy_tele_ok _ T' sS hT (hwA nb e) hwfT).2.2. }
    have [eq1 eq2] := copy_tele_eq B T' heq.
    have hbody' : Σs ;;; md.(ind_params) ,,, (vass na sA A :: Δ ++ Γc) |- rn t : B.
    { eapply type_Conv.
      - exact htt.
      - exact hBt.
      - apply (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := mvp_wf_source)); [exact (hTt na eq_refl)|exact hBt|exact eq2]. }
    have hP1 : Σs ;;; md.(ind_params) ,,, (Δ ++ Γc) |- tProd na sA sS A B : tSort (Sort.sort_of_product sA sS).
    { apply type_Prod; [exact (hlA na eq_refl)|exact hBt]. }
    have hP2 : Σs ;;; md.(ind_params) ,,, (Δ ++ Γc) |- tProd na' sA sS A T' : tSort (Sort.sort_of_product sA sS).
    { apply type_Prod; [exact (hlA na' hrel)|exact (hTt na' hrel)]. }
    split.
    { cbn [nested_map_names]. rw hrr hfA hfB hfA hfB. reflexivity. }
    split.
    { cbn [closedn]. rw hca /=. exact (closed_upwards (k := 0) 1 hcT' ltac:(lia)). }
    split.
    { cbn [nested_map_names]. rw hfA hfB. eapply type_Conv.
      - eapply type_Lambda; [exact (hlA na eq_refl)|exact hBt|exact hbody'].
      - exact hP2.
      - apply (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := mvp_wf_source)); [exact hP1|exact hP2|].
        constructor; first [reflexivity | exact (eq_sym hrel) | exact eq1 | idtac]. }
    exists bdy, sT, j, bd, idx.
    have el : #|mvp_lam_tele (tLambda na sA sS A B t)| = S #|mvp_lam_tele t|.
    { cbn [mvp_lam_tele]. rw length_app /=. lia. }
    have ea : (mvp_lam_tele (tLambda na sA sS A B t)) ++ Δ = mvp_lam_tele t ++ vass na sA A :: Δ.
    { cbn [mvp_lam_tele]. rw -app_assoc. reflexivity. }
    have ea2 : (mvp_lam_tele (tLambda na sA sS A B t)) ++ Δ ++ Γc = mvp_lam_tele t ++ (vass na sA A :: Δ) ++ Γc.
    { cbn [mvp_lam_tele]. rw -app_assoc. reflexivity. }
    rw ea ea2 el. cbn [mvp_lam_body].
    repeat split; try assumption.
    + cbn [mvp_lam_tele]. rw copy_map_context_app hctx.
      change (nested_map_context sw [vass na sA A]) with [vass na sA (rn A)]. rw hfA. reflexivity.
    + cbn [mvp_lam_tele]. apply All_app_inv; [exact hall|]. constructor; [|constructor]. split; [reflexivity|exact hca].
  - (* E2 stage 3 (K1): an outer lift of the body *)
    destruct (IH hw0 hws) as (hrr & hcT' & htt & bdy & sT & j & bd & idx & hbody & hstrip & hsort & hsrc0 & hctx & hall & hfm & hI).
    have etl : mvp_lam_tele A = [] by exact (copy_clamn_sort_inv _ _ _ hsp).
    rw etl in hbody, hstrip, hI. cbn [length mvp_lam_body app] in hbody, hstrip, hI. injection hbody as <-.
    cbn [mvp_tele_sort] in hsort. injection hsort as <-.
    have hw2 : wf_sort Σ s2.
    { move: h2. rw /mvp_ue_sortb => /andP [_ h2]. revert h2. generalize hue. generalize ue.
      intros [L|] hL h2; [|discriminate]. apply/wf_sort_reflect. exact (mvp_sort_okb_wf Σ L s2 hL h2). }
    split; [cbn [nested_map_names]; rw hrr; reflexivity|].
    split; [reflexivity|]. split.
    { cbn [nested_map_names]. apply type_Up; [exact htt|exact hw2|exact (mvp_up_sound_ext Σ hup _ _ hu)]. }
    exists (tUp s1 s2 A), s2, j, bd, idx. cbn [mvp_lam_tele mvp_lam_body length app mvp_strip_up mvp_up_src mvp_tele_sort].
    repeat split; try assumption. constructor.
Qed.

(** The body of a lambda telescope key argument in the target
    environment, over its telescope. *)
Lemma copy_clamn_tgt_ag a p : mvp_clamn_arg_mb ue D target md caps ui a p = true ->
  ∑ bdy sT j bd idx,
    (mvp_lam_body #|mvp_lam_tele a| a = Some bdy) ×
    (mvp_strip_up bdy = tInd (mkInd target j) (mvp_instance md)
       (mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a| + #|caps|) ++ idx)) ×
    (mvp_tele_sort (p.(decl_type)@[ui]) = Some sT) ×
    (match mvp_up_src bdy with Some b => b | None => sT end = bd.(ind_sort)) ×
    All (fun d => (d.(decl_body) = None) × closedn 0 d.(decl_type)) (mvp_lam_tele a) ×
    Σt ;;; md.(ind_params) ,,, (mvp_lam_tele a ++ Γc) |-
      tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a| + #|caps|) ++ idx) : tSort bd.(ind_sort).
Proof.
  rw /mvp_clamn_arg_mb => hc. apply mvp_clamn_mbP in hc.
  destruct (copy_clamn_src [] a _ hc copy_params_caps_wf0_ag copy_caps_src_ag) as (_ & _ & _ & bdy & sT & j & bd & idx & hbody & hstrip & hsort & hsrc0 & hctx & hall & hfm & hI).
  rw app_nil_r in hstrip, hI. cbn [app] in hI.
  exists bdy, sT, j, bd, idx. repeat split; try assumption.
  have h := mvp_typing_swap _ _ _ hI.
  have hpars : map rn (mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a| + #|caps|)) = mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a| + #|caps|).
  { rw /mvp_params_at map_map. reflexivity. }
  have ec : nested_map_context sw (mvp_lam_tele a ++ Γc) = mvp_lam_tele a ++ Γc.
  { rw copy_map_context_app hctx copy_caps_fixed_ag. reflexivity. }
  rw mvp_params_app ec in h.
  cbn [nested_map_names] in h. rw /nested_map_inductive /= map_app mvp_swap_kn hpars hfm in h.
  exact h.
Qed.

Lemma copy_arg_src_ag a p : mvp_arg_r9_capb ue D target md caps ui a p = true ->
  rn (rn a) = a × closedn 0 (p.(decl_type)@[ui]) × Σs ;;; md.(ind_params) ,,, Γc |- rn a : p.(decl_type)@[ui].
Proof.
  rw /mvp_arg_r9_capb. destruct (mvp_par_arg_okb ue D md caps ui a p) eqn:hpar0.
  { (* gate gap (d2): a parameter variable of the block *)
    intros _. destruct (mvp_par_arg_okb_inv _ _ _ _ _ _ _ hpar0) as (i & d & T' & -> & hn & et & hcT & _).
    split; [reflexivity|split; [exact hcT|]].
    cbn [nested_map_names].
    have hnth : nth_error (md.(ind_params) ,,, Γc) (#|caps| + i) = Some d.
    { rw /app_context nth_error_app_ge; [rw copy_caps_len; lia|].
      rw copy_caps_len. replace (#|caps| + i - #|caps|) with i by lia. exact hn. }
    have h := type_Rel Σs _ _ _ copy_caps_src_ag hnth.
    have hcl' : closedn 0 d.(decl_type) by rw et; exact hcT.
    have e := lift_closed (S (#|caps| + i)) 0 _ hcl'. rw e in h. rw -et. exact h. }
  rw orb_false_r.
  destruct (mvp_up_arg_okb ue D ui a p) eqn:hup0.
  { (* E2 stage 1b: a closed key argument with lifts *)
    intros _. destruct (mvp_up_arg_okb_inv _ _ _ _ _ hup0) as (L & eL & hcu & hlv & hca & hcT & hck).
    have hL : LevelSet.Subset L (global_ext_levels Σ).
    { have h := hue. rw eL in h. exact h. }
    have ht : Σ ;;; [] |- a : p.(decl_type)@[ui].
    { exact (mvp_check_up_sound Σ (hup := hup) L [] a _ hL hck hlv localenv_nil). }
    have [hf _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
    rw hf. split; [exact hf|split; [exact hcT|]].
    exact (copy_closed_src _ _ _ ht hca hcT copy_caps_src_ag). }
  rw orb_false_r.
  destruct (mvp_clamn_arg_mb ue D target md caps ui a p) eqn:hcn0.
  { (* G7c-3: a lambda telescope key argument *)
    intros _. move: hcn0. rw /mvp_clamn_arg_mb => hc. apply mvp_clamn_mbP in hc.
    destruct (copy_clamn_src [] a _ hc copy_params_caps_wf0_ag copy_caps_src_ag) as (h1 & h2 & h3 & _).
    split; [exact h1|split; [exact h2|exact h3]]. }
  rw orb_false_r.
  destruct (mvp_clam_arg_mb ue D target md caps ui a p) eqn:hcl0.
  { (* G7c-1: a lambda key argument whose body is the block at index
       arguments over the captures and the binder *)
    intros _.
    destruct (copy_clam_src_ag _ _ hcl0) as (na & na' & sA & j & bd & A & idx & -> & ep & hrel & hca & hfA & hfm & hA0 & hr & hb & hI).
    set (b := bd.(ind_sort)) in *.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| (S #|caps|)) = mvp_params_at #|md.(ind_params)| (S #|caps|).
    { rw /mvp_params_at map_map. reflexivity. }
    have ea : rn (tLambda na sA (Sort.super b) A (tSort b) (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ idx))) =
      tLambda na sA (Sort.super b) A (tSort b) (tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ idx)).
    { cbn [nested_map_names]. rw hfA /nested_map_inductive /= copy_swap_target map_app hpars hfm. reflexivity. }
    rw ea. split.
    { cbn [nested_map_names]. rw hfA /nested_map_inductive /= mvp_swap_kn map_app hpars hfm. reflexivity. }
    split; [by rw ep /= hca|].
    have hAs : Σs ;;; md.(ind_params) ,,, Γc |- A : tSort sA := copy_closed_src _ _ _ hA0 hca eq_refl copy_caps_src_ag.
    have hlA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> lift_typing typing Σs (md.(ind_params) ,,, Γc) (j_vass_s nb A sA).
    { intros nb e. split; [exact tt|]. exists sA. split; [exact hAs|]. constructor. split; [reflexivity|exact (eq_trans hr (eq_sym e))]. }
    have hwA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> wf_local Σs (md.(ind_params) ,,, (vass nb sA A :: Γc)).
    { intros nb e. apply localenv_cons_abs; [exact copy_caps_src_ag|exact (hlA nb e)]. }
    have hwfb : wf_sort Σs b by exact (mvp_wf_sort_source _ _ _ hI).
    have hsb : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
      Σs ;;; md.(ind_params) ,,, (vass nb sA A :: Γc) |- tSort b : tSort (Sort.super b).
    { intros nb e. apply type_Sort; [exact (hwA nb e)|exact hwfb]. }
    have hP : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
      Σs ;;; md.(ind_params) ,,, Γc |- tProd nb sA (Sort.super b) A (tSort b) : tSort (Sort.sort_of_product sA (Sort.super b)).
    { intros nb e. apply type_Prod; [exact (hlA nb e)|exact (hsb nb e)]. }
    rw ep. eapply type_Conv.
    - eapply type_Lambda; [exact (hlA na eq_refl)|exact (hsb na eq_refl)|exact hI].
    - exact (hP na' hrel).
    - apply (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := mvp_wf_source)); [exact (hP na eq_refl)|exact (hP na' hrel)|].
      constructor; first [reflexivity | exact (eq_sym hrel) | idtac]. }
  rw orb_false_r.
  destruct (mvp_cdirect_arg_mb ue D target md caps ui a p) eqn:hcd.
  { (* G7b-2: an original body at index arguments over the captures *)
    intros _. destruct (mvp_cdirect_arg_mb_inv _ _ _ _ _ _ _ _ hcd) as (j & b & idx & -> & hb & e & hix & hck).
    rw e.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| #|caps|) = mvp_params_at #|md.(ind_params)| #|caps|.
    { rw /mvp_params_at map_map. reflexivity. }
    have hu : forallb (wf_universes Σ) idx.
    { apply forallb_forall. intros t ht. move: (proj1 (forallb_forall _ _) hix t ht) => /andP [_ hf].
      exact (mvp_ufreeb_wf Σ ue t hue hf). }
    have hwI : wf_local Σ (md.(ind_params) ,,, Γc ,,, lift_context #|Γc| 0 b.(ind_indices)).
    { exact (weakening_wf_local (Σ := Σ) (wfΣ := wfΣ0) (mvp_indices_wf _ _ hb) copy_params_caps_wf0_ag). }
    have huΔ : forallb (fun d => wf_universes Σ d.(decl_type)) (List.rev (lift_context #|caps| 0 b.(ind_indices))).
    { rw forallb_rev -copy_caps_len. have h := wf_local_decl_universes Σ wfΣ0 _ hwI.
      rw /app_context forallb_app in h. exact (proj1 (andb_prop _ _ h)). }
    have ci : ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) (md.(ind_params) ,,, Γc) idx
      (List.rev (lift_context #|caps| 0 b.(ind_indices))).
    { exact (mvp_inst_check_sound (lookup_global D) mvp_mono_inst Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) _ _ _ hck
        copy_params_caps_wf0_ag hu huΔ). }
    have ci1 : ctx_inst (typing Σ) (md.(ind_params) ,,, Γc) idx (List.rev (lift_context #|caps| 0 b.(ind_indices))).
    { exact (ctx_inst_impl _ _ _ _ _ ci (fun t T h => unlift_TermTyp h)). }
    have hfix : forallb (fun t => rn t == t) idx.
    { refine (ctx_inst_forallb _ _ _ _ _ _ ci1). intros t T ht.
      have [hft _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes. apply/eqb_spec. exact hft. }
    have hfm : map rn idx = idx.
    { rw -{2}(map_id idx). apply map_ext_in. intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hfix t ht). }
    have ci2 : ctx_inst (typing Σs) (md.(ind_params) ,,, Γc) idx (List.rev (lift_context #|caps| 0 b.(ind_indices))).
    { exact (ctx_inst_impl _ _ _ _ _ ci1 (fun t T ht => weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md))). }
    have hI : Σs ;;; md.(ind_params) ,,, Γc |- tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| #|Γc| ++ idx) : tSort b.(ind_sort).
    { apply (mvp_type_iind_src Γc j b idx hb copy_caps_src_ag).
      rw (mvp_indices_inst _ _ hb) (params_tele_lift _ _ _ (mvp_indices_closed _ _ hb)) copy_caps_len.
      exact ci2. }
    rw copy_caps_len in hI.
    cbn [nested_map_names]. rw /nested_map_inductive /= !map_app copy_swap_target ?hpars ?hfm mvp_swap_kn ?hpars ?hfm.
    split; [reflexivity|split; [reflexivity|]].
    change (mvp_instance md) with uabs. exact hI. }
  rw orb_false_r.
  destruct (mvp_cap_arg_okb caps ui a p) eqn:hcap.
  { (* G6b: a captured variable *)
    intros _. move: hcap. rw /mvp_cap_arg_okb. destruct a; try discriminate.
    destruct (nth_error (List.rev caps) n) as [nb|] eqn:hn; [|discriminate].
    move=> /andP [et hcT]. apply eqb_eq in et.
    split; [reflexivity|split; [exact hcT|]].
    cbn [nested_map_names]. rw -et.
    have hnth : nth_error (md.(ind_params) ,,, Γc) n = Some (nested_binder_decl nb).
    { rw /app_context nth_error_app_lt.
      - rw copy_caps_len. apply nth_error_Some_length in hn. by rw List.length_rev in hn.
      - rw /Γc /nested_binders_context -map_rev nth_error_map hn. reflexivity. }
    have h := type_Rel Σs _ n _ copy_caps_src_ag hnth.
    have hcl' : closedn 0 nb.(nb_type) by rw et; exact hcT.
    have e := lift_closed (S n) 0 _ hcl'. cbn [decl_type nested_binder_decl vass] in h. rw e in h. exact h. }
  rw orb_false_r.
  destruct (mvp_idirect_arg_mb ue D target md #|caps| ui a p) eqn:hid.
  { (* G7b-1: an original body at closed index arguments *)
    intros _. destruct (mvp_idirect_arg_mb_inv _ _ _ _ _ _ _ _ hid) as (j & b & idx & -> & hb & e & hclI & hix & hck).
    rw e.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| #|caps|) = mvp_params_at #|md.(ind_params)| #|caps|.
    { rw /mvp_params_at map_map. reflexivity. }
    have hu : forallb (wf_universes Σ) idx.
    { apply forallb_forall. intros t ht. move: (proj1 (forallb_forall _ _) hix t ht) => /andP [/andP [_ hf] _].
      exact (mvp_ufreeb_wf Σ ue t hue hf). }
    have hcl : forall t, In t idx -> closedn 0 t.
    { intros t ht. move: (proj1 (forallb_forall _ _) hix t ht) => /andP [_ h]. exact h. }
    have hass : forall d, In d (List.rev b.(ind_indices)) -> d.(decl_body) = None.
    { intros d hd. apply in_rev in hd.
      have := proj1 (forallb_forall _ _) (mvp_indexed_asmb_spec _ _ _ hidx b (nth_error_In _ _ hb)) d hd.
      rw /is_assumption. now destruct (decl_body d). }
    have huΔ : forallb (fun d => wf_universes Σ d.(decl_type)) (List.rev b.(ind_indices)).
    { rw forallb_rev. have h := wf_local_decl_universes Σ wfΣ0 _ (mvp_indices_wf _ _ hb).
      rw /app_context forallb_app in h. exact (proj1 (andb_prop _ _ h)). }
    have ci : ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) [] idx (List.rev b.(ind_indices)).
    { exact (mvp_inst_check_sound (lookup_global D) mvp_mono_inst Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] _ _ hck
        localenv_nil hu huΔ). }
    have ci1 : ctx_inst (typing Σ) [] idx (List.rev b.(ind_indices)).
    { exact (ctx_inst_impl _ _ _ _ _ ci (fun t T h => unlift_TermTyp h)). }
    have hfix : forallb (fun t => rn t == t) idx.
    { refine (ctx_inst_forallb _ _ _ _ _ _ ci1). intros t T ht.
      have [hft _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes. apply/eqb_spec. exact hft. }
    have hfm : map rn idx = idx.
    { rw -{2}(map_id idx). apply map_ext_in. intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hfix t ht). }
    have ci2 : ctx_inst (typing Σs) [] idx (List.rev b.(ind_indices)).
    { exact (ctx_inst_impl _ _ _ _ _ ci1 (fun t T ht => weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md))). }
    have hw' : wf_local Σs ([] ,,, (md.(ind_params) ,,, Γc)) by rw app_context_nil_l; exact copy_caps_src_ag.
    have ci3 := ctx_inst_weaken_typing Σs [] (md.(ind_params) ,,, Γc) idx _ mvp_wf_source hw' hass ci2.
    rw app_context_nil_l rev_lift_context_mapi (closed_ctx_lift _ _ _ hclI) in ci3.
    have eidx : map (lift0 #|md.(ind_params) ,,, Γc|) idx = idx.
    { rw -{2}(map_id idx). apply map_ext_in. intros t ht. exact (lift_closed _ 0 _ (hcl t ht)). }
    rw eidx in ci3.
    have hI : Σs ;;; md.(ind_params) ,,, Γc |- tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| #|Γc| ++ idx) : tSort b.(ind_sort).
    { apply (mvp_type_iind_src Γc j b idx hb copy_caps_src_ag).
      rw (mvp_indices_inst _ _ hb) (params_tele_lift _ _ _ (mvp_indices_closed _ _ hb)) (closed_ctx_lift _ _ _ hclI).
      exact ci3. }
    rw copy_caps_len in hI.
    cbn [nested_map_names]. rw /nested_map_inductive /= !map_app copy_swap_target ?hpars ?hfm mvp_swap_kn ?hpars ?hfm.
    split; [reflexivity|split; [reflexivity|]].
    change (mvp_instance md) with uabs. exact hI. }
  rw orb_false_r.
  destruct (mvp_direct_arg_mb target md #|caps| ui a p) eqn:hd; cbn [orb]; intros hc.
  - clear hc. destruct (mvp_direct_arg_mb_inv _ _ _ _ _ _ hd) as (j & b & -> & hb & e & hbi).
    rw e.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| #|caps|) = mvp_params_at #|md.(ind_params)| #|caps|.
    { rw /mvp_params_at map_map. reflexivity. }
    cbn [nested_map_names]. rw /nested_map_inductive /= copy_swap_target hpars mvp_swap_kn hpars.
    split; [reflexivity|split; [reflexivity|]].
    change (mvp_instance md) with uabs.
    have h := mvp_type_ind_src Γc j b hb hbi copy_caps_src_ag. rw copy_caps_len in h. exact h.
  - move: hc. destruct (mvp_closed_arg_okb ue D ui a p) eqn:hcl; cbn [orb]; intros hc; last first.
    { (* G6: a lambda key argument [fun x : A => I_j pars]. *)
      destruct (mvp_lam_arg_mb_inv _ _ _ _ _ _ _ _ hc) as (na & na' & sA & b & j & bd & A & -> & ep & hrel & hcu & hfree & hca & hck & hr & hb & eb & hbi).
      have hA0 : Σ ;;; [] |- A : tSort sA.
      { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] A _ hck localenv_nil (mvp_ufreeb_wf Σ ue A hue hfree)). }
      have [hfA _] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
      have hpars : map rn (mvp_params_at #|md.(ind_params)| (S #|caps|)) = mvp_params_at #|md.(ind_params)| (S #|caps|).
      { rw /mvp_params_at map_map. reflexivity. }
      have ea : rn (tLambda na sA (Sort.super b) A (tSort b) (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|)))) =
        tLambda na sA (Sort.super b) A (tSort b) (tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| (S #|caps|))).
      { cbn [nested_map_names]. rw hfA /nested_map_inductive /= copy_swap_target hpars. reflexivity. }
      rw ea. split.
      { cbn [nested_map_names]. rw hfA /nested_map_inductive /= mvp_swap_kn hpars. reflexivity. }
      split; [by rw ep /= hca|].
      have hAs : Σs ;;; md.(ind_params) ,,, Γc |- A : tSort sA := copy_closed_src _ _ _ hA0 hca eq_refl copy_caps_src_ag.
      have hlA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> lift_typing typing Σs (md.(ind_params) ,,, Γc) (j_vass_s nb A sA).
      { intros nb e. split; [exact tt|]. exists sA. split; [exact hAs|]. constructor. split; [reflexivity|exact (eq_trans hr (eq_sym e))]. }
      have hwA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> wf_local Σs (md.(ind_params) ,,, (vass nb sA A :: Γc)).
      { intros nb e. apply localenv_cons_abs; [exact copy_caps_src_ag|exact (hlA nb e)]. }
      have hI := mvp_type_ind_src (vass na sA A :: Γc) j bd hb hbi (hwA na eq_refl).
      rw eb in hI. cbn [length] in hI. rw copy_caps_len in hI.
      have hwfb : wf_sort Σs b by exact (mvp_wf_sort_source _ _ _ hI).
      have hsb : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
        Σs ;;; md.(ind_params) ,,, (vass nb sA A :: Γc) |- tSort b : tSort (Sort.super b).
      { intros nb e. apply type_Sort; [exact (hwA nb e)|exact hwfb]. }
      have hP : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
        Σs ;;; md.(ind_params) ,,, Γc |- tProd nb sA (Sort.super b) A (tSort b) : tSort (Sort.sort_of_product sA (Sort.super b)).
      { intros nb e. apply type_Prod; [exact (hlA nb e)|exact (hsb nb e)]. }
      rw ep. eapply type_Conv.
      - eapply type_Lambda; [exact (hlA na eq_refl)|exact (hsb na eq_refl)|exact hI].
      - exact (hP na' hrel).
      - apply (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := mvp_wf_source)); [exact (hP na eq_refl)|exact (hP na' hrel)|].
        constructor; first [reflexivity | exact (eq_sym hrel) | idtac]. }
    move: hcl. rw /mvp_closed_arg_okb => /andP [/andP [/andP [/andP [hcu hfree] hca] hcT] hck].
    have ht : Σ ;;; [] |- a : p.(decl_type)@[ui].
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] a _ hck localenv_nil (mvp_ufreeb_wf Σ ue a hue hfree)). }
    have [hf _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
    rw hf. split; [exact hf|split; [exact hcT|]].
    exact (copy_closed_src _ _ _ ht hca hcT copy_caps_src_ag).
Qed.

(** G7c-3: bodies of lambda telescopes under lifting, closed telescopes,
    and the arguments of a β-spine as a substitution for the telescope of
    its head. *)
Lemma mvp_lam_body_nolam_inj m : forall m' a b b',
  mvp_lam_body m a = Some b -> mvp_lam_body m' a = Some b' ->
  (forall na s1 s2 A B t, b <> tLambda na s1 s2 A B t) -> (forall na s1 s2 A B t, b' <> tLambda na s1 s2 A B t) -> m = m'.
Proof.
  induction m as [|m IH]; intros [|m'] a b b'; cbn [mvp_lam_body]; try reflexivity.
  - intros [= ->] h hb _. destruct b; try discriminate h. exfalso. exact (hb _ _ _ _ _ _ eq_refl).
  - intros h [= ->] _ hb. destruct b'; try discriminate h. exfalso. exact (hb _ _ _ _ _ _ eq_refl).
  - destruct a; try discriminate. intros h h' hb hb'. f_equal. exact (IH _ _ _ _ h h' hb hb').
Qed.

(** E2 stage 3 (K1): a body that is an inductive under outer lifts is not
    a lambda, and stripping the outer lifts commutes with lifting. *)
Lemma mvp_strip_ind_nolam b i u p : mvp_strip_up b = tInd i u p ->
  forall na s1 s2 A B t, b <> tLambda na s1 s2 A B t.
Proof. intros h na s1 s2 A B t e. subst b. discriminate h. Qed.

Lemma mvp_strip_up_lift n0 k0 b : mvp_strip_up (lift n0 k0 b) = lift n0 k0 (mvp_strip_up b).
Proof. induction b; cbn [lift mvp_strip_up]; try reflexivity; try (by destruct (_ <=? _)). exact IHb. Qed.

Lemma copy_closed_tele_lift n (Δ : context) :
  All (fun d => (d.(decl_body) = None) × closedn 0 d.(decl_type)) Δ -> lift_context n 0 Δ = Δ.
Proof.
  intros h. apply closed_ctx_lift. induction h as [|d Δ [hb hc] _ IH]; [reflexivity|].
  rw closedn_ctx_cons IH /= /test_decl hb /=. exact (closed_upwards _ hc ltac:(lia)).
Qed.

Lemma copy_beta_args_all {aok : term -> bool} {xok : term -> term -> bool} Γ doms : wf_local Σt Γ ->
  (forall x A, xok x A = true -> Σt ;;; Γ |- x : A) ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; Γ |- tRel i : A) ->
  forall a nn kk xs, All (fun d => (d.(decl_body) = None) × closedn 0 d.(decl_type)) (mvp_lam_tele a) ->
  #|xs| = #|mvp_lam_tele a| ->
  mvp_beta_argsb aok xok doms (lift nn kk a) xs = true ->
  All2 (fun x d => (d.(decl_body) = None) × closedn 0 d.(decl_type) × Σt ;;; Γ |- x : d.(decl_type))
    (mvp_args_subst xs) (mvp_lam_tele a).
Proof.
  intros hw hxok hinv. induction a; intros nn kk xs hall hlen hba;
    try solve [destruct xs; [constructor|cbn in hlen; discriminate]].
  cbn [mvp_lam_tele] in hall, hlen |- *.
  destruct xs as [|[[sB' A1] x] xs]; [rw length_app /= in hlen; lia|].
  cbn [lift mvp_beta_argsb] in hba. move: hba => /andP [harg hba].
  apply All_app in hall. destruct hall as [hall1 hall2].
  have hlen' : #|xs| = #|mvp_lam_tele a3|. { rw length_app /= in hlen. lia. }
  have ih := IHa3 nn (S kk) xs hall1 hlen' hba.
  have es : mvp_args_subst ((sB', A1, x) :: xs) = mvp_args_subst xs ++ [x] by reflexivity.
  rw es. apply All2_app; [exact ih|]. constructor; [|constructor].
  cbn [decl_body decl_type vass].
  have hca : closedn 0 a1. { inversion hall2 as [|? ? [_ h] _]; subst. exact h. }
  split; [reflexivity|split; [exact hca|]].
  move: harg. rw /mvp_beta_argb => /andP [/andP [/andP [/andP [_ _] hA] _] hx].
  rw (lift_closed _ _ _ (closed_upwards kk hca ltac:(lia))) in hA. apply eqb_eq in hA. subst A1.
  destruct x; try exact (hxok _ _ hx). destruct (nth_error doms n == Some a1) eqn:hx'; [|exact (hxok _ _ hx)]. clear hx. apply eqb_eq in hx'. rename hx' into hx.
  exact (hinv _ _ hx hca).
Qed.

(** G7c-1: the β-reduct of a field applying an indexed lambda key argument
    to a variable.  The reduct is typed by substitution from the typing of
    the lambda body ([copy_clam_tgt_ag]); its index arguments are not
    rechecked.  [doms] lists the syntactic domains of the variables in
    scope, with dummies [tRel 0] for the unknown ones. *)
Lemma copy_existsb_sig {X : Type} (f : X -> bool) l : existsb f l = true -> ∑ x, f x = true.
Proof.
  induction l as [|x l IH]; [discriminate|]. cbn [existsb].
  destruct (f x) eqn:e; [intros _; exists x; exact e|exact IH].
Qed.

(** Run 30: the domain invariant is stated as a typing of the variable
    (a variable whose closed recorded domain is its declared type; for
    an S2 field the declared type is the body of the lift and the
    variable is raised). *)
Lemma copy_dom_rel Γ i A d : wf_local Σt Γ -> nth_error Γ i = Some d -> decl_type d = A -> closedn 0 A ->
  Σt ;;; Γ |- tRel i : A.
Proof.
  intros hw hn ed hca. have h := type_Rel Σt _ _ d hw hn. rw ed (lift_closed _ _ _ hca) in h. exact h.
Qed.

Lemma copy_dom_rel_cons (wfΣt : wf Σt.1) Γ v doms X1 : wf_local Σt (Γ ,, v) -> decl_type v = X1 ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; Γ |- tRel i : A) ->
  forall i A, nth_error (X1 :: doms) i = Some A -> closedn 0 A -> Σt ;;; Γ ,, v |- tRel i : A.
Proof.
  intros hw' ev hinv [|i] A0 h hcA; cbn [nth_error] in h.
  - injection h as <-. exact (copy_dom_rel (Γ ,, v) 0 _ v hw' eq_refl ev hcA).
  - have h0 := weakening (gcc := gcc) Σt Γ [v] _ _ wfΣt hw' (hinv i A0 h hcA).
    change (lift0 #|[v]| (tRel i)) with (tRel (S i)) in h0.
    rw (lift_closed _ _ _ hcA) in h0. exact h0.
Qed.

(** Run 30 (S2): the body of a chain of lifts is typed at the source of
    the innermost lift, and an inhabitant of the body is raised to the
    chain. *)
Lemma up_strip_typed Γ X : forall T s0, Σt ;;; Γ |- X : T -> mvp_up_src X = Some s0 ->
  Σt ;;; Γ |- mvp_strip_up X : tSort s0.
Proof.
  induction X; intros T s0 hX hs; try discriminate.
  cbn [mvp_up_src] in hs. cbn [mvp_strip_up].
  destruct (PCUICConversionBoundary.inversion_tUp hX) as [hA _].
  destruct (mvp_up_src X) as [s1|] eqn:e.
  - injection hs as <-. exact (IHX _ _ hA eq_refl).
  - injection hs as <-. rw (mvp_up_src_none _ e). exact hA.
Qed.

Lemma up_raise_typed Γ X : forall T t, Σt ;;; Γ |- X : T -> Σt ;;; Γ |- t : mvp_strip_up X -> Σt ;;; Γ |- t : X.
Proof.
  induction X; intros T t hX ht; try exact ht.
  cbn [mvp_strip_up] in ht.
  destruct (PCUICConversionBoundary.inversion_tUp hX) as [hA [hwf hle]].
  eapply type_Raise; [exact (IHX _ _ hA ht)|exact hA|exact hwf|exact hle].
Qed.

(** G7c-2a: [l] lists the domain entries of the fields already in scope. *)
Lemma copy_beta_fdoms_inv Ξ l : #|l| = #|Ξ| -> wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  (forall i A, nth_error l i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  forall i A, nth_error (l ++ mvp_cap_doms caps) i = Some A -> closedn 0 A ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A.
Proof.
  intros hl hw hinv i A. rw /mvp_cap_doms.
  destruct (lt_dec i #|Ξ|) as [hlt|hge].
  - rw nth_error_app1; [lia|]. intros h hcl. exact (hinv i A h hcl).
  - rw nth_error_app2; [lia|]. rw hl. intros h hcl.
    have hn : ∑ d, nth_error (Ξ ++ Γc) i = Some d × decl_type d = A.
    { rw nth_error_app2; [lia|]. rw /Γc /nested_binders_context -map_rev. rw -map_rev in h.
      rw nth_error_map in h. rw nth_error_map. destruct (nth_error (List.rev caps) (i - #|Ξ|)) as [nb|]; [|discriminate].
      injection h as <-. exists (nested_binder_decl nb). split; reflexivity. }
    destruct hn as (d & hn & ed). apply (copy_dom_rel _ i A d hw); [|exact ed|exact hcl].
    rw /app_context nth_error_app1; [exact (nth_error_Some_length hn)|exact hn].
Qed.

(** Run 44 (B'): the application case of [copy_beta_clam_typed_ag], with the
    oracle sound in the context of the field only. *)
Lemma copy_beta_clam_leaf_typed_ag {aok : term -> bool} {xok : term -> term -> bool} (wfΣt : wf Σt.1) cands X Ξ doms s0 t' :
  mvp_is_app X = true ->
  (forall x A, xok x A = true -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- x : A) ->
  mvp_beta_clamb ue D target md caps ui cands (#|caps| + #|Ξ|) X s0 = true ->
  mvp_beta_okb aok xok doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort (match mvp_beta_src target X with Some b => b | None => s0 end).
Proof.
  intros happ hxok. revert happ. induction X; intros happ hc hok hb hinv hw; try discriminate happ.
  - clear IHX1 IHX2 IHX3 IHX4. cbn [mvp_beta_clamb] in hc.
    have hc' : existsb (fun ap => mvp_clamn_arg_mb ue D target md caps ui ap.1 ap.2 && mvp_lamn_sortb ui ap.2 s0 &&
        (mvp_head X3 == lift0 (#|caps| + #|Ξ| - #|caps|) ap.1)) cands = true.
    { apply orb_prop in hc. destruct hc as [hc|hc]; [|exact hc].
      apply existsb_exists in hc. destruct hc as [ap [hin h]]. apply existsb_exists. exists ap. split; [exact hin|].
      exact (mvp_clam_cand_of1 _ _ _ _ _ _ _ _ _ _ h). }
    clear hc. apply copy_existsb_sig in hc'. destruct hc' as [[a p] hc]. cbn [fst snd] in hc.
    move: hc => /andP [/andP [hclam hsort] hlam].
    destruct (copy_clamn_tgt_ag _ _ hclam) as (bdy & sT & j & bd & idx & hbody & hstrip & hts & hsrc0 & hall & hIt).
    move: hsort. rw /mvp_lamn_sortb hts => hsort. apply eqb_eq in hsort. injection hsort as <-.
    apply eqb_eq in hlam.
    have en : #|caps| + #|Ξ| - #|caps| = #|Ξ| by lia.
    rw en in hlam.
    cbn [mvp_beta] in hb. cbn [mvp_beta_okb] in hok.
    destruct (mvp_beta_leaf_inv _ _ _ hb) as (b' & ind & u & pars & hlb & hsb & _ & ->).
    rw (mvp_beta_leaf_okb_inv _ _ _ _ _ _ _ _ hlb hsb) in hok.
    rw mvp_head_tApp hlam in hlb, hok.
    have hlb2 := mvp_lam_body_lift _ _ _ #|Ξ| 0 hbody.
    have hstrip2 : mvp_strip_up (lift #|Ξ| (#|mvp_lam_tele a| + 0) bdy) =
      lift #|Ξ| (#|mvp_lam_tele a| + 0) (tInd (mkInd target j) (mvp_instance md)
        (mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a| + #|caps|) ++ idx)).
    { rw mvp_strip_up_lift hstrip. reflexivity. }
    have elen := mvp_lam_body_nolam_inj _ _ _ _ _ hlb hlb2 (mvp_strip_ind_nolam _ _ _ _ hsb) (mvp_strip_ind_nolam _ _ _ _ hstrip2).
    (* the field is typed at the sort of the block: the source of the
       innermost lift of the body, or the telescope sort *)
    have esrc : mvp_beta_src target (tApp na sA sB X1 X2 X3 X4) = mvp_up_src bdy.
    { cbn [mvp_beta_src]. rw mvp_head_tApp hlam elen hlb2. cbv beta iota. rw hstrip2. cbn [lift inductive_mind].
      rw eqb_refl. apply mvp_up_src_lift. }
    rw esrc hsrc0. clear esrc.
    rw elen hlb2 in hlb. injection hlb as <-.
    rw hstrip2 in hsb. cbn [lift] in hsb. injection hsb as <- <- <-.
    have ectx : md.(ind_params) ,,, Γc ,,, Ξ = md.(ind_params) ,,, (Ξ ++ Γc) by rw /app_context app_assoc.
    have hwk : Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) ,,, mvp_lam_tele a |-
      lift #|Ξ| #|mvp_lam_tele a| (tInd (mkInd target j) (mvp_instance md)
        (mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a| + #|caps|) ++ idx)) : tSort bd.(ind_sort).
    { have hw2 : wf_local Σt ((md.(ind_params) ,,, Γc) ,,, Ξ) by rw ectx; exact hw.
      move: hIt.
      have -> : md.(ind_params) ,,, (mvp_lam_tele a ++ Γc) = md.(ind_params) ,,, Γc ,,, mvp_lam_tele a
        by rw /app_context app_assoc.
      move=> hIt.
      have h := weakening_typing (gcc := gcc) (Σ := Σt) (wfΣ := wfΣt) (Γ := md.(ind_params) ,,, Γc)
        (Γ' := mvp_lam_tele a) (Γ'' := Ξ) hw2 hIt.
      rw (copy_closed_tele_lift _ _ hall) ectx in h. exact h. }
    have hinv' := hinv.
    have hsub : subslet Σt (md.(ind_params) ,,, (Ξ ++ Γc)) (mvp_args_subst (mvp_args (tApp na sA sB X1 X2 X3 X4))) (mvp_lam_tele a).
    { apply subslet_closed. exact (copy_beta_args_all _ doms hw hxok hinv' a #|Ξ| 0 _ hall elen hok). }
    have h := substitution (gcc := gcc) (Σ := Σt) (wfΣ := wfΣt) (Γ := md.(ind_params) ,,, (Ξ ++ Γc))
      (Γ' := mvp_lam_tele a) (Δ := []) hsub hwk.
    rw Nat.add_0_r. exact (h pst).
Qed.

Lemma copy_beta_clam_typed_ag {aok : term -> bool} {xok : term -> term -> bool} (wfΣt : wf Σt.1)
  (hxok : forall Γ x A, wf_local Σt Γ -> xok x A = true -> Σt ;;; Γ |- x : A) cands X : forall Ξ doms s t',
  mvp_beta_clamb ue D target md caps ui cands (#|caps| + #|Ξ|) X s = true ->
  mvp_beta_okb aok xok doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort (match mvp_beta_src target X with Some b => b | None => s end).
Proof.
  induction X; intros Ξ doms s0 t' hc hok hb hinv hw; try solve [cbn in hc; discriminate].
  - cbn [mvp_beta_clamb] in hc. cbn [mvp_beta_okb] in hok. cbn [mvp_beta] in hb. cbn [mvp_beta_src].
    move: hc => /andP [/andP [/andP [/andP [/andP [/andP [/andP [hcu hfree] hcl] hck] hr] hs] hns] hT].
    destruct (mvp_beta target X2) as [t2|] eqn:eb2; [|discriminate]. cbn in hb. injection hb as <-.
    have ht0 : Σ ;;; [] |- X1 : tSort sA.
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] X1 _ hck localenv_nil (mvp_ufreeb_wf Σ ue X1 hue hfree)). }
    have hB := mvp_closed_typed_target wfΣt _ _ _ ht0 hcl hw.
    have hlX : lift_typing typing Σt (md.(ind_params) ,,, (Ξ ++ Γc)) (j_vass_s na X1 sA).
    { split; [exact tt|]. exists sA. split; [exact hB|]. constructor. split; [reflexivity|]. exact (eqb_eq _ _ hr). }
    have hw' : wf_local Σt (md.(ind_params) ,,, ((vass na sA X1 :: Ξ) ++ Γc)) by apply localenv_cons_abs; [exact hw|exact hlX].
    have hT' : mvp_beta_clamb ue D target md caps ui cands (#|caps| + #|vass na sA X1 :: Ξ|) X2 sB = true.
    { cbn [length]. rw Nat.add_succ_r. exact hT. }
    have hinv' : forall i A, nth_error (X1 :: doms) i = Some A -> closedn 0 A ->
      Σt ;;; md.(ind_params) ,,, ((vass na sA X1 :: Ξ) ++ Γc) |- tRel i : A
      by exact (copy_dom_rel_cons wfΣt (md.(ind_params) ,,, (Ξ ++ Γc)) (vass na sA X1) doms X1 hw' eq_refl hinv).
    have h := IHX2 (vass na sA X1 :: Ξ) (X1 :: doms) sB t2 hT' hok eq_refl hinv' hw'.
    move: hns h. destruct (mvp_beta_src target X2); [discriminate|]. intros _ h.
    have es : s0 = Sort.sort_of_product sA sB by move: hs; case: eqb_spec.
    rw es. apply type_Prod; [exact hlX|exact h].
  - clear IHX1 IHX2 IHX3 IHX4.
    refine (copy_beta_clam_leaf_typed_ag wfΣt cands _ Ξ doms s0 t' _ (fun x A => hxok _ x A hw) hc hok hb hinv hw). reflexivity.
Qed.

(** Run 27 (C3): a local index accepted by [mvp_loc_argb] is an
    argument of the leaf whose domain is closed; the side condition of
    the β-field ([mvp_beta_argsb]) types it at that domain. *)
Lemma copy_loc_arg_typed {aok : term -> bool} {xok : term -> term -> bool} Γ doms : wf_local Σt Γ ->
  (forall x A, xok x A = true -> Σt ;;; Γ |- x : A) ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; Γ |- tRel i : A) ->
  forall args h r T, mvp_beta_argsb aok xok doms h args = true ->
  mvp_loc_argb target args r T = true -> Σt ;;; Γ |- tRel r : T.
Proof.
  intros hw hxok hinv args. induction args as [|[[sB A] x] args IH]; intros h r T hba hl.
  - move: hl. rw /mvp_loc_argb /= andb_false_r. discriminate.
  - move: hl. rw /mvp_loc_argb. move=> /andP [/andP [/andP [hcx hcl] hno] hex].
    cbn [existsb] in hex. cbn [mvp_beta_argsb] in hba.
    destruct h; cbv beta iota in hba; try discriminate. move: hba => /andP [harg hba].
    destruct ((x == tRel r) && (A == T)) eqn:hxA; cbn [fst snd] in hex; rw hxA /= in hex.
    + move: hxA => /andP [hx hA]. apply eqb_eq in hx; apply eqb_eq in hA. subst x A.
      move: harg. rw /mvp_beta_argb => /andP [_ hx]. cbv beta iota in hx.
      destruct (nth_error doms r == Some T) eqn:hx'; [|exact (hxok _ _ hx)]. clear hx.
      apply eqb_eq in hx'. rename hx' into hx. exact (hinv _ _ hx hcl).
    + apply (IH _ r T hba). rw /mvp_loc_argb hcx hcl hno /=. exact hex.
Qed.

(** Run 44 (B'): the application case of [copy_beta_redlc_typed], with the
    oracle sound in the context of the field only. *)
Lemma copy_beta_redlc_leaf_typed {aok : term -> bool} {xok : term -> term -> bool} (wfΣt : wf Σt.1) X Ξ doms s0 t' :
  mvp_is_app X = true ->
  (forall x A, xok x A = true -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- x : A) ->
  mvp_beta_redlcb_mt ue D target md mtb caps #|Ξ| X s0 = true ->
  mvp_beta_okb aok xok doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort s0.
Proof.
  intros happ hxok. revert happ. induction X; intros happ hc hok hb hinv hw; try discriminate happ.
  - clear IHX1 IHX2 IHX3 IHX4. cbn [mvp_beta_redlcb_mt] in hc. cbn [mvp_beta] in hb. rw hb in hc.
    cbn [mvp_beta_okb] in hok.
    destruct (mvp_beta_leaf_inv _ _ _ hb) as (b' & ind0 & u0 & pars0 & hlb & hsb & _ & _).
    rw (mvp_beta_leaf_okb_inv _ _ _ _ _ _ _ _ hlb hsb) in hok.
    have hinv' := hinv.
    have hloc := copy_loc_arg_typed _ doms hw hxok hinv' _ _ _ _ hok.
    clear hok hinv hinv' hb hlb hsb.
    destruct (mvp_beta_redlc_indb_mt_inv ue target md mtb caps _ _ _ _ hc) as (ind & u & pars & ->).
    cbn [mvp_beta_redlc_indb_mt] in hc.
    move: hc => /andP [/andP [/andP [/andP [hm hu] hj] hfs] hb].
    destruct ind as [mind i]. cbn [inductive_mind inductive_ind] in hm, hb |- *.
    have em : mind = target by move: hm; case: eqb_spec.
    have eu : u = mvp_instance md by move: hu; case: eqb_spec.
    subst mind u.
    destruct (nth_error mtb.(ind_bodies) i) as [b|] eqn:e; [|discriminate].
    have [bm [em' [esb' eib']]] := hmtb _ _ e. rw -esb' -eib' in hb. clear e esb' eib' b. rename bm into b, em' into e.
    move: hb => /andP [/andP [hsb hp] hc].
    have es : ind_sort b = s0 by move: hsb; case: eqb_spec.
    have el : #|Ξ| + #|caps| = #|Ξ ++ nested_binders_context caps|
      by rw length_app /nested_binders_context List.length_rev length_map.
    rw el in hp hc.
    have ep : pars = mvp_params_at #|md.(ind_params)| #|Ξ ++ nested_binders_context caps| ++ skipn #|md.(ind_params)| pars
      by move: hp; case: eqb_spec.
    rw ep.
    have hws : wf_sort Σ (ind_sort b).
    { rw es. have hwu := mvp_ufreeb_wf Σ ue (tSort s0) hue hfs. cbn in hwu. now apply/wf_sort_reflect. }
    have eC : md.(ind_params) ,,, (Ξ ++ nested_binders_context caps) = (md.(ind_params) ,,, nested_binders_context caps) ,,, Ξ
      by rw /app_context app_assoc.
    have hw2 : wf_local Σt ((md.(ind_params) ,,, nested_binders_context caps) ,,, Ξ) by rw -eC.
    have hloc2 : forall r T, mvp_loc_argb target (mvp_args (tApp na sA sB X1 X2 X3 X4)) r T = true ->
      Σt ;;; (md.(ind_params) ,,, nested_binders_context caps) ,,, Ξ |- tRel r : T.
    { intros r T hl. rw -eC. exact (hloc r T hl). }
    have hci := mvp_rel_inst_check_loc_sound Σt _ Ξ _ _ _ hw2 hloc2 hc.
    rw -eC in hci.
    rw -es. change (mvp_instance md) with uabs.
    apply (mvp_type_iind (Ξ ++ nested_binders_context caps) i _ _ e hws hw). exact hci.
Qed.

(** Run 27 (C3): the β-reduct of a field accepted by [mvp_beta_redlcb]
    (indices at local binders whose closed domain is the index type). *)
Lemma copy_beta_redlc_typed {aok : term -> bool} {xok : term -> term -> bool} (wfΣt : wf Σt.1)
  (hxok : forall Γ x A, wf_local Σt Γ -> xok x A = true -> Σt ;;; Γ |- x : A) X : forall Ξ doms s t',
  mvp_beta_redlcb_mt ue D target md mtb caps #|Ξ| X s = true ->
  mvp_beta_okb aok xok doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort s.
Proof.
  induction X; intros Ξ doms s0 t' hc hok hb hinv hw; try solve [cbn in hc; discriminate].
  - cbn [mvp_beta_redlcb_mt] in hc. cbn [mvp_beta_okb] in hok. cbn [mvp_beta] in hb.
    move: hc => /andP [/andP [/andP [/andP [/andP [/andP [hcu hfree] hcl] hck] hr] hs] hT].
    destruct (mvp_beta target X2) as [t2|] eqn:eb2; [|discriminate]. cbn in hb. injection hb as <-.
    have ht0 : Σ ;;; [] |- X1 : tSort sA.
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] X1 _ hck localenv_nil (mvp_ufreeb_wf Σ ue X1 hue hfree)). }
    have hB := mvp_closed_typed_target wfΣt _ _ _ ht0 hcl hw.
    have hlX : lift_typing typing Σt (md.(ind_params) ,,, (Ξ ++ Γc)) (j_vass_s na X1 sA).
    { split; [exact tt|]. exists sA. split; [exact hB|]. constructor. split; [reflexivity|]. exact (eqb_eq _ _ hr). }
    have hw' : wf_local Σt (md.(ind_params) ,,, ((vass na sA X1 :: Ξ) ++ Γc)) by apply localenv_cons_abs; [exact hw|exact hlX].
    have hinv' : forall i A, nth_error (X1 :: doms) i = Some A -> closedn 0 A ->
      Σt ;;; md.(ind_params) ,,, ((vass na sA X1 :: Ξ) ++ Γc) |- tRel i : A
      by exact (copy_dom_rel_cons wfΣt (md.(ind_params) ,,, (Ξ ++ Γc)) (vass na sA X1) doms X1 hw' eq_refl hinv).
    have h := IHX2 (vass na sA X1 :: Ξ) (X1 :: doms) sB t2 hT hok eq_refl hinv' hw'.
    have es : s0 = Sort.sort_of_product sA sB by move: hs; case: eqb_spec.
    rw es. apply type_Prod; [exact hlX|exact h].
  - clear IHX1 IHX2 IHX3 IHX4.
    refine (copy_beta_redlc_leaf_typed wfΣt _ Ξ doms s0 t' _ (fun x A => hxok _ x A hw) hc hok hb hinv hw). reflexivity.
Qed.

(** Run 44 (B'): the two lemmas at the oracle [mvp_beta_xokw] of the gate.
    When the field is an application the open oracle is sound in the
    context of the field ([mvp_xoko_typed_target]); otherwise
    [mvp_beta_xokw] is the closed oracle.
    Run 122 (T2): stated over [mvp_beta_xokx xo] for a sound abstract
    oracle [xo] (the [_x] lemmas); the [_w] names are the instances at the
    gate's oracle, where [mvp_beta_xokx (mvp_xoko D ue)] is
    [mvp_beta_xokw] by conversion. *)
Lemma mvp_beta_xokx_typed {xo} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1) X Ξ doms :
  mvp_is_app X = true ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  forall x A, mvp_beta_xokx xo ue D doms X x A = true -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- x : A.
Proof.
  intros ea hinv hw x A. rw /mvp_beta_xokx ea.
  destruct (mvp_xokb ue D x A) eqn:e.
  - intros _. exact (mvp_xokb_typed ue hue wfΣt (Some []) _ x A hw e).
  - exact (hxo wfΣt _ doms x A hw hinv).
Qed.

Definition mvp_beta_xokw_typed (wfΣt : wf Σt.1) X Ξ doms :=
  mvp_beta_xokx_typed (mvp_xoko_sound ue hue) wfΣt X Ξ doms.

Lemma mvp_beta_xokx_noapp xo X doms x A : mvp_is_app X = false ->
  mvp_beta_xokx xo ue D doms X x A = true -> mvp_beta_xok ue D (Some []) x A = true.
Proof. intros ea. rw /mvp_beta_xokx ea. cbn [mvp_beta_xok]. by destruct (mvp_xokb ue D x A). Qed.

Definition mvp_beta_xokw_noapp := mvp_beta_xokx_noapp (mvp_xoko D ue).

Lemma copy_beta_clam_typed_x_ag {aok : term -> bool} {xo} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1) cands X Ξ doms s0 t' :
  mvp_beta_clamb ue D target md caps ui cands (#|caps| + #|Ξ|) X s0 = true ->
  mvp_beta_okb aok (mvp_beta_xokx xo ue D doms X) doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort (match mvp_beta_src target X with Some b => b | None => s0 end).
Proof.
  intros hc hok hb hinv hw. destruct (mvp_is_app X) eqn:ea.
  - exact (copy_beta_clam_leaf_typed_ag wfΣt cands X Ξ doms s0 t' ea (mvp_beta_xokx_typed hxo wfΣt X Ξ doms ea hinv hw) hc hok hb hinv hw).
  - refine (copy_beta_clam_typed_ag wfΣt (mvp_xokb_typed ue hue wfΣt (Some [])) cands X Ξ doms s0 t' hc _ hb hinv hw).
    exact (mvp_beta_okb_xok_mono _ _ _ _ (fun x A => mvp_beta_xokx_noapp xo X doms x A ea) _ hok).
Qed.

Definition copy_beta_clam_typed_w_ag {aok : term -> bool} (wfΣt : wf Σt.1) cands X Ξ doms s0 t' :=
  copy_beta_clam_typed_x_ag (aok := aok) (mvp_xoko_sound ue hue) wfΣt cands X Ξ doms s0 t'.

Lemma copy_beta_redlc_typed_x {aok : term -> bool} {xo} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1) X Ξ doms s0 t' :
  mvp_beta_redlcb_mt ue D target md mtb caps #|Ξ| X s0 = true ->
  mvp_beta_okb aok (mvp_beta_xokx xo ue D doms X) doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort s0.
Proof.
  intros hc hok hb hinv hw. destruct (mvp_is_app X) eqn:ea.
  - exact (copy_beta_redlc_leaf_typed wfΣt X Ξ doms s0 t' ea (mvp_beta_xokx_typed hxo wfΣt X Ξ doms ea hinv hw) hc hok hb hinv hw).
  - refine (copy_beta_redlc_typed wfΣt (mvp_xokb_typed ue hue wfΣt (Some [])) X Ξ doms s0 t' hc _ hb hinv hw).
    exact (mvp_beta_okb_xok_mono _ _ _ _ (fun x A => mvp_beta_xokx_noapp xo X doms x A ea) _ hok).
Qed.

Definition copy_beta_redlc_typed_w {aok : term -> bool} (wfΣt : wf Σt.1) X Ξ doms s0 t' :=
  copy_beta_redlc_typed_x (aok := aok) (mvp_xoko_sound ue hue) wfΣt X Ξ doms s0 t'.

(** Run 48 (route G): the β-reduct of a field accepted by
    [mvp_beta_lcupb] (NestedMvpTarget.v) types at the source of the
    innermost lift of the lambda body, in the form the field typing below
    expects for a lifted β-field.  Read by [mvp_beta_alt] behind
    [mvp_gx] (run 49). *)
Lemma copy_beta_lcup_typed_x {aok : term -> bool} {xo} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1) X Ξ doms s0 t' :
  mvp_beta_lcupb_mt ue D target md mtb caps #|Ξ| X s0 = true ->
  mvp_beta_okb aok (mvp_beta_xokx xo ue D doms X) doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort (match mvp_beta_src target X with Some b => b | None => s0 end).
Proof.
  intros hc hok hb hinv hw. destruct (mvp_beta_lcupb_mt_inv ue D target md mtb _ _ _ _ hc) as (b & -> & _ & hr).
  exact (copy_beta_redlc_typed_x hxo wfΣt X Ξ doms b t' hr hok hb hinv hw).
Qed.

Definition copy_beta_lcup_typed_w {aok : term -> bool} (wfΣt : wf Σt.1) X Ξ doms s0 t' :=
  copy_beta_lcup_typed_x (aok := aok) (mvp_xoko_sound ue hue) wfΣt X Ξ doms s0 t'.

(** Run 65: [mvp_type_ind_old] / [mvp_type_iind_old] read off a body of [mt0]. *)
Lemma mvp_type_ind_mt0 Ξ j b : nth_error mt0.(ind_bodies) j = Some b -> b.(ind_indices) = [] ->
  wf_sort Σ b.(ind_sort) -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
  Σt ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ|) : tSort b.(ind_sort).
Proof.
  intros hb. have [bm [hbm [es ei]]] := hmt0 _ _ hb. rw -es -ei. exact (mvp_type_ind Ξ j bm hbm).
Qed.

Lemma mvp_type_iind_mt0 Ξ j b idx : nth_error mt0.(ind_bodies) j = Some b ->
  wf_sort Σ b.(ind_sort) -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
  ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) idx
    (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|Ξ|)) 0 (List.rev (subst_instance uabs b.(ind_indices)))) ->
  Σt ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξ| ++ idx) : tSort b.(ind_sort).
Proof.
  intros hb. have [bm [hbm [es ei]]] := hmt0 _ _ hb. rw -es -ei. exact (mvp_type_iind Ξ j bm idx hbm).
Qed.

Lemma copy_args_all (h11 : mvp_args_r11_capb_mt ue D target md mt0 caps k cmd = true) :
  All2 (fun a p => Box (mvp_arg_capb_mt ue D target md mt0 caps ui a p) × Box (is_assumption p)) (List.rev k.2) cmd.(ind_params).
Proof.
  have hass : All (fun d => Box (is_assumption d)) cmd.(ind_params).
  { move: (proj1 copy_icontainer_g). rw /mvp_icontainer => /andP [/andP [_ h] _]. exact (forallb_All_box _ _ h). }
  have h := All2_rev _ _ _ _ _ (forallb2_All2 (proj1 (andb_prop _ _ h11))). rw List.rev_involutive in h.
  exact (All2_All_mix_right hass h).
Qed.

(** Run 9 stage 2 (O2): the key arguments are typed in the TARGET arities
    environment.  The previous classes are typed in the source environment
    and swapped ([copy_arg_src_ag]); a reference to an earlier copy has no
    source counterpart and is typed directly ([mvp_type_ind]). *)
Lemma copy_params_inst_wf : wf_local Σ cmd.(ind_params)@[ui].
Proof.
  exact (copy_univ_inst_wf _ (onParams copy_onI)).
Qed.

Lemma copy_params_inst_fixed : map_context rn cmd.(ind_params)@[ui] = cmd.(ind_params)@[ui].
Proof. exact (env_prop_wf_local fixed_env_prop Σ wfΣ0 _ copy_params_inst_wf sw mvp_swap_fixes). Qed.

Lemma copy_map_context_fixed_in (f : term -> term) (l : context) d :
  map_context f l = l -> In d l -> f d.(decl_type) = d.(decl_type).
Proof.
  rw /map_context. induction l as [|x l IH]; [intros _ []|]. cbn [map]. intros e [<-|hin].
  - injection e as e1 _. exact (f_equal decl_type e1).
  - injection e as _ e2. exact (IH e2 hin).
Qed.

Lemma copy_param_in p : In p cmd.(ind_params) ->
  exists d, In d cmd.(ind_params)@[ui] /\ d.(decl_type) = p.(decl_type)@[ui].
Proof.
  intros hin. rw /subst_instance /subst_instance_context /map_context_su.
  eexists. split; [exact (in_map _ _ _ hin)|reflexivity].
Qed.

Lemma copy_param_fixed p : In p cmd.(ind_params) -> rn (p.(decl_type)@[ui]) = p.(decl_type)@[ui].
Proof.
  intros hin. destruct (copy_param_in p hin) as (d & hd & <-).
  exact (copy_map_context_fixed_in rn _ _ copy_params_inst_fixed hd).
Qed.

Lemma copy_wf_local_sort (Γ : context) : wf_local Σ Γ -> forall d s, In d Γ -> d.(decl_type) = tSort s -> wf_sort Σ s.
Proof.
  induction 1; intros d0 s0 hin e; [destruct hin| |];
  (destruct hin as [<-|hin]; [|eauto]); cbn in e; subst;
  match goal with H : _ |- _ => destruct H as (_ & s' & hs & _); cbn in hs;
    have hu : is_true (wf_universes Σ (tSort s0)) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ) wfΣ0 hs)))
  end; cbn in hu; now apply/wf_sort_reflect.
Qed.

Lemma copy_wf_local_prod_sort (Γ : context) : wf_local Σ Γ ->
  forall d na0 sA0 sS0 A0 s0, In d Γ -> d.(decl_type) = tProd na0 sA0 sS0 A0 (tSort s0) -> wf_sort Σ s0.
Proof.
  induction 1; intros d0 na0 sA0 sS0 A0 s0 hin e; [destruct hin| |];
  (destruct hin as [<-|hin]; [|eauto]); cbn in e; subst;
  match goal with H : _ |- _ => destruct H as (_ & s' & hs & _); cbn in hs;
    have hu : is_true (wf_universes Σ (tProd na0 sA0 sS0 A0 (tSort s0))) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ) wfΣ0 hs)))
  end; cbn in hu; move/and4P: hu => [_ _ _ hu]; now apply/wf_sort_reflect.
Qed.

Lemma copy_param_sort_wf p s : In p cmd.(ind_params) -> p.(decl_type)@[ui] = tSort s -> wf_sort Σ s.
Proof.
  intros hin e. destruct (copy_param_in p hin) as (d & hd & ed). rw -ed in e.
  exact (copy_wf_local_sort _ copy_params_inst_wf d s hd e).
Qed.

(** Run 12 (D): what the key-argument classes use of a parameter type:
    it is fixed by the swap and its sorts (bare, or as a product codomain)
    are well formed.  A raw container parameter type has it
    ([copy_ptype_ok_in]); so does an instantiated, checked one. *)
Definition copy_ptype_ok (T : term) : Type :=
  (rn T = T) × ((forall s, T = tSort s -> wf_sort Σ s) ×
  (forall na sA sS A b, T = tProd na sA sS A (tSort b) -> wf_sort Σ b)).

Lemma copy_ptype_ok_in p : In p cmd.(ind_params) -> copy_ptype_ok (p.(decl_type)@[ui]).
Proof.
  intros hp. split; [exact (copy_param_fixed p hp)|split; [intros s hs; exact (copy_param_sort_wf p s hp hs)|]].
  intros na sA sS A b ep. destruct (copy_param_in p hp) as (d & hd & ed). rw -ed in ep.
  exact (copy_wf_local_prod_sort _ copy_params_inst_wf d _ _ _ _ _ hd ep).
Qed.

(** The run 9 classes (frozen as [mvp_arg_s5_capb]). *)
Lemma copy_arg_tgt_s5_g_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_arg_s5_capb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw /mvp_arg_s5_capb_mt. destruct (mvp_arg_r9_capb ue D target md caps ui a p) eqn:h9.
  - intros _. destruct (copy_arg_src_ag a p h9) as [e [hcl ht]]. split; [exact hcl|].
    have h := mvp_typing_swap _ _ _ ht. rw mvp_params_app copy_caps_fixed_ag e (fst hp) in h. exact h.
  - cbn [orb]. match goal with |- (?c || _) = true -> _ => destruct c eqn:hc end; cbn [orb]; intros hc'.
    { clear hc'. destruct (mvp_copyref_arg_mb_mt_inv _ _ _ _ _ _ _ hc) as (j & b & -> & hj & hb & hs & hi).
      rw hs. split; [reflexivity|].
      have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
      have h := mvp_type_ind_mt0 Γc j b hb hi (hp.2.1 _ hs) hw.
      rw copy_caps_len in h. exact h. }
    (* Run 9, stage 3 (ML1): a lambda over a reference to an earlier copy,
       typed directly in the target arities environment. *)
    clear hc. rename hc' into hc.
    destruct (mvp_lamcopyref_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hc) as (na & na' & sA & b & j & bd & A & -> & ep & hrel & hcu & hfree & hca & hck & hr & hj & hb & eb & hbi).
    have hA0 : Σ ;;; [] |- A : tSort sA.
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] A _ hck localenv_nil (mvp_ufreeb_wf Σ ue A hue hfree)). }
    have [hfA _] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
    have hAs : Σs ;;; md.(ind_params) ,,, Γc |- A : tSort sA := copy_closed_src _ _ _ hA0 hca eq_refl copy_caps_src_ag.
    have hAt : Σt ;;; md.(ind_params) ,,, Γc |- A : tSort sA.
    { have h := mvp_typing_swap _ _ _ hAs. rw mvp_params_app copy_caps_fixed_ag hfA in h. exact h. }
    have hwb : wf_sort Σ b by exact (hp.2.2 _ _ _ _ _ ep).
    have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
    have hlA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> lift_typing typing Σt (md.(ind_params) ,,, Γc) (j_vass_s nb A sA).
    { intros nb e. split; [exact tt|]. exists sA. split; [exact hAt|]. constructor. split; [reflexivity|exact (eq_trans hr (eq_sym e))]. }
    have hwA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> wf_local Σt (md.(ind_params) ,,, (vass nb sA A :: Γc)).
    { intros nb e. apply localenv_cons_abs; [exact hw|exact (hlA nb e)]. }
    have hwb' : wf_sort Σ bd.(ind_sort) by rw eb.
    have hI := mvp_type_ind_mt0 (vass na sA A :: Γc) j bd hb hbi hwb' (hwA na eq_refl).
    rw eb in hI. cbn [length] in hI. rw copy_caps_len in hI.
    have hsb : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
      Σt ;;; md.(ind_params) ,,, (vass nb sA A :: Γc) |- tSort b : tSort (Sort.super b).
    { intros nb e. apply type_Sort; [exact (hwA nb e)|exact hwb]. }
    have hP : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
      Σt ;;; md.(ind_params) ,,, Γc |- tProd nb sA (Sort.super b) A (tSort b) : tSort (Sort.sort_of_product sA (Sort.super b)).
    { intros nb e. apply type_Prod; [exact (hlA nb e)|exact (hsb nb e)]. }
    split; [by rw ep /= hca|].
    rw ep. eapply type_Conv.
    + eapply type_Lambda; [exact (hlA na eq_refl)|exact (hsb na eq_refl)|exact hI].
    + exact (hP na' hrel).
    + apply (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := wfΣt)); [exact (hP na eq_refl)|exact (hP na' hrel)|].
      constructor; first [reflexivity | exact (eq_sym hrel) | idtac].
Qed.

(** The run 10 classes (frozen as [mvp_arg_r10_capb]). *)
Lemma copy_arg_tgt_r10_g_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_arg_r10_capb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw /mvp_arg_r10_capb_mt. destruct (mvp_ccopyref_arg_mb_mt target md mt0 caps ui a p) eqn:hcc; cycle 1.
  { rw orb_false_r. intros hs5. move: hs5. rw /mvp_arg_s5_capb_mt. intros hs5. move: hs5. revert a hcc. intros a _.
    exact (copy_arg_tgt_s5_g_ag wfΣt a p hp). }
  { (* Run 10, stage 3: a reference to an indexed copy at variables. *) intros _.
    destruct (mvp_ccopyref_arg_mb_mt_inv _ _ _ _ _ _ _ hcc) as (j & b & rs & -> & hj & hb & hs & hck & _).
    rw hs. split; [reflexivity|].
    have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
    have ci : ctx_inst (typing Σt) (md.(ind_params) ,,, Γc) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|Γc|)) 0 (List.rev (subst_instance uabs b.(ind_indices)))).
    { rw copy_caps_len. change uabs with (mvp_instance md). exact (mvp_rel_inst_check_sound _ _ _ _ hw hck). }
    have h := mvp_type_iind_mt0 Γc j b rs hb (hp.2.1 _ hs) hw ci.
    rw copy_caps_len in h. exact h. }
Qed.

(** Run 39 (D1): the lift chain read by [mvp_upc] types by [type_Up]
    from its innermost term: every lift source passes the level test, so
    is well formed, and every lift is accepted by the oracle, so is a
    universe inequality ([mvp_up_sound_ext]). *)
Lemma copy_upc_typed Γ t sT s0 x :
  mvp_upc ue t sT = Some (s0, x) -> wf_sort Σ sT ->
  wf_sort Σ s0 × (Σt ;;; Γ |- x : tSort s0 -> Σt ;;; Γ |- t : tSort sT).
Proof.
  induction t in sT |- *; cbn [mvp_upc]; try (intros [= <- <-] hw; split; [exact hw|exact id]).
  case: ifP => // e. apply eqb_eq in e. subst sT. case: ifP => // hu. case: ifP => // hs1. case: ifP => // _ h hw.
  have hws : wf_sort Σ s.
  { move: hs1. rw /mvp_ue_sortb => /andP [_ h2]. revert h2. generalize hue. generalize ue.
    intros [L|] hL h2; [|discriminate]. apply/wf_sort_reflect. exact (mvp_sort_okb_wf Σ L s hL h2). }
  destruct (IHt _ h hws) as [hw0 ht]. split; [exact hw0|]. intros hx.
  apply type_Up; [exact (ht hx)|exact hw|exact (mvp_up_sound_ext Σ hup _ _ hu)].
Qed.

(** Run 39 (D1): a lifted reference to a copy ([mvp_upcopy_arg_mb]): the
    stripped reference types as in [copy_arg_tgt_r10_g_ag] at the innermost
    lift source, then [copy_upc_typed]. *)
Lemma copy_arg_tgt_upcopy_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_upcopy_arg_mb_mt ue target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp h. destruct (mvp_upcopy_arg_mb_mt_inv _ _ _ _ _ _ _ _ h) as (s' & s0 & x & _ & hT & hu & hc0 & hcc).
  destruct (copy_upc_typed (md.(ind_params) ,,, Γc) a s' s0 x hu (hp.2.1 _ hT)) as [hw0 hty].
  rw hT. split; [reflexivity|]. apply hty.
  destruct (mvp_ccopyref_arg_mb_mt_inv _ _ _ _ _ _ _ hcc) as (j & b & rs & -> & hj & hb & hs & hck & _).
  cbn [decl_type] in hs. rw (PCUICUnivSubst.closedu_subst_instance ui _ hc0) in hs. injection hs as es. rw es. rw es in hw0.
  have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
  have ci : ctx_inst (typing Σt) (md.(ind_params) ,,, Γc) rs
    (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|Γc|)) 0 (List.rev (subst_instance uabs b.(ind_indices)))).
  { rw copy_caps_len. change uabs with (mvp_instance md). exact (mvp_rel_inst_check_sound _ _ _ _ hw hck). }
  have h' := mvp_type_iind_mt0 Γc j b rs hb hw0 hw ci.
  rw copy_caps_len in h'. exact h'.
Qed.

Lemma copy_arg_tgt_r14_g_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_arg_r14_capb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw /mvp_arg_r14_capb_mt. destruct (mvp_lamccopyref_arg_mb_mt ue D target md mt0 caps ui a p) eqn:hlc; cycle 1.
  { rw orb_false_r. exact (copy_arg_tgt_r10_g_ag wfΣt a p hp). }
  (* Run 11 (C4): a lambda over a reference to an indexed copy at variables
     (the lambda variable excluded). *)
  intros _.
  destruct (mvp_lamccopyref_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hlc) as (na & na' & sA & b & j & bd & A & rs & -> & ep & hrel & hcu & hfree & hca & hck & hr & hj & hb & eb & hri & _).
  have hA0 : Σ ;;; [] |- A : tSort sA.
  { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] A _ hck localenv_nil (mvp_ufreeb_wf Σ ue A hue hfree)). }
  have [hfA _] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have hAs : Σs ;;; md.(ind_params) ,,, Γc |- A : tSort sA := copy_closed_src _ _ _ hA0 hca eq_refl copy_caps_src_ag.
  have hAt : Σt ;;; md.(ind_params) ,,, Γc |- A : tSort sA.
  { have h := mvp_typing_swap _ _ _ hAs. rw mvp_params_app copy_caps_fixed_ag hfA in h. exact h. }
  have hwb : wf_sort Σ b by exact (hp.2.2 _ _ _ _ _ ep).
  have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
  have hlA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> lift_typing typing Σt (md.(ind_params) ,,, Γc) (j_vass_s nb A sA).
  { intros nb e. split; [exact tt|]. exists sA. split; [exact hAt|]. constructor. split; [reflexivity|exact (eq_trans hr (eq_sym e))]. }
  have hwA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> wf_local Σt (md.(ind_params) ,,, (vass nb sA A :: Γc)).
  { intros nb e. apply localenv_cons_abs; [exact hw|exact (hlA nb e)]. }
  have hwb' : wf_sort Σ bd.(ind_sort) by rw eb.
  have ci : ctx_inst (typing Σt) (md.(ind_params) ,,, (vass na sA A :: Γc)) rs
    (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|vass na sA A :: Γc|)) 0 (List.rev (subst_instance uabs bd.(ind_indices)))).
  { cbn [length]. rw copy_caps_len. change uabs with (mvp_instance md). exact (mvp_rel_inst_check_sound _ _ _ _ (hwA na eq_refl) hri). }
  have hI := mvp_type_iind_mt0 (vass na sA A :: Γc) j bd rs hb hwb' (hwA na eq_refl) ci.
  rw eb in hI. cbn [length] in hI. rw copy_caps_len in hI.
  have hsb : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
    Σt ;;; md.(ind_params) ,,, (vass nb sA A :: Γc) |- tSort b : tSort (Sort.super b).
  { intros nb e. apply type_Sort; [exact (hwA nb e)|exact hwb]. }
  have hP : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
    Σt ;;; md.(ind_params) ,,, Γc |- tProd nb sA (Sort.super b) A (tSort b) : tSort (Sort.sort_of_product sA (Sort.super b)).
  { intros nb e. apply type_Prod; [exact (hlA nb e)|exact (hsb nb e)]. }
  split; [by rw ep /= hca|].
  rw ep. eapply type_Conv.
  + eapply type_Lambda; [exact (hlA na eq_refl)|exact (hsb na eq_refl)|exact hI].
  + exact (hP na' hrel).
  + apply (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := wfΣt)); [exact (hP na eq_refl)|exact (hP na' hrel)|].
    constructor; first [reflexivity | exact (eq_sym hrel) | idtac].
Qed.

(** Run 48 (route G), run 51 (route E): a lambda over a lifted reference
    to an indexed copy, at a domain accepted by [mvp_dom_wb]
    ([mvp_lamupx_arg_mb] of NestedMvpTarget.v; the domain may contain
    lifts).  The stripped reference types under the binder at the
    innermost lift source, the sort of the copy, as in
    [copy_arg_tgt_r14_g_ag]; the lift chain then types by [copy_upc_typed] at
    the codomain sort of the lambda.  The dispatcher reads the run 48
    class only ([copy_arg_tgt_lamupc_ag] below). *)
Lemma copy_arg_tgt_lamupx_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_lamupx_arg_mb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp hlc.
  destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hlc) as (na & na' & sA & b & c & j & bd & A & rs & body & -> & ep & _ & hu & hrel & hdom & hr & hj & hb & eb & hri & _).
  have hA0 : Σ ;;; [] |- A : tSort sA := copy_dom_ok A sA hdom.
  have hca : closedn 0 A = true := proj2 (mvp_dom_wb_closed _ _ _ _ hdom).
  have [hfA _] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have hAs : Σs ;;; md.(ind_params) ,,, Γc |- A : tSort sA := copy_closed_src _ _ _ hA0 hca eq_refl copy_caps_src_ag.
  have hAt : Σt ;;; md.(ind_params) ,,, Γc |- A : tSort sA.
  { have h := mvp_typing_swap _ _ _ hAs. rw mvp_params_app copy_caps_fixed_ag hfA in h. exact h. }
  have hwb : wf_sort Σ b by exact (hp.2.2 _ _ _ _ _ ep).
  have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
  have hlA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> lift_typing typing Σt (md.(ind_params) ,,, Γc) (j_vass_s nb A sA).
  { intros nb e. split; [exact tt|]. exists sA. split; [exact hAt|]. constructor. split; [reflexivity|exact (eq_trans hr (eq_sym e))]. }
  have hwA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> wf_local Σt (md.(ind_params) ,,, (vass nb sA A :: Γc)).
  { intros nb e. apply localenv_cons_abs; [exact hw|exact (hlA nb e)]. }
  destruct (copy_upc_typed (md.(ind_params) ,,, (vass na sA A :: Γc)) body b c _ hu hwb) as [hwc hty].
  have hwb' : wf_sort Σ bd.(ind_sort) by rw eb.
  have ci : ctx_inst (typing Σt) (md.(ind_params) ,,, (vass na sA A :: Γc)) rs
    (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|vass na sA A :: Γc|)) 0 (List.rev (subst_instance uabs bd.(ind_indices)))).
  { cbn [length]. rw copy_caps_len. change uabs with (mvp_instance md). exact (mvp_rel_inst_check_sound _ _ _ _ (hwA na eq_refl) hri). }
  have hI := mvp_type_iind_mt0 (vass na sA A :: Γc) j bd rs hb hwb' (hwA na eq_refl) ci.
  rw eb in hI. cbn [length] in hI. rw copy_caps_len in hI.
  have hsb : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
    Σt ;;; md.(ind_params) ,,, (vass nb sA A :: Γc) |- tSort b : tSort (Sort.super b).
  { intros nb e. apply type_Sort; [exact (hwA nb e)|exact hwb]. }
  have hP : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
    Σt ;;; md.(ind_params) ,,, Γc |- tProd nb sA (Sort.super b) A (tSort b) : tSort (Sort.sort_of_product sA (Sort.super b)).
  { intros nb e. apply type_Prod; [exact (hlA nb e)|exact (hsb nb e)]. }
  split; [by rw ep /= hca|].
  rw ep. eapply type_Conv.
  + eapply type_Lambda; [exact (hlA na eq_refl)|exact (hsb na eq_refl)|exact (hty hI)].
  + exact (hP na' hrel).
  + apply (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := wfΣt)); [exact (hP na eq_refl)|exact (hP na' hrel)|].
    constructor; first [reflexivity | exact (eq_sym hrel) | idtac].
Qed.

(** Run 48 (route G): the same class with the domain universe-free and in
    the lift-free fragment ([mvp_lamupc_arg_mb]), which the run 51 class
    contains. *)
Lemma copy_arg_tgt_lamupc_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_lamupc_arg_mb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp hlc. exact (copy_arg_tgt_lamupx_ag wfΣt a p hp (mvp_lamupx_of_lamupc _ _ _ _ _ _ _ _ _ hlc)).
Qed.

(** Run 15 (K'): an opaque key argument [a0{0 := H}], with [a0] checked by
    [mvp_check_x] in [D] under the hole [x : Type_b] and [H] a direct
    reference to an index-free body: transport [a0] to the target, weaken
    it to [params ,,, Γc] and substitute [H] for the hole. *)
Lemma copy_arg_tgt_hole_ag (wfΣt : wf Σt.1) a p :
  mvp_hole_arg_mb D target md #|caps| ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  destruct (mvp_hole_arg_mb_inv _ _ _ _ _ _ _ hh) as (j & b & a0 & hb & -> & c1 & c2 & hi & hs & cT & cuT & hck).
  split; [exact cT|].
  set (T := p.(decl_type)@[ui]) in *.
  have hA0 : Σ ;;; [] ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 T.
  { exact (mvp_check_x_hole_sound Σ wfΣ0 (lookup_global D) (fun _ => eq_refl) [] _ _ _ hs localenv_nil hck). }
  have [hf hfT] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have h2 : Σs ;;; [] ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 T.
  { exact (weakening_env_typing Σ _ _ _ hA0 Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rw hf hfT in h5. cbn in h5.
  have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
  have hH : Σt ;;; md.(ind_params) ,,, Γc |- mvp_hole_ref target md #|caps| j : tSort b.(ind_sort).
  { have h := mvp_type_ind_src Γc j b hb hi copy_caps_src_ag.
    have h' := mvp_typing_swap _ _ _ h. rw mvp_params_app copy_caps_fixed_ag in h'.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| #|Γc|) = mvp_params_at #|md.(ind_params)| #|Γc|.
    { rw /mvp_params_at map_map. reflexivity. }
    move: h'. cbn [nested_map_names]. rw /nested_map_inductive /= hpars mvp_swap_kn copy_caps_len.
    change uabs with (mvp_instance md). exact. }
  have hw0 : wf_local Σt ([] ,,, (md.(ind_params) ,,, Γc)) by rw app_context_nil_l.
  have h6 := weakening_typing (Γ := []) (Γ' := [mvp_hole_decl b.(ind_sort)]) (Γ'' := md.(ind_params) ,,, Γc) (wfΣ := wfΣt) hw0 h5.
  rw app_context_nil_l (lift_closed _ _ _ c1) (lift_closed _ _ _ (closed_upwards 1 (closedn_lift 1 0 0 T cT) ltac:(lia))) in h6.
  have h6' : Σt ;;; (md.(ind_params) ,,, Γc) ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 T by exact (h6 _).
  have h7 := substitution0 (Σ := Σt) (wfΣ := wfΣt) h6' hH.
  move: h7. rw /subst1 simpl_subst_k; solve [exact | reflexivity | cbn; lia].
Qed.

(** Run 18 (M3b stage 2): the parameter-open hole arm.  [a0] is checked by
    [mvp_check_x] in [D] under the parameters, the capture telescope and the
    hole; transport it to the target and substitute [H] for the hole. *)
Lemma copy_arg_tgt_hole_p_ag (wfΣt : wf Σt.1) a p :
  mvp_hole_arg_p_mb D target md caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  destruct (mvp_hole_arg_p_mb_inv _ _ _ _ _ _ _ hh) as (j & b & a0 & hb & -> & c2 & hi & hs & cT & cuT & _ & _ & _ & _ & hck).
  split; [exact cT|].
  set (T := p.(decl_type)@[ui]) in *.
  have hA0 : Σ ;;; (md.(ind_params) ,,, Γc) ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 T.
  { exact (mvp_check_x_hole_sound Σ wfΣ0 (lookup_global D) (fun _ => eq_refl) _ _ _ _ hs copy_params_caps_wf0_ag hck). }
  have [hf hfT] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have h2 : Σs ;;; (md.(ind_params) ,,, Γc) ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 T.
  { exact (weakening_env_typing Σ _ _ _ hA0 Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rw hf hfT in h5.
  have ectx : nested_map_context sw ((md.(ind_params) ,,, Γc) ,, mvp_hole_decl b.(ind_sort)) =
    (md.(ind_params) ,,, Γc) ,, mvp_hole_decl b.(ind_sort).
  { change (nested_map_context sw ((md.(ind_params) ,,, Γc) ,, mvp_hole_decl b.(ind_sort))) with
      (nested_map_context sw (md.(ind_params) ,,, Γc) ,, map_decl (nested_map_names sw) (mvp_hole_decl b.(ind_sort))).
    rw mvp_params_app copy_caps_fixed_ag. reflexivity. }
  rw ectx in h5.
  have hH : Σt ;;; md.(ind_params) ,,, Γc |- mvp_hole_ref target md #|caps| j : tSort b.(ind_sort).
  { have h := mvp_type_ind_src Γc j b hb hi copy_caps_src_ag.
    have h' := mvp_typing_swap _ _ _ h. rw mvp_params_app copy_caps_fixed_ag in h'.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| #|Γc|) = mvp_params_at #|md.(ind_params)| #|Γc|.
    { rw /mvp_params_at map_map. reflexivity. }
    move: h'. cbn [nested_map_names]. rw /nested_map_inductive /= hpars mvp_swap_kn copy_caps_len.
    change uabs with (mvp_instance md). exact. }
  have h7 := substitution0 (Σ := Σt) (wfΣ := wfΣt) h5 hH.
  move: h7. rw /subst1 simpl_subst_k; solve [exact | reflexivity | cbn; lia].
Qed.

(** Run 21 (ruling 3): the open arm, typed in [D] under the parameters
    and the captures, is fixed by the swap. *)
Lemma copy_arg_tgt_open_ag (wfΣt : wf Σt.1) a p :
  mvp_open_arg_mb D md caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  destruct (mvp_open_arg_mb_inv D md caps ui a p hh) as (c2 & cT & cuT & _ & _ & _ & _ & hck).
  split; [exact cT|].
  set (T := p.(decl_type)@[ui]) in *.
  have hA0 : Σ ;;; md.(ind_params) ,,, Γc |- a : T.
  { exact (mvp_check_x_sound (lookup_global D) mvp_mono_inst mvp_sort_free Σ wfΣ0 (fun _ => eq_refl)
      (fun ud u h => mvp_mono_inst_sound _ ud u h) (fun s h => mvp_sort_free_wf_sort _ s h) _ _ _ hck copy_params_caps_wf0_ag). }
  have [hf hfT] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have h2 : Σs ;;; md.(ind_params) ,,, Γc |- a : T.
  { exact (weakening_env_typing Σ _ _ _ hA0 Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rw hf hfT mvp_params_app copy_caps_fixed_ag in h5.
  exact h5.
Qed.

(** Run 35 (N3): the same for the open arm at the lift-aware inference
    [mvp_open_arg_ib]: the argument is typed in [D] under the parameters
    and the captures by [mvp_infer_cv] up to the copy-side oracle, so it
    is fixed by the swap. *)
Lemma copy_arg_tgt_open_g_ag (wfΣt : wf Σt.1) (cv : context -> Sort.t -> term -> term -> bool)
  (hcvs : mvp_cv_sound Σ cv) (b : bool) (hb : b = true -> use_sprop = false) a p :
  mvp_open_arg_spec ue D md cv b caps ui a p ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros (L & s & (eL & _ & cT & _ & _ & _ & hlv & _ & hinf & hck)).
  split; [exact cT|].
  set (T := p.(decl_type)@[ui]) in *.
  have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
  destruct (mvp_levels_xpb_wf Σ L b hb a T _ hL hlv) as (hwa & hwT & _).
  have hw := copy_params_caps_wf0_ag.
  have hT0 : Σ ;;; [] |- T : tSort s.
  { exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
      T [] _ hinf localenv_nil hwT). }
  have hTΓ : Σ ;;; md.(ind_params) ,,, Γc |- T : tSort s := copy_closed_0 _ T (tSort s) hT0 cT eq_refl hw.
  have hA0 : Σ ;;; md.(ind_params) ,,, Γc |- a : T.
  { move: hck. rw /mvp_check_cvi.
    destruct (mvp_infer_cv (lookup_global D) mvp_poly_inst cv (mvp_hole_pctx md caps) a) as [T0|] eqn:ha; [|discriminate].
    intros hc.
    have ta : Σ ;;; md.(ind_params) ,,, Γc |- a : T0.
    { exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
        a _ _ ha hw hwa). }
    exact (mvp_cmp_cv_sound Σ _ hcvs _ s a T0 T hc hw ta hTΓ). }
  have [hf hfT] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have h2 : Σs ;;; md.(ind_params) ,,, Γc |- a : T.
  { exact (weakening_env_typing Σ _ _ _ hA0 Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rw hf hfT mvp_params_app copy_caps_fixed_ag in h5.
  exact h5.
Qed.

Lemma copy_arg_tgt_open_i_ag (wfΣt : wf Σt.1) (b : bool) (hb : b = true -> use_sprop = false) a p :
  mvp_open_arg_wb ue D md b caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  have hcvs : mvp_cv_sound Σ (mvp_copy_cv D)
    by exact (mvp_cv_ext_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) D).
  exact (copy_arg_tgt_open_g_ag wfΣt _ hcvs b hb a p (mvp_open_arg_wb_spec ue D md b caps ui a p hh)).
Qed.

(** Run 45 (D2, step (d)): the same at the extended oracle [mvp_copy_dv],
    sound in [Σ] ([mvp_cv_d2_sound]). *)
Lemma copy_arg_tgt_open_d_ag (wfΣt : wf Σt.1) (b : bool) (hb : b = true -> use_sprop = false) a p :
  mvp_open_arg_db ue D md b caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  have hcvs : mvp_cv_sound Σ (mvp_copy_dv D)
    by exact (mvp_cv_d2_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) D).
  exact (copy_arg_tgt_open_g_ag wfΣt _ hcvs b hb a p (mvp_open_arg_db_inv ue D md b caps ui a p hh)).
Qed.

Lemma copy_arg_tgt_g_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_arg_capb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw mvp_arg_capb_mt_orb. destruct (mvp_arg_r14_capb_mt ue D target md mt0 caps ui a p) eqn:h; intros h'.
  - exact (copy_arg_tgt_r14_g_ag wfΣt a p hp h).
  - move: h'. cbn [orb]. destruct (mvp_hole_x_mb D target md caps ui a p) eqn:hx.
    + intros _. move: hx. rw mvp_hole_x_mb_orb. destruct (mvp_hole_arg_mb D target md #|caps| ui a p) eqn:h1 => /= h'.
      * exact (copy_arg_tgt_hole_ag wfΣt a p h1).
      * move/andP: h' => [_ h']. destruct (mvp_hole_arg_p_mb D target md caps ui a p) eqn:h2.
        -- exact (copy_arg_tgt_hole_p_ag wfΣt a p h2).
        -- move: h' => /= /andP [_ h']. exact (copy_arg_tgt_open_ag wfΣt a p h').
    + cbn [orb]. destruct (mvp_s2_arg_mb ue D target md caps ui a p) eqn:hs.
      * (* Run 30 (S2): a lifted reference to the block, the telescope
           check at the empty telescope *)
        intros _. apply mvp_s2_arg_mb_spec in hs.
        destruct (copy_clamn_src [] a _ hs copy_params_caps_wf0_ag copy_caps_src_ag) as (e & hcl & ht & _).
        split; [exact hcl|].
        have h0 := mvp_typing_swap _ _ _ ht. rw mvp_params_app copy_caps_fixed_ag e (fst hp) in h0. exact h0.
      * cbn [orb]. destruct (mvp_lx && mvp_upcopy_arg_mb_mt ue target md mt0 caps ui a p) eqn:hl.
        -- (* Run 39 (D1): a lifted reference to a copy *)
           intros _. move: hl => /andP [_ hl]. exact (copy_arg_tgt_upcopy_ag wfΣt a p hp hl).
        -- cbn [orb]. destruct (mvp_ox && mvp_open_arg_wb ue D md mvp_px caps ui a p) eqn:ho.
           ++ (* Run 35 (N3): the open arm at the lift-aware inference *)
              intros _. move: ho => /andP [_ ho]. exact (copy_arg_tgt_open_i_ag wfΣt _ mvp_px_ok a p ho).
           ++ (* Run 43: the telescope check with telescopes at the
                 conversion-aware inference; run 49 (route G): a lambda
                 over a lifted copy reference, behind [mvp_gx] *)
              cbn [orb]. intros hs'. apply Bool.orb_true_elim in hs'. destruct hs' as [hs'|hx']; cycle 1.
              { (* Run 55: the run 51 class, behind [mvp_ax] *)
                move: hx' => /andP [_ hx']. exact (copy_arg_tgt_lamupx_ag wfΣt a p hp hx'). }
              apply Bool.orb_true_elim in hs'. destruct hs' as [hs'|hg]; cycle 1.
              { move: hg => /andP [_ hg]. exact (copy_arg_tgt_lamupc_ag wfΣt a p hp hg). }
              move: hs' => /andP [_ hs'].
              destruct (mvp_clamn_arg_db_inv _ _ _ _ _ _ _ _ _ _ hs') as [hs''|[_ ho']].
              { apply mvp_clamn_arg_ibP in hs''.
                destruct (copy_clamn_src [] a _ hs'' copy_params_caps_wf0_ag copy_caps_src_ag) as (e & hcl & ht & _).
                split; [exact hcl|].
                have h0 := mvp_typing_swap _ _ _ ht. rw mvp_params_app copy_caps_fixed_ag e (fst hp) in h0. exact h0. }
              (* Run 45 (D2, step (d)): the open arm at the extended oracle *)
              exact (copy_arg_tgt_open_d_ag wfΣt _ mvp_px_ok a p ho').
Qed.

Lemma copy_arg_tgt_s5_ag (wfΣt : wf Σt.1) a p : In p cmd.(ind_params) ->
  mvp_arg_s5_capb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof. intros hp. exact (copy_arg_tgt_s5_g_ag wfΣt a p (copy_ptype_ok_in p hp)). Qed.

Lemma copy_arg_tgt_r10_ag (wfΣt : wf Σt.1) a p : In p cmd.(ind_params) ->
  mvp_arg_r10_capb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof. intros hp. exact (copy_arg_tgt_r10_g_ag wfΣt a p (copy_ptype_ok_in p hp)). Qed.

Lemma copy_arg_tgt_ag (wfΣt : wf Σt.1) a p : In p cmd.(ind_params) ->
  mvp_arg_capb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof. intros hp. exact (copy_arg_tgt_g_ag wfΣt a p (copy_ptype_ok_in p hp)). Qed.

(** Run 12 (D): an instantiated parameter type accepted by
    [mvp_dtype_okb] is typed in the source environment, hence fixed by the
    swap, with well-formed sorts. *)
Lemma copy_dtype_ok_of_typing T u : closedu 0 T -> wf_universes Σ T -> Σ ;;; [] |- T : tSort u ->
  closedu 0 T × copy_ptype_ok T.
Proof.
  intros hcu hu ht. split; [exact hcu|].
  have [hf _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
  split; [exact hf|split].
  - intros s0 ->. cbn in hu. now apply/wf_sort_reflect.
  - intros na sA sS A b ->. cbn in hu. move/and4P: hu => [_ _ _ hu]. now apply/wf_sort_reflect.
Qed.

(** Run 33: the same for the widened test [mvp_dtype_wb]; in its second
    alternative the type is well formed by the lift-aware level test and
    typed by the application-aware inference. *)
Lemma copy_dtype_ok w T : mvp_dtype_wb ue D w T = true -> closedu 0 T × copy_ptype_ok T.
Proof.
  intros h. destruct (mvp_dtype_wb_inv ue D w T h) as [h0|[L [eL [hc [hcu [hlv [s hi]]]]]]].
  - move: h0. rw /mvp_dtype_okb. move=> /andP [/andP [/andP [_ hcu] hfree] hinf].
    destruct (mvp_infer (lookup_global D) mvp_mono_inst [] T) as [Ty|] eqn:hi; [|discriminate].
    destruct Ty; try discriminate. clear hinf.
    have hu : wf_universes Σ T := mvp_ufreeb_wf (cf := cf) Σ ue T hue hfree.
    exact (copy_dtype_ok_of_typing T _ hcu hu
             (mvp_infer_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) T [] _ hi localenv_nil hu)).
  - have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
    have hu : wf_universes Σ T := mvp_levels_wb_wf (cf := cf) Σ L _ hL hlv.
    exact (copy_dtype_ok_of_typing T _ hcu hu
             (mvp_infer_app_sound _ _ Σ (fun _ => eq_refl) (mvp_poly_inst_sound Σ) (hup := hup) T [] _ hi localenv_nil hu)).
Qed.

Lemma copy_dsubslet_ag (wfΣt : wf Σt.1) : forall args (ps : context) prev safe (Δ : context),
  subslet Σt (md.(ind_params) ,,, Γc) prev Δ ->
  mvp_dargs_go_mt ue D target md mt0 caps ui prev safe args ps = true ->
  subslet Σt (md.(ind_params) ,,, Γc) (List.rev args ++ prev) (List.rev (subst_instance ui ps) ++ Δ).
Proof.
  induction args as [|a args IH]; intros [|p ps] prev safe Δ hs h; cbn in h; try discriminate.
  - exact hs.
  - move/andP: h => [/andP [/andP [/andP [hass hT] _] ha] hrest].
    destruct (copy_dtype_ok _ _ hT) as [hcu hpt].
    have hpt' : copy_ptype_ok ((mvp_inst_decl ui prev p).(decl_type)@[ui])
      by rw (PCUICUnivSubst.closedu_subst_instance ui _ hcu); exact hpt.
    destruct (copy_arg_tgt_g_ag wfΣt a _ hpt' ha) as [_ hta].
    rw (PCUICUnivSubst.closedu_subst_instance ui _ hcu) in hta.
    destruct p as [na [bd|] ty srt]; [discriminate hass|].
    have hs' := cons_let_ass _ _ _ _ na (subst_instance_sort ui srt) a (subst_instance ui ty) hs hta.
    have h := IH ps (a :: prev) _ _ hs' hrest.
    cbn [List.rev]. rw -app_assoc. cbn [app].
    have e : List.rev (subst_instance ui ({| decl_name := na; decl_body := None; decl_type := ty; decl_sort := srt |} :: ps)) ++ Δ =
      List.rev (subst_instance ui ps) ++ (Δ ,, vass na (subst_instance_sort ui srt) (subst_instance ui ty)).
    { rw /subst_instance /subst_instance_context /map_context_su /=. rw -app_assoc. reflexivity. }
    rw e. exact h.
Qed.

(** Run 127 (D126-1 (c)): the old proof of [copy_subslet_tgt], from [hargs]
    and the capture telescope; it gives [hsubA] at the old instance. *)
Lemma copy_subslet_tgt_args (wfΣt : wf Σt.1) : subslet Σt (md.(ind_params) ,,, Γc) (List.rev k.2) cmd.(ind_params)@[ui].
Proof.
  have hg := hargs. rw /mvp_args_capb_mt in hg.
  destruct (mvp_args_r11_capb_mt ue D target md mt0 caps k cmd) eqn:h11.
  2:{ cbn [orb] in hg. destruct (andb_prop _ _ hg) as [hd _].
      have h := copy_dsubslet_ag wfΣt _ _ [] [] [] (emptyslet _ _) hd.
      rw !app_nil_r in h.
      have e : List.rev (subst_instance ui (List.rev cmd.(ind_params))) = cmd.(ind_params)@[ui].
      { rw /subst_instance /subst_instance_context /map_context_su /map_context map_rev List.rev_involutive. reflexivity. }
      rw e in h. exact h. }
  apply subslet_closed. rw /subst_instance /subst_instance_context /map_context_su.
  apply All2_map_right.
  have hall : All (fun p => In p cmd.(ind_params)) cmd.(ind_params).
  { eapply Forall_All; [exact (fun _ hx => hx)|]. apply Forall_forall. intros x hx. exact hx. }
  apply (All2_impl (All2_All_mix_right hall (copy_args_all h11))). intros a p [[[ha] [hp]] hin].
  destruct (copy_arg_tgt_ag wfΣt a p hin ha) as [e ht]. split; [|split].
  - destruct p as [na [bd|] ty s]; easy.
  - exact e.
  - exact ht.
Qed.

(** The second fact, declared after [copy_subslet_tgt_args]: some earlier
    proofs revert every section hypothesis depending on a destructed
    variable, so an earlier declaration would be captured by them. *)
Context (hsubA : mvp_agbox (wf Σt.1 -> subslet Σt (md.(ind_params) ,,, Γc) (List.rev k.2) cmd.(ind_params)@[ui])).

Lemma copy_subslet_tgt_ag (wfΣt : wf Σt.1) : subslet Σt (md.(ind_params) ,,, Γc) (List.rev k.2) cmd.(ind_params)@[ui].
Proof. exact (mvp_agget hsubA wfΣt). Qed.

Section CopyT.
Context {cso : sort -> nested_binder -> bool} {csl : nat -> context -> context}
  {hcsl0 : forall q, csl q [] = []}
  {hcslS : forall q d T, csl q (d :: T) = mvp_set_sort (mvp_copy_sort_sh_t cso target C cmd k kc q d) d :: csl (S q) T}.

Lemma csl_length q T : #|csl q T| = #|T|.
Proof. induction T as [|d T IH] in q |- *; [by rw hcsl0|]. by rw hcslS /= IH. Qed.

(** G7e (E4): the sort of a copy of the key is well formed (the supremum
    of well-formed sorts), and has the relevance of the container's. *)
Lemma copy_key_sort_wf_g_t_ag s : wf_sort Σ s -> wf_sort Σ (mvp_cap_sort_t cso caps ui cmd s).
Proof.
  intros hs. rw /mvp_cap_sort_t. destruct mvp_cap_sorts_okb_t; [exact hs|].
  destruct s as [| |u]; try exact hs. apply mvp_sort_lift_wf; [exact hs|].
  apply Forall_forall. intros nb hin. exact (typing_wf_sort (Σ := Σ) wfΣ0 (fst (copy_cap_typed_ag nb hin))).
Qed.

Lemma copy_key_sort_rel_t s : relevance_of_sort (mvp_cap_sort_t cso caps ui cmd s@[ui]) = relevance_of_sort s.
Proof. rw mvp_cap_sort_t_relevance. by destruct s. Qed.


Lemma copy_caps_app_ag Ξ : nested_map_context sw (Ξ ++ Γc) = nested_map_context sw Ξ ++ Γc.
Proof. rw /nested_map_context /map_context map_app. f_equal. exact copy_caps_fixed_ag. Qed.

Lemma copy_lead_term_ag (wfΣt : wf Σt.1) Ξ t T :
  Σ ⨾ cmd.(ind_params)@[ui] ,,, Ξ ⊢ t : T ->
  Σt ⨾ md.(ind_params) ,,, (subst_context (List.rev k.2) 0 Ξ ++ Γc) ⊢ subst (List.rev k.2) #|Ξ| t : subst (List.rev k.2) #|Ξ| T.
Proof.
  intros h1.
  have hwl := typing_wf_local h1.
  have hcl := closed_wf_local (Σ := Σ) wfΣ0 hwl.
  have htcl := subject_closed (Σ := Σ) (wfΣ := wfΣ0) h1.
  have hTcl := type_closed (Σ := Σ) (wfΣ := wfΣ0) h1.
  have h2 : Σt ;;; [] ,,, (cmd.(ind_params)@[ui] ,,, Ξ) |- t : T.
  { rw app_context_nil_l. exact (weakening_env_typing Σ _ _ _ h1 Σt.1 wfΣt (nested_arities_extends Σ target mt)). }
  have hw : wf_local Σt ([] ,,, (md.(ind_params) ,,, Γc)).
  { rw app_context_nil_l. exact (copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target). }
  have h3 := weakening_typing (gcc := gcc) (wfΣ := wfΣt) hw h2.
  rw (closed_ctx_lift _ _ _ hcl) (lift_closed _ _ _ htcl) (lift_closed _ _ _ hTcl) /= app_context_nil_l app_context_assoc in h3.
  have h4 := substitution (gcc := gcc) (wfΣ := wfΣt) (Γ := md.(ind_params) ,,, Γc) (Γ' := cmd.(ind_params)@[ui]) (Δ := Ξ)
    (copy_subslet_tgt_ag wfΣt) h3.
  specialize (h4 pst). cbn in h4.
  have ectx : md.(ind_params) ,,, Γc ,,, subst_context (List.rev k.2) 0 Ξ =
    md.(ind_params) ,,, (subst_context (List.rev k.2) 0 Ξ ++ Γc).
  { rw /app_context app_assoc. reflexivity. }
  rw ectx in h4. exact h4.
Qed.

Lemma copy_lead_ag (wfΣt : wf Σt.1) Ξ T s :
  Σ ⨾ cmd.(ind_params)@[ui] ,,, Ξ ⊢ T : tSort s ->
  Σt ⨾ md.(ind_params) ,,, (subst_context (List.rev k.2) 0 Ξ ++ Γc) ⊢ subst (List.rev k.2) #|Ξ| T : tSort s.
Proof. intros h. exact (copy_lead_term_ag wfΣt Ξ T (tSort s) h). Qed.

(** G1 x G2: a container typing in the container's own universe context
    ([Σu]), read at the key instance. Late container fields are checked
    there by [mvp_check] (their raw types may mention the container's
    abstract universe variables) and then instantiated. *)
Let Σu : global_env_ext := (Σ0, cmd.(ind_universes)).

(** Run 117 (T3 / D116-3): the conversion oracle of the index test
    [mvp_copy_ix_wb] is a variable of the rest of this section, with its
    soundness in every extension of [Σ0] ([mvp_cvx_sound]).  Both are
    implicit: a caller that passes the test with [mvp_copy_cv D] gets the
    former statement, the instance being found by the hint
    [mvp_cvx_sound_copy_cv]. *)
Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.

(** Run 118 (D117-2), run 119 (D118-4): the instance check of the lead
    check ([mvp_copy_lead_gb], [mvp_lead_instb_g], [mvp_lead_fieldb_g]) is
    a variable [lic] of the rest of this section as well: sound in every
    extension of [Σ0] ([hlic]) and at least as strong as the check
    [mvp_lead_cvic (mvp_copy_cvy D) D] of the gate ([hlic_of]; the β-lead
    tests of the key are stated with that one).  All three are implicit: a
    caller that passes the lead check with [mvp_lead_cvic cvl D] for a
    sound oracle [cvl] above [mvp_copy_cvy D] gets the statement of run
    118, the instances being found by the hints ([mvp_lic_sound_cvic],
    [mvp_lic_le_cvic]). *)
Context {lic : context -> list term -> context -> bool} {hlic : mvp_lic_sound Σ0 lic}
  {hlic_of : mvp_lic_le D lic}.
(** Run 119 (D118-6): so is the late-field check, a sort check [lsc]
    ([hlsc], [hlsc_of]); the strict check of the gate is [mvp_lsc0 D]. *)
Context {lsc : context -> term -> Sort.t -> bool} {hlsc : mvp_lsc_sound Σ0 lsc}
  {hlsc_of : mvp_lsc_le D lsc}.



(** G5 / item 6: copy index restriction.  The index context of the copy
    is the container's under the key universe instance and the key
    parameter substitution ([mvp_key_indices]).  [mvp_copy_ixb] makes it
    closed and well formed alone: either the container's own index context
    is (it then cannot mention the container parameters, and the
    substitution is the identity), or the instantiated one is checked. *)
(** Run 117 (T3): the lemma for any conversion oracle sound in [Σu] and in
    [Σ]; [copy_ix_facts] below is the instance at the section's oracle
    [cvx]. *)
Lemma copy_ix_facts_x (cv0 : context -> Sort.t -> term -> term -> bool)
  (hcvu : mvp_cv_sound Σu cv0) (hcvs : mvp_cv_sound Σ cv0) b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cv0 ue D k bc ->
  (forall d, In d bc.(ind_indices) -> d.(decl_body) = None) × closedn_ctx 0 (mvp_key_indices k bc) ×
  (forallb (fun d => wf_universes Σu d.(decl_type)) bc.(ind_indices)) × wf_local Σ (mvp_key_indices k bc) ×
  (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices) ->
   mvp_key_indices k bc = subst_instance ui bc.(ind_indices)).
Proof.
  intros hb hc.
  pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb) as ob.
  destruct (onArity ob) as [_ [s' [ht0 _]]].
  have hu : is_true (wf_universes Σu (ind_type bc)) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 ht0))).
  rw (ind_arity_eq ob) in hu.
  destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu)) as [_ hu'].
  destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu')) as [hI _].
  have hI' : forallb (fun d => wf_universes Σu d.(decl_type)) bc.(ind_indices).
  { move: hI. rw /wf_ctx_universes. apply forallb_impl. intros d _.
    rw /wf_decl_universes /on_decl_universes. move/and3P => [_ h _]. exact h. }
  have hbr1 : forall hw : wf_local Σu ([] ,,, bc.(ind_indices)), (forall d, In d bc.(ind_indices) -> d.(decl_body) = None) ->
    (forall d, In d bc.(ind_indices) -> d.(decl_body) = None) × closedn_ctx 0 (mvp_key_indices k bc) ×
    (forallb (fun d => wf_universes Σu d.(decl_type)) bc.(ind_indices)) × wf_local Σ (mvp_key_indices k bc) ×
    (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices) ->
     mvp_key_indices k bc = subst_instance ui bc.(ind_indices)).
  { intros hw hass. rw app_context_nil_l in hw.
    have hcl : closedn_ctx 0 bc.(ind_indices) by exact (closed_wf_local (Σ := Σu) wfΣ0 hw).
    have e : mvp_key_indices k bc = subst_instance ui bc.(ind_indices).
    { rw /mvp_key_indices. apply closed_ctx_subst. now rw closedn_subst_instance_context. }
    rw e. split; [exact hass|].
    split; [now rw closedn_subst_instance_context|]. split; [exact hI'|]. split; [|reflexivity].
    exact (copy_univ_inst_wf _ hw). }
  have hbr2 : forall hw : wf_local Σ ([] ,,, mvp_key_indices k bc), (forall d, In d (mvp_key_indices k bc) -> d.(decl_body) = None) ->
    ~~ mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices) ->
    (forall d, In d bc.(ind_indices) -> d.(decl_body) = None) × closedn_ctx 0 (mvp_key_indices k bc) ×
    (forallb (fun d => wf_universes Σu d.(decl_type)) bc.(ind_indices)) × wf_local Σ (mvp_key_indices k bc) ×
    (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices) ->
     mvp_key_indices k bc = subst_instance ui bc.(ind_indices)).
  { intros hw hass hno. rw app_context_nil_l in hw.
    split; [|split; [exact (closed_wf_local (Σ := Σ) wfΣ0 hw)|split; [exact hI'|split; [exact hw|]]]].
    2:{ intros hyes. by rw hyes in hno. }
    intros d hd. destruct (In_nth_error _ _ hd) as [n hn].
    have hn' : nth_error (mvp_key_indices k bc) n =
      Some (subst_decl (List.rev k.2) (#|bc.(ind_indices)| - S n + 0) (map_decl_su (subst_instance ui) (subst_instance ui) d)).
    { rw /mvp_key_indices nth_error_subst_context /subst_instance /subst_instance_context /map_context nth_error_map hn /=.
      by rw length_map. }
    have h := hass _ (nth_error_In _ _ hn').
    move: h. by destruct d as [na [bd|] T sd]. }
  destruct (mvp_copy_ix_wb_inv _ _ _ _ _ _ hc) as [hold|[L [eL [_ [hlv hcj]]]]].
  2:{ (* run 32 (N4): the instantiated indices pass the lift-aware level test *)
    have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rw eL. exact id. }
    have hJ : forallb (fun d => wf_universes Σ d.(decl_type)) (mvp_key_indices k bc).
    { move: hlv. apply forallb_impl. intros d _ hd. exact (mvp_levels_wb_wf Σ L _ hL hd). }
    pose proof (mvp_ctx_check_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ)
      _ hcvs [] _ hcj localenv_nil hJ) as hw.
    destruct (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices)) eqn:hc0.
    - have hw0 := mvp_ctx_check_app_sound (lookup_global D) mvp_poly_inst Σu (fun _ => eq_refl) (mvp_poly_inst_sound Σu) (hup := hup)
        [] _ hc0 localenv_nil hI'.
      exact (hbr1 (hw0 gc) (mvp_ctx_check_app_assumptions _ _ _ _ hc0)).
    - exact (hbr2 hw (mvp_ctx_check_cv_assumptions _ _ _ _ _ hcj) isT). }
  clear hc. move: hold. rw /mvp_copy_ix_cvb /mvp_copy_ixb.
  destruct (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices)) eqn:hc; cbn [orb].
  - intros _.
    have hw := mvp_ctx_check_app_sound (lookup_global D) mvp_poly_inst Σu (fun _ => eq_refl) (mvp_poly_inst_sound Σu) (hup := hup)
      [] _ hc localenv_nil hI'.
    exact (hbr1 (hw gc) (mvp_ctx_check_app_assumptions _ _ _ _ hc)).
  - move=> hor. destruct (Bool.orb_true_elim _ _ hor) as [hor1|h3];
      [destruct (Bool.orb_true_elim _ _ hor1) as [h1|hcg]; [move/andP: h1 => [hcj hfree]|]|move/andP: h3 => [hcj hfree]].
    + have hJ : forallb (fun d => wf_universes Σ d.(decl_type)) (mvp_key_indices k bc).
      { move: hfree. apply forallb_impl. intros d _ hd. exact (mvp_ufreeb_wf Σ ue _ hue hd). }
      have hw := mvp_ctx_check_app_sound (lookup_global D) mvp_poly_inst Σ (fun _ => eq_refl) (mvp_poly_inst_sound Σ) (hup := hup)
        [] _ hcj localenv_nil hJ.
      exact (hbr2 (hw gc) (mvp_ctx_check_app_assumptions _ _ _ _ hcj) isT).
    + pose proof (mvp_ctx_check_cv_sound (lookup_global D) mvp_poly_inst Σu wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σu)
        _ hcvu [] _ hcg localenv_nil hI') as hw.
      exact (hbr1 hw (mvp_ctx_check_cv_assumptions _ _ _ _ _ hcg)).
    + have hJ : forallb (fun d => wf_universes Σ d.(decl_type)) (mvp_key_indices k bc).
      { move: hfree. apply forallb_impl. intros d _ hd. exact (mvp_ufreeb_wf Σ ue _ hue hd). }
      pose proof (mvp_ctx_check_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ)
        _ hcvs [] _ hcj localenv_nil hJ) as hw.
      exact (hbr2 hw (mvp_ctx_check_cv_assumptions _ _ _ _ _ hcj) isT).
Qed.

Lemma copy_ix_facts b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  (forall d, In d bc.(ind_indices) -> d.(decl_body) = None) × closedn_ctx 0 (mvp_key_indices k bc) ×
  (forallb (fun d => wf_universes Σu d.(decl_type)) bc.(ind_indices)) × wf_local Σ (mvp_key_indices k bc) ×
  (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices) ->
   mvp_key_indices k bc = subst_instance ui bc.(ind_indices)).
Proof.
  exact (copy_ix_facts_x cvx (hcvx _) (hcvx _) b0 bc).
Qed.

Lemma copy_indices_wf b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  (nested_binders_context (mvp_copy_indices k bc) = mvp_key_indices k bc) ×
  wf_local Σ (md.(ind_params) ,,, nested_binders_context (mvp_copy_indices k bc)).
Proof.
  intros hb hc. destruct (copy_ix_facts b0 bc hb hc) as (ha & hcl & _ & hwi & _).
  have e : nested_binders_context (mvp_copy_indices k bc) = mvp_key_indices k bc
    by exact (mvp_copy_indices_context k bc ha).
  split; [exact e|]. rw e.
  have h : wf_local Σ ([] ,,, md.(ind_params) ,,, lift_context #|md.(ind_params)| 0 (mvp_key_indices k bc)).
  { apply (weakening_wf_local (Σ := Σ) (wfΣ := wfΣ0)); [rw app_context_nil_l; exact hwi|rw app_context_nil_l; exact mvp_params_wf]. }
  rw app_context_nil_l closed_ctx_lift in h; [exact hcl|exact h].
Qed.

(** G5: an index instance checked in the container ([mvp_inst_check_sound],
    in [Σu]) read in the target, under the key universe instance and the
    key parameter substitution. *)
Lemma copy_lead_inst_ag (wfΣt : wf Σt.1) Ξ ts Δ :
  (forall d, In d Δ -> d.(decl_body) = None) ->
  ctx_inst (fun Γ t T => lift_typing typing Σu Γ (TermTyp t T)) (cmd.(ind_params) ,,, Ξ) ts Δ ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) (md.(ind_params) ,,, (subst_context (List.rev k.2) 0 Ξ@[ui] ++ Γc))
    (map (fun t => subst (List.rev k.2) #|Ξ| t@[ui]) ts)
    (mapi (fun i => map_decl (fun t => subst (List.rev k.2) (#|Ξ| + i) t@[ui])) Δ).
Proof.
  intros ha ci.
  have e : (fun t => subst (List.rev k.2) #|Ξ| t@[ui]) = (fun t => subst (List.rev k.2) (#|Ξ| + 0) t@[ui])
    by rw Nat.add_0_r.
  rw e.
  refine (ctx_inst_transport _ _ _ _ (fun n t => subst (List.rev k.2) (#|Ξ| + n) t@[ui]) _ _ ts Δ _ (tele_mapped_mapi _ _ ha) ci).
  - intros t0 T0 hj. refine (lift_TermTyp_map _ _ _ _ (fun t => subst (List.rev k.2) (#|Ξ| + 0) t@[ui]) _ _ _ _ hj).
    + intros a A ht. have hi := copy_univ_inst _ _ _ ht.
      rw subst_instance_app_ctx in hi. have h := copy_lead_term_ag wfΣt _ _ _ hi.
      rw subst_instance_length in h; rw Nat.add_0_r. exact h.
    + intros s. exists s@[ui]. reflexivity.
  - intros t0 n T0. rw !PCUICUnivSubst.subst_instance_subst /=.
    rw Nat.add_comm (Nat.add_comm _ (S n)) distr_subst_rec /= Nat.add_0_r. do 3 f_equal. lia.
Qed.

(** G5 / item 6: the facts the copy index restriction gives about a
    container body. *)
Lemma copy_indices_facts b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  closedn_ctx 0 (mvp_key_indices k bc) × (forallb (fun d => wf_universes Σu d.(decl_type)) bc.(ind_indices)) ×
  wf_local Σ (mvp_key_indices k bc).
Proof. intros hb hc. destruct (copy_ix_facts b0 bc hb hc) as (_ & hcl & hu & hwi & _). exact (hcl, (hu, hwi)). Qed.

(** Item 6: the index telescope an original occurrence of [k] is checked
    against is the copy's. *)
Lemma copy_occ_index_tele b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc -> mvp_occ_index_tele D k ui bc = List.rev (mvp_key_indices k bc).
Proof.
  intros hb hc. destruct (copy_ix_facts b0 bc hb hc) as (_ & _ & _ & _ & he). rw /mvp_occ_index_tele.
  destruct (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices)); [|reflexivity]. by rw he.
Qed.

Lemma copy_caps_wf0_ag : wf_local Σ Γc.
Proof.
  have h := copy_caps_wf_gen_ag Σ. rw -(app_context_nil_l Γc). apply h; [|exact localenv_nil].
  intros Γ B s ht hca hw.
  have h2 : Σ ⨾ [] ,,, [] ⊢ B : tSort s by exact ht.
  have hw' : wf_local Σ ([] ,,, Γ) by rw app_context_nil_l; exact hw.
  have h3 := weakening_typing (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ0) hw' h2.
  rw (lift_closed _ _ _ hca) /= !app_context_nil_l in h3. exact h3.
Qed.

(** G6b: the copy arity's binder context with captures:
    [params ,,, Γc ,,, I@[ui]]. *)
Lemma copy_arity_wf_g_ag b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  wf_local Σ (nested_binders_context (mvp_params md ++ caps ++ mvp_copy_indices k bc)).
Proof.
  intros hb hc.
  have e : nested_binders_context (mvp_params md ++ caps ++ mvp_copy_indices k bc) =
    (nested_binders_context (mvp_params md) ,,, Γc) ,,, nested_binders_context (mvp_copy_indices k bc).
  { by rw /Γc /nested_binders_context /app_context !map_app !List.rev_app_distr app_assoc. }
  rw e (fst (copy_indices_wf b0 bc hb hc)) mvp_params_context //.
  destruct (copy_indices_facts b0 bc hb hc) as (hcl & _ & hwi).
  have hwp : wf_local Σ (md.(ind_params) ,,, Γc).
  { apply (copy_caps_wf_gen_ag Σ); [|exact mvp_params_wf].
    intros Γ B s ht hca hw.
    have h2 : Σ ;;; [] ,,, [] |- B : tSort s by exact ht.
    have hw' : wf_local Σ ([] ,,, Γ) by rw app_context_nil_l; exact hw.
    have h3 := weakening_typing (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ0) hw' h2.
    rw (lift_closed _ _ _ hca) /= !app_context_nil_l in h3. exact h3. }
  have h : wf_local Σ ([] ,,, (md.(ind_params) ,,, Γc) ,,, lift_context #|md.(ind_params) ,,, Γc| 0 (mvp_key_indices k bc)).
  { apply (weakening_wf_local (Σ := Σ) (wfΣ := wfΣ0)); [rw app_context_nil_l; exact hwi|rw app_context_nil_l; exact hwp]. }
  rw app_context_nil_l closed_ctx_lift in h; [exact hcl|exact h].
Qed.

Lemma copy_caps_closed_ag : closedn_ctx 0 Γc.
Proof. exact (closed_wf_local (Σ := Σ) wfΣ0 copy_caps_wf0_ag). Qed.

Lemma copy_caps_rev : List.rev Γc = map nested_binder_decl caps.
Proof. by rw /Γc /nested_binders_context List.rev_involutive. Qed.

(** G5/G6b: the index telescope of a compiled copy, after the target
    parameters (any [mvp_params_at]), is the capture telescope followed by
    the container's index telescope under [ui]. *)
Lemma copy_target_tele_ag b0 bc n d : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  subst_telescope (List.rev (mvp_params_at n d)) 0
    (List.rev (subst_instance uabs (nested_binders_context (caps ++ mvp_copy_indices k bc)))) =
  map nested_binder_decl caps ++ List.rev (mvp_key_indices k bc).
Proof.
  intros hb hc. destruct (copy_indices_facts _ _ hb hc) as (hcl & _ & hwi).
  have e : nested_binders_context (caps ++ mvp_copy_indices k bc) = Γc ,,, mvp_key_indices k bc.
  { rw -(fst (copy_indices_wf _ _ hb hc)) /Γc /nested_binders_context /app_context map_app rev_app_distr. reflexivity. }
  rw e subst_instance_app_ctx.
  rw (abstract_typed_context_identity Σ _ mvp_wf_ext_wk hwi) (abstract_typed_context_identity Σ _ mvp_wf_ext_wk copy_caps_wf0_ag).
  rw /app_context rev_app_distr /subst_telescope mapi_app. f_equal.
  - rw -copy_caps_rev. exact (closed_tele_subst_k _ 0 _ copy_caps_closed_ag).
  - have h := closed_tele_subst_k (List.rev (mvp_params_at n d)) (#|List.rev Γc| + 0) (mvp_key_indices k bc).
    rw /subst_telescope in h. rw -{2}h; [exact hcl|].
    apply mapi_ext. intros i x. do 2 f_equal. lia.
Qed.

(** G6b: the captured variables instantiate the capture telescope. *)
Lemma copy_caps_all_ag (wfΣt : wf Σt.1) Ξ : wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  All2 (fun a nb => lift_typing typing Σt (md.(ind_params) ,,, (Ξ ++ Γc)) (TermTyp a nb.(nb_type))) (mvp_cap_args #|caps| #|Ξ|) caps.
Proof.
  intros hw.
  have h : All2 (fun a nb => lift_typing typing Σt (md.(ind_params) ,,, (Ξ ++ Γc)) (TermTyp a nb.(nb_type)))
    (map (fun j => tRel (#|Ξ| + j)) (seq 0 #|List.rev caps|)) (List.rev caps).
  { apply (All2_map_seq _ (fun j => tRel (#|Ξ| + j)) (List.rev caps) 0). intros j nb hj. cbn.
    have hnth : nth_error (md.(ind_params) ,,, (Ξ ++ Γc)) (#|Ξ| + j) = Some (nested_binder_decl nb).
    { rw /app_context -app_assoc nth_error_app_ge; [lia|]. replace (#|Ξ| + j - #|Ξ|) with j by lia.
      rw nth_error_app_lt.
      - rw copy_caps_len. apply nth_error_Some_length in hj. by rw List.length_rev in hj.
      - rw /Γc /nested_binders_context -map_rev nth_error_map hj. reflexivity. }
    have ht := type_Rel Σt _ _ _ hw hnth. cbn [decl_type nested_binder_decl vass] in ht.
    have hin : In nb caps by apply in_rev; exact (nth_error_In _ _ hj).
    rw (lift_closed _ _ _ (copy_cap_typed_ag nb hin).2.1) in ht. split; [exact ht|].
    exists nb.(nb_sort). split; [exact (mvp_closed_typed_target wfΣt _ _ _ (copy_cap_typed_ag nb hin).1 (copy_cap_typed_ag nb hin).2.1 hw)|].
    constructor. cbn. split; exact I. }
  have h' := All2_rev _ _ _ _ _ h. rw List.rev_involutive List.length_rev in h'. exact h'.
Qed.

Lemma copy_caps_closedb_ag nb : In nb caps -> closedn 0 nb.(nb_type).
Proof. intros hin. exact (copy_cap_typed_ag nb hin).2.1. Qed.

(** G5: index arguments checked by the leading-field restriction
    ([mvp_lead_instb], in [params ,,, Λ] after lowering [Ξ'] later fields)
    instantiate the copy's index telescope in the target, after
    [Ξ' ++ Λ] read under the key. *)
Lemma copy_index_inst_ag (wfΣt : wf Σt.1) (Λ Ξ' : context) idx b0 bc :
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_lead_instb_g lic (cmd.(ind_params) ,,, Λ) #|Ξ'| idx (mvp_index_tele #|Λ| bc) ->
  wf_local Σu (cmd.(ind_params) ,,, Λ) ->
  forallb (wf_universes Σu) idx ->
  wf_local Σt (md.(ind_params) ,,, (Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ) ++ Γc)) ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, (Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ) ++ Γc))
    (map (fun t => subst (List.rev k.2) (#|Λ| + #|Ξ'|) (subst_instance ui t)) idx)
    (List.rev (mvp_key_indices k bc)).
Proof.
  intros hb hc hl hwl hu hw.
  destruct (copy_ix_facts _ _ hb hc) as (ha0 & hcl & huI & _).
  have ha : forall d, In d (List.rev (lift_context #|Λ| 0 bc.(ind_indices))) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. rw lift_context_alt in hd. apply In_nth_error in hd as [i hi].
    rw nth_error_mapi in hi. destruct (nth_error bc.(ind_indices) i) as [e|] eqn:he; cbn in hi; [|discriminate].
    injection hi as <-. cbn. now rw (ha0 e (nth_error_In _ _ he)). }
  move: hl. rw /mvp_lead_instb_g /mvp_index_tele => /andP [hlow hck].
  have hlow' : forall t, In t idx -> lift0 #|Ξ'| (mvp_lower #|Ξ'| t) = t.
  { intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hlow t ht). }
  have hu' : forallb (wf_universes Σu) (map (mvp_lower #|Ξ'|) idx).
  { rw forallb_map. apply forallb_forall. intros t ht.
    have := proj1 (forallb_forall _ _) hu t ht. rw -{1}(hlow' t ht) wf_universes_lift //. }
  have huΔ : forallb (fun d => wf_universes Σu d.(decl_type)) (List.rev (lift_context #|Λ| 0 bc.(ind_indices))).
  { rw forallb_rev lift_context_alt. apply forallb_forall. intros d hd. apply In_nth_error in hd as [i hi].
    rw nth_error_mapi in hi. destruct (nth_error bc.(ind_indices) i) as [e|] eqn:he; cbn in hi; [|discriminate].
    injection hi as <-. rw [wf_universes _ _]wf_universes_lift. exact (proj1 (forallb_forall _ _) huI e (nth_error_In _ _ he)). }
  pose proof (hlic _ _ _ _ hck hwl hu' huΔ) as ci.
  have ci1 := copy_lead_inst_ag wfΣt Λ _ _ ha ci.
  have hw1 : wf_local Σt (md.(ind_params) ,,, (subst_context (List.rev k.2) 0 (subst_instance ui Λ) ++ Γc) ,,, Ξ')
    by move: hw; rw /app_context -(app_assoc Ξ').
  have ha1 : forall d, In d (mapi (fun i => map_decl (fun t => subst (List.rev k.2) (#|Λ| + i) t@[ui]))
      (List.rev (lift_context #|Λ| 0 bc.(ind_indices)))) -> d.(decl_body) = None.
  { intros d hd. apply In_nth_error in hd as [i hi]. rw nth_error_mapi in hi.
    destruct (nth_error (List.rev (lift_context #|Λ| 0 bc.(ind_indices))) i) as [e|] eqn:he; cbn in hi; [|discriminate].
    injection hi as <-. cbn. now rw (ha e (nth_error_In _ _ he)). }
  have ci2 := ctx_inst_weaken_ctx _ Ξ' _ _ wfΣt hw1 ha1 ci1.
  rw {1}/app_context -app_assoc.
  have e : map (lift0 #|Ξ'|) (map (fun t => subst (List.rev k.2) #|Λ| t@[ui]) (map (mvp_lower #|Ξ'|) idx)) =
    map (fun t => subst (List.rev k.2) (#|Λ| + #|Ξ'|) t@[ui]) idx.
  { rw !map_map. apply map_ext_in. intros t ht.
    rw commut_lift_subst_rec; [lia|]. rw -PCUICUnivSubst.subst_instance_lift (hlow' t ht). reflexivity. }
  rw e in ci2.
  rw -[map (fun t => _) idx]map_id.
  refine (ctx_inst_transport _ _ _ _ (fun _ t => t) (fun t T h => h) (fun _ _ _ => eq_refl) _ _ _ _ ci2).
  split; [rw !mapi_length (List.length_rev (mvp_key_indices k bc)) (List.length_rev (lift_context _ _ _))
    mvp_key_indices_length lift_context_length //|].
  intros i d d' hd hd'. rw !nth_error_mapi in hd.
  destruct (nth_error (List.rev bc.(ind_indices)) i) as [e0|] eqn:he; cycle 1.
  { exfalso. apply nth_error_None in he. apply nth_error_Some_length in hd'.
    rw List.length_rev in he. rw List.length_rev mvp_key_indices_length in hd'. lia. }
  rw (rev_lift_context_nth _ _ _ _ he) /= in hd. injection hd as <-.
  have hj := mvp_key_indices_nth k bc i e0 he.
  have hce := closedn_ctx_rev_nth _ _ _ hcl hj.
  rw hj in hd'. injection hd' as <-.
  have hb0 := ha0 e0 (proj2 (in_rev _ _) (nth_error_In _ _ he)).
  destruct e0 as [na bd T s']; cbn in hb0. subst bd. rw /test_decl /= in hce.
  split; [reflexivity|split; [reflexivity|]]. cbn.
  rw PCUICUnivSubst.subst_instance_lift (Nat.add_comm #|Λ| i) -commut_lift_subst_rec; [lia|].
  rw (lift_closed #|Λ|); [exact hce|]. rw lift_closed; [exact hce|reflexivity].
Qed.


(** G5 stage 2: the universes of the declaration types of a well-formed context. *)

(** G5 stage 2: index arguments of an original occurrence checked by
    [mvp_orig_instb] (in the source arities environment, in
    [params ,,, Γ0] after lowering the [Ξr] later fields) instantiate the
    container's index telescope under [ui] in the target, after
    [Ξr ++ Γ0] renamed. *)
(** Run 137: generic in the late oracle [cv] (sound on the source arities
    environment); [orig_index_inst] is the instance at [mvp_late_cve]. *)
Lemma orig_index_inst_cv (cv : context -> Sort.t -> term -> term -> bool) (hcv : mvp_cv_sound Σs cv) (wfΣt : wf Σt.1) (Γ0 Ξr : context) idx b0 bc :
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  forallb (mvp_lower_okb #|Ξr|) idx ->
  mvp_inst_check_cvi (mvp_ext_lookup D kn md) mvp_poly_inst cv (md.(ind_params) ,,, Γ0)
    (map (mvp_lower #|Ξr|) idx) (List.rev (mvp_key_indices k bc)) ->
  wf_local Σs (md.(ind_params) ,,, Γ0) ->
  forallb (wf_universes Σs) idx ->
  wf_local Σt (md.(ind_params) ,,, (Ξr ++ nested_map_context sw Γ0)) ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, (Ξr ++ nested_map_context sw Γ0)) (map rn idx) (List.rev (mvp_key_indices k bc)).
Proof.
  intros hb hc hlow hck hwl hu hw.
  destruct (copy_ix_facts _ _ hb hc) as (ha0 & hcl' & _ & hwi & _).
  have ha : forall d, In d (List.rev (mvp_key_indices k bc)) -> d.(decl_body) = None
    by exact (mvp_key_indices_assumptions k bc ha0).
  have hlow' : forall t, In t idx -> lift0 #|Ξr| (mvp_lower #|Ξr| t) = t.
  { intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hlow t ht). }
  have hu' : forallb (wf_universes Σs) (map (mvp_lower #|Ξr|) idx).
  { rw forallb_map. apply forallb_forall. intros t ht.
    have := proj1 (forallb_forall _ _) hu t ht. rw -{1}(hlow' t ht) wf_universes_lift //. }
  have hwis : wf_local Σs (mvp_key_indices k bc)
    by exact (weakening_env_wf_local Σ _ hwi Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)).
  have huΔ : forallb (fun d => wf_universes Σs d.(decl_type)) (List.rev (mvp_key_indices k bc))
    by rw forallb_rev; exact (wf_local_decl_universes Σs mvp_wf_source _ hwis).
  pose proof (mvp_inst_check_cvi_sound _ _ Σs mvp_wf_source (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) _
    hcv
    _ _ _ hck hwl hu' huΔ) as ci.
  have ci1 := rename_ctx_inst sw (fun Γ t T => lift_typing typing Σs Γ (TermTyp t T))
      (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) _ (nested_map_context sw (md.(ind_params) ,,, Γ0)) _ _
      (fun t T h => mvp_lift_typing_swap _ _ h) ci.
  have hfix : map_context rn (mvp_key_indices k bc) = mvp_key_indices k bc
    by exact (env_prop_wf_local fixed_env_prop Σ wfΣ0 _ hwi sw mvp_swap_fixes).
  rw mvp_params_app in ci1.
  change (nested_map_context sw (List.rev ?Γ)) with (map (map_decl rn) (List.rev Γ)) in ci1.
  rw map_rev in ci1. change (map (map_decl rn) (mvp_key_indices k bc)) with (map_context rn (mvp_key_indices k bc)) in ci1. rw hfix in ci1.
  have hw1 : wf_local Σt (md.(ind_params) ,,, nested_map_context sw Γ0 ,,, Ξr)
    by move: hw; rw /app_context app_assoc.
  have ci2 := ctx_inst_weaken_ctx _ Ξr _ _ wfΣt hw1 ha ci1.
  rw {1}/app_context -app_assoc.
  have e : map (lift0 #|Ξr|) (map rn (map (mvp_lower #|Ξr|) idx)) = map rn idx.
  { rw !map_map. apply map_ext_in. intros t ht. rw -nested_map_names_lift (hlow' t ht). reflexivity. }
  rw e in ci2.
  rw -[map rn idx]map_id.
  refine (ctx_inst_transport _ _ _ _ (fun _ t => t) (fun t T h => h) (fun _ _ _ => eq_refl) _ _ _ _ ci2).
  split; [rw !mapi_length //|].
  intros i d d' hd hd'. rw nth_error_mapi hd' in hd. cbn in hd. injection hd as <-.
  have hb0 := ha d' (nth_error_In _ _ hd').
  have hce := closedn_ctx_rev_nth _ _ _ hcl' hd'. rw /test_decl hb0 /= in hce.
  destruct d' as [na bd T s']; cbn in hb0 |- *. subst bd. split; [reflexivity|split; [reflexivity|]].
  rw lift_closed //.
Qed.
Definition orig_index_inst := orig_index_inst_cv _ mvp_late_cv_sound.

(** Run 61: the copies of the key sit at [base] in the generic block, at
    the sort and indices of the copy body (captures [caps]); their fixed
    fields are viewed through [vc], which keeps the target. *)
Context (base : nat) (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u o (vc v) = nested_field_target target u o v)
  (hcpb : forall b0 bc, nth_error cmd.(ind_bodies) b0 = Some bc ->
     ∑ bt, (nth_error mt.(ind_bodies) (#|md.(ind_bodies)| + (base + b0)) = Some bt) ×
       (bt.(ind_sort) = mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui]) ×
       (bt.(ind_indices) = nested_binders_context (caps ++ mvp_copy_indices k bc))).

(** Run 62 (decision F step 2): a reference to the copy of body [b0] of
    the key, at any depth [Ξ], with capture arguments [args] typed against
    the (closed) capture telescope and index arguments [idx] instantiating
    the key's index telescope, has the copy's sort.  A born field is such a
    reference to the copy of its born key (the section instantiated at the
    born key, its captures and its base). *)
Lemma copy_ref_typed_g_t_ag (Ξ : context) b0 bc args idx : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc -> wf_sort Σ bc.(ind_sort)@[ui] ->
  wf_local Σt (md.(ind_params) ,,, Ξ) ->
  All2 (fun a nb => Σt ;;; md.(ind_params) ,,, Ξ |- a : nb.(nb_type)) args caps ->
  ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) idx (List.rev (mvp_key_indices k bc)) ->
  Σt ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd target (#|md.(ind_bodies)| + (base + b0))) uabs
    (mvp_params_at #|md.(ind_params)| #|Ξ| ++ (args ++ idx)) : tSort (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui]).
Proof.
  intros hbc hc hs hw ha hix.
  destruct (hcpb _ _ hbc) as [bt [hbt [ebs ebi]]].
  rw -ebs. apply (mvp_type_iind Ξ _ _ _ hbt); [rw ebs; exact (copy_key_sort_wf_g_t_ag _ hs)|exact hw|].
  rw ebi (copy_target_tele_ag _ _ #|md.(ind_params)| #|Ξ| hbc hc).
  apply ctx_inst_closed_prefix; [exact copy_caps_closedb_ag| |exact ha|exact hix].
  intros s0 k0. apply closed_tele_subst_k. exact (fst (copy_indices_facts _ _ hbc hc)).
Qed.

(** G5 stage 2: the target field of a genuine original occurrence of [k] is
    typed at its source sort. *)
(** Run 124 (L2e): [orig_occ_typed_g_t_ag] without the syntactic sort equation;
    the occurrence is typed at the lifted sort of the copy body.  *)
Lemma orig_occ_typed_g_tb_ag_cv (cv : context -> Sort.t -> term -> term -> bool) (hcv : mvp_cv_sound Σs cv) (eb : base = mvp_base D kn target md k) (wfΣt : wf Σt.1) (A : context) g Ξ1 d Ξ2 ind bc Ξc Ξr :
  mvp_fix_inv g Ξ1 Ξc ->
  (forall j, In j (mvp_occ_captures D #|Ξ1| d.(decl_type)) -> j < #|Ξ1| /\
     exists e, nth_error Ξ1 (#|Ξ1| - S j) = Some e /\
       mvp_occurrence D kn target md g (#|Ξ1| - S j) e.(decl_type) = None /\ closedn 0 e.(decl_type)) ->
  map nb_type (mvp_cap_binders kn target A #|Ξ1| (mvp_occ_captures D #|Ξ1| d.(decl_type))) = map nb_type caps ->
  A = Ξ1 ++ d :: Ξ2 ->
  Σs ⨾ md.(ind_params) ,,, List.rev Ξ1 ⊢ d.(decl_type) : tSort d.(decl_sort) ->
  mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = Some (ind, k) ->
  nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc -> wf_sort Σ bc.(ind_sort)@[ui] ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_orig_inst_cvb cv D kn md (md.(ind_params) ,,, List.rev (firstn g A)) (#|Ξ1| - g) k d.(decl_type) ->
  #|Ξc| = #|Ξ1| -> Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A)) -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  Σt ⨾ md.(ind_params) ,,, Ξc ⊢ nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| d.(decl_type)) :
    tSort (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui]).
Proof.
  intros hfx hcap hceq eA hty ho hbc hwb hc hinst hl eΞ hw.
  have [hio hle] := mvp_occurrence_some _ _ _ _ _ _ _ ho.
  destruct (hcpb _ _ hbc) as [bt [hbt [ebs ebi]]].
  set (j := #|ind_bodies md| + (base + inductive_ind ind)) in hbt.
  have hlr : #|Ξr| = #|Ξ1| - g.
  { move: hl. rw eΞ length_app /nested_map_context /map_context length_map List.length_rev List.length_firstn eA length_app /=. lia. }
  have ef : firstn g A = firstn g Ξ1 by rw eA mvp_prefix_firstn.
  have hwΓ0 : wf_local Σs (md.(ind_params) ,,, List.rev (firstn g A)).
  { have hwl := typing_wf_local hty. rw ef. rw -{1}(firstn_skipn g Ξ1) List.rev_app_distr in hwl.
    rw /app_context -app_assoc in hwl. exact (wf_local_app_l _ (_ ++ _) _ hwl). }
  destruct d as [na bd ty sd]; cbn in hty, ho, hinst, hcap, hceq |- *.
  pose proof ho as ho0.
  destruct ty as [| | | | | | | | | | ind' u args| | | | | | | | literal_family literal_payload | ];
    try (exfalso; destruct (mvp_occurrence_inv _ _ _ _ _ _ _ _ _ ho) as (args' & e & _); discriminate).
  have [ei [eu em]] : ind' = ind /\ u = k.1.2 /\ ind.(inductive_mind) = k.1.1.
  { destruct (mvp_occurrence_inv _ _ _ _ _ _ _ _ _ ho) as (args' & e & em & _). injection e as e1 e2 e3. now subst. }
  subst ind' u.
  have hlk : lookup_global D (inductive_mind ind) = Some (InductiveDecl cmd).
  { rw em. exact (mvp_occurrence_lookup _ _ _ _ _ _ _ _ _ _ ho0 hcm). }
  have enp : mvp_ind_npars D ind args = cmd.(ind_npars) by rw /mvp_ind_npars hlk.
  move: hinst. rw /mvp_orig_inst_cvb hlk hbc (copy_occ_index_tele _ _ hbc hc) => /andP [hlow hck].
  set cs := mvp_occ_captures D #|Ξ1| (tInd ind k.1.2 args) in hcap, hceq.
  have hu : forallb (wf_universes Σs) (skipn cmd.(ind_npars) args).
  { have := proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source hty)).
    rw -{1}(firstn_skipn cmd.(ind_npars) args) /wf_universes /= forallb_app => h0.
    specialize (h0 _ _). move: (proj2 (andb_prop _ _ h0)) => h1. exact (proj2 (andb_prop _ _ h1)). }
  have e2 : map (nested_map_names (mvp_rename kn target)) args = map rn args.
  { have e := mvp_field_rename _ _ _ hty. cbn in e. injection e; auto. }
  have eft : nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| (tInd ind k.1.2 args)) =
    tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξc| ++
      (map tRel (List.rev cs) ++ map rn (skipn cmd.(ind_npars) args))).
  { rw /mvp_original_field ho0 /mvp_occ_indices enp map_skipn e2 -map_skipn.
    cbn. rw hl /j eb /mvp_originals length_map. reflexivity. }
  rw eft -ebs. apply (mvp_type_iind Ξc j _ _ hbt); [rw ebs; apply copy_key_sort_wf_g_t_ag; exact hwb|exact hw|].
  rw ebi.
  match goal with |- ctx_inst _ _ _ ?D =>
    replace D with (map nested_binder_decl caps ++ List.rev (mvp_key_indices k bc)) end;
    [|rw (copy_target_tele_ag _ _ #|md.(ind_params)| #|Ξc| hbc hc); reflexivity].
  apply ctx_inst_closed_prefix.
  - exact copy_caps_closedb_ag.
  - intros s0 k0. apply closed_tele_subst_k. exact (fst (copy_indices_facts _ _ hbc hc)).
  - (* the captured variables, at the types of the capture telescope *)
    refine (mvp_binders_types_All2 _ _ _ _ (fun a nb nb' e h => _) hceq _); [cbv beta in h |- *; rw -e; exact h|].
    rw /mvp_cap_binders. apply All2_map_mapi. intros p i hp. cbv beta.
    have hin : In i cs. { apply in_rev. exact (nth_error_In _ _ hp). }
    have hlt : i < #|Ξ1| := proj1 (hcap i hin).
    destruct (nth_error Ξ1 (#|Ξ1| - S i)) as [e|] eqn:he; cycle 1.
    { exfalso. destruct (hcap i hin) as (_ & e & he' & _). rw he in he'. discriminate. }
    have [hoe hcl] : mvp_occurrence D kn target md g (#|Ξ1| - S i) e.(decl_type) = None /\ closedn 0 e.(decl_type).
    { destruct (hcap i hin) as (_ & e' & he' & hoe & hcl). rw he in he'. injection he' as <-. now split. }
    have hA : nth_error A (#|Ξ1| - 1 - i) = Some e.
    { rw eA nth_error_app1; [lia|]. have -> : #|Ξ1| - 1 - i = #|Ξ1| - S i by lia. exact he. }
    rw hA. cbn [nb_type].
    have hf := hfx _ _ he hoe. have ei : #|Ξ1| - S (#|Ξ1| - S i) = i by lia. rw ei in hf.
    destruct (nth_error Ξc i) as [dd|] eqn:hdd; [|discriminate]. cbn in hf. injection hf as hf.
    have hr : nth_error (md.(ind_params) ,,, Ξc) i = Some dd by rw /app_context nth_error_app1 //; lia.
    have ht := type_Rel Σt _ i dd hw hr. rw hf in ht.
    have e1 : forall n, lift0 n (nested_map_names (mvp_rename kn target) e.(decl_type)) =
      nested_map_names (mvp_rename kn target) e.(decl_type).
    { intros n. rw -nested_map_names_lift lift_closed //. }
    rw e1 in ht. rw /mvp_lower subst_closedn; [exact hcl|]. rw e1. exact ht.
  - rw -hlr in hlow hck. rw eΞ in hw |- *.
    refine (ctx_inst_impl _ _ _ _ _ (orig_index_inst_cv cv hcv wfΣt _ Ξr _ _ bc hbc hc hlow hck hwΓ0 hu hw) (fun t T h => unlift_TermTyp h)).
Qed.
Definition orig_occ_typed_g_tb_ag := orig_occ_typed_g_tb_ag_cv _ mvp_late_cv_sound.

Lemma orig_occ_typed_g_t_ag_cv (cv : context -> Sort.t -> term -> term -> bool) (hcv : mvp_cv_sound Σs cv) (eb : base = mvp_base D kn target md k) (wfΣt : wf Σt.1) (A : context) g Ξ1 d Ξ2 ind bc Ξc Ξr :
  mvp_fix_inv g Ξ1 Ξc ->
  (forall j, In j (mvp_occ_captures D #|Ξ1| d.(decl_type)) -> j < #|Ξ1| /\
     exists e, nth_error Ξ1 (#|Ξ1| - S j) = Some e /\
       mvp_occurrence D kn target md g (#|Ξ1| - S j) e.(decl_type) = None /\ closedn 0 e.(decl_type)) ->
  map nb_type (mvp_cap_binders kn target A #|Ξ1| (mvp_occ_captures D #|Ξ1| d.(decl_type))) = map nb_type caps ->
  A = Ξ1 ++ d :: Ξ2 ->
  Σs ;;; md.(ind_params) ,,, List.rev Ξ1 |- d.(decl_type) : tSort d.(decl_sort) ->
  mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = Some (ind, k) ->
  nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc -> subst_instance k.1.2 bc.(ind_sort) = d.(decl_sort) ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_orig_inst_cvb cv D kn md (md.(ind_params) ,,, List.rev (firstn g A)) (#|Ξ1| - g) k d.(decl_type) ->
  #|Ξc| = #|Ξ1| -> Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A)) -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  Σt ;;; md.(ind_params) ,,, Ξc |- nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| d.(decl_type)) :
    tSort (mvp_cap_sort_t cso caps ui cmd d.(decl_sort)).
Proof.
  intros hfx hcap hceq eA hty ho hbc hs hc hinst hl eΞ hw. rw -hs.
  refine (orig_occ_typed_g_tb_ag_cv cv hcv eb wfΣt A g Ξ1 d Ξ2 ind bc Ξc Ξr hfx hcap hceq eA hty ho hbc _ hc hinst hl eΞ hw).
  rw hs. exact (mvp_wf_sort_source _ _ _ hty).
Qed.
Definition orig_occ_typed_g_t_ag := orig_occ_typed_g_t_ag_cv _ mvp_late_cv_sound.
Local Abbreviation cls q t := (mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t).

Lemma copy_classify_fixed q t : no_ind_occ C t -> cls q t = mk_fixed.
Proof.
  intros h. rw /mvp_classify.
  have hu : forall d t, no_ind_occ C t ->
    mvp_uniform_rec C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) d t = None.
  { intros d' [] ht; try reflexivity. cbn in ht |- *. destruct (inductive_mind _ == C) eqn:e; [|reflexivity].
    apply eqb_eq in e. rw e eqb_refl in ht. discriminate. }
  rw hu //. destruct t; try reflexivity. destruct (Sort.is_propositional _); [reflexivity|].
  cbn in h. move/andP: h => [_ h]. rw hu //.
Qed.

Lemma prod_dom_rel {Σ' : global_env_ext} {Γ na s1 s2 A B T} :
  Σ' ⨾ Γ ⊢ tProd na s1 s2 A B : T -> isSortRel s1 na.(binder_relevance).
Proof.
  intros h. remember (tProd na s1 s2 A B) as t eqn:et. induction h; try discriminate; [|eauto|eauto|eauto].
  injection et as -> -> -> -> ->.
  destruct l as [_ [s' [_ [[e r]]]]].
  cbn in e, r. subst s'. exact r.
Qed.

Lemma copy_classify_pi_shape q t na s1 s2 X b idx : cls q t = mk_pi na s1 s2 X b idx -> ∑ B, t = tProd na s1 s2 X B.
Proof.
  rw /mvp_classify. destruct mvp_uniform_rec as [[]|]; [discriminate|].
  destruct t as [| | | | |na' s1' s2' X' B| | | | | | | | | | | | | literal_family literal_payload | ]; try discriminate.
  destruct Sort.is_propositional; [discriminate|]. destruct mvp_uniform_rec as [[]|]; [|discriminate].
  intros [= <- <- <- <- _ _]. now exists B.
Qed.

Lemma copy_late_typed_ag (wfΣt : wf Σt.1) Ξc T s :
  mvp_late_termb_g lsc cmd #|Ξc| T s -> wf_universes Σu T -> wf_local Σu cmd.(ind_params) ->
  wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) ->
  Σt ⨾ md.(ind_params) ,,, (Ξc ++ Γc) ⊢ subst (List.rev k.2) #|Ξc| T@[ui] : tSort s@[ui].
Proof.
  intros hl8 hu0 hwp hw. rw /mvp_late_termb_g in hl8.
  destruct (andb_prop _ _ hl8) as [el' hc]. apply eqb_eq in el'.
  set (T' := mvp_lower #|Ξc| T) in el', hc.
  have hu : is_true (wf_universes Σu T') by rw -el' wf_universes_lift in hu0; exact hu0.
  have hs := hlsc _ _ _ _ hc hwp hu.
  have hi := copy_univ_inst _ _ _ hs. cbn [subst_instance subst_instance_constr] in hi.
  change (cmd.(ind_params)@[ui]) with (cmd.(ind_params)@[ui] ,,, []) in hi.
  have h2 := copy_lead_ag wfΣt [] _ _ hi. cbn in h2.
  have hw' : wf_local Σt (md.(ind_params) ,,, Γc ,,, Ξc) by move: hw; rw /app_context -(app_assoc Ξc).
  have h3 := weakening Σt (md.(ind_params) ,,, Γc) Ξc _ _ wfΣt hw' h2. cbn in h3.
  rw {1}/app_context -(app_assoc Ξc).
  rw -el' PCUICUnivSubst.subst_instance_lift.
  rw -(commut_lift_subst_rec T'@[ui] (List.rev k.2) #|Ξc| 0 0); [lia|]. exact (h3 _).
Qed.

(** Run 58 (option C): a late field checked in the parameters and the
    leading fields [Λ] of its constructor ([mvp_copy_late_term1b]), typed
    in the copy after the copies [subst_context (rev k.2) 0 Λ@[ui]] of the
    leading fields and the further fields [Ξ'']. *)
Lemma copy_late1_typed_ag (wfΣt : wf Σt.1) Ξ'' Λ T s :
  mvp_late_term1b_g lsc cmd Λ #|Ξ''| T s -> wf_universes Σu T -> wf_local Σu (cmd.(ind_params) ,,, Λ) ->
  wf_local Σt (md.(ind_params) ,,, ((Ξ'' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, ((Ξ'' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc) |-
    subst (List.rev k.2) (#|Ξ''| + #|Λ|) T@[ui] : tSort s@[ui].
Proof.
  intros hl8 hu0 hwp hw. rw /mvp_late_term1b_g in hl8.
  destruct (andb_prop _ _ hl8) as [el' hc]. apply eqb_eq in el'.
  set (T' := mvp_lower #|Ξ''| T) in el', hc.
  have hu : is_true (wf_universes Σu T') by rw -el' wf_universes_lift in hu0; exact hu0.
  have hs := hlsc _ _ _ _ hc hwp hu.
  have hi := copy_univ_inst _ _ _ hs. cbn [subst_instance subst_instance_constr] in hi.
  rw subst_instance_app_ctx in hi.
  have h2 := copy_lead_ag wfΣt (subst_instance ui Λ) _ _ hi. rw subst_instance_length in h2. cbn in h2.
  set (SΛ := subst_context (List.rev k.2) 0 (subst_instance ui Λ)) in hw, h2 |- *.
  have ec : md.(ind_params) ,,, ((Ξ'' ++ SΛ) ++ Γc) = md.(ind_params) ,,, (SΛ ++ Γc) ,,, Ξ'' by rw /app_context -!app_assoc.
  rw ec in hw. rw ec.
  have h3 := weakening Σt (md.(ind_params) ,,, (SΛ ++ Γc)) Ξ'' _ _ wfΣt hw h2. cbn in h3.
  rw -el' PCUICUnivSubst.subst_instance_lift (Nat.add_comm #|Ξ''| #|Λ|).
  rw -(commut_lift_subst_rec T'@[ui] (List.rev k.2) #|Ξ''| #|Λ| 0); [lia|]. exact (h3 _).
Qed.

(** G5: the body facts of an indexed container ([mvp_icontainer]). *)
Lemma copy_body_ishape_g bc : In bc cmd.(ind_bodies) ->
  Sort.is_propositional bc.(ind_sort) = false /\ forall c, In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args).
Proof.
  intros hb. move: (proj1 copy_icontainer_g). rw /mvp_icontainer => /andP [_ /forallb_forall /(_ bc hb)].
  move=> /andP [hp hc]. split; [by destruct Sort.is_propositional|].
  intros c hcI. exact (proj1 (forallb_forall _ _) hc c hcI).
Qed.

Lemma copy_body_sort_wf b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc -> wf_sort Σ bc.(ind_sort)@[ui].
Proof.
  intros hb. pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb) as ob.
  destruct (onArity ob) as [_ [s' [ht0 _]]].
  have ht := copy_univ_inst [] (ind_type bc) (tSort s') ht0.
  have hu : is_true (wf_universes Σ (ind_type bc)@[ui]) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σ) wfΣ0 ht))).
  rw (ind_arity_eq ob) !PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn in hu. destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu)) as [_ hu'].
  clear hu. rename hu' into hu.
  destruct (andb_prop _ _ (wf_universes_it_mkProd_or_LetIn_inv hu)) as [_ hu']. cbn in hu'.
  now apply/wf_sort_reflect.
Qed.

(** G5: wf of the leading-field context from a later field's context. *)
Lemma copy_lead_wf (A : context) (g : nat) Ξ1 T : A = Ξ1 ++ T -> g <= #|Ξ1| ->
  wf_local Σu (cmd.(ind_params) ,,, List.rev Ξ1) ->
  wf_local Σu (cmd.(ind_params) ,,, List.rev (firstn g A)).
Proof.
  intros eA hg hw.
  have e1 : firstn g A = firstn g Ξ1.
  { rw eA List.firstn_app. have -> : g - #|Ξ1| = 0 by lia. now rw List.firstn_O app_nil_r. }
  rw e1. rw -{1}(firstn_skipn g Ξ1) List.rev_app_distr in hw.
  rw /app_context -app_assoc in hw. exact (wf_local_app_l _ (_ ++ _) _ hw).
Qed.

(** G6b: the arguments of a copy occurrence after the parameters: the
    captured variables, then the index arguments. *)
Lemma copy_cap_index_inst_lift_ag (wfΣt : wf Σt.1) (Λ Ξ' : context) idx b0 bc q :
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_lead_instb_g lic (cmd.(ind_params) ,,, Λ) #|Ξ'| idx (mvp_index_tele #|Λ| bc) ->
  wf_local Σu (cmd.(ind_params) ,,, Λ) ->
  forallb (wf_universes Σu) idx ->
  wf_local Σt (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc)) ->
  q = #|Λ| + #|Ξ'| ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc))
    (mvp_cap_args #|caps| q ++ map (fun t => subst (List.rev k.2) q (subst_instance ui t)) idx)
    (map nested_binder_decl caps ++ List.rev (mvp_key_indices k bc)).
Proof.
  intros hb hc hl hwl hu hw ->.
  destruct (copy_indices_facts _ _ hb hc) as (hcl & _ & _).
  apply ctx_inst_closed_prefix.
  - exact copy_caps_closedb_ag.
  - intros s0 k0. apply closed_tele_subst_k. exact hcl.
  - have h := copy_caps_all_ag wfΣt (Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) hw.
    rw length_app subst_context_length subst_instance_length Nat.add_comm in h. exact h.
  - have hw' : wf_local Σt (md.(ind_params) ,,, (Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ) ++ Γc))
      by rw app_assoc.
    have ci := copy_index_inst_ag wfΣt Λ Ξ' idx b0 bc hb hc hl hwl hu hw'. rw app_assoc in ci.
    exact ci.
Qed.

Lemma copy_cap_index_inst_ag (wfΣt : wf Σt.1) (Λ Ξ' : context) idx b0 bc q :
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_lead_instb_g lic (cmd.(ind_params) ,,, Λ) #|Ξ'| idx (mvp_index_tele #|Λ| bc) ->
  wf_local Σu (cmd.(ind_params) ,,, Λ) ->
  forallb (wf_universes Σu) idx ->
  wf_local Σt (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc)) ->
  q = #|Λ| + #|Ξ'| ->
  ctx_inst (typing Σt)
    (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc))
    (mvp_cap_args #|caps| q ++ map (fun t => subst (List.rev k.2) q (subst_instance ui t)) idx)
    (map nested_binder_decl caps ++ List.rev (mvp_key_indices k bc)).
Proof.
  intros hb hc hl hwl hu hw hq.
  exact (ctx_inst_impl _ _ _ _ _ (copy_cap_index_inst_lift_ag wfΣt Λ Ξ' idx b0 bc q hb hc hl hwl hu hw hq) (fun t T h => unlift_TermTyp h)).
Qed.

(** Run 63: the copy-context invariant for the captured earlier fields,
    and the born-field hypothesis, packaged (for [lia]). *)
Definition copy_cinv4 (fb : nat -> term -> option nested_field_view) (P : nat -> Prop) (Ξ1 Ξc : context) : Prop :=
  forall j dj, nth_error Ξ1 j = Some dj -> P j -> no_ind_occ C dj.(decl_type) = true -> fb j dj.(decl_type) = None ->
        option_map decl_type (nth_error Ξc (#|Ξ1| - S j)) =
        Some (mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) j dj.(decl_type)@[ui])).

Definition copy_born_lead (A : context) (fb : nat -> term -> option nested_field_view) (g : nat) : Prop :=
  forall Ξ1 d Ξ2 v, A = Ξ1 ++ d :: Ξ2 -> fb #|Ξ1| d.(decl_type) = Some v -> g <= #|Ξ1|.

Definition copy_born_beta (A : context) (fb : nat -> term -> option nested_field_view) : Prop :=
  forall Ξ1 d Ξ2 t', A = Ξ1 ++ d :: Ξ2 -> mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' ->
  copy_nb fb Ξ1.

Definition copy_born_ok_t (A : context) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop) : Type :=
  forall Ξ1 d Ξ2 v Ξc, A = Ξ1 ++ d :: Ξ2 -> fb #|Ξ1| d.(decl_type) = Some v -> #|Ξc| = #|Ξ1| ->
     wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) -> copy_cinv4 fb P Ξ1 Ξc ->
     (Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- nested_field_target target uabs o v :
        tSort (mvp_copy_sort_sh_t cso target C cmd k kc #|Ξ1| (mvp_set_sort d.(decl_sort)@[ui] d))) ×
     (relevance_of_sort (mvp_copy_sort_sh_t cso target C cmd k kc #|Ξ1| (mvp_set_sort d.(decl_sort)@[ui] d)) =
      relevance_of_sort d.(decl_sort)).

(** Run 121 (T3, D120-3): the fields lemma over an abstract field-domain list
    [L] and guard [G].  [copy_fields_typed_gb_t_ag] below is the instance
    [L := mvp_beta_fdl target k 0 · []], [G := copy_nb fb]; a born-aware list
    (a dummy, non closed domain at the born positions) takes [G := fun _ => True],
    so that a β-field may follow a born field. *)
Lemma copy_params_wf : cmd.(ind_bodies) <> [] -> wf_local Σu cmd.(ind_params).
Proof.
  intros hne. eapply All_local_env_impl; [exact (onParams copy_onI)|]. intros Γ j hj.
  exact hj.
Qed.

Lemma copy_args_wf (A : context) (hne : cmd.(ind_bodies) <> [])
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort))) :
  forall Ξ1 T, A = Ξ1 ++ T -> wf_local Σu (cmd.(ind_params) ,,, List.rev Ξ1).
Proof.
  induction Ξ1 as [|d Ξ1 IH] using rev_ind; intros T eA; [exact (copy_params_wf hne)|].
  have eA' : A = Ξ1 ++ d :: T by rw eA -app_assoc.
  have hw := IH _ eA'. have hd := hT _ _ _ eA'.
  have hbd : d.(decl_body) = None by apply hbody; rw eA'; apply in_or_app; right; now left.
  rw List.rev_app_distr. destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|].
  apply localenv_cons_abs; [exact hw|]. eapply lift_typing_impl; [exact hd|].
  intros t T' ht. exact (copy_univ_typing _ _ _ hne ht).
Qed.

(** G6b: the capture telescope of a copy constructor. *)
Lemma copy_prepend_fields bs view :
  nested_constructor_fields target uabs o (nested_parameters_prepend bs view) =
  map nested_binder_decl bs ++ nested_constructor_fields target uabs o view.
Proof.
  induction bs as [|b bs IH]; cbn [nested_parameters_prepend nested_constructor_fields map app]; [reflexivity|].
  rw IH. reflexivity.
Qed.

Lemma copy_prepend_typed_ag (wfΣt : wf Σt.1) ri s Γ view :
  wf_local Σt Γ ->
  nested_constructor_typed Σt target uabs o ri s (Γ ,,, Γc) view ->
  nested_constructor_typed Σt target uabs o ri s Γ (nested_parameters_prepend caps view).
Proof.
  have gen : forall cs, (forall nb, In nb cs -> (Σ ;;; [] |- nb.(nb_type) : tSort nb.(nb_sort)) × (closedn 0 nb.(nb_type)) ×
      (relevance_of_sort nb.(nb_sort) = nb.(nb_name).(binder_relevance))) ->
    forall Γ0, wf_local Σt Γ0 ->
    nested_constructor_typed Σt target uabs o ri s (Γ0 ,,, nested_binders_context cs) view ->
    nested_constructor_typed Σt target uabs o ri s Γ0 (nested_parameters_prepend cs view).
  { induction cs as [|b bs IH]; intros hc Γ0 hw h; [exact h|].
    cbn [nested_parameters_prepend].
    destruct (hc b (or_introl eq_refl)) as [ht [hcl hr]].
    have hl : lift_typing typing Σt Γ0 (j_vass_s b.(nb_name) (nested_field_target target uabs o (nfv_constant b.(nb_type))) b.(nb_sort)).
    { split; [exact tt|]. exists b.(nb_sort). split; [exact (mvp_closed_typed_target wfΣt _ _ _ ht hcl hw)|].
      constructor. split; [reflexivity|exact hr]. }
    constructor; [exact hl|].
    apply IH; [intros nb hin; apply hc; now right|apply localenv_cons_abs; [exact hw|exact hl]|].
    move: h. rw /nested_binders_context /app_context /= -app_assoc. exact id. }
  intros hw h. exact (gen caps copy_cap_typed_ag Γ hw h).
Qed.

(** ** Run 125 (D124-1, L2b): the fields over an abstract fixed arm
    Section CopyF abstracts the target [fxt] and the sort [fxs] of a fixed
    field (not born, without occurrence of the container): the field list is
    [mvp_copy_field_gbft cso fxt], the sorts [csf] follow
    [mvp_copy_sort_sh_ft cso fxs], and the typing of a fixed field is the
    hypothesis [copy_fix_ok] (typed at its sort, relevance, the leading
    fields unchanged, and the new variable at the recorded domain).  The
    old lemmas [copy_fields_typed_gbl_t_ag] and [copy_ncc_typed_genlx_t_ag] are the
    instances [fxt := mvp_beta_or_b target mvp_ssw],
    [fxs := mvp_fix_sort_beta target], with [copy_fix_ok_beta_ag] (the old
    fixed-arm proof) discharging [copy_fix_ok]. *)
Section CopyF.
Context {fxt : term -> term} {fxs : term -> sort -> sort} {csf : nat -> context -> context}
  {hcf0 : forall q, csf q [] = []}
  {hcfS : forall q d T, csf q (d :: T) = mvp_set_sort (mvp_copy_sort_sh_ft cso fxs C cmd k kc q d) d :: csf (S q) T}.

Definition copy_cinv4f (fb : nat -> term -> option nested_field_view) (P : nat -> Prop) (Ξ1 Ξc : context) : Prop :=
  forall j dj, nth_error Ξ1 j = Some dj -> P j -> no_ind_occ C dj.(decl_type) = true -> fb j dj.(decl_type) = None ->
        option_map decl_type (nth_error Ξc (#|Ξ1| - S j)) =
        Some (fxt (subst (List.rev k.2) j dj.(decl_type)@[ui])).

Definition copy_born_ok_f (A : context) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (R : context -> context -> Type) : Type :=
  forall Ξ1 d Ξ2 v Ξc, A = Ξ1 ++ d :: Ξ2 -> fb #|Ξ1| d.(decl_type) = Some v -> #|Ξc| = #|Ξ1| ->
     wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) -> copy_cinv4f fb P Ξ1 Ξc -> R Ξ1 Ξc ->
     (Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- nested_field_target target uabs o v :
        tSort (mvp_copy_sort_sh_ft cso fxs C cmd k kc #|Ξ1| (mvp_set_sort d.(decl_sort)@[ui] d))) ×
     (relevance_of_sort (mvp_copy_sort_sh_ft cso fxs C cmd k kc #|Ξ1| (mvp_set_sort d.(decl_sort)@[ui] d)) =
      relevance_of_sort d.(decl_sort)).

(** A relation between the source prefix and the copy context, preserved by
    every field the chain pushes (run 125, L2d): instantiated with the exact
    copy context, it lets a born field be typed in the actual context. *)
Definition copy_ctx_step (fb : nat -> term -> option nested_field_view) (R : context -> context -> Type) : Type :=
  forall Ξ1 d Ξc, R Ξ1 Ξc -> R (Ξ1 ++ [d])
    (vass d.(decl_name) (mvp_copy_sort_sh_ft cso fxs C cmd k kc #|Ξ1| (mvp_set_sort d.(decl_sort)@[ui] d))
       (nested_field_target target uabs o (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k #|Ξ1| d.(decl_type))) :: Ξc).

(** The typing of a fixed field of instantiated type [X], sort [s] (source
    sort [s0]), at position [q] before the lead [g]. *)
Definition copy_fix_at (q g : nat) (Ξc : context) (na : aname) (X : term) (s s0 : sort) : Type :=
  ((q < g -> fxt X = X) × (q < g -> fxs X s = s)) ×
  (Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- fxt X : tSort (fxs X s)) ×
  (relevance_of_sort (fxs X s) = relevance_of_sort s0) ×
  (mvp_beta target X = None -> closedn 0 X ->
     Σt ;;; md.(ind_params) ,,, ((vass na (fxs X s) (fxt X) :: Ξc) ++ Γc) |- tRel 0 : X).

Definition copy_fix_ok (A : context) (g : nat) (L : context -> list term) (G : context -> Prop)
  (fb : nat -> term -> option nested_field_view) : Type :=
  forall Ξ1 d Ξ2 Ξc, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) = true -> fb #|Ξ1| d.(decl_type) = None ->
  #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) ->
  (#|Ξ1| <= g -> Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev Ξ1))) ->
  (g <= #|Ξ1| -> ∑ Ξ', Ξc = Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn g A)))) ->
  (G Ξ1 -> forall i A0, nth_error (L Ξ1) i = Some A0 -> closedn 0 A0 ->
     Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- tRel i : A0) ->
  copy_fix_at #|Ξ1| g Ξc d.(decl_name) (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d.(decl_sort)@[ui] d.(decl_sort).

Lemma copy_fields_typed_gbl_f_ag (wfΣt : wf Σt.1) (A : context) (g : nat) (res : nat -> list term) (ri : nat) (s : sort)
  (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hbg : copy_born_lead A fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', A = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' -> G Ξ1)
  (hne : cmd.(ind_bodies) <> [])
  (hcix : forall b cb, nth_error cmd.(ind_bodies) b = Some cb ->
     mvp_copy_ix_wb mvp_wx cvx ue D k cb)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hgl : g <= mvp_lead C A)
  (hfix : copy_fix_ok A g L G fb)
  (hrec : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) = false ->
     fb #|Ξ1| d.(decl_type) = None ->
     (∑ b idx cb, (cls #|Ξ1| d.(decl_type) = mk_rec b idx) × ((nth_error cmd.(ind_bodies) b = Some cb) ×
       ((cb.(ind_sort) = d.(decl_sort)) ×
        mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (#|Ξ1| - g) idx
          (mvp_index_tele (g) cb)))) +
     (∑ na s1 s2 X b idx cb, (cls #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b idx) × (nth_error cmd.(ind_bodies) b = Some cb) ×
       (cb.(ind_sort) = s2) × (Sort.sort_of_product s1 s2 = d.(decl_sort)) × mvp_copy_late_termb D cmd #|Ξ1| X s1 ×
       mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (S (#|Ξ1| - g)) idx
          (mvp_index_tele (g) cb)))
  (R : context -> context -> Type) (hRS : copy_ctx_step fb R)
  (hborn : copy_born_ok_f A fb P R)
  (hres : forall Ξ', #|Ξ'| = #|A| - g ->
     wf_local Σt (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc)) ->
     nested_constructor_typed Σt target uabs o ri s
       (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc))
       (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) ->
  (#|Ξ1| <= g -> Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev Ξ1))) ->
  (g <= #|Ξ1| -> ∑ Ξ', Ξc = Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ->
  (G Ξ1 -> forall i A0, nth_error (L Ξ1) i = Some A0 -> closedn 0 A0 ->
     Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- tRel i : A0) ->
  copy_cinv4f fb P Ξ1 Ξc -> R Ξ1 Ξc ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, (Ξc ++ Γc))
    (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) #|Ξ1|
       (csf #|Ξ1| (mvp_inst_sorts ui T)) res).
Proof.
  set (Λ := List.rev (firstn g A)).
  have hgA : g <= #|A| by have := mvp_lead_le C A; lia.
  have hlΛ : #|Λ| = g by rw /Λ List.length_rev List.firstn_length_le //.
  have hlSΛ : #|subst_context (List.rev k.2) 0 (subst_instance ui Λ)| = g
    by rw subst_context_length subst_instance_length hlΛ.
  induction T as [|d T IH]; intros Ξ1 Ξc eA hl hw hinv1 hinv2 hinv3 hinv4 hinv5; cbn [mvp_inst_sorts map]; rw ?hcf0 ?hcfS; cbn [mvp_fields].
  - rw app_nil_r in eA. subst A. destruct (hinv2 hgA) as [Ξ' ->].
    apply hres; [|exact hw]. rw length_app hlSΛ in hl. lia.
  - change (map _ T) with (mvp_inst_sorts ui T). cbn [mvp_set_sort decl_name decl_sort decl_type].
    set (σ0 := mvp_copy_sort_sh_ft _ _ _ _ _ _ _ _).
    have hinv5' : R (Ξ1 ++ [d]) (vass d.(decl_name) σ0
      (nested_field_target target uabs o (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k #|Ξ1| d.(decl_type))) :: Ξc)
      := hRS Ξ1 d Ξc hinv5.
    have hT' := hT Ξ1 d T eA.
    have hbd : d.(decl_body) = None. { apply hbody. rw eA. apply in_or_app. right. now left. }
    have hd' : A = (Ξ1 ++ [d]) ++ T by rw eA -app_assoc.
    have el : S #|Ξ1| = #|Ξ1 ++ [d]| by rw length_app /=; lia.
    have hnth : nth_error A #|Ξ1| = Some d by rw eA nth_error_app2 // Nat.sub_diag.
    have hlc : #|Ξc ++ Γc| = #|caps| + #|Ξ1| by rw length_app copy_caps_len hl; lia.
    pose proof hT' as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    have htyi := copy_inst_typing _ _ _ hne hty.
    rw subst_instance_app_ctx in htyi. cbn [subst_instance subst_instance_constr] in htyi.
    (* the invariants after the field, whatever its target [t] *)
    have hsnoc : forall σ t, #|Ξ1| < g -> σ = d.(decl_sort)@[ui] -> t = subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui] ->
      vass d.(decl_name) σ t :: Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (Ξ1 ++ [d]))).
    { intros σ t hq -> ->. rw (hinv1 ltac:(lia)) List.rev_app_distr /=. change (d :: List.rev Ξ1) with (List.rev Ξ1 ,, d).
      change (subst_instance ui (List.rev Ξ1 ,, d))
        with (subst_instance ui (List.rev Ξ1) ,, map_decl_su (subst_instance ui) (subst_instance ui) d).
      rw subst_context_snoc0 subst_instance_length List.length_rev. f_equal.
      destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|reflexivity]. }
    have hinv1' : forall σ t, (#|Ξ1| < g -> σ = d.(decl_sort)@[ui]) ->
      (#|Ξ1| < g -> t = subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) ->
      #|Ξ1 ++ [d]| <= g -> vass d.(decl_name) σ t :: Ξc =
        subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (Ξ1 ++ [d]))).
    { intros σ t hσ ht h. rw length_app /= in h. apply hsnoc; [lia|apply hσ; lia|apply ht; lia]. }
    have hinv2' : forall σ t, (#|Ξ1| < g -> σ = d.(decl_sort)@[ui]) ->
      (#|Ξ1| < g -> t = subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) ->
      g <= #|Ξ1 ++ [d]| -> ∑ Ξ', vass d.(decl_name) σ t :: Ξc =
        Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ).
    { intros σ t hσ ht h. rw length_app /= in h.
      destruct (le_lt_dec g #|Ξ1|) as [hg|hg].
      - destruct (hinv2 hg) as [Ξ' eΞ]. exists (vass d.(decl_name) σ t :: Ξ'). now rw eΞ.
      - exists []. rw app_nil_l /Λ. have eg : g = #|Ξ1 ++ [d]| by rw length_app /=; lia.
        rw eg hd' List.firstn_app Nat.sub_diag List.firstn_O app_nil_r List.firstn_all.
        apply hsnoc; [lia|apply hσ; lia|apply ht; lia]. }
    (* G7c-2a: a fixed field that is not a β-field enters the domains with its own type *)
    have hinv3' : forall (σ : sort) t, wf_local Σt (md.(ind_params) ,,, ((vass d.(decl_name) σ t :: Ξc) ++ Γc)) ->
        (G (Ξ1 ++ [d]) -> fb #|Ξ1| d.(decl_type) = None -> no_ind_occ C d.(decl_type) = true ->
        mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None ->
        closedn 0 (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) ->
        Σt ;;; md.(ind_params) ,,, ((vass d.(decl_name) σ t :: Ξc) ++ Γc) |- tRel 0 :
          subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) ->
      G (Ξ1 ++ [d]) ->
      forall i A0, nth_error (L (Ξ1 ++ [d])) i = Some A0 -> closedn 0 A0 ->
      Σt ;;; md.(ind_params) ,,, ((vass d.(decl_name) σ t :: Ξc) ++ Γc) |- tRel i : A0.
    { intros σ t hwn ht hnb i A0. destruct (hGL Ξ1 d hnb) as [hnb1 [e0 [eL he]]]. rw eL. destruct i as [|i]; cbn [nth_error].
      - intros [= <-] hcl0. destruct (he hcl0) as [hfN ee]. move: hcl0. rw ee /mvp_beta_fdom /mvp_fdom /mvp_beta_spec.
        destruct (no_ind_occ k.1.1 d.(decl_type)) eqn:hn; cbn [andb]; [|discriminate].
        destruct (mvp_beta target _) eqn:hb; [discriminate|].
        intros hcl. first [exact (ht hnb hfN hn hb hcl)|exact (ht hnb hfN hn eq_refl hcl)].
      - intros h hcl.
        have h0 := weakening (gcc := gcc) Σt (md.(ind_params) ,,, (Ξc ++ Γc)) [vass d.(decl_name) σ t] _ _ wfΣt hwn (hinv3 hnb1 i A0 h hcl).
        change (lift0 #|[vass d.(decl_name) σ t]| (tRel i)) with (tRel (S i)) in h0.
        rw (lift_closed _ _ _ hcl) in h0. exact h0. }
    (* run 63: the copy context records the generic fixed fields *)
    have hinv4' : forall (σ : sort) t, (no_ind_occ C d.(decl_type) = true -> P #|Ξ1| -> fb #|Ξ1| d.(decl_type) = None ->
        t = fxt (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui])) ->
      copy_cinv4f fb P (Ξ1 ++ [d]) (vass d.(decl_name) σ t :: Ξc).
    { intros σ t ht.
      exact (mvp_inv_snoc Ξ1 d Ξc (vass d.(decl_name) σ t)
        (fun j dj o => P j -> no_ind_occ C dj.(decl_type) = true -> fb j dj.(decl_type) = None ->
           option_map decl_type o = Some (fxt (subst (List.rev k.2) j dj.(decl_type)@[ui])))
        hinv4 (fun hp hn hf => f_equal Some (ht hn hp hf))). }
    destruct (fb #|Ξ1| d.(decl_type)) as [v|] eqn:hfbv.
    { (* run 63: a born field (after the lead) *)
      have hq : g <= #|Ξ1| := hbg Ξ1 d T v eA hfbv.
        have egb : mvp_copy_field_gbft cso fxt kc base vc fb C cmd k #|Ξ1| d.(decl_type) = v by rw /mvp_copy_field_gbft hfbv.
        rw egb in hinv5'. rw egb. clear egb.
        destruct (hborn Ξ1 d T v Ξc eA hfbv hl hw hinv4 hinv5) as [hty' hrelσ].
        have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ hrelσ hT' hty'.
        have hwn : wf_local Σt (md.(ind_params) ,,, ((vass d.(decl_name) σ0 (nested_field_target target uabs o v) :: Ξc) ++ Γc))
          by apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|exact hlt].
        econstructor.
        * exact hlt.
        * rw el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
          -- exact hd'.
          -- cbn. rw length_app /=. lia.
          -- exact hwn.
          -- exact (fun h => False_ind _ (mvp_snoc_gt Ξ1 d g hq h)).
          -- exact (fun _ => hinv2' _ _ (fun h => False_ind _ (mvp_lt_le_false _ _ h hq)) (fun h => False_ind _ (mvp_lt_le_false _ _ h hq))
               (mvp_snoc_ge Ξ1 d g hq)).
          -- apply hinv3'; [exact hwn|]. intros _ hfN. congruence.
          -- apply hinv4'. intros _ _ hn'. congruence.
          -- exact hinv5'. }
    have egb : mvp_copy_field_gbft cso fxt kc base vc fb C cmd k #|Ξ1| d.(decl_type) = mvp_copy_field_gft cso fxt kc base vc C cmd k #|Ξ1| d.(decl_type)
      by rw /mvp_copy_field_gbft hfbv.
    rw egb in hinv5'. rw egb. clear egb.
    destruct (no_ind_occ C d.(decl_type)) eqn:hno.
    + destruct (hfix Ξ1 d T Ξc eA hno hfbv hl hw hinv1 hinv2 hinv3) as [[hX' hσg] [hty' [hrelσ hrel0]]].
      set (X := subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) in *.
      set (FN := fxt X) in *.
      set (σN := fxs X d.(decl_sort)@[ui]) in *.
      have ef : mvp_copy_field_gft cso fxt kc base vc C cmd k #|Ξ1| d.(decl_type) =
        vc (mvp_view_of_term target (mvp_instance md) FN)
        by rw /mvp_copy_field_gft copy_classify_fixed.
      have eft : nested_field_target target uabs o
        (vc (mvp_view_of_term target (mvp_instance md) FN)) = FN.
      { change (abstract_ind_instance mt) with (mvp_instance md).
        rw hvc. apply mvp_view_of_term_target. }
      have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ hrelσ hT' hty'.
      have eσ : σ0 = σN
        by rw /σ0 /mvp_copy_sort_sh_ft; cbn [decl_type decl_sort]; rw copy_classify_fixed.
      rw eσ in hinv5' |- *. clear eσ σ0.
      have hwn : wf_local Σt (md.(ind_params) ,,, ((vass d.(decl_name) σN FN :: Ξc) ++ Γc))
        by apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|exact hlt].
      rw ef in hinv5'. rw ef. econstructor.
      * rw eft. exact hlt.
      * rw eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rw length_app /=. lia.
        -- exact hwn.
        -- apply hinv1'; [exact hσg|exact hX'].
        -- apply hinv2'; [exact hσg|exact hX'].
        -- apply hinv3'; [exact hwn|]. intros _ _ _ hb hclX. exact (hrel0 hb hclX).
        -- apply hinv4'. intros _ _ _. reflexivity.
        -- rw eft in hinv5'. exact hinv5'.
    + have hq : g <= #|Ξ1|.
      { destruct (Nat.leb_spec g #|Ξ1|) as [h|h]; [exact h|].
        have := mvp_lead_spec C A _ _ hnth ltac:(lia). now rw hno. }
      destruct (hinv2 hq) as [Ξ' eΞ].
      have hlΞ' : #|Ξ'| = #|Ξ1| - g by rw -hl eΞ length_app hlSΛ; lia.
      have h1 := copy_univ_typing _ _ _ hne hty.
      have hwp : wf_local Σu cmd.(ind_params) by exact (wf_local_app_l _ _ _ (typing_wf_local h1)).
      have hwΛ : wf_local Σu (cmd.(ind_params) ,,, Λ) by exact (copy_lead_wf A g Ξ1 (d :: T) eA hq (typing_wf_local h1)).
      have hu : is_true (wf_universes Σu d.(decl_type)) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 h1))).
      destruct (hrec Ξ1 d T eA hno hfbv) as [(b & idx & cb & hcl & hcb & hs & hli)|(na & s1 & s2 & X & b & idx & cb & hcl & hcb & hs2 & hsp & hlX & hli)];
        cycle 1.
      { (* a recursive field [forall x : X, C ... idx] *)
        destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ _ _ hcl) as [eB _].
        have ef : mvp_copy_field_gft cso fxt kc base vc C cmd k #|Ξ1| d.(decl_type) =
          nfv_product na s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui]) (subst (List.rev k.2) #|Ξ1| X@[ui])
            (nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (#|caps| + S #|Ξ1|))
              (mvp_cap_args #|caps| (S #|Ξ1|) ++ map (fun t => subst (List.rev k.2) (S #|Ξ1|) t@[ui]) idx) (base + b))
          by rw /mvp_copy_field_gft hcl.
        destruct (hcpb _ _ hcb) as [bt [hcb' [ebs ebi]]].
        set (j := #|ind_bodies md| + (base + b)) in hcb'.
        rw eB in hu. cbn in hu. destruct (andb_prop _ _ hu) as [hus1 hu1]; destruct (andb_prop _ _ hu1) as [hus2 hu2]; destruct (andb_prop _ _ hu2) as [huX huB].
        have huidx : forallb (wf_universes Σu) idx.
        { move: huB. rw /wf_universes /= forallb_app => /andP [_ /andP [_ h]]. exact h. }
        rw -hl in hlX.
        have hX := copy_late_typed_ag wfΣt Ξc X s1 (mvp_late_termb_g_of D lsc hlsc_of cmd _ X s1 hlX) huX hwp hw. rw hl in hX.
        have hr : isSortRel s1@[ui] na.(binder_relevance) by rw eB in htyi; exact (prod_dom_rel htyi).
        set (X' := subst (List.rev k.2) #|Ξ1| X@[ui]) in ef, hX |- *.
        have hlX' : lift_typing typing Σt (md.(ind_params) ,,, (Ξc ++ Γc)) (j_vass_s na X' s1@[ui]).
        { split; [exact tt|]. exists s1@[ui]. split; [exact hX|]. constructor. split; [reflexivity|exact hr]. }
        have hw' : wf_local Σt (md.(ind_params) ,,, ((vass na s1@[ui] X' :: Ξc) ++ Γc)) by apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|exact hlX'].
        have hlcS : #|(vass na s1@[ui] X' :: Ξc) ++ Γc| = #|caps| + S #|Ξ1| by cbn [length app]; rw hlc; lia.
        have hwf2 : wf_sort Σ s2@[ui] by rw -hs2; exact (copy_body_sort_wf _ _ hcb).
        set (idx' := map (fun t => subst (List.rev k.2) (S #|Ξ1|) t@[ui]) idx) in ef |- *.
        have hB : Σt ;;; md.(ind_params) ,,, ((vass na s1@[ui] X' :: Ξc) ++ Γc) |-
          tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (#|caps| + S #|Ξ1|) ++ (mvp_cap_args #|caps| (S #|Ξ1|) ++ idx')) :
          tSort (mvp_cap_sort_t cso caps ui cmd s2@[ui]).
        { rw -hs2 -hlcS. rw -ebs. apply (mvp_type_iind _ j _ _ hcb'); [rw ebs; apply copy_key_sort_wf_g_t_ag; rw hs2; exact hwf2|exact hw'|].
          rw ebi.
          match goal with |- ctx_inst _ _ _ ?D => replace D with (map nested_binder_decl caps ++ List.rev (mvp_key_indices k cb)) end;
            [|rw -(copy_target_tele_ag _ _ #|md.(ind_params)| #|(vass na s1@[ui] X' :: Ξc) ++ Γc| hcb (hcix _ _ hcb)); reflexivity].
          move: hw'. rw eΞ => hw'.
          refine (copy_cap_index_inst_ag wfΣt Λ (vass na s1@[ui] X' :: Ξ') idx b cb (S #|Ξ1|) hcb (hcix _ _ hcb) _ hwΛ huidx hw' _).
          - cbn [length]. rw hlΞ' hlΛ. exact hli.
          - cbn [length]. lia. }
        have hty' : Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |-
          tProd na s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui]) X' (tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (#|caps| + S #|Ξ1|) ++ (mvp_cap_args #|caps| (S #|Ξ1|) ++ idx'))) :
          tSort (Sort.sort_of_product s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui])).
        { apply type_Prod; [exact hlX'|exact hB]. }
        have eft : nested_field_target target uabs o (nfv_product na s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui]) X'
          (nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (#|caps| + S #|Ξ1|)) (mvp_cap_args #|caps| (S #|Ξ1|) ++ idx') (base + b))) =
          tProd na s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui]) X' (tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (#|caps| + S #|Ξ1|) ++ (mvp_cap_args #|caps| (S #|Ξ1|) ++ idx'))).
        { cbn [nested_field_target]. rw /j /mvp_originals length_map. reflexivity. }
        have er : relevance_of_sort (Sort.sort_of_product s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui])) =
          relevance_of_sort d.(decl_sort) by rw -hsp !relevance_sort_of_product copy_key_sort_rel_t.
        have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ er hT' hty'.
        have eσ : σ0 = Sort.sort_of_product s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui]).
        { rw /σ0 /mvp_copy_sort_sh_ft; cbn [decl_type decl_sort]; rw hcl.
          destruct (mvp_cap_sorts_okb_t cso _ _ _) eqn:eo; [|reflexivity].
          rw (mvp_cap_sort_t_id cso _ _ _ _ eo) -hsp. apply PCUICUnivSubst.product_subst_instance. }
        rw eσ in hinv5' |- *. clear eσ σ0.
        rw ef in hinv5'. rw ef. econstructor.
        * rw eft. exact hlt.
        * rw eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
          -- exact hd'.
          -- cbn. rw length_app /=. lia.
          -- apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|rw -el; exact hlt].
          -- apply hinv1'; lia.
          -- apply hinv2'; lia.
          -- apply hinv3'; [apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|rw -el; exact hlt]|].
             intros _ _ hn'. congruence.
          -- apply hinv4'. intros hn'. congruence.
          -- rw eft el in hinv5'. exact hinv5'. }
      destruct (mvp_classify_rec _ _ _ _ _ _ _ _ hcl) as [eT _].
      set (idx' := map (fun t => subst (List.rev k.2) #|Ξ1| t@[ui]) idx).
      have ef : mvp_copy_field_gft cso fxt kc base vc C cmd k #|Ξ1| d.(decl_type) =
        nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (#|caps| + #|Ξ1|)) (mvp_cap_args #|caps| #|Ξ1| ++ idx') (base + b)
        by rw /mvp_copy_field_gft hcl.
      destruct (hcpb _ _ hcb) as [bt [hcb' [ebs ebi]]].
      set (j := #|ind_bodies md| + (base + b)) in hcb'.
      have huidx : forallb (wf_universes Σu) idx.
      { move: hu. rw eT /wf_universes /= forallb_app => /andP [_ /andP [_ h]]. exact h. }
      have hwf : wf_sort Σ d.(decl_sort)@[ui].
      { apply (mvp_wf_sort_source (cmd.(ind_params)@[ui] ,,, subst_instance ui (List.rev Ξ1)) d.(decl_type)@[ui]).
        exact (weakening_env_typing Σ _ _ _ htyi Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
      have hty' : Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |-
        tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (#|caps| + #|Ξ1|) ++ (mvp_cap_args #|caps| #|Ξ1| ++ idx')) :
        tSort (mvp_cap_sort_t cso caps ui cmd d.(decl_sort)@[ui]).
      { rw -hs -hlc. rw -ebs. apply (mvp_type_iind (Ξc ++ Γc) j _ _ hcb'); [rw ebs; apply copy_key_sort_wf_g_t_ag; rw hs; exact hwf|exact hw|].
        rw ebi.
        match goal with |- ctx_inst _ _ _ ?D => replace D with (map nested_binder_decl caps ++ List.rev (mvp_key_indices k cb)) end;
          [|rw -(copy_target_tele_ag _ _ #|md.(ind_params)| #|Ξc ++ Γc| hcb (hcix _ _ hcb)); reflexivity].
        move: hw. rw eΞ => hw'.
        refine (copy_cap_index_inst_ag wfΣt Λ Ξ' idx b cb #|Ξ1| hcb (hcix _ _ hcb) _ hwΛ huidx hw' _).
        - rw hlΞ' hlΛ. exact hli.
        - lia. }
      have eft : nested_field_target target uabs o (nfv_container (mkInd C b) k.1.2 k.2
        (mvp_params_at (mvp_npars md) (#|caps| + #|Ξ1|)) (mvp_cap_args #|caps| #|Ξ1| ++ idx') (base + b)) =
        tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (#|caps| + #|Ξ1|) ++ (mvp_cap_args #|caps| #|Ξ1| ++ idx')).
      { cbn [nested_field_target]. rw /j /mvp_originals length_map. reflexivity. }
      have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ (copy_key_sort_rel_t d.(decl_sort)) hT' hty'.
      have eσ : σ0 = mvp_cap_sort_t cso caps ui cmd d.(decl_sort)@[ui]
        by rw /σ0 /mvp_copy_sort_sh_ft; cbn [decl_type decl_sort]; rw hcl.
      rw eσ in hinv5' |- *. clear eσ σ0.
      rw ef in hinv5'. rw ef. econstructor.
      * rw eft. exact hlt.
      * rw eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rw length_app /=. lia.
        -- apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|exact hlt].
        -- apply hinv1'; lia.
        -- apply hinv2'; lia.
        -- apply hinv3'; [apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|exact hlt]|].
           intros _ _ hn'. congruence.
        -- apply hinv4'. intros hn'. congruence.
        -- rw eft in hinv5'. exact hinv5'.
Qed.

Theorem copy_ncc_typed_genlx_f_ag (wfΣt : wf Σt.1)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_order_gb lsc ue D target C k cmd = true)
  (hlead : mvp_copy_lead_gb lic C cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb_l lsc target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (g : nat) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hglead : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hrf : forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> no_ind_occ C d.(decl_type) = false ->
     fb q d.(decl_type) = None -> cls q d.(decl_type) <> mk_fixed)
  (hbg : copy_born_lead (List.rev c.(cstr_args)) fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' -> G Ξ1)
  (hfix : copy_fix_ok (List.rev c.(cstr_args)) g L G fb)
  (R : context -> context -> Type) (hRS : copy_ctx_step fb R) (hR0 : R [] [])
  (hborn : copy_born_ok_f (List.rev c.(cstr_args)) fb P R) :
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) 0
       (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q))).
Proof.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hne : cmd.(ind_bodies) <> [] by intros e; rw e nth_error_nil in hb; discriminate.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb)))
    as [cu [_ oc]].
  have hcargs := on_cargs oc.
  have hbody : forall d, In d (List.rev c.(cstr_args)) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. have := proj1 (forallb_forall _ _) (hassum bc c hbI hcI) d hd.
    destruct d as [na [bd|] ty sd]; cbn; [discriminate|reflexivity]. }
  have hcixb := mvp_copy_indices_wb_spec _ _ ue D k cmd hcix.
  destruct (mvp_copy_lead_gb_spec _ C cmd hlead bc c hbI hcI) as [hlf hlr].
  (* G6: the lead stops at the first β-field *)
  (* Run 30 (S2): the lead also stops at the first S2 field (a lifted
     reference to the block, whose copy field is the body of the lift);
     when the container has indices no constructor has an S2 field and
     the lead is the β-lead *)
  have [hs2g hs2f] := mvp_s2_key_okb_l_spec lsc target mvp_ssw k cmd hs2k bc c hbI hcI.
  set (gs := mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) in *.
  have [hlf0 hlr0] : (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn gs (List.rev c.(cstr_args)))) gs #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn gs (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - gs) c.(cstr_indices) (mvp_index_tele gs bc).
  { destruct (mvp_cmd_index_freeb cmd) eqn:hfr.
    - have hind : forall cb, In cb cmd.(ind_bodies) -> cb.(ind_indices) = [].
      { intros cb hcb. move: hfr => /forallb_forall /(_ cb hcb) /andP [h _]. by destruct (ind_indices cb). }
      have hfree : mvp_index_free cmd.
      { apply mvp_index_free_of. apply forallb_forall => cb hcb. by rw (hind cb hcb). }
      have hci : c.(cstr_indices) = [].
      { move: hfr => /forallb_forall /(_ bc hbI) /andP [_ /forallb_forall /(_ c hcI)]. by destruct (cstr_indices c). }
      split; [intros; apply mvp_lead_fieldb_g_free; [intros; apply (mvp_lic_le_nil D lic hlic_of)|exact hfree|exact hind]|].
      rw hci /mvp_index_tele (hind bc hbI). apply mvp_lead_instb_g_nil. intros; apply (mvp_lic_le_nil D lic hlic_of).
    - have eg0 : gs = mvp_blead target k 0 (List.rev c.(cstr_args)) by destruct hs2g as [h|h]; [discriminate|exact h].
      set (gb := mvp_blead target k 0 (List.rev c.(cstr_args))) in eg0.
      rw eg0. clear eg0.
      have hbfree : mvp_beta_idx_okb D target (Some []) k cmd \/ mvp_blead_gb lic target k cmd.
      { destruct hbfree0 as [h|h]; [|right; exact h].
        move: h => /mvp_beta_idx_okb_y_inv [h|[_ [_ h]]]; [left; exact h|right].
        exact (mvp_blead_gb_mono (mvp_lead_cvic (mvp_copy_cvy D) D) lic hlic_of target k cmd h). }
      move: hbfree => [hbfree|hbly]; last first.
      { (* run 53: the β-lead checks with the δβ oracle [mvp_copy_cvy];
           run 118, 119: or with the lead check [lic] *)
        have hbl' : mvp_lead_ctorb_at_g lic C cmd gb bc c.
        { by move: hbly => /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI). }
        have [h1 h2] := mvp_lead_ctorb_at_g_spec _ C cmd gb bc c hbl'. split; [exact h1|exact h2]. }
      move: hbfree. rw /mvp_beta_idx_okb hfr /=. move/orP => [hbfree|hbl].
      + have hnb := proj1 (mvp_ctors_allb_spec cmd _) hbfree bc c hbI hcI.
        have eg : gb = mvp_lead C (List.rev c.(cstr_args)) := mvp_blead_no_beta target k 0 _ hnb.
        rw eg. split; [exact hlf|exact hlr].
      + (* G7c-2b: the lead checks were asked at the β-lead *)
        have hbl' : mvp_lead_ctorb_at_g lic C cmd gb bc c.
        { move/orP: hbl => [hbl|/andP [_ hbl]];
            move: hbl => /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI) hbl.
          - exact (mvp_lead_ctorb_at_g_mono _ _ hlic_of C cmd gb bc c (mvp_lead_ctorb_at_cv_of_app (mvp_copy_cvy D) D C cmd gb bc c (mvp_lead_ctorb_at_app D C cmd gb bc c hbl))).
          - (* gate gap (c-idx): the lead checks with the conversion oracle *)
            exact (mvp_lead_ctorb_at_g_mono _ _ (fun Γ0 ts0 Δ0 h0 => hlic_of Γ0 ts0 Δ0 (mvp_lead_cvic_mono _ _ (mvp_copy_cvy_of D) D Γ0 ts0 Δ0 h0)) C cmd gb bc c hbl). }
        have [h1 h2] := mvp_lead_ctorb_at_g_spec _ C cmd gb bc c hbl'. split; [exact h1|exact h2]. }
  have [hlf' hlr'] : (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc).
  { destruct (Nat.lt_ge_cases g gs) as [hlt|hge]; [exact (hglead hlt)|].
    have -> : g = gs by lia. split; [exact hlf0|exact hlr0]. }
  have hT : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)).
  { intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rw e.
    apply in_or_app. right. now left. }
  rw mvp_params_context.
  apply (copy_prepend_typed_ag wfΣt); [exact mvp_params_wf_target|]. rw mvp_inst_sorts_rev.
  change (md.(ind_params) ,,, Γc) with (md.(ind_params) ,,, ([] ++ Γc)).
  refine (copy_fields_typed_gbl_f_ag wfΣt (List.rev c.(cstr_args)) g _ _ (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui])
    fb P L G hLlen hGL hbg hGb hne hcixb _ hT _ hfix _ R hRS hborn _
    (List.rev c.(cstr_args)) [] [] eq_refl eq_refl _ _ _ _ _ hR0).
  - exact hbody.
  - exact (Nat.le_trans _ _ _ hgs (mvp_slead_lead target mvp_ssw k 0 _)).
  - intros Ξ1 d Ξ2 eA hd hfb.
    have hn : nth_error (List.rev c.(cstr_args)) #|Ξ1| = Some d by rw eA nth_error_app2 // Nat.sub_diag.
    have hlfd := hlf' Ξ1 d Ξ2 eA.
    destruct (cls #|Ξ1| d.(decl_type)) as [b idx|na s1 s2 X b idx| ] eqn:hcl.
    + left. destruct (nth_error cmd.(ind_bodies) b) as [cb|] eqn:hcb.
      * exists b, idx, cb. split; [reflexivity|split; [exact hcb|split]].
        -- destruct (proj1 (mvp_rec_sorts_okb_spec C cmd 0 _) (proj1 (mvp_ctors_allb_spec cmd _) hrs bc c hbI hcI) _ d b idx hn hcl)
             as [cb' [e1 e2]]. congruence.
        -- exact (mvp_lead_fieldb_g_rec _ C cmd _ _ _ _ _ _ _ hlfd hcl hcb).
      * exfalso.
        destruct (proj1 (mvp_rec_sorts_okb_spec C cmd 0 _) (proj1 (mvp_ctors_allb_spec cmd _) hrs bc c hbI hcI) _ d b idx hn hcl)
          as [cb' [e1 e2]]. congruence.
    + right. have hpi := mvp_order_gb_pi lsc ue D target C k cmd hro bc c hbI hcI Ξ1 d Ξ2 na s1 s2 X b idx eA hcl.
      destruct (nth_error cmd.(ind_bodies) b) as [cb|] eqn:hcb.
      * destruct hpi as [hlX hex].
        have [e1 e2] : cb.(ind_sort) = s2 /\ Sort.sort_of_product s1 s2 = d.(decl_sort).
        { destruct hex as (cb' & hcb' & e1 & e2). injection hcb' as ->. now split. }
        exists na, s1, s2, X, b, idx, cb.
        exact (eq_refl, (hcb, (e1, (e2, (hlX, mvp_lead_fieldb_g_pi _ C cmd _ _ _ _ _ _ _ _ _ _ _ hlfd hcl hcb))))).
      * exfalso. destruct hpi as [_ hex]. destruct hex as (cb' & hcb' & _). congruence.
    + exfalso. exact (hrf _ d hn hd hfb hcl).
  - intros Ξ' hl hw. constructor.
    set (A := List.rev c.(cstr_args)) in *. set (Λ := List.rev (firstn g A)) in *.
    have hgA : g <= #|A| := Nat.le_trans _ _ _ hgs (mvp_slead_le target mvp_ssw k 0 A).
    have hlΛ : #|Λ| = g by rw /Λ List.length_rev List.firstn_length_le //.
    destruct (hcpb _ _ hb) as [bt [hc [ebs ebi]]].
    have e1 : #|caps| + #|A| = #|(Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc|
      by rw !length_app subst_context_length subst_instance_length hlΛ copy_caps_len; lia.
    rw e1 -ebs. apply (mvp_type_iind _ _ _ _ hc); [rw ebs; exact (copy_key_sort_wf_g_t_ag _ (copy_body_sort_wf _ _ hb))|exact hw|].
    rw ebi.
    match goal with |- ctx_inst _ _ _ ?D => replace D with (map nested_binder_decl caps ++ List.rev (mvp_key_indices k bc)) end;
      [|symmetry; exact (copy_target_tele_ag _ _ _ _ hb (hcixb _ _ hb))].
    rw /mvp_copy_cindices.
    have hwA := copy_args_wf A hne hbody hT A [] (eq_sym (app_nil_r A)).
    have hwΛ := copy_lead_wf A _ A [] (eq_sym (app_nil_r A)) hgA hwA.
    have hu : forallb (wf_universes Σu) c.(cstr_indices).
    { refine (ctx_inst_forallb _ _ _ _ _ _ (on_cindices oc)). intros t T ht.
      exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 (copy_univ_typing _ _ _ hne (unlift_TermTyp ht))))). }
    refine (copy_cap_index_inst_ag wfΣt Λ Ξ' _ b0 bc #|A| hb (hcixb _ _ hb) _ hwΛ hu hw _).
    + rw hl hlΛ. exact hlr'.
    + rw hl hlΛ. lia.
  - exact (copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target).
  - intros _. reflexivity.
  - intros h. exists []. cbn in h. have -> : g = 0 by lia.
    reflexivity.
  - intros _ i A0 h. exfalso. have hl0 := hLlen []. destruct (L []) as [|x0 l0]; [by destruct i|discriminate hl0].
  - intros j0 dj h. by rw nth_error_nil in h.
Qed.

End CopyF.

Lemma copy_fix_ok_beta_ag {xo : list term -> term -> term -> bool} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1) (A : context) (g g1 : nat) (hg1 : g1 <= g)
  (fb : nat -> term -> option nested_field_view) (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGb : forall (Ξ1 : context) d Ξ2 t', A = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' -> G Ξ1)
  (hne : cmd.(ind_bodies) <> [])
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hgl : g <= mvp_lead C A)
  (hgb : forall i d, nth_error A i = Some d -> i < g -> mvp_beta target (subst (List.rev k.2) i d.(decl_type)@[ui]) = None)
  (hgs : forall i d, nth_error A i = Some d -> i < g ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) i d.(decl_type)@[ui]) = false)
  (hs2rel : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true ->
     mvp_s2_relb (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d = true)
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None ->
     g < #|Ξ1| -> mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 A)) g1 #|Ξ1| d)
  (hbeta : forall Ξ1 d Ξ2 t', A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' ->
     mvp_beta_okb (mvp_beta_aok (Some []))
       (mvp_beta_xokx xo ue D (L Ξ1 ++ mvp_cap_doms caps) (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))
       (L Ξ1 ++ mvp_cap_doms caps)
       (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true /\
     (negb (isSome (mvp_beta_src target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))) &&
      mvp_beta_redb ue D target md (#|caps| + #|Ξ1|) t' d.(decl_sort)@[ui] ||
      mvp_beta_alt_mt ue D target md mtb caps k cmd #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d.(decl_sort)@[ui]) = true) :
  copy_fix_ok (fxt := mvp_beta_or_b target mvp_ssw) (fxs := mvp_fix_sort_beta target) A g L G fb.
Proof.
  rw /copy_fix_ok. set (Λ := List.rev (firstn g A)).
  intros Ξ1 d T Ξc eA hno hfbv hl hw hinv1 hinv2 hinv3.
  have hgA : g <= #|A| by have := mvp_lead_le C A; lia.
  have hT' := hT Ξ1 d T eA.
  have hnth : nth_error A #|Ξ1| = Some d by rw eA nth_error_app2 // Nat.sub_diag.
  have hlc : #|Ξc ++ Γc| = #|caps| + #|Ξ1| by rw length_app copy_caps_len hl; lia.
  pose proof hT' as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
  have htyi := copy_inst_typing _ _ _ hne hty.
  rw subst_instance_app_ctx in htyi. cbn [subst_instance subst_instance_constr] in htyi.
  rw /copy_fix_at /mvp_fix_sort_beta.
  set (X := subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]).
  (* run 30 (S2): the field is [FN], the body of the lift when [X]
     is a lifted reference to the block and the switch is on *)
  set (FN := mvp_beta_or_b target mvp_ssw X).
  (* G6: the field target is [X], or its β-reduct for a lambda key *)
  (* E2 stage 3 (K1): a β-field over a lifted body is typed at the
     source [b] of the innermost lift, which is the copy sort *)
  set (σX := match mvp_beta_src target X with Some b => b | None => d.(decl_sort)@[ui] end).
  set (σN := match mvp_beta_src_b target mvp_ssw X with Some b => b | None => d.(decl_sort)@[ui] end).
  (* a field that is not a β-field is typed at its own sort: in
     the leading context (positions up to and including [g]), or as
     a late field *)
  have hXty : mvp_beta target X = None ->
    Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- X : tSort d.(decl_sort)@[ui].
  { intros eb.
      destruct (le_dec #|Ξ1| g) as [hlt|hge].
      + have eΞ := hinv1 hlt.
        have h := copy_lead_ag wfΣt (subst_instance ui (List.rev Ξ1)) _ _ htyi.
        rw ?subst_instance_length ?List.length_rev -eΞ in h. exact h.
      + (* G1 late field, typed in the container's universe context, then instantiated (G2) *)
        have hl8 := hlate Ξ1 d T eA hno hfbv eb ltac:(lia).
        have h1 := copy_univ_typing _ _ _ hne hty.
        have hu : is_true (wf_universes Σu d.(decl_type))
          by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 h1))).
        destruct (mvp_late_fieldb_g lsc cmd #|Ξ1| d) eqn:hl0.
        { have hwp : wf_local Σu cmd.(ind_params) by exact (wf_local_app_l _ _ _ (typing_wf_local h1)).
          rw -hl in hl0.
          have h := copy_late_typed_ag wfΣt Ξc d.(decl_type) d.(decl_sort) hl0 hu hwp hw.
          rw hl in h. exact h. }
        (* run 58 (option C): typed in the parameters and the first [g1] fields *)
        cbn [orb] in hl8.
        set (Λ1 := List.rev (firstn g1 A)) in hl8.
        have hlΛ1 : #|Λ1| = g1 by rw /Λ1 List.length_rev List.firstn_length_le //; lia.
        have hwp : wf_local Σu (cmd.(ind_params) ,,, Λ1).
        { have hw1 := typing_wf_local h1.
          have eΞ1 : List.rev Ξ1 = List.rev (skipn g1 Ξ1) ++ Λ1.
          { have ef1 : firstn g1 A = firstn g1 Ξ1.
            { rw eA List.firstn_app. have -> : g1 - #|Ξ1| = 0 by lia. by rw List.firstn_O app_nil_r. }
            rw /Λ1 ef1 -List.rev_app_distr List.firstn_skipn. reflexivity. }
          rw eΞ1 /app_context -app_assoc in hw1. exact (wf_local_app_l _ _ _ hw1). }
        destruct (hinv2 ltac:(lia)) as [Ξ' eΞ].
        set (Δ := List.rev (skipn g1 (firstn g A))).
        have eΛ : Λ = Δ ++ Λ1.
        { rw /Λ /Δ /Λ1 -List.rev_app_distr. f_equal.
          have -> : firstn g1 A = firstn g1 (firstn g A) by rw List.firstn_firstn; f_equal; lia.
          by rw List.firstn_skipn. }
        set (Ξ'' := Ξ' ++ subst_context (List.rev k.2) #|subst_instance ui Λ1| (subst_instance ui Δ)).
        have eΞc : Ξc = Ξ'' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ1).
        { rw eΞ -/Λ eΛ subst_instance_app_ctx subst_context_app /Ξ'' Nat.add_0_r /app_context app_assoc. reflexivity. }
        have hlΞ'' : #|Ξ''| = #|Ξ1| - g1.
        { have := f_equal (@length _) eΞc. rw length_app subst_context_length subst_instance_length hlΛ1 hl. lia. }
        rw /mvp_late_field1b_g -hlΞ'' in hl8.
        rw eΞc in hw |- *.
        have h := copy_late1_typed_ag wfΣt Ξ'' Λ1 d.(decl_type) d.(decl_sort) hl8 hu hwp hw.
        rw hlΞ'' hlΛ1 in h. rw /X. have -> : #|Ξ1| = #|Ξ1| - g1 + g1 by lia. exact h. }
  have hold : (#|Ξ1| < g -> mvp_beta_or target X = X) ×
    (Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- mvp_beta_or target X : tSort σX) ×
    (relevance_of_sort σX = relevance_of_sort d.(decl_sort)).
  { have eri : relevance_of_sort d.(decl_sort)@[ui] = relevance_of_sort d.(decl_sort) by destruct (decl_sort d).
    rw /mvp_beta_or. destruct (mvp_beta target X) as [t'|] eqn:eb.
    - have hq : g <= #|Ξ1|.
      { destruct (Nat.leb_spec g #|Ξ1|) as [h|h]; [exact h|]. by rw (hgb _ _ hnth h) in eb. }
      split; [intros; lia|].
      have [hokb hr] := hbeta Ξ1 d T t' eA hno eb.
      have hinv3b := hinv3 (hGb Ξ1 d T t' eA eb).
      apply Bool.orb_true_elim in hr. destruct hr as [hr|hr].
      { move: hr => /andP [hns hrd].
        have esrc : mvp_beta_src target X = None by move: hns; rw /X; destruct (mvp_beta_src target _).
        rw /σX esrc. split; [|exact eri].
        rw -hlc in hrd. exact (mvp_beta_red_typed ue hue wfΣt t' (Ξc ++ Γc) _ hrd hw). }
      (* G7c-1: an indexed lambda key, typed by substitution *)
      have hrel0 : relevance_of_sort σX = relevance_of_sort d.(decl_sort).
      { rw -eri /σX. destruct (mvp_beta_src target X) as [b0|] eqn:esrc; [|reflexivity].
        exact (leq_relevance_eq (mvp_up_chain_leq _ (mvp_up_sound_ext Σ hup) _ _
          (mvp_beta_alt_mt_up ue D target md mtb caps k cmd #|Ξ1| X _ b0 hr esrc))). }
      split; [|exact hrel0].
      rw mvp_beta_alt_mt_orb in hr. apply Bool.orb_true_elim in hr. destruct hr as [hr|hr]; cycle 1.
      { (* run 49 (route G): the lifted local-index alternative, typed
           at the source of the innermost lift *)
        move: hr => /andP [_ hrd].
        change (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) with X in hrd.
        have eq1 : #|Ξc| = #|Ξ1| by move: hlc; rw length_app copy_caps_len; lia.
        rw -eq1 in hrd.
        have efl : #|L Ξ1| = #|Ξc| by rw hLlen eq1.
        exact (copy_beta_lcup_typed_x hxo wfΣt X Ξc _ _ t' hrd hokb eb
          (copy_beta_fdoms_inv Ξc _ efl hw hinv3b) hw). }
      apply Bool.orb_true_elim in hr. destruct hr as [hr|hr]; cycle 1.
      { (* run 27 (C3): indices at earlier fields with closed domain *)
        move: hr; rw /mvp_beta_lccopyb_mt => /andP [/andP [_ hns] hrd].
        have esrc : mvp_beta_src target X = None by move: hns; rw /X; destruct (mvp_beta_src target _).
        rw /σX esrc. change (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) with X in hrd.
        have eq1 : #|Ξc| = #|Ξ1| by move: hlc; rw length_app copy_caps_len; lia.
        rw -eq1 in hrd.
        have efl : #|L Ξ1| = #|Ξc| by rw hLlen eq1.
        exact (copy_beta_redlc_typed_x hxo wfΣt X Ξc _ _ t' hrd hokb eb
          (copy_beta_fdoms_inv Ξc _ efl hw hinv3b) hw). }
      rw /mvp_beta_alt_r26_mt in hr. apply Bool.orb_true_elim in hr. destruct hr as [hr|hr]; cycle 1.
      { (* run 11 (C4): the reduct ends in a reference to an indexed copy *)
        move: hr; rw /mvp_beta_ccopyb_mt => /andP [hns hrd].
        have esrc : mvp_beta_src target X = None by move: hns; rw /X; destruct (mvp_beta_src target _).
        rw /σX esrc. change (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) with X in hrd. rw eb in hrd.
        have eq1 : #|Ξc| = #|Ξ1| by move: hlc; rw length_app copy_caps_len; lia.
        rw -eq1 in hrd. exact (mvp_beta_redcc_typed_mt mtb hmtb ue hue wfΣt caps t' Ξc _ hrd hw). }
      rw /mvp_beta_alt_r10_mt in hr. apply Bool.orb_true_elim in hr. destruct hr as [hr|hr]; cycle 1.
      { (* run 9 stage 3: the reduct ends in a reference to a copy *)
        move: hr; rw /mvp_beta_copyb_mt => /andP [hns hrd].
        have esrc : mvp_beta_src target X = None by move: hns; rw /X; destruct (mvp_beta_src target _).
        rw /σX esrc. change (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) with X in hrd. rw eb in hrd.
        rw -hlc in hrd. exact (mvp_beta_redc_typed_mt mtb hmtb ue hue wfΣt t' (Ξc ++ Γc) _ hrd hw). }
      rw /mvp_beta_alt_r9 in hr.
      have eq1 : #|Ξc| = #|Ξ1| by move: hlc; rw length_app copy_caps_len; lia.
      have hr' : mvp_beta_clamb ue D target md caps ui (combine k.2 (List.rev cmd.(ind_params))) (#|caps| + #|Ξc|) X
        d.(decl_sort)@[ui] = true by rw eq1; exact hr.
      have efl : #|L Ξ1| = #|Ξc| by rw hLlen eq1.
      exact (copy_beta_clam_typed_x_ag hxo wfΣt _ X Ξc _ _ t' hr' hokb eb (copy_beta_fdoms_inv Ξc _ efl hw hinv3b) hw).
    - split; [reflexivity|].
      have esrc : mvp_beta_src target X = None.
      { destruct (mvp_beta_src target X) as [b0|] eqn:esrc; [|reflexivity].
        destruct (mvp_beta_src_some _ _ _ esrc) as [_ [t' e]]. rw e in eb. discriminate. }
      rw /σX esrc. split; [|exact eri].
      exact (hXty eq_refl). }
  have [hX' [hty' hrelσ]] : (#|Ξ1| < g -> FN = X) ×
    (Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- FN : tSort σN) ×
    (relevance_of_sort σN = relevance_of_sort d.(decl_sort)).
  { destruct (mvp_s2b target mvp_ssw X) eqn:es2.
    - (* run 30 (S2): the body of the lift, at the source of the innermost lift *)
      have hnu := mvp_s2b_noup _ _ _ es2. have eb := mvp_noup_beta target X hnu.
      destruct (mvp_up_src X) as [s0|] eqn:es0;
        [|exfalso; destruct (mvp_noup_up_src _ hnu) as [s1 e1]; congruence].
      rw /FN /σN (mvp_beta_or_b_s2 _ _ _ es2) (mvp_beta_src_b_s2 _ _ _ es2) es0.
      split.
      { intros hlt0. exfalso. have e := hgs _ _ hnth hlt0.
        change (mvp_s2b target mvp_ssw X = false) in e. congruence. }
      split; [exact (up_strip_typed _ _ _ _ (hXty eb) es0)|].
      have h := hs2rel Ξ1 d T eA hno es2. change (mvp_s2_relb X d = true) in h.
      move: h. rw /mvp_s2_relb es0. intros h. exact (eqb_eq _ _ h).
    - rw /FN /σN (mvp_beta_or_b_nos2 _ _ _ es2) (mvp_beta_src_b_nos2 _ _ _ es2). exact hold. }
  clear hold.
  have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ hrelσ hT' hty'.
  have hσg : #|Ξ1| < g -> σN = d.(decl_sort)@[ui].
  { intros hlt0. have es2 := hgs _ _ hnth hlt0. change (mvp_s2b target mvp_ssw X = false) in es2.
    rw /σN (mvp_beta_src_b_nos2 _ _ _ es2).
    destruct (mvp_beta_src target X) as [b0|] eqn:esrc; [|reflexivity].
    destruct (mvp_beta_src_some _ _ _ esrc) as [_ [t' e]]. rw /X (hgb _ _ hnth hlt0) in e. discriminate. }
  have hwn : wf_local Σt (md.(ind_params) ,,, ((vass d.(decl_name) σN FN :: Ξc) ++ Γc))
    by apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|exact hlt].
  (* the new variable at the recorded domain [X] *)
  have hrel0 : mvp_beta target X = None -> closedn 0 X ->
    Σt ;;; md.(ind_params) ,,, ((vass d.(decl_name) σN FN :: Ξc) ++ Γc) |- tRel 0 : X.
  { intros hb hclX.
    have h0 : Σt ;;; md.(ind_params) ,,, ((vass d.(decl_name) σN FN :: Ξc) ++ Γc) |- tRel 0 : lift0 1 FN
      := type_Rel Σt _ 0 (vass d.(decl_name) σN FN) hwn eq_refl.
    destruct (mvp_s2b target mvp_ssw X) eqn:es2.
    - have eF : lift0 1 FN = mvp_strip_up X
        by rw /FN (mvp_beta_or_b_s2 _ _ _ es2) -mvp_strip_up_lift (lift_closed _ _ _ hclX).
      rw eF in h0.
      have hXw := weakening (gcc := gcc) Σt (md.(ind_params) ,,, (Ξc ++ Γc)) [vass d.(decl_name) σN FN] _ _ wfΣt hwn (hXty hb).
      rw (lift_closed _ _ _ hclX) in hXw.
      refine (up_raise_typed _ X _ _ _ h0). exact hXw.
    - have eF : lift0 1 FN = X
        by rw /FN (mvp_beta_or_b_nos2 _ _ _ es2) /mvp_beta_or hb (lift_closed _ _ _ hclX).
      rw eF in h0. exact h0. }
  exact ((hX', hσg), (hty', (hrelσ, hrel0))).
Qed.

Lemma copy_fields_typed_gbl_t_ag {xo : list term -> term -> term -> bool} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1) (A : context) (g g1 : nat) (hg1 : g1 <= g) (res : nat -> list term) (ri : nat) (s : sort)
  (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hbg : copy_born_lead A fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', A = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' -> G Ξ1)
  (hne : cmd.(ind_bodies) <> [])
  (hcix : forall b cb, nth_error cmd.(ind_bodies) b = Some cb ->
     mvp_copy_ix_wb mvp_wx cvx ue D k cb)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hgl : g <= mvp_lead C A)
  (hgb : forall i d, nth_error A i = Some d -> i < g -> mvp_beta target (subst (List.rev k.2) i d.(decl_type)@[ui]) = None)
  (hgs : forall i d, nth_error A i = Some d -> i < g ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) i d.(decl_type)@[ui]) = false)
  (hs2rel : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true ->
     mvp_s2_relb (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d = true)
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None ->
     g < #|Ξ1| -> mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 A)) g1 #|Ξ1| d)
  (hbeta : forall Ξ1 d Ξ2 t', A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' ->
     mvp_beta_okb (mvp_beta_aok (Some []))
       (mvp_beta_xokx xo ue D (L Ξ1 ++ mvp_cap_doms caps) (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))
       (L Ξ1 ++ mvp_cap_doms caps)
       (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true /\
     (negb (isSome (mvp_beta_src target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))) &&
      mvp_beta_redb ue D target md (#|caps| + #|Ξ1|) t' d.(decl_sort)@[ui] ||
      mvp_beta_alt_mt ue D target md mtb caps k cmd #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d.(decl_sort)@[ui]) = true)
  (hrec : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) = false ->
     fb #|Ξ1| d.(decl_type) = None ->
     (∑ b idx cb, (cls #|Ξ1| d.(decl_type) = mk_rec b idx) × ((nth_error cmd.(ind_bodies) b = Some cb) ×
       ((cb.(ind_sort) = d.(decl_sort)) ×
        mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (#|Ξ1| - g) idx
          (mvp_index_tele (g) cb)))) +
     (∑ na s1 s2 X b idx cb, (cls #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b idx) × (nth_error cmd.(ind_bodies) b = Some cb) ×
       (cb.(ind_sort) = s2) × (Sort.sort_of_product s1 s2 = d.(decl_sort)) × mvp_copy_late_termb D cmd #|Ξ1| X s1 ×
       mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (S (#|Ξ1| - g)) idx
          (mvp_index_tele (g) cb)))
  (hborn : copy_born_ok_t A fb P)
  (hres : forall Ξ', #|Ξ'| = #|A| - g ->
     wf_local Σt (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc)) ->
     nested_constructor_typed Σt target uabs o ri s
       (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc))
       (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) ->
  (#|Ξ1| <= g -> Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev Ξ1))) ->
  (g <= #|Ξ1| -> ∑ Ξ', Ξc = Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ->
  (G Ξ1 -> forall i A0, nth_error (L Ξ1) i = Some A0 -> closedn 0 A0 ->
     Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- tRel i : A0) ->
  copy_cinv4 fb P Ξ1 Ξc ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, (Ξc ++ Γc))
    (mvp_fields (mvp_copy_field_gbt cso kc base vc fb C cmd k) #|Ξ1|
       (csl #|Ξ1| (mvp_inst_sorts ui T)) res).
Proof.
  intros T Ξ1 Ξc h1 h2 h3 h4 h5 h6 h7.
  exact (copy_fields_typed_gbl_f_ag (fxt := mvp_beta_or_b target mvp_ssw) (fxs := mvp_fix_sort_beta target) (csf := csl)
    (hcf0 := hcsl0) (hcfS := hcslS) wfΣt A g res ri s fb P L G hLlen hGL hbg hGb hne hcix hbody hT hgl
    (copy_fix_ok_beta_ag hxo wfΣt A g g1 hg1 fb L G hLlen hGb hne hT hgl hgb hgs hs2rel hlate hbeta)
    hrec (fun _ _ => unit) (fun _ _ _ _ => tt)
    (fun Ξ1 d Ξ2 v Ξc e1 e2 e3 e4 e5 _ => hborn Ξ1 d Ξ2 v Ξc e1 e2 e3 e4 e5) hres T Ξ1 Ξc h1 h2 h3 h4 h5 h6 h7 tt).
Qed.

Lemma copy_fields_typed_gb_t_ag (wfΣt : wf Σt.1) (A : context) (g g1 : nat) (hg1 : g1 <= g) (res : nat -> list term) (ri : nat) (s : sort)
  (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (hbg : copy_born_lead A fb g) (hbnb : copy_born_beta A fb)
  (hne : cmd.(ind_bodies) <> [])
  (hcix : forall b cb, nth_error cmd.(ind_bodies) b = Some cb ->
     mvp_copy_ix_wb mvp_wx cvx ue D k cb)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hgl : g <= mvp_lead C A)
  (hgb : forall i d, nth_error A i = Some d -> i < g -> mvp_beta target (subst (List.rev k.2) i d.(decl_type)@[ui]) = None)
  (hgs : forall i d, nth_error A i = Some d -> i < g ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) i d.(decl_type)@[ui]) = false)
  (hs2rel : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true ->
     mvp_s2_relb (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d = true)
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None ->
     g < #|Ξ1| -> mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 A)) g1 #|Ξ1| d)
  (hbeta : forall Ξ1 d Ξ2 t', A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' ->
     mvp_beta_okb (mvp_beta_aok (Some []))
       (mvp_beta_xokw ue D (mvp_beta_fdl target k 0 Ξ1 [] ++ mvp_cap_doms caps) (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))
       (mvp_beta_fdl target k 0 Ξ1 [] ++ mvp_cap_doms caps)
       (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true /\
     (negb (isSome (mvp_beta_src target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))) &&
      mvp_beta_redb ue D target md (#|caps| + #|Ξ1|) t' d.(decl_sort)@[ui] ||
      mvp_beta_alt_mt ue D target md mtb caps k cmd #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d.(decl_sort)@[ui]) = true)
  (hrec : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) = false ->
     fb #|Ξ1| d.(decl_type) = None ->
     (∑ b idx cb, (cls #|Ξ1| d.(decl_type) = mk_rec b idx) × ((nth_error cmd.(ind_bodies) b = Some cb) ×
       ((cb.(ind_sort) = d.(decl_sort)) ×
        mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (#|Ξ1| - g) idx
          (mvp_index_tele (g) cb)))) +
     (∑ na s1 s2 X b idx cb, (cls #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b idx) × (nth_error cmd.(ind_bodies) b = Some cb) ×
       (cb.(ind_sort) = s2) × (Sort.sort_of_product s1 s2 = d.(decl_sort)) × mvp_copy_late_termb D cmd #|Ξ1| X s1 ×
       mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (S (#|Ξ1| - g)) idx
          (mvp_index_tele (g) cb)))
  (hborn : copy_born_ok_t A fb P)
  (hres : forall Ξ', #|Ξ'| = #|A| - g ->
     wf_local Σt (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc)) ->
     nested_constructor_typed Σt target uabs o ri s
       (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc))
       (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) ->
  (#|Ξ1| <= g -> Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev Ξ1))) ->
  (g <= #|Ξ1| -> ∑ Ξ', Ξc = Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ->
  (copy_nb fb Ξ1 -> forall i A0, nth_error (mvp_beta_fdl target k 0 Ξ1 []) i = Some A0 -> closedn 0 A0 ->
     Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- tRel i : A0) ->
  copy_cinv4 fb P Ξ1 Ξc ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, (Ξc ++ Γc))
    (mvp_fields (mvp_copy_field_gbt cso kc base vc fb C cmd k) #|Ξ1|
       (csl #|Ξ1| (mvp_inst_sorts ui T)) res).
Proof.
  have hLlen : forall Ξ1 : context, #|mvp_beta_fdl target k 0 Ξ1 []| = #|Ξ1|
    by intros Ξ1; rw mvp_beta_fdl_length /=; lia.
  have hGL : forall (Ξ1 : context) d, copy_nb fb (Ξ1 ++ [d]) -> copy_nb fb Ξ1 × ∑ e, (mvp_beta_fdl target k 0 (Ξ1 ++ [d]) [] = e :: mvp_beta_fdl target k 0 Ξ1 []) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)).
  { intros Ξ1 d h. destruct (copy_nb_snoc fb Ξ1 d h) as [h1 h2]. split; [exact h1|].
    exists (mvp_beta_fdom target k #|Ξ1| d). split; [by rw mvp_beta_fdl_snoc|]. intros _. split; [exact h2|reflexivity]. }
  exact (copy_fields_typed_gbl_t_ag (mvp_xoko_sound ue hue) wfΣt A g g1 hg1 res ri s fb P (fun Ξ1 => mvp_beta_fdl target k 0 Ξ1 []) (copy_nb fb) hLlen hGL
    hbg hbnb hne hcix hbody hT hgl hgb hgs hs2rel hlate hbeta hrec hborn hres).
Qed.

(** Run 121 (T3, D120-3, first part of step b): the born-aware field-domain
    list.  At a born position the entry is the non closed dummy [tRel 0] (as
    [mvp_fdom] does for a recursive or β field), so it is never used by
    [mvp_beta_okb]; elsewhere it is [mvp_beta_fdom].  It satisfies the
    hypotheses of [copy_fields_typed_gbl_t_ag] with the trivial guard:
    [copy_fields_typed_gbb_t_ag] is [copy_fields_typed_gb_t_ag] without
    [copy_born_beta], i.e. a β-field may follow a born field. *)
Definition mvp_beta_fdom_b (fb : nat -> term -> option nested_field_view) (q : nat) (dc : context_decl) : term :=
  match fb q dc.(decl_type) with Some _ => tRel 0 | None => mvp_beta_fdom target k q dc end.
Fixpoint mvp_beta_fdl_b (fb : nat -> term -> option nested_field_view) (q : nat) (Ξ : context) (l : list term) : list term :=
  match Ξ with [] => l | dc :: Ξ => mvp_beta_fdl_b fb (S q) Ξ (mvp_beta_fdom_b fb q dc :: l) end.

Lemma mvp_beta_fdl_b_snoc fb Ξ : forall q d l,
  mvp_beta_fdl_b fb q (Ξ ++ [d]) l = mvp_beta_fdom_b fb (q + #|Ξ|) d :: mvp_beta_fdl_b fb q Ξ l.
Proof.
  induction Ξ as [|e Ξ IH]; intros q d l; cbn [app mvp_beta_fdl_b length].
  - by rw Nat.add_0_r.
  - by rw IH -Nat.add_succ_comm.
Qed.

Lemma mvp_beta_fdl_b_length fb Ξ : forall q l, #|mvp_beta_fdl_b fb q Ξ l| = #|Ξ| + #|l|.
Proof.
  induction Ξ as [|e Ξ IH]; intros q l; cbn [mvp_beta_fdl_b length]; [done|]. rw IH /=. lia.
Qed.

(** Without a born field the two lists agree. *)
Lemma mvp_beta_fdl_b_nb fb Ξ : copy_nb fb Ξ -> mvp_beta_fdl_b fb 0 Ξ [] = mvp_beta_fdl target k 0 Ξ [].
Proof.
  induction Ξ as [|d Ξ IH] using rev_ind; [reflexivity|]. intros h.
  destruct (copy_nb_snoc fb Ξ d h) as [h1 h2].
  rw mvp_beta_fdl_b_snoc mvp_beta_fdl_snoc (IH h1) /mvp_beta_fdom_b /= h2. reflexivity.
Qed.

Lemma copy_fields_typed_gbb_t_ag (wfΣt : wf Σt.1) (A : context) (g g1 : nat) (hg1 : g1 <= g) (res : nat -> list term) (ri : nat) (s : sort)
  (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (hbg : copy_born_lead A fb g)
  (hne : cmd.(ind_bodies) <> [])
  (hcix : forall b cb, nth_error cmd.(ind_bodies) b = Some cb ->
     mvp_copy_ix_wb mvp_wx cvx ue D k cb)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hgl : g <= mvp_lead C A)
  (hgb : forall i d, nth_error A i = Some d -> i < g -> mvp_beta target (subst (List.rev k.2) i d.(decl_type)@[ui]) = None)
  (hgs : forall i d, nth_error A i = Some d -> i < g ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) i d.(decl_type)@[ui]) = false)
  (hs2rel : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true ->
     mvp_s2_relb (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d = true)
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None ->
     g < #|Ξ1| -> mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 A)) g1 #|Ξ1| d)
  (hbeta : forall Ξ1 d Ξ2 t', A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' ->
     mvp_beta_okb (mvp_beta_aok (Some []))
       (mvp_beta_xokw ue D (mvp_beta_fdl_b fb 0 Ξ1 [] ++ mvp_cap_doms caps) (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))
       (mvp_beta_fdl_b fb 0 Ξ1 [] ++ mvp_cap_doms caps)
       (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true /\
     (negb (isSome (mvp_beta_src target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))) &&
      mvp_beta_redb ue D target md (#|caps| + #|Ξ1|) t' d.(decl_sort)@[ui] ||
      mvp_beta_alt_mt ue D target md mtb caps k cmd #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d.(decl_sort)@[ui]) = true)
  (hrec : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) = false ->
     fb #|Ξ1| d.(decl_type) = None ->
     (∑ b idx cb, (cls #|Ξ1| d.(decl_type) = mk_rec b idx) × ((nth_error cmd.(ind_bodies) b = Some cb) ×
       ((cb.(ind_sort) = d.(decl_sort)) ×
        mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (#|Ξ1| - g) idx
          (mvp_index_tele (g) cb)))) +
     (∑ na s1 s2 X b idx cb, (cls #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b idx) × (nth_error cmd.(ind_bodies) b = Some cb) ×
       (cb.(ind_sort) = s2) × (Sort.sort_of_product s1 s2 = d.(decl_sort)) × mvp_copy_late_termb D cmd #|Ξ1| X s1 ×
       mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (S (#|Ξ1| - g)) idx
          (mvp_index_tele (g) cb)))
  (hborn : copy_born_ok_t A fb P)
  (hres : forall Ξ', #|Ξ'| = #|A| - g ->
     wf_local Σt (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc)) ->
     nested_constructor_typed Σt target uabs o ri s
       (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc))
       (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) ->
  (#|Ξ1| <= g -> Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev Ξ1))) ->
  (g <= #|Ξ1| -> ∑ Ξ', Ξc = Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ->
  (forall i A0, nth_error (mvp_beta_fdl_b fb 0 Ξ1 []) i = Some A0 -> closedn 0 A0 ->
     Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- tRel i : A0) ->
  copy_cinv4 fb P Ξ1 Ξc ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, (Ξc ++ Γc))
    (mvp_fields (mvp_copy_field_gbt cso kc base vc fb C cmd k) #|Ξ1|
       (csl #|Ξ1| (mvp_inst_sorts ui T)) res).
Proof.
  have hLlen : forall Ξ1 : context, #|mvp_beta_fdl_b fb 0 Ξ1 []| = #|Ξ1|
    by intros Ξ1; rw mvp_beta_fdl_b_length /=; lia.
  have hGL : forall (Ξ1 : context) d, True -> True × ∑ e, (mvp_beta_fdl_b fb 0 (Ξ1 ++ [d]) [] = e :: mvp_beta_fdl_b fb 0 Ξ1 []) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)).
  { intros Ξ1 d _. split; [exact I|].
    exists (mvp_beta_fdom_b fb #|Ξ1| d). split; [by rw mvp_beta_fdl_b_snoc|].
    rw /mvp_beta_fdom_b. destruct (fb #|Ξ1| d.(decl_type)) as [v|]; [discriminate|]. intros _. split; reflexivity. }
  intros T Ξ1 Ξc h1 h2 h3 h4 h5 h6 h7.
  exact (copy_fields_typed_gbl_t_ag (mvp_xoko_sound ue hue) wfΣt A g g1 hg1 res ri s fb P (fun Ξ1 => mvp_beta_fdl_b fb 0 Ξ1 []) (fun _ => True) hLlen hGL
    hbg (fun _ _ _ _ _ _ => I) hne hcix hbody hT hgl hgb hgs hs2rel hlate hbeta hrec hborn hres T Ξ1 Ξc h1 h2 h3 h4 h5 (fun _ => h6) h7).
Qed.



(** G5: the parameter and field contexts of a container constructor are
    well formed in the container's universe context. *)
(** Run 121 (T3, D120-3, step b): [copy_ncc_typed_gen_t_ag] over an abstract
    field-domain list [L] and guard [G] (as [copy_fields_typed_gbl_t_ag]).  The key
    check [hbk] is replaced by its two consequences: the lead alternative
    [hbfree0] and, for this constructor, the β-field test of every field read
    over [L] together with the late-field test ([hbc], the conclusion of
    [mvp_beta_fieldsb_wl_spec]).  [copy_ncc_typed_gen_t_ag] below keeps its name
    and statement and is the instance [L := mvp_beta_fdl target k 0 · []],
    [G := copy_nb fb]; [copy_ncc_typed_genb_t_ag] is the instance at the born-aware
    list [mvp_beta_fdl_b], without [copy_born_beta].
    Run 122 (T2): proved as [copy_ncc_typed_genlx_t_ag], over the β-field test
    [mvp_beta_fieldb_x xo] of a sound abstract oracle [xo];
    [copy_ncc_typed_genl_t_ag] is the instance at the gate's oracle. *)
Theorem copy_ncc_typed_genlx_t_ag {xo : list term -> term -> term -> bool} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_order_gb lsc ue D target C k cmd = true)
  (hlead : mvp_copy_lead_gb lic C cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (g : nat) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hbc : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta_fieldb_x xo ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some (L Ξ1)) #|caps| (mvp_cap_doms caps) k #|Ξ1| d /\
     (no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab target k #|Ξ1| d = false ->
      negb (mvp_no_betab target k 0 Ξ1) -> mvp_late_lt_g lsc ue D target cmd k (List.rev c.(cstr_args)) #|Ξ1| d))
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hglead : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hglate : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None -> g < #|Ξ1| ->
     let g1 := Nat.min (mvp_slead target true k 0 (List.rev c.(cstr_args))) g in
     mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 (List.rev c.(cstr_args)))) g1 #|Ξ1| d)
  (hrf : forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> no_ind_occ C d.(decl_type) = false ->
     fb q d.(decl_type) = None -> cls q d.(decl_type) <> mk_fixed)
  (hbg : copy_born_lead (List.rev c.(cstr_args)) fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' -> G Ξ1)
  (hborn : copy_born_ok_t (List.rev c.(cstr_args)) fb P) :
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbt cso kc base vc fb C cmd k) 0
       (csl 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q))).
Proof.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hne : cmd.(ind_bodies) <> [] by intros e; rw e nth_error_nil in hb; discriminate.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb)))
    as [cu [_ oc]].
  have hcargs := on_cargs oc.
  have hbody : forall d, In d (List.rev c.(cstr_args)) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. have := proj1 (forallb_forall _ _) (hassum bc c hbI hcI) d hd.
    destruct d as [na [bd|] ty sd]; cbn; [discriminate|reflexivity]. }
  have [hs2g hs2f] := mvp_s2_key_okb_spec D target mvp_ssw k cmd hs2k bc c hbI hcI.
  set (gs := mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) in *.
  have hT : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)).
  { intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rw e.
    apply in_or_app. right. now left. }
  refine (copy_ncc_typed_genlx_f_ag (fxt := mvp_beta_or_b target mvp_ssw) (fxs := mvp_fix_sort_beta target) (csf := csl)
    (hcf0 := hcsl0) (hcfS := hcslS) wfΣt hrs hro hlead hcix hbfree0 (mvp_s2_key_okb_l_of lsc target D hlsc_of _ _ _ hs2k) hassum b0 bc j c hb hj g fb P L G hLlen hGL hgs hglead hrf hbg hGb _
    (fun _ _ => unit) (fun _ _ _ _ => tt) tt (fun Ξ1 d Ξ2 v Ξc e1 e2 e3 e4 e5 _ => hborn Ξ1 d Ξ2 v Ξc e1 e2 e3 e4 e5)).
  refine (copy_fix_ok_beta_ag hxo wfΣt (List.rev c.(cstr_args)) g (Nat.min (mvp_slead target true k 0 (List.rev c.(cstr_args))) g) (Nat.le_min_r _ _)
    fb L G hLlen hGb hne hT _ _ _ _ _ _).
  - exact (Nat.le_trans _ _ _ hgs (mvp_slead_lead target mvp_ssw k 0 _)).
  - intros i d hn hi. have [hno [hib _]] := mvp_slead_spec target mvp_ssw k _ 0 i d hn (Nat.lt_le_trans _ _ _ hi hgs).
    move: hib. rw /mvp_is_betab hno /= /mvp_beta_spec. by destruct mvp_beta.
  - (* no S2 field before the lead *)
    intros i d hn hi. have [hno [_ hs]] := mvp_slead_spec target mvp_ssw k _ 0 i d hn (Nat.lt_le_trans _ _ _ hi hgs).
    rw (mvp_s2_fb_eq target mvp_ssw k (0 + i) d hno) in hs. exact hs.
  - (* the relevance of an S2 field *)
    intros Ξ1 d Ξ2 eA hd hs. refine (proj1 (hs2f Ξ1 d Ξ2 eA) _).
    rw (mvp_s2_fb_eq target mvp_ssw k #|Ξ1| d hd). exact hs.
  - intros Ξ1 d Ξ2 eA hd hfb hnb hgt.
    destruct (Nat.lt_ge_cases g gs) as [hlt|hge]; [exact (hglate hlt Ξ1 d Ξ2 eA hd hfb hnb hgt)|].
    have eg : g = gs by lia.
    have -> : Nat.min (mvp_slead target true k 0 (List.rev c.(cstr_args))) g = mvp_slead target true k 0 (List.rev c.(cstr_args)).
    { rw eg. apply Nat.min_l, mvp_slead_true_le. }
    rw eg in hgt.
    have hib : mvp_is_betab target k (0 + #|Ξ1|) d = false by rw /mvp_is_betab hd /mvp_beta_spec /= hnb.
    have hgt' : mvp_slead target mvp_ssw k 0 (Ξ1 ++ d :: Ξ2) < #|Ξ1| by rw -eA; exact hgt.
    have hge' : mvp_slead target mvp_ssw k 0 (Ξ1 ++ d :: Ξ2) <= #|Ξ1| by exact (Nat.lt_le_incl _ _ hgt').
    destruct (mvp_slead_stop target mvp_ssw k 0 Ξ1 d Ξ2 hge' hd hib (or_intror hgt')) as [h|[h|h]].
    + (* run 119: the general order test, old or in the leading fields *)
      destruct (mvp_order_gb_spec lsc ue D hlsc_of target C k cmd hro bc c hbI hcI Ξ1 d Ξ2 eA hd h) as [hl|hl]; apply/orP; [left|right]; exact hl.
    + (* run 58: the late-field test of the β arm, old or in the leading fields *)
      have := proj2 (hbc Ξ1 d Ξ2 eA) hd hib ltac:(by rw h).
      move/(mvp_late_lt_g_spec lsc ue D hlsc_of target cmd k _ _ _) => [hl|hl]; apply/orP; [left|right]; exact hl.
    + (* a field after an S2 field is a late field *)
      apply/orP; left. exact (mvp_late_fieldb_g_of D lsc hlsc_of cmd _ d (proj2 (hs2f Ξ1 d Ξ2 eA) hd hib h)).
  - intros Ξ1 d Ξ2 t' eA hd hbt.
    have hf := proj1 (hbc Ξ1 d Ξ2 eA).
    exact (mvp_beta_fieldb_x_some xo ue D target md _ _ _ _ k _ d t' hf hbt).
Qed.

Definition copy_ncc_typed_genl_t_ag := copy_ncc_typed_genlx_t_ag (mvp_xoko_sound ue hue).

Theorem copy_ncc_typed_gen_t_ag (wfΣt : wf Σt.1)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_order_gb lsc ue D target C k cmd = true)
  (hlead : mvp_copy_lead_gb lic C cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbk : mvp_beta_key_okb_wylx_g lic lsc ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (g : nat) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hglead : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hglate : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None -> g < #|Ξ1| ->
     let g1 := Nat.min (mvp_slead target true k 0 (List.rev c.(cstr_args))) g in
     mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 (List.rev c.(cstr_args)))) g1 #|Ξ1| d)
  (hrf : forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> no_ind_occ C d.(decl_type) = false ->
     fb q d.(decl_type) = None -> cls q d.(decl_type) <> mk_fixed)
  (hbg : copy_born_lead (List.rev c.(cstr_args)) fb g) (hbnb : copy_born_beta (List.rev c.(cstr_args)) fb)
  (hborn : copy_born_ok_t (List.rev c.(cstr_args)) fb P) :
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbt cso kc base vc fb C cmd k) 0
       (csl 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q))).
Proof.
  have [hbf hbfree0] := mvp_beta_key_okb_wylx_g_inv _ _ _ _ _ _ _ _ _ _ _ _ hbk.
  have hbc := proj1 (mvp_ctors_allb_spec cmd _) hbf bc c (nth_error_In _ _ hb) (nth_error_In _ _ hj).
  have hLlen : forall Ξ1 : context, #|mvp_beta_fdl target k 0 Ξ1 []| = #|Ξ1|
    by intros Ξ1; rw mvp_beta_fdl_length /=; lia.
  have hGL : forall (Ξ1 : context) d, copy_nb fb (Ξ1 ++ [d]) -> copy_nb fb Ξ1 × ∑ e, (mvp_beta_fdl target k 0 (Ξ1 ++ [d]) [] = e :: mvp_beta_fdl target k 0 Ξ1 []) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)).
  { intros Ξ1 d h. destruct (copy_nb_snoc fb Ξ1 d h) as [h1 h2]. split; [exact h1|].
    exists (mvp_beta_fdom target k #|Ξ1| d). split; [by rw mvp_beta_fdl_snoc|]. intros _. split; [exact h2|reflexivity]. }
  refine (copy_ncc_typed_genl_t_ag wfΣt hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj g fb P
    (fun Ξ1 => mvp_beta_fdl target k 0 Ξ1 []) (copy_nb fb) hLlen hGL _ hgs hglead hglate hrf hbg hbnb hborn).
  intros Ξ1 d Ξ2 eA.
  exact (mvp_beta_fieldsb_wl_spec ue D target md _ (mvp_beta_alt_mt ue D target md mtb caps k cmd) #|caps| (mvp_cap_doms caps) k _ (Some []) false 0 hbc Ξ1 d Ξ2 eA).
Qed.

Lemma mvp_beta_fdl_b_len0 fb (Ξ1 : context) : #|mvp_beta_fdl_b fb 0 Ξ1 []| = #|Ξ1|.
Proof. rw mvp_beta_fdl_b_length /=; lia. Qed.

Lemma mvp_beta_fdl_b_gl fb (Ξ1 : context) d : True -> True × ∑ e, (mvp_beta_fdl_b fb 0 (Ξ1 ++ [d]) [] = e :: mvp_beta_fdl_b fb 0 Ξ1 []) ×
  (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)).
Proof.
  intros _. split; [exact I|].
  exists (mvp_beta_fdom_b fb #|Ξ1| d). split; [by rw mvp_beta_fdl_b_snoc|].
  rw /mvp_beta_fdom_b. destruct (fb #|Ξ1| d.(decl_type)) as [v|]; [discriminate|]. intros _. split; reflexivity.
Qed.

(** The constructor theorem at the born-aware list: a β-field may follow a
    born field.  What remains for the checker side is a boolean test whose
    specification is [hbc]. *)
Theorem copy_ncc_typed_genb_t_ag (wfΣt : wf Σt.1)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_order_gb lsc ue D target C k cmd = true)
  (hlead : mvp_copy_lead_gb lic C cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (g : nat) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (hbc : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta_fieldb_w ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some (mvp_beta_fdl_b fb 0 Ξ1 [])) #|caps| (mvp_cap_doms caps) k #|Ξ1| d /\
     (no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab target k #|Ξ1| d = false ->
      negb (mvp_no_betab target k 0 Ξ1) -> mvp_late_lt_g lsc ue D target cmd k (List.rev c.(cstr_args)) #|Ξ1| d))
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hglead : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hglate : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None -> g < #|Ξ1| ->
     let g1 := Nat.min (mvp_slead target true k 0 (List.rev c.(cstr_args))) g in
     mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 (List.rev c.(cstr_args)))) g1 #|Ξ1| d)
  (hrf : forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> no_ind_occ C d.(decl_type) = false ->
     fb q d.(decl_type) = None -> cls q d.(decl_type) <> mk_fixed)
  (hbg : copy_born_lead (List.rev c.(cstr_args)) fb g)
  (hborn : copy_born_ok_t (List.rev c.(cstr_args)) fb P) :
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbt cso kc base vc fb C cmd k) 0
       (csl 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q))).
Proof.
  exact (copy_ncc_typed_genl_t_ag wfΣt hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj g fb P
    (fun Ξ1 => mvp_beta_fdl_b fb 0 Ξ1 []) (fun _ => True) (mvp_beta_fdl_b_len0 fb) (mvp_beta_fdl_b_gl fb) hbc
    hgs hglead hglate hrf hbg (fun _ _ _ _ _ _ => I) hborn).
Qed.

(** Run 64: the instance without born fields (statement unchanged). *)
Theorem copy_ncc_typed_r15_g_t_ag (wfΣt : wf Σt.1) (hrf : mvp_ctors_allb cmd (mvp_rec_fields_okb C cmd 0) = true)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_copy_orderb D C cmd = true)
  (hlead : mvp_copy_lead_gb lic C cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbk : mvp_beta_key_okb_wylx_g lic lsc ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c : nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md)) (mvp_copy_constructor_gt cso csl kc base vc C cmd k c).2.
Proof.
  intros hb hj.
  refine (copy_ncc_typed_gen_t_ag wfΣt hrs (mvp_order_gb_of lsc ue D target C k cmd hro) hlead hcix hbk hs2k hassum b0 bc j c hb hj
    (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) (fun _ _ => None) (fun _ => False) (le_n _)
    (fun h => False_rect _ (Nat.lt_irrefl _ h)) (fun h => False_rect _ (Nat.lt_irrefl _ h)) _
    (fun _ _ _ v _ e => False_ind _ (eq_ind None (fun o => match o with None => True | Some _ => False end) I _ e))
    (fun _ _ _ _ _ _ _ _ _ => eq_refl)
    (fun _ _ _ v _ _ e => False_rect _ (eq_ind None (fun o => match o with None => True | Some _ => False end) I _ e))).
  intros q d hn hd _ hcl.
  destruct (proj1 (mvp_rec_fields_okb_spec C cmd 0 _) (proj1 (mvp_ctors_allb_spec cmd _) hrf bc c (nth_error_In _ _ hb) (nth_error_In _ _ hj)) _ d hn)
    as [h|h]; [congruence|]. cbn in h. congruence.
Qed.

Lemma copy_fields_length f q L res' :
  #|nested_constructor_fields target uabs o (mvp_fields f q L res')| = #|L|.
Proof. induction L in q |- *; cbn; [reflexivity|]. now rw IHL. Qed.

(** G5: the leading (block-free) fields of a copy constructor are the
    container fields under the key. *)
Lemma copy_fields_lead_t res' q T n :
  (forall i d, i < n -> nth_error T i = Some d -> no_ind_occ C d.(decl_type)) ->
  (forall i d, i < n -> nth_error T i = Some d -> mvp_beta target (subst (List.rev k.2) (q + i) d.(decl_type)@[ui]) = None) ->
  (forall i d, i < n -> nth_error T i = Some d -> mvp_s2b target mvp_ssw (subst (List.rev k.2) (q + i) d.(decl_type)@[ui]) = false) ->
  firstn n (nested_constructor_fields target uabs o
    (mvp_fields (mvp_copy_field_gt cso kc base vc C cmd k) q
       (csl q (mvp_inst_sorts ui T)) res')) =
  mapi_rec (fun i d => vass d.(decl_name) d.(decl_sort)@[ui] (subst (List.rev k.2) i d.(decl_type)@[ui])) (firstn n T) q.
Proof.
  induction T as [|d T IH] in q, n |- *; intros h hbn hsn; [by cbn [mvp_inst_sorts map]; rw hcsl0; destruct n|].
  destruct n as [|n]; [reflexivity|].
  have hs0 := hsn 0 d ltac:(lia) eq_refl. rw Nat.add_0_r in hs0.
  cbn [mvp_inst_sorts map]; rw hcslS.
  cbn [mvp_set_sort mvp_fields nested_constructor_fields firstn mapi_rec decl_name decl_sort decl_type].
  set (σ0 := mvp_copy_sort_sh_t _ _ _ _ _ _ _ _).
  have eσ : σ0 = d.(decl_sort)@[ui].
  { have e0 := hbn 0 d ltac:(lia) eq_refl. rw Nat.add_0_r in e0.
    rw /σ0 /mvp_copy_sort_sh_t; cbn [decl_type decl_sort]; rw copy_classify_fixed; [exact (h 0 d ltac:(lia) eq_refl)|].
    rw (mvp_beta_src_b_nos2 target mvp_ssw _ hs0).
    destruct (mvp_beta_src target _) as [b0|] eqn:esrc; [|reflexivity].
    destruct (mvp_beta_src_some _ _ _ esrc) as [_ [t' e]].
    pose proof (eq_trans (eq_sym e0) e) as hh. discriminate hh. }
  rw eσ. clear eσ σ0.
  f_equal.
  - rw /mvp_copy_field_gt copy_classify_fixed; [exact (h 0 d ltac:(lia) eq_refl)|].
    have e0 := hbn 0 d ltac:(lia) eq_refl. rw Nat.add_0_r in e0.
    change (abstract_ind_instance mt) with (mvp_instance md).
    rw hvc.
    rw mvp_view_of_term_target (mvp_beta_or_b_nos2 target mvp_ssw _ hs0) /mvp_beta_or e0. reflexivity.
  - apply IH.
    + intros i d' hi hd'. exact (h (S i) d' ltac:(lia) hd').
    + intros i d' hi hd'. rw Nat.add_succ_comm. exact (hbn (S i) d' ltac:(lia) hd').
    + intros i d' hi hd'. rw Nat.add_succ_comm. exact (hsn (S i) d' ltac:(lia) hd').
Qed.

Lemma copy_rev_mapi_vass (L : context) : (forall d, In d L -> d.(decl_body) = None) ->
  List.rev (mapi_rec (fun i d => vass d.(decl_name) d.(decl_sort)@[ui] (subst (List.rev k.2) i d.(decl_type)@[ui])) L 0) =
  subst_context (List.rev k.2) 0 (List.rev L)@[ui].
Proof.
  induction L as [|d L IH] using rev_ind; intros hb; [reflexivity|].
  rw mapi_rec_app List.rev_app_distr IH; [intros e he; apply hb; apply in_or_app; now left|].
  rw List.rev_app_distr /= Nat.add_0_r.
  change (subst_instance ui (d :: List.rev L))
    with (subst_instance ui (List.rev L) ,, map_decl_su (subst_instance ui) (subst_instance ui) d).
  rw subst_context_snoc0 subst_instance_length List.length_rev. f_equal.
  have hbd : d.(decl_body) = None by apply hb; apply in_or_app; right; now left.
  destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|reflexivity].
Qed.

(** Run 69: the first [n] fields with an override [fb] that is [None] on
    them are the generic copy fields. *)
Lemma copy_fields_firstn_gb_t fb res' q T n :
  (forall i d, i < n -> nth_error T i = Some d -> fb (q + i) d.(decl_type) = None) ->
  firstn n (nested_constructor_fields target uabs o
    (mvp_fields (mvp_copy_field_gbt cso kc base vc fb C cmd k) q
       (csl q (mvp_inst_sorts ui T)) res')) =
  firstn n (nested_constructor_fields target uabs o
    (mvp_fields (mvp_copy_field_gt cso kc base vc C cmd k) q
       (csl q (mvp_inst_sorts ui T)) res')).
Proof.
  induction T as [|d T IH] in q, n |- *; intros h; [by cbn [mvp_inst_sorts map]; rw hcsl0; destruct n|].
  destruct n as [|n]; [reflexivity|].
  have h0 := h 0 d ltac:(lia) eq_refl. rw Nat.add_0_r in h0.
  cbn [mvp_inst_sorts map]; rw hcslS.
  cbn [mvp_fields nested_constructor_fields firstn].
  f_equal.
  - rw /mvp_copy_field_gbt /mvp_set_sort /=. by rw h0.
  - apply IH. intros i d' hi hd. have := h (S i) d' ltac:(lia) hd. by rw Nat.add_succ_r.
Qed.

(** Run 69: the lead checks at the S2/β-lead (extracted from
    [copy_ncc_indices_r15_g_t_ag]).  Run 122: stated from the lead alternative
    of the key check alone ([copy_slead_instd]), which is all the proof
    reads; [copy_slead_instb] is the instance at the key check
    [mvp_beta_key_okb_wylx_g]. *)
Lemma copy_slead_instd (hlead : mvp_copy_lead_gb lic C cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true) bc c (hbI : In bc cmd.(ind_bodies)) (hcI : In c bc.(ind_ctors)) :
  (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) (List.rev c.(cstr_args)))) (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))) c.(cstr_indices) (mvp_index_tele (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) bc).
Proof.
  destruct (mvp_copy_lead_gb_spec _ C cmd hlead bc c hbI hcI) as [hlf hlr].
  have [hs2g hs2f] := mvp_s2_key_okb_spec D target mvp_ssw k cmd hs2k bc c hbI hcI.
  set (g := mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))).
  destruct (mvp_cmd_index_freeb cmd) eqn:hfr.
    - have hind : forall cb, In cb cmd.(ind_bodies) -> cb.(ind_indices) = [].
      { intros cb hcb. move: hfr => /forallb_forall /(_ cb hcb) /andP [h _]. by destruct (ind_indices cb). }
      have hfree : mvp_index_free cmd.
      { apply mvp_index_free_of. apply forallb_forall => cb hcb. by rw (hind cb hcb). }
      have hci : c.(cstr_indices) = [].
      { move: hfr => /forallb_forall /(_ bc hbI) /andP [_ /forallb_forall /(_ c hcI)]. by destruct (cstr_indices c). }
      split; [intros; apply mvp_lead_fieldb_g_free; [intros; apply (mvp_lic_le_nil D lic hlic_of)|exact hfree|exact hind]|].
      rw hci /mvp_index_tele (hind bc hbI). apply mvp_lead_instb_g_nil. intros; apply (mvp_lic_le_nil D lic hlic_of).
    - have eg0 : g = mvp_blead target k 0 (List.rev c.(cstr_args)) by destruct hs2g as [h|h]; [discriminate|exact h].
      set (gb := mvp_blead target k 0 (List.rev c.(cstr_args))) in eg0.
      rw eg0. clear eg0.
      have hbfree : mvp_beta_idx_okb D target (Some []) k cmd \/ mvp_blead_gb lic target k cmd.
      { destruct hbfree0 as [h|h]; [|right; exact h].
        move: h => /mvp_beta_idx_okb_y_inv [h|[_ [_ h]]]; [left; exact h|right].
        exact (mvp_blead_gb_mono (mvp_lead_cvic (mvp_copy_cvy D) D) lic hlic_of target k cmd h). }
      move: hbfree => [hbfree|hbly]; last first.
      { (* run 53: the β-lead checks with the δβ oracle [mvp_copy_cvy];
           run 118, 119: or with the lead check [lic] *)
        have hbl' : mvp_lead_ctorb_at_g lic C cmd gb bc c.
        { by move: hbly => /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI). }
        have [h1 h2] := mvp_lead_ctorb_at_g_spec _ C cmd gb bc c hbl'. split; [exact h1|exact h2]. }
      move: hbfree. rw /mvp_beta_idx_okb hfr /=. move/orP => [hbfree|hbl].
      + have hnb := proj1 (mvp_ctors_allb_spec cmd _) hbfree bc c hbI hcI.
        have eg : gb = mvp_lead C (List.rev c.(cstr_args)) := mvp_blead_no_beta target k 0 _ hnb.
        rw eg. split; [exact hlf|exact hlr].
      + (* G7c-2b: the lead checks were asked at the β-lead *)
        have hbl' : mvp_lead_ctorb_at_g lic C cmd gb bc c.
        { move/orP: hbl => [hbl|/andP [_ hbl]];
            move: hbl => /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI) hbl.
          - exact (mvp_lead_ctorb_at_g_mono _ _ hlic_of C cmd gb bc c (mvp_lead_ctorb_at_cv_of_app (mvp_copy_cvy D) D C cmd gb bc c (mvp_lead_ctorb_at_app D C cmd gb bc c hbl))).
          - (* gate gap (c-idx): the lead checks with the conversion oracle *)
            exact (mvp_lead_ctorb_at_g_mono _ _ (fun Γ0 ts0 Δ0 h0 => hlic_of Γ0 ts0 Δ0 (mvp_lead_cvic_mono _ _ (mvp_copy_cvy_of D) D Γ0 ts0 Δ0 h0)) C cmd gb bc c hbl). }
        have [h1 h2] := mvp_lead_ctorb_at_g_spec _ C cmd gb bc c hbl'. split; [exact h1|exact h2].
Qed.

Lemma copy_slead_instb (hlead : mvp_copy_lead_gb lic C cmd)
  (hbk : mvp_beta_key_okb_wylx_g lic lsc ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true) bc c (hbI : In bc cmd.(ind_bodies)) (hcI : In c bc.(ind_ctors)) :
  (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) (List.rev c.(cstr_args)))) (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))) c.(cstr_indices) (mvp_index_tele (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) bc).
Proof.
  have [_ hbfree0] := mvp_beta_key_okb_wylx_g_inv _ _ _ _ _ _ _ _ _ _ _ _ hbk.
  exact (copy_slead_instd hlead hbfree0 hs2k bc c hbI hcI).
Qed.

(** Run 69: [ncc_indices] for a copy constructor with an override [fb]
    (the born fields), from its typing, at any lead [g] below the
    S2/β-lead before which [fb] is [None] and at which the index
    instance checks. *)
Theorem copy_ncc_indices_gen_t_ag (wfΣt : wf Σt.1) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (g : nat) (fb : nat -> term -> option nested_field_view)
  (hgs : g <= (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))))
  (hfbn : forall i d, i < g -> nth_error (List.rev c.(cstr_args)) i = Some d -> fb i d.(decl_type) = None)
  (hlr' : mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hnct : nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbt cso kc base vc fb C cmd k) 0
       (csl 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))) :
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs o (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbt cso kc base vc fb C cmd k) 0
       (csl 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))))
     (skipn #|mvp_params md| (nested_constructor_result (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbt cso kc base vc fb C cmd k) 0
       (csl 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))))
     (List.rev (lift_context #|nested_constructor_fields target uabs o (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbt cso kc base vc fb C cmd k) 0
       (csl 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))| 0
       (nested_binders_context (caps ++ mvp_copy_indices k bc)))).
Proof.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hne : cmd.(ind_bodies) <> [] by intros e; rw e nth_error_nil in hb; discriminate.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb)))
    as [cu [_ oc]].
  have hcargs := on_cargs oc.
  have hbody : forall d, In d (List.rev c.(cstr_args)) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. have := proj1 (forallb_forall _ _) (hassum bc c hbI hcI) d hd.
    destruct d as [na [bd|] ty sd]; cbn; [discriminate|reflexivity]. }
  have hcixb := mvp_copy_indices_wb_spec _ _ ue D k cmd hcix.
  have hT : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)).
  { intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rw e.
    apply in_or_app. right. now left. }
  have hwF := copy_nct_wf _ _ _ _ hnct ltac:(rw mvp_params_context; exact mvp_params_wf_target).
  move: hwF. rw mvp_params_context.
  rw nested_parameters_prepend_result copy_prepend_fields rev_app_distr.
  change (List.rev (map nested_binder_decl caps)) with Γc.
  rw mvp_inst_sorts_rev mvp_fields_result.
  set (A := List.rev c.(cstr_args)) in *. set (Λ := List.rev (firstn g A)) in *.
  set (F := nested_constructor_fields _ _ _ _).
  intros hwF.
  have hgA : g <= #|A| := Nat.le_trans _ _ _ hgs (mvp_slead_le target mvp_ssw k 0 A).
  have hlΛ : #|Λ| = g by rw /Λ List.length_rev List.firstn_length_le //.
  have hlF : #|F| = #|A| by rw /F copy_fields_length csl_length /mvp_inst_sorts length_map.
  have eF : List.rev F = List.rev (skipn g F) ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ).
  { rw -{1}(firstn_skipn g F) List.rev_app_distr. f_equal.
    rw /F copy_fields_firstn_gb_t; [intros i d hi hd; rw Nat.add_0_l; exact (hfbn i d hi hd)|].
    rw copy_fields_lead_t.
    - intros i d hi hd. exact (proj1 (mvp_slead_spec target mvp_ssw k A 0 i d hd (Nat.lt_le_trans _ _ _ hi hgs))).
    - intros i d hi hd. have [hno [hib _]] := mvp_slead_spec target mvp_ssw k A 0 i d hd (Nat.lt_le_trans _ _ _ hi hgs).
      move: hib. rw /mvp_is_betab hno /= /mvp_beta_spec. by destruct mvp_beta.
    - intros i d hi hd. have [hno [_ hs]] := mvp_slead_spec target mvp_ssw k A 0 i d hd (Nat.lt_le_trans _ _ _ hi hgs).
      rw (mvp_s2_fb_eq target mvp_ssw k (0 + i) d hno) in hs. exact hs.
    - apply copy_rev_mapi_vass. intros d hd. apply hbody. rw -(List.firstn_skipn g A). apply in_or_app. now left. }
  destruct (copy_indices_facts _ _ hb (hcixb _ _ hb)) as (hcl & _ & hwi).
  have eI : lift_context #|map nested_binder_decl caps ++ F| 0 (nested_binders_context (caps ++ mvp_copy_indices k bc)) =
    mvp_key_indices k bc ++ Γc.
  { have e : nested_binders_context (caps ++ mvp_copy_indices k bc) = mvp_key_indices k bc ++ Γc.
    { rw /nested_body_indices /= -(fst (copy_indices_wf _ _ hb (hcixb _ _ hb))) /Γc /nested_binders_context map_app rev_app_distr. reflexivity. }
    rw e. apply closed_ctx_lift. change (closedn_ctx 0 (Γc ,,, mvp_key_indices k bc)).
    rw closedn_ctx_app copy_caps_closed_ag /=.
    eapply closedn_ctx_upwards; [|apply Nat.le_0_l]. exact hcl. }
  rw eI rev_app_distr copy_caps_rev.
  rw skipn_all_app_eq; [by rw mvp_params_at_length mvp_params_length|].
  rw /mvp_copy_cindices csl_length /mvp_inst_sorts length_map /= -/A.
  rw eF. rw eF in hwF.
  have hlS : #|List.rev (skipn g F)| = #|A| - g by rw List.length_rev length_skipn hlF.
  have e1 : #|A| = #|Λ| + #|List.rev (skipn g F)| by rw hlS hlΛ; lia.
  have hwA := copy_args_wf A hne hbody hT A [] (eq_sym (app_nil_r A)).
  have hwΛ := copy_lead_wf A _ A [] (eq_sym (app_nil_r A)) hgA hwA.
  have hu : forallb (wf_universes Σu) c.(cstr_indices).
  { refine (ctx_inst_forallb _ _ _ _ _ _ (on_cindices oc)). intros t T ht.
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 (copy_univ_typing _ _ _ hne (unlift_TermTyp ht))))). }
  refine (copy_cap_index_inst_lift_ag wfΣt Λ _ _ b0 bc #|A| hb (hcixb _ _ hb) _ hwΛ hu hwF e1).
  rw hlS hlΛ. exact hlr'.
Qed.

(** G5: [ncc_indices] for a copy constructor: its indices instantiate the
    copy's index telescope after all its fields (run 69: through
    [copy_ncc_indices_gen_t_ag] at the S2/β-lead, no override). *)
Theorem copy_ncc_indices_r15_g_t_ag (wfΣt : wf Σt.1) (hrf : mvp_ctors_allb cmd (mvp_rec_fields_okb C cmd 0) = true)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_copy_orderb D C cmd = true)
  (hlead : mvp_copy_lead_gb lic C cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbk : mvp_beta_key_okb_wylx_g lic lsc ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c : nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs o (mvp_copy_constructor_gt cso csl kc base vc C cmd k c).2))
     (skipn #|mvp_params md| (nested_constructor_result (mvp_copy_constructor_gt cso csl kc base vc C cmd k c).2))
     (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_copy_constructor_gt cso csl kc base vc C cmd k c).2| 0
       (nested_binders_context (caps ++ mvp_copy_indices k bc)))).
Proof.
  intros hb hj.
  have [_ hlr'] := copy_slead_instb hlead hbk hs2k bc c (nth_error_In _ _ hb) (nth_error_In _ _ hj).
  exact (copy_ncc_indices_gen_t_ag wfΣt hcix hassum b0 bc j c hb hj _ (fun _ _ => None) (le_n _) (fun _ _ _ _ => eq_refl) hlr'
    (copy_ncc_typed_r15_g_t_ag wfΣt hrf hrs hro hlead hcix hbk hs2k hassum b0 bc j c hb hj)).
Qed.


(** Run 125 (L2d): the index obligation [copy_ncc_indices_gen_t_ag] for a
    parametric fixed arm ([fxt], [fxs], the sort list [csf] of
    [mvp_copy_sort_sh_ft]); the lead fields are those where the fixed arm
    is the identity ([hfx]). *)
Section CopyIdxF.
Context {fxt : term -> term} {fxs : term -> sort -> sort} {csf : nat -> context -> context}
  {hcf0 : forall q, csf q [] = []}
  {hcfS : forall q d T, csf q (d :: T) = mvp_set_sort (mvp_copy_sort_sh_ft cso fxs C cmd k kc q d) d :: csf (S q) T}.

Lemma csf_length q T : #|csf q T| = #|T|.
Proof. induction T as [|d T IH] in q |- *; [by rw hcf0|]. by rw hcfS /= IH. Qed.

Lemma copy_fields_firstn_gbf fb res' q T n :
  (forall i d, i < n -> nth_error T i = Some d -> fb (q + i) d.(decl_type) = None) ->
  firstn n (nested_constructor_fields target uabs o
    (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) q
       (csf q (mvp_inst_sorts ui T)) res')) =
  firstn n (nested_constructor_fields target uabs o
    (mvp_fields (mvp_copy_field_gft cso fxt kc base vc C cmd k) q
       (csf q (mvp_inst_sorts ui T)) res')).
Proof.
  induction T as [|d T IH] in q, n |- *; intros h; [by cbn [mvp_inst_sorts map]; rw hcf0; destruct n|].
  destruct n as [|n]; [reflexivity|].
  have h0 := h 0 d ltac:(lia) eq_refl. rw Nat.add_0_r in h0.
  cbn [mvp_inst_sorts map]; rw hcfS.
  cbn [mvp_fields nested_constructor_fields firstn].
  f_equal.
  - rw /mvp_copy_field_gbft /mvp_set_sort /=. by rw h0.
  - apply IH. intros i d' hi hd. have := h (S i) d' ltac:(lia) hd. by rw Nat.add_succ_r.
Qed.

Lemma copy_fields_lead_f res' q T n :
  (forall i d, i < n -> nth_error T i = Some d -> no_ind_occ C d.(decl_type)) ->
  (forall i d, i < n -> nth_error T i = Some d ->
     fxt (subst (List.rev k.2) (q + i) d.(decl_type)@[ui]) = subst (List.rev k.2) (q + i) d.(decl_type)@[ui] /\
     fxs (subst (List.rev k.2) (q + i) d.(decl_type)@[ui]) d.(decl_sort)@[ui] = d.(decl_sort)@[ui]) ->
  firstn n (nested_constructor_fields target uabs o
    (mvp_fields (mvp_copy_field_gft cso fxt kc base vc C cmd k) q
       (csf q (mvp_inst_sorts ui T)) res')) =
  mapi_rec (fun i d => vass d.(decl_name) d.(decl_sort)@[ui] (subst (List.rev k.2) i d.(decl_type)@[ui])) (firstn n T) q.
Proof.
  induction T as [|d T IH] in q, n |- *; intros h hfx; [by cbn [mvp_inst_sorts map]; rw hcf0; destruct n|].
  destruct n as [|n]; [reflexivity|].
  have [e0 es0] := hfx 0 d ltac:(lia) eq_refl. rw Nat.add_0_r in e0 es0.
  cbn [mvp_inst_sorts map]; rw hcfS.
  cbn [mvp_set_sort mvp_fields nested_constructor_fields firstn mapi_rec decl_name decl_sort decl_type].
  set (σ0 := mvp_copy_sort_sh_ft _ _ _ _ _ _ _ _).
  have eσ : σ0 = d.(decl_sort)@[ui].
  { rw /σ0 /mvp_copy_sort_sh_ft; cbn [decl_type decl_sort]; rw copy_classify_fixed; [exact (h 0 d ltac:(lia) eq_refl)|].
    exact es0. }
  rw eσ. clear eσ σ0.
  f_equal.
  - rw /mvp_copy_field_gft copy_classify_fixed; [exact (h 0 d ltac:(lia) eq_refl)|].
    change (abstract_ind_instance mt) with (mvp_instance md).
    rw hvc mvp_view_of_term_target e0. reflexivity.
  - apply IH.
    + intros i d' hi hd'. exact (h (S i) d' ltac:(lia) hd').
    + intros i d' hi hd'. rw Nat.add_succ_comm. exact (hfx (S i) d' ltac:(lia) hd').
Qed.

Theorem copy_ncc_indices_gen_f_ag (wfΣt : wf Σt.1) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (g : nat) (fb : nat -> term -> option nested_field_view)
  (hgs : g <= (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))))
  (hfbn : forall i d, i < g -> nth_error (List.rev c.(cstr_args)) i = Some d -> fb i d.(decl_type) = None)
  (hfx : forall i d, i < g -> nth_error (List.rev c.(cstr_args)) i = Some d ->
     fxt (subst (List.rev k.2) i d.(decl_type)@[ui]) = subst (List.rev k.2) i d.(decl_type)@[ui] /\
     fxs (subst (List.rev k.2) i d.(decl_type)@[ui]) d.(decl_sort)@[ui] = d.(decl_sort)@[ui])
  (hlr' : mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hnct : nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) 0
       (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))) :
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs o (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) 0
       (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))))
     (skipn #|mvp_params md| (nested_constructor_result (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) 0
       (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))))
     (List.rev (lift_context #|nested_constructor_fields target uabs o (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) 0
       (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))| 0
       (nested_binders_context (caps ++ mvp_copy_indices k bc)))).
Proof.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hne : cmd.(ind_bodies) <> [] by intros e; rw e nth_error_nil in hb; discriminate.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb)))
    as [cu [_ oc]].
  have hcargs := on_cargs oc.
  have hbody : forall d, In d (List.rev c.(cstr_args)) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. have := proj1 (forallb_forall _ _) (hassum bc c hbI hcI) d hd.
    destruct d as [na [bd|] ty sd]; cbn; [discriminate|reflexivity]. }
  have hcixb := mvp_copy_indices_wb_spec _ _ ue D k cmd hcix.
  have hT : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)).
  { intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rw e.
    apply in_or_app. right. now left. }
  have hwF := copy_nct_wf _ _ _ _ hnct ltac:(rw mvp_params_context; exact mvp_params_wf_target).
  move: hwF. rw mvp_params_context.
  rw nested_parameters_prepend_result copy_prepend_fields rev_app_distr.
  change (List.rev (map nested_binder_decl caps)) with Γc.
  rw mvp_inst_sorts_rev mvp_fields_result.
  set (A := List.rev c.(cstr_args)) in *. set (Λ := List.rev (firstn g A)) in *.
  set (F := nested_constructor_fields _ _ _ _).
  intros hwF.
  have hgA : g <= #|A| := Nat.le_trans _ _ _ hgs (mvp_slead_le target mvp_ssw k 0 A).
  have hlΛ : #|Λ| = g by rw /Λ List.length_rev List.firstn_length_le //.
  have hlF : #|F| = #|A| by rw /F copy_fields_length csf_length /mvp_inst_sorts length_map.
  have eF : List.rev F = List.rev (skipn g F) ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ).
  { rw -{1}(firstn_skipn g F) List.rev_app_distr. f_equal.
    rw /F copy_fields_firstn_gbf; [intros i d hi hd; rw Nat.add_0_l; exact (hfbn i d hi hd)|].
    rw copy_fields_lead_f.
    - intros i d hi hd. exact (proj1 (mvp_slead_spec target mvp_ssw k A 0 i d hd (Nat.lt_le_trans _ _ _ hi hgs))).
    - intros i d hi hd. rw Nat.add_0_l. exact (hfx i d hi hd).
    - apply copy_rev_mapi_vass. intros d hd. apply hbody. rw -(List.firstn_skipn g A). apply in_or_app. now left. }
  destruct (copy_indices_facts _ _ hb (hcixb _ _ hb)) as (hcl & _ & hwi).
  have eI : lift_context #|map nested_binder_decl caps ++ F| 0 (nested_binders_context (caps ++ mvp_copy_indices k bc)) =
    mvp_key_indices k bc ++ Γc.
  { have e : nested_binders_context (caps ++ mvp_copy_indices k bc) = mvp_key_indices k bc ++ Γc.
    { rw /nested_body_indices /= -(fst (copy_indices_wf _ _ hb (hcixb _ _ hb))) /Γc /nested_binders_context map_app rev_app_distr. reflexivity. }
    rw e. apply closed_ctx_lift. change (closedn_ctx 0 (Γc ,,, mvp_key_indices k bc)).
    rw closedn_ctx_app copy_caps_closed_ag /=.
    eapply closedn_ctx_upwards; [|apply Nat.le_0_l]. exact hcl. }
  rw eI rev_app_distr copy_caps_rev.
  rw skipn_all_app_eq; [by rw mvp_params_at_length mvp_params_length|].
  rw /mvp_copy_cindices csf_length /mvp_inst_sorts length_map /= -/A.
  rw eF. rw eF in hwF.
  have hlS : #|List.rev (skipn g F)| = #|A| - g by rw List.length_rev length_skipn hlF.
  have e1 : #|A| = #|Λ| + #|List.rev (skipn g F)| by rw hlS hlΛ; lia.
  have hwA := copy_args_wf A hne hbody hT A [] (eq_sym (app_nil_r A)).
  have hwΛ := copy_lead_wf A _ A [] (eq_sym (app_nil_r A)) hgA hwA.
  have hu : forallb (wf_universes Σu) c.(cstr_indices).
  { refine (ctx_inst_forallb _ _ _ _ _ _ (on_cindices oc)). intros t T ht.
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 (copy_univ_typing _ _ _ hne (unlift_TermTyp ht))))). }
  refine (copy_cap_index_inst_lift_ag wfΣt Λ _ _ b0 bc #|A| hb (hcixb _ _ hb) _ hwΛ hu hwF e1).
  rw hlS hlΛ. exact hlr'.
Qed.
End CopyIdxF.

End CopyT.

(** Run 124 (L2a): the lemmas of Section CopyT at the syntactic sort test
    [mvp_cap_sort_okb] and the syntactic field sorts [mvp_copy_sorts_sh];
    statements unchanged. *)
Let Σu : global_env_ext := (Σ0, cmd.(ind_universes)).
Local Abbreviation cls q t := (mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t).
Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.
Context {lic : context -> list term -> context -> bool} {hlic : mvp_lic_sound Σ0 lic}
  {hlic_of : mvp_lic_le D lic}.
Context {lsc : context -> term -> Sort.t -> bool} {hlsc : mvp_lsc_sound Σ0 lsc}
  {hlsc_of : mvp_lsc_le D lsc}.
Context (base : nat) (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u o (vc v) = nested_field_target target u o v)
  (hcpb : forall b0 bc, nth_error cmd.(ind_bodies) b0 = Some bc ->
     ∑ bt, (nth_error mt.(ind_bodies) (#|md.(ind_bodies)| + (base + b0)) = Some bt) ×
       (bt.(ind_sort) = mvp_cap_sort caps ui cmd bc.(ind_sort)@[ui]) ×
       (bt.(ind_indices) = nested_binders_context (caps ++ mvp_copy_indices k bc))).


Lemma copy_key_sort_wf_g_ag s : wf_sort Σ s -> wf_sort Σ (mvp_cap_sort caps ui cmd s).
Proof. exact (copy_key_sort_wf_g_t_ag (cso:=mvp_cap_sort_okb) s). Qed.

Lemma copy_key_sort_rel s : relevance_of_sort (mvp_cap_sort caps ui cmd s@[ui]) = relevance_of_sort s.
Proof. exact (copy_key_sort_rel_t (cso:=mvp_cap_sort_okb) s). Qed.

Lemma copy_ref_typed_g_ag (Ξ : context) b0 bc args idx : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc -> wf_sort Σ bc.(ind_sort)@[ui] ->
  wf_local Σt (md.(ind_params) ,,, Ξ) ->
  All2 (fun a nb => Σt ;;; md.(ind_params) ,,, Ξ |- a : nb.(nb_type)) args caps ->
  ctx_inst (typing Σt) (md.(ind_params) ,,, Ξ) idx (List.rev (mvp_key_indices k bc)) ->
  Σt ;;; md.(ind_params) ,,, Ξ |- tInd (mkInd target (#|md.(ind_bodies)| + (base + b0))) uabs
    (mvp_params_at #|md.(ind_params)| #|Ξ| ++ (args ++ idx)) : tSort (mvp_cap_sort caps ui cmd bc.(ind_sort)@[ui]).
Proof. exact (copy_ref_typed_g_t_ag (cso:=mvp_cap_sort_okb) base hcpb Ξ b0 bc args idx). Qed.

Lemma orig_occ_typed_g_ag (eb : base = mvp_base D kn target md k) (wfΣt : wf Σt.1) (A : context) g Ξ1 d Ξ2 ind bc Ξc Ξr :
  mvp_fix_inv g Ξ1 Ξc ->
  (forall j, In j (mvp_occ_captures D #|Ξ1| d.(decl_type)) -> j < #|Ξ1| /\
     exists e, nth_error Ξ1 (#|Ξ1| - S j) = Some e /\
       mvp_occurrence D kn target md g (#|Ξ1| - S j) e.(decl_type) = None /\ closedn 0 e.(decl_type)) ->
  map nb_type (mvp_cap_binders kn target A #|Ξ1| (mvp_occ_captures D #|Ξ1| d.(decl_type))) = map nb_type caps ->
  A = Ξ1 ++ d :: Ξ2 ->
  Σs ;;; md.(ind_params) ,,, List.rev Ξ1 |- d.(decl_type) : tSort d.(decl_sort) ->
  mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = Some (ind, k) ->
  nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc -> subst_instance k.1.2 bc.(ind_sort) = d.(decl_sort) ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_orig_inst_cvb (mvp_late_cve mvp_ex D kn md) D kn md (md.(ind_params) ,,, List.rev (firstn g A)) (#|Ξ1| - g) k d.(decl_type) ->
  #|Ξc| = #|Ξ1| -> Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A)) -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  Σt ;;; md.(ind_params) ,,, Ξc |- nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| d.(decl_type)) :
    tSort (mvp_cap_sort caps ui cmd d.(decl_sort)).
Proof. exact (orig_occ_typed_g_t_ag (cso:=mvp_cap_sort_okb) base hcpb eb wfΣt A g Ξ1 d Ξ2 ind bc Ξc Ξr). Qed.

Definition copy_born_ok (A : context) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop) : Type :=
  forall Ξ1 d Ξ2 v Ξc, A = Ξ1 ++ d :: Ξ2 -> fb #|Ξ1| d.(decl_type) = Some v -> #|Ξc| = #|Ξ1| ->
     wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) -> copy_cinv4 fb P Ξ1 Ξc ->
     (Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- nested_field_target target uabs o v :
        tSort (mvp_copy_sort_sh target C cmd k kc #|Ξ1| (mvp_set_sort d.(decl_sort)@[ui] d))) ×
     (relevance_of_sort (mvp_copy_sort_sh target C cmd k kc #|Ξ1| (mvp_set_sort d.(decl_sort)@[ui] d)) =
      relevance_of_sort d.(decl_sort)).

Lemma copy_fields_typed_gbl_ag {xo : list term -> term -> term -> bool} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1) (A : context) (g g1 : nat) (hg1 : g1 <= g) (res : nat -> list term) (ri : nat) (s : sort)
  (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hbg : copy_born_lead A fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', A = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' -> G Ξ1)
  (hne : cmd.(ind_bodies) <> [])
  (hcix : forall b cb, nth_error cmd.(ind_bodies) b = Some cb ->
     mvp_copy_ix_wb mvp_wx cvx ue D k cb)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hgl : g <= mvp_lead C A)
  (hgb : forall i d, nth_error A i = Some d -> i < g -> mvp_beta target (subst (List.rev k.2) i d.(decl_type)@[ui]) = None)
  (hgs : forall i d, nth_error A i = Some d -> i < g ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) i d.(decl_type)@[ui]) = false)
  (hs2rel : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true ->
     mvp_s2_relb (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d = true)
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None ->
     g < #|Ξ1| -> mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 A)) g1 #|Ξ1| d)
  (hbeta : forall Ξ1 d Ξ2 t', A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' ->
     mvp_beta_okb (mvp_beta_aok (Some []))
       (mvp_beta_xokx xo ue D (L Ξ1 ++ mvp_cap_doms caps) (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))
       (L Ξ1 ++ mvp_cap_doms caps)
       (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true /\
     (negb (isSome (mvp_beta_src target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))) &&
      mvp_beta_redb ue D target md (#|caps| + #|Ξ1|) t' d.(decl_sort)@[ui] ||
      mvp_beta_alt_mt ue D target md mtb caps k cmd #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d.(decl_sort)@[ui]) = true)
  (hrec : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) = false ->
     fb #|Ξ1| d.(decl_type) = None ->
     (∑ b idx cb, (cls #|Ξ1| d.(decl_type) = mk_rec b idx) × ((nth_error cmd.(ind_bodies) b = Some cb) ×
       ((cb.(ind_sort) = d.(decl_sort)) ×
        mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (#|Ξ1| - g) idx
          (mvp_index_tele (g) cb)))) +
     (∑ na s1 s2 X b idx cb, (cls #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b idx) × (nth_error cmd.(ind_bodies) b = Some cb) ×
       (cb.(ind_sort) = s2) × (Sort.sort_of_product s1 s2 = d.(decl_sort)) × mvp_copy_late_termb D cmd #|Ξ1| X s1 ×
       mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (S (#|Ξ1| - g)) idx
          (mvp_index_tele (g) cb)))
  (hborn : copy_born_ok A fb P)
  (hres : forall Ξ', #|Ξ'| = #|A| - g ->
     wf_local Σt (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc)) ->
     nested_constructor_typed Σt target uabs o ri s
       (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc))
       (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) ->
  (#|Ξ1| <= g -> Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev Ξ1))) ->
  (g <= #|Ξ1| -> ∑ Ξ', Ξc = Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ->
  (G Ξ1 -> forall i A0, nth_error (L Ξ1) i = Some A0 -> closedn 0 A0 ->
     Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- tRel i : A0) ->
  copy_cinv4 fb P Ξ1 Ξc ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, (Ξc ++ Γc))
    (mvp_fields (mvp_copy_field_gb kc base vc fb C cmd k) #|Ξ1|
       (mvp_copy_sorts_sh target C cmd k kc #|Ξ1| (mvp_inst_sorts ui T)) res).
Proof. exact (copy_fields_typed_gbl_t_ag (cso:=mvp_cap_sort_okb) (csl:=mvp_copy_sorts_sh target C cmd k kc) (hcsl0:=fun _ => eq_refl) (hcslS:=fun _ _ _ => eq_refl) base vc hvc hcpb (xo:=xo) hxo wfΣt A g g1 hg1 res ri s fb P L G hLlen hGL hbg hGb hne hcix hbody hT hgl hgb hgs hs2rel hlate hbeta hrec hborn hres). Qed.

Lemma copy_fields_typed_gb_ag (wfΣt : wf Σt.1) (A : context) (g g1 : nat) (hg1 : g1 <= g) (res : nat -> list term) (ri : nat) (s : sort)
  (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (hbg : copy_born_lead A fb g) (hbnb : copy_born_beta A fb)
  (hne : cmd.(ind_bodies) <> [])
  (hcix : forall b cb, nth_error cmd.(ind_bodies) b = Some cb ->
     mvp_copy_ix_wb mvp_wx cvx ue D k cb)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hgl : g <= mvp_lead C A)
  (hgb : forall i d, nth_error A i = Some d -> i < g -> mvp_beta target (subst (List.rev k.2) i d.(decl_type)@[ui]) = None)
  (hgs : forall i d, nth_error A i = Some d -> i < g ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) i d.(decl_type)@[ui]) = false)
  (hs2rel : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true ->
     mvp_s2_relb (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d = true)
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None ->
     g < #|Ξ1| -> mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 A)) g1 #|Ξ1| d)
  (hbeta : forall Ξ1 d Ξ2 t', A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' ->
     mvp_beta_okb (mvp_beta_aok (Some []))
       (mvp_beta_xokw ue D (mvp_beta_fdl target k 0 Ξ1 [] ++ mvp_cap_doms caps) (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))
       (mvp_beta_fdl target k 0 Ξ1 [] ++ mvp_cap_doms caps)
       (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true /\
     (negb (isSome (mvp_beta_src target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))) &&
      mvp_beta_redb ue D target md (#|caps| + #|Ξ1|) t' d.(decl_sort)@[ui] ||
      mvp_beta_alt_mt ue D target md mtb caps k cmd #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d.(decl_sort)@[ui]) = true)
  (hrec : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) = false ->
     fb #|Ξ1| d.(decl_type) = None ->
     (∑ b idx cb, (cls #|Ξ1| d.(decl_type) = mk_rec b idx) × ((nth_error cmd.(ind_bodies) b = Some cb) ×
       ((cb.(ind_sort) = d.(decl_sort)) ×
        mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (#|Ξ1| - g) idx
          (mvp_index_tele (g) cb)))) +
     (∑ na s1 s2 X b idx cb, (cls #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b idx) × (nth_error cmd.(ind_bodies) b = Some cb) ×
       (cb.(ind_sort) = s2) × (Sort.sort_of_product s1 s2 = d.(decl_sort)) × mvp_copy_late_termb D cmd #|Ξ1| X s1 ×
       mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (S (#|Ξ1| - g)) idx
          (mvp_index_tele (g) cb)))
  (hborn : copy_born_ok A fb P)
  (hres : forall Ξ', #|Ξ'| = #|A| - g ->
     wf_local Σt (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc)) ->
     nested_constructor_typed Σt target uabs o ri s
       (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc))
       (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) ->
  (#|Ξ1| <= g -> Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev Ξ1))) ->
  (g <= #|Ξ1| -> ∑ Ξ', Ξc = Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ->
  (copy_nb fb Ξ1 -> forall i A0, nth_error (mvp_beta_fdl target k 0 Ξ1 []) i = Some A0 -> closedn 0 A0 ->
     Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- tRel i : A0) ->
  copy_cinv4 fb P Ξ1 Ξc ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, (Ξc ++ Γc))
    (mvp_fields (mvp_copy_field_gb kc base vc fb C cmd k) #|Ξ1|
       (mvp_copy_sorts_sh target C cmd k kc #|Ξ1| (mvp_inst_sorts ui T)) res).
Proof. exact (copy_fields_typed_gb_t_ag (cso:=mvp_cap_sort_okb) (csl:=mvp_copy_sorts_sh target C cmd k kc) (hcsl0:=fun _ => eq_refl) (hcslS:=fun _ _ _ => eq_refl) base vc hvc hcpb wfΣt A g g1 hg1 res ri s fb P hbg hbnb hne hcix hbody hT hgl hgb hgs hs2rel hlate hbeta hrec hborn hres). Qed.

Lemma copy_fields_typed_gbb_ag (wfΣt : wf Σt.1) (A : context) (g g1 : nat) (hg1 : g1 <= g) (res : nat -> list term) (ri : nat) (s : sort)
  (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (hbg : copy_born_lead A fb g)
  (hne : cmd.(ind_bodies) <> [])
  (hcix : forall b cb, nth_error cmd.(ind_bodies) b = Some cb ->
     mvp_copy_ix_wb mvp_wx cvx ue D k cb)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hgl : g <= mvp_lead C A)
  (hgb : forall i d, nth_error A i = Some d -> i < g -> mvp_beta target (subst (List.rev k.2) i d.(decl_type)@[ui]) = None)
  (hgs : forall i d, nth_error A i = Some d -> i < g ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) i d.(decl_type)@[ui]) = false)
  (hs2rel : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true ->
     mvp_s2_relb (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d = true)
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None ->
     g < #|Ξ1| -> mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 A)) g1 #|Ξ1| d)
  (hbeta : forall Ξ1 d Ξ2 t', A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' ->
     mvp_beta_okb (mvp_beta_aok (Some []))
       (mvp_beta_xokw ue D (mvp_beta_fdl_b fb 0 Ξ1 [] ++ mvp_cap_doms caps) (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))
       (mvp_beta_fdl_b fb 0 Ξ1 [] ++ mvp_cap_doms caps)
       (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true /\
     (negb (isSome (mvp_beta_src target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))) &&
      mvp_beta_redb ue D target md (#|caps| + #|Ξ1|) t' d.(decl_sort)@[ui] ||
      mvp_beta_alt_mt ue D target md mtb caps k cmd #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d.(decl_sort)@[ui]) = true)
  (hrec : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) = false ->
     fb #|Ξ1| d.(decl_type) = None ->
     (∑ b idx cb, (cls #|Ξ1| d.(decl_type) = mk_rec b idx) × ((nth_error cmd.(ind_bodies) b = Some cb) ×
       ((cb.(ind_sort) = d.(decl_sort)) ×
        mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (#|Ξ1| - g) idx
          (mvp_index_tele (g) cb)))) +
     (∑ na s1 s2 X b idx cb, (cls #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b idx) × (nth_error cmd.(ind_bodies) b = Some cb) ×
       (cb.(ind_sort) = s2) × (Sort.sort_of_product s1 s2 = d.(decl_sort)) × mvp_copy_late_termb D cmd #|Ξ1| X s1 ×
       mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (S (#|Ξ1| - g)) idx
          (mvp_index_tele (g) cb)))
  (hborn : copy_born_ok A fb P)
  (hres : forall Ξ', #|Ξ'| = #|A| - g ->
     wf_local Σt (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc)) ->
     nested_constructor_typed Σt target uabs o ri s
       (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc))
       (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) ->
  (#|Ξ1| <= g -> Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev Ξ1))) ->
  (g <= #|Ξ1| -> ∑ Ξ', Ξc = Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ->
  (forall i A0, nth_error (mvp_beta_fdl_b fb 0 Ξ1 []) i = Some A0 -> closedn 0 A0 ->
     Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- tRel i : A0) ->
  copy_cinv4 fb P Ξ1 Ξc ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, (Ξc ++ Γc))
    (mvp_fields (mvp_copy_field_gb kc base vc fb C cmd k) #|Ξ1|
       (mvp_copy_sorts_sh target C cmd k kc #|Ξ1| (mvp_inst_sorts ui T)) res).
Proof. exact (copy_fields_typed_gbb_t_ag (cso:=mvp_cap_sort_okb) (csl:=mvp_copy_sorts_sh target C cmd k kc) (hcsl0:=fun _ => eq_refl) (hcslS:=fun _ _ _ => eq_refl) base vc hvc hcpb wfΣt A g g1 hg1 res ri s fb P hbg hne hcix hbody hT hgl hgb hgs hs2rel hlate hbeta hrec hborn hres). Qed.

Theorem copy_ncc_typed_genlx_ag {xo : list term -> term -> term -> bool} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_order_gb lsc ue D target C k cmd = true)
  (hlead : mvp_copy_lead_gb lic C cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (g : nat) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hbc : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta_fieldb_x xo ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some (L Ξ1)) #|caps| (mvp_cap_doms caps) k #|Ξ1| d /\
     (no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab target k #|Ξ1| d = false ->
      negb (mvp_no_betab target k 0 Ξ1) -> mvp_late_lt_g lsc ue D target cmd k (List.rev c.(cstr_args)) #|Ξ1| d))
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hglead : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hglate : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None -> g < #|Ξ1| ->
     let g1 := Nat.min (mvp_slead target true k 0 (List.rev c.(cstr_args))) g in
     mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 (List.rev c.(cstr_args)))) g1 #|Ξ1| d)
  (hrf : forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> no_ind_occ C d.(decl_type) = false ->
     fb q d.(decl_type) = None -> cls q d.(decl_type) <> mk_fixed)
  (hbg : copy_born_lead (List.rev c.(cstr_args)) fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' -> G Ξ1)
  (hborn : copy_born_ok (List.rev c.(cstr_args)) fb P) :
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gb kc base vc fb C cmd k) 0
       (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q))).
Proof. exact (copy_ncc_typed_genlx_t_ag (cso:=mvp_cap_sort_okb) (csl:=mvp_copy_sorts_sh target C cmd k kc) (hcsl0:=fun _ => eq_refl) (hcslS:=fun _ _ _ => eq_refl) base vc hvc hcpb (xo:=xo) hxo wfΣt hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj g fb P L G hLlen hGL hbc hgs hglead hglate hrf hbg hGb hborn). Qed.

Definition copy_ncc_typed_genl_ag := copy_ncc_typed_genlx_ag (mvp_xoko_sound ue hue).

Theorem copy_ncc_typed_gen_ag (wfΣt : wf Σt.1)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_order_gb lsc ue D target C k cmd = true)
  (hlead : mvp_copy_lead_gb lic C cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbk : mvp_beta_key_okb_wylx_g lic lsc ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (g : nat) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hglead : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hglate : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None -> g < #|Ξ1| ->
     let g1 := Nat.min (mvp_slead target true k 0 (List.rev c.(cstr_args))) g in
     mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 (List.rev c.(cstr_args)))) g1 #|Ξ1| d)
  (hrf : forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> no_ind_occ C d.(decl_type) = false ->
     fb q d.(decl_type) = None -> cls q d.(decl_type) <> mk_fixed)
  (hbg : copy_born_lead (List.rev c.(cstr_args)) fb g) (hbnb : copy_born_beta (List.rev c.(cstr_args)) fb)
  (hborn : copy_born_ok (List.rev c.(cstr_args)) fb P) :
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gb kc base vc fb C cmd k) 0
       (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q))).
Proof. exact (copy_ncc_typed_gen_t_ag (cso:=mvp_cap_sort_okb) (csl:=mvp_copy_sorts_sh target C cmd k kc) (hcsl0:=fun _ => eq_refl) (hcslS:=fun _ _ _ => eq_refl) base vc hvc hcpb wfΣt hrs hro hlead hcix hbk hs2k hassum b0 bc j c hb hj g fb P hgs hglead hglate hrf hbg hbnb hborn). Qed.

Theorem copy_ncc_typed_genb_ag (wfΣt : wf Σt.1)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_order_gb lsc ue D target C k cmd = true)
  (hlead : mvp_copy_lead_gb lic C cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (g : nat) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (hbc : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta_fieldb_w ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some (mvp_beta_fdl_b fb 0 Ξ1 [])) #|caps| (mvp_cap_doms caps) k #|Ξ1| d /\
     (no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab target k #|Ξ1| d = false ->
      negb (mvp_no_betab target k 0 Ξ1) -> mvp_late_lt_g lsc ue D target cmd k (List.rev c.(cstr_args)) #|Ξ1| d))
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hglead : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hglate : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None -> g < #|Ξ1| ->
     let g1 := Nat.min (mvp_slead target true k 0 (List.rev c.(cstr_args))) g in
     mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 (List.rev c.(cstr_args)))) g1 #|Ξ1| d)
  (hrf : forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> no_ind_occ C d.(decl_type) = false ->
     fb q d.(decl_type) = None -> cls q d.(decl_type) <> mk_fixed)
  (hbg : copy_born_lead (List.rev c.(cstr_args)) fb g)
  (hborn : copy_born_ok (List.rev c.(cstr_args)) fb P) :
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gb kc base vc fb C cmd k) 0
       (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q))).
Proof. exact (copy_ncc_typed_genb_t_ag (cso:=mvp_cap_sort_okb) (csl:=mvp_copy_sorts_sh target C cmd k kc) (hcsl0:=fun _ => eq_refl) (hcslS:=fun _ _ _ => eq_refl) base vc hvc hcpb wfΣt hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj g fb P hbc hgs hglead hglate hrf hbg hborn). Qed.

Theorem copy_ncc_typed_r15_g_ag (wfΣt : wf Σt.1) (hrf : mvp_ctors_allb cmd (mvp_rec_fields_okb C cmd 0) = true)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_copy_orderb D C cmd = true)
  (hlead : mvp_copy_lead_gb lic C cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbk : mvp_beta_key_okb_wylx_g lic lsc ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c : nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md)) (mvp_copy_constructor_g kc base vc C cmd k c).2.
Proof. exact (copy_ncc_typed_r15_g_t_ag (cso:=mvp_cap_sort_okb) (csl:=mvp_copy_sorts_sh target C cmd k kc) (hcsl0:=fun _ => eq_refl) (hcslS:=fun _ _ _ => eq_refl) base vc hvc hcpb wfΣt hrf hrs hro hlead hcix hbk hs2k hassum b0 bc j c). Qed.

Lemma copy_fields_lead res' q T n :
  (forall i d, i < n -> nth_error T i = Some d -> no_ind_occ C d.(decl_type)) ->
  (forall i d, i < n -> nth_error T i = Some d -> mvp_beta target (subst (List.rev k.2) (q + i) d.(decl_type)@[ui]) = None) ->
  (forall i d, i < n -> nth_error T i = Some d -> mvp_s2b target mvp_ssw (subst (List.rev k.2) (q + i) d.(decl_type)@[ui]) = false) ->
  firstn n (nested_constructor_fields target uabs o
    (mvp_fields (mvp_copy_field_g kc base vc C cmd k) q
       (mvp_copy_sorts_sh target C cmd k kc q (mvp_inst_sorts ui T)) res')) =
  mapi_rec (fun i d => vass d.(decl_name) d.(decl_sort)@[ui] (subst (List.rev k.2) i d.(decl_type)@[ui])) (firstn n T) q.
Proof. exact (copy_fields_lead_t (cso:=mvp_cap_sort_okb) (csl:=mvp_copy_sorts_sh target C cmd k kc) (hcsl0:=fun _ => eq_refl) (hcslS:=fun _ _ _ => eq_refl) base vc hvc res' q T n). Qed.

Lemma copy_fields_firstn_gb fb res' q T n :
  (forall i d, i < n -> nth_error T i = Some d -> fb (q + i) d.(decl_type) = None) ->
  firstn n (nested_constructor_fields target uabs o
    (mvp_fields (mvp_copy_field_gb kc base vc fb C cmd k) q
       (mvp_copy_sorts_sh target C cmd k kc q (mvp_inst_sorts ui T)) res')) =
  firstn n (nested_constructor_fields target uabs o
    (mvp_fields (mvp_copy_field_g kc base vc C cmd k) q
       (mvp_copy_sorts_sh target C cmd k kc q (mvp_inst_sorts ui T)) res')).
Proof. exact (copy_fields_firstn_gb_t (cso:=mvp_cap_sort_okb) (csl:=mvp_copy_sorts_sh target C cmd k kc) (hcsl0:=fun _ => eq_refl) (hcslS:=fun _ _ _ => eq_refl) base vc fb res' q T n). Qed.

Theorem copy_ncc_indices_gen_ag (wfΣt : wf Σt.1) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (g : nat) (fb : nat -> term -> option nested_field_view)
  (hgs : g <= (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))))
  (hfbn : forall i d, i < g -> nth_error (List.rev c.(cstr_args)) i = Some d -> fb i d.(decl_type) = None)
  (hlr' : mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hnct : nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gb kc base vc fb C cmd k) 0
       (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))) :
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs o (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gb kc base vc fb C cmd k) 0
       (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))))
     (skipn #|mvp_params md| (nested_constructor_result (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gb kc base vc fb C cmd k) 0
       (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))))
     (List.rev (lift_context #|nested_constructor_fields target uabs o (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gb kc base vc fb C cmd k) 0
       (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))| 0
       (nested_binders_context (caps ++ mvp_copy_indices k bc)))).
Proof. exact (copy_ncc_indices_gen_t_ag (cso:=mvp_cap_sort_okb) (csl:=mvp_copy_sorts_sh target C cmd k kc) (hcsl0:=fun _ => eq_refl) (hcslS:=fun _ _ _ => eq_refl) base vc hvc wfΣt hcix hassum b0 bc j c hb hj g fb hgs hfbn hlr' hnct). Qed.

Theorem copy_ncc_indices_r15_g_ag (wfΣt : wf Σt.1) (hrf : mvp_ctors_allb cmd (mvp_rec_fields_okb C cmd 0) = true)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_copy_orderb D C cmd = true)
  (hlead : mvp_copy_lead_gb lic C cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbk : mvp_beta_key_okb_wylx_g lic lsc ue D target md (mvp_beta_alt_mt ue D target md mtb caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c : nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs o (mvp_copy_constructor_g kc base vc C cmd k c).2))
     (skipn #|mvp_params md| (nested_constructor_result (mvp_copy_constructor_g kc base vc C cmd k c).2))
     (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_copy_constructor_g kc base vc C cmd k c).2| 0
       (nested_binders_context (caps ++ mvp_copy_indices k bc)))).
Proof. exact (copy_ncc_indices_r15_g_t_ag (cso:=mvp_cap_sort_okb) (csl:=mvp_copy_sorts_sh target C cmd k kc) (hcsl0:=fun _ => eq_refl) (hcslS:=fun _ _ _ => eq_refl) base vc hvc hcpb wfΣt hrf hrs hro hlead hcix hbk hs2k hassum b0 bc j c). Qed.



End CopyA.

(** Run 127 (D126-1 (c)): the old names, at the argument check [hargs]. *)
Local Ltac mvp_ag_ty t := first
  [ let T := type of (t copy_caps_ok (mvp_agbx (copy_subslet_tgt_args copy_caps_ok))) in exact T
  | let T := type of (t copy_caps_ok) in exact T
  | let T := type of (t (mvp_agbx (copy_subslet_tgt_args copy_caps_ok))) in exact T ].
Local Ltac mvp_ag_tm t := first
  [ exact (t copy_caps_ok (mvp_agbx (copy_subslet_tgt_args copy_caps_ok)))
  | exact (t copy_caps_ok)
  | exact (t (mvp_agbx (copy_subslet_tgt_args copy_caps_ok))) ].

Lemma copy_arg_src : ltac:(mvp_ag_ty (@copy_arg_src_ag)).
Proof. mvp_ag_tm (@copy_arg_src_ag). Qed.
#[global] Arguments copy_arg_src a p _ : assert.
Lemma copy_arg_tgt : ltac:(mvp_ag_ty (@copy_arg_tgt_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_ag). Qed.
#[global] Arguments copy_arg_tgt wfΣt a p _ _ : assert.
Lemma copy_arg_tgt_g : ltac:(mvp_ag_ty (@copy_arg_tgt_g_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_g_ag). Qed.
#[global] Arguments copy_arg_tgt_g wfΣt a p _ _ : assert.
Lemma copy_arg_tgt_hole : ltac:(mvp_ag_ty (@copy_arg_tgt_hole_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_hole_ag). Qed.
#[global] Arguments copy_arg_tgt_hole wfΣt a p _ : assert.
Lemma copy_arg_tgt_hole_p : ltac:(mvp_ag_ty (@copy_arg_tgt_hole_p_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_hole_p_ag). Qed.
#[global] Arguments copy_arg_tgt_hole_p wfΣt a p _ : assert.
Lemma copy_arg_tgt_lamupc : ltac:(mvp_ag_ty (@copy_arg_tgt_lamupc_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_lamupc_ag). Qed.
#[global] Arguments copy_arg_tgt_lamupc wfΣt a p _ _ : assert.
Lemma copy_arg_tgt_lamupx : ltac:(mvp_ag_ty (@copy_arg_tgt_lamupx_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_lamupx_ag). Qed.
#[global] Arguments copy_arg_tgt_lamupx wfΣt a p _ _ : assert.
Lemma copy_arg_tgt_open : ltac:(mvp_ag_ty (@copy_arg_tgt_open_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_open_ag). Qed.
#[global] Arguments copy_arg_tgt_open wfΣt a p _ : assert.
Lemma copy_arg_tgt_open_d : ltac:(mvp_ag_ty (@copy_arg_tgt_open_d_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_open_d_ag). Qed.
#[global] Arguments copy_arg_tgt_open_d wfΣt b%_bool_scope hb%_function_scope a p _.
Lemma copy_arg_tgt_open_g : ltac:(mvp_ag_ty (@copy_arg_tgt_open_g_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_open_g_ag). Qed.
#[global] Arguments copy_arg_tgt_open_g wfΣt cv%_function_scope hcvs b%_bool_scope hb%_function_scope a p _.
Lemma copy_arg_tgt_open_i : ltac:(mvp_ag_ty (@copy_arg_tgt_open_i_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_open_i_ag). Qed.
#[global] Arguments copy_arg_tgt_open_i wfΣt b%_bool_scope hb%_function_scope a p _.
Lemma copy_arg_tgt_r10 : ltac:(mvp_ag_ty (@copy_arg_tgt_r10_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_r10_ag). Qed.
#[global] Arguments copy_arg_tgt_r10 wfΣt a p _ _ : assert.
Lemma copy_arg_tgt_r10_g : ltac:(mvp_ag_ty (@copy_arg_tgt_r10_g_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_r10_g_ag). Qed.
#[global] Arguments copy_arg_tgt_r10_g wfΣt a p _ _ : assert.
Lemma copy_arg_tgt_r14_g : ltac:(mvp_ag_ty (@copy_arg_tgt_r14_g_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_r14_g_ag). Qed.
#[global] Arguments copy_arg_tgt_r14_g wfΣt a p _ _ : assert.
Lemma copy_arg_tgt_s5 : ltac:(mvp_ag_ty (@copy_arg_tgt_s5_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_s5_ag). Qed.
#[global] Arguments copy_arg_tgt_s5 wfΣt a p _ _ : assert.
Lemma copy_arg_tgt_s5_g : ltac:(mvp_ag_ty (@copy_arg_tgt_s5_g_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_s5_g_ag). Qed.
#[global] Arguments copy_arg_tgt_s5_g wfΣt a p _ _ : assert.
Lemma copy_arg_tgt_upcopy : ltac:(mvp_ag_ty (@copy_arg_tgt_upcopy_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_upcopy_ag). Qed.
#[global] Arguments copy_arg_tgt_upcopy wfΣt a p _ _ : assert.
Lemma copy_arity_wf_g : ltac:(mvp_ag_ty (@copy_arity_wf_g_ag)).
Proof. mvp_ag_tm (@copy_arity_wf_g_ag). Qed.
#[global] Arguments copy_arity_wf_g {cvx}%_function_scope {hcvx} b0%_nat_scope bc _ _.
Lemma copy_beta_clam_leaf_typed : ltac:(mvp_ag_ty (@copy_beta_clam_leaf_typed_ag)).
Proof. mvp_ag_tm (@copy_beta_clam_leaf_typed_ag). Qed.
#[global] Arguments copy_beta_clam_leaf_typed {aok xok}%_function_scope wfΣt cands%_list_scope X (Ξ doms)%_list_scope s0 t' _ _%_function_scope _ _ _ _%_function_scope _.
Lemma copy_beta_clam_typed : ltac:(mvp_ag_ty (@copy_beta_clam_typed_ag)).
Proof. mvp_ag_tm (@copy_beta_clam_typed_ag). Qed.
#[global] Arguments copy_beta_clam_typed {aok xok}%_function_scope wfΣt hxok%_function_scope cands%_list_scope X (Ξ doms)%_list_scope s t' _ _ _ _%_function_scope _.
Definition copy_beta_clam_typed_w := ltac:(mvp_ag_tm (@copy_beta_clam_typed_w_ag)).
#[global] Arguments copy_beta_clam_typed_w {aok}%_function_scope wfΣt cands%_list_scope X (Ξ doms)%_list_scope s0 t' _ _ _ _%_function_scope _.
Lemma copy_beta_clam_typed_x : ltac:(mvp_ag_ty (@copy_beta_clam_typed_x_ag)).
Proof. mvp_ag_tm (@copy_beta_clam_typed_x_ag). Qed.
#[global] Arguments copy_beta_clam_typed_x {aok xo}%_function_scope hxo wfΣt cands%_list_scope X (Ξ doms)%_list_scope s0 t' _ _ _ _%_function_scope _.
Lemma copy_cap_index_inst : ltac:(mvp_ag_ty (@copy_cap_index_inst_ag)).
Proof. mvp_ag_tm (@copy_cap_index_inst_ag). Qed.
#[global] Arguments copy_cap_index_inst {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} wfΣt Λ Ξ' idx%_list_scope b0%_nat_scope bc q%_nat_scope _ _ _ _ _ _ _.
Lemma copy_cap_index_inst_lift : ltac:(mvp_ag_ty (@copy_cap_index_inst_lift_ag)).
Proof. mvp_ag_tm (@copy_cap_index_inst_lift_ag). Qed.
#[global] Arguments copy_cap_index_inst_lift {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} wfΣt Λ Ξ' idx%_list_scope b0%_nat_scope bc q%_nat_scope _ _ _ _ _ _ _.
Lemma copy_cap_typed : ltac:(mvp_ag_ty (@copy_cap_typed_ag)).
Proof. mvp_ag_tm (@copy_cap_typed_ag). Qed.
#[global] Arguments copy_cap_typed nb _ : assert.
Lemma copy_caps_all : ltac:(mvp_ag_ty (@copy_caps_all_ag)).
Proof. mvp_ag_tm (@copy_caps_all_ag). Qed.
#[global] Arguments copy_caps_all wfΣt Ξ%_list_scope _.
Lemma copy_caps_app : ltac:(mvp_ag_ty (@copy_caps_app_ag)).
Proof. mvp_ag_tm (@copy_caps_app_ag). Qed.
#[global] Arguments copy_caps_app Ξ%_list_scope.
Lemma copy_caps_closed : ltac:(mvp_ag_ty (@copy_caps_closed_ag)).
Proof. mvp_ag_tm (@copy_caps_closed_ag). Qed.
Lemma copy_caps_closedb : ltac:(mvp_ag_ty (@copy_caps_closedb_ag)).
Proof. mvp_ag_tm (@copy_caps_closedb_ag). Qed.
#[global] Arguments copy_caps_closedb nb _ : assert.
Lemma copy_caps_fixed : ltac:(mvp_ag_ty (@copy_caps_fixed_ag)).
Proof. mvp_ag_tm (@copy_caps_fixed_ag). Qed.
Lemma copy_caps_src : ltac:(mvp_ag_ty (@copy_caps_src_ag)).
Proof. mvp_ag_tm (@copy_caps_src_ag). Qed.
Lemma copy_caps_wf0 : ltac:(mvp_ag_ty (@copy_caps_wf0_ag)).
Proof. mvp_ag_tm (@copy_caps_wf0_ag). Qed.
Lemma copy_caps_wf_gen : ltac:(mvp_ag_ty (@copy_caps_wf_gen_ag)).
Proof. mvp_ag_tm (@copy_caps_wf_gen_ag). Qed.
#[global] Arguments copy_caps_wf_gen Σ' _%_function_scope Γ _.
Lemma copy_caps_wf_src : ltac:(mvp_ag_ty (@copy_caps_wf_src_ag)).
Proof. mvp_ag_tm (@copy_caps_wf_src_ag). Qed.
#[global] Arguments copy_caps_wf_src Γ _ : assert.
Lemma copy_caps_wf_tgt : ltac:(mvp_ag_ty (@copy_caps_wf_tgt_ag)).
Proof. mvp_ag_tm (@copy_caps_wf_tgt_ag). Qed.
#[global] Arguments copy_caps_wf_tgt wfΣt Γ _ : assert.
Lemma copy_clam_src : ltac:(mvp_ag_ty (@copy_clam_src_ag)).
Proof. mvp_ag_tm (@copy_clam_src_ag). Qed.
#[global] Arguments copy_clam_src a p _ : assert.
Lemma copy_clam_tgt : ltac:(mvp_ag_ty (@copy_clam_tgt_ag)).
Proof. mvp_ag_tm (@copy_clam_tgt_ag). Qed.
#[global] Arguments copy_clam_tgt na sA j%_nat_scope bd A idx%_list_scope _ _ _.
Lemma copy_clamn_tgt : ltac:(mvp_ag_ty (@copy_clamn_tgt_ag)).
Proof. mvp_ag_tm (@copy_clamn_tgt_ag). Qed.
#[global] Arguments copy_clamn_tgt a p _ : assert.
Lemma copy_dsubslet : ltac:(mvp_ag_ty (@copy_dsubslet_ag)).
Proof. mvp_ag_tm (@copy_dsubslet_ag). Qed.
#[global] Arguments copy_dsubslet wfΣt args%_list_scope ps (prev safe)%_list_scope Δ _ _.
Lemma copy_fields_typed_gb : ltac:(mvp_ag_ty (@copy_fields_typed_gb_ag)).
Proof. mvp_ag_tm (@copy_fields_typed_gb_ag). Qed.
#[global] Arguments copy_fields_typed_gb {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt A (g g1)%_nat_scope hg1 res%_function_scope ri%_nat_scope s (fb P)%_function_scope hbg hbnb hne (hcix hbody hT)%_function_scope hgl (hgb hgs hs2rel hlate hbeta hrec)%_function_scope hborn hres%_function_scope (T Ξ1 Ξc)%_list_scope _ _ _ (_ _ _)%_function_scope _.
Lemma copy_fields_typed_gb_t : ltac:(mvp_ag_ty (@copy_fields_typed_gb_t_ag)).
Proof. mvp_ag_tm (@copy_fields_typed_gb_t_ag). Qed.
#[global] Arguments copy_fields_typed_gb_t {cso csl hcsl0 hcslS cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt A (g g1)%_nat_scope hg1 res%_function_scope ri%_nat_scope s (fb P)%_function_scope hbg hbnb hne (hcix hbody hT)%_function_scope hgl (hgb hgs hs2rel hlate hbeta hrec)%_function_scope hborn hres%_function_scope (T Ξ1 Ξc)%_list_scope _ _ _ (_ _ _)%_function_scope _.
Lemma copy_fields_typed_gbb : ltac:(mvp_ag_ty (@copy_fields_typed_gbb_ag)).
Proof. mvp_ag_tm (@copy_fields_typed_gbb_ag). Qed.
#[global] Arguments copy_fields_typed_gbb {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt A (g g1)%_nat_scope hg1 res%_function_scope ri%_nat_scope s (fb P)%_function_scope hbg hne (hcix hbody hT)%_function_scope hgl (hgb hgs hs2rel hlate hbeta hrec)%_function_scope hborn hres%_function_scope (T Ξ1 Ξc)%_list_scope _ _ _ (_ _ _)%_function_scope _.
Lemma copy_fields_typed_gbb_t : ltac:(mvp_ag_ty (@copy_fields_typed_gbb_t_ag)).
Proof. mvp_ag_tm (@copy_fields_typed_gbb_t_ag). Qed.
#[global] Arguments copy_fields_typed_gbb_t {cso csl hcsl0 hcslS cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt A (g g1)%_nat_scope hg1 res%_function_scope ri%_nat_scope s (fb P)%_function_scope hbg hne (hcix hbody hT)%_function_scope hgl (hgb hgs hs2rel hlate hbeta hrec)%_function_scope hborn hres%_function_scope (T Ξ1 Ξc)%_list_scope _ _ _ (_ _ _)%_function_scope _.
Lemma copy_fields_typed_gbl : ltac:(mvp_ag_ty (@copy_fields_typed_gbl_ag)).
Proof. mvp_ag_tm (@copy_fields_typed_gbl_ag). Qed.
#[global] Arguments copy_fields_typed_gbl {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope {xo}%_function_scope hxo wfΣt A (g g1)%_nat_scope hg1 res%_function_scope ri%_nat_scope s (fb P L G hLlen hGL)%_function_scope hbg hGb%_function_scope hne (hcix hbody hT)%_function_scope hgl (hgb hgs hs2rel hlate hbeta hrec)%_function_scope hborn hres%_function_scope (T Ξ1 Ξc)%_list_scope _ _ _ (_ _ _)%_function_scope _.
Lemma copy_fields_typed_gbl_f : ltac:(mvp_ag_ty (@copy_fields_typed_gbl_f_ag)).
Proof. mvp_ag_tm (@copy_fields_typed_gbl_f_ag). Qed.
#[global] Arguments copy_fields_typed_gbl_f {cso cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope {fxt fxs csf hcf0 hcfS}%_function_scope wfΣt A g%_nat_scope res%_function_scope ri%_nat_scope s (fb P L G hLlen hGL)%_function_scope hbg hGb%_function_scope hne (hcix hbody hT)%_function_scope hgl hfix (hrec R)%_function_scope hRS hborn hres%_function_scope (T Ξ1 Ξc)%_list_scope _ _ _ (_ _ _)%_function_scope _ _.
Lemma copy_fields_typed_gbl_t : ltac:(mvp_ag_ty (@copy_fields_typed_gbl_t_ag)).
Proof. mvp_ag_tm (@copy_fields_typed_gbl_t_ag). Qed.
#[global] Arguments copy_fields_typed_gbl_t {cso csl hcsl0 hcslS cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope {xo}%_function_scope hxo wfΣt A (g g1)%_nat_scope hg1 res%_function_scope ri%_nat_scope s (fb P L G hLlen hGL)%_function_scope hbg hGb%_function_scope hne (hcix hbody hT)%_function_scope hgl (hgb hgs hs2rel hlate hbeta hrec)%_function_scope hborn hres%_function_scope (T Ξ1 Ξc)%_list_scope _ _ _ (_ _ _)%_function_scope _.
Lemma copy_fix_ok_beta : ltac:(mvp_ag_ty (@copy_fix_ok_beta_ag)).
Proof. mvp_ag_tm (@copy_fix_ok_beta_ag). Qed.
#[global] Arguments copy_fix_ok_beta {lsc}%_function_scope {hlsc} {xo}%_function_scope hxo wfΣt A (g g1)%_nat_scope hg1 (fb L G hLlen hGb)%_function_scope hne hT%_function_scope hgl (hgb hgs hs2rel hlate hbeta)%_function_scope Ξ1 d Ξ2 Ξc _ _ _ _ _ _ _ _.
Lemma copy_index_inst : ltac:(mvp_ag_ty (@copy_index_inst_ag)).
Proof. mvp_ag_tm (@copy_index_inst_ag). Qed.
#[global] Arguments copy_index_inst {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} wfΣt Λ Ξ' idx%_list_scope b0%_nat_scope bc _ _ _ _ _ _.
Lemma copy_key_sort_wf_g : ltac:(mvp_ag_ty (@copy_key_sort_wf_g_ag)).
Proof. mvp_ag_tm (@copy_key_sort_wf_g_ag). Qed.
#[global] Arguments copy_key_sort_wf_g s _ : assert.
Lemma copy_key_sort_wf_g_t : ltac:(mvp_ag_ty (@copy_key_sort_wf_g_t_ag)).
Proof. mvp_ag_tm (@copy_key_sort_wf_g_t_ag). Qed.
#[global] Arguments copy_key_sort_wf_g_t {cso}%_function_scope s _.
Lemma copy_late1_typed : ltac:(mvp_ag_ty (@copy_late1_typed_ag)).
Proof. mvp_ag_tm (@copy_late1_typed_ag). Qed.
#[global] Arguments copy_late1_typed {lsc}%_function_scope {hlsc} wfΣt Ξ''%_list_scope Λ T s _ _ _ _.
Lemma copy_late_typed : ltac:(mvp_ag_ty (@copy_late_typed_ag)).
Proof. mvp_ag_tm (@copy_late_typed_ag). Qed.
#[global] Arguments copy_late_typed {lsc}%_function_scope {hlsc} wfΣt Ξc%_list_scope T s _ _ _ _.
Lemma copy_lead : ltac:(mvp_ag_ty (@copy_lead_ag)).
Proof. mvp_ag_tm (@copy_lead_ag). Qed.
#[global] Arguments copy_lead wfΣt Ξ%_list_scope T s _.
Lemma copy_lead_inst : ltac:(mvp_ag_ty (@copy_lead_inst_ag)).
Proof. mvp_ag_tm (@copy_lead_inst_ag). Qed.
#[global] Arguments copy_lead_inst wfΣt (Ξ ts Δ)%_list_scope _%_function_scope _.
Lemma copy_lead_term : ltac:(mvp_ag_ty (@copy_lead_term_ag)).
Proof. mvp_ag_tm (@copy_lead_term_ag). Qed.
#[global] Arguments copy_lead_term wfΣt Ξ%_list_scope t T _.
Lemma copy_ncc_indices_gen : ltac:(mvp_ag_ty (@copy_ncc_indices_gen_ag)).
Proof. mvp_ag_tm (@copy_ncc_indices_gen_ag). Qed.
#[global] Arguments copy_ncc_indices_gen {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} base%_nat_scope (vc hvc)%_function_scope wfΣt hcix hassum%_function_scope b0%_nat_scope bc j%_nat_scope c hb hj g%_nat_scope fb%_function_scope hgs hfbn%_function_scope hlr' hnct.
Lemma copy_ncc_indices_gen_f : ltac:(mvp_ag_ty (@copy_ncc_indices_gen_f_ag)).
Proof. mvp_ag_tm (@copy_ncc_indices_gen_f_ag). Qed.
#[global] Arguments copy_ncc_indices_gen_f {cso cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} base%_nat_scope (vc hvc)%_function_scope {fxt fxs csf hcf0 hcfS}%_function_scope wfΣt hcix hassum%_function_scope b0%_nat_scope bc j%_nat_scope c hb hj g%_nat_scope fb%_function_scope hgs (hfbn hfx)%_function_scope hlr' hnct.
Lemma copy_ncc_indices_gen_t : ltac:(mvp_ag_ty (@copy_ncc_indices_gen_t_ag)).
Proof. mvp_ag_tm (@copy_ncc_indices_gen_t_ag). Qed.
#[global] Arguments copy_ncc_indices_gen_t {cso csl hcsl0 hcslS cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic} base%_nat_scope (vc hvc)%_function_scope wfΣt hcix hassum%_function_scope b0%_nat_scope bc j%_nat_scope c hb hj g%_nat_scope fb%_function_scope hgs hfbn%_function_scope hlr' hnct.
Lemma copy_ncc_indices_r15_g : ltac:(mvp_ag_ty (@copy_ncc_indices_r15_g_ag)).
Proof. mvp_ag_tm (@copy_ncc_indices_r15_g_ag). Qed.
#[global] Arguments copy_ncc_indices_r15_g {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt hrf hrs hro hlead hcix hbk hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c _ _.
Lemma copy_ncc_indices_r15_g_t : ltac:(mvp_ag_ty (@copy_ncc_indices_r15_g_t_ag)).
Proof. mvp_ag_tm (@copy_ncc_indices_r15_g_t_ag). Qed.
#[global] Arguments copy_ncc_indices_r15_g_t {cso csl hcsl0 hcslS cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt hrf hrs hro hlead hcix hbk hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c _ _.
Lemma copy_ncc_typed_gen : ltac:(mvp_ag_ty (@copy_ncc_typed_gen_ag)).
Proof. mvp_ag_tm (@copy_ncc_typed_gen_ag). Qed.
#[global] Arguments copy_ncc_typed_gen {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt hrs hro hlead hcix hbk hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c hb hj g%_nat_scope (fb P)%_function_scope hgs (hglead hglate hrf)%_function_scope hbg hbnb hborn.
Lemma copy_ncc_typed_gen_t : ltac:(mvp_ag_ty (@copy_ncc_typed_gen_t_ag)).
Proof. mvp_ag_tm (@copy_ncc_typed_gen_t_ag). Qed.
#[global] Arguments copy_ncc_typed_gen_t {cso csl hcsl0 hcslS cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt hrs hro hlead hcix hbk hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c hb hj g%_nat_scope (fb P)%_function_scope hgs (hglead hglate hrf)%_function_scope hbg hbnb hborn.
Lemma copy_ncc_typed_genb : ltac:(mvp_ag_ty (@copy_ncc_typed_genb_ag)).
Proof. mvp_ag_tm (@copy_ncc_typed_genb_ag). Qed.
#[global] Arguments copy_ncc_typed_genb {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt hrs hro hlead hcix hbfree0 hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c hb hj g%_nat_scope (fb P hbc)%_function_scope hgs (hglead hglate hrf)%_function_scope hbg hborn.
Lemma copy_ncc_typed_genb_t : ltac:(mvp_ag_ty (@copy_ncc_typed_genb_t_ag)).
Proof. mvp_ag_tm (@copy_ncc_typed_genb_t_ag). Qed.
#[global] Arguments copy_ncc_typed_genb_t {cso csl hcsl0 hcslS cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt hrs hro hlead hcix hbfree0 hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c hb hj g%_nat_scope (fb P hbc)%_function_scope hgs (hglead hglate hrf)%_function_scope hbg hborn.
Definition copy_ncc_typed_genl := ltac:(mvp_ag_tm (@copy_ncc_typed_genl_ag)).
#[global] Arguments copy_ncc_typed_genl {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt hrs hro hlead hcix hbfree0 hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c hb hj g%_nat_scope (fb P L G hLlen hGL hbc)%_function_scope hgs (hglead hglate hrf)%_function_scope hbg hGb%_function_scope hborn.
Definition copy_ncc_typed_genl_t := ltac:(mvp_ag_tm (@copy_ncc_typed_genl_t_ag)).
#[global] Arguments copy_ncc_typed_genl_t {cso csl hcsl0 hcslS cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt hrs hro hlead hcix hbfree0 hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c hb hj g%_nat_scope (fb P L G hLlen hGL hbc)%_function_scope hgs (hglead hglate hrf)%_function_scope hbg hGb%_function_scope hborn.
Lemma copy_ncc_typed_genlx : ltac:(mvp_ag_ty (@copy_ncc_typed_genlx_ag)).
Proof. mvp_ag_tm (@copy_ncc_typed_genlx_ag). Qed.
#[global] Arguments copy_ncc_typed_genlx {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope {xo}%_function_scope hxo wfΣt hrs hro hlead hcix hbfree0 hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c hb hj g%_nat_scope (fb P L G hLlen hGL hbc)%_function_scope hgs (hglead hglate hrf)%_function_scope hbg hGb%_function_scope hborn.
Lemma copy_ncc_typed_genlx_f : ltac:(mvp_ag_ty (@copy_ncc_typed_genlx_f_ag)).
Proof. mvp_ag_tm (@copy_ncc_typed_genlx_f_ag). Qed.
#[global] Arguments copy_ncc_typed_genlx_f {cso cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope {fxt fxs csf hcf0 hcfS}%_function_scope wfΣt hrs hro hlead hcix hbfree0 hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c hb hj g%_nat_scope (fb P L G hLlen hGL)%_function_scope hgs (hglead hrf)%_function_scope hbg hGb%_function_scope hfix R%_function_scope hRS hR0 hborn.
Lemma copy_ncc_typed_genlx_t : ltac:(mvp_ag_ty (@copy_ncc_typed_genlx_t_ag)).
Proof. mvp_ag_tm (@copy_ncc_typed_genlx_t_ag). Qed.
#[global] Arguments copy_ncc_typed_genlx_t {cso csl hcsl0 hcslS cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope {xo}%_function_scope hxo wfΣt hrs hro hlead hcix hbfree0 hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c hb hj g%_nat_scope (fb P L G hLlen hGL hbc)%_function_scope hgs (hglead hglate hrf)%_function_scope hbg hGb%_function_scope hborn.
Lemma copy_ncc_typed_r15_g : ltac:(mvp_ag_ty (@copy_ncc_typed_r15_g_ag)).
Proof. mvp_ag_tm (@copy_ncc_typed_r15_g_ag). Qed.
#[global] Arguments copy_ncc_typed_r15_g {cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt hrf hrs hro hlead hcix hbk hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c _ _.
Lemma copy_ncc_typed_r15_g_t : ltac:(mvp_ag_ty (@copy_ncc_typed_r15_g_t_ag)).
Proof. mvp_ag_tm (@copy_ncc_typed_r15_g_t_ag). Qed.
#[global] Arguments copy_ncc_typed_r15_g_t {cso csl hcsl0 hcslS cvx}%_function_scope {hcvx} {lic}%_function_scope {hlic hlic_of} {lsc}%_function_scope {hlsc hlsc_of} base%_nat_scope (vc hvc hcpb)%_function_scope wfΣt hrf hrs hro hlead hcix hbk hs2k hassum%_function_scope b0%_nat_scope bc j%_nat_scope c _ _.
Lemma copy_params_caps_wf0 : ltac:(mvp_ag_ty (@copy_params_caps_wf0_ag)).
Proof. mvp_ag_tm (@copy_params_caps_wf0_ag). Qed.
Lemma copy_prepend_typed : ltac:(mvp_ag_ty (@copy_prepend_typed_ag)).
Proof. mvp_ag_tm (@copy_prepend_typed_ag). Qed.
#[global] Arguments copy_prepend_typed wfΣt ri%_nat_scope s Γ view _ _.
Lemma copy_ref_typed_g : ltac:(mvp_ag_ty (@copy_ref_typed_g_ag)).
Proof. mvp_ag_tm (@copy_ref_typed_g_ag). Qed.
#[global] Arguments copy_ref_typed_g {cvx}%_function_scope {hcvx} base%_nat_scope hcpb%_function_scope Ξ b0%_nat_scope bc (args idx)%_list_scope _ _ _ _ _ _.
Lemma copy_ref_typed_g_t : ltac:(mvp_ag_ty (@copy_ref_typed_g_t_ag)).
Proof. mvp_ag_tm (@copy_ref_typed_g_t_ag). Qed.
#[global] Arguments copy_ref_typed_g_t {cso cvx}%_function_scope {hcvx} base%_nat_scope hcpb%_function_scope Ξ b0%_nat_scope bc (args idx)%_list_scope _ _ _ _ _ _.
Lemma copy_subslet_tgt : ltac:(mvp_ag_ty (@copy_subslet_tgt_ag)).
Proof. mvp_ag_tm (@copy_subslet_tgt_ag). Qed.
#[global] Arguments copy_subslet_tgt wfΣt : assert.
Lemma copy_target_tele : ltac:(mvp_ag_ty (@copy_target_tele_ag)).
Proof. mvp_ag_tm (@copy_target_tele_ag). Qed.
#[global] Arguments copy_target_tele {cvx}%_function_scope {hcvx} b0%_nat_scope bc (n d)%_nat_scope _ _.
Lemma orig_occ_typed_g : ltac:(mvp_ag_ty (@orig_occ_typed_g_ag)).
Proof. mvp_ag_tm (@orig_occ_typed_g_ag). Qed.
#[global] Arguments orig_occ_typed_g {cvx}%_function_scope {hcvx} base%_nat_scope hcpb%_function_scope eb wfΣt A g%_nat_scope Ξ1 d Ξ2%_list_scope ind bc Ξc Ξr%_list_scope _ _%_function_scope _ _ _ _ _ _ _ _ _ _ _.
Lemma orig_occ_typed_g_t : ltac:(mvp_ag_ty (@orig_occ_typed_g_t_ag)).
Proof. mvp_ag_tm (@orig_occ_typed_g_t_ag). Qed.
#[global] Arguments orig_occ_typed_g_t {cso cvx}%_function_scope {hcvx} base%_nat_scope hcpb%_function_scope eb wfΣt A g%_nat_scope Ξ1 d Ξ2%_list_scope ind bc Ξc Ξr%_list_scope _ _%_function_scope _ _ _ _ _ _ _ _ _ _ _.
Lemma orig_occ_typed_g_tb : ltac:(mvp_ag_ty (@orig_occ_typed_g_tb_ag)).
Proof. mvp_ag_tm (@orig_occ_typed_g_tb_ag). Qed.
#[global] Arguments orig_occ_typed_g_tb {cso cvx}%_function_scope {hcvx} base%_nat_scope hcpb%_function_scope eb wfΣt A g%_nat_scope Ξ1 d Ξ2%_list_scope ind bc Ξc Ξr%_list_scope _ _%_function_scope _ _ _ _ _ _ _ _ _ _ _.
End Copy.

(** Run 61: [Section Copy] is generic in the capture list [kc], the base
    offset [base] and the fixed-field view [vc] (decision F, stage 3).  The
    old statements (key [k] in [mvp_keys], captures [mvp_key_caps k], base
    [mvp_base k], view [mvp_view_c]) are restated here as instances,
    byte-identically. *)
Section CopyOld.
Context (ue : option LevelSet.t) (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (k : mvp_key) (cmd : mutual_inductive_body)
  (hk : In k (mvp_keys D kn target md)) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb ue D target md kn (mvp_key_caps D kn target md k) k cmd = true).
Let C := k.1.1.
Let ui := k.1.2.
Let caps := mvp_key_caps D kn target md k.

Lemma copy_icontainer : mvp_icontainer cmd /\ cmd.(ind_npars) = #|k.2|.
Proof.
  destruct (mvp_keys_ok D kn target md hsrc k hk) as [[cmd' [e [h1 [h2 _]]]] _]. rw hcm in e.
  injection e as <-. exact (conj h1 h2).
Qed.

Lemma copy_ico_full : mvp_ico cmd k.
Proof. exact (conj (mvp_icontainer_npr_full _ (proj1 copy_icontainer)) (proj2 copy_icontainer)). Qed.

Lemma copy_cpb_old b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  ∑ bt, (nth_error mt.(ind_bodies) (#|md.(ind_bodies)| + (mvp_base D kn target md k + b0)) = Some bt) ×
    (bt.(ind_sort) = mvp_cap_sort caps ui cmd bc.(ind_sort)@[ui]) ×
    (bt.(ind_indices) = nested_binders_context (caps ++ mvp_copy_indices k bc)).
Proof.
  intros hb.
  destruct (mvp_mt_old_body _ _ (mvp_compile_body (ft:=ft) (hxf:=hxf) D kn target md k cmd _ bc hk hcm hb)) as [bt [h [e1 e2]]].
  exists bt. split; [exact h|split; [exact e1|exact e2]].
Qed.

Lemma copy_key_sort_wf s : wf_sort Σ s -> wf_sort Σ (mvp_key_sort D kn target md k cmd s).
Proof. exact (copy_key_sort_wf_g ue hue k cmd caps (mvp_compile D kn target md) hargs s). Qed.

Lemma copy_arity_wf b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx (mvp_copy_cv D) ue D k bc ->
  wf_local Σ (nested_binders_context (mvp_params md ++ caps ++ mvp_copy_indices k bc)).
Proof. exact (copy_arity_wf_g ue hue k cmd hcm hcons caps (mvp_compile D kn target md) hargs b0 bc). Qed.

Lemma copy_body_ishape bc : In bc cmd.(ind_bodies) ->
  Sort.is_propositional bc.(ind_sort) = false /\ forall c, In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args).
Proof. exact (copy_body_ishape_g k cmd copy_ico_full bc). Qed.

Lemma orig_occ_typed (wfΣt : wf Σt.1) (A : context) g Ξ1 d Ξ2 ind bc Ξc Ξr :
  mvp_fix_inv g Ξ1 Ξc ->
  (forall j, In j (mvp_occ_captures D #|Ξ1| d.(decl_type)) -> j < #|Ξ1| /\
     exists e, nth_error Ξ1 (#|Ξ1| - S j) = Some e /\
       mvp_occurrence D kn target md g (#|Ξ1| - S j) e.(decl_type) = None /\ closedn 0 e.(decl_type)) ->
  map nb_type (mvp_cap_binders kn target A #|Ξ1| (mvp_occ_captures D #|Ξ1| d.(decl_type))) = map nb_type caps ->
  A = Ξ1 ++ d :: Ξ2 ->
  Σs ;;; md.(ind_params) ,,, List.rev Ξ1 |- d.(decl_type) : tSort d.(decl_sort) ->
  mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = Some (ind, k) ->
  nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc -> subst_instance k.1.2 bc.(ind_sort) = d.(decl_sort) ->
  mvp_copy_ix_wb mvp_wx (mvp_copy_cv D) ue D k bc ->
  mvp_orig_inst_cvb (mvp_late_cve mvp_ex D kn md) D kn md (md.(ind_params) ,,, List.rev (firstn g A)) (#|Ξ1| - g) k d.(decl_type) ->
  #|Ξc| = #|Ξ1| -> Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A)) -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  Σt ;;; md.(ind_params) ,,, Ξc |- nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| d.(decl_type)) :
    tSort (mvp_key_sort D kn target md k cmd d.(decl_sort)).
Proof.
  exact (orig_occ_typed_g ue hue k cmd hcm hcons caps (mvp_compile D kn target md) hargs (mvp_base D kn target md k) copy_cpb_old
           eq_refl wfΣt A g Ξ1 d Ξ2 ind bc Ξc Ξr).
Qed.

Theorem copy_ncc_typed_r15 (wfΣt : wf Σt.1) (hrf : mvp_ctors_allb cmd (mvp_rec_fields_okb C cmd 0) = true)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_copy_orderb D C cmd = true)
  (hlead : mvp_copy_lead_cvb (mvp_copy_cvy D) D C cmd) (hcix : mvp_copy_indices_wb mvp_wx (mvp_copy_cv D) ue D k cmd)
  (hbk : mvp_beta_key_okb_wyl ue D target md true (mvp_beta_alt ue D target md kn caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c : nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (mvp_base D kn target md k + b0))
    (mvp_key_sort D kn target md k cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md)) (mvp_copy_constructor_r15 D kn target md C cmd k c).2.
Proof.
  rw -mvp_copy_constructor_g_old.
  exact (copy_ncc_typed_r15_g ue hue k cmd copy_ico_full hcm hcons caps (mvp_compile D kn target md) mvp_mt_old_body hargs (mvp_compile D kn target md) mvp_mt_old_body (mvp_base D kn target md k)
           (mvp_view_c D kn target md) (mvp_view_c_target_o D kn target md) copy_cpb_old
           wfΣt hrf hrs hro hlead hcix (mvp_beta_key_okb_wylx_g_of _ (mvp_lsc0 D) _ _ _ _ _ _ _ _ _ _ hbk) hs2k hassum b0 bc j c).
Qed.

Theorem copy_ncc_indices_r15 (wfΣt : wf Σt.1) (hrf : mvp_ctors_allb cmd (mvp_rec_fields_okb C cmd 0) = true)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_copy_orderb D C cmd = true)
  (hlead : mvp_copy_lead_cvb (mvp_copy_cvy D) D C cmd) (hcix : mvp_copy_indices_wb mvp_wx (mvp_copy_cv D) ue D k cmd)
  (hbk : mvp_beta_key_okb_wyl ue D target md true (mvp_beta_alt ue D target md kn caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c : nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs o (mvp_copy_constructor_r15 D kn target md C cmd k c).2))
     (skipn #|mvp_params md| (nested_constructor_result (mvp_copy_constructor_r15 D kn target md C cmd k c).2))
     (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_copy_constructor_r15 D kn target md C cmd k c).2| 0
       (nested_body_indices (mvp_copy_body D kn target md C cmd k bc)))).
Proof.
  rw -mvp_copy_constructor_g_old.
  exact (copy_ncc_indices_r15_g ue hue k cmd copy_ico_full hcm hcons caps (mvp_compile D kn target md) mvp_mt_old_body hargs (mvp_compile D kn target md) mvp_mt_old_body (mvp_base D kn target md k)
           (mvp_view_c D kn target md) (mvp_view_c_target_o D kn target md) copy_cpb_old
           wfΣt hrf hrs hro hlead hcix (mvp_beta_key_okb_wylx_g_of _ (mvp_lsc0 D) _ _ _ _ _ _ _ _ _ _ hbk) hs2k hassum b0 bc j c).
Qed.

(** Run 16: the copy constructor with the certificate table is related
    ([ncv_rel]) to the frozen run 15 one: the fields differ at most by a
    replayed reduction of a fixed field target. *)
Lemma copy_field_conv (wfΣt : wf Σt.1) q tc :
  nfv_conv Σt target uabs o (mvp_copy_field_r15 D kn target md C cmd k q tc) (mvp_copy_field D kn target md C cmd k q tc).
Proof.
  rw /mvp_copy_field_r15 /mvp_copy_field /mvp_copy_field_m_r15 /mvp_copy_field_m.
  destruct (mvp_classify _ _ _ _ _ _); try exact (nfv_conv_refl _ _ _ _ _).
  intros Γ s. rw !mvp_view_c_target_o !mvp_view_of_term_target /mvp_fix_red_b /mvp_beta_or_b.
  (* Run 30 (S2): both texts replace a lifted reference by its body *)
  destruct mvp_ssw; [destruct (mvp_up_ref target _); [exact (fun ht => mvp_nc_refl Σt ht)|]|].
  all: rw /mvp_fix_red /mvp_beta_or.
  all: destruct (mvp_beta target _); [exact (fun ht => mvp_nc_refl Σt ht)|].
  all: destruct (mvp_ftcert _) as [cc|]; [|exact (fun ht => mvp_nc_refl Σt ht)].
  all: destruct (mvp_nred (nfl := mvp_ft_nfl) _ cc _) as [t'|] eqn:e; [|exact (fun ht => mvp_nc_refl Σt ht)].
  all: intros ht; refine (mvp_nred_sound _ Σt wfΣt _ cc Γ _ _ _ ht e).
  all: intros kk d hl; exact (extends_lookup _ _ _ _ wfΣt (nested_arities_extends Σ target mt) hl).
Qed.

Lemma copy_constructor_rel (wfΣt : wf Σt.1) c :
  ncv_rel Σt target uabs o (mvp_copy_constructor_r15 D kn target md C cmd k c).2 (mvp_copy_constructor D kn target md C cmd k c).2.
Proof. apply ncv_rel_prepend, ncv_rel_mvp_fields. exact (copy_field_conv wfΣt). Qed.

Theorem copy_ncc_typed (wfΣt : wf Σt.1) (hrf : mvp_ctors_allb cmd (mvp_rec_fields_okb C cmd 0) = true)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_copy_orderb D C cmd = true)
  (hlead : mvp_copy_lead_cvb (mvp_copy_cvy D) D C cmd) (hcix : mvp_copy_indices_wb mvp_wx (mvp_copy_cv D) ue D k cmd)
  (hbk : mvp_beta_key_okb_wyl ue D target md true (mvp_beta_alt ue D target md kn caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c : nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (mvp_base D kn target md k + b0))
    (mvp_key_sort D kn target md k cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md)) (mvp_copy_constructor D kn target md C cmd k c).2.
Proof.
  intros hb hj. refine (nct_conv Σt wfΣt _ _ _ _ _ _ _ (copy_ncc_typed_r15 wfΣt hrf hrs hro hlead hcix hbk hs2k hassum b0 bc j c hb hj) _ _ (copy_constructor_rel wfΣt c) _ _).
  - rw mvp_params_context. exact mvp_params_wf_target.
  - apply PCUICContextConversionTyp.conv_ctx_refl. rw mvp_params_context. exact mvp_params_wf_target.
Qed.

Theorem copy_ncc_indices (wfΣt : wf Σt.1) (hrf : mvp_ctors_allb cmd (mvp_rec_fields_okb C cmd 0) = true)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_copy_orderb D C cmd = true)
  (hlead : mvp_copy_lead_cvb (mvp_copy_cvy D) D C cmd) (hcix : mvp_copy_indices_wb mvp_wx (mvp_copy_cv D) ue D k cmd)
  (hbk : mvp_beta_key_okb_wyl ue D target md true (mvp_beta_alt ue D target md kn caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c : nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs o (mvp_copy_constructor D kn target md C cmd k c).2))
     (skipn #|mvp_params md| (nested_constructor_result (mvp_copy_constructor D kn target md C cmd k c).2))
     (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_copy_constructor D kn target md C cmd k c).2| 0
       (nested_body_indices (mvp_copy_body D kn target md C cmd k bc)))).
Proof.
  intros hb hj.
  have hnct := copy_ncc_typed_r15 wfΣt hrf hrs hro hlead hcix hbk hs2k hassum b0 bc j c hb hj.
  have hrel := copy_constructor_rel wfΣt c.
  have hwF := copy_nct_wf _ _ _ _ hnct ltac:(rw mvp_params_context; exact mvp_params_wf_target).
  destruct (nconv_wf Σt wfΣt _ _ _ (ncv_rel_nconv Σt target uabs o _ _ _ hrel) hwF) as [hw' hcc].
  rw (ncv_rel_result _ _ _ _ _ _ hrel) (ncv_rel_fields_length _ _ _ _ _ _ hrel).
  refine (mvp_ctx_inst_map _ _ _ _ _ _ (copy_ncc_indices_r15 wfΣt hrf hrs hro hlead hcix hbk hs2k hassum b0 bc j c hb hj) _).
  intros t T [ht0 [s0 [hT hbd]]]. cbn in ht0, hT.
  split; [|exists s0; split; [|exact hbd]]; cbn.
  + exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣt) hcc hw' ht0).
  + exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfΣt) hcc hw' hT).
Qed.

End CopyOld.

(** G7a: the result indices of an original constructor of an indexed body
    with a genuine occurrence, checked by [mvp_res_instb] (in the source
    arities environment, in [params ,,, Γ0] after lowering the [Ξr] later
    fields), instantiate the body's index telescope in the target, after
    [Ξr ++ Γ0] renamed. *)
Lemma orig_res_inst_cv (cv : context -> Sort.t -> term -> term -> bool) (hcv : mvp_cv_sound Σs cv) (wfΣt : wf Σt.1) (Γ0 Ξr : context) g n idx i b :
  nth_error md.(ind_bodies) i = Some b -> #|Γ0| = g -> #|Ξr| = n ->
  forallb (mvp_lower_okb n) idx ->
  mvp_inst_check_cvi (mvp_ext_lookup D kn md) mvp_poly_inst cv
    (md.(ind_params) ,,, Γ0)
    (map (mvp_lower n) idx) (List.rev (lift_context g 0 b.(ind_indices))) ->
  wf_local Σs (md.(ind_params) ,,, Γ0) ->
  forallb (wf_universes Σs) idx ->
  wf_local Σt (md.(ind_params) ,,, (Ξr ++ nested_map_context sw Γ0)) ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, (Ξr ++ nested_map_context sw Γ0)) (map rn idx)
    (List.rev (lift_context (n + g) 0 b.(ind_indices))).
Proof.
  intros hb <- <- hlow hck hwl hu hw.
  have hass : forall d, In d b.(ind_indices) -> d.(decl_body) = None.
  { intros d hd. have := proj1 (forallb_forall _ _) (mvp_indexed_asmb_spec _ _ _ hidx b (nth_error_In _ _ hb)) d hd.
    rw /is_assumption. now destruct (decl_body d). }
  have ha : forall d, In d (List.rev (lift_context #|Γ0| 0 b.(ind_indices))) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. rw lift_context_alt in hd. apply In_nth_error in hd as [m hm].
    rw nth_error_mapi in hm. destruct (nth_error (ind_indices b) m) as [e|] eqn:he; [|discriminate].
    injection hm as <-. cbn. now rw (hass e (nth_error_In _ _ he)). }
  have hlow' : forall t, In t idx -> lift0 #|Ξr| (mvp_lower #|Ξr| t) = t.
  { intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hlow t ht). }
  have hu' : forallb (wf_universes Σs) (map (mvp_lower #|Ξr|) idx).
  { rw forallb_map. apply forallb_forall. intros t ht.
    have := proj1 (forallb_forall _ _) hu t ht. rw -{1}(hlow' t ht) wf_universes_lift //. }
  have hwis : wf_local Σs (md.(ind_params) ,,, b.(ind_indices))
    by exact (weakening_env_wf_local Σ _ (mvp_indices_wf _ _ hb) Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)).
  have hwl2 : wf_local Σs (md.(ind_params) ,,, Γ0 ,,, lift_context #|Γ0| 0 b.(ind_indices))
    := weakening_wf_local (wfΣ := mvp_wf_source) hwis hwl.
  have huΔ : forallb (fun d => wf_universes Σs d.(decl_type)) (List.rev (lift_context #|Γ0| 0 b.(ind_indices))).
  { rw forallb_rev. have h := wf_local_decl_universes Σs mvp_wf_source _ (hwl2 _).
    rw /app_context forallb_app in h. exact (proj1 (andb_prop _ _ (h _))). }
  pose proof (mvp_inst_check_cvi_sound _ _ Σs mvp_wf_source (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) _
    hcv
    _ _ _ hck hwl hu' huΔ) as ci.
  have ci1 := rename_ctx_inst sw (fun Γ t T => lift_typing typing Σs Γ (TermTyp t T))
      (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) _ (nested_map_context sw (md.(ind_params) ,,, Γ0)) _ _
      (fun t T h => mvp_lift_typing_swap _ _ h) ci.
  rw mvp_params_app in ci1.
  change (nested_map_context sw (List.rev ?Γ)) with (map (map_decl rn) (List.rev Γ)) in ci1.
  rw map_rev in ci1.
  change (map (map_decl rn) (lift_context #|Γ0| 0 b.(ind_indices))) with (map_context rn (lift_context #|Γ0| 0 b.(ind_indices))) in ci1.
  rw rn_lift_context (mvp_indices_fixed _ _ hb) in ci1.
  have hw1 : wf_local Σt (md.(ind_params) ,,, nested_map_context sw Γ0 ,,, Ξr)
    by move: hw; rw /app_context app_assoc.
  have ci2 := ctx_inst_weaken_ctx _ Ξr _ _ wfΣt hw1 ha ci1.
  rw {1}/app_context -app_assoc.
  have e : map (lift0 #|Ξr|) (map rn (map (mvp_lower #|Ξr|) idx)) = map rn idx.
  { rw !map_map. apply map_ext_in. intros t ht. rw -nested_map_names_lift (hlow' t ht). reflexivity. }
  rw e in ci2.
  have eΔ : mapi (fun i => map_decl (lift #|Ξr| i)) (List.rev (lift_context #|Γ0| 0 b.(ind_indices))) =
    List.rev (lift_context (#|Ξr| + #|Γ0|) 0 b.(ind_indices)).
  { apply nth_error_ext. intros m. rw !lift_context_alt !rev_mapi !nth_error_mapi.
    destruct (nth_error (List.rev (ind_indices b)) m) as [x|] eqn:ex; [|reflexivity]. cbn. f_equal.
    have hm : m < #|ind_indices b| by rw -List.length_rev; apply nth_error_Some_length in ex.
    have -> : Nat.pred #|ind_indices b| - (Nat.pred #|ind_indices b| - m) + 0 = m by Lia.lia.
    destruct x as [na [bd|] T s']; rw /lift_decl /map_decl /= !simpl_lift; try lia; reflexivity. }
  rw eΔ in ci2. exact ci2.
Qed.
Definition orig_res_inst := orig_res_inst_cv _ mvp_late_cv_sound.

(** Run 69: the copy facts [hkx] of [mvp_original_ncc_typed_gb] from the
    old copy capture check. *)
Lemma mvp_copy_capb_kx (hcopy : mvp_copy_capb D kn target md) k cmd :
  In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  {ue : option LevelSet.t & {mt0 : mutual_inductive_body & mvp_ue_ok ue (global_ext_levels Σ) /\
    mvp_args_capb_mt ue D target md mt0 (mvp_key_caps D kn target md k) k cmd = true /\
    mvp_copy_indices_wb mvp_wx (mvp_copy_cv D) ue D k cmd = true}}.
Proof.
  intros hk hcm. destruct (mvp_copy_capb_spec D kn target md hcopy) as (hkeys & _).
  destruct (hkeys k cmd hk hcm) as (_ & hargs & _ & _ & _ & hcix & _).
  exists (mvp_key_ue D kn k cmd target md), (mvp_compile D kn target md).
  split; [exact (mvp_key_hue k cmd hcm)|split; [rw mvp_args_capb_mt_eq; exact hargs|exact hcix]].
Qed.

(** *** [ncc_typed] for an original constructor

    Run 69: generalised over the copy facts of the old keys ([hkx]: a
    level set [ue], a block [mt0] for the key arguments and the index
    check at [ue]) and the capture closure [hccl], instead of the old copy
    capture check [mvp_copy_capb]; the born block (run 69) supplies them
    from the born capture check.  [mvp_original_ncc_typed_g] is restated
    below with its old statement. *)

Theorem mvp_original_ncc_typed_gb {wd : bool} (wfΣt : wf Σt.1) (hidxr : mvp_indexed_capb D kn target md) (hord : mvp_order_capb D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  (hccl : mvp_caps_closedb D kn target md = true)
  (hkx : forall k cmd, In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
     {ue : option LevelSet.t & {mt0 : mutual_inductive_body & mvp_ue_ok ue (global_ext_levels Σ) /\
       mvp_args_capb_mt ue D target md mt0 (mvp_key_caps D kn target md k) k cmd = true /\
       mvp_copy_indices_wb mvp_wx (mvp_copy_cv D) ue D k cmd = true}})
  (hcaps : mvp_caps_okb D kn target md) (hdeps : mvp_deps_gokb wd D kn target md)
  i b j c :
  nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o i b.(ind_sort) (nested_binders_context (mvp_params md))
    (mvp_original_constructor D kn target md c).2.
Proof.
  intros hb hj.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  have hcargs := on_cargs oc.
  move: hsrc => /forallb_forall /(_ b hbI) /andP [_ /forallb_forall /(_ c hcI) /andP [hnd _]].
  have hbody := assumption_fields_none _ hnd.
  rw mvp_params_context. cbn [snd mvp_original_constructor].
  change (md.(ind_params)) with (md.(ind_params) ,,, []).
  refine (mvp_fields_typed wfΣt (List.rev c.(cstr_args)) (mvp_first_occ D kn (List.rev c.(cstr_args))) _ i b.(ind_sort)
    _ _ _ _ _ _ _ (List.rev c.(cstr_args)) [] []
    eq_refl eq_refl _ _ _).
  - exact hbody.
  - intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rw e.
    apply in_or_app. right. now left.
  - intros Ξ1 d Ξ2 eA hle hn.
    apply (mvp_late_okb_d_spec _ _ D kn target md (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ hord)))) b c hbI hcI #|Ξ1| d); [|exact hle|exact hn].
    rw eA nth_error_app2 // Nat.sub_diag. reflexivity.
  - intros Ξ1 d Ξ2 ind k eA ho. apply (mvp_keys_complete D kn target md b c #|Ξ1| d ind k hbI hcI); [|exact ho].
    rw eA nth_error_app2 // Nat.sub_diag. reflexivity.
  - move: hsorts => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI). exact.
  - intros Ξ1 d Ξ2 ind k Ξc eA ho hl hw [Ξr eΞ] hfx.
    have hn : nth_error (List.rev c.(cstr_args)) #|Ξ1| = Some d by rw eA nth_error_app2 // Nat.sub_diag.
    have hk := mvp_keys_complete D kn target md b c #|Ξ1| d ind k hbI hcI hn ho.
    have hsort1 : mvp_occ_sorts_okb D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))
      by move: hsorts => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI).
    destruct (mvp_occ_sorts_nth D kn target _ 0 Ξ1 d Ξ2 ind k ltac:(rw -eA; exact hsort1) ho)
      as (cmd & bc & hcm & hbc & hs).
    have hcons := mvp_key_consistent k cmd hk hcm.
    destruct (hkx k cmd hk hcm) as [ue [mt0 [hue [hargs hcix]]]].
    have hcixb := mvp_copy_indices_wb_spec _ _ _ D k cmd hcix _ _ hbc.
    have hbd : d.(decl_body) = None. { apply hbody. rw eA. apply in_or_app. right. now left. }
    pose proof (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 eA hbd) as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    have hinst := mvp_orig_lead_cvb_spec _ D kn target md
      (mvp_orig_lead_dvb_late _ _ _ (mvp_gate_cv_late_e _ D kn md) _ _ _ _ (proj2 (andb_prop _ _ hord))) b c hbI hcI #|Ξ1| d (ind, k) hn ho.
    have hceq := proj2 (mvp_caps_okb_spec D kn target md b c #|Ξ1| d ind k hcaps hbI hcI hn ho).
    have hcap : forall j0, In j0 (mvp_occ_captures D #|Ξ1| d.(decl_type)) -> j0 < #|Ξ1| /\
      exists e, nth_error Ξ1 (#|Ξ1| - S j0) = Some e /\
        mvp_occurrence D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) (#|Ξ1| - S j0) e.(decl_type) = None /\
        closedn 0 e.(decl_type).
    { intros j0 hj0.
      have hdp : mvp_depsgb wd D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) [] 0 (List.rev c.(cstr_args))
        by move: hdeps => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI).
      destruct (mvp_depsb_capture _ _ _ _ _ _ _ hdp #|Ξ1| d (ind, k) hn ho j0 hj0) as (hlt & hfxd & _).
      have hlt' : j0 < #|Ξ1| := hlt. split; [exact hlt'|].
      destruct (hfxd hlt') as (e & he & hfe).
      have hfe' : is_true (mvp_fixedb D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) (#|Ξ1| - S j0) e.(decl_type)) := hfe.
      destruct (mvp_caps_closedb_spec _ _ _ _ b c #|Ξ1| d (ind, k) hccl hbI hcI hn ho j0 hj0) as (e' & he' & hcl).
      rw he in he'. injection he' as <-.
      exists e. split; [|split; [|exact hcl]].
      - move: he. rw eA nth_error_app1; [lia|]. exact.
      - move: hfe'. rw /mvp_fixedb. move/andP => [_].
        case: (mvp_occurrence _ _ _ _ _ _ (decl_type e)) => //. }
    have eos : mvp_orig_sort D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) #|Ξ1| d =
      mvp_key_sort D kn target md k cmd d.(decl_sort) by rw /mvp_orig_sort ho hcm.
    rw eos.
    exact (orig_occ_typed_g ue hue k cmd hcm hcons (mvp_key_caps D kn target md k) mt0 hargs (mvp_base D kn target md k)
      (copy_cpb_old k cmd hk hcm) eq_refl wfΣt _ _ Ξ1 d Ξ2 ind bc Ξc Ξr
      hfx hcap hceq eA hty ho hbc hs hcixb hinst hl eΞ hw).
  - intros Ξ hl hw hinv hpre. have hc := mvp_mt_original_body _ _ hb.
    have [_ [_ hor]] := mvp_indexed_capb_spec _ _ _ _ hidxr b hbI.
    destruct (ind_indices b) as [|d0 ids] eqn:hi0.
    + (* index-free body: [type_Ind] on the parameters *)
      have hi : ind_indices b = [] by exact hi0.
      destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu' [_ oc']].
      have hl0 := ctx_inst_length (cf := config.default_checker_flags) (on_cindices oc'). rw hi /= in hl0.
      destruct (cstr_indices c); [|discriminate]. rw app_nil_r. constructor.
      rw -hl. apply (mvp_type_ind Ξ i _ hc); [| exact (mvp_body_sort_wf _ _ hb) |exact hw].
      transitivity (ind_indices b); [exact (mvp_original_body_indices _ _ hb)|exact hi].
    + destruct (le_lt_dec #|cstr_args c| (mvp_first_occ D kn (List.rev (cstr_args c)))) as [hle|hgt]; cycle 1.
      { (* G7a: indexed body with a genuine occurrence: the result indices
           are checked in the leading prefix *)
        have hri : mvp_res_inst_cvib (mvp_late_cve mvp_ex D kn md) D kn md b c.
        { destruct hor as [h|h]; [discriminate|]. destruct (h c hcI) as [h'|h']; [lia|exact h']. }
        have [hlow hck] := andb_prop _ _ hri.
        constructor. rw (mvp_cindices_rename _ _ _ _ hb hj) -hl.
        apply (mvp_type_iind Ξ i _ _ hc); [exact (mvp_body_sort_wf _ _ hb)|exact hw|].
        change (ind_indices (nested_declaration_body _ _ _ _ _ _)) with
          (nested_body_indices (mvp_original_body D kn target md b)).
        rw (mvp_original_body_indices _ _ hb) (mvp_indices_inst _ _ hb)
          (params_tele_lift _ _ _ (mvp_indices_closed _ _ hb)).
        destruct hpre as [Ξr eΞ]. subst Ξ.
        have hg : #|List.rev (firstn (mvp_first_occ D kn (List.rev (cstr_args c))) (List.rev (cstr_args c)))| =
          mvp_first_occ D kn (List.rev (cstr_args c)).
        { rw List.length_rev List.length_firstn List.length_rev. lia. }
        have hlr : #|Ξr| = #|List.rev (cstr_args c)| - mvp_first_occ D kn (List.rev (cstr_args c)).
        { move: hl. rw length_app /nested_map_context /map_context length_map hg. lia. }
        have hu : forallb (wf_universes Σs) c.(cstr_indices).
        { refine (ctx_inst_forallb _ _ _ _ _ _ (on_cindices oc)). intros t T ht.
          exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source (unlift_TermTyp ht)))). }
        have ci := orig_res_inst wfΣt _ Ξr _ _ _ i b hb hg hlr hlow hck (mvp_lead_wf_src _ _ _ _ _ hb hj) hu hw.
        have e : #|Ξr ++ nested_map_context sw
            (List.rev (firstn (mvp_first_occ D kn (List.rev (cstr_args c))) (List.rev (cstr_args c))))| =
          #|List.rev (cstr_args c)| - mvp_first_occ D kn (List.rev (cstr_args c)) + mvp_first_occ D kn (List.rev (cstr_args c)).
        { rw length_app /nested_map_context /map_context length_map hg hlr. reflexivity. }
        rw e. exact (ctx_inst_impl _ _ _ _ _ ci (fun t T h => unlift_TermTyp h)). }
      (* indexed body, no genuine occurrence: swap the source conclusion *)
      rw List.length_rev in hl.
      have eΞ := hinv ltac:(rw List.length_rev; exact hle). rw List.rev_involutive in eΞ. subst Ξ.
      constructor.
      have ht := mvp_typing_swap _ _ _ (mvp_concl_typed _ _ _ _ hb hj).
      rw mvp_params_app in ht. unfold cstr_concl in ht. cbn [nested_map_names] in ht. rw map_app in ht.
      change (nested_map_inductive sw (mkInd kn i)) with (mkInd (sw kn) i) in ht. rw mvp_swap_kn in ht.
      rw List.length_rev (mvp_cindices_rename _ _ _ _ hb hj).
      have e := nested_binders_extended (mvp_params md) #|cstr_args c|. rw mvp_params_context mvp_params_len in e.
      have hpars : map rn (mvp_params_at #|md.(ind_params)| #|cstr_args c|) = mvp_params_at #|md.(ind_params)| #|cstr_args c|.
      { rw /mvp_params_at map_map. reflexivity. }
      rw e hpars in ht. exact ht.
  - exact mvp_params_wf_target.
  - exists []. rw List.firstn_nil. reflexivity.
  - intros p d hp. destruct p; discriminate.
Qed.

Theorem mvp_original_ncc_typed_g {wd : bool} (wfΣt : wf Σt.1) (hidxr : mvp_indexed_capb D kn target md) (hord : mvp_order_capb D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  (hcopy : mvp_copy_capb D kn target md) (hcaps : mvp_caps_okb D kn target md) (hdeps : mvp_deps_gokb wd D kn target md)
  i b j c :
  nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o i b.(ind_sort) (nested_binders_context (mvp_params md))
    (mvp_original_constructor D kn target md c).2.
Proof.
  exact (mvp_original_ncc_typed_gb (wd := wd) wfΣt hidxr hord hsorts (proj2 (proj2 (mvp_copy_capb_spec D kn target md hcopy)))
    (mvp_copy_capb_kx hcopy) hcaps hdeps i b j c).
Qed.

(** The indices of an original constructor ([ncc_indices]). *)
Lemma mvp_original_ncc_indices_gb {wd : bool} (wfΣt : wf Σt.1) (hidxr : mvp_indexed_capb D kn target md) (hord : mvp_order_capb D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md) (hccl : mvp_caps_closedb D kn target md = true)
  (hkx : forall k cmd, In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
     {ue : option LevelSet.t & {mt0 : mutual_inductive_body & mvp_ue_ok ue (global_ext_levels Σ) /\
       mvp_args_capb_mt ue D target md mt0 (mvp_key_caps D kn target md k) k cmd = true /\
       mvp_copy_indices_wb mvp_wx (mvp_copy_cv D) ue D k cmd = true}})
  (hcaps : mvp_caps_okb D kn target md) (hdeps : mvp_deps_gokb wd D kn target md)
  i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, List.rev (nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2))
    (skipn #|md.(ind_params)| (nested_constructor_result (mvp_original_constructor D kn target md c).2))
    (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| 0
      b.(ind_indices))).
Proof.
  intros hb hj.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  have hci := on_cindices oc.
  have eres : skipn #|md.(ind_params)| (nested_constructor_result (mvp_original_constructor D kn target md c).2) =
    map rn c.(cstr_indices).
  { cbn [snd mvp_original_constructor]. rw mvp_fields_result.
    rw skipn_all_app_eq; [by rw mvp_params_at_length|]. exact (mvp_cindices_rename _ _ _ _ hb hj). }
  rw eres.
  have [_ [_ hor]] := mvp_indexed_capb_spec _ _ _ _ hidxr b (nth_error_In _ _ hb).
  destruct (ind_indices b) as [|d0 ids] eqn:hi.
  - cbn. cbn in hci. have hl := ctx_inst_length (cf := config.default_checker_flags) hci. cbn in hl.
    destruct (cstr_indices c); [apply ctx_inst_nil|discriminate].
  - rw -hi. rw -hi in hci.
    destruct (le_lt_dec #|cstr_args c| (mvp_first_occ D kn (List.rev (cstr_args c)))) as [hle|hgt]; cycle 1.
    { (* G7a: genuine occurrence in an indexed body *)
      have hri : mvp_res_inst_cvib (mvp_late_cve mvp_ex D kn md) D kn md b c.
      { destruct hor as [h|h]; [discriminate|]. destruct (h c (nth_error_In _ _ hj)) as [h'|h']; [lia|exact h']. }
      have [hlow hck] := andb_prop _ _ hri.
      have hnct := mvp_original_ncc_typed_gb wfΣt hidxr hord hsorts hccl hkx hcaps hdeps i b j c hb hj.
      have hwF := copy_nct_wf _ _ _ _ hnct ltac:(rw mvp_params_context; exact mvp_params_wf_target).
      rw mvp_params_context in hwF.
      destruct (mvp_original_fields_prefix _ _ _ _ hb hj ltac:(lia)) as [Ξr [eF hlr]].
      rw mvp_original_fields_length. rw eF in hwF |- *.
      have hg : #|List.rev (firstn (mvp_first_occ D kn (List.rev (cstr_args c))) (List.rev (cstr_args c)))| =
        mvp_first_occ D kn (List.rev (cstr_args c)).
      { rw List.length_rev List.length_firstn List.length_rev. lia. }
      rw -(List.length_rev (cstr_args c)) in hlr.
      have hu : forallb (wf_universes Σs) c.(cstr_indices).
      { refine (ctx_inst_forallb _ _ _ _ _ _ hci). intros t T ht.
        exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source (unlift_TermTyp ht)))). }
      have ci := orig_res_inst wfΣt _ Ξr _ _ _ i b hb hg hlr hlow hck (mvp_lead_wf_src _ _ _ _ _ hb hj) hu hwF.
      have e : #|List.rev (cstr_args c)| - mvp_first_occ D kn (List.rev (cstr_args c)) +
        mvp_first_occ D kn (List.rev (cstr_args c)) = #|cstr_args c| by rw List.length_rev; lia.
      rw e in ci. exact ci. }
    have ef := mvp_original_fields_swap _ _ _ _ hb hj hle.
    have elen : #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| = #|cstr_args c|.
    { rw -List.length_rev ef /nested_map_context. apply map_context_length. }
    rw ef elen.
    rw -(mvp_indices_fixed _ _ hb) -rn_lift_context -map_rev.
    change (map (map_decl rn) ?Γ) with (map_context rn Γ). rw -/(nested_map_context sw _).
    rw -mvp_params_app.
    refine (rename_ctx_inst sw (fun Γ t T => lift_typing typing Σs Γ (TermTyp t T))
      (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) _ _ _ _ _ hci).
    intros t T h. exact (mvp_lift_typing_swap _ _ h).
Qed.

Lemma mvp_original_ncc_indices_g {wd : bool} (wfΣt : wf Σt.1) (hidxr : mvp_indexed_capb D kn target md) (hord : mvp_order_capb D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md) (hcopy : mvp_copy_capb D kn target md)
  (hcaps : mvp_caps_okb D kn target md) (hdeps : mvp_deps_gokb wd D kn target md)
  i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, List.rev (nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2))
    (skipn #|md.(ind_params)| (nested_constructor_result (mvp_original_constructor D kn target md c).2))
    (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| 0
      b.(ind_indices))).
Proof.
  exact (mvp_original_ncc_indices_gb (wd := wd) wfΣt hidxr hord hsorts (proj2 (proj2 (mvp_copy_capb_spec D kn target md hcopy)))
    (mvp_copy_capb_kx hcopy) hcaps hdeps i b j c).
Qed.

(** *** [ncc_typed] for a copy constructor, from the checked restrictions *)

(** The β key check with the switch on (run 53). *)
Lemma mvp_beta_key_okb_wyl_true_of ue' (Σ' : global_declarations) t' md' yx alt fd m cd k cmd :
  mvp_beta_key_okb_wyl ue' Σ' t' md' yx alt fd m cd k cmd -> mvp_beta_key_okb_wyl ue' Σ' t' md' true alt fd m cd k cmd.
Proof. destruct yx; [exact id|exact (mvp_beta_key_okb_wyl_mono _ _ _ _ _ _ _ _ _ _)]. Qed.

(** The hypotheses of the copy constructor lemmas, from the decidable checks. *)
Lemma mvp_copy_hyps (hord : mvp_order_capb D kn target md) (hcopy : mvp_copy_capb D kn target md)
  (hs2 : mvp_s2_keys_okb D kn target md = true)
  k cmd : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  mvp_ctors_allb cmd (mvp_rec_fields_okb k.1.1 cmd 0) /\ mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) /\
  mvp_copy_orderb D k.1.1 cmd /\ mvp_copy_lead_cvb (mvp_copy_cvy D) D k.1.1 cmd /\
  mvp_copy_indices_wb mvp_wx (mvp_copy_cv D) (mvp_key_ue D kn k cmd target md) D k cmd /\
  mvp_beta_key_okb_wyl (mvp_key_ue D kn k cmd target md) D target md true
    (mvp_beta_alt (mvp_key_ue D kn k cmd target md) D target md kn (mvp_key_caps D kn target md k) k cmd) (Some [])
    #|mvp_key_caps D kn target md k| (mvp_cap_doms (mvp_key_caps D kn target md k)) k cmd /\
  mvp_s2_key_okb D target mvp_ssw k cmd = true /\
  (forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args)) /\
  mvp_args_capb (mvp_key_ue D kn k cmd target md) D target md kn (mvp_key_caps D kn target md k) k cmd.
Proof.
  intros hk hcm.
  destruct (proj1 (mvp_copy_capb_spec D kn target md hcopy) k cmd hk hcm) as (_ & hargs & hrf & hrs & hlead0 & hcix & hbk0).
  have hlead := mvp_lead_yb_cvy _ _ _ _ hlead0. have hbk := mvp_beta_key_okb_wyl_true_of _ _ _ _ _ _ _ _ _ _ _ hbk0.
  have hro := proj1 (mvp_containers_orderb_spec D kn target md) (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ hord)))) k cmd hk hcm.
  have hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args).
  { intros bc' c' hbc hc'. exact (proj2 (copy_body_ishape k cmd hk hcm bc' hbc) c' hc'). }
  have hs2k := mvp_s2_keys_okb_spec D kn target md hs2 k cmd hk hcm.
  repeat split; assumption.
Qed.

Lemma mvp_copy_arity_wf_caps (hord : mvp_order_capb D kn target md) (hcopy : mvp_copy_capb D kn target md)
  (hs2 : mvp_s2_keys_okb D kn target md = true)
  k cmd b0 bc : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx (mvp_copy_cv D) (mvp_key_ue D kn k cmd target md) D k bc ->
  wf_local Σ (nested_binders_context (mvp_params md ++ mvp_key_caps D kn target md k ++ mvp_copy_indices k bc)).
Proof.
  intros hk hcm hb hc.
  destruct (mvp_copy_hyps hord hcopy hs2 k cmd hk hcm) as (hrf & hrs & hro & hlead & hcix & hbk & hs2k & hassum & hargs).
  have hmono := mvp_key_consistent k cmd hk hcm.
  exact (copy_arity_wf _ (mvp_key_hue k cmd hcm) k cmd hcm hmono hargs b0 bc hb hc).
Qed.

(** G7e (E4): the sort of a copy body is well formed. *)
Lemma mvp_copy_sort_wf (hord : mvp_order_capb D kn target md) (hcopy : mvp_copy_capb D kn target md)
  (hs2 : mvp_s2_keys_okb D kn target md = true)
  k cmd b0 bc : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  wf_sort Σ (mvp_key_sort D kn target md k cmd bc.(ind_sort)@[k.1.2]).
Proof.
  intros hk hcm hb.
  destruct (mvp_copy_hyps hord hcopy hs2 k cmd hk hcm) as (hrf & hrs & hro & hlead & hcix & hbk & hs2k & hassum & hargs).
  have hmono := mvp_key_consistent k cmd hk hcm.
  exact (copy_key_sort_wf _ (mvp_key_hue k cmd hcm) k cmd hargs _ (copy_body_sort_wf k cmd hcm hmono b0 bc hb)).
Qed.

Theorem mvp_copy_ncc_typed_g (wfΣt : wf Σt.1) (hord : mvp_order_capb D kn target md) (hcopy : mvp_copy_capb D kn target md)
  (hs2 : mvp_s2_keys_okb D kn target md = true)
  k cmd b0 bc j c : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (mvp_base D kn target md k + b0))
    (mvp_key_sort D kn target md k cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md)) (mvp_copy_constructor D kn target md k.1.1 cmd k c).2.
Proof.
  intros hk hcm hb hj.
  destruct (mvp_copy_hyps hord hcopy hs2 k cmd hk hcm) as (hrf & hrs & hro & hlead & hcix & hbk & hs2k & hassum & hargs).
  have hmono := mvp_key_consistent k cmd hk hcm.
  exact (copy_ncc_typed _ (mvp_key_hue k cmd hcm) k cmd hk hcm hmono hargs wfΣt hrf hrs hro hlead hcix hbk hs2k hassum b0 bc j c hb hj).
Qed.

Theorem mvp_copy_ncc_indices_g (wfΣt : wf Σt.1) (hord : mvp_order_capb D kn target md) (hcopy : mvp_copy_capb D kn target md)
  (hs2 : mvp_s2_keys_okb D kn target md = true)
  k cmd b0 bc j c : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs o (mvp_copy_constructor D kn target md k.1.1 cmd k c).2))
     (skipn #|mvp_params md| (nested_constructor_result (mvp_copy_constructor D kn target md k.1.1 cmd k c).2))
     (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_copy_constructor D kn target md k.1.1 cmd k c).2| 0
       (nested_body_indices (mvp_copy_body D kn target md k.1.1 cmd k bc)))).
Proof.
  intros hk hcm hb hj.
  destruct (mvp_copy_hyps hord hcopy hs2 k cmd hk hcm) as (hrf & hrs & hro & hlead & hcix & hbk & hs2k & hassum & hargs).
  have hmono := mvp_key_consistent k cmd hk hcm.
  exact (copy_ncc_indices _ (mvp_key_hue k cmd hcm) k cmd hk hcm hmono hargs wfΣt hrf hrs hro hlead hcix hbk hs2k hassum b0 bc j c hb hj).
Qed.
End Env.

(** Run 60: the instance [cps := mvp_copies] of the generic section, under
    the statements of [mvp_compile] (consumers unchanged). *)
Section EnvOld.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).

Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let mt := mvp_compile Σ0.(declarations) kn target md.
Let Σt := arities_env Σ target mt.

Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb Σ0.(declarations) kn target md).
Local Abbreviation uabs := (abstract_ind_instance mt).
Local Abbreviation D := Σ0.(declarations).
Local Abbreviation o := #|mvp_originals D kn target md|.

Lemma mvp_copies_nil0 : md.(ind_bodies) = [] -> mvp_copies D kn target md = [].
Proof. intros hb. rw /mvp_copies /mvp_keys /mvp_inner_keys hb. reflexivity. Qed.

Lemma mvp_copies_arity0 i v : nth_error (mvp_copies D kn target md) i = Some v ->
  ∑ v', (nth_error (mvp_copies D kn target md) i = Some v') × (mvp_varity v' = mvp_varity v).
Proof. intros h. exists v. split; [exact h|reflexivity]. Qed.

Theorem mvp_original_ncc_typed {wd : bool} (wfΣt : wf Σt.1) (hord : mvp_order_capb D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  (hcopy : mvp_copy_capb D kn target md) (hcaps : mvp_caps_okb D kn target md) (hdeps : mvp_deps_gokb wd D kn target md)
  i b j c :
  nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o i b.(ind_sort) (nested_binders_context (mvp_params md))
    (mvp_original_constructor D kn target md c).2.
Proof.
  intros h1 h2. exact (mvp_original_ncc_typed_g Σ0 kn target md (mvp_copies D kn target md) wfΣ0 hud fkn ftg ne onI hsrc hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    mvp_copies_nil0 mvp_copies_arity0 wfΣt hidx hord hsorts hcopy hcaps hdeps i b j c h1 h2).
Qed.

Lemma mvp_original_ncc_indices {wd : bool} (wfΣt : wf Σt.1) (hord : mvp_order_capb D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md) (hcopy : mvp_copy_capb D kn target md)
  (hcaps : mvp_caps_okb D kn target md) (hdeps : mvp_deps_gokb wd D kn target md)
  i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, List.rev (nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2))
    (skipn #|md.(ind_params)| (nested_constructor_result (mvp_original_constructor D kn target md c).2))
    (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| 0
      b.(ind_indices))).
Proof.
  intros h1 h2. exact (mvp_original_ncc_indices_g Σ0 kn target md (mvp_copies D kn target md) wfΣ0 hud fkn ftg ne onI hsrc hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    mvp_copies_nil0 mvp_copies_arity0 wfΣt hidx hord hsorts hcopy hcaps hdeps i b j c h1 h2).
Qed.

Theorem mvp_copy_ncc_typed (wfΣt : wf Σt.1) (hord : mvp_order_capb D kn target md) (hcopy : mvp_copy_capb D kn target md)
  (hs2 : mvp_s2_keys_okb D kn target md = true)
  k cmd b0 bc j c : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (mvp_base D kn target md k + b0))
    (mvp_key_sort D kn target md k cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md)) (mvp_copy_constructor D kn target md k.1.1 cmd k c).2.
Proof.
  intros h1 h2 h3 h4. exact (mvp_copy_ncc_typed_g Σ0 kn target md (mvp_copies D kn target md) wfΣ0 hud fkn ftg onI hsrc hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    mvp_copies_nil0 mvp_copies_arity0 wfΣt hord hcopy hs2 k cmd b0 bc j c h1 h2 h3 h4).
Qed.

Theorem mvp_copy_ncc_indices (wfΣt : wf Σt.1) (hord : mvp_order_capb D kn target md) (hcopy : mvp_copy_capb D kn target md)
  (hs2 : mvp_s2_keys_okb D kn target md = true)
  k cmd b0 bc j c : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc -> nth_error bc.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs o (mvp_copy_constructor D kn target md k.1.1 cmd k c).2))
     (skipn #|mvp_params md| (nested_constructor_result (mvp_copy_constructor D kn target md k.1.1 cmd k c).2))
     (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_copy_constructor D kn target md k.1.1 cmd k c).2| 0
       (nested_body_indices (mvp_copy_body D kn target md k.1.1 cmd k bc)))).
Proof.
  intros h1 h2 h3 h4. exact (mvp_copy_ncc_indices_g Σ0 kn target md (mvp_copies D kn target md) wfΣ0 hud fkn ftg onI hsrc hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    mvp_copies_nil0 mvp_copies_arity0 wfΣt hord hcopy hs2 k cmd b0 bc j c h1 h2 h3 h4).
Qed.

End EnvOld.

End WithOrc1.

(** Run 117 (T3): the index oracle of the gate, [mvp_copy_cv], is found
    automatically where a lemma is parametric in it. *)
#[export] Hint Extern 0 (mvp_cvx_sound _ (mvp_copy_cv _)) => (eapply mvp_cvx_sound_copy_cv; eassumption) : typeclass_instances.
(** Run 118 (D117-2): likewise for the lead oracle of the gate, [mvp_copy_cvy]. *)
#[export] Hint Extern 0 (mvp_cvx_sound _ (mvp_copy_cvy _)) => (eapply mvp_cvx_sound_copy_cvy; eassumption) : typeclass_instances.
#[export] Hint Extern 0 (mvp_cvy_le _ (mvp_copy_cvy _)) => (exact (mvp_cvy_le_refl _)) : typeclass_instances.
(** Run 119 (D118-4, D118-6): likewise for the lead check at an oracle
    and for the strict late-field check of the gate. *)
#[export] Hint Extern 0 (mvp_lic_sound _ (mvp_lead_cvic _ _)) => (eapply mvp_lic_sound_cvic; first [eassumption|typeclasses eauto]) : typeclass_instances.
#[export] Hint Extern 0 (mvp_lic_le _ (mvp_lead_cvic _ _)) => (apply mvp_lic_le_cvic; typeclasses eauto) : typeclass_instances.
#[export] Hint Extern 0 (mvp_lsc_sound _ (mvp_lsc0 _)) => (exact (mvp_lsc_sound_lsc0 _)) : typeclass_instances.
#[export] Hint Extern 0 (mvp_lsc_le _ (mvp_lsc0 _)) => (exact (mvp_lsc_le_refl _)) : typeclass_instances.
