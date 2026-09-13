(* Distributed under the terms of the MIT license. *)
(** * Renaming for typing and for typed conversion, simultaneously.

    Port of upstream [Typing/PCUICRenameTyp.v] to the fully typed conversion
    fork.  Because [cumulSpec0] here stores [typing] derivations and carries a
    type index, renaming for typing and renaming for conversion have to be
    proved at the same time, over [PCUICCumulSize]'s [typing_cumulSpec0_ind].
    The main result is [typing_cumulSpec0_rename]; the convenient corollaries
    [typing_rename_P], [cumulSpec0_rename] and [typing_rename] are at the end.

    ** What is taken on trust

    Nothing.  All 43 constructor cases are proved and every result in the file
    is closed by [Qed].  The [cumul_iota_irrel] case is the one that is long
    enough to be worth reading on its own, so it is kept as a separate lemma,
    [cumul_iota_irrel_rename], rather than inlined in the induction.

    ** Why [is_closed_context Γ] appears on the conversion side

    The conversion motive carries [is_closed_context Γ] because several rules
    need [PCUICOnFreeVarsSpec.cumulSpec0_is_open] on their own premises (for
    instance [cumul_iota_rel] needs the branch contexts to be closed under the
    parameters before [rename_iota_red] applies, and [cumul_Lambda] needs the
    domain open before it can extend the context).  Openness is thus a theorem
    invoked at each such rule, never a hypothesis threaded through the
    induction: a sub-derivation's type index is not a function of the
    conclusion's, so threading is not even statable here.

    ** What had to be ported or newly proved

    The purely syntactic commutation lemmas that this fork's
    [Conversion/PCUICRenameConv.v] does already have are used as they are.  The
    first section below ports the ones upstream keeps in *this* file (they need
    [wf Σ] and a [declared_*] hypothesis: [rename_case_branch_type],
    [rename_wf_fixpoint], [rename_prim_type], ...) and adds two families that
    exist nowhere:

    - [case_predicate_context_eq] / [case_branch_context_eq], saying that the
      contexts [type_Case] speaks of ([case_predicate_context],
      [case_branch_context]) are *equal*, not merely alpha-equal, to the ones
      [cumul_predicate] / [cumul_branches] speak of ([inst_case_predicate_context],
      [inst_case_branch_context]).  Upstream only has the alpha version
      ([PCUICAlpha.inst_case_predicate_context_eq]) and then transports
      [wf_local] along alpha, which needs [typing_alpha], a theorem downstream
      of renaming.  Equality holds outright: both contexts take their binder
      names from [pcontext]/[bcontext] and their types from the declaration,
      which [conv_pctx] / the branch alpha-equation say are the same.

    The well-formedness of the renamed fixpoint context, on the other hand,
    does not have to be rebuilt here.  [typing_cumulSpec0_ind] hands
    [All_local_env (lift_typing1 ...) (Γ ,,, fix_context mfix)] over in its
    four fixpoint cases, exactly as [typing_ind_env] hands [PΓ Σ (Γ ,,, types)]
    over in its two, so [wfl_ren] applies to it directly.  (Upstream's
    [All_mfix_wf] could not have replaced it: it goes through weakening, which
    in this development is a consequence of renaming.) *)
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases PCUICInduction
  PCUICLiftSubst PCUICUnivSubst
  PCUICTyping PCUICReduction PCUICGlobalEnv PCUICClosed PCUICEquality PCUICRenameDef
  PCUICSigmaCalculus PCUICOnFreeVars PCUICOnFreeVarsConv PCUICGuardCondition
  PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnvConv PCUICWeakeningEnvTyp PCUICClosedConv PCUICClosedTyp
  PCUICRenameConv PCUICOnFreeVarsSpec.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
Set Equations With UIP.

Open Scope sigma_scope.
Set Keyed Unification.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

Section Renaming.

Context `{cf : checker_flags}.

(** ** Renamings on extended contexts *)

Lemma renaming_vass :
  forall P Σ Γ Δ na A f,
    wf_local Σ (Δ ,, vass na (rename f A)) ->
    renaming P Σ Γ Δ f ->
    renaming (shiftnP 1 P) Σ (Γ ,, vass na A) (Δ ,, vass na (rename f A)) (shiftn 1 f).
Proof.
  intros P Σ Γ Δ na A f hΓ [? h].
  split. 1: auto.
  eapply urenaming_vass; assumption.
Qed.

Lemma renaming_vdef :
  forall P Σ Γ Δ na b B f,
    wf_local Σ (Δ ,, vdef na (rename f b) (rename f B)) ->
    renaming P Σ Γ Δ f ->
    renaming (shiftnP 1 P) Σ (Γ ,, vdef na b B) (Δ ,, vdef na (rename f b) (rename f B)) (shiftn 1 f).
Proof.
  intros P Σ Γ Δ na b B f hΓ [? h].
  split. 1: auto.
  eapply urenaming_vdef; assumption.
Qed.

(** ** Commutation of [rename] with the case-tree combinators *)

Lemma rename_ind_predicate_context {Σ : global_env_ext} {wfΣ : wf Σ} {f ind mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  rename_context (shiftn (context_assumptions (ind_params mdecl)) f) (ind_predicate_context ind mdecl idecl) =
  ind_predicate_context ind mdecl idecl.
Proof.
  intros isdecl.
  generalize (declared_inductive_closed_pars_indices isdecl).
  rewrite closedn_ctx_app => /andP [] clpars /= clinds.
  rewrite /ind_predicate_context.
  rewrite /expand_lets_ctx /expand_lets_k_ctx.
  rewrite !rename_context_snoc /= /map_decl /= /snoc. f_equal.
  - f_equal. len.
    rewrite rename_mkApps /=. f_equal.
    rewrite shiftn_add.
    relativize (#|_| + _).
    1:now erewrite -> rename_to_extended_list.
    now len.
  - rewrite rename_context_subst.
    rewrite rename_closed_extended_subst //. f_equal.
    rewrite shiftn_add Nat.add_comm. len.
    rewrite rename_context_lift. f_equal.
    rewrite rename_closedn_ctx //.
Qed.

Lemma rename_case_predicate_context {Σ : global_env_ext} {wfΣ : wf Σ} {ind mdecl idecl f p} :
  declared_inductive Σ ind mdecl idecl ->
  wf_predicate mdecl idecl p ->
  rename_context f (case_predicate_context ind mdecl idecl p) =
  case_predicate_context ind mdecl idecl (rename_predicate f p).
Proof.
  intros decli wfp.
  unfold case_predicate_context. simpl.
  unfold id. unfold case_predicate_context_gen.
  rewrite rename_context_set_binder_name.
  - len.
    now rewrite -(wf_predicate_length_pcontext wfp).
  - f_equal. rewrite /pre_case_predicate_context_gen.
    rewrite rename_inst_case_context.
    rewrite (wf_predicate_length_pars wfp) (declared_minductive_ind_npars decli).
    now rewrite (rename_ind_predicate_context decli).
Qed.

Lemma rename_case_branch_type {Σ : global_env_ext} {wfΣ : wf Σ} f (ci : case_info) mdecl idecl p br i cdecl :
  declared_inductive Σ ci mdecl idecl ->
  wf_predicate mdecl idecl p ->
  wf_branch cdecl br ->
  let ptm := it_mkLambda_or_LetIn (case_predicate_context ci mdecl idecl p) (preturn p) in
  let p' := rename_predicate f p in
  let ptm' := it_mkLambda_or_LetIn (case_predicate_context ci mdecl idecl p') (preturn p') in
  case_branch_type ci mdecl idecl
     (rename_predicate f p)
     (map_branch_shift rename shiftn f br)
     ptm' i (rename_constructor_body mdecl f cdecl) =
  map_pair (rename_context f) (rename (shiftn #|bcontext br| f))
  (case_branch_type ci mdecl idecl p br ptm i cdecl).
Proof.
  intros decli wfp wfb ptm p' ptm'.
  rewrite /case_branch_type /case_branch_type_gen /map_pair /=.
  rewrite rename_case_branch_context_gen //.
  { eapply (declared_inductive_closed_params decli). }
  { len; now apply wf_branch_length. }
  { rewrite -(declared_minductive_ind_npars decli).
    apply (wf_predicate_length_pars wfp). }
  f_equal.
  rewrite rename_mkApps map_app map_map_compose.
  rewrite (wf_branch_length wfb).
  f_equal.
  * rewrite /ptm' /ptm !lift_it_mkLambda_or_LetIn !rename_it_mkLambda_or_LetIn.
    rewrite !lift_rename. f_equal.
    ++ rewrite /p'. len.
      epose proof (rename_context_lift f #|cstr_args cdecl| 0).
        rewrite Nat.add_0_r in H.
        rewrite H. len.
        rewrite shiftn0 //. f_equal.
        rewrite (rename_case_predicate_context (Σ := Σ) decli wfp) //.
    ++ rewrite /p'. rewrite Nat.add_0_r. simpl. len.
      rewrite map2_length //. 1:{ len. now rewrite (wf_predicate_length_pcontext wfp). }
      rewrite - !lift_rename; len. rewrite case_predicate_context_length // shiftn_add.
      now rewrite -rename_shiftnk Nat.add_comm.
  * rewrite /= rename_mkApps /=. f_equal.
    ++ rewrite !map_map_compose /id. apply map_ext => t.
      rewrite /expand_lets /expand_lets_k.
      rewrite -rename_subst_instance. len.
      rewrite -shiftn_add -shiftn_add.
      rewrite rename_subst map_rev. f_equal.
      rewrite List.length_rev rename_subst.
      rewrite (wf_predicate_length_pars wfp).
      rewrite (declared_minductive_ind_npars decli).
      rewrite -{2}(context_assumptions_subst_instance (puinst p) (ind_params mdecl)).
      rewrite rename_closed_extended_subst.
      { rewrite closedn_subst_instance_context.
        apply (declared_inductive_closed_params decli). }
      f_equal. len. rewrite !shiftn_add.
      rewrite (Nat.add_comm _ (context_assumptions _)) rename_shiftnk.
      f_equal. rewrite Nat.add_comm rename_subst.
      rewrite rename_inds. f_equal.
      rewrite shiftn_add. now len.
    ++ unfold id. f_equal. f_equal.
       rewrite map_app map_map_compose.
       rewrite map_map_compose.
       setoid_rewrite rename_shiftn. len. f_equal.
       rewrite rename_to_extended_list.
       now rewrite /to_extended_list /to_extended_list_k reln_fold.
Qed.

(** ** Assorted commutation lemmas for [rename]

    Ported verbatim from upstream [PCUICRenameTyp.v]; they are stated over
    plain syntax but were never moved into [Conversion/PCUICRenameConv.v]. *)

Lemma subst1_inst :
  forall t n u,
    t{ n := u } = t.[⇑^n (u ⋅ ids)].
Proof.
  intros t n u.
  unfold subst1. rewrite subst_inst.
  eapply inst_ext. intro i.
  unfold Upn, subst_compose, subst_consn.
  destruct (Nat.ltb_spec0 i n).
  - rewrite -> nth_error_idsn_Some by assumption. reflexivity.
  - rewrite -> nth_error_idsn_None by lia.
    rewrite idsn_length.
    destruct (Nat.eqb_spec (i - n) 0).
    + rewrite e. simpl. reflexivity.
    + replace (i - n) with (S (i - n - 1)) by lia. simpl.
      destruct (i - n - 1) eqn: e.
      * simpl. reflexivity.
      * simpl. reflexivity.
Qed.

Lemma rename_predicate_preturn f p :
  rename (shiftn #|p.(pcontext)| f) (preturn p) =
  preturn (rename_predicate f p).
Proof. reflexivity. Qed.

Lemma rename_decompose_prod_assum f Γ t :
    decompose_prod_assum (rename_context f Γ) (rename (shiftn #|Γ| f) t)
    = let '(Γ, t) := decompose_prod_assum Γ t in (rename_context f Γ, rename (shiftn #|Γ| f) t).
Proof.
  induction t in Γ |- *. all: try reflexivity.
  - specialize (IHt2 (Γ ,, vass na t1)).
    rewrite rename_context_snoc /= in IHt2.
    simpl. now rewrite shiftn_add IHt2.
  - specialize (IHt3 (Γ ,, vdef na t1 t2)).
    rewrite rename_context_snoc /= in IHt3.
    simpl. now rewrite shiftn_add IHt3.
Qed.

Lemma rename_app_context f Γ Δ :
  rename_context f (Γ ,,, Δ) =
  rename_context f Γ ,,, rename_context (shiftn #|Γ| f) Δ.
Proof.
  rewrite /rename_context fold_context_k_app /app_context. f_equal.
  apply fold_context_k_ext. intros i x. now rewrite shiftn_add.
Qed.

Lemma rename_smash_context f Γ Δ :
  rename_context f (smash_context Γ Δ) =
  smash_context (rename_context (shiftn #|Δ| f) Γ) (rename_context f Δ).
Proof.
  induction Δ as [|[na [b|] ty] Δ] in Γ |- *; simpl; auto;
    rewrite ?shiftn0 // ?rename_context_snoc IHΔ /=; len.
  - f_equal. now rewrite rename_context_subst /= shiftn_add.
  - f_equal. rewrite rename_app_context /map_decl /= /app_context.
    f_equal.
    * now rewrite shiftn_add.
    * rewrite /rename_context fold_context_k_tip /map_decl /=. do 2 f_equal.
      now rewrite shiftn0.
Qed.

Lemma nth_error_rename_context f Γ n :
  nth_error (rename_context f Γ) n =
  option_map (map_decl (rename (shiftn (#|Γ| - S n) f))) (nth_error Γ n).
Proof.
  induction Γ in n |- *; intros.
  - simpl. unfold rename_context, fold_context_k; simpl; rewrite nth_error_nil. easy.
  - simpl. destruct n; rewrite rename_context_snoc.
    + simpl. lia_f_equal.
    + simpl. rewrite IHΓ; simpl in *.
      assert (e : #|Γ| - S n = S #|Γ| - S (S n)). { lia. }
      rewrite e. reflexivity.
Qed.

Lemma rename_check_one_fix f (mfix : mfixpoint term) d x :
  check_one_fix d = Some x ->
  check_one_fix (map_def (rename f) (rename (shiftn #|mfix| f)) d) = Some x.
Proof.
  destruct d; simpl.
  move: (rename_decompose_prod_assum f [] dtype).
  rewrite shiftn0. intros ->.
  destruct decompose_prod_assum.
  rewrite -(rename_smash_context f []).
  destruct nth_error eqn:hnth => //.
  pose proof (nth_error_Some_length hnth). len in H.
  simpl in H.
  destruct (nth_error (List.rev (rename_context _ _)) _) eqn:hnth'.
  2:{ eapply nth_error_None in hnth'. len in hnth'. }
  rewrite nth_error_rev_inv in hnth; len; auto.
  len in hnth. simpl in hnth.
  rewrite nth_error_rev_inv in hnth'; len; auto.
  len in hnth'. simpl in hnth'.
  rewrite nth_error_rename_context /= hnth /= in hnth'. noconf hnth'.
  simpl.
  destruct decompose_app eqn:da. len.
  destruct t0 => /= //.
  eapply decompose_app_inv in da. rewrite da.
  rewrite rename_mkApps. simpl. rewrite decompose_app_mkApps //.
Qed.

Lemma rename_check_one_cofix f (mfix : mfixpoint term) d x :
  check_one_cofix d = Some x ->
  check_one_cofix (map_def (rename f) (rename (shiftn #|mfix| f)) d) = Some x.
Proof.
  destruct d; simpl.
  move: (rename_decompose_prod_assum f [] dtype).
  rewrite shiftn0. intros ->.
  destruct decompose_prod_assum.
  destruct decompose_app eqn:da.
  destruct t0 => /= //.
  eapply decompose_app_inv in da. rewrite da /=.
  rewrite rename_mkApps. simpl. rewrite decompose_app_mkApps //.
Qed.

Lemma rename_wf_fixpoint (Σ : global_env) f mfix :
  wf_fixpoint Σ mfix ->
  wf_fixpoint Σ (map (map_def (rename f) (rename (shiftn #|mfix| f))) mfix).
Proof.
  unfold wf_fixpoint, wf_fixpoint_gen.
  rewrite forallb_map.
  move/andP => [] hmfix ho.
  apply/andP; split.
  { eapply forallb_impl; tea. intros. cbn in H0.
    now eapply isLambda_rename. }
  move: ho.
  rewrite map_map_compose.
  destruct (map_option_out (map check_one_fix mfix)) as [[]|] eqn:hmap => //.
  eapply map_option_out_impl in hmap.
  2:{ intros x y. apply (rename_check_one_fix f mfix). }
  now rewrite hmap.
Qed.

Lemma rename_wf_cofixpoint (Σ : global_env) f mfix :
  wf_cofixpoint Σ mfix ->
  wf_cofixpoint Σ (map (map_def (rename f) (rename (shiftn #|mfix| f))) mfix).
Proof.
  unfold wf_cofixpoint, wf_cofixpoint_gen.
  rewrite map_map_compose.
  destruct (map_option_out (map check_one_cofix mfix)) as [[]|] eqn:hmap => //.
  eapply map_option_out_impl in hmap.
  2:{ intros x y. apply (rename_check_one_cofix f mfix). }
  now rewrite hmap.
Qed.

Lemma rename_subst_telescope f s Γ :
  rename_telescope f (subst_telescope s 0 Γ) =
  subst_telescope (map (rename f) s) 0
    (rename_telescope (shiftn #|s| f) Γ).
Proof.
  rewrite /rename_telescope /subst_telescope.
  rewrite !mapi_compose. apply mapi_ext => k' d.
  rewrite !compose_map_decl; apply map_decl_ext => t'.
  now rewrite Nat.add_0_r rename_subst.
Qed.

Instance rename_telescope_ext : Proper (`≐1` ==> `≐1`) rename_telescope.
Proof.
  intros f g Hfg Γ.
  rewrite /rename_telescope. apply mapi_ext => n x.
  now rewrite Hfg.
Qed.

Lemma rename_telescope_shiftn0 f Γ : rename_telescope (shiftn 0 f) Γ = rename_telescope f Γ.
Proof. now sigma. Qed.

Lemma rename_telescope_cons f d Γ :
  rename_telescope f (d :: Γ) = rename_decl f d :: rename_telescope (shiftn 1 f) Γ.
Proof.
  rewrite /rename_telescope mapi_cons /rename_decl.
  f_equal; sigma => //.
  apply mapi_ext => i x. now rewrite shiftn_add Nat.add_1_r.
Qed.

Hint Rewrite <- Upn_ren : sigma.

Lemma rename_prim_type f p pty : rename f (prim_type p pty) = prim_type (map_prim (rename f) p) pty.
Proof.
  destruct p as [? []]; cbn; simp prim_type => //.
Qed.

(** ** [case_predicate_context] versus [inst_case_predicate_context]

    [type_Case] and the [case_*] records state the predicate/branch contexts as
    [case_predicate_context] / [case_branch_context], built from the global
    declaration, whereas [cumul_predicate] and [cumul_branches] state them as
    [inst_case_predicate_context] / [inst_case_branch_context], built from the
    predicate's own [pcontext].  Upstream only relates the two up to
    [eq_context_upto_names] ([PCUICAlpha.inst_case_predicate_context_eq]) and
    then transports [wf_local] along alpha, which needs [typing_alpha], i.e. a
    theorem downstream of renaming.  In fact the two contexts are *equal*: both
    take their binder names from [pcontext] and their types from the (equal, by
    [conv_pctx]) declaration types, so no alpha transport is needed. *)

Lemma map2_set_binder_name_alpha (Γ Δ : context) :
  eq_context_upto_names Γ Δ ->
  map2 set_binder_name (forget_types Γ) Δ = Γ.
Proof.
  induction 1 as [|d d' Γ0 Δ0 r h ih]; cbn; [reflexivity|].
  rewrite ih. f_equal. destruct r; cbn; reflexivity.
Qed.

Lemma forget_types_inst_case_context params puinst ctx :
  forget_types (inst_case_context params puinst ctx) = forget_types ctx.
Proof.
  rewrite /inst_case_context /subst_context forget_types_fold_context_k.
  rewrite /forget_types /subst_instance /= /subst_instance_context /map_context.
  now rewrite map_map_compose.
Qed.

Lemma inst_case_context_alpha params puinst Γ Δ :
  eq_context_upto_names Γ Δ ->
  eq_context_upto_names (inst_case_context params puinst Γ) (inst_case_context params puinst Δ).
Proof.
  intro h. rewrite /inst_case_context /subst_context.
  apply eq_context_upto_names_fold.
  now apply trans_eq_context_upto_names.
Qed.

Lemma case_predicate_context_eq {ci mdecl idecl p} :
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci mdecl idecl) ->
  case_predicate_context ci mdecl idecl p = inst_case_predicate_context p.
Proof.
  intro h.
  rewrite /case_predicate_context /case_predicate_context_gen /pre_case_predicate_context_gen
    /inst_case_predicate_context.
  rewrite -{1}(forget_types_inst_case_context p.(pparams) p.(puinst) p.(pcontext)).
  apply map2_set_binder_name_alpha.
  now apply inst_case_context_alpha.
Qed.

Lemma case_branch_context_eq {ci mdecl cdecl p br} :
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl) ->
  case_branch_context ci mdecl p (forget_types br.(bcontext)) cdecl
  = inst_case_branch_context p br.
Proof.
  intro h.
  rewrite /case_branch_context /case_branch_context_gen /pre_case_branch_context_gen
    /inst_case_branch_context.
  rewrite -{1}(forget_types_inst_case_context p.(pparams) p.(puinst) br.(bcontext)).
  apply map2_set_binder_name_alpha.
  now apply inst_case_context_alpha.
Qed.

(** [All_Forall.v] has no [All3_All_mix_left]; the [cumul_branches] case of
    [cumulSpec0_rename] needs to carry a per-branch fact (the [wf_local] of the
    branch context, which comes from the [case_branch_typing] record, indexed
    by [ind_ctors]) into an [All3] indexed by the branch list. *)
Lemma All3_All_mix_left {A B C} {P : A -> Type} {Q : A -> B -> C -> Type} {l l' l''} :
  All P l -> All3 Q l l' l'' -> All3 (fun x y z => (P x × Q x y z)%type) l l' l''.
Proof.
  intros h H. induction H as [|x y z l1 l2 l3 r rs ih]; [constructor|].
  depelim h. constructor; [split; assumption|now apply ih].
Qed.

End Renaming.

(* ========================================================================= *)
(** * Renaming for typing and for typed conversion                           *)
(* ========================================================================= *)

Section RenameTyping.

Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The two motives.  [rename_cumul_pred] carries [is_closed_context Γ] because
    the conversion side has to invoke [cumulSpec0_is_open] on its premises; see
    the comment on [cumulSpec0_rename] below. *)

Definition rename_typing_pred (Γ : context) (t A : term) : Type :=
  forall P Δ f, renaming (shiftnP #|Γ| P) Σ Γ Δ f -> Σ ;;; Δ |- rename f t : rename f A.

Definition rename_cumul_pred (Γ : context) pb (t u A : term) : Type :=
  forall P Δ f, renaming (shiftnP #|Γ| P) Σ Γ Δ f -> is_closed_context Γ ->
    @cumulSpec0 cf typing Σ Δ pb (rename f t) (rename f u) (rename f A).

Lemma wf_local_app_renaming P Γ Δ :
  All_local_rel (lift_typing1 rename_typing_pred) Γ Δ ->
  forall Δ' f,
  renaming (shiftnP #|Γ| P) Σ Γ Δ' f ->
  wf_local Σ (Δ' ,,, rename_context f Δ).
Proof.
  intros X Δ' f hf. destruct hf as [hΔ' hf].
  induction X using All_local_rel_ind1.
  1: assumption.
  rewrite rename_context_snoc /=. apply All_local_env_snoc; auto.
  eapply lift_typing_map with (j := j_decl _) => //.
  eapply lift_typing_impl; [exact X|].
  intros t T HT. eapply HT.
  split; auto.
  eapply urenaming_ext.
  { now rewrite length_app -shiftnP_add. }
  { reflexivity. }
  now eapply urenaming_context.
Qed.


(** Turning a [lift_typing] premise handed over at the conjoined relation into
    the corresponding premise for the renamed judgement: the renaming instance
    of [lt_conj_map], kept as an abbreviation because the fifteen call sites
    would otherwise all repeat the same implication. *)
Lemma lt_rename {Γ j P Δ f} :
  lift_typing1 (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × rename_typing_pred Γ' t T)%type) Γ j ->
  renaming (shiftnP #|Γ| P) Σ Γ Δ f ->
  lift_typing0 (typing Σ Δ) (judgment_map (rename f) j).
Proof.
  intros X hf.
  exact (lt_conj_map Σ _ (Δ := Δ) X (fun t T _ HT => HT _ _ _ hf) (fun _ => eq_refl)).
Qed.

(** [wf_local] for a renamed context extension, straight from the premise the
    induction principle hands over: [wfl_conj_impl] drops the derivation half,
    [All_local_env_app_inv] turns the absolute context into a relative one, and
    [wf_local_app_renaming] does the renaming. *)
Lemma wfl_ren {Γ Ξ P Δ f} :
  All_local_env
    (lift_typing1 (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × rename_typing_pred Γ' t T)%type))
    (Γ ,,, Ξ) ->
  renaming (shiftnP #|Γ| P) Σ Γ Δ f ->
  wf_local Σ (Δ ,,, rename_context f Ξ).
Proof.
  intros X hf.
  eapply (wf_local_app_renaming P Γ Ξ); [|exact hf].
  refine (snd (All_local_env_app_inv (Γ := Γ) (Γ' := Ξ) _)).
  refine (wfl_conj_impl Σ _ X _). intros ? ? ? _ h; exact h.
Qed.

(** ** Renaming the two [tCase] side-condition records

    [type_Case], [cumul_Case], [cumul_iota_rel] and [cumul_iota_irrel] all
    carry the same two records, so the work is done once here. *)

Notation ren_conj :=
  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × rename_typing_pred Γ' t T)%type) (only parsing).

Lemma csc_rename {Γ ci p ps mdecl idecl indices P Δ f} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions
    (fun _ Δ' => All_local_env (lift_typing1 ren_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  renaming (shiftnP #|Γ| P) Σ Γ Δ f ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci
    (rename_predicate f p) ps mdecl idecl (map (rename f) indices)
    (case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p)).
Proof.
  intros isdecl Hside hf.
  destruct Hside as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  assert (epctx : rename_context f (case_predicate_context ci.(ci_ind) mdecl idecl p)
                = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
    by exact (rename_case_predicate_context (Σ := Σ) isdecl wfp).
  econstructor; tea.
  - now eapply rename_wf_predicate.
  - rewrite -epctx. exact (wfl_ren wfpctx hf).
  - revert ind_inst.
    rewrite /= /id -map_app.
    rewrite -{2}[subst_instance _ _](rename_closedn_ctx f 0).
    { pose proof (declared_inductive_closed_pars_indices isdecl).
      now rewrite closedn_subst_instance_context. }
    rewrite rename_context_telescope.
    rewrite rename_telescope_shiftn0.
    intro c. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c (fun t T _ ht => ht _ _ _ hf)
                      eq_refl (rename_telescope_cons f)
                      (fun a Ξ => rename_subst_telescope f [a] Ξ)).
Qed.

Lemma cbt_rename {Γ ci p ps mdecl idecl brs P Δ f} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  case_branch_typing
    (fun _ Δ' => All_local_env (lift_typing1 ren_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl
    (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn))
    brs ->
  renaming (shiftnP #|Γ| P) Σ Γ Δ f ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci
    (rename_predicate f p) ps mdecl idecl
    (it_mkLambda_or_LetIn
       (case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
       (rename_predicate f p).(preturn))
    (map (rename_branch f) brs).
Proof.
  intros isdecl wfp Hbrty hf.
  destruct Hbrty as [wfbrs Hbrs].
  assert (epctx : rename_context f (case_predicate_context ci.(ci_ind) mdecl idecl p)
                = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
    by exact (rename_case_predicate_context (Σ := Σ) isdecl wfp).
  econstructor.
  - now eapply rename_wf_branches.
  - eapply Forall2_All2 in wfbrs.
    eapply All2i_All2_mix_left in Hbrs; tea.
    eapply All2i_nth_hyp in Hbrs.
    eapply All2i_map_right, (All2i_impl Hbrs) => i cdecl br.
    set (brctxty := case_branch_type _ _ _ _ _ _ _ _).
    intros (Hnth & wfbr & eqbctx & IHbctx & (Hbod & IHbod) & Hbty & IHbty).
    rewrite -(rename_closed_constructor_body mdecl cdecl f).
    { eapply (declared_constructor_closed (c := (ci.(ci_ind), i))); tea.
      split; tea. }
    split; auto.
    { simpl. rewrite -rename_cstr_branch_context //.
      1: eapply (declared_inductive_closed_params isdecl).
      rewrite rename_closedn_ctx //.
      eapply closed_cstr_branch_context. split; tea. }
    cbn -[case_branch_type case_predicate_context it_mkLambda_or_LetIn].
    rewrite case_branch_type_fst.
    rewrite -rename_case_branch_context_gen //.
    2-3: len.
    1: exact (declared_inductive_closed_params isdecl).
    1: rewrite (wf_branch_length wfbr) //.
    1: rewrite (wf_predicate_length_pars wfp).
    1: now rewrite (declared_minductive_ind_npars isdecl).
    set (brctx' := rename_context f _).
    assert (wfbrctx : wf_local Σ (Δ ,,, brctx')) by exact (wfl_ren IHbctx hf).
    split => //.
    rewrite (rename_case_branch_type (Σ := Σ) f ci mdecl idecl p br i cdecl
               isdecl wfp wfbr).
    split.
    { eapply IHbod. split; [exact wfbrctx|].
      eapply urenaming_ext.
      { now rewrite length_app -shiftnP_add. }
      { reflexivity. }
      rewrite /brctx' case_branch_type_fst.
      relativize #|bcontext br|; [eapply urenaming_context, hf|].
      rewrite case_branch_context_length //. }
    { eapply IHbty. split; [exact wfbrctx|].
      eapply urenaming_ext.
      { now rewrite length_app -shiftnP_add. }
      { reflexivity. }
      rewrite /brctx' case_branch_type_fst.
      relativize #|bcontext br|; [eapply urenaming_context, hf|].
      rewrite case_branch_context_length //. }
  Unshelve. all: exact wfΣ.
Qed.

(** Stripping the conjoined relation off the two records, so that
    [case_open_facts] (which is stated for a bare [typing]) applies.  This is
    the one shape of use the [*_conj_impl] family was designed for: the target
    relation is uniform in the context. *)
Lemma csc_strip {Γ ci p ps mdecl idecl indices predctx} :
  case_side_conditions
    (fun _ Δ' => All_local_env (lift_typing1 ren_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl indices predctx ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl indices predctx.
Proof.
  intro H. refine (csc_conj_impl Σ _ H (fun u h => h) _ (fun _ _ _ ht _ => ht)).
  intros Δ' h. exact (wfl_conj_impl Σ _ h (fun _ _ _ ht _ => ht)).
Qed.

Lemma cbt_strip {Γ ci p ps mdecl idecl ptm brs} :
  case_branch_typing
    (fun _ Δ' => All_local_env (lift_typing1 ren_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl ptm brs ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl ptm brs.
Proof.
  intro H. refine (cbt_conj_impl Σ _ H _ (fun _ _ _ ht _ => ht)).
  intros Δ' h. exact (wfl_conj_impl Σ _ h (fun _ _ _ ht _ => ht)).
Qed.

(** [case_open_facts] of [PCUICOnFreeVarsSpec], instantiated at the real
    [typing]; the four generic premises are discharged exactly as
    [cumulSpec0_is_open] discharges them. *)
Lemma case_open_facts_typing {Γ ci p ps mdecl idecl indices brs} :
  is_closed_context Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn)) brs ->
  forallb (on_free_vars (shiftnP #|Γ| xpred0)) p.(pparams) ->
  [× test_context_k (fun k => on_free_vars (closedP k xpredT))
       #|p.(pparams)| p.(pcontext),
     on_free_vars (shiftnP #|p.(pcontext)| (shiftnP #|Γ| xpred0)) p.(preturn),
     All (fun br => test_context_k (fun k => on_free_vars (closedP k xpredT))
                      #|p.(pparams)| br.(bcontext) &&
                    on_free_vars (shiftnP #|br.(bcontext)| (shiftnP #|Γ| xpred0))
                      br.(bbody)) brs &
     is_open_term Γ (it_mkLambda_or_LetIn
                       (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn))].
Proof.
  unshelve eapply (case_open_facts typing Σ _ _ _ _).
  - intros Δ' v B _ hv. exact (subject_is_open_term hv, type_is_open_term hv).
  - intros Δ' hΔ. exact (wf_local_closed_context hΔ).
  - intros ind mdecl' idecl' hd.
    rewrite (declared_minductive_ind_npars (proj1 hd)).
    eapply closed_ind_predicate_context; tea.
    eapply (declared_minductive_closed (Σ := Σ)). exact (proj1 hd).
  - intros ind i mdecl' idecl' cdecl' hd.
    exact (closed_cstr_branch_context_npars hd).
Qed.

(** The [cumul_branches] premise of [cumul_Case].  It cannot go through
    [All3_map_all]: the third list of the [All3] holds the *types* of the
    branch bodies, which live in the branch contexts, so each is renamed by a
    different [shiftn #|bcontext br| f].  Hence the explicit [map2]. *)
Lemma cumul_branches_rename {Γ p brs brs' typs P Δ f} :
  All (fun br =>
        ((All_local_env (lift_typing1 ren_conj) (Γ ,,, inst_case_branch_context p br))
         × on_free_vars_ctx (closedP #|p.(pparams)| xpredT) br.(bcontext))%type) brs ->
  All3 (fun br br' ty =>
        (eq_context_upto_names br.(bcontext) br'.(bcontext)
         × ((cumulSpec0 typing Σ (Γ ,,, inst_case_branch_context p br) Conv
               br.(bbody) br'.(bbody) ty)
            × rename_cumul_pred (Γ ,,, inst_case_branch_context p br) Conv
                br.(bbody) br'.(bbody) ty))%type)
       brs brs' typs ->
  renaming (shiftnP #|Γ| P) Σ Γ Δ f ->
  cumul_branches (fun Γ' t u A => cumulSpec0 typing Σ Γ' Conv t u A) Δ
    (rename_predicate f p) (map (rename_branch f) brs) (map (rename_branch f) brs')
    (map2 (fun br ty => rename (shiftn #|br.(bcontext)| f) ty) brs typs).
Proof.
  intros hall h hf.
  unfold cumul_branches, cumul_branch.
  induction h as [|br br' ty l l' l'' r rs ih] in hall |- *; [constructor|].
  depelim hall. destruct p0 as [wfbr' hbrof].
  destruct r as [eqb [hbod ihbod]].
  cbn. constructor; [|now apply ih].
  assert (hlenb : #|br.(bcontext)| = #|br'.(bcontext)|) by exact (All2_length eqb).
  assert (hclb : is_closed_context (Γ ,,, inst_case_branch_context p br))
    by exact (wf_local_closed_context (Σ := Σ)
                (wfl_conj_impl Σ _ wfbr' (fun _ _ _ ht _ => ht))).
  assert (hrenb : renaming (shiftnP #|Γ ,,, inst_case_branch_context p br| P) Σ
                    (Γ ,,, inst_case_branch_context p br)
                    (Δ ,,, rename_context f (inst_case_branch_context p br))
                    (shiftn #|inst_case_branch_context p br| f)).
  { split; [exact (wfl_ren wfbr' hf)|].
    eapply urenaming_ext.
    { now rewrite length_app -shiftnP_add. }
    { reflexivity. }
    apply urenaming_context. apply hf. }
  specialize (ihbod _ _ _ hrenb hclb).
  rewrite inst_case_branch_context_length in ihbod.
  split; [exact eqb|].
  rewrite (inst_case_branch_context_rename f p br hbrof).
  cbn. rewrite -hlenb. exact ihbod.
Qed.

(** ** The [cumul_iota_irrel] case, split off as its own lemma

    This is the [cumul_iota_irrel] case of the induction below, with the two
    motives already plugged in.  It is kept out of line only because it is
    long: the case has to push a renaming through the [tCase] bookkeeping, as
    [cumul_iota_rel] does, *and* through the projection list the rule's reduct
    is applied to.

    It follows [cumul_iota_rel] step by step.  The [tCase] side conditions go
    through [csc_rename] and [cbt_rename], the openness facts the syntactic
    lemmas ask for come from [case_open_facts_typing], and the reduct is
    handled by [Conversion/PCUICRenameConv]'s [rename_make_projections_ctx],
    which commutes [rename] with the generated projections, followed by
    [rename_iota_red] for the [iota_red 0] around them.  The one extra step
    over [cumul_iota_rel] is the last premise, a conversion stated in the
    branch context [cbty.1]: its induction hypothesis is applied at the
    renaming of that context, which [wfl_ren] and [urenaming_context] supply,
    exactly as the predicate context is handled in the other [tCase] rules. *)
Lemma cumul_iota_irrel_rename :
  forall Γ pb ci mdecl idecl cdecl indices c p ps brs br s,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
    Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    rename_typing_pred Γ c
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    is_irrelevant (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T) Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    rename_typing_pred (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun _ Δ' => All_local_env (lift_typing1 ren_conj) Δ')
      (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ' => All_local_env (lift_typing1 ren_conj) Δ')
      (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    @cumulSpec0 cf typing Σ (Γ ,,, cbty.1) Conv
      (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
    rename_cumul_pred (Γ ,,, cbty.1) Conv
      (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(puinst)
                        p.(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1
                        cbty.1) in
    rename_cumul_pred Γ pb (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
      (mkApps ptm (indices ++ [c])).
Proof.
  intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm isdecl helim
    ht iht hirr hret ihret Hside Hbrty hnthc hnthbr cbty hconv ihconv ci_br
    get_proj P Δ f hf hΓ.
  pose proof Hside as Hside0.
  destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  (* openness of the parameters and indices, read off the type of the scrutinee *)
  assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
  { pose proof (type_is_open_term ht) as h.
    move: h. rewrite on_free_vars_mkApps /=. trivial. }
  rewrite forallb_app in hpi. move/andP: hpi => [] hpars hindices.
  destruct (case_open_facts_typing hΓ isdecl hret (csc_strip Hside) (cbt_strip Hbrty) hpars)
    as [hpctx hpreturn hbrsf hptm].
  pose proof (nth_error_all hnthbr hbrsf) as hbr.
  move/andP: hbr => [] hbctx hbbody.
  assert (hclbctx : closedn_ctx #|p.(pparams)| br.(bcontext)).
  { rewrite closedn_ctx_on_free_vars.
    now rewrite test_context_k_closed_on_free_vars_ctx in hbctx. }
  (* the data of the 0-th branch *)
  pose proof Hbrty as Hbrty0.
  destruct Hbrty0 as [wf_brs brs_ty].
  apply Forall2_All2 in wf_brs.
  eapply All2i_All2_mix_left in brs_ty; tea.
  pose proof (All2i_nth_error brs_ty hnthc hnthbr) as [hwfbr [halpha [hwfbrctx _]]].
  cbn [Nat.add] in hwfbrctx.
  assert (hcbtylen : #|cbty.1| = #|br.(bcontext)|).
  { rewrite /cbty case_branch_type_fst. exact (case_branch_context_length hwfbr). }
  assert (hcbctxlen : #|cstr_branch_context ci.(ci_ind) mdecl cdecl| = #|cbty.1|).
  { rewrite hcbtylen. symmetry. exact (All2_length halpha). }
  assert (ecdecl : rename_constructor_body mdecl f cdecl = cdecl).
  { apply rename_closed_constructor_body.
    eapply (declared_constructor_closed (c := (ci.(ci_ind), 0))); tea.
    split; tea. }
  assert (epctx : rename_context f predctx
                = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
    by exact (rename_case_predicate_context (Σ := Σ) isdecl wfp).
  set (ptm' := it_mkLambda_or_LetIn
                 (case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
                 (rename_predicate f p).(preturn)).
  assert (eptm : rename f ptm = ptm').
  { rewrite /ptm /ptm' rename_it_mkLambda_or_LetIn epctx.
    rewrite /predctx case_predicate_context_length //. }
  set (cbty' := case_branch_type ci.(ci_ind) mdecl idecl (rename_predicate f p)
                  (rename_branch f br) ptm' 0 cdecl).
  assert (ecbty : cbty' = map_pair (rename_context f) (rename (shiftn #|br.(bcontext)| f)) cbty).
  { rewrite /cbty' -{1}ecdecl.
    exact (rename_case_branch_type (Σ := Σ) (wfΣ := wfΣ) f ci mdecl idecl p br 0 cdecl
             isdecl wfp hwfbr). }
  (* the three components of the goal, each pushed through the renaming *)
  assert (egoal1 : rename f (tCase ci p c brs)
                 = tCase ci (rename_predicate f p) (rename f c) (map (rename_branch f) brs))
    by reflexivity.
  assert (egoal3 : rename f (mkApps ptm (indices ++ [c]))
                 = mkApps ptm' (map (rename f) indices ++ [rename f c])).
  { rewrite rename_mkApps map_app /= eptm //. }
  assert (hskip : #|skipn 0 (get_proj c)| = context_assumptions br.(bcontext)).
  { rewrite skipn_0 /get_proj.
    exact (make_projections_case_branch_length ci.(ci_ind) mdecl idecl cdecl p br ptm
             ci_br c halpha). }
  assert (egoal2 : rename f (iota_red 0 p (get_proj c) br)
                 = iota_red 0 (rename_predicate f p)
                     (List.rev (make_projections ci_br (rename f c)
                        (rename_predicate f p).(pparams) (rename_predicate f p).(puinst)
                        (rename_predicate f p).(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty'.1 cbty'.1))
                     (rename_branch f br)).
  { rewrite (rename_iota_red f p 0 (get_proj c) br hskip hclbctx).
    f_equal.
    rewrite /get_proj map_rev.
    rewrite (rename_make_projections_ctx f ci_br c p.(pparams) p.(puinst) p.(pcontext)
               (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1 hcbctxlen).
    rewrite ecbty //. }
  (* the two renamings the induction hypotheses are applied at *)
  assert (hrenpctx : renaming (shiftnP #|Γ ,,, predctx| P) Σ (Γ ,,, predctx)
                       (Δ ,,, rename_context f predctx) (shiftn #|predctx| f)).
  { split; [exact (wfl_ren wfpctx hf)|].
    eapply urenaming_ext.
    { now rewrite length_app -shiftnP_add. }
    { reflexivity. }
    apply urenaming_context. apply hf. }
  assert (hrencbty : renaming (shiftnP #|Γ ,,, cbty.1| P) Σ (Γ ,,, cbty.1)
                       (Δ ,,, rename_context f cbty.1) (shiftn #|cbty.1| f)).
  { split; [exact (wfl_ren hwfbrctx hf)|].
    eapply urenaming_ext.
    { now rewrite length_app -shiftnP_add. }
    { reflexivity. }
    apply urenaming_context. apply hf. }
  assert (hclcbty : is_closed_context (Γ ,,, cbty.1)).
  { pose proof (wfl_conj_impl Σ _ hwfbrctx (fun _ _ _ ht _ => ht)) as hwf.
    exact (wf_local_closed_context hwf). }
  assert (elift : rename (shiftn #|cbty.1| f)
                    (lift0 #|cbty.1| (mkApps ptm (indices ++ [c])))
                = lift0 #|cbty.1| (mkApps ptm' (map (rename f) indices ++ [rename f c]))).
  { rewrite -egoal3.
    replace (shiftn #|cbty.1| f) with (shiftn (#|cbty.1| + 0) f)
      by now rewrite Nat.add_0_r.
    rewrite rename_shiftnk. now rewrite (rename_ext _ _ (shiftn0 f)). }
  rewrite egoal1 egoal2 egoal3.
  eapply cumul_iota_irrel.
  + exact isdecl.
  + exact helim.
  + specialize (iht _ _ _ hf). rewrite rename_mkApps map_app in iht. exact iht.
  + pose proof (is_irrelevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hirr
                  (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)) as hirr'.
    rewrite rename_mkApps map_app in hirr'. exact hirr'.
  + rewrite -epctx.
    cbn. relativize (shiftn #|p.(pcontext)| f).
    1: exact (ihret _ _ _ hrenpctx).
    rewrite /predctx case_predicate_context_length //.
  + exact (csc_rename isdecl Hside hf).
  + exact (cbt_rename isdecl wfp Hbrty hf).
  + exact hnthc.
  + rewrite nth_error_map hnthbr //.
  + rewrite -/ptm' -/cbty' ecbty. cbn [map_pair fst snd].
    rewrite -hcbtylen.
    replace #|rename_context f cbty.1| with #|cbty.1| by (now len).
    rewrite -elift.
    exact (ihconv _ _ _ hrencbty hclcbty).
  Unshelve. all: exact wfΣ.
Qed.

Lemma typing_cumulSpec0_rename :
  (forall Γ t A, Σ ;;; Γ |- t : A -> rename_typing_pred Γ t A)
  × (forall Γ pb t u A, @cumulSpec0 cf typing Σ Γ pb t u A -> rename_cumul_pred Γ pb t u A).
Proof.
  apply (typing_cumulSpec0_ind Σ rename_typing_pred rename_cumul_pred).

  (* ---------------------------------------------------------------- *)
  (* T1. type_Rel *)
  - intros Γ n decl wfΓ isdecl P Δ f [hΔ hf].
    eapply hf in isdecl as h.
    2:{ rewrite /shiftnP. eapply nth_error_Some_length in isdecl. now nat_compare_specs. }
    destruct h as [decl' [isdecl' [? [h1 h2]]]].
    rewrite lift0_rename rename_compose h1 -lift0_rename.
    econstructor; eassumption.

  (* T2. type_Sort *)
  - intros Γ s wfΓ hs P Δ f [hΔ hf].
    cbn. constructor; assumption.

  (* T3. type_Prod *)
  - intros Γ na A B s1 s2 X hB ihB P Δ f hf.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f A) s1))
      by exact (lt_rename (j := j_vass_s na A s1) X hf).
    cbn. econstructor; tea.
    eapply ihB.
    eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
    eapply renaming_vass. 2: eassumption.
    constructor.
    + apply hf.
    + eapply lift_sorting_forget_univ, HA.

  (* T4. type_Lambda *)
  - intros Γ na A t B X ht iht P Δ f hf.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass na (rename f A)))
      by exact (lt_rename (j := j_vass na A) X hf).
    cbn. econstructor; tea.
    eapply iht.
    eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
    eapply renaming_vass. 2: eassumption.
    constructor; [apply hf|assumption].

  (* T5. type_LetIn *)
  - intros Γ na b B t A X ht iht P Δ f hf.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vdef na (rename f b) (rename f B)))
      by exact (lt_rename (j := j_vdef na b B) X hf).
    cbn. econstructor; tea.
    eapply iht.
    eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
    eapply renaming_vdef. 2: eassumption.
    constructor; [apply hf|assumption].

  (* T6. type_App *)
  - intros Γ t na A B s u hty ihty ht iht hu ihu P Δ f hf.
    cbn. eapply meta_conv.
    + eapply type_App.
      * eapply ihty; eassumption.
      * eapply iht; eassumption.
      * eapply ihu; eassumption.
    + now rewrite rename_subst10.

  (* T7. type_Const *)
  - intros Γ cst u decl wfΓ isdecl hcons P Δ f [hΔ hf].
    cbn. eapply meta_conv.
    + constructor; eassumption.
    + rewrite rename_subst_instance. f_equal.
      rewrite rename_closed. 2: reflexivity.
      eapply declared_constant_closed_type; eassumption.

  (* T8. type_Ind *)
  - intros Γ ind u mdecl idecl wfΓ isdecl hcons P Δ f [hΔ hf].
    cbn. eapply meta_conv.
    + econstructor; eassumption.
    + rewrite rename_subst_instance. f_equal.
      rewrite rename_closed. 2: reflexivity.
      eapply declared_inductive_closed_type; eassumption.

  (* T9. type_Construct *)
  - intros Γ ind i u mdecl idecl cdecl wfΓ isdecl hcons P Δ f [hΔ hf].
    cbn. eapply meta_conv.
    + econstructor; eassumption.
    + rewrite rename_closed. 2: reflexivity.
      eapply declared_constructor_closed_type; eassumption.

  (* T10. type_Case *)
  - intros Γ ci p c brs indices ps mdecl idecl predctx ptm isdecl Hpret IHpret Hc IHc
      Hside Hbrty P Δ f hf.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    assert (epctx : rename_context f (case_predicate_context ci.(ci_ind) mdecl idecl p)
                  = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
      by exact (rename_case_predicate_context (Σ := Σ) isdecl wfp).
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (wfpctx' : wf_local Σ (Δ ,,, rename_context f predctx))
      by exact (wfl_ren wfpctx hf).
    assert (hrenpctx : renaming (shiftnP #|Γ ,,, predctx| P) Σ (Γ ,,, predctx)
                         (Δ ,,, rename_context f predctx) (shiftn #|predctx| f)).
    { split; [exact wfpctx'|].
      eapply urenaming_ext.
      { now rewrite length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    simpl.
    rewrite rename_mkApps.
    rewrite map_app. simpl.
    rewrite rename_it_mkLambda_or_LetIn.
    relativize #|predctx|.
    2: rewrite /predctx case_predicate_context_length //.
    erewrite rename_predicate_preturn.
    rewrite epctx.
    eapply type_Case.
    + exact isdecl.
    + rewrite -epctx.
      cbn. relativize (shiftn #|p.(pcontext)| f).
      1: exact (IHpret _ _ _ hrenpctx).
      rewrite /predctx case_predicate_context_length //.
    + specialize (IHc _ _ _ hf). rewrite rename_mkApps map_app in IHc. exact IHc.
    + exact (csc_rename isdecl Hside hf).
    + exact (cbt_rename isdecl wfp Hbrty hf).

  (* T11. type_Proj *)
  - intros Γ pr c u mdecl idecl cdecl pdecl args sp isdecl hc ihc e hs ihs
      P Δ f hf.
    (* the conclusion type commutes with the renaming; the rule's sort premise
       is transported by the same equation *)
    assert (e0 : rename f (subst0 (c :: List.rev args) (proj_type pdecl)@[u])
               = subst0 (rename f c :: List.rev (map (rename f) args))
                   (proj_type pdecl)@[u]).
    { rewrite rename_subst0. cbn. rewrite map_rev. f_equal.
      rewrite rename_subst_instance. f_equal.
      rewrite rename_closedn. 2: reflexivity.
      eapply declared_projection_closed_type in isdecl.
      rewrite List.length_rev. rewrite e. assumption. }
    cbn. eapply meta_conv.
    + econstructor.
      * eassumption.
      * eapply meta_conv.
        -- eapply ihc; tea.
        -- rewrite rename_mkApps. reflexivity.
      * rewrite length_map. assumption.
      * specialize (ihs _ _ _ hf). cbn in ihs. rewrite e0 in ihs. exact ihs.
    + exact (eq_sym e0).

  (* T12. type_Fix *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix P Δ f hf.
    cbn. eapply meta_conv.
    + eapply type_Fix.
      * apply hf.
      * destruct hf as [hΔ hf]; eapply fix_guard_rename; eauto.
      * rewrite nth_error_map hdecl //.
      * exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hmfixt
                 (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)).
      * apply All_map. eapply All_impl; [exact hmfixb|].
        intros x Hx. unfold on_def_body in *.
        rewrite fix_context_length length_map /=.
        relativize (lift0 _ _).
        1: refine (lt_rename Hx _).
        2:{ len. rewrite -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
            f_equal. apply (rename_ext _ _ (shiftn0 f)). }
        rewrite rename_fix_context.
        split; [exact (wfl_ren wffixctx hf)|].
        rewrite -(fix_context_length mfix).
        eapply urenaming_ext.
        { now rewrite length_app -shiftnP_add. }
        { reflexivity. }
        apply urenaming_context. apply hf.
      * now eapply rename_wf_fixpoint.
    + reflexivity.

  (* T13. type_CoFix *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wfcofix P Δ f hf.
    cbn. eapply meta_conv.
    + eapply type_CoFix.
      * apply hf.
      * destruct hf as [hΔ hf]; eapply cofix_guard_rename; eauto.
      * rewrite nth_error_map hdecl //.
      * exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hmfixt
                 (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)).
      * apply All_map. eapply All_impl; [exact hmfixb|].
        intros x Hx. unfold on_def_body in *.
        rewrite fix_context_length length_map /=.
        relativize (lift0 _ _).
        1: refine (lt_rename Hx _).
        2:{ len. rewrite -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
            f_equal. apply (rename_ext _ _ (shiftn0 f)). }
        rewrite rename_fix_context.
        split; [exact (wfl_ren wffixctx hf)|].
        rewrite -(fix_context_length mfix).
        eapply urenaming_ext.
        { now rewrite length_app -shiftnP_add. }
        { reflexivity. }
        apply urenaming_context. apply hf.
      * now eapply rename_wf_cofixpoint.
    + reflexivity.

  (* T14. type_Cumul *)
  - intros Γ t A B s ht iht hB ihB cum icum P Δ f hf.
    eapply type_Cumul.
    + eapply iht; tea.
    + exact (ihB _ _ _ hf).
    + exact (icum _ _ _ hf (wf_local_closed_context (typing_wf_local ht))).

  (* ---------------------------------------------------------------- *)
  (* C1. cumul_Trans *)
  - intros Γ pb t u v A hclΓ c1 ic1 c2 ic2 P Δ f hf hΓ.
    eapply cumul_Trans.
    + exact (wf_local_closed_context (Σ := Σ) (fst hf)).
    + exact (ic1 _ _ _ hf hΓ).
    + exact (ic2 _ _ _ hf hΓ).

  (* C2. cumul_Sym *)
  - intros Γ pb t u A c ic P Δ f hf hΓ.
    eapply cumul_Sym. exact (ic _ _ _ hf hΓ).

  (* C3. cumul_Refl *)
  - intros Γ pb t A ht iht P Δ f hf hΓ.
    eapply cumul_Refl. exact (iht _ _ _ hf).

  (* C4. cumul_Cumul *)
  - intros Γ pb t u A B s c1 ic1 hB ihB c2 ic2 P Δ f hf hΓ.
    eapply cumul_Cumul.
    + exact (ic1 _ _ _ hf hΓ).
    + exact (ihB _ _ _ hf).
    + exact (ic2 _ _ _ hf hΓ).

  (* C5. cumul_Ind.  Bare rule: the conclusion type is the declaration's
     [ind_type] at [u], which is closed, so renaming leaves it alone.  The
     same move as [cumul_Const] just below. *)
  - intros Γ pb i u u' mdecl idecl wfΓ hdecl cu cu' hcmp P Δ f hf hΓ.
    assert (e : rename f (ind_type idecl)@[u] = (ind_type idecl)@[u]).
    { rewrite rename_subst_instance. f_equal. apply rename_closed.
      eapply declared_inductive_closed_type; eassumption. }
    cbn. rewrite e. eapply cumul_Ind; tea. apply hf.

  (* C6. cumul_Construct.  Same, with [type_of_constructor] closed. *)
  - intros Γ pb i k u u' mdecl idecl cdecl wfΓ hdecl cu cu' hcmp P Δ f hf hΓ.
    assert (e : rename f (type_of_constructor mdecl cdecl (i, k) u)
                = type_of_constructor mdecl cdecl (i, k) u).
    { apply rename_closed.
      eapply declared_constructor_closed_type; eassumption. }
    cbn. rewrite e. eapply cumul_Construct; tea. apply hf.

  (* C7. cumul_Sort *)
  - intros Γ pb s s' wfΓ hs hs' hcmp P Δ f hf hΓ.
    cbn. eapply cumul_Sort; tea. apply hf.

  (* C8. cumul_Const *)
  - intros Γ pb c decl u u' wfΓ hdecl cu cu' hcmp P Δ f hf hΓ.
    assert (e : rename f (cst_type decl)@[u] = (cst_type decl)@[u]).
    { rewrite rename_subst_instance. f_equal. apply rename_closed.
      eapply declared_constant_closed_type; eassumption. }
    cbn. rewrite e. eapply cumul_Const; tea. apply hf.

  (* C9. cumul_App *)
  - intros Γ pb t t' u u' na A B s hprod ihprod c1 ic1 c2 ic2 P Δ f hf hΓ.
    cbn. rewrite rename_subst10. eapply cumul_App.
    + exact (ihprod _ _ _ hf).
    + exact (ic1 _ _ _ hf hΓ).
    + exact (ic2 _ _ _ hf hΓ).

  (* C10. cumul_Lambda *)
  - intros Γ pb na na' ty ty' codom s s2 t t' eqna X c1 ic1 hcod ihcod c2 ic2
           P Δ f hf hΓ.
    destruct (cumulSpec0_is_open hΓ c1) as [hty [hty' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na ty))
      by now apply on_free_vars_ctx_snoc_ass.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f ty) s))
      by exact (lt_rename (j := j_vass_s na ty s) X hf).
    cbn. eapply cumul_Lambda; tea.
    + exact (ic1 _ _ _ hf hΓ).
    + eapply ihcod.
      eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
      eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|eapply lift_sorting_forget_univ, HA].
    + eapply ic2; [|exact hΓ'].
      eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
      eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|eapply lift_sorting_forget_univ, HA].

  (* C11. cumul_Prod *)
  - intros Γ pb na na' a a' b b' s1 s2 eqna X c1 ic1 c2 ic2 P Δ f hf hΓ.
    destruct (cumulSpec0_is_open hΓ c1) as [ha [ha' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na a))
      by now apply on_free_vars_ctx_snoc_ass.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f a) s1))
      by exact (lt_rename (j := j_vass_s na a s1) X hf).
    cbn. eapply cumul_Prod; tea.
    + exact (ic1 _ _ _ hf hΓ).
    + eapply ic2; [|exact hΓ'].
      eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
      eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|eapply lift_sorting_forget_univ, HA].

  (* C12. cumul_LetIn *)
  - intros Γ pb na na' t t' ty ty' codom s s2 u u' eqna X c1 ic1 c2 ic2
           hcod ihcod c3 ic3 P Δ f hf hΓ.
    destruct (cumulSpec0_is_open hΓ c1) as [ht [ht' hty]].
    assert (hΓ' : is_closed_context (Γ ,, vdef na t ty))
      by now apply on_free_vars_ctx_snoc_def.
    assert (HA : lift_typing0 (typing Σ Δ)
                   (Judge (Some (rename f t)) (rename f ty) (Some s) (Some na.(binder_relevance))))
      by exact (lt_rename (j := Judge (Some t) ty (Some s) (Some na.(binder_relevance))) X hf).
    cbn. eapply cumul_LetIn; tea.
    + exact (ic1 _ _ _ hf hΓ).
    + exact (ic2 _ _ _ hf hΓ).
    + eapply ihcod.
      eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
      eapply renaming_vdef. 2: exact hf.
      constructor; [apply hf|eapply lift_sorting_forget_univ, HA].
    + eapply ic3; [|exact hΓ'].
      eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
      eapply renaming_vdef. 2: exact hf.
      constructor; [apply hf|eapply lift_sorting_forget_univ, HA].

  (* C13. cumul_Case *)
  - intros Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm' isdecl
      hret ihret Hside Hbrty hret' ihret' Hside' Hbrty'
      hp hcc ihcc hbrs P Δ f hf hΓ.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    pose proof Hside' as Hside0'.
    destruct Hside0'
      as [eq_npars' wfp' cup' wfpctx' conv_pctx' isallowed' Her' ind_inst' iscof'].
    pose proof Hbrty as Hbrty0.
    destruct Hbrty0 as [wfbrs Hbrs].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    unfold ptm' in *. unfold predctx' in *. clear ptm' predctx'.
    assert (epctx : rename_context f (case_predicate_context ci.(ci_ind) mdecl idecl p)
                  = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
      by exact (rename_case_predicate_context (Σ := Σ) isdecl wfp).
    assert (hpeq : case_predicate_context ci.(ci_ind) mdecl idecl p
                 = inst_case_predicate_context p)
      by exact (case_predicate_context_eq conv_pctx).
    (* openness of the pieces of the [tCase] node *)
    destruct (cumulSpec0_is_open hΓ hcc) as [hcopen [hc'open hind]].
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
    { move: hind. rewrite on_free_vars_mkApps /=. trivial. }
    rewrite forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    destruct (case_open_facts_typing hΓ isdecl hret (csc_strip Hside) (cbt_strip Hbrty) hpars)
      as [hpctx hpreturn hbrsf hptm].
    assert (hpctxof : on_free_vars_ctx (closedP #|p.(pparams)| xpredT) p.(pcontext)).
    { now rewrite test_context_k_closed_on_free_vars_ctx in hpctx. }
    (* the per-branch facts, transported from the [case_branch_typing] record *)
    assert (Allbr : All (fun br =>
              ((All_local_env (lift_typing1
                  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × rename_typing_pred Γ' t T)%type))
                  (Γ ,,, inst_case_branch_context p br))
               × on_free_vars_ctx (closedP #|p.(pparams)| xpredT) br.(bcontext))%type) brs).
    { eapply All_prod.
      - eapply All2i_All_right; [exact Hbrs|].
        intros i cdecl br (eqbctx & wfbrctx & _ & _).
        rewrite -(case_branch_context_eq (p := p) eqbctx).
        exact wfbrctx.
      - eapply All_impl; [exact hbrsf|].
        intros br h. move/andP: h => [] h1 _.
        now rewrite test_context_k_closed_on_free_vars_ctx in h1. }
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (hrenpctx : renaming (shiftnP #|Γ ,,, predctx| P) Σ (Γ ,,, predctx)
                         (Δ ,,, rename_context f predctx) (shiftn #|predctx| f)).
    { split; [exact (wfl_ren wfpctx hf)|].
      eapply urenaming_ext.
      { now rewrite length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    (* the same three facts at the MIRROR predicate [p'] *)
    assert (epctx' : rename_context f (case_predicate_context ci.(ci_ind) mdecl idecl p')
                   = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p'))
      by exact (rename_case_predicate_context (Σ := Σ) isdecl wfp').
    set (predctx2 := case_predicate_context ci.(ci_ind) mdecl idecl p') in *.
    assert (hrenpctx' : renaming (shiftnP #|Γ ,,, predctx2| P) Σ (Γ ,,, predctx2)
                          (Δ ,,, rename_context f predctx2) (shiftn #|predctx2| f)).
    { split; [exact (wfl_ren wfpctx' hf)|].
      eapply urenaming_ext.
      { now rewrite length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    simpl.
    rewrite rename_mkApps.
    rewrite map_app. simpl.
    rewrite rename_it_mkLambda_or_LetIn.
    relativize #|predctx|.
    2: rewrite /predctx case_predicate_context_length //.
    erewrite rename_predicate_preturn.
    rewrite epctx.
    eapply cumul_Case.
    + exact isdecl.
    + rewrite -epctx.
      cbn. relativize (shiftn #|p.(pcontext)| f).
      1: exact (ihret _ _ _ hrenpctx).
      rewrite /predctx case_predicate_context_length //.
    + exact (csc_rename isdecl Hside hf).
    + exact (cbt_rename isdecl wfp Hbrty hf).
    + (* the [p'] mirror of the return type judgement *)
      rewrite -epctx'.
      cbn. relativize (shiftn #|p'.(pcontext)| f).
      1: exact (ihret' _ _ _ hrenpctx').
      rewrite /predctx2 case_predicate_context_length //.
    + exact (csc_rename isdecl Hside' hf).
    + exact (cbt_rename isdecl wfp' Hbrty' hf).
    + (* cumul_predicate *)
      destruct hp as [hpars3 [huniv [hpctxeq [hpret ihpret]]]].
      assert (hlenp : #|p.(pcontext)| = #|p'.(pcontext)|) by exact (All2_length hpctxeq).
      refine (_, (huniv, (hpctxeq, _))).
      * exact (all3_cumul_conj_map Σ _ (Δ := Δ) (Q := fun Δ' => cumulSpec0 typing Σ Δ' Conv)
                 hpars3 (fun t u A _ hc => hc _ _ _ hf hΓ)).
      * assert (wficp : All_local_env (lift_typing1
                  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × rename_typing_pred Γ' t T)%type))
                  (Γ ,,, inst_case_predicate_context p))
          by (rewrite -hpeq; exact wfpctx).
        assert (hcl2 : is_closed_context (Γ ,,, inst_case_predicate_context p))
          by exact (wf_local_closed_context (Σ := Σ)
                      (wfl_conj_impl Σ _ wficp (fun _ _ _ ht _ => ht))).
        assert (hren2 : renaming (shiftnP #|Γ ,,, inst_case_predicate_context p| P) Σ
                          (Γ ,,, inst_case_predicate_context p)
                          (Δ ,,, rename_context f (inst_case_predicate_context p))
                          (shiftn #|inst_case_predicate_context p| f)).
        { split; [exact (wfl_ren wficp hf)|].
          eapply urenaming_ext.
          { now rewrite length_app -shiftnP_add. }
          { reflexivity. }
          apply urenaming_context. apply hf. }
        specialize (ihpret _ _ _ hren2 hcl2).
        rewrite inst_case_predicate_context_length in ihpret.
        rewrite (inst_case_predicate_context_rename f p hpctxof).
        cbn. rewrite -hlenp. exact ihpret.
    + specialize (ihcc _ _ _ hf hΓ). rewrite rename_mkApps map_app in ihcc. exact ihcc.
    + (* cumul_branches *)
      exact (cumul_branches_rename Allbr hbrs hf).

  (* C14. cumul_Proj *)
  - intros Γ pb pr c c' u mdecl idecl cdecl pdecl args sp isdecl hlen hps ihps
      cc icc P Δ f hf hΓ.
    cbn.
    assert (e : rename f (subst0 (c :: List.rev args) (proj_type pdecl)@[u])
              = subst0 (rename f c :: List.rev (map (rename f) args)) (proj_type pdecl)@[u]).
    { rewrite rename_subst0. cbn. rewrite map_rev. f_equal.
      rewrite rename_subst_instance. f_equal.
      rewrite rename_closedn. 2: reflexivity.
      eapply declared_projection_closed_type in isdecl.
      rewrite List.length_rev. rewrite hlen. assumption. }
    rewrite e. eapply cumul_Proj; tea.
    + rewrite length_map. assumption.
    + (* the conclusion type's sort, transported by the typing induction
         hypothesis the same way the conclusion type itself is *)
      specialize (ihps _ _ _ hf). rewrite e in ihps. exact ihps.
    + specialize (icc _ _ _ hf hΓ). now rewrite rename_mkApps in icc.

  (* C15. cumul_Fix *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
      wf1 wf2 hmf P Δ f hf hΓ.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hmf)).
    assert (hdtype : All (fun d => on_free_vars (shiftnP #|Γ| xpred0) d.(dtype)) mfix).
    { eapply All_impl; [exact hty1|]. intros d hd.
      destruct hd as [_ (s & hs & _)]. exact (subject_is_open_term hs.1). }
    assert (hfc : is_closed_context (Γ ,,, fix_context mfix))
      by exact (fix_context_closed _ _ _ down_closedP_xpred0 hΓ hdtype).
    assert (hren : renaming (shiftnP #|Γ ,,, fix_context mfix| P) Σ (Γ ,,, fix_context mfix)
                     (Δ ,,, rename_context f (fix_context mfix)) (shiftn #|mfix| f)).
    { split; [exact (wfl_ren wfc1 hf)|].
      rewrite -(fix_context_length mfix).
      eapply urenaming_ext.
      { now rewrite length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    assert (hren' : renaming (shiftnP #|Γ ,,, fix_context mfix'| P) Σ (Γ ,,, fix_context mfix')
                      (Δ ,,, rename_context f (fix_context mfix')) (shiftn #|mfix'| f)).
    { split; [exact (wfl_ren wfc2 hf)|].
      rewrite -(fix_context_length mfix').
      eapply urenaming_ext.
      { now rewrite length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    cbn. change (rename f (dtype decl))
      with (dtype (map_def (rename f) (rename (shiftn #|mfix| f)) decl)).
    eapply cumul_Fix.
    + rewrite nth_error_map hnth //.
    + apply hf.
    + eapply fix_guard_rename; [apply hf|exact g1].
    + eapply fix_guard_rename; [apply hf|exact g2].
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty1
               (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hbod1|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=.
      relativize (lift0 _ _).
      1: refine (lt_rename Hx _).
      2:{ len. rewrite -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
          f_equal. apply (rename_ext _ _ (shiftn0 f)). }
      rewrite rename_fix_context. exact hren.
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty2
               (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hbod2|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=.
      relativize (lift0 _ _).
      1: refine (lt_rename Hx _).
      2:{ len. rewrite -{1}(Nat.add_0_r #|mfix'|) rename_shiftnk.
          f_equal. apply (rename_ext _ _ (shiftn0 f)). }
      rewrite rename_fix_context. exact hren'.
    + now eapply rename_wf_fixpoint.
    + now eapply rename_wf_fixpoint.
    + unfold cumul_mfixpoint. apply All2_map.
      eapply All2_impl; [exact hmf|].
      cbn. intros d d' [s [[cty icty] [[cbod icbod] [hrarg hname]]]].
      exists s. repeat split.
      * exact (icty _ _ _ hf hΓ).
      * rewrite hlen rename_fix_context.
        specialize (icbod _ _ _ hren hfc).
        relativize (lift0 _ _); [exact icbod|].
        len. rewrite -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
        f_equal. apply (rename_ext _ _ (shiftn0 f)).
      * exact hrarg.
      * exact hname.

  (* C16. cumul_CoFix *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
      wf1 wf2 hmf P Δ f hf hΓ.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hmf)).
    assert (hdtype : All (fun d => on_free_vars (shiftnP #|Γ| xpred0) d.(dtype)) mfix).
    { eapply All_impl; [exact hty1|]. intros d hd.
      destruct hd as [_ (s & hs & _)]. exact (subject_is_open_term hs.1). }
    assert (hfc : is_closed_context (Γ ,,, fix_context mfix))
      by exact (fix_context_closed _ _ _ down_closedP_xpred0 hΓ hdtype).
    assert (hren : renaming (shiftnP #|Γ ,,, fix_context mfix| P) Σ (Γ ,,, fix_context mfix)
                     (Δ ,,, rename_context f (fix_context mfix)) (shiftn #|mfix| f)).
    { split; [exact (wfl_ren wfc1 hf)|].
      rewrite -(fix_context_length mfix).
      eapply urenaming_ext.
      { now rewrite length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    assert (hren' : renaming (shiftnP #|Γ ,,, fix_context mfix'| P) Σ (Γ ,,, fix_context mfix')
                      (Δ ,,, rename_context f (fix_context mfix')) (shiftn #|mfix'| f)).
    { split; [exact (wfl_ren wfc2 hf)|].
      rewrite -(fix_context_length mfix').
      eapply urenaming_ext.
      { now rewrite length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    cbn. change (rename f (dtype decl))
      with (dtype (map_def (rename f) (rename (shiftn #|mfix| f)) decl)).
    eapply cumul_CoFix.
    + rewrite nth_error_map hnth //.
    + apply hf.
    + eapply cofix_guard_rename; [apply hf|exact g1].
    + eapply cofix_guard_rename; [apply hf|exact g2].
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty1
               (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hbod1|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=.
      relativize (lift0 _ _).
      1: refine (lt_rename Hx _).
      2:{ len. rewrite -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
          f_equal. apply (rename_ext _ _ (shiftn0 f)). }
      rewrite rename_fix_context. exact hren.
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty2
               (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hbod2|].
      intros x Hx. unfold on_def_body in *.
      rewrite fix_context_length length_map /=.
      relativize (lift0 _ _).
      1: refine (lt_rename Hx _).
      2:{ len. rewrite -{1}(Nat.add_0_r #|mfix'|) rename_shiftnk.
          f_equal. apply (rename_ext _ _ (shiftn0 f)). }
      rewrite rename_fix_context. exact hren'.
    + now eapply rename_wf_cofixpoint.
    + now eapply rename_wf_cofixpoint.
    + unfold cumul_mfixpoint. apply All2_map.
      eapply All2_impl; [exact hmf|].
      cbn. intros d d' [s [[cty icty] [[cbod icbod] [hrarg hname]]]].
      exists s. repeat split.
      * exact (icty _ _ _ hf hΓ).
      * rewrite hlen rename_fix_context.
        specialize (icbod _ _ _ hren hfc).
        relativize (lift0 _ _); [exact icbod|].
        len. rewrite -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
        f_equal. apply (rename_ext _ _ (shiftn0 f)).
      * exact hrarg.
      * exact hname.

  (* C17. cumul_beta *)
  - intros Γ pb na A t a B sB X ht iht hB ihB ha iha P Δ f hf hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass na (rename f A)))
      by exact (lt_rename (j := j_vass na A) X hf).
    cbn. rewrite !rename_subst10. eapply cumul_beta; tea.
    + eapply iht.
      eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
      eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|assumption].
    + eapply ihB.
      eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
      eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|assumption].
    + exact (iha _ _ _ hf).

  (* C18. cumul_zeta *)
  - intros Γ pb na A t a B sB X ht iht hB ihB P Δ f hf hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vdef na (rename f a) (rename f A)))
      by exact (lt_rename (j := j_vdef na a A) X hf).
    cbn. rewrite !rename_subst10. eapply cumul_zeta; tea.
    + eapply iht.
      eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
      eapply renaming_vdef. 2: exact hf.
      constructor; [apply hf|assumption].
    + eapply ihB.
      eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
      eapply renaming_vdef. 2: exact hf.
      constructor; [apply hf|assumption].

  (* C19. cumul_rel *)
  - intros Γ pb i body decl wfΓ hnth hbody P Δ f hf hΓ.
    destruct hf as [hΔ hf].
    assert (hav : shiftnP #|Γ| P i).
    { rewrite /shiftnP. eapply nth_error_Some_length in hnth. now nat_compare_specs. }
    destruct (hf _ _ hav hnth) as [decl' [e' [eqann [hr hbo]]]].
    rewrite hbody /= in hbo.
    destruct (decl_body decl') as [body'|] eqn:hdecl => //=.
    cbn in hbo. injection hbo as hb.
    assert (e1 : rename f (lift0 (S i) decl.(decl_type)) = lift0 (S (f i)) decl'.(decl_type)).
    { rewrite lift0_rename rename_compose hr. symmetry. apply lift0_rename. }
    assert (e2 : rename f (lift0 (S i) body) = lift0 (S (f i)) body').
    { rewrite lift0_rename rename_compose. symmetry. rewrite lift0_rename. symmetry.
      exact hb. }
    cbn. rewrite e1 e2.
    eapply cumul_rel; tea.

  (* C20. cumul_iota_rel *)
  - intros Γ pb ci mdecl idecl cnum u args p ps brs br indices predctx ptm isdecl
      ht iht hrel hret ihret Hside Hbrty hnth hlen P Δ f hf hΓ.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    assert (epctx : rename_context f (case_predicate_context ci.(ci_ind) mdecl idecl p)
                  = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
      by exact (rename_case_predicate_context (Σ := Σ) isdecl wfp).
    (* openness of the branch contexts, via [case_open_facts] *)
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
    { pose proof (type_is_open_term ht) as h.
      move: h. rewrite on_free_vars_mkApps /=. trivial. }
    rewrite forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    destruct (case_open_facts_typing hΓ isdecl hret (csc_strip Hside) (cbt_strip Hbrty) hpars)
      as [hpctx hpreturn hbrsf hptm].
    pose proof (nth_error_all hnth hbrsf) as hbr.
    move/andP: hbr => [] hbctx hbbody.
    assert (hclbctx : closedn_ctx #|p.(pparams)| br.(bcontext)).
    { rewrite closedn_ctx_on_free_vars.
      now rewrite test_context_k_closed_on_free_vars_ctx in hbctx. }
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (hrenpctx : renaming (shiftnP #|Γ ,,, predctx| P) Σ (Γ ,,, predctx)
                         (Δ ,,, rename_context f predctx) (shiftn #|predctx| f)).
    { split; [exact (wfl_ren wfpctx hf)|].
      eapply urenaming_ext.
      { now rewrite length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    simpl.
    rewrite !rename_mkApps.
    rewrite map_app. simpl.
    rewrite rename_it_mkLambda_or_LetIn.
    relativize #|predctx|.
    2: rewrite /predctx case_predicate_context_length //.
    erewrite rename_predicate_preturn.
    rewrite epctx.
    assert (hskip : #|skipn ci.(ci_npar) args| = context_assumptions br.(bcontext))
      by (rewrite length_skipn hlen; lia).
    rewrite (rename_iota_red f p ci.(ci_npar) args br hskip hclbctx).
    rewrite rename_mkApps /=.
    eapply cumul_iota_rel.
    + exact isdecl.
    + specialize (iht _ _ _ hf). rewrite !rename_mkApps map_app in iht. exact iht.
    + pose proof (is_relevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hrel
                    (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)) as hr'.
      rewrite rename_mkApps map_app in hr'. exact hr'.
    + rewrite -epctx.
      cbn. relativize (shiftn #|p.(pcontext)| f).
      1: exact (ihret _ _ _ hrenpctx).
      rewrite /predctx case_predicate_context_length //.
    + exact (csc_rename isdecl Hside hf).
    + exact (cbt_rename isdecl wfp Hbrty hf).
    + rewrite nth_error_map hnth //.
    + cbn. len.

  (* C21. cumul_iota_irrel: proved above as [cumul_iota_irrel_rename], kept out
     of line only because of its length. *)
  - exact cumul_iota_irrel_rename.

  (* C22. cumul_fix *)
  - intros Γ pb mfix idx args narg fn arg Targ T ht iht hunf hcstr hnth
      harg iharg hrel P Δ f hf hΓ.
    rewrite !rename_mkApps /=.
    eapply cumul_fix.
    + specialize (iht _ _ _ hf). now rewrite rename_mkApps in iht.
    + now eapply rename_unfold_fix.
    + now rewrite -is_constructor_rename.
    + rewrite nth_error_map hnth //.
    + exact (iharg _ _ _ hf).
    + exact (is_relevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hrel (fun t T _ ht => ht _ _ _ hf)
               (fun _ => eq_refl)).

  (* C23. cumul_cofix_case *)
  - intros Γ pb ip p mfix idx args narg fn brs T ht iht hunf P Δ f hf hΓ.
    cbn. rewrite !rename_mkApps /=.
    eapply cumul_cofix_case.
    + specialize (iht _ _ _ hf). cbn in iht. now rewrite rename_mkApps in iht.
    + now eapply rename_unfold_cofix.

  (* C24. cumul_cofix_proj *)
  - intros Γ pb pr mfix idx args narg fn T ht iht hunf P Δ f hf hΓ.
    cbn. rewrite !rename_mkApps /=.
    eapply cumul_cofix_proj.
    + specialize (iht _ _ _ hf). cbn in iht. now rewrite rename_mkApps in iht.
    + now eapply rename_unfold_cofix.

  (* C25. cumul_delta *)
  - intros Γ pb c decl body isdecl u ht iht hbody P Δ f hf hΓ.
    assert (ety : rename f (cst_type decl)@[u] = (cst_type decl)@[u]).
    { rewrite rename_subst_instance. f_equal. apply rename_closed.
      eapply declared_constant_closed_type; eassumption. }
    assert (ebo : rename f body@[u] = body@[u]).
    { rewrite rename_subst_instance. f_equal. apply rename_closed.
      eapply declared_constant_closed_body; eassumption. }
    cbn. rewrite ety ebo. eapply cumul_delta; tea.
    specialize (iht _ _ _ hf). cbn in iht. now rewrite ety in iht.

  (* C26. cumul_proj *)
  - intros Γ pb pr args u arg T ht iht hnth P Δ f hf hΓ.
    cbn. rewrite !rename_mkApps /=.
    eapply cumul_proj.
    + specialize (iht _ _ _ hf). cbn in iht. now rewrite rename_mkApps in iht.
    + rewrite nth_error_map hnth //.

  (* C27. cumul_PI *)
  - intros Γ pb t u A ht iht hu ihu hirr P Δ f hf hΓ.
    eapply cumul_PI.
    + exact (iht _ _ _ hf).
    + exact (ihu _ _ _ hf).
    + exact (is_irrelevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hirr (fun t T _ ht => ht _ _ _ hf)
               (fun _ => eq_refl)).

  (* C28. cumul_η_fun *)
  - intros Γ pb na t u A B X ht iht hu ihu c ic P Δ f hf hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass na (rename f A)))
      by exact (lt_rename (j := j_vass na A) X hf).
    assert (hAB : is_open_term Γ (tProd na A B)) by exact (type_is_open_term ht).
    cbn in hAB. move/andP: hAB => [] hA hB.
    assert (hΓ' : is_closed_context (Γ ,, vass na A))
      by now apply on_free_vars_ctx_snoc_ass.
    cbn. eapply cumul_η_fun; tea.
    + exact (iht _ _ _ hf).
    + exact (ihu _ _ _ hf).
    + assert (hren : renaming (shiftnP #|Γ ,, vass na A| P) Σ
                       (Γ ,, vass na A) (Δ ,, vass na (rename f A)) (shiftn 1 f)).
      { eapply renaming_extP. { now rewrite -(shiftnP_add 1). }
        eapply renaming_vass. 2: exact hf.
        constructor; [apply hf|assumption]. }
      specialize (ic _ _ _ hren hΓ'). cbn in ic.
      assert (elift : forall v, rename (shiftn 1 f) (lift0 1 v) = lift0 1 (rename f v)).
      { intro v. rewrite -{1}(Nat.add_0_r 1) rename_shiftnk.
        f_equal. apply (rename_ext _ _ (shiftn0 f)). }
      now rewrite !elift in ic.

  (* C29. cumul_η_record *)
  - intros Γ pb t u pr mdecl idecl cdecl pdecl univ args isdecl ind ht iht hu ihu
      nargs build_record get_proj c ic P Δ f hf hΓ.
    rewrite rename_mkApps /=.
    eapply cumul_η_record; tea.
    + specialize (iht _ _ _ hf). rewrite rename_mkApps /= in iht. exact iht.
    + specialize (ihu _ _ _ hf). rewrite rename_mkApps /= in ihu. exact ihu.
    + specialize (ic _ _ _ hf hΓ).
      rewrite !rename_mkApps !map_app !map_mapi /= in ic. exact ic.
  Unshelve. all: exact wfΣ.
Qed.

(** ** The convenient corollaries *)

Lemma typing_rename_P {P Γ Δ f t A} :
  renaming (shiftnP #|Γ| P) Σ Γ Δ f ->
  Σ ;;; Γ |- t : A ->
  Σ ;;; Δ |- rename f t : rename f A.
Proof.
  intros hf h. exact (fst typing_cumulSpec0_rename _ _ _ h _ _ _ hf).
Qed.

Lemma cumulSpec0_rename {P Γ Δ f pb t u A} :
  renaming (shiftnP #|Γ| P) Σ Γ Δ f ->
  is_closed_context Γ ->
  @cumulSpec0 cf typing Σ Γ pb t u A ->
  @cumulSpec0 cf typing Σ Δ pb (rename f t) (rename f u) (rename f A).
Proof.
  intros hf hΓ h. exact (snd typing_cumulSpec0_rename _ _ _ _ _ h _ _ _ hf hΓ).
Qed.

Lemma typing_rename {Γ Δ f t A} :
  wf_local Σ Δ ->
  renaming_closed Γ Δ f ->
  Σ ;;; Γ |- t : A ->
  Σ ;;; Δ |- rename f t : rename f A.
Proof.
  intros hΔ hf h.
  eapply (typing_rename_P (P := fun _ => false)); [|exact h].
  split; [exact hΔ|].
  eapply urenaming_impl; [|exact hf].
  intros i. rewrite /shiftnP /closedP. destruct (Nat.ltb_spec0 i #|Γ|) => //=.
Qed.


End RenameTyping.
