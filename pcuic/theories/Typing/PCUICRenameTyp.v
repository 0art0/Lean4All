(* Distributed under the terms of the MIT license. *)
(** Simultaneous renaming of typing and typed conversion via
   [typing_convSpec0_ind]. The conversion motive retains context closedness
   for the syntactic commutation lemmas. The irrelevant-iota case is factored
   into [conv_iota_irrel_rename]. *)
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICNatLiteralConversionSyntax.
From MetaRocq.PCUIC Require Import PCUICStringShape.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases PCUICInduction
  PCUICLiftSubst PCUICUnivSubst
  (* [PCUICReduction] is NOT imported: the untyped reduction theory is not part
     of this branch, and nothing here needs it. *)
  PCUICTyping PCUICGlobalEnv PCUICClosed PCUICEquality PCUICRenameDef
  PCUICSigmaCalculus PCUICOnFreeVars PCUICOnFreeVarsConv PCUICGuardSpecification PCUICFixObligationSubst
  PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnvConv PCUICWeakeningEnvTyp PCUICClosedConv PCUICClosedTyp
  (* [PCUICInstConv] for [rename_app_spine]: the renaming of a computed spine
     goes through substitutions, and the bridge between the two lives there.
     Its lemma [inst_case_predicate_context] shadows the DEFINITION of the same
     name, which is therefore written [PCUICCases.inst_case_predicate_context]
     below, as [PCUICInstConv] itself already does. *)
  PCUICRenameConv PCUICInstConv PCUICOnFreeVarsSpec.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Set Equations With UIP.

Open Scope sigma_scope.
Set Keyed Unification.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

Section Renaming.

Context `{cf : checker_flags} {gc : GuardChecker}.

(** ** Renamings on extended contexts *)

(* A declaration records the sort of its type, which a renaming leaves alone. *)
Lemma renaming_vass :
  forall P Σ Γ Δ na s A f,
    wf_local Σ (Δ ,, vass na s (rename f A)) ->
    renaming P Σ Γ Δ f ->
    renaming (shiftnP 1 P) Σ (Γ ,, vass na s A) (Δ ,, vass na s (rename f A))
      (shiftn 1 f).
Proof.
  intros P Σ Γ Δ na s A f hΓ [? h].
  split. 1: auto.
  eapply urenaming_vass; assumption.
Qed.

Lemma renaming_vdef :
  forall P Σ Γ Δ na s b B f,
    wf_local Σ (Δ ,, vdef na s (rename f b) (rename f B)) ->
    renaming P Σ Γ Δ f ->
    renaming (shiftnP 1 P) Σ (Γ ,, vdef na s b B)
      (Δ ,, vdef na s (rename f b) (rename f B)) (shiftn 1 f).
Proof.
  intros P Σ Γ Δ na s b B f hΓ [? h].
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
  rw closedn_ctx_app => /andP [] clpars /= clinds.
  rw /ind_predicate_context.
  rw /expand_lets_ctx /expand_lets_k_ctx.
  rw !rename_context_snoc /= /map_decl /= /snoc. f_equal.
  - f_equal. len.
    (* the declaration's type is the saturated [tInd] NODE of the block, so
       renaming it maps its ARGUMENTS *)
    f_equal.
    rw shiftn_add.
    relativize (#|_| + _).
    1:now erewrite -> rename_to_extended_list.
    now len.
  - rw rename_context_subst.
    rw rename_closed_extended_subst //. f_equal.
    rw shiftn_add Nat.add_comm. len.
    rw rename_context_lift. f_equal.
    rw rename_closedn_ctx //.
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
  rw rename_context_set_binder_name.
  - len.
    now rw -(wf_predicate_length_pcontext wfp).
  - f_equal. rw /pre_case_predicate_context_gen.
    rw rename_inst_case_context.
    rw (wf_predicate_length_pars wfp) (declared_minductive_ind_npars decli).
    now rw (rename_ind_predicate_context decli).
Qed.

Lemma rename_case_branch_type {Σ : global_env_ext} {wfΣ : wf Σ} f (ci : case_info) i mdecl idecl p br cdecl :
  declared_constructor Σ (ci.(ci_ind), i) mdecl idecl cdecl ->
  wf_predicate mdecl idecl p ->
  wf_branch cdecl br ->
  let pctx := case_predicate_context ci mdecl idecl p in
  (* the motive abstracts the return type over the predicate context, and
     records the predicate's own sort *)
  let ptm := case_motive pctx p in
  let p' := rename_predicate f p in
  let pctx' := case_predicate_context ci mdecl idecl p' in
  let ptm' := case_motive pctx' p' in
  case_branch_type ci mdecl idecl
     (rename_predicate f p)
     (rename_branch f br)
     ptm' i (rename_constructor_body mdecl f cdecl) =
  map_pair (rename_context f) (rename (shiftn #|bcontext br| f))
  (case_branch_type ci mdecl idecl p br ptm i cdecl).
Proof.
  (* five [let]s now: the two predicate contexts, the two motives and the
     renamed predicate *)
  intros decli wfp wfb pctx ptm p' pctx' ptm'.
  rw /case_branch_type /case_branch_type_gen /map_pair /=.
  rw rename_case_branch_context_gen //.
  { eapply (declared_inductive_closed_params decli). }
  { len; now apply wf_branch_length. }
  { rw -(declared_minductive_ind_npars decli).
    apply (wf_predicate_length_pars wfp). }
  (* The branch's type is an application of a COMPUTED spine, so renaming it
     renames the motive, the telescope the spine walks and the arguments. *)
  rw (wf_branch_length wfb) rename_mkApps rename_app_spine /=.
  (* the first [f_equal] splits the PAIR, whose context component the rewrite
     above has already settled; the second splits the application into its head
     and its spine *)
  f_equal. f_equal.
  (* the motive, lifted over the constructor's arguments *)
  * rw /ptm' /ptm /case_motive lift_it_mkLambda_or_LetIn.
    rw lift_it_mkLambda_or_LetIn rename_it_mkLambda_or_LetIn. len.
    rw /pctx' /p' -(rename_case_predicate_context (Σ := Σ) decli) //.
    rw /pctx /=.
    epose proof (rename_context_lift f #|cstr_args cdecl| 0) as H.
    rw Nat.add_0_r in H. setoid_rewrite (shiftn0 f) in H. rw -H.
    (* what is left is the return type, under the predicate context *)
    f_equal. len.
    rw case_predicate_context_length //.
    cbn. rw -rename_shiftnk //.
    rw (Nat.add_comm #|cstr_args cdecl| #|pcontext p|) shiftn_add //.
  * f_equal.
    (* the telescope: the predicate context, lifted *)
    + len.
      rw -/(case_predicate_context ci mdecl idecl (rename_predicate f p))
        -(rename_case_predicate_context (Σ := Σ) decli) //.
      epose proof (rename_context_lift f #|cstr_args cdecl| 0) as H.
      rw Nat.add_0_r in H. setoid_rewrite (shiftn0 f) in H. now rw -H.
    + rw map_app /=. len. f_equal.
      (* the indices: each declared index is CLOSED under the parameters and
         the constructor's arguments, so the renaming passes through it on both
         sides.  Nothing substitutes the block's inductives away. *)
      ++ rw !map_map_compose /id.
        generalize (declared_constructor_closed_indices decli).
        apply forallb_map_spec => t clt.
        rw rename_closedn //.
        rw rename_subst map_rev List.length_rev. f_equal.
        symmetry. rw shiftn_add. apply rename_closedn.
        rw (wf_predicate_length_pars wfp).
        epose proof (closedn_expand_lets_eq 0 (ind_params mdecl)@[puinst p]
                       #|cstr_args cdecl| t@[puinst p]) as He.
        forward He.
        { rw closedn_subst_instance_context.
          apply (declared_inductive_closed_params decli). }
        rw Nat.add_0_l in He. len in He.
        rw (declared_minductive_ind_npars decli) He closedn_subst_instance.
        rw Nat.add_comm //.
      (* the scrutinee: a saturated constructor NODE, whose arguments are the
         lifted parameters and the arguments' own variables *)
      ++ unfold id. f_equal. f_equal.
        rw map_app !map_map_compose. len. f_equal.
        { setoid_rewrite rename_shiftn. reflexivity. }
        rw rename_to_extended_list.
        now rw /to_extended_list /to_extended_list_k reln_fold.
Qed.

(** ** Assorted commutation lemmas for [rename]

    Ported verbatim from upstream [PCUICRenameTyp.v]; they are stated over
    plain syntax but were never moved into [Conversion/PCUICRenameConv.v]. *)

Lemma rename_predicate_preturn f p :
  rename (shiftn #|p.(pcontext)| f) (preturn p) =
  preturn (rename_predicate f p).
Proof. reflexivity. Qed.

(* The arguments of a spine are ANNOTATIONS, and a renaming maps each field of
   one; what the guard condition looks at is the argument field. *)
Lemma map_aa_arg_rename f (args : list app_annot) :
  map aa_arg (map (map_annot_shift rename shiftn f) args)
  = map (rename f) (map aa_arg args).
Proof.
  rw !map_map_compose. now apply map_ext.
Qed.

Lemma rename_decompose_prod_assum f Γ t :
    decompose_prod_assum (rename_context f Γ) (rename (shiftn #|Γ| f) t)
    = let '(Γ, t) := decompose_prod_assum Γ t in (rename_context f Γ, rename (shiftn #|Γ| f) t).
Proof.
  induction t in Γ |- *. all: try reflexivity.
  (* a declaration records the sort of its type *)
  - specialize (IHt2 (Γ ,, vass na sA t1)).
    rw rename_context_snoc /= in IHt2.
    simpl. now rw shiftn_add IHt2.
  - specialize (IHt3 (Γ ,, vdef na sB t1 t2)).
    rw rename_context_snoc /= in IHt3.
    simpl. now rw shiftn_add IHt3.
Qed.

Lemma rename_decompose_prod_assum_up f Γ t :
    decompose_prod_assum_up (rename_context f Γ) (rename (shiftn #|Γ| f) t)
    = let '(Γ, t) := decompose_prod_assum_up Γ t in (rename_context f Γ, rename (shiftn #|Γ| f) t).
Proof.
  induction t in Γ |- *. all: try reflexivity.
  - apply IHt.
  - specialize (IHt2 (Γ ,, vass na sA t1)).
    rw rename_context_snoc /= in IHt2.
    simpl. now rw shiftn_add IHt2.
  - specialize (IHt3 (Γ ,, vdef na sB t1 t2)).
    rw rename_context_snoc /= in IHt3.
    simpl. now rw shiftn_add IHt3.
Qed.

Lemma rename_app_context f Γ Δ :
  rename_context f (Γ ,,, Δ) =
  rename_context f Γ ,,, rename_context (shiftn #|Γ| f) Δ.
Proof.
  rw /rename_context fold_context_k_app /app_context. f_equal.
  apply fold_context_k_ext. intros i x. now rw shiftn_add.
Qed.

Lemma rename_smash_context f Γ Δ :
  rename_context f (smash_context Γ Δ) =
  smash_context (rename_context (shiftn #|Δ| f) Γ) (rename_context f Δ).
Proof.
  induction Δ as [|[na [b|] ty] Δ] in Γ |- *; simpl; auto;
    rw ?shiftn0 // ?rename_context_snoc IHΔ /=; len.
  - f_equal. now rw rename_context_subst /= shiftn_add.
  - f_equal. rw rename_app_context /map_decl /= /app_context.
    f_equal.
    * now rw shiftn_add.
    * rw /rename_context fold_context_k_tip /map_decl /=. do 2 f_equal.
      now rw shiftn0.
Qed.

Lemma nth_error_rename_context f Γ n :
  nth_error (rename_context f Γ) n =
  option_map (map_decl (rename (shiftn (#|Γ| - S n) f))) (nth_error Γ n).
Proof.
  induction Γ in n |- *; intros.
  - simpl. unfold rename_context, fold_context_k; simpl; rw nth_error_nil. easy.
  - simpl. destruct n; rw rename_context_snoc.
    + simpl. lia_f_equal.
    + simpl. rw IHΓ; simpl in *.
      assert (e : #|Γ| - S n = S #|Γ| - S (S n)). { lia. }
      rw e. reflexivity.
Qed.

Lemma rename_strip_up f t :
  strip_up (rename f t) = rename f (strip_up t).
Proof.
  induction t => //=.
Qed.

Lemma rename_check_one_fix f (mfix : mfixpoint) d x :
  check_one_fix d = Some x ->
  check_one_fix (map_def (rename f) (rename (shiftn #|mfix| f)) d) = Some x.
Proof.
  destruct d; simpl.
  move: (rename_decompose_prod_assum_up f [] dtype).
  rw shiftn0. intros ->.
  destruct decompose_prod_assum_up.
  rw -(rename_smash_context f []).
  destruct nth_error eqn:hnth => //.
  pose proof (nth_error_Some_length hnth). len in H.
  simpl in H.
  destruct (nth_error (List.rev (rename_context _ _)) _) eqn:hnth'.
  2:{ eapply nth_error_None in hnth'. len in hnth'. }
  rw nth_error_rev_inv in hnth; len; auto.
  len in hnth. simpl in hnth.
  rw nth_error_rev_inv in hnth'; len; auto.
  len in hnth'. simpl in hnth'.
  rw nth_error_rename_context /= hnth /= in hnth'. noconf hnth'.
  simpl.
  (* [check_one_fix] MATCHES the argument's type, since an inductive type is a
     fully applied node, and a renaming leaves that head and the lifts above
     it alone. *)
  induction (decl_type c0) => //=.
Qed.

Lemma rename_check_one_cofix f (mfix : mfixpoint) d x :
  check_one_cofix d = Some x ->
  check_one_cofix (map_def (rename f) (rename (shiftn #|mfix| f)) d) = Some x.
Proof.
  destruct d; simpl.
  move: (rename_decompose_prod_assum_up f [] dtype).
  rw shiftn0. intros ->.
  destruct decompose_prod_assum_up.
  (* As in [check_one_fix]: the conclusion is MATCHED, and a renaming leaves a
     node's head inductive and the lifts above it alone. *)
  induction t => /= //.
Qed.

Lemma isLambda_up_rename f t : isLambda_up t -> isLambda_up (rename f t).
Proof.
  induction t; cbn; auto.
Qed.

Lemma rename_wf_fixpoint (Σ : global_env) f mfix :
  wf_fixpoint Σ mfix ->
  wf_fixpoint Σ (map (map_def (rename f) (rename (shiftn #|mfix| f))) mfix).
Proof.
  unfold wf_fixpoint, wf_fixpoint_gen.
  rw forallb_map.
  move/andP => [] hmfix ho.
  apply/andP; split.
  { eapply forallb_impl; tea. intros. cbn in H0.
    now eapply isLambda_up_rename. }
  move: ho.
  rw map_map_compose.
  destruct (map_option_out (map check_one_fix mfix)) as [[]|] eqn:hmap => //.
  eapply map_option_out_impl in hmap.
  2:{ intros x y. apply (rename_check_one_fix f mfix). }
  now rw hmap.
Qed.

Lemma rename_wf_cofixpoint (Σ : global_env) f mfix :
  wf_cofixpoint Σ mfix ->
  wf_cofixpoint Σ (map (map_def (rename f) (rename (shiftn #|mfix| f))) mfix).
Proof.
  unfold wf_cofixpoint, wf_cofixpoint_gen.
  rw map_map_compose.
  destruct (map_option_out (map check_one_cofix mfix)) as [[]|] eqn:hmap => //.
  eapply map_option_out_impl in hmap.
  2:{ intros x y. apply (rename_check_one_cofix f mfix). }
  now rw hmap.
Qed.

Lemma rename_subst_telescope f s Γ :
  rename_telescope f (subst_telescope s 0 Γ) =
  subst_telescope (map (rename f) s) 0
    (rename_telescope (shiftn #|s| f) Γ).
Proof.
  rw /rename_telescope /subst_telescope.
  rw !mapi_compose. apply mapi_ext => k' d.
  rw !compose_map_decl; apply map_decl_ext => t'.
  now rw Nat.add_0_r rename_subst.
Qed.

Instance rename_telescope_ext : Proper (`≐1` ==> `≐1`) rename_telescope.
Proof.
  intros f g Hfg Γ.
  rw /rename_telescope. apply mapi_ext => n x.
  now rw Hfg.
Qed.

Lemma rename_telescope_shiftn0 f Γ : rename_telescope (shiftn 0 f) Γ = rename_telescope f Γ.
Proof. now sigma. Qed.

Lemma rename_telescope_cons f d Γ :
  rename_telescope f (d :: Γ) = rename_decl f d :: rename_telescope (shiftn 1 f) Γ.
Proof.
  rw /rename_telescope mapi_cons /rename_decl.
  f_equal; sigma => //.
  apply mapi_ext => i x. now rw shiftn_add Nat.add_1_r.
Qed.

Hint Rewrite <- Upn_ren : sigma.

(** Relate declared and instantiated case predicate contexts. *)

Lemma map2_set_binder_name_alpha (Γ Δ : context) :
  eq_context_upto_names Γ Δ ->
  map2 set_binder_name (forget_types Γ) Δ = Γ.
Proof.
  induction 1 as [|d d' Γ0 Δ0 r h ih]; cbn; [reflexivity|].
  rw ih. f_equal. destruct r; cbn; reflexivity.
Qed.

Lemma forget_types_inst_case_context params puinst ctx :
  forget_types (inst_case_context params puinst ctx) = forget_types ctx.
Proof.
  rw /inst_case_context /subst_context forget_types_fold_context_k.
  rw /forget_types /subst_instance /= /subst_instance_context /map_context.
  now rw map_map_compose.
Qed.

Lemma inst_case_context_alpha params puinst Γ Δ :
  eq_context_upto_names Γ Δ ->
  eq_context_upto_names (inst_case_context params puinst Γ) (inst_case_context params puinst Δ).
Proof.
  intro h. rw /inst_case_context /subst_context.
  apply eq_context_upto_names_fold.
  (* A declaration records the sort of its type, so a universe substitution
     moves that sort as well and is no longer a [map_decl] of one function;
     [trans_eq_context_upto_names] therefore does not apply and the [All2] is
     built directly. *)
  apply All2_map. eapply All2_impl; [exact h|].
  intros d d' r. destruct r; constructor; assumption.
Qed.

Lemma case_predicate_context_eq {ci mdecl idecl p} :
  eq_context_upto_names p.(pcontext) (ind_predicate_context ci mdecl idecl) ->
  case_predicate_context ci mdecl idecl p = PCUICCases.inst_case_predicate_context p.
Proof.
  intro h.
  rw /case_predicate_context /case_predicate_context_gen /pre_case_predicate_context_gen
    /PCUICCases.inst_case_predicate_context.
  rw -{1}(forget_types_inst_case_context p.(pparams) p.(puinst) p.(pcontext)).
  apply map2_set_binder_name_alpha.
  now apply inst_case_context_alpha.
Qed.

Lemma case_branch_context_eq {ci mdecl cdecl p br} :
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl) ->
  case_branch_context ci mdecl p (forget_types br.(bcontext)) cdecl
  = inst_case_branch_context p br.
Proof.
  intro h.
  rw /case_branch_context /case_branch_context_gen /pre_case_branch_context_gen
    /inst_case_branch_context.
  rw -{1}(forget_types_inst_case_context p.(pparams) p.(puinst) br.(bcontext)).
  apply map2_set_binder_name_alpha.
  now apply inst_case_context_alpha.
Qed.

(** [All_Forall.v] has no [All3_All_mix_left]; the [conv_branches] case of
    [convSpec0_rename] needs to carry a per-branch fact (the [wf_local] of the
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

Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The two motives.  [rename_conv_pred] carries [is_closed_context Γ] because
    the conversion side has to invoke [convSpec0_is_open] on its premises; see
    the comment on [convSpec0_rename] below. *)

Definition rename_typing_pred (Γ : context) (t A : term) : Type :=
  forall P Δ f, renaming (shiftnP #|Γ| P) Σ Γ Δ f -> Σ ⨾ Δ ⊢ rename f t : rename f A.

Definition rename_conv_pred (Γ : context)  (t u A : term) : Type :=
  forall P Δ f, renaming (shiftnP #|Γ| P) Σ Γ Δ f -> is_closed_context Γ ->
    @convSpec0 cf gc typing Σ Δ  (rename f t) (rename f u) (rename f A).

Lemma wf_local_app_renaming P Γ Δ :
  All_local_rel (lift_typing1 rename_typing_pred) Γ Δ ->
  forall Δ' f,
  renaming (shiftnP #|Γ| P) Σ Γ Δ' f ->
  wf_local Σ (Δ' ,,, rename_context f Δ).
Proof.
  intros X Δ' f hf. destruct hf as [hΔ' hf].
  induction X using All_local_rel_ind1.
  1: assumption.
  rw rename_context_snoc /=. apply All_local_env_snoc; auto.
  eapply lift_typing_map with (j := j_decl_s _ (Some _)) => //.
  eapply lift_typing_impl; [exact X|].
  intros t T HT. eapply HT.
  split; auto.
  eapply urenaming_ext.
  { now rw length_app -shiftnP_add. }
  { reflexivity. }
  now eapply urenaming_context.
Qed.


(** Turning a [lift_typing] premise handed over at the conjoined relation into
    the corresponding premise for the renamed judgement: the renaming instance
    of [lt_conj_map], kept as an abbreviation because the fifteen call sites
    would otherwise all repeat the same implication. *)
Lemma lt_rename {Γ j P Δ f} :
  lift_typing1 (fun Γ' t T => ((Σ ⨾ Γ' ⊢ t : T) × rename_typing_pred Γ' t T)%type) Γ j ->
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
    (lift_typing1 (fun Γ' t T => ((Σ ⨾ Γ' ⊢ t : T) × rename_typing_pred Γ' t T)%type))
    (Γ ,,, Ξ) ->
  renaming (shiftnP #|Γ| P) Σ Γ Δ f ->
  wf_local Σ (Δ ,,, rename_context f Ξ).
Proof.
  intros X hf.
  eapply (wf_local_app_renaming P Γ Ξ); [|exact hf].
  refine (snd (All_local_env_app_inv (Γ := Γ) (Γ' := Ξ) _)).
  refine (wfl_conj_impl Σ _ X _). intros ? ? ? _ h; exact h.
Qed.

(** The eta expansion of a record is a constructor NODE whose arguments are the
    parameters and the projections of the value, so a renaming reaches exactly
    those. *)
Lemma rename_record_eta f ind mdecl idecl cdecl u args x :
  rename f (record_eta ind mdecl idecl cdecl u args x)
  = record_eta ind mdecl idecl cdecl u (map (rename f) args) (rename f x).
Proof.
  rw /record_eta /record_projections /= map_app map_mapi //.
Qed.

(** A constructor node's type is a FUNCTION of the node's arguments, so a
    renaming commutes with it: the declared indices are closed under the
    telescope those arguments fill, so the renaming reaches the arguments
    alone. *)
Lemma rename_cstr_node_type {ind i mdecl idecl cdecl u args} f :
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  #|args| = context_assumptions (cstr_telescope ind mdecl cdecl u) ->
  rename f (cstr_node_type ind mdecl cdecl u args)
  = cstr_node_type ind mdecl cdecl u (map (rename f) args).
Proof.
  intros declc hlen.
  assert (cltel : closed_ctx (cstr_telescope ind mdecl cdecl u)).
  { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
    - rw closedn_subst_instance_context.
      exact (declared_inductive_closed_params declc).
    - rw closedn_subst_instance_context. len.
      exact (declared_constructor_closed_args declc). }
  rw /cstr_node_type /=. f_equal.
  rw map_app. f_equal.
  - now rw firstn_map.
  - rw /cstr_node_indices !map_map_compose.
    generalize (declared_constructor_closed_indices declc).
    apply forallb_map_spec => t clt.
    rw rename_subst0 map_rev. f_equal.
    rw List.length_rev hlen.
    apply rename_closedn.
    rw -(Nat.add_0_l (context_assumptions (cstr_telescope ind mdecl cdecl u))).
    rw -(Nat.add_0_l 0) (closedn_expand_lets_eq 0 _ 0) //.
    rw /cstr_telescope. len. rw closedn_subst_instance Nat.add_comm //.
Qed.

(** The motive of a match and the type of a match.  The latter applies the
    former to a COMPUTED spine, so renaming it renames the motive, the
    telescope the spine walks and the arguments. *)
Lemma rename_case_motive {ci mdecl idecl p} f :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  rename f (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)
  = case_motive (case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
      (rename_predicate f p).
Proof.
  intros decli wfp.
  rw /case_motive rename_it_mkLambda_or_LetIn.
  rw (rename_case_predicate_context (Σ := Σ) decli wfp).
  rw (case_predicate_context_length (ci := ci) wfp) //.
Qed.

Lemma rename_case_type {ci mdecl idecl p indices c} f :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  rename f (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p indices c)
  = case_type (case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
      (rename_predicate f p) (map (rename f) indices) (rename f c).
Proof.
  intros decli wfp.
  rw /case_type rename_mkApps rename_app_spine /=.
  rw (rename_case_motive (ci := ci) f decli wfp).
  rw (rename_case_predicate_context (Σ := Σ) decli wfp) map_app //.
Qed.

(** ** Renaming the two [tCase] side-condition records

    [type_Case], [conv_Case], [conv_iota_rel] and [conv_iota_irrel] all
    carry the same two records, so the work is done once here. *)

Abbreviation ren_conj :=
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
  - rw -epctx. exact (wfl_ren wfpctx hf).
  - revert ind_inst.
    rw /= /id -map_app.
    (* the walk is against the DECLARED telescope of the node, which a renaming
       leaves alone because it is closed *)
    rw /ind_telescope.
    rw -{2}[subst_instance _ _](rename_closedn_ctx f 0).
    { pose proof (declared_inductive_closed_pars_indices isdecl).
      now rw closedn_subst_instance_context. }
    rw rename_context_telescope.
    rw rename_telescope_shiftn0.
    intro c. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c (fun t T _ ht => ht _ _ _ hf)
                      eq_refl (rename_telescope_cons f)
                      (fun a Ξ => rename_subst_telescope f [a] Ξ)).
  - match goal with h : pindices p = indices |- _ => by rw /= h end.
Qed.

Lemma cbt_rename {Γ ci p ps mdecl idecl brs P Δ f} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  case_branch_typing
    (fun _ Δ' => All_local_env (lift_typing1 ren_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)
    brs ->
  renaming (shiftnP #|Γ| P) Σ Γ Δ f ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci
    (rename_predicate f p) ps mdecl idecl
    (case_motive
       (case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
       (rename_predicate f p))
    (map (rename_branch f) brs).
Proof.
  intros isdecl wfp Hbrty hf.
  destruct Hbrty as [wfbrs Hbrs].
  assert (epctx : rename_context f (case_predicate_context ci.(ci_ind) mdecl idecl p)
                = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
    by exact (rename_case_predicate_context (Σ := Σ) isdecl wfp).
  econstructor.
  - now eapply rename_wf_branches.
  - eapply Forall2_All2 in wfbrs; [|exact (fun _ _ shape => shape)].
    eapply All2i_All2_mix_left in Hbrs; tea.
    eapply All2i_nth_hyp in Hbrs.
    eapply All2i_map_right, (All2i_impl Hbrs) => i cdecl br.
    set (brctxty := case_branch_type _ _ _ _ _ _ _ _).
    intros (Hnth & wfbr & eqbctx & IHbctx & (Hbod & IHbod) & Hbty & IHbty).
    rw -(rename_closed_constructor_body mdecl cdecl f).
    { eapply (declared_constructor_closed (c := (ci.(ci_ind), i))); tea.
      split; tea. }
    split; auto.
    { simpl. rw -rename_cstr_branch_context //.
      1: eapply (declared_inductive_closed_params isdecl).
      rw rename_closedn_ctx //.
      eapply closed_cstr_branch_context. split; tea. }
    cbn -[case_branch_type case_predicate_context it_mkLambda_or_LetIn].
    rw case_branch_type_fst.
    rw -rename_case_branch_context_gen //.
    2-3: len.
    1: exact (declared_inductive_closed_params isdecl).
    1: rw (wf_branch_length wfbr) //.
    1: rw (wf_predicate_length_pars wfp).
    1: now rw (declared_minductive_ind_npars isdecl).
    set (brctx' := rename_context f _).
    assert (wfbrctx : wf_local Σ (Δ ,,, brctx')) by exact (wfl_ren IHbctx hf).
    split => //.
    (* the branch's type is stated at the CONSTRUCTOR's declaration *)
    assert (declc : declared_constructor Σ (ci.(ci_ind), i) mdecl idecl cdecl)
      by (split; tea).
    rw (rename_case_branch_type (Σ := Σ) (wfΣ := wfΣ) f ci i mdecl idecl p br cdecl
               declc wfp wfbr).
    split.
    { eapply IHbod. split; [exact wfbrctx|].
      eapply urenaming_ext.
      { now rw length_app -shiftnP_add. }
      { reflexivity. }
      rw /brctx' case_branch_type_fst.
      relativize #|bcontext br|; [eapply urenaming_context, hf|].
      rw case_branch_context_length //. }
    { eapply IHbty. split; [exact wfbrctx|].
      eapply urenaming_ext.
      { now rw length_app -shiftnP_add. }
      { reflexivity. }
      rw /brctx' case_branch_type_fst.
      relativize #|bcontext br|; [eapply urenaming_context, hf|].
      rw case_branch_context_length //. }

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
    [convSpec0_is_open] discharges them. *)
Lemma case_open_facts_typing {Γ ci p ps mdecl idecl indices brs} :
  is_closed_context Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p ⊢ p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) brs ->
  forallb (on_free_vars (shiftnP #|Γ| xpred0)) p.(pparams) ->
  test_context_k (fun k => on_free_vars (closedP k xpredT))
    #|p.(pparams)| p.(pcontext) /\
  on_free_vars (shiftnP #|p.(pcontext)| (shiftnP #|Γ| xpred0)) p.(preturn) /\
  forallb (fun br => test_context_k (fun k => on_free_vars (closedP k xpredT))
                        #|p.(pparams)| br.(bcontext) &&
                      on_free_vars (shiftnP #|br.(bcontext)| (shiftnP #|Γ| xpred0))
                        br.(bbody)) brs /\
  on_free_vars_ctx (shiftnP #|Γ| xpred0)
    (case_predicate_context ci.(ci_ind) mdecl idecl p) /\
  #|case_predicate_context ci.(ci_ind) mdecl idecl p| = #|p.(pcontext)|.
Proof.
  unshelve eapply (case_open_facts typing Σ _ _ _ _).
  - intros Δ' v B _ hv. exact (conj (subject_is_open_term hv) (type_is_open_term hv)).
  - intros Δ' hΔ. exact (wf_local_closed_context hΔ).
  - intros ind mdecl' idecl' hd.
    rw (declared_minductive_ind_npars (proj1 hd)).
    eapply closed_ind_predicate_context; tea.
    eapply (declared_minductive_closed (Σ := Σ)). exact (proj1 hd).
  - intros ind i mdecl' idecl' cdecl' hd.
    exact (closed_cstr_branch_context_npars hd).
Qed.

(** The [conv_branches] premise of [conv_Case].  It cannot go through
    [All3_map_all]: the third list of the [All3] holds the *types* of the
    branch bodies, which live in the branch contexts, so each is renamed by a
    different [shiftn #|bcontext br| f].  Hence the explicit [map2]. *)
Lemma conv_branches_rename {Γ p brs brs' typs P Δ f} :
  All (fun br =>
        ((All_local_env (lift_typing1 ren_conj) (Γ ,,, inst_case_branch_context p br))
         × Box (on_free_vars_ctx (closedP #|p.(pparams)| xpredT) br.(bcontext)))%type) brs ->
  All3 (fun br br' ty =>
        (eq_context_upto_names br.(bcontext) br'.(bcontext)
         × ((Σ ⨾ Γ ,,, inst_case_branch_context p br ⊢
               br.(bbody) ≡ br'.(bbody) : ty)
            × rename_conv_pred (Γ ,,, inst_case_branch_context p br)
                br.(bbody) br'.(bbody) ty))%type)
       brs brs' typs ->
  renaming (shiftnP #|Γ| P) Σ Γ Δ f ->
  conv_branches (fun Γ' t u A => Σ ⨾ Γ' ⊢ t ≡ u : A) Δ
    (rename_predicate f p) (map (rename_branch f) brs) (map (rename_branch f) brs')
    (map2 (fun br ty => rename (shiftn #|br.(bcontext)| f) ty) brs typs).
Proof.
  intros hall h hf.
  unfold conv_branches, conv_branch.
  induction h as [|br br' ty l l' l'' r rs ih] in hall |- *; [constructor|].
  depelim hall. destruct p0 as [wfbr' [hbrof]].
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
    { now rw length_app -shiftnP_add. }
    { reflexivity. }
    apply urenaming_context. apply hf. }
  specialize (ihbod _ _ _ hrenb hclb).
  rw inst_case_branch_context_length in ihbod.
  split; [exact eqb|].
  rw (inst_case_branch_context_rename f p br hbrof).
  cbn. rw -hlenb. exact ihbod.
Qed.

(** Rename the case side conditions, commute renaming with [make_projections]
   and [iota_red], then transport the type comparison in the branch context. *)
Lemma conv_iota_irrel_rename :
  forall Γ  ci mdecl idecl cdecl indices c p ps brs br s,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant ->
    (forall s', is_allowed_ind_elimination idecl.(ind_kelim) s') ->
    constructor_fields_are_proofs cdecl = true ->
    (* the scrutinee's type is a fully applied NODE, not a spine *)
    Σ ⨾ Γ ⊢ c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
    rename_typing_pred Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    is_irrelevant (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T) Σ Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    Σ ⨾ Γ ,,, predctx ⊢ p.(preturn) : tSort ps ->
    rename_typing_pred (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun _ Δ' => All_local_env (lift_typing1 ren_conj) Δ')
      (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ' => All_local_env (lift_typing1 ren_conj) Δ')
      (fun (_ : global_env_ext) Δ' t T => ren_conj Δ' t T)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    Σ ⨾ Γ ⊢ case_type predctx p indices c : tSort ps ->
    rename_typing_pred Γ (case_type predctx p indices c) (tSort ps) ->
    nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    @convSpec0 cf gc typing Σ (Γ ,,, cbty.1)
      (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
    rename_conv_pred (Γ ,,, cbty.1)
      (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices) p.(puinst)
                        p.(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1
                        cbty.1) in
    rename_conv_pred Γ  (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
      (case_type predctx p indices c).
Proof.
  intros Γ  ci mdecl idecl cdecl indices c p ps brs br s predctx ptm isdecl hindrel helim hfields
    ht iht hirr hret ihret Hside Hbrty hres ihres hnthc hnthbr cbty hconv ihconv ci_br
    get_proj P Δ f hf hΓ.
  pose proof Hside as Hside0.
  destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  (* openness of the parameters and indices, read off the type of the scrutinee,
     which is a fully applied NODE and not a spine *)
  assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
  { pose proof (type_is_open_term ht) as h.
    move: h. cbn. trivial. }
  rw forallb_app in hpi. move/andP: hpi => [] hpars hindices.
  destruct (case_open_facts_typing hΓ isdecl hret (csc_strip Hside) (cbt_strip Hbrty) hpars)
    as [hpctx [hpreturn [hbrsf [hpctxof hpctxlen]]]].
  pose proof (nth_error_forallb hnthbr hbrsf) as hbr.
  move/andP: hbr => [] hbctx hbbody.
  assert (hclbctx : closedn_ctx #|p.(pparams)| br.(bcontext)).
  { rw closedn_ctx_on_free_vars.
    now rw test_context_k_closed_on_free_vars_ctx in hbctx. }
  (* the data of the 0-th branch *)
  pose proof Hbrty as Hbrty0.
  destruct Hbrty0 as [wf_brs brs_ty].
  eapply Forall2_All2 in wf_brs; [|exact (fun _ _ shape => shape)].
  eapply All2i_All2_mix_left in brs_ty; tea.
  pose proof (All2i_nth_error brs_ty hnthc hnthbr) as [hwfbr [halpha [hwfbrctx _]]].
  cbn [Nat.add] in hwfbrctx.
  assert (hcbtylen : #|cbty.1| = #|br.(bcontext)|).
  { rw /cbty case_branch_type_fst. exact (case_branch_context_length hwfbr). }
  assert (hcbctxlen : #|cstr_branch_context ci.(ci_ind) mdecl cdecl| = #|cbty.1|).
  { rw hcbtylen. symmetry. exact (All2_length halpha). }
  assert (declc : declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl)
    by (split; tea).
  assert (ecdecl : rename_constructor_body mdecl f cdecl = cdecl).
  { apply rename_closed_constructor_body.
    eapply (declared_constructor_closed (c := (ci.(ci_ind), 0))); tea. }
  assert (epctx : rename_context f predctx
                = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
    by exact (rename_case_predicate_context (Σ := Σ) isdecl wfp).
  set (ptm' := case_motive
                 (case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
                 (rename_predicate f p)).
  assert (eptm : rename f ptm = ptm').
  { rw /ptm /ptm' /case_motive rename_it_mkLambda_or_LetIn epctx.
    rw /predctx case_predicate_context_length //. }
  set (cbty' := case_branch_type ci.(ci_ind) mdecl idecl (rename_predicate f p)
                  (rename_branch f br) ptm' 0 cdecl).
  assert (ecbty : cbty' = map_pair (rename_context f) (rename (shiftn #|br.(bcontext)| f)) cbty).
  { rw /cbty' -{1}ecdecl.
    exact (rename_case_branch_type (Σ := Σ) (wfΣ := wfΣ) f ci 0 mdecl idecl p br cdecl
             declc wfp hwfbr). }
  (* the three components of the goal, each pushed through the renaming *)
  assert (egoal1 : rename f (tCase ci p c brs)
                 = tCase ci (rename_predicate f p) (rename f c) (map (rename_branch f) brs))
    by reflexivity.
  (* the type of a match applies the motive to a COMPUTED spine *)
  assert (egoal3 : rename f (case_type predctx p indices c)
                 = case_type (case_predicate_context ci.(ci_ind) mdecl idecl
                                (rename_predicate f p))
                     (rename_predicate f p) (map (rename f) indices) (rename f c)).
  { rw /case_type rename_mkApps rename_app_spine /= eptm epctx map_app //. }
  assert (hskip : #|skipn 0 (get_proj c)| = context_assumptions br.(bcontext)).
  { rw skipn_0 /get_proj.
    exact (make_projections_case_branch_length ci.(ci_ind) mdecl idecl cdecl p br ptm
             ci_br c halpha). }
  assert (egoal2 : rename f (iota_red 0 p (get_proj c) br)
                 = iota_red 0 (rename_predicate f p)
                     (List.rev (make_projections ci_br (rename f c)
                        (rename_predicate f p).(pparams) (rename_predicate f p).(pindices) (rename_predicate f p).(puinst)
                        (rename_predicate f p).(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty'.1 cbty'.1))
                     (rename_branch f br)).
  { rw (rename_iota_red f p 0 (get_proj c) br hskip hclbctx).
    f_equal.
    rw /get_proj map_rev.
    rw (rename_make_projections_ctx f ci_br c p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
               (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1 hcbctxlen).
    rw ecbty //. }
  (* the two renamings the induction hypotheses are applied at *)
  assert (hrenpctx : renaming (shiftnP #|Γ ,,, predctx| P) Σ (Γ ,,, predctx)
                       (Δ ,,, rename_context f predctx) (shiftn #|predctx| f)).
  { split; [exact (wfl_ren wfpctx hf)|].
    eapply urenaming_ext.
    { now rw length_app -shiftnP_add. }
    { reflexivity. }
    apply urenaming_context. apply hf. }
  assert (hrencbty : renaming (shiftnP #|Γ ,,, cbty.1| P) Σ (Γ ,,, cbty.1)
                       (Δ ,,, rename_context f cbty.1) (shiftn #|cbty.1| f)).
  { split; [exact (wfl_ren hwfbrctx hf)|].
    eapply urenaming_ext.
    { now rw length_app -shiftnP_add. }
    { reflexivity. }
    apply urenaming_context. apply hf. }
  assert (hclcbty : is_closed_context (Γ ,,, cbty.1)).
  { pose proof (wfl_conj_impl Σ _ hwfbrctx (fun _ _ _ ht _ => ht)) as hwf.
    exact (wf_local_closed_context hwf). }
  assert (elift : rename (shiftn #|cbty.1| f)
                    (lift0 #|cbty.1| (case_type predctx p indices c))
                = lift0 #|cbty.1| (case_type (case_predicate_context ci.(ci_ind) mdecl idecl
                                                (rename_predicate f p))
                                     (rename_predicate f p) (map (rename f) indices)
                                     (rename f c))).
  { rw -egoal3.
    replace (shiftn #|cbty.1| f) with (shiftn (#|cbty.1| + 0) f)
      by now rw Nat.add_0_r.
    rw rename_shiftnk. now rw (rename_ext _ _ (shiftn0 f)). }
  rw egoal1 egoal2 egoal3.
  eapply conv_iota_irrel.
  + exact isdecl.
  + exact hindrel.
  + exact helim.
  + exact hfields.
  + specialize (iht _ _ _ hf). rw /= map_app in iht. exact iht.
  + pose proof (is_irrelevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hirr
                  (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)) as hirr'.
    rw /= map_app in hirr'. exact hirr'.
  + rw -epctx.
    cbn. relativize (shiftn #|p.(pcontext)| f).
    1: exact (ihret _ _ _ hrenpctx).
    rw /predctx case_predicate_context_length //.
  + exact (csc_rename isdecl Hside hf).
  + exact (cbt_rename isdecl wfp Hbrty hf).
  + rw -egoal3. exact (ihres _ _ _ hf).
  + exact hnthc.
  + rw nth_error_map hnthbr //.
  + rw -/ptm' -/cbty' ecbty. cbn [map_pair fst snd].
    rw -hcbtylen.
    replace #|rename_context f cbty.1| with #|cbty.1| by (now len).
    rw -elift.
    exact (ihconv _ _ _ hrencbty hclcbty).
  Unshelve. all: exact wfΣ.
Qed.

(** The fixpoint and cofixpoint cases of [typing_convSpec0_rename] differ
    only in the rule, the guard lemma and the [wf_*fixpoint] lemma, which are
    the arguments of these two scripts. *)
Ltac rename_fix_bodies f hbod mfix hren :=
  apply All_map; eapply All_impl; [exact hbod|];
  intros x Hx; unfold on_def_body in *;
  rw fix_context_length length_map /=;
  relativize (lift0 _ _);
  [ refine (lt_rename Hx _)
  | len; rw -{1}(Nat.add_0_r #|mfix|) rename_shiftnk;
    f_equal; apply (rename_ext _ _ (shiftn0 f)) ];
  rw rename_fix_context; exact hren.

Ltac rename_fix_context_renaming hf wfc mfix :=
  split; [exact (wfl_ren wfc hf)|];
  rw -(fix_context_length mfix);
  eapply urenaming_ext;
  [ now rw length_app -shiftnP_add | reflexivity | apply urenaming_context; apply hf ].

Ltac rename_fix_typing rule guard_rename wf_rename :=
  intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix P Δ f hf;
  cbn; eapply meta_conv; [eapply rule;
    [ apply wf_local_c_of_wf_local, hf
    | destruct hf as [hΔ hf]; eapply guard_rename; eauto
    | rw nth_error_map hdecl //
    | apply All_def_type_c_of; exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hmfixt
               (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl))
    | apply All_def_body_c_of; assert (hren : renaming (shiftnP #|Γ ,,, fix_context mfix| P) Σ (Γ ,,, fix_context mfix)
                       (Δ ,,, rename_context f (fix_context mfix)) (shiftn #|mfix| f))
        by rename_fix_context_renaming hf wffixctx mfix;
      rename_fix_bodies f hmfixb mfix hren
    | now eapply wf_rename ]
  | reflexivity ].

Ltac rename_fix_conv rule guard_rename wf_rename :=
  intros Γ  mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
    wf1 wf2 hmf P Δ f hf hΓ;
  assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hmf));
  assert (hdtype : All (fun d => on_free_vars (shiftnP #|Γ| xpred0) d.(dtype)) mfix)
    by (eapply All_impl; [exact hty1|]; intros d hd;
        destruct hd as [_ (s & hs & _)]; exact (subject_is_open_term hs.1));
  assert (hfc : is_closed_context (Γ ,,, fix_context mfix))
    by exact (fix_context_closed _ _ _ down_closedP_xpred0 hΓ hdtype);
  assert (hren : renaming (shiftnP #|Γ ,,, fix_context mfix| P) Σ (Γ ,,, fix_context mfix)
                   (Δ ,,, rename_context f (fix_context mfix)) (shiftn #|mfix| f))
    by rename_fix_context_renaming hf wfc1 mfix;
  assert (hren' : renaming (shiftnP #|Γ ,,, fix_context mfix'| P) Σ (Γ ,,, fix_context mfix')
                    (Δ ,,, rename_context f (fix_context mfix')) (shiftn #|mfix'| f))
    by rename_fix_context_renaming hf wfc2 mfix';
  cbn; change (rename f (dtype decl))
    with (dtype (map_def (rename f) (rename (shiftn #|mfix| f)) decl));
  eapply rule;
  [ rw nth_error_map hnth //
  | apply hf
  | eapply guard_rename; try exact wfΣ; [apply hf|exact g1]
  | eapply guard_rename; try exact wfΣ; [apply hf|exact g2]
  | exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty1
             (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl))
  | rename_fix_bodies f hbod1 mfix hren
  | exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty2
             (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl))
  | rename_fix_bodies f hbod2 mfix' hren'
  | now eapply wf_rename
  | now eapply wf_rename
  | unfold conv_mfixpoint; apply All2_map;
    eapply All2_impl; [exact hmf|];
    (* a definition records the sort of its type, so the comparison shares
       that sort instead of quantifying one *)
    cbn; intros d d' [[cty icty] [[cbod icbod] [hrarg [hname hsort]]]];
    repeat split;
    [ exact (icty _ _ _ hf hΓ)
    | rw hlen rename_fix_context;
      specialize (icbod _ _ _ hren hfc);
      relativize (lift0 _ _); [exact icbod|];
      len; rw -{1}(Nat.add_0_r #|mfix|) rename_shiftnk;
      f_equal; apply (rename_ext _ _ (shiftn0 f))
    | exact (unbox hrarg) | exact (unbox hname) | exact (unbox hsort) ] ].

(** Renaming commutes with the type of a primitive value: a scalar's type is a
    constant and an array's type applies the array constant to the element
    type, under closed sorts. *)
Lemma rename_prim_type f p c :
  rename f (prim_type p c) = prim_type (map_prim (rename f) p) c.
Proof. destruct p as [? []]; reflexivity. Qed.

Lemma typing_convSpec0_rename :
  (forall Γ t A, Σ ⨾ Γ ⊢ t : A -> rename_typing_pred Γ t A)
  × (forall Γ  t u A, @convSpec0 cf gc typing Σ Γ  t u A -> rename_conv_pred Γ  t u A).
Proof.
  apply (typing_convSpec0_ind Σ rename_typing_pred rename_conv_pred).

  (* ---------------------------------------------------------------- *)
  (* T1. type_Rel *)
  - intros Γ n decl wfΓ isdecl P Δ f [hΔ hf].
    eapply hf in isdecl as h.
    2:{ rw /shiftnP. eapply nth_error_Some_length in isdecl. now nat_compare_specs. }
    destruct h as [decl' [isdecl' [? [h1 h2]]]].
    rw lift0_rename rename_compose h1 -lift0_rename.
    eapply type_Rel; [apply wf_local_c_of_wf_local|]; eassumption.

  (* T2. type_Sort *)
  - intros Γ s wfΓ hs P Δ f [hΔ hf].
    cbn. constructor; [apply wf_local_c_of_wf_local|]; assumption.

  (* T3. type_Prod *)
  - intros Γ na A B s1 s2 X hB ihB P Δ f hf.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f A) s1))
      by exact (lt_rename (j := j_vass_s na A s1) X hf).
    cbn. econstructor; tea.
    eapply ihB.
    eapply renaming_extP. { now rw -(shiftnP_add 1). }
    eapply renaming_vass. 2: eassumption.
    constructor.
    + apply hf.
    + exact HA.

  (* T4. type_Lambda: the node records the sorts of its domain and codomain,
     and the codomain is typed as well as the body *)
  - intros Γ na A t B s1 s2 X hB ihB ht iht P Δ f hf.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f A) s1))
      by exact (lt_rename (j := j_vass_s na A s1) X hf).
    assert (hren : renaming (shiftnP 1 (shiftnP #|Γ| P)) Σ (Γ ,, vass na s1 A)
                     (Δ ,, vass na s1 (rename f A)) (shiftn 1 f)).
    { eapply renaming_vass. 2: eassumption.
      constructor.
      + apply hf.
      + exact HA. }
    cbn. econstructor; tea.
    + eapply ihB. eapply renaming_extP. { now rw -(shiftnP_add 1). } exact hren.
    + eapply iht. eapply renaming_extP. { now rw -(shiftnP_add 1). } exact hren.

  (* T5. type_LetIn.  The let is typed by its zeta reduct, so the conclusion
     type is a substitution; the declaration records the sort, and the body's
     type is sorted beside the body, as the codomain is at T4. *)
  - intros Γ na b B t A s sA X hA ihA ht iht P Δ f hf.
    assert (HA : lift_typing0 (typing Σ Δ)
                   (Judge (Some (rename f b)) (rename f B) (Some s)
                      (Some na.(binder_relevance))))
      by exact (lt_rename (j := Judge (Some b) B (Some s) (Some na.(binder_relevance))) X hf).
    assert (hren : renaming (shiftnP 1 (shiftnP #|Γ| P)) Σ (Γ ,, vdef na s b B)
                     (Δ ,, vdef na s (rename f b) (rename f B)) (shiftn 1 f)).
    { eapply renaming_vdef. 2: eassumption.
      constructor; [apply hf|].
      exact HA. }
    cbn. eapply meta_conv.
    + econstructor; tea.
      * eapply ihA. eapply renaming_extP. { now rw -(shiftnP_add 1). } exact hren.
      * eapply iht. eapply renaming_extP. { now rw -(shiftnP_add 1). } exact hren.
    + now rw rename_subst10.

  (* T6. type_App.  The domain's premise is the BINDER's judgement, which is
     what rebuilds the context the codomain is typed in. *)
  - intros Γ t na A B sA sB u X hB ihB ht iht hu ihu P Δ f hf.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f A) sA))
      by exact (lt_rename (j := j_vass_s na A sA) X hf).
    cbn. eapply meta_conv.
    + eapply type_App.
      * exact HA.
      * eapply ihB.
        eapply renaming_extP. { now rw -(shiftnP_add 1). }
        eapply renaming_vass. 2: eassumption.
        constructor; [apply hf|exact HA].
      * eapply iht; eassumption.
      * eapply ihu; eassumption.
    + now rw rename_subst10.

  (* T7. type_Const *)
  - intros Γ cst u decl wfΓ isdecl hcons P Δ f [hΔ hf].
    cbn. eapply meta_conv.
    + constructor; [apply wf_local_c_of_wf_local|..]; eassumption.
    + rw rename_subst_instance. f_equal.
      rw rename_closed. 2: reflexivity.
      eapply declared_constant_closed_type; eassumption.

  (* T8. type_Ind.  A saturated node: its type is the declared SORT, which a
     renaming leaves alone, and the rule walks the node's arguments along the
     declaration's telescope, which is closed for the same reason. *)
  - intros Γ ind u args mdecl idecl wfΓ isdecl hcons ind_inst P Δ f hf.
    cbn. econstructor; [apply wf_local_c_of_wf_local, hf|exact isdecl|exact hcons|].
    revert ind_inst. rw /ind_telescope.
    rw -{2}[subst_instance _ _](rename_closedn_ctx f 0).
    { pose proof (declared_inductive_closed_pars_indices isdecl).
      now rw closedn_subst_instance_context. }
    rw rename_context_telescope rename_telescope_shiftn0.
    intro c. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c (fun t T _ ht => ht _ _ _ hf)
                      eq_refl (rename_telescope_cons f)
                      (fun a Ξ => rename_subst_telescope f [a] Ξ)).

  (* T9. type_Construct.  The node's type is a function of its arguments, and
     the walk that fills the constructor's telescope is a premise. *)
  - intros Γ ind i u args mdecl idecl cdecl wfΓ isdecl hcons ctxi P Δ f hf.
    assert (hlen : #|args| = context_assumptions (cstr_telescope ind mdecl cdecl u)).
    { rw (ctx_inst_length ctxi). now rw context_assumptions_rev. }
    rw (rename_cstr_node_type f isdecl hlen). cbn.
    econstructor; [apply wf_local_c_of_wf_local, hf|exact isdecl|exact hcons|].
    revert ctxi.
    rw -{2}[cstr_telescope _ _ _ _](rename_closedn_ctx f 0).
    { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
      - rw closedn_subst_instance_context.
        exact (declared_inductive_closed_params isdecl).
      - rw closedn_subst_instance_context. len.
        exact (declared_constructor_closed_args isdecl). }
    rw rename_context_telescope rename_telescope_shiftn0.
    intro c. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c (fun t T _ ht => ht _ _ _ hf)
                      eq_refl (rename_telescope_cons f)
                      (fun a Ξ => rename_subst_telescope f [a] Ξ)).

  (* T10. type_Case *)
  - intros Γ ci p c brs indices ps mdecl idecl predctx ptm isdecl Hpret IHpret Hc IHc
      Hside Hbrty Hres IHres P Δ f hf.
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
      { now rw length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    simpl.
    (* the type of a match applies the motive to a COMPUTED spine *)
    rw /predctx (rename_case_type (ci := ci) f isdecl wfp).
    rw -/predctx.
    eapply type_Case.
    + exact isdecl.
    + rw -epctx.
      cbn. relativize (shiftn #|p.(pcontext)| f).
      1: exact (IHpret _ _ _ hrenpctx).
      rw /predctx case_predicate_context_length //.
    + specialize (IHc _ _ _ hf). rw /= map_app in IHc. exact IHc.
    + apply case_side_conditions_c_of; exact (csc_rename isdecl Hside hf).
    + apply case_branch_typing_c_of; exact (cbt_rename isdecl wfp Hbrty hf).
    + rw -/predctx -(rename_case_type (ci := ci) f isdecl wfp).
      exact (IHres _ _ _ hf).

  (* T11. type_Proj *)
  - intros Γ pr c u mdecl idecl cdecl pdecl args sp isdecl cu hc ihc e hpars hs
      ihs hcompat P Δ f hf.
    (* the conclusion type commutes with the renaming; the rule's sort premise
       is transported by the same equation *)
    assert (e0 : rename f (subst0 (c :: List.rev args) (proj_type pdecl)@[u])
               = subst0 (rename f c :: List.rev (map (rename f) args))
                   (proj_type pdecl)@[u]).
    { rw rename_subst0. cbn. rw map_rev. f_equal.
      rw rename_subst_instance. f_equal.
      rw rename_closedn. 2: reflexivity.
      eapply declared_projection_closed_type in isdecl.
      rw List.length_rev. rw e. assumption. }
    cbn. eapply meta_conv.
    + econstructor.
      * eassumption.
      * (* the instance the node records is declared, and renaming does not
           touch it *)
        exact cu.
      * (* the scrutinee's type is a fully applied NODE *)
        exact (ihc _ _ _ hf).
      * rw length_map. assumption.
      * (* the node's parameters, walked down the declared ones, which are
           closed and so are left alone by the renaming *)
        revert hpars.
        rw -{2}[subst_instance _ _](rename_closedn_ctx f 0).
        { rw closedn_subst_instance_context.
          exact (declared_inductive_closed_params (proj1 (proj1 isdecl))). }
        rw rename_context_telescope rename_telescope_shiftn0.
        intro c0. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c0
                           (fun t T _ ht => ht _ _ _ hf)
                           eq_refl (rename_telescope_cons f)
                           (fun a Ξ => rename_subst_telescope f [a] Ξ)).
      * specialize (ihs _ _ _ hf). cbn in ihs. rw e0 in ihs. exact ihs.
      * exact hcompat.
    + exact (eq_sym e0).

  (* T12. type_Fix *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix hobs P Δ f hf.
    cbn. eapply meta_conv.
    + eapply type_Fix.
      * apply wf_local_c_of_wf_local, hf.
      * destruct hf as [hΔ hf]; eapply fix_guard_rename; eauto.
      * rw nth_error_map hdecl //.
      * apply All_def_type_c_of.
        exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hmfixt
                 (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)).
      * apply All_def_body_c_of, All_map. eapply All_impl; [exact hmfixb|].
        intros x Hx. unfold on_def_body in *.
        rw fix_context_length length_map /=.
        relativize (lift0 _ _).
        1: refine (lt_rename Hx _).
        2:{ len. rw -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
            f_equal. apply (rename_ext _ _ (shiftn0 f)). }
        rw rename_fix_context.
        split; [exact (wfl_ren wffixctx hf)|].
        rw -(fix_context_length mfix).
        eapply urenaming_ext.
        { now rw length_app -shiftnP_add. }
        { reflexivity. }
        apply urenaming_context. apply hf.
      * now eapply rename_wf_fixpoint.
      * eapply (fix_obligations_All_rename Σ wfΣ Γ mfix f guard hobs); [|obligations_typed].
        intros ob [[_ ih] [_ ihs]]. cbv beta delta [on_obligation]. rw ob_lambda_rename ob_pi_rename ob_pi_sort_inst.
        exact (ih _ _ _ hf, ihs _ _ _ hf).
    + reflexivity.

  (* T13. type_CoFix *)
  - rename_fix_typing type_CoFix cofix_guard_rename rename_wf_cofixpoint.

  (* T13b. type_Prim *)
  - intros Γ p prim_ty cdecl wfΓ hprim hdecl hinv hp P Δ f hf.
    cbn. rw rename_prim_type. eapply type_Prim.
    + apply wf_local_c_of_wf_local, hf.
    + now rw prim_val_tag_map.
    + exact hdecl.
    + now rw prim_val_tag_map.
    + exact (prim_hyps_conj_map Σ _ (Δ := Δ) hp
               (fun t T _ ht => ht _ _ _ hf) (fun s => eq_refl) (fun u hu => hu)).

  (* T14. type_Conv *)
  - intros Γ t A B s ht iht hB ihB cum icum P Δ f hf.
    eapply type_Conv.
    + eapply iht; tea.
    + exact (ihB _ _ _ hf).
    + exact (icum _ _ _ hf (wf_local_closed_context (typing_wf_local ht))).

  (* T15-T17. the lift rules *)
  - intros Γ A s s' hA ihA hws hle P Δ f hf.
    cbn. eapply type_Up; [exact (ihA _ _ _ hf)|exact hws|exact hle].
  - intros Γ t A s s' ht iht hA ihA hws hle P Δ f hf.
    cbn. eapply type_Raise; [exact (iht _ _ _ hf)|exact (ihA _ _ _ hf)|exact hws|exact hle].
  - intros Γ t A s s' ht iht hA ihA hws hle P Δ f hf.
    eapply type_Lower; [exact (iht _ _ _ hf)|exact (ihA _ _ _ hf)|exact hws|exact hle].
  (* T18. type_UpA *)
  - intros Γ na sA sB A B s s' sT sU g wfΓ hg ihg hT ihT hc hrel hws hle hU ihU P Δ f hf.
    have ihU' := ihU _ _ _ hf. rw rename_arity_up in ihU'.
    have ihg' := ihg _ _ _ hf. cbn in ihg'.
    have ihT' := ihT _ _ _ hf. cbn in ihT'.
    rw rename_arity_up. cbn. cbn in ihU'.
    eapply type_UpA; [exact ihg'|exact ihT'|now rw rename_arity_concl
      |change (is_true (arity_relevant (rename f (tProd na sA sB A B)))); now rw rename_arity_relevant|exact hws|exact hle|exact ihU'].

  (* ---------------------------------------------------------------- *)
  (* T18. type_Nat: local renaming leaves its named global family unchanged. *)
  - intros Γ key value md view wfΓ found P Δ f hf.
    cbn. eapply type_Nat with (view := view);[exact hf.1|exact found].

  (* T19. type_Str: renaming maps the expansion and keeps its shape. *)
  - intros Γ n p e wfΓ he ihe hg hea P Δ f hf.
    rw string_type_rename.
    pose proof (ihe _ _ _ hf) as h'. rw string_type_rename in h'.
    cbn [rename]. eapply type_Str;[exact h'|exact hg|exact (string_shape_rename f n p e hea)].

  (* C1. conv_Trans *)
  - intros Γ  t u v A hclΓ c1 ic1 c2 ic2 P Δ f hf hΓ.
    eapply conv_Trans.
    + exact (wf_local_closed_context (Σ := Σ) (fst hf)).
    + exact (ic1 _ _ _ hf hΓ).
    + exact (ic2 _ _ _ hf hΓ).

  (* C2. conv_Sym *)
  - intros Γ  t u A c ic P Δ f hf hΓ.
    eapply conv_Sym. exact (ic _ _ _ hf hΓ).

  (* C3. conv_Refl *)
  - intros Γ  t A ht iht P Δ f hf hΓ.
    eapply conv_Refl. exact (iht _ _ _ hf).

  (* C4. conv_Conv *)
  - intros Γ  t u A B s c1 ic1 hB ihB c2 ic2 P Δ f hf hΓ.
    eapply conv_Conv.
    + exact (ic1 _ _ _ hf hΓ).
    + exact (ihB _ _ _ hf).
    + exact (ic2 _ _ _ hf hΓ).

  (* C5. conv_Ind.  A saturated node: its type is the declared SORT, which the
     renaming leaves alone, and the rule compares the two argument lists along
     the declaration's telescope, which is closed. *)
  - intros Γ  i u u' args args' mdecl idecl wfΓ hdecl cu cu' hcmp hargs
      P Δ f hf hΓ.
    cbn. eapply conv_Ind; tea.
    + apply hf.
    + revert hargs. rw /ind_telescope.
      rw -{2}[subst_instance _ _](rename_closedn_ctx f 0).
      { pose proof (declared_inductive_closed_pars_indices hdecl).
        now rw closedn_subst_instance_context. }
      rw rename_context_telescope rename_telescope_shiftn0.
      intro c. exact (conv_ctx_inst_conj_map Σ _ (Δ := Δ)
                        (Q := fun Δ' => convSpec0 typing Σ Δ' )
                        c (fun t u0 A _ hc => hc _ _ _ hf hΓ)
                        eq_refl (rename_telescope_cons f)
                        (fun a Ξ => rename_subst_telescope f [a] Ξ)).

  (* C6. conv_Construct.  Same, with the node's type a function of the LEFT
     argument list. *)
  - intros Γ  i k u u' args args' mdecl idecl cdecl wfΓ hdecl cu cu' hcmp hargs
      P Δ f hf hΓ.
    assert (hlen : #|args| = context_assumptions (cstr_telescope i mdecl cdecl u)).
    { rw (conv_ctx_inst_length hargs). now rw context_assumptions_rev. }
    rw (rename_cstr_node_type f hdecl hlen). cbn.
    eapply conv_Construct; tea.
    + apply hf.
    + revert hargs.
      rw -{2}[cstr_telescope _ _ _ _](rename_closedn_ctx f 0).
      { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
        - rw closedn_subst_instance_context.
          exact (declared_inductive_closed_params hdecl).
        - rw closedn_subst_instance_context. len.
          exact (declared_constructor_closed_args hdecl). }
      rw rename_context_telescope rename_telescope_shiftn0.
      intro c. exact (conv_ctx_inst_conj_map Σ _ (Δ := Δ)
                        (Q := fun Δ' => convSpec0 typing Σ Δ' )
                        c (fun t u0 A _ hc => hc _ _ _ hf hΓ)
                        eq_refl (rename_telescope_cons f)
                        (fun a Ξ => rename_subst_telescope f [a] Ξ)).

  (* C7. conv_Sort *)
  - intros Γ  s s' wfΓ hs hs' hcmp P Δ f hf hΓ.
    cbn. eapply conv_Sort; tea. apply hf.

  (* C8. conv_Const *)
  - intros Γ  c decl u u' wfΓ hdecl cu cu' hcmp P Δ f hf hΓ.
    assert (e : rename f (cst_type decl)@[u] = (cst_type decl)@[u]).
    { rw rename_subst_instance. f_equal. apply rename_closed.
      eapply declared_constant_closed_type; eassumption. }
    cbn. rw e. eapply conv_Const; tea. apply hf.

  (* C9. conv_App.  Each field the node duplicates is compared, and the
     binder's judgement is what rebuilds the context the codomains live in. *)
  - intros Γ  na na' t t' u u' A A' B B' sA sA' sB sB' eqna esA wsA esB wsB X cA icA cB icB ct ict cu icu
      P Δ f hf hΓ.
    destruct (convSpec0_is_open hΓ cA) as [hA [hA' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na sA A))
      by now apply on_free_vars_ctx_snoc_ass.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f A) sA))
      by exact (lt_rename (j := j_vass_s na A sA) X hf).
    cbn. rw rename_subst10. eapply conv_App; tea.
    + exact (icA _ _ _ hf hΓ).
    + eapply icB; [|exact hΓ'].
      eapply renaming_extP. { now rw -(shiftnP_add 1). }
      eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|exact HA].
    + exact (ict _ _ _ hf hΓ).
    + exact (icu _ _ _ hf hΓ).

  (* C10. conv_Lambda: an annotated lambda records its codomain, so the
     codomains are compared as well as the bodies. *)
  - intros Γ  na na' ty ty' codom codom' s s' s2 s2' t t' eqna es ws es2 ws2 X cty icty ccod iccod
           ct ict P Δ f hf hΓ.
    destruct (convSpec0_is_open hΓ cty) as [hty [hty' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na s ty))
      by now apply on_free_vars_ctx_snoc_ass.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f ty) s))
      by exact (lt_rename (j := j_vass_s na ty s) X hf).
    assert (hren : renaming (shiftnP 1 (shiftnP #|Γ| P)) Σ (Γ ,, vass na s ty)
                     (Δ ,, vass na s (rename f ty)) (shiftn 1 f)).
    { eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|exact HA]. }
    cbn. eapply conv_Lambda; tea.
    + exact (icty _ _ _ hf hΓ).
    + eapply iccod; [|exact hΓ'].
      eapply renaming_extP. { now rw -(shiftnP_add 1). } exact hren.
    + eapply ict; [|exact hΓ'].
      eapply renaming_extP. { now rw -(shiftnP_add 1). } exact hren.

  (* C11. conv_Prod *)
  - intros Γ  na na' a a' b b' s1 s1' s2 s2' eqna es1 ws1 es2 ws2 X c1 ic1 c2 ic2 P Δ f hf hΓ.
    destruct (convSpec0_is_open hΓ c1) as [ha [ha' _]].
    assert (hΓ' : is_closed_context (Γ ,, vass na s1 a))
      by now apply on_free_vars_ctx_snoc_ass.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f a) s1))
      by exact (lt_rename (j := j_vass_s na a s1) X hf).
    cbn. eapply conv_Prod; tea.
    + exact (ic1 _ _ _ hf hΓ).
    + eapply ic2; [|exact hΓ'].
      eapply renaming_extP. { now rw -(shiftnP_add 1). }
      eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|exact HA].

  (* C12. conv_LetIn *)
  - intros Γ  na na' t t' ty ty' codom codom' s s' s2 u u' eqna es ws X c1 ic1 c2 ic2
           hcod ihcod c3 ic3 P Δ f hf hΓ.
    destruct (convSpec0_is_open hΓ c1) as [ht [ht' hty]].
    assert (hΓ' : is_closed_context (Γ ,, vdef na s t ty))
      by now apply on_free_vars_ctx_snoc_def.
    assert (HA : lift_typing0 (typing Σ Δ)
                   (Judge (Some (rename f t)) (rename f ty) (Some s) (Some na.(binder_relevance))))
      by exact (lt_rename (j := Judge (Some t) ty (Some s) (Some na.(binder_relevance))) X hf).
    cbn. rw rename_subst10. eapply conv_LetIn; tea.
    + exact (ic1 _ _ _ hf hΓ).
    + exact (ic2 _ _ _ hf hΓ).
    + (* the let's own type is COMPARED as well, so this premise is a
         conversion under the binder *)
      eapply ihcod; [|exact hΓ'].
      eapply renaming_extP. { now rw -(shiftnP_add 1). }
      eapply renaming_vdef. 2: exact hf.
      constructor; [apply hf|exact HA].
    + eapply ic3; [|exact hΓ'].
      eapply renaming_extP. { now rw -(shiftnP_add 1). }
      eapply renaming_vdef. 2: exact hf.
      constructor; [apply hf|exact HA].

  (* C13. conv_Case *)
  - intros Γ  ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm' isdecl hsort
      hret ihret Hside Hbrty hres ihres hret' ihret' Hside' Hbrty'
      hp hcc ihcc hbrs hright ihrigh P Δ f hf hΓ.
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
                 = PCUICCases.inst_case_predicate_context p)
      by exact (case_predicate_context_eq conv_pctx).
    (* openness of the pieces of the [tCase] node *)
    destruct (convSpec0_is_open hΓ hcc) as [hcopen [hc'open hind]].
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
    { move: hind. cbn. trivial. }
    rw forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    destruct (case_open_facts_typing hΓ isdecl hret (csc_strip Hside) (cbt_strip Hbrty) hpars)
      as [hpctx [hpreturn [hbrsf [hpctxof' hpctxlen]]]].
    assert (hpctxof : on_free_vars_ctx (closedP #|p.(pparams)| xpredT) p.(pcontext)).
    { now rw test_context_k_closed_on_free_vars_ctx in hpctx. }
    (* the per-branch facts, transported from the [case_branch_typing] record *)
    assert (Allbr : All (fun br =>
              ((All_local_env (lift_typing1
                  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × rename_typing_pred Γ' t T)%type))
                  (Γ ,,, inst_case_branch_context p br))
               × Box (on_free_vars_ctx (closedP #|p.(pparams)| xpredT) br.(bcontext)))%type) brs).
    { eapply All_prod.
      - eapply All2i_All_right; [exact Hbrs|].
        intros i cdecl br (eqbctx & wfbrctx & _ & _).
        rw -(case_branch_context_eq (p := p) eqbctx).
        exact wfbrctx.
      - eapply All_impl; [exact (forallb_All_box _ _ hbrsf)|].
        intros br [h]. apply box. move/andP: h => [] h1 _.
        now rw test_context_k_closed_on_free_vars_ctx in h1. }
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (hrenpctx : renaming (shiftnP #|Γ ,,, predctx| P) Σ (Γ ,,, predctx)
                         (Δ ,,, rename_context f predctx) (shiftn #|predctx| f)).
    { split; [exact (wfl_ren wfpctx hf)|].
      eapply urenaming_ext.
      { now rw length_app -shiftnP_add. }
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
      { now rw length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    simpl.
    (* the type of a match applies the motive to a COMPUTED spine *)
    rw /predctx (rename_case_type (ci := ci) f isdecl wfp).
    rw -/predctx.
    eapply conv_Case.
    + exact isdecl.
    + exact hsort.
    + rw -epctx.
      cbn. relativize (shiftn #|p.(pcontext)| f).
      1: exact (ihret _ _ _ hrenpctx).
      rw /predctx case_predicate_context_length //.
    + exact (csc_rename isdecl Hside hf).
    + exact (cbt_rename isdecl wfp Hbrty hf).
    + specialize (ihres _ _ _ hf).
      rw /predctx (rename_case_type (ci := ci) f isdecl wfp) in ihres.
      exact ihres.
    + (* the [p'] mirror of the return type judgement *)
      rw -epctx'.
      cbn. relativize (shiftn #|p'.(pcontext)| f).
      1: exact (ihret' _ _ _ hrenpctx').
      rw /predctx2 case_predicate_context_length //.
    + exact (csc_rename isdecl Hside' hf).
    + exact (cbt_rename isdecl wfp' Hbrty' hf).
    + (* conv_predicate *)
      destruct hp as [hpars3 [huniv [hpctxeq [hpret ihpret]]]].
      assert (hlenp : #|p.(pcontext)| = #|p'.(pcontext)|) by exact (All2_length hpctxeq).
      refine (_, (huniv, (hpctxeq, _))).
      * cbn. rw -!map_app.
        rw /ind_telescope.
        rw -[subst_instance _ _](rename_closedn_ctx f 0).
        { pose proof (declared_inductive_closed_pars_indices isdecl).
          now rw closedn_subst_instance_context. }
        rw rename_context_telescope.
        rw rename_telescope_shiftn0.
        exact (conv_ctx_inst_conj_map Σ _ (Δ := Δ)
                 (Q := fun Δ' => convSpec0 typing Σ Δ' )
                 hpars3 (fun t u A _ hc => hc _ _ _ hf hΓ)
                 eq_refl (rename_telescope_cons f)
                 (fun a Ξ => rename_subst_telescope f [a] Ξ)).
      * assert (wficp : All_local_env (lift_typing1
                  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × rename_typing_pred Γ' t T)%type))
                  (Γ ,,, PCUICCases.inst_case_predicate_context p))
          by (rw -hpeq; exact wfpctx).
        assert (hcl2 : is_closed_context (Γ ,,, PCUICCases.inst_case_predicate_context p))
          by exact (wf_local_closed_context (Σ := Σ)
                      (wfl_conj_impl Σ _ wficp (fun _ _ _ ht _ => ht))).
        assert (hren2 : renaming (shiftnP #|Γ ,,, PCUICCases.inst_case_predicate_context p| P) Σ
                          (Γ ,,, PCUICCases.inst_case_predicate_context p)
                          (Δ ,,, rename_context f (PCUICCases.inst_case_predicate_context p))
                          (shiftn #|PCUICCases.inst_case_predicate_context p| f)).
        { split; [exact (wfl_ren wficp hf)|].
          eapply urenaming_ext.
          { now rw length_app -shiftnP_add. }
          { reflexivity. }
          apply urenaming_context. apply hf. }
        specialize (ihpret _ _ _ hren2 hcl2).
        rw inst_case_predicate_context_length in ihpret.
        rw (inst_case_predicate_context_rename f p hpctxof).
        cbn. rw -hlenp. exact ihpret.
    + specialize (ihcc _ _ _ hf hΓ). rw /= map_app in ihcc. exact ihcc.
    + (* conv_branches *)
      exact (conv_branches_rename Allbr hbrs hf).
    + specialize (ihrigh _ _ _ hf). cbn in ihrigh.
      rw (rename_case_type (ci := ci) f isdecl wfp) in ihrigh.
      exact ihrigh.

  (* C14. conv_Proj.  The node's parameters are duplicated data, so the rule
     walks the two lists along the declared parameters, which are closed. *)
  - intros Γ  pr c c' u u' mdecl idecl cdecl pdecl args args' sp sp' isdecl
      esp wsp eui cu cu' hlen hps ihps hargs cc icc hcompat P Δ f hf hΓ.
    cbn.
    assert (e : rename f (subst0 (c :: List.rev args) (proj_type pdecl)@[u])
              = subst0 (rename f c :: List.rev (map (rename f) args)) (proj_type pdecl)@[u]).
    { rw rename_subst0. cbn. rw map_rev. f_equal.
      rw rename_subst_instance. f_equal.
      rw rename_closedn. 2: reflexivity.
      eapply declared_projection_closed_type in isdecl.
      rw List.length_rev. rw hlen. assumption. }
    rw e. eapply conv_Proj; tea.
    + rw length_map. assumption.
    + (* the conclusion type's sort, transported by the typing induction
         hypothesis the same way the conclusion type itself is *)
      specialize (ihps _ _ _ hf). rw e in ihps. exact ihps.
    + revert hargs.
      rw -{2}[subst_instance _ _](rename_closedn_ctx f 0).
      { rw closedn_subst_instance_context.
        exact (declared_inductive_closed_params isdecl). }
      rw rename_context_telescope rename_telescope_shiftn0.
      intro c0. exact (conv_ctx_inst_conj_map Σ _ (Δ := Δ)
                         (Q := fun Δ' => convSpec0 typing Σ Δ' )
                         c0 (fun t u0 A _ hc => hc _ _ _ hf hΓ)
                         eq_refl (rename_telescope_cons f)
                         (fun a Ξ => rename_subst_telescope f [a] Ξ)).
    + exact (icc _ _ _ hf hΓ).

  (* C15. conv_Fix *)
  - intros Γ  mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
      wf1 wf2 hmf hob1 hob2 P Δ f hf hΓ.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hmf)).
    assert (hdtype : All (fun d => on_free_vars (shiftnP #|Γ| xpred0) d.(dtype)) mfix).
    { eapply All_impl; [exact hty1|]. intros d hd.
      destruct hd as [_ (s & hs & _)]. exact (subject_is_open_term hs.1). }
    assert (hfc : is_closed_context (Γ ,,, fix_context mfix))
      by exact (fix_context_closed _ _ _ down_closedP_xpred0 hΓ hdtype).
    assert (hren : renaming (shiftnP #|Γ ,,, fix_context mfix| P) Σ (Γ ,,, fix_context mfix)
                     (Δ ,,, rename_context f (fix_context mfix)) (shiftn #|mfix| f)).
    { split; [exact (wfl_ren wfc1 hf)|].
      rw -(fix_context_length mfix).
      eapply urenaming_ext.
      { now rw length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    assert (hren' : renaming (shiftnP #|Γ ,,, fix_context mfix'| P) Σ (Γ ,,, fix_context mfix')
                      (Δ ,,, rename_context f (fix_context mfix')) (shiftn #|mfix'| f)).
    { split; [exact (wfl_ren wfc2 hf)|].
      rw -(fix_context_length mfix').
      eapply urenaming_ext.
      { now rw length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    cbn. change (rename f (dtype decl))
      with (dtype (map_def (rename f) (rename (shiftn #|mfix| f)) decl)).
    eapply conv_Fix.
    + rw nth_error_map hnth //.
    + apply hf.
    + eapply (guard_rename Fix _ _ (wfΣ := wfΣ)); [apply hf|exact g1].
    + eapply (guard_rename Fix _ _ (wfΣ := wfΣ)); [apply hf|exact g2].
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty1
               (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hbod1|].
      intros x Hx. unfold on_def_body in *.
      rw fix_context_length length_map /=.
      relativize (lift0 _ _).
      1: refine (lt_rename Hx _).
      2:{ len. rw -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
          f_equal. apply (rename_ext _ _ (shiftn0 f)). }
      rw rename_fix_context. exact hren.
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hty2
               (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hbod2|].
      intros x Hx. unfold on_def_body in *.
      rw fix_context_length length_map /=.
      relativize (lift0 _ _).
      1: refine (lt_rename Hx _).
      2:{ len. rw -{1}(Nat.add_0_r #|mfix'|) rename_shiftnk.
          f_equal. apply (rename_ext _ _ (shiftn0 f)). }
      rw rename_fix_context. exact hren'.
    + now eapply rename_wf_fixpoint.
    + now eapply rename_wf_fixpoint.
    + unfold conv_mfixpoint. apply All2_map.
      eapply All2_impl; [exact hmf|].
      (* a definition records the sort of its type, so the comparison shares
         that sort instead of quantifying one *)
      cbn. intros d d' [[cty icty] [[cbod icbod] [hrarg [hname hsort]]]].
      repeat split.
      * exact (icty _ _ _ hf hΓ).
      * rw hlen rename_fix_context.
        specialize (icbod _ _ _ hren hfc).
        relativize (lift0 _ _); [exact icbod|].
        len. rw -{1}(Nat.add_0_r #|mfix|) rename_shiftnk.
        f_equal. apply (rename_ext _ _ (shiftn0 f)).
      * exact (unbox hrarg).
      * exact (unbox hname).
      * exact (unbox hsort).
    + eapply (fix_obligations_All_rename Σ wfΣ Γ mfix f g1 hob1); [|obligations_typed].
      intros ob [[_ ih] [_ ihs]]. cbv beta delta [on_obligation]. rw ob_lambda_rename ob_pi_rename ob_pi_sort_inst. exact (ih _ _ _ hf, ihs _ _ _ hf).
    + eapply (fix_obligations_All_rename Σ wfΣ Γ mfix' f g2 hob2); [|obligations_typed].
      intros ob [[_ ih] [_ ihs]]. cbv beta delta [on_obligation]. rw ob_lambda_rename ob_pi_rename ob_pi_sort_inst. exact (ih _ _ _ hf, ihs _ _ _ hf).

  (* C16. conv_CoFix *)
  - rename_fix_conv conv_CoFix cofix_guard_rename rename_wf_cofixpoint.

  (* C16b. conv_Prim *)
  - intros Γ  p p' prim_ty cdecl wfΓ hprim hdecl hinv hp hp' hps P Δ f hf hΓ.
    cbn. rw rename_prim_type. eapply conv_Prim.
    + apply hf.
    + now rw prim_val_tag_map.
    + exact hdecl.
    + now rw prim_val_tag_map.
    + exact (prim_hyps_conj_map Σ _ (Δ := Δ) hp
               (fun t T _ ht => ht _ _ _ hf) (fun s => eq_refl) (fun u hu => hu)).
    + exact (prim_hyps_conj_map Σ _ (Δ := Δ) hp'
               (fun t T _ ht => ht _ _ _ hf) (fun s => eq_refl) (fun u hu => hu)).
    + destruct hps as [i|fl|st|a a' hu [_ ihty] [_ ihdef] hvals].
      1-3: constructor.
      constructor.
      * exact hu.
      * exact (ihty _ _ _ hf hΓ).
      * exact (ihdef _ _ _ hf hΓ).
      * apply All2_map. eapply All2_impl; [exact hvals|].
        intros x y [_ ih]. exact (ih _ _ _ hf hΓ).

  (* C17. conv_beta *)
  - intros Γ  na A t a B sA sB na' A' B' sA' sB' X hB ihB ht iht ha iha hl ihl P Δ f hf hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f A) sA))
      by exact (lt_rename (j := j_vass_s na A sA) X hf).
    assert (hren : renaming (shiftnP 1 (shiftnP #|Γ| P)) Σ (Γ ,, vass na sA A)
                     (Δ ,, vass na sA (rename f A)) (shiftn 1 f)).
    { eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|exact HA]. }
    cbn. rw !rename_subst10. eapply conv_beta; tea.
    + eapply ihB. eapply renaming_extP. { now rw -(shiftnP_add 1). } exact hren.
    + eapply iht. eapply renaming_extP. { now rw -(shiftnP_add 1). } exact hren.
    + exact (iha _ _ _ hf).
    + exact (ihl _ _ _ hf).

  (* C18. conv_zeta *)
  - intros Γ  na A t a B sA sB X ht iht hB ihB P Δ f hf hΓ.
    assert (HA : lift_typing0 (typing Σ Δ)
                   (Judge (Some (rename f a)) (rename f A) (Some sA)
                      (Some na.(binder_relevance))))
      by exact (lt_rename (j := Judge (Some a) A (Some sA) (Some na.(binder_relevance))) X hf).
    assert (hren : renaming (shiftnP 1 (shiftnP #|Γ| P)) Σ (Γ ,, vdef na sA a A)
                     (Δ ,, vdef na sA (rename f a) (rename f A)) (shiftn 1 f)).
    { eapply renaming_vdef. 2: exact hf.
      constructor; [apply hf|exact HA]. }
    cbn. rw !rename_subst10. eapply conv_zeta; tea.
    + eapply iht. eapply renaming_extP. { now rw -(shiftnP_add 1). } exact hren.
    + eapply ihB. eapply renaming_extP. { now rw -(shiftnP_add 1). } exact hren.

  (* C19. conv_rel *)
  - intros Γ  i body decl wfΓ hnth hbody P Δ f hf hΓ.
    destruct hf as [hΔ hf].
    assert (hav : shiftnP #|Γ| P i).
    { rw /shiftnP. eapply nth_error_Some_length in hnth. now nat_compare_specs. }
    destruct (hf _ _ hav hnth) as [decl' [e' [eqann [hr hbo]]]].
    rw hbody /= in hbo.
    destruct (decl_body decl') as [body'|] eqn:hdecl => //=.
    cbn in hbo. injection hbo as hb.
    assert (e1 : rename f (lift0 (S i) decl.(decl_type)) = lift0 (S (f i)) decl'.(decl_type)).
    { rw lift0_rename rename_compose hr. symmetry. apply lift0_rename. }
    assert (e2 : rename f (lift0 (S i) body) = lift0 (S (f i)) body').
    { rw lift0_rename rename_compose. symmetry. rw lift0_rename. symmetry.
      exact hb. }
    cbn. rw e1 e2.
    eapply conv_rel; tea.

  (* C20. conv_iota_rel.  The scrutinee is a constructor NODE: its arguments
     are read off the term, the rule walks them along the constructor's
     telescope at the predicate's instance, and the equation that the node's
     declared type is the scrutinee's type travels through the renaming with
     [rename_cstr_node_type]. *)
  - intros Γ  ci mdecl idecl cdecl cnum u args p ps brs br indices predctx ptm
      isdecl hui hindrel ht iht hrel hnthc ctxi enode hret ihret Hside Hbrty hres ihres
      hnth hlen
      P Δ f hf hΓ.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    assert (epctx : rename_context f (case_predicate_context ci.(ci_ind) mdecl idecl p)
                  = case_predicate_context ci.(ci_ind) mdecl idecl (rename_predicate f p))
      by exact (rename_case_predicate_context (Σ := Σ) isdecl wfp).
    (* openness of the branch contexts, via [case_open_facts] *)
    assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0)) (p.(pparams) ++ indices)).
    { pose proof (type_is_open_term ht) as h.
      move: h. cbn. trivial. }
    rw forallb_app in hpi. move/andP: hpi => [] hpars hindices.
    destruct (case_open_facts_typing hΓ isdecl hret (csc_strip Hside) (cbt_strip Hbrty) hpars)
      as [hpctx [hpreturn [hbrsf [hpctxof hpctxlen]]]].
    pose proof (nth_error_forallb hnth hbrsf) as hbr.
    move/andP: hbr => [] hbctx hbbody.
    assert (hclbctx : closedn_ctx #|p.(pparams)| br.(bcontext)).
    { rw closedn_ctx_on_free_vars.
      now rw test_context_k_closed_on_free_vars_ctx in hbctx. }
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (hrenpctx : renaming (shiftnP #|Γ ,,, predctx| P) Σ (Γ ,,, predctx)
                         (Δ ,,, rename_context f predctx) (shiftn #|predctx| f)).
    { split; [exact (wfl_ren wfpctx hf)|].
      eapply urenaming_ext.
      { now rw length_app -shiftnP_add. }
      { reflexivity. }
      apply urenaming_context. apply hf. }
    assert (hlentel : #|args| = context_assumptions
                                  (cstr_telescope ci.(ci_ind) mdecl cdecl p.(puinst))).
    { rw (ctx_inst_length ctxi). now rw context_assumptions_rev. }
    assert (declc : declared_constructor Σ (ci.(ci_ind), cnum) mdecl idecl cdecl)
      by (split; tea).
    simpl.
    rw /predctx (rename_case_type (ci := ci) f isdecl wfp).
    rw -/predctx.
    assert (hskip : #|skipn ci.(ci_npar) args| = context_assumptions br.(bcontext))
      by (rw length_skipn hlen; lia).
    rw (rename_iota_red f p ci.(ci_npar) args br hskip hclbctx).
    eapply conv_iota_rel.
    + exact isdecl.
    + exact hui.
    + exact hindrel.
    + specialize (iht _ _ _ hf). rw /= map_app in iht. exact iht.
    + pose proof (is_relevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hrel
                    (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)) as hr'.
      rw /= map_app in hr'. exact hr'.
    + exact hnthc.
    + (* the walk over the node's arguments, along a closed telescope *)
      revert ctxi.
      rw -{2}[cstr_telescope _ _ _ _](rename_closedn_ctx f 0).
      { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
        - rw closedn_subst_instance_context.
          exact (declared_inductive_closed_params isdecl).
        - rw closedn_subst_instance_context. len.
          exact (declared_constructor_closed_args declc). }
      rw rename_context_telescope rename_telescope_shiftn0.
      intro c0. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c0 (fun t T _ ht => ht _ _ _ hf)
                         eq_refl (rename_telescope_cons f)
                         (fun a Ξ => rename_subst_telescope f [a] Ξ)).
    + (* the node's declared type IS the scrutinee's type, on both sides of the
         renaming *)
      rw -(rename_cstr_node_type f declc hlentel) enode /= map_app //.
    + rw -epctx.
      cbn. relativize (shiftn #|p.(pcontext)| f).
      1: exact (ihret _ _ _ hrenpctx).
      rw /predctx case_predicate_context_length //.
    + exact (csc_rename isdecl Hside hf).
    + exact (cbt_rename isdecl wfp Hbrty hf).
    + specialize (ihres _ _ _ hf).
      rw /predctx (rename_case_type (ci := ci) f isdecl wfp) in ihres.
      exact ihres.
    + rw nth_error_map hnth //.
    + cbn. len.

  (* C21. conv_iota_irrel: proved above as [conv_iota_irrel_rename], kept out
     of line only because of its length. *)
  - exact conv_iota_irrel_rename.

  (* C22. conv_fix *)
  - intros Γ  mfix idx args narg fn arg Targ T ht iht hunf hcstr hnth
      harg iharg hrel P Δ f hf hΓ.
    rw !rename_mkApps /=.
    eapply conv_fix.
    + specialize (iht _ _ _ hf). now rw rename_mkApps in iht.
    + now eapply rename_unfold_fix.
    + rw map_aa_arg_rename. now rw -is_constructor_rename.
    + rw nth_error_map hnth //.
    + exact (iharg _ _ _ hf).
    + exact (is_relevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hrel (fun t T _ ht => ht _ _ _ hf)
               (fun _ => eq_refl)).

  (* C23. conv_cofix_proj.  A projection node records its instance, its
     parameters and the sort of the projected type. *)
  - intros Γ  pr u pars sp mfix idx args narg fn T ht iht hred ihred hunf
      P Δ f hf hΓ.
    rw /= !rename_mkApps /=.
    eapply conv_cofix_proj.
    + specialize (iht _ _ _ hf). cbn in iht. now rw rename_mkApps in iht.
    + specialize (ihred _ _ _ hf). cbn in ihred. now rw rename_mkApps in ihred.
    + now eapply rename_unfold_cofix.

  (* C24. conv_delta *)
  - intros Γ  c decl body isdecl u ht iht hbody P Δ f hf hΓ.
    assert (ety : rename f (cst_type decl)@[u] = (cst_type decl)@[u]).
    { rw rename_subst_instance. f_equal. apply rename_closed.
      eapply declared_constant_closed_type; eassumption. }
    assert (ebo : rename f body@[u] = body@[u]).
    { rw rename_subst_instance. f_equal. apply rename_closed.
      eapply declared_constant_closed_body; eassumption. }
    cbn. rw ety ebo. eapply conv_delta; tea.
    specialize (iht _ _ _ hf). cbn in iht. now rw ety in iht.

  (* C25. conv_proj.  As at [conv_iota_rel]: the scrutinee is a constructor
     NODE, the walk over its arguments is a premise, and so is the equation that
     the node's declared type is the type the projection reads. *)
  - intros Γ  pr u pars sp mdecl idecl cdecl pdecl args u' arg T ht iht harg iharg hnth
      declp ctxi enode P Δ f hf hΓ.
    assert (hlentel : #|args| = context_assumptions
                                  (cstr_telescope pr.(proj_ind) mdecl cdecl u)).
    { rw (ctx_inst_length ctxi). now rw context_assumptions_rev. }
    cbn. eapply conv_proj.
    + specialize (iht _ _ _ hf). cbn in iht. exact iht.
    + exact (iharg _ _ _ hf).
    + rw nth_error_map hnth //.
    + exact declp.
    + revert ctxi.
      rw -{2}[cstr_telescope _ _ _ _](rename_closedn_ctx f 0).
      { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
        - rw closedn_subst_instance_context.
          exact (declared_inductive_closed_params declp).
        - rw closedn_subst_instance_context. len.
          exact (declared_constructor_closed_args declp). }
      rw rename_context_telescope rename_telescope_shiftn0.
      intro c0. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c0 (fun t T _ ht' => ht' _ _ _ hf)
                         eq_refl (rename_telescope_cons f)
                         (fun a Ξ => rename_subst_telescope f [a] Ξ)).
    + rw -(rename_cstr_node_type f declp hlentel) enode //.

  (* C26. conv_quot_lift.  Both sides are typed as wholes; the reduct's head
     is the argument of a node of the redex, which the renaming moves with the
     node. *)
  - intros Γ  lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
      hlift hkind hmk hmkkind hnode hfa hm3 hq ihq hrel ht iht hu ihu P Δ f hf hΓ.
    rw !rename_mkApps.
    eapply conv_quot_lift with (n4 := map_annot_shift rename shiftn f n4)
      (m3 := map_annot_shift rename shiftn f m3);
      [exact hlift|exact hkind|exact hmk|exact hmkkind| | | | | | |].
    + cbn. rw hnode rename_mkApps //.
    + cbn. rw hfa //.
    + exact hm3.
    + exact (ihq _ _ _ hf).
    + exact (is_relevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hrel
               (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)).
    + specialize (iht _ _ _ hf). now rw rename_mkApps in iht.
    + specialize (ihu _ _ _ hf). now rw rename_mkApps in ihu.

  (* C27. conv_quot_ind *)
  - intros Γ  ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
      hind hkind hmk hmkkind hnode hfa hq ihq hrel ht iht hu ihu P Δ f hf hΓ.
    rw !rename_mkApps.
    eapply conv_quot_ind with (n4 := map_annot_shift rename shiftn f n4);
      [exact hind|exact hkind|exact hmk|exact hmkkind| | | | | |].
    + cbn. rw hnode rename_mkApps //.
    + cbn. rw hfa //.
    + exact (ihq _ _ _ hf).
    + exact (is_relevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hrel
               (fun t T _ ht => ht _ _ _ hf) (fun _ => eq_refl)).
    + specialize (iht _ _ _ hf). now rw rename_mkApps in iht.
    + specialize (ihu _ _ _ hf). now rw rename_mkApps in ihu.

  (* C28. conv_PI *)
  - intros Γ  t u A ht iht hu ihu hirr P Δ f hf hΓ.
    eapply conv_PI.
    + exact (iht _ _ _ hf).
    + exact (ihu _ _ _ hf).
    + exact (is_irrelevant_conj_map Σ _ (Δ := Δ) (Σ' := Σ) (Q := typing) hirr (fun t T _ ht => ht _ _ _ hf)
               (fun _ => eq_refl)).

  (* C29. conv_η_fun.  The eta expansion is an application NODE, so the
     annotation it carries is lifted along with the two sides. *)
  - intros Γ  na t u A B sA sB X hB ihB ht iht hu ihu c ic P Δ f hf hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f A) sA))
      by exact (lt_rename (j := j_vass_s na A sA) X hf).
    assert (hΓ' : is_closed_context (Γ ,, vass na sA A)).
    { pose proof (type_is_open_term ht) as hAB. cbn in hAB.
      move/andP: hAB => [] hAo hBo.
      now apply on_free_vars_ctx_snoc_ass. }
    assert (hren : renaming (shiftnP #|Γ ,, vass na sA A| P) Σ
                     (Γ ,, vass na sA A) (Δ ,, vass na sA (rename f A)) (shiftn 1 f)).
    { eapply renaming_extP. { now rw -(shiftnP_add 1). }
      eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|exact HA]. }
    cbn. eapply conv_η_fun; tea.
    + exact (ihB _ _ _ hren).
    + exact (iht _ _ _ hf).
    + exact (ihu _ _ _ hf).
    + specialize (ic _ _ _ hren hΓ'). cbn in ic.
      assert (elift : forall v, rename (shiftn 1 f) (lift0 1 v) = lift0 1 (rename f v)).
      { intro v. rw -{1}(Nat.add_0_r 1) rename_shiftnk.
        f_equal. apply (rename_ext _ _ (shiftn0 f)). }
      assert (ecod : rename (shiftn 1 (shiftn 1 f)) (lift 1 1 B)
                   = lift 1 1 (rename (shiftn 1 f) B))
        by now rw shiftn_add rename_shiftnk.
      now rw !elift ecod in ic.

  (* C30. conv_η_record.  The expansion is a constructor NODE: the parameters
     and the projections of the two sides are its arguments. *)
  - intros Γ  t u ind mdecl idecl cdecl univ args isdecl heta ht iht hu ihu
      c ic P Δ f hf hΓ.
    cbn. eapply conv_η_record; tea.
    + exact (iht _ _ _ hf).
    + exact (ihu _ _ _ hf).
    + specialize (ic _ _ _ hf hΓ).
      rw !rename_record_eta in ic. exact ic.

  (* C31-C36. the lift rules *)
  - intros Γ  t u A s s' c ic hA ihA hws hle P Δ f hf hΓ.
    cbn. eapply conv_Raise; [exact (ic _ _ _ hf hΓ)|exact (ihA _ _ _ hf)|exact hws|exact hle].
  - intros Γ  t u A s s' c ic hA ihA hws hle P Δ f hf hΓ.
    eapply conv_Lower; [exact (ic _ _ _ hf hΓ)|exact (ihA _ _ _ hf)|exact hws|exact hle].
  - intros Γ  A A' s s' t t' w1 w2 w3 w4 e1 e2 l1 l2 c ic P Δ f hf hΓ.
    cbn. eapply conv_Up; tea. exact (ic _ _ _ hf hΓ).
  - intros Γ  A s s' hA ihA hws hc P Δ f hf hΓ.
    cbn. eapply conv_up_refl; tea. exact (ihA _ _ _ hf).
  - intros Γ  A s s' s'' hA ihA w1 w2 l1 l2 P Δ f hf hΓ.
    cbn. eapply conv_up_up; tea. exact (ihA _ _ _ hf).
  - intros Γ  na A B sA sB s' X hB ihB hws hle P Δ f hf hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f A) sA))
      by exact (lt_rename (j := j_vass_s na A sA) X hf).
    cbn. eapply conv_up_Prod; tea.
    eapply ihB.
    eapply renaming_extP. { now rw -(shiftnP_add 1). }
    eapply renaming_vass. 2: exact hf.
    constructor; [apply hf|exact HA].
  - intros Γ  na A B s1 s1' s2 X hB ihB hB' ihB' w1 w2 l P Δ f hf hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f A) s1))
      by exact (lt_rename (j := j_vass_s na A s1) X hf).
    pose proof (lift_typing_vass_up (Σ := Σ) HA w1 l) as HA'.
    cbn. eapply conv_up_dom; [exact HA| | |exact w1|exact w2|exact l].
    + eapply ihB.
      eapply renaming_extP. { now rw -(shiftnP_add 1). }
      eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|exact HA].
    + eapply ihB'.
      eapply renaming_extP. { now rw -(shiftnP_add 1). }
      change (tUp s1 s1' (rename f A)) with (rename f (tUp s1 s1' A)).
      change (tUp s1 s1' (rename f A)) with (rename f (tUp s1 s1' A)) in HA'.
      eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|exact HA'].
  (* C38. conv_case_up: renaming commutes with [lift_predicate]. *)
  - intros Γ  ci p c brs s' T hw hl ht iht hu ihu P Δ f hf hΓ.
    specialize (iht _ _ _ hf). specialize (ihu _ _ _ hf). cbn in iht, ihu |- *.
    change (rename_predicate f (lift_predicate p s')) with (lift_predicate (rename_predicate f p) s').
    eapply conv_case_up; [exact hw|exact hl|exact iht|exact ihu].

  (* C39-C40. the block type lift rules *)
  - intros Γ  mfix mfix' idx T ht iht hu ihu hm P Δ f hf hΓ.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hm)).
    cbn. eapply conv_fix_up; [exact (iht _ _ _ hf)|exact (ihu _ _ _ hf)|].
    unfold conv_mfixpoint_up in *. apply All2_map.
    eapply All2_impl; [exact hm|].
    cbn. intros d d' [[cty icty] [hbod [hrarg [hname hsort]]]].
    repeat split.
    * exact (icty _ _ _ hf hΓ).
    * rw (unbox hbod) hlen. reflexivity.
    * exact (unbox hrarg).
    * exact (unbox hname).
    * exact (unbox hsort).
  - intros Γ  mfix mfix' idx T ht iht hu ihu hm P Δ f hf hΓ.
    assert (hlen : #|mfix'| = #|mfix|) by (symmetry; exact (All2_length hm)).
    cbn. eapply conv_cofix_up; [exact (iht _ _ _ hf)|exact (ihu _ _ _ hf)|].
    unfold conv_mfixpoint_up in *. apply All2_map.
    eapply All2_impl; [exact hm|].
    cbn. intros d d' [[cty icty] [hbod [hrarg [hname hsort]]]].
    repeat split.
    * exact (icty _ _ _ hf hΓ).
    * rw (unbox hbod) hlen. reflexivity.
    * exact (unbox hrarg).
    * exact (unbox hname).
    * exact (unbox hsort).
  (* C41. conv_UpA *)
  - intros Γ T T' s' t' g g' sU ht iht hu ihu cT icT hs cg icg P Δ f hf hΓ.
    have iht' := iht _ _ _ hf. have ihu' := ihu _ _ _ hf.
    have icT' := icT _ _ _ hf hΓ. have icg' := icg _ _ _ hf hΓ.
    rw rename_arity_up in iht'. rw rename_arity_up in ihu'. cbn [rename] in iht'. cbn [rename] in ihu'. cbn [rename] in icT'.
    rw rename_arity_up. cbn [rename].
    eapply conv_UpA; [exact iht'|exact ihu'|exact icT'|exact hs|exact icg'].
  (* C42. conv_upA_beta *)
  - intros Γ na sA sB A B na' sA' sB' A' B' s s' g a X hB ihB ha iha hc hh ihh hr ihr P Δ f hf hΓ.
    assert (HA : lift_typing0 (typing Σ Δ) (j_vass_s na (rename f A) sA))
      by exact (lt_rename (j := j_vass_s na A sA) X hf).
    assert (hren : renaming (shiftnP 1 (shiftnP #|Γ| P)) Σ (Γ ,, vass na sA A)
                     (Δ ,, vass na sA (rename f A)) (shiftn 1 f)).
    { eapply renaming_vass. 2: exact hf.
      constructor; [apply hf|exact HA]. }
    have ihr' := ihr _ _ _ hf. rw rename_up_at !rename_subst10 in ihr'. cbn [rename] in ihr'.
    have ihh' := ihh _ _ _ hf. cbn [rename] in ihh'.
    rw rename_up_at !rename_subst10. cbn [rename].
    eapply conv_upA_beta.
    + exact HA.
    + eapply ihB. eapply renaming_extP. { now rw -(shiftnP_add 1). } exact hren.
    + exact (iha _ _ _ hf).
    + rw rename_arity_concl. exact hc.
    + exact ihh'.
    + exact ihr'.
  (* C43. conv_up_Ind.  Both nodes are saturated, so the two walks are renamed
     as in [type_Ind]; a renaming commutes with the lifts of [up_shape]. *)
  - intros Γ i u u' args args' mdecl idecl v s' wfΓ hdecl hv hm cu cu' hcmp ha ha'
      hsh hws hle heq P Δ f hf hΓ.
    cbn. eapply conv_up_Ind; tea.
    + apply hf.
    + revert ha. rw /ind_telescope.
      rw -{2}[subst_instance _ _](rename_closedn_ctx f 0).
      { pose proof (declared_inductive_closed_pars_indices hdecl).
        now rw closedn_subst_instance_context. }
      rw rename_context_telescope rename_telescope_shiftn0.
      intro c. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c (fun t T _ ht => ht _ _ _ hf)
                        eq_refl (rename_telescope_cons f)
                        (fun a Ξ => rename_subst_telescope f [a] Ξ)).
    + revert ha'. rw /ind_telescope.
      rw -{2}[subst_instance _ _](rename_closedn_ctx f 0).
      { pose proof (declared_inductive_closed_pars_indices hdecl).
        now rw closedn_subst_instance_context. }
      rw rename_context_telescope rename_telescope_shiftn0.
      intro c. exact (ctx_inst_conj_map Σ _ (Δ := Δ) c (fun t T _ ht => ht _ _ _ hf)
                        eq_refl (rename_telescope_cons f)
                        (fun a Ξ => rename_subst_telescope f [a] Ξ)).
    + apply All2_map. eapply All2_impl; [exact hsh|].
      intros x y []; cbn; constructor.
  (* C44. conv_Construct_irr.  The two typings by induction, the walk as
     for [conv_Construct]. *)
  - intros Γ i k u u' pars pars' fields fields' mdecl idecl cdecl v T wfΓ hdecl hv
      cu cu' hcmp hl hl' ht iht ht' iht' ha P Δ f hf hΓ.
    have ih1 := iht _ _ _ hf. have ih2 := iht' _ _ _ hf.
    cbn [rename] in ih1, ih2 |- *. rw !map_app in ih1, ih2 |- *.
    eapply conv_Construct_irr; [apply hf|exact hdecl|exact hv|exact cu|exact cu'
      |exact hcmp|now len|now len|exact ih1|exact ih2|].
    rw -!map_app. revert ha.
    rw -{2}[cstr_telescope _ _ _ _](rename_closedn_ctx f 0).
    { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
      - rw closedn_subst_instance_context.
        exact (declared_inductive_closed_params hdecl).
      - rw closedn_subst_instance_context. len.
        exact (declared_constructor_closed_args hdecl). }
    rw rename_context_telescope rename_telescope_shiftn0.
    intro c. exact (conv_ctx_inst_conj_map Σ _ (Δ := Δ)
                      (Q := fun Δ' => convSpec0 typing Σ Δ' )
                      c (fun t u0 A _ hc => hc _ _ _ hf hΓ)
                      eq_refl (rename_telescope_cons f)
                      (fun a Ξ => rename_subst_telescope f [a] Ξ)).

  - intros Γ ind value T ht iht hv ihv P Δ f hf hΓ.
    cbn. rw rename_nat_literal_view.
    eapply conv_nat_view;[exact (iht _ _ _ hf)|].
    pose proof (ihv _ _ _ hf) as viewed.
    now rw rename_nat_literal_view in viewed.
  - intros Γ n p e T hs ihs he ihe P Δ f hf hΓ.
    pose proof (ihs _ _ _ hf) as h1. pose proof (ihe _ _ _ hf) as h2.
    cbn [rename] in h1 |- *. eapply conv_str_view;[exact h1|exact h2].
  Unshelve. all: exact wfΣ.
Qed.

(** ** The convenient corollaries *)

Lemma typing_rename_P {P Γ Δ f t A} :
  renaming (shiftnP #|Γ| P) Σ Γ Δ f ->
  Σ ⨾ Γ ⊢ t : A ->
  Σ ⨾ Δ ⊢ rename f t : rename f A.
Proof.
  intros hf h. exact (fst typing_convSpec0_rename _ _ _ h _ _ _ hf).
Qed.

Lemma convSpec0_rename {P Γ Δ f  t u A} :
  renaming (shiftnP #|Γ| P) Σ Γ Δ f ->
  is_closed_context Γ ->
  @convSpec0 cf gc typing Σ Γ  t u A ->
  @convSpec0 cf gc typing Σ Δ  (rename f t) (rename f u) (rename f A).
Proof.
  intros hf hΓ h. exact (snd typing_convSpec0_rename _ _ _ _ h _ _ _ hf hΓ).
Qed.

Lemma typing_rename {Γ Δ f t A} :
  wf_local Σ Δ ->
  renaming_closed Γ Δ f ->
  Σ ⨾ Γ ⊢ t : A ->
  Σ ⨾ Δ ⊢ rename f t : rename f A.
Proof.
  intros hΔ hf h.
  eapply (typing_rename_P (P := fun _ => false)); [|exact h].
  split; [exact hΔ|].
  eapply urenaming_impl; [|exact hf].
  intros i. rw /shiftnP /closedP. destruct (Nat.ltb_spec0 i #|Γ|) => //=.
Qed.


End RenameTyping.

End AbstractPositivity.

Set Equations With UIP.
Set Keyed Unification.
Set Default Goal Selector "!".

Open Scope sigma_scope.
