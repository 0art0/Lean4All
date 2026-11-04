(* Distributed under the terms of the MIT license. *)
(** Instantiating a well-formed telescope by its own variables, including
    local definitions. Unfolding definitions preserves typing and conversion
    in the original context. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv PCUICClosed PCUICClosedTyp
  PCUICLiftSubst PCUICSigmaCalculus PCUICInstDef PCUICInstConv PCUICInstTyp
  PCUICSubstCongr PCUICContextConversionTyp PCUICWeakeningTyp
  PCUICWeakeningConv PCUICRenameTyp PCUICContextSubst PCUICSubslet
  PCUICSubstitution PCUICCtxInst PCUICAnnotatedSmash PCUICAnnotatedCumulTyping PCUICOnFreeVars.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalSound.
From Stdlib Require Import ssreflect ssrbool Lia.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Section SelfInstantiation.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma self_instantiation_subslet_lift {Γ Δ s Θ} :
  wf_local Σ (Γ ,,, Δ) -> subslet Σ Γ s Θ ->
  subslet Σ (Γ ,,, Δ) (map (lift0 #|Δ|) s) (lift_context #|Δ| 0 Θ).
Proof.
  intros wfExtended substituted.
  induction substituted; rw ?lift_context_snoc /=; try constructor; auto.
  - rw -(subslet_length substituted) -distr_lift_subst.
    exact (weakening Σ Γ Δ _ _ wfΣ wfExtended t0).
  - rw -(subslet_length substituted) distr_lift_subst.
    constructor; [exact IHsubstituted|].
    rw -!distr_lift_subst.
    exact (weakening Σ Γ Δ _ _ wfΣ wfExtended t0).
Qed.

Lemma usubst_extend_expanded {Γ Δ σ d d' t} :
 usubst Γ σ Δ ->
 (forall b, decl_body d = Some b -> t = (lift0 1 b.[σ])) ->
 usubst (Γ ,, d) (t ⋅ (σ ∘s ↑)) (Δ ,, d').
Proof.
 intros h head [|n] decl e b hb.
 - cbn in e. noconf e. right. rw (head _ hb). sigma. reflexivity.
 - cbn in e.
   specialize (h _ _ e _ hb) as [[x' [decl' [hrel [hnth [hdecl htyp]]]]]|expanded].
   + assert (hstep : forall v v', rename (rshiftk (S x')) v' = v.[↑^(S n) ∘s σ] ->
         rename (rshiftk (S (S x'))) v' = v.[↑^(S (S n)) ∘s (t ⋅ (σ ∘s ↑))]).
     { intros v v' HH. transitivity ((rename (rshiftk (S x')) v').[↑]).
       - sigma. reflexivity.
       - rw HH. sigma. reflexivity. }
     left. exists (S x'), decl'. split.
     * cbn [subst_cons]. unfold subst_compose. rw hrel. sigma. reflexivity.
     * split; [exact hnth|]. split.
       -- destruct (decl_body decl') => //. cbn in hdecl |- *.
          noconf hdecl. f_equal. now apply hstep.
       -- now apply hstep.
   + right. cbn [subst_cons]. unfold subst_compose at 1. rw expanded. sigma. reflexivity.
Qed.

Lemma well_subst_extend_expanded {Γ Δ σ d d' t} :
 wf_local Σ (Δ ,, d') ->
 well_subst Σ Γ σ Δ ->
 typing Σ (Δ ,, d') t (lift0 1 (decl_type d).[σ]) ->
 (forall b, decl_body d = Some b -> t = lift0 1 b.[σ]) ->
 well_subst Σ (Γ ,, d) (t ⋅ (σ ∘s ↑)) (Δ ,, d').
Proof.
 intros w h ht hb. split.
 - intros [|n] decl e.
   + cbn in e. noconf e. cbn [subst_cons]. rw lift0_inst in ht. sigma in ht. sigma. exact ht.
   + cbn in e. specialize (h.1 _ _ e) as hn.
     cbn [subst_cons]. unfold subst_compose at 1.
     pose proof (weakening_rename_typing (Γ' := []) (Γ'' := [d']) w hn) as hw.
     cbn in hw. sigma in hw.
     eapply meta_conv; [exact hw|]. sigma. reflexivity.
 - exact (usubst_extend_expanded h.2 hb).
Qed.

Lemma well_subst_identity {Γ} : wf_local Σ Γ -> well_subst Σ Γ ids Γ.
Proof.
 intro w. split.
 - intros n d lookup. rw subst_ids. exact (type_Rel Σ Γ n d w lookup).
 - intros n d lookup b hb. left. exists n, d. split; [reflexivity|].
   split; [exact lookup|]. split.
   + rw hb. f_equal. rw compose_ids_r. sigma. reflexivity.
   + rw compose_ids_r. sigma. reflexivity.
Qed.

Lemma conv_subst_identity {Γ} : wf_local Σ Γ -> conv_subst (Σ := Σ) Γ Γ ids ids Γ Γ.
Proof.
 intro w. constructor; try exact w; try exact (well_subst_identity w);
 try exact (cumul_ctx_pb_refl w).
 intros n d lookup. rw subst_ids.
 exact (cumul_Refl typing Σ Γ Conv _ _ (type_Rel Σ Γ n d w lookup)).
Qed.

Local Arguments cs_left {cf gc Σ Γ Γ' σ σ' Δ Δ'} _.
Local Arguments cs_conv {cf gc Σ Γ Γ' σ σ' Δ Δ'} _ _ _ _.
Local Arguments cs_wf {cf gc Σ Γ Γ' σ σ' Δ Δ'} _.
Lemma conv_subst_extend_expanded {Γ σ d t} :
 conv_subst (Σ := Σ) Γ Γ σ ids Γ Γ ->
 wf_local Σ (Γ ,, d) ->
 cumulSpec0 typing Σ (Γ ,, d) Conv t (tRel 0) (lift0 1 (decl_type d).[σ]) ->
 (forall b, decl_body d = Some b -> t = lift0 1 b.[σ]) ->
 conv_subst (Σ := Σ) (Γ ,, d) (Γ ,, d) (t ⋅ (σ ∘s ↑)) ids (Γ ,, d) (Γ ,, d).
Proof.
 intros h w ht hb. constructor; try exact w; try exact (well_subst_identity w);
 try exact (cumul_ctx_pb_refl w).
 - exact (well_subst_extend_expanded w (cs_left h) (cumul_typing wfΣ _ _ _ _ _ ht).1 hb).
 - intros [|n] decl e.
   + cbn in e. noconf e. cbn [subst_cons]. rw lift0_inst in ht. sigma in ht. sigma. exact ht.
   + cbn in e. pose proof (cs_conv h _ _ e) as hc.
     pose proof (weakening_cumulSpec0_0 (Σ := Σ) (Γ' := [d])
       w (wf_local_closed_context (Σ := Σ) (cs_wf h)) hc) as hw.
     cbn in hw. sigma in hw. sigma. exact hw.
Qed.

(** Keep assumption variables and unfold definition bodies, including their
    dependencies on earlier definitions. *)
Fixpoint unfold_local_definitions (Δ : context) : nat -> term :=
 match Δ with
 | [] => ids
 | d :: Δ =>
   let σ := unfold_local_definitions Δ in
   (match d.(decl_body) with
    | None => tRel 0
    | Some b => lift0 1 b.[σ]
    end) ⋅ (σ ∘s ↑)
 end.

Lemma unfold_local_definitions_conversion {Γ Δ} :
 wf_local Σ (Γ ,,, Δ) ->
 conv_subst (Σ := Σ) (Γ ,,, Δ) (Γ ,,, Δ) (unfold_local_definitions Δ) ids
   (Γ ,,, Δ) (Γ ,,, Δ).
Proof.
 induction Δ as [|[na body A s] Δ ih]; intro w.
 - exact (conv_subst_identity w).
 - pose proof (All_local_env_tip w).1 as wt.
   specialize (ih wt).
   destruct (All_local_env_tip w).2 as [hb [s' [hA [[eqs rel]]]]].
   cbn in eqs. noconf eqs.
   pose proof (typing_subst_congr hA _ _ _ _ _ ih) as convA.
   rw subst_ids in convA. cbn in convA.
   pose proof (weakening_cumulSpec0_0 (Σ := Σ) (Γ' := [{|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=s|}])
     w (wf_local_closed_context (Σ := Σ) wt) convA) as liftedA.
   cbn in liftedA.
   assert (typedRel : typing Σ (Γ ,,, Δ ,, {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=s|})
      (tRel 0) (lift0 1 A.[unfold_local_definitions Δ])).
   { eapply type_Cumul.
     - exact (type_Rel Σ _ 0 _ w eq_refl).
     - exact (cumul_typing wfΣ _ _ _ _ _ liftedA).1.
     - exact (cumul_Sym typing Σ _ _ _ _ _ liftedA). }
   destruct body as [b|].
   + cbn [unfold_local_definitions]. apply (conv_subst_extend_expanded ih w).
     * pose proof (typing_subst_congr hb _ _ _ _ _ ih) as convb.
       rw subst_ids in convb.
       pose proof (weakening_cumulSpec0_0 (Σ := Σ) (Γ' := [vdef na s b A])
         w (wf_local_closed_context (Σ := Σ) wt) convb) as liftedb.
       cbn in liftedb.
       eapply cumul_Trans; [exact (wf_local_closed_context (Σ := Σ) w)|exact liftedb|].
       eapply cumul_Sym.
       eapply conversion_retype; [exact wfΣ| |exact typedRel].
       exact (cumul_rel typing Σ _ Conv 0 b (vdef na s b A) w eq_refl eq_refl).
     * intros b' eq. cbn in eq. noconf eq. reflexivity.
   + cbn [unfold_local_definitions]. apply (conv_subst_extend_expanded ih w).
     * exact (cumul_Refl typing Σ _ Conv _ _ typedRel).
     * intros b eq. discriminate.
Qed.

Fixpoint unfolded_context_entries (Δ : context) : list term :=
 match Δ with
 | [] => []
 | d :: Δ =>
   (match d.(decl_body) with
    | None => tRel 0
    | Some b => lift0 1 b.[unfold_local_definitions Δ]
    end) :: map (lift0 1) (unfolded_context_entries Δ)
 end.

Lemma unfolded_context_entries_length Δ : #|unfolded_context_entries Δ| = #|Δ|.
Proof. induction Δ; cbn; [reflexivity|]. now rw length_map IHΔ. Qed.

Lemma unfold_local_definitions_entries Δ :
 unfold_local_definitions Δ ≐1 (unfolded_context_entries Δ ⋅n ↑^#|Δ|).
Proof.
 induction Δ as [|d Δ ih]; cbn [unfold_local_definitions unfolded_context_entries length].
 - rw subst_consn_nil shiftk_0. reflexivity.
 - rw subst_consn_subst_cons.
   apply subst_cons_proper; [reflexivity|].
   rw ih subst_consn_compose.
   apply subst_consn_proper.
   + apply map_ext. intro t. sigma. reflexivity.
   + intro n. sigma. reflexivity.
Qed.

Lemma unfold_local_definitions_inst Δ t :
 t.[unfold_local_definitions Δ] = t.[unfolded_context_entries Δ ⋅n ↑^#|Δ|].
Proof. exact (inst_ext _ _ (unfold_local_definitions_entries Δ) t). Qed.

Lemma substitute_lifted_context_type s A :
 subst0 (map (lift0 1) s) (lift (S #|s|) #|s| A) =
 lift0 1 A.[s ⋅n ↑^#|s|].
Proof.
 rw subst0_inst lift_rename rename_inst lift0_inst !inst_assoc.
 apply inst_ext. intro i.
 unfold subst_compose at 1 2.
 unfold ren, lift_renaming.
 destruct (Nat.leb_spec #|s| i) as [hge|hlt]; cbn [inst].
 - rw (subst_consn_ge (l := map (lift0 1) s) (i := S #|s| + i) (σ := ids) ltac:(rw length_map; lia)).
   rw (subst_consn_ge (l := s) (i := i) (σ := ↑^#|s|) hge).
   rw length_map. unfold ids, shiftk, shift. cbn [inst Basics.compose]. f_equal. lia.
 - destruct (subst_consn_lt_spec (l := s) hlt) as [t [nth get]].
   rw (subst_consn_lt (l := map (lift0 1) s) (i := i) (σ := ids) ltac:(rw length_map; exact hlt)).
   unfold subst_fn. rw nth_error_map nth. cbn.
   rw get. sigma. reflexivity.
Qed.

Lemma context_subst_lift n {Δ args s} :
 context_subst Δ args s ->
 context_subst (lift_context n 0 Δ) (map (lift0 n) args) (map (lift0 n) s).
Proof.
 intro h. induction h; rw ?lift_context_snoc /=.
 - constructor.
 - rw map_app. constructor. exact IHh.
 - rw (context_subst_length h).
   rw distr_lift_subst Nat.add_0_r. constructor. exact IHh.
Qed.

(** The complete substitution has one entry per declaration; the argument
    list supplied to [ctx_inst] contains only assumption variables. *)
Lemma unfolded_context_subslet_self {Γ Δ} :
 wf_local Σ (Γ ,,, Δ) ->
 subslet Σ (Γ ,,, Δ) (unfolded_context_entries Δ) (lift_context #|Δ| 0 Δ).
Proof.
 induction Δ as [|[na body A s] Δ ih]; intro w; [constructor|].
 pose proof (All_local_env_tip w).1 as wt.
 specialize (ih wt).
 pose proof (self_instantiation_subslet_lift (Δ := [{|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=s|}]) w ih) as lifted.
 cbn [length] in lifted.
 rw lift_context_lift_context in lifted.
 rw lift_context_snoc Nat.add_0_r.
 pose proof (cs_left (unfold_local_definitions_conversion (Γ := Γ) (Δ := {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=s|} :: Δ) w)) as hσ.
 pose proof (hσ.1 0 {|decl_name:=na;decl_body:=body;decl_type:=A;decl_sort:=s|} eq_refl) as headType.
 cbn [unfold_local_definitions subst_cons] in headType.
 rw lift0_inst in headType. sigma in headType.
 pose proof (substitute_lifted_context_type (unfolded_context_entries Δ) A) as eqA.
 rw unfolded_context_entries_length -(unfold_local_definitions_inst Δ A) in eqA.
 destruct body as [b|]; cbn [unfolded_context_entries].
 - eapply subslet_def; [exact lifted| |].
   + pose proof (substitute_lifted_context_type (unfolded_context_entries Δ) b) as eqb.
     rw unfolded_context_entries_length -(unfold_local_definitions_inst Δ b) in eqb.
     rw eqb eqA. eapply meta_conv; [exact headType|]. sigma. reflexivity.
   + pose proof (substitute_lifted_context_type (unfolded_context_entries Δ) b) as eqb.
     rw unfolded_context_entries_length -(unfold_local_definitions_inst Δ b) in eqb.
     rw eqb. reflexivity.
 - constructor; [exact lifted|]. rw eqA. eapply meta_conv; [exact headType|]. sigma. reflexivity.
Qed.

Lemma unfolded_context_substitution_self Δ :
 context_subst (lift_context #|Δ| 0 Δ) (to_extended_list Δ) (unfolded_context_entries Δ).
Proof.
 induction Δ as [|[na [b|] A s] Δ ih]; [constructor| |].
 - pose proof (context_subst_lift 1 ih) as lifted.
   rw lift_context_lift_context in lifted.
   rw lift_context_snoc Nat.add_0_r.
   unfold to_extended_list at 1. rw to_extended_list_k_cons.
   cbn [decl_body unfolded_context_entries length].
   rw (lift_to_extended_list_k Δ 0 1).
   pose proof (substitute_lifted_context_type (unfolded_context_entries Δ) b) as eqb.
   rw unfolded_context_entries_length -(unfold_local_definitions_inst Δ b) in eqb.
   rw -eqb.
   constructor. exact lifted.
 - pose proof (context_subst_lift 1 ih) as lifted.
   rw lift_context_lift_context in lifted.
   rw lift_context_snoc Nat.add_0_r.
   unfold to_extended_list at 1. rw to_extended_list_k_cons.
   cbn [decl_body unfolded_context_entries length].
   rw (lift_to_extended_list_k Δ 0 1).
   constructor. exact lifted.
Qed.

Lemma ctx_inst_self {Γ Δ} :
 wf_local Σ (Γ ,,, Δ) ->
 ctx_inst (typing Σ) (Γ ,,, Δ) (to_extended_list Δ)
   (List.rev (lift_context #|Δ| 0 Δ)).
Proof.
 intro w.
 eapply ctx_inst_of_smash.
 - exact (weakening_wf_local w w).
 - rw /to_extended_list to_extended_list_k_length context_assumptions_lift_context.
   reflexivity.
 - exact (annotated_subslet_smash (unfolded_context_substitution_self Δ)
     (unfolded_context_subslet_self w)).
Qed.
Lemma ctx_inst_closed_self {Γ Δ} :
  wf_local Σ Δ -> wf_local Σ Γ ->
  ctx_inst (typing Σ) (Γ ,,, Δ) (to_extended_list Δ) (List.rev Δ).
Proof.
  intros wfTelescope wfΓ.
  pose proof (ctx_inst_self (Γ := Γ) (Δ := Δ)
    (PCUICWeakeningTyp.weaken_wf_local Γ wfΓ wfTelescope)) as walk.
  now rw (closed_ctx_lift #|Δ| 0 Δ (closed_wf_local wfΣ wfTelescope)) in walk.
Qed.
Lemma unfold_local_definitions_external Δ i : #|Δ| <= i ->
 unfold_local_definitions Δ i = tRel i.
Proof.
 intro h. rw (unfold_local_definitions_entries Δ i).
 rw (subst_consn_ge (l := unfolded_context_entries Δ) (i := i)
   (σ := ↑^#|Δ|) ltac:(now rw unfolded_context_entries_length)).
 unfold shiftk. rw unfolded_context_entries_length. f_equal. lia.
Qed.

Lemma unfold_local_definitions_lift Δ t :
 (lift0 #|Δ| t).[unfold_local_definitions Δ] = lift0 #|Δ| t.
Proof.
 rw !lift0_inst inst_assoc. apply inst_ext. intro i.
 unfold subst_compose, shiftk. cbn [inst].
 apply unfold_local_definitions_external. lia.
Qed.

Lemma unfold_local_definitions_parameter_substitution Δ pars t :
 closedn (#|Δ| + #|pars|) t ->
 subst0 (unfolded_context_entries Δ ++ map (lift0 #|Δ|) pars) t =
 (subst pars #|Δ| t).[unfold_local_definitions Δ].
Proof.
 intro closed. rw subst0_inst subst_inst_aux !inst_assoc.
 eapply inst_ext_cond with (P := shiftnP (#|Δ| + #|pars|) xpred0).
 - intros i free. unfold shiftnP in free. rw orb_false_r in free.
   apply Nat.ltb_lt in free.
   unfold subst_compose, up.
   destruct (Nat.leb_spec #|Δ| i) as [hge|hlt].
   + rw subst_consn_app.
     rw (subst_consn_ge (l := unfolded_context_entries Δ) (i := i)
       ltac:(now rw unfolded_context_entries_length)).
     rw unfolded_context_entries_length.
     destruct (subst_consn_lt_spec (l := pars) (i := i - #|Δ|) ltac:(lia)) as [a [nth get]].
     unfold subst_fn. rw nth.
     rw (subst_consn_lt (l := map (lift0 #|Δ|) pars) (i := i - #|Δ|) ltac:(rw length_map; lia)).
     unfold subst_fn. rw nth_error_map nth. cbn.
     rw -lift0_rename. symmetry. exact (unfold_local_definitions_lift Δ a).
   + cbn [inst]. rw (unfold_local_definitions_entries Δ i).
     rw subst_consn_app.
     rw !(subst_consn_lt (l := unfolded_context_entries Δ) (i := i)
       ltac:(now rw unfolded_context_entries_length)).
     reflexivity.
 - now apply closedn_on_free_vars.
Qed.
End SelfInstantiation.

End AbstractPositivity.

Set Default Goal Selector "!".


Local Open Scope sigma_scope.

(** Lookup and composition laws for unfolding local definitions. *)
Lemma unfold_local_definitions_assumption Δ i d :
  nth_error Δ i = Some d -> d.(decl_body) = None ->
  unfold_local_definitions Δ i = tRel i.
Proof.
  induction Δ as [|head Δ ih] in i |- *; intros found assumption.
  - destruct i; discriminate.
  - destruct i as [|i].
    + cbn in found. injection found as <-.
      cbn [unfold_local_definitions]. now rw assumption.
    + cbn in found. change (inst (shiftk 1) (unfold_local_definitions Δ i) = tRel (S i)).
      rw (ih i found assumption). reflexivity.
Qed.

Lemma inst_unfold_cons_lift d Δ t :
  inst (unfold_local_definitions (d :: Δ)) (lift0 1 t) =
  lift0 1 (inst (unfold_local_definitions Δ) t).
Proof.
  rw !lift0_inst !inst_assoc. apply inst_ext. intro i.
  cbn [subst_compose shiftk unfold_local_definitions inst]. reflexivity.
Qed.

Lemma unfold_local_definitions_definition Δ i d b :
  nth_error Δ i = Some d -> d.(decl_body) = Some b ->
  unfold_local_definitions Δ i =
    inst (unfold_local_definitions Δ) (lift0 (S i) b).
Proof.
  induction Δ as [|head Δ ih] in i |- *; intros found definition.
  - destruct i; discriminate.
  - destruct i as [|i].
    + cbn in found. injection found as <-.
      rw inst_unfold_cons_lift. cbn [unfold_local_definitions]. now rw definition.
    + cbn in found.
      change (inst (shiftk 1) (unfold_local_definitions Δ i) =
        inst (unfold_local_definitions (head :: Δ)) (lift0 (S (S i)) b)).
      rw -lift0_inst (ih i found definition).
      replace (lift0 (S (S i)) b) with (lift0 1 (lift0 (S i) b)).
      * now rw inst_unfold_cons_lift.
      * rw simpl_lift; try lia. reflexivity.
Qed.

Lemma inst_context_unfold_lift fields Δ :
  inst_context (unfold_local_definitions fields) (lift_context #|fields| 0 Δ) =
  lift_context #|fields| 0 Δ.
Proof.
  rw -(inst_context_shift Δ #|fields|) inst_context_compose.
  apply inst_context_ext; [|reflexivity]. intro i.
  change (unfold_local_definitions fields (#|fields| + i) = tRel (#|fields| + i)).
  apply unfold_local_definitions_external. lia.
Qed.

Lemma unfold_local_definitions_append_external near far j :
  unfold_local_definitions (near ++ far) (#|near| + j) =
    lift0 #|near| (unfold_local_definitions far j).
Proof.
  induction near as [|d near ih].
  - cbn. now rw lift0_id.
  - cbn [app length]. change (inst (shiftk 1)
      (unfold_local_definitions (near ++ far) (#|near| + j)) =
      lift0 (S #|near|) (unfold_local_definitions far j)).
    rw ih -lift0_inst. rw simpl_lift; try lia. f_equal.
Qed.

Lemma unfold_local_definitions_tail d Δ :
  shiftk 1 ∘s unfold_local_definitions (d :: Δ) ≐1
    unfold_local_definitions Δ ∘s shiftk 1.
Proof. intro j. reflexivity. Qed.

Lemma unfold_local_definitions_idempotent Δ :
  unfold_local_definitions Δ ∘s unfold_local_definitions Δ ≐1
    unfold_local_definitions Δ.
Proof.
  induction Δ as [|[na body A sd] Δ ih]; [intro j; reflexivity|].
  intros [|j].
  - destruct body as [b|]; [|reflexivity].
    change (inst (unfold_local_definitions (vdef na sd b A :: Δ))
      (lift0 1 (inst (unfold_local_definitions Δ) b)) =
      lift0 1 (inst (unfold_local_definitions Δ) b)).
    rw lift0_inst inst_assoc unfold_local_definitions_tail -inst_assoc.
    rw (inst_assoc b (unfold_local_definitions Δ) (unfold_local_definitions Δ)) ih.
    rw -lift0_inst. reflexivity.
  - change (inst (unfold_local_definitions (mkdecl na body A sd :: Δ))
      (inst (shiftk 1) (unfold_local_definitions Δ j)) =
      inst (shiftk 1) (unfold_local_definitions Δ j)).
    rw inst_assoc unfold_local_definitions_tail -inst_assoc.
    change (inst (shiftk 1)
      ((unfold_local_definitions Δ ∘s unfold_local_definitions Δ) j) =
      inst (shiftk 1) (unfold_local_definitions Δ j)).
    now rw (ih j).
Qed.

Lemma unfold_local_definitions_absorb_suffix near far :
  ⇑^#|near| (unfold_local_definitions far) ∘s unfold_local_definitions (near ++ far) ≐1
    unfold_local_definitions (near ++ far).
Proof.
  intro j. unfold subst_compose at 1.
  unfold Upn. destruct (Nat.lt_ge_cases j #|near|) as [below|above].
  - rw (subst_idsn_consn_lt below). reflexivity.
  - rw (subst_consn_ge (l := idsn #|near|) (i := j)
      (σ := unfold_local_definitions far ∘s shiftk #|near|) ltac:(now rw idsn_length)).
    rw idsn_length. unfold subst_compose.
    rw inst_assoc.
    assert (tail : shiftk #|near| ∘s unfold_local_definitions (near ++ far) ≐1
      unfold_local_definitions far ∘s shiftk #|near|).
    { intro k. unfold subst_compose. cbn [shiftk inst].
      rw unfold_local_definitions_append_external. now rw lift0_inst. }
    rw tail -inst_assoc.
    pose proof (unfold_local_definitions_idempotent far (j - #|near|)) as self.
    unfold subst_compose in self. rw self.
    rw -lift0_inst -(unfold_local_definitions_append_external near far (j - #|near|)).
    f_equal. lia.
Qed.

Lemma unfold_local_definitions_assumptions_prefix near far :
  assumption_context near ->
  unfold_local_definitions (near ++ far) ≐1 ⇑^#|near| (unfold_local_definitions far).
Proof.
  intro assumptions. induction assumptions.
  - cbn. symmetry. apply Upn_0.
  - intro j. cbn [app length]. rw Upn_S.
    destruct j; cbn [unfold_local_definitions subst_cons].
    + reflexivity.
    + unfold subst_compose. now rw (IHassumptions j).
Qed.

Lemma unfold_local_definitions_absorb_prefix near far :
  unfold_local_definitions near ∘s unfold_local_definitions (near ++ far) ≐1
    unfold_local_definitions (near ++ far).
Proof.
  induction near as [|[na body A sd] near ih]; [intro j; reflexivity|].
  intros [|j].
  - destruct body as [b|]; [|reflexivity].
    change (inst (unfold_local_definitions (vdef na sd b A :: near ++ far))
      (lift0 1 (inst (unfold_local_definitions near) b)) =
      lift0 1 (inst (unfold_local_definitions (near ++ far)) b)).
    rw lift0_inst inst_assoc unfold_local_definitions_tail -inst_assoc.
    rw (inst_assoc b (unfold_local_definitions near)
      (unfold_local_definitions (near ++ far))) ih. now rw -lift0_inst.
  - change (inst (unfold_local_definitions (mkdecl na body A sd :: near ++ far))
      (inst (shiftk 1) (unfold_local_definitions near j)) =
      inst (shiftk 1) (unfold_local_definitions (near ++ far) j)).
    rw inst_assoc unfold_local_definitions_tail -inst_assoc.
    pose proof (ih j) as same. unfold subst_compose in same. now rw same.
Qed.
