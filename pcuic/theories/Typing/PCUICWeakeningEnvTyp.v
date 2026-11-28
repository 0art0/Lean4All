(* Distributed under the terms of the MIT license. *)
(** Environment weakening for typing and typed conversion, proved
   simultaneously because [type_Conv] stores a conversion derivation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils
  PCUICEquality PCUICUnivSubst PCUICCases
  PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnv PCUICWeakeningEnvConv.
From Equations Require Import Equations.

From MetaRocq.PCUIC Require Export PCUICPositivitySpecification.
From Stdlib Require Import ssreflect.




Set Default Goal Selector "!".
Implicit Types (cf : checker_flags).

Ltac my_rename_hyp h th :=
  match th with
  | (extends ?t _) => fresh "ext" t
  | (extends ?t.1 _) => fresh "ext" t
  | (extends _ _) => fresh "ext"
  | _ => PCUICTyping.my_rename_hyp h th
  | _ => PCUICWeakeningEnv.my_rename_hyp h th
  end.

Ltac rename_hyp h ht ::= my_rename_hyp h ht.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Lemma extends_wf_local_gen `{cf : checker_flags} {gc : GuardChecker} R Σ Γ (wfΓ : wf_local Σ Γ) :
  All_local_env_over (typing Σ)
      (fun Γ0 wfΓ (t T : term) ty =>
         forall Σ' : global_env,
           wf Σ' ->
           R Σ Σ' ->
           (Σ', Σ.2)⨾ Γ0 ⊢ t : T
      ) Γ wfΓ ->
    forall Σ' : global_env, wf Σ' -> R Σ Σ' -> wf_local (Σ', Σ.2) Γ.
Proof.
  intros X0 Σ' H0.
  induction X0 in H0 |- *; try econstructor; simpl in *; intuition auto.
  - apply lift_sorting_it_impl with tu => //. intro; eauto.
  - apply lift_sorting_it_impl with tu => /=. all: intro; eauto.
Qed.

Definition extends_wf_local `{cf : checker_flags} {gc : GuardChecker} := extends_wf_local_gen extends.
Definition extends_decls_wf_local `{cf : checker_flags} {gc : GuardChecker} := extends_wf_local_gen extends_decls.
Definition extends_strictly_on_decls_wf_local `{cf : checker_flags} {gc : GuardChecker} := extends_wf_local_gen extends_strictly_on_decls.
Definition strictly_extends_decls_wf_local `{cf : checker_flags} {gc : GuardChecker} := extends_wf_local_gen strictly_extends_decls.
#[local] Hint Resolve extends_wf_local extends_decls_wf_local extends_strictly_on_decls_wf_local strictly_extends_decls_wf_local : extends.

(* Along LOOKUP AGREEMENT: the test reads the environment only through
   [lookup_env], so the agreement component is all it needs, and in particular it
   needs nothing about the target being well formed. *)
Lemma lookup_agree_check_recursivity_kind `{cf : checker_flags} Σ ind k Σ' :
  lookup_agree Σ Σ' ->
  check_recursivity_kind (lookup_env Σ) ind k -> check_recursivity_kind (lookup_env Σ') ind k.
Proof.
  intros [_ hl _ _].
  rw /check_recursivity_kind.
  destruct lookup_env eqn:Heq => //.
  specialize (hl _ _ Heq). now rw hl.
Qed.

Lemma lookup_agree_wf_fixpoint `{cf : checker_flags} (Σ Σ' : global_env_ext) mfix :
  lookup_agree Σ.1 Σ'.1 ->
  wf_fixpoint Σ mfix -> wf_fixpoint Σ' mfix.
Proof.
  intros agr.
  unfold wf_fixpoint, wf_fixpoint_gen.
  move/andb_and => [] -> /=.
  destruct map_option_out as [[|ind inds]|]; auto.
  move/andb_and => [] /andb_and [-> hk] hp /=.
  rw (lookup_agree_check_recursivity_kind _ _ _ _ agr hk) /=.
  move: hp. rw /check_no_projections.
  destruct lookup_env eqn:Heq => //.
  destruct agr as [_ hl _ _]. specialize (hl _ _ Heq). now rw hl.
Qed.

Lemma lookup_agree_wf_cofixpoint `{cf : checker_flags} (Σ Σ' : global_env_ext) mfix :
  lookup_agree Σ.1 Σ'.1 ->
  wf_cofixpoint Σ mfix -> wf_cofixpoint Σ' mfix.
Proof.
  intros agr.
  unfold wf_cofixpoint, wf_cofixpoint_gen.
  destruct map_option_out as [[|ind inds]|]; auto.
  move/andb_and => [->] /=.
  now apply (lookup_agree_check_recursivity_kind _ _ _ _ agr).
Qed.
#[local] Hint Resolve lookup_agree_wf_fixpoint lookup_agree_wf_cofixpoint : extends.

Lemma lookup_agree_primitive_constant Σ Σ' p t :
  lookup_agree Σ Σ' ->
  primitive_constant Σ p = Some t ->
  primitive_constant Σ' p = Some t.
Proof.
  intros [_ _ _ ext].
  unfold primitive_constant.
  case: ext => o [] o' [] o'' [] o''' _.
  destruct p => //.
  - intros hr. now rw hr in o; depelim o.
  - intros hr. now rw hr in o'; depelim o'.
  - intros hr. now rw hr in o''; depelim o''.
  - intros hr. now rw hr in o'''; depelim o'''.
Qed.
Local Hint Resolve lookup_agree_primitive_constant : extends.

(* [weakening_env] (the env_prop giving weakening of typing over global env
   extension) is DROPPED: its [type_Conv] case must transport the stored
   [convSpec0] derivation, which in this fork requires the simultaneous
   induction principle [typing_convSpec0_ind].  Nothing in stage 0 needs it.
   Consequently [weaken_env_prop_typing] and the [on_declared_*] /
   [weaken_wf_local] family built on it are dropped too. *)

(** The reduction positivity checking uses only reads declarations, so it
    survives an extension of the environment. *)
Lemma weakening_env_positivity_step `{checker_flags} {P} (Σ Σ' : global_env) φ Γ t u :
  on_global_env P Σ' -> extends Σ Σ' ->
  positivity_step (Σ, φ) Γ t u -> positivity_step (Σ', φ) Γ t u.
Proof.
  intros wfΣ' ext step. eapply positivity_step_lookup; [|exact step].
  eapply extends_lookup_agree; eassumption.
Qed.

Lemma weakening_env_positivity_reduction `{checker_flags} {P} (Σ Σ' : global_env) φ Γ t u :
  on_global_env P Σ' -> extends Σ Σ' ->
  positivity_reduction (Σ, φ) Γ t u -> positivity_reduction (Σ', φ) Γ t u.
Proof.
  intros wfΣ' ext red. induction red.
  - apply pos_red_refl.
  - eapply pos_red_step; [|eassumption].
    eapply weakening_env_positivity_step; eassumption.
Qed.

(* The arities premise of [on_global_decl_impl_full] is a HYPOTHESIS of this
   lemma, [weaken_arities_prop_gen], rather than something read off
   [weaken_env_prop_gen].  Its shape is forced by the conclusion, whose
   [on_ctype] field is [P (arities_env (Σ', φ) kn mdecl) [] _], and it does not
   follow from the ambient weakening; see the comment on the property. *)
Lemma weakening_on_global_decl_gen `{checker_flags} {gc : GuardChecker} R P Σ Σ' φ kn decl :
  CRelationClasses.subrelation R extends ->
  weaken_env_prop_gen (lift_typing typing) R P ->
  weaken_arities_prop_gen (lift_typing typing) R P ->
  wf Σ -> wf Σ' -> R Σ Σ' ->
  on_global_decl P (Σ, φ) kn decl ->
  on_global_decl P (Σ', φ) kn decl.
Proof.
  unfold weaken_env_prop_gen, weaken_arities_prop_gen.
  intros HRext HPΣ HPar wfΣ wfΣ' Hext.
  apply on_global_decl_impl_full.
  - intros Γ j. now eapply HPΣ.
  - intros mdecl Γ j _. now eapply HPar.
  - intro. eapply (extends_wf_sort (Σ:=(Σ,φ)) Σ'); auto.
  - unfold check_constructors_smaller. intros l s Hs _.
    eapply Forall_impl; tea; cbn. intros.
    eapply Forall_impl; tea; simpl; intros ? [prop|small]; [now left|right].
    eapply leq_sort_subset; tea.
    apply weakening_env_global_ext_constraints; tea. now apply HRext.
  - intros md. apply positive_inductive_weaken.
    eapply extends_lookup_agree; [exact wfΣ'|now apply HRext].
  - now apply HRext.
  - intros c d. eapply extends_lookup; [exact wfΣ'|now apply HRext].
Qed.

Definition weakening_on_global_decl `{checker_flags} {gc : GuardChecker} P Σ Σ' φ kn decl :
  weaken_env_prop (lift_typing typing) P ->
  weaken_arities_prop (lift_typing typing) P ->
  wf Σ -> wf Σ' -> extends Σ Σ' ->
  on_global_decl P (Σ, φ) kn decl ->
  on_global_decl P (Σ', φ) kn decl.
Proof.
  intros HP HPar wfΣ wfΣ' ext hd.
  eapply (weakening_on_global_decl_gen extends);
    [tc|exact HP|exact HPar|exact wfΣ|exact wfΣ'|exact ext|exact hd].
Qed.

Import CRelationClasses CMorphisms.
Lemma weakening_env_gen_lookup_on_global_env `{checker_flags} {gc : GuardChecker} R P Σ Σ' c decl :
  subrelation R extends ->
  subrelation strictly_extends_decls R ->
  Transitive R ->
  weaken_env_prop_gen (lift_typing typing) R P ->
  weaken_arities_prop_gen (lift_typing typing) R P ->
  wf Σ' -> wf Σ -> R Σ Σ' -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ', universes_decl_of_decl decl) c decl.
Proof.
  intros HRext1 HRext2 HTR HP HPar wfΣ' wfΣ Hext HΣ.
  destruct HΣ as [onu onΣ].
  destruct Σ as [univs Σ retro]; cbn in *.
  induction onΣ; simpl. 1: congruence.
  assert (HH: R {| universes := univs; declarations := Σ; retroknowledge := retro |} Σ'). {
    etransitivity; [ eapply HRext2 | exact Hext ].
    split; cbv [snoc]; cbn; auto.
    eexists [_]; cbn; reflexivity.
  }
  case: eqb_specT; intro eq; subst.
  - intros [= ->]. subst. destruct o.
    (* The last premise is given explicitly, so that the lemma's source
       environment is the PREFIX rather than the whole [Σ ,, (kn, decl)]. *)
    clear Hext.
    eapply weakening_on_global_decl_gen;
      [tc|exact HP|exact HPar| |exact wfΣ'|exact HH|exact on_global_decl_d].
    destruct wfΣ as [? wfΣ]; inversion wfΣ; subst; split; tea.
  - destruct o. apply IHonΣ; auto.
    destruct wfΣ as [hu hdecls]. split => //. now depelim hdecls.
Qed.

Lemma weakening_env_lookup_on_global_env `{checker_flags} {gc : GuardChecker} P Σ Σ' c decl :
  weaken_env_prop (lift_typing typing) P ->
  weaken_arities_prop (lift_typing typing) P ->
  wf Σ' -> wf Σ -> extends Σ Σ' -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ', universes_decl_of_decl decl) c decl.
Proof. eapply weakening_env_gen_lookup_on_global_env; tc. Qed.
Lemma weakening_env_decls_lookup_on_global_env `{checker_flags} {gc : GuardChecker} P Σ Σ' c decl :
  weaken_env_decls_prop (lift_typing typing) P ->
  weaken_arities_decls_prop (lift_typing typing) P ->
  wf Σ' -> wf Σ -> extends_decls Σ Σ' -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ', universes_decl_of_decl decl) c decl.
Proof. eapply weakening_env_gen_lookup_on_global_env; tc. Qed.
Lemma weakening_env_strictly_decls_lookup_on_global_env `{checker_flags} {gc : GuardChecker} P Σ Σ' c decl :
  weaken_env_strictly_decls_prop (lift_typing typing) P ->
  weaken_arities_strictly_decls_prop (lift_typing typing) P ->
  wf Σ' -> wf Σ -> strictly_extends_decls Σ Σ' -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ', universes_decl_of_decl decl) c decl.
Proof. eapply weakening_env_gen_lookup_on_global_env; tc. Qed.
Lemma weakening_env_strictly_on_decls_lookup_on_global_env `{checker_flags} {gc : GuardChecker} P Σ Σ' c decl :
  weaken_env_strictly_on_decls_prop (lift_typing typing) P ->
  weaken_arities_strictly_on_decls_prop (lift_typing typing) P ->
  wf Σ' -> wf Σ -> extends_strictly_on_decls Σ Σ' -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ', universes_decl_of_decl decl) c decl.
Proof. eapply weakening_env_gen_lookup_on_global_env; tc. Qed.

(* we can fill weaken_env_strictly_decls_prop with any other weaken_env_*_prop, so we only include this version *)
Lemma weaken_lookup_on_global_env `{checker_flags} {gc : GuardChecker} P Σ c decl :
  weaken_env_strictly_decls_prop (lift_typing typing) P ->
  weaken_arities_strictly_decls_prop (lift_typing typing) P ->
  wf Σ -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ, universes_decl_of_decl decl) c decl.
Proof.
  intros. eapply weakening_env_strictly_decls_lookup_on_global_env; tea; tc; reflexivity.
Qed.

Lemma declared_constant_inv `{checker_flags} {gc : GuardChecker} Σ P cst decl :
  weaken_env_strictly_decls_prop (lift_typing typing) P ->
  weaken_arities_strictly_decls_prop (lift_typing typing) P ->
  wf Σ -> on_global_env P Σ ->
  declared_constant Σ cst decl ->
  on_constant_decl P (Σ, cst_universes decl) cst decl.
Proof.
  intros HP HPar wfΣ HΣ Hd.
  unshelve eapply declared_constant_to_gen in Hd; tea.
  eapply weaken_lookup_on_global_env in HΣ; eauto. apply HΣ.
Qed.

Lemma declared_minductive_inv `{checker_flags} {gc : GuardChecker} {Σ P ind mdecl} :
  weaken_env_strictly_decls_prop (lift_typing typing) P ->
  weaken_arities_strictly_decls_prop (lift_typing typing) P ->
  wf Σ -> on_global_env P Σ ->
  declared_minductive Σ ind mdecl ->
  on_inductive P (Σ, ind_universes mdecl) ind mdecl.
Proof.
  intros HP HPar wfΣ HΣ Hd.
  unshelve eapply declared_minductive_to_gen in Hd; tea.
  eapply weaken_lookup_on_global_env in HΣ; eauto. apply HΣ.
Qed.

Lemma declared_inductive_inv `{checker_flags} {gc : GuardChecker} {Σ P ind mdecl idecl} :
  weaken_env_strictly_decls_prop (lift_typing typing) P ->
  weaken_arities_strictly_decls_prop (lift_typing typing) P ->
  wf Σ -> on_global_env P Σ ->
  declared_inductive Σ ind mdecl idecl ->
  on_ind_body P (Σ, ind_universes mdecl) (inductive_mind ind) mdecl (inductive_ind ind) idecl.
Proof.
  intros HP HPar wfΣ HΣ Hd.
  destruct Hd as [Hmdecl Hidecl].
  eapply declared_minductive_inv in Hmdecl; eauto.
  apply onInductives in Hmdecl.
  eapply nth_error_alli in Hidecl; eauto.
  apply Hidecl.
Qed.

Lemma declared_constructor_inv `{checker_flags} {gc : GuardChecker} {Σ P mdecl idecl ref cdecl}
  (HP : weaken_env_strictly_decls_prop (lift_typing typing) P)
  (HPar : weaken_arities_strictly_decls_prop (lift_typing typing) P)
  (wfΣ : wf Σ)
  (HΣ : on_global_env P Σ)
  (Hdecl : declared_constructor Σ ref mdecl idecl cdecl) :
  ∑ cs,
  let onib := declared_inductive_inv HP HPar wfΣ HΣ (let (x, _) := Hdecl in x) in
  ProofProduct (nth_error onib.(ind_cunivs) ref.2 = Some cs)
    (on_constructor P (Σ, ind_universes mdecl) (inductive_mind ref.1) mdecl
                    (inductive_ind ref.1) idecl idecl.(ind_indices) cdecl cs).
Proof.
  intros.
  destruct Hdecl as [Hidecl Hcdecl].
  set (declared_inductive_inv HP HPar wfΣ HΣ Hidecl) as HH.
  clearbody HH. pose proof HH.(onConstructors) as HH'.
  eapply All2_nth_error_Some in Hcdecl; tea.
Defined.

Lemma declared_projection_inv `{checker_flags} {gc : GuardChecker} {Σ P mdecl idecl cdecl ref pdecl} :
  forall (HP : weaken_env_strictly_decls_prop (lift_typing typing) P)
  (HPar : weaken_arities_strictly_decls_prop (lift_typing typing) P)
  (wfΣ : wf Σ)
  (HΣ : on_global_env P Σ)
  (Hdecl : declared_projection Σ ref mdecl idecl cdecl pdecl),
  match idecl.(ind_ctors) return Type with
  | [c] =>
    let oib := declared_inductive_inv HP HPar wfΣ HΣ (let (x, _) := Hdecl in
      let (x, _) := x in x) in
    (* [on_cargs] is stated in the ARITIES environment and in a context holding
       the parameters alone: a constructor argument names the block instead of
       taking it from a context of arities, which is gone. *)
    ProofProduct
      (on_projection mdecl idecl (inductive_mind ref.(proj_ind)) (inductive_ind ref.(proj_ind)) c ref.(proj_arg) pdecl)
      (ProofProduct (ref.(proj_arg) < context_assumptions c.(cstr_args))
        ((match oib.(ind_cunivs) with
          | [cs] => sorts_local_ctx P
              (arities_env (Σ, ind_universes mdecl)
                 (inductive_mind ref.(proj_ind)) mdecl)
              (ind_params mdecl) (cstr_args c) cs
          | _ => Empty_set
          end) *
         on_projections mdecl (inductive_mind ref.(proj_ind)) (inductive_ind ref.(proj_ind))
           idecl (idecl.(ind_indices)) c))
  | _ => Empty_set
  end.
Proof.
  intros.
  destruct (declared_inductive_inv HP HPar wfΣ HΣ (let (x, _) := Hdecl in let (x, _) := x in x)) in *.
  destruct Hdecl as [Hidecl [Hcdecl Hnpar]]. simpl.
  move: onProjections. generalize (nth_error_Some_length Hcdecl).
  case: (ind_projs idecl) => //= .
  { lia. }
  destruct (ind_ctors idecl) as [|? []]; try contradiction.
  destruct ind_cunivs as [|? []]; try contradiction; depelim onConstructors.
  2:{ depelim onConstructors. }
  constructor.
  - destruct onProjections.
    eapply nth_error_alli in Hcdecl; eauto.
    eapply Hcdecl.
  - constructor.
    + destruct onProjections. eapply nth_error_Some_length in Hcdecl. lia.
    + split; [|assumption].
      destruct onProjections.
      destruct (ind_ctors idecl) as [|? []]; simpl in *; try discriminate.
      inv onConstructors. now eapply on_cargs in o.
Qed.


(** [extends_primitive_constant] and the guard transports are only [Local]
    hints upstream; the weakening proof needs them in the [extends] database. *)
#[local] Hint Resolve lookup_agree_primitive_constant : extends.
#[local] Hint Resolve fix_guard_extends cofix_guard_extends : extends.

(** ** The motive pair.

    [Ptyping] and [Pconversion] say the very same thing about the two judgements:
    the derivation survives replacing the global environment by any well
    formed extension of it, the universe declaration [Σ.2] staying put. *)
(** Along LOOKUP AGREEMENT, and with NO well-formedness of the target: that is
    what lets the arities environments be the target, since the one of the target
    is never well formed, and it is all the proof ever needed. *)
Definition weaken_ty {cf} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context) (t T : term) : Type :=
  forall Σ', lookup_agree Σ.1 Σ' -> (Σ', Σ.2) ⨾ Γ ⊢ t : T.

Definition weaken_cu {cf} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
  (t u A : term) : Type :=
  forall Σ', lookup_agree Σ.1 Σ' -> @convSpec0 cf gc typing (Σ', Σ.2) Γ  t u A.

(** The conjoined relations at which [typing_convSpec0_ind] hands over the
    nested premises. *)
Abbreviation TPw Σ :=
  (fun Δ t T => ((Σ ;;; Δ |- t : T) × weaken_ty Σ Δ t T)%type).
Abbreviation TPwΣ Σ :=
  (fun (_ : global_env_ext) Δ t T =>
     ((Σ ;;; Δ |- t : T) × weaken_ty Σ Δ t T)%type).
Abbreviation CPw Σ  :=
  (fun Δ t u A => ((@convSpec0 _ _ typing Σ Δ  t u A)
                   × weaken_cu Σ Δ  t u A)%type).

(** ** Un-conjoining helpers.

    Each nested premise arrives at the conjoined relation and has to be pushed
    back down to the plain relation over [Σ']. *)
Section Helpers.
  Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
  Context (Σ0 : global_env) (φ : universes_decl).
  Local Abbreviation Σ := ((Σ0, φ) : global_env_ext).
  Context (Σ' : global_env) (ext : lookup_agree Σ0 Σ').
  Local Abbreviation Σx := ((Σ', φ) : global_env_ext).

  Lemma lt_wk Γ j : lift_typing1 (TPw Σ) Γ j -> lift_typing typing Σx Γ j.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. apply lift_typing_impl with (1 := H).
    intros ?? [_ IH]. now apply IH.
  Qed.

  Lemma wfl_wk Γ : All_local_env (lift_typing1 (TPw Σ)) Γ -> wf_local Σx Γ.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. eapply All_local_env_impl; tea. intros ???. now apply lt_wk.
  Qed.

  Lemma odt_wk Γ mfix :
    All (on_def_type (lift_typing1 (TPw Σ)) Γ) mfix ->
    All (on_def_type (lift_typing typing Σx) Γ) mfix.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. eapply All_impl; tea. intros ??. now apply lt_wk.
  Qed.

  Lemma odb_wk types Γ mfix :
    All (on_def_body (lift_typing1 (TPw Σ)) types Γ) mfix ->
    All (on_def_body (lift_typing typing Σx) types Γ) mfix.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. eapply All_impl; tea. intros ??. now apply lt_wk.
  Qed.

  Lemma ctxi_wk Γ args Δ :
    ctx_inst (TPwΣ Σ Σ) Γ args Δ -> ctx_inst (typing Σx) Γ args Δ.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. eapply ctx_inst_impl; tea. intros ?? [_ IH]. now apply IH.
  Qed.

  Lemma csc_wk Γ ci p ps mdecl idecl indices predctx :
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 (TPw Σ)) Δ)
      (TPwΣ Σ) Σ Γ ci p ps mdecl idecl indices predctx ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σx Γ ci p ps
      mdecl idecl indices predctx.
  Proof using cf gc Σ0 φ Σ' ext.
    intros []. econstructor; tea.
    - eapply (lookup_agree_consistent_instance φ); tea.
    - now apply wfl_wk.
    - now apply ctxi_wk.
  Qed.

  Lemma cbt_wk Γ ci p ps mdecl idecl ptm brs :
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 (TPw Σ)) Δ)
      (TPwΣ Σ) Σ Γ ci p ps mdecl idecl ptm brs ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σx Γ ci p ps
      mdecl idecl ptm brs.
  Proof using cf gc Σ0 φ Σ' ext.
    intros [wf_brs brs_ty]. econstructor; tea.
    eapply All2i_impl; tea. cbn.
    intros i cdecl br [Hctx [Hwf [[_ Hbod] [_ Hty]]]].
    split; [exact Hctx|].
    split; [now apply wfl_wk|].
    split; auto.
  Qed.

  Lemma prim_wk Γ p :
    primitive_typing_hyps (TPwΣ Σ) Σ Γ p -> primitive_typing_hyps typing Σx Γ p.
  Proof using cf gc Σ0 φ Σ' ext.
    intro h. destruct h as [i|f|s|a wfl [_ hty] [_ hdef] hvalue].
    1-3: constructor.
    constructor.
    - eapply (lookup_agree_wf_universe (Σ := Σ) Σ'); tea.
    - now apply hty.
    - now apply hdef.
    - eapply All_impl; tea. now intros ? [_ IH].
  Qed.

  Lemma isrel_wk Γ A : is_relevant (TPwΣ Σ) Σ Γ A -> is_relevant typing Σx Γ A.
  Proof using cf gc Σ0 φ Σ' ext.
    intros [s [[_ IH] Hr]]. exists s. split; auto.
  Qed.

  Lemma isirrel_wk Γ A : is_irrelevant (TPwΣ Σ) Σ Γ A -> is_irrelevant typing Σx Γ A.
  Proof using cf gc Σ0 φ Σ' ext.
    intros [s [[_ IH] Hr]]. exists s. split; auto.
  Qed.

  Lemma all3_wk Γ l1 l2 l3 :
    All3 (CPw Σ  Γ) l1 l2 l3 ->
    All3 (fun t u A => @convSpec0 cf gc typing Σx Γ  t u A) l1 l2 l3.
  Proof using cf gc Σ0 φ Σ' ext.
    induction 1; constructor; auto. now destruct r as [_ IH].
  Qed.

  Lemma conv_ctx_inst_wk Γ inst inst' Δ :
    conv_ctx_inst (CPw Σ ) Γ inst inst' Δ ->
    conv_ctx_inst (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      Γ inst inst' Δ.
  Proof using cf gc Σ0 φ Σ' ext.
    intro h. refine (conv_ctx_inst_impl h _).
    intros t u A [_ ih]. exact (ih Σ' ext).
  Qed.

  (* The walk that [conv_predicate] and [conv_Proj] use is now the same
     [conv_ctx_inst_wk] as the one the two saturated congruences use: their
     lists are plain terms, since the scrutinee's type is a saturated node, so
     the separate spine version is gone. *)

  Lemma conv_predicate_wk Γ p p' ptel ps :
    conv_predicate (CPw Σ ) (eq_universe Σ ) Γ p p' ptel ps ->
    conv_predicate (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      (eq_universe Σx ) Γ p p' ptel ps.
  Proof using cf gc Σ0 φ Σ' ext.
    intros [Hpars [[Huniv] [Hctx [_ Hret]]]].
    refine (_ , (_ , (Hctx , _))).
    - now apply conv_ctx_inst_wk.
    - constructor. eapply cmp_universe_instance_impl; tea.
      now eapply subrel_lookup_agree_eq_universe.
    - now apply Hret.
  Qed.

  Lemma conv_branches_wk Γ p brs brs' typs :
    conv_branches (CPw Σ ) Γ p brs brs' typs ->
    conv_branches (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      Γ p brs brs' typs.
  Proof using cf gc Σ0 φ Σ' ext.
    unfold conv_branches, conv_branch.
    induction 1; constructor; auto.
    destruct r as [Hctx [_ IH]]. split; auto.
  Qed.

  Lemma csort_wk  s s' : eq_sort Σ  s s' -> eq_sort Σx  s s'.
  Proof using cf Σ0 φ Σ' ext. apply subrel_lookup_agree_eq_sort; tea. Qed.

  Lemma lsort_wk s s' : leq_sort (global_ext_constraints Σ) s s' ->
    leq_sort (global_ext_constraints Σx) s s'.
  Proof using cf Σ0 φ Σ' ext.
    exact (leq_sort_subset _ _ s s' (lookup_agree_global_ext_constraints φ ext)).
  Qed.

  (** As in [PCUICCumulSize.all2_mfix_conj]: the element predicate mentions
      [fix_context mfix], the very list the [All2] ranges over, so the
      induction has to be run with that context as a separate parameter. *)
  Lemma all2_mfix_wk Γ Δ (mfix mfix' : mfixpoint) :
    All2 (fun d d' =>
      (CPw Σ  Γ d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (CPw Σ  (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      Box (d.(rarg) = d'.(rarg)) × Box (eq_binder_annot d.(dname) d'.(dname))
      × Box (eq_sort Σ  d.(dsort) d'.(dsort))) mfix mfix' ->
    All2 (fun d d' =>
      (@convSpec0 cf gc typing Σx Γ  d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (@convSpec0 cf gc typing Σx (Γ ,,, Δ)  d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      Box (d.(rarg) = d'.(rarg)) × Box (eq_binder_annot d.(dname) d'.(dname))
      × Box (eq_sort Σx  d.(dsort) d'.(dsort))) mfix mfix'.
  Proof using cf gc Σ0 φ Σ' ext.
    intro H. induction H as [|x y l l' r rs IH]; constructor.
    - destruct r as [[_ Hty] [[_ Hbod] [Hrarg [Hname Hsort]]]].
      refine (_ , (_ , (Hrarg , (Hname , box (csort_wk  _ _ (unbox Hsort)))))).
      + now apply Hty.
      + now apply Hbod.
    - exact IH.
  Qed.

  Lemma conv_mfixpoint_wk Γ (mfix mfix' : mfixpoint) :
    conv_mfixpoint (CPw Σ ) (eq_sort Σ ) Γ mfix mfix' ->
    conv_mfixpoint (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      (eq_sort Σx ) Γ mfix mfix'.
  Proof using cf gc Σ0 φ Σ' ext.
    exact (all2_mfix_wk Γ (fix_context mfix) mfix mfix').
  Qed.

  Lemma conv_mfixpoint_up_wk Γ (mfix mfix' : mfixpoint) :
    conv_mfixpoint_up (CPw Σ ) (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
    conv_mfixpoint_up (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      (leq_sort (global_ext_constraints Σx)) Γ mfix mfix'.
  Proof using cf gc Σ0 φ Σ' ext.
    unfold conv_mfixpoint_up.
    intro H. induction H as [|x y l l' r rs IH]; constructor.
    - destruct r as [[_ Hty] [Hbody [Hrarg [Hname Hsort]]]].
      refine (_ , (Hbody , (Hrarg , (Hname , box (lsort_wk _ _ (unbox Hsort)))))).
      now apply Hty.
    - exact IH.
  Qed.

  Lemma conv_prims_wk Γ p p' :
    conv_prims (CPw Σ ) (eq_universe Σ ) Γ p p' ->
    conv_prims (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      (eq_universe Σx ) Γ p p'.
  Proof using cf gc Σ0 φ Σ' ext.
    intros [i|f|st|a a' hu [_ hty] [_ hdef] hvals].
    1-3: constructor.
    constructor.
    - now eapply subrel_lookup_agree_eq_universe.
    - now apply hty.
    - now apply hdef.
    - eapply All2_impl; tea. now intros ? ? [_ IH].
  Qed.

  (** Side conditions that mention the global environment only through the
      universe graph or through a lookup. *)
  Lemma wfsort_wk s : wf_sort Σ s -> wf_sort Σx s.
  Proof using cf Σ0 φ Σ' ext. apply (lookup_agree_wf_sort (Σ := Σ) Σ'); tea. Qed.

  Lemma wfuniv_wk u : wf_universe Σ u -> wf_universe Σx u.
  Proof using cf Σ0 φ Σ' ext. apply (lookup_agree_wf_universe (Σ := Σ) Σ'); tea. Qed.

  Lemma cie_wk ctrs u :
    consistent_instance_ext Σ ctrs u -> consistent_instance_ext Σx ctrs u.
  Proof using cf Σ0 φ Σ' ext. apply (lookup_agree_consistent_instance φ); tea. Qed.

  Lemma cui_wk u u' :
    cmp_universe_instance (eq_universe Σ ) u u' ->
    cmp_universe_instance (eq_universe Σx ) u u'.
  Proof using cf Σ0 φ Σ' ext.
    apply cmp_universe_instance_impl. now eapply subrel_lookup_agree_eq_universe.
  Qed.

  Lemma cuiv_wk v u u' :
    cmp_universe_instance_variance (eq_universe Σ ) v u u' ->
    cmp_universe_instance_variance (eq_universe Σx ) v u u'.
  Proof using cf Σ0 φ Σ' ext.
    apply cmp_universe_instance_variance_impl.
    all: now eapply subrel_lookup_agree_eq_universe.
  Qed.

  Lemma cindu_wk  i napp u u' :
    conv_Ind_univ Σ  i napp u u' -> conv_Ind_univ Σx  i napp u u'.
  Proof using cf Σ0 φ Σ' ext.
    apply cmp_global_instance_weaken_env_lookup; tea.
    all: now eapply subrel_lookup_agree_eq_universe.
  Qed.

  Lemma cctru_wk  i k napp u u' :
    conv_Construct_univ Σ  i k napp u u' -> conv_Construct_univ Σx  i k napp u u'.
  Proof using cf Σ0 φ Σ' ext.
    apply cmp_global_instance_weaken_env_lookup; tea.
    all: now eapply subrel_lookup_agree_eq_universe.
  Qed.

  Lemma wffix_wk mfix : wf_fixpoint Σ mfix -> wf_fixpoint Σx mfix.
  Proof using cf Σ0 φ Σ' ext. apply (lookup_agree_wf_fixpoint Σ Σx); tea. Qed.

  Lemma wfcofix_wk mfix : wf_cofixpoint Σ mfix -> wf_cofixpoint Σx mfix.
  Proof using cf Σ0 φ Σ' ext. apply (lookup_agree_wf_cofixpoint Σ Σx); tea. Qed.

  Lemma fixg_wk Γ mfix : fix_guard Σ Γ mfix -> fix_guard Σx Γ mfix.
  Proof using cf gc gcc Σ0 φ Σ' ext. apply fix_guard_extends; tea. Qed.

  Lemma cofixg_wk Γ mfix : cofix_guard Σ Γ mfix -> cofix_guard Σx Γ mfix.
  Proof using cf gc gcc Σ0 φ Σ' ext. apply cofix_guard_extends; tea. Qed.

  Lemma obs_wk Γ mfix : fix_guard Σ Γ mfix ->
    All (fun ob => TPw Σ Γ (ob_lambda ob) (ob_pi ob) × TPw Σ Γ (ob_pi ob) (tSort (ob_pi_sort ob))) (guard_obligations Σ mfix) ->
    All (fun ob => (Σx ⨾ Γ ⊢ ob_lambda ob : ob_pi ob) × (Σx ⨾ Γ ⊢ ob_pi ob : tSort (ob_pi_sort ob))) (guard_obligations Σx mfix).
  Proof using cf gc gcc Σ0 φ Σ' ext.
    intros hg H. rw (PCUICGuardObligations.fix_obligation_list_agree Σ Σx Γ mfix ext hg).
    eapply All_impl; tea. intros ob [[_ IH1] [_ IH2]]. split; [now apply IH1|now apply IH2].
  Qed.

  Lemma dconst_wk c decl : declared_constant Σ c decl -> declared_constant Σx c decl.
  Proof using cf Σ0 φ Σ' ext. intro; eapply lookup_agree_declared_constant; tea. Qed.

  Lemma dind_wk ind mdecl idecl :
    declared_inductive Σ ind mdecl idecl -> declared_inductive Σx ind mdecl idecl.
  Proof using cf Σ0 φ Σ' ext. intro; eapply lookup_agree_declared_inductive; tea. Qed.

  Lemma dctor_wk ref mdecl idecl cdecl :
    declared_constructor Σ ref mdecl idecl cdecl ->
    declared_constructor Σx ref mdecl idecl cdecl.
  Proof using cf Σ0 φ Σ' ext. intro; eapply lookup_agree_declared_constructor; tea. Qed.

  Lemma dproj_wk ref mdecl idecl cdecl pdecl :
    declared_projection Σ ref mdecl idecl cdecl pdecl ->
    declared_projection Σx ref mdecl idecl cdecl pdecl.
  Proof using cf Σ0 φ Σ' ext. intro; eapply lookup_agree_declared_projection; tea. Qed.

  Lemma sreg_wk n : string_registered Σ0 n -> string_registered Σ' n.
  Proof using cf Σ0 φ Σ' ext. now apply lookup_agree_string_registered. Qed.

  Lemma primc_wk t k : primitive_constant Σ t = Some k -> primitive_constant Σx t = Some k.
  Proof using cf Σ0 φ Σ' ext. apply (lookup_agree_primitive_constant Σ0 Σ'); tea. Qed.

End Helpers.

Create HintDb wk.
#[local] Hint Resolve lt_wk wfl_wk odt_wk odb_wk ctxi_wk csc_wk cbt_wk
  prim_wk isrel_wk isirrel_wk all3_wk conv_ctx_inst_wk
  conv_predicate_wk conv_branches_wk conv_mfixpoint_wk conv_mfixpoint_up_wk conv_prims_wk
  wfsort_wk wfuniv_wk cie_wk csort_wk lsort_wk cui_wk cuiv_wk cindu_wk cctru_wk
 wffix_wk    wfcofix_wk fixg_wk cofixg_wk  obs_wk
  dconst_wk dind_wk dctor_wk dproj_wk primc_wk sreg_wk : wk.

(** Every direct recursive premise arrives as an implication
    [forall Σ', wf Σ' -> extends Σ0 Σ' -> ...]; [spec_ih] discharges the three
    arguments once and for all, leaving plain derivations over [Σ']. *)
Ltac spec_ih :=
  repeat match goal with
  | H : forall Σ'' : global_env, lookup_agree _ Σ'' -> _ |- _ =>
      specialize (H _ ltac:(eassumption))
  end.

Theorem weakening_env_all {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ0 : global_env) (φ : universes_decl) :
  (forall Γ t T, (Σ0, φ) ⨾ Γ ⊢ t : T -> weaken_ty (Σ0, φ) Γ t T)
  × (forall Γ  t u A, @convSpec0 cf gc typing (Σ0, φ) Γ  t u A ->
       weaken_cu (Σ0, φ) Γ  t u A).
Proof using Type.
  clear positivity_stable positivity_criterion.
  apply typing_convSpec0_ind; unfold weaken_ty, weaken_cu.
  all: intros; spec_ih.
  (* --- the 15 typing constructors ------------------------------------ *)
  - eapply type_Rel; eauto with wk.
  - eapply type_Sort; eauto with wk.
  - eapply type_Prod; eauto with wk.
  - eapply type_Lambda; eauto with wk.
  - eapply type_LetIn; eauto with wk.
  - eapply type_App; eauto with wk.
  - eapply type_Const; eauto with wk.
  - eapply type_Ind; eauto with wk.
  - eapply type_Construct; eauto with wk.
  - eapply type_Case; eauto 8 with wk.
  - eapply type_Proj; eauto with wk.
  - eapply type_Fix; eauto with wk.
  - eapply type_CoFix; eauto with wk.
  - eapply type_Prim; eauto with wk.
  - eapply type_Conv; eauto with wk.
  - eapply type_Up; eauto with wk.
  - eapply type_Raise; eauto with wk.
  - eapply type_Lower; eauto with wk.
  - eapply type_UpA; eauto with wk.
  - eapply type_Nat with (view := view);[eauto with wk|].
    destruct H0 as [_ lookups _ _]. now apply lookups.
  - eapply type_Str; eauto with wk.
  (* --- the 29 convSpec0 constructors --------------------------------- *)
  - eapply conv_Trans; eauto with wk.
  - eapply conv_Sym; eauto with wk.
  - eapply conv_Refl; eauto with wk.
  - eapply conv_Conv; eauto with wk.
  - eapply conv_Ind; eauto with wk.
  - eapply conv_Construct; eauto with wk.
  - eapply conv_Sort; eauto with wk.
  - eapply conv_Const; eauto with wk.
  - eapply conv_App; eauto with wk.
  - eapply conv_Lambda; eauto with wk.
  - eapply conv_Prod; eauto with wk.
  - eapply conv_LetIn; eauto with wk.
  - eapply conv_Case; eauto with wk.
  - eapply conv_Proj; eauto with wk.
  - eapply conv_Fix; eauto with wk.
  - eapply conv_CoFix; eauto with wk.
  - eapply conv_Prim; eauto with wk.
  - eapply conv_beta; eauto with wk.
  - eapply conv_zeta; eauto with wk.
  - eapply conv_rel; eauto with wk.
  (* the declared relevance is an equation on [idecl], carried across
     unchanged *)
  - eapply conv_iota_rel; eauto with wk.
  - eapply conv_iota_irrel; eauto with wk.
  - eapply conv_fix; eauto with wk.
  - eapply conv_cofix_proj; eauto with wk.
  - eapply conv_delta; eauto with wk.
  - eapply conv_proj; eauto with wk.
  - eapply conv_quot_lift; eauto with wk.
  - eapply conv_quot_ind; eauto with wk.
  - eapply conv_PI; eauto with wk.
  - eapply conv_η_fun; eauto with wk.
  - eapply conv_η_record; eauto with wk.
  - eapply conv_Raise; eauto with wk.
  - eapply conv_Lower; eauto with wk.
  - eapply conv_Up; eauto with wk.
  - eapply conv_up_refl; eauto with wk.
  - eapply conv_up_up; eauto with wk.
  - eapply conv_up_Prod; eauto with wk.
  - eapply conv_up_dom; eauto with wk.
  - eapply conv_case_up; eauto with wk.
  - eapply conv_fix_up; eauto with wk.
  - eapply conv_cofix_up; eauto with wk.
  - eapply conv_UpA; eauto with wk.
  - eapply conv_upA_beta; eauto with wk.
  - eapply conv_up_Ind; eauto with wk.
  - eapply conv_Construct_irr; eauto with wk.
  - eapply conv_nat_view; eauto with wk.
  - eapply conv_str_view; eauto with wk.

Qed.

(** ** The two judgements, packaged for a general [Σ : global_env_ext]. *)

(** The core, along LOOKUP AGREEMENT and with nothing asked of the target. *)
Lemma weakening_env_typing_lookup {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ t T :
  Σ ⨾ Γ ⊢ t : T ->
  forall Σ', lookup_agree Σ.1 Σ' -> (Σ', Σ.2) ⨾ Γ ⊢ t : T.
Proof. destruct Σ as [Σ1 φ1]. apply weakening_env_all. Qed.

Lemma weakening_env_convSpec0_lookup {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ  t u A :
  @convSpec0 cf gc typing Σ Γ  t u A ->
  forall Σ', lookup_agree Σ.1 Σ' -> @convSpec0 cf gc typing (Σ', Σ.2) Γ  t u A.
Proof. destruct Σ as [Σ1 φ1]. apply weakening_env_all. Qed.

(** The [extends] form, which is what the rest of the tree uses: a well formed
    target turns an extension into lookup agreement. *)
Lemma weakening_env_typing {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ t T :
  Σ ⨾ Γ ⊢ t : T ->
  forall Σ', wf Σ' -> extends Σ.1 Σ' -> (Σ', Σ.2) ⨾ Γ ⊢ t : T.
Proof.
  intros h Σ' wfΣ' ext. eapply weakening_env_typing_lookup; tea.
  now eapply extends_lookup_agree.
Qed.

Lemma weakening_env_convSpec0 {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ  t u A :
  @convSpec0 cf gc typing Σ Γ  t u A ->
  forall Σ', wf Σ' -> extends Σ.1 Σ' -> @convSpec0 cf gc typing (Σ', Σ.2) Γ  t u A.
Proof.
  intros h Σ' wfΣ' ext. eapply weakening_env_convSpec0_lookup; tea.
  now eapply extends_lookup_agree.
Qed.

Lemma weakening_env_convSpec {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ t u A :
  Σ ⨾ Γ ⊢ t ≡ u : A ->
  forall Σ', wf Σ' -> extends Σ.1 Σ' -> (Σ', Σ.2) ⨾ Γ ⊢ t ≡ u : A.
Proof. apply weakening_env_convSpec0. Qed.

Lemma weakening_env_lift_typing_lookup {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ j :
  lift_typing typing Σ Γ j ->
  forall Σ', lookup_agree Σ.1 Σ' -> lift_typing typing (Σ', Σ.2) Γ j.
Proof.
  intros Hj Σ' ext.
  apply lift_typing_impl with (1 := Hj); intros ?? HT.
  now eapply weakening_env_typing_lookup.
Qed.

Lemma weakening_env_lift_typing {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ j :
  lift_typing typing Σ Γ j ->
  forall Σ', wf Σ' -> extends Σ.1 Σ' -> lift_typing typing (Σ', Σ.2) Γ j.
Proof.
  intros Hj Σ' wfΣ' ext.
  apply lift_typing_impl with (1 := Hj); intros ?? HT.
  now eapply weakening_env_typing.
Qed.

Lemma weakening_env_wf_local {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ :
  wf_local Σ Γ ->
  forall Σ', wf Σ' -> extends Σ.1 Σ' -> wf_local (Σ', Σ.2) Γ.
Proof.
  intros wfΓ Σ' wfΣ' ext.
  eapply All_local_env_impl; tea. intros Γ1 j Hj.
  now eapply weakening_env_lift_typing.
Qed.

(** ** [weakening_env] as an [env_prop], the statement upstream states. *)
Lemma weakening_env {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} :
  env_prop (fun Σ Γ t T =>
              forall Σ', wf Σ -> wf Σ' -> extends Σ.1 Σ' -> (Σ', Σ.2) ⨾ Γ ⊢ t : T)
           (fun Σ Γ j =>
              forall Σ', wf Σ -> wf Σ' -> extends Σ.1 Σ' -> lift_typing typing (Σ', Σ.2) Γ j)
           (fun Σ Γ =>
             forall Σ', wf Σ -> wf Σ' -> extends Σ.1 Σ' -> wf_local (Σ', Σ.2) Γ).
Proof.
  intros Σ wfΣ Γ t T ty. split; [|split].
  - eapply on_global_env_impl; [|exact wfΣ].
    intros Σ1 Γ1 j _ _ Hj Σ'' wf1 wf2 ext.
    now eapply weakening_env_lift_typing.
  - intros Σ' wf1 wf2 ext.
    eapply weakening_env_wf_local; tea. exact (typing_wf_local ty).
  - intros Σ' wf1 wf2 ext. now eapply weakening_env_typing.
Qed.

(** ** The corollaries: [declared_*_inv] instantiated at typing.

    They need weakening of typing in the AMBIENT environment, which is
    [weaken_env_prop_typing] below, AND in the ARITIES environment, which is the
    open obligation the fully applied nodes leave.  It is a section hypothesis, so
    that it shows up in the type of every corollary until it is proved.

    It is not provable as stated, and that is what has to be decided: the
    transport runs from [arities_env Σ kn mdecl], where [Σ] is the PREFIX at which
    the block was checked and [kn] is fresh, to [arities_env Σ' kn mdecl], where
    [Σ'] already declares the block.  The target is not well formed, because
    [kn] occurs twice, and [extends] does not hold between the two, because it
    tracks the whole [lookup_globals] list and the target's list at [kn] gains an
    entry.  The transport is nevertheless TRUE, since the arities declaration
    shadows the block's own and every lookup the source can make agrees, but
    proving it needs a weakening of typing along lookup agreement rather than
    along [extends]. *)

Lemma weaken_env_prop_typing {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} :
  weaken_env_prop (lift_typing typing) (lift_typing typing).
Proof.
  do 2 red. intros Σ Σ' φ wfΣ wfΣ' Hext Γ j Hj.
  now eapply (weakening_env_lift_typing (Σ, φ)).
Qed.

#[local] Hint Unfold weaken_env_prop weaken_env_prop_gen : pcuic.

(** ** The arities obligation, discharged

    The transport runs from [arities_env Σ kn mdecl], where [Σ] is the prefix at
    which the block was checked, to [arities_env Σ' kn mdecl], where [Σ'] already
    declares the block.  That target is NOT well formed, since [kn] occurs twice,
    and [extends] does NOT hold between the two, since it compares whole
    [lookup_globals] lists and the target's list at [kn] gains an entry.  What
    does hold is LOOKUP AGREEMENT: the arities declaration shadows the block's
    own, so every lookup the source can make the target answers the same way.
    That is exactly what [weakening_env_lift_typing_lookup] runs on. *)
Lemma weaken_arities_prop_typing {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} :
  weaken_arities_prop (lift_typing typing) (lift_typing typing).
Proof.
  intros Σ Σ' φ kn mdecl wfΣ wfΣ' ext Γ j Hj.
  eapply (weakening_env_lift_typing_lookup
            (arities_env (Σ, φ) kn mdecl) Γ j Hj).
  apply lookup_agree_arities. now eapply extends_lookup_agree.
Qed.

Section ArityWeakening.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.

(** The [declared_*_inv] family asks for the [extends_decls] and
    [strictly_extends_decls] variants; the one proof at [extends] serves both. *)
Definition arities_wk_of R {sub : CRelationClasses.subrelation R extends} :
  weaken_arities_prop_gen (lift_typing typing) R (lift_typing typing) :=
  weaken_arities_prop_gen_mono sub weaken_arities_prop_typing.

Lemma on_declared_constant {Σ cst decl} :
  wf Σ -> declared_constant Σ cst decl ->
  on_constant_decl (lift_typing typing) (Σ, cst_universes decl) cst decl.
Proof.
  intros wfΣ Hd.
  eapply declared_constant_inv; tea.
  - exact weaken_env_prop_typing.
  - exact (arities_wk_of strictly_extends_decls).
Qed.

Lemma weaken_wf_local (Σ : global_env_ext) Σ' Γ :
  wf Σ -> extends Σ Σ' -> wf Σ' -> wf_local Σ Γ -> wf_local (Σ', Σ.2) Γ.
Proof.
  intros * wfΣ Hext wfΣ' wfΓ.
  eapply (env_prop_wf_local weakening_env); eauto.
Qed.

Lemma on_declared_minductive {Σ ref decl} :
  wf Σ ->
  declared_minductive Σ ref decl ->
  on_inductive (lift_typing typing) (Σ, ind_universes decl) ref decl.
Proof.
  intros wfΣ Hdecl.
  apply (declared_minductive_inv weaken_env_prop_typing (arities_wk_of _) wfΣ wfΣ Hdecl).
Qed.

Lemma on_declared_inductive {Σ ref mdecl idecl} {wfΣ : wf Σ} :
  declared_inductive Σ ref mdecl idecl ->
  on_inductive (lift_typing typing) (Σ, ind_universes mdecl) (inductive_mind ref) mdecl *
  on_ind_body (lift_typing typing) (Σ, ind_universes mdecl) (inductive_mind ref) mdecl (inductive_ind ref) idecl.
Proof.
  intros Hdecl.
  split.
  - destruct Hdecl as [Hmdecl _]. now apply on_declared_minductive in Hmdecl.
  - apply (declared_inductive_inv weaken_env_prop_typing (arities_wk_of _) wfΣ wfΣ Hdecl).
Defined.

Lemma on_declared_constructor {Σ ref mdecl idecl cdecl}
  {wfΣ : wf Σ}
  (Hdecl : declared_constructor Σ ref mdecl idecl cdecl) :
  on_inductive (lift_typing typing) (Σ, ind_universes mdecl)
               (inductive_mind (fst ref)) mdecl *
  on_ind_body (lift_typing typing) (Σ, ind_universes mdecl)
              (inductive_mind (fst ref)) mdecl (inductive_ind (fst ref)) idecl *
  ∑ ind_ctor_sort,
    let onib := declared_inductive_inv weaken_env_prop_typing (arities_wk_of _) wfΣ wfΣ (let (x, _) := Hdecl in x) in
    ProofProduct (nth_error (ind_cunivs onib) ref.2 = Some ind_ctor_sort)
      (on_constructor (lift_typing typing) (Σ, ind_universes mdecl)
                      (inductive_mind (fst ref)) mdecl (inductive_ind (fst ref))
                      idecl idecl.(ind_indices) cdecl ind_ctor_sort).
Proof.
  split.
  - destruct Hdecl; now apply on_declared_inductive.
  - apply (declared_constructor_inv weaken_env_prop_typing (arities_wk_of _) wfΣ wfΣ Hdecl).
Defined.

Lemma on_declared_projection {Σ ref mdecl idecl cdecl pdecl} {wfΣ : wf Σ}
  (Hdecl : declared_projection Σ ref mdecl idecl cdecl pdecl) :
  ProofProduct (idecl.(ind_ctors) = [cdecl])
    (on_inductive (lift_typing typing) (Σ, ind_universes mdecl) (inductive_mind ref.(proj_ind)) mdecl) *
  let oib := declared_inductive_inv weaken_env_prop_typing (arities_wk_of _) wfΣ wfΣ (let (x, _) := Hdecl in let (x, _) := x in x) in
  ProofProduct
    (on_projection mdecl idecl (inductive_mind ref.(proj_ind)) (inductive_ind ref.(proj_ind)) cdecl ref.(proj_arg) pdecl)
    (ProofProduct (ref.(proj_arg) < context_assumptions cdecl.(cstr_args))
      ((match oib.(ind_cunivs) with
        | [cs] => sorts_local_ctx (lift_typing typing)
            (arities_env (Σ, ind_universes mdecl)
              (inductive_mind ref.(proj_ind)) mdecl)
            (ind_params mdecl) (cstr_args cdecl) cs
        | _ => Empty_set
        end) *
       on_projections mdecl (inductive_mind ref.(proj_ind)) (inductive_ind ref.(proj_ind))
         idecl (idecl.(ind_indices)) cdecl)).
Proof.
  have hctors : idecl.(ind_ctors) = [cdecl].
  { pose proof (declared_projection_inv weaken_env_prop_typing (arities_wk_of _) wfΣ wfΣ Hdecl).
    move: X. destruct Hdecl. destruct d. cbn in *.
    move: e. destruct (ind_ctors idecl) as [|? []] => //.
    intros [= ->] => //. }
  split.
  - constructor; [exact hctors|]. destruct Hdecl as [[] ?]. now eapply on_declared_inductive.
  - pose proof (declared_projection_inv weaken_env_prop_typing (arities_wk_of _) wfΣ wfΣ Hdecl).
    destruct Hdecl. cbn in *. destruct d; cbn in *.
    now rw hctors in X.
Qed.

End ArityWeakening.

#[local] Hint Resolve weaken_wf_local | 100 : pcuic.

End AbstractPositivity.

Ltac spec_ih :=
  repeat match goal with
  | H : forall Σ'' : global_env, lookup_agree _ Σ'' -> _ |- _ =>
      specialize (H _ ltac:(eassumption))
  end.

Abbreviation TPw Σ :=
  (fun Δ t T => ((Σ ;;; Δ |- t : T) × weaken_ty Σ Δ t T)%type).
Abbreviation TPwΣ Σ :=
  (fun (_ : global_env_ext) Δ t T =>
     ((Σ ;;; Δ |- t : T) × weaken_ty Σ Δ t T)%type).
Abbreviation CPw Σ  :=
  (fun Δ t u A => ((@convSpec0 _ _ typing Σ Δ  t u A)
                   × weaken_cu Σ Δ  t u A)%type).
Create HintDb wk.

#[global]
Hint Resolve extends_wf_local extends_decls_wf_local extends_strictly_on_decls_wf_local strictly_extends_decls_wf_local : extends.
#[global]
Hint Resolve lookup_agree_wf_fixpoint lookup_agree_wf_cofixpoint : extends.
#[global]
Hint Unfold weaken_env_prop weaken_env_prop_gen : pcuic.
#[export]
Hint Resolve weaken_wf_local | 100 : pcuic.

Lemma comparison_positive_constructor_lookup
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ Σ' : global_env) φ kn md i T :
  positivity_lookup_agree Σ Σ' ->
  comparison_positive_constructor (convSpec0 typing) (Σ, φ) kn md i [] T ->
  comparison_positive_constructor (convSpec0 typing) (Σ', φ) kn md i [] T.
Proof.
  intros agreement positive.
  eapply comparison_positive_constructor_impl; [| | | | | |exact positive].
  - intros. now eapply positivity_reduction_lookup.
  - intros univs Γ t u A converted.
    exact (weakening_env_convSpec0_lookup (Σ, univs) Γ t u A converted Σ' agreement).
  - intros. now eapply positivity_reduction_lookup.
  - intros. now eapply lookup_agree_declared_inductive.
  - intros. now eapply positivity_lookup_fresh.
  - intros Γ t captures. eapply nested_capture_free_lookup; [|eassumption].
    intros name fresh. eapply positivity_lookup_fresh; eassumption.
Qed.

(** Stability of the production criterion uses lookup weakening. *)
#[export] Instance comparison_positivity_stable
    {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} :
    @PositivityStable (comparison_positivity_criterion (convSpec0 typing)).
Proof.
  constructor. intros Σ Σ' φ kn md agreement positive.
  eapply Alli_impl; [exact positive|]. intros i body accepted.
  eapply All_impl; [exact accepted|]. intros cd positive_cd.
  eapply comparison_positive_constructor_lookup; eassumption.
Qed.
