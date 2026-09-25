(* Distributed under the terms of the MIT license. *)
(** Environment weakening for typing and typed conversion, proved
   simultaneously because [type_Cumul] stores a conversion derivation. Longer
   notes: [proof-commentary.md#pcuicweakeningenvtyp]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils
  PCUICEquality PCUICUnivSubst PCUICCases
  PCUICTyping PCUICGuardCondition PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnv PCUICWeakeningEnvConv.
From Equations Require Import Equations.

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

Lemma extends_wf_local_gen `{cf : checker_flags} R Σ Γ (wfΓ : wf_local Σ Γ) :
  All_local_env_over (typing Σ)
      (fun Γ0 wfΓ (t T : term) ty =>
         forall Σ' : global_env,
           wf Σ' ->
           R Σ Σ' ->
           (Σ', Σ.2);;; Γ0 |- t : T
      ) Γ wfΓ ->
    forall Σ' : global_env, wf Σ' -> R Σ Σ' -> wf_local (Σ', Σ.2) Γ.
Proof.
  intros X0 Σ' H0.
  induction X0 in H0 |- *; try econstructor; simpl in *; intuition auto.
  - apply lift_sorting_it_impl with tu => //. intro; eauto.
  - apply lift_sorting_it_impl with tu => /=. all: intro; eauto.
Qed.

Definition extends_wf_local `{cf : checker_flags} := extends_wf_local_gen extends.
Definition extends_decls_wf_local `{cf : checker_flags} := extends_wf_local_gen extends_decls.
Definition extends_strictly_on_decls_wf_local `{cf : checker_flags} := extends_wf_local_gen extends_strictly_on_decls.
Definition strictly_extends_decls_wf_local `{cf : checker_flags} := extends_wf_local_gen strictly_extends_decls.
#[global]
Hint Resolve extends_wf_local extends_decls_wf_local extends_strictly_on_decls_wf_local strictly_extends_decls_wf_local : extends.

Lemma extends_check_recursivity_kind `{cf : checker_flags} Σ ind k Σ' : extends Σ Σ' -> wf Σ' ->
  check_recursivity_kind (lookup_env Σ) ind k -> check_recursivity_kind (lookup_env Σ') ind k.
Proof.
  intros ext wfΣ'.
  rw /check_recursivity_kind.
  destruct lookup_env eqn:Heq => //.
  eapply extends_lookup in Heq; eauto.
  now rw Heq.
Qed.

Lemma extends_wf_fixpoint `{cf : checker_flags} (Σ Σ' : global_env_ext) mfix : extends Σ Σ' -> wf Σ' ->
  wf_fixpoint Σ mfix -> wf_fixpoint Σ' mfix.
Proof.
  intros ext wfΣ'.
  unfold wf_fixpoint, wf_fixpoint_gen.
  move/andb_and => [] -> /=.
  destruct map_option_out as [[|ind inds]|]; auto.
  move/andb_and => [] /andb_and [-> hk] hp /=.
  rw (extends_check_recursivity_kind _ _ _ _ ext wfΣ' hk) /=.
  move: hp. rw /check_no_projections.
  destruct lookup_env eqn:Heq => //.
  eapply extends_lookup in Heq; eauto.
  now rw Heq.
Qed.

Lemma extends_wf_cofixpoint `{cf : checker_flags} (Σ Σ' : global_env_ext) mfix : extends Σ Σ' -> wf Σ' ->
  wf_cofixpoint Σ mfix -> wf_cofixpoint Σ' mfix.
Proof.
  intros ext wfΣ'.
  unfold wf_cofixpoint, wf_cofixpoint_gen.
  destruct map_option_out as [[|ind inds]|]; auto.
  move/andb_and => [->] /=.
  now apply extends_check_recursivity_kind.
Qed.
#[global]
Hint Resolve extends_wf_fixpoint extends_wf_cofixpoint : extends.

Lemma extends_primitive_constant Σ Σ' p t :
  extends Σ Σ' ->
  primitive_constant Σ p = Some t ->
  primitive_constant Σ' p = Some t.
Proof.
  intros [_ _ ext].
  unfold primitive_constant.
  case: ext => o [] o' [] o'' o'''.
  destruct p => //.
  - intros hr. now rw hr in o; depelim o.
  - intros hr. now rw hr in o'; depelim o'.
  - intros hr. now rw hr in o''; depelim o''.
  - intros hr. now rw hr in o'''; depelim o'''.
Qed.
Local Hint Resolve extends_primitive_constant : extends.

(* [weakening_env] (the env_prop giving weakening of typing over global env
   extension) is DROPPED: its [type_Cumul] case must transport the stored
   [cumulSpec0] derivation, which in this fork requires the simultaneous
   induction principle [typing_cumulSpec0_ind].  Nothing in stage 0 needs it.
   Consequently [weaken_env_prop_typing] and the [on_declared_*] /
   [weaken_wf_local] family built on it are dropped too. *)

Lemma weakening_on_global_decl_gen `{checker_flags} R P Σ Σ' φ kn decl :
  CRelationClasses.subrelation R extends ->
  weaken_env_prop_gen (lift_typing typing) R P ->
  wf Σ -> wf Σ' -> R Σ Σ' ->
  on_global_decl P (Σ, φ) kn decl ->
  on_global_decl P (Σ', φ) kn decl.
Proof.
  unfold weaken_env_prop_gen.
  intros HRext HPΣ wfΣ wfΣ' Hext.
  apply on_global_decl_impl_full.
  - intros Γ j. now eapply HPΣ.
  - intro. eapply (extends_wf_sort (Σ:=(Σ,φ)) Σ'); auto.
  - unfold check_constructors_smaller. intros l s Hs _.
    eapply Forall_impl; tea; cbn. intros.
    eapply Forall_impl; tea; simpl; intros.
    eapply leq_sort_subset; tea.
    apply weakening_env_global_ext_constraints; tea. now apply HRext.
Qed.

Definition weakening_on_global_decl `{checker_flags} P Σ Σ' φ kn decl :
  weaken_env_prop (lift_typing typing) P ->
  wf Σ -> wf Σ' -> extends Σ Σ' ->
  on_global_decl P (Σ, φ) kn decl ->
  on_global_decl P (Σ', φ) kn decl.
Proof. intro; eapply weakening_on_global_decl_gen; [ | eassumption ]; tc. Qed.
Lemma weakening_on_global_decl_ext `{checker_flags} P Σ Σ' φ kn decl :
  weaken_env_decls_prop (lift_typing typing) P ->
  wf Σ -> wf Σ' -> extends_decls Σ Σ' ->
  on_global_decl P (Σ, φ) kn decl ->
  on_global_decl P (Σ', φ) kn decl.
Proof. intro; eapply weakening_on_global_decl_gen; [ | eassumption ]; tc. Qed.
Lemma weakening_on_global_decl_strictly `{checker_flags} P Σ Σ' φ kn decl :
  weaken_env_strictly_on_decls_prop (lift_typing typing) P ->
  wf Σ -> wf Σ' -> extends_strictly_on_decls Σ Σ' ->
  on_global_decl P (Σ, φ) kn decl ->
  on_global_decl P (Σ', φ) kn decl.
Proof. intro; eapply weakening_on_global_decl_gen; [ | eassumption ]; tc. Qed.
Lemma weakening_on_global_decl_strictly_ext `{checker_flags} P Σ Σ' φ kn decl :
  weaken_env_strictly_decls_prop (lift_typing typing) P ->
  wf Σ -> wf Σ' -> strictly_extends_decls Σ Σ' ->
  on_global_decl P (Σ, φ) kn decl ->
  on_global_decl P (Σ', φ) kn decl.
Proof. intro; eapply weakening_on_global_decl_gen; [ | eassumption ]; tc. Qed.

Import CRelationClasses CMorphisms.
Lemma weakening_env_gen_lookup_on_global_env `{checker_flags} R P Σ Σ' c decl :
  subrelation R extends ->
  subrelation strictly_extends_decls R ->
  Transitive R ->
  weaken_env_prop_gen (lift_typing typing) R P ->
  wf Σ' -> wf Σ -> R Σ Σ' -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ', universes_decl_of_decl decl) c decl.
Proof.
  intros HRext1 HRext2 HTR HP wfΣ' wfΣ Hext HΣ.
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
    clear Hext; eapply weakening_on_global_decl_gen; [ .. | eassumption ]; eauto; [].
    destruct wfΣ as [? wfΣ]; inversion wfΣ; subst; split; tea.
  - destruct o. apply IHonΣ; auto.
    destruct wfΣ. split => //. now depelim o0.
Qed.

Lemma weakening_env_lookup_on_global_env `{checker_flags} P Σ Σ' c decl :
  weaken_env_prop (lift_typing typing) P ->
  wf Σ' -> wf Σ -> extends Σ Σ' -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ', universes_decl_of_decl decl) c decl.
Proof. eapply weakening_env_gen_lookup_on_global_env; tc. Qed.
Lemma weakening_env_decls_lookup_on_global_env `{checker_flags} P Σ Σ' c decl :
  weaken_env_decls_prop (lift_typing typing) P ->
  wf Σ' -> wf Σ -> extends_decls Σ Σ' -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ', universes_decl_of_decl decl) c decl.
Proof. eapply weakening_env_gen_lookup_on_global_env; tc. Qed.
Lemma weakening_env_strictly_decls_lookup_on_global_env `{checker_flags} P Σ Σ' c decl :
  weaken_env_strictly_decls_prop (lift_typing typing) P ->
  wf Σ' -> wf Σ -> strictly_extends_decls Σ Σ' -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ', universes_decl_of_decl decl) c decl.
Proof. eapply weakening_env_gen_lookup_on_global_env; tc. Qed.
Lemma weakening_env_strictly_on_decls_lookup_on_global_env `{checker_flags} P Σ Σ' c decl :
  weaken_env_strictly_on_decls_prop (lift_typing typing) P ->
  wf Σ' -> wf Σ -> extends_strictly_on_decls Σ Σ' -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ', universes_decl_of_decl decl) c decl.
Proof. eapply weakening_env_gen_lookup_on_global_env; tc. Qed.

(* we can fill weaken_env_strictly_decls_prop with any other weaken_env_*_prop, so we only include this version *)
Lemma weaken_lookup_on_global_env `{checker_flags} P Σ c decl :
  weaken_env_strictly_decls_prop (lift_typing typing) P ->
  wf Σ -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ, universes_decl_of_decl decl) c decl.
Proof.
  intros. eapply weakening_env_strictly_decls_lookup_on_global_env; tea; tc; reflexivity.
Qed.

Lemma declared_constant_inv `{checker_flags} Σ P cst decl :
  weaken_env_strictly_decls_prop (lift_typing typing) P ->
  wf Σ -> on_global_env P Σ ->
  declared_constant Σ cst decl ->
  on_constant_decl P (Σ, cst_universes decl) decl.
Proof.
  intros.
  unshelve eapply declared_constant_to_gen in H0; tea.
  eapply weaken_lookup_on_global_env in X1; eauto. apply X1.
Qed.

Lemma declared_minductive_inv `{checker_flags} {Σ P ind mdecl} :
  weaken_env_strictly_decls_prop (lift_typing typing) P ->
  wf Σ -> on_global_env P Σ ->
  declared_minductive Σ ind mdecl ->
  on_inductive P (Σ, ind_universes mdecl) ind mdecl.
Proof.
  intros.
  unshelve eapply declared_minductive_to_gen in H0; tea.
  eapply weaken_lookup_on_global_env in X1; eauto. apply X1.
Qed.

Lemma declared_inductive_inv `{checker_flags} {Σ P ind mdecl idecl} :
  weaken_env_strictly_decls_prop (lift_typing typing) P ->
  wf Σ -> on_global_env P Σ ->
  declared_inductive Σ ind mdecl idecl ->
  on_ind_body P (Σ, ind_universes mdecl) (inductive_mind ind) mdecl (inductive_ind ind) idecl.
Proof.
  intros.
  destruct H0 as [Hmdecl Hidecl].
  eapply declared_minductive_inv in Hmdecl; cbn in X; eauto.
  apply onInductives in Hmdecl.
  eapply nth_error_alli in Hidecl; eauto.
  apply Hidecl.
Qed.

Lemma weaken_decls_lookup_on_global_env `{checker_flags} P Σ c decl :
  weaken_env_decls_prop (lift_typing typing) P ->
  wf Σ -> on_global_env P Σ ->
  lookup_env Σ c = Some decl ->
  on_global_decl P (Σ, universes_decl_of_decl decl) c decl.
Proof.
  intros. eapply weakening_env_decls_lookup_on_global_env; eauto.
  split => //.
  - exists []; simpl; destruct Σ; eauto.
Qed.

Lemma declared_constructor_inv `{checker_flags} {Σ P mdecl idecl ref cdecl}
  (HP : weaken_env_strictly_decls_prop (lift_typing typing) P)
  (wfΣ : wf Σ)
  (HΣ : on_global_env P Σ)
  (Hdecl : declared_constructor Σ ref mdecl idecl cdecl) :
  ∑ cs,
  let onib := declared_inductive_inv HP wfΣ HΣ (let (x, _) := Hdecl in x) in
  nth_error onib.(ind_cunivs) ref.2 = Some cs
  × on_constructor P (Σ, ind_universes mdecl) mdecl
                   (inductive_ind ref.1) idecl idecl.(ind_indices) cdecl cs.
Proof.
  intros.
  destruct Hdecl as [Hidecl Hcdecl].
  set (declared_inductive_inv HP wfΣ HΣ Hidecl) as HH.
  clearbody HH. pose proof HH.(onConstructors) as HH'.
  eapply All2_nth_error_Some in Hcdecl; tea.
Defined.

Lemma declared_minductive_inv_decls `{checker_flags} {Σ P ind mdecl} :
  weaken_env_decls_prop (lift_typing typing) P ->
  wf Σ -> on_global_env P Σ ->
  declared_minductive Σ ind mdecl ->
  on_inductive P (Σ, ind_universes mdecl) ind mdecl.
Proof.
  intros.
  unshelve eapply declared_minductive_to_gen in H0; tea.
  eapply weaken_decls_lookup_on_global_env in X1; eauto. apply X1.
Qed.

Lemma declared_inductive_inv_decls `{checker_flags} {Σ P ind mdecl idecl} :
  weaken_env_decls_prop (lift_typing typing) P ->
  wf Σ -> on_global_env P Σ ->
  declared_inductive Σ ind mdecl idecl ->
  on_ind_body P (Σ, ind_universes mdecl) (inductive_mind ind) mdecl (inductive_ind ind) idecl.
Proof.
  intros.
  destruct H0 as [Hmdecl Hidecl].
  eapply declared_minductive_inv_decls in Hmdecl; cbn in X; eauto.
  apply onInductives in Hmdecl.
  eapply nth_error_alli in Hidecl; eauto.
  apply Hidecl.
Qed.

Lemma declared_constructor_inv_decls `{checker_flags} {Σ P mdecl idecl ref cdecl}
  (HP : weaken_env_decls_prop (lift_typing typing) P)
  (wfΣ : wf Σ)
  (HΣ : on_global_env P Σ)
  (Hdecl : declared_constructor Σ ref mdecl idecl cdecl) :
  ∑ cs,
  let onib := declared_inductive_inv_decls HP wfΣ HΣ (let (x, _) := Hdecl in x) in
  nth_error onib.(ind_cunivs) ref.2 = Some cs
  × on_constructor P (Σ, ind_universes mdecl) mdecl
                   (inductive_ind ref.1) idecl idecl.(ind_indices) cdecl cs.
Proof.
  intros.
  destruct Hdecl as [Hidecl Hcdecl].
  set (declared_inductive_inv_decls HP wfΣ HΣ Hidecl) as HH.
  clearbody HH. pose proof HH.(onConstructors) as HH'.
  eapply All2_nth_error_Some in Hcdecl; tea.
Defined.

Lemma declared_projection_inv `{checker_flags} {Σ P mdecl idecl cdecl ref pdecl} :
  forall (HP : weaken_env_strictly_decls_prop (lift_typing typing) P)
  (wfΣ : wf Σ)
  (HΣ : on_global_env P Σ)
  (Hdecl : declared_projection Σ ref mdecl idecl cdecl pdecl),
  match idecl.(ind_ctors) return Type with
  | [c] =>
    let oib := declared_inductive_inv HP wfΣ HΣ (let (x, _) := Hdecl in
      let (x, _) := x in x) in
    (match oib.(ind_cunivs) with
     | [cs] => sorts_local_ctx P (Σ, ind_universes mdecl) (arities_context (ind_bodies mdecl) ,,, ind_params mdecl) (cstr_args c) cs
     | _ => False
    end) *
    on_projections mdecl (inductive_mind ref.(proj_ind)) (inductive_ind ref.(proj_ind)) idecl (idecl.(ind_indices)) c *
    (ref.(proj_arg) < context_assumptions c.(cstr_args)) *
    on_projection mdecl idecl (inductive_mind ref.(proj_ind)) (inductive_ind ref.(proj_ind)) c ref.(proj_arg) pdecl
  | _ => False
  end.
Proof.
  intros.
  destruct (declared_inductive_inv HP wfΣ HΣ (let (x, _) := Hdecl in let (x, _) := x in x)) in *.
  destruct Hdecl as [Hidecl [Hcdecl Hnpar]]. simpl.
  move: onProjections. generalize (nth_error_Some_length Hcdecl).
  case: (ind_projs idecl) => //= .
  { lia. }
  destruct (ind_ctors idecl) as [|? []]; try contradiction.
  destruct ind_cunivs as [|? []]; try contradiction; depelim onConstructors.
  2:{ depelim onConstructors. }
  intuition auto.
  - destruct onProjections.
    destruct (ind_ctors idecl) as [|? []]; simpl in *; try discriminate.
    inv onConstructors. now eapply on_cargs in o.
  - destruct onProjections. eapply nth_error_Some_length in Hcdecl. lia.
  - destruct onProjections.
    eapply nth_error_alli in Hcdecl; eauto.
    eapply Hcdecl.
Qed.


(** [extends_primitive_constant] and the guard transports are only [Local]
    hints upstream; the weakening proof needs them in the [extends] database. *)
#[local] Hint Resolve extends_primitive_constant : extends.
#[local] Hint Resolve fix_guard_extends cofix_guard_extends : extends.

(** ** The motive pair.

    [Ptyping] and [Pcumul] say the very same thing about the two judgements:
    the derivation survives replacing the global environment by any well
    formed extension of it, the universe declaration [Σ.2] staying put. *)
Definition weaken_ty {cf} (Σ : global_env_ext) (Γ : context) (t T : term) : Type :=
  forall Σ', wf Σ' -> extends Σ.1 Σ' -> (Σ', Σ.2) ;;; Γ |- t : T.

Definition weaken_cu {cf} (Σ : global_env_ext) (Γ : context) (pb : conv_pb)
  (t u A : term) : Type :=
  forall Σ', wf Σ' -> extends Σ.1 Σ' -> @cumulSpec0 cf typing (Σ', Σ.2) Γ pb t u A.

(** The conjoined relations at which [typing_cumulSpec0_ind] hands over the
    nested premises. *)
Abbreviation TPw Σ :=
  (fun Δ t T => ((Σ ;;; Δ |- t : T) × weaken_ty Σ Δ t T)%type).
Abbreviation TPwΣ Σ :=
  (fun (_ : global_env_ext) Δ t T =>
     ((Σ ;;; Δ |- t : T) × weaken_ty Σ Δ t T)%type).
Abbreviation CPw Σ pb :=
  (fun Δ t u A => ((@cumulSpec0 _ typing Σ Δ pb t u A)
                   × weaken_cu Σ Δ pb t u A)%type).

(** ** Un-conjoining helpers.

    Each nested premise arrives at the conjoined relation and has to be pushed
    back down to the plain relation over [Σ']. *)
Section Helpers.
  Context {cf : checker_flags}.
  Context (Σ0 : global_env) (φ : universes_decl).
  Local Abbreviation Σ := ((Σ0, φ) : global_env_ext).
  Context (Σ' : global_env) (wfΣ' : wf Σ') (ext : extends Σ0 Σ').
  Local Abbreviation Σx := ((Σ', φ) : global_env_ext).

  Lemma lt_wk Γ j : lift_typing1 (TPw Σ) Γ j -> lift_typing typing Σx Γ j.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intro H. apply lift_typing_impl with (1 := H).
    intros ?? [_ IH]. now apply IH.
  Qed.

  Lemma wfl_wk Γ : All_local_env (lift_typing1 (TPw Σ)) Γ -> wf_local Σx Γ.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intro H. eapply All_local_env_impl; tea. intros ???. now apply lt_wk.
  Qed.

  Lemma odt_wk Γ mfix :
    All (on_def_type (lift_typing1 (TPw Σ)) Γ) mfix ->
    All (on_def_type (lift_typing typing Σx) Γ) mfix.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intro H. eapply All_impl; tea. intros ??. now apply lt_wk.
  Qed.

  Lemma odb_wk types Γ mfix :
    All (on_def_body (lift_typing1 (TPw Σ)) types Γ) mfix ->
    All (on_def_body (lift_typing typing Σx) types Γ) mfix.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intro H. eapply All_impl; tea. intros ??. now apply lt_wk.
  Qed.

  Lemma ctxi_wk Γ args Δ :
    ctx_inst (TPwΣ Σ Σ) Γ args Δ -> ctx_inst (typing Σx) Γ args Δ.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intro H. eapply ctx_inst_impl; tea. intros ?? [_ IH]. now apply IH.
  Qed.

  Lemma csc_wk Γ ci p ps mdecl idecl indices predctx :
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 (TPw Σ)) Δ)
      (TPwΣ Σ) Σ Γ ci p ps mdecl idecl indices predctx ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σx Γ ci p ps
      mdecl idecl indices predctx.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intros []. econstructor; tea.
    - eapply weakening_env_consistent_instance; tea.
    - now apply wfl_wk.
    - now apply ctxi_wk.
  Qed.

  Lemma cbt_wk Γ ci p ps mdecl idecl ptm brs :
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 (TPw Σ)) Δ)
      (TPwΣ Σ) Σ Γ ci p ps mdecl idecl ptm brs ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σx Γ ci p ps
      mdecl idecl ptm brs.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intros [wf_brs brs_ty]. econstructor; tea.
    eapply All2i_impl; tea. cbn.
    intros i cdecl br [Hctx [Hwf [[_ Hbod] [_ Hty]]]].
    split; [exact Hctx|].
    split; [now apply wfl_wk|].
    split; auto.
  Qed.

  Lemma prim_wk Γ p :
    primitive_typing_hyps (TPwΣ Σ) Σ Γ p -> primitive_typing_hyps typing Σx Γ p.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intro h. destruct h as [i|f|s|a wfl [_ hty] [_ hdef] hvalue].
    1-3: constructor.
    constructor.
    - eapply (extends_wf_universe (Σ := Σ) Σ'); tea.
    - now apply hty.
    - now apply hdef.
    - eapply All_impl; tea. now intros ? [_ IH].
  Qed.

  Lemma isrel_wk Γ A : is_relevant (TPwΣ Σ) Σ Γ A -> is_relevant typing Σx Γ A.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intros [s [[_ IH] Hr]]. exists s. split; auto.
  Qed.

  Lemma isirrel_wk Γ A : is_irrelevant (TPwΣ Σ) Σ Γ A -> is_irrelevant typing Σx Γ A.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intros [s [[_ IH] Hr]]. exists s. split; auto.
  Qed.

  Lemma all3_wk Γ l1 l2 l3 :
    All3 (CPw Σ Conv Γ) l1 l2 l3 ->
    All3 (fun t u A => @cumulSpec0 cf typing Σx Γ Conv t u A) l1 l2 l3.
  Proof using Σ0 φ Σ' wfΣ' ext.
    induction 1; constructor; auto. now destruct r as [_ IH].
  Qed.

  Lemma cumul_ctx_inst_wk Γ inst inst' Δ :
    cumul_ctx_inst (CPw Σ Conv) Γ inst inst' Δ ->
    cumul_ctx_inst (fun Γ t u A => @cumulSpec0 cf typing Σx Γ Conv t u A)
      Γ inst inst' Δ.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intro h. refine (cumul_ctx_inst_impl h _).
    intros t u A [_ ih]. exact (ih Σ' wfΣ' ext).
  Qed.

  (** The two-sided walk over a SPINE, which [cumul_predicate] and
      [cumul_Proj] use. *)
  Lemma cumul_spine_inst_wk Γ sp sp' Δ :
    cumul_spine_inst (CPw Σ Conv) Γ sp sp' Δ ->
    cumul_spine_inst (fun Γ t u A => @cumulSpec0 cf typing Σx Γ Conv t u A)
      Γ sp sp' Δ.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intro h. refine (cumul_spine_inst_impl h _).
    (* the walk goes under the annotation's binder, so the implication is
       quantified over the context as well *)
    intros Ξ t u A [_ ih]. exact (ih Σ' wfΣ' ext).
  Qed.

  Lemma cumpred_wk Γ p p' ptel ps :
    cumul_predicate (CPw Σ Conv) (compare_universe Σ Conv) Γ p p' ptel ps ->
    cumul_predicate (fun Γ t u A => @cumulSpec0 cf typing Σx Γ Conv t u A)
      (compare_universe Σx Conv) Γ p p' ptel ps.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intros [Hpars [Huniv [Hctx [_ Hret]]]].
    refine (_ , (_ , (Hctx , _))).
    - now apply cumul_spine_inst_wk.
    - eapply cmp_universe_instance_impl; tea.
      now eapply subrel_extends_cmp_universe.
    - now apply Hret.
  Qed.

  Lemma cumbrs_wk Γ p brs brs' typs :
    cumul_branches (CPw Σ Conv) Γ p brs brs' typs ->
    cumul_branches (fun Γ t u A => @cumulSpec0 cf typing Σx Γ Conv t u A)
      Γ p brs brs' typs.
  Proof using Σ0 φ Σ' wfΣ' ext.
    unfold cumul_branches, cumul_branch.
    induction 1; constructor; auto.
    destruct r as [Hctx [_ IH]]. split; auto.
  Qed.

  (** As in [PCUICCumulSize.all2_mfix_conj]: the element predicate mentions
      [fix_context mfix], the very list the [All2] ranges over, so the
      induction has to be run with that context as a separate parameter. *)
  Lemma all2_mfix_wk Γ Δ (mfix mfix' : mfixpoint) :
    All2 (fun d d' =>
      (CPw Σ Conv Γ d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (CPw Σ Conv (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)
      × d.(dsort) = d'.(dsort)) mfix mfix' ->
    All2 (fun d d' =>
      (@cumulSpec0 cf typing Σx Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (@cumulSpec0 cf typing Σx (Γ ,,, Δ) Conv d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)
      × d.(dsort) = d'.(dsort)) mfix mfix'.
  Proof using Σ0 φ Σ' wfΣ' ext.
    intro H. induction H as [|x y l l' r rs IH]; constructor.
    - destruct r as [[_ Hty] [[_ Hbod] [Hrarg [Hname Hsort]]]].
      refine (_ , (_ , (Hrarg , (Hname , Hsort)))).
      + now apply Hty.
      + now apply Hbod.
    - exact IH.
  Qed.

  Lemma cummfix_wk Γ (mfix mfix' : mfixpoint) :
    cumul_mfixpoint (CPw Σ Conv) Γ mfix mfix' ->
    cumul_mfixpoint (fun Γ t u A => @cumulSpec0 cf typing Σx Γ Conv t u A)
      Γ mfix mfix'.
  Proof using Σ0 φ Σ' wfΣ' ext.
    exact (all2_mfix_wk Γ (fix_context mfix) mfix mfix').
  Qed.

  (** Side conditions that mention the global environment only through the
      universe graph or through a lookup. *)
  Lemma wfsort_wk s : wf_sort Σ s -> wf_sort Σx s.
  Proof using Σ0 φ Σ' wfΣ' ext. apply (extends_wf_sort (Σ := Σ) Σ'); tea. Qed.

  Lemma wfuniv_wk u : wf_universe Σ u -> wf_universe Σx u.
  Proof using Σ0 φ Σ' wfΣ' ext. apply (extends_wf_universe (Σ := Σ) Σ'); tea. Qed.

  Lemma cie_wk ctrs u :
    consistent_instance_ext Σ ctrs u -> consistent_instance_ext Σx ctrs u.
  Proof using Σ0 φ Σ' wfΣ' ext. apply weakening_env_consistent_instance; tea. Qed.

  Lemma csort_wk pb s s' : compare_sort Σ pb s s' -> compare_sort Σx pb s s'.
  Proof using Σ0 φ Σ' wfΣ' ext. apply subrelations_compare_extends; tea. Qed.

  Lemma cui_wk u u' :
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    cmp_universe_instance (compare_universe Σx Conv) u u'.
  Proof using Σ0 φ Σ' wfΣ' ext.
    apply cmp_universe_instance_impl. now eapply subrel_extends_cmp_universe.
  Qed.

  Lemma cindu_wk pb i napp u u' :
    cumul_Ind_univ Σ pb i napp u u' -> cumul_Ind_univ Σx pb i napp u u'.
  Proof using Σ0 φ Σ' wfΣ' ext.
    apply (cmp_global_instance_weaken_env (P := lift_typing typing)); tea.
    all: now eapply subrel_extends_cmp_universe.
  Qed.

  Lemma cctru_wk pb i k napp u u' :
    cumul_Construct_univ Σ pb i k napp u u' -> cumul_Construct_univ Σx pb i k napp u u'.
  Proof using Σ0 φ Σ' wfΣ' ext.
    apply (cmp_global_instance_weaken_env (P := lift_typing typing)); tea.
    all: now eapply subrel_extends_cmp_universe.
  Qed.

  Lemma wffix_wk mfix : wf_fixpoint Σ mfix -> wf_fixpoint Σx mfix.
  Proof using Σ0 φ Σ' wfΣ' ext. apply extends_wf_fixpoint; tea. Qed.

  Lemma wfcofix_wk mfix : wf_cofixpoint Σ mfix -> wf_cofixpoint Σx mfix.
  Proof using Σ0 φ Σ' wfΣ' ext. apply extends_wf_cofixpoint; tea. Qed.

  Lemma fixg_wk Γ mfix : fix_guard Σ Γ mfix -> fix_guard Σx Γ mfix.
  Proof using Σ0 φ Σ' wfΣ' ext. apply fix_guard_extends; tea. Qed.

  Lemma cofixg_wk Γ mfix : cofix_guard Σ Γ mfix -> cofix_guard Σx Γ mfix.
  Proof using Σ0 φ Σ' wfΣ' ext. apply cofix_guard_extends; tea. Qed.

  Lemma dconst_wk c decl : declared_constant Σ c decl -> declared_constant Σx c decl.
  Proof using Σ0 φ Σ' wfΣ' ext. intro; eapply weakening_env_declared_constant; tea. Qed.

  Lemma dind_wk ind mdecl idecl :
    declared_inductive Σ ind mdecl idecl -> declared_inductive Σx ind mdecl idecl.
  Proof using Σ0 φ Σ' wfΣ' ext. intro; eapply weakening_env_declared_inductive; tea. Qed.

  Lemma dctor_wk ref mdecl idecl cdecl :
    declared_constructor Σ ref mdecl idecl cdecl ->
    declared_constructor Σx ref mdecl idecl cdecl.
  Proof using Σ0 φ Σ' wfΣ' ext. intro; eapply weakening_env_declared_constructor; tea. Qed.

  Lemma dproj_wk ref mdecl idecl cdecl pdecl :
    declared_projection Σ ref mdecl idecl cdecl pdecl ->
    declared_projection Σx ref mdecl idecl cdecl pdecl.
  Proof using Σ0 φ Σ' wfΣ' ext. intro; eapply weakening_env_declared_projection; tea. Qed.

  Lemma primc_wk t k : primitive_constant Σ t = Some k -> primitive_constant Σx t = Some k.
  Proof using Σ0 φ Σ' wfΣ' ext. apply extends_primitive_constant; tea. Qed.

End Helpers.

Create HintDb wk.
#[local] Hint Resolve lt_wk wfl_wk odt_wk odb_wk ctxi_wk csc_wk cbt_wk
  prim_wk isrel_wk isirrel_wk all3_wk cumul_spine_inst_wk
  cumpred_wk cumbrs_wk cummfix_wk
  wfsort_wk wfuniv_wk cie_wk csort_wk cui_wk cindu_wk cctru_wk
  wffix_wk wfcofix_wk fixg_wk cofixg_wk
  dconst_wk dind_wk dctor_wk dproj_wk primc_wk : wk.

(** Every direct recursive premise arrives as an implication
    [forall Σ', wf Σ' -> extends Σ0 Σ' -> ...]; [spec_ih] discharges the three
    arguments once and for all, leaving plain derivations over [Σ']. *)
Ltac spec_ih :=
  repeat match goal with
  | H : forall Σ'' : global_env, wf Σ'' -> extends _ Σ'' -> _ |- _ =>
      specialize (H _ ltac:(eassumption) ltac:(eassumption))
  end.

Theorem weakening_env_all {cf : checker_flags} (Σ0 : global_env) (φ : universes_decl) :
  (forall Γ t T, (Σ0, φ) ;;; Γ |- t : T -> weaken_ty (Σ0, φ) Γ t T)
  × (forall Γ pb t u A, @cumulSpec0 cf typing (Σ0, φ) Γ pb t u A ->
       weaken_cu (Σ0, φ) Γ pb t u A).
Proof.
  apply typing_cumulSpec0_ind; unfold weaken_ty, weaken_cu.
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
  - eapply type_Case; eauto with wk.
  - eapply type_Proj; eauto with wk.
  - eapply type_Fix; eauto with wk.
  - eapply type_CoFix; eauto with wk.
  - eapply type_Cumul; eauto with wk.
  (* --- the 29 cumulSpec0 constructors --------------------------------- *)
  - eapply cumul_Trans; eauto with wk.
  - eapply cumul_Sym; eauto with wk.
  - eapply cumul_Refl; eauto with wk.
  - eapply cumul_Cumul; eauto with wk.
  - eapply cumul_Ind; eauto with wk.
  - eapply cumul_Construct; eauto with wk.
  - eapply cumul_Sort; eauto with wk.
  - eapply cumul_Const; eauto with wk.
  - eapply cumul_App; eauto with wk.
  - eapply cumul_Lambda; eauto with wk.
  - eapply cumul_Prod; eauto with wk.
  - eapply cumul_LetIn; eauto with wk.
  - eapply cumul_Case; eauto with wk.
  - eapply cumul_Proj; eauto with wk.
  - eapply cumul_Fix; eauto with wk.
  - eapply cumul_CoFix; eauto with wk.
  - eapply cumul_beta; eauto with wk.
  - eapply cumul_zeta; eauto with wk.
  - eapply cumul_rel; eauto with wk.
  (* the declared relevance is an equation on [idecl], carried across
     unchanged *)
  - eapply cumul_iota_rel; eauto with wk.
  - eapply cumul_iota_irrel; eauto with wk.
  - eapply cumul_fix; eauto with wk.
  - eapply cumul_cofix_case; eauto with wk.
  - eapply cumul_cofix_proj; eauto with wk.
  - eapply cumul_delta; eauto with wk.
  - eapply cumul_proj; eauto with wk.
  - eapply cumul_PI; eauto with wk.
  - eapply cumul_η_fun; eauto with wk.
  - eapply cumul_η_record; eauto with wk.
Qed.

(** ** The two judgements, packaged for a general [Σ : global_env_ext]. *)

Lemma weakening_env_typing {cf : checker_flags} (Σ : global_env_ext) Γ t T :
  Σ ;;; Γ |- t : T ->
  forall Σ', wf Σ' -> extends Σ.1 Σ' -> (Σ', Σ.2) ;;; Γ |- t : T.
Proof. destruct Σ as [Σ1 φ1]. apply weakening_env_all. Qed.

Lemma weakening_env_cumulSpec0 {cf : checker_flags} (Σ : global_env_ext) Γ pb t u A :
  @cumulSpec0 cf typing Σ Γ pb t u A ->
  forall Σ', wf Σ' -> extends Σ.1 Σ' -> @cumulSpec0 cf typing (Σ', Σ.2) Γ pb t u A.
Proof. destruct Σ as [Σ1 φ1]. apply weakening_env_all. Qed.

Lemma weakening_env_cumulSpec {cf : checker_flags} (Σ : global_env_ext) Γ t u A :
  Σ ;;; Γ |- t <=s u : A ->
  forall Σ', wf Σ' -> extends Σ.1 Σ' -> (Σ', Σ.2) ;;; Γ |- t <=s u : A.
Proof. apply weakening_env_cumulSpec0. Qed.

Lemma weakening_env_lift_typing {cf : checker_flags} (Σ : global_env_ext) Γ j :
  lift_typing typing Σ Γ j ->
  forall Σ', wf Σ' -> extends Σ.1 Σ' -> lift_typing typing (Σ', Σ.2) Γ j.
Proof.
  intros Hj Σ' wfΣ' ext.
  apply lift_typing_impl with (1 := Hj); intros ?? HT.
  now eapply weakening_env_typing.
Qed.

Lemma weakening_env_wf_local {cf : checker_flags} (Σ : global_env_ext) Γ :
  wf_local Σ Γ ->
  forall Σ', wf Σ' -> extends Σ.1 Σ' -> wf_local (Σ', Σ.2) Γ.
Proof.
  intros wfΓ Σ' wfΣ' ext.
  eapply All_local_env_impl; tea. intros Γ1 j Hj.
  now eapply weakening_env_lift_typing.
Qed.

(** ** [weakening_env] as an [env_prop], the statement upstream states. *)
Lemma weakening_env {cf : checker_flags} :
  env_prop (fun Σ Γ t T =>
              forall Σ', wf Σ -> wf Σ' -> extends Σ.1 Σ' -> (Σ', Σ.2) ;;; Γ |- t : T)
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

(** ** The corollaries: [declared_*_inv] instantiated at [weaken_env_prop_typing]. *)

Lemma weaken_env_prop_typing {cf : checker_flags} :
  weaken_env_prop (lift_typing typing) (lift_typing typing).
Proof.
  do 2 red. intros Σ Σ' φ wfΣ wfΣ' Hext Γ j Hj.
  now eapply (weakening_env_lift_typing (Σ, φ)).
Qed.

#[global]
Hint Unfold weaken_env_prop weaken_env_prop_gen : pcuic.

Lemma on_declared_constant {cf : checker_flags} {Σ cst decl} :
  wf Σ -> declared_constant Σ cst decl ->
  on_constant_decl (lift_typing typing) (Σ, cst_universes decl) decl.
Proof.
  intros.
  eapply declared_constant_inv; tea.
  exact weaken_env_prop_typing.
Qed.

Lemma weaken_wf_local {cf : checker_flags} (Σ : global_env_ext) Σ' Γ :
  wf Σ -> extends Σ Σ' -> wf Σ' -> wf_local Σ Γ -> wf_local (Σ', Σ.2) Γ.
Proof.
  intros * wfΣ Hext wfΣ' wfΓ.
  eapply (env_prop_wf_local weakening_env); eauto.
Qed.

#[global]
Hint Resolve weaken_wf_local | 100 : pcuic.

Lemma on_declared_minductive {cf : checker_flags} {Σ ref decl} :
  wf Σ ->
  declared_minductive Σ ref decl ->
  on_inductive (lift_typing typing) (Σ, ind_universes decl) ref decl.
Proof.
  intros wfΣ Hdecl.
  apply (declared_minductive_inv weaken_env_prop_typing wfΣ wfΣ Hdecl).
Qed.

Lemma on_declared_inductive {cf : checker_flags} {Σ ref mdecl idecl} {wfΣ : wf Σ} :
  declared_inductive Σ ref mdecl idecl ->
  on_inductive (lift_typing typing) (Σ, ind_universes mdecl) (inductive_mind ref) mdecl *
  on_ind_body (lift_typing typing) (Σ, ind_universes mdecl) (inductive_mind ref) mdecl (inductive_ind ref) idecl.
Proof.
  intros Hdecl.
  split.
  - destruct Hdecl as [Hmdecl _]. now apply on_declared_minductive in Hmdecl.
  - apply (declared_inductive_inv weaken_env_prop_typing wfΣ wfΣ Hdecl).
Defined.

Lemma on_declared_constructor {cf : checker_flags} {Σ ref mdecl idecl cdecl}
  {wfΣ : wf Σ}
  (Hdecl : declared_constructor Σ ref mdecl idecl cdecl) :
  on_inductive (lift_typing typing) (Σ, ind_universes mdecl)
               (inductive_mind (fst ref)) mdecl *
  on_ind_body (lift_typing typing) (Σ, ind_universes mdecl)
              (inductive_mind (fst ref)) mdecl (inductive_ind (fst ref)) idecl *
  ∑ ind_ctor_sort,
    let onib := declared_inductive_inv weaken_env_prop_typing wfΣ wfΣ (let (x, _) := Hdecl in x) in
     nth_error (ind_cunivs onib) ref.2 = Some ind_ctor_sort
    × on_constructor (lift_typing typing) (Σ, ind_universes mdecl)
                 mdecl (inductive_ind (fst ref))
                 idecl idecl.(ind_indices) cdecl ind_ctor_sort.
Proof.
  split.
  - destruct Hdecl; now apply on_declared_inductive.
  - apply (declared_constructor_inv weaken_env_prop_typing wfΣ wfΣ Hdecl).
Defined.

Lemma on_declared_projection {cf : checker_flags} {Σ ref mdecl idecl cdecl pdecl} {wfΣ : wf Σ}
  (Hdecl : declared_projection Σ ref mdecl idecl cdecl pdecl) :
  on_inductive (lift_typing typing) (Σ, ind_universes mdecl) (inductive_mind ref.(proj_ind)) mdecl *
  (idecl.(ind_ctors) = [cdecl]) *
  let oib := declared_inductive_inv weaken_env_prop_typing wfΣ wfΣ (let (x, _) := Hdecl in let (x, _) := x in x) in
  (match oib.(ind_cunivs) with
  | [cs] => sorts_local_ctx (lift_typing typing) (Σ, ind_universes mdecl)
      (arities_context (ind_bodies mdecl) ,,, ind_params mdecl) (cstr_args cdecl) cs
    | _ => False
  end) *
  on_projections mdecl (inductive_mind ref.(proj_ind)) (inductive_ind ref.(proj_ind)) idecl (idecl.(ind_indices)) cdecl *
  (ref.(proj_arg) < context_assumptions cdecl.(cstr_args)) *
  on_projection mdecl idecl (inductive_mind ref.(proj_ind)) (inductive_ind ref.(proj_ind)) cdecl ref.(proj_arg) pdecl.
Proof.
  have hctors : idecl.(ind_ctors) = [cdecl].
  { pose proof (declared_projection_inv weaken_env_prop_typing wfΣ wfΣ Hdecl).
    move: X. destruct Hdecl. destruct d. cbn in *.
    move: e. destruct (ind_ctors idecl) as [|? []] => //.
    intros [= ->] => //. }
  split.
  - split => //. destruct Hdecl as [[] ?]. now eapply on_declared_inductive.
  - pose proof (declared_projection_inv weaken_env_prop_typing wfΣ wfΣ Hdecl).
    destruct Hdecl. cbn in *. destruct d; cbn in *.
    now rw hctors in X.
Qed.
