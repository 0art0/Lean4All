(* Distributed under the terms of the MIT license. *)
(** Adding bodies to bodiless constants preserves typing and typed conversion.

    An environment [Σ] where some constants carry no body and an environment
    [Σ'] that agrees with it except that those constants may carry a body
    are related by [body_agree Σ Σ'].  A derivation over [Σ] is a derivation
    over [Σ']: the only rule that reads a body is [conv_delta], which needs
    [cst_body = Some _] and is therefore never used at a constant whose body
    is added.  The proof is the one of [weakening_env_all] along
    [lookup_agree], with constants looked up up to their body.

    The guard condition is an oracle, and [GuardChecker] only asks it to be
    stable along [lookup_agree]; [GuardBodyStable] asks the same along
    [body_agree].  The structural guard reads inductive declarations only. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils
  PCUICEquality PCUICUnivSubst PCUICCases
  PCUICTyping PCUICGuardSpecification PCUICGuardObligations PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICWeakeningEnvTyp.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect.

Set Default Goal Selector "!".
Implicit Types (cf : checker_flags).

(** [d'] is [d], or [d] has no body, is no quotient constant, and [d'] has
    the same type and universes (so [d'] may add a body, and its relevance is
    unconstrained since no rule reads it off a looked up constant).

    [body_agree] lives in [Type] because typing does: [type_Const] has to
    pick the target declaration. *)
Definition body_le (d d' : constant_body) : Prop :=
  d' = d \/
  (d.(cst_body) = None /\ d.(cst_quot) = None /\ d'.(cst_quot) = None /\
   d'.(cst_type) = d.(cst_type) /\ d'.(cst_universes) = d.(cst_universes)).

Record body_agree (Σ Σ' : global_env) : Type := {
  ba_universes : Σ.(universes) ⊂_cs Σ'.(universes);
  ba_retro : Retroknowledge.extends Σ.(retroknowledge) Σ'.(retroknowledge);
  ba_inductive : inductive_lookup_agree Σ Σ';
  ba_declared_inductive : forall kn m,
    In (kn, InductiveDecl m) Σ.(declarations) -> In (kn, InductiveDecl m) Σ'.(declarations);
  ba_declared_constant : forall c d, declared_constant Σ c d ->
    { d' : constant_body | declared_constant Σ' c d' /\ body_le d d' };
  ba_primitive : forall p c d, primitive_constant Σ p = Some c ->
    declared_constant Σ c d -> declared_constant Σ' c d }.

Lemma lookup_agree_body_agree Σ Σ' : lookup_agree Σ Σ' -> body_agree Σ Σ'.
Proof.
  intros [hu hl hin hr]. constructor; auto.
  - intros kn m. apply hl.
  - intros c d h. exists d. split; [now apply hin|now left].
  - intros p c d _ h. now apply hin.
Qed.

(** The environment with the universes and retroknowledge of the target and
    the declarations of the source: the source agrees with it on lookups, and
    it has the target's universe graph. *)
Definition body_agree_aux (Σ Σ' : global_env) : global_env :=
  {| universes := Σ'.(universes); declarations := Σ.(declarations);
     retroknowledge := Σ'.(retroknowledge) |}.

Lemma body_agree_aux_lookup Σ Σ' : body_agree Σ Σ' ->
  lookup_agree Σ (body_agree_aux Σ Σ').
Proof.
  intros [hu hr _ _ _]. split; auto.
Qed.

Lemma body_agree_string_registered Σ Σ' n : body_agree Σ Σ' ->
  string_registered Σ n -> string_registered Σ' n.
Proof.
  intros ba h. unfold string_registered in *. destruct (andb_prop _ _ h) as [hu hb].
  apply andb_true_intro; split; [exact hu|].
  eapply forallb_impl; [|exact hb]. intros ind _. unfold registered_inductive.
  generalize (ba_inductive _ _ ba ind.(inductive_mind)).
  destruct (lookup_env Σ ind.(inductive_mind)) as [[|m]|]; try discriminate.
  intros h' hk. now rewrite (h' _ eq_refl).
Qed.

Class GuardBodyStable {cf} {gc : GuardChecker} : Prop :=
  guard_body_stable : forall b (Σ Σ' : global_env_ext) Γ mfix,
    body_agree Σ.1 Σ'.1 -> Σ.2 = Σ'.2 ->
    guard b Σ Γ mfix -> guard b Σ' Γ mfix.

Lemma body_agree_primitive_constant Σ Σ' p t :
  body_agree Σ Σ' ->
  primitive_constant Σ p = Some t ->
  primitive_constant Σ' p = Some t.
Proof.
  intros ba. apply (lookup_agree_primitive_constant Σ (body_agree_aux Σ Σ')).
  now apply body_agree_aux_lookup.
Qed.

Lemma body_agree_check_recursivity_kind Σ ind k Σ' :
  body_agree Σ Σ' ->
  check_recursivity_kind (lookup_env Σ) ind k -> check_recursivity_kind (lookup_env Σ') ind k.
Proof.
  intros ba.
  rw /check_recursivity_kind.
  destruct lookup_env as [[|m]|] eqn:Heq => //.
  now rw (ba_inductive _ _ ba _ _ Heq).
Qed.

Lemma body_agree_wf_fixpoint `{cf : checker_flags} (Σ Σ' : global_env_ext) mfix :
  body_agree Σ.1 Σ'.1 ->
  wf_fixpoint Σ mfix -> wf_fixpoint Σ' mfix.
Proof.
  intros agr.
  unfold wf_fixpoint, wf_fixpoint_gen.
  move/andb_and => [] -> /=.
  destruct map_option_out as [[|ind inds]|]; auto.
  move/andb_and => [] /andb_and [-> hk] hp /=.
  rw (body_agree_check_recursivity_kind _ _ _ _ agr hk) /=.
  move: hp. rw /check_no_projections.
  destruct lookup_env as [[|m]|] eqn:Heq => //.
  now rw (ba_inductive _ _ agr _ _ Heq).
Qed.

Lemma body_agree_wf_cofixpoint `{cf : checker_flags} (Σ Σ' : global_env_ext) mfix :
  body_agree Σ.1 Σ'.1 ->
  wf_cofixpoint Σ mfix -> wf_cofixpoint Σ' mfix.
Proof.
  intros agr.
  unfold wf_cofixpoint, wf_cofixpoint_gen.
  destruct map_option_out as [[|ind inds]|]; auto.
  move/andb_and => [->] /=.
  now apply (body_agree_check_recursivity_kind _ _ _ _ agr).
Qed.

Lemma body_agree_global_variance {Σ Σ'} gr napp :
  body_agree Σ Σ' ->
  match global_variance Σ gr napp with
  | Variance v => global_variance Σ' gr napp = Variance v
  | AllEqual => True
  | AllIrrelevant => global_variance Σ' gr napp = AllIrrelevant
  end.
Proof.
  intros ba. pose proof (hl := ba_inductive _ _ ba).
  rw /global_variance_gen /lookup_constructor /lookup_constructor_gen
    /lookup_inductive /lookup_inductive_gen /lookup_minductive /lookup_minductive_gen.
  destruct gr as [|ind|[ind i]|] => //=.
  - destruct (lookup_env Σ ind) as [[|g]|] eqn:look => //.
    rw (hl _ _ look) //.
    destruct nth_error => //=.
    destruct destArity as [[ctx s]|] => //=.
    destruct Nat.leb => //=.
    destruct ind_variance => //=.
  - destruct (lookup_env Σ (inductive_mind i)) as [[|g]|] eqn:look => //.
    rw (hl _ _ look) //.
    destruct nth_error => //=; destruct nth_error => //=.
    destruct Nat.leb => //=.
Qed.

Lemma cmp_global_instance_body_agree Σ Σ' cmp_universe cmp_universe' gr napp :
  body_agree Σ Σ' ->
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  subrelation (cmp_global_instance Σ cmp_universe  gr napp)
    (cmp_global_instance Σ' cmp_universe'  gr napp).
Proof.
  intros agr sub_conv t t'.
  unfold cmp_global_instance_gen.
  move: (body_agree_global_variance gr napp agr).
  destruct global_variance_gen as [| |v] => //.
  all: [> intros _ | intros ->; cbn ..]; auto.
  1: intro H; apply: cmp_instance_opt_variance; move: H => /=.
  - now apply cmp_universe_instance_impl.
  - intros [H | H]; [left | right].
    1: eapply cmp_universe_instance_impl; tea.
    eapply cmp_universe_instance_variance_impl; eassumption.
Qed.

Lemma body_agree_declared_minductive {Σ Σ' ind decl} : body_agree Σ Σ' ->
  declared_minductive Σ ind decl -> declared_minductive Σ' ind decl.
Proof. intros ba h. exact (ba_declared_inductive _ _ ba _ _ h). Qed.

Lemma body_agree_declared_inductive {Σ Σ' ind mdecl decl} : body_agree Σ Σ' ->
  declared_inductive Σ ind mdecl decl -> declared_inductive Σ' ind mdecl decl.
Proof. intros ba [h h']. split; auto. now eapply body_agree_declared_minductive. Qed.

Lemma body_agree_declared_constructor {Σ Σ' ref mdecl idecl cdecl} : body_agree Σ Σ' ->
  declared_constructor Σ ref mdecl idecl cdecl -> declared_constructor Σ' ref mdecl idecl cdecl.
Proof. intros ba [h h']. split; auto. now eapply body_agree_declared_inductive. Qed.

Lemma body_agree_declared_projection {Σ Σ' ref mdecl idecl cdecl pdecl} : body_agree Σ Σ' ->
  declared_projection Σ ref mdecl idecl cdecl pdecl ->
  declared_projection Σ' ref mdecl idecl cdecl pdecl.
Proof. intros ba [h h']. split; auto. now eapply body_agree_declared_constructor. Qed.

(** ** The motive pair and the proof, as in [PCUICWeakeningEnvTyp.v].

    Side conditions that read only the universe graph go through
    [body_agree_aux], which has the source's declarations and the target's
    universes and so agrees with the source on lookups.  Constants looked up
    for their body ([conv_delta]), their quotient kind ([conv_quot_lift],
    [conv_quot_ind]) or as primitives keep their declaration; [type_Const]
    and [conv_Const] read only the type and the universes. *)
Definition bweaken_ty {cf} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context) (t T : term) : Type :=
  forall Σ', body_agree Σ.1 Σ' -> (Σ', Σ.2) ⨾ Γ ⊢ t : T.

Definition bweaken_cu {cf} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
  (t u A : term) : Type :=
  forall Σ', body_agree Σ.1 Σ' -> @convSpec0 cf gc typing (Σ', Σ.2) Γ  t u A.

(** The conjoined relations at which [typing_convSpec0_ind] hands over the
    nested premises. *)
Abbreviation TPb Σ :=
  (fun Δ t T => ((Σ ;;; Δ |- t : T) × bweaken_ty Σ Δ t T)%type).
Abbreviation TPbΣ Σ :=
  (fun (_ : global_env_ext) Δ t T =>
     ((Σ ;;; Δ |- t : T) × bweaken_ty Σ Δ t T)%type).
Abbreviation CPb Σ  :=
  (fun Δ t u A => ((@convSpec0 _ _ typing Σ Δ  t u A)
                   × bweaken_cu Σ Δ  t u A)%type).

(** ** Un-conjoining helpers.

    Each nested premise arrives at the conjoined relation and has to be pushed
    back down to the plain relation over [Σ']. *)
Section Helpers.
  Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
  Context (Σ0 : global_env) (φ : universes_decl).
  Local Abbreviation Σ := ((Σ0, φ) : global_env_ext).
  Context (Σ' : global_env) (ext : body_agree Σ0 Σ').
  Context {gbs : GuardBodyStable}.
  Local Abbreviation Σa := (body_agree_aux Σ0 Σ').
  Let exta : lookup_agree Σ0 Σa := body_agree_aux_lookup _ _ ext.
  Local Abbreviation Σx := ((Σ', φ) : global_env_ext).

  Lemma lt_bk Γ j : lift_typing1 (TPb Σ) Γ j -> lift_typing typing Σx Γ j.
  Proof.
    intro H. apply lift_typing_impl with (1 := H).
    intros ?? [_ IH]. now apply IH.
  Qed.

  Lemma wfl_bk Γ : All_local_env (lift_typing1 (TPb Σ)) Γ -> wf_local Σx Γ.
  Proof.
    intro H. eapply All_local_env_impl; tea. intros ???. now apply lt_bk.
  Qed.

  Lemma odt_bk Γ mfix :
    All (on_def_type (lift_typing1 (TPb Σ)) Γ) mfix ->
    All (on_def_type (lift_typing typing Σx) Γ) mfix.
  Proof.
    intro H. eapply All_impl; tea. intros ??. now apply lt_bk.
  Qed.

  Lemma odb_bk types Γ mfix :
    All (on_def_body (lift_typing1 (TPb Σ)) types Γ) mfix ->
    All (on_def_body (lift_typing typing Σx) types Γ) mfix.
  Proof.
    intro H. eapply All_impl; tea. intros ??. now apply lt_bk.
  Qed.

  Lemma ctxi_bk Γ args Δ :
    ctx_inst (TPbΣ Σ Σ) Γ args Δ -> ctx_inst (typing Σx) Γ args Δ.
  Proof.
    intro H. eapply ctx_inst_impl; tea. intros ?? [_ IH]. now apply IH.
  Qed.

  Lemma csc_bk Γ ci p ps mdecl idecl indices predctx :
    case_side_conditions (fun _ Δ => All_local_env (lift_typing1 (TPb Σ)) Δ)
      (TPbΣ Σ) Σ Γ ci p ps mdecl idecl indices predctx ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σx Γ ci p ps
      mdecl idecl indices predctx.
  Proof.
    intros []. econstructor; tea.
    - exact (lookup_agree_consistent_instance (Σ' := Σa) φ _ _ exta ltac:(eassumption)).
    - now apply wfl_bk.
    - now apply ctxi_bk.
  Qed.

  Lemma cbt_bk Γ ci p ps mdecl idecl ptm brs :
    case_branch_typing (fun _ Δ => All_local_env (lift_typing1 (TPb Σ)) Δ)
      (TPbΣ Σ) Σ Γ ci p ps mdecl idecl ptm brs ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σx Γ ci p ps
      mdecl idecl ptm brs.
  Proof.
    intros [wf_brs brs_ty]. econstructor; tea.
    eapply All2i_impl; tea. cbn.
    intros i cdecl br [Hctx [Hwf [[_ Hbod] [_ Hty]]]].
    split; [exact Hctx|].
    split; [now apply wfl_bk|].
    split; auto.
  Qed.

  Lemma prim_bk Γ p :
    primitive_typing_hyps (TPbΣ Σ) Σ Γ p -> primitive_typing_hyps typing Σx Γ p.
  Proof.
    intro h. destruct h as [i|f|s|a wfl [_ hty] [_ hdef] hvalue].
    1-3: constructor.
    constructor.
    - exact (lookup_agree_wf_universe (Σ := Σ) Σa _ exta ltac:(eassumption)).
    - now apply hty.
    - now apply hdef.
    - eapply All_impl; tea. now intros ? [_ IH].
  Qed.

  Lemma isrel_bk Γ A : is_relevant (TPbΣ Σ) Σ Γ A -> is_relevant typing Σx Γ A.
  Proof.
    intros [s [[_ IH] Hr]]. exists s. split; auto.
  Qed.

  Lemma isirrel_bk Γ A : is_irrelevant (TPbΣ Σ) Σ Γ A -> is_irrelevant typing Σx Γ A.
  Proof.
    intros [s [[_ IH] Hr]]. exists s. split; auto.
  Qed.

  Lemma all3_bk Γ l1 l2 l3 :
    All3 (CPb Σ  Γ) l1 l2 l3 ->
    All3 (fun t u A => @convSpec0 cf gc typing Σx Γ  t u A) l1 l2 l3.
  Proof.
    induction 1; constructor; auto. now destruct r as [_ IH].
  Qed.

  Lemma conv_ctx_inst_bk Γ inst inst' Δ :
    conv_ctx_inst (CPb Σ ) Γ inst inst' Δ ->
    conv_ctx_inst (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      Γ inst inst' Δ.
  Proof.
    intro h. refine (conv_ctx_inst_impl h _).
    intros t u A [_ ih]. exact (ih Σ' ext).
  Qed.

  (* The walk that [conv_predicate] and [conv_Proj] use is now the same
     [conv_ctx_inst_bk] as the one the two saturated congruences use: their
     lists are plain terms, since the scrutinee's type is a saturated node, so
     the separate spine version is gone. *)

  Lemma conv_predicate_bk Γ p p' ptel ps :
    conv_predicate (CPb Σ ) (eq_universe Σ ) Γ p p' ptel ps ->
    conv_predicate (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      (eq_universe Σx ) Γ p p' ptel ps.
  Proof.
    intros [Hpars [[Huniv] [Hctx [_ Hret]]]].
    refine (_ , (_ , (Hctx , _))).
    - now apply conv_ctx_inst_bk.
    - constructor. eapply cmp_universe_instance_impl; tea.
      exact (subrel_lookup_agree_eq_universe Σ0 Σa φ exta).
    - now apply Hret.
  Qed.

  Lemma conv_branches_bk Γ p brs brs' typs :
    conv_branches (CPb Σ ) Γ p brs brs' typs ->
    conv_branches (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      Γ p brs brs' typs.
  Proof.
    unfold conv_branches, conv_branch.
    induction 1; constructor; auto.
    destruct r as [Hctx [_ IH]]. split; auto.
  Qed.

  Lemma csort_bk  s s' : eq_sort Σ  s s' -> eq_sort Σx  s s'.
  Proof. exact (subrel_lookup_agree_eq_sort Σ0 Σa φ exta s s'). Qed.

  Lemma lsort_bk s s' : leq_sort (global_ext_constraints Σ) s s' ->
    leq_sort (global_ext_constraints Σx) s s'.
  Proof.
    exact (leq_sort_subset _ _ s s' (lookup_agree_global_ext_constraints φ exta)).
  Qed.

  (** As in [PCUICCumulSize.all2_mfix_conj]: the element predicate mentions
      [fix_context mfix], the very list the [All2] ranges over, so the
      induction has to be run with that context as a separate parameter. *)
  Lemma all2_mfix_bk Γ Δ (mfix mfix' : mfixpoint) :
    All2 (fun d d' =>
      (CPb Σ  Γ d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (CPb Σ  (Γ ,,, Δ) d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      Box (d.(rarg) = d'.(rarg)) × Box (eq_binder_annot d.(dname) d'.(dname))
      × Box (eq_sort Σ  d.(dsort) d'.(dsort))) mfix mfix' ->
    All2 (fun d d' =>
      (@convSpec0 cf gc typing Σx Γ  d.(dtype) d'.(dtype) (tSort d.(dsort))) ×
      (@convSpec0 cf gc typing Σx (Γ ,,, Δ)  d.(dbody) d'.(dbody) (lift0 #|Δ| d.(dtype))) ×
      Box (d.(rarg) = d'.(rarg)) × Box (eq_binder_annot d.(dname) d'.(dname))
      × Box (eq_sort Σx  d.(dsort) d'.(dsort))) mfix mfix'.
  Proof.
    intro H. induction H as [|x y l l' r rs IH]; constructor.
    - destruct r as [[_ Hty] [[_ Hbod] [Hrarg [Hname Hsort]]]].
      refine (_ , (_ , (Hrarg , (Hname , box (csort_bk  _ _ (unbox Hsort)))))).
      + now apply Hty.
      + now apply Hbod.
    - exact IH.
  Qed.

  Lemma conv_mfixpoint_bk Γ (mfix mfix' : mfixpoint) :
    conv_mfixpoint (CPb Σ ) (eq_sort Σ ) Γ mfix mfix' ->
    conv_mfixpoint (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      (eq_sort Σx ) Γ mfix mfix'.
  Proof.
    exact (all2_mfix_bk Γ (fix_context mfix) mfix mfix').
  Qed.

  Lemma conv_mfixpoint_up_bk Γ (mfix mfix' : mfixpoint) :
    conv_mfixpoint_up (CPb Σ ) (leq_sort (global_ext_constraints Σ)) Γ mfix mfix' ->
    conv_mfixpoint_up (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      (leq_sort (global_ext_constraints Σx)) Γ mfix mfix'.
  Proof.
    unfold conv_mfixpoint_up.
    intro H. induction H as [|x y l l' r rs IH]; constructor.
    - destruct r as [[_ Hty] [Hbody [Hrarg [Hname Hsort]]]].
      refine (_ , (Hbody , (Hrarg , (Hname , box (lsort_bk _ _ (unbox Hsort)))))).
      now apply Hty.
    - exact IH.
  Qed.

  Lemma conv_prims_bk Γ p p' :
    conv_prims (CPb Σ ) (eq_universe Σ ) Γ p p' ->
    conv_prims (fun Γ t u A => @convSpec0 cf gc typing Σx Γ  t u A)
      (eq_universe Σx ) Γ p p'.
  Proof.
    intros [i|f|st|a a' hu [_ hty] [_ hdef] hvals].
    1-3: constructor.
    constructor.
    - exact (subrel_lookup_agree_eq_universe Σ0 Σa φ exta _ _ hu).
    - now apply hty.
    - now apply hdef.
    - eapply All2_impl; tea. now intros ? ? [_ IH].
  Qed.

  (** Side conditions that mention the global environment only through the
      universe graph or through a lookup. *)
  Lemma wfsort_bk s : wf_sort Σ s -> wf_sort Σx s.
  Proof. exact (lookup_agree_wf_sort (Σ := Σ) Σa s exta). Qed.

  Lemma wfuniv_bk u : wf_universe Σ u -> wf_universe Σx u.
  Proof. exact (lookup_agree_wf_universe (Σ := Σ) Σa u exta). Qed.

  Lemma cie_bk ctrs u :
    consistent_instance_ext Σ ctrs u -> consistent_instance_ext Σx ctrs u.
  Proof. exact (lookup_agree_consistent_instance (Σ' := Σa) φ ctrs u exta). Qed.

  Lemma cui_bk u u' :
    cmp_universe_instance (eq_universe Σ ) u u' ->
    cmp_universe_instance (eq_universe Σx ) u u'.
  Proof.
    apply cmp_universe_instance_impl. exact (subrel_lookup_agree_eq_universe Σ0 Σa φ exta).
  Qed.

  Lemma cuiv_bk v u u' :
    cmp_universe_instance_variance (eq_universe Σ ) v u u' ->
    cmp_universe_instance_variance (eq_universe Σx ) v u u'.
  Proof.
    apply cmp_universe_instance_variance_impl.
    all: exact (subrel_lookup_agree_eq_universe Σ0 Σa φ exta).
  Qed.

  Lemma cindu_bk  i napp u u' :
    conv_Ind_univ Σ  i napp u u' -> conv_Ind_univ Σx  i napp u u'.
  Proof.
    apply cmp_global_instance_body_agree; [exact ext|].
    exact (subrel_lookup_agree_eq_universe Σ0 Σa φ exta).
  Qed.

  Lemma cctru_bk  i k napp u u' :
    conv_Construct_univ Σ  i k napp u u' -> conv_Construct_univ Σx  i k napp u u'.
  Proof.
    apply cmp_global_instance_body_agree; [exact ext|].
    exact (subrel_lookup_agree_eq_universe Σ0 Σa φ exta).
  Qed.

  Lemma wffix_bk mfix : wf_fixpoint Σ mfix -> wf_fixpoint Σx mfix.
  Proof. apply (body_agree_wf_fixpoint Σ Σx); tea. Qed.

  Lemma wfcofix_bk mfix : wf_cofixpoint Σ mfix -> wf_cofixpoint Σx mfix.
  Proof. apply (body_agree_wf_cofixpoint Σ Σx); tea. Qed.

  Lemma fixg_bk Γ mfix : fix_guard Σ Γ mfix -> fix_guard Σx Γ mfix.
  Proof. intro h. exact (guard_body_stable Fix Σ Σx Γ mfix ext eq_refl h). Qed.

  Lemma cofixg_bk Γ mfix : cofix_guard Σ Γ mfix -> cofix_guard Σx Γ mfix.
  Proof. intro h. exact (guard_body_stable CoFix Σ Σx Γ mfix ext eq_refl h). Qed.

  Lemma obs_bk Γ mfix : fix_guard Σ Γ mfix ->
    All (fun ob => TPb Σ Γ (ob_lambda ob) (ob_pi ob) × TPb Σ Γ (ob_pi ob) (tSort (ob_pi_sort ob))) (guard_obligations Σ mfix) ->
    All (fun ob => (Σx ⨾ Γ ⊢ ob_lambda ob : ob_pi ob) × (Σx ⨾ Γ ⊢ ob_pi ob : tSort (ob_pi_sort ob))) (guard_obligations Σx mfix).
  Proof.
    intros hg H. rw (guard_obligations_lookups Σ Σx Γ mfix (ba_inductive _ _ ext) hg).
    eapply All_impl; tea. intros ob [[_ IH1] [_ IH2]]. split; [now apply IH1|now apply IH2].
  Qed.

  Lemma dind_bk ind mdecl idecl :
    declared_inductive Σ ind mdecl idecl -> declared_inductive Σx ind mdecl idecl.
  Proof. intro; eapply body_agree_declared_inductive; tea. Qed.

  Lemma dctor_bk ref mdecl idecl cdecl :
    declared_constructor Σ ref mdecl idecl cdecl ->
    declared_constructor Σx ref mdecl idecl cdecl.
  Proof. intro; eapply body_agree_declared_constructor; tea. Qed.

  Lemma dproj_bk ref mdecl idecl cdecl pdecl :
    declared_projection Σ ref mdecl idecl cdecl pdecl ->
    declared_projection Σx ref mdecl idecl cdecl pdecl.
  Proof. intro; eapply body_agree_declared_projection; tea. Qed.

  Lemma primc_bk t k : primitive_constant Σ t = Some k -> primitive_constant Σx t = Some k.
  Proof. apply (body_agree_primitive_constant Σ0 Σ'); tea. Qed.

  Lemma dconst_body_bk c d b : declared_constant Σ c d -> cst_body d = Some b ->
    declared_constant Σx c d.
  Proof.
    intros h hb. destruct (ba_declared_constant _ _ ext _ _ h) as [d' [hd' [->|[hn _]]]];
      [exact hd'|congruence].
  Qed.

  Lemma dconst_quot_bk c d q : declared_constant Σ c d -> cst_quot d = Some q ->
    declared_constant Σx c d.
  Proof.
    intros h hq. destruct (ba_declared_constant _ _ ext _ _ h) as [d' [hd' [->|[_ [hn _]]]]];
      [exact hd'|congruence].
  Qed.

  Lemma dprim_bk p c d : primitive_constant Σ p = Some c -> declared_constant Σ c d ->
    declared_constant Σx c d.
  Proof. intros hp h. exact (ba_primitive _ _ ext _ _ _ hp h). Qed.

  (** A looked up constant has, in [Σx], a declaration with the same type and
      universes. *)
  Lemma dconst_bk c d : declared_constant Σ c d ->
    ∑ d', declared_constant Σx c d' ×
      (d'.(cst_type) = d.(cst_type) /\ d'.(cst_universes) = d.(cst_universes)).
  Proof.
    intros h. destruct (ba_declared_constant _ _ ext _ _ h) as [d' [hd' hle]].
    exists d'. split; [exact hd'|].
    destruct hle as [->|[_ [_ [_ [ht hu]]]]]; auto.
  Qed.

End Helpers.

Create HintDb bk.
#[local] Hint Resolve lt_bk wfl_bk odt_bk odb_bk ctxi_bk csc_bk cbt_bk
  prim_bk isrel_bk isirrel_bk all3_bk conv_ctx_inst_bk
  conv_predicate_bk conv_branches_bk conv_mfixpoint_bk conv_mfixpoint_up_bk conv_prims_bk
  wfsort_bk wfuniv_bk cie_bk csort_bk lsort_bk cui_bk cuiv_bk cindu_bk cctru_bk
 wffix_bk    wfcofix_bk fixg_bk cofixg_bk  obs_bk
  dind_bk dctor_bk dproj_bk primc_bk dconst_body_bk dconst_quot_bk dprim_bk : bk.

(** Every direct recursive premise arrives as an implication
    [forall Σ', wf Σ' -> extends Σ0 Σ' -> ...]; [spec_ih] discharges the three
    arguments once and for all, leaving plain derivations over [Σ']. *)
Ltac spec_ihb :=
  repeat match goal with
  | H : forall Σ'' : global_env, body_agree _ Σ'' -> _ |- _ =>
      specialize (H _ ltac:(eassumption))
  end.

Theorem body_weakening_env_all {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {gbs : GuardBodyStable} (Σ0 : global_env) (φ : universes_decl) :
  (forall Γ t T, (Σ0, φ) ⨾ Γ ⊢ t : T -> bweaken_ty (Σ0, φ) Γ t T)
  × (forall Γ  t u A, @convSpec0 cf gc typing (Σ0, φ) Γ  t u A ->
       bweaken_cu (Σ0, φ) Γ  t u A).
Proof.
  apply typing_convSpec0_ind; unfold bweaken_ty, bweaken_cu.
  all: intros; spec_ihb.
  (* --- the 15 typing constructors ------------------------------------ *)
  - eapply type_Rel; eauto with bk.
  - eapply type_Sort; eauto with bk.
  - eapply type_Prod; eauto with bk.
  - eapply type_Lambda; eauto with bk.
  - eapply type_LetIn; eauto with bk.
  - eapply type_App; eauto with bk.
  - match goal with h : declared_constant _ _ _, hb : body_agree _ _ |- _ =>
      destruct (dconst_bk _ _ _ hb _ _ h) as [d' [hd' [ht hu]]] end.
    rw -ht. eapply type_Const; [eauto with bk|exact hd'|]. rw hu. eauto with bk.
  - eapply type_Ind; eauto with bk.
  - eapply type_Construct; eauto with bk.
  - eapply type_Case; eauto 8 with bk.
  - eapply type_Proj; eauto with bk.
  - eapply type_Fix; eauto with bk.
  - eapply type_CoFix; eauto with bk.
  - eapply type_Prim; eauto with bk.
  - eapply type_Conv; eauto with bk.
  - eapply type_Up; eauto with bk.
  - eapply type_Raise; eauto with bk.
  - eapply type_Lower; eauto with bk.
  - eapply type_UpA; eauto with bk.
  - eapply type_Nat with (view := view);[eauto with bk|].
    match goal with hb : body_agree _ _ |- _ => now apply (ba_inductive _ _ hb) end.
  - eapply type_Str; [eauto with bk| |eauto with bk].
    eapply body_agree_string_registered; eassumption.
  (* --- the 29 convSpec0 constructors --------------------------------- *)
  - eapply conv_Trans; eauto with bk.
  - eapply conv_Sym; eauto with bk.
  - eapply conv_Refl; eauto with bk.
  - eapply conv_Conv; eauto with bk.
  - eapply conv_Ind; eauto with bk.
  - eapply conv_Construct; eauto with bk.
  - eapply conv_Sort; eauto with bk.
  - match goal with h : declared_constant _ _ _, hb : body_agree _ _ |- _ =>
      destruct (dconst_bk _ _ _ hb _ _ h) as [d' [hd' [ht hu]]] end.
    rw -ht. eapply conv_Const; [eauto with bk|exact hd'|try rw hu; eauto with bk..].
  - eapply conv_App; eauto with bk.
  - eapply conv_Lambda; eauto with bk.
  - eapply conv_Prod; eauto with bk.
  - eapply conv_LetIn; eauto with bk.
  - eapply conv_Case; eauto with bk.
  - eapply conv_Proj; eauto with bk.
  - eapply conv_Fix; eauto with bk.
  - eapply conv_CoFix; eauto with bk.
  - eapply conv_Prim; eauto with bk.
  - eapply conv_beta; eauto with bk.
  - eapply conv_zeta; eauto with bk.
  - eapply conv_rel; eauto with bk.
  (* the declared relevance is an equation on [idecl], carried across
     unchanged *)
  - eapply conv_iota_rel; eauto with bk.
  - eapply conv_iota_irrel; eauto with bk.
  - eapply conv_fix; eauto with bk.
  - eapply conv_cofix_proj; eauto with bk.
  - eapply conv_delta; eauto with bk.
  - eapply conv_proj; eauto with bk.
  - eapply conv_quot_lift; eauto with bk.
  - eapply conv_quot_ind; eauto with bk.
  - eapply conv_PI; eauto with bk.
  - eapply conv_η_fun; eauto with bk.
  - eapply conv_η_record; eauto with bk.
  - eapply conv_Raise; eauto with bk.
  - eapply conv_Lower; eauto with bk.
  - eapply conv_Up; eauto with bk.
  - eapply conv_up_refl; eauto with bk.
  - eapply conv_up_up; eauto with bk.
  - eapply conv_up_Prod; eauto with bk.
  - eapply conv_up_dom; eauto with bk.
  - eapply conv_case_up; eauto with bk.
  - eapply conv_fix_up; eauto with bk.
  - eapply conv_cofix_up; eauto with bk.
  - eapply conv_UpA; eauto with bk.
  - eapply conv_upA_beta; eauto with bk.
  - eapply conv_up_Ind; eauto with bk.
  - eapply conv_Construct_irr; eauto with bk.
  - eapply conv_nat_view; eauto with bk.
  - eapply conv_str_view; eauto with bk.

Qed.
