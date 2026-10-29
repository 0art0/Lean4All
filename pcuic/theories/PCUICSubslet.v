(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICInduction
     PCUICLiftSubst PCUICEquality PCUICPosition PCUICCases PCUICSigmaCalculus
     PCUICUnivSubst PCUICTyping PCUICContextSubst
     PCUICWeakeningEnvConv PCUICWeakeningEnv PCUICWeakeningEnvTyp
     PCUICClosed PCUICClosedConv PCUICClosedTyp
     PCUICRenameDef PCUICRenameConv PCUICInstDef PCUICInstConv PCUICOnFreeVars
     PCUICWeakeningConv PCUICRenameTyp PCUICWeakeningTyp.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Section AbstractPositivity.
#[local] Remove Hints pcuic_positivity_criterion : typeclass_instances.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


(** Typed substitution lists and their context operations. This layer precedes
   the substitution theorem and supplies its bridge to [well_subst]. *)

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Local Set Keyed Unification.

Set Default Goal Selector "!".

#[local] Hint Rewrite @app_context_length : wf.

Generalizable Variables Σ Γ t T.

Local Open Scope sigma_scope.

(** Well-typed substitution into a context with *no* let-ins *)

Inductive subs {cf:checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context) : list term -> context -> Type :=
| emptys : subs Σ Γ [] []
(* A declaration records the sort of its type, which the substitution moves
     through unchanged, so each constructor carries it. *)
| cons_ass Δ s na sT t T : subs Σ Γ s Δ -> Σ ;;; Γ |- t : subst0 s T ->
    subs Σ Γ (t :: s) (Δ ,, vass na sT T).

(** Well-typed substitution into a context with let-ins *)

Inductive subslet {cf:checker_flags} {gc : GuardChecker} Σ (Γ : context) : list term -> context -> Type :=
| emptyslet : subslet Σ Γ [] []
| cons_let_ass Δ s na sT t T : subslet Σ Γ s Δ ->
              Σ ;;; Γ |- t : subst0 s T ->
             subslet Σ Γ (t :: s) (Δ ,, vass na sT T)
| cons_let_def Δ s na sT t T :
    subslet Σ Γ s Δ ->
    Σ ;;; Γ |- subst0 s t : subst0 s T ->
    subslet Σ Γ (subst0 s t :: s) (Δ ,, vdef na sT t T).

Derive Signature for subslet.
#[local] Hint Constructors subslet : pcuic.

Lemma subslet_def {cf} {gc : GuardChecker} {Σ : global_env_ext} {Γ Δ s na sT t T t'} :
  subslet Σ Γ s Δ ->
  Σ;;; Γ |- subst0 s t : subst0 s T ->
  t' = subst0 s t ->
  subslet Σ Γ (t' :: s) (Δ ,, vdef na sT t T).
Proof.
  now intros sub Ht ->; constructor.
Qed.

Lemma subslet_ass_tip {cf} {gc : GuardChecker} {Σ : global_env_ext} {Γ na sT t T} :
  Σ;;; Γ |- t : T ->
  subslet Σ Γ [t] [vass na sT T].
Proof.
  intros; repeat constructor.
  now rw !subst_empty.
Qed.

Lemma subslet_def_tip {cf} {gc : GuardChecker} {Σ : global_env_ext} {Γ na sT t T} :
  Σ;;; Γ |- t : T ->
  subslet Σ Γ [t] [vdef na sT t T].
Proof.
  intros; apply subslet_def; try constructor.
  all:now rw !subst_empty.
Qed.

#[local] Hint Resolve subslet_ass_tip subslet_def_tip : pcuic.

Lemma subslet_nth_error {cf:checker_flags} {gc : GuardChecker} {Σ Γ s Δ decl n} :
  subslet Σ Γ s Δ ->
  nth_error Δ n = Some decl ->
  ∑ t, nth_error s n = Some t ×
  let ty := subst0 (skipn (S n) s) (decl_type decl) in
  Σ ;;; Γ |- t : ty ×
  match decl_body decl return Type with
  | Some t' =>
    let b := subst0 (skipn (S n) s) t' in
    (t = b)
  | None => unit
  end.
Proof.
  induction 1 in n |- *; simpl; auto; destruct n; simpl; try congruence.
  - intros [= <-]. exists t; split; auto.
    simpl. split; auto.
  - intros. destruct decl as [na' [b|] ty]; cbn in *.
    + specialize (IHX _ H) as [t' [hnth [hty heq]]]. exists t'; intuition auto.
    + now apply IHX.
  - intros [= <-]. eexists; split; eauto.
    simpl. split; auto.
  - apply IHX.
Qed.

Lemma subslet_length {cf:checker_flags} {gc : GuardChecker} {Σ Γ s Δ} : subslet Σ Γ s Δ -> #|s| = #|Δ|.
Proof.
  induction 1; simpl; f_equal; auto.
Qed.

(** ** Arithmetic and [nth_error] plumbing *)

Lemma nth_error_subst_context (Γ' : context) s (v : nat) k :
    nth_error (subst_context s k Γ') v =
    option_map (subst_decl s (#|Γ'| - S v + k)) (nth_error Γ' v).
Proof.
  induction Γ' in v |- *; intros.
  - simpl. unfold subst_context, fold_context_k; simpl; rw nth_error_nil. easy.
  - simpl. destruct v; rw subst_context_snoc.
    + simpl. repeat f_equal; try lia.
    + simpl. rw IHΓ'; simpl in *. lia_f_equal.
Qed.

Create HintDb subst.
#[local] Hint Unfold subst1 : subst.
#[local] Hint Rewrite subst_mkApps distr_subst: subst.

(** ** Untyped substitution lists *)

Inductive untyped_subslet (Γ : context) : list term -> context -> Type :=
| untyped_emptyslet : untyped_subslet Γ [] []
| untyped_cons_let_ass Δ s na sT t T :
    untyped_subslet Γ s Δ ->
    untyped_subslet Γ (t :: s) (Δ ,, vass na sT T)
| untyped_cons_let_def Δ s na sT t T :
    untyped_subslet Γ s Δ ->
    untyped_subslet Γ (subst0 s t :: s) (Δ ,, vdef na sT t T).

Lemma subslet_untyped_subslet {cf:checker_flags} {gc : GuardChecker} Σ Γ s Γ' : subslet Σ Γ s Γ' -> untyped_subslet Γ s Γ'.
Proof.
  induction 1; constructor; auto.
Qed.
Coercion subslet_untyped_subslet : subslet >-> untyped_subslet.

#[local] Hint Rewrite idsn_length : len.

Lemma untyped_subslet_nth_error Γ s Δ decl n t :
  untyped_subslet Γ s Δ ->
  nth_error Δ n = Some decl ->
  nth_error s n = Some t ->
  match decl_body decl return Type with
  | Some t' => t = subst0 (skipn (S n) s) t'
  | None => True
  end.
Proof.
  induction 1 in n |- *; simpl; auto; destruct n; simpl; try congruence.
  - intros [= <-]. intros [= ->].
    simpl. auto.
  - intros. destruct decl as [na' [b|] ty]; cbn in *. 2: auto.
    specialize (IHX _ H H0). intuition auto.
  - intros [= <-]. intros [= <-].
    simpl. split; auto.
  - apply IHX.
Qed.

Lemma untyped_subslet_length {Γ s Δ} : untyped_subslet Γ s Δ -> #|s| = #|Δ|.
Proof.
  induction 1; simpl; lia.
Qed.

(** ** The bridge to the sigma calculus *)

(* Let-expanding substitution *)
Lemma subslet_usubst {Γ Δ Γ' s} :
  untyped_subslet Γ s Δ ->
  usubst (Γ,,, Δ,,, Γ') (⇑^#|Γ'| (s ⋅n ids)) (Γ,,, subst_context s 0 Γ').
Proof.
  intros subs n decl.
  case: (nth_error_app_context (Γ ,,, Δ) Γ' n) => // x hnth hlt [=] hx; subst x => b hb.
  - left; eexists n, _.
    split; auto.
    * rw Upn_eq /subst_consn idsn_lt //.
    * rw nth_error_app_lt; len => //.
      change (rshiftk (S n)) with (lift_renaming (S n) 0).
      rw nth_error_subst_context /= hnth /=. split; [eauto|]. split.
      + rw /= hb /=. f_equal.
        rw subst_inst. rw Nat.add_0_r.
        rw rename_inst. rw ren_lift_renaming Upn_0.
        replace #|Γ'| with ((#|Γ'| - S n) + S n) at 2 by lia.
        set (k := S n).
        sigma. apply inst_ext.
        rw -shiftn_Upn - !Upn_Upn. intros i; lia_f_equal.
      + cbn.
        rw subst_inst. rw Nat.add_0_r.
        rw rename_inst. rw ren_lift_renaming Upn_0.
        replace #|Γ'| with ((#|Γ'| - S n) + S n) at 2 by lia.
        set (k := S n).
        sigma. apply inst_ext.
        rw -shiftn_Upn - !Upn_Upn. intros i; lia_f_equal.
  - move: hnth.
    case: (nth_error_app_context Γ Δ _) => // x' hnth hn' [=] eq; subst x'.
    * right.
      pose proof (untyped_subslet_length subs).
      rw Upn_eq {1}/subst_consn nth_error_idsn_None; try lia.
      len. rw subst_consn_compose subst_consn_lt; len; try lia.
      rw /subst_fn nth_error_map.
      case: nth_error_spec; try lia. move=> x hs hns /=.
      epose proof (untyped_subslet_nth_error _ _ _ _ _ _ subs hnth hs).
      rw hb in X; rw X; cbn.
      rw subst_inst Upn_0 inst_assoc. apply inst_ext.
      (rw skipn_subst; try by lia); [].
      rw !subst_compose_assoc.
      rw subst_consn_compose. sigma.
      rw -subst_compose_assoc -shiftk_shift -subst_compose_assoc.
      rw -shiftk_shift.
      (rw (shift_subst_consn_ge (S n)); try by len; lia); [].
      now len.
    * left; exists (n - #|s|), decl.
      pose proof (untyped_subslet_length subs).
      repeat split.
      + rw Upn_eq /subst_consn nth_error_idsn_None //; try lia.
        unfold subst_compose.
        rw (proj2 (nth_error_None _ _)); try (len; lia).
        simpl. len. unfold shiftk. lia_f_equal.
      + rw nth_error_app_ge; len; try lia.
        rw -hnth. lia_f_equal.
      + rw -lift_renaming_0_rshift hb /=.
        f_equal; sigma.
        apply inst_ext. rw -shiftk_shift.
        rw - !subst_compose_assoc -shiftk_shift.
        replace (S n) with ((S n - #|Γ'|) + #|Γ'|) by lia.
        rw -shiftk_compose subst_compose_assoc shiftn_Upn.
        replace (S n - #|Γ'|) with (S (n - #|Γ'| - #|s|) + #|s|) by lia.
        rw -shiftk_compose subst_compose_assoc -(subst_compose_assoc (↑^#|s|)).
        rw subst_consn_shiftn //. sigma.
        rw -shiftk_shift. rw -shiftk_shift_l shiftk_compose.
        now replace (n - #|Γ'| - #|s| + S #|Γ'|) with (S (n - #|s|)) by lia.
      + rw -lift_renaming_0_rshift /=. sigma.
        apply inst_ext. rw -shiftk_shift.
        rw - !subst_compose_assoc -shiftk_shift.
        replace (S n) with ((S n - #|Γ'|) + #|Γ'|) by lia.
        rw -shiftk_compose subst_compose_assoc shiftn_Upn.
        replace (S n - #|Γ'|) with (S (n - #|Γ'| - #|s|) + #|s|) by lia.
        rw -shiftk_compose subst_compose_assoc -(subst_compose_assoc (↑^#|s|)).
        rw subst_consn_shiftn //. sigma.
        rw -shiftk_shift. rw -shiftk_shift_l shiftk_compose.
        now replace (n - #|Γ'| - #|s| + S #|Γ'|) with (S (n - #|s|)) by lia.
Qed.

(** ** Appending and truncating substitution lists

    Upstream states these in [PCUICSpine.v] and [PCUICArities.v], but they are
    pure lemmas of this layer. *)

Lemma subslet_app {cf:checker_flags} {gc : GuardChecker} Σ Γ s s' Δ Δ' :
  subslet Σ Γ s (subst_context s' 0 Δ) ->
  subslet Σ Γ s' Δ' ->
  subslet Σ Γ (s ++ s') (Δ' ,,, Δ).
Proof.
  induction Δ in s, s', Δ' |- *; simpl; auto; move=> sub'.
  - depelim sub'. auto.
  - rw subst_context_snoc in sub' => sub''.
    move:(subslet_length sub') => /=.
    rw /snoc /= subst_context_length /= => Hlen.
    destruct a as [na [b|] ty].
    * depelim sub'; simpl in t0, Hlen.
      rw -subst_app_simpl' /=. 1: lia.
      constructor. 1: eauto.
      now rw - !subst_app_simpl' in t0; try lia.
    * rw /subst_decl /map_decl /snoc /= in sub'.
      depelim sub'; simpl in Hlen.
      rw - !subst_app_simpl' in t0; try lia.
      simpl; constructor; eauto.
Qed.

Lemma subslet_app_inv {cf:checker_flags} {gc : GuardChecker} {Σ Γ Δ Δ' s} :
  subslet Σ Γ s (Δ ,,, Δ') ->
  subslet Σ Γ (skipn #|Δ'| s) Δ *
  subslet Σ Γ (firstn #|Δ'| s) (subst_context (skipn #|Δ'| s) 0 Δ').
Proof.
  intros sub. split.
  - induction Δ' in Δ, s, sub |- *; simpl.
    * rw ?skipn_0. assumption.
    * depelim sub; rw skipn_S; auto.
  - induction Δ' in Δ, s, sub |- *; simpl; first by constructor.
    destruct s; depelim sub.
    * rw subst_context_snoc. constructor; eauto.
      rw skipn_S Nat.add_0_r /=.
      assert(#|Δ'| = #|firstn #|Δ'| s|).
      { pose proof (subslet_length sub).
        rw app_context_length in H.
        rw firstn_length_le; lia. }
      rw {3}H.
      rw -subst_app_simpl.
      now rw firstn_skipn.
    * rw subst_context_snoc.
      rw skipn_S Nat.add_0_r /=.
      rw /subst_decl /map_decl /=.
      specialize (IHΔ' _ _ sub).
      (* the declaration's sort is the extra argument the constructor takes *)
      epose proof (cons_let_def _ _ _ _ _ _ (subst (skipn #|Δ'| s0) #|Δ'| t0)
      (subst (skipn #|Δ'| s0) #|Δ'| T) IHΔ').
      assert(#|Δ'| = #|firstn #|Δ'| s0|).
      { pose proof (subslet_length sub).
        rw app_context_length in H.
        rw firstn_length_le; lia. }
      rw {3 6}H in X.
      rw - !subst_app_simpl in X.
      rw !firstn_skipn in X.
      specialize (X t1).
      rw {3}H in X.
      now rw - !subst_app_simpl firstn_skipn in X.
Qed.

Lemma subslet_skipn {cf:checker_flags} {gc : GuardChecker} Σ Γ s Δ n :
  subslet Σ Γ s Δ ->
  subslet Σ Γ (skipn n s) (skipn n Δ).
Proof.
  induction n in s, Δ |- *.
  - now rw !skipn_0.
  - intros H; depelim H.
    * rw !skipn_nil. constructor.
    * rw !skipn_S. auto.
    * rw !skipn_S. auto.
Qed.

Lemma untyped_subslet_eq_subst Γ s s' Δ :
  untyped_subslet Γ s Δ -> s = s' ->
  untyped_subslet Γ s' Δ.
Proof. now intros H ->. Qed.

(** ** [context_subst]

    The inductive and its own theory live in [PCUICContextSubst.v], which this
    branch had deleted and which is restored unchanged next to this file.  Only
    the inversion of [context_subst_app], which upstream states in
    [PCUICSpine.v], is added here. *)

Lemma context_subst_app_inv {ctx ctx' : context} {args s : list term} :
  context_subst (subst_context (skipn #|ctx| s) 0 ctx)
    (skipn (context_assumptions ctx') args)
    (firstn #|ctx| s)
  × context_subst ctx' (firstn (context_assumptions ctx') args) (skipn #|ctx| s) ->
  context_subst (ctx ++ ctx') args s.
Proof.
  move=> [Hl Hr].
  rw -(firstn_skipn (context_assumptions ctx') args).
  assert (lenctx' : context_assumptions ctx' + context_assumptions ctx = #|args|).
  { assert (lenctx'' : context_assumptions ctx' <= #|args|).
    { move: (context_subst_assumptions_length Hr).
      rw length_firstn; lia. }
    move: (context_subst_assumptions_length Hr).
    move: (context_subst_assumptions_length Hl).
    rw length_firstn length_skipn; try lia.
    intros H1 H2. rw context_assumptions_subst in H1. lia. }
  move: args s ctx' lenctx' Hl Hr.
  induction ctx => args s ctx' lenctx' Hl Hr.
  - simpl in *. depelim Hl. rw H app_nil_r. now rw ?skipn_0 in Hr.
  - simpl in *. destruct s as [|u s];
    simpl in *; rw subst_context_snoc0 in Hl; depelim Hl.
    + destruct a as [na [b|] ty]; simpl in *; noconf H.
      rw ?skipn_S in Hl, Hr. destruct args using rev_case.
      { rw ?skipn_nil in H0.
        apply (f_equal (@length _)) in H0. simpl in H0. autorewrite with len in H0.
        simpl in H0; lia. }
      rw H0.
      rw skipn_app in H0.
      rw length_app /= in lenctx'.
      specialize (IHctx args s ctx'). forward IHctx by lia.
      assert (context_assumptions ctx' - #|args| = 0) by lia.
      rw H skipn_0 in H0. apply app_inj_tail in H0 as [Ha xu]. subst x.
      rw -Ha.
      rw -Ha in Hl. specialize (IHctx Hl).
      rw firstn_app in Hr |- *.
      rw H [firstn _ [u]]firstn_0 // app_nil_r in Hr |- *.
      specialize (IHctx Hr). rw app_assoc.
      now econstructor.
    + rw ?skipn_S in Hl, Hr, H.
      destruct a as [na' [b'|] ty']; simpl in *; noconf H.
      pose proof (context_subst_length Hl). rw subst_context_length in H.
      rw {3}H -subst_app_simpl [firstn #|ctx| _ ++ _]firstn_skipn. constructor.
      apply IHctx => //.
Qed.

(** ** Further non-instantiation content of upstream [PCUICSubstitution.v]

    None of the following needs [type_inst] or the substitution theorem, so it
    is kept here.  [usubst_well_subst] in particular is the second half of the
    bridge: together with [subslet_usubst] it is what [subslet_well_subst] is
    assembled from.  That last lemma needs weakening for typing
    ([Typing/PCUICWeakeningTyp.shift_typing]), and is proved below. *)

Lemma usubst_well_subst {cf:checker_flags} {gc : GuardChecker} {Σ} {Γ σ Δ} :
  usubst Γ σ Δ ->
  (forall x decl, nth_error Γ x = Some decl ->
    Σ ;;; Δ |- σ x : (decl.(decl_type)).[↑^(S x) ∘s σ]) ->
  well_subst Σ Γ σ Δ.
Proof.
  intros us hty. split; eauto.
  intros x decl hnth. specialize (hty x decl hnth). now sigma.
Qed.

(** The bridge from a well-typed substitution list to a well-typed
    substitution.  Ported verbatim from upstream [PCUICSubstitution.v]; the one
    ingredient it was waiting for is [shift_typing]. *)
Lemma subslet_well_subst {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ Γ' s Δ} :
  subslet Σ Γ s Γ' ->
  wf_local Σ (Γ ,,, subst_context s 0 Δ) ->
  well_subst Σ (Γ ,,, Γ' ,,, Δ) (⇑^#|Δ| (s ⋅n ids)) (Γ ,,, subst_context s 0 Δ).
Proof.
  intros hs hsΔ.
  apply usubst_well_subst.
  * apply (subslet_usubst hs).
  * intros x decl.
    case: nth_error_app_context => //.
    { intros d hnth hn [= ->].
      rw {1}Upn_eq subst_consn_lt; len => //. rw /subst_fn.
      rw idsn_lt //.
      eapply meta_conv.
      - econstructor; auto.
        rw nth_error_app_lt; len => //.
        now rw nth_error_subst_context hnth.
      - rw /subst_decl. simpl.
        sigma. rw -shiftk_shift -subst_compose_assoc -shiftk_shift.
        rw subst_shift_comm.
        rw -subst_fn_subst_consn. lia_f_equal. }
    { intros n hnth; len; intros hd [= ->].
      pose proof (subslet_length hs).
      move: hnth; case: nth_error_app_context => //.
      * intros n hnth hx [= ->].
        rw {1}Upn_eq subst_consn_ge; len => //; try lia.
        rw subst_consn_compose.
        rw subst_consn_lt; len; try lia.
        unfold subst_fn. rw nth_error_map.
        destruct (subslet_nth_error hs hnth) as [t [hnths [hty hb]]].
        rw hnths /=. sigma in hty.
        eapply meta_conv in hty.
        2:now rw skipn_subst ?Upn_0; try lia.
        eapply (shift_typing (Δ := subst_context s 0 Δ)) in hty.
        2:tas.
        2:now len.
        rw inst_assoc in hty.
        rw Upn_eq.
        eapply meta_conv; eauto.
        eapply inst_ext.
        rw (shift_subst_consn_ge (S x)); len; try lia.
        rw subst_compose_assoc.
        now replace (S x - #|Δ|) with (S (x - #|Δ|)) by lia.
      * intros n hnth hn [= ->].
        eapply meta_conv_all.
        2:reflexivity.
        2:{ rw Upn_subst_consn_ge; try lia. rw compose_ids_l.
            instantiate (1 := tRel (x - #|s|)).
            rw /shiftk. lia_f_equal. }
        2:{ econstructor; eauto. }
        eapply meta_conv.
        { econstructor; tas.
          rw nth_error_app_context_ge; len; try lia.
          rw H. erewrite <- hnth. lia_f_equal. }
        rw lift0_inst.
        rw Upn_eq.
        rw shift_subst_consn_ge; len; try lia.
        rw subst_consn_compose shift_subst_consn_ge; len; try lia.
        rw H. rw shiftk_compose. lia_f_equal.
    }
Qed.

(** ** Substitution and the compare relations

    These are pure syntax (they do not mention reduction nor the untyped
    cumulativity relation this branch deleted), so they are kept. *)

End AbstractPositivity.

Set Default Goal Selector "!".

Create HintDb subst.

#[global]
Hint Rewrite @app_context_length : wf.
#[global] Hint Constructors subslet : pcuic.
#[global] Hint Resolve subslet_ass_tip subslet_def_tip : pcuic.
#[global]
Hint Unfold subst1 : subst.
#[global]
Hint Rewrite subst_mkApps distr_subst: subst.
#[global]
Hint Rewrite idsn_length : len.
