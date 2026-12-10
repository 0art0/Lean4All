(** * Run 101 (D100-2 (a)): the annotated inference with a let case

    [mvp_infer_cvz] is a twin of [mvp_infer_cv] (NestedMvpConv.v, which is
    not edited) with one more case: [tLetIn na s b B t A] is inferred by
    the rule [type_LetIn].  It infers [B : tSort s] (syntactically), checks
    [b] against [B] and [t] against its annotation [A] (both up to the
    oracle [cv], through [mvp_cmp_cv]) in [Γ ,, vdef na s b B], requires
    [A] to infer to a sort there and the binder relevance to be that of
    [s]; the answer is [A {0 := b}].  Every other case is that of
    [mvp_infer_cv], so every success of [mvp_infer_cv] is one of
    [mvp_infer_cvz] with the same answer ([mvp_infer_cvz_of]).
    [tCase], [tProj], [tFix], [tCoFix] are still refused (not cheap: they
    need the case/projection side conditions of the typing rules).
    Soundness: [mvp_infer_cvz_sound] (same statement as
    [mvp_infer_cv_sound]) and [mvp_check_cviz_sound]. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICSubslet PCUICSubstitution PCUICCtxInst PCUICConversionBoundary.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv.
Set Default Goal Selector "!".

Section ConvZ.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

Section CheckZ.
Context (cv : context -> Sort.t -> term -> term -> bool).

Fixpoint mvp_infer_cvz (Γ : context) (t : term) {struct t} : option term :=
  match t with
  | tRel n => option_map (fun d => lift0 (S n) d.(decl_type)) (nth_error Γ n)
  | tSort s => Some (tSort (Sort.super s))
  | tProd na s1 s2 A B =>
    if relevance_of_sort s1 == binder_relevance na then
      match mvp_infer_cvz Γ A, mvp_infer_cvz (Γ ,, vass na s1 A) B with
      | Some (tSort s1'), Some (tSort s2') =>
        if (s1' == s1) && (s2' == s2) then Some (tSort (Sort.sort_of_product s1 s2)) else None
      | _, _ => None
      end
    else None
  | tLambda na s1 s2 A B b =>
    (* gate gap (d1), rule [type_Lambda]; only with the mode flag on *)
    if mvp_extb && (relevance_of_sort s1 == binder_relevance na) then
      let Γ' := Γ ,, vass na s1 A in
      match mvp_infer_cvz Γ A, mvp_infer_cvz Γ' B, mvp_infer_cvz Γ' b with
      | Some TA, Some TB, Some Tb =>
        if (TA == tSort s1) && (TB == tSort s2) && mvp_cmp_cv cv Γ' s2 Tb B
        then Some (tProd na s1 s2 A B) else None
      | _, _, _ => None
      end
    else None
  (* run 101: the let, rule [type_LetIn] *)
  | tLetIn na s b B t A =>
    if relevance_of_sort s == binder_relevance na then
      let Γ' := Γ ,, vdef na s b B in
      match mvp_infer_cvz Γ B, mvp_infer_cvz Γ b, mvp_infer_cvz Γ' A, mvp_infer_cvz Γ' t with
      | Some TB, Some Tb, Some (tSort sA), Some Tt =>
        if (TB == tSort s) && mvp_cmp_cv cv Γ s Tb B && mvp_cmp_cv cv Γ' sA Tt A then Some (A {0 := b}) else None
      | _, _, _, _ => None
      end
    else None
  | tApp na sA sB A B f a =>
    if relevance_of_sort sA == binder_relevance na then
      match mvp_infer_cvz Γ A, mvp_infer_cvz (Γ ,, vass na sA A) B, mvp_infer_cvz Γ f, mvp_infer_cvz Γ a with
      | Some TA, Some TB, Some Tf, Some Ta =>
        if (TA == tSort sA) && (TB == tSort sB) &&
           mvp_cmp_cv cv Γ (Sort.sort_of_product sA sB) Tf (tProd na sA sB A B) && mvp_cmp_cv cv Γ sA Ta A
        then Some (B {0 := a}) else None
      | _, _, _, _ => None
      end
    else None
  | tConst c u =>
    match lk c with
    | Some (ConstantDecl cb) => if oki cb.(cst_universes) u then Some (subst_instance u cb.(cst_type)) else None
    | _ => None
    end
  | tInd ind u args =>
    match lk ind.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        if oki mdecl.(ind_universes) u &&
           mvp_inst_loop (mvp_infer_cvz Γ) (mvp_cmp_cv cv Γ) args (List.rev (ind_telescope mdecl idecl u))
        then Some (tSort (subst_instance_sort u idecl.(ind_sort))) else None
      | None => None
      end
    | _ => None
    end
  | tConstruct ind c u args =>
    match lk ind.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        match nth_error idecl.(ind_ctors) c with
        | Some cdecl =>
          if oki mdecl.(ind_universes) u &&
             mvp_inst_loop (mvp_infer_cvz Γ) (mvp_cmp_cv cv Γ) args (List.rev (cstr_telescope ind mdecl cdecl u))
          then Some (cstr_node_type ind mdecl cdecl u args) else None
        | None => None
        end
      | None => None
      end
    | _ => None
    end
  | tUp s s' A =>
    match mvp_infer_cvz Γ A with
    | Some TA => if (TA == tSort s) && mvp_upb s s' then Some (tSort s') else None
    | None => None
    end
  (* run 23: the arity lift, as in [mvp_infer_app] (flag [mvp_fasb]) *)
  | tUpA T s' f =>
    if mvp_fasb then
      match T with
      | tProd na sA sB A B =>
        match mvp_infer_cvz Γ f, mvp_infer_cvz Γ T, arity_concl B with
        | Some Tf, Some (tSort _), Some s =>
          if (Tf == T) && arity_relevant T && mvp_upb s s' then Some (arity_up T s') else None
        | _, _, _ => None
        end
      | _ => None
      end
    else None
  | _ => None
  end.

Definition mvp_check_cviz (Γ : context) (s : Sort.t) (t B : term) : bool :=
  match mvp_infer_cvz Γ t with Some T => mvp_cmp_cv cv Γ s T B | None => false end.

Lemma mvp_infer_cvz_of t : forall Γ T, mvp_infer_cv lk oki cv Γ t = Some T -> mvp_infer_cvz Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cv lk oki cv Γ t1) as [T1|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cv lk oki cv _ t2) as [T2|] eqn:e2; [|destruct T1 as [| | | |? | | | | | | | | | | | | | | | ]; discriminate].
    rw (IHt2 _ _ e2). exact.
  - destruct (_ && _); [|discriminate].
    destruct (mvp_infer_cv lk oki cv Γ t1) as [TA|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cv lk oki cv _ t2) as [TB|] eqn:e2; [|discriminate]. rw (IHt2 _ _ e2).
    destruct (mvp_infer_cv lk oki cv _ t3) as [Tb|] eqn:e3; [|discriminate]. rw (IHt3 _ _ e3).
    destruct (TA == _); [|discriminate]. destruct (TB == _); [|discriminate]. cbn.
    destruct (mvp_cmp_cv cv _ _ Tb _) eqn:c3; [|discriminate]. exact.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cv lk oki cv Γ t1) as [TA|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cv lk oki cv _ t2) as [TB|] eqn:e2; [|discriminate]. rw (IHt2 _ _ e2).
    destruct (mvp_infer_cv lk oki cv Γ t3) as [Tf|] eqn:e3; [|discriminate]. rw (IHt3 _ _ e3).
    destruct (mvp_infer_cv lk oki cv Γ t4) as [Ta|] eqn:e4; [|discriminate]. rw (IHt4 _ _ e4).
    destruct (TA == _); [|discriminate]. destruct (TB == _); [|discriminate]. cbn.
    destruct (mvp_cmp_cv cv Γ _ Tf _) eqn:c3; [|discriminate].
    destruct (mvp_cmp_cv cv Γ _ Ta _) eqn:c4; [|discriminate]. exact.
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki _ _) eqn:ho; cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cv lk oki cv Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki _ _) eqn:ho; cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cv lk oki cv Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
  - destruct (mvp_infer_cv lk oki cv Γ t) as [TA|] eqn:e1; [|discriminate]. now rw (IHt _ _ e1).
  - destruct mvp_fasb; [|discriminate].
    destruct t1 as [| | | | |na sA sB A B| | | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_infer_cv lk oki cv Γ t2) eqn:e1; [|discriminate]. rw (IHt2 _ _ e1).
    destruct (mvp_infer_cv lk oki cv Γ (tProd na sA sB A B)) eqn:e3; [|discriminate]. now rw (IHt1 _ _ e3).
Qed.

Lemma mvp_check_cviz_of Γ s t B : mvp_check_cvi lk oki cv Γ s t B -> mvp_check_cviz Γ s t B.
Proof.
  rw /mvp_check_cvi /mvp_check_cviz.
  destruct (mvp_infer_cv lk oki cv Γ t) as [T|] eqn:e; [|discriminate]. by rw (mvp_infer_cvz_of _ _ _ e).
Qed.
End CheckZ.

Section SoundZ.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_inst_loopz_sound cv (hcv : mvp_cv_sound Σ cv) Γ (hw : wf_local Σ Γ) args :
  All (fun t => forall Γ T, mvp_infer_cvz cv Γ t = Some T -> wf_local Σ Γ -> wf_universes Σ t -> Σ ;;; Γ |- t : T) args ->
  forallb (wf_universes Σ) args ->
  forall Δ0, wf_local Σ (Γ ,,, Δ0) ->
  mvp_inst_loop (mvp_infer_cvz cv Γ) (mvp_cmp_cv cv Γ) args (List.rev Δ0) ->
  ctx_inst (typing Σ) Γ args (List.rev Δ0).
Proof.
  intros X. induction X as [|a l ha hl IH]; intros hua Δ0 hwΔ hin.
  - destruct (List.rev Δ0); [constructor|discriminate].
  - cbn in hua. move/andP: hua => [hua hual].
    destruct (List.rev Δ0) as [|d Δ'] eqn:eΔ; [discriminate|].
    have e0 : Δ0 = List.rev Δ' ++ [d].
    { rw -(List.rev_involutive Δ0) eΔ. reflexivity. }
    subst Δ0. clear eΔ. cbn in hin.
    destruct d as [na [b|] ty s]; cbn in hin; [discriminate|].
    destruct (mvp_infer_cvz cv Γ a) as [Ta|] eqn:ha'; [|discriminate].
    move/andP: hin => [hc hin].
    have hwd : wf_local Σ (Γ ,,, [vass na s ty] ,,, List.rev Δ').
    { move: hwΔ. rw /app_context -app_assoc. exact. }
    have hwd0 := (All_local_env_app_inv hwd).1.
    have tty : Σ ;;; Γ |- ty : tSort s.
    { inversion hwd0 as [|? ? ? ? hΓ hj|]; subst.
      destruct hj as [_ [s' [hs [[es _]]]]]. cbn in es, hs. subst s'. exact hs. }
    have ta : Σ ;;; Γ |- a : ty := mvp_cmp_cv_sound Σ cv hcv Γ s a Ta ty hc hw (ha _ _ ha' hw hua) tty.
    constructor; [exact ta|].
    pose proof (substitution_wf_local (Γ' := [vass na s ty]) (subslet_ass_tip ta) hwd) as hws.
    specialize (IH hual (subst_context [a] 0 (List.rev Δ')) hws).
    rw -subst_telescope_subst_context List.rev_involutive in IH. exact (IH hin).
Qed.

Theorem mvp_infer_cvz_sound cv (hcv : mvp_cv_sound Σ cv) t : forall Γ T, mvp_infer_cvz cv Γ t = Some T -> wf_local Σ Γ ->
  wf_universes Σ t -> Σ ;;; Γ |- t : T.
Proof.
  induction t using term_forall_list_ind; intros Γ T hi hw hu; cbn in hi; try discriminate.
  - destruct (nth_error Γ n) as [d|] eqn:hn; cbn in hi; [|discriminate].
    injection hi as <-. exact (type_Rel _ _ _ _ hw hn).
  - injection hi as <-. apply type_Sort; [exact hw|]. cbn in hu. now apply/wf_sort_reflect.
  - lazymatch goal with |- _ ;;; _ |- tProd ?n ?a ?b ?A ?B : _ =>
      rename n into na; rename a into s1; rename b into s2; rename A into t1; rename B into t2 end.
    cbn in hu. move/and4P: hu => [_ _ huA huB].
    destruct (relevance_of_sort s1 == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_cvz cv Γ t1) as [[]|] eqn:hA; try discriminate.
    destruct (mvp_infer_cvz cv (Γ ,, vass na s1 t1) t2) as [[]|] eqn:hB; try discriminate.
    lazymatch type of hA with _ = Some (tSort ?x) => rename x into s end.
    lazymatch type of hB with _ = Some (tSort ?x) => rename x into s0 end.
    destruct (s == s1) eqn:e1; [|discriminate]. destruct (s0 == s2) eqn:e2; [|discriminate].
    apply eqb_eq in e1, e2. subst s s0.
    injection hi as <-.
    have tA := IHt1 _ _ hA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s na t1 s1).
    { split; [exact tt|]. exists s1. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    apply type_Prod; [exact lA|]. apply IHt2; [exact hB| |exact huB].
    apply All_local_env_snoc; [exact hw|exact lA].
  - (* gate gap (d1): the lambda, by [type_Lambda] *)
    lazymatch goal with |- _ ;;; _ |- tLambda ?n ?a ?b ?A ?B ?c : _ =>
      rename n into na; rename a into s1; rename b into s2; rename A into A0; rename B into B0; rename c into b0 end.
    cbn in hu. move/and5P: hu => [_ _ huA huB hub].
    destruct mvp_extb; [|discriminate]. cbn [andb] in hi.
    destruct (relevance_of_sort s1 == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_cvz cv Γ A0) as [TA|] eqn:hA; [|discriminate].
    destruct (mvp_infer_cvz cv (Γ ,, vass na s1 A0) B0) as [TB|] eqn:hB; [|discriminate].
    destruct (mvp_infer_cvz cv (Γ ,, vass na s1 A0) b0) as [Tb|] eqn:hb; [|discriminate].
    destruct (TA == tSort s1) eqn:e1; [|discriminate]. destruct (TB == tSort s2) eqn:e2; [|discriminate].
    cbn in hi.
    destruct (mvp_cmp_cv cv _ s2 Tb B0) eqn:e3; [|discriminate].
    apply eqb_eq in e1, e2. subst TA TB. injection hi as <-.
    have tA := IHt1 _ _ hA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s na A0 s1).
    { split; [exact tt|]. exists s1. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    have hw' : wf_local Σ (Γ ,, vass na s1 A0) by (apply All_local_env_snoc; [exact hw|exact lA]).
    have tB := IHt2 _ _ hB hw' huB.
    have tb := mvp_cmp_cv_sound Σ cv hcv _ _ b0 Tb _ e3 hw' (IHt3 _ _ hb hw' hub) tB.
    exact (type_Lambda _ _ _ _ _ _ _ _ lA tB tb).
  - (* run 101: the let, by [type_LetIn] *)
    lazymatch goal with |- _ ;;; _ |- tLetIn ?n ?a ?b ?B ?c ?A : _ =>
      rename n into na; rename a into s; rename b into b0; rename B into B0; rename c into t0; rename A into A0 end.
    cbn in hu. move/and5P: hu => [_ hub huB hut huA].
    destruct (relevance_of_sort s == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_cvz cv Γ B0) as [TB|] eqn:hB; [|discriminate].
    destruct (mvp_infer_cvz cv Γ b0) as [Tb|] eqn:hb; [|discriminate].
    destruct (mvp_infer_cvz cv (Γ ,, vdef na s b0 B0) A0) as [[]|] eqn:hA; try discriminate.
    lazymatch type of hA with _ = Some (tSort ?x) => rename x into sA end.
    destruct (mvp_infer_cvz cv (Γ ,, vdef na s b0 B0) t0) as [Tt|] eqn:ht; [|discriminate].
    destruct (TB == tSort s) eqn:e1; [|discriminate]. apply eqb_eq in e1. subst TB.
    destruct (mvp_cmp_cv cv Γ s Tb B0) eqn:e2; [|discriminate].
    destruct (mvp_cmp_cv cv _ sA Tt A0) eqn:e3; [|discriminate].
    cbn in hi. injection hi as <-.
    have tB := IHt2 _ _ hB hw huB.
    have tb := mvp_cmp_cv_sound Σ cv hcv Γ s b0 Tb B0 e2 hw (IHt1 _ _ hb hw hub) tB.
    have lB : lift_typing typing Σ Γ (Judge (Some b0) B0 (Some s) (Some na.(binder_relevance))).
    { split; [exact tb|]. exists s. split; [exact tB|]. constructor. split; [reflexivity|exact er]. }
    have hw' : wf_local Σ (Γ ,, vdef na s b0 B0) by (apply All_local_env_snoc; [exact hw|exact lB]).
    have tA := IHt4 _ _ hA hw' huA.
    have tt0 := mvp_cmp_cv_sound Σ cv hcv _ _ t0 Tt _ e3 hw' (IHt3 _ _ ht hw' hut) tA.
    eapply type_LetIn; [exact lB|exact tA|exact tt0].
  - lazymatch goal with |- _ ;;; _ |- tApp ?n ?a ?b ?A ?B ?f ?x : _ =>
      rename n into na; rename a into sA; rename b into sB; rename A into A0; rename B into B0;
      rename f into f0; rename x into a0 end.
    cbn in hu. move/and5P: hu => [_ _ huA huB /andP [huf hua]].
    destruct (relevance_of_sort sA == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_cvz cv Γ A0) as [TA|] eqn:hA; [|discriminate].
    destruct (mvp_infer_cvz cv (Γ ,, vass na sA A0) B0) as [TB|] eqn:hB; [|discriminate].
    destruct (mvp_infer_cvz cv Γ f0) as [Tf|] eqn:hf; [|discriminate].
    destruct (mvp_infer_cvz cv Γ a0) as [Ta|] eqn:ha; [|discriminate].
    destruct (TA == tSort sA) eqn:e1; [|discriminate]. destruct (TB == tSort sB) eqn:e2; [|discriminate].
    cbn in hi.
    destruct (mvp_cmp_cv cv Γ _ Tf _) eqn:e3; [|discriminate]. destruct (mvp_cmp_cv cv Γ sA Ta A0) eqn:e4; [|discriminate].
    apply eqb_eq in e1, e2. subst TA TB. cbn in hi. injection hi as <-.
    have tA := IHt1 _ _ hA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s na A0 sA).
    { split; [exact tt|]. exists sA. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    have tB : Σ ;;; Γ ,, vass na sA A0 |- B0 : tSort sB.
    { apply IHt2; [exact hB| |exact huB]. apply All_local_env_snoc; [exact hw|exact lA]. }
    have tP : Σ ;;; Γ |- tProd na sA sB A0 B0 : tSort (Sort.sort_of_product sA sB) := type_Prod _ _ _ _ _ _ _ lA tB.
    have tf := mvp_cmp_cv_sound Σ cv hcv Γ _ f0 Tf _ e3 hw (IHt3 _ _ hf hw huf) tP.
    have ta := mvp_cmp_cv_sound Σ cv hcv Γ _ a0 Ta _ e4 hw (IHt4 _ _ ha hw hua) tA.
    exact (type_App _ _ _ _ _ _ _ _ _ lA tB tf ta).
  - lazymatch goal with |- _ ;;; _ |- tConst ?c _ : _ => rename c into kc end.
    destruct (lk kc) as [[cb|]|] eqn:hl; try discriminate.
    destruct (oki (cst_universes cb) u) eqn:ho; [|discriminate]. injection hi as <-.
    apply type_Const; [exact hw| |exact (hoki _ _ ho hu)].
    apply lookup_global_Some_if_In. have e := hlk kc. rw /lookup_env in e. rw -e. exact hl.
  - lazymatch goal with |- _ ;;; _ |- tInd ?i ?v ?l : _ => rename i into ind; rename v into u; rename l into args end.
    cbn in hu. move/andP: hu => [hui hua].
    destruct (lk (inductive_mind ind)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
    destruct (oki (ind_universes mdecl) u) eqn:ho; [|discriminate]. cbn in hi.
    destruct (mvp_inst_loop _ _ args _) eqn:hin; [|discriminate]. injection hi as <-.
    have decl : declared_inductive Σ ind mdecl idecl.
    { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind ind); rw /lookup_env in e; rw -e; exact hl|exact hb]. }
    have hc := hoki _ _ ho hui.
    refine (type_Ind _ _ _ _ _ mdecl idecl hw decl hc _).
    exact (mvp_inst_loopz_sound cv hcv Γ hw args X hua _ (conv_boundary_ind_telescope hw decl hc).1 hin).
  - lazymatch goal with |- _ ;;; _ |- tConstruct ?i ?k ?v ?l : _ =>
      rename i into ind; rename k into c; rename v into u; rename l into args end.
    cbn in hu. move/andP: hu => [hui hua].
    destruct (lk (inductive_mind ind)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
    destruct (nth_error (ind_ctors idecl) c) as [cdecl|] eqn:hc; [|discriminate].
    destruct (oki (ind_universes mdecl) u) eqn:ho; [|discriminate]. cbn in hi.
    destruct (mvp_inst_loop _ _ args _) eqn:hin; [|discriminate]. injection hi as <-.
    have decl : declared_constructor Σ (ind, c) mdecl idecl cdecl.
    { split; [split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind ind); rw /lookup_env in e; rw -e; exact hl|exact hb]|exact hc]. }
    have hcu := hoki _ _ ho hui.
    refine (type_Construct _ _ _ _ _ _ mdecl idecl cdecl hw decl hcu _).
    exact (mvp_inst_loopz_sound cv hcv Γ hw args X hua _ (conv_boundary_cstr_telescope hw decl hcu) hin).
  - (* E2: the lift, by [type_Up] *)
    cbn in hu. move/andP: hu => [/andP [_ hs'] huA].
    destruct (mvp_infer_cvz cv Γ t) as [TA|] eqn:hA; [|discriminate].
    destruct (TA == tSort s) eqn:e1; [|discriminate]. apply eqb_eq in e1. subst TA.
    destruct (mvp_upb s s') eqn:e2; [|discriminate]. cbn in hi. injection hi as <-.
    apply type_Up; [exact (IHt _ _ hA hw huA)|now apply/wf_sort_reflect|].
    exact (mvp_up_sound_ext Σ hup _ _ e2).
  - (* run 23: the arity lift, by [type_UpA] *)
    cbn in hu. move/andP: hu => [/andP [huT hs'] huf].
    destruct mvp_fasb; [|discriminate].
    destruct t1 as [| | | | |na sA sB A B| | | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_infer_cvz cv Γ t2) as [Tf|] eqn:hf; [|discriminate].
    destruct (mvp_infer_cvz cv Γ (tProd na sA sB A B)) as [[]|] eqn:hT; try discriminate.
    destruct (arity_concl B) as [sc|] eqn:hc; [|discriminate].
    destruct (Tf == _) eqn:e1; [|discriminate]. apply eqb_eq in e1. subst Tf.
    destruct (arity_relevant _) eqn:er; [|discriminate].
    destruct (mvp_upb sc s') eqn:e2; [|discriminate]. cbn in hi. injection hi as <-.
    have hws : wf_sort Σ s' by apply/wf_sort_reflect.
    pose proof (IHt1 _ _ hT hw huT) as hTT.
    refine (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ (IHt2 _ _ hf hw huf) hTT hc er hws (mvp_up_sound_ext Σ hup _ _ e2) _).
    refine (mvp_arity_up_typed Σ s' _ _ _ hTT _ hws). cbn. by rw hc.
Qed.

Lemma mvp_check_cviz_sound cv (hcv : mvp_cv_sound Σ cv) Γ s t T : mvp_check_cviz cv Γ s t T -> wf_local Σ Γ ->
  wf_universes Σ t -> Σ ;;; Γ |- T : tSort s -> Σ ;;; Γ |- t : T.
Proof.
  rw /mvp_check_cviz. destruct (mvp_infer_cvz cv Γ t) as [T0|] eqn:ht; [|discriminate].
  intros hc hw hu tT. exact (mvp_cmp_cv_sound Σ cv hcv Γ s t T0 T hc hw (mvp_infer_cvz_sound cv hcv t Γ _ ht hw hu) tT).
Qed.
End SoundZ.
End ConvZ.
