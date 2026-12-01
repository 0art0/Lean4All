(* Distributed under the terms of the MIT license. *)
(** * Run 119 (D118-4): the annotated inference with a projection case

    [mvp_infer_cvp] is a twin of [mvp_infer_cv] (NestedMvpConv.v, which is
    not edited) with one more case: [tProj p u args s c] is inferred by the
    rule [type_Proj].  The projection is looked up in the environment (the
    record's only constructor and the projection's declaration), the
    scrutinee [c] is inferred and its type compared with
    [tInd p.(proj_ind) u args] (syntactically, or else up to the oracle
    [cv] once the node [tInd p.(proj_ind) u args] has been checked as the
    inductive case does), the parameters [args] are walked along the
    record's parameters at the instance [u] (as [type_Proj] asks), and the
    recorded sort [s] must be the declared sort of the field at [u].  The
    answer is [subst0 (c :: rev args) (proj_type pdecl)@[u]].  The sorting
    of that type, which [type_Proj] also asks, is not computed: it follows
    from the declaration of the projection in a well-formed environment
    ([declared_projection_typing], PCUICAnnotatedProjection.v), so the case
    is structural and needs no fuel.

    Every other case is that of [mvp_infer_cv], so every success of
    [mvp_infer_cv] is one of [mvp_infer_cvp] with the same answer
    ([mvp_infer_cvp_of]).  A larger oracle keeps every success
    ([mvp_infer_cvp_mono]).  Soundness: [mvp_infer_cvp_sound] (same
    statement as [mvp_infer_cv_sound]); the instance check over it,
    [mvp_inst_check_cvpi], accepts whatever [mvp_inst_check_cvi] accepts
    ([mvp_inst_check_cvpi_of]), is monotone ([mvp_inst_check_cvpi_mono])
    and sound ([mvp_inst_check_cvpi_sound]). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICSubslet PCUICSubstitution PCUICCtxInst PCUICConversionBoundary PCUICAnnotatedProjection PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead NestedMvpConv.
Set Default Goal Selector "!".

Section ConvP.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

Section CheckP.
Context (cv : context -> Sort.t -> term -> term -> bool).

Fixpoint mvp_infer_cvp (Γ : context) (t : term) {struct t} : option term :=
  match t with
  | tRel n => option_map (fun d => lift0 (S n) d.(decl_type)) (nth_error Γ n)
  | tSort s => Some (tSort (Sort.super s))
  | tProd na s1 s2 A B =>
    if relevance_of_sort s1 == binder_relevance na then
      match mvp_infer_cvp Γ A, mvp_infer_cvp (Γ ,, vass na s1 A) B with
      | Some (tSort s1'), Some (tSort s2') =>
        if (s1' == s1) && (s2' == s2) then Some (tSort (Sort.sort_of_product s1 s2)) else None
      | _, _ => None
      end
    else None
  | tLambda na s1 s2 A B b =>
    (* gate gap (d1), rule [type_Lambda]; only with the mode flag on *)
    if mvp_extb && (relevance_of_sort s1 == binder_relevance na) then
      let Γ' := Γ ,, vass na s1 A in
      match mvp_infer_cvp Γ A, mvp_infer_cvp Γ' B, mvp_infer_cvp Γ' b with
      | Some TA, Some TB, Some Tb =>
        if (TA == tSort s1) && (TB == tSort s2) && mvp_cmp_cv cv Γ' s2 Tb B
        then Some (tProd na s1 s2 A B) else None
      | _, _, _ => None
      end
    else None
  | tApp na sA sB A B f a =>
    if relevance_of_sort sA == binder_relevance na then
      match mvp_infer_cvp Γ A, mvp_infer_cvp (Γ ,, vass na sA A) B, mvp_infer_cvp Γ f, mvp_infer_cvp Γ a with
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
           mvp_inst_loop (mvp_infer_cvp Γ) (mvp_cmp_cv cv Γ) args (List.rev (ind_telescope mdecl idecl u))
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
             mvp_inst_loop (mvp_infer_cvp Γ) (mvp_cmp_cv cv Γ) args (List.rev (cstr_telescope ind mdecl cdecl u))
          then Some (cstr_node_type ind mdecl cdecl u args) else None
        | None => None
        end
      | None => None
      end
    | _ => None
    end
  | tUp s s' A =>
    match mvp_infer_cvp Γ A with
    | Some TA => if (TA == tSort s) && mvp_upb s s' then Some (tSort s') else None
    | None => None
    end
  (* run 23: the arity lift, as in [mvp_infer_app] (flag [mvp_fasb]) *)
  | tUpA T s' f =>
    if mvp_fasb then
      match T with
      | tProd na sA sB A B =>
        match mvp_infer_cvp Γ f, mvp_infer_cvp Γ T, arity_concl B with
        | Some Tf, Some (tSort _), Some s =>
          if (Tf == T) && arity_relevant T && mvp_upb s s' then Some (arity_up T s') else None
        | _, _, _ => None
        end
      | _ => None
      end
    else None
  (* run 119: the projection, rule [type_Proj] *)
  | tProj p u args s c =>
    match lk p.(proj_ind).(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) p.(proj_ind).(inductive_ind) with
      | Some idecl =>
        match nth_error idecl.(ind_ctors) 0, nth_error idecl.(ind_projs) p.(proj_arg), mvp_infer_cvp Γ c with
        | Some cdecl, Some pdecl, Some Tc =>
          if (mdecl.(ind_npars) == p.(proj_npars)) && (#|args| == mdecl.(ind_npars)) &&
             (s == subst_instance_sort u pdecl.(proj_sort)) &&
             (if Tc == tInd p.(proj_ind) u args then true
              else oki mdecl.(ind_universes) u &&
                   mvp_inst_loop (mvp_infer_cvp Γ) (mvp_cmp_cv cv Γ) args (List.rev (ind_telescope mdecl idecl u)) &&
                   cv Γ (subst_instance_sort u idecl.(ind_sort)) Tc (tInd p.(proj_ind) u args)) &&
             mvp_inst_loop (mvp_infer_cvp Γ) (mvp_cmp_cv cv Γ) args (List.rev (subst_instance u mdecl.(ind_params)))
          then Some (subst0 (c :: List.rev args) (subst_instance u pdecl.(proj_type))) else None
        | _, _, _ => None
        end
      | None => None
      end
    | _ => None
    end
  | _ => None
  end.

(** The checks over [mvp_infer_cvp]. *)
Definition mvp_check_cvpi (Γ : context) (s : Sort.t) (t B : term) : bool :=
  match mvp_infer_cvp Γ t with Some T => mvp_cmp_cv cv Γ s T B | None => false end.

Fixpoint mvp_inst_check_cvpi (Γ : context) (ts : list term) (Δ : context) : bool :=
  match ts, Δ with
  | [], [] => true
  | t :: ts, d :: Δ =>
    match d.(decl_body), mvp_infer_cvp Γ d.(decl_type) with
    | None, Some (tSort s) =>
      mvp_check_cvpi Γ s t d.(decl_type) && mvp_inst_check_cvpi Γ ts (subst_telescope [t] 0 Δ)
    | _, _ => false
    end
  | _, _ => false
  end.

Lemma mvp_infer_cvp_of t : forall Γ T, mvp_infer_cv lk oki cv Γ t = Some T -> mvp_infer_cvp Γ t = Some T.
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

Lemma mvp_check_cvpi_of Γ s t B : mvp_check_cvi lk oki cv Γ s t B -> mvp_check_cvpi Γ s t B.
Proof.
  rw /mvp_check_cvi /mvp_check_cvpi.
  destruct (mvp_infer_cv lk oki cv Γ t) as [T|] eqn:e; [|discriminate]. by rw (mvp_infer_cvp_of _ _ _ e).
Qed.

Lemma mvp_inst_check_cvpi_of Γ ts Δ : mvp_inst_check_cvi lk oki cv Γ ts Δ -> mvp_inst_check_cvpi Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|].
  destruct (mvp_infer_cv lk oki cv Γ (decl_type d)) as [T|] eqn:e; [|discriminate].
  rw (mvp_infer_cvp_of _ _ _ e). destruct T; try discriminate.
  move/andP=> [h1 h2]. by rw (IH _ h2) (mvp_check_cvpi_of _ _ _ _ h1).
Qed.

Lemma mvp_inst_check_cvpi_nil Γ : mvp_inst_check_cvpi Γ [] [].
Proof. reflexivity. Qed.
End CheckP.

(** A larger oracle keeps every success, with the same answer. *)
Section MonoP.
Context (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B).

Lemma mvp_infer_cvp_mono t : forall Γ T, mvp_infer_cvp cv1 Γ t = Some T -> mvp_infer_cvp cv2 Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cvp cv1 Γ t1) as [T1|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cvp cv1 _ t2) as [T2|] eqn:e2; [|destruct T1 as [| | | |? | | | | | | | | | | | | | | | ]; discriminate].
    rw (IHt2 _ _ e2). exact.
  - destruct (_ && _); [|discriminate].
    destruct (mvp_infer_cvp cv1 Γ t1) as [TA|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cvp cv1 _ t2) as [TB|] eqn:e2; [|discriminate]. rw (IHt2 _ _ e2).
    destruct (mvp_infer_cvp cv1 _ t3) as [Tb|] eqn:e3; [|discriminate]. rw (IHt3 _ _ e3).
    destruct (TA == _); [|discriminate]. destruct (TB == _); [|discriminate]. cbn.
    destruct (mvp_cmp_cv cv1 _ _ Tb _) eqn:c3; [|discriminate]. rw (mvp_cmp_cv_mono _ _ hcv _ _ _ _ c3). exact.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_cvp cv1 Γ t1) as [TA|] eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_cvp cv1 _ t2) as [TB|] eqn:e2; [|discriminate]. rw (IHt2 _ _ e2).
    destruct (mvp_infer_cvp cv1 Γ t3) as [Tf|] eqn:e3; [|discriminate]. rw (IHt3 _ _ e3).
    destruct (mvp_infer_cvp cv1 Γ t4) as [Ta|] eqn:e4; [|discriminate]. rw (IHt4 _ _ e4).
    destruct (TA == _); [|discriminate]. destruct (TB == _); [|discriminate]. cbn.
    destruct (mvp_cmp_cv cv1 Γ _ Tf _) eqn:c3; [|discriminate]. rw (mvp_cmp_cv_mono _ _ hcv _ _ _ _ c3).
    destruct (mvp_cmp_cv cv1 Γ _ Ta _) eqn:c4; [|discriminate]. rw (mvp_cmp_cv_mono _ _ hcv _ _ _ _ c4). exact.
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki _ _) eqn:ho; cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cvp cv1 Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw (mvp_cmp_cv_mono _ _ hcv _ _ _ _ h1). exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki _ _) eqn:ho; cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cvp cv1 Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw (mvp_cmp_cv_mono _ _ hcv _ _ _ _ h1). exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (ind_ctors idecl) as [|cdecl ctors]; [discriminate|].
    destruct nth_error as [pdecl|]; [|discriminate].
    destruct (mvp_infer_cvp cv1 Γ t) as [Tc|] eqn:ec; [|discriminate]. rw (IHt _ _ ec).
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    have hloop : forall Δ, mvp_inst_loop (mvp_infer_cvp cv1 Γ) (mvp_cmp_cv cv1 Γ) pars Δ ->
      mvp_inst_loop (mvp_infer_cvp cv2 Γ) (mvp_cmp_cv cv2 Γ) pars Δ.
    { induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
      destruct (decl_body d); [discriminate|]. destruct (mvp_infer_cvp cv1 Γ a) eqn:ea; [|discriminate].
      rw (Pa _ _ ea). move/andP => [h1 h2]. rw (mvp_cmp_cv_mono _ _ hcv _ _ _ _ h1). exact (IHX _ h2). }
    move/andP => [/andP [h123 hT] hpar]. rw h123 (hloop _ hpar) andb_true_r /=.
    destruct (Tc == _); [exact|]. move/andP: hT => [/andP [ho hin] hc]. by rw ho (hloop _ hin) (hcv _ _ _ _ hc).
  - destruct (mvp_infer_cvp cv1 Γ t) as [TA|] eqn:e1; [|discriminate]. now rw (IHt _ _ e1).
  - destruct mvp_fasb; [|discriminate].
    destruct t1 as [| | | | |na sA sB A B| | | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_infer_cvp cv1 Γ t2) eqn:e1; [|discriminate]. rw (IHt2 _ _ e1).
    destruct (mvp_infer_cvp cv1 Γ (tProd na sA sB A B)) eqn:e3; [|discriminate]. now rw (IHt1 _ _ e3).
Qed.

Lemma mvp_inst_check_cvpi_mono Γ ts Δ : mvp_inst_check_cvpi cv1 Γ ts Δ -> mvp_inst_check_cvpi cv2 Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|].
  destruct (mvp_infer_cvp cv1 Γ (decl_type d)) as [T|] eqn:e; [|discriminate].
  rw (mvp_infer_cvp_mono _ _ _ e). destruct T; try discriminate.
  move/andP=> [h1 h2]. rw (IH _ h2) andb_true_r.
  move: h1. rw /mvp_check_cvpi.
  destruct (mvp_infer_cvp cv1 Γ t) as [T0|] eqn:e0; [|discriminate]. rw (mvp_infer_cvp_mono _ _ _ e0).
  exact (mvp_cmp_cv_mono _ _ hcv _ _ _ _).
Qed.
End MonoP.

Section SoundP.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.


Lemma mvp_inst_loopp_sound cv (hcv : mvp_cv_sound Σ cv) Γ (hw : wf_local Σ Γ) args :
  All (fun t => forall Γ T, mvp_infer_cvp cv Γ t = Some T -> wf_local Σ Γ -> wf_universes Σ t -> Σ ;;; Γ |- t : T) args ->
  forallb (wf_universes Σ) args ->
  forall Δ0, wf_local Σ (Γ ,,, Δ0) ->
  mvp_inst_loop (mvp_infer_cvp cv Γ) (mvp_cmp_cv cv Γ) args (List.rev Δ0) ->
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
    destruct (mvp_infer_cvp cv Γ a) as [Ta|] eqn:ha'; [|discriminate].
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

Theorem mvp_infer_cvp_sound cv (hcv : mvp_cv_sound Σ cv) t : forall Γ T, mvp_infer_cvp cv Γ t = Some T -> wf_local Σ Γ ->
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
    destruct (mvp_infer_cvp cv Γ t1) as [[]|] eqn:hA; try discriminate.
    destruct (mvp_infer_cvp cv (Γ ,, vass na s1 t1) t2) as [[]|] eqn:hB; try discriminate.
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
    destruct (mvp_infer_cvp cv Γ A0) as [TA|] eqn:hA; [|discriminate].
    destruct (mvp_infer_cvp cv (Γ ,, vass na s1 A0) B0) as [TB|] eqn:hB; [|discriminate].
    destruct (mvp_infer_cvp cv (Γ ,, vass na s1 A0) b0) as [Tb|] eqn:hb; [|discriminate].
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
  - lazymatch goal with |- _ ;;; _ |- tApp ?n ?a ?b ?A ?B ?f ?x : _ =>
      rename n into na; rename a into sA; rename b into sB; rename A into A0; rename B into B0;
      rename f into f0; rename x into a0 end.
    cbn in hu. move/and5P: hu => [_ _ huA huB /andP [huf hua]].
    destruct (relevance_of_sort sA == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_cvp cv Γ A0) as [TA|] eqn:hA; [|discriminate].
    destruct (mvp_infer_cvp cv (Γ ,, vass na sA A0) B0) as [TB|] eqn:hB; [|discriminate].
    destruct (mvp_infer_cvp cv Γ f0) as [Tf|] eqn:hf; [|discriminate].
    destruct (mvp_infer_cvp cv Γ a0) as [Ta|] eqn:ha; [|discriminate].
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
    exact (mvp_inst_loopp_sound cv hcv Γ hw args X hua _ (conv_boundary_ind_telescope hw decl hc).1 hin).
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
    exact (mvp_inst_loopp_sound cv hcv Γ hw args X hua _ (conv_boundary_cstr_telescope hw decl hcu) hin).
  - (* run 119: the projection, by [type_Proj] ([declared_projection_typing]) *)
    lazymatch goal with |- _ ;;; _ |- tProj ?p0 ?v ?l ?s0 ?c0 : _ =>
      rename p0 into p; rename v into u; rename l into args; rename s0 into sp; rename c0 into c end.
    cbn in hu. move/and4P: hu => [hui hua hus huc].
    destruct (lk (inductive_mind (proj_ind p))) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind (proj_ind p))) as [idecl|] eqn:hb; [|discriminate].
    destruct (ind_ctors idecl) as [|cdecl ctors] eqn:hct; [discriminate|].
    destruct (nth_error (ind_projs idecl) (proj_arg p)) as [pdecl|] eqn:hp; [|discriminate].
    destruct (mvp_infer_cvp cv Γ c) as [Tc|] eqn:hc; [|discriminate].
    lazymatch type of hi with (if ?b then _ else _) = _ => destruct b eqn:hb0; [|discriminate] end.
    move/andP: hb0 => [/andP [/andP [/andP [en el] es] hT] hpar].
    injection hi as <-. apply eqb_eq in en, el, es. subst sp.
    have decl : declared_inductive Σ (proj_ind p) mdecl idecl.
    { split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind (proj_ind p)); rw /lookup_env in e; rw -e; exact hl|exact hb]. }
    have declp : declared_projection Σ p mdecl idecl cdecl pdecl.
    { split; [split; [exact decl|cbn; by rw hct]|split; [exact hp|exact en]]. }
    have tc0 := IHt _ _ hc hw huc.
    have tc : Σ ;;; Γ |- c : tInd (proj_ind p) u args.
    { destruct (Tc == tInd (proj_ind p) u args) eqn:eT; [apply eqb_eq in eT; subst Tc; exact tc0|].
      move/andP: hT => [/andP [ho hin] hcvT].
      have hcu := hoki _ _ ho hui.
      have tI : Σ ;;; Γ |- tInd (proj_ind p) u args : tSort (subst_instance_sort u (ind_sort idecl)).
      { refine (type_Ind _ _ _ _ _ mdecl idecl hw decl hcu _).
        exact (mvp_inst_loopp_sound cv hcv Γ hw args X hua _ (conv_boundary_ind_telescope hw decl hcu).1 hin). }
      exact (hcv Γ _ Tc _ hcvT hw c tc0 tI). }
    pose proof (hcu := annotated_scrutinee_instance (wfΣ := wfΣ) decl tc).
    have hwp : wf_local Σ (Γ ,,, subst_instance u (ind_params mdecl)).
    { pose proof (h := (conv_boundary_ind_telescope hw decl hcu).1).
      rw /ind_telescope subst_instance_app_ctx app_context_assoc in h.
      exact (All_local_env_app_inv h).1. }
    refine (declared_projection_typing (wfΣ := wfΣ) declp tc el _).
    exact (mvp_inst_loopp_sound cv hcv Γ hw args X hua _ hwp hpar).
  - (* E2: the lift, by [type_Up] *)
    cbn in hu. move/andP: hu => [/andP [_ hs'] huA].
    destruct (mvp_infer_cvp cv Γ t) as [TA|] eqn:hA; [|discriminate].
    destruct (TA == tSort s) eqn:e1; [|discriminate]. apply eqb_eq in e1. subst TA.
    destruct (mvp_upb s s') eqn:e2; [|discriminate]. cbn in hi. injection hi as <-.
    apply type_Up; [exact (IHt _ _ hA hw huA)|now apply/wf_sort_reflect|].
    exact (mvp_up_sound_ext Σ hup _ _ e2).
  - (* run 23: the arity lift, by [type_UpA] *)
    cbn in hu. move/andP: hu => [/andP [huT hs'] huf].
    destruct mvp_fasb; [|discriminate].
    destruct t1 as [| | | | |na sA sB A B| | | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_infer_cvp cv Γ t2) as [Tf|] eqn:hf; [|discriminate].
    destruct (mvp_infer_cvp cv Γ (tProd na sA sB A B)) as [[]|] eqn:hT; try discriminate.
    destruct (arity_concl B) as [sc|] eqn:hc; [|discriminate].
    destruct (Tf == _) eqn:e1; [|discriminate]. apply eqb_eq in e1. subst Tf.
    destruct (arity_relevant _) eqn:er; [|discriminate].
    destruct (mvp_upb sc s') eqn:e2; [|discriminate]. cbn in hi. injection hi as <-.
    have hws : wf_sort Σ s' by apply/wf_sort_reflect.
    pose proof (IHt1 _ _ hT hw huT) as hTT.
    refine (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ (IHt2 _ _ hf hw huf) hTT hc er hws (mvp_up_sound_ext Σ hup _ _ e2) _).
    refine (mvp_arity_up_typed Σ s' _ _ _ hTT _ hws). cbn. by rw hc.
Qed.

Lemma mvp_check_cvpi_sound cv (hcv : mvp_cv_sound Σ cv) Γ s t T : mvp_check_cvpi cv Γ s t T -> wf_local Σ Γ ->
  wf_universes Σ t -> Σ ;;; Γ |- T : tSort s -> Σ ;;; Γ |- t : T.
Proof.
  rw /mvp_check_cvpi. destruct (mvp_infer_cvp cv Γ t) as [T0|] eqn:ht; [|discriminate].
  intros hc hw hu tT. exact (mvp_cmp_cv_sound Σ cv hcv Γ s t T0 T hc hw (mvp_infer_cvp_sound cv hcv t Γ _ ht hw hu) tT).
Qed.

Lemma mvp_inst_check_cvpi_sound cv (hcv : mvp_cv_sound Σ cv) Γ ts Δ : mvp_inst_check_cvpi cv Γ ts Δ -> wf_local Σ Γ ->
  forallb (wf_universes Σ) ts -> forallb (fun d => wf_universes Σ d.(decl_type)) Δ ->
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|[na [b|] T s] Δ]; cbn; try easy.
  { intros. constructor. }
  destruct (mvp_infer_cvp cv Γ T) as [[]|] eqn:hT; try discriminate.
  move=> /andP [hc hr] hw /andP [hut huts] /andP [huT huΔ].
  lazymatch type of hT with _ = Some (tSort ?s') => set (s0 := s') in * end.
  have tT : Σ ;;; Γ |- T : tSort s0 := mvp_infer_cvp_sound cv hcv T Γ _ hT hw huT.
  have tt' : Σ ;;; Γ |- t : T := mvp_check_cvpi_sound cv hcv Γ s0 t T hc hw hut tT.
  constructor.
  - split; [exact tt'|]. exists s0. split; [exact tT|]. constructor. now split.
  - apply IH; [exact hr|exact hw|exact huts|].
    rw /subst_telescope. apply forallb_forall. intros d hd.
    apply In_nth_error in hd as [i hi]. rw nth_error_mapi in hi.
    destruct (nth_error Δ i) as [d'|] eqn:hd'; [|discriminate]. injection hi as <-.
    cbn [decl_type map_decl]. rw -/(wf_universes _ _) wf_universes_subst; [now constructor|].
    move/forallb_forall: huΔ. apply. exact (nth_error_In _ _ hd').
Qed.
End SoundP.
End ConvP.
