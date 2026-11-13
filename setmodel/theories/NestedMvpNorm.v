(* Distributed under the terms of the MIT license. *)
(** * Reduction certificates (item 3, option N-B, part (i), first stage)

    A field of a declared block may have to be read up to conversion: the
    recognisers of the gate see a normal form [F'] of the declared field [F].
    Nothing is proved about where a normal form comes from.  A certificate
    [mvp_nc] is a strategy; [mvp_nred c t] replays it on [t], by structural
    recursion on the certificate (no fuel), and gives the reduct or fails.
    The soundness theorem [mvp_nred_sound] gives, for a TYPED [t], the typed
    conversion [convSpec0] of [t] and its reduct at the type of [t]; the
    reduct is then typed at the same type ([mvp_nred_typed]).

    This stage has the steps
    - [nc_beta]: a head β step.  The lambda and the application node must
      carry the same domain sort, domain and codomain, and binders of equal
      RELEVANCE; the names of the two binders may differ (the elaborator
      takes the name of the node from the type of the function);
    - [nc_delta]: the unfolding of a constant that has a body;
    - [nc_iota]: a match on a constructor node of a relevant inductive;
    - [nc_scrut]: a certificate on the scrutinee of a match;
    - [nc_zeta]: the unfolding of a let-in;
    - [nc_seq]: sequence;
    - congruences: function and argument of an application, under a lift,
      body of a lambda, codomain of a product, one argument of an inductive
      type (the universe instance of the node is never changed).

    Every premise of the conversion rules that is not checked here is read
    off the typing derivation of the redex by inversion.  ι and ζ steps are
    not in this stage. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICSubslet PCUICSubstitution PCUICCtxInst PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC Require PCUICEquality PCUICAlphaAdmissible PCUICProofSubstitution.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICComputationalNormalSound.
Set Default Goal Selector "!".

Inductive mvp_nc : Type :=
| nc_id
| nc_beta
| nc_delta
| nc_iota
| nc_seq (c1 c2 : mvp_nc)
| nc_fun (c : mvp_nc)
| nc_arg (c : mvp_nc)
| nc_up (c : mvp_nc)
| nc_lam (c : mvp_nc)
| nc_cod (c : mvp_nc)
| nc_ind (n : nat) (c : mvp_nc)
| nc_scrut (c : mvp_nc)
| nc_zeta.

Section Red.
Context (lk : kername -> option global_decl).

Definition mvp_nbeta (t : term) : option term :=
  match t with
  | tApp na sA sB A B (tLambda na' sA' _ A' B' b) a =>
    if (binder_relevance na == binder_relevance na') && (sA == sA') && (A == A') && (B == B')
    then Some (b {0 := a}) else None
  | _ => None
  end.

Definition mvp_ndelta (t : term) : option term :=
  match t with
  | tConst k u =>
    match lk k with
    | Some (ConstantDecl cb) => option_map (subst_instance u) cb.(cst_body)
    | _ => None
    end
  | _ => None
  end.

(** One iota step: a match on a constructor node of a RELEVANT inductive, whose
    instance is the predicate's and whose declared type at the arguments is,
    syntactically, the inductive at the predicate's parameters and indices. *)
Definition mvp_niota (t : term) : option term :=
  match t with
  | tCase ci p (tConstruct i k u args) brs =>
    match lk ci.(ci_ind).(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ci.(ci_ind).(inductive_ind) with
      | Some idecl =>
        match nth_error idecl.(ind_ctors) k, nth_error brs k with
        | Some cdecl, Some br =>
          if (i == ci.(ci_ind)) && (idecl.(ind_relevance) == Relevant) && (u == p.(puinst))
             && (#|args| == ci.(ci_npar) + context_assumptions br.(bcontext))
             && (cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args
                 == tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
          then Some (iota_red ci.(ci_npar) p args br) else None
        | _, _ => None
        end
      | None => None
      end
    | _ => None
    end
  | _ => None
  end.

Fixpoint mvp_nred (c : mvp_nc) (t : term) {struct c} : option term :=
  match c with
  | nc_id => Some t
  | nc_beta => mvp_nbeta t
  | nc_delta => mvp_ndelta t
  | nc_iota => mvp_niota t
  | nc_seq c1 c2 => match mvp_nred c1 t with Some t1 => mvp_nred c2 t1 | None => None end
  | nc_fun c =>
    match t with
    | tApp na sA sB A B f a => option_map (fun f' => tApp na sA sB A B f' a) (mvp_nred c f)
    | _ => None
    end
  | nc_arg c =>
    match t with
    | tApp na sA sB A B f a => option_map (fun a' => tApp na sA sB A B f a') (mvp_nred c a)
    | _ => None
    end
  | nc_up c =>
    match t with
    | tUp s s' A => option_map (tUp s s') (mvp_nred c A)
    | _ => None
    end
  | nc_lam c =>
    match t with
    | tLambda na s s2 A B b => option_map (tLambda na s s2 A B) (mvp_nred c b)
    | _ => None
    end
  | nc_cod c =>
    match t with
    | tProd na s s2 A B => option_map (tProd na s s2 A) (mvp_nred c B)
    | _ => None
    end
  | nc_ind n c =>
    match t with
    | tInd i u args =>
      match nth_error args n with
      | Some a => option_map (fun a' => tInd i u (firstn n args ++ a' :: skipn (S n) args)) (mvp_nred c a)
      | None => None
      end
    | _ => None
    end
  | nc_scrut c =>
    match t with
    | tCase ci p c0 brs => option_map (fun c' => tCase ci p c' brs) (mvp_nred c c0)
    | _ => None
    end
  | nc_zeta =>
    match t with
    | tLetIn na sB b B t0 T => Some (t0 {0 := b})
    | _ => None
    end
  end.

(** The identity certificate does nothing, and a sequence composes. *)
Lemma mvp_nred_id t : mvp_nred nc_id t = Some t.
Proof. reflexivity. Qed.

Lemma mvp_nred_seq c1 c2 t t1 t2 :
  mvp_nred c1 t = Some t1 -> mvp_nred c2 t1 = Some t2 -> mvp_nred (nc_seq c1 c2) t = Some t2.
Proof. cbn. by move=> -> ->. Qed.

(** Run 16: soundness only needs the lookup to agree with the environment
    where it succeeds ([lk] may be the lookup of a prefix of the
    environment); [mvp_lk_weak] derives this from the agreement everywhere. *)
Lemma mvp_lk_weak (Σ0 : global_env) (hlk : forall k, lk k = lookup_env Σ0 k) :
  forall k d, lk k = Some d -> lookup_env Σ0 k = Some d.
Proof. intros k d e. by rewrite -hlk. Qed.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k d, lk k = Some d -> lookup_env Σ.1 k = Some d).

Lemma mvp_nc_refl {Γ t A} : Σ ;;; Γ |- t : A -> convSpec0 typing Σ Γ t t A.
Proof. exact (conv_Refl typing Σ Γ t A). Qed.

Lemma mvp_nc_trans {Γ t u v A} :
  convSpec0 typing Σ Γ t u A -> convSpec0 typing Σ Γ u v A -> convSpec0 typing Σ Γ t v A.
Proof.
  intros h1 h2. refine (conv_Trans typing Σ Γ t u v A _ h1 h2).
  exact (wf_local_closed_context (typing_wf_local (fst (conv_typing wfΣ Γ t u A h1)))).
Qed.

Lemma mvp_nbeta_sound Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_nbeta t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  destruct t as [| | | | | | | |na sA sB A B f a| | | | | | | | |]; cbn [mvp_nbeta]; try discriminate.
  destruct f as [| | | | | |na' sA' sB' A' B' b| | | | | | | | | | |]; try discriminate.
  intros ht.
  lazymatch goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:hc; [|discriminate] end.
  intros [= <-].
  move/andP: hc => [/andP [/andP [er esA] eA] eB].
  apply eqb_eq in er. apply eqb_eq in esA. apply eqb_eq in eA. apply eqb_eq in eB. subst sA' A' B'.
  destruct (PCUICAlphaAdmissible.inversion_tApp ht) as [hj [hB [hf ha]]].
  destruct (PCUICAlphaAdmissible.inversion_tLambda hf) as [_ [_ hb]].
  have hw := typing_wf_local hB.
  have hb' : Σ ;;; Γ ,, vass na sA A |- b : B.
  { refine (PCUICProofSubstitution.typing_alpha_context _ hw hb).
    apply All2_cons.
    - apply PCUICEquality.compare_vass. symmetry. exact er.
    - exact (PCUICEquality.alpha_eq_reflexive Γ). }
  refine (PCUICAlphaAdmissible.conv_retarget _ ht).
  exact (conv_beta typing Σ Γ na A b a B sA sB na' A B sA sB' hj hB hb' ha hf).
Qed.

Lemma mvp_ndelta_sound Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_ndelta t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  destruct t as [| | | | | | | | |kc u| | | | | | | |]; cbn [mvp_ndelta]; try discriminate.
  intros ht. destruct (lk kc) as [[cb|]|] eqn:hl; try discriminate.
  destruct (cst_body cb) as [b|] eqn:hb; [|discriminate]. cbn. intros [= <-].
  destruct (PCUICAlphaAdmissible.inversion_tConst ht) as [decl [hw [hd hc]]].
  have hd' : declared_constant Σ kc cb.
  { apply lookup_global_Some_if_In. have e := hlk kc _ hl. rewrite /lookup_env in e. exact e. }
  have e : decl = cb.
  { have h1 := declared_constant_to_gen (wfΣ := wfΣ) hd.
    have h2 := declared_constant_to_gen (wfΣ := wfΣ) hd'.
    rewrite /declared_constant_gen in h1, h2. rewrite h1 in h2. by injection h2. }
  subst decl.
  refine (PCUICAlphaAdmissible.conv_retarget _ ht).
  exact (conv_delta typing Σ Γ kc cb b hd' u (type_Const _ _ _ _ _ hw hd' hc) hb).
Qed.

Lemma mvp_niota_sound Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_niota t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  destruct t as [| | | | | | | | | | | |ci p c brs| | | | |]; cbn [mvp_niota]; try discriminate.
  destruct c as [| | | | | | | | | | |i k u args| | | | | |]; try discriminate.
  intros ht. destruct (lk _) as [[cb|mdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies mdecl) _) as [idecl|] eqn:hi; [|discriminate].
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|discriminate].
  destruct (nth_error brs k) as [br|] eqn:hbr; [|discriminate].
  destruct (_ && _) eqn:hc; [|discriminate]. intros [= <-].
  move: hc => /andP [/andP [/andP [/andP [ei er] eu] el] en].
  apply eqb_eq in ei, er, eu, el, en. subst i u.
  have hd : declared_inductive Σ ci.(ci_ind) mdecl idecl.
  { split; [|exact hi]. apply lookup_global_Some_if_In.
    have e := hlk ci.(ci_ind).(inductive_mind) _ hl. rewrite /lookup_env in e. exact e. }
  refine (PCUICComputationalNormalSound.ComputationalSoundness.iota_step_comparison_sound wfΣ hd er hbr el _ hk en ht).
  apply PCUICNormalSound.normal_instance_eqb_spec. reflexivity.
Qed.

(** One argument of a typed telescope instance is replaced by a convertible
    one; the other arguments are related by reflexivity. *)
Lemma mvp_nc_ctx_inst Γ args Δ :
  ctx_inst (typing Σ) Γ args Δ ->
  forall n a a', nth_error args n = Some a ->
  (forall T, Σ ;;; Γ |- a : T -> convSpec0 typing Σ Γ a a' T) ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ args
    (firstn n args ++ a' :: skipn (S n) args) Δ.
Proof.
  induction 1 as [|na s t i inst Δ hi hinst IH|na s b t inst Δ hinst IH]; intros n a a' hn ha.
  - by destruct n.
  - destruct n as [|n]; cbn in hn |- *.
    + injection hn as ->. constructor; [exact (ha _ hi)|].
      rewrite ?skipn_S ?skipn_0.
      clear -hinst. induction hinst; constructor; auto. exact (mvp_nc_refl t0).
    + constructor; [exact (mvp_nc_refl hi)|]. exact (IH n a a' hn ha).
  - constructor. exact (IH n a a' hn ha).
Qed.

Theorem mvp_nred_sound c : forall Γ t t' Ty,
  Σ ;;; Γ |- t : Ty -> mvp_nred c t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  induction c as [| | | |c1 IH1 c2 IH2|c IH|c IH|c IH|c IH|c IH|n c IH|c IH|]; intros Γ t t' Ty ht; cbn [mvp_nred].
  - intros [= <-]. exact (mvp_nc_refl ht).
  - exact (mvp_nbeta_sound Γ t t' Ty ht).
  - exact (mvp_ndelta_sound Γ t t' Ty ht).
  - exact (mvp_niota_sound Γ t t' Ty ht).
  - destruct (mvp_nred c1 t) as [t1|] eqn:h1; [|discriminate]. intros h2.
    have hc1 := IH1 _ _ _ _ ht h1.
    exact (mvp_nc_trans hc1 (IH2 _ _ _ _ (snd (conv_typing wfΣ Γ t t1 Ty hc1)) h2)).
  - destruct t as [| | | | | | | |na sA sB A B f a| | | | | | | | |]; try discriminate.
    destruct (mvp_nred c f) as [f'|] eqn:hf'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tApp ht) as [hj [hB [hf ha]]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_App typing Σ Γ na na f f' a a A A B B sA sA sB sB _ _ _ _ _ hj _ _ (IH _ _ _ _ hf hf') (mvp_nc_refl ha)).
    + reflexivity.
    + reflexivity.
    + exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
    + reflexivity.
    + exact (typing_wf_sort wfΣ hB).
    + exact (mvp_nc_refl (unlift_TypUniv hj)).
    + exact (mvp_nc_refl hB).
  - destruct t as [| | | | | | | |na sA sB A B f a| | | | | | | | |]; try discriminate.
    destruct (mvp_nred c a) as [a'|] eqn:ha'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tApp ht) as [hj [hB [hf ha]]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_App typing Σ Γ na na f f a a' A A B B sA sA sB sB _ _ _ _ _ hj _ _ (mvp_nc_refl hf) (IH _ _ _ _ ha ha')).
    + reflexivity.
    + reflexivity.
    + exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
    + reflexivity.
    + exact (typing_wf_sort wfΣ hB).
    + exact (mvp_nc_refl (unlift_TypUniv hj)).
    + exact (mvp_nc_refl hB).
  - destruct t as [| | | |s s' A| | | | | | | | | | | | |]; try discriminate.
    destruct (mvp_nred c A) as [A'|] eqn:hA'; [|discriminate]. cbn. intros [= <-].
    destruct (inversion_tUp ht) as [hA [hs' hle]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    pose proof (hs := typing_wf_sort wfΣ hA).
    refine (conv_Up typing Σ Γ A A' s s' s s' hs hs' hs hs' _ _ hle hle (IH _ _ _ _ hA hA')); reflexivity.
  - destruct t as [| | | | | |na s s2 A B b| | | | | | | | | | |]; try discriminate.
    destruct (mvp_nred c b) as [b'|] eqn:hb'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tLambda ht) as [hj [hB hb]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_Lambda typing Σ Γ na na A A B B s s s2 s2 b b' _ _ _ _ _ hj _ _ (IH _ _ _ _ hb hb')).
    + reflexivity.
    + reflexivity.
    + exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
    + reflexivity.
    + exact (typing_wf_sort wfΣ hB).
    + exact (mvp_nc_refl (unlift_TypUniv hj)).
    + exact (mvp_nc_refl hB).
  - destruct t as [| | | | |na s s2 A B| | | | | | | | | | | |]; try discriminate.
    destruct (mvp_nred c B) as [B'|] eqn:hB'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tProd ht) as [hj hB].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_Prod typing Σ Γ na na A A B B' s s s2 s2 _ _ _ _ _ hj _ (IH _ _ _ _ hB hB')).
    + reflexivity.
    + reflexivity.
    + exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
    + reflexivity.
    + exact (typing_wf_sort wfΣ hB).
    + exact (mvp_nc_refl (unlift_TypUniv hj)).
  - destruct t as [| | | | | | | | | |i u args| | | | | | |]; try discriminate.
    destruct (nth_error args n) as [a|] eqn:hn; [|discriminate].
    destruct (mvp_nred c a) as [a'|] eqn:ha'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tInd ht) as [mdecl [idecl [hw [hd [hc hinst]]]]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_Ind typing Σ Γ i u u args _ mdecl idecl hw hd hc hc _ _).
    + reflexivity.
    + exact (mvp_nc_ctx_inst Γ args _ hinst n a a' hn (fun T hT => IH _ _ _ _ hT ha')).
  - destruct t as [| | | | | | | | | | | |ci p c0 brs| | | | |]; try discriminate.
    destruct (mvp_nred c c0) as [c0'|] eqn:hc'; [|discriminate]. cbn. intros [= <-].
    exact (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound wfΣ ht
             (fun A hA => IH _ _ _ _ hA hc')).
  - destruct t as [| | | | | | |na sB b B t0 T| | | | | | | | | |]; try discriminate.
    intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tLetIn ht) as [sT [hj [hT ht0]]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    exact (conv_zeta typing Σ Γ na B t0 b T sB sT hj ht0 hT).
Qed.

(** The reduct is typed at the type of the redex. *)
Corollary mvp_nred_typed c Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_nred c t = Some t' -> Σ ;;; Γ |- t' : Ty.
Proof. intros ht h. exact (snd (conv_typing wfΣ Γ t t' Ty (mvp_nred_sound c Γ t t' Ty ht h))). Qed.

End Sound.
End Red.
