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
    - run 23/24, only under the switch [mvp_nirr]: [nc_iirr], [nc_upab], and
      [nc_upind mi] (FAS [conv_up_Ind] pushing an outer lift into a
      container, [NestedMvpUpInd]);
    - run 48: [nc_upinda keep mi], the same push for a container whose
      telescope has arity entries ([NestedMvpUpIndA], e.g. [sigT]), leaving
      an identity lift on the moved node when [keep];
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
From MetaRocq.PCUIC Require Import PCUICContextSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICComputationalNormalSound PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import NestedMvpUpInd NestedMvpUpIndA.
From Equations.Prop Require Import DepElim.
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
| nc_zeta
| nc_iirr
| nc_upab
| nc_upind (mi : list bool)
| nc_eta
| nc_upinda (keep : bool) (mi : list bool).

(** Run 24: the certificates of run 23, i.e. those without [nc_upind].  On
    them [mvp_nred] is the run 23 function (the new arm is never reached), so
    the run 23 gate is the current gate restricted to such tables. *)
Fixpoint mvp_nc_r23 (c : mvp_nc) : bool :=
  match c with
  | nc_seq c1 c2 => mvp_nc_r23 c1 && mvp_nc_r23 c2
  | nc_fun c | nc_arg c | nc_up c | nc_lam c | nc_cod c | nc_ind _ c | nc_scrut c => mvp_nc_r23 c
  | nc_upind _ => false
  | nc_eta => false
  | nc_upinda _ _ => false
  | _ => true
  end.

(** Run 23 (ruling 1b): the mode flag of the step [nc_iirr].  The global
    instance is OFF, so every replay defined without an explicit flag (every
    gate before run 23) reads [nc_iirr] as a failure and keeps its exact
    acceptance; only a table read at [mvp_nfl_on] sees the step. *)
Class mvp_nfl := { mvp_nirr : bool }.
#[global] Instance mvp_nfl_off : mvp_nfl | 100 := {| mvp_nirr := false |}.
Definition mvp_nfl_on : mvp_nfl := {| mvp_nirr := true |}.

(** The variance comparison of [conv_Construct_irr], decided syntactically:
    an [Irrelevant] position is free, any other one must be equal. *)
Fixpoint mvp_nvarb (v : list Variance.t) (u u' : Instance.t) {struct v} : bool :=
  match v, u, u' with
  | [], [], [] => true
  | Variance.Irrelevant :: v, _ :: u, _ :: u' => mvp_nvarb v u u'
  | _ :: v, a :: u, a' :: u' => (a == a') && mvp_nvarb v u u'
  | _, _, _ => false
  end.

(** A field type of the moved constructor node: the same as at the node's own
    instance and parameters, or that type under one lift [tUp s s' T] which is
    itself one of the predicate's parameters (so it is typed, and the field is
    raised by [type_Raise]). *)
Definition mvp_nraiseb (pps : list term) (to tn : term) : bool :=
  (to == tn) || match tn with tUp _ _ a => (a == to) && existsb (fun y => tn == y) pps | _ => false end.

(** The two instantiated field telescopes, walked with their accumulated
    substitutions (structural on the raw telescope). *)
Fixpoint mvp_ntele (pps ao an inst : list term) (Δo Δn : context) {struct Δo} : bool :=
  match Δo, Δn with
  | [], [] => match inst with [] => true | _ => false end
  | d :: Δo, d' :: Δn =>
    match decl_body d, decl_body d' with
    | None, None =>
      match inst with
      | i :: inst => mvp_nraiseb pps (subst ao 0 (decl_type d)) (subst an 0 (decl_type d'))
                     && mvp_ntele pps (i :: ao) (i :: an) inst Δo Δn
      | [] => false
      end
    | Some b, Some b' => mvp_ntele pps (subst ao 0 b :: ao) (subst an 0 b' :: an) inst Δo Δn
    | _, _ => false
    end
  | _, _ => false
  end.

Section Red.
Context (lk : kername -> option global_decl) {nfl : mvp_nfl}.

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

(** Run 23 (ruling 1b): [conv_Construct_irr] followed by ι.  A match on a
    constructor node whose instance is NOT the predicate's: the node is moved
    to the predicate's instance and parameters (FAS's [conv_Construct_irr];
    the block must have a variance and differ only at its [Irrelevant]
    positions), its fields kept; the moved node's declared type must be,
    syntactically, the inductive at the predicate's parameters and indices,
    each field type must be the old one or the old one under a lift that is
    one of the predicate's parameters; then ι. *)
Definition mvp_niirr (t : term) : option term :=
  match t with
  | tCase ci p (tConstruct i k u args) brs =>
    match lk ci.(ci_ind).(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ci.(ci_ind).(inductive_ind), mdecl.(ind_variance) with
      | Some idecl, Some v =>
        match nth_error idecl.(ind_ctors) k, nth_error brs k with
        | Some cdecl, Some br =>
          let np := mdecl.(ind_npars) in
          let args' := p.(pparams) ++ skipn np args in
          let Po := List.rev (subst_instance u mdecl.(ind_params)) in
          let Pn := List.rev (subst_instance p.(puinst) mdecl.(ind_params)) in
          if (i == ci.(ci_ind)) && (idecl.(ind_relevance) == Relevant) && mvp_nvarb v u p.(puinst)
             && (#|firstn np args| == np) && (#|p.(pparams)| == np)
             && (context_assumptions Po == np) && (context_assumptions Pn == np)
             && (#|args'| == ci.(ci_npar) + context_assumptions br.(bcontext))
             && (cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args'
                 == tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
          then
            match make_context_subst Po (firstn np args) [], make_context_subst Pn p.(pparams) [] with
            | Some so, Some sn =>
              if mvp_ntele p.(pparams) so sn (skipn np args)
                   (List.rev (subst_instance u cdecl.(cstr_args))) (List.rev (subst_instance p.(puinst) cdecl.(cstr_args)))
              then Some (iota_red ci.(ci_npar) p args' br) else None
            | _, _ => None
            end
          else None
        | _, _ => None
        end
      | _, _ => None
      end
    | _ => None
    end
  | _ => None
  end.

(** Run 23 (ruling 1c): FAS's [conv_upA_beta], an application of an arity
    lift [tUpA (tProd na' sA' sB' A' B') s' f] to [a] is the lift
    [up_at (B'{0:=a}) s'] of the application of [f].  Restriction
    (decidable): the application node's product annotation is,
    syntactically, [arity_up] of the lifted arity (the type [type_UpA]
    gives the lift), and [B'] has a sort conclusion. *)
Definition mvp_nupab (t : term) : option term :=
  match t with
  | tApp na sA sB A B (tUpA T s' f) a =>
    match T with
    | tProd na' sA' sB' A' B' =>
      if (tProd na sA sB A B == arity_up T s') && isSome (arity_concl B')
      then Some (up_at (B' {0 := a}) s' (tApp na' sA' sB' A' B' f a)) else None
    | _ => None
    end
  | _ => None
  end.

(** Run 44 (item 3): η-expansion.  The step is typeless, so it fires only on
    a node that carries its own type: an application node, whose type is its
    stored codomain at the argument, and an arity lift, whose type is the
    lifted arity.  When that type is syntactically a product, the node [t]
    becomes [fun x => t x] at that product's annotations (FAS [conv_η_fun];
    the fork HAS function η).  Together with [nc_upab] and [nc_beta] under
    the new binder this turns a stuck arity lift of a function,
    [tUpA (Π x : A. B) s' (fun x => b)], into [fun x => up_at B s' b]. *)
Definition mvp_nself (t : term) : option term :=
  match t with
  | tApp na sA sB A B f a => Some (B {0 := a})
  | tUpA T s' f => Some (arity_up T s')
  | _ => None
  end.

Definition mvp_neta (t : term) : option term :=
  match mvp_nself t with
  | Some (tProd na sA sB A B) =>
    Some (tLambda na sA sB A B (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)))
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
  | nc_iirr => if mvp_nirr then mvp_niirr t else None
  | nc_upab => if mvp_nirr then mvp_nupab t else None
  | nc_upind mi => if mvp_nirr then mvp_nupind lk mi t else None
  | nc_eta => if mvp_nirr then mvp_neta t else None
  | nc_upinda keep mi => if mvp_nirr then mvp_nupinda lk keep mi t else None
  end.

(** At the flag off, [nc_iirr] fails. *)
Lemma mvp_nred_iirr_off t : @mvp_nirr nfl = false -> mvp_nred nc_iirr t = None.
Proof. cbn. by move=> ->. Qed.

Lemma mvp_nred_upab_off t : @mvp_nirr nfl = false -> mvp_nred nc_upab t = None.
Proof. cbn. by move=> ->. Qed.

(** Run 24: the outer-lift push ([NestedMvpUpInd.mvp_nupind]) reads the same
    switch. *)
Lemma mvp_nred_upind_off mi t : @mvp_nirr nfl = false -> mvp_nred (nc_upind mi) t = None.
Proof. cbn. by move=> ->. Qed.

(** Run 44: the η step reads the same switch. *)
Lemma mvp_nred_eta_off t : @mvp_nirr nfl = false -> mvp_nred nc_eta t = None.
Proof. cbn. by move=> ->. Qed.

(** Run 48: the outer-lift push through a telescope with arity entries
    ([NestedMvpUpIndA.mvp_nupinda]) reads the same switch. *)
Lemma mvp_nred_upinda_off keep mi t : @mvp_nirr nfl = false -> mvp_nred (nc_upinda keep mi) t = None.
Proof. cbn. by move=> ->. Qed.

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
  destruct t as [| | | | | | | |na sA sB A B f a| | | | | | | | | |]; cbn [mvp_nbeta]; try discriminate.
  destruct f as [| | | | | |na' sA' sB' A' B' b| | | | | | | | | | | |]; try discriminate.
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
  destruct t as [| | | | | | | | |kc u| | | | | | | | |]; cbn [mvp_ndelta]; try discriminate.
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
  destruct t as [| | | | | | | | | | | |ci p c brs| | | | | |]; cbn [mvp_niota]; try discriminate.
  destruct c as [| | | | | | | | | | |i k u args| | | | | | |]; try discriminate.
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

(** Run 23 (ruling 1b): soundness of [nc_iirr]. *)
Lemma mvp_nvarb_sound v : forall u u', mvp_nvarb v u u' ->
  PCUICEquality.cmp_universe_instance_variance (eq_universe Σ) v u u'.
Proof.
  induction v as [|x v IH]; [intros [|a u] [|a' u']; cbn; try discriminate; intros _; constructor|].
  intros [|a u] [|a' u']; destruct x; cbn; try discriminate.
  - intros h. constructor; [exact I|exact (IH _ _ h)].
  - move/andP => [e h]. apply eqb_eq in e. subst a'. constructor; [cbn; reflexivity|exact (IH _ _ h)].
  - move/andP => [e h]. apply eqb_eq in e. subst a'. constructor; [cbn; reflexivity|exact (IH _ _ h)].
Qed.

Lemma mvp_tele_cons s k d Δ : subst_telescope s k (d :: Δ) = map_decl (subst s k) d :: subst_telescope s (S k) Δ.
Proof. exact (subst_telescope_app s k [d] Δ). Qed.

Lemma mvp_ci_ass Γ i inst na sd t Δ : ctx_inst (typing Σ) Γ (i :: inst) (vass na sd t :: Δ) ->
  (Σ ;;; Γ |- i : t) × ctx_inst (typing Σ) Γ inst (subst_telescope [i] 0 Δ).
Proof. intros h. depelim h. split; assumption. Qed.

Lemma mvp_ci_def Γ inst na sd b t Δ : ctx_inst (typing Σ) Γ inst (vdef na sd b t :: Δ) ->
  ctx_inst (typing Σ) Γ inst (subst_telescope [b] 0 Δ).
Proof. intros h. depelim h. assumption. Qed.

Lemma mvp_ci_mem Γ args Δ : ctx_inst (typing Σ) Γ args Δ ->
  forall x, existsb (fun y => x == y) args -> ∑ T, Σ ;;; Γ |- x : T.
Proof.
  induction 1 as [|na sd t i inst Δ hi h IH|na sd b t inst Δ h IH]; intros x hx; cbn in hx; try discriminate.
  - destruct (x == i) eqn:e.
    + apply eqb_eq in e. subst x. exact (t; hi).
    + exact (IH x hx).
  - exact (IH x hx).
Qed.

Lemma mvp_ci_app Γ a b Δ Δ' (c : ctx_inst (typing Σ) Γ a Δ) :
  ctx_inst (typing Σ) Γ b (subst_telescope (ctx_inst_sub c) 0 Δ') -> ctx_inst (typing Σ) Γ (a ++ b) (Δ ++ Δ').
Proof.
  induction c as [|na sd t i inst Δ hi h IH|na sd b0 t inst Δ h IH] in Δ' |- *; cbn.
  - by rewrite subst_telescope_empty.
  - intros hb. constructor; [exact hi|]. rewrite subst_telescope_app Nat.add_0_r. apply IH.
    rewrite subst_app_telescope (ctx_inst_subst_length h) subst_telescope_length Nat.add_0_r in hb. exact hb.
  - intros hb. constructor. rewrite subst_telescope_app Nat.add_0_r. apply IH.
    rewrite subst_app_telescope (ctx_inst_subst_length h) subst_telescope_length Nat.add_0_r in hb. exact hb.
Qed.

Lemma mvp_ntele_sound Γ pps (hp : forall x, existsb (fun y => x == y) pps -> ∑ T, Σ ;;; Γ |- x : T) :
  forall Δo Δn ao an inst, ctx_inst (typing Σ) Γ inst (subst_telescope ao 0 Δo) ->
  mvp_ntele pps ao an inst Δo Δn -> ctx_inst (typing Σ) Γ inst (subst_telescope an 0 Δn).
Proof.
  induction Δo as [|[na [b|] ty sd] Δo IH]; intros [|[na' [b'|] ty' sd'] Δn] ao an inst h hc; cbn in hc; try discriminate.
  - destruct inst; [constructor|discriminate].
  - rewrite mvp_tele_cons in h. cbn in h. apply mvp_ci_def in h.
    rewrite mvp_tele_cons. cbn. constructor.
    have e1 : subst_telescope (subst ao 0 b :: ao) 0 Δo = subst_telescope [subst ao 0 b] 0 (subst_telescope ao 1 Δo)
      := subst_app_telescope [_] ao 0 Δo.
    have e2 : subst_telescope (subst an 0 b' :: an) 0 Δn = subst_telescope [subst an 0 b'] 0 (subst_telescope an 1 Δn)
      := subst_app_telescope [_] an 0 Δn.
    rewrite -e2. refine (IH _ _ _ _ _ hc). by rewrite e1.
  - destruct inst as [|i inst]; [discriminate|]. move/andP: hc => [hr hc].
    rewrite mvp_tele_cons in h. cbn in h. apply mvp_ci_ass in h as [hi h].
    rewrite mvp_tele_cons. cbn. constructor.
    + move: hr. rewrite /mvp_nraiseb. destruct (_ == _) eqn:e; cbn.
      * apply eqb_eq in e. rewrite -e. by intros _.
      * destruct (subst an 0 ty') as [| | | |s s' A| | | | | | | | | | | | | |]; try discriminate.
        move/andP => [eA hm]. apply eqb_eq in eA. subst A.
        destruct (hp _ hm) as [T hT].
        destruct (inversion_tUp hT) as [hA [hs' hle]].
        exact (type_Raise _ _ _ _ _ _ hi hA hs' hle).
    + have e1 : subst_telescope (i :: ao) 0 Δo = subst_telescope [i] 0 (subst_telescope ao 1 Δo)
        := subst_app_telescope [_] ao 0 Δo.
      have e2 : subst_telescope (i :: an) 0 Δn = subst_telescope [i] 0 (subst_telescope an 1 Δn)
        := subst_app_telescope [_] an 0 Δn.
      rewrite -e2. refine (IH _ _ _ _ _ hc). by rewrite e1.
Qed.

Lemma mvp_niirr_sound Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_niirr t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  destruct t as [| | | | | | | | | | | |ci p c brs| | | | | |]; cbn [mvp_niirr]; try discriminate.
  destruct c as [| | | | | | | | | | |i k u args| | | | | | |]; try discriminate.
  intros ht. destruct (lk _) as [[cb|mdecl]|] eqn:hl; try discriminate.
  destruct (nth_error (ind_bodies mdecl) _) as [idecl|] eqn:hi; [|discriminate].
  destruct (ind_variance mdecl) as [v|] eqn:ev; [|discriminate].
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|discriminate].
  destruct (nth_error brs k) as [br|] eqn:hbr; [|discriminate].
  set np := ind_npars mdecl. set pars := firstn np args. set fields := skipn np args.
  set Po := List.rev (subst_instance u (ind_params mdecl)).
  set Pn := List.rev (subst_instance (puinst p) (ind_params mdecl)).
  destruct (_ && _) eqn:hc; [|discriminate].
  destruct (make_context_subst Po pars []) as [so|] eqn:ho; [|discriminate].
  destruct (make_context_subst Pn (pparams p) []) as [sn|] eqn:hn; [|discriminate].
  destruct (mvp_ntele _ _ _ _ _ _) eqn:htl; [|discriminate]. intros [= <-].
  move: hc => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [ei er] hv] hlp] hlpp] hco] hcn] hlen] hty].
  apply eqb_eq in ei, er, hlp, hlpp, hco, hcn, hlen, hty. subst i.
  have hd : declared_inductive Σ ci.(ci_ind) mdecl idecl.
  { split; [|exact hi]. apply lookup_global_Some_if_In.
    pose proof (hlk ci.(ci_ind).(inductive_mind) _ hl) as e. rewrite /lookup_env in e. exact e. }
  have hdc : declared_constructor Σ (ci.(ci_ind), k) mdecl idecl cdecl by split.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hd' [hp [hcT [hs hb]]]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd') (declared_inductive_to_gen (wfΣ := wfΣ) hd)) as [<- <-].
  destruct hs as [_ _ hcons _ _ _ _ hii _ _ _ _].
  destruct (PCUICAlphaAdmissible.inversion_tConstruct hcT) as [m2 [i2 [c2 [hw [hdc2 [hcu hio]]]]]].
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) (proj1 hdc2)) (declared_inductive_to_gen (wfΣ := wfΣ) hd)) as [<- <-].
  have ec : c2 = cdecl by (have := proj2 hdc2; rewrite hk; by intros [= ->]). subst c2.
  have eargs : args = pars ++ fields by rewrite firstn_skipn.
  (* the old fields at the old telescope *)
  have hio' := hio. rewrite /cstr_telescope /app_context rev_app_distr in hio'.
  rewrite {1}eargs in hio'.
  destruct (ctx_inst_app_split (Σ := Σ) (Δ := Po) (args := pars) ltac:(by rewrite hco) hio') as [so' [hso hfo]].
  rewrite ho in hso. injection hso as <-.
  (* the predicate's parameters at the new telescope *)
  move: hii. rewrite /ind_telescope PCUICUnivSubstitutionConv.subst_instance_app_ctx /app_context rev_app_distr.
  intros hii. destruct (ctx_inst_app_inv (Σ := Σ) hii) as [dom _].
  have ef : firstn (context_assumptions Pn) (pparams p ++ pindices p) = pparams p.
  { rewrite hcn -hlpp. exact (firstn_app_left _ _ _ eq_refl). }
  move: dom. rewrite ef. intros dom.
  have hsn : sn = ctx_inst_sub dom.
  { have := ctx_inst_sub_spec (Σ := Σ) dom. rewrite hn. by intros [= ->]. }
  subst sn.
  pose proof (mvp_ntele_sound Γ (pparams p) (mvp_ci_mem Γ _ _ dom) _ _ _ _ _ hfo htl) as hfn.
  have hnew : ctx_inst (typing Σ) Γ (pparams p ++ fields) (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl (puinst p))).
  { rewrite /cstr_telescope /app_context rev_app_distr. exact (mvp_ci_app Γ _ _ _ _ dom hfn). }
  pose proof (type_Construct _ _ _ _ _ _ _ _ _ hw hdc hcons hnew) as hnT. rewrite hty in hnT.
  have hoT : Σ ;;; Γ |- tConstruct ci.(ci_ind) k u (pars ++ fields) : tInd ci.(ci_ind) (puinst p) (pparams p ++ pindices p)
    by rewrite -eargs.
  have hio2 : ctx_inst (typing Σ) Γ (pars ++ fields) (List.rev (cstr_telescope ci.(ci_ind) mdecl cdecl u)) by rewrite -eargs.
  pose proof (conv_Construct_irr typing Σ Γ ci.(ci_ind) k u (puinst p) pars (pparams p) fields fields mdecl idecl cdecl v _
    hw hdc ev hcu hcons (mvp_nvarb_sound v u (puinst p) hv) hlp hlpp hoT hnT (conv_ctx_inst_refl (Σ := Σ) hio2)) as cc.
  rewrite -eargs in cc.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound wfΣ ht
    (fun A hA => PCUICNormalSound.conversion_retype wfΣ cc hA)) as c1.
  pose proof (snd (conv_typing wfΣ _ _ _ _ c1)) as ht2.
  refine (mvp_nc_trans c1 _).
  refine (PCUICComputationalNormalSound.ComputationalSoundness.iota_step_comparison_sound wfΣ hd er hbr hlen _ hk hty ht2).
  apply PCUICNormalSound.normal_instance_eqb_spec. reflexivity.
Qed.

(** Run 23 (ruling 1c): soundness of [nc_upab]. *)
Lemma mvp_arity_concl_subst σ T : forall k s, arity_concl T = Some s -> arity_concl (subst σ k T) = Some s.
Proof. induction T; intros kk s0 h; cbn in h |- *; try discriminate; [exact h|exact (IHT2 _ _ h)]. Qed.

Lemma mvp_arity_relevant_subst σ T : forall k, arity_relevant T -> arity_relevant (subst σ k T).
Proof. induction T; intros kk h; cbn in h |- *; try discriminate; [reflexivity|].
  move/andP: h => [h1 h2]. by rewrite h1 (IHT2 _ h2). Qed.

Lemma mvp_arity_up_sort_subst σ T s' : forall k s, arity_concl T = Some s ->
  arity_up_sort (subst σ k T) s' = arity_up_sort T s'.
Proof. induction T; intros kk s0 h; cbn in h |- *; try discriminate; [reflexivity|by rewrite (IHT2 _ _ h)]. Qed.

Lemma mvp_arity_up_subst σ T s' : forall k s, arity_concl T = Some s ->
  subst σ k (arity_up T s') = arity_up (subst σ k T) s'.
Proof. induction T; intros kk s0 h; cbn in h |- *; try discriminate; [reflexivity|].
  by rewrite (IHT2 _ _ h) (mvp_arity_up_sort_subst σ T2 s' _ _ h). Qed.

Lemma mvp_nupab_sound Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_nupab t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  destruct t as [| | | | | | | |na sA sB A B f a| | | | | | | | | |]; cbn [mvp_nupab]; try discriminate.
  destruct f as [| | | | | | | | | | | | | | | | |T s' f |]; try discriminate.
  destruct T as [| | | | |na' sA' sB' A' B'| | | | | | | | | | | | |]; try discriminate.
  destruct (_ && _) eqn:hc; [|discriminate]. intros ht [= <-].
  move/andP: hc => [he hcB]. apply eqb_eq in he. cbn in he. injection he as -> -> -> -> ->.
  destruct (arity_concl B') as [s|] eqn:hcs; [|discriminate].
  destruct (PCUICAlphaAdmissible.inversion_tApp ht) as [hj [hB [hf ha]]].
  pose proof (typing_tUpA_relevant hf) as hrel. cbn in hrel. move/andP: hrel => [_ hrel].
  destruct (PCUICAlphaAdmissible.inversion_tUpA hf) as [na0 [sA0 [sB0 [A0 [B0 [s0 [sT [sU [eT [hf0 [hT [hc0 [hws [hle hU]]]]]]]]]]]]]].
  injection eT as <- <- <- <- <-. rewrite hcs in hc0. injection hc0 as <-.
  destruct (PCUICAlphaAdmissible.inversion_tProd hT) as [hj' hB'].
  pose proof (type_App _ _ _ _ _ _ _ _ _ hj' hB' hf0 ha) as hx.
  pose proof (PCUICSubstitution.substitution0 hB ha) as hBa.
  have hred : Σ ;;; Γ |- up_at (B' {0 := a}) s' (tApp na' sA' sB' A' B' f a) : (arity_up B' s') {0 := a}.
  { destruct B' as [| | |s1| |n2 sA2 sB2 A2 B2| | | | | | | | | | | | |]; cbn in hcs; try discriminate.
    - injection hcs as ->. cbn. exact (type_Up _ _ _ _ _ hx hws hle).
    - rewrite /subst1 in hBa |- *. rewrite (mvp_arity_up_subst [a] (tProd n2 sA2 sB2 A2 B2) s' 0 s hcs) in hBa |- *.
      pose proof (PCUICSubstitution.substitution0 hB' ha) as hBa'.
      cbn [subst] in hx, hBa, hBa' |- *. cbn [up_at].
      refine (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hx hBa' (mvp_arity_concl_subst _ _ _ _ hcs) _ hws hle hBa).
      cbn [arity_relevant]. cbn in hrel. move/andP: hrel => [h1 h2]. by rewrite h1 (mvp_arity_relevant_subst _ _ _ h2). }
  pose proof (conv_upA_beta typing Σ Γ na' sA' (arity_up_sort B' s') A' (arity_up B' s') na' sA' sB' A' B' s s' f a
    hj hB ha hcs hf hred) as cc.
  exact (PCUICNormalSound.conversion_retype wfΣ cc ht).
Qed.

(** Run 44 (item 3): a node that carries its type has it, and that type is
    a type. *)
Lemma mvp_nself_typed Γ t P Ty :
  Σ ;;; Γ |- t : Ty -> mvp_nself t = Some P -> (Σ ;;; Γ |- t : P) × ∑ s, Σ ;;; Γ |- P : tSort s.
Proof.
  destruct t as [| | | | | | | |na sA sB A B f a| | | | | | | | |T s' f |]; cbn [mvp_nself]; try discriminate; intros ht [= <-].
  - destruct (PCUICAlphaAdmissible.inversion_tApp ht) as [hj [hB [hf ha]]].
    split; [exact (type_App _ _ _ _ _ _ _ _ _ hj hB hf ha)|].
    exists sB. exact (PCUICSubstitution.substitution0 hB ha).
  - pose proof (typing_tUpA_relevant ht) as hrel.
    destruct (PCUICAlphaAdmissible.inversion_tUpA ht) as [na0 [sA0 [sB0 [A0 [B0 [s0 [sT [sU [eT [hf0 [hT [hc0 [hws [hle hU]]]]]]]]]]]]]].
    subst T. split; [|exists sU; exact hU].
    exact (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hf0 hT hc0 hrel hws hle hU).
Qed.

(** η is a typed conversion at every type of the node
    ([PCUICNormalSound.normal_eta_expansion_conv_gen], i.e. [conv_η_fun] and
    the β step of the expansion applied to the bound variable). *)
Lemma mvp_neta_sound Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_neta t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  rewrite /mvp_neta. intros ht.
  destruct (mvp_nself t) as [P|] eqn:hs; [|discriminate].
  destruct P as [| | | | |na sA sB A B| | | | | | | | | | | | |]; try discriminate.
  intros [= <-].
  destruct (mvp_nself_typed Γ t _ Ty ht hs) as [hP [s hPs]].
  destruct (PCUICAlphaAdmissible.inversion_tProd hPs) as [hj hB].
  refine (PCUICAlphaAdmissible.conv_retarget _ ht).
  exact (PCUICNormalSound.normal_eta_expansion_conv_gen wfΣ Γ na sA sB A B t _ eq_refl hj hB hP).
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
  induction c as [| | | |c1 IH1 c2 IH2|c IH|c IH|c IH|c IH|c IH|n c IH|c IH| | | |mi| |keep mi]; intros Γ t t' Ty ht; cbn [mvp_nred].
  - intros [= <-]. exact (mvp_nc_refl ht).
  - exact (mvp_nbeta_sound Γ t t' Ty ht).
  - exact (mvp_ndelta_sound Γ t t' Ty ht).
  - exact (mvp_niota_sound Γ t t' Ty ht).
  - destruct (mvp_nred c1 t) as [t1|] eqn:h1; [|discriminate]. intros h2.
    have hc1 := IH1 _ _ _ _ ht h1.
    exact (mvp_nc_trans hc1 (IH2 _ _ _ _ (snd (conv_typing wfΣ Γ t t1 Ty hc1)) h2)).
  - destruct t as [| | | | | | | |na sA sB A B f a| | | | | | | | | |]; try discriminate.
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
  - destruct t as [| | | | | | | |na sA sB A B f a| | | | | | | | | |]; try discriminate.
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
  - destruct t as [| | | |s s' A| | | | | | | | | | | | | |]; try discriminate.
    destruct (mvp_nred c A) as [A'|] eqn:hA'; [|discriminate]. cbn. intros [= <-].
    destruct (inversion_tUp ht) as [hA [hs' hle]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    pose proof (hs := typing_wf_sort wfΣ hA).
    refine (conv_Up typing Σ Γ A A' s s' s s' hs hs' hs hs' _ _ hle hle (IH _ _ _ _ hA hA')); reflexivity.
  - destruct t as [| | | | | |na s s2 A B b| | | | | | | | | | | |]; try discriminate.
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
  - destruct t as [| | | | |na s s2 A B| | | | | | | | | | | | |]; try discriminate.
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
  - destruct t as [| | | | | | | | | |i u args| | | | | | | |]; try discriminate.
    destruct (nth_error args n) as [a|] eqn:hn; [|discriminate].
    destruct (mvp_nred c a) as [a'|] eqn:ha'; [|discriminate]. cbn. intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tInd ht) as [mdecl [idecl [hw [hd [hc hinst]]]]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    refine (conv_Ind typing Σ Γ i u u args _ mdecl idecl hw hd hc hc _ _).
    + reflexivity.
    + exact (mvp_nc_ctx_inst Γ args _ hinst n a a' hn (fun T hT => IH _ _ _ _ hT ha')).
  - destruct t as [| | | | | | | | | | | |ci p c0 brs| | | | | |]; try discriminate.
    destruct (mvp_nred c c0) as [c0'|] eqn:hc'; [|discriminate]. cbn. intros [= <-].
    exact (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound wfΣ ht
             (fun A hA => IH _ _ _ _ hA hc')).
  - destruct t as [| | | | | | |na sB b B t0 T| | | | | | | | | | |]; try discriminate.
    intros [= <-].
    destruct (PCUICAlphaAdmissible.inversion_tLetIn ht) as [sT [hj [hT ht0]]].
    refine (PCUICAlphaAdmissible.conv_retarget _ ht).
    exact (conv_zeta typing Σ Γ na B t0 b T sB sT hj ht0 hT).
  - destruct mvp_nirr; [|discriminate]. exact (mvp_niirr_sound Γ t t' Ty ht).
  - destruct mvp_nirr; [|discriminate]. exact (mvp_nupab_sound Γ t t' Ty ht).
  - destruct mvp_nirr; [|discriminate]. exact (mvp_nupind_sound lk Σ wfΣ hlk mi Γ t t' Ty ht).
  - destruct mvp_nirr; [|discriminate]. exact (mvp_neta_sound Γ t t' Ty ht).
  - destruct mvp_nirr; [|discriminate]. exact (mvp_nupinda_sound lk Σ wfΣ hlk keep mi Γ t t' Ty ht).
Qed.

(** The reduct is typed at the type of the redex. *)
Corollary mvp_nred_typed c Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_nred c t = Some t' -> Σ ;;; Γ |- t' : Ty.
Proof. intros ht h. exact (snd (conv_typing wfΣ Γ t t' Ty (mvp_nred_sound c Γ t t' Ty ht h))). Qed.

End Sound.
End Red.
