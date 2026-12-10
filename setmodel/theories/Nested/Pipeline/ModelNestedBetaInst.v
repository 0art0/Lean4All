(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.SetModel.Core.SetTheory.
Require MetaRocq.SetModel.Core.SetLogic MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.SetModel.Core.ModelSets.
Require MetaRocq.SetModel.Core.ModelInterp MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInferX.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpXOracle.
Require MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.ModelNestedTauCorr.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornSelf.

Module ModelNestedNokBeta.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelInterp.
Import MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInferX MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpXOracle.
Import MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.ModelNestedTauCorr MetaRocq.SetModel.Nested.Pipeline.ModelNestedBornSelf.

(** * Run 143 (T1): the β-alternative of the reduct check, at any head

    Keys 5 and 8 of convSpec0 (Probe143e/i): the failing fields are
    β-redexes [(fun xs => I ...) as] whose lambda body is a container (not
    target) inductive; the reduct [rdf] is exactly the β-reduct, but
    [mvp_beta_leaf] only fires on target heads.  The generic β fact
    [GR.interp_mvp_beta_leaf] holds at any [target], so [mvp_betahd]
    takes the head of the stripped body as target.  It is used as a last,
    lazy disjunct of [born_rdalt] ([ModelNestedBornDen.v]).
    No axiom, no admitted statement. *)

Definition mvp_betahd (xk : list term -> term -> term -> term -> bool) (D : list term) (t t' : term) : bool :=
  match mvp_lam_body #|mvp_args t| (mvp_head t) with
  | Some b => match mvp_strip_up b with
     | tInd ind _ _ =>
       if mvp_is_app t then
         if mvp_beta_okb (mvp_wfu 0) (xk D t) D t then Some t' == mvp_beta ind.(inductive_mind) t
         else false else false
     | _ => false end
  | None => false end.

Module ModelNestedNokBeta (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornSelf.ModelNestedBornSelf Z C.
Import L TauCorr.

Lemma mvp_betahd_app xk D t t' : mvp_betahd xk D t t' = true -> mvp_is_app t = true.
Proof.
  rw /mvp_betahd. destruct (mvp_lam_body _ _); [|discriminate].
  destruct (mvp_strip_up _); try discriminate. by destruct (mvp_is_app t).
Qed.

Lemma mvp_betahd_sound xk g v junk D γ t t' :
  (forall x A, xk D t x A = true -> interp g v γ x ∈ interp g v γ A) ->
  (forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g v junk B) ->
  mvp_betahd xk D t t' = true -> interp g v γ t ≡ interp g v γ t'.
Proof.
  intros hx mem. rw /mvp_betahd.
  destruct (mvp_lam_body _ _) as [b|]; [|discriminate].
  destruct (mvp_strip_up b); try discriminate.
  destruct (mvp_is_app t) eqn:ea; [|discriminate].
  destruct (mvp_beta_okb _ _ _ _) eqn:okb; [|discriminate].
  intros e; apply eqb_eq in e.
  refine (GR.interp_mvp_beta_leaf g v _ (mvp_wfu 0) (xk D t) (fun A hA => mvp_wfu_wfm 0 A hA)
    t t' D γ _ hx (eq_sym e) okb _).
  - destruct t; try discriminate. reflexivity.
  - intros i B hn hB. refine (transpS (fun X => γ i ∈ X) _ (mem i B hn hB)).
    apply (interp_closed g v 0 B _ _ _ (mvp_wfu_wfm 0 B hB)). intros n0 h0. lia.
Qed.

End ModelNestedNokBeta.
End ModelNestedNokBeta.

(* ---- run 212: host file ModelNestedBetaInst.v ---- *)
(** * Run 144 (T1): β-arguments up to universe instance

    A β-redex [(fun (x : A') => ..) x] whose argument annotation [A] and
    λ-domain [A'] differ (keys 6/8 of convSpec0: [A] and [A'] are the same
    container inductive [def] at instances [[222;222]] and
    [[644;2081 ⊔ 0]], with the arguments under different [tUp]s) is still
    reduced soundly as soon as the argument belongs to the denotation of
    the λ-domain.  [beta_argc] keeps the gate check [mvp_beta_argb] as a
    first, lazy disjunct and otherwise asks the membership oracle for
    [x : A'] directly; [mvp_betahdc] is [mvp_betahd] with that per-argument
    check (it accepts everything [mvp_betahd] accepts).

    The instance comparison itself ([born_icmp]) and its soundness
    ([born_icmp_mem], "the denotation of an inductive whose constructor
    telescopes are universe-closed depends on its instance only through
    the parameter sorts, i.e. through size bounds") are below.
    No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import ModelSets ModelInterp ModelSound ModelGlobal ModelInductive ModelTelescope ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import NestedMvpInfer ModelNestedNewInd.
From MetaRocq.SetModel Require Import NestedMvpIContainer NestedMvpCompile NestedMvpInferX NestedMvpTarget NestedMvpXOracle.
From MetaRocq.SetModel Require ModelNestedTauSource.
Import MetaRocq.SetModel.Nested.ModelNestedTauSource.NestedMvpXOracleP.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization ModelNestedTauCorr ModelNestedBornSelf.
Import ModelNestedBetaInst.ModelNestedNokBeta.

Definition beta_argc (aok : term -> bool) (xok : term -> term -> bool) (doms : list term)
  (a : (sort × term) × term) (sB' : sort) (A' : term) : bool :=
  if mvp_beta_argb aok xok doms a.1.1 sB' a.1.2 A' a.2 then true
  else if Sort.is_propositional a.1.1 then false
  else if Sort.is_propositional sB' then false
  else if aok A' then xok a.2 A' else false.

Definition mvp_betahdc (xk : list term -> term -> term -> term -> bool) (D : list term) (t t' : term) : bool :=
  match mvp_lam_body #|mvp_args t| (mvp_head t) with
  | Some b => match mvp_strip_up b with
     | tInd ind _ _ =>
       if mvp_is_app t then
         if beta_argsg (beta_argc (mvp_wfu 0) (xk D t) D) (mvp_head t) (mvp_args t)
         then Some t' == mvp_beta ind.(inductive_mind) t
         else false else false
     | _ => false end
  | None => false end.

(** Run 144 (T2, key 9): a two-level beta head.  The body of the outer
    lambda telescope is not yet the block: one generic beta step (the
    arguments checked by [beta_argc]) exposes an inner redex, which
    [mvp_betahdc] then reduces to the block. *)
Definition mvp_betahd2c (xk : list term -> term -> term -> term -> bool) (D : list term) (t t' : term) : bool :=
  if mvp_is_app t then
    match mvp_lam_body #|mvp_args t| (mvp_head t) with
    | Some b =>
      if beta_argsg (beta_argc (mvp_wfu 0) (xk D t) D) (mvp_head t) (mvp_args t)
      then mvp_betahdc xk D (mvp_strip_up (subst (mvp_args_subst (mvp_args t)) 0 b)) t'
      else false
    | None => false end
  else false.

(** Run 160 (C2a, ctx_inst key 17 of [PCUICTyping.typing]): an arity
    lift [tUpA] at the head of a spine is dropped (its interpretation is
    the one of the lifted function), then [mvp_betahdc] reduces the
    exposed λ-telescope to the block. *)
Fixpoint mvp_dropupa (t : term) : term :=
  match t with
  | tApp na sA sB A B f a => tApp na sA sB A B (mvp_dropupa f) a
  | tUpA _ _ f => f
  | _ => t
  end.

Definition mvp_betahduc (xk : list term -> term -> term -> term -> bool) (D : list term) (t t' : term) : bool :=
  if mvp_is_app t then mvp_betahdc xk D (mvp_dropupa t) t' else false.

(** ** The instance comparison (T1)

    [born_icmp ue rest B A]: [B] and [A] are, up to outer lifts, the same
    inductive [I] of [rest] with the same (lift-stripped) arguments at two
    universe-closed instances [u] and [u'], such that
    - [u'] is a valid instance of [I] (its universes are declared, [ue], and
      the declaration has no constraints, [mvp_poly_inst]);
    - every parameter is an assumption whose type is universe-closed or a
      sort [s] with [s@u <= s@u'] ([mvp_upb]);
    - the body of [I] is informative (it has a constructor) and its
      constructor telescopes and indices are universe-closed.
    Then the denotation of [B] is included in the denotation of [A]
    ([born_icmp_mem]): the inductive reads its instance only through the
    parameter sorts. *)
Definition born_ptyb {orc : mvp_orc} (u u' : Instance.t) (d : context_decl) : bool :=
  match d.(decl_body) with
  | Some _ => false
  | None => if closedu 0 d.(decl_type) then true else
      match d.(decl_type) with
      | tSort s => mvp_upb (subst_instance u s) (subst_instance u' s)
      | _ => false
      end
  end.

Definition born_ulvb (ue : option LevelSet.t) (u : Instance.t) : bool :=
  match ue with Some L => forallb (mvp_univ_okb L) u | None => false end.

(** Run 144: a parameter is also accepted when its type is a sort and the
    argument of the λ-domain is typed at that sort at the new instance
    (by the membership oracle [xok]); [born_ptyb] alone would need the
    level inequalities between the two instances, which the global
    constraints need not entail. *)
Definition born_ptyab {orc : mvp_orc} (xok : term -> term -> bool) (u u' : Instance.t) (d : context_decl) (a : term) : bool :=
  if born_ptyb u u' d then true else
  match d.(decl_body) with
  | Some _ => false
  | None => match d.(decl_type) with
    | tSort s => xok a (tSort (subst_instance u' s))
    | _ => false
    end
  end.

Fixpoint born_ptysb {orc : mvp_orc} (xok : term -> term -> bool) (u u' : Instance.t) (T : context) (args : list term) : bool :=
  match T, args with
  | [], _ => true
  | d :: T, a :: args => if born_ptyab xok u u' d a then born_ptysb xok u u' T args else false
  | _ :: _, [] => false
  end.

(** Run 173: [born_ideclw cc] takes the check [cc] of the constructors as
    a parameter ([born_ideclb] is the closed-constructor instance). *)
Definition born_ideclw {orc : mvp_orc} (cc : list constructor_body -> bool) (xok : term -> term -> bool) (ue : option LevelSet.t) (u u' : Instance.t)
  (m : mutual_inductive_body) (b : one_inductive_body) (args' : list term) : bool :=
  if mvp_poly_inst m.(ind_universes) u' then
  if #|m.(ind_params)| =? m.(ind_npars) then
  if born_ptysb xok u u' (List.rev m.(ind_params)) (firstn m.(ind_npars) args') then
  match b.(ind_ctors) with
  | [] => false
  | _ :: _ => cc b.(ind_ctors)
  end else false else false else false.

Definition born_ideclb {orc : mvp_orc} (xok : term -> term -> bool) (ue : option LevelSet.t) (u u' : Instance.t)
  (m : mutual_inductive_body) (b : one_inductive_body) (args' : list term) : bool :=
  born_ideclw (forallb closedu_ctorb) xok ue u u' m b args'.

(** Run 173: the instance change of a variant inductive: at every position
    that is not irrelevant, the two universes have the same value (both
    inequalities from the universe oracle). *)
Fixpoint born_irrb {orc : mvp_orc} (vr : list Variance.t) (u u' : Instance.t) : bool :=
  match vr, u, u' with
  | [], [], [] => true
  | x :: vr, a :: u, b :: u' =>
    match x with
    | Variance.Irrelevant => born_irrb vr u u'
    | _ => mvp_upb (sType a) (sType b) && mvp_upb (sType b) (sType a) && born_irrb vr u u'
    end
  | _, _, _ => false
  end.

Definition born_varb {orc : mvp_orc} (ue : option LevelSet.t) (m : mutual_inductive_body) (u u' : Instance.t) : bool :=
  match m.(ind_variance) with Some vr => born_irrb vr u u' | None => false end &&
  mvp_poly_inst m.(ind_universes) u && born_ulvb ue u.

(** The constructor check of [born_icmpw vsel]: closed constructors, or
    (when [vsel]) a variant inductive ([born_varb]). *)
Definition born_ctorc {orc : mvp_orc} (vsel : bool) (ue : option LevelSet.t) (m : mutual_inductive_body) (u u' : Instance.t)
  (cs : list constructor_body) : bool :=
  forallb closedu_ctorb cs || vsel && born_varb ue m u u'.

Lemma born_ctorc_false {orc : mvp_orc} ue m u u' cs : born_ctorc false ue m u u' cs -> forallb closedu_ctorb cs.
Proof. rw /born_ctorc orb_false_r. exact id. Qed.

(** Run 173: [born_icmpw aeq] compares the (lift-stripped) arguments with
    [aeq] instead of syntactic equality ([born_icmp] is the instance at
    [==]); [born_icmpw_mem] needs [aeq] to preserve their denotations. *)
Definition born_icmpw {orc : mvp_orc} (vsel : bool) (aeq : list term -> list term -> bool) (xok : term -> term -> bool) (ue : option LevelSet.t) (rest : global_declarations) (B A : term) : bool :=
  match mvp_strip_up B, mvp_strip_up A with
  | tInd Ii u args, tInd J u' args' =>
    if Ii == J then
    if aeq (map mvp_strip_up args) (map mvp_strip_up args') then
    if closedu_instance 0 u then if closedu_instance 0 u' then if born_ulvb ue u' then
    match lookup_global rest Ii.(inductive_mind) with
    | Some (InductiveDecl m) =>
      match nth_error m.(ind_bodies) Ii.(inductive_ind) with
      | Some b => born_ideclw (born_ctorc vsel ue m u u') xok ue u u' m b args'
      | None => false
      end
    | _ => false
    end else false else false else false else false else false
  | _, _ => false
  end.

Definition born_icmp {orc : mvp_orc} (xok : term -> term -> bool) (ue : option LevelSet.t) (rest : global_declarations) (B A : term) : bool :=
  born_icmpw false (fun l l' => l == l') xok ue rest B A.

(** The membership oracle of the β-arguments, extended by the instance
    comparison of a bound argument's domain with the λ-domain, and (run
    163) by the open-argument oracle whose conversion also lowers a
    lifted inferred type ([mvp_xo_cvu]). *)
Definition born_xokc_r188 {orc : mvp_orc} {hxf : mvp_hxf} (ue : option LevelSet.t) (rest : global_declarations)
  (D : list term) (Y x A : term) : bool :=
  if mvp_beta_xokw ue rest D Y x A then true else
  if mvp_is_app Y then
    if match x with
    | tRel i => match nth_error D i with
      | Some B => if mvp_wfu 0 B then born_icmp (mvp_beta_xokw ue rest D Y) ue rest B A else false
      | None => false end
    | _ => false end
    then true else mvp_xoko_c rest (mvp_xo_cvu rest) ue D x A
  else false.

(** Run 189 (T1): the run 188 oracle ([born_xokc_r188], frozen), tried
    first, then the open-argument oracle after the strengthening of the
    domain list ([mvp_xoko_s]: the unusable entries the argument does not
    mention are removed before the drop). *)
Definition born_xokc_r189 {orc : mvp_orc} {hxf : mvp_hxf} (ue : option LevelSet.t) (rest : global_declarations)
  (D : list term) (Y x A : term) : bool :=
  if born_xokc_r188 ue rest D Y x A then true else
  if mvp_is_app Y then mvp_xoko_s rest (mvp_xo_cvu rest) ue D x A else false.

(** Run 190 (T1): the run 189 oracle ([born_xokc_r189], frozen), tried
    first, then the strengthened open-argument oracle with the projection
    case ([mvp_xoko_sp], ModelNestedTauSource.v). *)
Definition born_xokc_r203 {orc : mvp_orc} {hxf : mvp_hxf} (ue : option LevelSet.t) (rest : global_declarations)
  (D : list term) (Y x A : term) : bool :=
  if born_xokc_r189 ue rest D Y x A then true else
  if mvp_is_app Y then mvp_xoko_sp rest (mvp_xo_cvu rest) ue D x A else false.

(** Run 204 (C2b, ctor 16 of the convSpec0 copies): the run 190 oracle
    ([born_xokc_r203], frozen), tried first, then the open-argument
    oracle at the level test admitting [Prop] under the switch [mvp_px]
    ([mvp_xoko_cl], sound by [mvp_px_sound]). *)
Definition born_xokc {orc : mvp_orc} {hxf : mvp_hxf} (ue : option LevelSet.t) (rest : global_declarations)
  (D : list term) (Y x A : term) : bool :=
  if born_xokc_r203 ue rest D Y x A then true else
  if mvp_is_app Y then mvp_xoko_cl rest (@mvp_px hxf) (mvp_xo_cvu rest) ue D x A else false.

(** The selector used by the born certificate: [false] is the gate
    oracle, [true] its extension by [born_icmp]. *)
Definition born_xos {orc : mvp_orc} {hxf : mvp_hxf} (c : bool) (ue : option LevelSet.t) (rest : global_declarations) :
  list term -> term -> term -> term -> bool :=
  if c then born_xokc ue rest else mvp_beta_xokw ue rest.

Module ModelNestedBetaInst (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedNokBeta.ModelNestedNokBeta Z C.
Import L TauCorr.

Lemma mvp_betahdc_app xk D t t' : mvp_betahdc xk D t t' = true -> mvp_is_app t = true.
Proof.
  rw /mvp_betahdc. destruct (mvp_lam_body _ _); [|discriminate].
  destruct (mvp_strip_up _); try discriminate. by destruct (mvp_is_app t).
Qed.

Lemma mvp_betahdc_sound xk g v junk D γ t t' :
  (forall x A, xk D t x A = true -> interp g v γ x ∈ interp g v γ A) ->
  (forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g v junk B) ->
  mvp_betahdc xk D t t' = true -> interp g v γ t ≡ interp g v γ t'.
Proof.
  intros hx mem. rw /mvp_betahdc.
  destruct (mvp_lam_body _ _) as [b|]; [|discriminate].
  destruct (mvp_strip_up b); try discriminate.
  destruct (mvp_is_app t) eqn:ea; [|discriminate].
  destruct (beta_argsg _ _ _) eqn:okb; [|discriminate].
  intros e; apply eqb_eq in e.
  have haok : forall A, mvp_wfu 0 A = true -> wfm (fun _ => true) 0 A := fun A hA => mvp_wfu_wfm 0 A hA.
  refine (GR.interp_mvp_beta_leafg g v _ t t' γ (beta_argc (mvp_wfu 0) (xk D t) D) _ _ _ _ (eq_sym e) okb).
  - intros a sB' A'. rw /beta_argc. destruct (mvp_beta_argb _ _ _ _ _ _ _ _) eqn:h0.
    + intros _. exact (GR.beta_argb_ak_n _ _ D a sB' A' h0).
    + by destruct (Sort.is_propositional a.1.1).
  - intros a sB' A'. rw /beta_argc. destruct (mvp_beta_argb _ _ _ _ _ _ _ _) eqn:h0.
    + intros _. exact (GR.beta_argb_ak_p _ _ D a sB' A' h0).
    + destruct (Sort.is_propositional a.1.1); [discriminate|]. by destruct (Sort.is_propositional sB').
  - intros a sB' A'. rw /beta_argc. destruct (mvp_beta_argb _ _ _ _ _ _ _ _) eqn:h0.
    + intros _. exact (GR.beta_argb_ak_m g v _ _ haok D γ hx
        (fun i B hn hB => transpS (fun X => γ i ∈ X) (interp_closed g v 0 B _ _ _ (mvp_wfu_wfm 0 B hB) (fun n0 h0 => match Nat.nlt_0_r n0 h0 with end)) (mem i B hn hB)) a sB' A' h0).
    + destruct (Sort.is_propositional a.1.1); [discriminate|].
      destruct (Sort.is_propositional sB'); [discriminate|].
      destruct (mvp_wfu 0 A') eqn:hA; [|discriminate]. intros hxa E.
      exact (GR.interp_closed0_mem g v _ γ E _ (haok _ hA) (hx _ _ hxa)).
  - destruct t; try discriminate. reflexivity.
Qed.

(** The three facts on [beta_argc] used by the generic beta lemmas. *)
Lemma beta_argc_n (xk : list term -> term -> term -> term -> bool) D t a sB' A' : beta_argc (mvp_wfu 0) (xk D t) D a sB' A' = true -> Sort.is_propositional a.1.1 = false.
Proof.
  rw /beta_argc. destruct (mvp_beta_argb _ _ _ _ _ _ _ _) eqn:h0.
  - intros _. exact (GR.beta_argb_ak_n _ _ D a sB' A' h0).
  - by destruct (Sort.is_propositional a.1.1).
Qed.

Lemma beta_argc_p (xk : list term -> term -> term -> term -> bool) D t a sB' A' : beta_argc (mvp_wfu 0) (xk D t) D a sB' A' = true -> Sort.is_propositional sB' = false.
Proof.
  rw /beta_argc. destruct (mvp_beta_argb _ _ _ _ _ _ _ _) eqn:h0.
  - intros _. exact (GR.beta_argb_ak_p _ _ D a sB' A' h0).
  - destruct (Sort.is_propositional a.1.1); [discriminate|]. by destruct (Sort.is_propositional sB').
Qed.

Lemma beta_argc_m (xk : list term -> term -> term -> term -> bool) g v junk D γ t :
  (forall x A, xk D t x A = true -> interp g v γ x ∈ interp g v γ A) ->
  (forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g v junk B) ->
  forall a sB' A', beta_argc (mvp_wfu 0) (xk D t) D a sB' A' = true -> forall E, interp g v γ a.2 ∈ interp g v E A'.
Proof.
  intros hx mem a sB' A'.
  have haok : forall A, mvp_wfu 0 A = true -> wfm (fun _ => true) 0 A := fun A hA => mvp_wfu_wfm 0 A hA.
  rw /beta_argc. destruct (mvp_beta_argb _ _ _ _ _ _ _ _) eqn:h0.
  - intros _. exact (GR.beta_argb_ak_m g v _ _ haok D γ hx
      (fun i B hn hB => transpS (fun X => γ i ∈ X) (interp_closed g v 0 B _ _ _ (mvp_wfu_wfm 0 B hB) (fun n0 h0 => match Nat.nlt_0_r n0 h0 with end)) (mem i B hn hB)) a sB' A' h0).
  - destruct (Sort.is_propositional a.1.1); [discriminate|].
    destruct (Sort.is_propositional sB'); [discriminate|].
    destruct (mvp_wfu 0 A') eqn:hA; [|discriminate]. intros hxa E.
    exact (GR.interp_closed0_mem g v _ γ E _ (haok _ hA) (hx _ _ hxa)).
Qed.

(** One generic beta step on a spine whose arguments pass [ak]. *)
Lemma interp_beta_bodyh g v γ (ak : (sort × term) × term -> sort -> term -> bool)
  (hn : forall a sB' A', ak a sB' A' = true -> Sort.is_propositional a.1.1 = false)
  (hp : forall a sB' A', ak a sB' A' = true -> Sort.is_propositional sB' = false)
  (hm : forall a sB' A', ak a sB' A' = true -> forall E, interp g v γ a.2 ∈ interp g v E A') t h b :
  interp g v γ (mvp_head t) ≡ interp g v γ h ->
  mvp_lam_body #|mvp_args t| h = Some b ->
  beta_argsg ak h (mvp_args t) = true ->
  interp g v γ t ≡ interp g v γ (subst (mvp_args_subst (mvp_args t)) 0 b).
Proof.
  intros hh hl hok.
  refine (trans (GR.interp_app_spine g v t γ (GR.beta_argsg_nonprop ak hn _ _ hok)) _).
  refine (trans (fequal (fold_left (GR.beta_app g v γ) (mvp_args t)) hh) _).
  refine (trans (GR.beta_fold_appg g v γ _ hp hm _ _ γ _ hl hok) _).
  apply sym. refine (trans (interp_subst g v _ 0 _ γ) _).
  apply interp_ext. intros i. apply sym. refine (trans (GR.beta_push_env g v γ _ γ i) _).
  unfold subst_env, mvp_args_subst. cbn [Nat.ltb Nat.leb]. rw Nat.sub_0_r.
  rw List.length_rev length_map. reflexivity.
Qed.

Lemma interp_beta_body g v γ (ak : (sort × term) × term -> sort -> term -> bool)
  (hn : forall a sB' A', ak a sB' A' = true -> Sort.is_propositional a.1.1 = false)
  (hp : forall a sB' A', ak a sB' A' = true -> Sort.is_propositional sB' = false)
  (hm : forall a sB' A', ak a sB' A' = true -> forall E, interp g v γ a.2 ∈ interp g v E A') t b :
  mvp_lam_body #|mvp_args t| (mvp_head t) = Some b ->
  beta_argsg ak (mvp_head t) (mvp_args t) = true ->
  interp g v γ t ≡ interp g v γ (subst (mvp_args_subst (mvp_args t)) 0 b).
Proof. exact (interp_beta_bodyh g v γ ak hn hp hm t (mvp_head t) b (eqS_refl _)). Qed.

Lemma mvp_betahd2c_sound xk g v junk D γ t t' :
  (forall X x A, xk D X x A = true -> interp g v γ x ∈ interp g v γ A) ->
  (forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g v junk B) ->
  mvp_betahd2c xk D t t' = true -> interp g v γ t ≡ interp g v γ t'.
Proof.
  intros hx mem. rw /mvp_betahd2c.
  destruct (mvp_is_app t); [|discriminate].
  destruct (mvp_lam_body _ _) as [b|] eqn:hl; [|discriminate].
  destruct (beta_argsg _ _ _) eqn:okb; [|discriminate].
  intros h2.
  refine (trans (interp_beta_body g v γ _ (beta_argc_n xk D t) (beta_argc_p xk D t)
    (beta_argc_m xk g v junk D γ t (hx t) mem) t b hl okb) _).
  rw -(GR.interp_strip_up g v γ (subst _ 0 b)).
  exact (mvp_betahdc_sound xk g v junk D γ _ t' (hx _) mem h2).
Qed.

Lemma interp_dropupa g v γ t : interp g v γ (mvp_dropupa t) = interp g v γ t.
Proof. induction t; cbn [mvp_dropupa interp]; try reflexivity. by rw IHt3. Qed.

Lemma mvp_betahduc_sound xk g v junk D γ t t' :
  (forall X x A, xk D X x A = true -> interp g v γ x ∈ interp g v γ A) ->
  (forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true -> γ i ∈ interp g v junk B) ->
  mvp_betahduc xk D t t' = true -> interp g v γ t ≡ interp g v γ t'.
Proof.
  intros hx mem. rw /mvp_betahduc. destruct (mvp_is_app t); [|discriminate].
  intros h. rw -(interp_dropupa g v γ t).
  exact (mvp_betahdc_sound xk g v junk D γ _ t' (hx _) mem h).
Qed.

Lemma beta_argsg_c aok xok doms args : forall l,
  beta_argsg (GR.beta_argb_ak aok xok doms) l args = true -> beta_argsg (beta_argc aok xok doms) l args = true.
Proof.
  induction args as [|a args IH]; intros l; [reflexivity|].
  cbn [beta_argsg]. destruct l; try discriminate. move/andP=> [h2 h3].
  rw /beta_argc. unfold GR.beta_argb_ak in h2. rw h2 (IH _ h3). reflexivity.
Qed.

(** [mvp_betahdc] accepts whatever [mvp_betahd] accepts. *)
Lemma mvp_betahd_c xk D t t' : mvp_betahd xk D t t' = true -> mvp_betahdc xk D t t' = true.
Proof.
  rw /mvp_betahd /mvp_betahdc. destruct (mvp_lam_body _ _) as [b|] eqn:hl; [|discriminate].
  destruct (mvp_strip_up b) eqn:hsb; try discriminate.
  destruct (mvp_is_app t) eqn:ea; [|discriminate].
  have -> : mvp_beta_okb (mvp_wfu 0) (xk D t) D t = mvp_beta_leaf_okb (mvp_wfu 0) (xk D t) D t.
  { destruct t; try discriminate. reflexivity. }
  rw (mvp_beta_leaf_okb_inv _ _ _ _ _ _ _ _ hl hsb) GR.beta_argsg_argsb.
  destruct (beta_argsg (GR.beta_argb_ak _ _ _) _ _) eqn:h1; [|discriminate].
  by rw (beta_argsg_c _ _ _ _ _ h1).
Qed.

(** ** Soundness of the instance comparison *)

Definition nobodyb (d : context_decl) : bool := match d.(decl_body) with None => true | Some _ => false end.

Lemma tenv_nobody g1 v1 g2 v2 T : forall T' γ bs, #|T| = #|T'| -> forallb nobodyb T -> forallb nobodyb T' ->
  tenv g1 v1 T γ bs = tenv g2 v2 T' γ bs.
Proof.
  induction T as [|d T IH]; intros [|d' T'] γ bs; cbn [length]; try discriminate; [reflexivity|].
  intros [= hl]. cbn [forallb]. move/andP=> [hd hT] /andP [hd' hT']. cbn [tenv].
  unfold nobodyb in hd, hd'. destruct (decl_body d); [discriminate|]. destruct (decl_body d'); [discriminate|].
  exact (IH T' _ _ hl hT hT').
Qed.

Definition sprop_params (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := m.(ind_finite); ind_npars := m.(ind_npars); ind_npars_rec := m.(ind_npars_rec);
     ind_params := map (map_decl (fun _ => tSort sProp)) m.(ind_params);
     ind_bodies := m.(ind_bodies); ind_universes := m.(ind_universes); ind_variance := m.(ind_variance) |}.

Lemma nobodyb_sprop l : forallb nobodyb l -> forallb nobodyb (map (map_decl (fun _ => tSort sProp)) l) && closedu_ctxb (map (map_decl (fun _ => tSort sProp)) l).
Proof.
  induction l as [|d l IH]; [reflexivity|]. cbn [forallb map]. move/andP=> [hd hl].
  move/andP: (IH hl) => [h1 h2]. rw /closedu_ctxb /= in h2 |- *. rw h1 h2.
  unfold nobodyb in hd |- *. rw /closedu_declb /=. by destruct (decl_body d).
Qed.

Lemma ind_sem_sprop g m idecl u v args : forallb nobodyb m.(ind_params) ->
  ind_sem g m idecl u v args = ind_sem g (sprop_params m) idecl u v args.
Proof.
  intros h. move/andP: (nobodyb_sprop _ h) => [h1 _].
  have hp : forall w pv, penv g w m pv = penv g w (sprop_params m) pv.
  { intros w pv. unfold penv, ptel. apply tenv_nobody.
    - cbn. by rw !List.length_rev length_map.
    - by rw forallb_rev.
    - cbn. by rw forallb_rev. }
  unfold ind_sem, ind_carrier, is_ctor_val, ctor_fits, cindices. rw !hp. reflexivity.
Qed.

Lemma ind_sem_instance g m idecl u u' v args : genv_ok g -> forallb nobodyb m.(ind_params) ->
  forallb closedu_ctorb idecl.(ind_ctors) ->
  ind_sem g m idecl u v args ≡ ind_sem g m idecl u' v args.
Proof.
  intros hg hn hc. rw (ind_sem_sprop g m idecl u v args hn) (ind_sem_sprop g m idecl u' v args hn).
  pose proof (proj2 (andb_prop _ _ (nobodyb_sprop _ hn))) as hcl.
  exact (ind_sem_agree g g _ idecl u v u' v args (closedu_ind_agree2c g v u u' (sprop_params m) idecl hg hcl hc)).
Qed.

Lemma born_ptyb_nobody {orc : mvp_orc} u u' d : born_ptyb u u' d = true -> nobodyb d = true.
Proof. rw /born_ptyb /nobodyb. by destruct (decl_body d). Qed.

Lemma tsat_born_ptyb {orc : mvp_orc} g ϕ v (valid : satisfies v ϕ) (hup : mvp_up_sound ϕ) u u' (hg : genv_ok g) T :
  forall γ bs, forallb (born_ptyb u u') T = true ->
  tsat g (subst_instance_valuation u v) T γ bs -> tsat g (subst_instance_valuation u' v) T γ bs.
Proof.
  induction T as [|d T IH]; intros γ bs; [easy|]. cbn [forallb]. intros hf. pose proof (proj1 (andb_prop _ _ hf)) as hdd. pose proof (proj2 (andb_prop _ _ hf)) as hT. cbn [tsat].
  unfold born_ptyb in hdd. destruct (decl_body d); [discriminate|]. intros [h1 h2]. split; [|exact (IH _ _ hT h2)].
  destruct (closedu 0 (decl_type d)) eqn:hc.
  - exact (transpS (fun X => hd ∅ bs ∈ X) (closedu_interp2 g v u u' γ _ hg hc) h1).
  - revert h1. destruct (decl_type d) as [| | | s | | | | | | | | | | | | | | | | ]; try discriminate. intros h1.
    have h1' := transpS (fun X => hd ∅ bs ∈ X) (sym (interp_subst_instance g v u (tSort s) γ hg)) h1.
    have h2' := interp_sort_leq ϕ v _ _ _ valid (hup _ _ hdd) h1'.
    exact (transpS (fun X => hd ∅ bs ∈ X) (interp_subst_instance g v u' (tSort s) γ hg) h2').
Qed.

Lemma born_ptyb_step {orc : mvp_orc} g ϕ v (valid : satisfies v ϕ) (hup : mvp_up_sound ϕ) u u' (hg : genv_ok g) d γ X :
  born_ptyb u u' d = true ->
  X ∈ interp g (subst_instance_valuation u v) γ d.(decl_type) -> X ∈ interp g (subst_instance_valuation u' v) γ d.(decl_type).
Proof.
  unfold born_ptyb. destruct (decl_body d); [discriminate|]. intros hdd h1.
  destruct (closedu 0 (decl_type d)) eqn:hc.
  - exact (transpS (fun Y => X ∈ Y) (closedu_interp2 g v u u' γ _ hg hc) h1).
  - revert h1. destruct (decl_type d) as [| | | s | | | | | | | | | | | | | | | | ]; try discriminate. intros h1.
    have h1' := transpS (fun Y => X ∈ Y) (sym (interp_subst_instance g v u (tSort s) γ hg)) h1.
    have h2' := interp_sort_leq ϕ v _ _ _ valid (hup _ _ hdd) h1'.
    exact (transpS (fun Y => X ∈ Y) (interp_subst_instance g v u' (tSort s) γ hg) h2').
Qed.

Lemma born_ptyab_nobody {orc : mvp_orc} xok u u' d a : born_ptyab xok u u' d a = true -> nobodyb d = true.
Proof.
  rw /born_ptyab. destruct (born_ptyb u u' d) eqn:e; [intros _; exact (born_ptyb_nobody u u' d e)|].
  rw /nobodyb. by destruct (decl_body d).
Qed.

Lemma born_ptysb_nobody {orc : mvp_orc} xok u u' T : forall args, born_ptysb xok u u' T args = true -> forallb nobodyb T = true.
Proof.
  induction T as [|d T IH]; intros [|a args]; cbn [born_ptysb forallb]; try easy.
  destruct (born_ptyab xok u u' d a) eqn:e; [|discriminate]. intros h.
  rw (born_ptyab_nobody xok u u' d a e). exact (IH _ h).
Qed.

(** The parameter telescope transfers from [u] to [u'] along the
    per-parameter check, [f] reading the arguments. *)
Lemma tsat_born_ptysb {orc : mvp_orc} g ϕ v (valid : satisfies v ϕ) (hup : mvp_up_sound ϕ) u u' (hg : genv_ok g)
  xok (f : term -> ZFSet)
  (hx : forall a s, xok a (tSort (subst_instance u' s)) = true -> f a ∈ interp_sort (subst_instance_valuation u' v) s) T :
  forall γ args, born_ptysb xok u u' T args = true ->
  tsat g (subst_instance_valuation u v) T γ (map f args) -> tsat g (subst_instance_valuation u' v) T γ (map f args).
Proof.
  induction T as [|d T IH]; intros γ [|a args]; cbn [born_ptysb]; try easy.
  destruct (born_ptyab xok u u' d a) eqn:e; [|discriminate]. intros hT.
  cbn [tsat map hd tl].
  have hb := born_ptyab_nobody xok u u' d a e. rw /nobodyb in hb.
  destruct (decl_body d) eqn:edb; [discriminate|]. intros [h1 h2]. split; [|exact (IH _ _ hT h2)].
  revert e. rw /born_ptyab. destruct (born_ptyb u u' d) eqn:hp.
  - intros _. exact (born_ptyb_step g ϕ v valid hup u u' hg d γ (f a) hp h1).
  - rw edb. revert h1. destruct (decl_type d) as [| | | s | | | | | | | | | | | | | | | | ]; try discriminate.
    intros _ e. exact (hx a s e).
Qed.

Lemma inst_agree_closed u v : closedu_instance 0 u -> inst_agree u u (subst_instance_valuation [] v) v.
Proof.
  intros hc. split; [reflexivity|]. intros i.
  exact (proj2 (vagree_closedu_instance u [] v hc) i).
Qed.

Lemma born_ind_mem {cf : checker_flags} {orc : mvp_orc} Σt (hup : mvp_up_sound (global_constraints Σt)) g
  (m : realized_env_model Σt g) φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  Ii mdecl idecl u u' args x :
  declared_inductive Σt Ii mdecl idecl -> closedu_instance 0 u -> closedu_instance 0 u' ->
  consistent_instance_ext (Σt, φ) mdecl.(ind_universes) u' ->
  forallb nobodyb mdecl.(ind_params) = true ->
  (tsat g (subst_instance_valuation u v) (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
   tsat g (subst_instance_valuation u' v) (ptel mdecl) junk (firstn mdecl.(ind_npars) args)) ->
  idecl.(ind_ctors) <> [] ->
  forallb closedu_ctorb idecl.(ind_ctors) = true ->
  x ∈ g.(g_ind) Ii u (subst_instance_valuation [] v) args -> x ∈ g.(g_ind) Ii u' (subst_instance_valuation [] v) args.
Proof.
  intros hd hu hu' hinst hn htr hne hc hx.
  have hg := rm_ok _ _ m. have hg' := hg. destruct hg' as [_ [hgi _]].
  have hx1 := transpS (fun X => x ∈ X) (hgi Ii u u _ v args (inst_agree_closed u v hu)) hx.
  have inf : ind_informative idecl := or_introl hne.
  destruct (rm_sub _ _ m φ Ii mdecl idecl u v args x hd inf valid hx1) as [[hpf [hs _]]].
  assert (hpf' : pars_fit g mdecl (subst_instance_valuation u' v) args).
  { destruct hpf as [hl ht]. split; [exact hl|]. exact (htr ht). }
  destruct (rm_ind _ _ m φ Ii mdecl idecl u' v args hd inf hinst valid hpf') as [e].
  refine (transpS (fun X => x ∈ X) (sym (hgi Ii u' u' _ v args (inst_agree_closed u' v hu'))) _).
  refine (transpS (fun X => x ∈ X) (sym e) _).
  exact (transpS (fun X => x ∈ X) (ind_sem_instance g mdecl idecl u u' v args hg hn hc) hs).
Qed.

(** Run 173: the universe-oracle reading of [born_irrb]. *)
Lemma born_irrb_agree {orc : mvp_orc} ϕ v (valid : satisfies v ϕ) (hs : mvp_up_sound ϕ) vr : forall u u',
  born_irrb vr u u' = true ->
  irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v).
Proof.
  induction vr as [|x vr IH]; intros [|a u] [|b u']; cbn [born_irrb]; try discriminate.
  - intros _. split; [reflexivity|]. intros [|n] _; reflexivity.
  - intros h.
    have hr : born_irrb vr u u' = true by (destruct x; [exact h|move/andP: h => [_ h]; exact h|move/andP: h => [_ h]; exact h]).
    destruct (IH u u' hr) as [_ ih]. split; [reflexivity|]. intros [|n] hn.
    + cbn. destruct x; [discriminate| |]; move/andP: h => [/andP [h1 h2] _];
      have l1 := lvl_leq ϕ v _ _ valid (hs _ _ h1); have l2 := lvl_leq ϕ v _ _ valid (hs _ _ h2);
      cbn in l1, l2; lia.
    + exact (ih n hn).
Qed.

(** Run 173: membership is preserved by an instance change of a variant
    inductive ([rm_var]), at parameters that fit at both instances. *)
Lemma born_ind_var_mem {cf : checker_flags} Σt g
  (m : realized_env_model Σt g) φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  Ii mdecl idecl vr u u' args x :
  declared_inductive Σt Ii mdecl idecl -> closedu_instance 0 u -> closedu_instance 0 u' ->
  consistent_instance_ext (Σt, φ) mdecl.(ind_universes) u ->
  consistent_instance_ext (Σt, φ) mdecl.(ind_universes) u' ->
  mdecl.(ind_variance) = Some vr ->
  irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v) ->
  (tsat g (subst_instance_valuation u v) (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
   tsat g (subst_instance_valuation u' v) (ptel mdecl) junk (firstn mdecl.(ind_npars) args)) ->
  idecl.(ind_ctors) <> [] ->
  x ∈ g.(g_ind) Ii u (subst_instance_valuation [] v) args -> x ∈ g.(g_ind) Ii u' (subst_instance_valuation [] v) args.
Proof.
  intros hd hu hu' hi hi' hvr hag htr hne hx.
  have hg := rm_ok _ _ m. destruct hg as [_ [hgi _]].
  have hx1 := transpS (fun X => x ∈ X) (hgi Ii u u _ v args (inst_agree_closed u v hu)) hx.
  have inf : ind_informative idecl := or_introl hne.
  destruct (rm_sub _ _ m φ Ii mdecl idecl u v args x hd inf valid hx1) as [[hpf _]].
  assert (hpf' : pars_fit g mdecl (subst_instance_valuation u' v) args).
  { destruct hpf as [hl ht]. split; [exact hl|]. exact (htr ht). }
  destruct (rm_var _ _ m φ Ii mdecl idecl vr u u' v args hd hvr hi hi' valid hag hpf hpf') as [e].
  refine (transpS (fun X => x ∈ X) (sym (hgi Ii u' u' _ v args (inst_agree_closed u' v hu'))) _).
  exact (transpS (fun X => x ∈ X) e hx1).
Qed.

Lemma born_icmpw_inv {orc : mvp_orc} vsel aeq xok ue rest B A : born_icmpw vsel aeq xok ue rest B A = true ->
  exists Ii u u' args args' m0 b L, mvp_strip_up B = tInd Ii u args /\ mvp_strip_up A = tInd Ii u' args' /\
    aeq (map mvp_strip_up args) (map mvp_strip_up args') = true /\ closedu_instance 0 u /\ closedu_instance 0 u' /\
    ue = Some L /\ forallb (mvp_univ_okb L) u' /\
    lookup_global rest (inductive_mind Ii) = Some (InductiveDecl m0) /\
    nth_error (ind_bodies m0) (inductive_ind Ii) = Some b /\ mvp_poly_inst m0.(ind_universes) u' /\
    #|m0.(ind_params)| = m0.(ind_npars) /\
    born_ptysb xok u u' (List.rev m0.(ind_params)) (firstn m0.(ind_npars) args') /\ b.(ind_ctors) <> [] /\ born_ctorc vsel (Some L) m0 u u' b.(ind_ctors).
Proof.
  rw /born_icmpw.
  destruct (mvp_strip_up B) as [| | | | | | | | | | Ii u args | | | | | | | | | ]; try discriminate.
  destruct (mvp_strip_up A) as [| | | | | | | | | | J u' args' | | | | | | | | | ]; try discriminate.
  destruct (Ii == J) eqn:e1; [|discriminate]. apply eqb_eq in e1. subst J.
  destruct (aeq (map mvp_strip_up args) (map mvp_strip_up args')) eqn:e2; [|discriminate].
  destruct (closedu_instance 0 u) eqn:hu; [|discriminate].
  destruct (closedu_instance 0 u') eqn:hu'; [|discriminate].
  destruct ue as [L|]; [|discriminate]. rw /born_ulvb.
  destruct (forallb (mvp_univ_okb L) u') eqn:hl; [|discriminate].
  destruct (lookup_global rest (inductive_mind Ii)) as [[|m0]|] eqn:hlk; try discriminate.
  destruct (nth_error (ind_bodies m0) (inductive_ind Ii)) as [b|] eqn:hb; [|discriminate].
  rw /born_ideclw. destruct (mvp_poly_inst _ _) eqn:hpi; [|discriminate].
  destruct (#|ind_params m0| =? ind_npars m0) eqn:hn; [|discriminate]. apply Nat.eqb_eq in hn.
  destruct (born_ptysb xok u u' (List.rev (ind_params m0)) (firstn (ind_npars m0) args')) eqn:hp; [|discriminate].
  destruct (ind_ctors b) as [|c cs] eqn:hc; [discriminate|]. intros hcc.
  exists Ii, u, u', args, args', m0, b, L. rw hc. repeat split; try assumption; discriminate.
Qed.

Lemma born_icmpw_mem {cf : checker_flags} {orc : mvp_orc} Σt (hup : mvp_up_sound (global_constraints Σt)) g
  (m : realized_env_model Σt g) φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  ue (hue : mvp_ue_ok ue (global_levels Σt.(universes))) rest
  (hrest : forall kd, In kd rest -> In kd (declarations Σt))
  g' (hgi : forall Ii u w l, isSome (lookup_global rest Ii.(inductive_mind)) -> g'.(g_ind) Ii u w l ≡ g.(g_ind) Ii u w l)
  γ vsel aeq (haeq : forall l l', aeq l l' = true ->
    map (interp g' (subst_instance_valuation [] v) γ) l ≡ map (interp g' (subst_instance_valuation [] v) γ) l')
  xok (hxs : forall a A0, xok a A0 = true ->
    interp g' (subst_instance_valuation [] v) γ a ∈ interp g' (subst_instance_valuation [] v) γ A0)
  B A X :
  born_icmpw vsel aeq xok ue rest B A = true ->
  X ∈ interp g' (subst_instance_valuation [] v) γ B -> X ∈ interp g' (subst_instance_valuation [] v) γ A.
Proof.
  intros hc. destruct (born_icmpw_inv vsel aeq xok ue rest B A hc) as
    (Ii & u & u' & args & args' & m0 & b & L & hB & hA & e2 & hu & hu' & eL & hl & hlk & hb & hpi & hn & hp & hne & hcc).
  rw -(GR.interp_strip_up g' _ γ B) -(GR.interp_strip_up g' _ γ A) hB hA. intros hX. cbn [interp] in hX |- *.
  have hm : forall l, map (interp g' (subst_instance_valuation [] v) γ) l =
    map (interp g' (subst_instance_valuation [] v) γ) (map mvp_strip_up l).
  { intros l. rw map_map. apply map_ext. intros a. symmetry. apply GR.interp_strip_up. }
  rw (hm args) in hX.
  have hX2 := transpS (fun l => X ∈ g_ind g' Ii u (subst_instance_valuation [] v) l) (haeq _ _ e2) hX.
  rw -(hm args') in hX2. clear hX e2. rename hX2 into hX.
  have hs : isSome (lookup_global rest (inductive_mind Ii)) by rw hlk.
  refine (transpS (fun Y => X ∈ Y) (sym (hgi _ _ _ _ hs)) _).
  have hX' := transpS (fun Y => X ∈ Y) (hgi _ _ _ _ hs) hX.
  subst ue.
  have hinst : consistent_instance_ext (Σt, φ) m0.(ind_universes) u'.
  { apply (mvp_poly_inst_sound (Σt, φ) _ _ hpi). apply forallb_forall. intros x hx.
    apply (mvp_univ_okb_wf (Σt, φ) L).
    - intros l hl0. apply LevelSet.union_spec. right. exact (hue l hl0).
    - move/forallb_forall: hl. by apply. }
  have hg := rm_ok _ _ m.
  assert (hx : forall a s, xok a (tSort (subst_instance u' s)) = true ->
    interp g' (subst_instance_valuation [] v) γ a ∈ interp_sort (subst_instance_valuation u' v) s).
  { intros a s e. have h1 := hxs a _ e.
    change (interp g' (subst_instance_valuation [] v) γ a ∈ interp g (subst_instance_valuation [] v) γ (subst_instance u' (tSort s))) in h1.
    have h2 := transpS (fun Y => _ ∈ Y) (interp_subst_instance g _ u' (tSort s) γ hg) h1.
    exact (transpS (fun Y => _ ∈ Y) (interp_agree g _ _ (tSort s) γ hg (vagree_closedu_instance u' [] v hu')) h2). }
  have hnb := born_ptysb_nobody xok u u' _ _ hp. rw forallb_rev in hnb.
  have hd : declared_inductive Σt Ii m0 b := conj (hrest _ (lookup_global_Some_if_In _ _ _ hlk)) hb.
  rw /born_ctorc in hcc. destruct (forallb closedu_ctorb (ind_ctors b)) eqn:hcl.
  - refine (born_ind_mem Σt hup g m φ v valid Ii m0 b u u' _ X hd hu hu' hinst hnb _ hne hcl hX').
    rw /ptel firstn_map. intros ht.
    exact (tsat_born_ptysb g _ v valid (mvp_up_sound_ext (Σt, φ) hup) u u' hg xok _ hx _ junk _ hp ht).
  - cbn [orb] in hcc. apply andb_prop in hcc as [_ hvb]. rw /born_varb in hvb.
    destruct (ind_variance m0) as [vr|] eqn:hvr; [|discriminate].
    apply andb_prop in hvb as [hvb hlu]. apply andb_prop in hvb as [hir hpu].
    have hinstu : consistent_instance_ext (Σt, φ) m0.(ind_universes) u.
    { apply (mvp_poly_inst_sound (Σt, φ) _ _ hpu). apply forallb_forall. intros x hx0.
      apply (mvp_univ_okb_wf (Σt, φ) L).
      - intros l hl0. apply LevelSet.union_spec. right. exact (hue l hl0).
      - move/forallb_forall: hlu. by apply. }
    refine (born_ind_var_mem Σt g m φ v valid Ii m0 b vr u u' _ X hd hu hu' hinstu hinst hvr
      (born_irrb_agree _ v valid (mvp_up_sound_ext (Σt, φ) hup) vr u u' hir) _ hne hX').
    rw /ptel firstn_map. intros ht.
    exact (tsat_born_ptysb g _ v valid (mvp_up_sound_ext (Σt, φ) hup) u u' hg xok _ hx _ junk _ hp ht).
Qed.

Lemma born_icmp_inv {orc : mvp_orc} xok ue rest B A : born_icmp xok ue rest B A = true ->
  exists Ii u u' args args' m0 b L, mvp_strip_up B = tInd Ii u args /\ mvp_strip_up A = tInd Ii u' args' /\
    map mvp_strip_up args = map mvp_strip_up args' /\ closedu_instance 0 u /\ closedu_instance 0 u' /\
    ue = Some L /\ forallb (mvp_univ_okb L) u' /\
    lookup_global rest (inductive_mind Ii) = Some (InductiveDecl m0) /\
    nth_error (ind_bodies m0) (inductive_ind Ii) = Some b /\ mvp_poly_inst m0.(ind_universes) u' /\
    #|m0.(ind_params)| = m0.(ind_npars) /\
    born_ptysb xok u u' (List.rev m0.(ind_params)) (firstn m0.(ind_npars) args') /\ b.(ind_ctors) <> [] /\ forallb closedu_ctorb b.(ind_ctors).
Proof.
  intros h. destruct (born_icmpw_inv false (fun l l' => l == l') xok ue rest B A h) as
    (Ii & u & u' & args & args' & m0 & b & L & h1 & h2 & e & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13).
  apply eqb_eq in e.
  have h13' := born_ctorc_false _ _ _ _ _ h13.
  exists Ii, u, u', args, args', m0, b, L.
  exact (conj h1 (conj h2 (conj e (conj h3 (conj h4 (conj h5 (conj h6 (conj h7 (conj h8 (conj h9 (conj h10 (conj h11 (conj h12 h13'))))))))))))).
Qed.

Lemma born_icmp_mem {cf : checker_flags} {orc : mvp_orc} Σt (hup : mvp_up_sound (global_constraints Σt)) g
  (m : realized_env_model Σt g) φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  ue (hue : mvp_ue_ok ue (global_levels Σt.(universes))) rest
  (hrest : forall kd, In kd rest -> In kd (declarations Σt))
  g' (hgi : forall Ii u w l, isSome (lookup_global rest Ii.(inductive_mind)) -> g'.(g_ind) Ii u w l ≡ g.(g_ind) Ii u w l)
  γ xok (hxs : forall a A0, xok a A0 = true ->
    interp g' (subst_instance_valuation [] v) γ a ∈ interp g' (subst_instance_valuation [] v) γ A0)
  B A X :
  born_icmp xok ue rest B A = true ->
  X ∈ interp g' (subst_instance_valuation [] v) γ B -> X ∈ interp g' (subst_instance_valuation [] v) γ A.
Proof.
  refine (born_icmpw_mem Σt hup g m φ v valid ue hue rest hrest g' hgi γ false _ _ xok hxs B A X).
  intros l l' e. apply eqb_eq in e. subst l'. reflexivity.
Qed.

(** The extended oracle is sound wherever the gate oracle is, at the
    domains of the field ([hD], the [hk_xok] premise). *)
Lemma born_xokc_r188_mem {cf : checker_flags} {orc : mvp_orc} {hxf : mvp_hxf} Σt (hup : mvp_up_sound (global_constraints Σt)) g
  (m : realized_env_model Σt g) φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  ue (hue : mvp_ue_ok ue (global_levels Σt.(universes))) rest
  (hrest : forall kd, In kd rest -> In kd (declarations Σt))
  g' (hgi : forall Ii u w l, isSome (lookup_global rest Ii.(inductive_mind)) -> g'.(g_ind) Ii u w l ≡ g.(g_ind) Ii u w l)
  D Y γ x A :
  (mvp_is_app Y = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  (forall x A, mvp_beta_xokw ue rest D Y x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  (mvp_is_app Y = true -> mvp_xoko_c rest (mvp_xo_cvu rest) ue D x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  born_xokc_r188 ue rest D Y x A = true ->
  interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A.
Proof.
  intros hD hw hwu. rw /born_xokc_r188.
  destruct (mvp_beta_xokw ue rest D Y x A) eqn:e0; [intros _; exact (hw x A e0)|].
  destruct (mvp_is_app Y) eqn:ea; [|discriminate].
  match goal with |- (if ?c then _ else _) = true -> _ => destruct c eqn:ec end;
    [|exact (hwu eq_refl)]. intros _. move: ec.
  destruct x as [n| | | | | | | | | | | | | | | | | | | ]; try discriminate.
  destruct (nth_error D n) as [B|] eqn:hn; [|discriminate].
  destruct (mvp_wfu 0 B) eqn:hB; [|discriminate]. intros hc. cbn [interp].
  refine (born_icmp_mem Σt hup g m φ v valid ue hue rest hrest g' hgi γ _ hw B A (γ n) hc _).
  refine (transpS (fun Z => γ n ∈ Z) _ (hD eq_refl n B hn hB)).
  apply (interp_closed g' _ 0 B _ _ _ (mvp_wfu_wfm 0 B hB)). intros n0 h0. lia.
Qed.

(** Run 189: the extension by the strengthened open-argument oracle. *)
Lemma born_xokc_r189_mem {cf : checker_flags} {orc : mvp_orc} {hxf : mvp_hxf} Σt (hup : mvp_up_sound (global_constraints Σt)) g
  (m : realized_env_model Σt g) φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  ue (hue : mvp_ue_ok ue (global_levels Σt.(universes))) rest
  (hrest : forall kd, In kd rest -> In kd (declarations Σt))
  g' (hgi : forall Ii u w l, isSome (lookup_global rest Ii.(inductive_mind)) -> g'.(g_ind) Ii u w l ≡ g.(g_ind) Ii u w l)
  D Y γ x A :
  (mvp_is_app Y = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  (forall x A, mvp_beta_xokw ue rest D Y x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  (mvp_is_app Y = true -> mvp_xoko_c rest (mvp_xo_cvu rest) ue D x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  (mvp_is_app Y = true -> mvp_xoko_s rest (mvp_xo_cvu rest) ue D x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  born_xokc_r189 ue rest D Y x A = true ->
  interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A.
Proof.
  intros hD hw hwu hws. rw /born_xokc_r189.
  destruct (born_xokc_r188 ue rest D Y x A) eqn:e0.
  - intros _. exact (born_xokc_r188_mem Σt hup g m φ v valid ue hue rest hrest g' hgi D Y γ x A hD hw hwu e0).
  - destruct (mvp_is_app Y) eqn:ea; [|discriminate]. exact (hws eq_refl).
Qed.

(** Run 190: the extension by the strengthened open-argument oracle with
    the projection case. *)
Lemma born_xokc_r203_mem {cf : checker_flags} {orc : mvp_orc} {hxf : mvp_hxf} Σt (hup : mvp_up_sound (global_constraints Σt)) g
  (m : realized_env_model Σt g) φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  ue (hue : mvp_ue_ok ue (global_levels Σt.(universes))) rest
  (hrest : forall kd, In kd rest -> In kd (declarations Σt))
  g' (hgi : forall Ii u w l, isSome (lookup_global rest Ii.(inductive_mind)) -> g'.(g_ind) Ii u w l ≡ g.(g_ind) Ii u w l)
  D Y γ x A :
  (mvp_is_app Y = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  (forall x A, mvp_beta_xokw ue rest D Y x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  (mvp_is_app Y = true -> mvp_xoko_c rest (mvp_xo_cvu rest) ue D x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  (mvp_is_app Y = true -> mvp_xoko_s rest (mvp_xo_cvu rest) ue D x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  (mvp_is_app Y = true -> mvp_xoko_sp rest (mvp_xo_cvu rest) ue D x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  born_xokc_r203 ue rest D Y x A = true ->
  interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A.
Proof.
  intros hD hw hwu hws hwp. rw /born_xokc_r203.
  destruct (born_xokc_r189 ue rest D Y x A) eqn:e0.
  - intros _. exact (born_xokc_r189_mem Σt hup g m φ v valid ue hue rest hrest g' hgi D Y γ x A hD hw hwu hws e0).
  - destruct (mvp_is_app Y) eqn:ea; [|discriminate]. exact (hwp eq_refl).
Qed.

Lemma born_xokc_mem {cf : checker_flags} {orc : mvp_orc} {hxf : mvp_hxf} Σt (hup : mvp_up_sound (global_constraints Σt)) g
  (m : realized_env_model Σt g) φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  ue (hue : mvp_ue_ok ue (global_levels Σt.(universes))) rest
  (hrest : forall kd, In kd rest -> In kd (declarations Σt))
  g' (hgi : forall Ii u w l, isSome (lookup_global rest Ii.(inductive_mind)) -> g'.(g_ind) Ii u w l ≡ g.(g_ind) Ii u w l)
  D Y γ x A :
  (mvp_is_app Y = true -> forall i B, nth_error D i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation [] v) junk B) ->
  (forall x A, mvp_beta_xokw ue rest D Y x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  (mvp_is_app Y = true -> mvp_xoko_c rest (mvp_xo_cvu rest) ue D x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  (mvp_is_app Y = true -> mvp_xoko_s rest (mvp_xo_cvu rest) ue D x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  (mvp_is_app Y = true -> mvp_xoko_sp rest (mvp_xo_cvu rest) ue D x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  (mvp_is_app Y = true -> mvp_xoko_cl rest (@mvp_px hxf) (mvp_xo_cvu rest) ue D x A = true ->
     interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A) ->
  born_xokc ue rest D Y x A = true ->
  interp g' (subst_instance_valuation [] v) γ x ∈ interp g' (subst_instance_valuation [] v) γ A.
Proof.
  intros hD hw hwu hws hwp hwl. rw /born_xokc.
  destruct (born_xokc_r203 ue rest D Y x A) eqn:e0.
  - intros _. exact (born_xokc_r203_mem Σt hup g m φ v valid ue hue rest hrest g' hgi D Y γ x A hD hw hwu hws hwp e0).
  - destruct (mvp_is_app Y) eqn:ea; [|discriminate]. exact (hwl eq_refl).
Qed.

End ModelNestedBetaInst.
