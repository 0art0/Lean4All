(* Distributed under the terms of the MIT license. *)
(** * Conversion certificates (E1, option (a)): the smallest instance

    A comparison [T == B] of an inferred type with an expected one may be
    replaced by a CHECKED conversion.  A certificate is a trace; the checker
    [mvp_conv_trb] is structurally recursive on the trace (no fuel) and its
    soundness lemma [mvp_conv_trb_sound] gives the typed conversion
    [convSpec0] that [type_Conv] consumes.  Nothing is proved about where a
    trace comes from: [mvp_cv_table] looks it up in a table (the entry point
    for an external, untrusted normaliser) and [mvp_cv_delta] computes it
    with [mvp_delta_gen], which walks the declaration list (structural, no
    fuel, untrusted).

    This file has the head-delta fragment only: a step unfolds the head
    constant of the left or of the right term.  A step is usable in a
    conversion at [tSort s] only when the constant's declared type, at the
    instance, is literally [tSort s] ([mvp_delta_head]).

    [mvp_inst_check_cv] is [mvp_inst_check_app] with the argument comparison
    extended by an oracle [cv]; it accepts everything the old check accepts
    ([mvp_inst_check_cv_of_app]) and has the same soundness conclusion
    ([mvp_inst_check_cv_sound]). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpCompile NestedMvpInfer NestedMvpILead.
Set Default Goal Selector "!".

Inductive mvp_cstep : Set := cs_delta_l | cs_delta_r.
Definition mvp_ctrace := list mvp_cstep.

(** ** The untrusted generator: head unfoldings along the declaration list *)
Fixpoint mvp_head_unfolds (decls : global_declarations) (t : term) : nat × term :=
  match decls with
  | [] => (0, t)
  | (kn, d) :: rest =>
    match t with
    | tConst c u =>
      match d with
      | ConstantDecl cb =>
        if c == kn then
          match cb.(cst_body) with
          | Some b => let r := mvp_head_unfolds rest (subst_instance u b) in (S r.1, r.2)
          | None => (0, t)
          end
        else mvp_head_unfolds rest t
      | InductiveDecl _ => mvp_head_unfolds rest t
      end
    | _ => (0, t)
    end
  end.

Definition mvp_delta_gen (decls : global_declarations) (T B : term) : mvp_ctrace :=
  repeat cs_delta_l (mvp_head_unfolds decls T).1 ++ repeat cs_delta_r (mvp_head_unfolds decls B).1.

Section Conv.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool).

(** ** The checker *)
Definition mvp_delta_head (s : Sort.t) (t : term) : option term :=
  match t with
  | tConst c u =>
    match lk c with
    | Some (ConstantDecl cb) =>
      match cb.(cst_body) with
      | Some b =>
        if oki cb.(cst_universes) u && (subst_instance u cb.(cst_type) == tSort s)
        then Some (subst_instance u b) else None
      | None => None
      end
    | _ => None
    end
  | _ => None
  end.

Fixpoint mvp_conv_trb (tr : mvp_ctrace) (s : Sort.t) (T B : term) : bool :=
  match tr with
  | [] => T == B
  | cs_delta_l :: tr => match mvp_delta_head s T with Some T' => mvp_conv_trb tr s T' B | None => false end
  | cs_delta_r :: tr => match mvp_delta_head s B with Some B' => mvp_conv_trb tr s T B' | None => false end
  end.

(** Two sources of traces. *)
Definition mvp_cv_table (tbl : list (term × term × mvp_ctrace)) (s : Sort.t) (T B : term) : bool :=
  existsb (fun e => (e.1 == T) && (e.2.1 == B) && mvp_conv_trb e.2.2 s T B) tbl.

Definition mvp_cv_delta (decls : global_declarations) (s : Sort.t) (T B : term) : bool :=
  mvp_conv_trb (mvp_delta_gen decls T B) s T B.

Definition mvp_cv_none (s : Sort.t) (T B : term) : bool := false.

(** ** Telescope instances up to a conversion oracle *)
Section Check.
Context (cv : Sort.t -> term -> term -> bool).

Definition mvp_check_cv (Γ : context) (s : Sort.t) (t B : term) : bool :=
  match mvp_infer_app lk oki Γ t with Some T => cv s T B | None => false end.

Fixpoint mvp_inst_check_cv (Γ : context) (ts : list term) (Δ : context) : bool :=
  match ts, Δ with
  | [], [] => true
  | t :: ts, d :: Δ =>
    match d.(decl_body), mvp_infer_app lk oki Γ d.(decl_type) with
    | None, Some (tSort s) =>
      (mvp_check_app lk oki Γ t d.(decl_type) || mvp_check_cv Γ s t d.(decl_type)) &&
      mvp_inst_check_cv Γ ts (subst_telescope [t] 0 Δ)
    | _, _ => false
    end
  | _, _ => false
  end.

Lemma mvp_inst_check_cv_of_app Γ ts Δ : mvp_inst_check_app lk oki Γ ts Δ -> mvp_inst_check_cv Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|]. destruct mvp_infer_app as [[]|]; try discriminate.
  move/andP=> [-> h] /=. exact (IH _ h).
Qed.

Lemma mvp_inst_check_cv_length Γ ts Δ : mvp_inst_check_cv Γ ts Δ -> #|ts| = #|Δ|.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [discriminate|]. destruct mvp_infer_app as [[]|]; try discriminate.
  move/andP=> [_ h]. rewrite (IH _ h) /subst_telescope mapi_length //.
Qed.
End Check.

(** Without an oracle the check is the old one. *)
Lemma mvp_inst_check_cv_none Γ ts Δ : mvp_inst_check_cv mvp_cv_none Γ ts Δ = mvp_inst_check_app lk oki Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|d Δ]; cbn; try easy.
  destruct decl_body; [reflexivity|]. destruct mvp_infer_app as [[]|]; try reflexivity.
  rewrite IH /mvp_check_cv /mvp_cv_none. destruct (mvp_infer_app lk oki Γ t); now rewrite orb_false_r.
Qed.

(** ** Soundness *)
Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u).

Lemma mvp_delta_head_sound Γ s T T' : mvp_delta_head s T = Some T' -> wf_local Σ Γ -> wf_universes Σ T ->
  convSpec0 typing Σ Γ T T' (tSort s) × wf_universes Σ T'.
Proof.
  destruct T as [| | | | | | | | |kc u| | | | | | |]; cbn; try discriminate.
  destruct (lk kc) as [[cb|]|] eqn:hl; try discriminate.
  destruct (cst_body cb) as [b|] eqn:hb; [|discriminate].
  destruct (oki _ _) eqn:ho; [|discriminate]. cbn.
  destruct (_ == _) eqn:he; [|discriminate]. apply eqb_eq in he.
  intros [= <-] hw hu.
  have hd : declared_constant Σ kc cb.
  { apply lookup_global_Some_if_In. have e := hlk kc. rewrite /lookup_env in e. rewrite -e. exact hl. }
  have hc := hoki _ _ ho hu.
  have ht : Σ ;;; Γ |- tConst kc u : (cst_type cb)@[u] by exact (type_Const _ _ _ _ _ hw hd hc).
  split.
  - rewrite -he. exact (conv_delta typing Σ Γ kc cb b hd u ht hb).
  - pose proof (on_declared_constant wfΣ hd) as hon.
    destruct hon as [hon _]. rewrite hb in hon. cbn in hon.
    have hty := unlift_TermTyp hon.
    pose proof (proj1 (andb_prop _ _ (typing_wf_universes (Σ := (Σ.1, cst_universes cb)) wfΣ hty))) as hwb.
    have hlook : lookup_env Σ.1 kc = Some (ConstantDecl cb) by (rewrite -hlk; exact hl).
    refine (wf_universes_inst (Σ := Σ) (cst_universes cb) b u wfΣ (weaken_lookup_on_global_env' Σ.1 _ _ wfΣ hlook) _ hwb).
    exact (consistent_instance_ext_wf _ _ _ hc).
Qed.

Theorem mvp_conv_trb_sound tr : forall Γ s T B, mvp_conv_trb tr s T B -> wf_local Σ Γ ->
  wf_universes Σ T -> wf_universes Σ B -> (T = B) + convSpec0 typing Σ Γ T B (tSort s).
Proof.
  induction tr as [|[] tr IH]; intros Γ s T B; cbn.
  - intros e _ _ _. left. now apply eqb_eq in e.
  - destruct (mvp_delta_head s T) as [T'|] eqn:hT; [|discriminate]. intros h hw hu hb.
    destruct (mvp_delta_head_sound Γ s T T' hT hw hu) as [c1 hu'].
    destruct (IH Γ s T' B h hw hu' hb) as [<-|c2]; right; [exact c1|].
    exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c1 c2).
  - destruct (mvp_delta_head s B) as [B'|] eqn:hB; [|discriminate]. intros h hw hu hb.
    destruct (mvp_delta_head_sound Γ s B B' hB hw hb) as [c1 hb'].
    have c1' := conv_Sym typing Σ Γ _ _ _ c1.
    destruct (IH Γ s T B' h hw hu hb') as [->|c2]; right; [exact c1'|].
    exact (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) c2 c1').
Qed.

(** What the checks ask of an oracle. *)
Definition mvp_cv_sound (cv : Sort.t -> term -> term -> bool) : Type :=
  forall Γ s T B, cv s T B -> wf_local Σ Γ -> wf_universes Σ T -> wf_universes Σ B ->
  (T = B) + convSpec0 typing Σ Γ T B (tSort s).

Lemma mvp_cv_none_sound : mvp_cv_sound mvp_cv_none.
Proof. intros Γ s T B h. discriminate. Qed.

Lemma mvp_cv_table_sound tbl : mvp_cv_sound (mvp_cv_table tbl).
Proof.
  intros Γ s T B. rewrite /mvp_cv_table. induction tbl as [|e tbl IH]; cbn; [discriminate|].
  destruct (mvp_conv_trb e.2.2 s T B) eqn:h; [intros _; exact (mvp_conv_trb_sound _ Γ s T B h)|].
  rewrite andb_false_r. exact IH.
Qed.

Lemma mvp_cv_delta_sound decls : mvp_cv_sound (mvp_cv_delta decls).
Proof. intros Γ s T B h. exact (mvp_conv_trb_sound _ Γ s T B h). Qed.

Theorem mvp_inst_check_cv_sound cv (hcv : mvp_cv_sound cv) Γ ts Δ : mvp_inst_check_cv cv Γ ts Δ -> wf_local Σ Γ ->
  forallb (wf_universes Σ) ts -> forallb (fun d => wf_universes Σ d.(decl_type)) Δ ->
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) Γ ts Δ.
Proof.
  induction ts as [|t ts IH] in Δ |- *; destruct Δ as [|[na [b|] T s] Δ]; cbn; try easy.
  { intros. constructor. }
  destruct mvp_infer_app as [[]|] eqn:hT; try discriminate.
  move=> /andP [hc hr] hw /andP [hut huts] /andP [huT huΔ].
  lazymatch type of hT with _ = Some (tSort ?s') => set (s0 := s') in * end.
  have tT : Σ ;;; Γ |- T : tSort s0 := mvp_infer_app_sound lk oki Σ hlk hoki T Γ _ hT hw huT.
  have tt' : Σ ;;; Γ |- t : T.
  { destruct (mvp_check_app lk oki Γ t T) eqn:hca;
      [exact (mvp_check_app_sound lk oki Σ hlk hoki Γ t T hca hw hut)|].
    move: hc. rewrite /= /mvp_check_cv. destruct (mvp_infer_app lk oki Γ t) as [T0|] eqn:ht; [|discriminate].
    intros hc. have t0 := mvp_infer_app_sound lk oki Σ hlk hoki t Γ _ ht hw hut.
    pose proof (proj2 (andb_prop _ _ (typing_wf_universes wfΣ t0))) as hu0.
    destruct (hcv Γ s0 T0 T hc hw hu0 huT) as [<-|c]; [exact t0|].
    exact (type_Conv _ _ _ _ _ _ t0 tT c). }
  constructor.
  - split; [exact tt'|]. exists s0. split; [exact tT|]. constructor. now split.
  - apply IH; [exact hr|exact hw|exact huts|].
    rewrite /subst_telescope. apply forallb_forall. intros d hd.
    apply In_nth_error in hd as [i hi]. rewrite nth_error_mapi in hi.
    destruct (nth_error Δ i) as [d'|] eqn:hd'; [|discriminate]. injection hi as <-.
    cbn [decl_type map_decl]. rewrite -/(wf_universes _ _) wf_universes_subst; [now constructor|].
    move/forallb_forall: huΔ. apply. exact (nth_error_In _ _ hd').
Qed.
End Sound.
End Conv.
