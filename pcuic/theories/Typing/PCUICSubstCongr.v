(* Distributed under the terms of the MIT license. *)
(** Substitution congruence for typed conversion. Relate the source and target
   contexts of the two substitutions and induct on typing; the one-hole case
   falls out as a substitution list of length one. Longer notes:
   [proof-commentary.md#pcuicsubstcongr].

   The import list is the ported prefix and nothing beyond it: this file is the
   last of the block the direct endpoint typing of [PCUICEndpointTyping.v]
   needs, so it may not reach past itself.  In particular it no longer uses
   validity, which the [tLetIn] case used to call: the body's type is an
   annotation the node carries, so [type_LetIn] sorts it and the induction
   hypothesis for that premise is what the [cumul_LetIn] comparison wants,
   where validity would only have given the sorting. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases
  PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICEquality
  PCUICTyping PCUICGlobalEnv PCUICClosed
  PCUICOnFreeVars PCUICGuardCondition PCUICSigmaCalculus
  PCUICCumulativitySpec PCUICCumulSize PCUICWfUniverses
  PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICWeakeningEnvTyp
  PCUICClosedConv PCUICClosedTyp PCUICOnFreeVarsSpec
  PCUICSubslet PCUICSubstitution
  PCUICContextSubst
  PCUICInstTyp PCUICContextConversionTyp PCUICWeakeningTyp
  PCUICInstDef PCUICInstConv PCUICRenameConv PCUICRenameTyp.

From Equations Require Import Equations.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(* Use separate source and target contexts for each substitution, related by
   typed context conversion. A shared context would require definition bodies
   to be syntactically equal when they are only convertible. *)

(** A node's arguments reach the induction inside a [ctx_inst]; a consumer that
    only wants them one by one, at whatever type the walk gave each, reads them
    off with this.  It is generic bookkeeping about [ctx_inst] and belongs with
    [PCUICTyping.ctx_inst_length]; it is here because that file is upstream of
    everything and this one is the last of its block. *)
Lemma ctx_inst_All {cf : checker_flags} {P : context -> term -> term -> Type}
    {Γ args Δ} :
  ctx_inst P Γ args Δ -> All (fun t => ∑ T, P Γ t T) args.
Proof.
  induction 1 as [|na s t i inst Δ0 h c ih|na s b t inst Δ0 c ih];
    [constructor|constructor|exact ih].
  - now exists t.
  - exact ih.
Qed.

(** The branches reach the induction inside an [All2i] over the constructors,
    while [cumul_branches] wants an [All3] at existentially quantified types.
    Generic list bookkeeping, here for the same reason. *)
Lemma all3_of_all2i {A B C} {Q : nat -> A -> B -> Type} {R : C -> C -> term -> Type}
      {f g : B -> C} {n} {l : list A} {l' : list B} :
  All2i Q n l l' ->
  (forall i x y, Q i x y -> ∑ T, R (f y) (g y) T) ->
  ∑ tys, All3 R (map f l') (map g l') tys.
Proof.
  induction 1 as [|i x y l0 l0' q qs ih]; intro h; [now exists []|].
  destruct (ih h) as [tys H]. destruct (h _ _ _ q) as [T r].
  exists (T :: tys). now constructor.
Qed.

Section SubstCongrGen.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** [σ] and [σ'] are well typed substitutions from [Γ] into their OWN targets,
    the targets are related by [cumul_ctx], and the two agree pointwise up to
    conversion at the left one's types. *)
Record conv_subst (Γ Γ' : context) (σ σ' : nat -> term) (Δ Δ' : context) : Type := {
  cs_wf : wf_local Σ Δ ;
  cs_wf' : wf_local Σ Δ' ;
  cs_srcwf : wf_local Σ Γ' ;
  cs_left : Σ ;;; Δ ⊢ σ : Γ ;
  cs_right : Σ ;;; Δ' ⊢ σ' : Γ' ;
  cs_cc : cumul_ctx Σ Δ Δ' ;
  cs_src : cumul_ctx Σ Γ' Γ ;
  cs_conv : forall x decl, nth_error Γ x = Some decl ->
              @cumulSpec0 cf typing Σ Δ Conv (σ x) (σ' x)
                (((lift0 (S x)) (decl_type decl)).[σ])
}.

Arguments cs_wf {Γ Γ' σ σ' Δ Δ'} _.
Arguments cs_wf' {Γ Γ' σ σ' Δ Δ'} _.
Arguments cs_srcwf {Γ Γ' σ σ' Δ Δ'} _.
Arguments cs_left {Γ Γ' σ σ' Δ Δ'} _.
Arguments cs_right {Γ Γ' σ σ' Δ Δ'} _.
Arguments cs_cc {Γ Γ' σ σ' Δ Δ'} _.
Arguments cs_src {Γ Γ' σ σ' Δ Δ'} _.
Arguments cs_conv {Γ Γ' σ σ' Δ Δ'} _.

Definition sc_pred (Γ : context) (t A : term) : Type :=
  forall Γ' Δ Δ' σ σ', conv_subst Γ Γ' σ σ' Δ Δ' ->
    @cumulSpec0 cf typing Σ Δ Conv t.[σ] t.[σ'] A.[σ].

Definition sc_cumul_pred (Γ : context) (pb : conv_pb) (t v A : term) : Type := unit.

Abbreviation sc_conj :=
  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × sc_pred Γ' t T)%type) (only parsing).

Lemma lt_fst {Γ j} : lift_typing1 sc_conj Γ j -> lift_typing1 (typing Σ) Γ j.
Proof using Type.
  intro X. eapply lift_typing_impl; [exact X|]. intros ?? H. exact H.1.
Qed.

Lemma wfl_fst {Γ} : All_local_env (lift_typing1 sc_conj) Γ -> wf_local Σ Γ.
Proof using Type.
  intro X. eapply All_local_env_impl; [exact X|]. intros ???. now apply lt_fst.
Qed.

Lemma lt_sc_pred {Γ tm ty s r} :
  lift_typing1 sc_conj Γ (Judge tm ty (Some s) r) -> sc_pred Γ ty (tSort s).
Proof using Type.
  intros [_ (sX & hX & eX & _)]. cbn in eX. subst. exact hX.2.
Qed.

Lemma lt_sc_typing {Γ tm ty s r} :
  lift_typing1 sc_conj Γ (Judge tm ty (Some s) r) -> Σ ;;; Γ |- ty : tSort s.
Proof using Type.
  intros [_ (sX & hX & eX & _)]. cbn in eX. subst. exact hX.1.
Qed.

Lemma lt_term_pred {Γ tm ty ju r} :
  lift_typing1 sc_conj Γ (Judge (Some tm) ty ju r) -> sc_pred Γ tm ty.
Proof using Type. intros [h _]. exact h.2. Qed.

(** A plain typing gives the conjoined predicate PCUICInstTyp's transports
    ask for, since its second component is [type_inst] itself. *)
Lemma inst_conj_of {Γ t T} :
  Σ ;;; Γ |- t : T ->
  ((Σ ;;; Γ |- t : T) × PCUICInstTyp.inst_typing_pred (Σ := Σ) Γ t T)%type.
Proof using wfΣ.
  intro ht. split; [exact ht|].
  intros Δ σ hΔ hσ. exact (type_inst (wfΣ := wfΣ) hΔ hσ ht).
Qed.

(** The primed instance of a judgement, at the LEFT target.  It is typed at
    [Δ'] by ordinary substitution and moved by the context relation, which is
    what that relation is in the record for. *)
Lemma cs_src_typing {Γ Γ' t T σ σ' Δ Δ'} (h : conv_subst Γ Γ' σ σ' Δ Δ') :
  Σ ;;; Γ |- t : T -> Σ ;;; Γ' |- t : T.
Proof using wfΣ.
  exact (context_cumulativity_typing (cs_src h) (cs_srcwf h)).
Qed.

Lemma cs_src_lt {Γ Γ' j σ σ' Δ Δ'} (h : conv_subst Γ Γ' σ σ' Δ Δ') :
  lift_typing1 (typing Σ) Γ j -> lift_typing1 (typing Σ) Γ' j.
Proof using wfΣ.
  intro X. eapply lift_typing_impl; [exact X|].
  intros t T ht. exact (cs_src_typing h ht).
Qed.

Lemma cs_prime {Γ Γ' t T Δ Δ' σ σ'} (h : conv_subst Γ Γ' σ σ' Δ Δ') :
  Σ ;;; Γ |- t : T -> Σ ;;; Δ |- t.[σ'] : T.[σ'].
Proof using wfΣ.
  intro ht.
  exact (context_cumulativity_typing (cs_cc h) (cs_wf h)
           (type_inst (wfΣ := wfΣ) (cs_wf' h) (cs_right h) (cs_src_typing h ht))).
Qed.

Lemma lt_sc_inst {Γ j Δ σ} :
  lift_typing1 (typing Σ) Γ j -> wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : Γ ->
  lift_typing0 (typing Σ Δ) (judgment_map (inst σ) j).
Proof using wfΣ.
  intros X hΔ hσ.
  exact (lt_inst (Σ := Σ) (wfΣ := wfΣ)
           (lift_typing_impl X (fun t T ht => inst_conj_of ht)) hΔ hσ).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** Feeding PCUICInstTyp's two [tCase] record transports                   *)
(* ------------------------------------------------------------------------ *)

(** [csc_inst] and [cbt_inst] ask for the conjunction PCUICInstTyp's own
    induction carries.  Ours carries a different second component, but the
    first is a plain typing and [inst_conj_of] rebuilds theirs from it, so the
    two records map across field by field. *)

Abbreviation inst_conj' :=
  (fun Γ' t T =>
     ((Σ ;;; Γ' |- t : T) × PCUICInstTyp.inst_typing_pred (Σ := Σ) Γ' t T)%type)
  (only parsing).

Lemma sc_to_inst_wfl {Ξ} :
  All_local_env (lift_typing1 sc_conj) Ξ ->
  All_local_env (lift_typing1 inst_conj') Ξ.
Proof using wfΣ.
  intro X. eapply All_local_env_impl; [exact X|].
  intros Γ' j Hj. eapply lift_typing_impl; [exact Hj|].
  intros t T ht. exact (inst_conj_of ht.1).
Qed.

Lemma csc_to_inst {Γ ci p ps mdecl idecl indices predctx} :
  case_side_conditions
    (fun _ Ξ => All_local_env (lift_typing1 sc_conj) Ξ)
    (fun (_ : global_env_ext) Ξ t T => sc_conj Ξ t T)
    Σ Γ ci p ps mdecl idecl indices predctx ->
  case_side_conditions
    (fun _ Ξ => All_local_env (lift_typing1 inst_conj') Ξ)
    (fun (_ : global_env_ext) Ξ t T => inst_conj' Ξ t T)
    Σ Γ ci p ps mdecl idecl indices predctx.
Proof using wfΣ.
  intros [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  econstructor; tea.
  - exact (sc_to_inst_wfl wfpctx).
  - exact (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T ht => inst_conj_of (fst ht))).
Qed.

Lemma cbt_to_inst {Γ ci p ps mdecl idecl ptm brs} :
  case_branch_typing
    (fun _ Ξ => All_local_env (lift_typing1 sc_conj) Ξ)
    (fun (_ : global_env_ext) Ξ t T => sc_conj Ξ t T)
    Σ Γ ci p ps mdecl idecl ptm brs ->
  case_branch_typing
    (fun _ Ξ => All_local_env (lift_typing1 inst_conj') Ξ)
    (fun (_ : global_env_ext) Ξ t T => inst_conj' Ξ t T)
    Σ Γ ci p ps mdecl idecl ptm brs.
Proof using wfΣ.
  intros [wfbrs Hbrs]. constructor; [exact wfbrs|].
  eapply All2i_impl; [exact Hbrs|].
  intros i cdecl br (eqbctx & wfbrctx & hbod & hbty).
  split; [exact eqbctx|].
  split; [exact (sc_to_inst_wfl wfbrctx)|].
  split; [exact (inst_conj_of (fst hbod))|exact (inst_conj_of (fst hbty))].
Qed.

(** The same three transports from a PLAIN record, which is what a record that
    has been moved across a context conversion is. *)
Lemma wfl_of_plain {Ξ} : wf_local Σ Ξ -> All_local_env (lift_typing1 inst_conj') Ξ.
Proof using wfΣ.
  intro X. eapply All_local_env_impl; [exact X|].
  intros Γ' j Hj. eapply lift_typing_impl; [exact Hj|].
  intros t T ht. exact (inst_conj_of ht).
Qed.

Lemma csc_of_plain {Γ ci p ps mdecl idecl indices predctx} :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    indices predctx ->
  case_side_conditions
    (fun _ Ξ => All_local_env (lift_typing1 inst_conj') Ξ)
    (fun (_ : global_env_ext) Ξ t T => inst_conj' Ξ t T)
    Σ Γ ci p ps mdecl idecl indices predctx.
Proof using wfΣ.
  intros [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  econstructor; tea.
  - exact (wfl_of_plain wfpctx).
  - exact (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T ht => inst_conj_of ht)).
Qed.

Lemma cbt_of_plain {Γ ci p ps mdecl idecl ptm brs} :
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    ptm brs ->
  case_branch_typing
    (fun _ Ξ => All_local_env (lift_typing1 inst_conj') Ξ)
    (fun (_ : global_env_ext) Ξ t T => inst_conj' Ξ t T)
    Σ Γ ci p ps mdecl idecl ptm brs.
Proof using wfΣ.
  intros [wfbrs Hbrs]. constructor; [exact wfbrs|].
  eapply All2i_impl; [exact Hbrs|].
  intros i cdecl br (eqbctx & wfbrctx & hbod & hbty).
  split; [exact eqbctx|].
  split; [exact (wfl_of_plain wfbrctx)|].
  split; [exact (inst_conj_of hbod)|exact (inst_conj_of hbty)].
Qed.

(* ------------------------------------------------------------------------ *)
(** ** Going under a binder                                                   *)
(* ------------------------------------------------------------------------ *)

Lemma conv_subst_Up_gen {Γ Γ' Δ Δ' σ σ' d} (h : conv_subst Γ Γ' σ σ' Δ Δ') :
  wf_local Σ (Δ ,, map_decl (inst σ) d) ->
  (forall x decl, nth_error (Γ ,, d) x = Some decl ->
     @cumulSpec0 cf typing Σ (Δ ,, map_decl (inst σ) d) Conv ((⇑ σ) x) ((⇑ σ') x)
       (((lift0 (S x)) (decl_type decl)).[⇑ σ])).
Proof using wfΣ.
  intros hΔ.
  assert (hclΔ : is_closed_context Δ)
    by exact (wf_local_closed_context (Σ := Σ) (All_local_env_tip hΔ).1).
  assert (hrel : Σ ;;; Δ ,, map_decl (inst σ) d |- tRel 0
                   : lift0 1 (decl_type d).[σ]).
  { eapply meta_conv; [econstructor; [exact hΔ|reflexivity]|].
    destruct d as [? [] ?]; reflexivity. }
  intros [|n] decl e.
  - cbn in e. noconf e. cbn.
    match goal with |- @cumulSpec0 _ _ _ _ _ _ _ ?T => set (T0 := T) end.
    assert (eT : T0 = lift0 1 (decl_type d).[σ])
      by (subst T0; now autorewrite with sigma).
    rw eT. exact (cumul_Refl typing Σ _ Conv _ _ hrel).
  - cbn in e. sigma.
    pose proof (hc := cs_conv h _ _ e).
    pose proof (hw := weakening_cumulSpec0_0 (Σ := Σ) (Γ' := [map_decl (inst σ) d])
                        hΔ hclΔ hc).
    cbn in hw. sigma in hw. exact hw.
Qed.

(** The context relation, extended by an assumption whose two instances are
    related.  The conversion is the induction hypothesis at the domain; the
    typing of the primed domain at [Δ] is [cs_prime]. *)
Lemma cs_cc_vass {Γ Γ' Δ Δ' σ σ'} (h : conv_subst Γ Γ' σ σ' Δ Δ') {na : aname} {A s} :
  Σ ;;; Γ |- A : tSort s ->
  @cumulSpec0 cf typing Σ Δ Conv A.[σ] A.[σ'] (tSort s) ->
  cumul_ctx Σ (Δ ,, vass na s A.[σ]) (Δ' ,, vass na s A.[σ']).
Proof using wfΣ.
  intros hA hconv.
  constructor; [exact (cs_cc h)|].
  eapply all_decls_alpha_vass; [reflexivity|reflexivity|].
  split; [|exact (cs_prime h hA)].
  exact (cumul_Sym typing Σ Δ _ A.[σ'] A.[σ] (tSort s)
           (cumul_Sym typing Σ Δ Conv A.[σ] A.[σ'] (tSort s) hconv)).
Qed.

(** The record, carried under an assumption. *)
Lemma conv_subst_Up {Γ Γ' Δ Δ' σ σ'} (h : conv_subst Γ Γ' σ σ' Δ Δ')
    {na : aname} {A s} :
  lift_typing1 (typing Σ) Γ (j_vass_s na A s) ->
  Σ ;;; Γ |- A : tSort s ->
  @cumulSpec0 cf typing Σ Δ Conv A.[σ] A.[σ'] (tSort s) ->
  conv_subst (Γ ,, vass na s A) (Γ' ,, vass na s A) (⇑ σ) (⇑ σ')
    (Δ ,, vass na s A.[σ]) (Δ' ,, vass na s A.[σ']).
Proof using wfΣ.
  intros hj hA hconv.
  pose proof (hj' := cs_src_lt h hj).
  pose proof (hA' := cs_src_typing h hA).
  assert (w1 : wf_local Σ (Δ ,, vass na s A.[σ])).
  { constructor; [exact (cs_wf h)|].
    exact (lt_sc_inst (j := j_vass_s na A s) hj (cs_wf h) (cs_left h)). }
  assert (w2 : wf_local Σ (Δ' ,, vass na s A.[σ'])).
  { constructor; [exact (cs_wf' h)|].
    exact (lt_sc_inst (j := j_vass_s na A s) hj' (cs_wf' h) (cs_right h)). }
  assert (w0 : wf_local Σ (Γ' ,, vass na s A))
    by (constructor; [exact (cs_srcwf h)|exact hj']).
  refine {| cs_wf := w1 ; cs_wf' := w2 ; cs_srcwf := w0 |}.
  - exact (well_subst_Up (Σ := Σ) w1 (cs_left h)).
  - exact (well_subst_Up (Σ := Σ) w2 (cs_right h)).
  - exact (cs_cc_vass h hA hconv).
  - constructor; [exact (cs_src h)|].
    eapply all_decls_alpha_vass; [reflexivity|apply compare_sort_refl|].
    split; [|exact hA'].
    exact (cumul_Refl typing Σ Γ' _ A (tSort s) hA').
  - exact (conv_subst_Up_gen (d := vass na s A) h w1).
Qed.

(** And under a definition.  This is the case that refuted the single-target
    designs: here [σ'] is a [well_subst] into its OWN extension, which
    [well_subst_Up'] builds, and no [usubst] is asked of it in the other. *)
Lemma conv_subst_Up' {Γ Γ' Δ Δ' σ σ'} (h : conv_subst Γ Γ' σ σ' Δ Δ')
    {na : aname} {b B s} :
  lift_typing1 (typing Σ) Γ (Judge (Some b) B (Some s) (Some na.(binder_relevance))) ->
  Σ ;;; Γ |- B : tSort s ->
  Σ ;;; Γ |- b : B ->
  @cumulSpec0 cf typing Σ Δ Conv B.[σ] B.[σ'] (tSort s) ->
  @cumulSpec0 cf typing Σ Δ Conv b.[σ] b.[σ'] B.[σ] ->
  conv_subst (Γ ,, vdef na s b B) (Γ' ,, vdef na s b B) (⇑ σ) (⇑ σ')
    (Δ ,, vdef na s b.[σ] B.[σ]) (Δ' ,, vdef na s b.[σ'] B.[σ']).
Proof using wfΣ.
  intros hj hB hb hconvB hconvb.
  pose proof (hj' := cs_src_lt h hj).
  pose proof (hB' := cs_src_typing h hB).
  pose proof (hb'0 := cs_src_typing h hb).
  assert (w1 : wf_local Σ (Δ ,, vdef na s b.[σ] B.[σ])).
  { constructor; [exact (cs_wf h)|].
    exact (lt_sc_inst (j := Judge (Some b) B (Some s) (Some na.(binder_relevance)))
             hj (cs_wf h) (cs_left h)). }
  assert (w2 : wf_local Σ (Δ' ,, vdef na s b.[σ'] B.[σ'])).
  { constructor; [exact (cs_wf' h)|].
    exact (lt_sc_inst (j := Judge (Some b) B (Some s) (Some na.(binder_relevance)))
             hj' (cs_wf' h) (cs_right h)). }
  assert (w0 : wf_local Σ (Γ' ,, vdef na s b B))
    by (constructor; [exact (cs_srcwf h)|exact hj']).
  assert (hBs : Σ ;;; Δ |- B.[σ] : tSort s)
    by exact (type_inst (wfΣ := wfΣ) (cs_wf h) (cs_left h) hB).
  assert (hb' : Σ ;;; Δ |- b.[σ'] : B.[σ]).
  { eapply type_Cumul; [exact (cs_prime h hb)|exact hBs|].
    exact (cumul_Sym typing Σ Δ _ B.[σ] B.[σ'] (tSort s) hconvB). }
  refine {| cs_wf := w1 ; cs_wf' := w2 ; cs_srcwf := w0 |}.
  - exact (well_subst_Up' (Σ := Σ) w1 (cs_left h)).
  - exact (well_subst_Up' (Σ := Σ) w2 (cs_right h)).
  - constructor; [exact (cs_cc h)|].
    eapply all_decls_alpha_vdef; [reflexivity|apply compare_sort_refl| |].
    + split; [|exact hb']. exact hconvb.
    + split; [|exact (cs_prime h hB)].
      exact (cumul_Sym typing Σ Δ _ B.[σ'] B.[σ] (tSort s)
               (cumul_Sym typing Σ Δ Conv B.[σ] B.[σ'] (tSort s) hconvB)).
  - constructor; [exact (cs_src h)|].
    eapply all_decls_alpha_vdef; [reflexivity|apply compare_sort_refl| |].
    + split; [|exact hb'0]. exact (cumul_Refl typing Σ Γ' Conv b B hb'0).
    + split; [|exact hB']. exact (cumul_Refl typing Σ Γ' _ B (tSort s) hB').
  - exact (conv_subst_Up_gen (d := vdef na s b B) h w1).
Qed.

(** Pointwise equality of the two substitutions.  The [⇑^0] and [⇑^(S n)]
    of [conv_subst_app] below are only pointwise equal to what the binder
    lemmas produce, so the record has to travel across that equality. *)
Lemma conv_subst_ext {Γ Γ' Δ Δ' σ σ' τ τ'} :
  σ ≐1 τ -> σ' ≐1 τ' ->
  conv_subst Γ Γ' σ σ' Δ Δ' -> conv_subst Γ Γ' τ τ' Δ Δ'.
Proof using wfΣ.
  intros e e' h.
  refine {| cs_wf := cs_wf h ; cs_wf' := cs_wf' h ; cs_srcwf := cs_srcwf h ;
            cs_cc := cs_cc h ; cs_src := cs_src h |}.
  - exact (well_subst_ext Σ Δ σ τ Γ (cs_left h) e).
  - exact (well_subst_ext Σ Δ' σ' τ' Γ' (cs_right h) e').
  - intros x decl hx.
    rw -(e x) -(e' x) -(inst_ext _ _ e ((lift0 (S x)) (decl_type decl))).
    exact (cs_conv h x decl hx).
Qed.

(** The record under a whole context extension.  This is [conv_subst_Up] and
    [conv_subst_Up'] iterated, and it is what the [tCase] and [tFix] cases of
    the induction need: their premises are stated in [Γ] extended by the
    predicate, branch and fix contexts. *)
Lemma conv_subst_app {Γ Γ' Ξ Δ Δ' σ σ'} (h : conv_subst Γ Γ' σ σ' Δ Δ') :
  All_local_env (lift_typing1 sc_conj) (Γ ,,, Ξ) ->
  conv_subst (Γ ,,, Ξ) (Γ' ,,, Ξ) (⇑^#|Ξ| σ) (⇑^#|Ξ| σ')
    (Δ ,,, inst_context σ Ξ) (Δ' ,,, inst_context σ' Ξ).
Proof using wfΣ.
  intro w. apply All_local_env_app_inv in w as [_ w].
  induction w using All_local_rel_ind1.
  - cbn.
    eapply conv_subst_ext;
      [symmetry; exact (Upn_0 σ)|symmetry; exact (Upn_0 σ')|exact h].
  - rename X into hd. rw !inst_context_snoc.
    (* the declaration records its sort, and [wf_local] types it AT that sort,
       so the judgement the extension asks for is the one in hand *)
    destruct decl as [na [b|] A ds]; cbn in hd |- *.
    + destruct hd as [hb (s & hA & e & rA)]; cbn in hb, hA, e; subst s.
      assert (hj : lift_typing1 (typing Σ) (Γ ,,, Δ0)
                     (Judge (Some b) A (Some ds) (Some na.(binder_relevance)))).
      { split; [exact hb.1|]. exists ds. split; [exact hA.1|].
        split; [reflexivity|exact rA]. }
      eapply conv_subst_ext;
        [symmetry; exact (Upn_S σ #|Δ0|)|symmetry; exact (Upn_S σ' #|Δ0|)|].
      exact (conv_subst_Up' IHw hj hA.1 hb.1
               (hA.2 _ _ _ _ _ IHw) (hb.2 _ _ _ _ _ IHw)).
    + destruct hd as [_ (s & hA & e & rA)]; cbn in hA, e; subst s.
      assert (hj : lift_typing1 (typing Σ) (Γ ,,, Δ0) (j_vass_s na A ds)).
      { split; [exact tt|]. exists ds. split; [exact hA.1|].
        split; [reflexivity|exact rA]. }
      eapply conv_subst_ext;
        [symmetry; exact (Upn_S σ #|Δ0|)|symmetry; exact (Upn_S σ' #|Δ0|)|].
      exact (conv_subst_Up IHw hj hA.1 (hA.2 _ _ _ _ _ IHw)).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The induction                                                         *)
(* ------------------------------------------------------------------------ *)

Lemma typing_subst_congr_all :
  (forall Γ t A, Σ ;;; Γ |- t : A -> sc_pred Γ t A)
  × (forall Γ pb t u A, @cumulSpec0 cf typing Σ Γ pb t u A -> sc_cumul_pred Γ pb t u A).
Proof using All.
  apply (typing_cumulSpec0_ind Σ sc_pred sc_cumul_pred).

  (* T1. type_Rel: the hypothesis relating the two substitutions, consumed. *)
  - intros Γ n decl wfΓ isdecl Γ' Δ Δ' σ σ' h.
    cbn. exact (cs_conv h n decl isdecl).

  (* T2. type_Sort: both sides are the same closed sort. *)
  - intros Γ s wfΓ ws Γ' Δ Δ' σ σ' h.
    cbn. apply cumul_Refl. exact (type_Sort Σ Δ s (cs_wf h) ws).

  (* T3. type_Prod *)
  - intros Γ na A B s1 s2 X hB ihB Γ' Δ Δ' σ σ' h.
    pose proof (hA := lt_sc_typing (s := s1) X).
    pose proof (hconvA := lt_sc_pred (s := s1) X _ _ _ _ _ h).
    sigma. eapply cumul_Prod.
    + reflexivity.
    + apply compare_sort_refl.
    + exact (typing_wf_sort wfΣ hA).
    + apply compare_sort_refl.
    + exact (typing_wf_sort wfΣ hB).
    + exact (lt_sc_inst (j := j_vass_s na A s1) (lt_fst X) (cs_wf h) (cs_left h)).
    + exact hconvA.
    + exact (ihB _ _ _ _ _ (conv_subst_Up h (lt_fst X) hA hconvA)).

  (* T4. type_Lambda.  [cumul_Lambda] sorts the codomain, which validity
     supplies; the sort of the domain is read off the judgement. *)
  - intros Γ na A t B sA sB X hB ihB ht iht Γ' Δ Δ' σ σ' h.
    destruct X as [_ (s0 & hA & e0 & rA)]. cbn in hA, e0. subst s0.
    assert (hjAs : lift_typing1 (typing Σ) Γ (j_vass_s na A sA)).
    { split; [exact tt|]. exists sA. split; [exact hA.1|]. split; [reflexivity|exact rA]. }
    pose proof (hconvA := hA.2 _ _ _ _ _ h). cbn in hconvA.
    pose proof (hjAi := lt_sc_inst (j := j_vass_s na A sA) hjAs (cs_wf h) (cs_left h)).
    assert (wext : wf_local Σ (Δ ,, vass na sA A.[σ]))
      by (constructor; [exact (cs_wf h)|exact hjAi]).
    pose proof (hup := conv_subst_Up h hjAs hA.1 hconvA).
    sigma. eapply cumul_Lambda.
    + reflexivity.
    + apply compare_sort_refl.
    + exact (typing_wf_sort wfΣ hA.1).
    + apply compare_sort_refl.
    + exact (typing_wf_sort wfΣ hB).
    + exact hjAi.
    + exact hconvA.
    (* the codomain is COMPARED, which is the induction hypothesis for it *)
    + exact (ihB _ _ _ _ _ hup).
    + exact (iht _ _ _ _ _ hup).

  (* T5. type_LetIn.  [conv_subst_Up'] is what makes this case go through:
     each substitution is a [well_subst] into its OWN [vdef] extension.  The
     body's type is an annotation on the node, so the two substitutions move it
     too and [cumul_LetIn] compares the two copies; that comparison is the
     induction hypothesis for the sorting premise [type_LetIn] carries. *)
  - intros Γ na b B t A sB sA X hA ihA ht iht Γ' Δ Δ' σ σ' h.
    destruct X as [hb (s0 & hB & e0 & rB)]. cbn in hb, hB, e0. subst s0.
    assert (hjBs : lift_typing1 (typing Σ) Γ
                     (Judge (Some b) B (Some sB) (Some na.(binder_relevance)))).
    { split; [exact hb.1|]. exists sB. split; [exact hB.1|].
      split; [reflexivity|exact rB]. }
    pose proof (hconvB := hB.2 _ _ _ _ _ h). cbn in hconvB.
    pose proof (hconvb := hb.2 _ _ _ _ _ h).
    pose proof (hup := conv_subst_Up' h hjBs hB.1 hb.1 hconvB hconvb).
    sigma. eapply cumul_LetIn.
    + reflexivity.
    + apply compare_sort_refl.
    + exact (typing_wf_sort wfΣ hB.1).
    + exact (lt_sc_inst hjBs (cs_wf h) (cs_left h)).
    + exact hconvb.
    + exact hconvB.
    + exact (ihA _ _ _ _ _ hup).
    + exact (iht _ _ _ _ _ hup).

  (* T6. type_App.  [cumul_App] mirrors [type_App] premise for premise, the
     two sortings becoming conversions, so each one is the induction hypothesis
     for the matching premise.  The conclusion type matches after [sigma] turns
     [up 1] into [⇑]. *)
  - intros Γ t na A B sA sB u X hB ihB ht iht hu ihu Γ' Δ Δ' σ σ' h.
    pose proof (hA := lt_sc_typing (s := sA) X).
    pose proof (hconvA := lt_sc_pred (s := sA) X _ _ _ _ _ h).
    pose proof (hup := conv_subst_Up h (lt_fst X) hA hconvA).
    (* the node's codomain and the conclusion type must be the SAME term, and
       [inst] leaves [up 1] on the former where [sigma] put [⇑] on the latter *)
    cbn. sigma. rw !inst_up_Up. eapply cumul_App.
    + reflexivity.
    + apply compare_sort_refl.
    + exact (typing_wf_sort wfΣ hA).
    + apply compare_sort_refl.
    + exact (typing_wf_sort wfΣ hB).
    + exact (lt_sc_inst (j := j_vass_s na A sA) (lt_fst X) (cs_wf h) (cs_left h)).
    + exact hconvA.
    + exact (ihB _ _ _ _ _ hup).
    + specialize (iht _ _ _ _ _ h). cbn in iht. rw inst_up_Up in iht. exact iht.
    + exact (ihu _ _ _ _ _ h).

  (* T7. type_Const: the subject is closed, so both instances are the same
     term and reflexivity at the instantiated type closes it. *)
  - intros Γ cst u decl wfΓ isdecl hcons Γ' Δ Δ' σ σ' h.
    apply cumul_Refl.
    exact (type_inst (wfΣ := wfΣ) (cs_wf h) (cs_left h)
             (type_Const Σ Γ cst u decl (wfl_fst wfΓ) isdecl hcons)).

  (* T8. type_Ind.  A SATURATED node, so the substitution moves its arguments
     and the two sides are not the same term: this is [cumul_Ind], at one
     instance, with the node's one-sided walk turned into the two-sided one.
     The node's type is the declared sort and the telescope the walk runs down
     is the declaration's, so the substitution leaves both alone. *)
  - intros Γ ind u args mdecl idecl wfΓ isdecl hcons ind_inst Γ' Δ Δ' σ σ' h.
    cbn. eapply cumul_Ind;
      [exact (cs_wf h)|exact isdecl|exact hcons|exact hcons|reflexivity|].
    revert ind_inst. rw /ind_telescope.
    rw -{2}[subst_instance _ _](inst_closedn_ctx σ 0).
    { pose proof (declared_inductive_closed_pars_indices isdecl).
      now rw closedn_subst_instance_context. }
    rw inst_context_telescope inst_telescope_upn0.
    intro c. refine (cumul_ctx_inst_of_ctx_inst (f := inst σ) (g := inst σ')
                       c _ eq_refl (inst_telescope_cons σ)
                       (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
    intros t T Ht. exact (Ht.2 _ _ _ _ _ h).

  (* T9. type_Construct.  As T8, the node's type being a function of its
     arguments rather than a sort. *)
  - intros Γ ind i u args mdecl idecl cdecl wfΓ isdecl hcons ctxi
      Γ' Δ Δ' σ σ' h.
    assert (hlen : #|args| = context_assumptions (cstr_telescope ind mdecl cdecl u)).
    { rw (ctx_inst_length ctxi). now rw context_assumptions_rev. }
    rw (inst_cstr_node_type σ isdecl hlen). cbn.
    eapply cumul_Construct;
      [exact (cs_wf h)|exact isdecl|exact hcons|exact hcons|reflexivity|].
    revert ctxi.
    rw -{2}[cstr_telescope _ _ _ _](inst_closedn_ctx σ 0).
    { rw /cstr_telescope closedn_ctx_app. apply/andP; split.
      - rw closedn_subst_instance_context.
        exact (declared_inductive_closed_params isdecl).
      - rw closedn_subst_instance_context. len.
        exact (declared_constructor_closed_args isdecl). }
    rw inst_context_telescope inst_telescope_upn0.
    intro c. refine (cumul_ctx_inst_of_ctx_inst (f := inst σ) (g := inst σ')
                       c _ eq_refl (inst_telescope_cons σ)
                       (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
    intros t T Ht. exact (Ht.2 _ _ _ _ _ h).

  (** Align the two presentations of case predicate contexts. *)
  - intros Γ ci p c brs indices ps mdecl idecl predctx ptm isdecl Hpret IHpret
      Hc IHc Hside Hbrty Hres IHres Γ' Δ Δ' σ σ' h.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    pose proof Hbrty as Hbrty0. destruct Hbrty0 as [wfbrs Hbrs].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    assert (epctx : inst_context σ (case_predicate_context ci.(ci_ind) mdecl idecl p)
                  = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ p))
      by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
    assert (epctx' : inst_context σ' (case_predicate_context ci.(ci_ind) mdecl idecl p)
                   = case_predicate_context ci.(ci_ind) mdecl idecl (inst_predicate σ' p))
      by exact (inst_case_predicate_context (Σ := Σ) isdecl wfp).
    assert (hpeq : case_predicate_context ci.(ci_ind) mdecl idecl p
                 = PCUICCases.inst_case_predicate_context p)
      by exact (case_predicate_context_eq conv_pctx).
    (* the openness facts the syntactic lemmas ask for *)
    assert (wfΓ : wf_local Σ Γ)
      by exact (fst (All_local_env_app_inv (wfl_fst wfpctx))).
    assert (hΓcl : is_closed_context Γ) by exact (wf_local_closed_context wfΓ).
    assert (hpars : forallb (on_free_vars (shiftnP #|Γ| xpred0)) p.(pparams)).
    { apply All_forallb. eapply All_impl; [exact (All_app (ctx_inst_All ind_inst)).1|].
      intros a Ha. exact (subject_is_open_term Ha.π2.1). }
    destruct (case_open_facts_typing hΓcl isdecl Hpret
                (csc_strip_inst (csc_to_inst Hside))
                (cbt_strip_inst (cbt_to_inst Hbrty)) hpars)
      as [hpctx hpreturn hbrsf hptm].
    assert (hbrof : All (fun br =>
              on_free_vars_ctx (closedP #|p.(pparams)| xpredT) br.(bcontext)) brs).
    { eapply All_impl; [exact hbrsf|]. intros br hb. move/andP: hb => [] h1 _.
      now rw test_context_k_closed_on_free_vars_ctx in h1. }
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    (* the premises, moved to the PRIMED source context *)
    destruct (context_cumulativity_wf_local (cs_src h) (cs_srcwf h) (wfl_fst wfpctx))
      as [wfpctxS ccS].
    pose proof (HpretS := context_cumulativity_typing ccS wfpctxS Hpret).
    pose proof (HsideS := csc_cumul_ctx (csc_strip_inst (csc_to_inst Hside))
                            (cs_src h) (cs_srcwf h)).
    pose proof (HbrtyS := cbt_cumul_ctx (cbt_strip_inst (cbt_to_inst Hbrty))
                            (cs_src h) (cs_srcwf h)).
    (* the predicate context under the two substitutions *)
    pose proof (hpc := conv_subst_app (Ξ := predctx) h wfpctx).
    pose proof (wfpctxL := cs_wf hpc).
    pose proof (wfpctxR' := cs_wf' hpc).
    destruct (context_cumulativity_wf_local (cs_cc h) (cs_wf h) wfpctxR')
      as [wfpctxR ccP].
    pose proof Hside as [_ _ _ _ _ _ _ _ _ _ eidx].
    rw -eidx in ind_inst.
    (* Parameters and indices, out of the [ctx_inst], as the two-sided walk
       along the declared telescope the rule now asks for. *)
    pose proof (hpty := cumul_ctx_inst_of_ctx_inst
                  (f := inst σ) (g := inst σ')
                  (Q := fun Ξ => @cumulSpec0 cf typing Σ Ξ Conv)
                  ind_inst
                  (fun t T Ht => Ht.2 _ _ _ _ _ h)
                  eq_refl (inst_telescope_cons σ)
                  (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
    rw -inst_context_telescope in hpty.
    assert (etel : inst_context σ
                     ((ind_params mdecl ,,, ind_indices idecl : context)@[p.(puinst)])
                 = (ind_params mdecl ,,, ind_indices idecl : context)@[p.(puinst)]).
    { rw -(inst_context_ext _ _ (Upn_0 σ) _ _ eq_refl).
      apply inst_closedn_ctx.
      pose proof (declared_inductive_closed_pars_indices isdecl).
      now rw closedn_subst_instance_context. }
    rw etel !map_app in hpty.
    (* the branches, out of the [All2i] *)
    pose proof (Hbrs2 := All2i_All_mix_right hbrof Hbrs).
    destruct (all3_of_all2i (f := inst_branch σ) (g := inst_branch σ')
                (R := cumul_branch
                        (fun Ξ t v A => @cumulSpec0 cf typing Σ Ξ Conv t v A)
                        Δ (inst_predicate σ p))
                Hbrs2
                ltac:(intros i cdecl br ((eqbctx & wfbrctx & hbod & hbty) & hof);
                      pose proof (hb := hbod.2 _ _ _ _ _ (conv_subst_app h wfbrctx));
                      rw case_branch_type_fst in hb;
                      rw (case_branch_context_eq (p := p) eqbctx) in hb;
                      rw inst_case_branch_context_length in hb;
                      eexists; split; [reflexivity|];
                      rw (inst_case_branch_context_inst σ p br hof);
                      cbn; rw !inst_up_Upn; exact hb))
      as [btys hbtys].
    (* the goal, reshaped exactly as the instantiation lemma reshapes it: the
       type of a match applies the motive to a COMPUTED spine *)
    simpl.
    rw /predctx (inst_case_type (ci := ci) σ isdecl wfp).
    rw -/predctx.
    eapply cumul_Case.
    + exact isdecl.
    + reflexivity.
    + rw -epctx.
      cbn. rw inst_up_Upn. relativize (⇑^#|p.(pcontext)| σ).
      1: exact (type_inst (wfΣ := wfΣ) wfpctxL (cs_left hpc) Hpret).
      rw /predctx case_predicate_context_length //.
    + exact (csc_inst isdecl (csc_to_inst Hside) (cs_wf h) (cs_left h)).
    + exact (cbt_inst isdecl wfp (cbt_to_inst Hbrty) (cs_wf h) (cs_left h)).
    + rw -/predctx -(inst_case_type (ci := ci) σ isdecl wfp).
      exact (type_inst (wfΣ := wfΣ) (cs_wf h) (cs_left h) Hres).
    + (* the mirror of the return type judgement, at [σ'] *)
      rw -epctx'.
      cbn. rw inst_up_Upn. relativize (⇑^#|p.(pcontext)| σ').
      1: exact (context_cumulativity_typing ccP wfpctxR
                  (type_inst (wfΣ := wfΣ) wfpctxR' (cs_right hpc) HpretS)).
      rw /predctx case_predicate_context_length //.
    + exact (csc_cumul_ctx
               (csc_inst isdecl (csc_of_plain HsideS) (cs_wf' h) (cs_right h))
               (cs_cc h) (cs_wf h)).
    + exact (cbt_cumul_ctx
               (cbt_inst isdecl wfp (cbt_of_plain HbrtyS) (cs_wf' h) (cs_right h))
               (cs_cc h) (cs_wf h)).
    + (* cumul_predicate *)
      refine (hpty, (_, (_, _))).
      * reflexivity.
      * reflexivity.
      * pose proof (hpeq2 := case_predicate_context_eq (ci := ci.(ci_ind))
                               (mdecl := mdecl) (idecl := idecl) (p := p) conv_pctx).
        assert (hpctxof : on_free_vars_ctx (closedP #|p.(pparams)| xpredT) p.(pcontext))
          by now rw test_context_k_closed_on_free_vars_ctx in hpctx.
        pose proof (hr := IHpret _ _ _ _ _ hpc).
        rw /predctx in hr. cbn in hr.
        rw (case_predicate_context_length (ci := ci) wfp) in hr.
        rw hpeq2 in hr.
        rw -(inst_case_predicate_context_inst σ p hpctxof) in hr.
        cbn. rw !inst_up_Upn. exact hr.
    + specialize (IHc _ _ _ _ _ h).
      rw /= map_app in IHc. exact IHc.
    + exact hbtys.
    + assert (Hcase : Σ ;;; Γ |- tCase ci p c brs : case_type predctx p indices c).
      { eapply type_Case.
        - exact isdecl.
        - exact Hpret.
        - exact Hc.
        - exact (csc_strip_inst (csc_to_inst Hside)).
        - exact (cbt_strip_inst (cbt_to_inst Hbrty)).
        - exact Hres. }
      rw -/predctx -(inst_case_type (ci := ci) σ isdecl wfp).
      eapply type_Cumul with
        (A := (case_type predctx p indices c).[σ']) (s := ps).
      * exact (cs_prime h Hcase).
      * exact (type_inst (wfΣ := wfΣ) (cs_wf h) (cs_left h) Hres).
      * exact (cumul_Sym typing Σ Δ Conv _ _ _ (IHres _ _ _ _ _ h)).

  (* T11. type_Proj.  The conclusion type commutes with either substitution
     because the declaration's projection type is closed; the rule's own sort
     premise is transported by the same equation. *)
  - intros Γ pr c u mdecl idecl cdecl pdecl args sp isdecl cu hc ihc e hpars hs
      ihs hcompat Γ' Δ Δ' σ σ' h.
    pose proof (isdecl' := isdecl).
    pose proof (isdecl0 := isdecl).
    eapply declared_projection_closed_type in isdecl'.
    assert (e0 : forall τ, (subst0 (c :: List.rev args) (proj_type pdecl)@[u]).[τ]
               = subst0 (c.[τ] :: List.rev (map (inst τ) args))
                   (proj_type pdecl)@[u]).
    { intro τ. rw inst_subst0. cbn. rw map_rev. f_equal.
      rw inst_closed. 2: reflexivity.
      rw closedn_subst_instance.
      rw List.length_rev. rw e. assumption. }
    cbn. rw (e0 σ). eapply cumul_Proj.
    + exact isdecl.
    + apply compare_sort_refl.
    + exact (typing_wf_sort wfΣ hs).
    + (* the two sides record the SAME instance here, so its comparison is
         reflexivity and its consistency is the typing rule's own premise *)
      apply cmp_universe_instance_refl; intro x; reflexivity.
    + exact cu.
    + exact cu.
    + rw length_map. assumption.
    + pose proof (hi := type_inst (wfΣ := wfΣ) (cs_wf h) (cs_left h) hs).
      cbn in hi. rw (e0 σ) in hi. exact hi.
    + (* the node's parameters, walked down the DECLARED ones, which are closed
         and so are left alone by either substitution *)
      revert hpars.
      rw -{2}[subst_instance _ _](inst_closedn_ctx σ 0).
      { rw closedn_subst_instance_context.
        exact (declared_inductive_closed_params (proj1 (proj1 isdecl0))). }
      rw inst_context_telescope inst_telescope_upn0.
      intro c0. refine (cumul_ctx_inst_of_ctx_inst (f := inst σ) (g := inst σ')
                          c0 _ eq_refl (inst_telescope_cons σ)
                          (fun a Ξ => inst_subst_telescope σ [a] Ξ)).
      intros t T Ht. exact (Ht.2 _ _ _ _ _ h).
    + specialize (ihc _ _ _ _ _ h). cbn in ihc.
      exact ihc.
    + exact hcompat.

  (* T12. type_Fix.  [cumul_Fix] types both mfixpoints in [Δ]; the primed
     premises are established at [Δ'] by ordinary substitution and moved over
     by [context_cumulativity_typing], and the pointwise congruence is the
     induction hypotheses at [conv_subst_app] of the fix context. *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix
      Γ' Δ Δ' σ σ' h.
    pose proof (hfc := conv_subst_app (Ξ := fix_context mfix) h wffixctx).
    pose proof (wfcL := cs_wf hfc).
    pose proof (wfcR' := cs_wf' hfc).
    destruct (context_cumulativity_wf_local (cs_cc h) (cs_wf h) wfcR') as [wfcR ccR].
    assert (hsubL : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                      ⊢ up #|mfix| σ : Γ ,,, fix_context mfix).
    { rw -(fix_context_length mfix).
      exact (well_subst_app_up (Σ := Σ) (wfΣ := wfΣ) wfcL (cs_left h)). }
    assert (hsubR : Σ ;;; Δ' ,,, inst_context σ' (fix_context mfix)
                      ⊢ up #|mfix| σ' : Γ' ,,, fix_context mfix).
    { rw -(fix_context_length mfix).
      exact (well_subst_app_up (Σ := Σ) (wfΣ := wfΣ) wfcR' (cs_right h)). }
    destruct (context_cumulativity_wf_local (cs_src h) (cs_srcwf h)
                (wfl_fst wffixctx)) as [wffixS ccS].
    cbn.
    change ((dtype decl).[σ])
      with (dtype (map_def (inst σ) (inst (up #|mfix| σ)) decl)).
    eapply cumul_Fix.
    + rw nth_error_map hdecl //.
    + exact (cs_wf h).
    + exact (fix_guard_inst _ _ _ _ _ (cs_left h) guard).
    + eapply fix_guard_context_cumulativity;
        [exact (cumul_ctx_pb_undec (cs_cc h))|].
      eapply fix_guard_inst; [exact (cs_right h)|].
      eapply fix_guard_context_cumulativity;
        [exact (cumul_ctx_pb_undec (cs_src h))|exact guard].
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hmfixt
               (fun t T ht _ => type_inst (wfΣ := wfΣ) (cs_wf h) (cs_left h) ht)
               (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hmfixb|].
      intros x Hx. unfold on_def_body in *.
      rw fix_context_length length_map /=. rw inst_fix_context_up.
      relativize (lift0 _ _).
      1: exact (lt_sc_inst (lt_fst Hx) wfcL hsubL).
      len. rw lift0_inst. now sigma.
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hmfixt
               (fun t T ht _ => cs_prime h ht) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hmfixb|].
      intros x Hx. unfold on_def_body in *.
      rw fix_context_length length_map /=. rw inst_fix_context_up.
      relativize (lift0 _ _).
      1: exact (lift_typing_impl
                  (lt_sc_inst (lift_typing_impl (lt_fst Hx)
                     (fun t T ht => context_cumulativity_typing ccS wffixS ht))
                     wfcR' hsubR)
                  (fun t T ht => context_cumulativity_typing ccR wfcR ht)).
      len. rw lift0_inst. now sigma.
    + now eapply inst_wf_fixpoint.
    + now eapply inst_wf_fixpoint.
    + unfold cumul_mfixpoint. apply All2_map.
      eapply All_All2; [exact (All_prod _ _ _ _ hmfixt hmfixb)|].
      intros d [Hdt Hdb]. unfold on_def_type, on_def_body in Hdt, Hdb.
      destruct Hdt as [_ (sd & hdt & edt & _)]; cbn in hdt, edt. subst sd.
      repeat split.
      * exact (hdt.2 _ _ _ _ _ h).
      * rw inst_fix_context_up.
        pose proof (hb := lt_term_pred Hdb _ _ _ _ _ hfc). cbn in hb.
        rw fix_context_length in hb.
        cbn [dbody dtype map_def]. rw !inst_up_Upn.
        relativize (lift0 _ _); [exact hb|].
        len. rw lift0_inst. now sigma.
      (* the recorded sort is untouched by the substitution, and the
         congruence now COMPARES it *)
      * reflexivity.

  (* T13. type_CoFix.  As T12. *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix
      Γ' Δ Δ' σ σ' h.
    pose proof (hfc := conv_subst_app (Ξ := fix_context mfix) h wffixctx).
    pose proof (wfcL := cs_wf hfc).
    pose proof (wfcR' := cs_wf' hfc).
    destruct (context_cumulativity_wf_local (cs_cc h) (cs_wf h) wfcR') as [wfcR ccR].
    assert (hsubL : Σ ;;; Δ ,,, inst_context σ (fix_context mfix)
                      ⊢ up #|mfix| σ : Γ ,,, fix_context mfix).
    { rw -(fix_context_length mfix).
      exact (well_subst_app_up (Σ := Σ) (wfΣ := wfΣ) wfcL (cs_left h)). }
    assert (hsubR : Σ ;;; Δ' ,,, inst_context σ' (fix_context mfix)
                      ⊢ up #|mfix| σ' : Γ' ,,, fix_context mfix).
    { rw -(fix_context_length mfix).
      exact (well_subst_app_up (Σ := Σ) (wfΣ := wfΣ) wfcR' (cs_right h)). }
    destruct (context_cumulativity_wf_local (cs_src h) (cs_srcwf h)
                (wfl_fst wffixctx)) as [wffixS ccS].
    cbn.
    change ((dtype decl).[σ])
      with (dtype (map_def (inst σ) (inst (up #|mfix| σ)) decl)).
    eapply cumul_CoFix.
    + rw nth_error_map hdecl //.
    + exact (cs_wf h).
    + exact (cofix_guard_inst _ _ _ _ _ (cs_left h) guard).
    + eapply cofix_guard_context_cumulativity;
        [exact (cumul_ctx_pb_undec (cs_cc h))|].
      eapply cofix_guard_inst; [exact (cs_right h)|].
      eapply cofix_guard_context_cumulativity;
        [exact (cumul_ctx_pb_undec (cs_src h))|exact guard].
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hmfixt
               (fun t T ht _ => type_inst (wfΣ := wfΣ) (cs_wf h) (cs_left h) ht)
               (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hmfixb|].
      intros x Hx. unfold on_def_body in *.
      rw fix_context_length length_map /=. rw inst_fix_context_up.
      relativize (lift0 _ _).
      1: exact (lt_sc_inst (lt_fst Hx) wfcL hsubL).
      len. rw lift0_inst. now sigma.
    + exact (all_on_def_type_conj_map Σ _ (Δ := Δ) hmfixt
               (fun t T ht _ => cs_prime h ht) (fun _ => eq_refl)).
    + apply All_map. eapply All_impl; [exact hmfixb|].
      intros x Hx. unfold on_def_body in *.
      rw fix_context_length length_map /=. rw inst_fix_context_up.
      relativize (lift0 _ _).
      1: exact (lift_typing_impl
                  (lt_sc_inst (lift_typing_impl (lt_fst Hx)
                     (fun t T ht => context_cumulativity_typing ccS wffixS ht))
                     wfcR' hsubR)
                  (fun t T ht => context_cumulativity_typing ccR wfcR ht)).
      len. rw lift0_inst. now sigma.
    + now eapply inst_wf_cofixpoint.
    + now eapply inst_wf_cofixpoint.
    + unfold cumul_mfixpoint. apply All2_map.
      eapply All_All2; [exact (All_prod _ _ _ _ hmfixt hmfixb)|].
      intros d [Hdt Hdb]. unfold on_def_type, on_def_body in Hdt, Hdb.
      destruct Hdt as [_ (sd & hdt & edt & _)]; cbn in hdt, edt. subst sd.
      repeat split.
      * exact (hdt.2 _ _ _ _ _ h).
      * rw inst_fix_context_up.
        pose proof (hb := lt_term_pred Hdb _ _ _ _ _ hfc). cbn in hb.
        rw fix_context_length in hb.
        cbn [dbody dtype map_def]. rw !inst_up_Upn.
        relativize (lift0 _ _); [exact hb|].
        len. rw lift0_inst. now sigma.
      (* the recorded sort is untouched by the substitution, and the
         congruence now COMPARES it *)
      * reflexivity.

  (* T14. type_Cumul *)
  - intros Γ t A B s ht iht hB ihB cum _ Γ' Δ Δ' σ σ' h.
    eapply cumul_Cumul with (A := A.[σ]) (s := s).
    + exact (iht _ _ _ _ _ h).
    + exact (type_inst (wfΣ := wfΣ) (cs_wf h) (cs_left h) hB).
    + exact (cumulSpec0_inst (wfΣ := wfΣ) (cs_wf h) (cs_left h)
               (wf_local_closed_context (typing_wf_local ht)) cum).

  (* the 29 conversion cases: the motive is [unit] *)
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
Qed.

(** The congruence itself, as it will be used: a term typed in [Γ] is
    converted to itself along any two substitutions related by [conv_subst].
    This is the multi-hole generalisation of (G4) [conv_subst0], which is the
    one-hole case, and it is what [branch_spine_subst_stmt] waits on. *)
Theorem typing_subst_congr {Γ t A} :
  Σ ;;; Γ |- t : A ->
  forall Γ' Δ Δ' σ σ', conv_subst Γ Γ' σ σ' Δ Δ' ->
    @cumulSpec0 cf typing Σ Δ Conv t.[σ] t.[σ'] A.[σ].
Proof using All.
  intro ht. exact (fst typing_subst_congr_all _ _ _ ht).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The list form                                                          *)
(*                                                                            *)
(*  Every consumer of the congruence has a [subslet], not a sigma             *)
(*  substitution: the constructor spine, the case's parameters and the        *)
(*  projection's telescope all arrive as LISTS.  [conv_subslet] is the pair   *)
(*  of related [subslet]s, mirroring [PCUICSubslet.subslet] constructor for   *)
(*  constructor, and it turns into a [conv_subst] by [subslet_well_subst].    *)
(* ------------------------------------------------------------------------ *)

Inductive conv_subslet (Γ : context) : list term -> list term -> context -> Type :=
| conv_subslet_nil : conv_subslet Γ [] [] []
| conv_subslet_ass Δ s s' (na : aname) sT T a a' :
    conv_subslet Γ s s' Δ ->
    Σ ;;; Γ |- a : subst0 s T ->
    Σ ;;; Γ |- a' : subst0 s' T ->
    @cumulSpec0 cf typing Σ Γ Conv a a' (subst0 s T) ->
    conv_subslet Γ (a :: s) (a' :: s') (Δ ,, vass na sT T)
| conv_subslet_def Δ s s' (na : aname) sT T b :
    conv_subslet Γ s s' Δ ->
    Σ ;;; Γ |- subst0 s b : subst0 s T ->
    Σ ;;; Γ |- subst0 s' b : subst0 s' T ->
    @cumulSpec0 cf typing Σ Γ Conv (subst0 s b) (subst0 s' b) (subst0 s T) ->
    conv_subslet Γ (subst0 s b :: s) (subst0 s' b :: s') (Δ ,, vdef na sT b T).
Derive Signature for conv_subslet.

(** Shifting past the head of a substitution list; definitional, and stated
    because [sigma] leaves the composition in this form. *)
Lemma shift_subst_consn_cons (a : term) (l : list term) :
  ↑^1 ∘s ((a :: l) ⋅n ids) ≐1 l ⋅n ids.
Proof using Type. intro i. reflexivity. Qed.

Lemma conv_subslet_left {Γ s s' Δ} : conv_subslet Γ s s' Δ -> subslet Σ Γ s Δ.
Proof using Type. induction 1; constructor; assumption. Qed.

Lemma conv_subslet_right {Γ s s' Δ} : conv_subslet Γ s s' Δ -> subslet Σ Γ s' Δ.
Proof using Type. induction 1; constructor; assumption. Qed.

(** The pointwise clause, at the type [well_subst] prescribes. *)
Lemma conv_subslet_nth {Γ s s' Δ} (h : conv_subslet Γ s s' Δ) :
  forall x decl, nth_error Δ x = Some decl ->
    @cumulSpec0 cf typing Σ Γ Conv ((s ⋅n ids) x) ((s' ⋅n ids) x)
      (((lift0 (S x)) (decl_type decl)).[s ⋅n ids]).
Proof using Type.
  induction h as [|Δ s s' na sT T a a' h ih hty hty' hconv
                  |Δ s s' na sT T b h ih hty hty' hconv];
    intros x decl hnth.
  - destruct x; discriminate hnth.
  - destruct x as [|x]; cbn in hnth.
    + noconf hnth. cbn. sigma.
      rw subst0_inst in hconv. exact hconv.
    + cbn. sigma.
      pose proof (hx := ih x decl hnth). sigma in hx. exact hx.
  - destruct x as [|x]; cbn in hnth.
    + noconf hnth. cbn. rw !subst0_inst. sigma.
      rw !subst0_inst in hconv. sigma in hconv. exact hconv.
    + cbn. sigma.
      pose proof (hx := ih x decl hnth). sigma in hx. exact hx.
Qed.

Lemma conv_subslet_conv_subst {Γ Δ s s'} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Δ) -> conv_subslet Γ s s' Δ ->
  conv_subst (Γ ,,, Δ) (Γ ,,, Δ) (s ⋅n ids) (s' ⋅n ids) Γ Γ.
Proof using wfΣ.
  intros wfΓ wfΓΔ h.
  assert (hlen : #|s| = #|Δ|) by exact (subslet_length (conv_subslet_left h)).
  assert (hlen' : #|s'| = #|Δ|) by exact (subslet_length (conv_subslet_right h)).
  assert (hL : well_subst Σ (Γ ,,, Δ) (s ⋅n ids) Γ).
  { pose proof (hw := subslet_well_subst (Δ := []) (conv_subslet_left h) wfΓ).
    cbn in hw. eapply well_subst_ext; [exact hw|]. now rw Upn_0. }
  assert (hR : well_subst Σ (Γ ,,, Δ) (s' ⋅n ids) Γ).
  { pose proof (hw := subslet_well_subst (Δ := []) (conv_subslet_right h) wfΓ).
    cbn in hw. eapply well_subst_ext; [exact hw|]. now rw Upn_0. }
  refine {| cs_wf := wfΓ ; cs_wf' := wfΓ ; cs_srcwf := wfΓΔ ;
            cs_left := hL ; cs_right := hR |}.
  - exact (cumul_ctx_pb_refl wfΓ).
  - exact (cumul_ctx_pb_refl wfΓΔ).
  - intros x decl hnth.
    destruct (le_lt_dec #|Δ| x) as [hge|hlt]; cycle 1.
    + rw nth_error_app_context_lt in hnth; [exact hlt|].
      exact (conv_subslet_nth h x decl hnth).
    + assert (e : (s' ⋅n ids) x = (s ⋅n ids) x).
      { rw (subst_consn_ge (l := s')); [lia|].
        rw (subst_consn_ge (l := s)); [lia|].
        now rw hlen hlen'. }
      rw e. apply cumul_Refl. exact (fst hL x decl hnth).
Qed.

(** Substituting a conversion by a related substitution list, the form the
    transport below wants. *)
Lemma conv_subslet_subst_conv {Γ Ξ s pb t u A} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ) -> subslet Σ Γ s Ξ ->
  @cumulSpec0 cf typing Σ (Γ ,,, Ξ) pb t u A ->
  @cumulSpec0 cf typing Σ Γ pb (subst0 s t) (subst0 s u) (subst0 s A).
Proof using wfΣ.
  intros wfΓ wfΞ hs h.
  assert (hw : well_subst Σ (Γ ,,, Ξ) (s ⋅n ids) Γ).
  { pose proof (hw := subslet_well_subst (Δ := []) hs wfΓ).
    cbn in hw. eapply well_subst_ext; [exact hw|]. exact (Upn_0 _). }
  pose proof (hi := cumulSpec0_inst (wfΣ := wfΣ) wfΓ hw
                      (wf_local_closed_context wfΞ) h).
  rw !subst0_inst. exact hi.
Qed.

(* Transport substitution relations between convertible assumption contexts.
   For contexts with definitions, the substitution entries must also change.
   The weakening helper below inserts a closed context on the left, where
   lifting is the identity. *)
Lemma cumulSpec0_weaken_ctx {Γ Ξ pb M N A} :
  wf_local Σ Γ -> wf_local Σ Ξ ->
  closedn #|Ξ| M -> closedn #|Ξ| N -> closedn #|Ξ| A ->
  @cumulSpec0 cf typing Σ Ξ pb M N A ->
  @cumulSpec0 cf typing Σ (Γ ,,, Ξ) pb M N A.
Proof using wfΣ.
  intros wfΓ wfΞ hM hN hA h.
  assert (hclΞ : closedn_ctx 0 Ξ) by exact (closed_wf_local wfΣ wfΞ).
  pose proof (X := weakening_cumulSpec0 (Σ := Σ) (Γ := []) (Γ' := Ξ) (Γ'' := Γ)
                     (pb := pb) (M := M) (N := N) (A := A)).
  rw !app_context_nil_l in X.
  forward X by exact wfΓ.
  forward X by exact (wf_local_closed_context wfΞ).
  specialize (X h).
  rw (closed_ctx_lift #|Γ| 0 Ξ hclΞ) in X.
  rw !(lift_closed #|Γ| #|Ξ|) in X; [exact hM|exact hN|exact hA|].
  exact X.
Qed.

(** Weakening a [wf_local] by a context on the left, the same way. *)
Lemma wf_local_weaken {Γ Ξ} :
  wf_local Σ Γ -> wf_local Σ Ξ -> wf_local Σ (Γ ,,, Ξ).
Proof using wfΣ.
  intros wfΓ wfΞ.
  pose proof (X := weakening_wf_local (Σ := Σ) (Γ := []) (Γ' := Ξ) (Γ'' := Γ)).
  rw !app_context_nil_l in X.
  specialize (X wfΞ wfΓ).
  rw (closed_ctx_lift #|Γ| 0 Ξ (closed_wf_local wfΣ wfΞ)) in X. exact X.
Qed.

(** The per-declaration relation.  Unlike [PCUICContextConversionTyp.cumul_typed]
    it carries the typing of BOTH sides, because the transport retypes the
    entries in both directions and [type_Cumul] wants the two at one sort. *)
Definition conv_typed2 (Γ' : context) (pb : conv_pb) (t u A : term) : Type :=
  ((@cumulSpec0 cf typing Σ Γ' pb t u A) × (Σ ;;; Γ' |- t : A))
  × (Σ ;;; Γ' |- u : A).

Definition conv_ctx_rel (Γ : context) (Ξ0 Ξ1 : context) : Type :=
  (* This file's own relation keeps a declaration's sort FIXED: the two
     contexts it relates are two instances of one telescope, so the recorded
     sorts are literally the same term, and the substitution lemmas below read
     the sort off one side. *)
  All2_fold (fun Ξ0r _ =>
    All_decls_alpha_pb Conv eq (conv_typed2 (Γ ,,, Ξ0r))) Ξ0 Ξ1.

(** Inversion at an assumption, with names of our own: [depelim] renames the
    substitution lists and the proof below has to refer to them. *)
Lemma conv_subslet_ass_inv {Γ ss ss' Ξ} {na : aname} {sT T} :
  conv_subslet Γ ss ss' (Ξ ,, vass na sT T) ->
  ∑ a a' s0 s0', (ss = a :: s0) × (ss' = a' :: s0')
    × conv_subslet Γ s0 s0' Ξ
    × (Σ ;;; Γ |- a : subst0 s0 T) × (Σ ;;; Γ |- a' : subst0 s0' T)
    × (@cumulSpec0 cf typing Σ Γ Conv a a' (subst0 s0 T)).
Proof using Type.
  intro h. depelim h. eexists _, _, _, _.
  split; [reflexivity|]. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

Lemma conv_subslet_conv_ctx {Γ} (Ξ0 Ξ1 : context) {ss ss'} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ0) -> assumption_context Ξ0 ->
  conv_ctx_rel Γ Ξ0 Ξ1 ->
  conv_subslet Γ ss ss' Ξ1 -> conv_subslet Γ ss ss' Ξ0.
Proof using wfΣ.
  intros wfΓ wfΞ hass hrel. revert ss ss' wfΞ hass.
  induction hrel as [|d0 d1 Ξ0 Ξ1 hrel ih hd];
    intros ss ss' wfΞ hass h.
  - depelim h. constructor.
  - depelim hd.
    2:{ exfalso. depelim hass. }
    destruct (conv_subslet_ass_inv h)
      as (a & a' & ss0 & ss0' & -> & -> & hrest & hty0 & hty1 & hconv).
    destruct eqt as [[hTconv hTl0] hTr0].
    destruct (All_local_env_tip wfΞ) as [wfΞ0 _].
    assert (hass0 : assumption_context Ξ0) by (now depelim hass).
    pose proof (ih' := ih _ _ wfΞ0 hass0 hrest).
    assert (hsl : subslet Σ Γ ss0 Ξ0) by exact (conv_subslet_left ih').
    assert (hsr : subslet Σ Γ ss0' Ξ0) by exact (conv_subslet_right ih').
    assert (hc : @cumulSpec0 cf typing Σ Γ Conv (subst0 ss0 t) (subst0 ss0 t')
                   (tSort s))
      by exact (conv_subslet_subst_conv wfΓ wfΞ0 hsl hTconv).
    assert (hc' : @cumulSpec0 cf typing Σ Γ Conv (subst0 ss0' t) (subst0 ss0' t')
                    (tSort s))
      by exact (conv_subslet_subst_conv wfΓ wfΞ0 hsr hTconv).
    assert (hTl : Σ ;;; Γ |- subst0 ss0 t : tSort s)
      by exact (substitution (Δ := []) hsl hTl0).
    assert (hTr : Σ ;;; Γ |- subst0 ss0' t : tSort s)
      by exact (substitution (Δ := []) hsr hTl0).
    assert (ecl : @cumulSpec0 cf typing Σ Γ Conv (subst0 ss0 t') (subst0 ss0 t)
                    (tSort s)) by (eapply cumul_Sym; exact hc).
    assert (ecr : @cumulSpec0 cf typing Σ Γ Conv (subst0 ss0' t') (subst0 ss0' t)
                    (tSort s)) by (eapply cumul_Sym; exact hc').
    refine (conv_subslet_ass Γ Ξ0 ss0 ss0' na s t a a' ih' _ _ _).
    + exact (type_Cumul Σ Γ _ (subst0 ss0 t') (subst0 ss0 t) s hty0 hTl ecl).
    + exact (type_Cumul Σ Γ _ (subst0 ss0' t') (subst0 ss0' t) s hty1 hTr ecr).
    + eapply cumul_Cumul; [exact hconv|exact hTl|exact ecl].
Qed.


(** The congruence in the form every consumer has it: two related substitution
    LISTS, and the conclusion in terms of [subst0].  This is the shape
    [branch_spine_subst_stmt], the projection telescope and the case's
    parameters all want. *)
Theorem typing_subst_congr_list {Γ Δ s s' u A} :
  wf_local Σ Γ -> conv_subslet Γ s s' Δ ->
  Σ ;;; Γ ,,, Δ |- u : A ->
  @cumulSpec0 cf typing Σ Γ Conv (subst0 s u) (subst0 s' u) (subst0 s A).
Proof using All.
  intros wfΓ h hu.
  pose proof (hc := typing_subst_congr hu _ _ _ _ _
                      (conv_subslet_conv_subst wfΓ (typing_wf_local hu) h)).
  rw !subst0_inst. exact hc.
Qed.

(** (G4), the ONE-hole case: a substitution list of length one.  It used to be
    proved on its own, by exposing the substitution as a beta redex and using
    [cumul_App]; as a corollary it costs nothing, and in particular it does not
    need [wf_sort] of the codomain's sort, which [type_Sort] would have asked
    for and which only [PCUICWfUniverses.v] supplies. *)
Corollary conv_subst0 {Γ} {na : aname} {A B sA s u u'} :
  Σ ;;; Γ ,, vass na sA A |- B : tSort s ->
  Σ ;;; Γ |- u : A ->
  Σ ;;; Γ |- u' : A ->
  @cumulSpec0 cf typing Σ Γ Conv u u' A ->
  @cumulSpec0 cf typing Σ Γ Conv (B {0 := u}) (B {0 := u'}) (tSort s).
Proof using All.
  intros hB hu hu' hc.
  pose proof (wfΓ := fst (All_local_env_tip (typing_wf_local hB))).
  assert (hsl : conv_subslet Γ [u] [u'] [vass na sA A]).
  { refine (conv_subslet_ass Γ [] [] [] na sA A u u' (conv_subslet_nil Γ) _ _ _);
      rw subst_empty; assumption. }
  exact (typing_subst_congr_list wfΓ hsl hB).
Qed.

(** Reflexivity: a substitution is related to itself. *)
Lemma conv_subslet_refl {Γ s Ξ} : subslet Σ Γ s Ξ -> conv_subslet Γ s s Ξ.
Proof using Type.
  induction 1 as [|Ξ s0 na sT t T h ih hty|Ξ s0 na sT t T h ih hty].
  - constructor.
  - exact (conv_subslet_ass Γ Ξ s0 s0 na sT T t t ih hty hty
             (cumul_Refl typing Σ Γ Conv t (subst0 s0 T) hty)).
  - exact (conv_subslet_def Γ Ξ s0 s0 na sT T t ih hty hty
             (cumul_Refl typing Σ Γ Conv (subst0 s0 t) (subst0 s0 T) hty)).
Qed.

(** Splitting off the OUTER half.  The parameters of an inductive sit outside
    its indices, so this is how the relation between two full spines gives the
    relation between their parameter halves.  Only this direction is
    available: the inner half's primed entries are typed against the UNPRIMED
    outer substitution, which is not what a [conv_subslet] over the inner
    context alone would say. *)
Lemma conv_subslet_skipn {Γ ss ss'} (Ξ Ξ' : context) :
  conv_subslet Γ ss ss' (Ξ ,,, Ξ') ->
  conv_subslet Γ (skipn #|Ξ'| ss) (skipn #|Ξ'| ss') Ξ.
Proof using Type.
  induction Ξ' as [|d Ξ' ih] in ss, ss' |- *; cbn; intro h.
  - exact h.
  - depelim h; cbn; now apply ih.
Qed.

(** Transitivity.  This is the composition the conversion CHAIN needs: a chain
    relates its two ends through intermediate spines, and each consecutive
    pair is a [conv_subslet], so what is missing to collapse the chain into a
    single relation is exactly this.  The two conversions to be composed sit
    at DIFFERENT types, [subst0 s0 T] and [subst0 s1 T], and what moves the
    second to the first is [typing_subst_congr_list] on [T] itself: the
    congruence is spent here, not on the entries. *)
Lemma conv_subslet_trans {Γ s0 s1 s2 Ξ} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ) ->
  conv_subslet Γ s0 s1 Ξ -> conv_subslet Γ s1 s2 Ξ -> conv_subslet Γ s0 s2 Ξ.
Proof using All.
  intros wfΓ wfΞ h1. revert wfΞ s2.
  induction h1 as [|Ξ s0 s1 na sd T a a' h1 ih hty0 hty1 hconv
                   |Ξ s0 s1 na sd T b h1 ih hty0 hty1 hconv];
    intros wfΞ s2 h2; depelim h2.
  - constructor.
  - (* an assumption *)
    destruct (All_local_env_tip wfΞ) as [wfΞ0 hj].
    destruct hj as (_ & sT & hT & _). cbn in hT.
    assert (hcl : is_closed_context Γ) by exact (wf_local_closed_context wfΓ).
    assert (hT0 : Σ ;;; Γ |- subst0 s0 T : tSort sT)
      by exact (substitution (Δ := []) (conv_subslet_left h1) hT).
    assert (hmove : @cumulSpec0 cf typing Σ Γ Conv (subst0 s0 T) (subst0 s1 T) (tSort sT)).
    { pose proof (hh := typing_subst_congr_list wfΓ h1 hT). cbn in hh. exact hh. }
    refine (conv_subslet_ass Γ Ξ s0 _ na sd T a _ (ih wfΞ0 _ h2) hty0 _ _).
    + exact t0.
    + eapply cumul_Trans; [exact hcl|exact hconv|].
      eapply cumul_Cumul; [exact c|exact hT0|].
      exact (cumul_Sym typing Σ Γ _ (subst0 s0 T) (subst0 s1 T) (tSort sT) hmove).
  - (* a definition *)
    destruct (All_local_env_tip wfΞ) as [wfΞ0 hj].
    destruct hj as (_ & sT & hT & _). cbn in hT.
    assert (hcl : is_closed_context Γ) by exact (wf_local_closed_context wfΓ).
    assert (hT0 : Σ ;;; Γ |- subst0 s0 T : tSort sT)
      by exact (substitution (Δ := []) (conv_subslet_left h1) hT).
    assert (hmove : @cumulSpec0 cf typing Σ Γ Conv (subst0 s0 T) (subst0 s1 T) (tSort sT)).
    { pose proof (hh := typing_subst_congr_list wfΓ h1 hT). cbn in hh. exact hh. }
    refine (conv_subslet_def Γ Ξ s0 _ na sd T b (ih wfΞ0 _ h2) hty0 _ _).
    + exact t0.
    + eapply cumul_Trans; [exact hcl|exact hconv|].
      eapply cumul_Cumul; [exact c|exact hT0|].
      exact (cumul_Sym typing Σ Γ _ (subst0 s0 T) (subst0 s1 T) (tSort sT) hmove).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The list form at TWO contexts                                         *)
(*                                                                          *)
(*  The branch context of a case is one declared context at the              *)
(*  CONSTRUCTOR's parameters and instance on one side and at the CASE's on   *)
(*  the other.  At a let its two bodies are then merely convertible, so the  *)
(*  two substitutions differ there and no single one serves both: that is    *)
(*  what [conv_subslet_conv_ctx]'s [assumption_context] hypothesis was       *)
(*  avoiding, and [usubst]'s let-preservation clause, which demands an       *)
(*  EQUALITY, is why it cannot be avoided at a fixed substitution.  The      *)
(*  answer is the same one the record already gives for its TARGETS: two     *)
(*  contexts, related by [cumul_ctx], one substitution each.                 *)
(* ------------------------------------------------------------------------ *)

Inductive conv_subslet2 (Γ : context)
  : list term -> list term -> context -> context -> Type :=
| conv_subslet2_nil : conv_subslet2 Γ [] [] [] []
| conv_subslet2_ass Δ Δ' s s' (na na' : aname) sT sT' T T' a a' :
    conv_subslet2 Γ s s' Δ Δ' ->
    Σ ;;; Γ |- a : subst0 s T ->
    Σ ;;; Γ |- a' : subst0 s' T' ->
    @cumulSpec0 cf typing Σ Γ Conv a a' (subst0 s T) ->
    conv_subslet2 Γ (a :: s) (a' :: s') (Δ ,, vass na sT T) (Δ' ,, vass na' sT' T')
| conv_subslet2_def Δ Δ' s s' (na na' : aname) sT sT' T T' b b' :
    conv_subslet2 Γ s s' Δ Δ' ->
    Σ ;;; Γ |- subst0 s b : subst0 s T ->
    Σ ;;; Γ |- subst0 s' b' : subst0 s' T' ->
    @cumulSpec0 cf typing Σ Γ Conv (subst0 s b) (subst0 s' b') (subst0 s T) ->
    conv_subslet2 Γ (subst0 s b :: s) (subst0 s' b' :: s')
      (Δ ,, vdef na sT b T) (Δ' ,, vdef na' sT' b' T').
Derive Signature for conv_subslet2.

Lemma conv_subslet2_left {Γ s s' Δ Δ'} :
  conv_subslet2 Γ s s' Δ Δ' -> subslet Σ Γ s Δ.
Proof using Type. induction 1; constructor; assumption. Qed.

Lemma conv_subslet2_right {Γ s s' Δ Δ'} :
  conv_subslet2 Γ s s' Δ Δ' -> subslet Σ Γ s' Δ'.
Proof using Type. induction 1; constructor; assumption. Qed.

Lemma conv_subslet2_length {Γ s s' Δ Δ'} :
  conv_subslet2 Γ s s' Δ Δ' -> #|s| = #|s'|.
Proof using Type. induction 1; cbn; [reflexivity|now f_equal|now f_equal]. Qed.

Lemma conv_subslet2_nth {Γ s s' Δ Δ'} (h : conv_subslet2 Γ s s' Δ Δ') :
  forall x decl, nth_error Δ x = Some decl ->
    @cumulSpec0 cf typing Σ Γ Conv ((s ⋅n ids) x) ((s' ⋅n ids) x)
      (((lift0 (S x)) (decl_type decl)).[s ⋅n ids]).
Proof using Type.
  induction h as [|Δ Δ' s s' na na' sT sT' T T' a a' h ih hty hty' hconv
                  |Δ Δ' s s' na na' sT sT' T T' b b' h ih hty hty' hconv];
    intros x decl hnth.
  - destruct x; discriminate hnth.
  - destruct x as [|x]; cbn in hnth.
    + noconf hnth. cbn. sigma.
      rw subst0_inst in hconv. exact hconv.
    + cbn. sigma.
      pose proof (hx := ih x decl hnth). sigma in hx. exact hx.
  - destruct x as [|x]; cbn in hnth.
    + noconf hnth. cbn. rw !subst0_inst. sigma.
      rw !subst0_inst in hconv. sigma in hconv. exact hconv.
    + cbn. sigma.
      pose proof (hx := ih x decl hnth). sigma in hx. exact hx.
Qed.

Lemma conv_subslet2_conv_subst {Γ Δ Δ' s s'} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Δ) -> wf_local Σ (Γ ,,, Δ') ->
  cumul_ctx Σ (Γ ,,, Δ') (Γ ,,, Δ) ->
  conv_subslet2 Γ s s' Δ Δ' ->
  conv_subst (Γ ,,, Δ) (Γ ,,, Δ') (s ⋅n ids) (s' ⋅n ids) Γ Γ.
Proof using wfΣ.
  intros wfΓ wfΔ wfΔ' hcc h.
  assert (hlen : #|s| = #|Δ|) by exact (subslet_length (conv_subslet2_left h)).
  assert (hlen' : #|s'| = #|s|) by (symmetry; exact (conv_subslet2_length h)).
  assert (hL : well_subst Σ (Γ ,,, Δ) (s ⋅n ids) Γ).
  { pose proof (hw := subslet_well_subst (Δ := []) (conv_subslet2_left h) wfΓ).
    cbn in hw. eapply well_subst_ext; [exact hw|]. exact (Upn_0 _). }
  assert (hR : well_subst Σ (Γ ,,, Δ') (s' ⋅n ids) Γ).
  { pose proof (hw := subslet_well_subst (Δ := []) (conv_subslet2_right h) wfΓ).
    cbn in hw. eapply well_subst_ext; [exact hw|]. exact (Upn_0 _). }
  refine {| cs_wf := wfΓ ; cs_wf' := wfΓ ; cs_srcwf := wfΔ' ;
            cs_left := hL ; cs_right := hR |}.
  - exact (cumul_ctx_pb_refl wfΓ).
  - exact hcc.
  - intros x decl hnth.
    destruct (le_lt_dec #|Δ| x) as [hge|hlt]; cycle 1.
    + rw nth_error_app_context_lt in hnth; [exact hlt|].
      exact (conv_subslet2_nth h x decl hnth).
    + assert (e : (s' ⋅n ids) x = (s ⋅n ids) x).
      { rw (subst_consn_ge (l := s')); [lia|].
        rw (subst_consn_ge (l := s)); [lia|].
        now rw hlen'. }
      rw e. apply cumul_Refl. exact (fst hL x decl hnth).
Qed.

(** The congruence at two contexts: the branch context at the constructor's
    parameters and instance against the same at the case's. *)
Theorem typing_subst_congr_list2 {Γ Δ Δ' s s' u A} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Δ') ->
  cumul_ctx Σ (Γ ,,, Δ') (Γ ,,, Δ) ->
  conv_subslet2 Γ s s' Δ Δ' ->
  Σ ;;; Γ ,,, Δ |- u : A ->
  @cumulSpec0 cf typing Σ Γ Conv (subst0 s u) (subst0 s' u) (subst0 s A).
Proof using All.
  intros wfΓ wfΔ' hcc h hu.
  pose proof (hc := typing_subst_congr hu _ _ _ _ _
                      (conv_subslet2_conv_subst wfΓ (typing_wf_local hu) wfΔ'
                         hcc h)).
  rw !subst0_inst. exact hc.
Qed.

(** Inversions with names of our own, as for [conv_subslet_ass_inv]. *)
Lemma context_subst_ass_inv {Ξ args ss} {na : aname} {sT T} :
  context_subst (Ξ ,, vass na sT T) args ss ->
  ∑ a args0 s0, (args = args0 ++ [a]) × (ss = a :: s0)
                × context_subst Ξ args0 s0.
Proof using Type.
  intro h. depelim h. eexists _, _, _.
  split; [reflexivity|]. split; [reflexivity|]. assumption.
Qed.

Lemma context_subst_def_inv {Ξ args ss} {na : aname} {sT b T} :
  context_subst (Ξ ,, vdef na sT b T) args ss ->
  ∑ s0, (ss = subst0 s0 b :: s0) × context_subst Ξ args s0.
Proof using Type.
  intro h. depelim h. eexists _. split; [reflexivity|]. assumption.
Qed.

Lemma subslet_ass_inv {Γ ss Ξ} {na : aname} {sT T a} :
  subslet Σ Γ (a :: ss) (Ξ ,, vass na sT T) ->
  subslet Σ Γ ss Ξ × (Σ ;;; Γ |- a : subst0 ss T).
Proof using Type. intro h. depelim h. now split. Qed.

Lemma subslet_def_inv {Γ ss Ξ} {na : aname} {sT b T x} :
  subslet Σ Γ (x :: ss) (Ξ ,, vdef na sT b T) ->
  subslet Σ Γ ss Ξ × (Σ ;;; Γ |- subst0 ss b : subst0 ss T).
Proof using Type. intro h. depelim h. now split. Qed.

(** Two convertible contexts instantiated by the SAME arguments give two
    related substitution lists.  This is what [conv_subslet_conv_ctx] does for
    assumption contexts, without the restriction: at a let the two entries are
    the two BODIES substituted, which differ, and that is exactly what
    [conv_subslet2] allows and [conv_subslet] does not. *)
Lemma conv_subslet2_of_ctx_rel {Γ} (Ξ0 Ξ1 : context) :
  wf_local Σ Γ ->
  conv_ctx_rel Γ Ξ0 Ξ1 ->
  wf_local Σ (Γ ,,, Ξ0) -> wf_local Σ (Γ ,,, Ξ1) ->
  cumul_ctx Σ (Γ ,,, Ξ1) (Γ ,,, Ξ0) ->
  forall args ss0 ss1,
    context_subst Ξ0 args ss0 -> context_subst Ξ1 args ss1 ->
    subslet Σ Γ ss0 Ξ0 ->
    conv_subslet2 Γ ss0 ss1 Ξ0 Ξ1.
Proof using All.
  intros wfΓ hrel.
  assert (hcl : is_closed_context Γ) by exact (wf_local_closed_context wfΓ).
  induction hrel as [|d0 d1 Ξ0 Ξ1 hrel ih hd];
    intros wf0 wf1 hcc args ss0 ss1 hcs0 hcs1 hsub.
  - depelim hcs0. depelim hcs1. constructor.
  - destruct (All_local_env_tip wf0) as [wf0' _].
    destruct (All_local_env_tip wf1) as [wf1' _].
    pose proof (hcc' := hcc). depelim hcc'.
    depelim hd.
    + (* an assumption *)
      destruct (context_subst_ass_inv hcs0) as (a & args0 & s00 & e0 & -> & hcs0').
      destruct (context_subst_ass_inv hcs1) as (a1 & args1 & s10 & e1 & -> & hcs1').
      destruct (app_inj_tail _ _ _ _ (eq_trans (eq_sym e0) e1)) as [ea eb].
      subst args1 a1.
      destruct (subslet_ass_inv hsub) as [hsub0 hty0].
      destruct eqt as [[hTconv hTl] hTr].
      pose proof (ih' := ih wf0' wf1' hcc' _ _ _ hcs0' hcs1' hsub0).
      assert (hsub1 : subslet Σ Γ s10 Ξ1) by exact (conv_subslet2_right ih').
      assert (hc0 : @cumulSpec0 cf typing Σ Γ Conv (subst0 s00 t) (subst0 s00 t')
                      (tSort s))
        by exact (conv_subslet_subst_conv wfΓ wf0' hsub0 hTconv).
      assert (hc1 : @cumulSpec0 cf typing Σ Γ Conv (subst0 s00 t') (subst0 s10 t')
                      (tSort s))
        by exact (typing_subst_congr_list2 wfΓ wf1' hcc' ih' hTr).
      assert (hTr1 : Σ ;;; Γ |- subst0 s10 t' : tSort s)
        by exact (substitution (Δ := []) hsub1
                    (context_cumulativity_typing hcc' wf1' hTr)).
      assert (hc : @cumulSpec0 cf typing Σ Γ Conv (subst0 s00 t) (subst0 s10 t')
                     (tSort s)).
      { eapply cumul_Trans; [exact hcl| |].
        - eapply cumul_Sym. eapply cumul_Sym. exact hc0.
        - eapply cumul_Sym. eapply cumul_Sym. exact hc1. }
      refine (conv_subslet2_ass Γ Ξ0 Ξ1 s00 s10 na na' _ _ t t' a a ih' hty0 _ _).
      * exact (type_Cumul Σ Γ a (subst0 s00 t) (subst0 s10 t') s hty0 hTr1 hc).
      * exact (cumul_Refl typing Σ Γ Conv a (subst0 s00 t) hty0).
    + (* a definition *)
      destruct (context_subst_def_inv hcs0) as (s00 & -> & hcs0').
      destruct (context_subst_def_inv hcs1) as (s10 & -> & hcs1').
      destruct (subslet_def_inv hsub) as [hsub0 hty0].
      destruct eqt as [[hTconv hTl] hTr].
      destruct eqb as [[hbconv hbl] hbr].
      pose proof (ih' := ih wf0' wf1' hcc' _ _ _ hcs0' hcs1' hsub0).
      assert (hsub1 : subslet Σ Γ s10 Ξ1) by exact (conv_subslet2_right ih').
      assert (hbr1 : Σ ;;; Γ |- subst0 s10 b' : subst0 s10 t')
        by exact (substitution (Δ := []) hsub1
                    (context_cumulativity_typing hcc' wf1'
                       (type_Cumul Σ (Γ ,,, Ξ0) b' t t' s hbr hTr
                          (cumul_Sym typing Σ (Γ ,,, Ξ0) Conv t' t (tSort s)
                             (cumul_Sym typing Σ (Γ ,,, Ξ0) Conv t t' (tSort s)
                                hTconv))))).
      assert (hc0 : @cumulSpec0 cf typing Σ Γ Conv (subst0 s00 b) (subst0 s00 b')
                      (subst0 s00 t))
        by exact (conv_subslet_subst_conv wfΓ wf0' hsub0 hbconv).
      assert (hc1 : @cumulSpec0 cf typing Σ Γ Conv (subst0 s00 b') (subst0 s10 b')
                      (subst0 s00 t))
        by exact (typing_subst_congr_list2 wfΓ wf1' hcc' ih' hbr).
      refine (conv_subslet2_def Γ Ξ0 Ξ1 s00 s10 na na' _ _ t t' b b' ih' hty0 hbr1 _).
      eapply cumul_Trans; [exact hcl|exact hc0|exact hc1].
Qed.

(* Extend related substitutions by two convertible contexts. [conv_ctx_rel]
   supplies context conversion in both directions; the reverse direction
   first transports conversions to the other prefix. *)
Lemma conv_ctx_rel_cumul_ctx {Γ Ξ0 Ξ1} :
  conv_ctx_rel Γ Ξ0 Ξ1 -> cumul_ctx Σ (Γ ,,, Ξ0) (Γ ,,, Ξ1) ->
  cumul_ctx Σ (Γ ,,, Ξ0) (Γ ,,, Ξ1).
Proof using Type. now intros _ h. Qed.

Lemma conv_subst_Up2 {Γ Γ' Δ Δ' σ σ'} (h : conv_subst Γ Γ' σ σ' Δ Δ')
    {na na' : aname} {A A' s} :
  eq_binder_annot na na' ->
  lift_typing1 (typing Σ) Γ (j_vass_s na A s) ->
  lift_typing1 (typing Σ) Γ (j_vass_s na' A' s) ->
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ |- A' : tSort s ->
  @cumulSpec0 cf typing Σ Γ Conv A A' (tSort s) ->
  @cumulSpec0 cf typing Σ Δ Conv A.[σ] A'.[σ'] (tSort s) ->
  conv_subst (Γ ,, vass na s A) (Γ' ,, vass na' s A') (⇑ σ) (⇑ σ')
    (Δ ,, vass na s A.[σ]) (Δ' ,, vass na' s A'.[σ']).
Proof using wfΣ.
  intros eqna hj hj' hA hA' hsrc htgt.
  pose proof (hjp := cs_src_lt h hj').
  pose proof (hA'p := cs_src_typing h hA').
  assert (w1 : wf_local Σ (Δ ,, vass na s A.[σ])).
  { constructor; [exact (cs_wf h)|].
    exact (lt_sc_inst (j := j_vass_s na A s) hj (cs_wf h) (cs_left h)). }
  assert (w2 : wf_local Σ (Δ' ,, vass na' s A'.[σ'])).
  { constructor; [exact (cs_wf' h)|].
    exact (lt_sc_inst (j := j_vass_s na' A' s) hjp (cs_wf' h) (cs_right h)). }
  assert (w0 : wf_local Σ (Γ' ,, vass na' s A'))
    by (constructor; [exact (cs_srcwf h)|exact hjp]).
  refine {| cs_wf := w1 ; cs_wf' := w2 ; cs_srcwf := w0 |}.
  - exact (well_subst_Up (Σ := Σ) w1 (cs_left h)).
  - exact (well_subst_Up (Σ := Σ) w2 (cs_right h)).
  - constructor; [exact (cs_cc h)|].
    eapply all_decls_alpha_vass; [exact eqna|apply compare_sort_refl|].
    split; [|exact (cs_prime h hA')].
    eapply cumul_Sym. eapply cumul_Sym. exact htgt.
  - constructor; [exact (cs_src h)|].
    eapply all_decls_alpha_vass; [symmetry; exact eqna|apply compare_sort_refl|].
    split; [|exact (cs_src_typing h hA)].
    eapply cumul_Sym.
    exact (context_cumulativity_cumulSpec0 (cs_src h) (cs_srcwf h) hsrc).
  - exact (conv_subst_Up_gen (d := vass na s A) h w1).
Qed.

Lemma conv_subst_Up2' {Γ Γ' Δ Δ' σ σ'} (h : conv_subst Γ Γ' σ σ' Δ Δ')
    {na na' : aname} {b b' B B' s} :
  eq_binder_annot na na' ->
  lift_typing1 (typing Σ) Γ (Judge (Some b) B (Some s) (Some na.(binder_relevance))) ->
  lift_typing1 (typing Σ) Γ (Judge (Some b') B' (Some s) (Some na'.(binder_relevance))) ->
  Σ ;;; Γ |- B : tSort s ->
  Σ ;;; Γ |- B' : tSort s ->
  @cumulSpec0 cf typing Σ Γ Conv B B' (tSort s) ->
  @cumulSpec0 cf typing Σ Γ Conv b b' B ->
  @cumulSpec0 cf typing Σ Δ Conv B.[σ] B'.[σ'] (tSort s) ->
  @cumulSpec0 cf typing Σ Δ Conv b.[σ] b'.[σ'] B.[σ] ->
  conv_subst (Γ ,, vdef na s b B) (Γ' ,, vdef na' s b' B') (⇑ σ) (⇑ σ')
    (Δ ,, vdef na s b.[σ] B.[σ]) (Δ' ,, vdef na' s b'.[σ'] B'.[σ']).
Proof using wfΣ.
  intros eqna hj hj' hB hB' hsrcB hsrcb htgtB htgtb.
  pose proof (hjp := cs_src_lt h hj').
  pose proof (hB'p := cs_src_typing h hB').
  pose proof (hBp := cs_src_typing h hB).
  assert (w1 : wf_local Σ (Δ ,, vdef na s b.[σ] B.[σ])).
  { constructor; [exact (cs_wf h)|].
    exact (lt_sc_inst (j := Judge (Some b) B (Some s) (Some na.(binder_relevance)))
             hj (cs_wf h) (cs_left h)). }
  assert (w2 : wf_local Σ (Δ' ,, vdef na' s b'.[σ'] B'.[σ'])).
  { constructor; [exact (cs_wf' h)|].
    exact (lt_sc_inst (j := Judge (Some b') B' (Some s) (Some na'.(binder_relevance)))
             hjp (cs_wf' h) (cs_right h)). }
  assert (w0 : wf_local Σ (Γ' ,, vdef na' s b' B'))
    by (constructor; [exact (cs_srcwf h)|exact hjp]).
  assert (hBs : Σ ;;; Δ |- B.[σ] : tSort s)
    by exact (type_inst (wfΣ := wfΣ) (cs_wf h) (cs_left h) hB).
  assert (hb' : Σ ;;; Δ |- b'.[σ'] : B.[σ]).
  { eapply type_Cumul; [exact (cs_prime h hj'.1)|exact hBs|].
    eapply cumul_Sym. exact htgtB. }
  (* the source relation, at the PRIMED source *)
  pose proof (hsrcBp := context_cumulativity_cumulSpec0 (cs_src h) (cs_srcwf h) hsrcB).
  pose proof (hsrcbp := context_cumulativity_cumulSpec0 (cs_src h) (cs_srcwf h) hsrcb).
  assert (hBB' : @cumulSpec0 cf typing Σ Γ' Conv B B' (tSort s))
    by (eapply cumul_Sym; eapply cumul_Sym; exact hsrcBp).
  assert (hbB' : Σ ;;; Γ' |- b : B')
    by exact (type_Cumul Σ Γ' b B B' s (cs_src_typing h hj.1) hB'p hBB').
  refine {| cs_wf := w1 ; cs_wf' := w2 ; cs_srcwf := w0 |}.
  - exact (well_subst_Up' (Σ := Σ) w1 (cs_left h)).
  - exact (well_subst_Up' (Σ := Σ) w2 (cs_right h)).
  - constructor; [exact (cs_cc h)|].
    eapply all_decls_alpha_vdef; [exact eqna|apply compare_sort_refl| |].
    + split; [exact htgtb|exact hb'].
    + split; [|exact (cs_prime h hB')].
      eapply cumul_Sym. eapply cumul_Sym. exact htgtB.
  - constructor; [exact (cs_src h)|].
    eapply all_decls_alpha_vdef; [symmetry; exact eqna|apply compare_sort_refl| |].
    + split; [|exact hbB'].
      eapply cumul_Cumul; [|exact hB'p|exact hBB'].
      eapply cumul_Sym. exact hsrcbp.
    + split; [|exact hBp].
      eapply cumul_Sym. exact hsrcBp.
  - exact (conv_subst_Up_gen (d := vdef na s b B) h w1).
Qed.

Lemma lt_cumul_ctx {Γ Γ' j} :
  cumul_ctx Σ Γ' Γ -> wf_local Σ Γ' ->
  lift_typing1 (typing Σ) Γ j -> lift_typing1 (typing Σ) Γ' j.
Proof using wfΣ.
  intros hc w X. eapply lift_typing_impl; [exact X|].
  intros t T ht. exact (context_cumulativity_typing hc w ht).
Qed.

Lemma conv_ctx_rel_to_cumul_ctx {Γ Ξ0 Ξ1} :
  wf_local Σ Γ -> conv_ctx_rel Γ Ξ0 Ξ1 -> cumul_ctx Σ (Γ ,,, Ξ0) (Γ ,,, Ξ1).
Proof using Type.
  intros wfΓ h. induction h as [|d0 d1 Ξ0 Ξ1 h ih hd];
    [exact (cumul_ctx_pb_refl wfΓ)|].
  constructor; [exact ih|]. depelim hd.
  - eapply all_decls_alpha_vass;
      [exact eqna|subst; apply compare_sort_refl|].
    destruct eqt as [[c hl] hr]. split; [|exact hr].
    eapply cumul_Sym. eapply cumul_Sym. exact c.
  - eapply all_decls_alpha_vdef;
      [exact eqna|subst; apply compare_sort_refl| |].
    + destruct eqb as [[c hl] hr]. split; [exact c|exact hr].
    + destruct eqt as [[c hl] hr]. split; [|exact hr].
      eapply cumul_Sym. eapply cumul_Sym. exact c.
Qed.

(** The record under TWO related context extensions. *)
Lemma conv_subst_app2 {Γ Γ' Δ Δ' σ σ'} (Ξ0 Ξ1 : context) :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ0) -> wf_local Σ (Γ ,,, Ξ1) ->
  conv_ctx_rel Γ Ξ0 Ξ1 ->
  conv_subst Γ Γ' σ σ' Δ Δ' ->
  conv_subst (Γ ,,, Ξ0) (Γ' ,,, Ξ1) (⇑^#|Ξ0| σ) (⇑^#|Ξ0| σ')
    (Δ ,,, inst_context σ Ξ0) (Δ' ,,, inst_context σ' Ξ1).
Proof using All.
  intros wfΓ wf0 wf1 hrel.
  induction hrel as [|d0 d1 Ξ0 Ξ1 hrel ih hd] in wf0, wf1 |- *; intro h.
  - cbn. eapply conv_subst_ext;
      [symmetry; exact (Upn_0 σ)|symmetry; exact (Upn_0 σ')|exact h].
  - pose proof (elen := All2_fold_length hrel).
    destruct (All_local_env_tip wf0) as [wf0' hd0].
    destruct (All_local_env_tip wf1) as [wf1' hd1].
    pose proof (hcc0 := conv_ctx_rel_to_cumul_ctx wfΓ hrel).
    pose proof (hd1' := lt_cumul_ctx hcc0 wf0' hd1).
    pose proof (ih' := ih wf0' wf1' h).
    assert (hclT : is_closed_context (Δ ,,, inst_context σ Ξ0))
      by exact (wf_local_closed_context (cs_wf ih')).
    assert (hcl0 : is_closed_context (Γ ,,, Ξ0))
      by exact (wf_local_closed_context wf0').
    rw !inst_context_snoc -elen.
    depelim hd; subst.
    + (* an assumption *)
      destruct eqt as [[hTconv hTl] hTr].
      eapply conv_subst_ext;
        [symmetry; exact (Upn_S σ #|Ξ0|)|symmetry; exact (Upn_S σ' #|Ξ0|)|].
      refine (conv_subst_Up2 ih' eqna hd0 hd1' hTl hTr hTconv _).
      eapply cumul_Trans; [exact hclT| |].
      * exact (cumulSpec0_inst (wfΣ := wfΣ) (cs_wf ih') (cs_left ih') hcl0 hTconv).
      * exact (typing_subst_congr hTr _ _ _ _ _ ih').
    + (* a definition *)
      destruct eqt as [[hTconv hTl] hTr].
      destruct eqb as [[hbconv hbl] hbr].
      eapply conv_subst_ext;
        [symmetry; exact (Upn_S σ #|Ξ0|)|symmetry; exact (Upn_S σ' #|Ξ0|)|].
      refine (conv_subst_Up2' ih' eqna hd0 hd1' hTl hTr hTconv hbconv _ _).
      * eapply cumul_Trans; [exact hclT| |].
        -- exact (cumulSpec0_inst (wfΣ := wfΣ) (cs_wf ih') (cs_left ih') hcl0 hTconv).
        -- exact (typing_subst_congr hTr _ _ _ _ _ ih').
      * eapply cumul_Trans; [exact hclT| |].
        -- exact (cumulSpec0_inst (wfΣ := wfΣ) (cs_wf ih') (cs_left ih') hcl0 hbconv).
        -- exact (typing_subst_congr hbr _ _ _ _ _ ih').
Qed.

(** [inst_context] of the substitution a list induces is [subst_context]; both
    are the same [fold_context_k] and [subst_inst] identifies the bodies. *)
Lemma inst_context_subst_context (ss : list term) (Ξ : context) :
  inst_context (ss ⋅n ids) Ξ = subst_context ss 0 Ξ.
Proof using Type.
  rw /inst_context /subst_context.
  apply fold_context_k_ext. intros k t. rw subst_inst.
  now rw Nat.add_0_r.
Qed.

(** A context relation instantiates.  This is [conv_subst_app2] read as a
    statement about the two extensions rather than about the record. *)
Lemma conv_ctx_rel_inst {Γ Γ' Δ Δ' σ σ'} (Θ0 Θ1 : context) :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Θ0) -> wf_local Σ (Γ ,,, Θ1) ->
  conv_ctx_rel Γ Θ0 Θ1 ->
  conv_subst Γ Γ' σ σ' Δ Δ' ->
  conv_ctx_rel Δ (inst_context σ Θ0) (inst_context σ' Θ1).
Proof using All.
  intros wfΓ wf0 wf1 hrel h.
  induction hrel as [|d0 d1 Θ0 Θ1 hrel ih hd] in wf0, wf1 |- *; [constructor|].
  pose proof (elen := All2_fold_length hrel).
  destruct (All_local_env_tip wf0) as [wf0' hd0].
  destruct (All_local_env_tip wf1) as [wf1' hd1].
  pose proof (happ := conv_subst_app2 Θ0 Θ1 wfΓ wf0' wf1' hrel h).
  assert (hclT : is_closed_context (Δ ,,, inst_context σ Θ0))
    by exact (wf_local_closed_context (cs_wf happ)).
  assert (hcl0 : is_closed_context (Γ ,,, Θ0))
    by exact (wf_local_closed_context wf0').
  rw !inst_context_snoc -elen.
  constructor; [exact (ih wf0' wf1')|].
  depelim hd; subst.
  - destruct eqt as [[hTconv hTl] hTr].
    eapply all_decls_alpha_vass; [exact eqna|reflexivity|].
    split; [split|].
    + eapply cumul_Trans; [exact hclT| |].
      * exact (cumulSpec0_inst (wfΣ := wfΣ) (cs_wf happ) (cs_left happ) hcl0 hTconv).
      * exact (typing_subst_congr hTr _ _ _ _ _ happ).
    + exact (type_inst (wfΣ := wfΣ) (cs_wf happ) (cs_left happ) hTl).
    + exact (cs_prime happ hTr).
  - destruct eqt as [[hTconv hTl] hTr].
    destruct eqb as [[hbconv hbl] hbr].
    eapply all_decls_alpha_vdef; [exact eqna|reflexivity| |].
    + split; [split|].
      * eapply cumul_Trans; [exact hclT| |].
        -- exact (cumulSpec0_inst (wfΣ := wfΣ) (cs_wf happ) (cs_left happ) hcl0
                    hbconv).
        -- exact (typing_subst_congr hbr _ _ _ _ _ happ).
      * exact (type_inst (wfΣ := wfΣ) (cs_wf happ) (cs_left happ) hbl).
      * eapply type_Cumul;
          [exact (cs_prime happ hbr)
          |exact (type_inst (wfΣ := wfΣ) (cs_wf happ) (cs_left happ) hTl)|].
        eapply cumul_Sym. exact (typing_subst_congr hTl _ _ _ _ _ happ).
    + split; [split|].
      * eapply cumul_Trans; [exact hclT| |].
        -- exact (cumulSpec0_inst (wfΣ := wfΣ) (cs_wf happ) (cs_left happ) hcl0
                    hTconv).
        -- exact (typing_subst_congr hTr _ _ _ _ _ happ).
      * exact (type_inst (wfΣ := wfΣ) (cs_wf happ) (cs_left happ) hTl).
      * exact (cs_prime happ hTr).
Qed.

(** The same with substitution LISTS, which is how the branch contexts are
    written. *)
Corollary conv_ctx_rel_subst {Γ Δ Δ' ss ss'} (Θ0 Θ1 : context) :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Δ) -> wf_local Σ (Γ ,,, Δ') ->
  wf_local Σ (Γ ,,, Δ ,,, Θ0) -> wf_local Σ (Γ ,,, Δ ,,, Θ1) ->
  cumul_ctx Σ (Γ ,,, Δ') (Γ ,,, Δ) ->
  conv_subslet2 Γ ss ss' Δ Δ' ->
  conv_ctx_rel (Γ ,,, Δ) Θ0 Θ1 ->
  conv_ctx_rel Γ (subst_context ss 0 Θ0) (subst_context ss' 0 Θ1).
Proof using All.
  intros wfΓ wfΔ wfΔ' wf0 wf1 hcc h hrel.
  rw -!inst_context_subst_context.
  exact (conv_ctx_rel_inst Θ0 Θ1 wfΔ wf0 wf1 hrel
           (conv_subslet2_conv_subst wfΓ wfΔ wfΔ' hcc h)).
Qed.

(** Widening a [conv_subslet] to the two-context form along a context
    relation.  The two lists are DIFFERENT here, so this is not
    [conv_subslet2_of_ctx_rel]: what moves is the primed entries' TYPE, from
    the unprimed declaration's to the primed one's.  At a let the primed entry
    would have to be the primed BODY substituted and the unprimed one is what a
    [conv_subslet] carries, so the assumption context is needed, and it is
    available where this is used: the parameters of an inductive. *)
Lemma conv_subslet2_of_conv_subslet {Γ} (Ξ0 Ξ1 : context) {ss ss'} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ0) -> assumption_context Ξ0 ->
  conv_ctx_rel Γ Ξ0 Ξ1 ->
  conv_subslet Γ ss ss' Ξ0 ->
  conv_subslet2 Γ ss ss' Ξ0 Ξ1.
Proof using wfΣ.
  intros wfΓ wf0 hass hrel. revert ss ss' wf0 hass.
  induction hrel as [|d0 d1 Ξ0 Ξ1 hrel ih hd];
    intros ss ss' wf0 hass h.
  - depelim h. constructor.
  - depelim hd.
    2:{ exfalso. depelim hass. }
    destruct (conv_subslet_ass_inv h)
      as (a & a' & ss0 & ss0' & -> & -> & hrest & hty0 & hty1 & hconv).
    destruct eqt as [[hTconv hTl] hTr].
    destruct (All_local_env_tip wf0) as [wf0' _].
    assert (hass0 : assumption_context Ξ0) by (now depelim hass).
    pose proof (ih' := ih _ _ wf0' hass0 hrest).
    assert (hsr : subslet Σ Γ ss0' Ξ0) by exact (conv_subslet_right hrest).
    assert (hTr' : Σ ;;; Γ |- subst0 ss0' t' : tSort s)
      by exact (substitution (Δ := []) hsr hTr).
    assert (hc : @cumulSpec0 cf typing Σ Γ Conv (subst0 ss0' t) (subst0 ss0' t')
                   (tSort s)).
    { eapply cumul_Sym. eapply cumul_Sym.
      exact (conv_subslet_subst_conv wfΓ wf0' hsr hTconv). }
    refine (conv_subslet2_ass Γ Ξ0 Ξ1 ss0 ss0' na na' _ _ t t' a a' ih' hty0 _ hconv).
    exact (type_Cumul Σ Γ a' (subst0 ss0' t) (subst0 ss0' t') s hty1 hTr' hc).
Qed.

(** Appending two-context substitution relations, the analogue of
    [PCUICSubslet.subslet_app].  A consumer that has one relation per BLOCK of
    a declared context and needs one over the whole of it, as the branch type's
    indices do over [arities_context ,,, ind_params ,,, cstr_args], glues them
    with this.  The rewriting is [subslet_app]'s verbatim, [subst_app_simpl]
    splitting the composed substitution at the inner block's length; what is
    added is that the same split moves the TYPE INDEX of each conversion. *)
Lemma conv_subslet2_ctx_length {Γ s s' Δ Δ'} :
  conv_subslet2 Γ s s' Δ Δ' -> #|Δ| = #|Δ'|.
Proof using Type. induction 1; cbn; [reflexivity|now f_equal|now f_equal]. Qed.

Lemma conv_subslet2_app {Γ} (Δ0 Δ1 Ξ0 Ξ1 : context) {s s' t t'} :
  conv_subslet2 Γ s s' (subst_context t 0 Δ0) (subst_context t' 0 Δ1) ->
  conv_subslet2 Γ t t' Ξ0 Ξ1 ->
  conv_subslet2 Γ (s ++ t) (s' ++ t') (Ξ0 ,,, Δ0) (Ξ1 ,,, Δ1).
Proof using Type.
  induction Δ0 as [|d0 Δ0 ih] in Δ1, s, s' |- *; intros h hb;
    pose proof (elen := conv_subslet2_ctx_length h);
    rw !subst_context_length in elen;
    destruct Δ1 as [|d1 Δ1]; cbn in elen; try discriminate elen.
  - cbn in h. depelim h. cbn. exact hb.
  - rw !subst_context_snoc0 in h.
    destruct d0 as [na0 [b0|] T0]; destruct d1 as [na1 [b1|] T1];
      cbn [subst_decl map_decl decl_body decl_type] in h; depelim h.
    + (* two definitions *)
      cbn [decl_type] in t0, t1, c.
      assert (el : #|Δ0| = #|s0|).
      { rw -(subst_context_length t 0 Δ0).
        symmetry. exact (subslet_length (conv_subslet2_left h)). }
      assert (er : #|Δ1| = #|s'0|).
      { rw -(subst_context_length t' 0 Δ1).
        symmetry. exact (subslet_length (conv_subslet2_right h)). }
      assert (eb : forall x, subst0 (s0 ++ t) x = subst0 s0 (subst t #|Δ0| x)).
      { intro x. rw (subst_app_simpl' s0 t 0 x #|Δ0| el). reflexivity. }
      assert (eb' : forall x, subst0 (s'0 ++ t') x
                              = subst0 s'0 (subst t' #|Δ1| x)).
      { intro x. rw (subst_app_simpl' s'0 t' 0 x #|Δ1| er). reflexivity. }
      rw -!eb -!eb' in t0, t1, c |- *.
      cbn [List.app].
      constructor; [exact (ih _ _ _ h hb)|exact t0|exact t1|exact c].
    + (* two assumptions *)
      cbn [decl_type] in t0, t1, c.
      assert (el : #|Δ0| = #|s0|).
      { rw -(subst_context_length t 0 Δ0).
        symmetry. exact (subslet_length (conv_subslet2_left h)). }
      assert (er : #|Δ1| = #|s'0|).
      { rw -(subst_context_length t' 0 Δ1).
        symmetry. exact (subslet_length (conv_subslet2_right h)). }
      assert (eb : forall x, subst0 (s0 ++ t) x = subst0 s0 (subst t #|Δ0| x)).
      { intro x. rw (subst_app_simpl' s0 t 0 x #|Δ0| el). reflexivity. }
      assert (eb' : forall x, subst0 (s'0 ++ t') x
                              = subst0 s'0 (subst t' #|Δ1| x)).
      { intro x. rw (subst_app_simpl' s'0 t' 0 x #|Δ1| er). reflexivity. }
      rw -!eb -!eb' in t0, t1, c.
      cbn [List.app].
      constructor; [exact (ih _ _ _ h hb)|exact t0|exact t1|exact c].
Qed.

(** Split a one-context relation at a telescope block. *)
Lemma conv_subslet_app_inv {Γ} (Δ Δ' : context) {s s'} :
  conv_subslet Γ s s' (Δ ,,, Δ') ->
  conv_subslet Γ (skipn #|Δ'| s) (skipn #|Δ'| s') Δ
  × conv_subslet2 Γ (firstn #|Δ'| s) (firstn #|Δ'| s')
      (subst_context (skipn #|Δ'| s) 0 Δ') (subst_context (skipn #|Δ'| s') 0 Δ').
Proof using Type.
  intro h. split; [exact (conv_subslet_skipn Δ Δ' h)|].
  induction Δ' as [|d Δ' ih] in s, s', h |- *; cbn.
  - constructor.
  - depelim h.
    + (* an assumption *)
      pose proof (el := subslet_length (conv_subslet_left h)).
      pose proof (er := subslet_length (conv_subslet_right h)).
      rw app_context_length in el, er.
      rw !skipn_S !subst_context_snoc0. cbn [firstn].
      assert (elf : #|firstn #|Δ'| s0| = #|Δ'|) by (rw length_firstn; lia).
      assert (erf : #|firstn #|Δ'| s'0| = #|Δ'|) by (rw length_firstn; lia).
      assert (eb : forall x, subst0 s0 x
                             = subst0 (firstn #|Δ'| s0)
                                 (subst (skipn #|Δ'| s0) #|Δ'| x)).
      { intro x. rw -{1}(firstn_skipn #|Δ'| s0).
        rw (subst_app_simpl' _ _ 0 x #|Δ'| (eq_sym elf)). reflexivity. }
      assert (eb' : forall x, subst0 s'0 x
                              = subst0 (firstn #|Δ'| s'0)
                                  (subst (skipn #|Δ'| s'0) #|Δ'| x)).
      { intro x. rw -{1}(firstn_skipn #|Δ'| s'0).
        rw (subst_app_simpl' _ _ 0 x #|Δ'| (eq_sym erf)). reflexivity. }
      rw !eb in t, c. rw !eb' in t0.
      cbn [subst_decl map_decl].
      exact (conv_subslet2_ass Γ _ _ _ _ _ _ _ _ _ _ _ _ (ih _ _ h) t t0 c).
    + (* a definition: the two BODIES are the same declaration's, so the two
         entries differ only through the substitution *)
      pose proof (el := subslet_length (conv_subslet_left h)).
      pose proof (er := subslet_length (conv_subslet_right h)).
      rw app_context_length in el, er.
      rw !skipn_S !subst_context_snoc0. cbn [firstn].
      assert (elf : #|firstn #|Δ'| s0| = #|Δ'|) by (rw length_firstn; lia).
      assert (erf : #|firstn #|Δ'| s'0| = #|Δ'|) by (rw length_firstn; lia).
      assert (eb : forall x, subst0 s0 x
                             = subst0 (firstn #|Δ'| s0)
                                 (subst (skipn #|Δ'| s0) #|Δ'| x)).
      { intro x. rw -{1}(firstn_skipn #|Δ'| s0).
        rw (subst_app_simpl' _ _ 0 x #|Δ'| (eq_sym elf)). reflexivity. }
      assert (eb' : forall x, subst0 s'0 x
                              = subst0 (firstn #|Δ'| s'0)
                                  (subst (skipn #|Δ'| s'0) #|Δ'| x)).
      { intro x. rw -{1}(firstn_skipn #|Δ'| s'0).
        rw (subst_app_simpl' _ _ 0 x #|Δ'| (eq_sym erf)). reflexivity. }
      rw !eb in t, c. rw !eb' in t0.
      rw (eb b) (eb' b).
      cbn [subst_decl map_decl].
      rw (eb' b) in c.
      exact (conv_subslet2_def Γ _ _ _ _ _ _ _ _ _ _ _ _ (ih _ _ h) t t0 c).
Qed.

(** The same split for a relation that is ALREADY in the two-context form,
    which is what one over a declared context at two instances is: the inner
    block comes back at the two substituted blocks, each by its own side's
    substitution, exactly as above.  The outer block is
    [Conversion/PCUICChainProdInj.conv_subslet2_skipn]; this is the inner one,
    and the two contexts are only ever peeled alongside each other, so nothing
    relates them but their length. *)
Lemma conv_subslet2_firstn {Γ} (Δ Δ' Ξ Ξ' : context) {s s'} :
  #|Ξ| = #|Ξ'| ->
  conv_subslet2 Γ s s' (Δ ,,, Ξ) (Δ' ,,, Ξ') ->
  conv_subslet2 Γ (firstn #|Ξ| s) (firstn #|Ξ'| s')
    (subst_context (skipn #|Ξ| s) 0 Ξ) (subst_context (skipn #|Ξ'| s') 0 Ξ').
Proof using Type.
  induction Ξ as [|d Ξ ih] in Ξ', s, s' |- *; intros elen h; cbn.
  - destruct Ξ' as [|d' Ξ']; [cbn; constructor|discriminate elen].
  - destruct Ξ' as [|d' Ξ']; [discriminate elen|].
    cbn in elen. injection elen as elen.
    depelim h.
    + (* two assumptions *)
      pose proof (el := subslet_length (conv_subslet2_left h)).
      pose proof (er := subslet_length (conv_subslet2_right h)).
      rw app_context_length in el. rw app_context_length in er.
      rw !skipn_S !subst_context_snoc0. cbn [firstn List.length].
      assert (elf : #|firstn #|Ξ| s0| = #|Ξ|) by (rw length_firstn; lia).
      assert (erf : #|firstn #|Ξ'| s'0| = #|Ξ'|) by (rw length_firstn; lia).
      assert (eb : forall x, subst0 s0 x
                             = subst0 (firstn #|Ξ| s0)
                                 (subst (skipn #|Ξ| s0) #|Ξ| x)).
      { intro x. rw -{1}(firstn_skipn #|Ξ| s0).
        rw (subst_app_simpl' _ _ 0 x #|Ξ| (eq_sym elf)). reflexivity. }
      assert (eb' : forall x, subst0 s'0 x
                              = subst0 (firstn #|Ξ'| s'0)
                                  (subst (skipn #|Ξ'| s'0) #|Ξ'| x)).
      { intro x. rw -{1}(firstn_skipn #|Ξ'| s'0).
        rw (subst_app_simpl' _ _ 0 x #|Ξ'| (eq_sym erf)). reflexivity. }
      rw !eb in t, c. rw !eb' in t0.
      cbn [subst_decl map_decl].
      exact (conv_subslet2_ass Γ _ _ _ _ _ _ _ _ _ _ _ _ (ih _ _ _ elen h) t t0 c).
    + (* two definitions *)
      pose proof (el := subslet_length (conv_subslet2_left h)).
      pose proof (er := subslet_length (conv_subslet2_right h)).
      rw app_context_length in el. rw app_context_length in er.
      rw !skipn_S !subst_context_snoc0. cbn [firstn List.length].
      assert (elf : #|firstn #|Ξ| s0| = #|Ξ|) by (rw length_firstn; lia).
      assert (erf : #|firstn #|Ξ'| s'0| = #|Ξ'|) by (rw length_firstn; lia).
      assert (eb : forall x, subst0 s0 x
                             = subst0 (firstn #|Ξ| s0)
                                 (subst (skipn #|Ξ| s0) #|Ξ| x)).
      { intro x. rw -{1}(firstn_skipn #|Ξ| s0).
        rw (subst_app_simpl' _ _ 0 x #|Ξ| (eq_sym elf)). reflexivity. }
      assert (eb' : forall x, subst0 s'0 x
                              = subst0 (firstn #|Ξ'| s'0)
                                  (subst (skipn #|Ξ'| s'0) #|Ξ'| x)).
      { intro x. rw -{1}(firstn_skipn #|Ξ'| s'0).
        rw (subst_app_simpl' _ _ 0 x #|Ξ'| (eq_sym erf)). reflexivity. }
      rw !eb in t, c. rw !eb' in t0.
      rw (eb b) (eb' b').
      cbn [subst_decl map_decl].
      rw (eb' b') in c.
      exact (conv_subslet2_def Γ _ _ _ _ _ _ _ _ _ _ _ _ (ih _ _ _ elen h) t t0 c).
Qed.

(** Binder names play no part: alpha equality of the two contexts leaves every
    declaration's TYPE and BODY alone, so the relation's own data is unchanged.
    The one-context form is [conv_subslet_alpha] below. *)
Lemma conv_subslet2_alpha {Γ ss ss'} {Δ Δ' Ξ Ξ' : context} :
  conv_subslet2 Γ ss ss' Δ Δ' ->
  eq_context_upto_names Δ Ξ -> eq_context_upto_names Δ' Ξ' ->
  conv_subslet2 Γ ss ss' Ξ Ξ'.
Proof using Type.
  intro h. induction h in Ξ, Ξ' |- *; intros e e'; depelim e; depelim e';
    try match goal with H : eq_decl_upto_names _ _ |- _ => depelim H end;
    try match goal with H : eq_decl_upto_names _ _ |- _ => depelim H end.
  - constructor.
  - constructor; auto.
  - constructor; auto.
Qed.

(** Symmetry transports the declaration type across contexts. *)
Lemma conv_subslet2_sym {Γ} (Ξ0 Ξ1 : context) :
  wf_local Σ Γ ->
  conv_ctx_rel Γ Ξ0 Ξ1 ->
  wf_local Σ (Γ ,,, Ξ0) -> wf_local Σ (Γ ,,, Ξ1) ->
  cumul_ctx Σ (Γ ,,, Ξ1) (Γ ,,, Ξ0) ->
  forall ss0 ss1, conv_subslet2 Γ ss0 ss1 Ξ0 Ξ1 -> conv_subslet2 Γ ss1 ss0 Ξ1 Ξ0.
Proof using All.
  intros wfΓ hrel.
  assert (hcl : is_closed_context Γ) by exact (wf_local_closed_context wfΓ).
  induction hrel as [|d0 d1 Ξ0 Ξ1 hrel ih hd];
    intros wf0 wf1 hcc ss0 ss1 h.
  - depelim h. constructor.
  - destruct (All_local_env_tip wf0) as [wf0' _].
    destruct (All_local_env_tip wf1) as [wf1' _].
    pose proof (hcc' := hcc). depelim hcc'.
    (* [depelim hd] would take the name [s'] that the substitution lists
       below are called by, so the declaration's second sort is renamed. *)
    depelim hd; rename s' into sdecl'; depelim h.
    + (* an assumption *)
      destruct eqt as [[hTconv hTl] hTr].
      pose proof (ih' := ih wf0' wf1' hcc' _ _ h).
      assert (hsl : subslet Σ Γ s0 Ξ0) by exact (conv_subslet2_left h).
      assert (hsr : subslet Σ Γ s' Ξ1) by exact (conv_subslet2_right h).
      assert (hc0 : @cumulSpec0 cf typing Σ Γ Conv (subst0 s0 t) (subst0 s0 t')
                      (tSort s))
        by exact (conv_subslet_subst_conv wfΓ wf0' hsl hTconv).
      assert (hc1 : @cumulSpec0 cf typing Σ Γ Conv (subst0 s0 t') (subst0 s' t')
                      (tSort s))
        by exact (typing_subst_congr_list2 wfΓ wf1' hcc' h hTr).
      assert (hc : @cumulSpec0 cf typing Σ Γ Conv (subst0 s0 t) (subst0 s' t')
                     (tSort s)).
      { eapply cumul_Trans; [exact hcl| |].
        - eapply cumul_Sym. eapply cumul_Sym. exact hc0.
        - eapply cumul_Sym. eapply cumul_Sym. exact hc1. }
      assert (hTr1 : Σ ;;; Γ |- subst0 s' t' : tSort s)
        by exact (substitution (Δ := []) hsr
                    (context_cumulativity_typing hcc' wf1' hTr)).
      refine (conv_subslet2_ass Γ Ξ1 Ξ0 s' s0 na' na _ _ t' t a' a ih' t1 t0 _).
      eapply cumul_Cumul; [|exact hTr1|exact hc].
      eapply cumul_Sym. exact c.
    + (* a definition *)
      destruct eqt as [[hTconv hTl] hTr].
      pose proof (ih' := ih wf0' wf1' hcc' _ _ h).
      assert (hsl : subslet Σ Γ s0 Ξ0) by exact (conv_subslet2_left h).
      assert (hsr : subslet Σ Γ s' Ξ1) by exact (conv_subslet2_right h).
      assert (hc0 : @cumulSpec0 cf typing Σ Γ Conv (subst0 s0 t) (subst0 s0 t')
                      (tSort s))
        by exact (conv_subslet_subst_conv wfΓ wf0' hsl hTconv).
      assert (hc1 : @cumulSpec0 cf typing Σ Γ Conv (subst0 s0 t') (subst0 s' t')
                      (tSort s))
        by exact (typing_subst_congr_list2 wfΓ wf1' hcc' h hTr).
      assert (hc : @cumulSpec0 cf typing Σ Γ Conv (subst0 s0 t) (subst0 s' t')
                     (tSort s)).
      { eapply cumul_Trans; [exact hcl| |].
        - eapply cumul_Sym. eapply cumul_Sym. exact hc0.
        - eapply cumul_Sym. eapply cumul_Sym. exact hc1. }
      assert (hTr1 : Σ ;;; Γ |- subst0 s' t' : tSort s)
        by exact (substitution (Δ := []) hsr
                    (context_cumulativity_typing hcc' wf1' hTr)).
      refine (conv_subslet2_def Γ Ξ1 Ξ0 s' s0 na' na _ _ t' t b' b ih' t1 t0 _).
      eapply cumul_Cumul; [|exact hTr1|exact hc].
      eapply cumul_Sym. exact c.
Qed.

(** And TRANSITIVE, at the middle context.  The composition is legal only
    because the two conversions can be brought to one index: the second is
    stated at the MIDDLE context's declaration, and the conversion of that type
    to the first's is the same pair of steps symmetry uses, taken at [Conv] so
    that [cumul_Sym] flips it. *)
Lemma conv_subslet2_trans {Γ} (Ξ0 Ξ1 : context) :
  wf_local Σ Γ ->
  conv_ctx_rel Γ Ξ0 Ξ1 ->
  wf_local Σ (Γ ,,, Ξ0) -> wf_local Σ (Γ ,,, Ξ1) ->
  cumul_ctx Σ (Γ ,,, Ξ1) (Γ ,,, Ξ0) ->
  forall (Ξ2 : context) s0 s1 s2,
    conv_subslet2 Γ s0 s1 Ξ0 Ξ1 ->
    conv_subslet2 Γ s1 s2 Ξ1 Ξ2 ->
    conv_subslet2 Γ s0 s2 Ξ0 Ξ2.
Proof using All.
  intros wfΓ hrel.
  assert (hcl : is_closed_context Γ) by exact (wf_local_closed_context wfΓ).
  induction hrel as [|d0 d1 Ξ0 Ξ1 hrel ih hd];
    intros wf0 wf1 hcc Ξ2 s0 s1 s2 h1 h2.
  - depelim h1. depelim h2. constructor.
  - destruct (All_local_env_tip wf0) as [wf0' _].
    destruct (All_local_env_tip wf1) as [wf1' _].
    pose proof (hcc' := hcc). depelim hcc'.
    depelim hd; rename s' into sdecl'; depelim h1; depelim h2.
    + (* an assumption *)
      destruct eqt as [[hTconv hTl] hTr].
      pose proof (ih' := ih wf0' wf1' hcc' _ _ _ _ h1 h2).
      assert (hsl : subslet Σ Γ s3 Ξ0) by exact (conv_subslet2_left h1).
      assert (hc0 : @cumulSpec0 cf typing Σ Γ Conv (subst0 s3 t) (subst0 s3 t')
                      (tSort s))
        by exact (conv_subslet_subst_conv wfΓ wf0' hsl hTconv).
      assert (hc1 : @cumulSpec0 cf typing Σ Γ Conv (subst0 s3 t') (subst0 s' t')
                      (tSort s))
        by exact (typing_subst_congr_list2 wfΓ wf1' hcc' h1 hTr).
      assert (hcConv : @cumulSpec0 cf typing Σ Γ Conv (subst0 s3 t)
                         (subst0 s' t') (tSort s))
        by (eapply cumul_Trans; [exact hcl|exact hc0|exact hc1]).
      assert (hTl1 : Σ ;;; Γ |- subst0 s3 t : tSort s)
        by exact (substitution (Δ := []) hsl hTl).
      refine (conv_subslet2_ass Γ Ξ0 Δ' s3 s'0 na na'0 _ _ t T' a a'0 ih' t0 t3 _).
      eapply cumul_Trans; [exact hcl|exact c|].
      eapply cumul_Cumul; [exact c0|exact hTl1|].
      eapply cumul_Sym. exact hcConv.
    + (* a definition *)
      destruct eqt as [[hTconv hTl] hTr].
      pose proof (ih' := ih wf0' wf1' hcc' _ _ _ _ h1 h2).
      assert (hsl : subslet Σ Γ s3 Ξ0) by exact (conv_subslet2_left h1).
      assert (hc0 : @cumulSpec0 cf typing Σ Γ Conv (subst0 s3 t) (subst0 s3 t')
                      (tSort s))
        by exact (conv_subslet_subst_conv wfΓ wf0' hsl hTconv).
      assert (hc1 : @cumulSpec0 cf typing Σ Γ Conv (subst0 s3 t') (subst0 s' t')
                      (tSort s))
        by exact (typing_subst_congr_list2 wfΓ wf1' hcc' h1 hTr).
      assert (hcConv : @cumulSpec0 cf typing Σ Γ Conv (subst0 s3 t)
                         (subst0 s' t') (tSort s))
        by (eapply cumul_Trans; [exact hcl|exact hc0|exact hc1]).
      assert (hTl1 : Σ ;;; Γ |- subst0 s3 t : tSort s)
        by exact (substitution (Δ := []) hsl hTl).
      refine (conv_subslet2_def Γ Ξ0 Δ' s3 s'0 na na'0 _ _ t T' b b'0 ih' t0 t3 _).
      eapply cumul_Trans; [exact hcl|exact c|].
      eapply cumul_Cumul; [exact c0|exact hTl1|].
      eapply cumul_Sym. exact hcConv.
Qed.

(** Narrowing the LEFT context of the two-context relation along a context
    relation, which is [conv_subslet_conv_ctx] at the two-context form.  It is
    CHEAPER than that one: the right-hand entries are typed at the RIGHT context,
    which does not move, so only the left entry's typing and the conversion's
    index have to travel, and the [assumption_context] is needed for the same
    reason, a let's entry being the body substituted and so tied to the
    declaration that moves. *)
Lemma conv_subslet2_conv_ctx {Γ} (Ξ0 Ξ1 : context) :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ0) -> assumption_context Ξ0 ->
  conv_ctx_rel Γ Ξ0 Ξ1 ->
  forall (Θ : context) ss ss',
    conv_subslet2 Γ ss ss' Ξ1 Θ -> conv_subslet2 Γ ss ss' Ξ0 Θ.
Proof using wfΣ.
  intros wfΓ wfΞ hass hrel. revert wfΞ hass.
  induction hrel as [|d0 d1 Ξ0 Ξ1 hrel ih hd];
    intros wfΞ hass Θ ss ss' h.
  - depelim h. constructor.
  - depelim hd; rename s' into sdecl'.
    2:{ exfalso. depelim hass. }
    depelim h.
    destruct eqt as [[hTconv hTl0] hTr0].
    destruct (All_local_env_tip wfΞ) as [wfΞ0 _].
    assert (hass0 : assumption_context Ξ0) by (now depelim hass).
    pose proof (ih' := ih wfΞ0 hass0 _ _ _ h).
    assert (hsl : subslet Σ Γ s0 Ξ0) by exact (conv_subslet2_left ih').
    assert (hc : @cumulSpec0 cf typing Σ Γ Conv (subst0 s0 t) (subst0 s0 t')
                   (tSort s))
      by exact (conv_subslet_subst_conv wfΓ wfΞ0 hsl hTconv).
    assert (hTl : Σ ;;; Γ |- subst0 s0 t : tSort s)
      by exact (substitution (Δ := []) hsl hTl0).
    assert (ecl : @cumulSpec0 cf typing Σ Γ Conv (subst0 s0 t') (subst0 s0 t)
                    (tSort s)) by (eapply cumul_Sym; exact hc).
    refine (conv_subslet2_ass Γ Ξ0 Δ' s0 s' na na'0 _ _ t T' a a' ih' _ t1 _).
    + exact (type_Cumul Σ Γ a (subst0 s0 t') (subst0 s0 t) s t0 hTl ecl).
    + eapply cumul_Cumul; [exact c|exact hTl|exact ecl].
Qed.

(** The relation is SYMMETRIC.  Its conversions are stated at the UNPRIMED
    context and, at a let, at the UNPRIMED declaration's type, so reversing it
    moves both: the conversion travels along the relation the induction
    hypothesis has already built ([context_cumulativity_cumulSpec0]), and the
    body's conversion changes its type index by [cumul_Cumul].  This is what a
    consumer feeding [conv_subslet2_of_ctx_rel] needs, that lemma asking for the
    [cumul_ctx] in the direction [conv_ctx_rel_to_cumul_ctx] does not give. *)
Lemma conv_ctx_rel_sym {Γ Ξ0 Ξ1} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ1) ->
  conv_ctx_rel Γ Ξ0 Ξ1 -> conv_ctx_rel Γ Ξ1 Ξ0.
Proof using wfΣ.
  intros wfΓ wf1 h.
  induction h as [|d0 d1 Ξ0 Ξ1 h ih hd] in wf1 |- *; [constructor|].
  destruct (All_local_env_tip wf1) as [wf1' _].
  pose proof (ih' := ih wf1').
  pose proof (hcc := conv_ctx_rel_to_cumul_ctx wfΓ ih').
  constructor; [exact ih'|].
  (* the reversed pair records the RIGHT declaration's sort on the left, and
     this relation holds the two sorts EQUAL, so substituting is enough *)
  depelim hd; subst.
  - destruct eqt as [[hconv hTl] hTr].
    eapply all_decls_alpha_vass; [now symmetry|reflexivity|].
    split; [split|].
    + eapply cumul_Sym. exact (context_cumulativity_cumulSpec0 hcc wf1' hconv).
    + exact (context_cumulativity_typing hcc wf1' hTr).
    + exact (context_cumulativity_typing hcc wf1' hTl).
  - destruct eqt as [[hTconv hTl] hTr].
    destruct eqb as [[hbconv hbl] hbr].
    pose proof (hTconv1 := context_cumulativity_cumulSpec0 hcc wf1' hTconv).
    pose proof (hTl1 := context_cumulativity_typing hcc wf1' hTl).
    pose proof (hTr1 := context_cumulativity_typing hcc wf1' hTr).
    pose proof (hbconv1 := context_cumulativity_cumulSpec0 hcc wf1' hbconv).
    pose proof (hbl1 := context_cumulativity_typing hcc wf1' hbl).
    pose proof (hbr1 := context_cumulativity_typing hcc wf1' hbr).
    assert (hTcum : @cumulSpec0 cf typing Σ (Γ ,,, Ξ1) Conv t t' (tSort s'))
      by (eapply cumul_Sym; eapply cumul_Sym; exact hTconv1).
    eapply all_decls_alpha_vdef; [now symmetry|reflexivity| |].
    + split; [split|].
      * eapply cumul_Cumul; [|exact hTr1|exact hTcum].
        eapply cumul_Sym. exact hbconv1.
      * exact (type_Cumul Σ (Γ ,,, Ξ1) b' t t' s' hbr1 hTr1 hTcum).
      * exact (type_Cumul Σ (Γ ,,, Ξ1) b t t' s' hbl1 hTr1 hTcum).
    + split; [split|].
      * eapply cumul_Sym. exact hTconv1.
      * exact hTr1.
      * exact hTl1.
Qed.

Corollary conv_ctx_rel_to_cumul_ctx_rev {Γ Ξ0 Ξ1} :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, Ξ1) ->
  conv_ctx_rel Γ Ξ0 Ξ1 -> cumul_ctx Σ (Γ ,,, Ξ1) (Γ ,,, Ξ0).
Proof using wfΣ.
  intros wfΓ wf1 h.
  exact (conv_ctx_rel_to_cumul_ctx wfΓ (conv_ctx_rel_sym wfΓ wf1 h)).
Qed.

(** ** Two readings of the relation

    Binder names do not enter a substitution relation: [eq_context_upto_names]
    keeps the bodies and the types and moves only the annotations, and the
    relation reads only the former.  A consumer that meets the context through
    an alpha-variant, as anything built from [case_predicate_context] does,
    transports along this. *)
Lemma conv_subslet_alpha {Γ ss ss'} {Ξ Ξ' : context} :
  conv_subslet Γ ss ss' Ξ ->
  eq_context_upto_names Ξ Ξ' ->
  conv_subslet Γ ss ss' Ξ'.
Proof using Type.
  intro h. induction h in Ξ' |- *; intro e; depelim e;
    try match goal with H : eq_decl_upto_names _ _ |- _ => depelim H end.
  - constructor.
  - constructor; auto.
  - constructor; auto.
Qed.

(** And the two-context relation over ONE context is the one-context relation.
    The converse of [conv_subslet2_of_conv_subslet] on the diagonal, and free:
    with the two contexts equal the two families of constructors line up
    entry by entry. *)
Lemma conv_subslet_of_conv_subslet2_diag {Γ ss ss'} {Δ Δ' : context} :
  conv_subslet2 Γ ss ss' Δ Δ' -> Δ = Δ' -> conv_subslet Γ ss ss' Δ.
Proof using Type.
  induction 1 as [|Δ Δ' s s' na na' T T' a a' h ih h1 h2 hc
                  |Δ Δ' s s' na na' T T' b b' h ih h1 h2 hc]; intro e.
  - constructor.
  - noconf e. constructor; auto.
  - noconf e. constructor; auto.
Qed.

End SubstCongrGen.
