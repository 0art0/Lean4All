(* Distributed under the terms of the MIT license. *)
(** * Typed conversion is a congruence for substitution

    (G4) of [PCUICCumulTyping.cumul_typing_gaps], [ConvSubst0Statement] of
    PCUICOpenStatementsCore.v: substituting two CONVERTIBLE terms into the
    same type gives convertible types.  Typing/PCUICInstTyp.v proves the
    STABILITY of [cumulSpec0] under one substitution; this is the CONGRUENCE,
    which is a different statement and needs its own induction.

    The induction is the one Typing/PCUICUnivInstanceCongr.v runs for the
    universe instance congruence, with a term substitution in place of a
    universe substitution: over the typing derivation of the subject, one
    [cumulSpec0] congruence per typing rule.  The base case is [type_Rel] at
    the hole, where the hypothesis relating the two substitutions is consumed;
    every rule whose subject is CLOSED ([tSort], [tConst], [tInd],
    [tConstruct]) has both sides equal and closes by [cumul_Refl].

    ** Why the motive is a CONJUNCTION

    The obvious motive, the conversion alone, does not survive a binder.  The
    two sides want different context extensions, [Δ ,, vass na A.[σ]] and
    [Δ ,, vass na A.[σ']], and the rule states its premises in one of them; so
    the induction would have to carry [σ'] as a [well_subst] into the LEFT
    extension, and [well_subst] contains [usubst], whose let-preservation and
    type-preservation clauses then demand [b.[σ] = b.[σ']] and
    [B.[σ] = B.[σ']] at a [vdef].  Two substitutions that differ cannot both
    be [usubst]s into one extension.

    What [σ'] is actually needed for is the typing of the RIGHT-hand side,
    and that is a second conclusion of the same induction rather than a
    hypothesis about [σ']: [sc_pred] below produces both
    [Σ ;;; Δ |- t.[σ'] : A.[σ]] and the conversion.  With it, all [σ'] has to
    satisfy is [cs_right], a pointwise typing at the LEFT one's types, which
    extends under a binder by [type_Rel] alone: at [Δ ,, vass na A.[σ]] the
    variable 0 already has the type [cs_right] asks for, and at a [vdef] so
    does it.  No [usubst] for [σ'], no context conversion.  Section 125 of
    TO_REVIEW.md records the two designs this replaces. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases
  PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICEquality
  PCUICTyping PCUICReduction PCUICGlobalEnv PCUICClosed
  PCUICOnFreeVars PCUICGuardCondition PCUICSigmaCalculus
  PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICWeakeningEnvTyp
  PCUICClosedConv PCUICClosedTyp PCUICOnFreeVarsSpec
  PCUICWfUniverses PCUICInstConv PCUICInstDef
  PCUICRenameTyp PCUICWeakeningTyp PCUICContextConversionTyp PCUICInstTyp
  PCUICValidity PCUICValidityFull.

From Equations Require Import Equations.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

Section SubstCongr.

Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** [σ] is a well typed substitution from [Γ] to [Δ]; [σ'] is typed POINTWISE
    AT [σ]'s TYPES, and the two are pointwise convertible there.  Nothing more
    is asked of [σ'], and in particular not that it be a [usubst]: see the
    header. *)
Record conv_subst (Γ : context) (σ σ' : nat -> term) (Δ : context) : Type := {
  cs_left : well_subst Σ Γ σ Δ ;
  cs_right : forall x decl, nth_error Γ x = Some decl ->
               Σ ;;; Δ |- σ' x : ((lift0 (S x)) (decl_type decl)).[σ] ;
  cs_conv : forall x decl, nth_error Γ x = Some decl ->
              @cumulSpec0 cf typing Σ Δ Conv (σ x) (σ' x)
                (((lift0 (S x)) (decl_type decl)).[σ])
}.

Arguments cs_left {Γ σ σ' Δ} _.
Arguments cs_right {Γ σ σ' Δ} _.
Arguments cs_conv {Γ σ σ' Δ} _.

(** The motives.  The conversion motive is trivial: this induction only ever
    recurses through [typing], [type_Cumul]'s nested conversion derivation
    being moved by [cumulSpec0_inst] rather than by an induction hypothesis. *)
Definition sc_pred (Γ : context) (t A : term) : Type :=
  forall Δ σ σ', wf_local Σ Δ -> conv_subst Γ σ σ' Δ -> is_closed_context Γ ->
    (Σ ;;; Δ |- t.[σ'] : A.[σ])
    × @cumulSpec0 cf typing Σ Δ Conv t.[σ] t.[σ'] A.[σ].

Definition sc_cumul_pred (Γ : context) (pb : conv_pb) (t v A : term) : Type := unit.

Notation sc_conj :=
  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × sc_pred Γ' t T)%type) (only parsing).

Lemma lt_fst {Γ j} : lift_typing1 sc_conj Γ j -> lift_typing1 (typing Σ) Γ j.
Proof using Type.
  intro X. eapply lift_typing_impl; [exact X|]. intros ?? H. exact H.1.
Qed.

Lemma wfl_fst {Γ} : All_local_env (lift_typing1 sc_conj) Γ -> wf_local Σ Γ.
Proof using Type.
  intro X. eapply All_local_env_impl; [exact X|]. intros ???. now apply lt_fst.
Qed.

(** The left substitution alone, which is what the STABILITY results of
    Typing/PCUICInstTyp.v take. *)
Lemma cs_ws {Γ σ σ' Δ} (h : conv_subst Γ σ σ' Δ) : Σ ;;; Δ ⊢ σ : Γ.
Proof using Type. exact (cs_left h). Qed.

(* ------------------------------------------------------------------------ *)
(** ** Going under a binder                                                   *)
(*                                                                            *)
(*  Both extensions are the LEFT one, [d.[σ]].  [cs_right] and [cs_conv] then *)
(*  extend by [type_Rel] and [cumul_Refl] at the variable 0, whose type in     *)
(*  that context is exactly the one they ask for, and by weakening above it.  *)
(* ------------------------------------------------------------------------ *)

Lemma conv_subst_Up_gen {Γ Δ σ σ' d} :
  wf_local Σ (Δ ,, map_decl (inst σ) d) ->
  conv_subst Γ σ σ' Δ ->
  (forall x decl, nth_error (Γ ,, d) x = Some decl ->
     Σ ;;; Δ ,, map_decl (inst σ) d |- (⇑ σ') x
       : ((lift0 (S x)) (decl_type decl)).[⇑ σ])
  × (forall x decl, nth_error (Γ ,, d) x = Some decl ->
       @cumulSpec0 cf typing Σ (Δ ,, map_decl (inst σ) d) Conv ((⇑ σ) x) ((⇑ σ') x)
         (((lift0 (S x)) (decl_type decl)).[⇑ σ])).
Proof using wfΣ.
  intros hΔ h.
  assert (hclΔ : is_closed_context Δ)
    by exact (wf_local_closed_context (Σ := Σ) (All_local_env_tip hΔ).1).
  assert (hrel : Σ ;;; Δ ,, map_decl (inst σ) d |- tRel 0
                   : lift0 1 (decl_type d).[σ]).
  { eapply meta_conv; [econstructor; [exact hΔ|reflexivity]|].
    destruct d as [? [] ?]; reflexivity. }
  split.
  - intros [|n] decl e.
    + cbn in e. noconf e. cbn.
      eapply meta_conv; [exact hrel|now autorewrite with sigma].
    + cbn in e. sigma.
      pose proof (h1 := cs_right h _ _ e).
      pose proof (hw := weakening Σ Δ [map_decl (inst σ) d] _ _ wfΣ hΔ h1).
      cbn in hw. sigma in hw. exact hw.
  - intros [|n] decl e.
    + cbn in e. noconf e. cbn.
      match goal with |- @cumulSpec0 _ _ _ _ _ _ _ ?T => set (T0 := T) end.
      assert (eT : T0 = lift0 1 (decl_type d).[σ])
        by (subst T0; now autorewrite with sigma).
      rewrite eT. exact (cumul_Refl typing Σ _ Conv _ _ hrel).
    + cbn in e. sigma.
      pose proof (hc := cs_conv h _ _ e).
      pose proof (hw := weakening_cumulSpec0_0 (Σ := Σ) (Γ' := [map_decl (inst σ) d])
                          hΔ hclΔ hc).
      cbn in hw. sigma in hw. exact hw.
Qed.

Lemma conv_subst_Up {Γ Δ σ σ'} {na : aname} {A} :
  wf_local Σ (Δ ,, vass na A.[σ]) ->
  conv_subst Γ σ σ' Δ ->
  conv_subst (Γ ,, vass na A) (⇑ σ) (⇑ σ') (Δ ,, vass na A.[σ]).
Proof using wfΣ.
  intros hΔ h.
  destruct (conv_subst_Up_gen (d := vass na A) hΔ h) as [hr hc].
  split; [exact (well_subst_Up (Σ := Σ) hΔ (cs_left h))|exact hr|exact hc].
Qed.

Lemma conv_subst_Up' {Γ Δ σ σ'} {na : aname} {b B} :
  wf_local Σ (Δ ,, vdef na b.[σ] B.[σ]) ->
  conv_subst Γ σ σ' Δ ->
  conv_subst (Γ ,, vdef na b B) (⇑ σ) (⇑ σ') (Δ ,, vdef na b.[σ] B.[σ]).
Proof using wfΣ.
  intros hΔ h.
  destruct (conv_subst_Up_gen (d := vdef na b B) hΔ h) as [hr hc].
  split; [exact (well_subst_Up' (Σ := Σ) hΔ (cs_left h))|exact hr|exact hc].
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The extension pair at a binder                                        *)
(* ------------------------------------------------------------------------ *)

(** From the conversion of two domains, the two extended contexts and the
    relation that moves a judgement from the LEFT extension to the RIGHT one.
    [context_cumulativity_typing] takes [cumul_ctx Σ Γ' Γ] and concludes at
    [Γ'], so the relation wanted is at the [σ'] extension. *)
(** The primed binder judgement, from the unprimed one and the primed type at
    the SAME sort: only the type moves, so the relevance and the sort are the
    ones the unprimed judgement already pins.  This is the move
    [PCUICValidity.cumul_Lambda_right] makes for [cumul_Prod]. *)
Lemma lt_swap_type {Δ} {na : aname} {A A' s} :
  lift_typing1 (typing Σ) Δ (j_vass_s na A s) ->
  Σ ;;; Δ |- A' : tSort s ->
  lift_typing1 (typing Σ) Δ (j_vass_s na A' s).
Proof using Type.
  intros hj hA'.
  destruct hj as (_ & s0 & _ & e & er). cbn in e. subst s0.
  split; [exact tt|].
  exists s. split; [exact hA'|]. split; [reflexivity|]. exact er.
Qed.

Lemma ext_pair {Δ} {na : aname} {A A' s} :
  wf_local Σ Δ ->
  lift_typing1 (typing Σ) Δ (j_vass_s na A s) ->
  Σ ;;; Δ |- A' : tSort s ->
  @cumulSpec0 cf typing Σ Δ Conv A A' (tSort s) ->
  (wf_local Σ (Δ ,, vass na A) × wf_local Σ (Δ ,, vass na A')
   × cumul_ctx Σ (Δ ,, vass na A') (Δ ,, vass na A))%type.
Proof using Type.
  intros wΔ hj hA' hc.
  pose proof (hj' := lt_swap_type hj hA').
  assert (w1 : wf_local Σ (Δ ,, vass na A))
    by exact (All_local_env_snoc (decl := vass na A) wΔ
                (lift_sorting_forget_univ hj)).
  assert (w2 : wf_local Σ (Δ ,, vass na A'))
    by exact (All_local_env_snoc (decl := vass na A') wΔ
                (lift_sorting_forget_univ hj')).
  split; [exact w1|]. split; [exact w2|].
  constructor.
  - exact (cumul_ctx_pb_refl (Σ := Σ) wΔ).
  - eapply all_decls_alpha_vass; [reflexivity|].
    destruct hj as (_ & s0 & hA & e & _). cbn in e. subst s0.
    split; [|exact hA].
    exact (cumul_Sym typing Σ Δ Cumul A A' (tSort s) hc).
Qed.

End SubstCongr.
