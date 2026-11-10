(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ConsistencySpec SupportedSpec SupportedDec
  NestedConsistency NestedMvpInfer ModelNestedEnv.

(** * Consistency for environments passing [mvp_env_okb] (milestone M7)

    The nested set model of [ModelNestedEnv.v] ([nested_env_model]) is a
    realized model of every well-formed, axiom-free environment with empty
    retroknowledge whose blocks pass the decidable check [mvp_env_okb]
    (see "MVP restriction" in [NESTED_MODEL_HANDOFF.md]). The theorems
    below therefore need no model obligation: their only premises beyond
    those of the plain theorems are this decidable check. The plain
    theorems ([ConsistencySig], premise [only_supported]) are corollaries,
    since a plain environment passes [mvp_env_okb]
    ([only_supported_mvp_env]). *)

Module NestedEnvConsistencyCore (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedEnv.ModelNestedEnv Z C.

(** Plain environments pass the check. *)
Lemma only_supported_mvp_env Σ : only_supported Σ -> mvp_env_okb Σ.(declarations).
Proof.
  rewrite /only_supported. induction (declarations Σ) as [|[kn [cb|md]] rest IH]; intros h; cbn;
    [reflexivity| |].
  - apply IH. exact (Forall_inv_tail h).
  - pose proof (Forall_inv h) as h0. cbn in h0.
    rewrite (proj2 (plain_blockb_spec kn md) h0) /=. apply IH. exact (Forall_inv_tail h).
Qed.

(** The nested set model is realized for checked environments. *)
Theorem checked_model {cf : checker_flags} (Σ : global_env_ext) :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb Σ.1.(declarations) ->
  realized_env_model Σ.1 (genv_checked Σ.1.(declarations)).
Proof.
  destruct Σ as [[univs decls retro] φ]; cbn. intros hretro [[[hu] hdecls] _] haf hok.
  exact (nested_env_model univs retro decls hretro hu hdecls haf hok).
Qed.

Theorem checked_consistency_gen {cf : checker_flags} (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hretro hwf haf hok hs ht.
  exact (realized_consistency Σ _ (checked_model Σ hretro hwf haf hok) na s t hwf hs ht).
Qed.

Theorem checked_empty_inductive {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb Σ.1.(declarations) ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof.
  intros hretro hwf haf hok hd hc ht.
  exact (realized_empty_inductive Σ _ (checked_model Σ hretro hwf haf hok) ind mdecl idecl u args t
           hwf hd hc ht).
Qed.

(** The same statements under the uniform positivity criterion of
    [NestedConsistency.v], which is stronger than the production one. *)
Theorem checked_uniform_consistency_gen {cf : checker_flags} (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext uniform_positivity cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof. intros hretro hwf. exact (checked_consistency_gen Σ na s t hretro (uniform_wf_ext_production Σ hwf)). Qed.

Theorem checked_uniform_empty_inductive {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext uniform_positivity cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb Σ.1.(declarations) ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof.
  intros hretro hwf.
  exact (checked_empty_inductive Σ ind u args t mdecl idecl hretro (uniform_wf_ext_production Σ hwf)).
Qed.
(** ** E2 stage 1: the extended gate

    The same statements for [mvp_env_okb_x] ([ModelNestedEnv.v]): the gate
    with external inputs [orc] (the lift oracle [mvp_upb] deciding which
    explicit lifts [tUp s s' A] are accepted, and the trace table
    [mvp_tbl]).  The inputs are trusted only through [mvp_up_sound]: every
    accepted lift pair is a [leq_sort] of the global constraints.  The
    theorems above are unchanged and [mvp_env_okb] implies [mvp_env_okb_x]
    at any inputs ([mvp_env_okb_x_of]). *)
Theorem checked_model_x {cf : checker_flags} {orc : mvp_orc} (Σ : global_env_ext)
  {hup : mvp_up_sound (global_constraints Σ.1)} :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb_x Σ.1.(declarations) ->
  realized_env_model Σ.1 (genv_checked Σ.1.(declarations)).
Proof.
  destruct Σ as [[univs decls retro] φ]; cbn in *. intros hretro [[[hu] hdecls] _] haf hok.
  exact (nested_env_model_x univs retro decls (hup := hup) hretro hu hdecls haf hok).
Qed.

Theorem checked_consistency_gen_x {cf : checker_flags} {orc : mvp_orc} (Σ : global_env_ext) na s t
  {hup : mvp_up_sound (global_constraints Σ.1)} :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb_x Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hretro hwf haf hok hs ht.
  exact (realized_consistency Σ _ (checked_model_x Σ hretro hwf haf hok) na s t hwf hs ht).
Qed.

Theorem checked_empty_inductive_x {cf : checker_flags} {orc : mvp_orc} (Σ : global_env_ext) ind u args t mdecl idecl
  {hup : mvp_up_sound (global_constraints Σ.1)} :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb_x Σ.1.(declarations) ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof.
  intros hretro hwf haf hok hd hc ht.
  exact (realized_empty_inductive Σ _ (checked_model_x Σ hretro hwf haf hok) ind mdecl idecl u args t
           hwf hd hc ht).
Qed.

(** The decidable instance [mvp_env_okb_u] ([ModelNestedEnv.v]): the lift
    oracle is the universe checker [leq0_universe_check] on the global
    constraints of the environment, run once on each of the candidate
    [pairs] ([mvp_orc_memo], sound without hypothesis by
    [mvp_up_memo_sound]), and [tbl] is the external trace table.  Neither
    input is trusted. *)
Theorem checked_consistency_gen_u {cf : checker_flags} (Σ : global_env_ext) pairs tbl na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb_u Σ.1 pairs tbl ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  exact (checked_consistency_gen_x (orc := mvp_orc_memo (global_constraints Σ.1) pairs tbl) Σ na s t
           (hup := mvp_up_memo_sound _ _ _)).
Qed.

Theorem checked_empty_inductive_u {cf : checker_flags} (Σ : global_env_ext) pairs tbl ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb_u Σ.1 pairs tbl ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof.
  exact (checked_empty_inductive_x (orc := mvp_orc_memo (global_constraints Σ.1) pairs tbl) Σ ind u args t mdecl idecl
           (hup := mvp_up_memo_sound _ _ _)).
Qed.
End NestedEnvConsistencyCore.

(** The public statements, in any model [Z] of [IZFU]. *)
Module NestedEnvConsistency (Z : IZFU).
Module ZC := NoChoice Z.
Module Import N := NestedEnvConsistencyCore Z ZC.

Definition checked_sprop_consistency Σ na t hretro hwf haf hok ht :=
  @checked_consistency_gen sprop_checker_flags Σ na sSProp t hretro hwf haf hok eq_refl ht.
Definition checked_prop_consistency Σ na t hretro hwf haf hok ht :=
  @checked_consistency_gen prop_checker_flags Σ na sProp t hretro hwf haf hok eq_refl ht.
Definition checked_empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl :=
  @N.checked_empty_inductive cf Σ ind u args t mdecl idecl.

(** E2 stage 1: the same public statements for the extended gate.  The
    three statements above are unchanged, and their gate implies the
    extended ones ([mvp_env_okb_x_of], [mvp_env_okb_u_of]).

    [_x]: any external inputs [orc] whose lift oracle is sound for the
    global constraints of the environment.  [_u]: the decidable instance
    [mvp_env_okb_u] (lift oracle = the universe checker on the constraints
    of the environment, run on the candidate [pairs]; [tbl] = the external
    trace table), without hypothesis on the inputs. *)
Definition checked_sprop_consistency_x {orc : mvp_orc} Σ {hup : mvp_up_sound (global_constraints Σ.1)}
  na t hretro hwf haf hok ht :=
  checked_consistency_gen_x (cf := sprop_checker_flags) (orc := orc) Σ (hup := hup) na sSProp t hretro hwf haf hok eq_refl ht.
Definition checked_prop_consistency_x {orc : mvp_orc} Σ {hup : mvp_up_sound (global_constraints Σ.1)}
  na t hretro hwf haf hok ht :=
  checked_consistency_gen_x (cf := prop_checker_flags) (orc := orc) Σ (hup := hup) na sProp t hretro hwf haf hok eq_refl ht.
Definition checked_empty_inductive_x {cf : checker_flags} {orc : mvp_orc} Σ
  {hup : mvp_up_sound (global_constraints Σ.1)} ind u args t mdecl idecl :=
  N.checked_empty_inductive_x (cf := cf) (orc := orc) Σ (hup := hup) ind u args t mdecl idecl.
Definition checked_sprop_consistency_u Σ pairs tbl na t hretro hwf haf hok ht :=
  @checked_consistency_gen_u sprop_checker_flags Σ pairs tbl na sSProp t hretro hwf haf hok eq_refl ht.
Definition checked_prop_consistency_u Σ pairs tbl na t hretro hwf haf hok ht :=
  @checked_consistency_gen_u prop_checker_flags Σ pairs tbl na sProp t hretro hwf haf hok eq_refl ht.
Definition checked_empty_inductive_u {cf : checker_flags} Σ pairs tbl ind u args t mdecl idecl :=
  @N.checked_empty_inductive_u cf Σ pairs tbl ind u args t mdecl idecl.

(** The plain theorems of [ConsistencySig] as corollaries. *)
Module Plain : ConsistencySig.
Definition sprop_consistency Σ na t hretro hwf hni haf ht :=
  checked_sprop_consistency Σ na t hretro hwf haf (only_supported_mvp_env _ hni) ht.
Definition prop_consistency Σ na t hretro hwf hni haf ht :=
  checked_prop_consistency Σ na t hretro hwf haf (only_supported_mvp_env _ hni) ht.
Definition empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl hretro hwf hni haf :=
  @N.checked_empty_inductive cf Σ ind u args t mdecl idecl hretro hwf haf (only_supported_mvp_env _ hni).
End Plain.
End NestedEnvConsistency.
