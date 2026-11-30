(* Distributed under the terms of the MIT license. *)
(** Run 77 (V2, design K), STR-K (b) on the setmodel side.

    A replaced step of [mvp_mutualize_k] compiles the renamed container block
    [md' := mvp_rename_mib (mvp_rho ρ) md] over the prefix Σ′rest into
    [mvp_compile d' kn tg md'].  The original bodies of the compiled block
    agree in arity with the source:

    - [mvp_k_source_agree]: [md'] agrees with [md] under ρ (same finiteness,
      npars, params up to ρ, universes, variance; per body name, type,
      indices, sort, relevance up to ρ) — [mvp_rename_mib_agree];
    - [mvp_k_repl_arities]: [arities_decl mt] agrees with [arities_decl md']
      under the swap kn ↔ tg — the generic [mvp_rename_arities] of
      [NestedMvpCtorTyping] at [cps := mvp_copies];
    - [mvp_k_repl_agree], [mvp_k_repl_prefix], [mvp_k_repl_rec],
      [mvp_k_repl_fresh]: the four premises of [typing_rename_inductives]
      between the arities environments of Σ′rest + kn and Σ′rest + tg;
    - [mvp_k_repl_typing_swap]: their consequence, a typing derivation over
      Σ′rest + arities(kn) transported to Σ′rest + arities(tg).

    Hypotheses are those of the generic section (typing of the renamed
    block over Σ′rest and the checks [mvp_block_okb], parameters as
    assumptions, [mvp_indexed_capb]); nothing new is assumed. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICInductiveRenaming PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer NestedInductiveRenamingTyping NestedMvpTyping NestedMvpCtorTyping ModelNestedGenv NestedMvpMutualize NestedMvpMutualizeK.

Section KRename.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {gcc : GuardCheckerCorrect}.
Context (cs : list kername) (univs : ContextSet.t) (retro : Retroknowledge.t) (rest : global_declarations)
  (kn : kername) (md : mutual_inductive_body).

Local Abbreviation mk := (mvp_mutualize_k cs).
Let d' := (mk rest).1.
Let ρ := (mk rest).2.
Let md' := mvp_rename_mib (mvp_rho ρ) md.
Let tg := mvp_target_name d' kn.
Let Σ0 := mk_global_env univs d' retro.
Let mt := mvp_compile d' kn tg md'.
Let sw := mvp_swap kn tg.

Context (hr : mvp_k_replb cs kn md)
  (wfΣ0 : wf Σ0) (fkn : fresh_global kn d') (ftg : fresh_global tg d')
  (onI : on_inductive (lift_typing typing) (Σ0, md'.(ind_universes)) kn md')
  (hblk : mvp_block_okb md') (hpa : forallb is_assumption md'.(ind_params))
  (hidx : mvp_indexed_capb d' kn tg md').

(** The block produced by the step is the compiled renamed block. *)
Lemma mvp_k_repl_block : mvp_k_block cs rest kn md = mt.
Proof. by rw /mvp_k_block (mvp_k_step_repl cs _ _ kn md hr). Qed.

Lemma mvp_k_source_agree : rename_mib_agree (mvp_rho ρ) md md'.
Proof. exact (mvp_rename_mib_agree _ md). Qed.

Lemma mvp_k_copies_nil : md'.(ind_bodies) = [] -> mvp_copies d' kn tg md' = [].
Proof. intros hb. by rw /mvp_copies /mvp_keys /mvp_inner_keys hb. Qed.

Lemma mvp_k_repl_arities : rename_mib_agree sw (arities_decl md') (arities_decl mt).
Proof. exact (mvp_rename_arities Σ0 kn tg md' _ wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)). Qed.

Let Σs := arities_env (Σ0, md'.(ind_universes)) kn md'.
Let Σt := arities_env (Σ0, md'.(ind_universes)) tg mt.

Lemma mvp_k_repl_agree : rename_agree sw Σs.1 Σt.1.
Proof. exact (mvp_agree Σ0 kn tg md' _ wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)). Qed.

Lemma mvp_k_repl_prefix : forall k m m', lookup_env Σs.1 k = Some (InductiveDecl m) ->
  lookup_env Σt.1 (sw k) = Some (InductiveDecl m') -> uniform_prefix (sw k) m' = uniform_prefix k m.
Proof. exact (mvp_prefix_agree Σ0 kn tg md' _ wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)). Qed.

Lemma mvp_k_repl_rec : rename_rec_agree sw Σs.1 Σt.1.
Proof. exact (mvp_rec_agree Σ0 kn tg md' _ wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) mvp_k_copies_nil). Qed.

Lemma mvp_k_repl_fresh : NoDup (map fst Σt.1.(declarations)).
Proof. exact (mvp_fresh_target Σ0 kn tg md' _ wfΣ0 ftg). Qed.

Lemma mvp_k_repl_typing_swap Γ t T : Σs ;;; Γ |- t : T ->
  Σt ;;; nested_map_context sw Γ |- nested_map_names sw t : nested_map_names sw T.
Proof. exact (mvp_typing_swap Σ0 kn tg md' _ wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) mvp_k_copies_nil Γ t T). Qed.

End KRename.
