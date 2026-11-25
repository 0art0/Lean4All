(** * Run 125 (L2a): validity and parameter shape of the emitted block

    The [valid] and [parameters] obligations of [nested_mvp_body_check_of]
    for the bodies of the emitted block [mvp_bshare_bixk_n3]: validity of
    originals and copies from the conjuncts [mvp_origs_validb_bsh] and
    [mvp_copies_validb_bsh] of the final acceptance, the parameter shape of
    the emitted copies by construction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedStagedTyping NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornArity NestedMvpBornBody NestedMvpBornBeta2
  NestedMvpBornNu NestedMvpBornFinal.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section ValidN2.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

Theorem mvp_born_parameters_n2 sb D kn target md ik keys T :
  All (fun view => All (fun ctor => nested_constructor_parameters target (mvp_instance md)
      #|mvp_originals D kn target md| (mvp_params md) ctor.2) view.(nbv_constructors))
    (mvp_originals D kn target md ++ mvp_copies_T_bixk_n2 sb D target md ik keys T).
Proof.
  have hpl : #|mvp_params md| = mvp_npars md by rewrite /mvp_params List.length_rev length_map.
  apply All_app_inv.
  - exact (fst (All_app (mvp_compile_parameters D kn target md))).
  - rewrite /mvp_copies_T_bixk_n2. induction (mvp_bkeys T) as [|k ks IH]; cbn [map concat]; [constructor|].
    apply All_app_inv; [|exact IH]. rewrite /mvp_copies_of_bixk_n2. destruct mvp_container as [cmd|]; [|constructor].
    apply All_map, All_of_In. intros bo _. cbn. apply All_map, All_of_In. intros c _. cbn.
    apply (mvp_fields_parameters_prepend _ _ _ _ _ _ _ _
      (fun q => mvp_cap_args #|mvp_bcaps T k| q ++ mvp_copy_cindices k c q)).
    intros q. now rewrite hpl.
Qed.

Context (sb : bool) (D : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  (Lf : mvp_btab -> LevelSet.t).
Let b := mvp_bshare_bixk_n3 sb D kn target md.
Let mt := nested_declaration_block target md.(ind_universes) (mvp_params md) (mvp_originals D kn target md) b.(bsh_cps).
Let o := #|mvp_originals D kn target md|.
Context (hok : mvp_born_okb_final sb D kn target md Lf b).

Theorem mvp_born_final_copies_valid :
  All (fun bv => All (fun c => nested_constructor_valid kn target mt o (nested_binders_context (mvp_params md)) c.2)
    bv.(nbv_constructors)) b.(bsh_cps).
Proof.
  have [_ [hv _ _]] := mvp_born_okb_final_inv sb D kn target md Lf b hok.
  move: hv. rewrite /mvp_copies_validb_bsh => /andP [_ hc].
  move: hc. rewrite /mt /o /b /mvp_bshare_bixk_n3. cbn [bsh_mt bsh_cps bsh_sh].
  rewrite (mvp_share_origs D kn target md). intros hc.
  apply All_of_In. intros bv hbv. apply All_of_In. intros c hc'.
  apply nested_constructor_validb_spec. rewrite mvp_params_context_length.
  move: hc => /forallb_forall /(_ bv hbv) /forallb_forall /(_ c hc'). exact.
Qed.

Theorem mvp_born_final_originals_valid :
  All (fun bv => All (fun c => nested_constructor_valid kn target mt o (nested_binders_context (mvp_params md)) c.2)
    bv.(nbv_constructors)) (mvp_originals D kn target md).
Proof.
  have [_ [_ _ hc]] := mvp_born_okb_final_inv sb D kn target md Lf b hok.
  move: hc. rewrite /mvp_origs_validb_bsh /mt /o /b /mvp_bshare_bixk_n3. cbn [bsh_mt bsh_cps bsh_sh].
  rewrite (mvp_share_origs D kn target md). intros hc.
  apply All_of_In. intros bv hbv. apply All_of_In. intros c hc'.
  apply nested_constructor_validb_spec. rewrite mvp_params_context_length.
  move: hc => /forallb_forall /(_ bv hbv) /forallb_forall /(_ c hc'). exact.
Qed.

Theorem mvp_born_final_parameters :
  All (fun view => All (fun ctor => nested_constructor_parameters target (mvp_instance md) o (mvp_params md) ctor.2)
    view.(nbv_constructors)) (mvp_originals D kn target md ++ b.(bsh_cps)).
Proof. exact (mvp_born_parameters_n2 sb D kn target md _ _ _). Qed.
End ValidN2.
