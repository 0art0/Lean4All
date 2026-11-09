(* Distributed under the terms of the MIT license. *)
(** * [pars_fit] for the copy selection (route (b), step (b5))

    A container occurrence accepted by [mvp_args_okb] instantiates every
    container parameter by a direct occurrence [tInd target j ui pars] of
    the compiled target, at its own parameters, and the container parameter
    has type [tSort (ind_sort body_j)].  In the target's parameter
    environment the argument denotes the target family [j] at the target
    parameters, which is small at that sort ([block_family_small_selected]).
    Hence the container parameters fit as soon as the target parameters
    do. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic SupportedNestedSpec NestedMutualDeclarations
  ModelNestedBlockRealization ModelNestedSupportedCorr
  NestedMvpCompile NestedMvpTarget NestedMvpCtorTyping.
Set Default Goal Selector "!".

(** The checked container arguments of [mvp_args_okb] (stated against the
    source block) are direct occurrences of the compiled target at its own
    parameters (stated against the compiled block). *)
Lemma mvp_arg_ok_compiled Σ kn target md ui a p : kn <> target ->
  mvp_arg_ok target md ui a p -> p.(decl_body) = None ->
  exists j body, a = tInd (mkInd target j) (Instance.of_level_instance (abstract_instance (mvp_compile Σ kn target md).(ind_universes)))
      (mvp_params_at (mvp_compile Σ kn target md).(ind_npars) 0) /\
    nth_error (mvp_compile Σ kn target md).(ind_bodies) j = Some body /\
    subst_instance ui p.(decl_type) = tSort body.(ind_sort) /\ p.(decl_body) = None.
Proof.
  intros ne (j & b & -> & hb & ht & _) hp.
  eexists j, _. split; [|split; [exact (mvp_compile_original_body Σ kn target md j b hb)|split; [exact ht|exact hp]]].
  cbn. rw /mvp_params List.length_rev length_map. reflexivity.
Qed.

Module ModelNestedMvpParsFit (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedSupportedCorr.ModelNestedSupportedCorr Z C.
Import L.

Lemma interp_sort_relevant_lvl v (s : sort) :
  Sort.is_propositional s = false -> interp_sort v s = 𝕍 (lvl v s).
Proof. destruct s; cbn; try discriminate; reflexivity. Qed.

(** The compiled target has the source's parameter telescope, so the
    target parameters fit exactly when the source parameters do. *)
Lemma mvp_compile_pars_fit g D kn target md w Bs :
  forallb is_assumption md.(ind_params) -> md.(ind_npars) = #|md.(ind_params)| ->
  pars_fit g md w Bs -> pars_fit g (mvp_compile D kn target md) w Bs.
Proof.
  intros hpa hn. unfold pars_fit, ptel. cbn [mvp_compile nested_declaration_block ind_npars ind_params].
  rw (mvp_params_context md hpa) /mvp_params List.length_rev length_map -hn. exact (fun h => h).
Qed.

Section ParsFit.
Context {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
  kt mt psel (ishape : iblock_shape mt psel) (declared : declared_minductive Σ kt mt)
  φ u (instance : consistent_instance_ext (Σ,φ) mt.(ind_universes) u)
  v (valid : satisfies v (global_ext_constraints (Σ,φ))).
Let g := genv_of Σ.(declarations).
Let shape := iblock_shape_block_shape_none kt mt psel ishape.
Let w := subst_instance_valuation u v.

(** A direct occurrence of target body [j] at its parameters. *)
Definition mvp_target_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
  exists j body, a = tInd (mkInd kt j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) 0) /\
    nth_error mt.(ind_bodies) j = Some body /\ subst_instance ui p.(decl_type) = tSort body.(ind_sort) /\ p.(decl_body) = None.

Lemma mvp_target_arg_small Bs j body : #|Bs| = mt.(ind_npars) -> pars_fit g mt w Bs ->
  nth_error mt.(ind_bodies) j = Some body ->
  interp g w (penv g w mt Bs) (tInd (mkInd kt j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) 0))
    ∈ interp_sort w body.(ind_sort).
Proof.
  intros hl fit found.
  destruct (bs_bodies _ _ _ shape j body found) as [nonprop _].
  rw (interp_sort_relevant_lvl w _ nonprop).
  have small := block_family_small_any Σ modeled kt mt (fun _ => false) shape declared φ u instance v valid
    wellformed Bs j body found fit.
  refine (transpS (fun X => X ∈ _) _ small). cbn. unfold block_original.
  refine (trans (sym (abstract_ind_stable g _ mt.(ind_universes) u v Bs (genv_of_ok _) (consistent_instance_length instance))) _).
  refine (transpS (fun l => g_ind g _ _ w Bs ≡ g_ind g _ _ w l) (sym _) (eqS_refl _)).
  apply (block_args_interp Σ kt mt (fun _ => false) shape u v (penv g w mt Bs) Bs 0 hl). intros i. reflexivity.
Qed.

Lemma mvp_target_args_tsat ui (cu : closedu_instance 0 ui) Bs args ps γ : #|Bs| = mt.(ind_npars) -> pars_fit g mt w Bs ->
  Forall2 (mvp_target_arg ui) args ps -> tsat g (subst_instance_valuation ui v) ps γ (map (interp g w (penv g w mt Bs)) args).
Proof.
  intros hl fit h. induction h as [|a p args ps (j & body & -> & found & hty & hb) _ IH] in γ |- *; [exact ttS|].
  cbn. rw hb. split; [|exact (IH _)].
  refine (transpS (fun X => _ ∈ X) (interp_closedu_instance g ui u v γ _ (genv_of_ok _) cu) _).
  rw hty. exact (mvp_target_arg_small Bs j body hl fit found).
Qed.

Theorem mvp_container_pars_fit ui (cu : closedu_instance 0 ui) cmd args Bs :
  #|cmd.(ind_params)| = cmd.(ind_npars) ->
  Forall2 (mvp_target_arg ui) args (List.rev cmd.(ind_params)) ->
  #|Bs| = mt.(ind_npars) -> pars_fit g mt w Bs ->
  pars_fit g cmd (subst_instance_valuation ui v) (map (interp g w (penv g w mt Bs)) args).
Proof.
  intros hn hargs hl fit. have hlen := Forall2_length hargs. rw List.length_rev in hlen.
  split.
  - rw length_map hlen hn Nat.leb_refl. exact ttS.
  - rw firstn_all2; [rw length_map; lia|]. exact (mvp_target_args_tsat ui cu Bs args _ junk hl fit hargs).
Qed.
End ParsFit.

(** The copy selection of an MVP-compiled target: every container key
    accepted by [mvp_args_okb] fits as soon as the target parameters fit. *)
Theorem mvp_copy_pars_fit {cf : checker_flags} (Σ : global_env) (wellformed : wf Σ) (modeled : env_model Σ)
  kn target md (ne : kn <> target)
  psel (shape : iblock_shape (mvp_compile Σ.(declarations) kn target md) psel)
  (declared : declared_minductive Σ target (mvp_compile Σ.(declarations) kn target md))
  φ u (instance : consistent_instance_ext (Σ,φ) md.(ind_universes) u)
  v (valid : satisfies v (global_ext_constraints (Σ,φ)))
  (k : mvp_key) cmd Bs : closedu_instance 0 k.1.2 ->
  #|cmd.(ind_params)| = cmd.(ind_npars) -> forallb is_assumption cmd.(ind_params) ->
  mvp_args_okb target md k cmd = true ->
  #|Bs| = #|md.(ind_params)| ->
  pars_fit (genv_of Σ.(declarations)) (mvp_compile Σ.(declarations) kn target md) (subst_instance_valuation u v) Bs ->
  pars_fit (genv_of Σ.(declarations)) cmd (subst_instance_valuation k.1.2 v)
    (map (interp (genv_of Σ.(declarations)) (subst_instance_valuation u v)
      (penv (genv_of Σ.(declarations)) (subst_instance_valuation u v) (mvp_compile Σ.(declarations) kn target md) Bs)) k.2).
Proof.
  intros cu hn hpa hargs hl fit.
  apply (mvp_container_pars_fit Σ wellformed modeled target _ psel shape declared φ u instance v valid k.1.2 cu); [exact hn| |cbn; rw /mvp_params List.length_rev length_map; exact hl|exact fit].
  apply mvp_args_okb_spec in hargs.
  have hpa' : forall d, In d (List.rev cmd.(ind_params)) -> d.(decl_body) = None.
  { intros d hd. apply In_rev in hd. have := proj1 (forallb_forall _ _) hpa d hd. rw /is_assumption. by destruct (decl_body d). }
  induction hargs as [|a p args ps h _ IH]; constructor.
  - exact (mvp_arg_ok_compiled Σ.(declarations) kn target md k.1.2 a p ne h (hpa' p (or_introl eq_refl))).
  - apply IH. intros d hd. exact (hpa' d (or_intror hd)).
Qed.
End ModelNestedMvpParsFit.
