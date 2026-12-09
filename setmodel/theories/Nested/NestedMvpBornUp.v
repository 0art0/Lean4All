(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Require MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.ModelRecursive.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.

(* ---- run 212: merged from ModelNestedSyntax.v ---- *)
Module ModelNestedSyntax.
(** Compiled specialization views meet the existing model's positivity and
    telescope interfaces. The remaining task is to derive these views and
    their typing from source declarations, not to posit semantic monotonicity. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.ModelRecursive MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Module ModelNestedSyntax (Import Z : IZFU).
Module Import M := ModelRecursive.ModelRecursive Z.
Set Default Goal Selector "!".

Lemma specialized_field_model_positive source target md originals (Σ : global_env_ext) Γ view :
 nested_field_valid source target md originals Γ view ->
 mpos_arg target md Γ (nested_field_target target (abstract_ind_instance md) originals view).
Proof.
 intro valid. apply (mpos_of_positive (Σ := Σ)).
 - eapply nested_field_target_positive; exact valid.
 - eapply nested_field_target_plain; exact valid.
Qed.

Theorem specialized_field_interpretation_monotone source target md originals (Σ : global_env_ext) Γ view
 (valid : nested_field_valid source target md originals Γ view) g bound R R' :
 fam_le R R' -> forall v env,
 interp (gfam g target bound R) v env (nested_field_target target (abstract_ind_instance md) originals view) ⊂
 interp (gfam g target bound R') v env (nested_field_target target (abstract_ind_instance md) originals view).
Proof.
 intro included. eapply pos_arg_mono; [|exact included].
 exact (specialized_field_model_positive source target md originals Σ Γ view valid).
Qed.

Theorem specialized_constructor_model_telescope source target md originals (Σ : global_env_ext) Γ result view :
 nested_constructor_valid source target md originals Γ view ->
 postel target md result (nested_constructor_fields target (abstract_ind_instance md) originals view)
   (tInd (mkInd target result) (abstract_ind_instance md) (nested_constructor_result view)).
Proof.
 induction 1 as [Γ args retained | Γ na sA sB field rest field_ok rest_ok IH]; cbn.
 - eapply (pt_nil target md result Σ Γ).
   intros ind u actuals same. inversion same; subst.
   eapply All_impl; [eassumption|]. intros t ht. constructor. exact (nested_retained_target source target Γ t ht).
 - eapply pt_ass; [reflexivity| |exact IH].
   exact (specialized_field_model_positive source target md originals Σ Γ field field_ok).
Qed.
(** The certificate is for the actual stored field context and conclusion,
    including the preserved common-parameter prefix. *)
Theorem specialized_generated_constructor_telescope source target md originals (Σ : global_env_ext)
 params result s ctor
 (parameters : md.(ind_params) = nested_binders_context params)
 (uniform : nested_constructor_parameters target (abstract_ind_instance md) originals params ctor.2)
 (valid : nested_constructor_valid source target md originals (nested_binders_context params) ctor.2) :
 let cd := nested_declaration_constructor target (abstract_ind_instance md) originals params result s ctor in
 postel target md result (List.rev cd.(cstr_args)) (cstr_concl target md result cd).
Proof.
 cbn [nested_declaration_constructor cstr_args cstr_concl cstr_indices].
 unfold cstr_concl. cbn [nested_declaration_constructor cstr_args cstr_indices].
 rewrite List.rev_involutive, parameters, List.length_rev, <- uniform.
 exact (specialized_constructor_model_telescope source target md originals Σ _ result _ valid).
Qed.
End ModelNestedSyntax.
End ModelNestedSyntax.

(* ---- run 212: host file NestedMvpBornUp.v ---- *)
(** * Run 99 (D98-1 (a')): lifted target references in the born field

    Run 97 found that the born field of keys 26–30 has a copy sort [s]
    strictly below the declared field sort [σ] (template instance against
    its declared level).  No conversion closes [s ≤ σ]; a sound compiled
    field must carry an explicit lift [tUp s σ (tInd copy ..)].

    The field view [nested_field_view] (NestedMutualSyntax.v) has no lifted
    case.  This file adds it as a PARALLEL view, without touching the old one:
    - [nested_field_view_u] = [nfu_plain v] (the old view) or [nfu_up s s' v]
      (the old view lifted from [s] to [s']); [nfu_view] forgets the lift;
      [nested_field_source_u] is the source of the underlying view and
      [nested_field_target_u] wraps the target in [tUp s s'];
    - conversion lemmas: [nested_field_target_u_plain] (the plain case is
      the old target), [nested_field_source_u_view];
    - model (ModelNestedBornUp.v): [interp] erases [tUp], so the lifted
      target has the interpretation of the unlifted one, and monotonicity
      reduces to the old theorem for [nfu_view];
    - typing: [nested_field_target_u_up_typed] ([type_Up] from the typing of
      the underlying target at [tSort s], a sound oracle answer
      [mvp_upb s s'] and [wf_sort s']).

    Born checks (Section FieldU, the run 97 [n3e] contexts):
    - [mvp_born_upb_n3]: the strict arm, [mvp_upb s σ] with the field
      relevance; [mvp_born_sortb_n3u := sortb_n3e || upb_n3];
    - [mvp_copy_field_bu]: the born compile with a lift exactly when the
      two-sided test fails ([nfu_view] of it is [mvp_copy_field_bixk_n2],
      [mvp_copy_field_bu_view]; it is [nfu_plain] when [sortb_n3e] holds,
      [mvp_copy_field_bu_plain]);
    - [mvp_born_field_u_typed]: an accepted born field whose underlying copy
      reference is typed at the copy sort has its lifted target typed at the
      field sort [σ];
    - [mvp_born_fieldb_n3u] / [fields_okb_n3u] / [allb_n3u(_k)] /
      [okb_n3u]: the [n3e] checks with this sort test, each implied by its
      [n3e] counterpart.
    Restriction (decidable): the lift arm fires only on a born field whose
    sort is not oracle-equal to the copy sort; the oracle answer is the
    [mvp_upb] already trusted through [mvp_up_sound].

    Not done here (see the handoff): the model positivity interface
    [mpos_arg] (ModelRecursive.v) has no lift case, and the comparison
    criterion has no lift rule and does not strip a top-level lift, so the
    lifted field is not yet consumed by the copy-block positivity chain. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses.
From MetaRocq.SetModel Require Import SupportedNestedSpec
  NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpConv
  NestedMvpBornIxC NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks NestedMvpBornChecksN3
  NestedMvpBornLevels NestedMvpBornIxAll NestedMvpBetaChain NestedMvpBornSortEq.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Local Abbreviation bres := (option (mvp_btab * inductive * mvp_key * list term)).

(** ** The parallel view *)

Inductive nested_field_view_u :=
| nfu_plain (v : nested_field_view)
| nfu_up (s s' : sort) (v : nested_field_view).

Definition nfu_view (w : nested_field_view_u) : nested_field_view :=
  match w with nfu_plain v | nfu_up _ _ v => v end.

Definition nested_field_source_u owner u (w : nested_field_view_u) : term :=
  nested_field_source owner u (nfu_view w).

Definition nested_field_target_u owner u originals (w : nested_field_view_u) : term :=
  match w with
  | nfu_plain v => nested_field_target owner u originals v
  | nfu_up s s' v => tUp s s' (nested_field_target owner u originals v)
  end.

Lemma nested_field_target_u_plain owner u o v :
  nested_field_target_u owner u o (nfu_plain v) = nested_field_target owner u o v.
Proof. reflexivity. Qed.

Lemma nested_field_source_u_view owner u w :
  nested_field_source_u owner u w = nested_field_source owner u (nfu_view w).
Proof. reflexivity. Qed.

(** ** Typing: [type_Up] *)

Lemma nested_field_target_u_up_typed {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {orc : mvp_orc} (Σ : global_env_ext) {hs : mvp_up_sound (global_ext_constraints Σ)} Γ owner u o v s s' :
  Σ ;;; Γ |- nested_field_target owner u o v : tSort s -> mvp_upb s s' -> wf_sort Σ s' ->
  Σ ;;; Γ |- nested_field_target_u owner u o (nfu_up s s' v) : tSort s'.
Proof. intros h hu w. cbn. exact (type_Up _ _ _ _ _ h w (mvp_up_sound_prf _ _ hu)). Qed.

(** ** Born checks with the lift arm *)

Section FieldU.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key) (mt : mutual_inductive_body) (norigs : nat).
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool)
  (cv : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t).
Context (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).

Let bat := mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc.
Let fsort := mvp_born_fsort sb Σ target C cmd k kc.
Let csort := mvp_born_csort Σ T.
Let sortb_e := mvp_born_sortb_n3e sb Σ target T C cmd k kc.

(** The strict arm: the copy sort is below the field sort (oracle). *)
Definition mvp_born_upb_n3 (q : nat) (d : context_decl) (r : bres) : bool :=
  match csort r with
  | Some s => mvp_upb s (fsort q d) && (relevance_of_sort (fsort q d) == relevance_of_sort d.(decl_sort))
  | None => false
  end.

Definition mvp_born_sortb_n3u (q : nat) (d : context_decl) (r : bres) : bool :=
  sortb_e q d r || mvp_born_upb_n3 q d r.

Lemma mvp_born_sortb_n3u_of q d r : sortb_e q d r -> mvp_born_sortb_n3u q d r.
Proof. rw /mvp_born_sortb_n3u. by move=> ->. Qed.

(** The born compile with the lift: lifted exactly when the two-sided test
    fails and the copy sort is known. *)
Definition mvp_born_lift (q : nat) (d : context_decl) (r : bres) (v : nested_field_view) : nested_field_view_u :=
  if sortb_e q d r then nfu_plain v
  else match csort r with Some s => nfu_up s (fsort q d) v | None => nfu_plain v end.

Definition mvp_copy_field_bu (q : nat) (d : context_decl) : nested_field_view_u :=
  let v := mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc q d.(decl_type) in
  match bat q d.(decl_type) with
  | Some _ => mvp_born_lift q d (bat q d.(decl_type)) v
  | None => nfu_plain v
  end.

Lemma mvp_born_lift_view q d r v : nfu_view (mvp_born_lift q d r v) = v.
Proof. rw /mvp_born_lift. destruct sortb_e; [done|]. by destruct csort. Qed.

Lemma mvp_copy_field_bu_view q d :
  nfu_view (mvp_copy_field_bu q d) = mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc q d.(decl_type).
Proof. rw /mvp_copy_field_bu. destruct bat; [exact (mvp_born_lift_view _ _ _ _)|done]. Qed.

Lemma mvp_copy_field_bu_plain q d : sortb_e q d (bat q d.(decl_type)) ->
  mvp_copy_field_bu q d = nfu_plain (mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc q d.(decl_type)).
Proof. rw /mvp_copy_field_bu /mvp_born_lift. destruct bat; [by move=> ->|done]. Qed.

(** Typing of an accepted born field: the underlying copy reference typed
    at the copy sort gives the (possibly lifted) field at the field sort. *)
Lemma mvp_born_lift_typed {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σt : global_env_ext) (wfΣ : wf Σt) {hs : mvp_up_sound (global_ext_constraints Σt)}
  Γ owner u o q d r v s :
  mvp_born_sortb_n3u q d r -> csort r = Some s -> wf_sort Σt (fsort q d) ->
  Σt ;;; Γ |- nested_field_target owner u o v : tSort s ->
  (Σt ;;; Γ |- nested_field_target_u owner u o (mvp_born_lift q d r v) : tSort (fsort q d)) ×
  (relevance_of_sort (fsort q d) = relevance_of_sort d.(decl_sort)).
Proof.
  intros hb hc hw ht. rw /mvp_born_lift.
  destruct (sortb_e q d r) eqn:he.
  - destruct (mvp_born_sortb_n3e_sound (ϕ := global_ext_constraints Σt) _ _ _ _ _ _ _ _ _ _ _ he)
      as [s0 [hc0 [heq [hr _]]]].
    rw -/csort hc in hc0. injection hc0 as <-. split; [|exact hr].
    cbn. refine (mvp_resort_ty Σt wfΣ ht _ hw). by apply eq_sort_sym.
  - move: hb. rw /mvp_born_sortb_n3u he /= /mvp_born_upb_n3 hc. move=> /andP [hu hr].
    split; [exact (nested_field_target_u_up_typed Σt Γ owner u o v s (fsort q d) ht hu hw)|].
    by apply/eqb_eq.
Qed.

Definition mvp_born_fieldb_n3u (q : nat) (d : context_decl) : bool :=
  let r := bat q d.(decl_type) in
  mvp_born_ixcv_at_n3a sb Σ target md ik keys mt norigs lk oki cv ue T C cmd k kc Tc q r &&
  mvp_born_sortb_n3u q d r &&
  match r with Some (_, _, _, idx) => mvp_born_capb_n3 sb Σ target md T C cmd k kc Tc q idx | None => false end.

Fixpoint mvp_born_fields_okb_n3u (q : nat) (F : context) : bool :=
  match F with
  | [] => true
  | d :: F =>
    match bat q d.(decl_type) with
    | Some _ => mvp_born_fieldb_n3u q d
    | None => true
    end && mvp_born_fields_okb_n3u (S q) F
  end.

Lemma mvp_born_fieldb_n3u_of q d :
  mvp_born_fieldb_n3e sb Σ target md ik keys mt norigs lk oki cv ue T C cmd k kc Tc q d -> mvp_born_fieldb_n3u q d.
Proof.
  rw /mvp_born_fieldb_n3e /mvp_born_fieldb_n3u -/bat.
  move=> /andP [/andP [h1 h2] h3]. by rw h1 (mvp_born_sortb_n3u_of _ _ _ h2) h3.
Qed.

Lemma mvp_born_fieldb_n3u_inst q d : mvp_born_fieldb_n3u q d ->
  ∑ T' ind' k' idx c' b, (bat q d.(decl_type) = Some (T', ind', k', idx)) ×
    (mvp_bcontainer Σ ind' = Some (c', b)) ×
    mvp_born_ixcvb_a lk oki cv ue (mvp_bixk_fctx_n3 sb Σ target md ik keys mt norigs T C cmd k kc Tc q) T k' b idx.
Proof.
  rw /mvp_born_fieldb_n3u /mvp_born_ixcv_at_n3a -/bat.
  destruct (bat q d.(decl_type)) as [[[[T' ind'] k'] idx]|]; [|by rw /= ?andbF ?andFb].
  destruct (mvp_bcontainer Σ ind') as [[c' b]|] eqn:e; [|by rw /= ?andbF ?andFb].
  move=> /andP [/andP [h _] _]. by exists T', ind', k', idx, c', b.
Qed.

Lemma mvp_born_fieldb_n3u_sort q d : mvp_born_fieldb_n3u q d -> mvp_born_sortb_n3u q d (bat q d.(decl_type)).
Proof. rw /mvp_born_fieldb_n3u -/bat. by move=> /andP [/andP [_ ->] _]. Qed.

Lemma mvp_born_fields_okb_n3u_nth q F i d : mvp_born_fields_okb_n3u q F -> nth_error F i = Some d ->
  isSome (bat (q + i) d.(decl_type)) -> mvp_born_fieldb_n3u (q + i) d.
Proof.
  induction F as [|d0 F IH] in q, i |- *; [by destruct i|]. cbn.
  move/andP => [h1 h2]. destruct i as [|i]; cbn.
  - move=> [= <-]. rw Nat.add_0_r. by destruct bat.
  - intros hn. rw -Nat.add_succ_comm. exact (IH _ _ h2 hn).
Qed.

Lemma mvp_born_fields_okb_n3u_of q F :
  mvp_born_fields_okb_n3e sb Σ target md ik keys mt norigs lk oki cv ue T C cmd k kc Tc q F ->
  mvp_born_fields_okb_n3u q F.
Proof.
  induction F as [|d F IH] in q |- *; [done|]. cbn. rw -/bat.
  move/andP => [h1 h2]. apply/andP; split; [|exact (IH _ h2)].
  destruct (bat q d.(decl_type)); [exact (mvp_born_fieldb_n3u_of _ _ h1)|done].
Qed.
End FieldU.

Section AllU.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_born_allb_n3u_k (ik keys : list mvp_key) (mt : mutual_inductive_body) (norigs : nat)
  lk oki cv ue (T : mvp_btab) (k : mvp_key) : bool :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in
    forallb (fun b => forallb (fun c => let Tc := List.rev c.(cstr_args) in
      mvp_born_fields_okb_n3u sb Σ target md ik keys mt norigs lk oki cv ue T k.1.1 cmd k kc Tc 0 Tc) b.(ind_ctors)) cmd.(ind_bodies)
  | None => true
  end.

Definition mvp_born_allb_n3u lk oki cv ue (b : mvp_bshared) : bool :=
  forallb (mvp_born_allb_n3u_k b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_mt) #|b.(bsh_sh).(msh_origs)|
    lk oki cv ue b.(bsh_T)) (mvp_bkeys b.(bsh_T)).

Lemma mvp_born_allb_n3u_of lk oki cv ue b :
  mvp_born_allb_n3e sb Σ target md lk oki cv ue b -> mvp_born_allb_n3u lk oki cv ue b.
Proof.
  rw /mvp_born_allb_n3e /mvp_born_allb_n3u. move/forallb_forall => h.
  apply forallb_forall => k hk. move: (h k hk). rw /mvp_born_allb_n3e_k /mvp_born_allb_n3u_k.
  destruct mvp_container as [cmd|]; [|done].
  move/forallb_forall => h1. apply forallb_forall => bd hb. move/forallb_forall: (h1 bd hb) => h2.
  apply forallb_forall => c hc. apply mvp_born_fields_okb_n3u_of; exact (h2 c hc).
Qed.

Definition mvp_born_okb_n3u lk oki cv (b : mvp_bshared) : bool :=
  let L := mvp_tab_levels Σ md b.(bsh_T) in
  if mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) then
  if mvp_born_allb_n3u lk oki cv (Some L) b then
  if mvp_born_ctorsb_n3 sb Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_keyb_n3 sb Σ kn target md b then
  if mvp_copies_validb_bsh Σ kn target md b then
  if mvp_copy_capb_n3_l sb Σ kn target md L b then mvp_origs_validb_bsh kn target md b
  else false else false else false else false else false else false else false.

Lemma mvp_born_okb_n3u_of lk oki cv b :
  mvp_born_okb_n3e sb Σ kn target md lk oki cv b -> mvp_born_okb_n3u lk oki cv b.
Proof.
  rw /mvp_born_okb_n3e /mvp_born_okb_n3u.
  destruct mvp_bixk_closedb_n2; [|done].
  destruct (mvp_born_allb_n3e _ _ _ _ _ _ _ _ _) eqn:e; [|done].
  by rw (mvp_born_allb_n3u_of _ _ _ _ _ e).
Qed.
End AllU.

(* ---- run 212: merged from ModelNestedBornUp.v ---- *)
Module ModelNestedBornUp.
(** * Run 99 (D98-1 (a')): the model reading of the lifted field view

    [nested_field_target_u] (NestedMvpBornUp.v) wraps a compiled field in
    [tUp s s'].  The model interpretation erases lifts ([interp] of
    [tUp _ _ A] is [interp] of [A]), so the lifted case reduces to the
    unlifted one:
    - [interp_nested_field_target_u];
    - [specialized_field_interpretation_monotone_u]: the run-1 monotonicity
      theorem ([specialized_field_interpretation_monotone]) for the
      underlying view [nfu_view w].
    No new hypothesis; the model files are unchanged. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.ModelRecursive MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations NestedMvpBornUp.ModelNestedSyntax.
Module ModelNestedBornUp (Import Z : IZFU).
Module Import S := ModelNestedSyntax.ModelNestedSyntax Z.
Import S.M.

Lemma interp_nested_field_target_u g v γ owner u o w :
  interp g v γ (nested_field_target_u owner u o w) = interp g v γ (nested_field_target owner u o (nfu_view w)).
Proof. now destruct w. Qed.

Theorem specialized_field_interpretation_monotone_u source target md originals (Σ : global_env_ext) Γ w
  (valid : nested_field_valid source target md originals Γ (nfu_view w)) g bound R R' :
  fam_le R R' -> forall v env,
  interp (gfam g target bound R) v env (nested_field_target_u target (abstract_ind_instance md) originals w) ⊂
  interp (gfam g target bound R') v env (nested_field_target_u target (abstract_ind_instance md) originals w).
Proof.
  intros hle v env. rewrite !interp_nested_field_target_u.
  exact (specialized_field_interpretation_monotone source target md originals Σ Γ _ valid g bound R R' hle v env).
Qed.
End ModelNestedBornUp.
End ModelNestedBornUp.
