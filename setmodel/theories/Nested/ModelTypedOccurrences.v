(* Distributed under the terms of the MIT license. *)
(** * Task 4: occurrence facts derived from typing

    A well-typed term only mentions inductive blocks that are declared, at
    an index within the declared block.  [typed_ind_occ_ok] proves it by
    [typing_ind_env]; the derivations of the formerly checked MVP premises
    [mvp_params_noocb] and [mvp_bounded_okb] follow.  The closedness
    conjunct of [mvp_source_okb] ([mvp_source_closedb]) follows from the
    closedness of typed terms ([subject_closed]). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICClosedTyp PCUICNatLiteralShape.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization ModelNestedGenv NestedMvpTarget.

Set Default Goal Selector "!".

(** The inductive [ind] is declared in [Σ], with an index in range. *)
Definition decl_indb (Σ : global_env) (ind : inductive) : bool :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl m) => ind.(inductive_ind) <? #|m.(ind_bodies)|
  | _ => false
  end.

Lemma ctx_inst_ind_occ {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {p Γ args Δ} :
  ctx_inst (fun Γ t T => (Σ ⨾ Γ ⊢ t : T) × ind_occ_ok p t) Γ args Δ ->
  forallb (ind_occ_ok p) args.
Proof. induction 1; cbn; auto. now rw t0.2. Qed.

Lemma ind_occ_ok_no_ind_occ (p : inductive -> bool) x t :
  (forall i, p i -> x <> i.(inductive_mind)) -> ind_occ_ok p t -> no_ind_occ x t.
Proof.
  intros hp. induction t using term_forall_list_ind; cbn; intros h; rtoProp; try solve_all.
  all: try (repeat split; solve_all; try (apply/negP; move/eqP; now apply hp); fail).
  all: try (unfold test_def in *; cbn in *; rtoProp; intuition eauto; fail).
  all: try (match goal with pr : PCUICPrimitive.prim_val _ |- _ => destruct pr as [? []]; cbn in *; rtoProp; solve_all end).
  all: try (match goal with |- context [?y == ?m] => destruct (eqb_spec y m) as [e|]; [exfalso; eapply hp; [eassumption|exact e]|reflexivity] end; fail).
  all: repeat match goal with |- context [?y == ?m] => destruct (eqb_spec y m) as [e|];
    [exfalso; match goal with hpi : is_true (?q ?i) |- _ => exact (hp i hpi e) end|] end.
  all: cbn; rtoProp; auto.
Qed.

Lemma lift_sort_typ {Q : term -> term -> Type} {tm A s r} :
  lift_typing0 Q (Judge tm A (Some s) r) -> Q A (tSort s).
Proof. intros [h1 [s' [h2 [[e _]]]]]. cbn in e. now subst s'. Qed.

Lemma decl_indb_fresh (Σ : global_env) x i :
  lookup_env Σ x = None -> decl_indb Σ i -> x <> i.(inductive_mind).
Proof. unfold decl_indb. intros hn hd ->. now rw hn in hd. Qed.

Section Typed.
Context {positivity_criterion : PositivityCriterion}.

Lemma declared_inductive_decl_indb {cf : checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ} {ind mdecl idecl} :
  declared_inductive Σ ind mdecl idecl -> decl_indb Σ ind.
Proof.
  intros d. destruct (declared_inductive_to_gen (wfΣ := wfΣ) d) as [hm hi].
  unfold declared_minductive_gen in hm. unfold decl_indb. rw hm.
  apply Nat.ltb_lt, nth_error_Some. now rw hi.
Qed.

Lemma registered_decl_indb (Σ : global_env) ind :
  registered_inductive Σ ind -> decl_indb Σ ind.
Proof.
  unfold registered_inductive, decl_indb. destruct lookup_env as [[|m]|]; try discriminate.
  intros h. apply Nat.ltb_lt, nth_error_Some. destruct nth_error; congruence.
Qed.

Theorem typecheck_ind_occ_ok {cf : checker_flags} {gc : GuardChecker} :
  env_prop (fun Σ Γ t T => ind_occ_ok (decl_indb Σ.1) t)
           (fun Σ Γ j => lift_wfb_term (ind_occ_ok (decl_indb Σ.1)) j)
           (fun Σ Γ => unit).
Proof.
  apply typing_ind_env; intros; cbn in *; rtoProp; auto.
  - destruct X as (Htm & s & (_ & Hty) & _). unfold lift_wfb_term.
    destruct (j_term j); cbn in *; rtoProp; [destruct Htm|]; auto.
  - unfold lift_wfb_term in H0; cbn in H0; rtoProp; auto.
  - split; [exact (declared_inductive_decl_indb (wfΣ := wfΣ) isdecl)|exact (ctx_inst_ind_occ X0)].
  - split; [exact (declared_inductive_decl_indb (wfΣ := wfΣ) isdecl.p1)|exact (ctx_inst_ind_occ X0)].
  - pose proof (ctx_inst_ind_occ X2) as hpi. rw forallb_app in hpi. rtoProp. subst indices.
    repeat split; auto; [exact (declared_inductive_decl_indb (wfΣ := wfΣ) isdecl)|].
    clear -X4. induction X4; cbn; auto. rw IHX4 andb_true_r. repeat match goal with h : _ × _ |- _ => destruct h end; auto.
  - split; [exact (declared_inductive_decl_indb (wfΣ := wfΣ) isdecl.p1.p1)|auto].
  - unfold test_def, on_def_type, on_def_body, lift_wfb_term in *; cbn in *. solve_all.
  - unfold test_def, on_def_type, on_def_body, lift_wfb_term in *; cbn in *. solve_all.
  - match goal with h : primitive_typing_hyps _ _ _ _ |- _ => destruct h end; cbn; auto.
    rtoProp. repeat split; auto. solve_all.
  - unfold decl_indb; cbn.
    match goal with
    | found : lookup_env _ _ = Some (InductiveDecl _) |- _ => rw found
    end.
    apply Nat.ltb_lt, nth_error_Some.
    now rw (literal_rule_body_lookup _ _ view).
  - (* string literal: the registration declares the four blocks *)
    repeat match goal with h : context [string_registered _ _] |- _ =>
      unfold string_registered, string_names_inductives in h; cbn [forallb] in h end.
    rtoProp. repeat split; auto; apply registered_decl_indb; assumption.
Qed.

Lemma typed_ind_occ_ok {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ t T :
  wf Σ.1 -> Σ ⨾ Γ ⊢ t : T -> ind_occ_ok (decl_indb Σ.1) t.
Proof. intros wfΣ ty. exact (env_prop_typing typecheck_ind_occ_ok Σ wfΣ Γ t T ty). Qed.


Lemma wf_local_ind_occ {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ :
  wf Σ.1 -> wf_local Σ Γ -> forallb (fun d => ind_occ_ok (decl_indb Σ.1) d.(decl_type)) Γ.
Proof.
  intros wfΣ. induction 1; cbn; try reflexivity.
  all: apply/andP; split; [|assumption].
  all: match goal with h : _ |- _ => pose proof (lift_sort_typ h) as hty end.
  all: exact (typed_ind_occ_ok _ _ _ _ wfΣ hty).
Qed.

Lemma sorts_local_ctx_ind_occ {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ Δ us :
  wf Σ.1 -> sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forallb (fun d => ind_occ_ok (decl_indb Σ.1) d.(decl_type)) Δ.
Proof.
  intros wfΣ. induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn; [reflexivity| |].
  - intros [hΔ hj]. rw (IH _ hΔ) andb_true_r. pose proof (lift_sort_typ hj) as hty.
    exact (typed_ind_occ_ok _ _ _ _ wfΣ hty).
  - destruct us as [|u us]; [intros []|]. intros [hΔ [hj _]].
    rw (IH _ hΔ) andb_true_r. pose proof (lift_sort_typ hj) as hty.
    exact (typed_ind_occ_ok _ _ _ _ wfΣ hty).
Qed.

(** ** Task 4: [mvp_params_noocb] follows from typing *)
Theorem mvp_params_noocb_typed {cf : checker_flags} {gc : GuardChecker} univs retro rest kn md :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  forallb (fun d => no_ind_occ kn d.(decl_type) && no_ind_occ (mvp_target_name rest kn) d.(decl_type)) md.(ind_params).
Proof.
  intros wfr hfresh hon.
  have hall := wf_local_ind_occ (mk_global_env univs rest retro, md.(ind_universes)) _ wfr (onParams hon).
  eapply forallb_impl; [|exact hall]. intros d _ h. cbn in h.
  apply/andP; split; (eapply ind_occ_ok_no_ind_occ; [|exact h]); intros i hi; (eapply decl_indb_fresh; [|exact hi]).
  - exact (proj1 (fresh_global_iff_lookup_global_None _ _) hfresh).
  - exact (proj1 (fresh_global_iff_lookup_global_None _ _) (mvp_target_name_fresh rest kn)).
Qed.

(** ** Task 4: [mvp_bounded_okb] follows from typing *)
Theorem mvp_bounded_okb_typed {cf : checker_flags} {gc : GuardChecker} univs retro rest kn md :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  forallb (fun b => forallb (fun c => forallb (fun d =>
    ind_occ_ok (kn_bounded kn #|md.(ind_bodies)|) d.(decl_type)) c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).
Proof.
  intros wfr hfresh hud hon.
  destruct wfr as [hu hd]. destruct hu as [hu].
  have wfa := wf_arities_env hu hd hfresh hud hon.
  have hb := onInductives hon.
  apply All_forallb. eapply Alli_All; [exact hb|]. intros i b ob. cbn.
  apply All_forallb. have hc := onConstructors ob. clear -hc wfa.
  induction hc; constructor; [|exact IHhc].
  have h := sorts_local_ctx_ind_occ _ _ _ _ wfa (on_cargs r).
  eapply forallb_impl; [|exact h]. intros d _ hd. cbn in hd.
  eapply ind_occ_ok_impl; [|exact hd]. intros ind. unfold decl_indb, kn_bounded. cbn.
  destruct (inductive_mind ind == kn); cbn; [now rw length_map|auto].
Qed.

Lemma sorts_local_ctx_fields_closed {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ Δ us :
  wf Σ.1 -> sorts_local_ctx (lift_typing typing) Σ Γ Δ us -> mvp_fields_closedb #|Γ| 0 (List.rev Δ).
Proof.
  intros wfΣ. induction Δ as [|[na [b|] ty] Δ IH] in us |- *; cbn; [reflexivity| |].
  - intros [hΔ hj]. rw mvp_fields_closedb_app (IH _ hΔ) /= andb_true_r.
    have hc := subject_closed (wfΣ:=wfΣ) (lift_sort_typ hj). rw app_context_length in hc. now rw List.length_rev.
  - destruct us as [|u us]; [intros []|]. intros [hΔ [hj _]].
    rw mvp_fields_closedb_app (IH _ hΔ) /= andb_true_r.
    have hc := subject_closed (wfΣ:=wfΣ) (lift_sort_typ hj). rw app_context_length in hc. now rw List.length_rev.
Qed.

(** ** Task 4: the closedness conjunct of [mvp_source_okb] follows from typing *)
Theorem mvp_fields_closed_typed {cf : checker_flags} {gc : GuardChecker} univs retro rest kn md :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_source_closedb md.
Proof.
  intros wfr hfresh hud hon.
  destruct wfr as [hu hd]. destruct hu as [hu].
  have wfa := wf_arities_env hu hd hfresh hud hon.
  have hb := onInductives hon.
  apply All_forallb. eapply Alli_All; [exact hb|]. intros i b ob. cbn.
  apply All_forallb. have hc := onConstructors ob. clear -hc wfa.
  induction hc; constructor; [|exact IHhc].
  exact (sorts_local_ctx_fields_closed _ _ _ _ wfa (on_cargs r)).
Qed.

(** The typing data of an inductive declared in a well-formed environment,
    over the declarations before it. *)
Lemma on_global_decls_lookup_ind {cf : checker_flags} {gc : GuardChecker} univs retro decls c cmd :
  on_global_decls (lift_typing typing) univs retro decls ->
  lookup_global decls c = Some (InductiveDecl cmd) ->
  ∑ pre, on_global_decls (lift_typing typing) univs retro pre ×
    on_global_decls_data (lift_typing typing) univs retro pre c (InductiveDecl cmd) ×
    (forall x, fresh_global x decls -> fresh_global x pre).
Proof.
  intros h. induction h as [|Σ kn d h IH o]; cbn; [discriminate|].
  match goal with |- context [eqb ?a ?b] => destruct (eqb a b) eqn:he;
    [have e : a = b by (apply/eqb_spec; exact he)|] end.
  - subst. intros [= <-]. exists Σ. split; [exact h|split; [exact o|]].
    intros x hx. now inversion hx.
  - intros e. destruct (IH e) as [pre [hp [hd hf]]]. exists pre. split; [exact hp|split; [exact hd|]].
    intros x hx. apply hf. now inversion hx.
Qed.

(** ** The fields of a container declared before a fresh name [x] do not
    mention [x], and reach the container's own bodies at indices in range. *)
Theorem container_fields_typed {cf : checker_flags} {gc : GuardChecker} univs retro rest x c cmd :
  wf (mk_global_env univs rest retro) -> fresh_global x rest ->
  lookup_global rest c = Some (InductiveDecl cmd) ->
  forallb (fun bc => forallb (fun ct => forallb (fun d => no_ind_occ x d.(decl_type) &&
      ind_occ_ok (kn_bounded c #|cmd.(ind_bodies)|) d.(decl_type)) ct.(cstr_args)) bc.(ind_ctors))
    cmd.(ind_bodies).
Proof.
  intros wfr hx hc. destruct wfr as [hu hd]. destruct hu as [hu].
  destruct (on_global_decls_lookup_ind _ _ _ _ _ hd hc) as [pre [hpre [od hf]]].
  have hon := on_global_decl_d _ _ _ _ _ _ od.
  have wfa := wf_arities_env hu hpre (kn_fresh _ _ _ _ _ _ od) (on_udecl_udecl _ _ _ _ _ _ od) hon.
  have hxc : x <> c.
  { intros ->. move: hx => /fresh_global_iff_lookup_global_None. now rw hc. }
  have hxp := proj1 (fresh_global_iff_lookup_global_None _ _) (hf x hx).
  have hb := onInductives hon.
  apply All_forallb. eapply Alli_All; [exact hb|]. intros i b ob. cbn.
  apply All_forallb. have hcs := onConstructors ob. clear -hcs wfa hxc hxp.
  induction hcs; constructor; [|exact IHhcs].
  have h := sorts_local_ctx_ind_occ _ _ _ _ wfa (on_cargs r).
  eapply forallb_impl; [|exact h]. intros d _ hd. cbn in hd. apply/andP; split.
  - eapply ind_occ_ok_no_ind_occ; [|exact hd]. intros ind hi. eapply decl_indb_fresh; [|exact hi].
    cbn. match goal with |- context [eqb ?a ?b] => destruct (eqb_spec a b) end; [congruence|exact hxp].
  - eapply ind_occ_ok_impl; [|exact hd]. intros ind. unfold decl_indb, kn_bounded. cbn.
    destruct (inductive_mind ind == c); cbn; [now rw length_map|auto].
Qed.

(** ** G6b: the index telescopes of a typed block do not mention the block *)
Lemma no_ind_occ_it_mkProd x (Δ : context) : forall s T,
  no_ind_occ x (it_mkProd_or_LetIn Δ s T) -> forallb (fun d => no_ind_occ x d.(decl_type)) Δ && no_ind_occ x T.
Proof.
  induction Δ as [|d Δ IH]; intros s T; [cbn; by move=> ->|].
  change (it_mkProd_or_LetIn (d :: Δ) s T) with
    (it_mkProd_or_LetIn Δ (sort_of_prod_or_LetIn d s) (mkProd_or_LetIn d s T)).
  move=> /IH /andP [h1 h]. cbn. rw h1 andb_true_r.
  destruct d as [na [b|] ty sd]; cbn in h |- *; move: h; rtoProp; intuition auto.
Qed.

Theorem mvp_indices_nooc_typed {cf : checker_flags} {gc : GuardChecker} univs retro rest kn md :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  forallb (fun b => forallb (fun d => no_ind_occ kn d.(decl_type)) b.(ind_indices)) md.(ind_bodies).
Proof.
  intros wfr hfresh hon.
  apply All_forallb. eapply Alli_All; [exact (onInductives hon)|]. intros i b ob. cbn.
  destruct (onArity ob) as [_ [s' [ht _]]]. rw (ind_arity_eq ob) in ht.
  have h := typed_ind_occ_ok (mk_global_env univs rest retro, md.(ind_universes)) _ _ _ wfr ht.
  have h' := ind_occ_ok_no_ind_occ _ kn _ (fun j hj => decl_indb_fresh (mk_global_env univs rest retro) kn j
    (proj1 (fresh_global_iff_lookup_global_None _ _) hfresh) hj) h.
  move: (no_ind_occ_it_mkProd _ _ _ _ h') => /andP [_ h2].
  by move: (no_ind_occ_it_mkProd _ _ _ _ h2) => /andP [-> _].
Qed.

End Typed.
