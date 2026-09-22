(* Distributed under the terms of the MIT license. *)
(** The substitution that irrelevant iota reduces with.

    [cumul_iota_irrel] instantiates its branch with [make_projections], one
    entry per assumption of the branch context. Each entry is a MATCH on the
    scrutinee, not a projection, so there is no constructor application to
    invert and no appeal to [cumul_proj]: every entry is typed by
    [type_Case] outright. That is what separates this obligation from
    [proj_arg_typing_stmt], which is blocked (COMPLETENESS_PLAN.md section
    3b).

    The rule's new [ind_relevance] premise is what makes the entries
    typeable. [case_side_conditions.elim_relevance] asks that the motive of
    each generated match, which is a FIELD's type, live at a sort of
    relevance [Irrelevant]; [ind_relevance_compat] turns the premise into
    [ind_sort = sProp] and [prop_record_ctor_sorts_gen] then puts every field
    in [sProp]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICContextSubst PCUICSubslet PCUICSubstitution
     PCUICEquality PCUICGlobalEnv PCUICWeakeningEnv PCUICValidity
     PCUICOpenStatementsCore PCUICValidityFull PCUICIotaTyping
     PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWeakeningTyp
     PCUICProjTypeValid PCUICProjFieldSort PCUICRenameTyp PCUICSubstCongr.
From MetaRocq.PCUIC Require Import PCUICCasePredicate PCUICValidityCase
     PCUICTypeJoin.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCaseRelevance
     PCUICCaseDiscriminator PCUICNormalRename PCUICBranchSpine
     PCUICAlgoConvCompleteness.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Set Default Goal Selector "!".
Local Open Scope type_scope.

(* ========================================================================== *)
(** * 0. The variables a suffix of the branch context occupies               *)
(* ========================================================================== *)

(** The emitted matches replace the branch context's assumptions; the
    comparison below needs the other substitution for the same telescope,
    the one that gives each assumption back as the VARIABLE it already is.
    [var_spine n Δ] is that substitution for a suffix [Δ] whose head sits at
    index [n]: its [i]-th entry is [tRel (n + i)], in [subslet] order, so the
    head of [Δ] comes first. *)
Fixpoint var_spine (n : nat) (Δ : context) : list term :=
  match Δ with
  | [] => []
  | _ :: Δ' => tRel n :: var_spine (S n) Δ'
  end.

Lemma var_spine_length n Δ : #|var_spine n Δ| = #|Δ|.
Proof.
  induction Δ as [|d Δ ih] in n |- *; cbn; [reflexivity|now rewrite ih].
Qed.

Lemma nth_error_var_spine n Δ i :
  i < #|Δ| -> nth_error (var_spine n Δ) i = Some (tRel (n + i)).
Proof.
  induction Δ as [|d Δ ih] in n, i |- *; cbn; [lia|].
  destruct i as [|i]; cbn.
  - intros _. now rewrite Nat.add_0_r.
  - intro h. rewrite (ih (S n) i ltac:(lia)). do 2 f_equal. lia.
Qed.

(** Substituting the variables back is the weakening that inserts the
    declarations they were displaced by: a term over [Γ ,,, Δ], lifted past
    both [Δ]'s copy and the [n] declarations in front of it, comes back to
    the plain lift by [n].  The two sides are equal as SUBSTITUTIONS, so the
    sigma calculus settles it pointwise. *)
Lemma subst_var_spine n Δ T :
  subst (var_spine n Δ) 0 (lift (n + #|Δ|) #|Δ| T) = lift0 n T.
Proof.
  autorewrite with sigma. apply PCUICSigmaCalculus.inst_ext. intro x.
  autorewrite with sigma.
  unfold PCUICSigmaCalculus.subst_compose.
  rewrite PCUICSigmaCalculus.Upn_eq.
  destruct (Nat.ltb_spec x #|Δ|) as [hx|hx].
  - (* a variable of [Δ] itself: the entry the spine holds for it *)
    rewrite (PCUICSigmaCalculus.subst_idsn_consn_lt hx). cbn.
    rewrite (PCUICSigmaCalculus.subst_consn_lt (l := var_spine n Δ) (i := x));
      [now rewrite var_spine_length|].
    unfold PCUICSigmaCalculus.subst_fn.
    rewrite (nth_error_var_spine n Δ x hx). reflexivity.
  - (* a variable of the ambient context: both sides shift it by [n] *)
    rewrite (PCUICSigmaCalculus.subst_consn_ge
               (l := PCUICSigmaCalculus.idsn #|Δ|) (i := x));
      [now rewrite PCUICSigmaCalculus.idsn_length|].
    rewrite PCUICSigmaCalculus.idsn_length.
    unfold PCUICSigmaCalculus.subst_compose, PCUICSigmaCalculus.shiftk. cbn.
    rewrite (PCUICSigmaCalculus.subst_consn_ge (l := var_spine n Δ));
      [rewrite var_spine_length; lia|].
    unfold PCUICSigmaCalculus.ids, PCUICSigmaCalculus.shiftk.
    rewrite var_spine_length. f_equal. lia.
Qed.

Section IotaIrrelSubslet.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The declaration data of the rule, with the relevance premise it now
    carries. *)
Context (ci : case_info) (mdecl : mutual_inductive_body)
        (idecl : one_inductive_body) (cdecl : constructor_body).
Context (isdecl : declared_inductive Σ ci.(ci_ind) mdecl idecl).
Context (hindrel : idecl.(ind_relevance) = Irrelevant).
Context (hctors : idecl.(ind_ctors) = [cdecl]).
Context (helim : forall s', is_allowed_elimination idecl.(ind_kelim) s').

(** [ind_relevance_compat] is the invariant of [on_ind_body] that ties the
    stored relevance to the declared sort. Only [sProp] has family [fProp],
    so the premise pins the sort outright. *)
Lemma ind_sort_prop : idecl.(ind_sort) = sProp.
Proof using wfΣ isdecl hindrel.
  pose proof (e := ind_relevance_compat (on_declared_inductive isdecl).2).
  rewrite hindrel in e.
  destruct idecl.(ind_sort) as [|u]; [reflexivity|discriminate e].
Qed.

(** Hence every field of the record is a proposition. *)
Lemma fields_prop :
  ∑ cs, sorts_local_ctx (lift_typing typing) (Σ.1, ind_universes mdecl)
    (arities_context (ind_bodies mdecl) ,,, ind_params mdecl) (cstr_args cdecl) cs
    × (forallb Sort.is_prop cs = true).
Proof using wfΣ isdecl hindrel hctors helim.
  eapply prop_record_ctor_sorts_gen.
  - exact isdecl.
  - exact hctors.
  - (* [IntoAny] is what the rule's elimination premise says *)
    pose proof (h := helim Sort.type0).
    destruct idecl.(ind_kelim); [discriminate h|reflexivity].
  - exact ind_sort_prop.
Qed.

(** Reading a binder's relevance off [sorts_local_ctx]. Lets consume no
    entry of the sort list, so the assumption at list position [n] is not in
    general the [n]-th sort; the induction carries both at once. *)
Lemma sorts_local_ctx_binder_irrelevant {Σ' Γ' Δ us} :
  sorts_local_ctx (lift_typing typing) Σ' Γ' Δ us ->
  forallb Sort.is_prop us = true ->
  forall n d, nth_error Δ n = Some d -> decl_body d = None ->
  d.(decl_name).(binder_relevance) = Irrelevant.
Proof using Type.
  induction Δ as [|d0 Δ IH] in us |- *; intros h hp n d e hb;
    [destruct n; discriminate e|].
  destruct d0 as [na [b|] t].
  - (* a let: the sort list is untouched *)
    cbn in h. destruct h as [h1 _].
    destruct n as [|n]; [cbn in e; injection e as <-; discriminate hb|].
    exact (IH us h1 hp n d e hb).
  - destruct us as [|u us]; [cbn in h; contradiction|].
    cbn in h. destruct h as [h1 h2].
    move: hp => /andP [hpu hpus].
    destruct n as [|n].
    + cbn in e. injection e as <-. cbn.
      destruct h2 as (_ & s & _ & eu & er). cbn in eu, er. subst u.
      destruct s as [|us0]; [cbn in er; now symmetry|discriminate hpu].
    + exact (IH us h1 hpus n d e hb).
Qed.

(** Hence every assumption of the constructor's argument context is
    declared irrelevant. *)
Lemma cstr_args_binder_irrelevant n d :
  nth_error (cstr_args cdecl) n = Some d -> decl_body d = None ->
  d.(decl_name).(binder_relevance) = Irrelevant.
Proof using wfΣ isdecl hindrel hctors helim.
  intros e hb.
  destruct fields_prop as (cs & hcs & hprop).
  exact (sorts_local_ctx_binder_irrelevant hcs hprop n d e hb).
Qed.

(** ** Transporting the relevance to the branch context

    [cstr_branch_context] is [cstr_args] under a substitution and a lift,
    and [case_branch_context_gen] then overwrites the binders with the
    branch's own. Substituting and lifting keep the binder and keep a
    declaration an assumption, so the only step that can change a relevance
    is the overwrite, and [eq_context_upto_names] forbids it. *)

Lemma nth_error_cstr_branch_context n d :
  nth_error (cstr_branch_context ci.(ci_ind) mdecl cdecl) n = Some d ->
  ∑ d0, (nth_error (cstr_args cdecl) n = Some d0)
        × (d.(decl_name) = d0.(decl_name))
        × (decl_body d = None <-> decl_body d0 = None).
Proof using Type.
  unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx.
  rewrite nth_error_subst_context.
  destruct (nth_error (lift_context _ _ (subst_context _ _ (cstr_args cdecl))) n)
    as [dl|] eqn:el; cbn; [|discriminate].
  rewrite nth_error_lift_context_eq' in el.
  destruct (nth_error (subst_context _ _ (cstr_args cdecl)) n) as [ds|] eqn:es;
    cbn in el; [|discriminate el].
  rewrite nth_error_subst_context in es.
  destruct (nth_error (cstr_args cdecl) n) as [d0|] eqn:e0;
    cbn in es; [|discriminate es].
  noconf es. noconf el. intro e. noconf e.
  exists d0. split; [reflexivity|]. split.
  - reflexivity.
  - destruct d0 as [na [b|] t]; cbn; split; (discriminate || reflexivity).
Qed.

Lemma nth_error_map2 {A B C} (f : A -> B -> C) (l1 : list A) (l2 : list B) n x :
  nth_error (map2 f l1 l2) n = Some x ->
  ∑ a b, (nth_error l1 n = Some a) × (nth_error l2 n = Some b) × (x = f a b).
Proof using Type.
  induction l1 as [|a l1 IH] in l2, n |- *; cbn; [destruct n; discriminate|].
  destruct l2 as [|b l2]; cbn; [destruct n; discriminate|].
  destruct n as [|n]; cbn.
  - intro e. noconf e. now exists a, b.
  - exact (IH l2 n).
Qed.

(** [inst_case_context] is a substitution after a universe instantiation, so
    it too keeps the binder and the body shape. *)
Lemma nth_error_pre_case_branch_context params puinst n d :
  nth_error (pre_case_branch_context_gen ci.(ci_ind) mdecl cdecl params puinst) n
    = Some d ->
  ∑ d0, (nth_error (cstr_branch_context ci.(ci_ind) mdecl cdecl) n = Some d0)
        × (d.(decl_name) = d0.(decl_name))
        × (decl_body d = None <-> decl_body d0 = None).
Proof using Type.
  unfold pre_case_branch_context_gen, inst_case_context.
  rewrite nth_error_subst_context.
  rewrite nth_error_map.
  destruct (nth_error (cstr_branch_context ci.(ci_ind) mdecl cdecl) n)
    as [d0|] eqn:e0; cbn; [|discriminate].
  intro e. noconf e. exists d0. split; [reflexivity|]. split.
  - reflexivity.
  - destruct d0 as [na [b|] t]; cbn; split; (discriminate || reflexivity).
Qed.

Section Branch.
Context (p : predicate term) (br : branch term).
Context (halpha : eq_context_upto_names br.(bcontext)
                    (cstr_branch_context ci.(ci_ind) mdecl cdecl)).

Let cbctx := case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl.

(** Every assumption of the branch context is declared irrelevant. The
    binders are the BRANCH's, overwritten by [set_binder_name], so the link
    back to the constructor is [eq_context_upto_names], which compares
    annotations and therefore relevances. *)
Lemma cbctx_binder_irrelevant n d :
  nth_error cbctx n = Some d -> decl_body d = None ->
  d.(decl_name).(binder_relevance) = Irrelevant.
Proof using wfΣ isdecl hindrel hctors helim halpha.
  unfold cbctx, case_branch_context, case_branch_context_gen.
  intros e hb.
  destruct (nth_error_map2 _ _ _ _ _ e) as (na0 & dpre & ena & epre & ->).
  cbn in hb |- *.
  rewrite nth_error_map in ena.
  destruct (nth_error br.(bcontext) n) as [dbr|] eqn:ebr; cbn in ena;
    [|discriminate ena].
  noconf ena.
  destruct (All2_nth_error_Some _ _ halpha ebr) as [dc [edc hdc]].
  destruct (nth_error_pre_case_branch_context p.(pparams) p.(puinst) n dpre epre)
    as (dc' & edc' & ename' & ebody').
  rewrite edc in edc'. noconf edc'.
  destruct hdc as [na na' T heq|na na' b T heq].
  - (* an assumption on both sides: the relevance travels along the alpha
       relation and then down to the constructor's own binder *)
    destruct (nth_error_cstr_branch_context n _ edc) as (d0 & e0 & ename & ebody).
    cbn. unfold eq_binder_annot in heq. rewrite heq.
    cbn in ename. rewrite ename.
    eapply cstr_args_binder_irrelevant; [exact e0|].
    apply ebody. reflexivity.
  - (* a definition: the pre-context entry would carry a body too *)
    exfalso. cbn in ebody'. apply ebody' in hb. discriminate hb.
Qed.

(** And so every field's TYPE is irrelevant, which is what the motive of
    each generated match has to be for [elim_relevance]. The sort comes from
    the branch context being well formed; the relevance comes from the
    binder, by the lemma above. *)
Lemma cbctx_field_irrelevant Γ n d :
  wf_local Σ (Γ ,,, cbctx) ->
  nth_error cbctx n = Some d -> decl_body d = None ->
  is_irrelevant typing Σ (Γ ,,, skipn (S n) cbctx) (decl_type d).
Proof using wfΣ isdecl hindrel hctors helim halpha.
  intros wfctx e hb.
  pose proof (hlen := nth_error_Some_length e).
  assert (eapp : nth_error (Γ ,,, cbctx) n = Some d)
    by (rewrite nth_error_app_lt; [exact hlen|exact e]).
  pose proof (od := All_local_env_nth_error wfctx eapp).
  assert (eskip : skipn (S n) (Γ ,,, cbctx) = Γ ,,, skipn (S n) cbctx)
    by (unfold app_context; rewrite skipn_app; rewrite (proj2 (Nat.sub_0_le _ _));
        [lia|rewrite skipn_0; reflexivity]).
  rewrite eskip in od.
  destruct d as [dna dbody dty]. cbn in hb. subst dbody. cbn in od |- *.
  destruct od as (_ & s & hs & _ & er). cbn in hs, er.
  exists s. split; [exact hs|].
  rewrite er. exact (cbctx_binder_irrelevant n _ e eq_refl).
Qed.

(** ** The substitution

    [subslet] and [make_projections] peel the same end of the context, the
    most recent declaration, so the substitution is built by a plain
    induction and no telescope reversal is needed. Each step needs the entry
    typed at the field's type under the entries already built; by
    [context_subst_subst_expand_lets] that is exactly the type
    [make_projections] gives the entry, so the only thing not settled by the
    bookkeeping is the typing of one generated match. *)

Section Subst.
Context (Γ : context) (c : term).

Let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant.
Let bctx := cstr_branch_context ci.(ci_ind) mdecl cdecl.
Let mp (ctx_args : context) :=
  make_projections ci_br c p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
    bctx cbctx ctx_args.

(** The one obligation the bookkeeping leaves: each emitted match is typed
    at its own field's type, with the earlier fields replaced by the earlier
    matches. [type_Case] proves it; nine of the ten side conditions come
    from the outer match and [elim_relevance] is [cbctx_field_irrelevant]. *)
Definition ProjEntryTyping : Type :=
  forall (pre rest : context) (d : context_decl) (s : list term),
    cbctx = pre ++ (d :: rest) ->
    decl_body d = None ->
    subslet Σ Γ s rest ->
    context_subst rest (List.rev (mp rest)) s ->
    Σ ;;; Γ |- hd (tRel 0) (mp (d :: rest))
            : subst0 (mp rest) (expand_lets rest d.(decl_type)).

Context (wfctx : wf_local Σ (Γ ,,, cbctx)).

(** A definition of the branch context is typed under the substitution
    already built. This is the declaration's own judgement, read off the
    context being well formed, and then substituted. *)
Lemma let_entry_typing pre rest d b s :
  cbctx = pre ++ (d :: rest) ->
  decl_body d = Some b ->
  subslet Σ Γ s rest ->
  Σ ;;; Γ |- subst0 s b : subst0 s d.(decl_type).
Proof using All.
  intros e hb hsub.
  assert (enth : nth_error cbctx #|pre| = Some d)
    by (rewrite e nth_error_app_ge; [lia|];
        rewrite Nat.sub_diag; reflexivity).
  pose proof (hlen := nth_error_Some_length enth).
  assert (eapp : nth_error (Γ ,,, cbctx) #|pre| = Some d)
    by (rewrite nth_error_app_lt; [exact hlen|exact enth]).
  pose proof (od := All_local_env_nth_error wfctx eapp).
  assert (eskip : skipn (S #|pre|) (Γ ,,, cbctx) = Γ ,,, rest).
  { unfold app_context. rewrite skipn_app.
    replace (S #|pre| - #|cbctx|) with 0 by lia.
    rewrite skipn_0. f_equal.
    rewrite {1}e skipn_app skipn_all2; [lia|].
    replace (S #|pre| - #|pre|) with 1 by lia. reflexivity. }
  rewrite eskip in od.
  destruct d as [dna dbody dty]. cbn in hb. subst dbody. cbn in od |- *.
  pose proof (hbt := unlift_TermTyp od). cbn in hbt.
  exact (substitution (Γ := Γ) (Γ' := rest) (Δ := []) (s := s) hsub hbt).
Qed.

(** ** The matches and the variables they stand for

    A field's type mentions the EARLIER fields.  Under the branch context
    those are variables; under the substitution the rule reduces with they
    are the emitted matches.  The two substitutions are compared entry by
    entry: each pair proves the same field, and the field is a proposition,
    so [cumul_PI] relates them.  [typing_subst_congr_list] then carries the
    comparison through any type over the telescope, which is what retypes
    the next entry and, in the end, the branch's body.

    The ambient context is not [Γ ,,, cbctx] but any context alpha-equivalent
    to it, because the match the rule emits carries the CONSTRUCTOR's binders
    where the rule's own branch carries its own. Alpha-equality leaves every
    declaration's type alone, so nothing in the argument sees the
    difference. *)
Lemma projs_conv_subslet (Ξ : context) :
  eq_context_upto_names Ξ cbctx -> wf_local Σ (Γ ,,, Ξ) ->
  forall (ctx_args : context) pre s, cbctx = pre ++ ctx_args ->
  assumption_context ctx_args ->
  subslet Σ Γ s ctx_args ->
  conv_subslet (Σ := Σ) (Γ ,,, Ξ)
    (map (lift0 #|Ξ|) s) (var_spine #|pre| ctx_args)
    (lift_context #|Ξ| 0 ctx_args).
Proof using All.
  intros hΞ wfΞ.
  assert (elenΞ : #|Ξ| = #|cbctx|) by exact (All2_length hΞ).
  induction ctx_args as [|d rest IH]; intros pre s e hass hsub.
  - depelim hsub. cbn. constructor.
  - destruct d as [dna dbody dty].
    assert (hb : dbody = None) by (depelim hass; reflexivity). subst dbody.
    destruct s as [|a s0]; [depelim hsub|].
    destruct (subslet_ass_inv hsub) as [hsub0 hty].
    assert (hlens : #|s0| = #|rest|) by exact (subslet_length hsub0).
    assert (elen : #|Ξ| = (S #|pre| + #|rest|)%nat)
      by (rewrite elenΞ e; cbn; rewrite length_app; cbn; lia).
    assert (enth : nth_error cbctx #|pre| = Some (vass dna dty))
      by (rewrite e nth_error_app_ge; [lia|];
          rewrite Nat.sub_diag; reflexivity).
    (* the same declaration in [Ξ], carrying the other binder *)
    destruct (All2_nth_error_Some_r _ _ hΞ enth) as [dΞ [enthΞ hdΞ]].
    depelim hdΞ.
    cbn [var_spine]. rewrite lift_context_snoc0.
    assert (eskip : skipn (S #|pre|) cbctx = rest).
    { rewrite {1}e skipn_app skipn_all2; [cbn; lia|].
      replace (S #|pre| - #|pre|)%nat with 1 by lia. reflexivity. }
    (* the field's sort, and the fact that makes [cumul_PI] apply *)
    destruct (cbctx_field_irrelevant Γ #|pre| _ wfctx enth eq_refl)
      as (sd & hdty & hrelsd).
    cbn in hdty. rewrite eskip in hdty.
    (* the shorter telescope is already related *)
    pose proof (hIH := IH (pre ++ [vass dna dty]) s0
                         ltac:(rewrite e -app_assoc; reflexivity)
                         ltac:(now depelim hass) hsub0).
    rewrite length_app in hIH. cbn [length] in hIH.
    replace (#|pre| + 1)%nat with (S #|pre|) in hIH by lia.
    (* the field's type, under the projections and under the variables *)
    epose proof (substitution (Γ := Γ) (Γ' := rest) (Δ := []) (s := s0)
                   hsub0 hdty) as hdtyG.
    cbn in hdtyG.
    assert (hdtyW : Σ ;;; Γ ,,, Ξ |- lift0 #|Ξ| (subst0 s0 dty)
                    : tSort sd).
    { rewrite subst_context_nil in hdtyG.
      change (tSort sd) with (lift0 #|Ξ| (tSort sd)).
      exact (weakening Σ Γ Ξ _ (tSort sd) wfΣ wfΞ hdtyG). }
    assert (esubst : subst0 (map (lift0 #|Ξ|) s0)
                       (lift #|Ξ| (#|rest| + 0) dty)
                     = lift0 #|Ξ| (subst0 s0 dty)).
    { rewrite -hlens. symmetry. exact (distr_lift_subst dty s0 #|Ξ| 0). }
    assert (evar : subst0 (var_spine (S #|pre|) rest)
                     (lift #|Ξ| (#|rest| + 0) dty)
                   = lift0 (S #|pre|) dty).
    { rewrite Nat.add_0_r elen. exact (subst_var_spine (S #|pre|) rest dty). }
    assert (hvar : Σ ;;; Γ ,,, Ξ |- tRel #|pre| : lift0 (S #|pre|) dty).
    { exact (type_Rel Σ (Γ ,,, Ξ) #|pre| (vass na dty) wfΞ
               ltac:(rewrite nth_error_app_lt;
                     [exact (nth_error_Some_length enthΞ)|exact enthΞ])). }
    pose proof (hw := weakening_typing (Γ := Γ) (Γ' := rest) (Γ'' := Ξ)
                        wfΞ hdty).
    cbn [lift] in hw.
    rewrite Nat.add_0_r in esubst. rewrite Nat.add_0_r in evar.
    rewrite Nat.add_0_r.
    (* the shorter relation, spent on the field's own type: this is what
       retypes the variable at the type the projection has *)
    pose proof (hcong := typing_subst_congr_list (Γ := Γ ,,, Ξ)
                           (Δ := lift_context #|Ξ| 0 rest) wfΞ hIH hw).
    cbn [subst] in hcong. rewrite esubst evar in hcong.
    pose proof (haW := weakening Σ Γ Ξ a (subst0 s0 dty) wfΣ wfΞ hty).
    assert (hvar' : Σ ;;; Γ ,,, Ξ |- tRel #|pre|
                    : lift0 #|Ξ| (subst0 s0 dty)).
    { eapply type_Cumul; [exact hvar|exact hdtyW|].
      eapply cumul_Sym. exact hcong. }
    cbn [map lift_decl map_decl decl_name decl_body decl_type].
    eapply conv_subslet_ass;
      [exact hIH|rewrite esubst; exact haW|rewrite evar; exact hvar|].
    rewrite esubst.
    eapply cumul_PI;
      [exact haW|exact hvar'|exists sd; split; [exact hdtyW|exact hrelsd]].
Qed.

Lemma projs_subslet (hentry : ProjEntryTyping) (ctx_args : context) :
  forall pre, cbctx = pre ++ ctx_args ->
  ∑ s, (context_subst ctx_args (List.rev (mp ctx_args)) s)
       × subslet Σ Γ s ctx_args.
Proof using All.
  induction ctx_args as [|d rest IH]; intros pre e.
  - exists []. cbn. split; [constructor|constructor].
  - destruct (IH (pre ++ [d]) ltac:(rewrite e -app_assoc; reflexivity))
      as (s & hcs & hsub).
    destruct d as [dna dbody dty].
    destruct dbody as [b|]; cbn in *.
    1:{ (* a definition: [make_projections] emits nothing, and the entry is
           the declaration's own body under the substitution so far *)
        exists (subst0 s b :: s). split.
        - exact (context_subst_def _ _ _ dna b dty hcs).
        - refine (cons_let_def _ _ _ _ _ _ _ hsub _).
          exact (let_entry_typing pre rest _ b s e eq_refl hsub). }
    (* an assumption: the emitted match is appended to the argument list and
       heads the substitution *)
    eexists. split.
    1:{ exact (context_subst_ass _ _ _ dna dty _ hcs). }
    eapply cons_let_ass; [exact hsub|].
    (* [subst0 s] on the declaration's type IS the type the entry was built
       at, by the smashed reading of the substitution so far *)
    rewrite (context_subst_subst_expand_lets _ _ _ _ 0 hcs).
    rewrite List.rev_involutive.
    exact (hentry pre rest _ s e eq_refl hsub hcs).
Qed.

(** ** One entry, typed

    [type_Case] gives the emitted match its type at the motive APPLIED to
    the index spine; the substitution wants the motive's body. The two are
    related by [beta_telescope], whose spine comes from
    [case_predicate_spine_subst] and whose let-freeness is the standing
    telescope restriction. The predicate context is unchanged, since it
    depends only on the parameters, the instance and the binder names, all
    of which the emitted predicate shares with the rule's own. *)

Section Entry.
Context (indices : list term) (ps : sort).
Context (wfΓ : wf_local Σ Γ).
Context (hc : Σ ;;; Γ |- c
               : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)).
Context (hside : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                   mdecl idecl indices
                   (case_predicate_context ci.(ci_ind) mdecl idecl p)).
(** The two standing telescope restrictions, at this declaration. They are
    what [branch_type_spine_subst] asks for, and the predicate context's
    let-freeness follows from the first. *)
Context (hIndLF : ind_telescope_let_free Σ).
Context (hassargs : assumption_context cdecl.(cstr_args)).

Let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p.

(** The predicate context is let-free, which is what [beta_telescope] wants
    of it on both of its uses below. *)
Lemma hass : assumption_context predctx.
Proof using wfΣ isdecl hIndLF hside.
  destruct hside as [_ _ _ _ conv_pctx _ _ _ _ _ _].
  exact (PCUICChainProdInj.assumption_context_case_predicate_context
           (hIndLF _ _ _ isdecl) conv_pctx).
Qed.

Definition entry_predicate (X : term) : predicate term :=
  mk_predicate p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
    (lift0 #|predctx| X).

(** The side conditions of the emitted match: everything but the
    elimination is the rule's own, since the emitted predicate shares its
    parameters, instance and binder names. *)
Lemma entry_side_conditions (X : term) (sX : sort) :
  Σ ;;; Γ |- X : tSort sX -> isSortRel sX Irrelevant ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ
    {| ci_ind := ci.(ci_ind); ci_npar := ci_npar ci;
       ci_relevance := Irrelevant |}
    (entry_predicate X) sX mdecl idecl indices predctx.
Proof using All.
  intros hX hrel.
  destruct hside as [eq_npars wf_pred cons wf_pctx conv_pctx hae her
                     ind_inst not_cofinite no_projs indices_eq].
  constructor; try assumption. exact (helim sX).
Qed.

(** ** The branch context of an emitted match

    [make_projections] builds each match with [cstr_branch_context] as its
    branch context, where the rule's own branch carries the branch's
    binders. The two are alpha-equivalent: both are [inst_case_context] of
    alpha-equivalent contexts, by [case_branch_context_eq] on each side.
    Neither well-formedness nor a declaration's TYPE sees binder names, so
    the comparison of section [Subst] can be read in either. *)
Lemma forget_types_fold_context_k (f : nat -> term -> term) (Delta : context) :
  forget_types (fold_context_k f Delta) = forget_types Delta.
Proof using Type.
  induction Delta as [|d Delta IH]; [reflexivity|].
  rewrite fold_context_k_snoc0. cbn. f_equal. exact IH.
Qed.

Lemma eq_decl_upto_names_refl d : eq_decl_upto_names d d.
Proof using Type.
  destruct d as [na [b|] t]; constructor; reflexivity.
Qed.

Lemma eq_context_upto_names_refl Delta : eq_context_upto_names Delta Delta.
Proof using Type.
  induction Delta as [|d Delta IH]; constructor;
    [exact (eq_decl_upto_names_refl d)|exact IH].
Qed.

Lemma forget_types_bctx : forget_types bctx = forget_types (cstr_args cdecl).
Proof using All.
  unfold bctx, cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx,
    subst_context, lift_context.
  now rewrite !forget_types_fold_context_k.
Qed.

Lemma forget_types_annots (Delta : context) :
  Forall2 (fun na d => eq_binder_annot na d.(decl_name)) (forget_types Delta) Delta.
Proof using Type.
  unfold forget_types.
  induction Delta as [|d0 Delta IH]; cbn; constructor; [reflexivity|exact IH].
Qed.

Lemma wf_branch_bctx b : wf_branch cdecl (mk_branch bctx b).
Proof using All.
  unfold wf_branch, wf_branch_gen. cbn [bcontext].
  rewrite forget_types_bctx. exact (forget_types_annots _).
Qed.

(** The emitted branch's own context, named once. It does not depend on the
    motive: [case_branch_context] reads only the parameters and the
    instance off the predicate, and the emitted predicate shares both with
    the rule's own. *)
Definition entry_brctx (X : term) (b : term) : context :=
  (case_branch_type ci.(ci_ind) mdecl idecl (entry_predicate X)
     (mk_branch bctx b)
     (it_mkLambda_or_LetIn predctx (lift0 #|predctx| X)) 0 cdecl).1.

Lemma brctx_alpha (X b : term) : eq_context_upto_names (entry_brctx X b) cbctx.
Proof using All.
  unfold entry_brctx. rewrite case_branch_type_fst.
  rewrite (case_branch_context_eq (br := mk_branch bctx b)
             (eq_context_upto_names_refl _)).
  unfold cbctx. rewrite (case_branch_context_eq halpha).
  unfold inst_case_branch_context. cbn.
  apply inst_case_context_alpha. now symmetry.
Qed.

Lemma wf_local_brctx (X b : term) : wf_local Σ (Γ ,,, entry_brctx X b).
Proof using All.
  eapply wf_local_alpha; [|exact wfctx].
  apply All2_app; [|apply eq_context_upto_names_refl].
  symmetry. exact (brctx_alpha X b).
Qed.

(** ** One emitted match

    The data it is built from: where the field sits in the branch context,
    and the substitution the EARLIER fields have already been given. The
    motive is that field's type under the substitution, and the branch body
    is the field's own variable. *)
Definition EntryData (pre rest : context) (d : context_decl) (s : list term)
    (sX : sort) : Type :=
  (cbctx = pre ++ (d :: rest)) * (decl_body d = None)
  * assumption_context rest
  * subslet Σ Γ s rest
  * (Σ ;;; Γ ,,, rest |- d.(decl_type) : tSort sX)
  * (relevance_of_sort sX = Irrelevant).

Definition entry_motive (d : context_decl) (s : list term) : term :=
  subst0 s d.(decl_type).

(** The motive is typed in [Γ] itself, by substituting the field's own
    judgement. *)
Lemma entry_motive_typing pre rest d s sX :
  EntryData pre rest d s sX -> Σ ;;; Γ |- entry_motive d s : tSort sX.
Proof using All.
  intros (((((_ & _) & _) & hsub) & hdty) & _).
  epose proof (substitution (Γ := Γ) (Γ' := rest) (Δ := []) (s := s)
                 hsub hdty) as h.
  cbn in h. rewrite subst_context_nil in h. exact h.
Qed.

(** The emitted branch's body, typed at the branch's type. This is the step
    the whole file is for: the body is the field's VARIABLE, and the
    expected type is the constant motive applied to the constructor spine,
    which is that same field's type with the earlier fields replaced by the
    earlier MATCHES. [beta_telescope] removes the application and
    [projs_conv_subslet] reconciles the two readings of the field. *)
Definition BranchBodyTyping : Type :=
  forall pre rest d s sX, EntryData pre rest d s sX ->
    let brt := entry_brctx (entry_motive d s) (tRel #|pre|) in
    let brT := (case_branch_type ci.(ci_ind) mdecl idecl
                  (entry_predicate (entry_motive d s))
                  (mk_branch bctx (tRel #|pre|))
                  (it_mkLambda_or_LetIn predctx
                     (lift0 #|predctx| (entry_motive d s))) 0 cdecl).2 in
    (Σ ;;; Γ ,,, brt |- tRel #|pre| : brT)
    * (Σ ;;; Γ ,,, brt |- brT : tSort sX).

Lemma branch_body_typing : BranchBodyTyping.
Proof using All.
  intros pre rest d s sX hdata.
  pose proof (hX := entry_motive_typing pre rest d s sX hdata).
  pose proof (hdata0 := hdata).
  destruct hdata as (((((edec & hbd) & hassrest) & hsub) & hdty) & hrel).
  cbn zeta.
  set (X := entry_motive d s) in *.
  pose proof (wfbr := wf_local_brctx X (tRel #|pre|)).
  pose proof (halphabr := brctx_alpha X (tRel #|pre|)).
  assert (elenbr : #|entry_brctx X (tRel #|pre|)| = #|cstr_args cdecl|)
    by exact (case_branch_context_length_args (wf_branch_bctx (tRel #|pre|))).
  assert (declc : declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl)
    by (split; [exact isdecl|rewrite hctors; reflexivity]).
  pose proof (hside' := entry_side_conditions X sX hX hrel).
  (* the branch's type is the motive applied to the constructor spine *)
  destruct (branch_type_spine_subst (Γ := Γ) (ci := ci_br) (mdecl := mdecl)
              (idecl := idecl) (cdecl := cdecl) (p := entry_predicate X)
              (ps := sX) (indices := indices) (k := 0)
              (br := mk_branch bctx (tRel #|pre|))
              (ptm := it_mkLambda_or_LetIn predctx (lift0 #|predctx| X))
              (hIndLF _ _ _ isdecl) hassargs declc hside' (wf_branch_bctx _)
              (eq_context_upto_names_refl _) wfbr) as (sigma & ebrT & sp).
  cbn zeta in ebrT, sp.
  pose proof (hside0 := hside).
  destruct hside0 as [eq_npars wf_pred cons wf_pctx conv_pctx hae her
                      ind_inst not_cofinite no_projs indices_eq].
  assert (hmot : Σ ;;; Γ ,,, predctx |- lift0 #|predctx| X : tSort sX).
  { change (tSort sX) with (lift0 #|predctx| (tSort sX)).
    exact (weakening Σ Γ predctx X (tSort sX) wfΣ wf_pctx hX). }
  assert (hB : Σ ;;; (Γ ,,, entry_brctx X (tRel #|pre|)) ,,,
                 lift_context #|cstr_args cdecl| 0 predctx
               |- lift #|cstr_args cdecl| (#|predctx| + 0)
                    (lift0 #|predctx| X) : tSort sX).
  { rewrite Nat.add_0_r.
    pose proof (h := weakening_typing (Γ := Γ) (Γ' := predctx)
                       (Γ'' := entry_brctx X (tRel #|pre|)) wfbr hmot).
    rewrite elenbr in h. cbn [lift] in h. exact h. }
  (* the motive is constant, so the application beta-reduces away *)
  pose proof (hb0 := beta_telescope sp
                       (PCUICChainProdInj.assumption_context_lift_context
                          _ _ _ hass) hB).
  rewrite lift_it_mkLambda_or_LetIn in ebrT.
  assert (e2 : subst0 sigma (lift #|cstr_args cdecl| (#|predctx| + 0)
                               (lift0 #|predctx| X))
               = lift0 #|cstr_args cdecl| X).
  { rewrite Nat.add_0_r.
    rewrite (simpl_lift X #|predctx| 0 #|cstr_args cdecl| #|predctx|); try lia.
    replace (#|cstr_args cdecl| + #|predctx|)%nat
      with (#|predctx| + #|cstr_args cdecl|)%nat by lia.
    rewrite -(simpl_lift X #|cstr_args cdecl| 0 #|predctx| 0); try lia.
    apply simpl_subst_k.
    destruct sp as [_ _ _ hsubsp].
    pose proof (h := subslet_length hsubsp).
    rewrite lift_context_length in h. rewrite h. reflexivity. }
  rewrite e2 in hb0.
  assert (epred : case_predicate_context ci_br mdecl idecl (entry_predicate X)
                  = predctx) by reflexivity.
  rewrite epred in hb0. rewrite -ebrT in hb0.
  destruct hb0 as (hsortT & hconvT & _).
  (* the body is the field's variable, and the branch's type is that same
     field with the earlier fields read as MATCHES *)
  assert (elen2 : #|entry_brctx X (tRel #|pre|)| = (S #|pre| + #|rest|)%nat)
    by (rewrite (All2_length halphabr) edec; cbn;
        rewrite length_app; cbn; lia).
  assert (enth : nth_error cbctx #|pre| = Some d)
    by (rewrite edec nth_error_app_ge; [lia|];
        rewrite Nat.sub_diag; reflexivity).
  destruct (All2_nth_error_Some_r _ _ halphabr enth) as [dbr [enthbr hdbr]].
  destruct d as [dna dbody dty]. cbn in hbd. subst dbody.
  cbn [decl_type] in hdty, enth, hdbr |- *.
  depelim hdbr.
  pose proof (hlens := subslet_length hsub).
  pose proof (hcs := projs_conv_subslet (entry_brctx X (tRel #|pre|))
                       halphabr wfbr rest (pre ++ [vass dna dty]) s
                       ltac:(rewrite edec -app_assoc; reflexivity)
                       hassrest hsub).
  rewrite length_app in hcs. cbn [length] in hcs.
  replace (#|pre| + 1)%nat with (S #|pre|) in hcs by lia.
  pose proof (hwf := weakening_typing (Γ := Γ) (Γ' := rest)
                       (Γ'' := entry_brctx X (tRel #|pre|)) wfbr hdty).
  cbn [lift] in hwf.
  pose proof (hcong := typing_subst_congr_list wfbr hcs hwf).
  cbn [subst] in hcong.
  assert (esubst : subst0 (map (lift0 #|entry_brctx X (tRel #|pre|)|) s)
                     (lift #|entry_brctx X (tRel #|pre|)| (#|rest| + 0) dty)
                   = lift0 #|entry_brctx X (tRel #|pre|)| X)
    by (rewrite -hlens; symmetry; exact (distr_lift_subst dty s _ 0)).
  assert (evar : subst0 (var_spine (S #|pre|) rest)
                   (lift #|entry_brctx X (tRel #|pre|)| (#|rest| + 0) dty)
                 = lift0 (S #|pre|) dty)
    by (rewrite Nat.add_0_r elen2; exact (subst_var_spine (S #|pre|) rest dty)).
  rewrite Nat.add_0_r in esubst. rewrite Nat.add_0_r in evar.
  rewrite esubst evar in hcong.
  assert (hXbr : Σ ;;; Γ ,,, entry_brctx X (tRel #|pre|)
                 |- lift0 #|entry_brctx X (tRel #|pre|)| X : tSort sX).
  { change (tSort sX)
      with (lift0 #|entry_brctx X (tRel #|pre|)| (tSort sX)).
    exact (weakening Σ Γ _ X (tSort sX) wfΣ wfbr hX). }
  assert (hvar : Σ ;;; Γ ,,, entry_brctx X (tRel #|pre|)
                 |- tRel #|pre| : lift0 (S #|pre|) dty).
  { exact (type_Rel Σ _ #|pre| (vass na dty) wfbr
             ltac:(rewrite nth_error_app_lt;
                   [exact (nth_error_Some_length enthbr)|exact enthbr])). }
  assert (hvar2 : Σ ;;; Γ ,,, entry_brctx X (tRel #|pre|)
                  |- tRel #|pre| : lift0 #|entry_brctx X (tRel #|pre|)| X).
  { eapply type_Cumul; [exact hvar|exact hXbr|].
    eapply cumul_Sym. exact hcong. }
  split; [|exact hsortT].
  eapply type_Cumul; [exact hvar2|exact hsortT|].
  rewrite elenbr. eapply cumul_Sym. exact hconvT.
Qed.

(** The singleton branch list of the emitted match. *)
Definition BranchEntryTyping : Type :=
  forall pre rest d s sX, EntryData pre rest d s sX ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci_br
      (entry_predicate (entry_motive d s)) sX mdecl idecl
      (it_mkLambda_or_LetIn predctx (lift0 #|predctx| (entry_motive d s)))
      [mk_branch bctx (tRel #|pre|)].

Lemma branch_entry_typing : BranchEntryTyping.
Proof using All.
  intros pre rest d s sX hdata.
  destruct (branch_body_typing pre rest d s sX hdata) as (hbody & hsort).
  cbn zeta in hbody, hsort.
  pose proof (wfbr := wf_local_brctx (entry_motive d s) (tRel #|pre|)).
  constructor.
  - unfold wf_branches. rewrite hctors. constructor; [|constructor].
    exact (wf_branch_bctx _).
  - rewrite hctors. constructor; [|constructor].
    split; [exact (eq_context_upto_names_refl _)|].
    split; [exact wfbr|]. split; [exact hbody|exact hsort].
Qed.

(** The emitted match, typed at the field's type.

    [type_Case] gives it the motive APPLIED to the index spine; the
    substitution wants the motive's body. The two are related by
    [beta_telescope], whose spine comes from [case_predicate_spine_subst]
    and whose let-freeness is the standing telescope restriction. The
    predicate context is unchanged, since it depends only on the
    parameters, the instance and the binder names, all of which the emitted
    predicate shares with the rule's own. *)
Lemma entry_typing pre rest d s sX (hdata : EntryData pre rest d s sX) :
  Σ ;;; Γ |- tCase ci_br (entry_predicate (entry_motive d s)) c
               [mk_branch bctx (tRel #|pre|)] : entry_motive d s.
Proof using All.
  set (X := entry_motive d s) in *.
  pose proof (hX := entry_motive_typing pre rest d s sX hdata).
  pose proof (hdata0 := hdata).
  destruct hdata as (((((_ & _) & _) & _) & _) & hrel).
  pose proof (hside0 := hside).
  destruct hside0 as [eq_npars wf_pred cons wf_pctx conv_pctx hae her
                      ind_inst not_cofinite no_projs indices_eq].
  (* the motive, weakened under the predicate context *)
  assert (hmot : Σ ;;; Γ ,,, predctx |- lift0 #|predctx| X : tSort sX).
  { change (tSort sX) with (lift0 #|predctx| (tSort sX)).
    exact (weakening Σ Γ predctx X (tSort sX) wfΣ wf_pctx hX). }
  pose proof (hside' := entry_side_conditions X sX hX hrel).
  assert (hcase : Σ ;;; Γ |- tCase ci_br (entry_predicate X) c
                    [mk_branch bctx (tRel #|pre|)]
                  : mkApps (it_mkLambda_or_LetIn predctx (lift0 #|predctx| X))
                      (indices ++ [c])).
  { refine (type_Case Σ Γ {| ci_ind := ci.(ci_ind); ci_npar := ci_npar ci;
                             ci_relevance := Irrelevant |}
              (entry_predicate X) c _ indices sX mdecl idecl isdecl _ hc
              hside' _).
    1:{ cbn. exact hmot. }
    exact (branch_entry_typing pre rest d s sX hdata0). }
  (* the motive is constant, so applying it to the index spine gives it
     back: [beta_telescope] on the spine the predicate context carries *)
  destruct (case_predicate_spine_subst Γ
              {| ci_ind := ci.(ci_ind); ci_npar := ci_npar ci;
                 ci_relevance := Irrelevant |}
              (entry_predicate X) c indices sX mdecl idecl wfΓ isdecl hside' hc)
    as [sigma sp].
  cbn in sp.
  destruct (beta_telescope sp hass hmot) as (_ & hconv & _).
  assert (hlen : #|predctx| = #|sigma|).
  { symmetry. pose proof (sp2 := sp). destruct sp2 as [_ _ _ subsl].
    exact (subslet_length subsl). }
  rewrite (simpl_subst_k sigma X 0 #|predctx| hlen) in hconv.
  exact (type_Cumul Σ Γ _ _ X sX hcase hX hconv).
Qed.

(** The branch context is let-free, which is what the comparison of section
    [Subst] needs of the telescope it walks: it comes from the constructor's
    argument context, which the standing restriction keeps let-free, by
    substitutions and an alpha-renaming, none of which introduce a
    definition. *)
Lemma cbctx_assumption : assumption_context cbctx.
Proof using All.
  assert (hcbc : assumption_context bctx).
  { unfold bctx, cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx.
    repeat (apply assumption_context_fold
            || apply PCUICCasePredicate.assumption_context_subst_ctx);
      exact hassargs. }
  unfold cbctx. rewrite (case_branch_context_eq halpha).
  unfold inst_case_branch_context, inst_case_context.
  apply PCUICCasePredicate.assumption_context_subst_ctx.
  apply PCUICChainProdInj.assumption_context_subst_instance.
  exact (PCUICChainProdInj.assumption_context_alpha
           (PCUICChainProdInj.eq_context_upto_names_sym halpha) hcbc).
Qed.

(** (G2a')'s one obligation, discharged. The head of [make_projections] at a
    field IS the match [entry_typing] types, and the type it is asked for IS
    that field's type under the substitution already built: the smashed
    reading of that substitution, by [context_subst_subst_expand_lets]. *)
Lemma proj_entry_typing : ProjEntryTyping.
Proof using All.
  intros pre rest d s edec hbd hsub hcs.
  assert (elen : #|cbctx| = (S #|pre| + #|rest|)%nat)
    by (rewrite edec; cbn; rewrite length_app; cbn; lia).
  assert (enth : nth_error cbctx #|pre| = Some d)
    by (rewrite edec nth_error_app_ge; [lia|];
        rewrite Nat.sub_diag; reflexivity).
  assert (eskip : skipn (S #|pre|) cbctx = rest).
  { rewrite {1}edec skipn_app skipn_all2; [cbn; lia|].
    replace (S #|pre| - #|pre|)%nat with 1 by lia. reflexivity. }
  destruct (cbctx_field_irrelevant Γ #|pre| d wfctx enth hbd)
    as (sX & hdty & hrelsd).
  rewrite eskip in hdty.
  assert (hassrest : assumption_context rest).
  { pose proof (h := cbctx_assumption). rewrite edec in h.
    destruct (PCUICSigmaCalculus.assumption_context_app _ _ h) as [_ h2].
    now depelim h2. }
  assert (hdata : EntryData pre rest d s sX)
    by (repeat split; assumption).
  pose proof (h := entry_typing pre rest d s sX hdata).
  (* the type asked for is the field's type under the substitution already
     built, read through its smashed form *)
  assert (eX : subst0 (mp rest) (expand_lets rest (decl_type d))
               = entry_motive d s).
  { unfold entry_motive.
    rewrite (context_subst_subst_expand_lets _ _ _ _ 0 hcs)
      List.rev_involutive. reflexivity. }
  assert (epl : #|pcontext p| = #|predctx|).
  { pose proof (hs := hside).
    destruct hs as [_ wf_pred _ _ _ _ _ _ _ _ _].
    unfold predctx. rewrite (case_predicate_context_length wf_pred).
    reflexivity. }
  (* and the term asked for is the match that was just typed *)
  unfold mp in *. cbn [make_projections]. rewrite hbd. cbn [hd].
  rewrite eX epl.
  replace (#|cbctx| - S #|rest|)%nat with #|pre| by lia.
  exact h.
Qed.

End Entry.

End Subst.

End Branch.

End IotaIrrelSubslet.

(* ========================================================================== *)
(** * 4. The obligation, discharged                                           *)
(* ========================================================================== *)

(** [iota_irrel_rhs_stmt] under the two standing declaration-telescope
    restrictions, which are the ones the conversion development already
    carries ([Conversion/PCUICCumulTyping.v] takes both). Everything
    else the proof needs is a premise of the rule. *)
Section Assembly.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hIndLF : ind_telescope_let_free Σ)
        (hCtorLF : ctor_args_let_free Σ).

(** The record has exactly one constructor. [ind_sorts] allows [IntoAny] out
    of a propositional inductive only when the constructor list has at most
    one entry, and the rule's [nth_error] premise says it has at least one.
    This is what [prop_record_ctor_sorts_gen] takes as an input and what the
    rule does not carry of its own. *)
Lemma ind_ctors_singleton {ind mdecl idecl cdecl} :
  declared_inductive Σ ind mdecl idecl ->
  idecl.(ind_relevance) = Irrelevant ->
  (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
  nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  idecl.(ind_ctors) = [cdecl].
Proof using wfΣ.
  intros decli hrel helim hnth.
  assert (hsort : idecl.(ind_sort) = sProp).
  { pose proof (e := ind_relevance_compat (on_declared_inductive decli).2).
    rewrite hrel in e.
    destruct idecl.(ind_sort) as [|u]; [reflexivity|discriminate e]. }
  assert (hkelim : idecl.(ind_kelim) = IntoAny).
  { pose proof (h := helim Sort.type0).
    destruct idecl.(ind_kelim); [discriminate h|reflexivity]. }
  pose proof (oib := (on_declared_inductive decli).2).
  pose proof (hs := ind_sorts oib). pose proof (hc := onConstructors oib).
  rewrite hsort in hs. cbn in hs. rewrite hkelim in hs.
  pose proof (hlen := All2_length hc).
  destruct (ind_cunivs oib) as [|c0 [|c1 rest]]; cbn in hs, hlen.
  - (* no constructor at all: the rule's [nth_error] premise refutes it *)
    destruct (ind_ctors idecl); [discriminate hnth|cbn in hlen; lia].
  - destruct (ind_ctors idecl) as [|x [|y l]]; cbn in hlen, hnth; try lia.
    now noconf hnth.
  - (* two or more: [IntoAny] is not allowed out of the proposition *)
    exfalso. cbn in hs. discriminate hs.
Qed.

(** The obligation with its premises spelled out. [iota_irrel_rhs_stmt]
    lists one more, the irrelevance of the scrutinee's type, which this
    argument never reads: what it needs of the inductive is the declared
    relevance, which the rule carries separately. *)
Lemma iota_irrel_rhs_gen Γ (ci : case_info) mdecl idecl cdecl indices c p brs br :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
  let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices)
                      p.(puinst) p.(pcontext)
                      (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                      cbty.1 cbty.1) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Irrelevant ->
  (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
  Σ ;;; Γ |- tCase ci p c brs : mkApps ptm (indices ++ [c]) ->
  nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  nth_error brs 0 = Some br ->
  subslet Σ Γ (mk_ctx_subst cbty.1 (get_proj c)) cbty.1.
Proof using wfΣ hIndLF hCtorLF.
  intros predctx ptm ci_br cbty get_proj isdecl hindrel helim hcase hcd hbr.
  (* the branch's data, read off the typing of the left-hand side *)
  destruct (inversion_Case hcase)
    as (indices' & ps & mdecl' & idecl' & isdecl' & hret & hc & hside & hbrs & _).
  cbn zeta in hbrs, hside.
  unshelve epose proof (isdecl'g := declared_inductive_to_gen isdecl'); eauto.
  unshelve epose proof (isdeclg := declared_inductive_to_gen isdecl); eauto.
  destruct (declared_inductive_inj isdecl'g isdeclg) as [<- <-].
  destruct hbrs as [wfbrs brs_ty].
  destruct (All2i_nth_error_r _ _ _ _ _ _ brs_ty hbr) as [cdecl' [hcd' hbrdata]].
  rewrite hcd in hcd'. noconf hcd'.
  cbn in hbrdata. destruct hbrdata as [halpha [hwfbrctx [hbody _]]].
  (* the two facts the rule does not carry: the single constructor, and its
     argument context being let-free *)
  pose proof (hctors := ind_ctors_singleton isdecl hindrel helim hcd).
  assert (declc : declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl)
    by (split; [exact isdecl|exact hcd]).
  pose proof (hassargs := hCtorLF _ _ _ _ _ declc).
  pose proof (wfΓ := typing_wf_local hc).
  (* each emitted match is typed, hence the whole substitution is *)
  pose proof (hentry := proj_entry_typing ci mdecl idecl cdecl isdecl hindrel
                          hctors helim p br halpha Γ c hwfbrctx indices' ps
                          wfΓ hc hside hIndLF hassargs).
  destruct (projs_subslet ci mdecl idecl cdecl isdecl hindrel hctors helim
              p br halpha Γ c hwfbrctx hentry cbty.1 [] eq_refl)
    as (sfin & hcsfin & hsubfin).
  (* [mk_ctx_subst] is that same substitution: [context_subst] is a function *)
  assert (hmk : mk_ctx_subst cbty.1 (get_proj c) = sfin).
  { apply (context_subst_fun (ctx := cbty.1) (args := get_proj c));
      [|exact hcsfin].
    apply mk_ctx_subst_spec. symmetry.
    rewrite /get_proj (make_projections_case_branch_length ci.(ci_ind) mdecl
                         idecl cdecl p br ptm ci_br c halpha).
    symmetry.
    exact (case_branch_context_assumptions_alpha ci.(ci_ind) mdecl p br cdecl
             halpha). }
  rewrite hmk. exact hsubfin.
Qed.

Theorem iota_irrel_rhs : iota_irrel_rhs_stmt Σ.
Proof using wfΣ hIndLF hCtorLF.
  unfold iota_irrel_rhs_stmt.
  intros Γ ci mdecl idecl cdecl indices c p brs br isdecl hindrel helim hcase
         hirr hcd hbr.
  exact (iota_irrel_rhs_gen Γ ci mdecl idecl cdecl indices c p brs br
           isdecl hindrel helim hcase hcd hbr).
Qed.

End Assembly.
