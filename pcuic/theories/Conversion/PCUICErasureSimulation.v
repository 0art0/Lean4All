(* Distributed under the terms of the MIT license. *)
(** * Equality after erasure, and the weak-head steps

    [erase_annotations t] is the PCUIC image of what the translation to
    Template keeps of [t]: it removes every lift [tUp] and replaces every
    datum that the translation drops (binder and node sorts, the codomain of
    a lambda, the body type of a let, the whole annotation of an application
    node, the instance, parameters and sort of a projection, the sort of a
    predicate and of a recursive definition) by a closed placeholder.  The
    contexts of a predicate and of a branch keep their names, bodies and
    types (erased), since iota reads them; typing fixes them to the
    declaration's up to names, which the translation keeps.

    Two terms are equal after erasure when their images are equal.  This
    file proves that the weak-head steps of the normalizer respect this
    relation: a lift step does not change the image
    ([whred1_lift_step_or_core]), and two steps from terms with equal images
    reach terms with equal images, unless one of them is a step that does not
    change its own image ([whred1_erase_agree]).  Substitution, lifting and
    universe instantiation commute with the erasure. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICGlobalEnv PCUICAst PCUICAstUtils PCUICCumulativitySpec PCUICInduction PCUICLiftSubst
  PCUICCases PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICDeepNormalDeterminism.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition er_sort : sort := sProp.
Definition er_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition er_ph : term := tSort er_sort.

Definition erase_context_with (f : term -> term) (Γ : context) : context :=
  map_context_su (fun _ => er_sort) f Γ.

Fixpoint erase_annotations (t : term) : term :=
  match t with
  | tRel n => tRel n
  | tVar n => tVar n
  | tEvar n args => tEvar n (map erase_annotations args)
  | tSort s => tSort s
  | tUp _ _ A => erase_annotations A
  | tUpA _ _ f => erase_annotations f
  | tProd na _ _ A B =>
      tProd na er_sort er_sort (erase_annotations A) (erase_annotations B)
  | tLambda na _ _ A _ b =>
      tLambda na er_sort er_sort (erase_annotations A) er_ph (erase_annotations b)
  | tLetIn na _ b A t _ =>
      tLetIn na er_sort (erase_annotations b) (erase_annotations A)
        (erase_annotations t) er_ph
  | tApp _ _ _ _ _ f a =>
      tApp er_name er_sort er_sort er_ph er_ph (erase_annotations f) (erase_annotations a)
  | tConst c u => tConst c u
  | tInd ind u args => tInd ind u (map erase_annotations args)
  | tConstruct ind k u args => tConstruct ind k u (map erase_annotations args)
  | tCase ci p c brs => tCase ci
      {| puinst := p.(puinst); psort := er_sort;
         pparams := map erase_annotations p.(pparams);
         pindices := map erase_annotations p.(pindices);
         pcontext := erase_context_with erase_annotations p.(pcontext);
         preturn := erase_annotations p.(preturn) |}
      (erase_annotations c)
      (map (fun b => {| bcontext := erase_context_with erase_annotations b.(bcontext);
                        bbody := erase_annotations b.(bbody) |}) brs)
  | tProj p _ _ _ c => tProj p Instance.empty [] er_sort (erase_annotations c)
  | tFix ds i =>
      tFix (map (map_def_su (fun _ => er_sort) erase_annotations erase_annotations) ds) i
  | tCoFix ds i =>
      tCoFix (map (map_def_su (fun _ => er_sort) erase_annotations erase_annotations) ds) i
  | tPrim p => tPrim (map_prim erase_annotations p)
  end.

Abbreviation ea := erase_annotations.
Definition erase_context (Γ : context) : context := erase_context_with ea Γ.
Definition erase_def : def sort term -> def sort term :=
  map_def_su (fun _ => er_sort) ea ea.

Lemma erase_lift t n k : ea (lift n k t) = lift n k (ea t).
Proof.
  induction t in n, k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k,
    erase_context_with, map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    repeat progress (f_equal; solve_all).
Qed.

Lemma erase_subst t σ k : ea (subst σ k t) = subst (map ea σ) k (ea t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k,
    erase_context_with, map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  destruct (Nat.leb k n); cbn; [|reflexivity].
  rw nth_error_map. destruct (nth_error σ (n - k)); cbn; [now rw erase_lift|reflexivity].
Qed.

Lemma erase_subst_instance u t : ea (subst_instance u t) = subst_instance u (ea t).
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate, map_branch,
    erase_context_with, map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).

Qed.

Lemma erase_context_with_idem Γ :
  onctx (fun t => ea (ea t) = ea t) Γ ->
  erase_context_with ea (erase_context_with ea Γ) = erase_context_with ea Γ.
Proof.
  induction 1 as [|x Γ hx _ IH]; [reflexivity|].
  unfold erase_context_with, map_context_su in *. cbn. rw IH. destruct x as [na [b|] ty s], hx as [hb ht]; cbn in *; unfold map_decl_su; cbn;
    rw ht; [rw hb|]; reflexivity.
Qed.

Lemma erase_idem t : ea (ea t) = ea t.
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su in *; cbn in *; autorewrite with map;
    cbn; try easy.
  all: try (f_equal; solve_all; fail).
  destruct X as [hpar [hind [hctx hret]]].
  change (map (map_decl_su (fun _ : sort => er_sort) ea) ?G) with (erase_context_with ea G).
  rw erase_context_with_idem //. rw IHt hret. f_equal; [f_equal; solve_all|].
  unfold tCaseBrsProp in X0. eapply All_map_eq. eapply All_impl; tea.
  intros [bc bb] [hb hbody]; cbn in *. rw hbody.
  pose proof (erase_context_with_idem bc hb) as e.
  unfold erase_context_with, map_context_su in e. now rw e.
Qed.


Lemma erase_context_length Γ : #|erase_context Γ| = #|Γ|.
Proof. unfold erase_context, erase_context_with, map_context_su. now rw length_map. Qed.

Lemma erase_context_subst_instance u Γ :
  erase_context (subst_instance u Γ) = subst_instance u (erase_context Γ).
Proof.
  unfold erase_context in *.
  induction Γ as [|[na b ty s] Γ IH]; [reflexivity|].
  unfold erase_context_with, map_context_su in *; cbn. rw IH.
  destruct b; unfold map_decl_su, map_decl; cbn; rw !erase_subst_instance; reflexivity.
Qed.
Lemma erase_context_cons d Γ :
  erase_context (d :: Γ) = map_decl_su (fun _ => er_sort) ea d :: erase_context Γ.
Proof. reflexivity. Qed.

Lemma erase_context_subst_context σ k Γ :
  erase_context (subst_context σ k Γ) = subst_context (map ea σ) k (erase_context Γ).
Proof.
  induction Γ as [|[na b ty s] Γ IH]; [reflexivity|].
  rw erase_context_cons !subst_context_snoc erase_context_cons IH erase_context_length.
  f_equal. destruct b; unfold map_decl, map_decl_su; cbn; rw !erase_subst; reflexivity.
Qed.

(** ** Erasure commutes with the operations reduction performs *)

Definition erase_predicate (p : predicate term) : predicate term :=
  {| puinst := p.(puinst); psort := er_sort;
     pparams := map ea p.(pparams); pindices := map ea p.(pindices);
     pcontext := erase_context p.(pcontext); preturn := ea p.(preturn) |}.

Definition erase_branch (b : branch term) : branch term :=
  {| bcontext := erase_context b.(bcontext); bbody := ea b.(bbody) |}.

Lemma erase_case ci p c brs :
  ea (tCase ci p c brs) = tCase ci (erase_predicate p) (ea c) (map erase_branch brs).
Proof. reflexivity. Qed.

Lemma erase_context_assumptions Γ : context_assumptions (erase_context Γ) = context_assumptions Γ.
Proof.
  unfold erase_context, erase_context_with, map_context_su.
  induction Γ as [|[na [b|] ty s] Γ IH]; cbn; congruence.
Qed.

Lemma erase_extended_subst Γ k :
  map ea (extended_subst Γ k) = extended_subst (erase_context Γ) k.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH] in k |- *; [reflexivity| |].
  - rw erase_context_cons. cbn. rw IH erase_subst erase_lift.
    rw erase_context_assumptions !extended_subst_length erase_context_length IH.
    reflexivity.
  - rw erase_context_cons. cbn. rw IH. reflexivity.
Qed.

Lemma erase_expand_lets Γ t :
  ea (expand_lets Γ t) = expand_lets (erase_context Γ) (ea t).
Proof.
  unfold expand_lets, expand_lets_k.
  rw erase_subst erase_lift erase_extended_subst.
  now rw erase_context_assumptions erase_context_length.
Qed.

Lemma erase_inst_case_context pars u Γ :
  erase_context (inst_case_context pars u Γ) =
  inst_case_context (map ea pars) u (erase_context Γ).
Proof.
  unfold inst_case_context. rw erase_context_subst_context erase_context_subst_instance.
  now rw map_rev.
Qed.

Lemma erase_set_binder_names (names : list aname) Γ :
  erase_context (map2 set_binder_name names Γ) = map2 set_binder_name names (erase_context Γ).
Proof.
  unfold erase_context, erase_context_with, map_context_su in *.
  induction names in Γ |- *; destruct Γ as [|[na b ty s] Γ]; cbn; auto.
  rw IHnames. reflexivity.
Qed.

Lemma erase_iota_red npar p args br :
  ea (iota_red npar p args br) =
  iota_red npar (erase_predicate p) (map ea args) (erase_branch br).
Proof.
  unfold iota_red, inst_case_branch_context.
  rw erase_subst erase_expand_lets erase_inst_case_context.
  now rw map_rev map_skipn.
Qed.

Lemma erase_make_projections ci c pars inds u pctx bctx ctx args :
  map ea (make_projections ci c pars inds u pctx bctx ctx args) =
  make_projections ci (ea c) (map ea pars) (map ea inds) u (erase_context pctx)
    (erase_context bctx) (erase_context ctx) (erase_context args).
Proof.
  induction args as [|[na [b|] ty s] args IH]; [reflexivity| |].
  - rw erase_context_cons. cbn. exact IH.
  - rw erase_context_cons. cbn. rw IH. f_equal. cbn.
    rw erase_lift erase_subst erase_expand_lets IH.
    rw !erase_context_length. unfold expand_lets, expand_lets_k.
    rw erase_context_assumptions erase_context_length. reflexivity.
Qed.

Definition erase_annot (a : app_annot) : app_annot :=
  mk_app_annot er_name er_sort er_sort er_ph er_ph (ea a.(aa_arg)).

(** Erasure drops a lift of either kind. *)
Lemma erase_up_at T s' g : ea (up_at T s' g) = ea g.
Proof. destruct T; reflexivity. Qed.

Lemma erase_mkApps f args : ea (mkApps f args) = mkApps (ea f) (map erase_annot args).
Proof. induction args in f |- *; cbn; [reflexivity|]. now rw IHargs. Qed.

Lemma erase_isConstruct_app t : isConstruct_app t -> isConstruct_app (ea t).
Proof. destruct t; cbn; congruence. Qed.

Lemma erase_is_constructor n args :
  is_constructor n (map aa_arg args) ->
  is_constructor n (map aa_arg (map erase_annot args)).
Proof.
  unfold is_constructor. rw !nth_error_map.
  destruct (nth_error args n); cbn; [apply erase_isConstruct_app|easy].
Qed.

Definition erase_defs (mfix : mfixpoint) : mfixpoint :=
  map (map_def_su (fun _ => er_sort) ea ea) mfix.

Lemma erase_fix_subst mfix : map ea (fix_subst mfix) = fix_subst (erase_defs mfix).
Proof.
  unfold fix_subst, erase_defs. rw length_map.
  induction #|mfix|; cbn; [reflexivity|]. now rw IHn.
Qed.

Lemma erase_cofix_subst mfix : map ea (cofix_subst mfix) = cofix_subst (erase_defs mfix).
Proof.
  unfold cofix_subst, erase_defs. rw length_map.
  induction #|mfix|; cbn; [reflexivity|]. now rw IHn.
Qed.

Lemma erase_unfold_fix mfix idx narg fn :
  unfold_fix mfix idx = Some (narg, fn) ->
  unfold_fix (erase_defs mfix) idx = Some (narg, ea fn).
Proof.
  unfold unfold_fix, erase_defs. rw nth_error_map.
  destruct nth_error as [d|]; cbn; [|congruence]. intros [= <- <-].
  now rw erase_subst -erase_fix_subst.
Qed.

Lemma erase_unfold_cofix mfix idx narg fn :
  unfold_cofix mfix idx = Some (narg, fn) ->
  unfold_cofix (erase_defs mfix) idx = Some (narg, ea fn).
Proof.
  unfold unfold_cofix, erase_defs. rw nth_error_map.
  destruct nth_error as [d|]; cbn; [|congruence]. intros [= <- <-].
  now rw erase_subst -erase_cofix_subst.
Qed.

(** The reduct of an irrelevant match, as a function of the declarations and
    the node's own data. *)
Definition ic_reduct_of ci mdecl idecl cdecl (p : predicate term) c br :=
  let cbty := case_branch_result ci mdecl idecl p br cdecl in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  iota_red 0 p (List.rev (make_projections ci_br c p.(pparams) p.(pindices)
    p.(puinst) p.(pcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)
    cbty.1 cbty.1)) br.

Lemma ic_reduct_eq {cf : checker_flags} {Σ Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs) :
  ic_reduct d = ic_reduct_of ci (ic_mdecl d) (ic_idecl d) (ic_cdecl d) p c (ic_branch d).
Proof. reflexivity. Qed.

Lemma erase_forget_types Γ : forget_types (erase_context Γ) = forget_types Γ.
Proof.
  unfold erase_context, erase_context_with, map_context_su, forget_types.
  now rw map_map.
Qed.

Lemma erase_case_branch_context ci mdecl idecl p br cdecl :
  erase_context (case_branch_result ci mdecl idecl p br cdecl).1 =
  map2 set_binder_name (forget_types br.(bcontext))
    (inst_case_context (map ea p.(pparams)) p.(puinst)
      (erase_context (cstr_branch_context ci.(ci_ind) mdecl cdecl))).
Proof.
  unfold case_branch_result. rw case_branch_type_fst.
  unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
  now rw erase_set_binder_names erase_inst_case_context.
Qed.

Lemma erase_map_idem l : map ea (map ea l) = map ea l.
Proof. rw map_map. apply map_ext, erase_idem. Qed.

Lemma erase_context_idem Γ : erase_context (erase_context Γ) = erase_context Γ.
Proof.
  unfold erase_context. apply erase_context_with_idem.
  induction Γ as [|[na b ty s] Γ IH]; constructor; auto.
  split; cbn; [destruct b; cbn; [apply erase_idem|exact tt]|apply erase_idem].
Qed.

Lemma erase_predicate_idem p : erase_predicate (erase_predicate p) = erase_predicate p.
Proof.
  unfold erase_predicate; cbn [pparams pindices pcontext preturn puinst psort].
  now rw erase_map_idem erase_map_idem erase_context_idem erase_idem.
Qed.

Lemma erase_branch_idem b : erase_branch (erase_branch b) = erase_branch b.
Proof.
  unfold erase_branch; cbn [bcontext bbody]. now rw erase_context_idem erase_idem.
Qed.

(** The erasure of the reduct only reads the erasure of the node. *)
Lemma erase_ic_reduct_of ci mdecl idecl cdecl p c br :
  ea (ic_reduct_of ci mdecl idecl cdecl p c br) =
  ea (ic_reduct_of ci mdecl idecl cdecl (erase_predicate p) (ea c) (erase_branch br)).
Proof.
  unfold ic_reduct_of. rw !erase_iota_red !map_rev !erase_make_projections.
  rw !erase_case_branch_context. cbn [erase_branch erase_predicate pparams puinst
    pindices pcontext bcontext].
  rw ?erase_forget_types ?erase_idem !erase_map_idem ?erase_context_idem.
  now rw ?erase_predicate_idem ?erase_branch_idem.
Qed.

(** * The erased weak head step

    The weak head step of [normal_derivation], read on erased terms: no lift
    rules, and none of the side conditions that read erased data (relevance
    of an application node, instance comparisons, the principal annotations
    of a [Quot.mk] spine).  Relevance of the inductive at a match is kept: it
    is read off the declaration, not the node. *)
Section ErasedStep.
Context {cf : checker_flags} (Σ : global_env_ext).

Inductive erased_step (Γ : context) : term -> term -> Type :=
| es_beta na sA sB A B na' sA' sB' A' B' b a :
    erased_step Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a})
| es_zeta na sB b B t T :
    erased_step Γ (tLetIn na sB b B t T) (t{0 := b})
| es_rel i body :
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    erased_step Γ (tRel i) (lift0 (S i) body)
| es_delta c decl body u :
    declared_constant Σ c decl -> decl.(cst_body) = Some body ->
    erased_step Γ (tConst c u) (ea body)@[u]
| es_iota ci k u args p brs br mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->
    nth_error brs k = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    erased_step Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
      (iota_red ci.(ci_npar) p args br)
| es_iota_irrel ci p c br mdecl idecl cdecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant ->
    idecl.(ind_ctors) = [cdecl] ->
    erased_step Γ (tCase ci p c [br]) (ea (ic_reduct_of ci mdecl idecl cdecl p c br))
| es_cofix_proj p u pars s mfix idx args narg fn :
    unfold_cofix mfix idx = Some (narg, fn) ->
    erased_step Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
      (tProj p u pars s (mkApps fn args))
| es_proj p u pars s args u' arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    erased_step Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg
| es_fix mfix idx args narg fn :
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg (map aa_arg args) = true ->
    erased_step Γ (mkApps (tFix mfix idx) args) (mkApps fn args)
| es_fix_arg mfix idx pre a suffix a' narg fn :
    unfold_fix mfix idx = Some (narg, fn) ->
    #|pre| = narg ->
    erased_step Γ a.(aa_arg) a' ->
    erased_step Γ (mkApps (tFix mfix idx) (pre ++ a :: suffix))
      (mkApps (tFix mfix idx)
        (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
          a.(aa_dom) a.(aa_cod) a' :: suffix))
| es_quot_lift lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    erased_step Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
      (tApp er_name er_sort er_sort er_ph er_ph n4.(aa_arg) mk3.(aa_arg))
| es_quot_lift_arg lift u decl n1 n2 n3 n4 n5 n6 q' :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    erased_step Γ n6.(aa_arg) q' ->
    erased_step Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
      (mkApps (tConst lift u)
        [n1; n2; n3; n4; n5; mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod)
          n6.(aa_dom) n6.(aa_cod) q'])
| es_quot_ind ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 :
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    erased_step Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5])
      (tApp er_name er_sort er_sort er_ph er_ph n4.(aa_arg) mk3.(aa_arg))
| es_quot_ind_arg ind u decl n1 n2 n3 n4 n5 q' :
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    erased_step Γ n5.(aa_arg) q' ->
    erased_step Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5])
      (mkApps (tConst ind u)
        [n1; n2; n3; n4; mk_app_annot n5.(aa_name) n5.(aa_sdom) n5.(aa_scod)
          n5.(aa_dom) n5.(aa_cod) q'])
| es_app na sA sB A B f f' a :
    erased_step Γ f f' ->
    erased_step Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a)
| es_case ci p c c' brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->
    erased_step Γ c c' ->
    erased_step Γ (tCase ci p c brs) (tCase ci p c' brs)
| es_proj_cong p u pars s c c' :
    erased_step Γ c c' ->
    erased_step Γ (tProj p u pars s c) (tProj p u pars s c').

End ErasedStep.
Derive Signature for erased_step.

(** * Erasure maps a step to an erased step or to nothing *)

Section Simulation.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Definition erase_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => (ea t = ea u) + erased_step Σ (erase_context Γ) (ea t) (ea u)
  | _ => unit
  end.

Lemma erase_step j (h : normal_derivation Σ j) : erase_step_property j.
Proof.
  induction h; cbn [erase_step_property] in *; try exact tt.
  all: try (left; reflexivity).
  - (* beta *) right. cbn. rw erase_subst. apply es_beta.
  - (* zeta *) right. cbn. rw erase_subst. apply es_zeta.
  - (* rel *) right. rw erase_lift. cbn. apply es_rel.
    unfold erase_context, erase_context_with, map_context_su. rw nth_error_map.
    destruct (nth_error Γ i) as [[na [bd|] ty s]|]; cbn in *; congruence.
  - (* delta *) right. cbn. rw erase_subst_instance. eapply es_delta; tea.
  - (* iota *) right. rw erase_iota_red erase_case. cbn [ea]. eapply es_iota; tea.
    + rw nth_error_map. match goal with h : nth_error brs _ = Some _ |- _ => rw h end.
      reflexivity.
    + cbn. now rw length_map erase_context_assumptions.
  - (* irrelevant iota *) right. rw ic_reduct_eq erase_ic_reduct_of erase_case.
    pose proof (ic_one_branch d) as hb. pose proof (ic_declared d) as hd.
    pose proof (ic_relevance d) as hr. pose proof (ic_one_constructor d) as hc.
    generalize (ic_mdecl d) (ic_idecl d) (ic_cdecl d) (ic_branch d) hb hd hr hc.
    clear. intros mdecl idecl cdecl br -> hd hr hc. cbn [map].
    eapply es_iota_irrel; tea.
  - (* cofix projection *) right. cbn [ea]. rw !erase_mkApps.
    eapply es_cofix_proj. eapply erase_unfold_cofix; tea.
  - (* projection *) right. cbn [ea]. eapply es_proj. rw nth_error_map.
    match goal with h : nth_error args _ = Some _ |- _ => rw h end. reflexivity.
  - (* fix *) right. rw !erase_mkApps. eapply es_fix; [eapply erase_unfold_fix; tea|].
    now apply erase_is_constructor.
  - (* fix argument *) rw !erase_mkApps !map_app. cbn [map].
    destruct IHh as [eq|st]; [left; unfold erase_annot; cbn; now rw eq|right].
    eapply es_fix_arg; [eapply erase_unfold_fix; tea|now rw length_map|exact st].
  - (* Quot.lift *) right. rw erase_mkApps. cbn [map ea].
    eapply (es_quot_lift Σ _ lift u decl mk u' decl' (erase_annot n1) (erase_annot n2)
      (erase_annot n3) (erase_annot n4) (erase_annot n5) (erase_annot n6)
      (erase_annot mk1) (erase_annot mk2) (erase_annot mk3)); tea.
    cbn. match goal with h : aa_arg _ = mkApps _ _ |- _ => rw h end.
    rw erase_mkApps. reflexivity.
  - (* Quot.lift argument *) rw !erase_mkApps. cbn [map].
    destruct IHh as [eq|st]; [left; unfold erase_annot; cbn; now rw eq|right].
    eapply es_quot_lift_arg; tea.
  - (* Quot.ind *) right. rw erase_mkApps. cbn [map ea].
    eapply (es_quot_ind Σ _ ind u decl mk u' decl' (erase_annot n1) (erase_annot n2)
      (erase_annot n3) (erase_annot n4) (erase_annot n5)
      (erase_annot mk1) (erase_annot mk2) (erase_annot mk3)); tea.
    cbn. match goal with h : aa_arg _ = mkApps _ _ |- _ => rw h end.
    rw erase_mkApps. reflexivity.
  - (* Quot.ind argument *) rw !erase_mkApps. cbn [map].
    destruct IHh as [eq|st]; [left; unfold erase_annot; cbn; now rw eq|right].
    eapply es_quot_ind_arg; tea.
  - (* application *) cbn [ea]. destruct IHh as [eq|st]; [left; now rw eq|right].
    now apply es_app.
  - (* match *) rw !erase_case. destruct IHh as [eq|st]; [left; now rw eq|right].
    eapply es_case; tea.
  - (* projection *) cbn [ea]. destruct IHh as [eq|st]; [left; now rw eq|right].
    now apply es_proj_cong.
  - (* under a lift *) exact IHh.
  - (* arity lift beta: erasure drops the lift *) left. cbn [ea]. rw erase_up_at. reflexivity.
  - (* under an arity lift *) exact IHh.
Qed.

End Simulation.

(** * The erased step is deterministic *)

Section ErasedValues.
Context {cf : checker_flags} (Σ : global_env_ext).

Lemma es_not_value_former Γ t u : erased_step Σ Γ t u -> value_former t = false.
Proof. intro h. destruct h; try reflexivity; apply value_former_mkApps_fix. Qed.

Lemma es_head_not_cofix Γ t u : erased_step Σ Γ t u -> head_cofix t = false.
Proof.
  induction 1; unfold head_cofix in *; rw ?head_tapp ?head_mkApps; try reflexivity.
  rw (head_tapp (mk_app_annot na sA sB A B a) f). assumption.
Qed.

Lemma es_not_mkApps_cofix Γ mfix idx args u :
  erased_step Σ Γ (mkApps (tCoFix mfix idx) args) u -> False.
Proof.
  intro h. pose proof (es_head_not_cofix _ _ _ h) as hh. unfold head_cofix in hh.
  rw head_mkApps in hh. cbn in hh. discriminate hh.
Qed.

Lemma es_fix_shape Γ t v :
  erased_step Σ Γ t v ->
  forall mfix' idx' args' narg' fn',
  t = mkApps (tFix mfix' idx') args' ->
  unfold_fix mfix' idx' = Some (narg', fn') ->
  (narg' < #|args'|) *
  (is_constructor narg' (map aa_arg args') = true -> v = mkApps fn' args').
Proof.
  induction 1; intros mfix' idx' args' narg' fn' hargs hunf.
  all: try head_absurd.
  - apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. rw hunf in e. noconf e. split; [|reflexivity].
    unfold is_constructor in e0. destruct (nth_error _ _) eqn:hn in e0;
      [|discriminate]. apply nth_error_Some_length in hn. now rw length_map in hn.
  - apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. rw hunf in e. noconf e.
    subst narg.
    split; [len; lia|].
    intro hc. exfalso. unfold is_constructor in hc.
    replace (nth_error (map aa_arg (pre ++ a :: suffix)) #|pre|)
      with (Some a.(aa_arg)) in hc.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (#|pre| - #|map aa_arg pre|) with 0 by (len; lia). reflexivity. }
    pose proof (es_not_value_former _ _ _ X) as hv.
    apply isConstruct_app_value_former in hc. congruence.
  - destruct args' as [|x args'] using rev_ind; [discriminate hargs|clear IHargs'].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    destruct (IHX _ _ _ _ _ eq_refl hunf) as [hlt heq].
    split; [len; lia|]. intro hc.
    assert (hc' : is_constructor narg' (map aa_arg args') = true).
    { unfold is_constructor in *. rw map_app nth_error_app_lt in hc; [len; lia|]. exact hc. }
    rw (heq hc') mkApps_app. reflexivity.
Qed.

Lemma es_fix_arg_shape Γ t v :
  erased_step Σ Γ t v ->
  forall mfix' idx' pre' a'' suffix' narg' fn' a3,
  t = mkApps (tFix mfix' idx') (pre' ++ a'' :: suffix') ->
  unfold_fix mfix' idx' = Some (narg', fn') ->
  #|pre'| = narg' ->
  erased_step Σ Γ a''.(aa_arg) a3 ->
  (forall w, erased_step Σ Γ a''.(aa_arg) w -> w = a3) ->
  v = mkApps (tFix mfix' idx')
        (pre' ++ mk_app_annot a''.(aa_name) a''.(aa_sdom) a''.(aa_scod)
           a''.(aa_dom) a''.(aa_cod) a3 :: suffix').
Proof.
  induction 1; intros mfix' idx' pre' a'' suffix' narg' fn' a3 hargs hunf hpre hstep huniq.
  all: try head_absurd.
  - exfalso.
    apply mkApps_notApp_inj in hargs as [he ->]; [| reflexivity | reflexivity].
    noconf he. rw hunf in e. noconf e. subst narg.
    unfold is_constructor in e0.
    replace (nth_error (map aa_arg (pre' ++ a'' :: suffix')) #|pre'|)
      with (Some a''.(aa_arg)) in e0.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (#|pre'| - #|map aa_arg pre'|) with 0 by (len; lia). reflexivity. }
    pose proof (es_not_value_former _ _ _ hstep) as hv.
    apply isConstruct_app_value_former in e0. congruence.
  - apply mkApps_notApp_inj in hargs as [he hl]; [| reflexivity | reflexivity].
    noconf he. rw hunf in e. noconf e.
    apply app_inj_length_l in hl as [-> hl]; [|lia].
    noconf hl. now rw (huniq _ X).
  - destruct suffix' as [|y suf] using rev_ind; [|clear IHsuf].
    + exfalso.
      rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
      destruct (es_fix_shape _ _ _ X _ _ _ _ _ eq_refl hunf) as [hlt _]. lia.
    + rw app_comm_cons app_assoc mkApps_app in hargs. cbn in hargs.
      unfold mkApp in hargs. noconf hargs.
      rw (IHX _ _ _ _ _ _ _ _ eq_refl hunf hpre hstep huniq).
      rw app_comm_cons app_assoc. symmetry. now rw mkApps_app.
Qed.

Lemma es_quot_shape Γ t v :
  erased_step Σ Γ t v ->
  forall c u args decl,
  t = mkApps (tConst c u) args ->
  declared_constant Σ c decl ->
  (forall decl', declared_constant Σ c decl' -> decl' = decl) ->
  decl.(cst_body) = None ->
  ∑ m, (((decl.(cst_quot) = Some QuotLift) * (m = 5))
        + ((decl.(cst_quot) = Some QuotInd) * (m = 4)))
    * ∑ a, (nth_error args m = Some a)
      * ((∑ mk u' decl' m1 m2 m3,
            declared_constant Σ mk decl' * (decl'.(cst_quot) = Some QuotMk)
            * (a.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3]))
         + (∑ a', erased_step Σ Γ a.(aa_arg) a')).
Proof.
  induction 1; intros cq uq argsq declq hargs hdecl huniq hbody.
  all: try (apply (f_equal head) in hargs; rw ?head_mkApps in hargs;
            cbn in hargs; discriminate hargs).
  all: try (apply mkApps_notApp_inj in hargs as [he <-];
            [| reflexivity | reflexivity]; noconf he).
  - exfalso.
    change (mkApps (tConst c u) [] = mkApps (tConst cq uq) argsq) in hargs.
    apply mkApps_notApp_inj in hargs as [he _]; [| reflexivity | reflexivity].
    noconf he. rw (huniq _ d) in e. rw hbody in e. discriminate e.
  - exists 5. split; [left; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n6. split; [reflexivity|].
    left. exists mk, u', decl', mk1, mk2, mk3. repeat split; eassumption.
  - exists 5. split; [left; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n6. split; [reflexivity|]. right. exists q'. exact X.
  - exists 4. split; [right; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n5. split; [reflexivity|].
    left. exists mk, u', decl', mk1, mk2, mk3. repeat split; eassumption.
  - exists 4. split; [right; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n5. split; [reflexivity|]. right. exists q'. exact X.
  - destruct argsq as [|x argsq] using rev_ind; [discriminate hargs|clear IHargsq].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    destruct (IHX _ _ _ _ eq_refl hdecl huniq hbody) as [m [hm [a [hnth hcase]]]].
    exists m. split; [exact hm|]. exists a. split; [|exact hcase].
    rw nth_error_app_lt; [|exact hnth].
    apply nth_error_Some_length in hnth. exact hnth.
Qed.

End ErasedValues.

Ltac es_step_absurd :=
  exfalso;
  match goal with
  | H : erased_step _ _ (mkApps (tCoFix _ _) _) _ |- _ =>
      exact (es_not_mkApps_cofix _ _ _ _ _ _ H)
  | H : erased_step _ _ _ _ |- _ =>
      pose proof (es_not_value_former _ _ _ _ H) as hvf; discriminate hvf
  end.

Ltac es_spine_of t :=
  lazymatch t with
  | mkApps (tConst ?c ?u) ?l => constr:((c, u, l))
  | mkApp ?a ?f =>
      let r := es_spine_of f in
      lazymatch r with (?c, ?u, ?l) => constr:((c, u, l ++ [a])) end
  | tApp ?na ?sA ?sB ?A ?B ?f ?a =>
      let r := es_spine_of f in
      lazymatch r with
      | (?c, ?u, ?l) => constr:((c, u, l ++ [mk_app_annot na sA sB A B a]))
      end
  | tConst ?c ?u => constr:((c, u, @nil app_annot))
  end.

Ltac es_quot_spine_in H :=
  lazymatch type of H with
  | erased_step ?S ?G ?t ?v =>
      let r := es_spine_of t in
      lazymatch r with
      | (?c, ?u, ?l) =>
          let l' := eval cbv [app] in l in
          change (erased_step S G (mkApps (tConst c u) l') v) in H
      end
  end.

Section ErasedDeterminism.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ).

Ltac es_quot_decls_unique :=
  repeat match goal with
  | d : declared_constant _ ?c ?decl, d' : declared_constant _ ?c ?decl' |- _ =>
      tryif constr_eq decl decl' then fail
      else (pose proof (declared_constant_unique wfΣ d d'); subst decl')
  end.

Ltac es_annot_eta :=
  repeat match goal with
  | Hn : aa_name ?x = aa_name ?y, Hs : aa_sdom ?x = aa_sdom ?y,
    Hc : aa_scod ?x = aa_scod ?y, Hd : aa_dom ?x = aa_dom ?y,
    Hco : aa_cod ?x = aa_cod ?y, Ha : aa_arg ?x = aa_arg ?y |- _ =>
      tryif constr_eq x y then fail
      else (assert (y = x) by (destruct x, y; cbn in *; congruence); subst y)
  end.

Ltac es_quot_mk_spine_inj :=
  match goal with
  | E : ?t = mkApps (tConst _ _) _, E' : ?t = mkApps (tConst _ _) _ |- _ =>
      tryif constr_eq E E' then fail
      else (rw E in E'; apply mkApps_notApp_inj in E' as [he hl];
            [| reflexivity | reflexivity]; noconf he; noconf hl)
  end.

Ltac es_quot_stuck_absurd :=
  exfalso;
  repeat match goal with
  | H : erased_step _ _ ?t _, E : ?t = mkApps (tConst _ _) _ |- _ => rw E in H
  end;
  match goal with
  | H : erased_step _ _ _ _,
    d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some _ |- _ =>
      es_quot_spine_in H;
      lazymatch type of H with
      | erased_step _ _ (mkApps (tConst c ?u) ?l) _ =>
          destruct (es_quot_shape _ _ _ _ H c u l decl eq_refl d
                      (fun d' hd' => declared_constant_unique wfΣ d hd')
                      (quot_constant_body wfΣ d e))
            as [m [[[hk hm]|[hk hm]] [a [hnth hcase]]]];
          subst m; cbn in hnth; first [discriminate hnth | congruence]
      end
  end.

Lemma erased_step_unique Γ t u v :
  erased_step Σ Γ t u -> erased_step Σ Γ t v -> u = v.
Proof.
  intro h; induction h in v |- *; intro hv.
  9:{ symmetry. exact (snd (es_fix_shape _ _ _ _ hv _ _ _ _ _ eq_refl e) e0). }
  9:{ symmetry. exact (es_fix_arg_shape _ _ _ _ hv _ _ _ _ _ _ _ _
                         eq_refl e e0 h (fun w hw => eq_sym (IHh w hw))). }
  all: depelim hv.
  all: try reflexivity.
  all: try head_absurd.
  all: try es_step_absurd.
  all: try (exfalso; match goal with
    | Hd : declared_inductive _ ?i _ ?id, Hr : ind_relevance ?id = Relevant,
      Hd' : declared_inductive _ ?i _ ?id', Hr' : ind_relevance ?id' = Irrelevant |- _ =>
        exact (relevance_absurd wfΣ Hd Hd' Hr Hr') end).
  all: try (now f_equal; congruence).
  all: try (now f_equal; eauto).
  all: try (now cofix_spine_inj; f_equal; congruence).
  all: es_annot_eta.
  all: try es_quot_stuck_absurd.
  all: try (now es_quot_mk_spine_inj; es_quot_decls_unique; f_equal; congruence).
  all: try (now repeat f_equal; eauto).
  - (* two unfoldings of one constant *)
    pose proof (declared_constant_unique wfΣ d d0) as ->. rw e in e0. now noconf e0.
  - (* two irrelevant contractions *)
    pose proof d as dg. pose proof d0 as dg0.
    unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
    destruct (declared_inductive_inj dg dg0) as [<- <-].
    match goal with H : ind_ctors _ = [_], H' : ind_ctors _ = [_] |- _ => tryif constr_eq H H' then fail else (rw H in H'; noconf H') end. reflexivity.
  - (* the application congruence against the fixpoint contraction *)
    assert (hfull : erased_step Σ Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a))
      by now constructor.
    exact (snd (es_fix_shape _ _ _ _ hfull _ _ _ _ _ H e) e0).
  - (* the application congruence against the argument congruence *)
    destruct suffix as [|y suf] using rev_ind; [|clear IHsuf].
    + exfalso.
      rw mkApps_app in H. cbn in H. unfold mkApp in H. noconf H.
      destruct (es_fix_shape _ _ _ _ h _ _ _ _ _ eq_refl e) as [hlt _]. lia.
    + rw app_comm_cons app_assoc mkApps_app in H. cbn in H.
      unfold mkApp in H. noconf H.
      assert (hshort : erased_step Σ Γ (mkApps (tFix mfix idx) (pre ++ a0 :: suf))
          (mkApps (tFix mfix idx) (pre ++ mk_app_annot a0.(aa_name)
             a0.(aa_sdom) a0.(aa_scod) a0.(aa_dom) a0.(aa_cod) a' :: suf)))
        by (eapply es_fix_arg; eassumption).
      rw (IHh _ hshort) app_comm_cons app_assoc. symmetry. now rw mkApps_app.
Qed.

(** * The checkpoint: two steps from erasure-equal terms agree after erasure

    Each step either keeps the erasure (a lift step, possibly under the head
    congruences) or is matched by an erased step; two erased steps from one
    erased term in one erased context have the same result.  So steps of two
    terms with equal erasure stay in equal erasure, up to the lift steps one
    side takes on its own. *)
Theorem erasure_step_agreement Γ Γ' t t' u u' :
  whred1 Σ Γ t t' -> whred1 Σ Γ' u u' ->
  erase_context Γ = erase_context Γ' -> ea t = ea u ->
  (ea t = ea t') + (ea u = ea u') + (ea t' = ea u').
Proof.
  intros ht hu eΓ e.
  destruct (erase_step Σ (nj_step Γ t t') ht) as [ht'|st]; [left; left; exact ht'|].
  destruct (erase_step Σ (nj_step Γ' u u') hu) as [hu'|su]; [left; right; exact hu'|].
  right. rw eΓ e in st. exact (erased_step_unique _ _ _ _ st su).
Qed.

End ErasedDeterminism.
