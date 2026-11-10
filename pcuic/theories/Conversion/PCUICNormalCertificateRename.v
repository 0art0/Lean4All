(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require Import PCUICNatLiteralConversionSyntax.
(** Renaming a normalization certificate: the judgement a renaming carries one
    to, and the facts its rules read off renamed syntax.

    This is layer three of the renaming transport the completeness proof of
    [PCUICNormalComplete.v] needs, and the only one that mentions
    [certified_derivation].  Layer one, the renaming of deep normal forms and
    the invariance of their comparison, and layer two, the renaming [nren] a
    derivation may be moved along, are both in
    [Conversion/PCUICNormalRenaming.v].

    What is here is the statement.  [nj_rename] fixes which renaming each
    component of a judgement travels by, and that is the design content: a term
    by [rename], a normal form by [rename_nf], a context form by
    [rename_nf_ctx], a block's form by [rename_nf_mfix] at the block's length,
    an application spine's annotations by [map_annot_shift rename shiftn], which
    shifts the codomain alone since it lives under the binder the domain
    introduces and which is the form the existing [rename_app_spine] is stated
    with, and a telescope by [rename_telescope], because the tail of a telescope
    is not a context extension and its declarations are not in scope for one
    another the way a context's are.

    What is NOT here is the induction

      certified_derivation Σ j ->
      forall Δ f, nren (nj_ctx j) Δ f -> certified_derivation Σ (nj_rename Δ f j)

    and the weakening corollary the congruences call,
    [whred Σ Γ t t' -> whred Σ (Γ ,, d) (lift0 1 t) (lift0 1 t')].  The
    relation has seventy-two constructors; twenty-nine of them fall to
    transporting the typing premises by [nren_typing], the conversion
    decorations by [nren_conv], and rebuilding the node, and forty-one need
    their own argument: the binder extensions through [nren_snoc] and
    [nren_app], the record [irrelevant_case_data] with its two type
    derivations and its normal-form DISEQUALITY, which is where layer one is
    used, the declaration lookups, and the commutations of renaming with
    [case_predicate_context], [case_branch_type] and the closed declared
    types. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICCases PCUICSigmaCalculus PCUICRenameDef PCUICTyping PCUICCumulativitySpec
  PCUICGlobalEnv PCUICOnFreeVars PCUICClosed PCUICClosedTyp PCUICEquality
  PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICCtxInst PCUICGuardSpecification PCUICFixObligationSubst
  PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICRenameConv PCUICWeakeningConv
  PCUICInstConv PCUICNormalForms PCUICNormalRenaming PCUICNormalCertificate.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From MetaRocq.PCUIC Require Import PCUICFixObligationSubst.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.

Set Default Goal Selector "!".

Definition nj_ctx (j : normalization_judgment) : context :=
  match j with
  | nj_step Γ _ _ | nj_red Γ _ _ | nj_red_type Γ _ _ _ | nj_red_term Γ _ _ _ _
  | nj_whne Γ _ | nj_whnf Γ _ | nj_type Γ _ _ _ | nj_type_whnf Γ _ _ _
  | nj_normal Γ _ _ _ _ _ | nj_normal_whnf Γ _ _ _ _ _ | nj_neutral Γ _ _ _ _
  | nj_spine Γ _ _ _ _ _ | nj_args Γ _ _ _ | nj_prims Γ _ _ _ _ _ | nj_context Γ _ _
  | nj_branches Γ _ _ _ _ _ _ _ _ | nj_mfix Γ _ _ _ => Γ
  end.

(** The judgement a renaming carries one to.  Each component travels by the
    renaming of its own syntax: a term by [rename], a normal form by
    [rename_nf], a context form by [rename_nf_ctx], a block's form by
    [rename_nf_mfix] at the block's length, and a telescope by
    [rename_telescope], since a telescope's tail is not a context extension. *)
Definition nj_rename (Δ : context) (f : nat -> nat)
    (j : normalization_judgment) : normalization_judgment :=
  match j with
  | nj_step _ t u => nj_step Δ (rename f t) (rename f u)
  | nj_red _ t u => nj_red Δ (rename f t) (rename f u)
  | nj_red_type _ A A' s => nj_red_type Δ (rename f A) (rename f A') s
  | nj_red_term _ t t' A s =>
      nj_red_term Δ (rename f t) (rename f t') (rename f A) s
  | nj_whne _ t => nj_whne Δ (rename f t)
  | nj_whnf _ t => nj_whnf Δ (rename f t)
  | nj_type _ A nA s => nj_type Δ (rename f A) (rename_nf f nA) s
  | nj_type_whnf _ A nA s => nj_type_whnf Δ (rename f A) (rename_nf f nA) s
  | nj_normal _ t n A nA s =>
      nj_normal Δ (rename f t) (rename_nf f n) (rename f A) (rename_nf f nA) s
  | nj_normal_whnf _ t n A nA s =>
      nj_normal_whnf Δ (rename f t) (rename_nf f n) (rename f A)
        (rename_nf f nA) s
  | nj_neutral _ t n A s =>
      nj_neutral Δ (rename f t) (rename_nf f n) (rename f A) s
  | nj_spine _ h T args n T' =>
      nj_spine Δ (rename f h) (rename f T)
        (map (map_annot_shift rename shiftn f) args)
        (rename_nf f n) (rename f T')
  | nj_args _ args Ξ n =>
      nj_args Δ (map (rename f) args) (rename_telescope f Ξ) (rename_nf f n)
  | nj_prims _ A nA s values n =>
      nj_prims Δ (rename f A) (rename_nf f nA) s (map (rename f) values) (rename_nf f n)
  | nj_context _ Ξ n => nj_context Δ (rename_context f Ξ) (rename_nf_ctx f n)
  | nj_branches _ ci mdecl idecl p k ctors brs n =>
      nj_branches Δ ci mdecl idecl (rename_predicate f p) k ctors
        (map (rename_branch f) brs) (rename_nf f n)
  | nj_mfix _ Ξ defs n =>
      nj_mfix Δ (rename_context f Ξ)
        (map (map_def (rename f) (rename (shiftn #|Ξ| f))) defs)
        (rename_nf_mfix #|Ξ| f n)
  end.

(** A telescope's tail is substituted as each argument is consumed, so the
    renaming of a substituted telescope is the substitution of the renamed
    arguments into the telescope renamed one level further in.  This is the
    renaming counterpart of [PCUICInstConv.inst_subst_telescope], and it
    belongs beside [rename_subst] upstream; it is here so that adding it does
    not rebuild the half of the tree below [PCUICRenameConv.v]. *)
Lemma rename_subst_telescope f s Ξ :
  rename_telescope f (subst_telescope s 0 Ξ) =
  subst_telescope (map (rename f) s) 0 (rename_telescope (shiftn #|s| f) Ξ).
Proof.
  rw /rename_telescope /subst_telescope.
  rw !mapi_compose. apply mapi_ext => k' dd.
  rw !compose_map_decl; apply map_decl_ext => t'.
  rw Nat.add_0_r. now rw rename_subst.
Qed.

(** A two-list walk at a cons, inverted.  [All2] is in [Type], so this
    eliminates into the derivations the walk's facts are consumed by, which
    the [Prop]-valued [Forall2] the records carry does not. *)
Lemma all2_cons_inv {A B} {R : A -> B -> Type} {x l y l'} :
  All2 R (x :: l) (y :: l') -> R x y × All2 R l l'.
Proof. intro h. depelim h. split; assumption. Qed.

Section Facts.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A context form's length is the length of the context it normalizes, and a
    block's is the number of definitions.  The renaming preserves both, which
    is what lets the shifts inside the forms be read off either side. *)
Lemma certified_derivation_nf_len {j} (h : certified_derivation Σ j) :
  match j with
  | nj_context _ Ξ n => nf_len n = #|Ξ|
  | nj_mfix _ _ defs n => nf_len n = #|defs|
  | _ => True
  end.
Proof. induction h; cbn; auto; congruence. Qed.

Lemma nf_len_context {Γ Ξ n} :
  certified_derivation Σ (nj_context Γ Ξ n) -> nf_len n = #|Ξ|.
Proof. intro h. exact (certified_derivation_nf_len h). Qed.

Lemma nf_len_mfix {Γ Ξ defs n} :
  certified_derivation Σ (nj_mfix Γ Ξ defs n) -> nf_len n = #|defs|.
Proof. intro h. exact (certified_derivation_nf_len h). Qed.

(** The depth at which an irrelevant match's two tests live: the context of
    its single branch, which the branches walk records. *)
Lemma certified_derivation_tests_depth {j} (h : certified_derivation Σ j) :
  match j with
  | nj_branches _ ci md id p k (cd :: _) (br :: _) n =>
      nf_tests_depth n
      = #|(case_branch_type ci.(ci_ind) md id p br
             (case_predicate_term ci md id p) k cd).1|
  | _ => True
  end.
Proof.
  induction h; cbn; auto.
  match goal with
  | hc : certified_derivation Σ (nj_context _ _ _) |- _ =>
      exact (nf_len_context hc)
  end.
Qed.

(** Whether a head is a fixpoint application is a test on the head alone, and
    renaming does not change which constructor a head is. *)
Lemma head_tApp na sa sb A B t u : head (tApp na sa sb A B t u) = head t.
Proof. exact (head_tapp (mk_app_annot na sa sb A B u) t). Qed.

Lemma isFixApp_rename f t : isFixApp (rename f t) = isFixApp t.
Proof.
  unfold isFixApp. induction t; cbn [rename]; rw ?head_tApp; auto.
Qed.

(** The quotient side conditions read the head's declaration and count the
    spine, and a renaming changes neither. *)
Lemma quot_kind_of_rename f t : quot_kind_of Σ (rename f t) = quot_kind_of Σ t.
Proof. destruct t; reflexivity. Qed.

Lemma quot_mk_spineb_rename f t : quot_mk_spineb Σ (rename f t) = quot_mk_spineb Σ t.
Proof.
  unfold quot_mk_spineb. destruct (decompose_app t) as [hd args] eqn:e.
  rw (decompose_app_rename e) quot_kind_of_rename length_map. reflexivity.
Qed.

Lemma quot_eliminator_headb_rename f t :
  quot_eliminator_headb Σ (rename f t) = quot_eliminator_headb Σ t.
Proof.
  unfold quot_eliminator_headb. destruct (decompose_app t) as [hd args] eqn:e.
  rw (decompose_app_rename e) quot_kind_of_rename length_map. reflexivity.
Qed.

(** The node of a quotient reduct is read off a closed declared type, so a
    renaming only reaches the three nodes it is instantiated by. *)
Lemma quot_function_domain_rename f {ty u n1 n2 n3 D} :
  closed ty ->
  quot_function_domain ty u n1 n2 n3 = Some D ->
  quot_function_domain ty u (map_annot_shift rename shiftn f n1)
    (map_annot_shift rename shiftn f n2) (map_annot_shift rename shiftn f n3)
  = Some (rename f D).
Proof.
  intros hc hD. unfold quot_function_domain in *.
  assert (hcu : closedn 0 (ty@[u])) by (rw closedn_subst_instance; exact hc).
  destruct (ty@[u]) as [ |  |  |  |  | ? ? ? A1 B1 |  |  |  |  |  |  |  |  |  |  |  | |]; try discriminate hD.
  destruct B1 as [ |  |  |  |  | ? ? ? A2 B2 |  |  |  |  |  |  |  |  |  |  |  | |]; try discriminate hD.
  destruct B2 as [ |  |  |  |  | ? ? ? A3 B3 |  |  |  |  |  |  |  |  |  |  |  | |]; try discriminate hD.
  destruct B3 as [ |  |  |  |  | ? ? ? A4 B4 |  |  |  |  |  |  |  |  |  |  |  | |]; try discriminate hD.
  injection hD as <-. cbn in hcu. rtoProp.
  cbn [map_annot_shift aa_arg]. rw rename_subst0. cbn [map length].
  rw (rename_closedn f 3 A4). 2: reflexivity. assumption.
Qed.

Lemma eqb_rename_injective f x y : injective f ->
  eqb (rename f x) (rename f y) = eqb x y.
Proof.
  intro hf. destruct (eqb_spec x y) as [->|ne].
  - apply eqb_refl.
  - destruct (eqb_spec (rename f x) (rename f y)) as [e|]; [|reflexivity].
    exfalso. exact (ne (rename_injective x f y hf e)).
Qed.

(** The principal comparison is insensitive to an injective renaming. *)
Lemma principal_annotsb_rename f ty args : injective f ->
  principal_annotsb (rename f ty) (map (map_annot_shift rename shiftn f) args)
  = principal_annotsb ty args.
Proof.
  intro hf. induction args as [|n args IH] in ty |- *; [reflexivity|].
  destruct ty; try reflexivity.
  cbn [rename map principal_annotsb map_annot_shift aa_arg aa_dom aa_cod aa_sdom aa_scod].
  rw -rename_subst10 IH. f_equal.
  exact (eqb_rename_injective f (tProd na sA sB ty1 ty2)
    (tProd na n.(aa_sdom) n.(aa_scod) n.(aa_dom) n.(aa_cod)) hf).
Qed.

Lemma principal_annotsb_rename_closed f ty args : injective f -> closed ty ->
  principal_annotsb ty (map (map_annot_shift rename shiftn f) args)
  = principal_annotsb ty args.
Proof.
  intros hf hc. rw -{1}(rename_closed f ty hc). exact (principal_annotsb_rename f ty args hf).
Qed.

Lemma quot_mk_principal_spineb_rename f t : injective f ->
  quot_mk_principal_spineb Σ (rename f t) = quot_mk_principal_spineb Σ t.
Proof.
  intro hf. unfold quot_mk_principal_spineb. destruct (decompose_app t) as [hd args] eqn:e.
  rw (decompose_app_rename e). destruct hd; try reflexivity. cbn [rename].
  destruct (lookup_constant Σ _) as [d|] eqn:hl; [|reflexivity].
  destruct (cst_quot d) as [[]|]; try reflexivity.
  rw length_map. f_equal.
  apply principal_annotsb_rename_closed; [exact hf|].
  rw closedn_subst_instance.
  have dd : declared_constant Σ k d.
  { apply declared_constant_from_gen; exact (lookup_constant_declared_gen hl). }
  exact (declared_constant_closed_type dd).
Qed.

End Facts.

(* ===================================================================== *)
(** * What the rules read off renamed syntax                              *)
(* ===================================================================== *)

Section Commutations.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma rename_closed_type_of_constructor f c mdecl idecl cdecl u :
  declared_constructor Σ c mdecl idecl cdecl ->
  rename f (type_of_constructor mdecl cdecl c u)
    = type_of_constructor mdecl cdecl c u.
Proof. intro hd. apply rename_closed. exact (declared_constructor_closed_type hd). Qed.

(** A projection's declared type is closed under the parameters and the
    scrutinee, so renaming it is renaming that substitution's arguments. *)
Lemma rename_proj_type f p mdecl idecl cdecl pdecl c args u :
  declared_projection Σ p mdecl idecl cdecl pdecl -> #|args| = mdecl.(ind_npars) ->
  rename f (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) =
  subst0 (rename f c :: List.rev (map (rename f) args)) pdecl.(proj_type)@[u].
Proof.
  intros hd hl. rw rename_subst0 /= map_rev. f_equal.
  rw List.length_rev hl. apply rename_closedn.
  rw closedn_subst_instance. exact (declared_projection_closed_type hd).
Qed.

(** The predicate's own term and the type a match concludes at commute with the
    renaming, which is what the neutral case rules need in order to rebuild
    their conclusion type. *)
Lemma rename_case_predicate_term f ci mdecl idecl p :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> wf_predicate mdecl idecl p ->
  rename f (case_predicate_term ci mdecl idecl p) =
  case_predicate_term ci mdecl idecl (rename_predicate f p).
Proof.
  intros hd wfp. rw /case_predicate_term rename_it_mkLambda_or_LetIn.
  rw (rename_case_predicate_context hd wfp).
  rw case_predicate_context_length //.
Qed.

Lemma rename_case_result_type f ci mdecl idecl p indices c :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> wf_predicate mdecl idecl p ->
  rename f (case_result_type ci mdecl idecl p indices c) =
  case_result_type ci mdecl idecl (rename_predicate f p)
    (map (rename f) indices) (rename f c).
Proof.
  intros hd wfp. rw /case_result_type /case_type rename_mkApps.
  rw (rename_case_predicate_term f ci mdecl idecl p hd wfp).
  rw rename_app_spine (rename_case_predicate_context hd wfp) /=.
  rw map_app /=. reflexivity.
Qed.

(** A branch's result, which is a CONTEXT and a type in it.  The declared
    constructor body is closed, so the renaming leaves it alone and only the
    branch's own context and body move. *)
Lemma rename_case_branch_result f ci mdecl idecl p br cdecl :
  declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl ->
  wf_predicate mdecl idecl p -> wf_branch cdecl br ->
  case_branch_result ci mdecl idecl (rename_predicate f p) (rename_branch f br)
    cdecl =
  map_pair (rename_context f) (rename (shiftn #|bcontext br| f))
    (case_branch_result ci mdecl idecl p br cdecl).
Proof.
  intros hd wfp wfb.
  rw /case_branch_result /case_predicate_term.
  rw -{1}(rename_closed_constructor_body mdecl cdecl f
            (declared_constructor_closed hd)).
  exact (rename_case_branch_type f ci 0 mdecl idecl p br cdecl hd wfp wfb).
Qed.

Corollary rename_case_branch_context f ci mdecl idecl p br cdecl :
  declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl ->
  wf_predicate mdecl idecl p -> wf_branch cdecl br ->
  (case_branch_result ci mdecl idecl (rename_predicate f p)
     (rename_branch f br) cdecl).1
  = rename_context f (case_branch_result ci mdecl idecl p br cdecl).1.
Proof.
  intros hd wfp wfb. rw (rename_case_branch_result f ci mdecl idecl p br cdecl
    hd wfp wfb) //.
Qed.

Corollary rename_case_branch_length f ci mdecl idecl p br cdecl :
  declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl ->
  wf_predicate mdecl idecl p -> wf_branch cdecl br ->
  #|(case_branch_result ci mdecl idecl (rename_predicate f p)
       (rename_branch f br) cdecl).1|
  = #|(case_branch_result ci mdecl idecl p br cdecl).1|.
Proof.
  intros hd wfp wfb.
  rw (rename_case_branch_context f ci mdecl idecl p br cdecl hd wfp wfb).
  now rw rename_context_length.
Qed.

(** The left side of the comparison an irrelevant match performs: the node's
    own result type, lifted over the branch's context, which is where the two
    sides are compared.  The renaming of a [lift0] over that context is the
    renaming of what is lifted, shifted by its length. *)
Lemma rename_case_comparison_left f ci mdecl idecl p br cdecl indices c :
  declared_constructor Σ (ci.(ci_ind), 0) mdecl idecl cdecl ->
  wf_predicate mdecl idecl p -> wf_branch cdecl br ->
  rename (shiftn #|(case_branch_result ci mdecl idecl p br cdecl).1| f)
    (case_comparison_left ci mdecl idecl p br cdecl indices c)
  = case_comparison_left ci mdecl idecl (rename_predicate f p)
      (rename_branch f br) cdecl (map (rename f) indices) (rename f c).
Proof.
  intros hd wfp wfb.
  rw /case_comparison_left.
  rw (rename_case_branch_length f ci mdecl idecl p br cdecl hd wfp wfb).
  rw -(rename_case_result_type f ci mdecl idecl p indices c (proj1 hd) wfp).
  rw !lift0_rename !rename_compose. apply rename_ext. intro i.
  rw /shiftn /rshiftk.
  destruct (Nat.ltb_spec (#|(case_branch_result ci mdecl idecl p br cdecl).1| + i)
    #|(case_branch_result ci mdecl idecl p br cdecl).1|); [lia|].
  do 2 f_equal. lia.
Qed.

(** An argument walk travels along a renaming: each argument's typing moves by
    [nren_typing], and the tail's telescope by [rename_subst_telescope].  The
    projection rule and both argument rules read this. *)
Lemma ctx_inst_nren {Γ Δ f args Ξ} : nren (Σ := Σ) Γ Δ f ->
  ctx_inst (typing Σ) Γ args Ξ ->
  ctx_inst (typing Σ) Δ (map (rename f) args) (rename_telescope f Ξ).
Proof.
  intros hr X.
  induction X as [|na s t i inst Ξ' hty X ih|na s b t inst Ξ' X ih].
  - constructor.
  - rw rename_telescope_cons /rename_decl /=. constructor.
    + exact (nren_typing hr hty).
    + rw -(rename_subst_telescope f [i] Ξ'). exact ih.
  - rw rename_telescope_cons /rename_decl /=. constructor.
    rw -(rename_subst_telescope f [b] Ξ'). exact ih.
Qed.

(** The declared telescopes an argument walk runs over are closed, so a
    renaming leaves them alone.  Four rules pass one of them to [nj_args] and
    want it back unchanged on the renamed side. *)
Lemma closed_ind_telescope {ind md id u} :
  declared_inductive Σ ind md id -> closed_ctx (ind_telescope md id u).
Proof.
  intro hd. rw /ind_telescope closedn_subst_instance_context.
  exact (declared_inductive_closed_pars_indices hd).
Qed.

Lemma closed_ind_params {ind md id} :
  declared_inductive Σ ind md id -> closed_ctx (ind_params md).
Proof.
  intro hd. pose proof (h := declared_inductive_closed_pars_indices hd).
  rw closedn_ctx_app in h. move/andP: h => [] hp _. exact hp.
Qed.

Lemma closed_cstr_telescope {ind k md id cd u} :
  declared_constructor Σ (ind, k) md id cd ->
  closed_ctx (cstr_telescope ind md cd u).
Proof.
  intro hd. rw /cstr_telescope.
  pose proof (hc := declared_constructor_closed hd).
  move/andP: hc => [] hc _. move/andP: hc => [] hargs _.
  rw closedn_ctx_app !closedn_subst_instance_context. len.
  apply/andP. split.
  - exact (closed_ind_params (proj1 hd)).
  - exact hargs.
Qed.

Lemma rename_closed_telescope f {Ξ} :
  closed_ctx Ξ -> rename_telescope f (List.rev Ξ) = List.rev Ξ.
Proof.
  intro hc. rw -rename_context_telescope. f_equal.
  rw -{2}(rename_closedn_ctx f 0 Ξ hc) shiftn0 //.
Qed.

Corollary rename_ind_telescope f {ind md id u} :
  declared_inductive Σ ind md id ->
  rename_telescope f (List.rev (ind_telescope md id u))
    = List.rev (ind_telescope md id u).
Proof. intro hd. exact (rename_closed_telescope f (closed_ind_telescope hd)). Qed.

Corollary rename_cstr_telescope f {ind k md id cd u} :
  declared_constructor Σ (ind, k) md id cd ->
  rename_telescope f (List.rev (cstr_telescope ind md cd u))
    = List.rev (cstr_telescope ind md cd u).
Proof. intro hd. exact (rename_closed_telescope f (closed_cstr_telescope hd)). Qed.

End Commutations.

(* ===================================================================== *)
(** * The record an irrelevant match carries, transported                 *)
(* ===================================================================== *)

Section CaseData.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The two side-condition records of [type_Case] each carry a
    well-formedness fact outright; naming the projections keeps the inversion
    below independent of the names a dependent induction invents. *)
Lemma case_side_wf_predicate {wfl ty Σ' Γ ci p ps md id ind pctx} :
  case_side_conditions wfl ty Σ' Γ ci p ps md id ind pctx -> wf_predicate md id p.
Proof. intro h. destruct h as [_ wfp _ _ _ _ _ _ _ _ _ _]. exact wfp. Qed.

Lemma case_branch_wf_branches {wfl ty Σ' Γ ci p ps md id ptm brs} :
  case_branch_typing wfl ty Σ' Γ ci p ps md id ptm brs -> wf_branches id brs.
Proof. intro h. destruct h as [wfb _]. exact wfb. Qed.

(** What a well typed match knows about its predicate and its branches.  Both
    facts are premises of [type_Case], and a conversion of the result type does
    not touch them. *)
Lemma case_typing_wf {Γ ci p c brs T} :
  typing Σ Γ (tCase ci p c brs) T ->
  ∑ mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    wf_predicate mdecl idecl p × wf_branches idecl brs.
Proof.
  intro h. depind h.
  all: try solve [match goal with IH : wf _ -> ∑ _, _ |- _ => exact (IH wfΣ) end].
  eexists; eexists; split; [eassumption|split];
    [ eapply case_side_wf_predicate; eassumption
    | eapply case_branch_wf_branches; eassumption ].
Qed.

(** Taking the equation as an ARGUMENT rather than rewriting with it keeps the
    dependency of the case record on its branch list out of the way. *)
Lemma forall2_singleton_inv {A B} {R : A -> B -> Prop} {x l y} :
  Forall2 R [x] l -> l = [y] -> R x y.
Proof. intros h e. subst l. inversion h as [|? ? ? ? r _]. exact r. Qed.

(** The relevance premises travel by the typing of the sort they name: the
    sort itself is not touched by a renaming. *)
Lemma is_relevant_nren {Γ Δ f T} : nren (Σ := Σ) Γ Δ f ->
  is_relevant typing Σ Γ T -> is_relevant typing Σ Δ (rename f T).
Proof.
  intros hr [s [hs hrel]]. exists s. split; [|exact hrel].
  pose proof (h := nren_typing hr hs). cbn in h. exact h.
Qed.

Lemma is_irrelevant_nren {Γ Δ f T} : nren (Σ := Σ) Γ Δ f ->
  is_irrelevant typing Σ Γ T -> is_irrelevant typing Σ Δ (rename f T).
Proof.
  intros hr [s [hs hrel]]. exists s. split; [|exact hrel].
  pose proof (h := nren_typing hr hs). cbn in h. exact h.
Qed.

(** The premises of [type_Case], recovered.  A conversion of the result type
    leaves all of them alone, which is the second case of the induction. *)
Lemma case_typing_inv {Γ ci p c brs T} :
  typing Σ Γ (tCase ci p c brs) T ->
  ∑ indices ps mdecl idecl,
    declared_inductive Σ ci.(ci_ind) mdecl idecl
    × typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
        p.(preturn) (tSort ps)
    × typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices))
    × case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
        mdecl idecl indices (case_predicate_context ci.(ci_ind) mdecl idecl p)
    × case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
        mdecl idecl
        (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p) brs.
Proof.
  intro h. depind h.
  all: try solve [match goal with IH : wf _ -> ∑ _, _ |- _ => exact (IH wfΣ) end].
  do 4 eexists. refine (_, (_, (_, (_, _)))). all: eassumption.
Qed.

(** A branch's context agrees with the constructor's up to binder names, which
    is what the projections the irrelevant reduct emits are indexed by. *)
Lemma case_branch_alpha {wfl ty Σ' Γ ci p ps md id ptm brs} :
  case_branch_typing wfl ty Σ' Γ ci p ps md id ptm brs ->
  All2i (fun i cd br => eq_context_upto_names br.(bcontext)
                          (cstr_branch_context ci md cd)) 0 id.(ind_ctors) brs.
Proof.
  intro h. destruct h as [_ hall].
  eapply All2i_impl; [exact hall|]. intros i cd br hb. exact (fst hb).
Qed.

(** A branch's context is closed under the predicate's parameters.  This is
    [ic_closed_bctx] at an arbitrary branch rather than the single branch of an
    irrelevant match, and it is what [rename_iota_red] asks for. *)
Lemma case_branch_closed {Γ ci p c brs T k br} :
  typing Σ Γ (tCase ci p c brs) T ->
  nth_error brs k = Some br ->
  closedn_ctx #|p.(pparams)| br.(bcontext).
Proof.
  intros ht hnth.
  destruct (case_typing_inv ht)
    as (indices & ps & md' & id' & hd' & hret & hsc & hside & hbt).
  assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0))
                  (p.(pparams) ++ indices)).
  { pose proof (h := type_is_open_term hsc). move: h. cbn. trivial. }
  rw forallb_app in hpi. move/andP: hpi => [] hpars _.
  destruct (case_open_facts_typing
              (wf_local_closed_context (typing_wf_local hsc)) hd' hret
              hside hbt hpars) as [_ _ hbrsf _ _].
  pose proof (hbr := nth_error_all hnth hbrsf).
  move/andP: hbr => [] hbctx _.
  rw closedn_ctx_on_free_vars.
  now rw test_context_k_closed_on_free_vars_ctx in hbctx.
Qed.

Section OneCase.
Context {Γ Δ : context} {f : nat -> nat} (hr : nren (Σ := Σ) Γ Δ f).
Context {ci : case_info} {p : predicate term} {c : term}
  {brs : list (branch term)}.
Context (d : irrelevant_case_data Σ Γ ci p c brs).

Abbreviation md := d.(ic_mdecl).
Abbreviation id := d.(ic_idecl).
Abbreviation cd := d.(ic_cdecl).
Abbreviation br := d.(ic_branch).

(** The record's own data, read back as the facts the commutations ask for. *)
Lemma ic_wf_predicate : wf_predicate md id p.
Proof.
  destruct (case_typing_wf d.(ic_case_typing)) as (md' & id' & hd' & wfp & _).
  assert (he : md' = md /\ id' = id).
  { pose proof (hd1 := hd'). pose proof (hd2 := d.(ic_declared)).
    unshelve eapply declared_inductive_to_gen in hd1; tea.
    unshelve eapply declared_inductive_to_gen in hd2; tea.
    exact (declared_inductive_inj hd2 hd1). }
  destruct he as [-> ->]. exact wfp.
Qed.

Lemma ic_declared_constructor :
  declared_constructor Σ (ci.(ci_ind), 0) md id cd.
Proof. split; [exact d.(ic_declared)|]. rw d.(ic_one_constructor) //. Qed.

Lemma ic_wf_branch : wf_branch cd br.
Proof.
  destruct (case_typing_wf d.(ic_case_typing)) as (md' & id' & hd' & _ & wfb).
  assert (he : md' = md /\ id' = id).
  { pose proof (hd1 := hd'). pose proof (hd2 := d.(ic_declared)).
    unshelve eapply declared_inductive_to_gen in hd1; tea.
    unshelve eapply declared_inductive_to_gen in hd2; tea.
    exact (declared_inductive_inj hd2 hd1). }
  destruct he as [-> ->].
  unfold wf_branches in wfb.
  rw d.(ic_one_constructor) in wfb.
  exact (forall2_singleton_inv wfb d.(ic_one_branch)).
Qed.

(** The branch's context agrees with the constructor's up to names, and is
    closed under the predicate's parameters.  The first indexes the projections
    the reduct emits; the second is what [rename_iota_red] asks for. *)
Lemma ic_alpha :
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd).
Proof.
  destruct (case_typing_inv d.(ic_case_typing))
    as (indices & ps & md' & id' & hd' & _ & _ & _ & hbt).
  assert (he : md' = md /\ id' = id).
  { pose proof (hd1 := hd'). pose proof (hd2 := d.(ic_declared)).
    unshelve eapply declared_inductive_to_gen in hd1; tea.
    unshelve eapply declared_inductive_to_gen in hd2; tea.
    exact (declared_inductive_inj hd2 hd1). }
  destruct he as [-> ->].
  pose proof (hall := case_branch_alpha hbt).
  pose proof (ec := f_equal (fun l => nth_error l 0) d.(ic_one_constructor)
                : nth_error id.(ind_ctors) 0 = Some cd).
  pose proof (eb := f_equal (fun l => nth_error l 0) d.(ic_one_branch)
                : nth_error brs 0 = Some br).
  exact (All2i_nth_error hall ec eb).
Qed.

Lemma ic_closed_bctx : closedn_ctx #|p.(pparams)| br.(bcontext).
Proof.
  destruct (case_typing_inv d.(ic_case_typing))
    as (indices & ps & md' & id' & hd' & hret & hsc & hside & hbt).
  assert (hpi : forallb (on_free_vars (shiftnP #|Γ| xpred0))
                  (p.(pparams) ++ indices)).
  { pose proof (type_is_open_term hsc) as h. move: h. cbn. trivial. }
  rw forallb_app in hpi. move/andP: hpi => [] hpars _.
  destruct (case_open_facts_typing
              (wf_local_closed_context (typing_wf_local hsc)) hd' hret
              hside hbt hpars)
    as [_ _ hbrsf _ _].
  pose proof (eb := f_equal (fun l => nth_error l 0) d.(ic_one_branch)
                : nth_error brs 0 = Some br).
  pose proof (hbr := nth_error_all eb hbrsf).
  move/andP: hbr => [] hbctx _.
  rw closedn_ctx_on_free_vars.
  now rw test_context_k_closed_on_free_vars_ctx in hbctx.
Qed.

(** The branch's own context and the result's context have the same length,
    which is the shift the record's two typing fields are read at. *)
Lemma ic_branch_len :
  #|br.(bcontext)| = #|(case_branch_result ci md id p br cd).1|.
Proof.
  rw /case_branch_result case_branch_type_fst.
  now rw (case_branch_context_length ic_wf_branch).
Qed.

Lemma ic_rename_branch_result :
  case_branch_result ci md id (rename_predicate f p) (rename_branch f br) cd =
  map_pair (rename_context f)
    (rename (shiftn #|(case_branch_result ci md id p br cd).1| f))
    (case_branch_result ci md id p br cd).
Proof.
  rw -ic_branch_len.
  exact (rename_case_branch_result f ci md id p br cd
           ic_declared_constructor ic_wf_predicate ic_wf_branch).
Qed.

(** The renaming extended over the branch's context, which is where the two
    sides of the comparison live. *)
Lemma ic_nren_branch :
  nren (Σ := Σ) (Γ ,,, (case_branch_result ci md id p br cd).1)
    (Δ ,,, rename_context f (case_branch_result ci md id p br cd).1)
    (shiftn #|(case_branch_result ci md id p br cd).1| f).
Proof. exact (nren_app _ hr d.(ic_context_wf)). Qed.

Definition rename_case_data :
  irrelevant_case_data Σ Δ ci (rename_predicate f p) (rename f c)
    (map (rename_branch f) brs).
Proof.
  pose proof (wfp := ic_wf_predicate).
  pose proof (hdc := ic_declared_constructor).
  pose proof (wfb := ic_wf_branch).
  pose proof (ectx := rename_case_branch_context f ci md id p br cd hdc wfp wfb).
  pose proof (hrb := ic_nren_branch).
  refine {| ic_mdecl := md; ic_idecl := id; ic_cdecl := cd;
            ic_branch := rename_branch f br; ic_sort := d.(ic_sort) |}.
  - exact d.(ic_declared).
  - exact d.(ic_relevance).
  - exact d.(ic_elimination).
  - pose proof (h := nren_typing hr d.(ic_scrutinee)).
    cbn in h |- *. rw map_app in h. exact h.
  - destruct d.(ic_irrelevant) as [s0 [hs hrel]].
    pose proof (h := nren_typing hr hs). cbn in h |- *.
    rw map_app in h. exists s0. exact (h, hrel).
  - exact d.(ic_one_constructor).
  - exact (f_equal (map (rename_branch f)) d.(ic_one_branch)).
  - pose proof (h := nren_typing hr d.(ic_case_typing)).
    rw (rename_case_result_type f ci md id p p.(pindices) c
          d.(ic_declared) wfp) in h.
    cbn in h |- *. exact h.
  - rw ectx. exact (fst (fst hrb)).
  - rw ectx.
    pose proof (h := nren_typing hrb d.(ic_left_typing)).
    rw (rename_case_comparison_left f ci md id p br cd p.(pindices) c
          hdc wfp wfb) in h.
    cbn in h |- *. exact h.
  - rw ic_rename_branch_result /map_pair /=.
    exact (nren_typing hrb d.(ic_right_typing)).
Defined.

(** What the two irrelevant-case rules read off the transported record.  Each
    is a definitional unfolding, which is why [rename_case_data] is
    transparent. *)
Lemma rename_case_data_context :
  ic_context rename_case_data
  = Δ ,,, rename_context f (case_branch_result ci md id p br cd).1.
Proof. rw /ic_context ic_rename_branch_result /map_pair //. Qed.

Lemma rename_case_data_sort : ic_sort rename_case_data = ic_sort d.
Proof. reflexivity. Qed.

Lemma rename_case_data_left :
  ic_left rename_case_data
  = rename (shiftn #|(case_branch_result ci md id p br cd).1| f) (ic_left d).
Proof.
  rw /ic_left /=.
  exact (eq_sym (rename_case_comparison_left f ci md id p br cd p.(pindices) c
          ic_declared_constructor ic_wf_predicate ic_wf_branch)).
Qed.

Lemma rename_case_data_right :
  ic_right rename_case_data
  = rename (shiftn #|(case_branch_result ci md id p br cd).1| f) (ic_right d).
Proof. rw /ic_right ic_rename_branch_result /map_pair //. Qed.

(** The reduct an irrelevant match contracts to.  It is an [iota_red] whose
    arguments are the projections of the scrutinee, so the commutation is
    [rename_iota_red] over [rename_make_projections_ctx], and what lets the
    latter apply is that the branch's context agrees with the constructor's. *)
Lemma rename_case_data_reduct :
  rename f (ic_reduct d) = ic_reduct rename_case_data.
Proof.
  assert (hcbctxlen : #|cstr_branch_context ci.(ci_ind) md cd|
                    = #|(case_branch_result ci md id p br cd).1|).
  { exact (eq_trans (eq_sym (All2_length ic_alpha)) ic_branch_len). }
  assert (hskip : #|skipn 0 (List.rev (make_projections
            (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant) c
            p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
            (cstr_branch_context ci.(ci_ind) md cd)
            (case_branch_result ci md id p br cd).1
            (case_branch_result ci md id p br cd).1))|
          = context_assumptions br.(bcontext)).
  { rw skipn_0.
    exact (make_projections_case_branch_length ci.(ci_ind) md id cd p br
             (case_predicate_term ci md id p)
             (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant) c ic_alpha). }
  rw /ic_reduct /=.
  rw (rename_iota_red f p 0 _ br hskip ic_closed_bctx).
  f_equal. rw map_rev.
  rw (rename_make_projections_ctx f
        (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant) c
        p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
        (cstr_branch_context ci.(ci_ind) md cd) _ hcbctxlen).
  rw -(rename_case_branch_context f ci md id p br cd
         ic_declared_constructor ic_wf_predicate ic_wf_branch).
  reflexivity.
Qed.

Lemma rename_case_data_nren :
  nren (Σ := Σ) (ic_context d) (ic_context rename_case_data)
    (shiftn #|(case_branch_result ci md id p br cd).1| f).
Proof. rw rename_case_data_context. exact ic_nren_branch. Qed.

End OneCase.

End CaseData.

(* ===================================================================== *)
(** * The cases of the induction, one lemma each                          *)
(*                                                                        *)
(*  Each is the transport of ONE rule.  Keeping them apart from the        *)
(*  induction is what makes a failure point at the rule that caused it,    *)
(*  rather than at a bullet in a script of seventy-two.                    *)
(* ===================================================================== *)

Section Cases.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {Γ Δ : context} {g : nat -> nat} (hr : nren (Σ := Σ) Γ Δ g).

(** Unfolding a constant: its body is closed, so the renaming is the identity
    on it and the renamed node unfolds to the same body. *)
Lemma ren_delta {c decl body u} :
  declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  certified_derivation Σ (nj_step Δ (rename g (tConst c u))
                            (rename g (subst_instance u body))).
Proof.
  intros hd he. cbn [rename].
  rw (rename_closed g (subst_instance u body)).
  - rw closedn_subst_instance.
    exact (declared_constant_closed_body Σ c decl body wfΣ hd he).
  - eapply dn_delta; eassumption.
Defined.

(** A local definition: the renaming sends the declaration to one whose body is
    the renamed body, and the lift past the variable travels with it. *)
Lemma ren_rel {i body} :
  option_map decl_body (nth_error Γ i) = Some (Some body) ->
  certified_derivation Σ (nj_step Δ (rename g (tRel i))
                            (rename g (lift0 (S i) body))).
Proof.
  intro e. cbn [rename].
  destruct hr as [[wD u] [hi [hb _]]].
  destruct (nth_error Γ i) as [decl|] eqn:hn; cbn in e; [|discriminate e].
  destruct (u i decl eq_refl hn) as [decl' [hn' [_ [_ hbody]]]].
  injection e as e. rw e in hbody. cbn in hbody.
  destruct (decl_body decl') as [body'|] eqn:eb; cbn in hbody; [|discriminate hbody].
  injection hbody as hbody.
  replace (rename g (lift0 (S i) body)) with (lift0 (S (g i)) body').
  - apply dn_rel. now rw hn' /= eb.
  - rw !lift0_rename -hbody rename_compose. apply rename_ext. intro x. reflexivity.
Defined.

(** Cofix unfolding under a projection commutes with renaming. *)
Lemma ren_cofix_proj {pr u pars s mfix idx args narg fn T} :
  typing Σ Γ (tProj pr u pars s (mkApps (tCoFix mfix idx) args)) T ->
  typing Σ Γ (tProj pr u pars s (mkApps fn args)) T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  certified_derivation Σ
    (nj_step Δ (rename g (tProj pr u pars s (mkApps (tCoFix mfix idx) args)))
               (rename g (tProj pr u pars s (mkApps fn args)))).
Proof.
  intros ht ht' he. cbn [rename]. rw !rename_mkApps. cbn [rename].
  eapply dn_cofix_proj; [| |eapply rename_unfold_cofix; exact he].
  - pose proof (h := nren_typing hr ht). cbn in h. rw rename_mkApps in h. exact h.
  - pose proof (h := nren_typing hr ht'). cbn in h. rw rename_mkApps in h. exact h.
Defined.

(** A neutral match, at a relevant inductive and at an empty one. *)
Lemma ren_whne_case {ci p c brs T md id} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ c T -> certified_derivation Σ (nj_whne Δ (rename g c)) ->
  certified_derivation Σ (nj_whne Δ (rename g (tCase ci p c brs))).
Proof.
  intros hd hrel ht hne. cbn [rename].
  eapply dn_whne_case; [exact hd|exact hrel|exact (nren_typing hr ht)|exact hne].
Defined.

Lemma ren_whne_case_empty {ci p c brs md id} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Irrelevant ->
  id.(ind_ctors) = [] -> brs = [] ->
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  certified_derivation Σ (nj_whne Δ (rename g (tCase ci p c brs))).
Proof.
  intros hd hrel hc hb ht. cbn [rename].
  eapply dn_whne_case_empty; [exact hd|exact hrel|exact hc| |].
  - exact (f_equal (map (rename_branch g)) hb).
  - pose proof (h := nren_typing hr ht). cbn in h. rw map_app in h. exact h.
Defined.

(** A fixpoint application that does not reduce, for each of the three reasons.
    The spine's arguments are renamed one by one, so the lookup at the
    structural position is the same lookup after the renaming. *)
Lemma ren_whne_fix_short {mfix idx args narg fn} :
  unfold_fix mfix idx = Some (narg, fn) ->
  nth_error (map aa_arg args) narg = None ->
  certified_derivation Σ (nj_whne Δ (rename g (mkApps (tFix mfix idx) args))).
Proof.
  intros he hn. rw rename_mkApps. cbn [rename].
  eapply dn_whne_fix_short; [eapply rename_unfold_fix; exact he|].
  rw map_aa_arg_rename nth_error_map hn //.
Defined.

Lemma ren_whne_fix_stuck {mfix idx args narg fn a} :
  unfold_fix mfix idx = Some (narg, fn) ->
  nth_error (map aa_arg args) narg = Some a ->
  certified_derivation Σ (nj_whne Δ (rename g a)) ->
  certified_derivation Σ (nj_whne Δ (rename g (mkApps (tFix mfix idx) args))).
Proof.
  intros he hn hne. rw rename_mkApps. cbn [rename].
  eapply dn_whne_fix_stuck; [eapply rename_unfold_fix; exact he| |exact hne].
  rw map_aa_arg_rename nth_error_map hn //.
Defined.

Lemma ren_whne_fix_irrel {mfix idx args narg fn a Targ} :
  unfold_fix mfix idx = Some (narg, fn) ->
  nth_error args narg = Some a ->
  typing Σ Γ a.(aa_arg) Targ -> is_irrelevant typing Σ Γ Targ ->
  certified_derivation Σ (nj_whne Δ (rename g (mkApps (tFix mfix idx) args))).
Proof.
  intros he hn ht hirr. rw rename_mkApps. cbn [rename].
  eapply dn_whne_fix_irrel; [eapply rename_unfold_fix; exact he| | |].
  - rw nth_error_map hn //.
  - exact (nren_typing hr ht).
  - exact (is_irrelevant_nren hr hirr).
Defined.

End Cases.

Section Lengths.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

(** An argument walk consumes one argument per assumption of its telescope,
    which is what the node types read off it. *)
Lemma certified_derivation_args_length {j} (h : certified_derivation Σ j) :
  match j with
  | nj_args _ args Ξ _ => #|args| = context_assumptions Ξ
  | _ => True
  end.
Proof.
  induction h; cbn in *; auto.
  all: match goal with
       | ih : #|_| = context_assumptions (subst_telescope _ _ _) |- _ =>
           rw context_assumptions_subst_telescope in ih; lia
       end.
Qed.

Lemma nj_args_length {Γ args Ξ n} :
  certified_derivation Σ (nj_args Γ args Ξ n) ->
  #|args| = context_assumptions Ξ.
Proof. intro h. exact (certified_derivation_args_length h). Qed.

End Lengths.

Section More.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {Γ Δ : context} {g : nat -> nat} (hr : nren (Σ := Σ) Γ Δ g).

Corollary rename_ind_params_telescope {ind md id u} :
  declared_inductive Σ ind md id ->
  rename_telescope g (List.rev (subst_instance u (md.(ind_params) : context)))
    = List.rev (subst_instance u (md.(ind_params) : context)).
Proof.
  intro hd. apply rename_closed_telescope.
  rw closedn_subst_instance_context. exact (closed_ind_params hd).
Qed.

(** The extension of the renaming by one assumption, read off the derivation
    that lives under it.  Every binding rule asks for exactly this. *)
Lemma nren_vass_of {na s A B nB sB} :
  certified_derivation Σ (nj_type (Γ ,, vass na s A) B nB sB) ->
  nren (Σ := Σ) (Γ ,, vass na s A) (Δ ,, vass na s (rename g A)) (shiftn 1 g).
Proof.
  intro h.
  exact (nren_snoc hr (typing_wf_local (deep_type_has_type Σ _ _ _ _ h))).
Qed.

(** An applied inductive, as a type and as a value.  Its declared telescope is
    closed, so the argument walk runs over the same telescope on both sides, and
    the instance the form records is untouched. *)
Lemma ren_type_ind {i u args md id S nargs} :
  declared_inductive Σ i md id ->
  ind_var i md id = None ->
  typing Σ Γ (tInd i u args) (tSort S) ->
  normal_sort_eqb Σ S (id.(ind_sort))@[u] = true ->
  certified_derivation Σ (nj_args Δ (map (rename g) args)
    (rename_telescope g (List.rev (ind_telescope md id u))) (rename_nf g nargs)) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (tInd i u args))
    (rename_nf g (nfInd i (normal_instance u) nargs)) S).
Proof.
  intros hd hv ht hs hargs. cbn [rename rename_nf]. rw rename_nf_normal_instance.
  rw (rename_ind_telescope g hd) in hargs.
  eapply dn_type_ind; [exact hd|exact hv| |exact hs|exact hargs].
  pose proof (h := nren_typing hr ht). cbn in h. exact h.
Defined.

Lemma ren_normal_ind {i u args md id S U nargs} :
  declared_inductive Σ i md id ->
  ind_var i md id = None ->
  typing Σ Γ (tInd i u args) (tSort S) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (tSort S))
    (rename_nf g (nfSort S)) U) ->
  normal_sort_eqb Σ S (id.(ind_sort))@[u] = true ->
  certified_derivation Σ (nj_args Δ (map (rename g) args)
    (rename_telescope g (List.rev (ind_telescope md id u))) (rename_nf g nargs)) ->
  certified_derivation Σ (nj_normal_whnf Δ (rename g (tInd i u args))
    (rename_nf g (nfInd i (normal_instance u) nargs))
    (rename g (tSort S)) (rename_nf g (nfSort S)) U).
Proof.
  intros hd hv ht hS hs hargs. cbn [rename rename_nf] in *.
  rw rename_nf_normal_instance.
  rw (rename_ind_telescope g hd) in hargs.
  eapply dn_normal_ind; [exact hd|exact hv| |exact hS|exact hs|exact hargs].
  pose proof (h := nren_typing hr ht). cbn in h. exact h.
Defined.

Lemma ren_type_indV {i u args md id v S nargs} :
  declared_inductive Σ i md id ->
  ind_var i md id = Some v ->
  typing Σ Γ (tInd i u args) (tSort S) ->
  normal_sort_eqb Σ S (id.(ind_sort))@[u] = true ->
  certified_derivation Σ (nj_args Δ (map (rename g) args)
    (rename_telescope g (List.rev (ind_telescope md id u))) (rename_nf g nargs)) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (tInd i u args))
    (rename_nf g (nfIndV i id.(ind_sort)@[u] (masked_instance v u)
      (el_args u (ind_declared_telescope md id) nargs))) S).
Proof.
  intros hd hv ht hs hargs. cbn [rename rename_nf]. rw rename_nf_masked_instance rename_nf_el_args.
  rw (rename_ind_telescope g hd) in hargs.
  eapply dn_type_indV; [exact hd|exact hv| |exact hs|exact hargs].
  pose proof (h := nren_typing hr ht). cbn in h. exact h.
Defined.

Lemma ren_normal_indV {i u args md id v S U nargs} :
  declared_inductive Σ i md id ->
  ind_var i md id = Some v ->
  typing Σ Γ (tInd i u args) (tSort S) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (tSort S))
    (rename_nf g (nfSort S)) U) ->
  normal_sort_eqb Σ S (id.(ind_sort))@[u] = true ->
  certified_derivation Σ (nj_args Δ (map (rename g) args)
    (rename_telescope g (List.rev (ind_telescope md id u))) (rename_nf g nargs)) ->
  certified_derivation Σ (nj_normal_whnf Δ (rename g (tInd i u args))
    (rename_nf g (nfIndV i id.(ind_sort)@[u] (masked_instance v u)
      (el_args u (ind_declared_telescope md id) nargs)))
    (rename g (tSort S)) (rename_nf g (nfSort S)) U).
Proof.
  intros hd hv ht hS hs hargs. cbn [rename rename_nf] in *.
  rw rename_nf_masked_instance rename_nf_el_args.
  rw (rename_ind_telescope g hd) in hargs.
  eapply dn_normal_indV; [exact hd|exact hv| |exact hS|exact hs|exact hargs].
  pose proof (h := nren_typing hr ht). cbn in h. exact h.
Defined.

(** A constructor node: both its own telescope and the type its node builds
    travel, the first because it is closed and the second by
    [rename_cstr_node_type]. *)
Lemma ren_normal_construct {i k u args md id cd v params nI s nargs nT sT} :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  ind_var i md id = None ->
  typing Σ Γ (tConstruct i k u args) (tInd i v params) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (tInd i v params))
    (rename_nf g nI) s) ->
  certified_derivation Σ (nj_args Δ (map (rename g) args)
    (rename_telescope g (List.rev (cstr_telescope i md cd u))) (rename_nf g nargs)) ->
  certified_derivation Σ (nj_type Δ (rename g (cstr_node_type i md cd u args))
    (rename_nf g nT) sT) ->
  normal_form_eqb Σ nI nT = true ->
  normal_sort_eqb Σ s sT = true ->
  certified_derivation Σ (nj_normal_whnf Δ (rename g (tConstruct i k u args))
    (rename_nf g (nfConstruct i k (normal_instance u) nargs))
    (rename g (tInd i v params)) (rename_nf g nI) s).
Proof.
  intros hd heta hvar ht hI hargs hT hnf hss. cbn [rename rename_nf] in *.
  rw rename_nf_normal_instance.
  rw (rename_cstr_telescope g hd) in hargs.
  assert (hlen : #|args| = context_assumptions (cstr_telescope i md cd u)).
  { pose proof (hl := nj_args_length hargs).
    rw length_map context_assumptions_rev in hl. exact hl. }
  rw (rename_cstr_node_type g hd hlen) in hT.
  eapply dn_normal_construct;
    [exact hd|exact heta|exact hvar| |exact hI|exact hargs|exact hT| |exact hss].
  - pose proof (h := nren_typing hr ht). cbn in h. exact h.
  - unfold normal_case_guard in *. cbn [rename_case_data].
    rw (rename_nf_eqb (global_ext_constraints Σ) g nI nT (fst (snd hr))).
    exact hnf.
Defined.

Lemma ren_normal_constructV {i k u args md id cd vr v params nI s nargs nT sT} :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  ind_var i md id = Some vr ->
  typing Σ Γ (tConstruct i k u args) (tInd i v params) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (tInd i v params))
    (rename_nf g nI) s) ->
  certified_derivation Σ (nj_args Δ (map (rename g) args)
    (rename_telescope g (List.rev (cstr_telescope i md cd u))) (rename_nf g nargs)) ->
  certified_derivation Σ (nj_type Δ (rename g (cstr_node_type i md cd u args))
    (rename_nf g nT) sT) ->
  normal_type_el_eqb Σ s nI sT nT = true ->
  certified_derivation Σ (nj_normal_whnf Δ (rename g (tConstruct i k u args))
    (rename_nf g (nfConstruct i k (ctor_mask vr u)
      (nfCons (nfEl sT nT) (nf_skipn md.(ind_npars) nargs))))
    (rename g (tInd i v params)) (rename_nf g nI) s).
Proof.
  intros hd heta hvar ht hI hargs hT hnf. unfold ctor_mask. cbn [rename rename_nf] in *.
  rw rename_nf_masked_instance rename_nf_nf_skipn.
  rw (rename_cstr_telescope g hd) in hargs.
  assert (hlen : #|args| = context_assumptions (cstr_telescope i md cd u)).
  { pose proof (hl := nj_args_length hargs).
    rw length_map context_assumptions_rev in hl. exact hl. }
  rw (rename_cstr_node_type g hd hlen) in hT.
  eapply dn_normal_constructV;
    [exact hd|exact heta|exact hvar| |exact hI|exact hargs|exact hT|].
  - pose proof (h := nren_typing hr ht). cbn in h. exact h.
  - rw (rename_normal_type_el_eqb (global_ext_constraints Σ) g _ nI _ nT (fst (snd hr))).
    exact hnf.
Defined.

(** A neutral projection.  Its parameter telescope is the inductive's
    parameters, which are closed, and its conclusion type is the declared
    projection type under the parameters and the scrutinee, which
    [rename_proj_type] moves. *)
Lemma ren_neutral_proj {pr u params s c md id cd pd sr nI nparams nc nfield u' args src nTc nfield'} :
  declared_projection Σ pr md id cd pd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  #|params| = md.(ind_npars) ->
  certified_derivation Σ (nj_whne Δ (rename g (tProj pr u params s c))) ->
  certified_derivation Σ (nj_type Δ (rename g (tInd pr.(proj_ind) u params))
    (rename_nf g nI) sr) ->
  certified_derivation Σ (nj_args Δ (map (rename g) params)
    (rename_telescope g (List.rev (subst_instance u (md.(ind_params) : context))))
    (rename_nf g nparams)) ->
  convSpec0 typing Σ Γ  (tInd pr.(proj_ind) u' args) (tInd pr.(proj_ind) u params) (tSort sr) ->
  certified_derivation Σ (nj_neutral Δ (rename g c) (rename_nf g nc)
    (rename g (tInd pr.(proj_ind) u' args)) src) ->
  certified_derivation Σ (nj_type Δ
    (rename g (subst0 (c :: List.rev params) pd.(proj_type)@[u]))
    (rename_nf g nfield) s) ->
  eq_sort Σ  (subst_instance_sort u pd.(proj_sort)) s ->
  normal_sort_eqb Σ src sr = true ->
  certified_derivation Σ (nj_type Γ (tInd pr.(proj_ind) u' args) nTc src) ->
  certified_derivation Σ (nj_type Δ (rename g (tInd pr.(proj_ind) u' args)) (rename_nf g nTc) src) ->
  #|args| = md.(ind_npars) ->
  certified_derivation Σ (nj_type Δ
    (rename g (subst0 (c :: List.rev args) pd.(proj_type)@[u']))
    (rename_nf g nfield') s) ->
  typing Σ Γ (tProj pr u params s c) (subst0 (c :: List.rev args) pd.(proj_type)@[u']) ->
  certified_derivation Σ (nj_neutral Δ (rename g (tProj pr u params s c))
    (rename_nf g (nfProj pr (normal_instance u) nparams s nc))
    (rename g (subst0 (c :: List.rev args) pd.(proj_type)@[u'])) s).
Proof.
  intros hd hcu hlen hne hI hparams compatible hc hfield hcmp hss sourceCache hcache
    hargs hread typed.
  pose proof (typed' := nren_typing hr typed).
  rw (rename_proj_type g pr md id cd pd c params u hd hlen) in hfield.
  rw (rename_proj_type g pr md id cd pd c args u' hd hargs) in hread typed' |- *.
  cbn [rename rename_nf] in *. rw rename_nf_normal_instance.
  rw (rename_ind_params_telescope (u := u) (proj1 (proj1 hd))) in hparams.
  eapply dn_neutral_proj;
    [exact hd|exact hcu| |exact hne|exact hI|exact hparams| |exact hc
    |exact hfield|exact hcmp|exact hss|exact hcache| |exact hread|exact typed'].
  - rw length_map //.
  - exact (convSpec0_rename (nren_renaming hr)
      (wf_local_closed_context (typing_wf_local
        (deep_type_has_type Σ _ _ _ _ sourceCache))) compatible).
  - rw length_map //.
Defined.

(** A product, as a type and as a value.  Its codomain lives under the binder
    its domain introduces, so the codomain's derivation arrives renamed one
    level further in, which is what the form records too. *)
Lemma ren_type_prod {na sA sB A B S nA nB} :
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  certified_derivation Σ (nj_type Δ (rename g A) (rename_nf g nA) sA) ->
  certified_derivation Σ (nj_type (Δ ,, vass na sA (rename g A))
    (rename (shiftn 1 g) B) (rename_nf (shiftn 1 g) nB) sB) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (tProd na sA sB A B))
    (rename_nf g (nfProd na.(binder_relevance) sA sB nA nB)) S).
Proof.
  intros ht hs hA hB. cbn [rename rename_nf].
  eapply dn_type_prod; [|exact hs|exact hA|exact hB].
  pose proof (h := nren_typing hr ht). cbn in h. exact h.
Defined.

Lemma ren_normal_prod {na sA sB A B S U nA nB} :
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (tSort S))
    (rename_nf g (nfSort S)) U) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  certified_derivation Σ (nj_type Δ (rename g A) (rename_nf g nA) sA) ->
  certified_derivation Σ (nj_type (Δ ,, vass na sA (rename g A))
    (rename (shiftn 1 g) B) (rename_nf (shiftn 1 g) nB) sB) ->
  certified_derivation Σ (nj_normal_whnf Δ (rename g (tProd na sA sB A B))
    (rename_nf g (nfProd na.(binder_relevance) sA sB nA nB))
    (rename g (tSort S)) (rename_nf g (nfSort S)) U).
Proof.
  intros ht hS hs hA hB. cbn [rename rename_nf] in *.
  eapply dn_normal_prod; [|exact hS|exact hs|exact hA|exact hB].
  pose proof (h := nren_typing hr ht). cbn in h. exact h.
Defined.

(** A context, declaration by declaration.  The form's own shifts are read off
    its length, and a context form's length is the length of the context it
    normalizes, so the two agree after the renaming. *)
Lemma ren_context_assum {Ξ na s A nΞ nA} :
  certified_derivation Σ (nj_context Δ (rename_context g Ξ)
    (rename_nf_ctx g nΞ)) ->
  certified_derivation Σ (nj_type (Δ ,,, rename_context g Ξ)
    (rename (shiftn #|Ξ| g) A) (rename_nf (shiftn #|Ξ| g) nA) s) ->
  certified_derivation Σ (nj_context Δ (rename_context g (vass na s A :: Ξ))
    (rename_nf_ctx g (nfCons (nfAssum na.(binder_relevance) s nA) nΞ))).
Proof.
  intros hΞ hA.
  assert (elen : nf_len nΞ = #|Ξ|).
  { pose proof (h := nf_len_context hΞ).
    rw nf_len_rename_ctx rename_context_length in h. exact h. }
  rw rename_context_snoc0 rename_nf_ctx_cons /rename_nf_decl elen /=.
  eapply dn_context_assum; [exact hΞ|exact hA].
Defined.

Lemma ren_context_def {Ξ na s b A nΞ nA nb} :
  certified_derivation Σ (nj_context Δ (rename_context g Ξ)
    (rename_nf_ctx g nΞ)) ->
  certified_derivation Σ (nj_type (Δ ,,, rename_context g Ξ)
    (rename (shiftn #|Ξ| g) A) (rename_nf (shiftn #|Ξ| g) nA) s) ->
  certified_derivation Σ (nj_normal (Δ ,,, rename_context g Ξ)
    (rename (shiftn #|Ξ| g) b) (rename_nf (shiftn #|Ξ| g) nb)
    (rename (shiftn #|Ξ| g) A) (rename_nf (shiftn #|Ξ| g) nA) s) ->
  certified_derivation Σ (nj_context Δ
    (rename_context g (vdef na s b A :: Ξ))
    (rename_nf_ctx g (nfCons (nfDef na.(binder_relevance) s nA nb) nΞ))).
Proof.
  intros hΞ hA hb.
  assert (elen : nf_len nΞ = #|Ξ|).
  { pose proof (h := nf_len_context hΞ).
    rw nf_len_rename_ctx rename_context_length in h. exact h. }
  rw rename_context_snoc0 rename_nf_ctx_cons /rename_nf_decl elen /=.
  eapply dn_context_def; [exact hΞ|exact hA|exact hb].
Defined.

(** Renaming past a lift over a context of the same length is the lift of the
    renaming.  The block rule reads this. *)
Lemma rename_lift0_shiftn n f t :
  rename (shiftn n f) (lift0 n t) = lift0 n (rename f t).
Proof.
  rw !lift0_rename !rename_compose. apply rename_ext. intro i.
  rw /shiftn /rshiftk.
  destruct (Nat.ltb_spec (n + i) n); [lia|]. do 2 f_equal. lia.
Qed.

(** An argument walk, argument by argument.  A let consumes no argument and
    contributes its body to the substitution the tail is taken under. *)
(** Primitive values. *)
Lemma ren_normal_prim_int {i c nA s} :
  primitive_constant Σ primInt = Some c ->
  typing Σ Γ (tPrim (primInt; primIntModel i)) (prim_type (primInt; primIntModel i) c) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (prim_type (primInt; primIntModel i) c)) (rename_nf g nA) s) ->
  certified_derivation Σ (nj_normal_whnf Δ (rename g (tPrim (primInt; primIntModel i)))
    (rename_nf g (nfPrimInt i)) (rename g (prim_type (primInt; primIntModel i) c)) (rename_nf g nA) s).
Proof.
  intros hc ht hA. pose proof (h := nren_typing hr ht).
  rw rename_prim_type in h, hA |- *. cbn [map_prim mapu_prim rename rename_nf] in *.
  exact (dn_normal_prim_int _ _ _ _ _ _ hc h hA).
Defined.

Lemma ren_normal_prim_float {f c nA s} :
  primitive_constant Σ primFloat = Some c ->
  typing Σ Γ (tPrim (primFloat; primFloatModel f)) (prim_type (primFloat; primFloatModel f) c) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (prim_type (primFloat; primFloatModel f) c)) (rename_nf g nA) s) ->
  certified_derivation Σ (nj_normal_whnf Δ (rename g (tPrim (primFloat; primFloatModel f)))
    (rename_nf g (nfPrimFloat f)) (rename g (prim_type (primFloat; primFloatModel f) c)) (rename_nf g nA) s).
Proof.
  intros hc ht hA. pose proof (h := nren_typing hr ht).
  rw rename_prim_type in h, hA |- *. cbn [map_prim mapu_prim rename rename_nf] in *.
  exact (dn_normal_prim_float _ _ _ _ _ _ hc h hA).
Defined.

Lemma ren_normal_prim_string {st c nA s} :
  primitive_constant Σ primString = Some c ->
  typing Σ Γ (tPrim (primString; primStringModel st)) (prim_type (primString; primStringModel st) c) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (prim_type (primString; primStringModel st) c)) (rename_nf g nA) s) ->
  certified_derivation Σ (nj_normal_whnf Δ (rename g (tPrim (primString; primStringModel st)))
    (rename_nf g (nfPrimString st)) (rename g (prim_type (primString; primStringModel st) c)) (rename_nf g nA) s).
Proof.
  intros hc ht hA. pose proof (h := nren_typing hr ht).
  rw rename_prim_type in h, hA |- *. cbn [map_prim mapu_prim rename rename_nf] in *.
  exact (dn_normal_prim_string _ _ _ _ _ _ hc h hA).
Defined.

Lemma ren_normal_prim_array {a c nA s nTy nDef nVals} :
  primitive_constant Σ primArray = Some c ->
  typing Σ Γ (tPrim (primArray; primArrayModel a)) (prim_type (primArray; primArrayModel a) c) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (prim_type (primArray; primArrayModel a) c))
    (rename_nf g nA) s) ->
  certified_derivation Σ (nj_type Δ (rename g a.(array_type)) (rename_nf g nTy) (sType a.(array_universe))) ->
  certified_derivation Σ (nj_normal Δ (rename g a.(array_default)) (rename_nf g nDef)
    (rename g a.(array_type)) (rename_nf g nTy) (sType a.(array_universe))) ->
  certified_derivation Σ (nj_prims Δ (rename g a.(array_type)) (rename_nf g nTy)
    (sType a.(array_universe)) (map (rename g) a.(array_value)) (rename_nf g nVals)) ->
  certified_derivation Σ (nj_normal_whnf Δ (rename g (tPrim (primArray; primArrayModel a)))
    (rename_nf g (nfPrimArray (nfUniverse a.(array_universe)) nTy nDef nVals))
    (rename g (prim_type (primArray; primArrayModel a) c)) (rename_nf g nA) s).
Proof.
  intros hc ht hA hTy hDef hVals. pose proof (h := nren_typing hr ht).
  rw rename_prim_type in h, hA |- *. cbn [map_prim mapu_prim rename rename_nf] in *.
  exact (dn_normal_prim_array _ _ _ _ _ _ _ _ _ hc h hA hTy hDef hVals).
Defined.

Lemma ren_prims_cons {A nA s v vs nv nvs} :
  certified_derivation Σ (nj_normal Δ (rename g v) (rename_nf g nv) (rename g A) (rename_nf g nA) s) ->
  certified_derivation Σ (nj_prims Δ (rename g A) (rename_nf g nA) s (map (rename g) vs) (rename_nf g nvs)) ->
  certified_derivation Σ (nj_prims Δ (rename g A) (rename_nf g nA) s (map (rename g) (v :: vs))
    (rename_nf g (nfCons nv nvs))).
Proof. intros hv hvs. cbn [map rename_nf]. eapply dn_prims_cons; [exact hv|exact hvs]. Defined.

Lemma ren_args_ass {na s A a args Ξ nA na' nargs} :
  certified_derivation Σ (nj_type Δ (rename g A) (rename_nf g nA) s) ->
  certified_derivation Σ (nj_normal Δ (rename g a) (rename_nf g na')
    (rename g A) (rename_nf g nA) s) ->
  certified_derivation Σ (nj_args Δ (map (rename g) args)
    (rename_telescope g (subst_telescope [a] 0 Ξ)) (rename_nf g nargs)) ->
  certified_derivation Σ (nj_args Δ (map (rename g) (a :: args))
    (rename_telescope g (vass na s A :: Ξ)) (rename_nf g (nfCons na' nargs))).
Proof.
  intros hA ha hargs.
  rw (rename_subst_telescope g [a] Ξ) in hargs. cbn in hargs.
  rw rename_telescope_cons /rename_decl /=.
  eapply dn_args_ass; [exact hA|exact ha|exact hargs].
Defined.

Lemma ren_args_def {na s b A args Ξ nargs} :
  certified_derivation Σ (nj_args Δ (map (rename g) args)
    (rename_telescope g (subst_telescope [b] 0 Ξ)) (rename_nf g nargs)) ->
  certified_derivation Σ (nj_args Δ (map (rename g) args)
    (rename_telescope g (vdef na s b A :: Ξ)) (rename_nf g nargs)).
Proof.
  intro hargs.
  rw (rename_subst_telescope g [b] Ξ) in hargs. cbn in hargs.
  rw rename_telescope_cons /rename_decl /=.
  eapply dn_args_def. exact hargs.
Defined.

(** A block of definitions.  Each body lives under the block's own context, so
    its type is the definition's type lifted over it, and the renaming of that
    lift is the lift of the renaming. *)
Lemma ren_mfix_cons {Ξ d ds nty nty_lift nb nds} :
  certified_derivation Σ (nj_type Δ (rename g d.(dtype)) (rename_nf g nty)
    d.(dsort)) ->
  certified_derivation Σ (nj_normal (Δ ,,, rename_context g Ξ)
    (rename (shiftn #|Ξ| g) d.(dbody)) (rename_nf (shiftn #|Ξ| g) nb)
    (rename (shiftn #|Ξ| g) (lift0 #|Ξ| d.(dtype)))
    (rename_nf (shiftn #|Ξ| g) nty_lift) d.(dsort)) ->
  certified_derivation Σ (nj_mfix Δ (rename_context g Ξ)
    (map (map_def (rename g) (rename (shiftn #|Ξ| g))) ds)
    (rename_nf_mfix #|Ξ| g nds)) ->
  certified_derivation Σ (nj_mfix Δ (rename_context g Ξ)
    (map (map_def (rename g) (rename (shiftn #|Ξ| g))) (d :: ds))
    (rename_nf_mfix #|Ξ| g
      (nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg) d.(dsort) nty nb)
        nds))).
Proof.
  intros hty hb hds.
  rw rename_nf_mfix_cons /rename_nf_def /=.
  rw rename_lift0_shiftn in hb.
  eapply (dn_mfix_cons _ _ _ (map_def (rename g) (rename (shiftn #|Ξ| g)) d));
    [exact hty| |exact hds].
  cbn [map_def dtype dbody dsort dname rarg].
  rw rename_context_length. exact hb.
Defined.

(** A neutral variable at its declared type.  The declaration the renaming
    sends it to carries the renamed type and the SAME recorded sort, which is
    the component [nren] has for exactly this rule. *)
Lemma ren_neutral_rel {i decl s} :
  nth_error Γ i = Some decl ->
  certified_derivation Σ (nj_whne Δ (rename g (tRel i))) ->
  typing Σ Γ (lift0 (S i) decl.(decl_type)) (tSort s) ->
  normal_sort_eqb Σ s decl.(decl_sort) = true ->
  certified_derivation Σ (nj_neutral Δ (rename g (tRel i))
    (rename_nf g (nfRel i)) (rename g (lift0 (S i) decl.(decl_type))) s).
Proof.
  intros hn hne ht hs.
  pose proof (hty := nren_typing hr ht). cbn in hty.
  pose proof hr as [[wD u] [hi [hb hsort]]].
  destruct (u i decl eq_refl hn) as [decl' [hn' [_ [hdty _]]]].
  assert (esort : decl.(decl_sort) = decl'.(decl_sort)).
  { pose proof (h := hsort i). rw hn hn' in h. now injection h. }
  assert (elift : rename g (lift0 (S i) decl.(decl_type))
                = lift0 (S (g i)) decl'.(decl_type)).
  { rw !lift0_rename -hdty rename_compose. apply rename_ext.
    intro x. reflexivity. }
  cbn [rename rename_nf] in *. rw elift in hty |- *.
  eapply dn_neutral_rel; [exact hn'|exact hne|exact hty|].
  rw -esort. exact hs.
Defined.

(** A neutral constant.  Its declared type is closed, so the renaming is the
    identity on it. *)
Lemma ren_neutral_const {c u decl s} :
  declared_constant Σ c decl ->
  typing Σ Γ (tConst c u) decl.(cst_type)@[u] ->
  certified_derivation Σ (nj_whne Δ (rename g (tConst c u))) ->
  typing Σ Γ decl.(cst_type)@[u] (tSort s) ->
  certified_derivation Σ (nj_neutral Δ (rename g (tConst c u))
    (rename_nf g (nfConst c (normal_instance u)))
    (rename g decl.(cst_type)@[u]) s).
Proof.
  intros hd ht hne hs.
  assert (ety : rename g (subst_instance u decl.(cst_type))
              = subst_instance u decl.(cst_type)).
  { apply rename_closed. rw closedn_subst_instance.
    exact (declared_constant_closed_type hd). }
  cbn [rename rename_nf] in *. rw rename_nf_normal_instance ety.
  eapply dn_neutral_const; [exact hd| |exact hne|].
  - pose proof (h := nren_typing hr ht). cbn in h. rw ety in h. exact h.
  - pose proof (h := nren_typing hr hs). cbn in h. rw ety in h. exact h.
Defined.

(** The two rules an irrelevant match has.  Both read the record's two type
    derivations and the comparison of their forms, and both travel by
    [rename_case_data]: the record goes across, the two sides go with it, and
    the comparison is invariant because the renaming is injective. *)
Lemma ren_whne_case_irrel {ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs) {nl nr nparams} :
  certified_derivation Σ (nj_type (ic_context (rename_case_data hr d))
    (rename (shiftn #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                        d.(ic_branch) d.(ic_cdecl)).1| g) (ic_left d))
    (rename_nf (shiftn #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                           d.(ic_branch) d.(ic_cdecl)).1| g) nl)
    d.(ic_sort)) ->
  certified_derivation Σ (nj_type (ic_context (rename_case_data hr d))
    (rename (shiftn #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                        d.(ic_branch) d.(ic_cdecl)).1| g) (ic_right d))
    (rename_nf (shiftn #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                           d.(ic_branch) d.(ic_cdecl)).1| g) nr)
    d.(ic_sort)) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = false ->
  certified_derivation Σ (nj_args Δ (map (rename g) (p.(pparams) ++ p.(pindices)))
    (rename_telescope g (List.rev
      (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))))
    (rename_nf g nparams)) ->
  certified_derivation Σ (nj_whne Δ (rename g (tCase ci p c brs))).
Proof.
  intros hl hrr he hargs. cbn [rename].
  pose proof (hd := d.(ic_declared)).
  eapply (dn_whne_case_irrel Σ Δ ci _ _ _ (rename_case_data hr d)).
  - rw rename_case_data_left rename_case_data_sort. exact hl.
  - rw rename_case_data_right rename_case_data_sort. exact hrr.
  - unfold normal_case_guard in *. cbn [rename_case_data].
    rw (rename_nf_eqb (global_ext_constraints Σ) _ nl nr
          (shiftn_injective _ _ (fst (snd hr)))).
    exact he.
  - cbn [rename_case_data ic_mdecl ic_idecl].
    rw map_app (rename_ind_telescope g hd) in hargs. exact hargs.
Defined.

Lemma ren_iota_irrel {ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs) {nl nr nparams} :
  certified_derivation Σ (nj_type (ic_context (rename_case_data hr d))
    (rename (shiftn #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                        d.(ic_branch) d.(ic_cdecl)).1| g) (ic_left d))
    (rename_nf (shiftn #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                           d.(ic_branch) d.(ic_cdecl)).1| g) nl)
    d.(ic_sort)) ->
  certified_derivation Σ (nj_type (ic_context (rename_case_data hr d))
    (rename (shiftn #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                        d.(ic_branch) d.(ic_cdecl)).1| g) (ic_right d))
    (rename_nf (shiftn #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                           d.(ic_branch) d.(ic_cdecl)).1| g) nr)
    d.(ic_sort)) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = true ->
  certified_derivation Σ (nj_args Δ (map (rename g) (p.(pparams) ++ p.(pindices)))
    (rename_telescope g (List.rev
      (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))))
    (rename_nf g nparams)) ->
  certified_derivation Σ (nj_step Δ (rename g (tCase ci p c brs))
    (rename g (ic_reduct d))).
Proof.
  intros hl hrr he hargs.
  pose proof (hd := d.(ic_declared)).
  rw (@rename_case_data_reduct cf gc gcc Σ wfΣ Γ Δ g hr ci p c brs d).
  cbn [rename].
  eapply (dn_iota_irrel Σ Δ ci _ _ _ (rename_case_data hr d)).
  - rw rename_case_data_left rename_case_data_sort. exact hl.
  - rw rename_case_data_right rename_case_data_sort. exact hrr.
  - unfold normal_case_guard in *. cbn [rename_case_data].
    rw (rename_nf_eqb (global_ext_constraints Σ) _ nl nr
          (shiftn_injective _ _ (fst (snd hr)))).
    exact he.
  - cbn [rename_case_data ic_mdecl ic_idecl].
    rw map_app (rename_ind_telescope g hd) in hargs. exact hargs.
Defined.

(** Unfolding a fixpoint, and stepping inside its structural argument.  The
    spine is renamed argument by argument, so the lookup at the structural
    position and the constructor test on it are the same after the renaming. *)
Lemma ren_fix {mfix idx args narg fn a Targ T} :
  typing Σ Γ (mkApps (tFix mfix idx) args) T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some a ->
  typing Σ Γ a.(aa_arg) Targ ->
  is_relevant typing Σ Γ Targ ->
  certified_derivation Σ (nj_step Δ (rename g (mkApps (tFix mfix idx) args))
    (rename g (mkApps fn args))).
Proof.
  intros ht he hc hn ha hrel. rw !rename_mkApps. cbn [rename].
  eapply dn_fix.
  - pose proof (h := nren_typing hr ht). rw rename_mkApps in h. cbn in h. exact h.
  - eapply rename_unfold_fix. exact he.
  - rw map_aa_arg_rename. rw -is_constructor_rename. exact hc.
  - rw nth_error_map hn //.
  - exact (nren_typing hr ha).
  - exact (is_relevant_nren hr hrel).
Defined.

Lemma ren_fix_arg {mfix idx pre a suffix a' narg fn Targ} :
  unfold_fix mfix idx = Some (narg, fn) ->
  #|pre| = narg ->
  typing Σ Γ a.(aa_arg) Targ ->
  is_relevant typing Σ Γ Targ ->
  certified_derivation Σ (nj_step Δ (rename g a.(aa_arg)) (rename g a')) ->
  certified_derivation Σ (nj_step Δ
    (rename g (mkApps (tFix mfix idx) (pre ++ a :: suffix)))
    (rename g (mkApps (tFix mfix idx)
      (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
        a.(aa_dom) a.(aa_cod) a' :: suffix)))).
Proof.
  intros he hl ha hrel hstep. rw !rename_mkApps !map_app. cbn [rename map].
  eapply (dn_fix_arg _ _ _ _ _ (map_annot_shift rename shiftn g a) _
            (rename g a')).
  - eapply rename_unfold_fix. exact he.
  - rw length_map. exact hl.
  - exact (nren_typing hr ha).
  - exact (is_relevant_nren hr hrel).
  - exact hstep.
Defined.

(** A neutral type: the type is read through its own neutral judgement, and
    nothing in the two sort comparisons is touched by a renaming. *)
Lemma ren_type_neutral {A nA s A' nA' S} :
  typing Σ Γ A (tSort s) ->
  certified_derivation Σ (nj_whne Δ (rename g A)) ->
  certified_derivation Σ (nj_neutral Δ (rename g A) (rename_nf g nA)
    (rename g A') S) ->
  certified_derivation Σ (nj_type Δ (rename g A') (rename_nf g nA') S) ->
  normal_type_el_eqb Σ (Sort.super s) (nfSort s) S nA' = true ->
  certified_derivation Σ (nj_type_whnf Δ (rename g A) (rename_nf g nA) s).
Proof.
  intros ht hne hn hA' hs.
  eapply dn_type_neutral; [|exact hne|exact hn|exact hA'|].
  - pose proof (h := nren_typing hr ht). cbn in h. exact h.
  - change (nfSort s) with (rename_nf g (nfSort s)).
    rw (rename_normal_type_el_eqb (global_ext_constraints Σ) g _ (nfSort s) _ nA' (fst (snd hr))).
    exact hs.
Defined.

(** Two shifts in a row are one shift by the sum, which is what the eta
    expansion's codomain needs: it is lifted at depth one and lives one binder
    further in than the domain. *)
Lemma rename_lift11 f t :
  rename (shiftn 1 (shiftn 1 f)) (lift 1 1 t) = lift 1 1 (rename (shiftn 1 f) t).
Proof.
  rw -(rename_shiftnk f 1 1 t). apply rename_ext. intro i. rw /shiftn /=.
  destruct (Nat.ltb_spec i 1) as [h1|h1].
  - replace i with 0 by lia. reflexivity.
  - destruct (Nat.ltb_spec i 2) as [h2|h2].
    + replace i with 1 by lia. cbn. reflexivity.
    + destruct (Nat.ltb_spec (i - 1) 1) as [h3|h3]; [lia|].
      replace (i - 1 - 1) with (i - 2) by lia. lia.
Qed.

Lemma shiftn1_0 f : shiftn 1 f 0 = 0.
Proof. rw /shiftn //. Qed.

(** Eta for a function.  The expansion applies the lifted term to the variable
    the binder introduces, so renaming it past the binder is the renaming of
    what is lifted: [rename_lift0_shiftn] for the domain and the function,
    [rename_shiftnk] for the codomain, which lives one level further in. *)
Lemma ren_normal_fun {na sA sB f A B S nA nB nf} :
  typing Σ Γ f (tProd na sA sB A B) ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  certified_derivation Σ (nj_type Δ (rename g A) (rename_nf g nA) sA) ->
  certified_derivation Σ (nj_type (Δ ,, vass na sA (rename g A))
    (rename (shiftn 1 g) B) (rename_nf (shiftn 1 g) nB) sB) ->
  certified_derivation Σ (nj_normal (Δ ,, vass na sA (rename g A))
    (rename (shiftn 1 g) (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f)
                            (tRel 0)))
    (rename_nf (shiftn 1 g) nf)
    (rename (shiftn 1 g) B) (rename_nf (shiftn 1 g) nB) sB) ->
  certified_derivation Σ (nj_normal_whnf Δ (rename g f)
    (rename_nf g (nfLambda na.(binder_relevance) sA sB nA nB nf))
    (rename g (tProd na sA sB A B))
    (rename_nf g (nfProd na.(binder_relevance) sA sB nA nB)) S).
Proof.
  intros hf hP hs hA hB hbody.
  cbn [rename rename_nf] in hbody |- *.
  rw (rename_lift0_shiftn 1 g A) (rename_lift0_shiftn 1 g f) in hbody.
  rw (rename_lift11 g B) (shiftn1_0 g) in hbody.
  eapply dn_normal_fun; [| |exact hs|exact hA|exact hB|].
  - pose proof (h := nren_typing hr hf). cbn in h. exact h.
  - pose proof (h := nren_typing hr hP). cbn in h. exact h.
  - cbn [shiftn] in hbody. exact hbody.
Defined.

(** The projections of a record value, renamed.  Each is a projection node
    carrying the parameters and the declared field's sort, and only the
    parameters and the scrutinee move. *)
Lemma rename_record_projections f ind md id u params x :
  map (rename f) (record_projections ind md id u params x)
  = record_projections ind md id u (map (rename f) params) (rename f x).
Proof.
  rw /record_projections map_mapi. apply mapi_ext => i pd. reflexivity.
Qed.

(** Eta for a record: the expansion is the constructor applied to the
    parameters and the projections, and [rename_record_eta] moves it. *)
Lemma ren_normal_record {t ind md id cd u params nI s nargs} :
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  typing Σ Γ t (tInd ind u params) ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (tInd ind u params))
    (rename_nf g nI) s) ->
  certified_derivation Σ (nj_args Δ
    (map (rename g) (params ++ record_projections ind md id u params t))
    (rename_telescope g (List.rev (cstr_telescope ind md cd u)))
    (rename_nf g nargs)) ->
  certified_derivation Σ (nj_normal_whnf Δ (rename g t)
    (rename_nf g (nfConstruct ind 0 (normal_instance u) nargs))
    (rename g (tInd ind u params)) (rename_nf g nI) s).
Proof.
  intros hd heta ht hI hargs.
  cbn [rename rename_nf] in *. rw rename_nf_normal_instance.
  rw (rename_cstr_telescope g hd) in hargs.
  rw map_app (rename_record_projections g ind md id u params t) in hargs.
  eapply dn_normal_record; [exact hd|exact heta| |exact hI|exact hargs].
  pose proof (h := nren_typing hr ht). cbn in h. exact h.
Defined.

(** A neutral type read at a reduced one. *)
Lemma ren_neutral_red {t A A' s n} :
  certified_derivation Σ (nj_neutral Δ (rename g t) (rename_nf g n)
    (rename g A) s) ->
  certified_derivation Σ (nj_red_type Δ (rename g A) (rename g A') s) ->
  typing Σ Γ A' (tSort s) ->
  certified_derivation Σ (nj_neutral Δ (rename g t) (rename_nf g n)
    (rename g A') s).
Proof.
  intros hn hwhred ht. eapply dn_neutral_red; [exact hn|exact hwhred|].
  pose proof (h := nren_typing hr ht). cbn in h. exact h.
Defined.

(** Iota at a relevant inductive.  The reduct is the branch's body under the
    constructor's arguments past the parameters, which [rename_iota_red]
    moves, given the length the rule carries and the branch's closedness. *)
Lemma ren_iota {ci k u args p brs br md id indices T} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tConstruct ci.(ci_ind) k u args)
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  certified_derivation Σ (nj_step Δ
    (rename g (tCase ci p (tConstruct ci.(ci_ind) k u args) brs))
    (rename g (iota_red ci.(ci_npar) p args br))).
Proof.
  intros hd hrel hc ht hnth hlen.
  assert (hskip : #|skipn ci.(ci_npar) args| = context_assumptions br.(bcontext)).
  { rw length_skipn. lia. }
  rw (rename_iota_red g p ci.(ci_npar) args br hskip
        (case_branch_closed ht hnth)).
  cbn [rename].
  eapply dn_iota; [exact hd|exact hrel| | | |].
  - pose proof (h := nren_typing hr hc). cbn in h. rw map_app in h. exact h.
  - pose proof (h := nren_typing hr ht). cbn in h. exact h.
  - rw nth_error_map hnth //.
  - rw !length_map. exact hlen.
Defined.

(** The constructor telescope travels by [ctx_inst_nren]. Renaming preserves
    the universe instances compared by the projection rule. *)
Lemma ren_proj {pr u pars s u' args arg T md id cd pd} :
  typing Σ Γ (tProj pr u pars s (tConstruct pr.(proj_ind) 0 u' args)) T ->
  typing Σ Γ arg T ->
  nth_error args (pr.(proj_npars) + pr.(proj_arg)) = Some arg ->
  declared_projection Σ pr md id cd pd ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope pr.(proj_ind) md cd u)) ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  certified_derivation Σ (nj_step Δ
    (rename g (tProj pr u pars s (tConstruct pr.(proj_ind) 0 u' args)))
    (rename g arg)).
Proof.
  intros ht harg hnth hd hci eu.
  cbn [rename].
  eapply dn_proj.
  - pose proof (h := nren_typing hr ht). cbn in h. exact h.
  - exact (nren_typing hr harg).
  - rw nth_error_map hnth //.
  - exact hd.
  - rw -(rename_cstr_telescope g (proj1 hd)).
    exact (ctx_inst_nren hr hci).
  - exact eu.
Defined.

(** A binder's judgement travels by the typing inside it; a renaming fixes
    every sort, which is the side condition [lift_typing_map] asks for. *)
Lemma nren_lt_vass {na : aname} {A : term} {s : sort} :
  lift_typing typing Σ Γ (j_vass_s na A s) ->
  lift_typing typing Σ Δ (j_vass_s na (rename g A) s).
Proof.
  intro hj.
  refine (lift_typing_map (P := typing Σ Δ) (rename g) (j_vass_s na A s) _ _).
  - eapply lift_typing_impl; [exact hj|]. intros t T HT. now eapply nren_typing.
  - intro u. reflexivity.
Qed.

(** One step of an application spine.  The step's own annotation carries the
    product the head is read at, whose codomain lives under the binder its
    domain introduces, and the spine continues at the codomain of the product
    the incoming type reduces to, instantiated by the argument, which
    [rename_subst10] moves. *)
Lemma ren_spine_cons {h a args nA nB narg nargs T' T nT sT na' sA' sB' A' B' nA' narg'} :
  typing Σ Γ h T ->
  typing Σ Γ h (tProd a.(aa_name) a.(aa_sdom) a.(aa_scod)
                    a.(aa_dom) a.(aa_cod)) ->
  certified_derivation Σ (nj_type Δ (rename g a.(aa_dom))
    (rename_nf g nA) a.(aa_sdom)) ->
  certified_derivation Σ (nj_type
    (Δ ,, vass a.(aa_name) a.(aa_sdom) (rename g a.(aa_dom)))
    (rename (shiftn 1 g) a.(aa_cod)) (rename_nf (shiftn 1 g) nB) a.(aa_scod)) ->
  certified_derivation Σ (nj_normal Δ (rename g a.(aa_arg))
    (rename_nf g narg) (rename g a.(aa_dom)) (rename_nf g nA) a.(aa_sdom)) ->
  certified_derivation Σ (nj_red_type Δ (rename g T)
    (rename g (tProd na' sA' sB' A' B')) sT) ->
  certified_derivation Σ (nj_type Δ (rename g A') (rename_nf g nA') sA') ->
  certified_derivation Σ (nj_normal Δ (rename g a.(aa_arg))
    (rename_nf g narg') (rename g A') (rename_nf g nA') sA') ->
  typing Σ Γ (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)
    h a.(aa_arg)) (B'{0 := a.(aa_arg)}) ->
  certified_derivation Σ (nj_spine Δ
    (rename g (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)
                 h a.(aa_arg)))
    (rename g (B'{0 := a.(aa_arg)}))
    (map (map_annot_shift rename shiftn g) args) (rename_nf g nargs)
    (rename g T')) ->
  relevance_of_sort sT =
    relevance_of_sort (Sort.sort_of_product a.(aa_sdom) a.(aa_scod)) ->
  certified_derivation Σ (nj_type Δ (rename g T) (rename_nf g nT) sT) ->
  certified_derivation Σ (nj_spine Δ (rename g h) (rename g T)
    (map (map_annot_shift rename shiftn g) (a :: args))
    (rename_nf g (nfCons (nfArg a.(aa_name).(binder_relevance)
      a.(aa_sdom) a.(aa_scod) nA nB narg) nargs))
    (rename g T')).
Proof.
  intros ht hP hdom hcod harg hwhred hA' harg' happ hsp hs hcache.
  pose proof (happR := nren_typing hr happ).
  cbn [rename rename_nf map] in hsp |- *. cbn [rename] in hwhred. cbn [rename] in happR.
  rw rename_subst10 in hsp happR.
  eapply (dn_spine_cons _ _ _ (map_annot_shift rename shiftn g a));
    [| |exact hdom|exact hcod|exact harg|exact hwhred|exact hA'|exact harg'|exact happR
    |exact hsp|exact hs|exact hcache].
  - exact (nren_typing hr ht).
  - pose proof (hh := nren_typing hr hP). cbn in hh. exact hh.
Defined.

(** Renaming preserves the head type's product certificate and its conversion
    to the stored product. The conclusion type is the product's codomain
    under the argument. *)
Lemma ren_neutral_app {na sA sB A B f a S nf nA nB narg na' sA' sB' A' B' nTf narg' nA'} :
  certified_derivation Σ (nj_whne Δ (rename g (tApp na sA sB A B f a))) ->
  isFixApp f = false ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  convSpec0 typing Σ Γ  (tProd na' sA' sB' A' B') (tProd na sA sB A B)
    (tSort (Sort.sort_of_product sA sB)) ->
  certified_derivation Σ (nj_neutral Δ (rename g f) (rename_nf g nf)
    (rename g (tProd na' sA' sB' A' B')) S) ->
  certified_derivation Σ (nj_type Δ (rename g A) (rename_nf g nA) sA) ->
  certified_derivation Σ (nj_type (Δ ,, vass na sA (rename g A))
    (rename (shiftn 1 g) B) (rename_nf (shiftn 1 g) nB) sB) ->
  certified_derivation Σ (nj_normal Δ (rename g a) (rename_nf g narg)
    (rename g A) (rename_nf g nA) sA) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  certified_derivation Σ (nj_type Δ (rename g (tProd na' sA' sB' A' B')) (rename_nf g nTf) S) ->
  certified_derivation Σ (nj_normal Δ (rename g a) (rename_nf g narg')
    (rename g A') (rename_nf g nA') sA') ->
  typing Σ Γ (tApp na sA sB A B f a) (B'{0 := a}) ->
  typing Σ Γ (B'{0 := a}) (tSort sB') ->
  certified_derivation Σ (nj_neutral Δ (rename g (tApp na sA sB A B f a))
    (rename_nf g (nfApp na.(binder_relevance) sA sB nf nA nB narg))
    (rename g (B'{0 := a})) sB').
Proof.
  intros hne hfix hj compatible hhead hA hB harg hs hcache harg' ht hT.
  pose proof (nren_typing hr ht) as ht'. pose proof (nren_typing hr hT) as hT'.
  cbn [rename rename_nf] in *. rw rename_subst10. rw rename_subst10 in ht' hT'.
  eapply dn_neutral_app;
    [exact hne| |exact (nren_lt_vass hj)| |exact hhead|exact hA|exact hB
    |exact harg|exact hs|exact hcache|exact harg'|exact ht'|exact hT'].
  - rw isFixApp_rename. exact hfix.
  - exact (convSpec0_rename (nren_renaming hr)
      (wf_local_closed_context (lift_typing_wf_local hj)) compatible).
Defined.

(** A neutral variable: the renaming keeps an assumption an assumption, which
    is the component [nren] has for this rule. *)
Lemma ren_whne_rel {i} :
  option_map decl_body (nth_error Γ i) = Some None ->
  certified_derivation Σ (nj_whne Δ (rename g (tRel i))).
Proof.
  intro e. cbn [rename]. destruct hr as [_ [_ [hb _]]].
  apply dn_whne_rel. apply hb. exact e.
Defined.

(** A neutral application: whether the head is a fixpoint application is a
    test on the head alone, which a renaming does not change. *)
Lemma ren_whne_app {na sA sB A B f a} :
  certified_derivation Σ (nj_whne Δ (rename g f)) ->
  isFixApp f = false ->
  quot_eliminator_headb Σ f = false ->
  certified_derivation Σ (nj_whne Δ (rename g (tApp na sA sB A B f a))).
Proof.
  intros hne he hq. cbn [rename].
  apply dn_whne_app; [exact hne|rw isFixApp_rename; exact he|].
  rw quot_eliminator_headb_rename. exact hq.
Defined.

(** The quotient reductions: the stuck node is renamed with the spine, and the
    node of the reduct is read off the closed declared type. *)
Lemma ren_quot_lift {lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B Tq T} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  typing Σ Γ n6.(aa_arg) Tq -> is_relevant typing Σ Γ Tq ->
  Sort.is_propositional mk3.(aa_scod) = false ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
  typing Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) T ->
  typing Σ Γ (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)) T ->
  certified_derivation Σ (nj_step Δ
    (rename g (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]))
    (rename g (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)))).
Proof.
  intros hd hk dmk hmk hspine hq hrel hm3 hdom ht hu.
  rw rename_mkApps. cbn [rename map].
  eapply dn_quot_lift with (mk1 := map_annot_shift rename shiftn g mk1)
    (mk2 := map_annot_shift rename shiftn g mk2)
    (mk3 := map_annot_shift rename shiftn g mk3);
    [exact hd|exact hk|exact dmk|exact hmk| | | | | | |].
  - cbn [map_annot_shift aa_arg]. rw hspine rename_mkApps. reflexivity.
  - exact (nren_typing hr hq).
  - exact (is_relevant_nren hr hrel).
  - exact hm3.
  - exact (quot_function_domain_rename g (declared_constant_closed_type hd) hdom).
  - pose proof (h := nren_typing hr ht). rw rename_mkApps in h. cbn in h. exact h.
  - pose proof (h := nren_typing hr hu). cbn in h. exact h.
Defined.

Lemma ren_quot_lift_arg {lift u decl n1 n2 n3 n4 n5 n6 q' Tq} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  typing Σ Γ n6.(aa_arg) Tq -> is_relevant typing Σ Γ Tq ->
  certified_derivation Σ (nj_step Δ (rename g n6.(aa_arg)) (rename g q')) ->
  certified_derivation Σ (nj_step Δ
    (rename g (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]))
    (rename g (mkApps (tConst lift u) [n1; n2; n3; n4; n5;
       mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod) q']))).
Proof.
  intros hd hk hq hrel hstep. rw !rename_mkApps. cbn [rename map].
  eapply dn_quot_lift_arg with (n6 := map_annot_shift rename shiftn g n6)
    (q' := rename g q'); [exact hd|exact hk| | |exact hstep].
  - exact (nren_typing hr hq).
  - exact (is_relevant_nren hr hrel).
Defined.

Lemma ren_quot_ind {ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B Tq T} :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  principal_annotsb decl'.(cst_type)@[u'] [mk1; mk2; mk3] = true ->
  typing Σ Γ n5.(aa_arg) Tq -> is_relevant typing Σ Γ Tq ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
  typing Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) T ->
  typing Σ Γ (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)) T ->
  certified_derivation Σ (nj_step Δ
    (rename g (mkApps (tConst ind u) [n1; n2; n3; n4; n5]))
    (rename g (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)))).
Proof.
  intros hd hk dmk hmk hspine hprin hq hrel hdom ht hu.
  rw rename_mkApps. cbn [rename map].
  eapply dn_quot_ind with (mk1 := map_annot_shift rename shiftn g mk1)
    (mk2 := map_annot_shift rename shiftn g mk2)
    (mk3 := map_annot_shift rename shiftn g mk3);
    [exact hd|exact hk|exact dmk|exact hmk| | | | | | |].
  - cbn [map_annot_shift aa_arg]. rw hspine rename_mkApps. reflexivity.
  - change [map_annot_shift rename shiftn g mk1; map_annot_shift rename shiftn g mk2;
            map_annot_shift rename shiftn g mk3]
      with (map (map_annot_shift rename shiftn g) [mk1; mk2; mk3]).
    rw principal_annotsb_rename_closed; [exact (fst (snd hr))| |exact hprin].
    rw closedn_subst_instance. exact (declared_constant_closed_type dmk).
  - exact (nren_typing hr hq).
  - exact (is_relevant_nren hr hrel).
  - exact (quot_function_domain_rename g (declared_constant_closed_type hd) hdom).
  - pose proof (h := nren_typing hr ht). rw rename_mkApps in h. cbn in h. exact h.
  - pose proof (h := nren_typing hr hu). cbn in h. exact h.
Defined.

Lemma ren_quot_ind_arg {ind u decl n1 n2 n3 n4 n5 q' Tq} :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  typing Σ Γ n5.(aa_arg) Tq -> is_relevant typing Σ Γ Tq ->
  certified_derivation Σ (nj_step Δ (rename g n5.(aa_arg)) (rename g q')) ->
  certified_derivation Σ (nj_step Δ
    (rename g (mkApps (tConst ind u) [n1; n2; n3; n4; n5]))
    (rename g (mkApps (tConst ind u) [n1; n2; n3; n4;
       mk_app_annot n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod) q']))).
Proof.
  intros hd hk hq hrel hstep. rw !rename_mkApps. cbn [rename map].
  eapply dn_quot_ind_arg with (n5 := map_annot_shift rename shiftn g n5)
    (q' := rename g q'); [exact hd|exact hk| | |exact hstep].
  - exact (nren_typing hr hq).
  - exact (is_relevant_nren hr hrel).
Defined.

(** The quotient neutrals: a stuck or an irrelevant matched node. *)
Lemma ren_whne_quot_lift_stuck {lift u decl n1 n2 n3 n4 n5 n6} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  certified_derivation Σ (nj_whne Δ (rename g n6.(aa_arg))) ->
  quot_mk_spineb Σ n6.(aa_arg) = false ->
  certified_derivation Σ
    (nj_whne Δ (rename g (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]))).
Proof.
  intros hd hk hne hb. rw rename_mkApps. cbn [rename map].
  eapply dn_whne_quot_lift_stuck; [exact hd|exact hk|exact hne|].
  cbn [map_annot_shift aa_arg]. rw quot_mk_spineb_rename. exact hb.
Defined.

Lemma ren_whne_quot_lift_irrel {lift u decl n1 n2 n3 n4 n5 n6 Tq} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  typing Σ Γ n6.(aa_arg) Tq -> is_irrelevant typing Σ Γ Tq ->
  certified_derivation Σ
    (nj_whne Δ (rename g (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]))).
Proof.
  intros hd hk ht hirr. rw rename_mkApps. cbn [rename map].
  eapply dn_whne_quot_lift_irrel; [exact hd|exact hk| |].
  - exact (nren_typing hr ht).
  - exact (is_irrelevant_nren hr hirr).
Defined.

Lemma ren_whne_quot_ind_stuck {ind u decl n1 n2 n3 n4 n5} :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  certified_derivation Σ (nj_whne Δ (rename g n5.(aa_arg))) ->
  quot_mk_principal_spineb Σ n5.(aa_arg) = false ->
  certified_derivation Σ
    (nj_whne Δ (rename g (mkApps (tConst ind u) [n1; n2; n3; n4; n5]))).
Proof.
  intros hd hk hne hb. rw rename_mkApps. cbn [rename map].
  eapply dn_whne_quot_ind_stuck; [exact hd|exact hk|exact hne|].
  cbn [map_annot_shift aa_arg]. rw quot_mk_principal_spineb_rename; [exact (fst (snd hr))|].
  exact hb.
Defined.

Lemma ren_whne_quot_ind_irrel {ind u decl n1 n2 n3 n4 n5 Tq} :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  typing Σ Γ n5.(aa_arg) Tq -> is_irrelevant typing Σ Γ Tq ->
  certified_derivation Σ
    (nj_whne Δ (rename g (mkApps (tConst ind u) [n1; n2; n3; n4; n5]))).
Proof.
  intros hd hk ht hirr. rw rename_mkApps. cbn [rename map].
  eapply dn_whne_quot_ind_irrel; [exact hd|exact hk| |].
  - exact (nren_typing hr ht).
  - exact (is_irrelevant_nren hr hirr).
Defined.

(** A fixpoint block with no unfolding: renaming a block maps its definitions,
    so the lookup fails on the renamed block too. *)
Lemma ren_whne_fix_undef {mfix idx} :
  unfold_fix mfix idx = None ->
  certified_derivation Σ (nj_whne Δ (rename g (tFix mfix idx))).
Proof.
  intro e. cbn [rename]. apply dn_whne_fix_undef.
  move: e. rw /unfold_fix nth_error_map. destruct nth_error => //.
Defined.

(* --------------------------------------------------------------------- *)
(** ** A branch, and a block of definitions                              *)

(** A branch's type at an ARBITRARY index, which [dn_branches_cons] walks.
    [rename_case_branch_result] is this at index zero; the underlying
    commutation was general in the index all along. *)
Lemma rename_case_branch_at {ci md id p br k cd} :
  declared_constructor Σ (ci.(ci_ind), k) md id cd ->
  wf_predicate md id p -> wf_branch cd br ->
  case_branch_type ci.(ci_ind) md id (rename_predicate g p) (rename_branch g br)
    (case_predicate_term ci md id (rename_predicate g p)) k cd
  = map_pair (rename_context g) (rename (shiftn #|br.(bcontext)| g))
      (case_branch_type ci.(ci_ind) md id p br
        (case_predicate_term ci md id p) k cd).
Proof.
  intros hd wfp wfb.
  rw /case_predicate_term.
  rw -{1}(rename_closed_constructor_body md cd g
            (declared_constructor_closed hd)).
  exact (rename_case_branch_type g ci k md id p br cd hd wfp wfb).
Qed.

Lemma case_branch_at_len {ci md id p br k cd} :
  wf_branch cd br ->
  #|br.(bcontext)| = #|(case_branch_type ci.(ci_ind) md id p br
                         (case_predicate_term ci md id p) k cd).1|.
Proof.
  intro wfb. rw case_branch_type_fst.
  now rw (case_branch_context_length wfb).
Qed.

(** One branch of a case.  Its context and its type are the branch's result at
    that index, and the three derivations under it are read at the length of
    that context, which is the length of the branch's own. *)
Lemma ren_branches_cons {ci md id p k cd ctors br brs s nctx nty nb nbs} :
  declared_constructor Σ (ci.(ci_ind), k) md id cd ->
  wf_predicate md id p -> wf_branch cd br ->
  certified_derivation Σ (nj_context Δ
    (rename_context g (case_branch_type ci.(ci_ind) md id p br
      (case_predicate_term ci md id p) k cd).1) (rename_nf_ctx g nctx)) ->
  certified_derivation Σ (nj_type
    (Δ ,,, rename_context g (case_branch_type ci.(ci_ind) md id p br
      (case_predicate_term ci md id p) k cd).1)
    (rename (shiftn #|br.(bcontext)| g)
      (case_branch_type ci.(ci_ind) md id p br
        (case_predicate_term ci md id p) k cd).2)
    (rename_nf (shiftn #|br.(bcontext)| g) nty) s) ->
  certified_derivation Σ (nj_normal
    (Δ ,,, rename_context g (case_branch_type ci.(ci_ind) md id p br
      (case_predicate_term ci md id p) k cd).1)
    (rename (shiftn #|br.(bcontext)| g) br.(bbody))
    (rename_nf (shiftn #|br.(bcontext)| g) nb)
    (rename (shiftn #|br.(bcontext)| g)
      (case_branch_type ci.(ci_ind) md id p br
        (case_predicate_term ci md id p) k cd).2)
    (rename_nf (shiftn #|br.(bcontext)| g) nty) s) ->
  certified_derivation Σ (nj_branches Δ ci md id (rename_predicate g p) (S k)
    ctors (map (rename_branch g) brs) (rename_nf g nbs)) ->
  certified_derivation Σ (nj_branches Δ ci md id (rename_predicate g p) k
    (cd :: ctors) (map (rename_branch g) (br :: brs))
    (rename_nf g (nfCons (nfBranch nctx nty nb) nbs))).
Proof.
  intros hd wfp wfb hctx hty hbody hrest.
  assert (elen : nf_len nctx = #|br.(bcontext)|).
  { pose proof (h := nf_len_context hctx).
    rw nf_len_rename_ctx rename_context_length in h.
    rw h -(case_branch_at_len (ci := ci) (md := md) (id := id) (p := p)
             (k := k) (cd := cd) wfb) //. }
  cbn [rename_nf map].
  rw elen.
  eapply dn_branches_cons;
    [rw (rename_case_branch_at hd wfp wfb) /map_pair /=; exact hctx
    |rw (rename_case_branch_at hd wfp wfb) /map_pair /=; exact hty
    |rw (rename_case_branch_at hd wfp wfb) /map_pair /=; exact hbody
    |exact hrest].
Defined.

(** The premises a block carries about itself.  A definition's type is read in
    the ambient context and its body under the block's own, so the second
    travels along the renaming extended by that context, whose
    well-formedness the premise itself supplies. *)
Lemma nren_on_def_type {mfix} :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Δ) (rename_mfix mfix g).
Proof.
  intros hw X. rw /rename_mfix. apply All_map.
  eapply All_impl; [exact X|]. intros d hd. rw /on_def_type /= in hd |- *.
  exact (nren_lt_vass hd).
Qed.

Lemma nren_on_def_body {mfix} :
  wf_local Σ Γ ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ))
         (fix_context (rename_mfix mfix g)) Δ) (rename_mfix mfix g).
Proof.
  intros hw X.
  pose proof (hwf := alpha_wf_local_fix_context (mfix := mfix) hw X).
  pose proof (hre := nren_app (fix_context mfix) hr hwf).
  rw /rename_mfix rename_fix_context. apply All_map.
  eapply All_impl; [exact X|]. intros d hd. rw /on_def_body /= in hd |- *.
  rw -(fix_context_length mfix) rename_context_length
     -(rename_lift0_shiftn #|fix_context mfix| g d.(dtype)).
  refine (lift_typing_map
            (P := typing Σ (Δ ,,, rename_context g (fix_context mfix)))
            (rename (shiftn #|fix_context mfix| g))
            (j_vdef d.(dname) d.(dbody) (lift0 #|fix_context mfix| d.(dtype)))
            _ _).
  - eapply lift_typing_impl; [exact hd|]. intros t T HT.
    now eapply (nren_typing hre).
  - intro u. reflexivity.
Qed.

(** A neutral fixpoint application: the block's own premises travel by the
    three lemmas above and by the guard checker's renaming contract, and the
    spine is read at the definition's declared type. *)
Lemma ren_neutral_fix {mfix idx decl args A nds nargs s} :
  wf_local Σ Γ ->
  nth_error mfix idx = Some decl ->
  typing Σ Γ (mkApps (tFix mfix idx) args) A ->
  typing Σ Γ A (tSort s) ->
  fix_guard Σ Γ mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  wf_fixpoint Σ mfix ->
  All (fun ob => typing Σ Γ (ob_lambda ob) (ob_pi ob) × typing Σ Γ (ob_pi ob) (tSort (ob_pi_sort ob))) (guard_obligations Σ mfix) ->
  certified_derivation Σ (nj_whne Δ
    (rename g (mkApps (tFix mfix idx) args))) ->
  certified_derivation Σ (nj_mfix Δ (rename_context g (fix_context mfix))
    (map (map_def (rename g) (rename (shiftn #|fix_context mfix| g))) mfix)
    (rename_nf_mfix #|fix_context mfix| g nds)) ->
  certified_derivation Σ (nj_spine Δ (rename g (tFix mfix idx))
    (rename g decl.(dtype)) (map (map_annot_shift rename shiftn g) args)
    (rename_nf g nargs) (rename g A)) ->
  certified_derivation Σ (nj_neutral Δ
    (rename g (mkApps (tFix mfix idx) args))
    (rename_nf g (nfFix idx nds nargs)) (rename g A) s).
Proof.
  intros hw hnth ht hA hguard hdty hdbo hwff hobs hne hmfix hsp.
  assert (elen : nf_len nds = #|mfix|).
  { pose proof (h := nf_len_mfix hmfix).
    rw nf_len_rename_mfix length_map in h. exact h. }
  rw rename_mkApps in hne |- *. cbn [rename rename_nf] in *. rw elen.
  eapply (dn_neutral_fix _ _ _ _ (map_def (rename g)
            (rename (shiftn #|mfix| g)) decl)).
  - rw nth_error_map hnth //.
  - pose proof (h := nren_typing hr ht). rw rename_mkApps in h. cbn in h. exact h.
  - pose proof (h := nren_typing hr hA). cbn in h. exact h.
  - exact (guard_rename Fix _ _ (wfΣ := wfΣ) _ _ _ _ (snd (fst hr)) hguard).
  - exact (nren_on_def_type hw hdty).
  - exact (nren_on_def_body hw hdbo).
  - now eapply rename_wf_fixpoint.
  - eapply (fix_obligations_All_rename Σ wfΣ Γ mfix g hguard hobs); [|obligations_typed].
    intros ob [ht1 ht2]. cbv beta delta [on_obligation]. rw ob_lambda_rename ob_pi_rename ob_pi_sort_inst.
    exact (nren_typing hr ht1, nren_typing hr ht2).
  - exact hne.
  - rw (fix_context_length mfix) in hmfix.
    rw /rename_mfix rename_fix_context. exact hmfix.
  - cbn [map_def dtype]. exact hsp.
Defined.

(** A cofixpoint application at an inductive type.  The same block premises as
    the fixpoint rule, and the node's own type compared with the one the spine
    arrives at, a comparison the renaming leaves alone. *)
Lemma ren_normal_cofix {mfix idx decl args i u params md id nds nargs T nI s nT sT} :
  wf_local Σ Γ ->
  nth_error mfix idx = Some decl ->
  declared_inductive Σ i md id -> eta_record id = false ->
  typing Σ Γ (mkApps (tCoFix mfix idx) args) (tInd i u params) ->
  cofix_guard Σ Γ mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  wf_cofixpoint Σ mfix ->
  certified_derivation Σ (nj_type_whnf Δ (rename g (tInd i u params))
    (rename_nf g nI) s) ->
  certified_derivation Σ (nj_mfix Δ (rename_context g (fix_context mfix))
    (map (map_def (rename g) (rename (shiftn #|fix_context mfix| g))) mfix)
    (rename_nf_mfix #|fix_context mfix| g nds)) ->
  certified_derivation Σ (nj_spine Δ (rename g (tCoFix mfix idx))
    (rename g decl.(dtype)) (map (map_annot_shift rename shiftn g) args)
    (rename_nf g nargs) (rename g T)) ->
  certified_derivation Σ (nj_type Δ (rename g T) (rename_nf g nT) sT) ->
  normal_type_el_eqb Σ s nI sT nT = true ->
  isSortRel s (relevance_of_sort sT) ->
  certified_derivation Σ (nj_normal_whnf Δ
    (rename g (mkApps (tCoFix mfix idx) args))
    (rename_nf g (nfCoFix idx nds nargs))
    (rename g (tInd i u params)) (rename_nf g nI) s).
Proof.
  intros hw hnth hd heta ht hguard hdty hdbo hwfc hI hmfix hsp hT hnf hss.
  assert (elen : nf_len nds = #|mfix|).
  { pose proof (h := nf_len_mfix hmfix).
    rw nf_len_rename_mfix length_map in h. exact h. }
  rw rename_mkApps. cbn [rename rename_nf] in *. rw elen.
  eapply (dn_normal_cofix _ _ _ _ (map_def (rename g)
            (rename (shiftn #|mfix| g)) decl)).
  - rw nth_error_map hnth //.
  - exact hd.
  - exact heta.
  - pose proof (h := nren_typing hr ht). rw rename_mkApps in h. cbn in h. exact h.
  - exact (cofix_guard_rename _ _ _ _ _ _ _ (snd (fst hr)) hguard).
  - exact (nren_on_def_type hw hdty).
  - exact (nren_on_def_body hw hdbo).
  - now eapply rename_wf_cofixpoint.
  - exact hI.
  - rw (fix_context_length mfix) in hmfix.
    rw /rename_mfix rename_fix_context. exact hmfix.
  - cbn [map_def dtype]. exact hsp.
  - exact hT.
  - cbn [rename_case_data].
    rw (rename_normal_type_el_eqb (global_ext_constraints Σ) g _ nI _ nT (fst (snd hr))).
    exact hnf.
  - exact hss.
Defined.

(* --------------------------------------------------------------------- *)
(** ** The three neutral match rules                                     *)

(** Plain typing paired with the renaming statement about it.  The pair is the
    motive the induction of [PCUICRenameTyp] carries, and its second half is
    that induction's own conclusion, so the pair costs nothing here. *)
Lemma ren_conj_of {TT t T} : Σ ;;; TT |- t : T ->
  (Σ ;;; TT |- t : T) * @rename_typing_pred cf gc Σ TT t T.
Proof.
  intro h. split; [exact h|]. intros P TT' f hf. exact (typing_rename_P hf h).
Defined.

(** The two side-condition records of [type_Case], moved along a plain
    renaming.  [csc_rename] and [cbt_rename] do the work; they are stated for
    the conjoined motive, so all that is left is to supply its second half. *)
Lemma csc_nren {ci p ps md id ind} :
  declared_inductive Σ ci.(ci_ind) md id ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id ind
    (case_predicate_context ci.(ci_ind) md id p) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci
    (rename_predicate g p) ps md id (map (rename g) ind)
    (case_predicate_context ci.(ci_ind) md id (rename_predicate g p)).
Proof.
  intros hd H.
  refine (csc_rename (P := xpredT) hd _ (nren_renaming hr)).
  destruct H. econstructor; tea.
  - eapply All_local_env_impl; [eassumption|].
    intros TT j hj. eapply lift_typing_impl; [exact hj|].
    intros t T ht. exact (ren_conj_of ht).
  - eapply ctx_inst_impl; [eassumption|].
    intros t T ht. exact (ren_conj_of ht).
Qed.

Lemma cbt_nren {ci p ps md id brs} :
  declared_inductive Σ ci.(ci_ind) md id ->
  wf_predicate md id p ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    (case_predicate_term ci md id p) brs ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci
    (rename_predicate g p) ps md id
    (case_predicate_term ci md id (rename_predicate g p))
    (map (rename_branch g) brs).
Proof.
  intros hd wfp H.
  refine (cbt_rename (P := xpredT) hd wfp _ (nren_renaming hr)).
  destruct H as [wfbrs hbrs]. econstructor; [exact wfbrs|].
  eapply All2i_impl; [exact hbrs|]. cbn.
  intros i cd br (hctx & hwf & hbod & hbty).
  split; [exact hctx|]. split.
  - eapply All_local_env_impl; [exact hwf|].
    intros TT j hj. eapply lift_typing_impl; [exact hj|].
    intros t T ht. exact (ren_conj_of ht).
  - split; [exact (ren_conj_of hbod)|exact (ren_conj_of hbty)].
Qed.

(** A neutral match at a relevant inductive.  The node's type is the motive
    applied to the indices and the scrutinee, and the walks under it are read
    at the predicate context, whose length the normal form records. *)
Lemma ren_neutral_case {ci p c brs md id ps si sI nparams nctx nret nbs nc
                        nI Tc nTc} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p c brs)
    (case_result_type ci md id p p.(pindices) c) ->
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    p.(pindices) (case_predicate_context ci.(ci_ind) md id p) ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    (case_predicate_term ci md id p) brs ->
  certified_derivation Σ (nj_whne Δ (rename g (tCase ci p c brs))) ->
  certified_derivation Σ (nj_args Δ (map (rename g) (p.(pparams) ++ p.(pindices)))
    (rename_telescope g (List.rev (ind_telescope md id p.(puinst))))
    (rename_nf g nparams)) ->
  certified_derivation Σ (nj_context Δ
    (rename_context g (case_predicate_context ci.(ci_ind) md id p))
    (rename_nf_ctx g nctx)) ->
  certified_derivation Σ (nj_type
    (Δ ,,, rename_context g (case_predicate_context ci.(ci_ind) md id p))
    (rename (shiftn #|case_predicate_context ci.(ci_ind) md id p| g) p.(preturn))
    (rename_nf (shiftn #|case_predicate_context ci.(ci_ind) md id p| g) nret)
    ps) ->
  certified_derivation Σ (nj_branches Δ ci md id (rename_predicate g p) 0
    id.(ind_ctors) (map (rename_branch g) brs) (rename_nf g nbs)) ->
  certified_derivation Σ (nj_type_whnf Δ
    (rename g (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (rename_nf g nI) sI) ->
  certified_derivation Σ (nj_neutral Δ (rename g c) (rename_nf g nc)
    (rename g Tc) si) ->
  certified_derivation Σ (nj_type Δ (rename g Tc) (rename_nf g nTc) si) ->
  normal_form_eqb Σ nI nTc = true ->
  (match Tc with tInd _ _ _ => True | _ => False end) ->
  normal_sort_eqb Σ si sI = true ->
  certified_derivation Σ (nj_neutral Δ (rename g (tCase ci p c brs))
    (rename_nf g (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) nparams nctx nret nbs nc nfNil))
    (rename g (case_result_type ci md id p p.(pindices) c)) ps).
Proof.
  intros hd hrel ht htc hcsc hcbt hwhne hargs hctx hret hbrs hI hnc hnTc
         hnf hind hss.
  pose proof (wfp := case_side_wf_predicate hcsc).
  assert (elen : nf_len nctx = #|p.(pcontext)|).
  { pose proof (h := nf_len_context hctx).
    rw nf_len_rename_ctx rename_context_length in h.
    rw h (case_predicate_context_length (ci := ci) wfp) //. }
  rw rename_nf_case rename_nf_normal_instance elen.
  rw (rename_case_result_type g ci md id p p.(pindices) c hd wfp).
  cbn [rename rename_nf].
  eapply (dn_neutral_case Σ Δ ci (rename_predicate g p) (rename g c)
            (map (rename_branch g) brs) md id ps).
  - exact hd.
  - exact hrel.
  - pose proof (h := nren_typing hr ht).
    rw (rename_case_result_type g ci md id p p.(pindices) c hd wfp) in h.
    cbn [rename] in h. exact h.
  - pose proof (h := nren_typing hr htc). cbn [rename] in h.
    rw map_app in h. exact h.
  - exact (csc_nren hd hcsc).
  - exact (cbt_nren hd wfp hcbt).
  - cbn [rename] in hwhne. exact hwhne.
  - rw map_app (rename_ind_telescope g hd) in hargs. exact hargs.
  - rw (rename_case_predicate_context hd wfp) in hctx. exact hctx.
  - rw (rename_case_predicate_context hd wfp)
       (case_predicate_context_length (ci := ci) wfp) in hret.
    exact hret.
  - exact hbrs.
  - cbn [rename] in hI. rw map_app in hI. exact hI.
  - exact hnc.
  - exact hnTc.
  - unfold normal_case_guard in *. cbn [rename_case_data].
    rw (rename_nf_eqb (global_ext_constraints Σ) g nI nTc (fst (snd hr))).
    exact hnf.
  - destruct Tc; cbn in hind |- *; exact hind.
  - exact hss.
Defined.

(** A neutral match at an inductive with no constructors.  There are no
    branches, so the only walks are the ones the predicate carries. *)
Lemma ren_neutral_case_empty {ci p c md id ps nparams nctx nret nc nI} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_ctors) = [] -> id.(ind_relevance) = Irrelevant ->
  typing Σ Γ (tCase ci p c [])
    (case_result_type ci md id p p.(pindices) c) ->
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    p.(pindices) (case_predicate_context ci.(ci_ind) md id p) ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    (case_predicate_term ci md id p) [] ->
  certified_derivation Σ (nj_args Δ (map (rename g) (p.(pparams) ++ p.(pindices)))
    (rename_telescope g (List.rev (ind_telescope md id p.(puinst))))
    (rename_nf g nparams)) ->
  certified_derivation Σ (nj_context Δ
    (rename_context g (case_predicate_context ci.(ci_ind) md id p))
    (rename_nf_ctx g nctx)) ->
  certified_derivation Σ (nj_type
    (Δ ,,, rename_context g (case_predicate_context ci.(ci_ind) md id p))
    (rename (shiftn #|case_predicate_context ci.(ci_ind) md id p| g) p.(preturn))
    (rename_nf (shiftn #|case_predicate_context ci.(ci_ind) md id p| g) nret)
    ps) ->
  certified_derivation Σ (nj_normal Δ (rename g c) (rename_nf g nc)
    (rename g (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (rename_nf g nI) sSProp) ->
  certified_derivation Σ (nj_neutral Δ (rename g (tCase ci p c []))
    (rename_nf g (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) nparams nctx nret nfNil nc nfNil))
    (rename g (case_result_type ci md id p p.(pindices) c)) ps).
Proof.
  intros hd hctors hrel ht htc hcsc hcbt hargs hctx hret hnc.
  pose proof (wfp := case_side_wf_predicate hcsc).
  assert (elen : nf_len nctx = #|p.(pcontext)|).
  { pose proof (h := nf_len_context hctx).
    rw nf_len_rename_ctx rename_context_length in h.
    rw h (case_predicate_context_length (ci := ci) wfp) //. }
  rw rename_nf_case rename_nf_normal_instance elen.
  rw (rename_case_result_type g ci md id p p.(pindices) c hd wfp).
  cbn [rename rename_nf map].
  eapply (dn_neutral_case_empty Σ Δ ci (rename_predicate g p) (rename g c)
            md id ps).
  - exact hd.
  - exact hctors.
  - exact hrel.
  - pose proof (h := nren_typing hr ht).
    rw (rename_case_result_type g ci md id p p.(pindices) c hd wfp) in h.
    cbn [rename map] in h. exact h.
  - pose proof (h := nren_typing hr htc). cbn [rename] in h.
    rw map_app in h. exact h.
  - exact (csc_nren hd hcsc).
  - pose proof (h := cbt_nren hd wfp hcbt). cbn [map] in h. exact h.
  - rw map_app (rename_ind_telescope g hd) in hargs. exact hargs.
  - rw (rename_case_predicate_context hd wfp) in hctx. exact hctx.
  - rw (rename_case_predicate_context hd wfp)
       (case_predicate_context_length (ci := ci) wfp) in hret.
    exact hret.
  - cbn [rename] in hnc. rw map_app in hnc. exact hnc.
Defined.

(** A neutral match at an irrelevant inductive with one constructor: it is
    neutral because the two sides of its iota comparison differ.  The two
    tests sit at the depth of the single branch's context, which is the depth
    the branches walk records and the depth the record's comparison is
    stated at. *)
Lemma ren_neutral_case_irrel {ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs)
    {nl nr nparams nctx nret nbs nc nI ps} :
  certified_derivation Σ (nj_type (ic_context (rename_case_data hr d))
    (rename (shiftn #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                        d.(ic_branch) d.(ic_cdecl)).1| g) (ic_left d))
    (rename_nf (shiftn #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                           d.(ic_branch) d.(ic_cdecl)).1| g) nl)
    d.(ic_sort)) ->
  certified_derivation Σ (nj_type (ic_context (rename_case_data hr d))
    (rename (shiftn #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                        d.(ic_branch) d.(ic_cdecl)).1| g) (ic_right d))
    (rename_nf (shiftn #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
                           d.(ic_branch) d.(ic_cdecl)).1| g) nr)
    d.(ic_sort)) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = false ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    d.(ic_mdecl) d.(ic_idecl) p.(pindices)
    (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    d.(ic_mdecl) d.(ic_idecl)
    (case_predicate_term ci d.(ic_mdecl) d.(ic_idecl) p) brs ->
  certified_derivation Σ (nj_args Δ (map (rename g) (p.(pparams) ++ p.(pindices)))
    (rename_telescope g (List.rev
      (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))))
    (rename_nf g nparams)) ->
  certified_derivation Σ (nj_context Δ
    (rename_context g
      (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p))
    (rename_nf_ctx g nctx)) ->
  certified_derivation Σ (nj_type
    (Δ ,,, rename_context g
      (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p))
    (rename (shiftn #|case_predicate_context ci.(ci_ind) d.(ic_mdecl)
                       d.(ic_idecl) p| g) p.(preturn))
    (rename_nf (shiftn #|case_predicate_context ci.(ci_ind) d.(ic_mdecl)
                          d.(ic_idecl) p| g) nret) ps) ->
  certified_derivation Σ (nj_branches Δ ci d.(ic_mdecl) d.(ic_idecl)
    (rename_predicate g p) 0 [d.(ic_cdecl)]
    (map (rename_branch g) [d.(ic_branch)]) (rename_nf g nbs)) ->
  certified_derivation Σ (nj_normal Δ (rename g c) (rename_nf g nc)
    (rename g (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
    (rename_nf g nI) sSProp) ->
  certified_derivation Σ (nj_neutral Δ (rename g (tCase ci p c brs))
    (rename_nf g (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) nparams nctx nret nbs nc
      (nfCons nl (nfCons nr nfNil))))
    (rename g (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p p.(pindices) c))
    ps).
Proof.
  intros hl hrr he hcsc hcbt hargs hctx hret hbrs hnc.
  pose proof (hd := d.(ic_declared)).
  pose proof (wfp := case_side_wf_predicate hcsc).
  pose proof (wfb := ic_wf_branch d).
  assert (elen : nf_len nctx = #|p.(pcontext)|).
  { pose proof (h := nf_len_context hctx).
    rw nf_len_rename_ctx rename_context_length in h.
    rw h (case_predicate_context_length (ci := ci) wfp) //. }
  (* the tests sit at the single branch's context, whose length the branches
     walk records and which the renaming leaves as long as it was *)
  assert (edep : nf_tests_depth nbs
    = #|(case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
           d.(ic_branch) d.(ic_cdecl)).1|).
  { pose proof (h := certified_derivation_tests_depth hbrs).
    cbn [map] in h. rw nf_tests_depth_rename in h.
    rw h -(case_branch_at_len (ci := ci) (md := d.(ic_mdecl))
             (id := d.(ic_idecl)) (p := rename_predicate g p) (k := 0)
             (cd := d.(ic_cdecl)) (rename_wf_branch _ g _ wfb)).
    rw /case_branch_result.
    rw -(case_branch_at_len (ci := ci) (md := d.(ic_mdecl))
           (id := d.(ic_idecl)) (p := p) (k := 0)
           (cd := d.(ic_cdecl)) wfb) //. }
  rw rename_nf_case rename_nf_normal_instance elen edep.
  rw (rename_case_result_type g ci d.(ic_mdecl) d.(ic_idecl) p
        p.(pindices) c hd wfp).
  cbn [rename rename_nf].
  eapply (dn_neutral_case_irrel Σ Δ ci (rename_predicate g p) (rename g c)
            (map (rename_branch g) brs) (rename_case_data hr d)).
  - rw rename_case_data_left rename_case_data_sort. exact hl.
  - rw rename_case_data_right rename_case_data_sort. exact hrr.
  - unfold normal_case_guard in *. cbn [rename_case_data].
    rw (rename_nf_eqb (global_ext_constraints Σ) _ nl nr
          (shiftn_injective _ _ (fst (snd hr)))).
    exact he.
  - exact (csc_nren hd hcsc).
  - exact (cbt_nren hd wfp hcbt).
  - rw map_app (rename_ind_telescope g hd) in hargs. exact hargs.
  - rw (rename_case_predicate_context hd wfp) in hctx. exact hctx.
  - rw (rename_case_predicate_context hd wfp)
       (case_predicate_context_length (ci := ci) wfp) in hret.
    exact hret.
  - cbn [map] in hbrs. exact hbrs.
  - cbn [rename] in hnc. rw map_app in hnc. exact hnc.
Defined.

(* --------------------------------------------------------------------- *)
(** ** What the induction reads off its own premises                     *)

(** The extension of the renaming by a whole context, read off a derivation
    that lives under it, as [nren_vass_of] reads one off a single binder. *)
Lemma nren_ctx_of {XI A nA s} :
  certified_derivation Σ (nj_type (Γ ,,, XI) A nA s) ->
  nren (Σ := Σ) (Γ ,,, XI) (Δ ,,, rename_context g XI) (shiftn #|XI| g).
Proof.
  intro h.
  exact (nren_app XI hr (typing_wf_local (deep_type_has_type Σ _ _ _ _ h))).
  Unshelve.
  (* the two irrelevant-match rules leave their renaming shelved *)
  all: exact hr.
Qed.

Lemma nren_ctx_of_normal {XI t n A nA s} :
  certified_derivation Σ (nj_normal (Γ ,,, XI) t n A nA s) ->
  nren (Σ := Σ) (Γ ,,, XI) (Δ ,,, rename_context g XI) (shiftn #|XI| g).
Proof.
  intro h.
  exact (nren_app XI hr (typing_wf_local
    (normal_derivation_typing Σ (nj_normal (Γ ,,, XI) t n A nA s) h))).
  Unshelve.
  (* the two irrelevant-match rules leave their renaming shelved *)
  all: exact hr.
Qed.

(** A normal form that is neutral at its own type.  The two side conditions
    are tests on the type's head constructor, which a renaming preserves. *)
Lemma ren_normal_neutral {t A n nA s A' nA' s'} :
  typing Σ Γ t A ->
  certified_derivation Σ (nj_type_whnf Δ (rename g A) (rename_nf g nA) s) ->
  (match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
     declared_inductive Σ i md id -> eta_record id = false) ->
  certified_derivation Σ (nj_neutral Δ (rename g t) (rename_nf g n)
    (rename g A') s') ->
  certified_derivation Σ (nj_type Δ (rename g A') (rename_nf g nA') s') ->
  normal_type_el_eqb Σ s nA s' nA' = true ->
  relevance_of_sort s = relevance_of_sort s' ->
  certified_derivation Σ (nj_normal_whnf Δ (rename g t) (rename_nf g n)
    (rename g A) (rename_nf g nA) s).
Proof.
  intros ht hA hprod heta hn hA' hnf hss.
  eapply dn_normal_neutral;
    [exact (nren_typing hr ht)|exact hA| | |exact hn|exact hA'| |exact hss].
  - destruct A; cbn; try exact I; exact hprod.
  - intros i u args md id e hd. destruct A; cbn in e; try discriminate e.
    inversion e; subst. exact (heta _ _ _ md id eq_refl hd).
  - rw (rename_normal_type_el_eqb (global_ext_constraints Σ) g _ nA _ nA' (fst (snd hr))).
    exact hnf.
  Unshelve.
  (* the two irrelevant-match rules leave their renaming shelved *)
  all: exact hr.
Defined.

End More.

(* ===================================================================== *)
(** * The induction                                                       *)
(* ===================================================================== *)

(** Every rule is now a lemma, so the induction is bookkeeping: each case
    applies its own lemma to the induction hypotheses, moved along the
    renaming the rule's premises live at.  Two databases do the moving: the
    rules themselves, and the three ways a renaming extends to a context,
    which is what a binding premise asks for.

    One case is not bookkeeping.  A branch walk carries no typing premise, so
    nothing in [nj_branches] says that its constructors are declared or that
    its branches are well formed, and [case_branch_type] does not commute with
    a renaming without those facts.  [nj_rename_goal] therefore asks for them
    at that judgement and nowhere else, and the three rules that start a walk
    discharge them from the two side-condition records they carry. *)

(** The rule constructions and this induction remain transparent so their
    constructor counts can be related to the original certificates. *)
Section DerivationRename.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Definition nj_rename_goal (Δ : context) (f : nat -> nat)
    (j : normalization_judgment) : Type :=
  match j with
  | nj_branches _ ci md id p k ctors brs _ =>
      wf_predicate md id p ->
      (forall i cd, nth_error ctors i = Some cd ->
         declared_constructor Σ (ci.(ci_ind), k + i) md id cd) ->
      All2 wf_branch ctors brs ->
      certified_derivation Σ (nj_rename Δ f j)
  | _ => certified_derivation Σ (nj_rename Δ f j)
  end.

Create HintDb certrename.
#[local] Hint Resolve ren_delta
  ren_rel
  ren_cofix_proj
  ren_whne_case
  ren_whne_case_empty
  ren_whne_fix_short
  ren_whne_fix_stuck
  ren_whne_fix_irrel
  ren_type_ind
  ren_normal_ind
  ren_type_indV
  ren_normal_indV
  ren_normal_construct
  ren_normal_constructV
  ren_neutral_proj
  ren_type_prod
  ren_normal_prod
  ren_context_assum
  ren_context_def
  ren_args_ass ren_prims_cons ren_normal_prim_array
  ren_args_def
  ren_mfix_cons
  ren_neutral_rel
  ren_neutral_const
  ren_whne_case_irrel
  ren_iota_irrel
  ren_fix
  ren_fix_arg
  ren_type_neutral
  ren_normal_fun
  ren_normal_record
  ren_neutral_red
  ren_iota
  ren_proj
  ren_spine_cons
  ren_neutral_app
  ren_whne_rel
  ren_whne_app
  ren_whne_fix_undef
  ren_quot_lift
  ren_quot_lift_arg
  ren_quot_ind
  ren_quot_ind_arg
  ren_whne_quot_lift_stuck
  ren_whne_quot_lift_irrel
  ren_whne_quot_ind_stuck
  ren_whne_quot_ind_irrel
  ren_branches_cons
  ren_neutral_fix
  ren_normal_cofix
  ren_neutral_case
  ren_neutral_case_empty
  ren_neutral_case_irrel
  : certrename.
Create HintDb certnren.
#[local] Hint Resolve nren_vass_of nren_app nren_snoc rename_case_data_nren
  nren_ctx_of nren_ctx_of_normal typing_wf_local : certnren.
#[local] Hint Resolve nren_vass_of nren_app nren_snoc rename_case_data_nren
  nren_ctx_of nren_ctx_of_normal typing_wf_local : certrename.

Ltac ren_prelude hr :=
  repeat match goal with
  | H : convSpec0 typing _ _  _ _ _, T : typing _ _ _ _ |- _ =>
      apply (nren_conv hr T) in H
  end;
  repeat match goal with H : typing _ _ _ _ |- _ => apply (nren_typing hr) in H end;
  repeat match goal with
  | IH : forall DD gg, nren _ DD gg -> _ |- _ => specialize (IH _ _ hr)
  end;
  cbn [rename map rename_nf nj_rename nj_rename_goal] in *.

Theorem certified_derivation_rename {j} (h : certified_derivation Σ j) :
  forall Δ f, nren (Σ := Σ) (nj_ctx j) Δ f -> nj_rename_goal Δ f j.
Proof.
  induction h; intros Θ ff hr;
    cbn [nj_ctx nj_rename nj_rename_goal] in *.
  all: rw ?rename_nf_nf_up.
  (* dn_step_up, before the generic attempt shelves its step premise *)
  all: try solve [match goal with
    |- certified_derivation _ (nj_step _ (rename _ (tUp _ _ ?A)) (rename _ (tUp _ _ _))) =>
      cbn [rename]; apply dn_step_up;
        [assumption | destruct A; cbn in *; trivial | eauto] end].
  (* dn_step_app *)
  all: try solve [match goal with
    |- certified_derivation _ (nj_step _ (rename _ (tApp _ _ _ _ _ ?g _)) (rename _ (tApp _ _ _ _ _ _ _))) =>
      cbn [rename]; apply dn_step_app; eauto end].
  all: try solve [ren_prelude hr; econstructor; eauto].
  all: try solve [cbn [rename]; rw rename_subst10; econstructor].
  (* the arity lift beta step *)
  all: try solve [match goal with
    |- certified_derivation _ (nj_step _ (rename _ (tApp _ _ _ _ _ (tUpA _ _ _) _)) _) =>
      rw rename_up_at rename_subst10; cbn [rename]; eapply dn_upA_beta;
      [rw rename_arity_concl; eassumption | eauto] end].
  all: try solve [rw rename_mkApps; cbn [rename]; apply dn_whnf_cofix_app].
  all: try solve [eauto 6 with certrename].
  all: try solve [eapply (ren_normal_neutral hr); eauto 6 with certnren].
  all: try solve [eapply (ren_rel hr); eauto 6 with certnren].
  all: try solve [eapply (ren_delta hr); eauto 6 with certnren].
  all: try solve [eapply (ren_iota hr); eauto 6 with certnren].
  all: try solve [eapply (ren_iota_irrel hr); eauto 6 with certnren].
  all: try solve [eapply (ren_cofix_proj hr); eauto 6 with certnren].
  all: try solve [eapply (ren_proj hr); eauto 6 with certnren].
  all: try solve [eapply (ren_fix hr); eauto 6 with certnren].
  all: try solve [eapply (ren_fix_arg hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_rel hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_app hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_case hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_case_irrel hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_case_empty hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_fix_undef hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_fix_short hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_fix_stuck hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_fix_irrel hr); eauto 6 with certnren].
  all: try solve [eapply (ren_quot_lift hr); eauto 6 with certnren].
  all: try solve [eapply (ren_quot_lift_arg hr); eauto 6 with certnren].
  all: try solve [eapply (ren_quot_ind hr); eauto 6 with certnren].
  all: try solve [eapply (ren_quot_ind_arg hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_quot_lift_stuck hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_quot_lift_irrel hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_quot_ind_stuck hr); eauto 6 with certnren].
  all: try solve [eapply (ren_whne_quot_ind_irrel hr); eauto 6 with certnren].
  all: try solve [eapply (ren_type_prod hr); eauto 6 with certnren].
  all: try solve [eapply (ren_type_ind hr); eauto 6 with certnren].
  all: try solve [eapply (ren_type_indV hr); eauto 6 with certnren].
  all: try solve [eapply (ren_type_neutral hr); eauto 6 with certnren].
  all: try solve [eapply (ren_normal_prod hr); eauto 6 with certnren].
  all: try solve [eapply (ren_normal_fun hr); eauto 6 with certnren].
  all: try solve [eapply (ren_normal_ind hr); eauto 6 with certnren].
  all: try solve [eapply (ren_normal_indV hr); eauto 6 with certnren].
  all: try solve [eapply (ren_normal_construct hr); eauto 6 with certnren].
  all: try solve [eapply (ren_normal_constructV hr); eauto 6 with certnren].
  all: try solve [eapply (ren_normal_record hr); eauto 6 with certnren].
  all: try solve [eapply (ren_normal_cofix hr); eauto 6 with certnren].
  all: try solve [eapply (ren_neutral_rel hr); eauto 6 with certnren].
  all: try solve [eapply (ren_neutral_const hr); eauto 6 with certnren].
  all: try solve [eapply (ren_neutral_app hr); eauto 6 with certnren].
  all: try solve [eapply (ren_neutral_proj hr); eauto 6 with certnren].
  all: try solve [eapply (ren_neutral_case hr); eauto 6 with certnren].
  all: try solve [eapply (ren_neutral_case_irrel hr); eauto 6 with certnren].
  all: try solve [eapply (ren_neutral_case_empty hr); eauto 6 with certnren].
  all: try solve [eapply (ren_neutral_fix hr); eauto 6 with certnren].
  all: try solve [eapply (ren_neutral_red hr); eauto 6 with certnren].
  all: try solve [eapply (ren_spine_cons hr); eauto 6 with certnren].
  all: try solve [eapply (ren_args_ass hr); eauto 6 with certnren].
  all: try solve [eapply (ren_prims_cons hr); eauto 6 with certnren].
  all: try solve [eapply (ren_normal_prim_array hr); eauto 6 with certnren].
  all: try solve [eapply (ren_normal_prim_int hr); eauto 6 with certnren].
  all: try solve [eapply (ren_normal_prim_float hr); eauto 6 with certnren].
  all: try solve [eapply (ren_normal_prim_string hr); eauto 6 with certnren].
  all: try solve [eapply (ren_args_def hr); eauto 6 with certnren].
  all: try solve [eapply (ren_context_assum hr); eauto 6 with certnren].
  all: try solve [eapply (ren_context_def hr); eauto 6 with certnren].
  all: try solve [eapply (ren_branches_cons hr); eauto 6 with certnren].
  all: try solve [eapply (ren_mfix_cons hr); eauto 6 with certnren].
  1:{ (* dn_neutral_case *)
      eapply (ren_neutral_case hr).
      - exact d.
      - exact e.
      - exact t.
      - exact t0.
      - exact c0.
      - exact c1.
      - exact (IHh1 _ _ hr).
      - exact (IHh2 _ _ hr).
      - exact (IHh3 _ _ hr).
      - exact (IHh4 _ _ (nren_ctx_of hr h4)).
      - refine (IHh5 _ _ hr (case_side_wf_predicate c0) _
                  (Forall2_All2 _ _ (case_branch_wf_branches c1))).
        intros i cd hnth. split; [exact d|exact hnth].
      - exact (IHh6 _ _ hr).
      - exact (IHh7 _ _ hr).
      - exact (IHh8 _ _ hr).
      - exact e0.
      - exact y.
      - exact e1. }
  1:{ (* dn_neutral_case_irrel *)
      eapply (ren_neutral_case_irrel hr d).
      - exact (IHh1 _ _ (rename_case_data_nren hr d)).
      - exact (IHh2 _ _ (rename_case_data_nren hr d)).
      - exact e.
      - exact c0.
      - exact c1.
      - exact (IHh3 _ _ hr).
      - exact (IHh4 _ _ hr).
      - exact (IHh5 _ _ (nren_ctx_of hr h5)).
      - refine (IHh6 _ _ hr (case_side_wf_predicate c0) _ _).
        + intros i cd hnth. destruct i as [|i]; cbn in hnth.
          * injection hnth as e2. rw -e2. exact (ic_declared_constructor d).
          * rw nth_error_nil in hnth. discriminate hnth.
        + constructor; [exact (ic_wf_branch d)|constructor].
      - exact (IHh7 _ _ hr). }
  1:{ (* dn_context_def *)
      exact (ren_context_def (IHh1 _ _ hr) (IHh2 _ _ (nren_ctx_of hr h2))
               (IHh3 _ _ (nren_ctx_of hr h2))). }
  1:{ (* dn_branches_cons *)
      intros wfp hdc wfb.
      pose proof (hcd := hdc 0 cdecl eq_refl). rw Nat.add_0_r in hcd.
      pose proof (hw := all2_cons_inv wfb).
      assert (elen : #|br.(bcontext)|
        = #|(case_branch_type ci.(ci_ind) mdecl idecl p br
               (case_predicate_term ci mdecl idecl p) k cdecl).1|)
        by exact (case_branch_at_len (fst hw)).
      eapply (ren_branches_cons hcd wfp (fst hw)).
      - exact (IHh1 _ _ hr).
      - rw elen. exact (IHh2 _ _ (nren_ctx_of hr h2)).
      - rw elen. exact (IHh3 _ _ (nren_ctx_of_normal hr h3)).
      - refine (IHh4 _ _ hr wfp _ (snd hw)).
        intros i cd hnth. pose proof (hh := hdc (S i) cd hnth).
        rw Nat.add_succ_comm. exact hh. }
  Unshelve.
  (* the two irrelevant-match rules leave their renaming shelved *)
  all: try (rw rename_nat_literal_view;cbn [rename];apply dn_nat_literal).
  all: exact hr.
Defined.
End DerivationRename.

(* ===================================================================== *)
(** * Weakening: the renaming a context extension is                      *)
(* ===================================================================== *)

Section Weakening.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma lift_renaming_injective n : injective (lift_renaming n 0).
Proof. intros i j. rw /lift_renaming /=. lia. Qed.

(** A context extension IS a renaming, and the two components [urenaming]
    does not carry hold of it for the same reason: the declaration a variable
    resolves to is literally the one it resolved to before. *)
Lemma nren_weaken {Γ Ξ} : wf_local Σ (Γ ,,, Ξ) ->
  nren (Σ := Σ) Γ (Γ ,,, Ξ) (lift_renaming #|Ξ| 0).
Proof.
  intro wf. split; [split; [exact wf|]|split; [|split]].
  - pose proof (u := PCUICWeakeningConv.weakening_renaming_P xpredT Γ [] Ξ).
    cbn in u. exact u.
  - exact (lift_renaming_injective #|Ξ|).
  - intros i h. rw /lift_renaming /=.
    rw nth_error_app_ge; [lia|].
    replace (#|Ξ| + i - #|Ξ|) with i by lia. exact h.
  - intro i. rw /lift_renaming /=.
    rw nth_error_app_ge; [lia|].
    replace (#|Ξ| + i - #|Ξ|) with i by lia. reflexivity.
Qed.

Lemma deep_type_lift {Γ Ξ A nA s} : wf_local Σ (Γ ,,, Ξ) ->
  deep_type Σ Γ A nA s ->
  deep_type Σ (Γ ,,, Ξ) (lift0 #|Ξ| A)
    (rename_nf (lift_renaming #|Ξ| 0) nA) s.
Proof.
  intros wf h. rw /deep_type lift_rename.
  exact (certified_derivation_rename h _ _ (nren_weaken wf)).
Qed.

Lemma whred_lift {Γ Ξ t u} : wf_local Σ (Γ ,,, Ξ) ->
  whred Σ Γ t u -> whred Σ (Γ ,,, Ξ) (lift0 #|Ξ| t) (lift0 #|Ξ| u).
Proof.
  intros wf h. rw /whred !lift_rename.
  exact (certified_derivation_rename h _ _ (nren_weaken wf)).
Qed.

(** The one-declaration case: what a binding congruence of the completeness
    proof asks for, since it compares two bodies under one new binder. *)
Corollary whred_lift1 {Γ dd t u} : wf_local Σ (Γ ,, dd) ->
  whred Σ Γ t u -> whred Σ (Γ ,, dd) (lift0 1 t) (lift0 1 u).
Proof. exact (@whred_lift Γ [dd] t u). Qed.

Corollary deep_type_lift1 {Γ dd A nA s} : wf_local Σ (Γ ,, dd) ->
  deep_type Σ Γ A nA s ->
  deep_type Σ (Γ ,, dd) (lift0 1 A)
    (rename_nf (lift_renaming 1 0) nA) s.
Proof. exact (@deep_type_lift Γ [dd] A nA s). Qed.

End Weakening.

End AbstractPositivity.

Set Default Goal Selector "!".
