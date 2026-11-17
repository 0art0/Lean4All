(* Distributed under the terms of the MIT license. *)
(** * Inference with abstraction and pattern matching (run 15, decision K')

    [mvp_infer_x lk oki ws Γ t] extends the syntax-directed inference of
    [NestedMvpInfer] with [tLambda] and [tCase] (and, at the inner layer,
    [tApp]).  It is decidable and fuel-free: both layers are structural on
    the term; the computed terms of a match (its predicate context, the
    branch contexts and the branch types) are checked by the inner layer
    [mvp_infer_l], which never recurses into a computed term.

    Sorts written as terms are accepted through the oracle [ws] ([ws s]
    must imply [wf_sort Σ s]), so soundness asks for no [wf_universes]
    hypothesis: this is what lets the computed terms be checked.

    Restrictions of the [tCase] arm, each enforced by the computation:
    - the predicate and branch contexts are assumption-only (no let-in);
    - the result type is the single head β-reduct of [case_type], and each
      branch type is the single head β-reduct of its [case_branch_type]:
      in practice the inductive has no indices (the motive is applied to
      the scrutinee alone);
    - the parameters, the predicate context, the branch contexts and the
      branch types are typed by the inner layer (no nested match in them);
    - the scrutinee, the return type and the branch bodies are typed by
      the full layer.

    [mvp_infer_x_sound] turns a successful inference into a typing
    derivation in ANY well-formed context. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec Environment EnvironmentTyping Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICWfUniverses PCUICEquality.
From MetaRocq.PCUIC Require Import PCUICAnnotatedSpine PCUICUnivSubst.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpInfer.
Set Default Goal Selector "!".

Section InferX.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool)
  (ws : sort -> bool).

(** Inner layer: no match. *)
Fixpoint mvp_infer_l (Γ : context) (t : term) {struct t} : option term :=
  match t with
  | tRel n => option_map (fun d => lift0 (S n) d.(decl_type)) (nth_error Γ n)
  | tSort s => if ws s then Some (tSort (Sort.super s)) else None
  | tProd na s1 s2 A B =>
    if relevance_of_sort s1 == binder_relevance na then
      match mvp_infer_l Γ A, mvp_infer_l (Γ ,, vass na s1 A) B with
      | Some (tSort s1'), Some (tSort s2') =>
        if (s1' == s1) && (s2' == s2) then Some (tSort (Sort.sort_of_product s1 s2)) else None
      | _, _ => None
      end
    else None
  | tLambda na s1 s2 A B b =>
    if relevance_of_sort s1 == binder_relevance na then
      match mvp_infer_l Γ A, mvp_infer_l (Γ ,, vass na s1 A) B, mvp_infer_l (Γ ,, vass na s1 A) b with
      | Some (tSort s1'), Some (tSort s2'), Some B' =>
        if (s1' == s1) && (s2' == s2) && (B' == B) then Some (tProd na s1 s2 A B) else None
      | _, _, _ => None
      end
    else None
  | tApp na sA sB A B f u =>
    if relevance_of_sort sA == binder_relevance na then
      match mvp_infer_l Γ A, mvp_infer_l (Γ ,, vass na sA A) B, mvp_infer_l Γ f, mvp_infer_l Γ u with
      | Some (tSort s1'), Some (tSort s2'), Some F, Some U =>
        if (s1' == sA) && (s2' == sB) && (F == tProd na sA sB A B) && (U == A)
        then Some (B {0 := u}) else None
      | _, _, _, _ => None
      end
    else None
  | tConst c u =>
    match lk c with
    | Some (ConstantDecl cb) => if oki cb.(cst_universes) u then Some (subst_instance u cb.(cst_type)) else None
    | _ => None
    end
  | tInd ind u args =>
    match lk ind.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        let fix inst (l : list term) (Δ : context) {struct l} : bool :=
          match l, Δ with
          | [], [] => true
          | a :: l', d :: Δ' =>
            match d.(decl_body), mvp_infer_l Γ a with
            | None, Some T => (T == d.(decl_type)) && inst l' (subst_telescope [a] 0 Δ')
            | _, _ => false
            end
          | _, _ => false
          end in
        if oki mdecl.(ind_universes) u && inst args (List.rev (ind_telescope mdecl idecl u))
        then Some (tSort (subst_instance_sort u idecl.(ind_sort))) else None
      | None => None
      end
    | _ => None
    end
  | tConstruct ind c u args =>
    match lk ind.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl =>
        match nth_error idecl.(ind_ctors) c with
        | Some cdecl =>
          let fix inst (l : list term) (Δ : context) {struct l} : bool :=
            match l, Δ with
            | [], [] => true
            | a :: l', d :: Δ' =>
              match d.(decl_body), mvp_infer_l Γ a with
              | None, Some T => (T == d.(decl_type)) && inst l' (subst_telescope [a] 0 Δ')
              | _, _ => false
              end
            | _, _ => false
            end in
          if oki mdecl.(ind_universes) u && inst args (List.rev (cstr_telescope ind mdecl cdecl u))
          then Some (cstr_node_type ind mdecl cdecl u args) else None
        | None => None
        end
      | None => None
      end
    | _ => None
    end
  | _ => None
  end.

Definition mvp_check_l Γ t T : bool :=
  match mvp_infer_l Γ t with Some T' => T' == T | None => false end.

(** Instantiation of an assumption telescope, by the inner layer. *)
Fixpoint mvp_inst_l (Γ : context) (l : list term) (Δ : context) {struct l} : bool :=
  match l, Δ with
  | [], [] => true
  | a :: l', d :: Δ' =>
    match d.(decl_body) with
    | None => mvp_check_l Γ a d.(decl_type) && mvp_inst_l Γ l' (subst_telescope [a] 0 Δ')
    | Some _ => false
    end
  | _, _ => false
  end.

(** Well-formedness of an assumption-only extension [Δ] of [Γ]. *)
Fixpoint mvp_wfctx_l (Γ Δ : context) {struct Δ} : bool :=
  match Δ with
  | [] => true
  | d :: Δ' =>
    mvp_wfctx_l Γ Δ' &&
    match d.(decl_body) with
    | None => (relevance_of_sort d.(decl_sort) == binder_relevance d.(decl_name))
              && mvp_check_l (Γ ,,, Δ') d.(decl_type) (tSort d.(decl_sort))
    | Some _ => false
    end
  end.

(** Boolean [eq_context_upto_names]. *)
Definition mvp_eqdecl (d d' : context_decl) : bool :=
  (binder_relevance d.(decl_name) == binder_relevance d'.(decl_name))
  && (d.(decl_body) == d'.(decl_body)) && (d.(decl_type) == d'.(decl_type))
  && (d.(decl_sort) == d'.(decl_sort)).

Fixpoint mvp_eqnames (Γ Δ : context) {struct Γ} : bool :=
  match Γ, Δ with
  | [], [] => true
  | d :: Γ', d' :: Δ' => mvp_eqdecl d d' && mvp_eqnames Γ' Δ'
  | _, _ => false
  end.

(** The side conditions of [type_Case] that do not mention the return type,
    the scrutinee or the branches. *)
Definition mvp_case_side (Γ : context) (ci : case_info) (p : predicate term)
  (mdecl : mutual_inductive_body) (idecl : one_inductive_body) : bool :=
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  (ind_npars mdecl == ci_npar ci) && wf_predicateb mdecl idecl p
  && oki (ind_universes mdecl) p.(puinst) && mvp_wfctx_l Γ predctx
  && mvp_eqnames p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl)
  && is_allowed_ind_elimination idecl.(ind_kelim) p.(psort)
  && (relevance_of_sort p.(psort) == ci.(ci_relevance))
  && mvp_inst_l Γ (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope mdecl idecl p.(puinst)))
  && negb (isCoFinite (ind_finite mdecl)) && negb (eta_record idecl).

(** The computed part of a branch: the name check, the context, and the
    sort of the branch type; [Some R] is the reduct the body must have. *)
Definition mvp_branch_pre (Γ : context) (ci : case_info) (p : predicate term)
  (mdecl : mutual_inductive_body) (idecl : one_inductive_body) (ptm : term)
  (i : nat) (cdecl : constructor_body) (br : branch term) : option (context * term) :=
  let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
  if mvp_eqnames br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)
     && mvp_wfctx_l Γ brctxty.1
     && mvp_check_l (Γ ,,, brctxty.1) brctxty.2 (tSort p.(psort))
  then option_map (fun R => (brctxty.1, R)) (mvp_nbeta brctxty.2) else None.

(** Outer layer. *)
Fixpoint mvp_infer_x (Γ : context) (t : term) {struct t} : option term :=
  match t with
  | tLambda na s1 s2 A B b =>
    if relevance_of_sort s1 == binder_relevance na then
      match mvp_infer_x Γ A, mvp_infer_x (Γ ,, vass na s1 A) B, mvp_infer_x (Γ ,, vass na s1 A) b with
      | Some (tSort s1'), Some (tSort s2'), Some B' =>
        if (s1' == s1) && (s2' == s2) && (B' == B) then Some (tProd na s1 s2 A B) else None
      | _, _, _ => None
      end
    else None
  | tCase ci p c brs =>
    match lk (inductive_mind ci.(ci_ind)) with
    | Some (InductiveDecl mdecl) =>
      match nth_error (ind_bodies mdecl) (inductive_ind ci.(ci_ind)) with
      | Some idecl =>
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        let fix brs_ok (i : nat) (ctors : list constructor_body) (brs : list (branch term)) {struct brs} : bool :=
          match ctors, brs with
          | [], [] => true
          | cdecl :: ctors', br :: brs' =>
            match mvp_branch_pre Γ ci p mdecl idecl ptm i cdecl br with
            | Some (bctx, R) =>
              match mvp_infer_x (Γ ,,, bctx) br.(bbody) with
              | Some R' => (R' == R) && brs_ok (S i) ctors' brs'
              | None => false
              end
            | None => false
            end
          | _, _ => false
          end in
        let ret_ok := match mvp_infer_x (Γ ,,, predctx) p.(preturn) with
                      | Some T => T == tSort p.(psort) | None => false end in
        let scr_ok := match mvp_infer_x Γ c with
                      | Some T => T == tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))
                      | None => false end in
        if mvp_case_side Γ ci p mdecl idecl && ret_ok && scr_ok
           && wf_branchesb idecl brs && brs_ok 0 idecl.(ind_ctors) brs
        then mvp_nbeta (case_type predctx p p.(pindices) c) else None
      | None => None
      end
    | _ => None
    end
  | _ => mvp_infer_l Γ t
  end.

(** Run 16: [mvp_infer_x] with applications whose head is inferred by the
    outer layer (a lambda or a match applied to an argument).  A separate
    function: [mvp_infer_x] and the gates using it are unchanged. *)
Fixpoint mvp_infer_xa (Γ : context) (t : term) {struct t} : option term :=
  match t with
  | tLambda na s1 s2 A B b =>
    if relevance_of_sort s1 == binder_relevance na then
      match mvp_infer_xa Γ A, mvp_infer_xa (Γ ,, vass na s1 A) B, mvp_infer_xa (Γ ,, vass na s1 A) b with
      | Some (tSort s1'), Some (tSort s2'), Some B' =>
        if (s1' == s1) && (s2' == s2) && (B' == B) then Some (tProd na s1 s2 A B) else None
      | _, _, _ => None
      end
    else None
  | tApp na sA sB A B f u =>
    if relevance_of_sort sA == binder_relevance na then
      match mvp_infer_xa Γ A, mvp_infer_xa (Γ ,, vass na sA A) B, mvp_infer_xa Γ f, mvp_infer_xa Γ u with
      | Some (tSort s1'), Some (tSort s2'), Some F, Some U =>
        if (s1' == sA) && (s2' == sB) && (F == tProd na sA sB A B) && (U == A)
        then Some (B {0 := u}) else None
      | _, _, _, _ => None
      end
    else None
  | tCase ci p c brs =>
    match lk (inductive_mind ci.(ci_ind)) with
    | Some (InductiveDecl mdecl) =>
      match nth_error (ind_bodies mdecl) (inductive_ind ci.(ci_ind)) with
      | Some idecl =>
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        let ptm := case_motive predctx p in
        let fix brs_ok (i : nat) (ctors : list constructor_body) (brs : list (branch term)) {struct brs} : bool :=
          match ctors, brs with
          | [], [] => true
          | cdecl :: ctors', br :: brs' =>
            match mvp_branch_pre Γ ci p mdecl idecl ptm i cdecl br with
            | Some (bctx, R) =>
              match mvp_infer_xa (Γ ,,, bctx) br.(bbody) with
              | Some R' => (R' == R) && brs_ok (S i) ctors' brs'
              | None => false
              end
            | None => false
            end
          | _, _ => false
          end in
        let ret_ok := match mvp_infer_xa (Γ ,,, predctx) p.(preturn) with
                      | Some T => T == tSort p.(psort) | None => false end in
        let scr_ok := match mvp_infer_xa Γ c with
                      | Some T => T == tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))
                      | None => false end in
        if mvp_case_side Γ ci p mdecl idecl && ret_ok && scr_ok
           && wf_branchesb idecl brs && brs_ok 0 idecl.(ind_ctors) brs
        then mvp_nbeta (case_type predctx p p.(pindices) c) else None
      | None => None
      end
    | _ => None
    end
  | _ => mvp_infer_l Γ t
  end.

Definition mvp_check_x Γ t T : bool :=
  match mvp_infer_x Γ t with Some T' => T' == T | None => false end.

Ltac mvp_eqbs h := repeat lazymatch type of h with
  | context [?a == ?b] => let e := fresh "e" in destruct (a == b) eqn:e; [apply eqb_eq in e; try subst|]; cbn [andb] in h
  end; try discriminate.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> consistent_instance_ext Σ ud u)
  (hws : forall s, ws s -> wf_sort Σ s).

#[local] Arguments mvp_check_l : simpl never.
#[local] Arguments mvp_branch_pre : simpl never.
#[local] Arguments mvp_case_side : simpl never.
#[local] Arguments mvp_infer_l : simpl never.

Lemma mvp_lk_declared ind mdecl idecl :
  lk (inductive_mind ind) = Some (InductiveDecl mdecl) ->
  nth_error (ind_bodies mdecl) (inductive_ind ind) = Some idecl ->
  declared_inductive Σ ind mdecl idecl.
Proof.
  intros hl hb. split; [|exact hb]. apply lookup_global_Some_if_In.
  have e := hlk (inductive_mind ind). rw /lookup_env in e. rw -e. exact hl.
Qed.

Lemma mvp_vass_typing Γ (na : aname) A s :
  relevance_of_sort s = binder_relevance na -> Σ ;;; Γ |- A : tSort s ->
  lift_typing typing Σ Γ (j_vass_s na A s).
Proof.
  intros er tA. split; [exact tt|]. exists s. split; [exact tA|]. constructor. split; [reflexivity|exact er].
Qed.

Theorem mvp_infer_l_sound t : forall Γ T, mvp_infer_l Γ t = Some T -> wf_local Σ Γ -> Σ ;;; Γ |- t : T.
Proof.
  induction t using term_forall_list_ind; intros Γ T hi hw; rw /mvp_infer_l -/mvp_infer_l in hi; try discriminate.
  - destruct (nth_error Γ n) as [d|] eqn:hn; cbn in hi; [|discriminate].
    injection hi as <-. exact (type_Rel _ _ _ _ hw hn).
  - destruct (ws s) eqn:h; [|discriminate]. injection hi as <-. apply type_Sort; [exact hw|exact (hws _ h)].
  - lazymatch goal with |- _ ;;; _ |- tProd ?n ?a ?b ?A ?B : _ =>
      rename n into na; rename a into s1; rename b into s2; rename A into t1; rename B into t2 end.
    destruct (relevance_of_sort s1 == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_l Γ t1) as [[]|] eqn:hA; try discriminate.
    destruct (mvp_infer_l (Γ ,, vass na s1 t1) t2) as [[]|] eqn:hB; try discriminate.
    mvp_eqbs hi. injection hi as <-.
    have lA := mvp_vass_typing _ _ _ _ er (IHt1 _ _ hA hw).
    apply type_Prod; [exact lA|]. apply IHt2; [exact hB|]. apply All_local_env_snoc; [exact hw|exact lA].
  - lazymatch goal with |- _ ;;; _ |- tLambda ?n ?a ?b ?A ?B ?c : _ =>
      rename n into na; rename a into s1; rename b into s2; rename A into t1; rename B into t2; rename c into t3 end.
    destruct (relevance_of_sort s1 == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_l Γ t1) as [[]|] eqn:hA; try discriminate.
    destruct (mvp_infer_l (Γ ,, vass na s1 t1) t2) as [[]|] eqn:hB; try discriminate.
    destruct (mvp_infer_l (Γ ,, vass na s1 t1) t3) as [Tb|] eqn:hb; try discriminate.
    mvp_eqbs hi. injection hi as <-.
    have lA := mvp_vass_typing _ _ _ _ er (IHt1 _ _ hA hw).
    have hw' : wf_local Σ (Γ ,, vass na s1 t1) by (apply All_local_env_snoc; [exact hw|exact lA]).
    apply type_Lambda; [exact lA|exact (IHt2 _ _ hB hw')|exact (IHt3 _ _ hb hw')].
  - lazymatch goal with |- _ ;;; _ |- tApp ?n ?a ?b ?A ?B ?f ?u : _ =>
      rename n into na; rename a into s1; rename b into s2; rename A into t1; rename B into t2;
      rename f into t3; rename u into t4 end.
    destruct (relevance_of_sort s1 == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_l Γ t1) as [[]|] eqn:hA; try discriminate.
    destruct (mvp_infer_l (Γ ,, vass na s1 t1) t2) as [[]|] eqn:hB; try discriminate.
    destruct (mvp_infer_l Γ t3) as [F|] eqn:hf; try discriminate.
    destruct (mvp_infer_l Γ t4) as [U|] eqn:hu; try discriminate.
    mvp_eqbs hi. injection hi as <-.
    have lA := mvp_vass_typing _ _ _ _ er (IHt1 _ _ hA hw).
    have hw' : wf_local Σ (Γ ,, vass na s1 t1) by (apply All_local_env_snoc; [exact hw|exact lA]).
    eapply type_App; [exact lA|exact (IHt2 _ _ hB hw')|exact (IHt3 _ _ hf hw)|exact (IHt4 _ _ hu hw)].
  - lazymatch goal with |- _ ;;; _ |- tConst ?c _ : _ => rename c into kc end.
    destruct (lk kc) as [[cb|]|] eqn:hl; try discriminate.
    destruct (oki (cst_universes cb) u) eqn:ho; [|discriminate]. injection hi as <-.
    apply type_Const; [exact hw| |exact (hoki _ _ ho)].
    apply lookup_global_Some_if_In. have e := hlk kc. rw /lookup_env in e. rw -e. exact hl.
  - lazymatch goal with |- _ ;;; _ |- tInd ?i ?v ?l : _ => rename i into ind; rename v into u; rename l into args end.
    destruct (lk (inductive_mind ind)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
    set (inst := fix inst (l : list term) (Δ : context) {struct l} : bool := _) in hi.
    destruct (oki (ind_universes mdecl) u) eqn:ho; [|discriminate]. cbn in hi.
    destruct (inst args _) eqn:hin; [|discriminate]. injection hi as <-.
    refine (type_Ind _ _ _ _ _ mdecl idecl hw (mvp_lk_declared _ _ _ hl hb) (hoki _ _ ho) _).
    move: hin. generalize (List.rev (ind_telescope mdecl idecl u)) as Δ.
    clear -X hw. induction X as [|a l ha hl IH]; intros Δ hin.
    + destruct Δ; [constructor|discriminate].
    + destruct Δ as [|d Δ]; [discriminate|]. cbn in hin.
      destruct d as [na [b|] ty s]; cbn in hin; [discriminate|].
      destruct (mvp_infer_l Γ a) as [Ta|] eqn:ha'; [|discriminate].
      destruct (Ta == ty) eqn:e; [|discriminate]. apply eqb_eq in e. subst Ta. cbn in hin.
      constructor; [exact (ha _ _ ha' hw)|exact (IH _ hin)].
  - lazymatch goal with |- _ ;;; _ |- tConstruct ?i ?k ?v ?l : _ =>
      rename i into ind; rename k into c; rename v into u; rename l into args end.
    destruct (lk (inductive_mind ind)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
    destruct (nth_error (ind_ctors idecl) c) as [cdecl|] eqn:hc; [|discriminate].
    set (inst := fix inst (l : list term) (Δ : context) {struct l} : bool := _) in hi.
    destruct (oki (ind_universes mdecl) u) eqn:ho; [|discriminate]. cbn in hi.
    destruct (inst args _) eqn:hin; [|discriminate]. injection hi as <-.
    refine (type_Construct _ _ _ _ _ _ mdecl idecl cdecl hw (conj (mvp_lk_declared _ _ _ hl hb) hc) (hoki _ _ ho) _).
    move: hin. generalize (List.rev (cstr_telescope ind mdecl cdecl u)) as Δ.
    clear -X hw. induction X as [|a l ha hl IH]; intros Δ hin.
    + destruct Δ; [constructor|discriminate].
    + destruct Δ as [|d Δ]; [discriminate|]. cbn in hin.
      destruct d as [na [b|] ty s]; cbn in hin; [discriminate|].
      destruct (mvp_infer_l Γ a) as [Ta|] eqn:ha'; [|discriminate].
      destruct (Ta == ty) eqn:e; [|discriminate]. apply eqb_eq in e. subst Ta. cbn in hin.
      constructor; [exact (ha _ _ ha' hw)|exact (IH _ hin)].
Qed.

Corollary mvp_check_l_sound Γ t T : mvp_check_l Γ t T -> wf_local Σ Γ -> Σ ;;; Γ |- t : T.
Proof.
  rw /mvp_check_l. destruct (mvp_infer_l Γ t) as [T'|] eqn:h; [|discriminate]. intros e. apply eqb_eq in e. subst T'.
  exact (mvp_infer_l_sound t Γ _ h).
Qed.

Lemma mvp_inst_l_sound Γ l : forall Δ, wf_local Σ Γ -> mvp_inst_l Γ l Δ -> ctx_inst (typing Σ) Γ l Δ.
Proof.
  induction l as [|a l IH]; intros [|[na [b|] ty s] Δ] hw h; cbn in h; try discriminate.
  - constructor.
  - move/andP: h => [ha hl]. constructor; [exact (mvp_check_l_sound _ _ _ ha hw)|exact (IH _ hw hl)].
Qed.

Lemma mvp_wfctx_l_sound Γ Δ : wf_local Σ Γ -> mvp_wfctx_l Γ Δ -> wf_local Σ (Γ ,,, Δ).
Proof.
  intros hw. induction Δ as [|[na [b|] ty s] Δ IH]; cbn; intros h; [exact hw| |].
  - move/andP: h => [_ h]. discriminate.
  - move/andP: h => [h1 /andP[er ht]]. apply eqb_eq in er.
    have hw' := IH h1.
    apply All_local_env_snoc; [exact hw'|]. exact (mvp_vass_typing _ _ _ _ er (mvp_check_l_sound _ _ _ ht hw')).
Qed.

Lemma mvp_eqnames_sound Γ : forall Δ, mvp_eqnames Γ Δ -> eq_context_upto_names Γ Δ.
Proof.
  induction Γ as [|d Γ IH]; intros [|d' Δ] h; cbn in h; try discriminate; [constructor|].
  move/andP: h => [hd hl]. constructor; [|exact (IH _ hl)].
  move: hd. rw /mvp_eqdecl. destruct d as [na b ty s], d' as [na' b' ty' s']; cbn.
  intros h. mvp_eqbs h. destruct b' as [b'|].
  - apply compare_vdef. exact e.
  - apply compare_vass. exact e.
Qed.

Lemma mvp_case_side_sound Γ ci p mdecl idecl : mvp_case_side Γ ci p mdecl idecl -> wf_local Σ Γ ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) mdecl idecl p.(pindices)
    (case_predicate_context ci.(ci_ind) mdecl idecl p).
Proof.
  rw /mvp_case_side. intros h hw.
  move: h => /andP[/andP[/andP[/andP[/andP[/andP[/andP[/andP[/andP[h1 h2] h3] h4] h5] h6] h7] h8] h9] h10].
  constructor.
  - apply eqb_eq in h1. exact h1.
  - move: h2. case: wf_predicateP => //.
  - exact (hoki _ _ h3).
  - exact (mvp_wfctx_l_sound _ _ hw h4).
  - exact (mvp_eqnames_sound _ _ h5).
  - exact h6.
  - apply eqb_eq in h7. exact h7.
  - exact (mvp_inst_l_sound _ _ _ hw h8).
  - exact (negbTE h9).
  - exact (negbTE h10).
  - reflexivity.
  - reflexivity.
Qed.

Lemma mvp_branch_pre_sound Γ ci p mdecl idecl ptm i cdecl br bctx R :
  mvp_branch_pre Γ ci p mdecl idecl ptm i cdecl br = Some (bctx, R) -> wf_local Σ Γ ->
  let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
  [× bctx = brctxty.1, eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl),
     wf_local Σ (Γ ,,, brctxty.1), Σ ;;; Γ ,,, brctxty.1 |- brctxty.2 : tSort p.(psort) &
     convSpec0 typing Σ (Γ ,,, brctxty.1) brctxty.2 R (tSort p.(psort))].
Proof.
  intros h hw. cbv zeta. rw /mvp_branch_pre in h. cbv zeta in h.
  destruct (mvp_eqnames _ _) eqn:h1; [|discriminate].
  destruct (mvp_wfctx_l _ _) eqn:h2; [|discriminate].
  destruct (mvp_check_l _ _ _) eqn:h3; [|discriminate]. cbn in h.
  destruct (mvp_nbeta _) as [R0|] eqn:hb; [|discriminate]. cbn in h. injection h as <- <-.
  have hw' := mvp_wfctx_l_sound _ _ hw h2.
  have ts := mvp_check_l_sound _ _ _ h3 hw'.
  split; [reflexivity|exact (mvp_eqnames_sound _ _ h1)|exact hw'|exact ts|].
  exact (mvp_nbeta_sound Σ wfΣ _ _ _ _ ts hb).
Qed.

Theorem mvp_infer_x_sound t : forall Γ T, mvp_infer_x Γ t = Some T -> wf_local Σ Γ -> Σ ;;; Γ |- t : T.
Proof.
  induction t using term_forall_list_ind; intros Γ T hi hw;
    try solve [lazymatch goal with |- _ ;;; _ |- ?t : _ =>
      change (mvp_infer_l Γ t = Some T) in hi; exact (mvp_infer_l_sound _ _ _ hi hw) end].
  - lazymatch goal with |- _ ;;; _ |- tLambda ?n ?a ?b ?A ?B ?c : _ =>
      rename n into na; rename a into s1; rename b into s2; rename A into t1; rename B into t2; rename c into t3 end.
    cbn [mvp_infer_x] in hi.
    destruct (relevance_of_sort s1 == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_x Γ t1) as [[]|] eqn:hA; try discriminate.
    destruct (mvp_infer_x (Γ ,, vass na s1 t1) t2) as [[]|] eqn:hB; try discriminate.
    destruct (mvp_infer_x (Γ ,, vass na s1 t1) t3) as [Tb|] eqn:hb; try discriminate.
    mvp_eqbs hi. injection hi as <-.
    have lA := mvp_vass_typing _ _ _ _ er (IHt1 _ _ hA hw).
    have hw' : wf_local Σ (Γ ,, vass na s1 t1) by (apply All_local_env_snoc; [exact hw|exact lA]).
    apply type_Lambda; [exact lA|exact (IHt2 _ _ hB hw')|exact (IHt3 _ _ hb hw')].
  - lazymatch goal with |- _ ;;; _ |- tCase ?a ?b ?c ?d : _ =>
      rename a into ci; rename b into p; rename c into scr; rename d into brs end.
    lazymatch goal with h : tCasePredProp _ _ _ |- _ => destruct h as (_ & _ & _ & IHret) end.
    lazymatch goal with h : tCaseBrsProp _ _ |- _ => rename h into IHbrs end.
    cbn [mvp_infer_x] in hi.
    destruct (lk (inductive_mind (ci_ind ci))) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind (ci_ind ci))) as [idecl|] eqn:hb; [|discriminate].
    have decl := mvp_lk_declared _ _ _ hl hb.
    set (brs_ok := fix brs_ok (i : nat) (ctors : list constructor_body) (brs : list (branch term)) {struct brs} : bool := _) in hi.
    destruct (mvp_case_side Γ ci p mdecl idecl) eqn:hside; cbn [andb] in hi; [|discriminate].
    destruct (mvp_infer_x (Γ ,,, case_predicate_context (ci_ind ci) mdecl idecl p) (preturn p)) as [Tr|] eqn:hr; [|discriminate].
    destruct (Tr == tSort (psort p)) eqn:er; cbn [andb] in hi; [|discriminate]. apply eqb_eq in er. subst Tr.
    destruct (mvp_infer_x Γ scr) as [Tc|] eqn:hc; [|discriminate].
    destruct (Tc == _) eqn:ec; cbn [andb] in hi; [|discriminate]. apply eqb_eq in ec. subst Tc.
    destruct (wf_branchesb idecl brs) eqn:hwb; cbn [andb] in hi; [|discriminate].
    destruct (brs_ok 0 (ind_ctors idecl) brs) eqn:hbo; cbn [andb] in hi; [|discriminate].
    have side := mvp_case_side_sound _ _ _ _ _ hside hw.
    have tret := IHret _ _ hr ltac:(destruct side; assumption).
    have tc := IHt _ _ hc hw.
    pose proof (case_type_sorting (wfΣ := wfΣ) decl tret side tc) as tct.
    have brty : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) mdecl idecl
      (case_motive (case_predicate_context (ci_ind ci) mdecl idecl p) p) brs.
    { constructor; [move: hwb; case: wf_branchesP => //|].
      move: hbo. generalize 0 (ind_ctors idecl). clear -IHbrs hw wfΣ hlk hoki hws pc pst gcc.
      induction IHbrs as [|br brs' [_ IHb] _ IH]; intros i [|cdecl ctors] h; cbn in h; try discriminate.
      - constructor.
      - destruct (mvp_branch_pre Γ ci p mdecl idecl _ i cdecl br) as [[bctx R]|] eqn:hp; [|discriminate].
        destruct (mvp_infer_x (Γ ,,, bctx) (bbody br)) as [R'|] eqn:hR; [|discriminate].
        move/andP: h => [eR h]. apply eqb_eq in eR. subst R'.
        have [eb hn hw' ts hconv] := mvp_branch_pre_sound _ _ _ _ _ _ _ _ _ _ _ hp hw. subst bctx.
        constructor; [|exact (IH _ _ h)].
        split; [exact hn|]. split; [exact hw'|]. split; [|exact ts].
        eapply type_Conv; [exact (IHb _ _ hR hw')|exact ts|]. eapply conv_Sym. exact hconv. }
    have tC := type_Case _ _ _ _ _ _ _ _ _ _ decl tret tc (case_side_conditions_c_of side) (case_branch_typing_c_of brty) tct.
    eapply type_Conv; [exact tC| |eapply mvp_nbeta_sound; [exact wfΣ|exact tct|exact hi]].
    exact (mvp_nred_typed lk Σ wfΣ (mvp_lk_weak lk _ hlk) nc_beta _ _ _ _ tct hi).
Qed.

Theorem mvp_infer_xa_sound t : forall Γ T, mvp_infer_xa Γ t = Some T -> wf_local Σ Γ -> Σ ;;; Γ |- t : T.
Proof.
  induction t using term_forall_list_ind; intros Γ T hi hw;
    try solve [lazymatch goal with |- _ ;;; _ |- ?t : _ =>
      change (mvp_infer_l Γ t = Some T) in hi; exact (mvp_infer_l_sound _ _ _ hi hw) end].
  - lazymatch goal with |- _ ;;; _ |- tLambda ?n ?a ?b ?A ?B ?c : _ =>
      rename n into na; rename a into s1; rename b into s2; rename A into t1; rename B into t2; rename c into t3 end.
    cbn [mvp_infer_xa] in hi.
    destruct (relevance_of_sort s1 == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_xa Γ t1) as [[]|] eqn:hA; try discriminate.
    destruct (mvp_infer_xa (Γ ,, vass na s1 t1) t2) as [[]|] eqn:hB; try discriminate.
    destruct (mvp_infer_xa (Γ ,, vass na s1 t1) t3) as [Tb|] eqn:hb; try discriminate.
    mvp_eqbs hi. injection hi as <-.
    have lA := mvp_vass_typing _ _ _ _ er (IHt1 _ _ hA hw).
    have hw' : wf_local Σ (Γ ,, vass na s1 t1) by (apply All_local_env_snoc; [exact hw|exact lA]).
    apply type_Lambda; [exact lA|exact (IHt2 _ _ hB hw')|exact (IHt3 _ _ hb hw')].
  - lazymatch goal with |- _ ;;; _ |- tApp ?n ?a ?b ?A ?B ?f ?u : _ =>
      rename n into na; rename a into s1; rename b into s2; rename A into t1; rename B into t2;
      rename f into t3; rename u into t4 end.
    cbn [mvp_infer_xa] in hi.
    destruct (relevance_of_sort s1 == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_xa Γ t1) as [[]|] eqn:hA; try discriminate.
    destruct (mvp_infer_xa (Γ ,, vass na s1 t1) t2) as [[]|] eqn:hB; try discriminate.
    destruct (mvp_infer_xa Γ t3) as [F|] eqn:hf; try discriminate.
    destruct (mvp_infer_xa Γ t4) as [U|] eqn:hu; try discriminate.
    mvp_eqbs hi. injection hi as <-.
    have lA := mvp_vass_typing _ _ _ _ er (IHt1 _ _ hA hw).
    have hw' : wf_local Σ (Γ ,, vass na s1 t1) by (apply All_local_env_snoc; [exact hw|exact lA]).
    eapply type_App; [exact lA|exact (IHt2 _ _ hB hw')|exact (IHt3 _ _ hf hw)|exact (IHt4 _ _ hu hw)].
  - lazymatch goal with |- _ ;;; _ |- tCase ?a ?b ?c ?d : _ =>
      rename a into ci; rename b into p; rename c into scr; rename d into brs end.
    lazymatch goal with h : tCasePredProp _ _ _ |- _ => destruct h as (_ & _ & _ & IHret) end.
    lazymatch goal with h : tCaseBrsProp _ _ |- _ => rename h into IHbrs end.
    cbn [mvp_infer_xa] in hi.
    destruct (lk (inductive_mind (ci_ind ci))) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind (ci_ind ci))) as [idecl|] eqn:hb; [|discriminate].
    have decl := mvp_lk_declared _ _ _ hl hb.
    set (brs_ok := fix brs_ok (i : nat) (ctors : list constructor_body) (brs : list (branch term)) {struct brs} : bool := _) in hi.
    destruct (mvp_case_side Γ ci p mdecl idecl) eqn:hside; cbn [andb] in hi; [|discriminate].
    destruct (mvp_infer_xa (Γ ,,, case_predicate_context (ci_ind ci) mdecl idecl p) (preturn p)) as [Tr|] eqn:hr; [|discriminate].
    destruct (Tr == tSort (psort p)) eqn:er; cbn [andb] in hi; [|discriminate]. apply eqb_eq in er. subst Tr.
    destruct (mvp_infer_xa Γ scr) as [Tc|] eqn:hc; [|discriminate].
    destruct (Tc == _) eqn:ec; cbn [andb] in hi; [|discriminate]. apply eqb_eq in ec. subst Tc.
    destruct (wf_branchesb idecl brs) eqn:hwb; cbn [andb] in hi; [|discriminate].
    destruct (brs_ok 0 (ind_ctors idecl) brs) eqn:hbo; cbn [andb] in hi; [|discriminate].
    have side := mvp_case_side_sound _ _ _ _ _ hside hw.
    have tret := IHret _ _ hr ltac:(destruct side; assumption).
    have tc := IHt _ _ hc hw.
    pose proof (case_type_sorting (wfΣ := wfΣ) decl tret side tc) as tct.
    have brty : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) mdecl idecl
      (case_motive (case_predicate_context (ci_ind ci) mdecl idecl p) p) brs.
    { constructor; [move: hwb; case: wf_branchesP => //|].
      move: hbo. generalize 0 (ind_ctors idecl). clear -IHbrs hw wfΣ hlk hoki hws pc pst gcc.
      induction IHbrs as [|br brs' [_ IHb] _ IH]; intros i [|cdecl ctors] h; cbn in h; try discriminate.
      - constructor.
      - destruct (mvp_branch_pre Γ ci p mdecl idecl _ i cdecl br) as [[bctx R]|] eqn:hp; [|discriminate].
        destruct (mvp_infer_xa (Γ ,,, bctx) (bbody br)) as [R'|] eqn:hR; [|discriminate].
        move/andP: h => [eR h]. apply eqb_eq in eR. subst R'.
        have [eb hn hw' ts hconv] := mvp_branch_pre_sound _ _ _ _ _ _ _ _ _ _ _ hp hw. subst bctx.
        constructor; [|exact (IH _ _ h)].
        split; [exact hn|]. split; [exact hw'|]. split; [|exact ts].
        eapply type_Conv; [exact (IHb _ _ hR hw')|exact ts|]. eapply conv_Sym. exact hconv. }
    have tC := type_Case _ _ _ _ _ _ _ _ _ _ decl tret tc (case_side_conditions_c_of side) (case_branch_typing_c_of brty) tct.
    eapply type_Conv; [exact tC| |eapply mvp_nbeta_sound; [exact wfΣ|exact tct|exact hi]].
    exact (mvp_nred_typed lk Σ wfΣ (mvp_lk_weak lk _ hlk) nc_beta _ _ _ _ tct hi).
Qed.

Corollary mvp_check_x_sound Γ t T : mvp_check_x Γ t T -> wf_local Σ Γ -> Σ ;;; Γ |- t : T.
Proof.
  rw /mvp_check_x. destruct (mvp_infer_x Γ t) as [T'|] eqn:h; [|discriminate]. intros e. apply eqb_eq in e. subst T'.
  exact (mvp_infer_x_sound t Γ _ h).
Qed.
End Sound.
End InferX.

(** ** Hole abstraction (run 15, K')

    [mvp_habs H k t] replaces, under [k] binders, every subterm equal to
    [lift0 k H] by the variable [tRel k] and shifts the other free
    variables at or above [k] by one: it is [lift 1 k] with a hook.  It is
    untrusted: the gate checks the round trip [subst [H] 0 (mvp_habs H 0 a)
    = a] syntactically, so no property of [mvp_habs] is ever used. *)
Fixpoint mvp_habs (H : term) (k : nat) (t : term) : term :=
  if t == lift0 k H then tRel k else
  match t with
  | tRel i => tRel (if Nat.leb k i then S i else i)
  | tEvar ev args => tEvar ev (List.map (mvp_habs H k) args)
  | tUp s s' A => tUp s s' (mvp_habs H k A)
  | tLambda na sA sB T C M =>
      tLambda na sA sB (mvp_habs H k T) (mvp_habs H (S k) C) (mvp_habs H (S k) M)
  | tApp na sA sB A B u v =>
      tApp na sA sB (mvp_habs H k A) (mvp_habs H (S k) B) (mvp_habs H k u) (mvp_habs H k v)
  | tProd na sA sB A B => tProd na sA sB (mvp_habs H k A) (mvp_habs H (S k) B)
  | tLetIn na sB b t b' T =>
      tLetIn na sB (mvp_habs H k b) (mvp_habs H k t) (mvp_habs H (S k) b') (mvp_habs H (S k) T)
  | tCase ind p c brs =>
    let p' := map_predicate_k id (mvp_habs H) k p in
    let brs' := map_branches_k (mvp_habs H) id k brs in
    tCase ind p' (mvp_habs H k c) brs'
  | tInd ind ui args => tInd ind ui (List.map (mvp_habs H k) args)
  | tConstruct ind c ui args => tConstruct ind c ui (List.map (mvp_habs H k) args)
  | tProj p ui pars s c => tProj p ui (List.map (mvp_habs H k) pars) s (mvp_habs H k c)
  | tFix mfix idx =>
    let k' := List.length mfix + k in
    tFix (List.map (map_def (mvp_habs H k) (mvp_habs H k')) mfix) idx
  | tCoFix mfix idx =>
    let k' := List.length mfix + k in
    tCoFix (List.map (map_def (mvp_habs H k) (mvp_habs H k')) mfix) idx
  | tPrim p => tPrim (map_prim (mvp_habs H k) p)
  | x => x
  end.

(** The hole binder: relevant, anonymous. *)
Definition mvp_hole_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.

Definition mvp_hole_decl (s : sort) : context_decl := vass mvp_hole_name (Sort.super s) (tSort s).

Lemma mvp_sort_free_closedu k s : mvp_sort_free s -> closedu k (tSort s).
Proof.
  destruct s as [| |u]; cbn; try done.
  intros h. move/LevelExprSet.for_all_spec: h => h.
  apply/LevelExprSet.for_all_spec. intros x hx. specialize (h x hx). cbn in h.
  destruct x as [l n]. cbn in *. move: h. case: eqb_spec => [-> _|]; [reflexivity|discriminate].
Qed.

Lemma mvp_super_relevant s : relevance_of_sort (Sort.super s) = Relevant.
Proof. by destruct s. Qed.

Section HoleSound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ) (lk : kername -> option global_decl)
  (hlk : forall k, lk k = lookup_env Σ.1 k).

Lemma mvp_sort_free_wf_sort s : mvp_sort_free s -> wf_sort Σ s.
Proof. intros h. apply/wf_sort_reflect. exact (mvp_sort_free_wf Σ s h). Qed.

(** A term checked by [mvp_check_x] (closed sorts, monomorphic instances)
    under one hole variable of type [Type_s] is typed there. *)
Lemma mvp_check_x_hole_sound Γ s t T : mvp_sort_free s -> wf_local Σ Γ ->
  mvp_check_x lk mvp_mono_inst mvp_sort_free (Γ ,, mvp_hole_decl s) t T ->
  Σ ;;; Γ ,, mvp_hole_decl s |- t : T.
Proof.
  intros hs hw hc. apply (mvp_check_x_sound lk mvp_mono_inst mvp_sort_free Σ wfΣ hlk (mvp_mono_inst_sound Σ)
    mvp_sort_free_wf_sort); [exact hc|].
  apply localenv_cons_abs; [exact hw|]. apply mvp_vass_typing; [exact (mvp_super_relevant s)|].
  apply type_Sort; [exact hw|exact (mvp_sort_free_wf_sort s hs)].
Qed.
(** Run 16: the same for [mvp_infer_xa] (any inferred type). *)
Lemma mvp_infer_xa_hole_sound Γ s t T : mvp_sort_free s -> wf_local Σ Γ ->
  mvp_infer_xa lk mvp_mono_inst mvp_sort_free (Γ ,, mvp_hole_decl s) t = Some T ->
  Σ ;;; Γ ,, mvp_hole_decl s |- t : T.
Proof.
  intros hs hw hc. apply (mvp_infer_xa_sound lk mvp_mono_inst mvp_sort_free Σ wfΣ hlk (mvp_mono_inst_sound Σ)
    mvp_sort_free_wf_sort _ _ _ hc).
  apply localenv_cons_abs; [exact hw|]. apply mvp_vass_typing; [exact (mvp_super_relevant s)|].
  apply type_Sort; [exact hw|exact (mvp_sort_free_wf_sort s hs)].
Qed.
End HoleSound.
