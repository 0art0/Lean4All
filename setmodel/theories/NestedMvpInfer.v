(* Distributed under the terms of the MIT license. *)
(** * Syntax-directed type inference for the MVP fragment (milestone G1)

    [mvp_infer lk oki Γ t] computes the type of [t] in [Γ] by the typing rules
    alone, with no conversion: [tRel], [tSort], [tProd], [tConst] and fully
    applied [tInd] over an assumption telescope.  Every comparison is a
    syntactic equality.  The global environment is consulted through the
    lookup function [lk] and the universe instances through the boolean oracle
    [oki], so the check is computable from a list of declarations.

    [mvp_infer_sound] turns a successful inference into a typing derivation in
    ANY well-formed context [Γ] whose lookup agrees, which is what replaces
    strengthening in G1: a field that does not mention the preceding fields
    is inferred in the parameter context alone and weakened afterwards. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICWfUniverses PCUICWeakeningTyp.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Infer.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool).

Fixpoint mvp_infer (Γ : context) (t : term) {struct t} : option term :=
  match t with
  | tRel n => option_map (fun d => lift0 (S n) d.(decl_type)) (nth_error Γ n)
  | tSort s => Some (tSort (Sort.super s))
  | tProd na s1 s2 A B =>
    if relevance_of_sort s1 == binder_relevance na then
      match mvp_infer Γ A, mvp_infer (Γ ,, vass na s1 A) B with
      | Some (tSort s1'), Some (tSort s2') =>
        if (s1' == s1) && (s2' == s2) then Some (tSort (Sort.sort_of_product s1 s2)) else None
      | _, _ => None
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
            match d.(decl_body), mvp_infer Γ a with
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
              match d.(decl_body), mvp_infer Γ a with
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

(** [mvp_check Γ t T]: [t] is inferred to have exactly the type [T]. *)
Definition mvp_check Γ t T : bool :=
  match mvp_infer Γ t with Some T' => T' == T | None => false end.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> consistent_instance_ext Σ ud u).

Theorem mvp_infer_sound t : forall Γ T, mvp_infer Γ t = Some T -> wf_local Σ Γ ->
  wf_universes Σ t -> Σ ;;; Γ |- t : T.
Proof.
  induction t using term_forall_list_ind; intros Γ T hi hw hu; cbn in hi; try discriminate.
  - destruct (nth_error Γ n) as [d|] eqn:hn; cbn in hi; [|discriminate].
    injection hi as <-. exact (type_Rel _ _ _ _ hw hn).
  - injection hi as <-. apply type_Sort; [exact hw|]. cbn in hu. now apply/wf_sort_reflect.
  - lazymatch goal with |- _ ;;; _ |- tProd ?n ?a ?b ?A ?B : _ =>
      rename n into na; rename a into s1; rename b into s2; rename A into t1; rename B into t2 end.
    cbn in hu. move/and4P: hu => [_ _ huA huB].
    destruct (relevance_of_sort s1 == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer Γ t1) as [[]|] eqn:hA; try discriminate.
    destruct (mvp_infer (Γ ,, vass na s1 t1) t2) as [[]|] eqn:hB; try discriminate.
    lazymatch type of hA with _ = Some (tSort ?x) => rename x into s end.
    lazymatch type of hB with _ = Some (tSort ?x) => rename x into s0 end.
    destruct (s == s1) eqn:e1; [|discriminate]. destruct (s0 == s2) eqn:e2; [|discriminate].
    apply eqb_eq in e1, e2. subst s s0.
    injection hi as <-.
    have tA := IHt1 _ _ hA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s na t1 s1).
    { split; [exact tt|]. exists s1. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    apply type_Prod; [exact lA|]. apply IHt2; [exact hB| |exact huB].
    apply All_local_env_snoc; [exact hw|exact lA].
  - lazymatch goal with |- _ ;;; _ |- tConst ?c _ : _ => rename c into kc end.
    destruct (lk kc) as [[cb|]|] eqn:hl; try discriminate.
    destruct (oki (cst_universes cb) u) eqn:ho; [|discriminate]. injection hi as <-.
    apply type_Const; [exact hw| |exact (hoki _ _ ho)].
    apply lookup_global_Some_if_In. have e := hlk kc. rw /lookup_env in e. rw -e. exact hl.
  - lazymatch goal with |- _ ;;; _ |- tInd ?i ?v ?l : _ => rename i into ind; rename v into u; rename l into args end.
    cbn in hu. move/andP: hu => [_ hua].
    destruct (lk (inductive_mind ind)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
    set (inst := fix inst (l : list term) (Δ : context) {struct l} : bool := _) in hi.
    destruct (oki (ind_universes mdecl) u) eqn:ho; [|discriminate]. cbn in hi.
    destruct (inst args _) eqn:hin; [|discriminate]. injection hi as <-.
    refine (type_Ind _ _ _ _ _ mdecl idecl hw _ (hoki _ _ ho) _).
    + split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind ind); rw /lookup_env in e; rw -e; exact hl|exact hb].
    + move: hin. generalize (List.rev (ind_telescope mdecl idecl u)) as Δ.
      clear -X hua hw. induction X as [|a l ha hl IH]; intros Δ hin.
      * destruct Δ; [constructor|discriminate].
      * destruct Δ as [|d Δ]; [discriminate|]. cbn in hin.
        cbn in hua. move/andP: hua => [hua hual].
        destruct d as [na [b|] ty s]; cbn in hin; [discriminate|].
        destruct (mvp_infer Γ a) as [Ta|] eqn:ha'; [|discriminate].
        destruct (Ta == ty) eqn:e; [|discriminate]. apply eqb_eq in e. subst Ta. cbn in hin.
        constructor; [exact (ha _ _ ha' hw hua)|exact (IH hual _ hin)].
  - lazymatch goal with |- _ ;;; _ |- tConstruct ?i ?k ?v ?l : _ =>
      rename i into ind; rename k into c; rename v into u; rename l into args end.
    cbn in hu. move/andP: hu => [_ hua].
    destruct (lk (inductive_mind ind)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
    destruct (nth_error (ind_ctors idecl) c) as [cdecl|] eqn:hc; [|discriminate].
    set (inst := fix inst (l : list term) (Δ : context) {struct l} : bool := _) in hi.
    destruct (oki (ind_universes mdecl) u) eqn:ho; [|discriminate]. cbn in hi.
    destruct (inst args _) eqn:hin; [|discriminate]. injection hi as <-.
    refine (type_Construct _ _ _ _ _ _ mdecl idecl cdecl hw _ (hoki _ _ ho) _).
    + split; [split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind ind); rw /lookup_env in e; rw -e; exact hl|exact hb]|exact hc].
    + move: hin. generalize (List.rev (cstr_telescope ind mdecl cdecl u)) as Δ.
      clear -X hua hw. induction X as [|a l ha hl IH]; intros Δ hin.
      * destruct Δ; [constructor|discriminate].
      * destruct Δ as [|d Δ]; [discriminate|]. cbn in hin.
        cbn in hua. move/andP: hua => [hua hual].
        destruct d as [na [b|] ty s]; cbn in hin; [discriminate|].
        destruct (mvp_infer Γ a) as [Ta|] eqn:ha'; [|discriminate].
        destruct (Ta == ty) eqn:e; [|discriminate]. apply eqb_eq in e. subst Ta. cbn in hin.
        constructor; [exact (ha _ _ ha' hw hua)|exact (IH hual _ hin)].
Qed.

Corollary mvp_check_sound Γ t T : mvp_check Γ t T -> wf_local Σ Γ -> wf_universes Σ t -> Σ ;;; Γ |- t : T.
Proof.
  rw /mvp_check. destruct (mvp_infer Γ t) as [T'|] eqn:h; [|discriminate]. intros e. apply eqb_eq in e. subst T'.
  exact (mvp_infer_sound t Γ _ h).
Qed.

(** Inference in [Γ] followed by weakening: a term that does not mention the
    [#|Ξ|] innermost variables is typed in [Γ ,,, Ξ] from an inference in [Γ]. *)
Corollary mvp_check_weaken {pc : PositivityCriterion} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (wfΣ : wf Σ.1) Γ Ξ t T :
  mvp_check Γ t T -> wf_local Σ (Γ ,,, Ξ) -> wf_universes Σ t ->
  Σ ;;; Γ ,,, Ξ |- lift0 #|Ξ| t : lift0 #|Ξ| T.
Proof.
  intros hc hw hu. apply weakening; [exact wfΣ|exact hw|].
  apply mvp_check_sound; [exact hc| |exact hu]. exact (All_local_env_app_inv hw).1.
Qed.
End Sound.
End Infer.

(** The lookup of [arities_env Σ kn md], computed from the declarations of [Σ]. *)
Definition mvp_ext_lookup (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) (k : kername) :=
  if k == kn then Some (InductiveDecl (arities_decl md)) else lookup_global rest k.

Lemma mvp_ext_lookup_spec (Σ : global_env_ext) kn md k :
  mvp_ext_lookup Σ.1.(declarations) kn md k = lookup_env (arities_env Σ kn md).1 k.
Proof. reflexivity. Qed.

(** The monomorphic instance oracle: the empty instance of a monomorphic
    declaration. *)
Definition mvp_mono_inst (ud : universes_decl) (u : Instance.t) : bool :=
  match ud with Monomorphic_ctx => match u with [] => true | _ => false end | _ => false end.

Lemma mvp_mono_inst_sound {cf : checker_flags} Σ ud u : mvp_mono_inst ud u -> consistent_instance_ext Σ ud u.
Proof. destruct ud, u; cbn; easy. Qed.

(** G6 (B1): a universe-free term, in the syntax [mvp_infer] accepts: no
    universe instance and every sort a [Type] at level-[Set] expressions.
    Such a term is universe-well-formed in every environment
    ([mvp_univ_free_wf]), which is what a closed key argument needs to be
    typed by [mvp_check_sound] without the source typing. *)
Definition mvp_sort_free (s : sort) : bool :=
  match s with
  | sType u => LevelExprSet.for_all (fun l => LevelExpr.get_level l == Level.lzero) u
  | _ => false
  end.

Fixpoint mvp_univ_free (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort s => mvp_sort_free s
  | tProd _ s1 s2 A B => mvp_sort_free s1 && mvp_sort_free s2 && mvp_univ_free A && mvp_univ_free B
  | tConst _ u => match u with [] => true | _ => false end
  | tInd _ u args => match u with [] => true | _ => false end && forallb mvp_univ_free args
  | tConstruct _ _ u args => match u with [] => true | _ => false end && forallb mvp_univ_free args
  | _ => false
  end.

Lemma mvp_sort_free_wf {cf : checker_flags} (Σ : global_env_ext) s : mvp_sort_free s -> on_sortb (wf_universeb Σ) s.
Proof.
  destruct s as [| |u]; cbn; try discriminate. intros h.
  apply LevelExprSet.for_all_spec; [intros x y ->; reflexivity|].
  apply LevelExprSet.for_all_spec in h; [|intros x y ->; reflexivity].
  intros e he. specialize (h e he). cbn in h. apply eqb_eq in h. rewrite h.
  apply LevelSet.mem_spec. apply global_ext_levels_InSet.
Qed.

Lemma mvp_univ_free_wf {cf : checker_flags} (Σ : global_env_ext) t : mvp_univ_free t -> wf_universes Σ t.
Proof.
  induction t using term_forall_list_ind; cbn; try discriminate; try reflexivity.
  - exact (mvp_sort_free_wf Σ s).
  - move=> /andP [/andP [/andP [h1 h2] h3] h4].
    rewrite /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) (mvp_sort_free_wf Σ _ h1) (mvp_sort_free_wf Σ _ h2) (IHt1 h3) (IHt2 h4). reflexivity.
  - destruct u; [reflexivity|discriminate].
  - move=> /andP [hu ha]. destruct u; [|discriminate]. cbn. solve_all.
  - move=> /andP [hu ha]. destruct u; [|discriminate]. cbn. solve_all.
Qed.

(** G6 (B1): inference only grows with the environment lookup, so a check
    in an earlier environment still holds after later declarations. *)
Lemma mvp_infer_mono (lk lk' : kername -> option global_decl) oki
  (hlk : forall c d, lk c = Some d -> lk' c = Some d) t :
  forall Γ T, mvp_infer lk oki Γ t = Some T -> mvp_infer lk' oki Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer lk oki Γ t1) eqn:e1; [|discriminate]. rewrite (IHt1 _ _ e1).
    destruct (mvp_infer lk oki _ t2) eqn:e2; [|destruct t; try discriminate; destruct s3; discriminate].
    rewrite (IHt2 _ _ e2). exact.
  - match goal with |- context [lk ?c] => destruct (lk c) as [d|] eqn:e; [|discriminate] end. rewrite (hlk _ _ e). exact.
  - match goal with |- context [lk ?c] => destruct (lk c) as [d|] eqn:e; [|discriminate] end. rewrite (hlk _ _ e).
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki _ _); cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rewrite (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer lk oki Γ a) eqn:ea; [|discriminate].
    rewrite (Pa _ _ ea). move/andP => [h1 h2]. rewrite h1. exact (IHX _ h2).
  - match goal with |- context [lk ?c] => destruct (lk c) as [d|] eqn:e; [|discriminate] end. rewrite (hlk _ _ e).
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki _ _); cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rewrite (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer lk oki Γ a) eqn:ea; [|discriminate].
    rewrite (Pa _ _ ea). move/andP => [h1 h2]. rewrite h1. exact (IHX _ h2).
Qed.

Lemma mvp_check_mono (lk lk' : kername -> option global_decl) oki
  (hlk : forall c d, lk c = Some d -> lk' c = Some d) Γ t T :
  mvp_check lk oki Γ t T -> mvp_check lk' oki Γ t T.
Proof.
  rewrite /mvp_check. destruct (mvp_infer lk oki Γ t) eqn:e; [|discriminate].
  now rewrite (mvp_infer_mono lk lk' oki hlk t Γ _ e).
Qed.

(** * G7d: inference with applications and polymorphic instances

    [mvp_infer_app] is [mvp_infer] with one more case, the annotated
    application [tApp na sA sB A B f a]: the annotation [A], [B] is inferred
    to the sorts [sA], [sB] (rule [type_App] asks for it), the function is
    inferred to exactly [tProd na sA sB A B] and the argument to exactly [A];
    the type is [B {0 := a}].  No conversion: every comparison is still a
    syntactic equality.  It extends [mvp_infer]
    ([mvp_infer_app_of_infer]); the closed gate keeps [mvp_infer].

    The instance oracle of the soundness theorem may use that the instance is
    universe-well-formed, which the theorem already assumes of the term: this
    is what [mvp_poly_inst] needs. *)
Section InferApp.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool).

Fixpoint mvp_infer_app (Γ : context) (t : term) {struct t} : option term :=
  match t with
  | tRel n => option_map (fun d => lift0 (S n) d.(decl_type)) (nth_error Γ n)
  | tSort s => Some (tSort (Sort.super s))
  | tProd na s1 s2 A B =>
    if relevance_of_sort s1 == binder_relevance na then
      match mvp_infer_app Γ A, mvp_infer_app (Γ ,, vass na s1 A) B with
      | Some (tSort s1'), Some (tSort s2') =>
        if (s1' == s1) && (s2' == s2) then Some (tSort (Sort.sort_of_product s1 s2)) else None
      | _, _ => None
      end
    else None
  | tApp na sA sB A B f a =>
    if relevance_of_sort sA == binder_relevance na then
      match mvp_infer_app Γ A, mvp_infer_app (Γ ,, vass na sA A) B, mvp_infer_app Γ f, mvp_infer_app Γ a with
      | Some TA, Some TB, Some Tf, Some Ta =>
        if (TA == tSort sA) && (TB == tSort sB) && (Tf == tProd na sA sB A B) && (Ta == A)
        then Some (B {0 := a}) else None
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
            match d.(decl_body), mvp_infer_app Γ a with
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
              match d.(decl_body), mvp_infer_app Γ a with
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


Definition mvp_check_app Γ t T : bool :=
  match mvp_infer_app Γ t with Some T' => T' == T | None => false end.

Lemma mvp_infer_app_of_infer (oki0 : universes_decl -> Instance.t -> bool)
  (hoki0 : forall ud u, oki0 ud u -> oki ud u) t :
  forall Γ T, mvp_infer lk oki0 Γ t = Some T -> mvp_infer_app Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer lk oki0 Γ t1) eqn:e1; [|discriminate]. rewrite (IHt1 _ _ e1).
    destruct (mvp_infer lk oki0 _ t2) eqn:e2; [|destruct t; try discriminate; destruct s3; discriminate].
    rewrite (IHt2 _ _ e2). exact.
  - destruct (lk _) as [[cb|]|]; try discriminate.
    destruct (oki0 _ _) eqn:ho; [|discriminate]. now rewrite (hoki0 _ _ ho).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki0 _ _) eqn:ho; cbn; [|discriminate]. rewrite (hoki0 _ _ ho). cbn.
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rewrite (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer lk oki0 Γ a) eqn:ea; [|discriminate].
    rewrite (Pa _ _ ea). move/andP => [h1 h2]. rewrite h1. exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki0 _ _) eqn:ho; cbn; [|discriminate]. rewrite (hoki0 _ _ ho). cbn.
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rewrite (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer lk oki0 Γ a) eqn:ea; [|discriminate].
    rewrite (Pa _ _ ea). move/andP => [h1 h2]. rewrite h1. exact (IHX _ h2).
Qed.

Lemma mvp_check_app_of_check (oki0 : universes_decl -> Instance.t -> bool)
  (hoki0 : forall ud u, oki0 ud u -> oki ud u) Γ t T :
  mvp_check lk oki0 Γ t T -> mvp_check_app Γ t T.
Proof.
  rewrite /mvp_check /mvp_check_app. destruct (mvp_infer lk oki0 Γ t) eqn:e; [|discriminate].
  now rewrite (mvp_infer_app_of_infer oki0 hoki0 t Γ _ e).
Qed.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u).

Theorem mvp_infer_app_sound t : forall Γ T, mvp_infer_app Γ t = Some T -> wf_local Σ Γ ->
  wf_universes Σ t -> Σ ;;; Γ |- t : T.
Proof.
  induction t using term_forall_list_ind; intros Γ T hi hw hu; cbn in hi; try discriminate.
  - destruct (nth_error Γ n) as [d|] eqn:hn; cbn in hi; [|discriminate].
    injection hi as <-. exact (type_Rel _ _ _ _ hw hn).
  - injection hi as <-. apply type_Sort; [exact hw|]. cbn in hu. now apply/wf_sort_reflect.
  - lazymatch goal with |- _ ;;; _ |- tProd ?n ?a ?b ?A ?B : _ =>
      rename n into na; rename a into s1; rename b into s2; rename A into t1; rename B into t2 end.
    cbn in hu. move/and4P: hu => [_ _ huA huB].
    destruct (relevance_of_sort s1 == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_app Γ t1) as [[]|] eqn:hA; try discriminate.
    destruct (mvp_infer_app (Γ ,, vass na s1 t1) t2) as [[]|] eqn:hB; try discriminate.
    lazymatch type of hA with _ = Some (tSort ?x) => rename x into s end.
    lazymatch type of hB with _ = Some (tSort ?x) => rename x into s0 end.
    destruct (s == s1) eqn:e1; [|discriminate]. destruct (s0 == s2) eqn:e2; [|discriminate].
    apply eqb_eq in e1, e2. subst s s0.
    injection hi as <-.
    have tA := IHt1 _ _ hA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s na t1 s1).
    { split; [exact tt|]. exists s1. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    apply type_Prod; [exact lA|]. apply IHt2; [exact hB| |exact huB].
    apply All_local_env_snoc; [exact hw|exact lA].
  - lazymatch goal with |- _ ;;; _ |- tApp ?n ?a ?b ?A ?B ?f ?x : _ =>
      rename n into na; rename a into sA; rename b into sB; rename A into A0; rename B into B0;
      rename f into f0; rename x into a0 end.
    cbn in hu. move/and5P: hu => [_ _ huA huB /andP [huf hua]].
    destruct (relevance_of_sort sA == binder_relevance na) eqn:er; [|discriminate]. apply eqb_eq in er.
    destruct (mvp_infer_app Γ A0) as [TA|] eqn:hA; [|discriminate].
    destruct (mvp_infer_app (Γ ,, vass na sA A0) B0) as [TB|] eqn:hB; [|discriminate].
    destruct (mvp_infer_app Γ f0) as [Tf|] eqn:hf; [|discriminate].
    destruct (mvp_infer_app Γ a0) as [Ta|] eqn:ha; [|discriminate].
    destruct (TA == tSort sA) eqn:e1; [|discriminate]. destruct (TB == tSort sB) eqn:e2; [|discriminate].
    destruct (Tf == tProd na sA sB A0 B0) eqn:e3; [|discriminate]. destruct (Ta == A0) eqn:e4; [|discriminate].
    apply eqb_eq in e1, e2, e3, e4. subst TA TB Tf Ta. cbn in hi. injection hi as <-.
    have tA := IHt1 _ _ hA hw huA.
    have lA : lift_typing typing Σ Γ (j_vass_s na A0 sA).
    { split; [exact tt|]. exists sA. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    refine (type_App _ _ _ _ _ _ _ _ _ lA _ (IHt3 _ _ hf hw huf) (IHt4 _ _ ha hw hua)).
    apply IHt2; [exact hB| |exact huB]. apply All_local_env_snoc; [exact hw|exact lA].
  - lazymatch goal with |- _ ;;; _ |- tConst ?c _ : _ => rename c into kc end.
    destruct (lk kc) as [[cb|]|] eqn:hl; try discriminate.
    destruct (oki (cst_universes cb) u) eqn:ho; [|discriminate]. injection hi as <-.
    apply type_Const; [exact hw| |exact (hoki _ _ ho hu)].
    apply lookup_global_Some_if_In. have e := hlk kc. rw /lookup_env in e. rw -e. exact hl.
  - lazymatch goal with |- _ ;;; _ |- tInd ?i ?v ?l : _ => rename i into ind; rename v into u; rename l into args end.
    cbn in hu. move/andP: hu => [hui hua].
    destruct (lk (inductive_mind ind)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
    set (inst := fix inst (l : list term) (Δ : context) {struct l} : bool := _) in hi.
    destruct (oki (ind_universes mdecl) u) eqn:ho; [|discriminate]. cbn in hi.
    destruct (inst args _) eqn:hin; [|discriminate]. injection hi as <-.
    refine (type_Ind _ _ _ _ _ mdecl idecl hw _ (hoki _ _ ho hui) _).
    + split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind ind); rw /lookup_env in e; rw -e; exact hl|exact hb].
    + move: hin. generalize (List.rev (ind_telescope mdecl idecl u)) as Δ.
      clear -X hua hw. induction X as [|a l ha hl IH]; intros Δ hin.
      * destruct Δ; [constructor|discriminate].
      * destruct Δ as [|d Δ]; [discriminate|]. cbn in hin.
        cbn in hua. move/andP: hua => [hua hual].
        destruct d as [na [b|] ty s]; cbn in hin; [discriminate|].
        destruct (mvp_infer_app Γ a) as [Ta|] eqn:ha'; [|discriminate].
        destruct (Ta == ty) eqn:e; [|discriminate]. apply eqb_eq in e. subst Ta. cbn in hin.
        constructor; [exact (ha _ _ ha' hw hua)|exact (IH hual _ hin)].
  - lazymatch goal with |- _ ;;; _ |- tConstruct ?i ?k ?v ?l : _ =>
      rename i into ind; rename k into c; rename v into u; rename l into args end.
    cbn in hu. move/andP: hu => [hui hua].
    destruct (lk (inductive_mind ind)) as [[|mdecl]|] eqn:hl; try discriminate.
    destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:hb; [|discriminate].
    destruct (nth_error (ind_ctors idecl) c) as [cdecl|] eqn:hc; [|discriminate].
    set (inst := fix inst (l : list term) (Δ : context) {struct l} : bool := _) in hi.
    destruct (oki (ind_universes mdecl) u) eqn:ho; [|discriminate]. cbn in hi.
    destruct (inst args _) eqn:hin; [|discriminate]. injection hi as <-.
    refine (type_Construct _ _ _ _ _ _ mdecl idecl cdecl hw _ (hoki _ _ ho hui) _).
    + split; [split; [apply lookup_global_Some_if_In; have e := hlk (inductive_mind ind); rw /lookup_env in e; rw -e; exact hl|exact hb]|exact hc].
    + move: hin. generalize (List.rev (cstr_telescope ind mdecl cdecl u)) as Δ.
      clear -X hua hw. induction X as [|a l ha hl IH]; intros Δ hin.
      * destruct Δ; [constructor|discriminate].
      * destruct Δ as [|d Δ]; [discriminate|]. cbn in hin.
        cbn in hua. move/andP: hua => [hua hual].
        destruct d as [na [b|] ty s]; cbn in hin; [discriminate|].
        destruct (mvp_infer_app Γ a) as [Ta|] eqn:ha'; [|discriminate].
        destruct (Ta == ty) eqn:e; [|discriminate]. apply eqb_eq in e. subst Ta. cbn in hin.
        constructor; [exact (ha _ _ ha' hw hua)|exact (IH hual _ hin)].
Qed.

Corollary mvp_check_app_sound Γ t T : mvp_check_app Γ t T -> wf_local Σ Γ -> wf_universes Σ t -> Σ ;;; Γ |- t : T.
Proof.
  rw /mvp_check_app. destruct (mvp_infer_app Γ t) as [T'|] eqn:h; [|discriminate]. intros e. apply eqb_eq in e. subst T'.
  exact (mvp_infer_app_sound t Γ _ h).
Qed.
End Sound.
End InferApp.

(** The instance oracle of G7d: the empty instance of a monomorphic
    declaration, or any instance of the right length of a polymorphic
    declaration WITHOUT constraints (such as [list]).  That the levels of the
    instance are declared is not checked here: it is the universe
    well-formedness of the term, which [mvp_infer_app_sound] assumes.
    A polymorphic declaration with constraints is refused (deciding
    [valid_constraints] needs the constraint graph). *)
Definition mvp_poly_inst (ud : universes_decl) (u : Instance.t) : bool :=
  match ud with
  | Monomorphic_ctx => match u with [] => true | _ => false end
  | Polymorphic_ctx c => (#|u| == #|c.1|) && UnivConstraintSet.is_empty c.2
  end.

Lemma mvp_poly_inst_of_mono ud u : mvp_mono_inst ud u -> mvp_poly_inst ud u.
Proof. destruct ud; cbn; easy. Qed.

Lemma mvp_poly_inst_sound {cf : checker_flags} (Σ : global_env_ext) ud u :
  mvp_poly_inst ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u.
Proof.
  destruct ud as [|c]; cbn.
  - destruct u; easy.
  - move=> /andP [hl he] hw. split; [|split].
    + apply declared_instance_univs_equiv. rewrite wf_universeb_instance_forall in hw. now apply/wf_instanceP.
    + now apply eqb_eq in hl.
    + intros v _ x hx. exfalso.
      apply UnivConstraintSet.is_empty_spec in he.
      rewrite /subst_instance /subst_instance_cstrs in hx.
      rewrite (UnivConstraintSetProp.fold_1b _ _ he) in hx.
      now apply UnivConstraintSetFact.empty_iff in hx.
Qed.
