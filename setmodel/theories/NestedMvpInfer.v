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
