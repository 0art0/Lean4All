(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.UniversesDec.
Require MetaRocq.Common.Environment MetaRocq.PCUIC.PCUICAst.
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
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec Environment EnvironmentTyping Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICWfUniverses PCUICWeakeningTyp.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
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
  wf_universes Σ t -> Σ ⨾ Γ ⊢ t : T.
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

Corollary mvp_check_sound Γ t T : mvp_check Γ t T -> wf_local Σ Γ -> wf_universes Σ t -> Σ ⨾ Γ ⊢ t : T.
Proof.
  rw /mvp_check. destruct (mvp_infer Γ t) as [T'|] eqn:h; [|discriminate]. intros e. apply eqb_eq in e. subst T'.
  exact (mvp_infer_sound t Γ _ h).
Qed.

(** Inference in [Γ] followed by weakening: a term that does not mention the
    [#|Ξ|] innermost variables is typed in [Γ ,,, Ξ] from an inference in [Γ]. *)
Corollary mvp_check_weaken {pc : PositivityCriterion} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (wfΣ : wf Σ.1) Γ Ξ t T :
  mvp_check Γ t T -> wf_local Σ (Γ ,,, Ξ) -> wf_universes Σ t ->
  Σ ⨾ Γ ,,, Ξ ⊢ lift0 #|Ξ| t : lift0 #|Ξ| T.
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
  intros e he. specialize (h e he). cbn in h. apply eqb_eq in h. rw h.
  apply LevelSet.mem_spec. apply global_ext_levels_InSet.
Qed.

Lemma mvp_univ_free_wf {cf : checker_flags} (Σ : global_env_ext) t : mvp_univ_free t -> wf_universes Σ t.
Proof.
  induction t using term_forall_list_ind; cbn; try discriminate; try reflexivity.
  - exact (mvp_sort_free_wf Σ s).
  - move=> /andP [/andP [/andP [h1 h2] h3] h4].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) (mvp_sort_free_wf Σ _ h1) (mvp_sort_free_wf Σ _ h2) (IHt1 h3) (IHt2 h4). reflexivity.
  - destruct u; [reflexivity|discriminate].
  - move=> /andP [hu ha]. destruct u; [|discriminate]. cbn. solve_all.
  - move=> /andP [hu ha]. destruct u; [|discriminate]. cbn. solve_all.
Qed.

(** G7e (E3): the universe-free test is relaxed, in capture mode only, to
    "every level of the term is a DECLARED level".  The declared levels are
    not read from the environment's universe set, which the gate does not
    see: they are COLLECTED ([mvp_lv]) from the types of the block and of the
    container it nests in ([mvp_levels]), which are universe-well-formed
    because the environment is well formed ([mvp_lv_sub]).  The collector
    keeps non-variable levels only, so the collected set lies in the GLOBAL
    levels and the test implies [wf_universes] in every environment over the
    same universes ([mvp_ufreeb_wf]).  [mvp_ufreeb None] is, by computation,
    the old test [mvp_univ_free]. *)
Definition mvp_lv_univ (u : Universe.t) (acc : LevelSet.t) : LevelSet.t :=
  LevelExprSet.fold (fun e acc => let l := LevelExpr.get_level e in
                                  if Level.is_var l then acc else LevelSet.add l acc) u acc.
Definition mvp_lv_sort (s : sort) (acc : LevelSet.t) : LevelSet.t :=
  match s with sType u => mvp_lv_univ u acc | _ => acc end.
Definition mvp_lv_inst (u : Instance.t) (acc : LevelSet.t) : LevelSet.t := fold_right mvp_lv_univ acc u.

Fixpoint mvp_lv (t : term) (acc : LevelSet.t) {struct t} : LevelSet.t :=
  match t with
  | tSort s => mvp_lv_sort s acc
  | tProd _ s1 s2 A B => mvp_lv_sort s1 (mvp_lv_sort s2 (mvp_lv A (mvp_lv B acc)))
  | tLambda _ s1 s2 A B b => mvp_lv_sort s1 (mvp_lv_sort s2 (mvp_lv A (mvp_lv B (mvp_lv b acc))))
  | tLetIn _ s b B t' T => mvp_lv_sort s (mvp_lv b (mvp_lv B (mvp_lv t' (mvp_lv T acc))))
  | tApp _ s1 s2 A B f a => mvp_lv_sort s1 (mvp_lv_sort s2 (mvp_lv A (mvp_lv B (mvp_lv f (mvp_lv a acc)))))
  | tConst _ u => mvp_lv_inst u acc
  | tInd _ u args => mvp_lv_inst u (fold_right mvp_lv acc args)
  | tConstruct _ _ u args => mvp_lv_inst u (fold_right mvp_lv acc args)
  | tUp s s' A => mvp_lv_sort s (mvp_lv_sort s' (mvp_lv A acc))
  | _ => acc
  end.

(** The level test, on the fragment of [mvp_univ_free]: every sort is a
    [Type] and every level of a sort or of an instance is in [L]. *)
Definition mvp_univ_okb (L : LevelSet.t) (u : Universe.t) : bool :=
  LevelExprSet.for_all (fun e => LevelSet.mem (LevelExpr.get_level e) L) u.
Definition mvp_sort_okb (L : LevelSet.t) (s : sort) : bool :=
  match s with sType u => mvp_univ_okb L u | _ => false end.

Fixpoint mvp_levels_okb (L : LevelSet.t) (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort s => mvp_sort_okb L s
  | tProd _ s1 s2 A B => mvp_sort_okb L s1 && mvp_sort_okb L s2 && mvp_levels_okb L A && mvp_levels_okb L B
  | tConst _ u => forallb (mvp_univ_okb L) u
  | tInd _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_okb L) args
  | tConstruct _ _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_okb L) args
  | _ => false
  end.

(** [None] is the old test; [Some L] adds the level test. *)
Definition mvp_ufreeb (ue : option LevelSet.t) (t : term) : bool :=
  match ue with
  | None => mvp_univ_free t
  | Some L => mvp_univ_free t || mvp_levels_okb L t
  end.

Lemma mvp_ufreeb_none t : mvp_ufreeb None t = mvp_univ_free t.
Proof. reflexivity. Qed.

Lemma mvp_ufreeb_mono ue t : mvp_ufreeb None t -> mvp_ufreeb ue t.
Proof. destruct ue; cbn; [|easy]. intros ->. reflexivity. Qed.

(** Soundness of the level test: levels inside [L] are declared when [L] is. *)
Lemma mvp_univ_okb_wf {cf : checker_flags} (Σ : global_env_ext) L u :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_univ_okb L u -> wf_universeb Σ u.
Proof.
  intros hL hu. rw /wf_universeb.
  apply LevelExprSet.for_all_spec; [intros x y ->; reflexivity|].
  apply LevelExprSet.for_all_spec in hu; [|intros x y ->; reflexivity].
  intros e he. apply LevelSet.mem_spec, hL, LevelSet.mem_spec. exact (hu e he).
Qed.

Lemma mvp_sort_okb_wf {cf : checker_flags} (Σ : global_env_ext) L s :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_sort_okb L s -> on_sortb (wf_universeb Σ) s.
Proof. intros hL. destruct s as [| |u]; cbn; try discriminate. exact (mvp_univ_okb_wf Σ L u hL). Qed.

Lemma mvp_levels_okb_wf {cf : checker_flags} (Σ : global_env_ext) L t :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_levels_okb L t -> wf_universes Σ t.
Proof.
  intros hL. have hu := fun u => mvp_univ_okb_wf Σ L u hL.
  induction t using term_forall_list_ind; cbn; try discriminate; try reflexivity.
  - exact (mvp_sort_okb_wf Σ L s hL).
  - move=> /andP [/andP [/andP [h1 h2] h3] h4].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt1 h3) (IHt2 h4). reflexivity.
  - intros h. solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
Qed.

Definition mvp_ue_ok (ue : option LevelSet.t) (G : LevelSet.t) : Prop :=
  match ue with None => True | Some L => LevelSet.Subset L G end.

Lemma mvp_ufreeb_wf {cf : checker_flags} (Σ : global_env_ext) ue t :
  mvp_ue_ok ue (global_ext_levels Σ) -> mvp_ufreeb ue t -> wf_universes Σ t.
Proof.
  destruct ue as [L|]; cbn; intros hL.
  - move=> /orP [h|h]; [exact (mvp_univ_free_wf Σ t h)|exact (mvp_levels_okb_wf Σ L t hL h)].
  - exact (mvp_univ_free_wf Σ t).
Qed.

(** The collector only adds non-variable levels of universes that are well
    formed, so it stays inside the GLOBAL levels. *)
Lemma mvp_lv_univ_sub {cf : checker_flags} (Σ : global_env_ext) u acc :
  wf_universeb Σ u -> LevelSet.Subset acc (global_levels Σ.1.(universes)) ->
  LevelSet.Subset (mvp_lv_univ u acc) (global_levels Σ.1.(universes)).
Proof.
  intros hu. apply LevelExprSet.for_all_spec in hu; [|intros x y ->; reflexivity].
  rw /mvp_lv_univ LevelExprSet.fold_spec.
  have hin : forall e, In e (LevelExprSet.elements u) -> LevelSet.In (LevelExpr.get_level e) (global_ext_levels Σ).
  { intros e he. apply LevelSet.mem_spec, hu, LevelExprSet.elements_spec1, SetoidList.InA_alt.
    exists e; split; [reflexivity|exact he]. }
  move: hin. generalize (LevelExprSet.elements u). clear hu.
  intros l; induction l as [|e l IH] in acc |- *; cbn; intros hin hacc; [exact hacc|].
  apply IH; [intros e' he'; apply hin; now right|].
  have he := hin e (or_introl eq_refl).
  destruct (LevelExpr.get_level e) as [|s|n] eqn:el; cbn; [| |exact hacc].
  - intros x hx. apply LevelSet.add_spec in hx as [->|hx]; [apply global_levels_InSet|exact (hacc x hx)].
  - intros x hx. apply LevelSet.add_spec in hx as [->|hx]; [|exact (hacc x hx)].
    apply LevelSet.union_spec in he as [he|he]; [|exact he].
    exfalso. exact (monomorphic_level_notin_levels_of_udecl _ _ he).
Qed.

Lemma mvp_lv_sort_sub {cf : checker_flags} (Σ : global_env_ext) s acc :
  on_sortb (wf_universeb Σ) s -> LevelSet.Subset acc (global_levels Σ.1.(universes)) ->
  LevelSet.Subset (mvp_lv_sort s acc) (global_levels Σ.1.(universes)).
Proof. destruct s; cbn; auto. apply mvp_lv_univ_sub. Qed.

Lemma mvp_lv_inst_sub {cf : checker_flags} (Σ : global_env_ext) u acc :
  forallb (wf_universeb Σ) u -> LevelSet.Subset acc (global_levels Σ.1.(universes)) ->
  LevelSet.Subset (mvp_lv_inst u acc) (global_levels Σ.1.(universes)).
Proof.
  induction u as [|x u IH]; cbn; [auto|]. move=> /andP [hx hu] hacc.
  apply mvp_lv_univ_sub; [exact hx|exact (IH hu hacc)].
Qed.

Lemma mvp_lv_sub {cf : checker_flags} (Σ : global_env_ext) t acc :
  wf_universes Σ t -> LevelSet.Subset acc (global_levels Σ.1.(universes)) ->
  LevelSet.Subset (mvp_lv t acc) (global_levels Σ.1.(universes)).
Proof.
  rw /wf_universes.
  induction t using term_forall_list_ind in acc |- *; cbn; auto.
  - apply mvp_lv_sort_sub.
  - move=> /and4P [h1 h2 h3 h4] hacc. repeat apply mvp_lv_sort_sub => //. auto.
  - move=> /and5P [h1 h2 h3 h4 h5] hacc. repeat apply mvp_lv_sort_sub => //. auto.
  - move=> /and5P [h1 h2 h3 h4 h5] hacc. repeat apply mvp_lv_sort_sub => //. auto.
  - move=> /and5P [h1 h2 h3 h4 /andP [h5 h6]] hacc. repeat apply mvp_lv_sort_sub => //. auto 7.
  - apply mvp_lv_inst_sub.
  - move=> /andP [hu ha] hacc. apply mvp_lv_inst_sub => //.
    induction X as [|a l ha' _ IH] in ha |- *; cbn; [exact hacc|].
    move: ha => /= /andP [h1 h2]. apply ha'; auto.
  - move=> /andP [hu ha] hacc. apply mvp_lv_inst_sub => //.
    induction X as [|a l ha' _ IH] in ha |- *; cbn; [exact hacc|].
    move: ha => /= /andP [h1 h2]. apply ha'; auto.
  - move=> /andP [/andP [h1 h2] h3] hacc. repeat apply mvp_lv_sort_sub => //. auto.
Qed.

Definition mvp_lv_body (b : one_inductive_body) (acc : LevelSet.t) : LevelSet.t :=
  mvp_lv b.(ind_type) (fold_right (fun c acc => mvp_lv c.(cstr_type) acc) acc b.(ind_ctors)).
Definition mvp_lv_block (md : mutual_inductive_body) (acc : LevelSet.t) : LevelSet.t :=
  fold_right mvp_lv_body acc md.(ind_bodies).
(** The levels a key of the container [cmd] in the block [md] may mention. *)
Definition mvp_levels (md cmd : mutual_inductive_body) : LevelSet.t :=
  mvp_lv_block md (mvp_lv_block cmd (LevelSet.singleton Level.lzero)).

(** G6 (B1): inference only grows with the environment lookup, so a check
    in an earlier environment still holds after later declarations. *)
Lemma mvp_infer_mono (lk lk' : kername -> option global_decl) oki
  (hlk : forall c d, lk c = Some d -> lk' c = Some d) t :
  forall Γ T, mvp_infer lk oki Γ t = Some T -> mvp_infer lk' oki Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer lk oki Γ t1) eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer lk oki _ t2) eqn:e2; [|destruct t; try discriminate; destruct s3; discriminate].
    rw (IHt2 _ _ e2). exact.
  - match goal with |- context [lk ?c] => destruct (lk c) as [d|] eqn:e; [|discriminate] end. rw (hlk _ _ e). exact.
  - match goal with |- context [lk ?c] => destruct (lk c) as [d|] eqn:e; [|discriminate] end. rw (hlk _ _ e).
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki _ _); cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer lk oki Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
  - match goal with |- context [lk ?c] => destruct (lk c) as [d|] eqn:e; [|discriminate] end. rw (hlk _ _ e).
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki _ _); cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer lk oki Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
Qed.

Lemma mvp_check_mono (lk lk' : kername -> option global_decl) oki
  (hlk : forall c d, lk c = Some d -> lk' c = Some d) Γ t T :
  mvp_check lk oki Γ t T -> mvp_check lk' oki Γ t T.
Proof.
  rw /mvp_check. destruct (mvp_infer lk oki Γ t) eqn:e; [|discriminate].
  now rw (mvp_infer_mono lk lk' oki hlk t Γ _ e).
Qed.

(** * E2 stage 1: the external inputs of the capture gate

    The fully annotated system has no cumulativity: a type is moved to a
    larger sort by an explicit lift [tUp s s' A] (rule [type_Up], side
    condition [leq_sort (global_ext_constraints Σ) s s']).  The capture
    gate does not see the universe constraints, so the application-aware
    inference takes the decision of the side condition as a boolean ORACLE
    [mvp_upb : sort -> sort -> bool].  The oracle is a field of the class
    [mvp_orc] of EXTERNAL INPUTS of the capture gate, an implicit argument
    of every check that uses one of them; the other field, [mvp_tbl], is
    the external table of conversion traces of E5 option T1 (read by
    [NestedMvpConv.mvp_gate_cv]; every trace is checked, so the table needs
    no hypothesis).  The third field, [mvp_extb], is a MODE flag and no
    oracle: it switches on the checks added after E2 stage 4 that do not
    depend on a lift (the lambda case of [NestedMvpConv.mvp_infer_cv] and
    the comparison of types up to binder names
    [NestedMvpConv.mvp_cv_alpha]).  Each of them is sound for both values
    of the flag; the flag only keeps the gate at [mvp_orc_none] literally
    the function it was, so that [mvp_env_okb] is unchanged and the
    extended gate stays of the [old || new] form.

    Soundness asks that the lift oracle be sound for [leq_sort] over the
    GLOBAL constraints of the environment (class [mvp_up_sound], found by
    instance resolution), which are contained in the constraints of every
    extension of it by a universe context ([mvp_up_sound_ext]).

    - [mvp_orc_none] refuses every lift, has the empty table and the flag
      off.  With it
      the inference is the function it was before E2
      ([mvp_infer_app_none], [NestedMvpConv.mvp_infer_cv_none]), and it is
      sound over every constraint set ([mvp_up_none_sound]).
    - [mvp_orc_check ϕ tbl] decides [leq_sort ϕ] by [leq0_universe_check]
      ([mvp_up_check_sound], no hypothesis on [ϕ]); the flag is on.
    - [mvp_orc_memo ϕ pairs tbl] decides the candidate [pairs] once, with
      the same checker, and afterwards only looks a lift up among the
      candidates that passed ([mvp_up_memo_sound], no hypothesis on [ϕ] nor
      on [pairs]); the flag is on.  This is the instance of the top-level gate: on the
      constraints of the quoted typing environment one query of the checker
      costs seconds (see the handoff), and the inference meets the same
      lift many times.
    The closed gate ([mvp_infer]) has no lift case and no oracle. *)

(** The conversion traces (see [NestedMvpConv]).  A trace is a list of
    steps.  [cs_delta_l] / [cs_delta_r] unfold the head constant of the left
    / right side.  [cs_ind] and [cs_app] are the congruence steps: they end
    the trace (nothing may follow them) and carry one sub-trace per compared
    component. *)
Inductive mvp_cstep : Set :=
| cs_delta_l | cs_delta_r
| cs_ind (trs : list (list mvp_cstep))
| cs_app (trA trB trf tra : list mvp_cstep).
Definition mvp_ctrace := list mvp_cstep.

(** Run 23 (coordinator ruling 1): a fourth field [mvp_fasb], a MODE flag
    read only by the conversion oracle [NestedMvpConv.mvp_cv_upind] (the
    type-level [conv_up_Ind] case).  Every oracle defined before run 23
    ([mvp_orc_none], [mvp_orc_base], [mvp_orc_check], [mvp_orc_memo]) has it
    OFF, so every gate run at them keeps exactly its acceptance; only the
    run 23 arm passes [mvp_orc_fas orc]. *)
Class mvp_orc := { mvp_upb : sort -> sort -> bool; mvp_tbl : list (term × term × mvp_ctrace); mvp_extb : bool;
  mvp_fasb : bool }.

Definition mvp_orc_none : mvp_orc := {| mvp_upb := fun _ _ => false; mvp_tbl := []; mvp_extb := false; mvp_fasb := false |}.

(** The same inputs with the mode flag off: the inputs as they were at E2
    stage 4. *)
Definition mvp_orc_base (orc : mvp_orc) : mvp_orc :=
  {| mvp_upb := @mvp_upb orc; mvp_tbl := @mvp_tbl orc; mvp_extb := false; mvp_fasb := false |}.

Definition mvp_sort_leqb (chk : Universe.t -> Universe.t -> bool) (s s' : sort) : bool :=
  match s, s' with
  | sType u, sType u' => chk u u'
  | sProp, sProp => true
  | sSProp, sSProp => true
  | _, _ => false
  end.

(** The universe state is prepared once, by the [let]. *)
Definition mvp_orc_check (ϕ : UnivConstraintSet.t) (tbl : list (term × term × mvp_ctrace)) : mvp_orc :=
  let chk := leq0_universe_check ϕ in
  {| mvp_upb := mvp_sort_leqb chk; mvp_tbl := tbl; mvp_extb := true; mvp_fasb := false |}.

(** The candidate pairs are decided once, by the [let]; a lift is then
    accepted when it is one of the candidates that passed.  [pairs] is
    untrusted. *)
Definition mvp_orc_memo (ϕ : UnivConstraintSet.t) (pairs : list (Sort.t × Sort.t))
  (tbl : list (term × term × mvp_ctrace)) : mvp_orc :=
  let chk := leq0_universe_check ϕ in
  let ok := filter (fun p => mvp_sort_leqb chk p.1 p.2) pairs in
  {| mvp_upb := fun s s' => existsb (fun p => (p.1 == s) && (p.2 == s')) ok; mvp_tbl := tbl; mvp_extb := true; mvp_fasb := false |}.

(** Run 23: the same inputs with the [conv_up_Ind] mode on (and the
    extension flag on, which the oracle reads first). *)
Definition mvp_orc_fas (orc : mvp_orc) : mvp_orc :=
  {| mvp_upb := @mvp_upb orc; mvp_tbl := @mvp_tbl orc; mvp_extb := true; mvp_fasb := true |}.

Class mvp_up_sound {orc : mvp_orc} (ϕ : UnivConstraintSet.t) : Prop :=
  mvp_up_sound_prf : forall s s', mvp_upb s s' -> leq_sort ϕ s s'.

(** One oracle accepts at least the lifts another does, and has the mode
    flag on when the other has. *)
Definition mvp_up_le (o1 o2 : mvp_orc) : Prop :=
  (forall s s', @mvp_upb o1 s s' -> @mvp_upb o2 s s') /\ (@mvp_extb o1 -> @mvp_extb o2) /\
  (@mvp_fasb o1 -> @mvp_fasb o2).

Lemma mvp_up_none_le orc : mvp_up_le mvp_orc_none orc.
Proof. split; [intros s s'|split]; cbn; discriminate. Qed.

Lemma mvp_up_base_le orc : mvp_up_le (mvp_orc_base orc) orc.
Proof. split; [intros s s' h; exact h|split; cbn; discriminate]. Qed.

Lemma mvp_up_base_sound {orc : mvp_orc} ϕ : mvp_up_sound ϕ -> @mvp_up_sound (mvp_orc_base orc) ϕ.
Proof. intros h s s'. exact (h s s'). Qed.

Lemma mvp_up_fas_sound {orc : mvp_orc} ϕ : mvp_up_sound ϕ -> @mvp_up_sound (mvp_orc_fas orc) ϕ.
Proof. intros h s s'. exact (h s s'). Qed.

Lemma mvp_up_none_sound ϕ : @mvp_up_sound mvp_orc_none ϕ.
Proof. intros s s'; cbn; discriminate. Qed.

Lemma mvp_up_check_sound ϕ tbl : @mvp_up_sound (mvp_orc_check ϕ tbl) ϕ.
Proof.
  intros [| |u] [| |u']; cbn; try discriminate; try exact (fun _ => I).
  intros h. exact (proj1 (leq0_universe_check_spec ϕ u u') h).
Qed.

Lemma mvp_up_memo_sound ϕ pairs tbl : @mvp_up_sound (mvp_orc_memo ϕ pairs tbl) ϕ.
Proof.
  intros s s'. cbn. move=> /existsb_exists [[a b] [hin heq]].
  apply filter_In in hin as [_ hok]. cbn in heq, hok.
  destruct (eqb_spec a s) as [e1|]; [|discriminate]. destruct (eqb_spec b s') as [e2|]; [|discriminate]. subst a b.
  exact (mvp_up_check_sound ϕ tbl s s' hok).
Qed.

Lemma mvp_up_sound_sub {orc : mvp_orc} ϕ ϕ' :
  UnivConstraintSet.Subset ϕ ϕ' -> mvp_up_sound ϕ -> mvp_up_sound ϕ'.
Proof. intros hs h s s' hb. exact (leq_sort_subset _ _ _ _ hs (h s s' hb)). Qed.

Lemma mvp_up_sound_ext {orc : mvp_orc} (Σ : global_env_ext) :
  mvp_up_sound (global_constraints Σ.1) -> mvp_up_sound (global_ext_constraints Σ).
Proof.
  apply mvp_up_sound_sub. intros c hc. rw /global_ext_constraints.
  apply UnivConstraintSet.union_spec. now right.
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
(** The application-aware inference as it was before E2 (no lift case), kept
    as a reference: [mvp_infer_app] with the oracle [mvp_up_none] is this
    function ([mvp_infer_app_none]). *)
Section InferAppE1.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool).

Fixpoint mvp_infer_app_e1 (Γ : context) (t : term) {struct t} : option term :=
  match t with
  | tRel n => option_map (fun d => lift0 (S n) d.(decl_type)) (nth_error Γ n)
  | tSort s => Some (tSort (Sort.super s))
  | tProd na s1 s2 A B =>
    if relevance_of_sort s1 == binder_relevance na then
      match mvp_infer_app_e1 Γ A, mvp_infer_app_e1 (Γ ,, vass na s1 A) B with
      | Some (tSort s1'), Some (tSort s2') =>
        if (s1' == s1) && (s2' == s2) then Some (tSort (Sort.sort_of_product s1 s2)) else None
      | _, _ => None
      end
    else None
  | tApp na sA sB A B f a =>
    if relevance_of_sort sA == binder_relevance na then
      match mvp_infer_app_e1 Γ A, mvp_infer_app_e1 (Γ ,, vass na sA A) B, mvp_infer_app_e1 Γ f, mvp_infer_app_e1 Γ a with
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
            match d.(decl_body), mvp_infer_app_e1 Γ a with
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
              match d.(decl_body), mvp_infer_app_e1 Γ a with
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

End InferAppE1.

(** Run 23: a syntactic arity lifted along [arity_up] is typed at
    [arity_up_sort] (by [type_Prod] down the spine, [type_Sort] at the end). *)
Lemma mvp_arity_up_typed {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) s' T :
  forall Γ sT, Σ ;;; Γ |- T : tSort sT -> isSome (arity_concl T) -> wf_sort Σ s' ->
  Σ ;;; Γ |- arity_up T s' : tSort (arity_up_sort T s').
Proof.
  induction T; intros Γ sT hT hc hws; cbn in hc |- *; try discriminate.
  - exact (type_Sort _ _ _ (typing_wf_local hT) hws).
  - destruct (PCUICAlphaAdmissible.inversion_tProd hT) as [hA hB].
    exact (type_Prod _ _ _ _ _ _ _ hA (IHT2 _ _ hB hc hws)).
Qed.

Section InferApp.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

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
  | tUp s s' A =>
    match mvp_infer_app Γ A with
    | Some TA => if (TA == tSort s) && mvp_upb s s' then Some (tSort s') else None
    | None => None
    end
  (* Run 23 (ruling 2): the arity lift, by [type_UpA], read only at an oracle
     with [mvp_fasb] (every oracle record before run 23 has it false, so the
     inference of every earlier gate is unchanged, [mvp_infer_app_upa_off]).
     The lifted arity is then typed at [arity_up_sort], [mvp_arity_up_typed]. *)
  | tUpA T s' f =>
    if mvp_fasb then
      match T with
      | tProd na sA sB A B =>
        match mvp_infer_app Γ f, mvp_infer_app Γ T, arity_concl B with
        | Some Tf, Some (tSort _), Some s =>
          if (Tf == T) && arity_relevant T && mvp_upb s s' then Some (arity_up T s') else None
        | _, _, _ => None
        end
      | _ => None
      end
    else None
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
    destruct (mvp_infer lk oki0 Γ t1) eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer lk oki0 _ t2) eqn:e2; [|destruct t; try discriminate; destruct s3; discriminate].
    rw (IHt2 _ _ e2). exact.
  - destruct (lk _) as [[cb|]|]; try discriminate.
    destruct (oki0 _ _) eqn:ho; [|discriminate]. now rw (hoki0 _ _ ho).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki0 _ _) eqn:ho; cbn; [|discriminate]. rw (hoki0 _ _ ho). cbn.
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer lk oki0 Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki0 _ _) eqn:ho; cbn; [|discriminate]. rw (hoki0 _ _ ho). cbn.
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer lk oki0 Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
Qed.

Lemma mvp_check_app_of_check (oki0 : universes_decl -> Instance.t -> bool)
  (hoki0 : forall ud u, oki0 ud u -> oki ud u) Γ t T :
  mvp_check lk oki0 Γ t T -> mvp_check_app Γ t T.
Proof.
  rw /mvp_check /mvp_check_app. destruct (mvp_infer lk oki0 Γ t) eqn:e; [|discriminate].
  now rw (mvp_infer_app_of_infer oki0 hoki0 t Γ _ e).
Qed.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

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
  - (* E2: the lift, by [type_Up] *)
    cbn in hu. move/andP: hu => [/andP [_ hs'] huA].
    destruct (mvp_infer_app Γ t) as [TA|] eqn:hA; [|discriminate].
    destruct (TA == tSort s) eqn:e1; [|discriminate]. apply eqb_eq in e1. subst TA.
    destruct (mvp_upb s s') eqn:e2; [|discriminate]. cbn in hi. injection hi as <-.
    apply type_Up; [exact (IHt _ _ hA hw huA)|now apply/wf_sort_reflect|].
    exact (mvp_up_sound_ext Σ hup _ _ e2).
  - (* run 23: the arity lift, by [type_UpA] *)
    cbn in hu. move/andP: hu => [/andP [huT hs'] huf].
    destruct mvp_fasb; [|discriminate].
    destruct t1 as [| | | | |na sA sB A B| | | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_infer_app Γ t2) as [Tf|] eqn:hf; [|discriminate].
    destruct (mvp_infer_app Γ (tProd na sA sB A B)) as [[]|] eqn:hT; try discriminate.
    destruct (arity_concl B) as [sc|] eqn:hc; [|discriminate].
    destruct (Tf == _) eqn:e1; [|discriminate]. apply eqb_eq in e1. subst Tf.
    destruct (arity_relevant _) eqn:er; [|discriminate].
    destruct (mvp_upb sc s') eqn:e2; [|discriminate]. cbn in hi. injection hi as <-.
    have hws : wf_sort Σ s' by apply/wf_sort_reflect.
    pose proof (IHt1 _ _ hT hw huT) as hTT.
    refine (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ (IHt2 _ _ hf hw huf) hTT hc er hws (mvp_up_sound_ext Σ hup _ _ e2) _).
    refine (mvp_arity_up_typed Σ s' _ _ _ hTT _ hws). cbn. by rw hc.
Qed.

Corollary mvp_check_app_sound Γ t T : mvp_check_app Γ t T -> wf_local Σ Γ -> wf_universes Σ t -> Σ ;;; Γ |- t : T.
Proof.
  rw /mvp_check_app. destruct (mvp_infer_app Γ t) as [T'|] eqn:h; [|discriminate]. intros e. apply eqb_eq in e. subst T'.
  exact (mvp_infer_app_sound t Γ _ h).
Qed.
End Sound.
End InferApp.

(** E2 stage 1.  With the oracle that refuses every lift, the inference is
    the function it was before E2. *)
Lemma mvp_infer_app_none lk oki t :
  forall Γ, mvp_infer_app lk oki (orc := mvp_orc_none) Γ t = mvp_infer_app_e1 lk oki Γ t.
Proof.
  induction t using term_forall_list_ind; intros Γ; cbn; try reflexivity.
  - rw IHt1 IHt2. reflexivity.
  - rw IHt1 IHt2 IHt3 IHt4. reflexivity.
  - destruct (lk _) as [d|]; [|reflexivity].
    destruct d as [|mdecl]; [reflexivity|]. destruct nth_error as [idecl|]; [|reflexivity].
    match goal with |- (if _ && ?b then _ else _) = (if _ && ?b' then _ else _) =>
      enough (hb : b = b') by (rw hb; reflexivity) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try reflexivity.
    rw Pa. destruct (decl_body d); [reflexivity|]. destruct (mvp_infer_app_e1 lk oki Γ a); [|reflexivity].
    rw IHX. reflexivity.
  - destruct (lk _) as [d|]; [|reflexivity].
    destruct d as [|mdecl]; [reflexivity|]. destruct nth_error as [idecl|]; [|reflexivity].
    destruct nth_error as [cdecl|]; [|reflexivity].
    match goal with |- (if _ && ?b then _ else _) = (if _ && ?b' then _ else _) =>
      enough (hb : b = b') by (rw hb; reflexivity) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try reflexivity.
    rw Pa. destruct (decl_body d); [reflexivity|]. destruct (mvp_infer_app_e1 lk oki Γ a); [|reflexivity].
    rw IHX. reflexivity.
  - destruct (mvp_infer_app lk oki Γ t); [|reflexivity]. rw andb_false_r. reflexivity.
Qed.

(** The inference grows with the oracle. *)
Lemma mvp_infer_app_up_mono lk oki (up1 up2 : mvp_orc) (hle : mvp_up_le up1 up2) t :
  forall Γ T, mvp_infer_app lk oki (orc := up1) Γ t = Some T -> mvp_infer_app lk oki (orc := up2) Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_app lk oki (orc := up1) Γ t1) eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_app lk oki (orc := up1) _ t2) eqn:e2; [|destruct t; try discriminate; destruct s3; discriminate].
    rw (IHt2 _ _ e2). exact.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_app lk oki (orc := up1) Γ t1) eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_app lk oki (orc := up1) _ t2) eqn:e2; [|discriminate]. rw (IHt2 _ _ e2).
    destruct (mvp_infer_app lk oki (orc := up1) Γ t3) eqn:e3; [|discriminate]. rw (IHt3 _ _ e3).
    destruct (mvp_infer_app lk oki (orc := up1) Γ t4) eqn:e4; [|discriminate]. rw (IHt4 _ _ e4). exact.
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki _ _); cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_app lk oki (orc := up1) Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki _ _); cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_app lk oki (orc := up1) Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
  - destruct (mvp_infer_app lk oki (orc := up1) Γ t) eqn:e1; [|discriminate]. rw (IHt _ _ e1).
    destruct (_ == _); [|discriminate]. cbn. destruct (@mvp_upb up1 s s') eqn:e2; [|discriminate].
    now rw (proj1 hle _ _ e2).
  - destruct (@mvp_fasb up1) eqn:ef; [|discriminate]. rw (proj2 (proj2 hle) ef).
    destruct t1 as [| | | | |na sA sB A B| | | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_infer_app lk oki (orc := up1) Γ t2) eqn:e1; [|discriminate]. rw (IHt2 _ _ e1).
    destruct (mvp_infer_app lk oki (orc := up1) Γ (tProd na sA sB A B)) as [[]|] eqn:e3; try discriminate.
    rw (IHt1 _ _ e3).
    destruct (arity_concl B); [|discriminate].
    destruct (_ == _), (arity_relevant _); cbn; try discriminate.
    destruct (@mvp_upb up1 _ s') eqn:e2; [|discriminate]. now rw (proj1 hle _ _ e2).
Qed.

Lemma mvp_check_app_up_mono lk oki (up1 up2 : mvp_orc) (hle : mvp_up_le up1 up2) Γ t T :
  mvp_check_app lk oki (orc := up1) Γ t T -> mvp_check_app lk oki (orc := up2) Γ t T.
Proof.
  rw /mvp_check_app. destruct (mvp_infer_app lk oki (orc := up1) Γ t) eqn:e; [|discriminate].
  now rw (mvp_infer_app_up_mono lk oki up1 up2 hle t Γ _ e).
Qed.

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
    + apply declared_instance_univs_equiv. rw wf_universeb_instance_forall in hw. now apply/wf_instanceP.
    + now apply eqb_eq in hl.
    + intros v _ x hx. exfalso.
      apply UnivConstraintSet.is_empty_spec in he.
      rw /subst_instance /subst_instance_cstrs in hx.
      rw (UnivConstraintSetProp.fold_1b _ _ he) in hx.
      now apply UnivConstraintSetFact.empty_iff in hx.
Qed.

(** * E2 stage 1b: the closed inference with lifts

    Closed key arguments are not checked by [mvp_infer_app] but by the closed
    inference [mvp_infer] (no application, no conversion), which the closed
    gate shares.  [mvp_infer_up] is [mvp_infer] with the lift case of
    [mvp_infer_app]: with the inputs that refuse every lift it IS [mvp_infer]
    ([mvp_infer_up_none]); every result is a result of [mvp_infer_app]
    ([mvp_infer_up_app]), which gives its soundness.  [mvp_levels_upb] is the
    level test [mvp_levels_okb] with a lift case, asking the oracle again so
    that it is the old test at the trivial inputs. *)
Section InferUp.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.

Fixpoint mvp_infer_up (Γ : context) (t : term) {struct t} : option term :=
  match t with
  | tRel n => option_map (fun d => lift0 (S n) d.(decl_type)) (nth_error Γ n)
  | tSort s => Some (tSort (Sort.super s))
  | tProd na s1 s2 A B =>
    if relevance_of_sort s1 == binder_relevance na then
      match mvp_infer_up Γ A, mvp_infer_up (Γ ,, vass na s1 A) B with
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
            match d.(decl_body), mvp_infer_up Γ a with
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
              match d.(decl_body), mvp_infer_up Γ a with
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
  | tUp s s' A =>
    match mvp_infer_up Γ A with
    | Some TA => if (TA == tSort s) && mvp_upb s s' then Some (tSort s') else None
    | None => None
    end
  | _ => None
  end.

Definition mvp_check_up Γ t T : bool :=
  match mvp_infer_up Γ t with Some T' => T' == T | None => false end.

Fixpoint mvp_levels_upb (L : LevelSet.t) (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort s => mvp_sort_okb L s
  | tProd _ s1 s2 A B => mvp_sort_okb L s1 && mvp_sort_okb L s2 && mvp_levels_upb L A && mvp_levels_upb L B
  | tConst _ u => forallb (mvp_univ_okb L) u
  | tInd _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_upb L) args
  | tConstruct _ _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_upb L) args
  | tUp s s' A => mvp_upb s s' && mvp_sort_okb L s && mvp_sort_okb L s' && mvp_levels_upb L A
  | _ => false
  end.

End InferUp.

Lemma mvp_infer_up_none lk oki t :
  forall Γ, mvp_infer_up lk oki (orc := mvp_orc_none) Γ t = mvp_infer lk oki Γ t.
Proof.
  induction t using term_forall_list_ind; intros Γ; cbn; try reflexivity.
  - rw IHt1 IHt2. reflexivity.
  - destruct (lk _) as [d|]; [|reflexivity].
    destruct d as [|mdecl]; [reflexivity|]. destruct nth_error as [idecl|]; [|reflexivity].
    match goal with |- (if _ && ?b then _ else _) = (if _ && ?b' then _ else _) =>
      enough (hb : b = b') by (rw hb; reflexivity) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try reflexivity.
    rw Pa. destruct (decl_body d); [reflexivity|]. destruct (mvp_infer lk oki Γ a); [|reflexivity].
    rw IHX. reflexivity.
  - destruct (lk _) as [d|]; [|reflexivity].
    destruct d as [|mdecl]; [reflexivity|]. destruct nth_error as [idecl|]; [|reflexivity].
    destruct nth_error as [cdecl|]; [|reflexivity].
    match goal with |- (if _ && ?b then _ else _) = (if _ && ?b' then _ else _) =>
      enough (hb : b = b') by (rw hb; reflexivity) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try reflexivity.
    rw Pa. destruct (decl_body d); [reflexivity|]. destruct (mvp_infer lk oki Γ a); [|reflexivity].
    rw IHX. reflexivity.
  - rw IHt. destruct (mvp_infer lk oki Γ t); [|reflexivity]. rw andb_false_r. reflexivity.
Qed.

Lemma mvp_check_up_none lk oki Γ t T :
  mvp_check_up lk oki (orc := mvp_orc_none) Γ t T = mvp_check lk oki Γ t T.
Proof. rw /mvp_check_up /mvp_check mvp_infer_up_none. reflexivity. Qed.

(** By computation: the lift arm reduces to [false] at these inputs. *)
Lemma mvp_levels_upb_none L t : mvp_levels_upb (orc := mvp_orc_none) L t = mvp_levels_okb L t.
Proof. reflexivity. Qed.

(** The closed inference only adds results. *)
Lemma mvp_infer_up_of_infer lk oki {orc : mvp_orc} t :
  forall Γ T, mvp_infer lk oki Γ t = Some T -> mvp_infer_up lk oki Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer lk oki Γ t1) eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer lk oki _ t2) eqn:e2; [|destruct t; try discriminate; destruct s3; discriminate].
    rw (IHt2 _ _ e2). exact.
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki _ _); cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer lk oki Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki _ _); cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer lk oki Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
Qed.

(** Monotone in the lookup, as [mvp_infer_mono]. *)
Lemma mvp_infer_up_mono (lk lk' : kername -> option global_decl) oki {orc : mvp_orc}
  (hlk : forall c d, lk c = Some d -> lk' c = Some d) t :
  forall Γ T, mvp_infer_up lk oki Γ t = Some T -> mvp_infer_up lk' oki Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_up lk oki Γ t1) eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_up lk oki _ t2) eqn:e2; [|destruct t; try discriminate; destruct s3; discriminate].
    rw (IHt2 _ _ e2). exact.
  - match goal with |- context [lk ?c] => destruct (lk c) as [d|] eqn:e; [|discriminate] end. rw (hlk _ _ e). exact.
  - match goal with |- context [lk ?c] => destruct (lk c) as [d|] eqn:e; [|discriminate] end. rw (hlk _ _ e).
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki _ _); cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_up lk oki Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
  - match goal with |- context [lk ?c] => destruct (lk c) as [d|] eqn:e; [|discriminate] end. rw (hlk _ _ e).
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki _ _); cbn; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_up lk oki Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
  - destruct (mvp_infer_up lk oki Γ t) as [TA|] eqn:e1; [|discriminate]. now rw (IHt _ _ e1).
Qed.

Lemma mvp_check_up_mono (lk lk' : kername -> option global_decl) oki {orc : mvp_orc}
  (hlk : forall c d, lk c = Some d -> lk' c = Some d) Γ t T :
  mvp_check_up lk oki Γ t T -> mvp_check_up lk' oki Γ t T.
Proof.
  rw /mvp_check_up. destruct (mvp_infer_up lk oki Γ t) eqn:e; [|discriminate].
  now rw (mvp_infer_up_mono lk lk' oki hlk t Γ _ e).
Qed.

(** Every result is a result of the inference with applications. *)
Lemma mvp_infer_up_app lk (oki0 oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}
  (hoki0 : forall ud u, oki0 ud u -> oki ud u) t :
  forall Γ T, mvp_infer_up lk oki0 Γ t = Some T -> mvp_infer_app lk oki Γ t = Some T.
Proof.
  induction t using term_forall_list_ind; intros Γ T; cbn; try discriminate; auto.
  - destruct (_ == _); [|discriminate].
    destruct (mvp_infer_up lk oki0 Γ t1) eqn:e1; [|discriminate]. rw (IHt1 _ _ e1).
    destruct (mvp_infer_up lk oki0 _ t2) eqn:e2; [|destruct t; try discriminate; destruct s3; discriminate].
    rw (IHt2 _ _ e2). exact.
  - destruct (lk _) as [[cb|]|]; try discriminate.
    destruct (oki0 _ _) eqn:ho; [|discriminate]. now rw (hoki0 _ _ ho).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct (oki0 _ _) eqn:ho; cbn; [|discriminate]. rw (hoki0 _ _ ho). cbn.
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (ind_telescope ?m ?i ?u)] => generalize (List.rev (ind_telescope m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_up lk oki0 Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
  - destruct (lk _) as [d|]; [|discriminate].
    destruct d as [|mdecl]; [discriminate|]. destruct nth_error as [idecl|]; [|discriminate].
    destruct nth_error as [cdecl|]; [|discriminate].
    destruct (oki0 _ _) eqn:ho; cbn; [|discriminate]. rw (hoki0 _ _ ho). cbn.
    match goal with |- (if ?b then _ else _) = _ -> (if ?b' then _ else _) = _ =>
      enough (hb : b = true -> b' = true) by (destruct b; [intros h; now rw (hb eq_refl)|discriminate]) end.
    match goal with |- context [List.rev (cstr_telescope ?a ?m ?i ?u)] => generalize (List.rev (cstr_telescope a m i u)) as Δ end.
    induction X as [|a l Pa X IHX]; intros Δ; destruct Δ as [|d Δ]; cbn; try easy.
    destruct (decl_body d); [discriminate|]. destruct (mvp_infer_up lk oki0 Γ a) eqn:ea; [|discriminate].
    rw (Pa _ _ ea). move/andP => [h1 h2]. rw h1. exact (IHX _ h2).
  - destruct (mvp_infer_up lk oki0 Γ t) as [TA|] eqn:e1; [|discriminate]. now rw (IHt _ _ e1).
Qed.

Lemma mvp_check_up_app lk (oki0 oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}
  (hoki0 : forall ud u, oki0 ud u -> oki ud u) Γ t T :
  mvp_check_up lk oki0 Γ t T -> mvp_check_app lk oki Γ t T.
Proof.
  rw /mvp_check_up /mvp_check_app. destruct (mvp_infer_up lk oki0 Γ t) eqn:e; [|discriminate].
  now rw (mvp_infer_up_app lk oki0 oki hoki0 t Γ _ e).
Qed.

Lemma mvp_levels_upb_wf {cf : checker_flags} {orc : mvp_orc} (Σ : global_env_ext) L t :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_levels_upb L t -> wf_universes Σ t.
Proof.
  intros hL. have hu := fun u => mvp_univ_okb_wf Σ L u hL.
  induction t using term_forall_list_ind; cbn; try discriminate; try reflexivity.
  - exact (mvp_sort_okb_wf Σ L s hL).
  - move=> /andP [/andP [/andP [h1 h2] h3] h4].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt1 h3) (IHt2 h4). reflexivity.
  - intros h. solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [/andP [/andP [_ h1] h2] h3].
    rw /wf_universes /= -/(wf_universes Σ t) (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt h3). reflexivity.
Qed.

(** Run 32 (N4): the level test with the lift and the application cases.
    It is the level test [mvp_levels_okb] with two more term formers: a
    lift [tUp s s' A] (both sorts and the body are tested; that [s <= s']
    is not the business of this test, the inference checks it) and an
    annotated application.  It does not read the oracle.  It is used with
    the application-aware inference [mvp_infer_app], which types both. *)
Fixpoint mvp_levels_wb (L : LevelSet.t) (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort s => mvp_sort_okb L s
  | tProd _ s1 s2 A B => mvp_sort_okb L s1 && mvp_sort_okb L s2 && mvp_levels_wb L A && mvp_levels_wb L B
  | tApp _ s1 s2 A B f a =>
    mvp_sort_okb L s1 && mvp_sort_okb L s2 && mvp_levels_wb L A && mvp_levels_wb L B &&
    mvp_levels_wb L f && mvp_levels_wb L a
  | tConst _ u => forallb (mvp_univ_okb L) u
  | tInd _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_wb L) args
  | tConstruct _ _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_wb L) args
  | tUp s s' A => mvp_sort_okb L s && mvp_sort_okb L s' && mvp_levels_wb L A
  | _ => false
  end.

Lemma mvp_levels_wb_wf {cf : checker_flags} (Σ : global_env_ext) L t :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_levels_wb L t -> wf_universes Σ t.
Proof.
  intros hL. have hu := fun u => mvp_univ_okb_wf Σ L u hL.
  induction t using term_forall_list_ind; cbn; try discriminate; try reflexivity.
  - exact (mvp_sort_okb_wf Σ L s hL).
  - move=> /andP [/andP [/andP [h1 h2] h3] h4].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt1 h3) (IHt2 h4). reflexivity.
  - move=> /andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) -/(wf_universes Σ t3) -/(wf_universes Σ t4)
      (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt1 h3) (IHt2 h4) (IHt3 h5) (IHt4 h6). reflexivity.
  - intros h. solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [/andP [h1 h2] h3].
    rw /wf_universes /= -/(wf_universes Σ t) (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt h3). reflexivity.
Qed.

(** The old level test is a particular case. *)
Lemma mvp_levels_wb_of_okb L t : mvp_levels_okb L t -> mvp_levels_wb L t.
Proof.
  induction t using term_forall_list_ind; cbn; try discriminate; try reflexivity; try (intros h; exact h).
  - move=> /andP [/andP [/andP [-> ->] h3] h4]. rw (IHt1 h3) (IHt2 h4). reflexivity.
  - move=> /andP [-> ha]. cbn. solve_all.
  - move=> /andP [-> ha]. cbn. solve_all.
Qed.

(** Run 175 (cert 23, decision (c)): the level test with a switch [p] for
    [Prop].  At [p = true] a sort [Prop] is also accepted (it is well formed
    exactly when [use_sprop = false]); [SProp] is never accepted.  At
    [p = false] it is [mvp_levels_wb] ([mvp_levels_wbx_false]).  It is read
    only by the capture binder check [mvp_cap_binder_wb] (NestedMvpTarget.v),
    at the switch [mvp_px], whose soundness class [mvp_px_sound] gives
    [use_sprop = false]; [mvp_levels_wb] and [mvp_sort_okb] and their other
    callers are unchanged. *)
Definition mvp_sort_okbx (p : bool) (L : LevelSet.t) (s : sort) : bool :=
  match s with sProp => p | _ => mvp_sort_okb L s end.

Fixpoint mvp_levels_wbx (p : bool) (L : LevelSet.t) (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort s => mvp_sort_okbx p L s
  | tProd _ s1 s2 A B => mvp_sort_okbx p L s1 && mvp_sort_okbx p L s2 && mvp_levels_wbx p L A && mvp_levels_wbx p L B
  | tApp _ s1 s2 A B f a =>
    mvp_sort_okbx p L s1 && mvp_sort_okbx p L s2 && mvp_levels_wbx p L A && mvp_levels_wbx p L B &&
    mvp_levels_wbx p L f && mvp_levels_wbx p L a
  | tConst _ u => forallb (mvp_univ_okb L) u
  | tInd _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_wbx p L) args
  | tConstruct _ _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_wbx p L) args
  | tUp s s' A => mvp_sort_okbx p L s && mvp_sort_okbx p L s' && mvp_levels_wbx p L A
  | _ => false
  end.

Lemma mvp_sort_okbx_false L s : mvp_sort_okbx false L s = mvp_sort_okb L s.
Proof. by destruct s. Qed.

(** The old level test is the case [p = false]. *)
Lemma mvp_levels_wbx_false L t : mvp_levels_wbx false L t = mvp_levels_wb L t.
Proof.
  induction t using term_forall_list_ind; cbn; rw ?mvp_sort_okbx_false; try reflexivity.
  - by rw IHt1 IHt2.
  - by rw IHt1 IHt2 IHt3 IHt4.
  - f_equal. solve_all.
  - f_equal. solve_all.
  - by rw IHt.
Qed.

Lemma mvp_sort_okbx_wf {cf : checker_flags} (Σ : global_env_ext) (p : bool) L s : (p -> use_sprop = false) ->
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_sort_okbx p L s -> on_sortb (wf_universeb Σ) s.
Proof.
  intros hp hL. destruct s as [| |u]; cbn; try discriminate.
  - intros h. rw (hp h). reflexivity.
  - exact (mvp_univ_okb_wf Σ L u hL).
Qed.

Lemma mvp_levels_wbx_wf {cf : checker_flags} (Σ : global_env_ext) (p : bool) L t : (p -> use_sprop = false) ->
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_levels_wbx p L t -> wf_universes Σ t.
Proof.
  intros hp hL. have hu := fun u => mvp_univ_okb_wf Σ L u hL.
  have hs := fun s => mvp_sort_okbx_wf Σ p L s hp hL.
  induction t using term_forall_list_ind; cbn; try discriminate; try reflexivity.
  - exact (hs s).
  - move=> /andP [/andP [/andP [h1 h2] h3] h4].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) (hs _ h1) (hs _ h2) (IHt1 h3) (IHt2 h4). reflexivity.
  - move=> /andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) -/(wf_universes Σ t3) -/(wf_universes Σ t4)
      (hs _ h1) (hs _ h2) (IHt1 h3) (IHt2 h4) (IHt3 h5) (IHt4 h6). reflexivity.
  - intros h. solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [/andP [h1 h2] h3].
    rw /wf_universes /= -/(wf_universes Σ t) (hs _ h1) (hs _ h2) (IHt h3). reflexivity.
Qed.

(** Run 35 (N3): the level test of an open key argument.  It is
    [mvp_levels_wb] with one more case, a lambda (both sorts, the domain,
    the codomain and the body are tested).  It does not read the oracle.
    It is used only by the open argument class [mvp_open_arg_ib] of
    [NestedMvpTarget].  (The sort [Prop] is still refused, as by
    [mvp_sort_okb]: its well-formedness depends on the checker flag
    [use_sprop], which the gate does not read.) *)
Fixpoint mvp_levels_xb (L : LevelSet.t) (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort s => mvp_sort_okb L s
  | tProd _ s1 s2 A B => mvp_sort_okb L s1 && mvp_sort_okb L s2 && mvp_levels_xb L A && mvp_levels_xb L B
  | tLambda _ s1 s2 A B b =>
    mvp_sort_okb L s1 && mvp_sort_okb L s2 && mvp_levels_xb L A && mvp_levels_xb L B && mvp_levels_xb L b
  | tApp _ s1 s2 A B f a =>
    mvp_sort_okb L s1 && mvp_sort_okb L s2 && mvp_levels_xb L A && mvp_levels_xb L B &&
    mvp_levels_xb L f && mvp_levels_xb L a
  | tConst _ u => forallb (mvp_univ_okb L) u
  | tInd _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_xb L) args
  | tConstruct _ _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_xb L) args
  | tUp s s' A => mvp_sort_okb L s && mvp_sort_okb L s' && mvp_levels_xb L A
  | _ => false
  end.

Lemma mvp_levels_xb_wf {cf : checker_flags} (Σ : global_env_ext) L t :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_levels_xb L t -> wf_universes Σ t.
Proof.
  intros hL. have hu := fun u => mvp_univ_okb_wf Σ L u hL.
  induction t using term_forall_list_ind; cbn; try discriminate; try reflexivity.
  - exact (mvp_sort_okb_wf Σ L s hL).
  - move=> /andP [/andP [/andP [h1 h2] h3] h4].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt1 h3) (IHt2 h4). reflexivity.
  - move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) -/(wf_universes Σ t3)
      (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt1 h3) (IHt2 h4) (IHt3 h5). reflexivity.
  - move=> /andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) -/(wf_universes Σ t3) -/(wf_universes Σ t4)
      (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt1 h3) (IHt2 h4) (IHt3 h5) (IHt4 h6). reflexivity.
  - intros h. solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [/andP [h1 h2] h3].
    rw /wf_universes /= -/(wf_universes Σ t) (mvp_sort_okb_wf Σ L _ hL h1) (mvp_sort_okb_wf Σ L _ hL h2) (IHt h3). reflexivity.
Qed.

(** Run 36 (decision P): the level test of an open key argument that also
    accepts the sort [Prop].  The sort test is [mvp_sort_okb] first; only
    when it refuses is a [Prop] accepted.  The sort [Prop] is well formed
    exactly when the checker flag [use_sprop] is off ([on_sortb]), so the
    soundness lemma [mvp_levels_pb_wf] takes that as a premise.  Read only
    by [mvp_open_arg_pb] of [NestedMvpTarget], behind the switch [mvp_px],
    which the live gate sets to [negb use_sprop]. *)
Definition mvp_sort_pb (L : LevelSet.t) (s : sort) : bool :=
  if mvp_sort_okb L s then true else match s with sProp => true | _ => false end.

Fixpoint mvp_levels_pb (L : LevelSet.t) (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort s => mvp_sort_pb L s
  | tProd _ s1 s2 A B => mvp_sort_pb L s1 && mvp_sort_pb L s2 && mvp_levels_pb L A && mvp_levels_pb L B
  | tLambda _ s1 s2 A B b =>
    mvp_sort_pb L s1 && mvp_sort_pb L s2 && mvp_levels_pb L A && mvp_levels_pb L B && mvp_levels_pb L b
  | tApp _ s1 s2 A B f a =>
    mvp_sort_pb L s1 && mvp_sort_pb L s2 && mvp_levels_pb L A && mvp_levels_pb L B &&
    mvp_levels_pb L f && mvp_levels_pb L a
  | tConst _ u => forallb (mvp_univ_okb L) u
  | tInd _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_pb L) args
  | tConstruct _ _ u args => forallb (mvp_univ_okb L) u && forallb (mvp_levels_pb L) args
  | tUp s s' A => mvp_sort_pb L s && mvp_sort_pb L s' && mvp_levels_pb L A
  | _ => false
  end.

Lemma mvp_sort_pb_wf {cf : checker_flags} (Σ : global_env_ext) L s : use_sprop = false ->
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_sort_pb L s -> on_sortb (wf_universeb Σ) s.
Proof.
  intros hsp hL. rw /mvp_sort_pb. destruct (mvp_sort_okb L s) eqn:e.
  - intros _. exact (mvp_sort_okb_wf Σ L s hL e).
  - destruct s; cbn; try discriminate. rw hsp. reflexivity.
Qed.

Lemma mvp_levels_pb_wf {cf : checker_flags} (Σ : global_env_ext) L t : use_sprop = false ->
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_levels_pb L t -> wf_universes Σ t.
Proof.
  intros hsp hL. have hu := fun u => mvp_univ_okb_wf Σ L u hL.
  have hs := fun s => mvp_sort_pb_wf Σ L s hsp hL.
  induction t using term_forall_list_ind; cbn; try discriminate; try reflexivity.
  - exact (hs s).
  - move=> /andP [/andP [/andP [h1 h2] h3] h4].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) (hs _ h1) (hs _ h2) (IHt1 h3) (IHt2 h4). reflexivity.
  - move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) -/(wf_universes Σ t3)
      (hs _ h1) (hs _ h2) (IHt1 h3) (IHt2 h4) (IHt3 h5). reflexivity.
  - move=> /andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6].
    rw /wf_universes /= -/(wf_universes Σ t1) -/(wf_universes Σ t2) -/(wf_universes Σ t3) -/(wf_universes Σ t4)
      (hs _ h1) (hs _ h2) (IHt1 h3) (IHt2 h4) (IHt3 h5) (IHt4 h6). reflexivity.
  - intros h. solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [hi ha]. apply/andP; split; solve_all.
  - move=> /andP [/andP [h1 h2] h3].
    rw /wf_universes /= -/(wf_universes Σ t) (hs _ h1) (hs _ h2) (IHt h3). reflexivity.
Qed.

(** Run 36 (P): the two level tests of the open class as one premise:
    the old one, or (only when the switch [b] is on, and [b] implies
    [use_sprop = false]) the one that accepts [Prop]. *)
Lemma mvp_levels_xpb_wf {cf : checker_flags} (Σ : global_env_ext) L (b : bool) (hb : b = true -> use_sprop = false)
    a T (Γ : list context_decl) :
  LevelSet.Subset L (global_ext_levels Σ) ->
  ((mvp_levels_xb L a /\ mvp_levels_xb L T /\ forallb (fun d => mvp_levels_xb L d.(decl_type)) Γ) \/
   (b = true /\ mvp_levels_pb L a /\ mvp_levels_pb L T /\ forallb (fun d => mvp_levels_pb L d.(decl_type)) Γ)) ->
  wf_universes Σ a /\ wf_universes Σ T /\ forallb (fun d => wf_universes Σ d.(decl_type)) Γ.
Proof.
  intros hL [(h1 & h2 & h3)|(eb & h1 & h2 & h3)].
  - split; [exact (mvp_levels_xb_wf Σ L a hL h1)|]. split; [exact (mvp_levels_xb_wf Σ L T hL h2)|].
    apply forallb_forall. intros d hd. exact (mvp_levels_xb_wf Σ L _ hL (proj1 (forallb_forall _ _) h3 d hd)).
  - have hs := hb eb.
    split; [exact (mvp_levels_pb_wf Σ L a hs hL h1)|]. split; [exact (mvp_levels_pb_wf Σ L T hs hL h2)|].
    apply forallb_forall. intros d hd. exact (mvp_levels_pb_wf Σ L _ hs hL (proj1 (forallb_forall _ _) h3 d hd)).
Qed.

(** Soundness of the closed inference with lifts, in the form its users need:
    monomorphic instances, the level test for the universes. *)
Lemma mvp_check_up_sound {cf : checker_flags} {gc : GuardChecker} {orc : mvp_orc} (Σ : global_env_ext)
  {hup : mvp_up_sound (global_constraints Σ.1)} L Γ t T :
  LevelSet.Subset L (global_ext_levels Σ) ->
  mvp_check_up (lookup_env Σ.1) mvp_mono_inst Γ t T -> mvp_levels_upb L t ->
  wf_local Σ Γ -> Σ ;;; Γ |- t : T.
Proof.
  intros hL hck hlv hw.
  have hc := mvp_check_up_app (lookup_env Σ.1) mvp_mono_inst mvp_mono_inst (fun _ _ h => h) Γ t T hck.
  exact (mvp_check_app_sound (lookup_env Σ.1) mvp_mono_inst Σ (fun _ => eq_refl)
    (fun ud u h _ => mvp_mono_inst_sound Σ ud u h) (hup := hup) Γ t T hc hw (mvp_levels_upb_wf Σ L t hL hlv)).
Qed.

(* ---- run 212: merged from NestedMvpOrcTab.v ---- *)
Module NestedMvpOrcTab.
(** * Run 107: a lift oracle read from a precomputed answer table

    [mvp_orc_memo ϕ pairs tbl] ([NestedMvpInfer]) decides its candidate pairs
    with [leq0_universe_check ϕ] each time it is built; on the constraints of
    the quoted typing environment one query costs about 100 s (run 106), so a
    measurement that rebuilds it, or a run that tries several oracles, pays
    the whole table every time.

    [mvp_orc_tab ok tbl] accepts a lift exactly when the pair is listed in
    [ok].  It is sound for [leq_sort ϕ] as soon as every pair of [ok] passes
    the certified checker ([mvp_up_tab_sound]): the table is a certificate,
    checked once by a boolean, and the oracle itself never runs the checker.
    On a certified table it accepts the same lifts as [mvp_orc_memo ϕ ok tbl]
    ([mvp_up_tab_memo_le], [mvp_up_memo_tab_le]).  Nothing is wired into the
    gate.

    [mvp_tab_certw ϕ okw] certifies each pair against a SUBSET of [ϕ]: the
    constraints whose levels all lie in a level set [W] given with the pair
    (untrusted, typically the levels below the right-hand side).  Validity
    over a subset implies validity over [ϕ] ([leq_sort_subset]), whatever [W]
    is; on the quoted typing environment this replaces a query over all its
    constraints by a query over the few that can matter
    ([mvp_up_tabw_sound]). *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.UniversesDec MetaRocq.Common.Environment.
Import MetaRocq.PCUIC.PCUICAst.

Definition mvp_tab_certb (ϕ : UnivConstraintSet.t) (ok : list (Sort.t × Sort.t)) : bool :=
  let chk := leq0_universe_check ϕ in
  forallb (fun p => mvp_sort_leqb chk p.1 p.2) ok.

Definition mvp_orc_tab (ok : list (Sort.t × Sort.t)) (tbl : list (term × term × mvp_ctrace)) : mvp_orc :=
  {| mvp_upb := fun s s' => existsb (fun p => (p.1 == s) && (p.2 == s')) ok; mvp_tbl := tbl;
     mvp_extb := true; mvp_fasb := false |}.

Lemma mvp_tab_mem ok s s' :
  existsb (fun p : Sort.t × Sort.t => (p.1 == s) && (p.2 == s')) ok -> In (s, s') ok.
Proof.
  move=> /existsb_exists [[a b] [hin heq]]. cbn in heq.
  destruct (eqb_spec a s) as [e1|]; [|discriminate]. destruct (eqb_spec b s') as [e2|]; [|discriminate].
  now subst a b.
Qed.

Lemma mvp_up_tab_sound ϕ ok tbl : mvp_tab_certb ϕ ok -> @mvp_up_sound (mvp_orc_tab ok tbl) ϕ.
Proof.
  rw /mvp_tab_certb => /forallb_forall hok s s' /= hm.
  have hin := mvp_tab_mem _ _ _ hm. specialize (hok _ hin). cbn in hok.
  exact (mvp_up_check_sound ϕ tbl s s' hok).
Qed.

Lemma mvp_up_tab_fas_sound ϕ ok tbl : mvp_tab_certb ϕ ok -> @mvp_up_sound (mvp_orc_fas (mvp_orc_tab ok tbl)) ϕ.
Proof. intros h. apply mvp_up_fas_sound. now apply mvp_up_tab_sound. Qed.

Lemma mvp_up_tab_memo_le ϕ ok tbl : mvp_tab_certb ϕ ok -> mvp_up_le (mvp_orc_tab ok tbl) (mvp_orc_memo ϕ ok tbl).
Proof.
  rw /mvp_tab_certb => /forallb_forall hok. split; [|split; cbn; auto].
  intros s s' hm. cbn. apply existsb_exists. exists (s, s'). split; [|cbn; now rw !eqb_refl].
  apply filter_In. have hin := mvp_tab_mem _ _ _ hm. split; [exact hin|exact (hok _ hin)].
Qed.

Lemma mvp_up_memo_tab_le ϕ ok tbl : mvp_up_le (mvp_orc_memo ϕ ok tbl) (mvp_orc_tab ok tbl).
Proof.
  split; [|split; cbn; auto]. intros s s'. cbn. move=> /existsb_exists [p [hin heq]].
  apply existsb_exists. exists p. split; [|exact heq]. now apply filter_In in hin as [].
Qed.

(** Certification against restricted constraint sets. *)
Definition mvp_cstr_in (W : LevelSet.t) (c : UnivConstraint.t) : bool :=
  LevelSet.subset (Universe.levels c.1.1) W && LevelSet.subset (Universe.levels c.2) W.

Definition mvp_restrict (W : LevelSet.t) (ϕ : UnivConstraintSet.t) : UnivConstraintSet.t :=
  UnivConstraintSet.filter (mvp_cstr_in W) ϕ.

Lemma mvp_restrict_sub W ϕ : UnivConstraintSet.Subset (mvp_restrict W ϕ) ϕ.
Proof. intros c hc. now apply UnivConstraintSet.filter_spec in hc as []; [|intros ? ? ->]. Qed.

Definition mvp_tab_certw (ϕ : UnivConstraintSet.t) (okw : list ((Sort.t × Sort.t) × LevelSet.t)) : bool :=
  forallb (fun p => mvp_sort_leqb (leq0_universe_check (mvp_restrict p.2 ϕ)) p.1.1 p.1.2) okw.

Lemma mvp_up_tabw_sound ϕ okw tbl : mvp_tab_certw ϕ okw -> @mvp_up_sound (mvp_orc_tab (map fst okw) tbl) ϕ.
Proof.
  rw /mvp_tab_certw => /forallb_forall hok s s' /= hm.
  have hin := mvp_tab_mem _ _ _ hm. apply in_map_iff in hin as [[[a b] W] [e hin]]. cbn in e. injection e as -> ->.
  specialize (hok _ hin). cbn in hok.
  apply (leq_sort_subset _ _ _ _ (mvp_restrict_sub W ϕ)).
  exact (mvp_up_check_sound (mvp_restrict W ϕ) tbl s s' hok).
Qed.

Lemma mvp_up_tabw_fas_sound ϕ okw tbl : mvp_tab_certw ϕ okw ->
  @mvp_up_sound (mvp_orc_fas (mvp_orc_tab (map fst okw) tbl)) ϕ.
Proof. intros h. apply mvp_up_fas_sound. now apply mvp_up_tabw_sound. Qed.

(** The table obtained by keeping the candidates that certify is certified
    (the probe builds its table this way). *)
Definition mvp_tab_filterw (ϕ : UnivConstraintSet.t) (V : list ((Sort.t × Sort.t) × LevelSet.t)) :=
  filter (fun pw => mvp_tab_certw ϕ [pw]) V.

Lemma mvp_tab_filterw_cert ϕ V : mvp_tab_certw ϕ (mvp_tab_filterw ϕ V).
Proof.
  rw /mvp_tab_certw /mvp_tab_filterw. apply forallb_forall => x /filter_In [_ h].
  cbn in h. now move/andP: h => [h _].
Qed.

Lemma mvp_up_tab_filterw_sound ϕ V tbl :
  @mvp_up_sound (mvp_orc_fas (mvp_orc_tab (map fst (mvp_tab_filterw ϕ V)) tbl)) ϕ.
Proof. apply mvp_up_tabw_fas_sound, mvp_tab_filterw_cert. Qed.
End NestedMvpOrcTab.
