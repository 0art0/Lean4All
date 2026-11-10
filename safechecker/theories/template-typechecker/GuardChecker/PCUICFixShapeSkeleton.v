(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
     PCUICSigmaCalculus PCUICUnivSubst PCUICClosed PCUICCases PCUICAnnotationSkeleton
     PCUICGuardCorrectSpec PCUICNamelessDef.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICFixShapeNameless.
Import FixShape.

(** * The annotation skeleton of a block

    The guard runs on the annotation skeleton of a block, so its stability
    under instantiation and universe instantiation goes through the
    commutation of [annotation_skeleton] with them; the skeleton of a closed
    inductive block is closed; and the inductive a definition recurses on
    ([def_kn]) is read off the skeleton as well. *)

Set Default Goal Selector "!".

Lemma annotation_skeleton_rename f t :
  annotation_skeleton (rename f t) = rename f (annotation_skeleton t).
Proof.
  induction t in f |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_shift, map_branch_shift in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.

Lemma annotation_skeleton_up k s s' :
  (forall i, annotation_skeleton (s i) = s' i) ->
  forall i, annotation_skeleton (up k s i) = up k s' i.
Proof.
  intros h i. rw /up. destruct (k <=? i); cbn; [|reflexivity].
  rw annotation_skeleton_rename h //.
Qed.

Lemma annotation_skeleton_inst_gen s s' t :
  (forall i, annotation_skeleton (s i) = s' i) ->
  annotation_skeleton (inst s t) = inst s' (annotation_skeleton t).
Proof.
  induction t in s, s' |- * using term_forall_list_ind; intros hs; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_shift, map_branch_shift in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy;
    repeat progress (f_equal; solve_all; eauto using annotation_skeleton_up).
Qed.

Lemma annotation_skeleton_inst s t :
  annotation_skeleton (inst s t) = inst (fun i => annotation_skeleton (s i)) (annotation_skeleton t).
Proof. now apply annotation_skeleton_inst_gen. Qed.

Lemma skeleton_inst_mfix mfix σ :
  map skeleton_def (inst_mfix mfix σ) =
  inst_mfix (map skeleton_def mfix) (fun i => annotation_skeleton (σ i)).
Proof.
  rw /inst_mfix !map_map length_map. apply map_ext => d.
  rw /skeleton_def /map_def /map_def_su /=. f_equal.
  - apply annotation_skeleton_inst.
  - apply annotation_skeleton_inst_gen. now apply annotation_skeleton_up.
Qed.

Lemma subst_instance_sort_type0 u : subst_instance_sort u Sort.type0 = Sort.type0.
Proof.
  rw /subst_instance_sort /Sort.type0 /subst_instance /subst_instance_universe /Universe.make.
  rw Universe.concat_map_singleton. f_equal.
  apply Universe.eq_univ, LevelExprSet.eq_leibniz. intros x.
  cbn [subst_instance_level_expr]. rw Universes.spec_plus. cbn [fst snd subst_instance_level].
  rw /Universe.of_level. setoid_rewrite LevelExprSet.singleton_spec. split.
  - intros [x' [-> ->]]. reflexivity.
  - intros ->. exists LevelExpr.set. split; reflexivity.
Qed.

#[local] Hint Rewrite subst_instance_sort_type0 : map.

Lemma annotation_skeleton_subst_instance u t :
  annotation_skeleton (subst_instance u t) = subst_instance u (annotation_skeleton t).
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate, map_branch in *;
    cbn in *; autorewrite with map; unfold erased_context; autorewrite with map;
    cbn; solve_all; try easy; repeat progress (f_equal; solve_all).
  all: first [exact (eq_sym (subst_instance_sort_type0 u))|exact (subst_instance_sort_type0 u)].
Qed.

Lemma skeleton_subst_instance_mfix mfix u :
  map skeleton_def (subst_instance_mfix mfix u) = subst_instance_mfix (map skeleton_def mfix) u.
Proof.
  rw /subst_instance_mfix !map_map. apply map_ext => d.
  rw /skeleton_def /map_def_su /=. f_equal.
  - apply annotation_skeleton_subst_instance.
  - apply annotation_skeleton_subst_instance.
  - symmetry. apply subst_instance_sort_type0.
Qed.

(** ** Name erasure

    The guard runs on the skeleton with its binder names erased ([nl]),
    which commutes with the same operations ([PCUICFixShapeNameless.v]). *)

Lemma map_guard_skeleton mfix :
  map guard_skeleton_def mfix = map (map_def_anon nl nl) (map skeleton_def mfix).
Proof. rw map_map //. Qed.

Lemma guard_skeleton_inst_mfix mfix σ :
  map guard_skeleton_def (inst_mfix mfix σ) =
  inst_mfix (map guard_skeleton_def mfix) (fun i => nl (annotation_skeleton (σ i))).
Proof.
  rw /inst_mfix !map_map length_map. apply map_ext => d.
  rw /guard_skeleton_def /skeleton_def /map_def_anon /map_def /map_def_su /=. f_equal.
  - rw annotation_skeleton_inst. apply nl_inst.
  - erewrite annotation_skeleton_inst_gen; [|apply annotation_skeleton_up; intros; reflexivity].
    apply nl_inst_gen, nl_up. reflexivity.
Qed.

Lemma guard_skeleton_subst_instance_mfix mfix u :
  map guard_skeleton_def (subst_instance_mfix mfix u) =
  subst_instance_mfix (map guard_skeleton_def mfix) u.
Proof.
  rw /subst_instance_mfix !map_map. apply map_ext => d.
  rw /guard_skeleton_def /skeleton_def /map_def_anon /map_def_su /=. f_equal.
  - rw annotation_skeleton_subst_instance. apply nl_subst_instance.
  - rw annotation_skeleton_subst_instance. apply nl_subst_instance.
  - symmetry. apply subst_instance_sort_type0.
Qed.

Lemma length_erased_context Γ : #|erased_context Γ| = #|Γ|.
Proof. apply length_map. Qed.

Lemma closedn_ctx_erased k Γ : closedn_ctx k (erased_context Γ).
Proof.
  induction Γ as [|d Γ IH]; [reflexivity|].
  change (erased_context (d :: Γ)) with (vass d.(decl_name) Sort.type0 (tSort Sort.type0) :: erased_context Γ).
  rw closedn_ctx_cons IH //.
Qed.

Lemma closedn_annotation_skeleton k t : closedn k t -> closedn k (annotation_skeleton t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    unfold test_def, map_def_su, test_predicate_k, test_branch_k in *; cbn in *;
    rtoProp; solve_all; try easy; try apply closedn_ctx_erased;
    rw /erased_context length_map; eauto.
Qed.

Lemma length_recursive_skeleton_context Γ : #|recursive_skeleton_context Γ| = #|Γ|.
Proof. apply length_map. Qed.

Lemma context_assumptions_recursive_skeleton Γ :
  context_assumptions (recursive_skeleton_context Γ) = context_assumptions Γ.
Proof.
  rw /recursive_skeleton_context /map_context_su.
  induction Γ as [|[na [b|] ty s] Γ IH]; cbn; congruence.
Qed.

Lemma closedn_ctx_recursive_skeleton k Γ :
  closedn_ctx k Γ -> closedn_ctx k (recursive_skeleton_context Γ).
Proof.
  induction Γ as [|d Γ IH]; [reflexivity|].
  change (recursive_skeleton_context (d :: Γ)) with
    (map_decl_su (fun _ => Sort.type0) annotation_skeleton d :: recursive_skeleton_context Γ).
  rw !closedn_ctx_cons length_recursive_skeleton_context.
  move/andP => [hΓ hd]. rw IH //=.
  destruct d as [na [b|] ty s]; unfold test_decl, map_decl_su in *; cbn in hd |- *;
    rtoProp; intuition auto using closedn_annotation_skeleton.
Qed.

Lemma strip_up_skeleton t : strip_up (annotation_skeleton t) = annotation_skeleton t.
Proof. induction t; cbn; auto. Qed.

Lemma skeleton_strip_up t : annotation_skeleton (strip_up t) = annotation_skeleton t.
Proof. induction t; cbn; auto. Qed.

(** The inductive a definition recurses on, read off its type through its
    lifts, as [def_shape_lk] reads it. *)
Definition def_kn (d : def sort term) : option kername :=
  match strip_prods d.(rarg) d.(dtype) with
  | Some (_, T) =>
    match strip_up T with
    | tProd _ _ _ X _ =>
      match strip_up X with
      | tInd ind _ _ => Some ind.(inductive_mind)
      | _ => None
      end
    | _ => None
    end
  | None => None
  end.

(** The skeleton erases lifts, and the strip reads through them, so the two
    strips agree. *)
Lemma strip_prods_skeleton n t Δ T :
  strip_prods n t = Some (Δ, T) ->
  option_map snd (strip_prods n (annotation_skeleton t)) = Some (annotation_skeleton T).
Proof.
  induction n in t, Δ, T |- *; [now intros [= <- <-]|].
  cbn. rw strip_up_skeleton -(skeleton_strip_up t).
  destruct (strip_up t) as [| | | | | na sA sB X B| | | | | | | | | | | | | native_ind native_value ]; cbn [annotation_skeleton]; try discriminate.
  destruct (strip_prods n B) as [[Δ' T']|] eqn:e; cbn; [|discriminate].
  intros [= <- <-]. have h := IHn _ _ _ e.
  destruct (strip_prods n (annotation_skeleton B)) as [[]|]; cbn in h |- *; congruence.
Qed.

(** A definition whose declared type exposes its recursive argument at an
    inductive, possibly under lifts, has the same recursive block as its
    skeleton. *)
Lemma def_kn_skeleton d kn : def_kn d = Some kn -> def_kn (skeleton_def d) = Some kn.
Proof.
  rw /def_kn /skeleton_def /map_def_su /=.
  destruct (strip_prods (rarg d) (dtype d)) as [[Δ' T']|] eqn:e; [|discriminate].
  have h := strip_prods_skeleton _ _ _ _ e.
  destruct (strip_prods (rarg d) (annotation_skeleton (dtype d))) as [[Δ T]|]; cbn in h; [|discriminate].
  injection h as ->. rw strip_up_skeleton -(skeleton_strip_up T').
  destruct (strip_up T') as [| | | | | na sA sB X B| | | | | | | | | | | | | native_ind native_value ]; cbn [annotation_skeleton]; try discriminate.
  rw strip_up_skeleton -(skeleton_strip_up X).
  destruct (strip_up X); cbn [annotation_skeleton]; try discriminate. exact.
Qed.


Lemma strip_prods_nl_snd n t :
  option_map snd (strip_prods n (nl t)) = option_map (fun x => nl x.2) (strip_prods n t).
Proof.
  induction n in t |- *; [reflexivity|].
  cbn. rw strip_up_nl. destruct (strip_up t) as [| | | | | na sA sB X B| | | | | | | | | | | | | native_ind native_value ]; try reflexivity. cbn. specialize (IHn B).
  destruct (strip_prods n (nl B)) as [[]|], (strip_prods n B) as [[]|];
    cbn in *; congruence.
Qed.

Lemma def_kn_nl d : def_kn (map_def_anon nl nl d) = def_kn d.
Proof.
  rw /def_kn /map_def_anon /=.
  have h := strip_prods_nl_snd (rarg d) (dtype d).
  destruct (strip_prods (rarg d) (nl (dtype d))) as [[Δ T]|],
    (strip_prods (rarg d) (dtype d)) as [[Δ' T']|]; cbn in h; try discriminate; [|reflexivity].
  injection h as ->. rw strip_up_nl.
  destruct (strip_up T') as [| | | | | na sA sB X B| | | | | | | | | | | | | native_ind native_value ]; try reflexivity. cbn [nl].
  rw strip_up_nl. destruct (strip_up X); reflexivity.
Qed.

Lemma def_kn_guard_skeleton d kn : def_kn d = Some kn -> def_kn (guard_skeleton_def d) = Some kn.
Proof. rw /guard_skeleton_def def_kn_nl. exact (def_kn_skeleton d kn). Qed.
