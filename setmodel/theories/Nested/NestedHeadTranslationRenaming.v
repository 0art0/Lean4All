(* Distributed under the terms of the MIT license. *)
(** Head translation commutes with variable renaming when its inserted capture
    prefixes are renamed at the same binder depth. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedHeadTranslation NestedCapturePruning.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Definition nested_map_head_target f target :=
 {| nht_inductive := target.(nht_inductive); nht_instance := target.(nht_instance);
    nht_prefix := map f target.(nht_prefix) |}.
Definition nested_rename_head_translation f (ρ : inductive -> Instance.t -> option nested_head_target) :=
 fun ind u => option_map (nested_map_head_target (rename f)) (ρ ind u).

Lemma nested_head_maps_rename ρ σ f k ts :
 All (fun t => forall depth, rename (shiftn depth f) (nested_translate_heads ρ depth t) =
   nested_translate_heads σ depth (rename (shiftn depth f) t)) ts ->
 map (rename (shiftn k f)) (map (nested_translate_heads ρ k) ts) =
 map (nested_translate_heads σ k) (map (rename (shiftn k f)) ts).
Proof. intro ready. induction ready; cbn; [reflexivity|]. f_equal; auto. Qed.

Theorem nested_translate_heads_rename ρ σ f t k :
 (forall depth ind u,
    option_map (nested_map_head_target (rename (shiftn depth f))) (ρ depth ind u) = σ depth ind u) ->
 rename (shiftn k f) (nested_translate_heads ρ k t) =
 nested_translate_heads σ k (rename (shiftn k f) t).
Proof.
 intro compatible. induction t in k |- * using term_forall_list_ind.
 all: cbn -[List.map] in *.
 all: unfold map_def, map_predicate_k, map_branch_k, map_predicate_shift,
   map_branches_shift, map_branch_shift in *.
 all: cbn -[List.map] in *.
 all: autorewrite with map in *.
 all: try setoid_rewrite shiftn_add.
 all: fold @List.map in *.
 all: autorewrite with map in *.
 all: try (solve [f_equal; solve_all]).
 - f_equal. exact (nested_head_maps_rename ρ σ f k l X).
 - have arguments := nested_head_maps_rename ρ σ f k args X.
   rw -(compatible k i u). destruct (ρ k i u) as [target|]; cbn -[List.map].
   + change (tInd target.(nht_inductive) target.(nht_instance)
       (map (rename (shiftn k f)) (target.(nht_prefix) ++ map (nested_translate_heads ρ k) args)) =
       tInd target.(nht_inductive) target.(nht_instance)
       (map (rename (shiftn k f)) target.(nht_prefix) ++
         map (nested_translate_heads σ k) (map (rename (shiftn k f)) args))).
     rw map_app arguments. reflexivity.
   + f_equal. exact arguments.
 - f_equal. exact (nested_head_maps_rename ρ σ f k args X).
 - destruct X as [params [indices [context return_type]]]. f_equal.
   + f_equal.
     * exact (nested_head_maps_rename ρ σ f k (pparams p) params).
     * exact (nested_head_maps_rename ρ σ f k (pindices p) indices).
     * apply return_type.
   + apply IHt.
   + induction X0 as [|b bs [branch_context body] rest IH]; cbn; [reflexivity|].
     f_equal; [|exact IH]. f_equal. setoid_rewrite shiftn_add. apply body.
 - f_equal; [exact (nested_head_maps_rename ρ σ f k pars X)|apply IHt].
 - f_equal.
   set (left := map (map_def (nested_translate_heads ρ k) (nested_translate_heads ρ (#|m|+k))) m).
   set (right := map (map_def (rename (shiftn k f)) (rename (shiftn #|m| (shiftn k f)))) m).
   change (map (map_def (rename (shiftn k f)) (rename (shiftn #|left| (shiftn k f)))) left =
     map (map_def (nested_translate_heads σ k) (nested_translate_heads σ (#|right|+k))) right).
   unfold left, right. rw !length_map !map_map. apply map_ext_in.
   intros d present. destruct (@All_In _ _ m d present X) as [[dtype_ready dbody_ready]]. unfold map_def; cbn.
   f_equal; [apply dtype_ready|]. setoid_rewrite shiftn_add. apply dbody_ready.
 - f_equal.
   set (left := map (map_def (nested_translate_heads ρ k) (nested_translate_heads ρ (#|m|+k))) m).
   set (right := map (map_def (rename (shiftn k f)) (rename (shiftn #|m| (shiftn k f)))) m).
   change (map (map_def (rename (shiftn k f)) (rename (shiftn #|left| (shiftn k f)))) left =
     map (map_def (nested_translate_heads σ k) (nested_translate_heads σ (#|right|+k))) right).
   unfold left, right. rw !length_map !map_map. apply map_ext_in.
   intros d present. destruct (@All_In _ _ m d present X) as [[dtype_ready dbody_ready]]. unfold map_def; cbn.
   f_equal; [apply dtype_ready|]. setoid_rewrite shiftn_add. apply dbody_ready.

Qed.

Lemma nested_lift_head_translation_rename ρ f depth ind u :
 option_map (nested_map_head_target (rename (shiftn depth f)))
   (nested_lift_head_translation ρ depth ind u) =
 nested_lift_head_translation (nested_rename_head_translation f ρ) depth ind u.
Proof.
 unfold nested_lift_head_translation, nested_rename_head_translation.
 destruct (ρ ind u) as [target|]; cbn; [|reflexivity].
 unfold nested_map_head_target, nested_lift_head_target. cbn -[List.map].
 f_equal. f_equal.
 change (map (rename (shiftn depth f)) (map (lift0 depth) target.(nht_prefix)) =
   map (lift0 depth) (map (rename f) target.(nht_prefix))).
 rw !map_map. apply map_ext. intro t. apply rename_shiftn.
Qed.

Theorem nested_translate_heads_capture mask ρ t :
 capture_term mask (nested_translate_heads (nested_lift_head_translation ρ) 0 t) =
 nested_translate_heads (nested_lift_head_translation
   (nested_rename_head_translation (capture_down mask) ρ)) 0 (capture_term mask t).
Proof.
 pose proof (nested_translate_heads_rename _ _ (capture_down mask) t 0
   (nested_lift_head_translation_rename ρ (capture_down mask))) as commutes.
 setoid_rewrite shiftn0 in commutes. exact commutes.
Qed.
