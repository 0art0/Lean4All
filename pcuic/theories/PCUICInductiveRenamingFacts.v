(* Distributed under the terms of the MIT license. *)
(** * Renaming global inductives: syntactic facts

    [nested_map_names] ([PCUICInductiveRenaming]) commutes with lifting,
    substitution, universe instantiation, skeletons and the context
    operations; moved here from the nested-positivity files so that the
    guard checkers can use them without depending on those. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICUnivSubst PCUICClosed PCUICAnnotationSkeleton PCUICInductiveRenaming
  PCUICCumulativitySpec.

Lemma nested_map_names_context_closed f (Γ : context)
 (ready : onctx (fun t => forall k, closedn k (nested_map_names f t) = closedn k t) Γ) k :
 test_context_k closedn k (map (map_decl (nested_map_names f)) Γ) = test_context_k closedn k Γ.
Proof.
 induction ready as [|[na [b|] A s] Γ ready rest ih]; cbn in *; [reflexivity| |];
 destruct ready as [ht hb]; cbn in ht, hb;
 unfold map_decl, test_decl; cbn; rewrite length_map;
 unfold map_decl in ih; rewrite ih, hb; [now rewrite ht|reflexivity].
Qed.

Lemma nested_map_names_closed f t k : closedn k (nested_map_names f t) = closedn k t.
Proof.
 induction t in k |- * using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold test_def, map_def, test_predicate_k, test_branch_k, test_decl, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat progress (first [apply nested_map_names_context_closed; assumption | f_equal; solve_all]).
Qed.

Lemma nested_map_names_context_closedu f (Γ : context)
 (ready : onctx (fun t => forall k, closedu k (nested_map_names f t) = closedu k t) Γ) k :
 test_context (closedu k) (map (map_decl (nested_map_names f)) Γ) = test_context (closedu k) Γ.
Proof.
 induction ready as [|[na [b|] A s] Γ ready rest ih]; cbn in *; [reflexivity| |];
 destruct ready as [ht hb]; cbn in ht, hb;
 unfold map_decl, test_decl; cbn;
 unfold map_decl in ih; rewrite ih, hb; [now rewrite ht|reflexivity].
Qed.

Lemma nested_map_names_closedu f t k : closedu k (nested_map_names f t) = closedu k t.
Proof.
 induction t in k |- * using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold test_def, map_def, test_predicate_ku, test_branch, test_decl, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy.
 all: try solve [repeat progress (first [apply nested_map_names_context_closedu; assumption | f_equal; solve_all])].
 destruct p as [? []]; cbn in X |- *; try reflexivity.
 destruct X as [hd [ht hv]]. cbn in *.
 rewrite hd, ht, forallb_map. do 2 f_equal.
 solve_all.
Qed.

(** Movability of a telescope ([PCUICCumulativitySpec.movable_tel]) does not
    read the names of the inductives. *)
Lemma entry_movable_rename f pre ty :
 PCUICCumulativitySpec.entry_movable (map (nested_map_names f) pre) (nested_map_names f ty)
 = PCUICCumulativitySpec.entry_movable pre ty.
Proof.
 assert (hn : forall j, match nth_error (map (nested_map_names f) pre) j with
     | Some (tSort l) => Some l | _ => None end
   = match nth_error pre j with Some (tSort l) => Some l | _ => None end).
 { intro j. rewrite nth_error_map. destruct (nth_error pre j) as [[]|]; reflexivity. }
 assert (hc : forall t, closedn 0 (nested_map_names f t) && closedu 0 (nested_map_names f t)
   = closedn 0 t && closedu 0 t).
 { intro t. exact (f_equal2 andb (nested_map_names_closed f t 0) (nested_map_names_closedu f t 0)). }
 destruct ty; try reflexivity; try exact (hc _).
 - cbn. rewrite nth_error_map.
   destruct (nth_error pre n) as [[]|]; reflexivity.
 - destruct ty1; try exact (hc _).
   destruct ty2; try exact (hc _).
   cbn [nested_map_names PCUICCumulativitySpec.entry_movable]. rewrite nth_error_map.
   destruct (nth_error pre n) as [[]|]; reflexivity.
Qed.

Lemma movable_tel_rename f pre (Γ : context) :
 PCUICCumulativitySpec.movable_tel (map (nested_map_names f) pre) (nested_map_context f Γ)
 = PCUICCumulativitySpec.movable_tel pre Γ.
Proof.
 induction Γ as [|[na [b|] ty s] Γ ih] in pre |- *; cbn; [reflexivity| |].
 - reflexivity.
 - rewrite entry_movable_rename. f_equal; [f_equal; destruct ty; reflexivity|]. change (nested_map_names f ty :: map (nested_map_names f) pre) with (map (nested_map_names f) (ty :: pre)). apply ih.
Qed.

Lemma nested_map_names_lift f t n k :
 nested_map_names f (lift n k t) = lift n k (nested_map_names f t).
Proof.
 induction t in n,k |- * using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold map_def, map_predicate_k, map_branch_k, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat progress (f_equal; solve_all).
Qed.

Lemma nested_map_names_subst f t values k :
 nested_map_names f (subst values k t) = subst (map (nested_map_names f) values) k (nested_map_names f t).
Proof.
 induction t in k |- * using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold map_def, map_predicate_k, map_branch_k, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 try (repeat progress (f_equal; solve_all)).
 destruct (Nat.leb k n); cbn; [|reflexivity].
 rewrite nth_error_map. destruct (nth_error values (n-k)); cbn;
 [now rewrite nested_map_names_lift|reflexivity].
Qed.

Lemma nested_map_names_skeleton f t :
 annotation_skeleton (nested_map_names f t) = nested_map_names f (annotation_skeleton t).
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold map_def, map_def_su, erased_context, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat progress (f_equal; solve_all).
Qed.

Lemma nested_map_names_instance f t u :
 nested_map_names f (subst_instance u t) = subst_instance u (nested_map_names f t).
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold map_def, map_def_su, map_predicate, map_branch, map_decl_su, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat progress (f_equal; solve_all).
Qed.

Lemma nested_map_name_eqb (f : kername -> kername) (injective : forall x y, f x = f y -> x=y) x y :
 eqb (f x) (f y) = eqb x y.
Proof.
 destruct (eqb_spec x y) as [same|different]; [subst y; apply eqb_refl|].
 destruct (eqb_spec (f x) (f y)) as [same|different']; [exfalso; apply different; now apply injective|reflexivity].
Qed.

Definition nested_map_annot f (a : app_annot) :=
 mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
 (nested_map_names f a.(aa_dom)) (nested_map_names f a.(aa_cod))
 (nested_map_names f a.(aa_arg)).

Lemma nested_map_names_mkApps f t args :
 nested_map_names f (mkApps t args) =
 mkApps (nested_map_names f t) (map (nested_map_annot f) args).
Proof. induction args in t |- *; cbn; [reflexivity|]. now rewrite IHargs. Qed.

Lemma nested_map_names_isApp f t : isApp (nested_map_names f t) = isApp t.
Proof. destruct t; reflexivity. Qed.

Lemma nested_map_names_decompose f t :
 decompose_app (nested_map_names f t) =
 (nested_map_names f (fst (decompose_app t)), map (nested_map_annot f) (snd (decompose_app t))).
Proof.
 destruct (decompose_app t) as [head args] eqn:shape; cbn.
 pose proof (decompose_app_notApp _ _ _ shape) as nonapp.
 apply decompose_app_inv in shape. subst t. rewrite nested_map_names_mkApps.
 apply decompose_app_mkApps. now rewrite nested_map_names_isApp, nonapp.
Qed.

Lemma nested_map_names_context_count f (Γ : context) :
 context_assumptions (map (map_decl (nested_map_names f)) Γ) = context_assumptions Γ.
Proof. induction Γ as [|[na [b|] A s] Γ ih]; cbn; congruence. Qed.

Lemma nested_map_names_extended_subst f Γ k :
 map (nested_map_names f) (extended_subst Γ k) =
 extended_subst (map_context (nested_map_names f) Γ) k.
Proof.
 induction Γ as [|[na [b|] A s] Γ ih] in k |- *; cbn; [reflexivity| |].
 - rewrite nested_map_names_subst, nested_map_names_lift, !ih.
   rewrite !extended_subst_length.
   rewrite nested_map_names_context_count.
   now rewrite length_map.
 - now rewrite ih.
Qed.

Lemma nested_map_names_expand_lets f Γ t :
 nested_map_names f (expand_lets Γ t) =
 expand_lets (map_context (nested_map_names f) Γ) (nested_map_names f t).
Proof.
 unfold expand_lets, expand_lets_k.
 rewrite nested_map_names_subst, nested_map_names_lift, nested_map_names_extended_subst.
 now rewrite context_assumptions_map, map_context_length.
Qed.

Lemma nested_map_names_subst_context f values k Γ :
 map_context (nested_map_names f) (subst_context values k Γ) =
 subst_context (map (nested_map_names f) values) k (map_context (nested_map_names f) Γ).
Proof.
 rewrite !subst_context_alt, map_context_length.
 unfold map_context. rewrite map_mapi, mapi_map. apply mapi_ext.
 intros i [na [b|] A s]; unfold subst_decl, map_decl; cbn;
 now rewrite !nested_map_names_subst.
Qed.

Lemma nested_map_names_instance_context f u Γ :
 map_context (nested_map_names f) (subst_instance u Γ) =
 subst_instance u (map_context (nested_map_names f) Γ).
Proof.
 change (map (map_decl (nested_map_names f))
 (map (map_decl_su (fun s : Sort.t => subst_instance u s) (fun t : term => subst_instance u t)) Γ) =
 map (map_decl_su (fun s : Sort.t => subst_instance u s) (fun t : term => subst_instance u t))
 (map (map_decl (nested_map_names f)) Γ)).
 rewrite !map_map. apply map_ext. intros [na [b|] A s]; unfold map_decl, map_decl_su; cbn;
 now rewrite !nested_map_names_instance.
Qed.

Definition nested_map_predicate f (p : predicate term) : predicate term :=
 {| puinst := p.(puinst); pparams := map (nested_map_names f) p.(pparams);
    pcontext := map_context (nested_map_names f) p.(pcontext);
    preturn := nested_map_names f p.(preturn);
    pindices := map (nested_map_names f) p.(pindices); psort := p.(psort) |}.

Definition nested_map_branch f (br : branch term) : branch term :=
 {| bcontext := map_context (nested_map_names f) br.(bcontext);
    bbody := nested_map_names f br.(bbody) |}.
