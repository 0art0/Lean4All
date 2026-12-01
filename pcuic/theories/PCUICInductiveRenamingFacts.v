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
  PCUICEraseAnnotations PCUICCumulativitySpec.

Lemma nested_map_names_closed f t k : closedn k (nested_map_names f t) = closedn k t.
Proof.
 assert (nested_map_names_context_closed : forall (Γ : context), onctx (fun t => forall k, closedn k (nested_map_names f t) = closedn k t) Γ -> forall k,
   test_context_k closedn k (map (map_decl (nested_map_names f)) Γ) = test_context_k closedn k Γ).
 { intros ctx ready n.
   induction ready as [|[na [b|] A s] Γ ready rest ih]; cbn in *; [reflexivity| |];
   destruct ready as [ht hb]; cbn in ht, hb;
   unfold map_decl, test_decl; cbn; rewrite length_map;
   unfold map_decl in ih; rewrite ih, hb; [now rewrite ht|reflexivity]. }
 induction t in k |- * using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold test_def, map_def, test_predicate_k, test_branch_k, test_decl, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy;
 repeat progress (first [apply nested_map_names_context_closed; assumption | f_equal; solve_all]).
Qed.

Lemma nested_map_names_context_closed f (Γ : context) k :
 test_context_k closedn k (map (map_decl (nested_map_names f)) Γ) = test_context_k closedn k Γ.
Proof.
 induction Γ as [|[na [b|] A s] Γ ih] in k |- *; cbn; [reflexivity| |];
 unfold map_decl, test_decl; cbn; rewrite length_map;
 unfold map_decl in ih; rewrite ih, !nested_map_names_closed; reflexivity.
Qed.

Lemma nested_map_names_closedu f t k : closedu k (nested_map_names f t) = closedu k t.
Proof.
 assert (nested_map_names_context_closedu : forall (Γ : context), onctx (fun t => forall k, closedu k (nested_map_names f t) = closedu k t) Γ -> forall k,
   test_context (closedu k) (map (map_decl (nested_map_names f)) Γ) = test_context (closedu k) Γ).
 { intros ctx ready n.
   induction ready as [|[na [b|] A s] Γ ready rest ih]; cbn in *; [reflexivity| |];
   destruct ready as [ht hb]; cbn in ht, hb;
   unfold map_decl, test_decl; cbn;
   unfold map_decl in ih; rewrite ih, hb; [now rewrite ht|reflexivity]. }
 induction t in k |- * using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold test_def, map_def, test_predicate_ku, test_branch, test_decl, map_decl in *;
 cbn in *; autorewrite with map; solve_all; try easy.
 all: try solve [repeat progress (first [apply nested_map_names_context_closedu; assumption | f_equal; solve_all])].
 destruct p as [? []]; cbn in X |- *; try reflexivity.
 destruct X as [hd [ht hv]]. cbn in *.
 rewrite hd, ht, forallb_map. do 2 f_equal.
 solve_all.
Qed.

(** Renaming the inductives commutes with the erasure of annotations. *)
Lemma nested_map_names_erase f t :
 ea (nested_map_names f t) = nested_map_names f (ea t).
Proof.
 assert (nested_map_names_erase_ctx : forall (Γ : context), onctx (fun t => ea (nested_map_names f t) = nested_map_names f (ea t)) Γ ->
 erase_context_with ea (map (map_decl (nested_map_names f)) Γ)
 = map (map_decl (nested_map_names f)) (erase_context_with ea Γ)).
 { intros ctx.
   induction 1 as [|[na [b|] A s] Γ [hb hA] _ ih]; cbn in *; [reflexivity| |];
   unfold erase_context_with, map_context_su in ih; rewrite ih;
   unfold map_decl_su, map_decl; cbn; rewrite hA; [rewrite hb|]; reflexivity. }
 induction t using term_forall_list_ind; cbn in *;
 try solve [ match goal with |- tCase _ _ _ _ = _ => idtac end;
   destruct X as [hp [hi [hc hr]]]; cbn in *;
   pose proof (nested_map_names_erase_ctx _ hc) as ec;
   unfold erase_context_with, map_context_su in ec |- *;
   rewrite ec, hr, IHt, !map_map_compose;
   f_equal; [f_equal; solve_all|];
   All_map; eapply All_impl; [exact X0|];
   intros [bc bb] [hbc hbb]; cbn in *;
   pose proof (nested_map_names_erase_ctx bc hbc) as eb;
   unfold erase_context_with, map_context_su in eb |- *; rewrite eb, hbb; reflexivity ];
 autorewrite with map; unfold map_def, map_def_su, map_predicate, map_branch in *;
 cbn in *; autorewrite with map; cbn; solve_all; try easy;
 try (repeat progress (f_equal; solve_all)).
Qed.

Lemma first_order_rename f k e :
 PCUICCumulativitySpec.first_order k (nested_map_names f e) = PCUICCumulativitySpec.first_order k e.
Proof.
 destruct e; try reflexivity; cbn.
 all: match goal with |- context [map _ ?l] => destruct l; reflexivity end.
Qed.

Lemma field_atom_rename f k e :
  PCUICCumulativitySpec.field_atom k (nested_map_names f e) = PCUICCumulativitySpec.field_atom k e.
Proof.
  unfold PCUICCumulativitySpec.field_atom. rewrite first_order_rename. f_equal.
  destruct e; reflexivity.
Qed.

(** Renaming inductives keeps a string literal's expansion shaped, at the
    renamed names. *)
Lemma spine_of_nested_map f t h args : spine_of t h args ->
  spine_of (nested_map_names f t) (nested_map_names f h) (map (nested_map_names f) args).
Proof.
  induction 1; cbn [nested_map_names map]; try constructor; auto.
  rewrite map_app. now constructor.
Qed.

Lemma string_list_shape_nested_map f n p l : string_list_shape n p l ->
  string_list_shape (nested_map_string_names f n) p (nested_map_names f l).
Proof.
  induction p as [|c p IH] in l |- *; cbn [string_list_shape].
  - intros [ch [hl hch]]. exists (nested_map_names f ch). split.
    + exact (spine_of_nested_map f _ _ _ hl).
    + exact (spine_of_nested_map f _ _ _ hch).
  - intros [ch [x [v [rest [hl [hch [hx [hv hr]]]]]]]].
    exists (nested_map_names f ch), (nested_map_names f x), (nested_map_names f v),
      (nested_map_names f rest). repeat split.
    + exact (spine_of_nested_map f _ _ _ hl).
    + exact (spine_of_nested_map f _ _ _ hch).
    + exact (spine_of_nested_map f _ _ _ hx).
    + exact (spine_of_nested_map f _ _ _ hv).
    + exact (IH _ hr).
Qed.

Lemma string_shape_nested_map f n p e : string_shape n p e ->
  string_shape (nested_map_string_names f n) p (nested_map_names f e).
Proof.
  intros [l [hl hs]]. exists (nested_map_names f l). split.
  - exact (spine_of_nested_map f _ _ _ hl).
  - exact (string_list_shape_nested_map f n p l hs).
Qed.

(** Movability of a telescope ([PCUICCumulativitySpec.movable_tel]) does not
    read the names of the inductives. *)
Lemma entry_movable_rename f pre ty :
 PCUICCumulativitySpec.entry_movable (map (nested_map_names f) pre) (nested_map_names f ty)
 = PCUICCumulativitySpec.entry_movable pre ty.
Proof.
 unfold PCUICCumulativitySpec.entry_movable. rewrite nested_map_names_erase.
 destruct (ea ty) as [| | | | | ? ? ? D C | | | | | | | | | | | | | | ] eqn:E; cbn [nested_map_names];
   try reflexivity; try exact (first_order_rename f 0 _).
 - rewrite nth_error_map. destruct (nth_error pre _) as [[]|]; reflexivity.
 - destruct D; try reflexivity. destruct C; try reflexivity.
   cbn [nested_map_names]. rewrite nth_error_map.
   destruct (nth_error pre _) as [[]|]; reflexivity.
 - exact (first_order_rename f 0 (tInd _ _ _)).
 - exact (first_order_rename f 0 (tConstruct _ _ _ _)).
Qed.

Lemma movable_tel_rename f pre (Γ : context) :
 PCUICCumulativitySpec.movable_tel (map (nested_map_names f) pre) (nested_map_context f Γ)
 = PCUICCumulativitySpec.movable_tel pre Γ.
Proof.
 induction Γ as [|[na [b|] ty s] Γ ih] in pre |- *; cbn; [reflexivity| |].
 - reflexivity.
 - rewrite entry_movable_rename. f_equal. rewrite nested_map_names_erase.
   change (nested_map_names f (ea ty) :: map (nested_map_names f) pre) with (map (nested_map_names f) (ea ty :: pre)). apply ih.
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
 nested_map_names f t@[u] = (nested_map_names f t)@[u].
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
 map_context (nested_map_names f) Γ@[u] =
 (map_context (nested_map_names f) Γ)@[u].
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
