(* Distributed under the terms of the MIT license. *)
(** Permuting symbolic inductive names preserves all syntactic operations,
    including annotation caches. Names absent from computational syntax fix its
    annotation skeleton; this is the basis for fresh-marker independence. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed PCUICAnnotationSkeleton.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton.
Local Open Scope type_scope.

Definition nested_swap_name (left right name : kername) :=
 if eqb name left then right else if eqb name right then left else name.
Lemma nested_swap_name_left left right : nested_swap_name left right left = right.
Proof. unfold nested_swap_name. now rewrite eqb_refl. Qed.
Lemma nested_swap_name_right left right : nested_swap_name left right right = left.
Proof.
 unfold nested_swap_name. destruct (eqb_spec right left) as [same|different].
 - now subst right.
 - now rewrite eqb_refl.
Qed.
Lemma nested_swap_name_fixed left right name :
 name <> left -> name <> right -> nested_swap_name left right name = name.
Proof.
 intros first second. unfold nested_swap_name.
 destruct (eqb_spec name left); [contradiction|].
 destruct (eqb_spec name right); [contradiction|reflexivity].
Qed.
Lemma nested_swap_name_involutive left right name :
 nested_swap_name left right (nested_swap_name left right name) = name.
Proof.
 unfold nested_swap_name at 2.
 destruct (eqb_spec name left) as [same|different].
 - subst name. apply nested_swap_name_right.
 - destruct (eqb_spec name right) as [same|other].
   + subst name. apply nested_swap_name_left.
   + now apply nested_swap_name_fixed.
Qed.
Lemma nested_swap_name_injective left right x y :
 nested_swap_name left right x = nested_swap_name left right y -> x=y.
Proof.
 intro same. apply (f_equal (nested_swap_name left right)) in same.
 now rewrite !nested_swap_name_involutive in same.
Qed.

Definition nested_map_inductive (f : kername -> kername) ind := mkInd (f ind.(inductive_mind)) ind.(inductive_ind).
Fixpoint nested_map_names (f : kername -> kername) (t : term) : term :=
 match t with
 | tRel n => tRel n | tVar n => tVar n
 | tEvar n args => tEvar n (map (nested_map_names f) args)
 | tSort s => tSort s
 | tUp s s' A => tUp s s' (nested_map_names f A)
 | tProd na sa sb A B => tProd na sa sb (nested_map_names f A) (nested_map_names f B)
 | tLambda na sa sb A B t => tLambda na sa sb (nested_map_names f A) (nested_map_names f B) (nested_map_names f t)
 | tLetIn na s v A t B => tLetIn na s (nested_map_names f v) (nested_map_names f A) (nested_map_names f t) (nested_map_names f B)
 | tApp na sa sb A B t a => tApp na sa sb (nested_map_names f A) (nested_map_names f B) (nested_map_names f t) (nested_map_names f a)
 | tConst name u => tConst name u
 | tInd ind u args => tInd (nested_map_inductive f ind) u (map (nested_map_names f) args)
 | tConstruct ind k u args => tConstruct (nested_map_inductive f ind) k u (map (nested_map_names f) args)
 | tCase ci p t branches => tCase (mk_case_info (nested_map_inductive f ci.(ci_ind)) ci.(ci_npar) ci.(ci_relevance))
    {| puinst:=p.(puinst); psort:=p.(psort); pparams:=map (nested_map_names f) p.(pparams);
       pindices:=map (nested_map_names f) p.(pindices);
       pcontext:=map (map_decl (nested_map_names f)) p.(pcontext); preturn:=nested_map_names f p.(preturn) |}
    (nested_map_names f t)
    (map (fun b => {| bcontext:=map (map_decl (nested_map_names f)) b.(bcontext); bbody:=nested_map_names f b.(bbody) |}) branches)
 | tProj p u args s t => tProj (mkProjection (nested_map_inductive f p.(proj_ind)) p.(proj_npars) p.(proj_arg))
     u (map (nested_map_names f) args) s (nested_map_names f t)
 | tFix ds i => tFix (map (map_def (nested_map_names f) (nested_map_names f)) ds) i
 | tCoFix ds i => tCoFix (map (map_def (nested_map_names f) (nested_map_names f)) ds) i
 | tPrim p => tPrim (map_prim (nested_map_names f) p)
 end.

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

Lemma nested_map_names_compose f g t :
 nested_map_names f (nested_map_names g t) = nested_map_names (fun name => f (g name)) t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold nested_map_inductive, map_def, map_decl in *;
 cbn in *; autorewrite with map; repeat rewrite nested_swap_name_fresh by assumption;
 solve_all; try easy;
 repeat progress (first [match goal with H : ondecl _ ?d |- _ =>
    destruct d as [? [?|] ? ?]; cbn in H; destruct H end | f_equal];
    cbn in *; autorewrite with map; solve_all; try reflexivity).
Qed.

Lemma nested_map_names_context_ext f g (Γ : context) :
 onctx (fun t=>nested_map_names f t = nested_map_names g t) Γ ->
 map (map_decl (nested_map_names f)) Γ = map (map_decl (nested_map_names g)) Γ.
Proof.
 intro ready. induction ready as [|[na [b|] A s] Γ ready rest ih]; cbn; [reflexivity| |];
 destruct ready as [hb ht]; cbn in hb, ht; unfold map_decl; cbn;
 unfold map_decl in ih; now rewrite ih, ht, ?hb.
Qed.
Lemma nested_map_names_branches_ext f g branches :
 All (fun b => onctx (fun t=>nested_map_names f t = nested_map_names g t) b.(bcontext) *
   (nested_map_names f b.(bbody) = nested_map_names g b.(bbody))) branches ->
 map (fun b => {| bcontext:=map (map_decl (nested_map_names f)) b.(bcontext); bbody:=nested_map_names f b.(bbody) |}) branches =
 map (fun b => {| bcontext:=map (map_decl (nested_map_names g)) b.(bcontext); bbody:=nested_map_names g b.(bbody) |}) branches.
Proof.
 intro ready. induction ready as [|b branches [contexts body] rest ih]; cbn; [reflexivity|].
 rewrite ih, body. now rewrite (nested_map_names_context_ext f g _ contexts).
Qed.

Lemma nested_map_names_ext f g (same : forall name, f name = g name) t :
 nested_map_names f t = nested_map_names g t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold nested_map_inductive, map_def in *;
 cbn in *; autorewrite with map; try rewrite !same;
 try solve [solve_all; try easy; repeat progress (f_equal; solve_all)].
 f_equal; try assumption.
 - destruct X as [params [indices [contexts body]]].
   f_equal; try solve [solve_all; try easy].
 - now apply nested_map_names_branches_ext.
Qed.

Lemma nested_map_context_pointwise_id (F : term -> term) (Γ : context) :
 onctx (fun t=>F t=t) Γ -> map_context F Γ = Γ.
Proof. intro ready. eapply map_context_id_spec; [exact ready|intros; assumption]. Qed.

Lemma nested_map_names_id t : nested_map_names (fun name=>name) t = t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold nested_map_inductive, map_def, map_decl in *;
 cbn in *; autorewrite with map; repeat rewrite nested_swap_name_fresh by assumption;
 solve_all; try easy;
 repeat progress (first [match goal with H : ondecl _ ?d |- _ =>
    destruct d as [? [?|] ? ?]; cbn in H; destruct H end | f_equal];
    cbn in *; autorewrite with map; solve_all; try reflexivity).
 all: try solve [destruct i; reflexivity | destruct ind as [[] ? ?]; reflexivity | destruct s as [[] ? ?]; reflexivity].
 all: try solve [destruct p; cbn in *; f_equal; solve_all].
 all: try solve [destruct x; cbn in *; f_equal; solve_all].
 all: match goal with h : onctx _ ?Γ |- _ =>
  pose proof (nested_map_context_pointwise_id _ Γ h) as fixed;
  unfold map_context, map_decl in fixed; rewrite fixed end.
 all: first [destruct p; cbn in *; f_equal; solve_all | destruct x; cbn in *; f_equal; solve_all].
Qed.

Lemma nested_swap_term_involutive left right t :
 nested_map_names (nested_swap_name left right)
   (nested_map_names (nested_swap_name left right) t) = t.
Proof.
 rewrite nested_map_names_compose.
 transitivity (nested_map_names (fun name=>name) t).
 - apply nested_map_names_ext. apply nested_swap_name_involutive.
 - apply nested_map_names_id.
Qed.

Lemma nested_map_name_eqb (f : kername -> kername) (injective : forall x y, f x = f y -> x=y) x y :
 eqb (f x) (f y) = eqb x y.
Proof.
 destruct (eqb_spec x y) as [same|different]; [subst y; apply eqb_refl|].
 destruct (eqb_spec (f x) (f y)) as [same|different']; [exfalso; apply different; now apply injective|reflexivity].
Qed.

Lemma nested_map_names_occurrence f (injective : forall x y, f x = f y -> x=y) kn t :
 no_ind_occ (f kn) (nested_map_names f t) = no_ind_occ kn t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 autorewrite with map; unfold nested_map_inductive, test_def, map_def in *; cbn in *;
 repeat rewrite (nested_map_name_eqb f injective);
 solve_all; try easy; repeat progress (first [match goal with H : ondecl _ ?d |- _ =>
    destruct d as [? [?|] ? ?]; cbn in H; destruct H end | f_equal];
    cbn in *; autorewrite with map; solve_all; try reflexivity).
Qed.

Lemma nested_swap_name_fresh left right name :
 negb (eqb left name) -> negb (eqb right name) ->
 nested_swap_name left right name = name.
Proof.
 intros first second. apply nested_swap_name_fixed; intro same; subst name;
 rewrite eqb_refl in first || rewrite eqb_refl in second; discriminate.
Qed.
Lemma nested_map_names_erased_context f (Γ : context) :
 erased_context (map_context (nested_map_names f) Γ) = erased_context Γ.
Proof.
 unfold erased_context, map_context. rewrite map_map. apply map_ext.
 intros [na [body|] A s]; reflexivity.
Qed.

Lemma nested_swap_fresh_skeleton left right t :
 no_ind_occ left t -> no_ind_occ right t ->
 annotation_skeleton (nested_map_names (nested_swap_name left right) t) = annotation_skeleton t.
Proof.
 induction t using term_forall_list_ind; cbn in *;
 unfold nested_map_inductive, test_def, map_def, map_def_su, erased_context, map_decl in *;
 cbn in *; autorewrite with map; intros first second;
 repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end;
 repeat rewrite nested_swap_name_fresh by assumption;
 solve_all; try easy;
 repeat progress (first [match goal with H : ondecl _ ?d |- _ =>
    destruct d as [? [?|] ? ?]; cbn in H; destruct H end | f_equal];
    cbn in *; autorewrite with map; solve_all; try reflexivity).
 all: first [destruct i; reflexivity | destruct ind as [[] ? ?]; reflexivity | destruct s as [[] ? ?]; reflexivity].
Qed.

(** Renaming fresh names keeps every lift in place, so the renamed term is
    related to the original by a lift erasure that drops nothing. *)
Lemma nested_swap_fresh_list left right (l : list term) :
 All (fun t => no_ind_occ left t -> no_ind_occ right t ->
   lift_erasure (nested_map_names (nested_swap_name left right) t) t) l ->
 forallb (no_ind_occ left) l -> forallb (no_ind_occ right) l ->
 All2 lift_erasure (map (nested_map_names (nested_swap_name left right)) l) l.
Proof.
 induction 1 as [|x l hx hl ih]; cbn; intros first second; constructor;
 apply andb_and in first as [? ?]; apply andb_and in second as [? ?]; auto.
Qed.

Lemma nested_swap_fresh_erasure left right t :
 no_ind_occ left t -> no_ind_occ right t ->
 lift_erasure (nested_map_names (nested_swap_name left right) t) t.
Proof.
 induction t using term_forall_list_ind; cbn in *; intros first second;
 repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end.
 all: try solve [constructor; auto using nested_swap_fresh_list].
 - unfold nested_map_inductive. destruct i as [mind i]; cbn in *.
   rewrite nested_swap_name_fresh by assumption.
   constructor. now apply nested_swap_fresh_list.
 - unfold nested_map_inductive. destruct i as [mind i]; cbn in *.
   rewrite nested_swap_name_fresh by assumption.
   constructor. now apply nested_swap_fresh_list.
 - destruct X as [hpars [_ [_ hret]]].
   unfold nested_map_inductive. destruct ind as [[mind i] npar rel]; cbn in *.
   rewrite nested_swap_name_fresh by assumption.
   apply le_case; cbn; auto.
   + now apply nested_swap_fresh_list.
   + apply nested_map_names_erased_context.
   + induction X0 as [|b l [_ hb] hl ih]; cbn in *; constructor;
     repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end.
     * split; [apply nested_map_names_erased_context|auto].
     * auto.
 - unfold nested_map_inductive. destruct s as [[mind i] np arg]; cbn in *.
   rewrite nested_swap_name_fresh by assumption.
   constructor. auto.
 - constructor. induction X as [|d l [hty hbody] hl ih]; cbn in *; constructor;
   repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end;
   unfold test_def in *; repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end;
   cbn; auto.
 - constructor. induction X as [|d l [hty hbody] hl ih]; cbn in *; constructor;
   repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end;
   unfold test_def in *; repeat match goal with h : is_true (_ && _) |- _ => apply andb_and in h as [? ?] end;
   cbn; auto.
 - apply le_prim. exact (nested_swap_fresh_skeleton left right (tPrim p) first second).
Qed.

