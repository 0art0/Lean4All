(* Distributed under the terms of the MIT license. *)
(** Structured actual parameters, following the [argument] views and
    [sub_uparam]/[specialize_argument] operations of the PLDI 2026 artifact.
    Keep nested actuals structured through substitution instead of classifying
    the resulting term as owner-closed. These are syntax views, not positivity
    or typing certificates. The annotated lambda/application cases preserve
    higher-arity actuals; beta reduction remains a separate certified step. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICUnivSubst PCUICOnFreeVars PCUICInduction PCUICAstUtils.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedUniformInstantiation NestedGenericPositivity.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Unset Elimination Schemes.
Inductive nested_parameter_view :=
| npv_constant (t : term)
| npv_variable (i : nat)
| npv_head (ind : inductive) (u : Instance.t) (args : list term)
| npv_nested (ind : inductive) (u : Instance.t) (uniform : nat)
    (actuals : list nested_parameter_view) (residual : list term)
| npv_product (na : aname) (sA sB : sort) (A : term) (B : nested_parameter_view)
| npv_lambda (na : aname) (sA sB : sort) (A B : term) (body : nested_parameter_view)
| npv_application (na : aname) (sA sB : sort) (A B : term)
    (f a : nested_parameter_view)
| npv_let (na : aname) (s : sort) (b A T : term) (body : nested_parameter_view).
Set Elimination Schemes.

Fixpoint parameter_view_term v : term :=
 match v with
 | npv_constant t => t
 | npv_variable i => tRel i
 | npv_head ind u args => tInd ind u args
 | npv_nested ind u _ actuals residual => tInd ind u (map parameter_view_term actuals ++ residual)
 | npv_product na sA sB A B => tProd na sA sB A (parameter_view_term B)
 | npv_lambda na sA sB A B body => tLambda na sA sB A B (parameter_view_term body)
 | npv_application na sA sB A B f a => tApp na sA sB A B (parameter_view_term f) (parameter_view_term a)
 | npv_let na s b A T body => tLetIn na s b A (parameter_view_term body) T
 end.

Fixpoint parameter_view_lift n k v :=
 match v with
 | npv_constant t => npv_constant (lift n k t)
 | npv_variable i => npv_variable (if k <=? i then n+i else i)
 | npv_head ind u args => npv_head ind u (map (lift n k) args)
 | npv_nested ind u uniform actuals residual => npv_nested ind u uniform
     (map (parameter_view_lift n k) actuals) (map (lift n k) residual)
 | npv_product na sA sB A B => npv_product na sA sB (lift n k A) (parameter_view_lift n (S k) B)
 | npv_lambda na sA sB A B body => npv_lambda na sA sB (lift n k A) (lift n (S k) B)
     (parameter_view_lift n (S k) body)
 | npv_application na sA sB A B f a => npv_application na sA sB (lift n k A) (lift n (S k) B)
     (parameter_view_lift n k f) (parameter_view_lift n k a)
 | npv_let na s b A T body => npv_let na s (lift n k b) (lift n k A) (lift n (S k) T)
     (parameter_view_lift n (S k) body)
 end.

Fixpoint parameter_view_subst actuals k v :=
 let terms := map parameter_view_term actuals in
 match v with
 | npv_constant t => npv_constant (subst terms k t)
 | npv_variable i => if k <=? i then
     match nth_error actuals (i-k) with
     | Some actual => parameter_view_lift k 0 actual
     | None => npv_variable (i - #|actuals|)
     end else npv_variable i
 | npv_head ind u args => npv_head ind u (map (subst terms k) args)
 | npv_nested ind u uniform args residual => npv_nested ind u uniform
     (map (parameter_view_subst actuals k) args) (map (subst terms k) residual)
 | npv_product na sA sB A B => npv_product na sA sB (subst terms k A) (parameter_view_subst actuals (S k) B)
 | npv_lambda na sA sB A B body => npv_lambda na sA sB (subst terms k A) (subst terms (S k) B)
     (parameter_view_subst actuals (S k) body)
 | npv_application na sA sB A B f a => npv_application na sA sB (subst terms k A) (subst terms (S k) B)
     (parameter_view_subst actuals k f) (parameter_view_subst actuals k a)
 | npv_let na s b A T body => npv_let na s (subst terms k b) (subst terms k A) (subst terms (S k) T)
     (parameter_view_subst actuals (S k) body)
 end.

Fixpoint parameter_view_universes u v :=
 match v with
 | npv_constant t => npv_constant (subst_instance u t)
 | npv_variable i => npv_variable i
 | npv_head ind ui args => npv_head ind (subst_instance_instance u ui) (map (subst_instance u) args)
 | npv_nested ind ui uniform args residual => npv_nested ind (subst_instance_instance u ui) uniform
     (map (parameter_view_universes u) args) (map (subst_instance u) residual)
 | npv_product na sA sB A B => npv_product na
     (subst_instance_sort u sA) (subst_instance_sort u sB) (subst_instance u A) (parameter_view_universes u B)
 | npv_lambda na sA sB A B body => npv_lambda na
     (subst_instance_sort u sA) (subst_instance_sort u sB) (subst_instance u A) (subst_instance u B)
     (parameter_view_universes u body)
 | npv_application na sA sB A B f a => npv_application na
     (subst_instance_sort u sA) (subst_instance_sort u sB) (subst_instance u A) (subst_instance u B)
     (parameter_view_universes u f) (parameter_view_universes u a)
 | npv_let na s b A T body => npv_let na (subst_instance_sort u s)
     (subst_instance u b) (subst_instance u A) (subst_instance u T) (parameter_view_universes u body)
 end.

Lemma parameter_view_lift_term v : forall n k,
 parameter_view_term (parameter_view_lift n k v) = lift n k (parameter_view_term v).
Proof.
 revert v. fix IH 1. intros v n k. destruct v; cbn; try reflexivity.
 - f_equal. rw map_app map_map. f_equal.
   induction actuals as [|a rest tail]; cbn; [reflexivity|]. now rw IH tail.
 - now rw IH.
 - now rw IH.
 - now rw !IH.
 - now rw IH.
Qed.
Lemma parameter_view_subst_term v : forall actuals k,
 parameter_view_term (parameter_view_subst actuals k v) =
 subst (map parameter_view_term actuals) k (parameter_view_term v).
Proof.
 revert v. fix IH 1. intros v actuals k. destruct v; cbn; try reflexivity.
 - destruct (k <=? i); cbn; [|reflexivity]. rw nth_error_map.
   destruct (nth_error actuals (i-k)); cbn.
   + apply parameter_view_lift_term.
   + now rw length_map.
 - f_equal. rw map_app map_map. f_equal.
   induction actuals0 as [|a rest tail]; cbn; [reflexivity|]. now rw IH tail.
 - now rw IH.
 - now rw IH.
 - now rw !IH.
 - now rw IH.
Qed.
Lemma parameter_view_universes_term v : forall u,
 parameter_view_term (parameter_view_universes u v) = subst_instance u (parameter_view_term v).
Proof.
 revert v. fix IH 1. intros v u. destruct v; cbn; try reflexivity.
 - f_equal. rw map_app map_map. f_equal.
   induction actuals as [|a rest tail]; cbn; [reflexivity|]. now rw IH tail.
 - now rw IH.
 - now rw IH.
 - now rw !IH.
 - now rw IH.
Qed.

(** Substitute exactly the recorded prefix. Residual parameters remain bound,
    even when the constructor happens to be uniform in more parameters. *)
Definition parameter_view_specialize u uniform actuals source :=
 parameter_view_subst (List.rev (firstn uniform actuals)) #|skipn uniform actuals|
   (parameter_view_universes u source).
Theorem parameter_view_specialize_term u uniform actuals source :
 parameter_view_term (parameter_view_specialize u uniform actuals source) =
 nested_uniform_instance u uniform (map parameter_view_term actuals) (parameter_view_term source).
Proof.
 unfold parameter_view_specialize, nested_uniform_instance.
 rw parameter_view_subst_term parameter_view_universes_term.
 rw map_rev firstn_map skipn_map length_map. reflexivity.
Qed.


(** Read only the declared uniform count. In particular this parser does not
    search for a larger prefix when the constructor happens to allow one. *)
Fixpoint parameter_view_parse (recorded : inductive -> option nat) t :=
 match t with
 | tRel i => npv_variable i
 | tInd ind u args => match recorded ind with
     | Some n => npv_nested ind u n (firstn n (map (parameter_view_parse recorded) args)) (skipn n args)
     | None => npv_head ind u args
     end
 | tProd na sA sB A B => npv_product na sA sB A (parameter_view_parse recorded B)
 | tLambda na sA sB A B body => npv_lambda na sA sB A B (parameter_view_parse recorded body)
 | tApp na sA sB A B f a => npv_application na sA sB A B
     (parameter_view_parse recorded f) (parameter_view_parse recorded a)
 | tLetIn na s b A body T => npv_let na s b A T (parameter_view_parse recorded body)
 | _ => npv_constant t
 end.
Lemma parameter_view_parse_term recorded t : parameter_view_term (parameter_view_parse recorded t) = t.
Proof.
 induction t using term_forall_list_ind; cbn; try congruence.
 destruct (recorded i); cbn; [|reflexivity].
 f_equal. rw -firstn_map map_map.
 assert (same : map (fun t => parameter_view_term (parameter_view_parse recorded t)) args = args).
 { induction X; cbn; [reflexivity|]. now rw p IHX. }
 now rw same firstn_skipn.
Qed.

Definition parameter_view_binder d s v :=
 match d.(decl_body) with
 | Some b => npv_let d.(decl_name) d.(decl_sort) b d.(decl_type) (tSort s) v
 | None => npv_product d.(decl_name) d.(decl_sort) s d.(decl_type) v
 end.
Fixpoint parameter_view_telescope Γ s v :=
 match Γ with
 | [] => v
 | d::Γ => parameter_view_telescope Γ (sort_of_prod_or_LetIn d s) (parameter_view_binder d s v)
 end.
Lemma parameter_view_telescope_term Γ s v :
 parameter_view_term (parameter_view_telescope Γ s v) = it_mkProd_or_LetIn Γ s (parameter_view_term v).
Proof.
 revert s v. induction Γ as [|d Γ IH]; intros s v; cbn [parameter_view_telescope]; [reflexivity|].
 rw IH. destruct d as [na [b|] A sa]; reflexivity.
Qed.
Definition parameter_view_constructor_instance u uniform actuals container body source :=
 let terms := firstn container.(ind_npars) (map parameter_view_term actuals) in
 parameter_view_telescope (nested_uniform_context u uniform terms container.(ind_params))
   (subst_instance u body.(ind_sort))
   (parameter_view_specialize u uniform (firstn container.(ind_npars) actuals) source).
Theorem parameter_view_constructor_instance_term u uniform actuals container body source :
 parameter_view_term (parameter_view_constructor_instance u uniform actuals container body source) =
 nested_generic_constructor_instance u uniform (map parameter_view_term actuals) container body (parameter_view_term source).
Proof.
 unfold parameter_view_constructor_instance, nested_generic_constructor_instance.
 rw parameter_view_telescope_term parameter_view_specialize_term firstn_map. reflexivity.
Qed.

(** Constructor fields are positive positions; their types must not be stored
    as the unstructured domains of ordinary product views. *)
Inductive nested_parameter_constructor :=
| npcv_tail (t : term)
| npcv_field (na : aname) (sA sB : sort)
    (field : nested_parameter_view) (rest : nested_parameter_constructor)
| npcv_let (na : aname) (s : sort) (b A T : term) (rest : nested_parameter_constructor).
Fixpoint parameter_constructor_term c :=
 match c with
 | npcv_tail t => t
 | npcv_field na sA sB field rest => tProd na sA sB (parameter_view_term field) (parameter_constructor_term rest)
 | npcv_let na s b A T rest => tLetIn na s b A (parameter_constructor_term rest) T
 end.
Fixpoint parameter_constructor_parse recorded t :=
 match t with
 | tProd na sA sB A B => npcv_field na sA sB (parameter_view_parse recorded A) (parameter_constructor_parse recorded B)
 | tLetIn na s b A B T => npcv_let na s b A T (parameter_constructor_parse recorded B)
 | _ => npcv_tail t
 end.
Lemma parameter_constructor_parse_term recorded t :
 parameter_constructor_term (parameter_constructor_parse recorded t) = t.
Proof. induction t; cbn; try reflexivity; now rw ?parameter_view_parse_term ?IHt2 ?IHt3. Qed.
Fixpoint parameter_constructor_subst actuals k c :=
 let terms := map parameter_view_term actuals in
 match c with
 | npcv_tail t => npcv_tail (subst terms k t)
 | npcv_field na sA sB field rest => npcv_field na sA sB (parameter_view_subst actuals k field)
     (parameter_constructor_subst actuals (S k) rest)
 | npcv_let na s b A T rest => npcv_let na s (subst terms k b) (subst terms k A) (subst terms (S k) T)
     (parameter_constructor_subst actuals (S k) rest)
 end.
Lemma parameter_constructor_subst_term c : forall actuals k,
 parameter_constructor_term (parameter_constructor_subst actuals k c) =
 subst (map parameter_view_term actuals) k (parameter_constructor_term c).
Proof. induction c; intros actuals k; cbn; [reflexivity|now rw parameter_view_subst_term IHc|now rw IHc]. Qed.
Fixpoint parameter_constructor_universes u c :=
 match c with
 | npcv_tail t => npcv_tail (subst_instance u t)
 | npcv_field na sA sB field rest => npcv_field na (subst_instance_sort u sA) (subst_instance_sort u sB)
     (parameter_view_universes u field) (parameter_constructor_universes u rest)
 | npcv_let na s b A T rest => npcv_let na (subst_instance_sort u s)
     (subst_instance u b) (subst_instance u A) (subst_instance u T) (parameter_constructor_universes u rest)
 end.
Lemma parameter_constructor_universes_term c u :
 parameter_constructor_term (parameter_constructor_universes u c) = subst_instance u (parameter_constructor_term c).
Proof. induction c; cbn; [reflexivity|now rw parameter_view_universes_term IHc|now rw IHc]. Qed.
Definition parameter_constructor_specialize u uniform actuals source :=
 parameter_constructor_subst (List.rev (firstn uniform actuals)) #|skipn uniform actuals|
   (parameter_constructor_universes u source).
Theorem parameter_constructor_specialize_term u uniform actuals source :
 parameter_constructor_term (parameter_constructor_specialize u uniform actuals source) =
 nested_uniform_instance u uniform (map parameter_view_term actuals) (parameter_constructor_term source).
Proof.
 unfold parameter_constructor_specialize, nested_uniform_instance.
 rw parameter_constructor_subst_term parameter_constructor_universes_term.
 rw map_rev firstn_map skipn_map length_map. reflexivity.
Qed.
Definition parameter_constructor_binder recorded d s c :=
 match d.(decl_body) with
 | Some b => npcv_let d.(decl_name) d.(decl_sort) b d.(decl_type) (tSort s) c
 | None => npcv_field d.(decl_name) d.(decl_sort) s (parameter_view_parse recorded d.(decl_type)) c
 end.
Fixpoint parameter_constructor_telescope recorded Γ s c :=
 match Γ with
 | [] => c
 | d::Γ => parameter_constructor_telescope recorded Γ (sort_of_prod_or_LetIn d s)
     (parameter_constructor_binder recorded d s c)
 end.
Lemma parameter_constructor_telescope_term recorded Γ s c :
 parameter_constructor_term (parameter_constructor_telescope recorded Γ s c) =
 it_mkProd_or_LetIn Γ s (parameter_constructor_term c).
Proof.
 revert s c. induction Γ as [|d Γ IH]; intros s c; cbn [parameter_constructor_telescope]; [reflexivity|].
 rw IH. destruct d as [na [b|] A sa]; cbn [parameter_constructor_binder parameter_constructor_term]; [reflexivity|].
 change (it_mkProd_or_LetIn Γ (Sort.sort_of_product sa s)
   (tProd na sa s (parameter_view_term (parameter_view_parse recorded A)) (parameter_constructor_term c)) =
   it_mkProd_or_LetIn (vass na sa A :: Γ) s (parameter_constructor_term c)).
 rw parameter_view_parse_term. reflexivity.
Qed.
Definition parameter_constructor_instance recorded u uniform actuals container body source :=
 let terms := firstn container.(ind_npars) (map parameter_view_term actuals) in
 parameter_constructor_telescope recorded (nested_uniform_context u uniform terms container.(ind_params))
   (subst_instance u body.(ind_sort))
   (parameter_constructor_specialize u uniform (firstn container.(ind_npars) actuals) source).
Theorem parameter_constructor_instance_term recorded u uniform actuals container body source :
 parameter_constructor_term (parameter_constructor_instance recorded u uniform actuals container body source) =
 nested_generic_constructor_instance u uniform (map parameter_view_term actuals) container body (parameter_constructor_term source).
Proof.
 unfold parameter_constructor_instance, nested_generic_constructor_instance.
 rw parameter_constructor_telescope_term parameter_constructor_specialize_term firstn_map. reflexivity.
Qed.
