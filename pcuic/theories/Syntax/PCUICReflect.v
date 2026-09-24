(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From Equations Require Import Equations.

From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import EnvironmentReflect.
From MetaRocq.Common Require Export Reflect.

Open Scope pcuic.


Local Ltac finish :=
  let h := fresh "h" in
  right ;
  match goal with
  | e : ?t <> ?u |- _ =>
    intro h ; apply e ; now inversion h
  end.

Local Ltac fcase c :=
  let e := fresh "e" in
  case c ; intro e ; [ subst ; try (left ; reflexivity) | finish ].

Local Ltac term_dec_tac term_dec :=
  repeat match goal with
         | t : term, u : term |- _ => fcase (term_dec t u)
         | u : sort, u' : sort |- _ => fcase (eq_dec u u')
         | x : Instance.t, y : Instance.t |- _ =>
           fcase (eq_dec x y)
         | x : Instance.t, y : Instance.t |- _ =>
           fcase (eq_dec x y)
         | x : list aname, y : list aname |- _ => fcase (eq_dec x y)
         | n : nat, m : nat |- _ => fcase (Nat.eq_dec n m)
         | i : ident, i' : ident |- _ => fcase (eq_dec i i')
         | i : kername, i' : kername |- _ => fcase (eq_dec i i')
         | i : string, i' : kername |- _ => fcase (eq_dec i i')
         | n : name, n' : name |- _ => fcase (eq_dec n n')
         | n : aname, n' : aname |- _ => fcase (eq_dec n n')
         | i : prim_val, j : prim_val |- _ => fcase (eq_dec i j)
         | i : inductive, i' : inductive |- _ => fcase (eq_dec i i')
         | x : inductive * nat, y : inductive * nat |- _ =>
           fcase (eq_dec x y)
         | x : case_info, y : case_info |- _ =>
           fcase (eq_dec x y)
         | x : projection, y : projection |- _ => fcase (eq_dec x y)
         end.

Derive NoConfusion NoConfusionHom for term.

Fixpoint eqb_term (u v : term) : bool :=
  match u, v with
  | tRel n, tRel m =>
    eqb n m

  | tEvar e args, tEvar e' args' =>
    eqb e e' && forallb2 eqb_term args args'

  | tVar id, tVar id' =>
    eqb id id'

  | tSort u, tSort u' =>
    eqb u u'

  | tApp na sA sB A B u v, tApp na' sA' sB' A' B' u' v' =>
    eqb na na' && eqb sA sA' && eqb sB sB' &&
    eqb_term A A' && eqb_term B B' && eqb_term u u' && eqb_term v v'

  | tConst c u, tConst c' u' =>
    eqb c c' && eqb u u'

  | tInd i u, tInd i' u' =>
    eqb i i' && eqb u u'

  | tConstruct i k u, tConstruct i' k' u' =>
    eqb i i' &&
    eqb k k' &&
    eqb u u'

  | tLambda na sA sB A B t, tLambda na' sA' sB' A' B' t' =>
    eqb na na' && eqb sA sA' && eqb sB sB' &&
    eqb_term A A' && eqb_term B B' && eqb_term t t'

  | tProd na sA sB A B, tProd na' sA' sB' A' B' =>
    eqb na na' && eqb sA sA' && eqb sB sB' && eqb_term A A' && eqb_term B B'

  | tLetIn na sB b B t T, tLetIn na' sB' b' B' t' T' =>
    eqb na na' && eqb sB sB' &&
    eqb_term b b' && eqb_term B B' && eqb_term t t' && eqb_term T T'

  | tCase indp p c brs, tCase indp' p' c' brs' =>
    eqb indp indp' &&
    eqb_predicate_gen
      eqb
      eqb
      (eqb_context_decl eqb eqb_term)
      (eqb_term) p p' &&
    eqb_term c c' &&
    forallb2 (fun x y =>
      forallb2 (eqb_context_decl eqb eqb_term) x.(bcontext) y.(bcontext) &&
      eqb_term (bbody x) (bbody y)
    ) brs brs'

  | tProj p u params s c, tProj p' u' params' s' c' =>
    eqb p p' && eqb u u' &&
    forallb2 (eqb_app_annot_gen eqb eqb_term) params params' &&
    eqb s s' && eqb_term c c'

  | tFix mfix idx, tFix mfix' idx' =>
    eqb idx idx' &&
    forallb2 (fun x y =>
      eqb_term x.(dtype) y.(dtype) &&
      eqb_term x.(dbody) y.(dbody) &&
      eqb x.(rarg) y.(rarg) &&
      eqb x.(dname) y.(dname) &&
      eqb x.(dsort) y.(dsort)) mfix mfix'

  | tCoFix mfix idx, tCoFix mfix' idx' =>
    eqb idx idx' &&
    forallb2 (fun x y =>
      eqb_term x.(dtype) y.(dtype) &&
      eqb_term x.(dbody) y.(dbody) &&
      eqb x.(rarg) y.(rarg) &&
      eqb x.(dname) y.(dname) &&
      eqb x.(dsort) y.(dsort)) mfix mfix'

  | tPrim p, tPrim p' => @eqb_prim_val _ eqb eqb_term p p'
  | _, _ => false
  end.

Lemma reflectProp_equiv {P Q} b : P <-> Q -> reflectProp P b <-> reflectProp Q b.
Proof.
  intros eqpq; split; intros []; constructor; intuition.
Qed.

Lemma reflectEq_andb {A B} {ra : ReflectEq A} {rb : ReflectEq B} {x x' : A} {y y' : B} :
  reflectProp ({| pr1 := x; pr2 := y |} = {| pr1 := x'; pr2 := y' |}) ((x == x') && (y == y')).
Proof.
  destruct (eqb_spec x x'); try constructor; try congruence.
  destruct (eqb_spec y y'); constructor; congruence.
Qed.

Lemma reflectEq_andb_3 {A B C} {ra : ReflectEq A} {rb : ReflectEq B} {rc : ReflectEq C} {x x' : A} {y y' : B} {z z' : C} :
  reflectProp ({| pr1 := x; pr2 := {| pr1 := y; pr2 := z |} |} = {| pr1 := x'; pr2 := {| pr1 := y'; pr2 := z' |} |}) ((x == x') && (y == y') && (z == z')).
Proof.
  destruct (eqb_spec x x'); try constructor; try congruence.
  destruct (eqb_spec y y'); try constructor; try congruence.
  destruct (eqb_spec z z'); try constructor; try congruence.
Qed.

Lemma reflectEq_andb_left {A B} {ra : ReflectEq A} {p : B -> B -> bool} {x x' : A} {y y' : B} :
  reflectProp (y = y') (p y y') ->
  reflectProp ({| pr1 := x; pr2 := y |} = {| pr1 := x'; pr2 := y' |}) ((x == x') && p y y').
Proof.
  intros hy.
  destruct (eqb_spec x x'); try constructor; try congruence.
  destruct hy; constructor; congruence.
Qed.

Lemma reflectEq_andb_right {A B} {ra : ReflectEq B} {p : A -> A -> bool} {x x' : A} {y y' : B} :
  reflectProp (x = x') (p x x') ->
  reflectProp ({| pr1 := x; pr2 := y |} = {| pr1 := x'; pr2 := y' |}) (p x x' && (y == y')).
Proof.
  intros hx.
  destruct hx; try constructor; try congruence.
  destruct (eqb_spec y y'); try constructor; try congruence.
Qed.

(** The annotated nodes hold up to seven fields, so the pairwise combinator is
    what the proofs use: [NoConfusion] nests the fields to the RIGHT while
    [&&] associates to the LEFT, and re-associating the boolean with [andbA]
    lets one peel a field at a time whatever the arity. *)
Lemma reflectEq_sig2 {A B} {p : A -> A -> bool} {q : B -> B -> bool} {x x' : A} {y y' : B} :
  reflectProp (x = x') (p x x') ->
  reflectProp (y = y') (q y y') ->
  reflectProp ({| pr1 := x; pr2 := y |} = {| pr1 := x'; pr2 := y' |}) (p x x' && q y y').
Proof.
  intros hx hy.
  destruct hx; try constructor; try congruence.
  destruct hy; constructor; congruence.
Qed.

Lemma reflectProp_noConfusion {A} {noconf : NoConfusionPackage A} (x y : A) b : reflectProp (x = y) b <-> reflectProp (NoConfusion x y) b.
Proof.
  eapply reflectProp_equiv.
  split. eapply noConfusion_inv. eapply noConfusion.
Qed.

Lemma reflectProp_sigma_simpl {A B : Type} (x x' : A) (y y' : B) b :
  reflectProp (x = x' /\ y = y') b <->
  reflectProp ({| pr1 := x; pr2 := y|} = {| pr1 := x'; pr2 := y' |}) b.
Proof.
  eapply reflectProp_equiv. intuition auto; congruence.
Qed.

Lemma reflect_prop_list {A} {l l' : list A} {p : A -> A -> bool} :
  All (fun x : A => forall y : A, reflectProp (x = y) (p x y)) l ->
  reflectProp (l = l') (forallb2 p l l').
Proof.
  intros a; revert l'.
  induction a; intros []; cbn; try constructor; try congruence.
  destruct (IHa l0).
  destruct (p0 a0); try constructor; try congruence.
  rw andb_false_r. constructor; congruence.
Qed.

Local Ltac t := try constructor; intuition auto; try congruence.
Local Ltac t' := rw /= ?andb_false_r ?andb_true_r /=; t.

Lemma reflect_prop_context_decl (d d' : context_decl) :
  ondecl (fun x : term => forall y : term, reflectProp (x = y) (eqb_term x y)) d ->
  reflectProp (d = d') (eqb_context_decl eqb eqb_term d d').
Proof.
  intros []; cbn in *.
  destruct d as [na [b|] ty s]; cbn in *; t';
  destruct d' as [na' [b'|] ty' s']; cbn in *; t';
  destruct (eqb_spec na na'); t'; destruct (r ty'); t';
  destruct (eqb_spec s s'); t'; destruct (o b'); t'.
Qed.

(** The three terms of an annotation are compared by the same induction
    hypothesis that [term_forall_list_ind] hands out through [on_annot]. *)
Lemma reflect_prop_app_annot (a a' : app_annot) :
  on_annot (fun x : term => forall y : term, reflectProp (x = y) (eqb_term x y)) a ->
  reflectProp (a = a') (eqb_app_annot_gen eqb eqb_term a a').
Proof.
  intros [hdom [hcod harg]].
  destruct a as [na sdom scod dom cod arg], a' as [na' sdom' scod' dom' cod' arg'];
    cbn in *; unfold eqb_app_annot_gen; cbn.
  destruct (eqb_spec na na'); t'.
  destruct (eqb_spec sdom sdom'); t'.
  destruct (eqb_spec scod scod'); t'.
  destruct (hdom dom'); t'.
  destruct (hcod cod'); t'.
  destruct (harg arg'); t'.
Qed.

Transparent eqb_prim_model eqb_prim_val.

(** Stated as a lemma rather than as the instance's obligation, so that it can
    be worked on by name. *)
Lemma eqb_term_spec (x y : term) : reflectProp (x = y) (eqb_term x y).
Proof.
  induction x using term_forall_list_ind in y |- *; destruct y; try constructor; cbn; try congruence.
  (* [tRel], [tVar], [tEvar], [tSort] *)
  1: destruct (eqb_spec n n0); t.
  1: destruct (eqb_spec i i0); t.
  1: (destruct (eqb_spec n n0); t'; destruct (reflect_prop_list (l' := l0) X); t').
  1: destruct (eqb_spec s u); t.
  (* The annotated binders and the application node: every field of the node is
     compared, the sorts included, so each case destructs one reflection per
     field. *)
  1: (destruct (eqb_spec n na); t'; destruct (eqb_spec sA sA0); t';
      destruct (eqb_spec sB sB0); t'; destruct (IHx1 y1); t'; destruct (IHx2 y2); t').
  1: (destruct (eqb_spec n na); t'; destruct (eqb_spec sA sA0); t';
      destruct (eqb_spec sB sB0); t'; destruct (IHx1 y1); t'; destruct (IHx2 y2); t';
      destruct (IHx3 y3); t').
  1: (destruct (eqb_spec n na); t'; destruct (eqb_spec sB sB0); t';
      destruct (IHx1 y1); t'; destruct (IHx2 y2); t'; destruct (IHx3 y3); t';
      destruct (IHx4 y4); t').
  1: (destruct (eqb_spec n na); t'; destruct (eqb_spec sA sA0); t';
      destruct (eqb_spec sB sB0); t'; destruct (IHx1 y1); t'; destruct (IHx2 y2); t';
      destruct (IHx3 y3); t'; destruct (IHx4 y4); t').
  (* [tConst], [tInd], [tConstruct] *)
  1: (destruct (eqb_spec s k); t'; destruct (eqb_spec u ui); t').
  1: (destruct (eqb_spec i ind); t'; destruct (eqb_spec u ui); t').
  1: (destruct (eqb_spec i ind); t'; destruct (eqb_spec n n0); t';
      destruct (eqb_spec u ui); t').
  (* [tCase].  The predicate's two spines are lists of ANNOTATIONS, so the
     induction hypotheses arrive through [on_annot] and are turned into
     reflections of annotation equality before [reflect_prop_list] can use
     them. *)
  1: unfold eqb_predicate_gen.
  1: destruct X as [ap [ai [ac rr]]].
  1: (assert (ap' : All (fun a : app_annot => forall a',
        reflectProp (a = a') (eqb_app_annot_gen eqb eqb_term a a')) (pparams p))
      by (eapply All_impl; [exact ap|]; cbv beta; intros ? h ?;
          now eapply reflect_prop_app_annot)).
  1: (assert (ai' : All (fun a : app_annot => forall a',
        reflectProp (a = a') (eqb_app_annot_gen eqb eqb_term a a')) (pindices p))
      by (eapply All_impl; [exact ai|]; cbv beta; intros ? h ?;
          now eapply reflect_prop_app_annot)).
  1: (assert (ac' : All (fun d : context_decl => forall d',
        reflectProp (d = d') (eqb_context_decl eqb eqb_term d d')) (pcontext p))
      by (eapply All_impl; [exact ac|]; cbv beta; intros ? h ?;
          now eapply reflect_prop_context_decl)).
  1: (destruct (eqb_spec ind indn); t';
      destruct (reflect_prop_list (l' := pparams p0) ap'); t';
      destruct (reflect_prop_list (l' := pindices p0) ai'); t';
      destruct (eqb_spec (psort p) (psort p0)); t';
      destruct (eqb_spec (puinst p) (puinst p0)); t';
      destruct (reflect_prop_list (l' := pcontext p0) ac'); t';
      destruct (rr (preturn p0)); t'; destruct (IHx y); t').
  1: (assert (br' : All (fun b : branch term => forall b',
        reflectProp (b = b')
          (forallb2 (eqb_context_decl eqb eqb_term) (bcontext b) (bcontext b') &&
           eqb_term (bbody b) (bbody b'))) l)).
  2: (destruct (reflect_prop_list (l' := brs) br'); t'; subst;
      destruct p, p0; cbn in *; congruence).
  1: (eapply All_impl; [exact X0|]; cbv beta; intros [bctx bbod] [hc hb] [bctx' bbod'];
      cbn in *;
      assert (hc' : All (fun d : context_decl => forall d',
        reflectProp (d = d') (eqb_context_decl eqb eqb_term d d')) bctx)
        by (eapply All_impl; [exact hc|]; cbv beta; intros ? ? ?;
            now eapply reflect_prop_context_decl);
      destruct (reflect_prop_list (l' := bctx') hc'); t'; destruct (hb bbod'); t').
  (* [tProj] carries the scrutinee's parameter spine and the sort of the
     instantiated projection type. *)
  1: (assert (pa : All (fun a : app_annot => forall a',
        reflectProp (a = a') (eqb_app_annot_gen eqb eqb_term a a')) pars)
        by (eapply All_impl; [exact X|]; cbv beta; intros ? h ?;
            now eapply reflect_prop_app_annot);
      destruct (eqb_spec s p); t'; destruct (eqb_spec u ui); t';
      destruct (reflect_prop_list (l' := params) pa); t';
      destruct (eqb_spec sp s0); t'; destruct (IHx y); t').
  (* [tFix] and [tCoFix]: a definition also carries the sort of its type. *)
  1: (destruct (eqb_spec n idx); t'; case: (reflect_prop_list (l := m) (l' := mfix)); t').
  1: (eapply All_impl; [exact X|]; cbv beta; intros []; cbn; intros [r r0] []; cbn;
      destruct (r dtype0); t'; destruct (r0 dbody0); t';
      destruct (eqb_spec rarg rarg0); t'; destruct (eqb_spec dname dname0); t';
      destruct (eqb_spec dsort dsort0); t').
  1: (destruct (eqb_spec n idx); t'; case: (reflect_prop_list (l := m) (l' := mfix)); t').
  1: (eapply All_impl; [exact X|]; cbv beta; intros []; cbn; intros [r r0] []; cbn;
      destruct (r dtype0); t'; destruct (r0 dbody0); t';
      destruct (eqb_spec rarg rarg0); t'; destruct (eqb_spec dname dname0); t';
      destruct (eqb_spec dsort dsort0); t').
  (* [tPrim] is untouched by the annotation. *)
  apply reflectProp_noConfusion; cbn.
  destruct p, p; cbn in *; destruct prim, p; cbn; nodec.
  1: (case: eqb_spec; intros; subst; nodec; constructor; auto).
  1: (case: eqb_spec; intros; subst; nodec; constructor; auto).
  1: (case: eqb_spec; intros; subst; nodec; constructor; auto).
  destruct X as [eqty [eqd eqv]]. unfold eqb_array.
  destruct (eqty (array_type a0)); t'.
  2: (noconf H0; auto).
  destruct (eqd (array_default a0)); t'.
  2: (noconf H1; auto).
  case: eqb_spec; intros; subst; nodec; cbn.
  case: (reflect_prop_list (l' := array_value a0) eqv); t'.
  1: (f_equal; f_equal; destruct a, a0; cbn in *; congruence).
  1: (noconf H1; auto).
Qed.

#[global] Instance eqb_term_reflect : ReflectEq term :=
  {| eqb := eqb_term ; eqb_spec := eqb_term_spec |}.

#[global]
Instance EqDec_term : EqDec term := ReflectEq_EqDec _.

(** Spines are lists of annotations, so they need their own instance before any
    record holding one can get theirs. *)
#[program, global]
Instance reflect_app_annot : ReflectEq app_annot :=
  {| eqb := eqb_app_annot_gen eqb eqb |}.
Next Obligation.
Proof.
  destruct x as [na sdom scod dom cod arg], y as [na' sdom' scod' dom' cod' arg'];
    unfold eqb_app_annot_gen; cbn -[eqb]. finish_reflect.
Qed.

(** This is defined using reflect_list, so no issue of computing with proofs here. *)
#[global]
Instance eqb_ctx : ReflectEq context := _.

Definition eqb_predicate (p p' : predicate term) : bool :=
  eqb (p.(pparams), p.(pindices), p.(psort), p.(puinst), p.(pcontext), p.(preturn))
    (p'.(pparams), p'.(pindices), p'.(psort), p'.(puinst), p'.(pcontext), p'.(preturn)).

#[program,global]
Instance reflect_eq_predicate : ReflectEq (predicate term) :=
  {| eqb := eqb_predicate |}.
Next Obligation.
Proof.
  unfold eqb_predicate. destruct x, y; cbn.
  case: eqb_spec; t.
Qed.

#[program, global] Instance branch_eq_dec : ReflectEq (branch term) :=
  { eqb br br' := eqb (br.(bcontext), br.(bbody)) (br'.(bcontext), br'.(bbody)) }.
Next Obligation.
Proof. destruct x, y; cbn; case: eqb_spec; t. Qed.

Definition eqb_context_decl (x y : context_decl) :=
  eqb (x.(decl_name), x.(decl_body), x.(decl_type), x.(decl_sort))
    (y.(decl_name), y.(decl_body), y.(decl_type), y.(decl_sort)).

#[program, global]
Instance eq_ctx : ReflectEq context_decl :=
  {| eqb := eqb_context_decl |}.
Next Obligation.
Proof.
  unfold eqb_context_decl.
  destruct x, y; cbn.
  case: eqb_spec; t'.
Qed.

Definition eqb_constant_body (x y : constant_body) :=
  let (tyx, bodyx, univx, relx) := x in
  let (tyy, bodyy, univy, rely) := y in
  eqb tyx tyy && eqb bodyx bodyy && eqb univx univy && eqb relx rely.

#[program, global]
Instance reflect_constant_body : ReflectEq constant_body :=
 {| eqb := eqb_constant_body |}.
Next Obligation.
  destruct x, y; unfold eqb_constant_body; finish_reflect.
Qed.

Local Infix "==?" := eqb (at level 20).

Definition eqb_constructor_body (x y : constructor_body) :=
  x.(cstr_name) ==? y.(cstr_name) &&
  x.(cstr_args) ==? y.(cstr_args) &&
  x.(cstr_indices) ==? y.(cstr_indices) &&
  x.(cstr_type) ==? y.(cstr_type) &&
  x.(cstr_arity) ==? y.(cstr_arity).

#[program, global]
Instance reflect_constructor_body : ReflectEq constructor_body :=
  {| eqb := eqb_constructor_body |}.
Next Obligation.
Proof.
  destruct x, y; cbn in *.
  unfold eqb_constructor_body; cbn -[eqb]. finish_reflect.
Qed.

Definition eqb_projection_body (x y : projection_body) :=
  (x.(proj_name), x.(proj_type), x.(proj_sort), x.(proj_relevance)) ==
  (y.(proj_name), y.(proj_type), y.(proj_sort), y.(proj_relevance)).

#[program, global]
Instance reflect_projection_body : ReflectEq projection_body :=
  {| eqb := eqb_projection_body |}.
Next Obligation.
Proof.
  unfold eqb_projection_body.
  case: eqb_spec.
  destruct x, y; cbn in *. constructor; auto. congruence.
  unfold eqb_constructor_body; cbn -[eqb]. finish_reflect.
Qed.

Definition eqb_one_inductive_body (x y : one_inductive_body) :=
  x.(ind_name) ==? y.(ind_name) &&
  x.(ind_indices) ==? y.(ind_indices) &&
  x.(ind_sort) ==? y.(ind_sort) &&
  x.(ind_type) ==? y.(ind_type) &&
  x.(ind_type_sort) ==? y.(ind_type_sort) &&
  x.(ind_kelim) ==? y.(ind_kelim) &&
  x.(ind_ctors) ==? y.(ind_ctors) &&
  x.(ind_projs) ==? y.(ind_projs) &&
  x.(ind_relevance) ==? y.(ind_relevance).

#[program, global]
Instance reflect_one_inductive_body : ReflectEq one_inductive_body :=
  {| eqb := eqb_one_inductive_body |}.
Next Obligation.
Proof.
  destruct x, y; unfold eqb_one_inductive_body; cbn -[eqb]; finish_reflect.
Qed.

Definition eqb_mutual_inductive_body (x y : mutual_inductive_body) :=
  let (f, n, p, b, u, v) := x in
  let (f', n', p', b', u', v') := y in
  eqb f f' && eqb n n' && eqb b b' && eqb p p' && eqb u u' && eqb v v'.

#[program, global]
Instance reflect_mutual_inductive_body : ReflectEq mutual_inductive_body :=
  {| eqb := eqb_mutual_inductive_body |}.
Next Obligation.
Proof.
  destruct x, y; unfold eqb_mutual_inductive_body; finish_reflect.
Qed.

Definition eqb_global_decl x y :=
  match x, y with
  | ConstantDecl cst, ConstantDecl cst' => eqb cst cst'
  | InductiveDecl mib, InductiveDecl mib' => eqb mib mib'
  | _, _ => false
  end.

#[program, global]
Instance reflect_global_decl : ReflectEq global_decl :=
  {| eqb := eqb_global_decl |}.
Next Obligation.
Proof.
  unfold eqb_global_decl. destruct x, y; finish_reflect.
Qed.

Module PCUICTermDecide <: TermDecide PCUICTerm.
  #[export] Instance term_eq_dec : EqDec term := _.
  Include TermDecideReflectInstances PCUICTerm.
End PCUICTermDecide.

Module PCUICEnvironmentDecide <: EnvironmentDecide PCUICTerm PCUICEnvironment.
  #[export] Instance context_eq_dec : EqDec context := _.
  #[export] Instance constructor_body_eq_dec : EqDec constructor_body := _.
  #[export] Instance projection_body_eq_dec : EqDec projection_body := _.
  #[export] Instance one_inductive_body_eq_dec : EqDec one_inductive_body := _.
  #[export] Instance mutual_inductive_body_eq_dec : EqDec mutual_inductive_body := _.
  #[export] Instance constant_body_eq_dec : EqDec constant_body := _.
  #[export] Instance global_decl_eq_dec : EqDec global_decl := _.
  Include EnvironmentDecideReflectInstances PCUICTerm PCUICEnvironment.
End PCUICEnvironmentDecide.

Module PCUICEnvironmentReflect := EnvironmentReflect PCUICTerm PCUICEnvironment PCUICTermDecide PCUICEnvironmentDecide.
