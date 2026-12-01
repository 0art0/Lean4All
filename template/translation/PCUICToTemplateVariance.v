(* Distributed under the terms of the MIT license. *)
(** The variance condition of [on_inductive] ([pcuic_inductive_variance_ok])
    reads only syntax retained by Template, so it is decided on a Template
    declaration: [template_variance_okb kn raw] equals the PCUIC condition of
    every block erasing to [raw]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICPrimitive.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Set Default Goal Selector "!".

Section TemplateIrrelevantFree.
  Context (irr : nat -> bool) (own : inductive -> Instance.t -> bool).

  Fixpoint template_irr_free (t : Ast.term) : bool :=
    match t with
    | Ast.tRel _ | Ast.tVar _ | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ | Ast.tNat _ _ => true
    | Ast.tStr n _ x => irr_free_instance irr n.(sn_list_univ) && template_irr_free x
    | Ast.tEvar _ args => forallb template_irr_free args
    | Ast.tSort s => irr_free_sort irr s
    | Ast.tCast t _ A => template_irr_free t && template_irr_free A
    | Ast.tProd _ A B | Ast.tLambda _ A B => template_irr_free A && template_irr_free B
    | Ast.tLetIn _ b A t => template_irr_free b && template_irr_free A && template_irr_free t
    | Ast.tApp f args => template_irr_free f && forallb template_irr_free args
    | Ast.tConst _ u => irr_free_instance irr u
    | Ast.tInd i u => own i u || irr_free_instance irr u
    | Ast.tConstruct _ _ u => irr_free_instance irr u
    | Ast.tCase _ p c brs =>
        irr_free_instance irr p.(Ast.puinst) && forallb template_irr_free p.(Ast.pparams)
        && option_default (forallb template_irr_free) p.(Ast.pinvert) true
        && template_irr_free p.(Ast.preturn) && template_irr_free c
        && forallb (fun br => template_irr_free br.(Ast.bbody)) brs
    | Ast.tProj _ c => template_irr_free c
    | Ast.tFix defs _ | Ast.tCoFix defs _ =>
        forallb (fun d => template_irr_free d.(TemplateBasicAst.dtype)
          && template_irr_free d.(TemplateBasicAst.dbody)) defs
    | Ast.tArray u arr def ty => irr_free_universe irr u && forallb template_irr_free arr
        && template_irr_free def && template_irr_free ty
    end.

  Definition template_irr_free_decl (d : Ast.Env.context_decl) :=
    template_irr_free d.(TemplateBasicAst.decl_type)
    && option_default template_irr_free d.(TemplateBasicAst.decl_body) true.

  Lemma template_irr_free_mkApps f args :
    template_irr_free (Ast.mkApps f args) = template_irr_free f && forallb template_irr_free args.
  Proof.
    destruct args as [|a args]; [cbn; now rw andb_true_r|].
    destruct f; cbn; try reflexivity.
    rw forallb_app. now rw andb_assoc.
  Qed.

  Lemma template_irr_free_trans t : template_irr_free (trans t) = irr_free irr own t.
  Proof.
    induction t using term_forall_list_ind;
      cbn [trans irr_free template_irr_free];
      try rw template_irr_free_mkApps;
      cbn [template_irr_free option_default]; autorewrite with map;
      unfold test_def in *; cbn in *; solve_all; try easy;
      try (repeat (f_equal; solve_all)).
    - now rw andb_true_r IHt4.
    - destruct p as [tag value]. destruct value; cbn in *; simp test_primu; try reflexivity.
      autorewrite with map; solve_all; repeat (f_equal; solve_all).
  Qed.
End TemplateIrrelevantFree.

Lemma abstract_inductive_block_mkApps' kn ninds k u f args :
  abstract_inductive_block kn ninds k u (Ast.mkApps f args) =
  Ast.mkApps (abstract_inductive_block kn ninds k u f)
    (map (abstract_inductive_block kn ninds k u) args).
Proof.
  destruct args as [|a args]; [reflexivity|].
  destruct f; cbn; try reflexivity.
  rw map_app -AstUtils.mkApps_app. reflexivity.
Qed.

(** An induction principle on Template terms through the lists they store. *)
Lemma template_term_ind (P : Ast.term -> Type) :
  (forall n, P (Ast.tRel n)) ->
  (forall i, P (Ast.tVar i)) ->
  (forall n l, All P l -> P (Ast.tEvar n l)) ->
  (forall s, P (Ast.tSort s)) ->
  (forall t k A, P t -> P A -> P (Ast.tCast t k A)) ->
  (forall na A B, P A -> P B -> P (Ast.tProd na A B)) ->
  (forall na A b, P A -> P b -> P (Ast.tLambda na A b)) ->
  (forall na b A t, P b -> P A -> P t -> P (Ast.tLetIn na b A t)) ->
  (forall f args, P f -> All P args -> P (Ast.tApp f args)) ->
  (forall c u, P (Ast.tConst c u)) ->
  (forall ind u, P (Ast.tInd ind u)) ->
  (forall ind i u, P (Ast.tConstruct ind i u)) ->
  (forall ci p c brs, Ast.tCasePredProp P P p -> P c ->
     All (fun b => P b.(Ast.bbody)) brs -> P (Ast.tCase ci p c brs)) ->
  (forall pr c, P c -> P (Ast.tProj pr c)) ->
  (forall defs n, All (fun d => P d.(TemplateBasicAst.dtype) *
     P d.(TemplateBasicAst.dbody)) defs -> P (Ast.tFix defs n)) ->
  (forall defs n, All (fun d => P d.(TemplateBasicAst.dtype) *
     P d.(TemplateBasicAst.dbody)) defs -> P (Ast.tCoFix defs n)) ->
  (forall i, P (Ast.tInt i)) ->
  (forall f, P (Ast.tFloat f)) ->
  (forall s, P (Ast.tString s)) ->
  (forall u l d ty, All P l -> P d -> P ty -> P (Ast.tArray u l d ty)) ->
  (forall ind value, P (Ast.tNat ind value)) ->
  (forall n p x, P x -> P (Ast.tStr n p x)) ->
  forall t, P t.
Proof.
  intros until t. revert t.
  fix auxt 1. move auxt at top.
  destruct t; match goal with H : _ |- _ => apply H end; try apply auxt.
  all: try (match goal with |- All _ ?l => revert l end;
    fix auxl 1; intros []; constructor; [|apply auxl]; try split; apply auxt).
  split; [|split; [apply auxt|]].
  - generalize (Ast.pparams type_info). fix auxl 1.
    intros []; constructor; [|apply auxl]. apply auxt.
  - destruct (Ast.pinvert type_info) as [l|]; cbn; [|exact tt].
    revert l. fix auxl 1. intros []; constructor; [|apply auxl]. apply auxt.
Defined.

(** On Template syntax, abstraction turns the block's own occurrences into
    variables, so it removes exactly the occurrences [own_occurrence] exempts. *)
Lemma template_irr_free_abstract_template irr kn ninds u t k :
  template_irr_free irr no_own (abstract_inductive_block kn ninds k u t) =
  template_irr_free irr (own_occurrence kn ninds u) t.
Proof.
  induction t in k |- * using template_term_ind;
    cbn [abstract_inductive_block template_irr_free]; try reflexivity.
  all: rw ?template_irr_free_mkApps ?forallb_map.
  all: try solve [solve_all; repeat (f_equal; eauto; solve_all)].
  all: try solve [rw (All_forallb_eq_forallb _ _ (fun d => template_irr_free irr (own_occurrence kn ninds u)
      d.(TemplateBasicAst.dtype) && template_irr_free irr (own_occurrence kn ninds u)
      d.(TemplateBasicAst.dbody)) _ X); [intros d [hd hb]; cbn; now rw hd hb|reflexivity]].
  - unfold own_occurrence, no_own. destruct (_ && _ && _); reflexivity.
  - destruct X as [hpar [hret hinv]]. cbn.
    have hl : forall k' l, All (fun x => forall k, template_irr_free irr no_own
        (abstract_inductive_block kn ninds k u x) = template_irr_free irr (own_occurrence kn ninds u) x) l ->
      forallb (fun x => template_irr_free irr no_own (abstract_inductive_block kn ninds k' u x)) l =
      forallb (template_irr_free irr (own_occurrence kn ninds u)) l.
    { intros k' l hl. induction hl; cbn; [reflexivity|]. now rw p0 IHhl. }
    rw IHt hret (hl _ _ hpar).
    replace (option_default _ (option_map _ (T.pinvert p)) true) with
      (option_default (forallb (template_irr_free irr (own_occurrence kn ninds u))) (Ast.pinvert p) true).
    2: { destruct (T.pinvert p) as [l|]; cbn in *; [|reflexivity].
         rw forallb_map. symmetry. exact (hl _ _ hinv). }
    rw ?forallb_map.
    rw (All_forallb_eq_forallb _ _ (fun br => template_irr_free irr (own_occurrence kn ninds u) br.(Ast.bbody)) _ X0).
    { intros br hbr. cbn. apply hbr. }
    reflexivity.
Qed.

(** The block's own occurrences become variables under Template's
    abstraction, so the Template check needs no exemption. *)
Lemma template_irr_free_abstract irr kn ninds u t k :
  template_irr_free irr no_own (abstract_inductive_block kn ninds k u (trans t)) =
  irr_free irr (own_occurrence kn ninds u) t.
Proof.
  now rw template_irr_free_abstract_template template_irr_free_trans.
Qed.

  Definition template_variance_universes_ok (raw : Ast.Env.mutual_inductive_body) : bool :=
    match raw.(Ast.Env.ind_variance), raw.(Ast.Env.ind_universes) with
    | None, _ => true
    | Some v, Polymorphic_ctx (names, _) => #|v| =? #|names|
    | Some _, Monomorphic_ctx => false
    end.

(** The bodies of let bound parameters are data a constructor argument may
    mention (TO_REVIEW note 116.2). *)
Definition template_irr_free_let_bodies (irr : nat -> bool) (Γ : Ast.Env.context) : bool :=
  forallb (fun d => option_default (template_irr_free irr no_own)
                      d.(TemplateBasicAst.decl_body) true) Γ.

Definition template_variance_body_ok (irr : nat -> bool) (params : Ast.Env.context)
    (body : Ast.Env.one_inductive_body) : bool :=
  forallb (fun c => template_irr_free_let_bodies irr params
                   && forallb (template_irr_free_decl irr no_own) c.(Ast.Env.cstr_args)
                   && forallb (template_irr_free irr no_own) c.(Ast.Env.cstr_indices))
    body.(Ast.Env.ind_ctors)
  && forallb (fun p => template_irr_free irr no_own p.(Ast.Env.proj_type)) body.(Ast.Env.ind_projs).

(** The checker's decision of [pcuic_inductive_variance_ok]. *)
Definition template_variance_okb (raw : Ast.Env.mutual_inductive_body) : bool :=
  template_variance_universes_ok raw &&
  match raw.(Ast.Env.ind_variance) with
  | None => true
  | Some v => forallb (template_variance_body_ok (irrelevant_positions v) raw.(Ast.Env.ind_params))
                raw.(Ast.Env.ind_bodies)
  end.

Lemma forallb_mapi_map_const {A B C} (p : C -> bool) (q : A -> bool) (f : nat -> B -> C) (g : A -> B) l :
  (forall i x, p (f i (g x)) = q x) -> forallb p (mapi f (map g l)) = forallb q l.
Proof.
  intro h. unfold mapi. generalize 0. induction l as [|x l ih]; intro n; [reflexivity|].
  cbn. now rw h ih.
Qed.

Lemma template_irr_free_abstract_decl irr kn ninds u k d :
  template_irr_free_decl irr no_own
    (TemplateBasicAst.map_decl (abstract_inductive_block kn ninds k u) (trans_decl d)) =
  irr_free_decl irr (own_occurrence kn ninds u) d.
Proof.
  destruct d as [na [b|] ty srt]; unfold template_irr_free_decl, irr_free_decl; cbn;
    now rw ?template_irr_free_abstract.
Qed.

Lemma template_irr_free_abstract_context irr kn ninds base u Γ :
  forallb (template_irr_free_decl irr no_own) (abstract_block_context kn ninds base u (trans_local Γ)) =
  irr_free_context irr (own_occurrence kn ninds u) Γ.
Proof.
  unfold abstract_block_context, trans_local, irr_free_context.
  apply forallb_mapi_map_const. intros i d. apply template_irr_free_abstract_decl.
Qed.

Lemma template_irr_free_let_bodies_trans irr Γ :
  template_irr_free_let_bodies irr (trans_local Γ) = irr_free_let_bodies irr Γ.
Proof.
  unfold template_irr_free_let_bodies, irr_free_let_bodies, trans_local.
  rw forallb_map. apply forallb_ext => d.
  destruct d as [na [b|] ty srt]; cbn; [|reflexivity].
  apply template_irr_free_trans.
Qed.

Lemma template_variance_body_ok_trans irr kn ninds npars u params d b :
  trans_one_ind_body kn ninds npars u d = Some b ->
  template_variance_body_ok irr (trans_local params) b =
  irrelevant_variance_ok_body irr (own_occurrence kn ninds u) params d.
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim d); cbn; [|discriminate].
  intros [= <-]. unfold template_variance_body_ok, irrelevant_variance_ok_body; cbn.
  rw !forallb_map. f_equal.
  - apply forallb_ext => c. cbn.
    rw template_irr_free_let_bodies_trans template_irr_free_abstract_context forallb_map. f_equal.
    apply forallb_ext => t. apply template_irr_free_abstract.
  - apply forallb_ext => pr. cbn. apply template_irr_free_trans.
Qed.

Lemma template_variance_bodies_trans irr kn ninds npars u params ds bs :
  map_option_out (map (trans_one_ind_body kn ninds npars u) ds) = Some bs ->
  forallb (template_variance_body_ok irr (trans_local params)) bs =
  forallb (irrelevant_variance_ok_body irr (own_occurrence kn ninds u) params) ds.
Proof.
  induction ds as [|d ds ih] in bs |- *; cbn; [now intros [= <-]|].
  destruct (trans_one_ind_body kn ninds npars u d) eqn:hd; [|discriminate].
  destruct (map_option_out _) eqn:hds; [|discriminate]. intros [= <-]. cbn.
  now rw (template_variance_body_ok_trans _ _ _ _ _ _ _ _ hd) (ih _ eq_refl).
Qed.

(** The Template decision agrees with the condition of every PCUIC block
    erasing to the declaration. *)
Theorem template_variance_okb_trans kn md raw :
  trans_minductive_body kn md = Some raw ->
  template_variance_okb raw = pcuic_inductive_variance_ok kn md.
Proof.
  unfold trans_minductive_body.
  destruct (map_option_out _) as [bs|] eqn:hbs; cbn; [|discriminate]. intros [= <-].
  unfold template_variance_okb, pcuic_inductive_variance_ok, irrelevant_variance_ok,
    template_variance_universes_ok, variance_universes_ok; cbn.
  destruct (ind_variance md) as [v|]; [|reflexivity]. f_equal.
  exact (template_variance_bodies_trans _ _ _ _ _ _ _ _ hbs).
Qed.

(** The arities stage only constrains the shape of the variance list. *)
Lemma template_variance_universes_ok_spec raw md :
  raw.(Ast.Env.ind_variance) = md.(ind_variance) ->
  raw.(Ast.Env.ind_universes) = md.(ind_universes) ->
  template_variance_universes_ok raw = variance_universes_ok md.
Proof.
  intros hv hu. unfold template_variance_universes_ok, variance_universes_ok. now rw hv hu.
Qed.
