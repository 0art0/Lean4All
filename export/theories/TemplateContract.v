(* Distributed under the terms of the MIT license. *)
(** * The normal form of Template terms and environments

    The checker does not give back its input verbatim: the printed
    environment is the translation of the checked PCUIC environment, in
    which casts are gone, the [pinvert] of every [tCase] is the list of
    its indices, and a bare or under-applied inductive type or
    constructor is eta-expanded over its telescope,
    [λΔ. I ext(Δ)] (PCUIC's inductive and constructor nodes carry
    their arguments).  The round trip compares input and output
    after bringing both to the normal form of this file:

    - [erase_pinvert]: [pinvert := None] in every [tCase];
    - [strip_casts]: [tCast t _ _ ↦ t], rebuilding applications with
      [mkApps] so that a cast removed from a head keeps the application
      shape the format requires;
    - [contract_heads]: bottom-up, a chain of binders whose body is an
      inductive type or constructor applied to the variables of the chain
      ([ext_list], Template's [to_extended_list]) is that head.  This is
      eta-contraction of inductive and constructor heads only.  The
      chain is dropped whole, so the relation also discards its binder
      types and the values and types of its [let]s; they are
      η/ζ-redundant, as the body mentions only the [ext_list]
      variables;
    - [norm_term] composes the three, [norm_env] applies it to every term
      of an environment ([map_env_terms]), and [norm_template] takes the
      parser's canonical form ([canon_env]) of the result.

    Main results: [norm_term_exportable], [norm_term_idem],
    [norm_template_exportable], [norm_template_idem],
    [canon_norm_template], [norm_template_canon], and [eta_head_shape],
    the shape of the checker's eta-expansion that [contract_heads]
    undoes. *)
From Stdlib Require Import List Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonEnv.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Applications

    The format stores an application as a chain of binary applications
    from a head that is not an application, so [exportable] requires the
    head of [tApp f args] not to be an application and [args] to be
    nonempty.  [mkApps] keeps that shape ([mkApps_app_shaped]). *)

Definition app_shaped (t : term) : bool :=
  match t with
  | tApp g gs => negb (isApp g) && negb (is_nil gs)
  | _ => true
  end.

Lemma not_app_shaped t : isApp t = false -> app_shaped t = true.
Proof. now destruct t. Qed.

Lemma mkApps_app_shaped f l : app_shaped f = true -> app_shaped (mkApps f l) = true.
Proof.
  destruct l as [|a l]; [easy|]. destruct f; cbn; try reflexivity.
  intros h. apply andb_prop in h as [h _]. rewrite h. now destruct args.
Qed.

Lemma exportable_mkApps f args : app_shaped f = true ->
  exportable (mkApps f args) = exportable f && forallb exportable args.
Proof.
  destruct args as [|a args]; [cbn; now rewrite andb_true_r|].
  destruct f; cbn; try reflexivity.
  intros h. apply andb_prop in h as [h1 h2]. rewrite forallb_app.
  replace (is_nil (args0 ++ a :: args)) with false by now destruct args0.
  rewrite h1, h2; cbn. now rewrite andb_assoc.
Qed.

Lemma exportable_app_shaped t : exportable t = true -> app_shaped t = true.
Proof. destruct t; cbn; try reflexivity. now intros h; apply andb_prop in h as [h _]; apply andb_prop in h as [h _]. Qed.

Lemma mkApps_app f l l' : mkApps (mkApps f l) l' = mkApps f (l ++ l').
Proof.
  destruct l as [|a l]; [reflexivity|]. destruct l' as [|b l']; [now rewrite app_nil_r|].
  destruct f; cbn; try reflexivity. now rewrite <- app_assoc.
Qed.

Lemma mkApps_tApp f args : isApp f = false -> is_nil args = false -> mkApps f args = tApp f args.
Proof. destruct args; [discriminate|]. now destruct f. Qed.

(** ** Lists, through the nested induction hypotheses *)

Lemma forallb_map_IH {A B} (f : A -> B) (P : A -> bool) (Q : B -> bool) (R : A -> Prop) l :
  Forall R l -> (forall x, R x -> P x = true -> Q (f x) = true) ->
  forallb P l = true -> forallb Q (map f l) = true.
Proof.
  induction 1 as [|x l hx _ ih]; [reflexivity|]. cbn. intros h hp.
  apply andb_prop in hp as [h1 h2]. rewrite (h x hx h1). now apply ih.
Qed.

Lemma forallb_map_IH' {A B} (f : A -> B) (Q : B -> bool) (R : A -> Prop) l :
  Forall R l -> (forall x, R x -> Q (f x) = true) -> forallb Q (map f l) = true.
Proof.
  intros hl h. apply (forallb_map_IH f (fun _ => true) Q R l hl); [now auto|].
  clear. induction l; cbn; auto.
Qed.

Lemma map_id_IH {A} (f : A -> A) (P : A -> bool) (R : A -> Prop) l :
  Forall R l -> (forall x, R x -> P x = true -> f x = x) ->
  forallb P l = true -> map f l = l.
Proof.
  induction 1 as [|x l hx _ ih]; [reflexivity|]. cbn. intros h hp.
  apply andb_prop in hp as [h1 h2]. rewrite (h x hx h1). f_equal. now apply ih.
Qed.

Lemma map_id_IH2 {A} (f : A -> A) (P Q : A -> bool) (R : A -> Prop) l :
  Forall R l -> (forall x, R x -> P x = true -> Q x = true -> f x = x) ->
  forallb P l = true -> forallb Q l = true -> map f l = l.
Proof.
  induction 1 as [|x l hx _ ih]; [reflexivity|]. cbn. intros h hp hq.
  apply andb_prop in hp as [h1 h2]. apply andb_prop in hq as [h3 h4].
  rewrite (h x hx h1 h3). f_equal. now apply ih.
Qed.

Lemma map_map_IH {A} (f g : A -> A) (R : A -> Prop) l :
  Forall R l -> (forall x, R x -> g (f x) = f x) -> map g (map f l) = map f l.
Proof.
  induction 1 as [|x l hx _ ih]; [reflexivity|]. cbn. intros h. rewrite (h x hx). f_equal. now apply ih.
Qed.

(** ** The three normalisations *)

Fixpoint erase_pinvert (t : term) : term :=
  match t with
  | tEvar n l => tEvar n (map erase_pinvert l)
  | tCast a k b => tCast (erase_pinvert a) k (erase_pinvert b)
  | tProd na a b => tProd na (erase_pinvert a) (erase_pinvert b)
  | tLambda na a b => tLambda na (erase_pinvert a) (erase_pinvert b)
  | tLetIn na a b c => tLetIn na (erase_pinvert a) (erase_pinvert b) (erase_pinvert c)
  | tApp f args => tApp (erase_pinvert f) (map erase_pinvert args)
  | tCase ci p c brs =>
    tCase ci {| puinst := p.(puinst); pparams := map erase_pinvert p.(pparams);
                pcontext := p.(pcontext); preturn := erase_pinvert p.(preturn); pinvert := None |}
      (erase_pinvert c)
      (map (fun b => {| bcontext := b.(bcontext); bbody := erase_pinvert b.(bbody) |}) brs)
  | tProj p c => tProj p (erase_pinvert c)
  | tFix mfix k => tFix (map (map_def erase_pinvert erase_pinvert) mfix) k
  | tCoFix mfix k => tCoFix (map (map_def erase_pinvert erase_pinvert) mfix) k
  | tArray u l d ty => tArray u (map erase_pinvert l) (erase_pinvert d) (erase_pinvert ty)
  | tRel _ | tVar _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _
  | tInt _ | tFloat _ | tString _ | tNat _ _ => t
  | tStr n p x => tStr n p (erase_pinvert x)
  end.

Fixpoint strip_casts (t : term) : term :=
  match t with
  | tEvar n l => tEvar n (map strip_casts l)
  | tCast a _ _ => strip_casts a
  | tProd na a b => tProd na (strip_casts a) (strip_casts b)
  | tLambda na a b => tLambda na (strip_casts a) (strip_casts b)
  | tLetIn na a b c => tLetIn na (strip_casts a) (strip_casts b) (strip_casts c)
  | tApp f args => mkApps (strip_casts f) (map strip_casts args)
  | tCase ci p c brs =>
    tCase ci {| puinst := p.(puinst); pparams := map strip_casts p.(pparams);
                pcontext := p.(pcontext); preturn := strip_casts p.(preturn);
                pinvert := option_map (map strip_casts) p.(pinvert) |}
      (strip_casts c)
      (map (fun b => {| bcontext := b.(bcontext); bbody := strip_casts b.(bbody) |}) brs)
  | tProj p c => tProj p (strip_casts c)
  | tFix mfix k => tFix (map (map_def strip_casts strip_casts) mfix) k
  | tCoFix mfix k => tCoFix (map (map_def strip_casts strip_casts) mfix) k
  | tArray u l d ty => tArray u (map strip_casts l) (strip_casts d) (strip_casts ty)
  | tRel _ | tVar _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _
  | tInt _ | tFloat _ | tString _ | tNat _ _ => t
  | tStr n p x => tStr n p (strip_casts x)
  end.

(** *** Eta-contraction of heads

    Template contexts list the innermost declaration first; [peel_binders]
    returns the chain of binders of a term as such a context, with the
    body under it. *)
Fixpoint peel_binders (t : term) : context * term :=
  match t with
  | tLambda na A b => let '(Δ, body) := peel_binders b in (Δ ++ [vass na A], body)
  | tLetIn na v A b => let '(Δ, body) := peel_binders b in (Δ ++ [vdef na v A], body)
  | _ => ([], t)
  end.

(** The variables of the assumptions of [Δ], outermost first: Template's
    analogue of [Environment.reln] ([to_extended_list] of PCUIC). *)
Fixpoint ext_list_rec (acc : list term) (p : nat) (Δ : context) : list term :=
  match Δ with
  | [] => acc
  | d :: Δ =>
    match d.(decl_body) with
    | Some _ => ext_list_rec acc (S p) Δ
    | None => ext_list_rec (tRel p :: acc) (S p) Δ
    end
  end.

Definition ext_list (Δ : context) : list term := ext_list_rec [] 0 Δ.

Definition is_head (t : term) : bool :=
  match t with tInd _ _ | tConstruct _ _ _ => true | _ => false end.

Fixpoint rels_eqb (l l' : list term) : bool :=
  match l, l' with
  | [], [] => true
  | tRel i :: l, tRel j :: l' => Nat.eqb i j && rels_eqb l l'
  | _, _ => false
  end.

(** [λΔ. h ext(Δ)] is [h], for [Δ] nonempty and [h] an inductive type or
    constructor. *)
Definition eta_head (t : term) : option term :=
  let '(Δ, body) := peel_binders t in
  match Δ with
  | [] => None
  | _ :: _ =>
    match body with
    | tApp h args => if is_head h && rels_eqb args (ext_list Δ) then Some h else None
    | h => if is_head h && is_nil (ext_list Δ) then Some h else None
    end
  end.

Definition contract_node (t : term) : term :=
  match eta_head t with Some h => h | None => t end.

Fixpoint contract_heads (t : term) : term :=
  match t with
  | tEvar n l => tEvar n (map contract_heads l)
  | tCast a k b => tCast (contract_heads a) k (contract_heads b)
  | tProd na a b => tProd na (contract_heads a) (contract_heads b)
  | tLambda na a b => contract_node (tLambda na (contract_heads a) (contract_heads b))
  | tLetIn na a b c => contract_node (tLetIn na (contract_heads a) (contract_heads b) (contract_heads c))
  | tApp f args => mkApps (contract_heads f) (map contract_heads args)
  | tCase ci p c brs =>
    tCase ci {| puinst := p.(puinst); pparams := map contract_heads p.(pparams);
                pcontext := p.(pcontext); preturn := contract_heads p.(preturn);
                pinvert := option_map (map contract_heads) p.(pinvert) |}
      (contract_heads c)
      (map (fun b => {| bcontext := b.(bcontext); bbody := contract_heads b.(bbody) |}) brs)
  | tProj p c => tProj p (contract_heads c)
  | tFix mfix k => tFix (map (map_def contract_heads contract_heads) mfix) k
  | tCoFix mfix k => tCoFix (map (map_def contract_heads contract_heads) mfix) k
  | tArray u l d ty => tArray u (map contract_heads l) (contract_heads d) (contract_heads ty)
  | tRel _ | tVar _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _
  | tInt _ | tFloat _ | tString _ | tNat _ _ => t
  | tStr n p x => tStr n p (contract_heads x)
  end.

(** Strip before contracting: removing a cast can expose an eta shape;
    contraction creates no casts. *)
Definition norm_term (t : term) : term := contract_heads (strip_casts (erase_pinvert t)).

(** ** Properties of terms *)

(** [term_forall p t]: [p] holds at every node of [t]. *)
Fixpoint term_forall (p : term -> bool) (t : term) : bool :=
  p t &&
  match t with
  | tEvar _ l => forallb (term_forall p) l
  | tCast a _ b | tProd _ a b | tLambda _ a b => term_forall p a && term_forall p b
  | tLetIn _ a b c => term_forall p a && term_forall p b && term_forall p c
  | tApp f args => term_forall p f && forallb (term_forall p) args
  | tCase _ pr c brs =>
    forallb (term_forall p) pr.(pparams) && term_forall p pr.(preturn) &&
    match pr.(pinvert) with None => true | Some l => forallb (term_forall p) l end &&
    term_forall p c && forallb (fun b => term_forall p b.(bbody)) brs
  | tProj _ c => term_forall p c
  | tFix mfix _ | tCoFix mfix _ =>
    forallb (fun d => term_forall p d.(dtype) && term_forall p d.(dbody)) mfix
  | tArray _ l d ty => forallb (term_forall p) l && term_forall p d && term_forall p ty
  | tRel _ | tVar _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _
  | tInt _ | tFloat _ | tString _ | tNat _ _ => true
  | tStr _ _ x => term_forall p x
  end.

Definition cast_free : term -> bool :=
  term_forall (fun t => match t with tCast _ _ _ => false | _ => true end).

Definition pinvert_free : term -> bool :=
  term_forall (fun t =>
    match t with
    | tCase _ p _ _ => match p.(pinvert) with None => true | Some _ => false end
    | _ => true
    end).

Lemma term_forall_mkApps p f l : (forall g gs, p (tApp g gs) = true) ->
  term_forall p (mkApps f l) = term_forall p f && forallb (term_forall p) l.
Proof.
  intros hp. destruct l as [|a l]; [cbn; now rewrite andb_true_r|].
  destruct f; cbn [mkApps]; cbn [term_forall]; rewrite ?hp, ?forallb_app; cbn [forallb];
    rewrite ?andb_true_l; try reflexivity.
  now rewrite !andb_assoc.
Qed.

Lemma is_nil_map {A B} (f : A -> B) l : is_nil (map f l) = is_nil l.
Proof. now destruct l. Qed.

Lemma is_head_exportable h : is_head h = true -> exportable h = true.
Proof. now destruct h. Qed.

(** ** Proofs by nested induction *)

Ltac split_hyps :=
  repeat match goal with
  | h : _ && _ = true |- _ => apply andb_prop in h as [? ?]
  | h : _ /\ _ |- _ => destruct h
  end.

Ltac split_goal := repeat (apply andb_true_intro; split).

Ltac destruct_pinvert :=
  repeat match goal with
  | |- context [pinvert ?p] => destruct (pinvert p); cbn [option_map option_Forall] in *
  end.

(** A list goal from the induction hypothesis on its elements. *)
Ltac list_ih :=
  match goal with
  | |- forallb _ (map _ _) = true =>
    first [eapply forallb_map_IH; [eassumption| |eassumption];
           let hx := fresh in let hp := fresh in intros ? hx hp; cbn in hx, hp |- *
          |eapply forallb_map_IH'; [eassumption|];
           let hx := fresh in intros ? hx; cbn in hx |- *];
    split_hyps; split_goal; auto
  | |- map _ ?l = ?l =>
    eapply map_id_IH; [eassumption| |eassumption];
    let x := fresh in let hx := fresh in let hp := fresh in intros x hx hp; cbn in hx, hp |- *;
    first [now auto | destruct x; cbn in *; split_hyps; unfold map_def; cbn; f_equal; auto]
  | |- map _ (map _ ?l) = map _ ?l =>
    eapply map_map_IH; [eassumption|];
    let x := fresh in let hx := fresh in intros x hx; cbn in hx |- *;
    first [now auto | destruct x; cbn in *; split_hyps; unfold map_def; cbn; f_equal; auto]
  end.

(** *** [erase_pinvert] *)

Lemma isApp_erase_pinvert t : isApp (erase_pinvert t) = isApp t.
Proof. now destruct t. Qed.

Lemma erase_pinvert_exportable t : exportable t = true -> exportable (erase_pinvert t) = true.
Proof.
  induction t using term_export_ind; cbn [erase_pinvert exportable]; intros hex; try discriminate;
    split_hyps; rewrite ?isApp_erase_pinvert, ?is_nil_map; cbn; split_goal; auto; list_ih.
Qed.

Lemma erase_pinvert_free t : pinvert_free (erase_pinvert t) = true.
Proof.
  unfold pinvert_free.
  induction t using term_export_ind; cbn [erase_pinvert term_forall]; cbn; split_goal; auto; list_ih.
Qed.

Lemma erase_pinvert_id t : pinvert_free t = true -> erase_pinvert t = t.
Proof.
  unfold pinvert_free.
  induction t using term_export_ind; cbn [erase_pinvert term_forall]; intros h; cbn in h; split_hyps;
    try reflexivity.
  all: try match goal with |- tCase _ _ _ _ = tCase _ ?p _ _ =>
    destruct p as [u ps ctx ret []]; cbn in *; [discriminate|] end.
  all: f_equal; auto; try list_ih.
  all: try (f_equal; auto; list_ih).
Qed.

(** *** [strip_casts] *)

Lemma strip_casts_exportable t : exportable t = true -> exportable (strip_casts t) = true.
Proof.
  induction t using term_export_ind; cbn [strip_casts exportable]; intros hex; try discriminate;
    split_hyps; auto.
  all: try (rewrite exportable_mkApps by (apply exportable_app_shaped; auto)).
  all: cbn; destruct_pinvert; split_goal; auto; list_ih.
Qed.

Lemma strip_casts_cast_free t : cast_free (strip_casts t) = true.
Proof.
  unfold cast_free.
  induction t using term_export_ind; cbn [strip_casts]; auto.
  all: try (rewrite term_forall_mkApps by reflexivity).
  all: cbn; destruct_pinvert; split_goal; auto; list_ih.
Qed.

Lemma strip_casts_pinvert_free t : pinvert_free t = true -> pinvert_free (strip_casts t) = true.
Proof.
  unfold pinvert_free.
  induction t using term_export_ind; cbn [strip_casts term_forall]; intros h; split_hyps; auto.
  all: try (rewrite term_forall_mkApps by reflexivity).
  all: cbn; destruct_pinvert; split_goal; auto; try discriminate; list_ih.
Qed.

Lemma strip_casts_id t : exportable t = true -> cast_free t = true -> strip_casts t = t.
Proof.
  unfold cast_free.
  induction t using term_export_ind; intros hex h; cbn in hex, h; try discriminate; split_hyps;
    cbn [strip_casts]; try reflexivity; try (f_equal; now auto).
  - rewrite IHt by auto. erewrite (map_id_IH2 _ exportable); [| eassumption | | eassumption | eassumption].
    + apply mkApps_tApp; now apply negb_true_iff.
    + intros ? hx ? ?; cbn in hx; auto.
  - destruct p as [u ps ctx ret inv]; cbn in *. f_equal; auto; [f_equal; auto|].
    + eapply (map_id_IH2 _ exportable); [eassumption| |eassumption|eassumption].
      intros ? hx ? ?; cbn in hx; auto.
    + destruct inv; cbn in *; f_equal.
      eapply (map_id_IH2 _ exportable); [eassumption| |eassumption|eassumption].
      intros ? hx ? ?; cbn in hx; auto.
    + eapply (map_id_IH2 _ (fun b => exportable (bbody b))); [eassumption| |eassumption|eassumption].
      intros [] hx ? ?; cbn in *. f_equal. auto.
  - f_equal. eapply (map_id_IH2 _ (fun d => exportable (dtype d) && exportable (dbody d)));
      [eassumption| |eassumption|eassumption].
    intros [] [] ? ?; cbn in *; split_hyps. unfold map_def; cbn. f_equal; auto.
  - f_equal. eapply (map_id_IH2 _ (fun d => exportable (dtype d) && exportable (dbody d)));
      [eassumption| |eassumption|eassumption].
    intros [] [] ? ?; cbn in *; split_hyps. unfold map_def; cbn. f_equal; auto.
Qed.

(** *** [contract_heads] *)

Lemma eta_head_is_head t h : eta_head t = Some h -> is_head h = true.
Proof.
  unfold eta_head. destruct (peel_binders t) as [Δ body]. destruct Δ; [discriminate|].
  destruct body; destruct (is_head _ && _) eqn:e; try discriminate; intros [= <-];
    now apply andb_prop in e as [e _].
Qed.

Lemma contract_node_cases t : contract_node t = t \/ is_head (contract_node t) = true.
Proof.
  unfold contract_node. destruct (eta_head t) eqn:e; [|now left].
  right. exact (eta_head_is_head _ _ e).
Qed.

Lemma is_head_contract_heads h : is_head h = true -> contract_heads h = h.
Proof. now destruct h. Qed.

Lemma is_head_cast_free h : is_head h = true -> cast_free h = true.
Proof. now destruct h. Qed.

Lemma is_head_pinvert_free h : is_head h = true -> pinvert_free h = true.
Proof. now destruct h. Qed.

Lemma contract_heads_mkApps f l :
  contract_heads (mkApps f l) = mkApps (contract_heads f) (map contract_heads l).
Proof.
  destruct l as [|a l]; [reflexivity|]. destruct f; try reflexivity.
  cbn [mkApps contract_heads]. now rewrite map_app, mkApps_app.
Qed.

(** A binder node is either contracted to a head or kept. *)
Ltac contract_node_case P :=
  match goal with
  | |- context [contract_node ?X] =>
    let e := fresh in
    destruct (contract_node_cases X) as [e|e]; [rewrite e|now apply P]
  end.

Lemma contract_heads_exportable t : exportable t = true -> exportable (contract_heads t) = true.
Proof.
  induction t using term_export_ind; cbn [contract_heads exportable]; intros hex; try discriminate;
    split_hyps; auto.
  all: try (rewrite exportable_mkApps by (apply exportable_app_shaped; auto)).
  all: try contract_node_case is_head_exportable.
  all: cbn; destruct_pinvert; split_goal; auto; list_ih.
Qed.

Lemma contract_heads_cast_free t : cast_free t = true -> cast_free (contract_heads t) = true.
Proof.
  unfold cast_free.
  induction t using term_export_ind; cbn [contract_heads]; intros h; cbn in h; split_hyps; auto.
  all: try (rewrite term_forall_mkApps by reflexivity).
  all: try contract_node_case is_head_cast_free.
  all: cbn; destruct_pinvert; split_goal; auto; list_ih.
Qed.

Lemma contract_heads_pinvert_free t : pinvert_free t = true -> pinvert_free (contract_heads t) = true.
Proof.
  unfold pinvert_free.
  induction t using term_export_ind; cbn [contract_heads]; intros h; cbn in h; split_hyps; auto.
  all: try (rewrite term_forall_mkApps by reflexivity).
  all: try contract_node_case is_head_pinvert_free.
  all: cbn; destruct_pinvert; split_goal; auto; try discriminate; list_ih.
Qed.

Lemma contract_heads_idem t : contract_heads (contract_heads t) = contract_heads t.
Proof.
  induction t using term_export_ind; cbn [contract_heads]; try reflexivity.
  all: try (rewrite contract_heads_mkApps; f_equal; [assumption|list_ih]).
  all: try match goal with
    | |- contract_heads (contract_node ?X) = _ =>
      let e := fresh in
      destruct (contract_node_cases X) as [e|e]; [|now apply is_head_contract_heads];
      rewrite e; cbn [contract_heads];
      repeat match goal with h : contract_heads (contract_heads ?a) = contract_heads ?a |- _ => rewrite h end;
      exact e
    end.
  all: cbn; destruct_pinvert; f_equal; auto; try list_ih.
  all: f_equal; auto; try list_ih; f_equal; list_ih.
Qed.

(** *** [norm_term] *)

Theorem norm_term_exportable t : exportable t = true -> exportable (norm_term t) = true.
Proof.
  intros h. apply contract_heads_exportable, strip_casts_exportable, erase_pinvert_exportable, h.
Qed.

Lemma norm_term_cast_free t : cast_free (norm_term t) = true.
Proof. apply contract_heads_cast_free, strip_casts_cast_free. Qed.

Lemma norm_term_pinvert_free t : pinvert_free (norm_term t) = true.
Proof. apply contract_heads_pinvert_free, strip_casts_pinvert_free, erase_pinvert_free. Qed.

Theorem norm_term_idem t : exportable t = true -> norm_term (norm_term t) = norm_term t.
Proof.
  intros h. unfold norm_term at 1.
  rewrite (erase_pinvert_id _ (norm_term_pinvert_free t)).
  rewrite (strip_casts_id _ (norm_term_exportable t h) (norm_term_cast_free t)).
  apply contract_heads_idem.
Qed.

(** ** Environments

    [map_env_terms g] applies [g] to every term of every declaration;
    universes, names, metadata and the order of the declarations are
    kept. *)

Definition map_cbody_terms (g : term -> term) (c : constructor_body) : constructor_body :=
  {| cstr_name := c.(cstr_name); cstr_args := map_context g c.(cstr_args);
     cstr_indices := map g c.(cstr_indices); cstr_type := g c.(cstr_type);
     cstr_arity := c.(cstr_arity) |}.

Definition map_pbody_terms (g : term -> term) (p : projection_body) : projection_body :=
  {| proj_name := p.(proj_name); proj_relevance := p.(proj_relevance); proj_type := g p.(proj_type) |}.

Definition map_ibody_terms (g : term -> term) (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := map_context g b.(ind_indices);
     ind_sort := b.(ind_sort); ind_type := g b.(ind_type); ind_kelim := b.(ind_kelim);
     ind_ctors := map (map_cbody_terms g) b.(ind_ctors);
     ind_projs := map (map_pbody_terms g) b.(ind_projs); ind_relevance := b.(ind_relevance) |}.

Definition map_mib_terms (g : term -> term) (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := m.(ind_finite); ind_npars := m.(ind_npars); ind_npars_rec := m.(ind_npars_rec);
     ind_params := map_context g m.(ind_params);
     ind_bodies := map (map_ibody_terms g) m.(ind_bodies);
     ind_universes := m.(ind_universes); ind_variance := m.(ind_variance) |}.

Definition map_cst_terms (g : term -> term) (c : constant_body) : constant_body :=
  {| cst_type := g c.(cst_type); cst_body := option_map g c.(cst_body);
     cst_universes := c.(cst_universes); cst_relevance := c.(cst_relevance); cst_quot := c.(cst_quot) ; cst_height := c.(cst_height); cst_abbrev := c.(cst_abbrev); cst_opaque := c.(cst_opaque)  |}.

Definition map_decl_terms (g : term -> term) (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl c => ConstantDecl (map_cst_terms g c)
  | InductiveDecl m => InductiveDecl (map_mib_terms g m)
  end.

Definition map_env_terms (g : term -> term) (Σ : global_env) : global_env :=
  {| universes := Σ.(universes);
     declarations := map (fun kd => (fst kd, map_decl_terms g (snd kd))) Σ.(declarations);
     retroknowledge := Σ.(retroknowledge) |}.

Definition norm_env : global_env -> global_env := map_env_terms norm_term.

Definition norm_template (Σ : global_env) : global_env := canon_env (norm_env Σ).

Section MapEnv.
  Context (g : term -> term).

  Lemma forallb_map_impl {A B} (f : A -> B) (P : A -> bool) (Q : B -> bool) l :
    (forall x, P x = true -> Q (f x) = true) -> forallb P l = true -> forallb Q (map f l) = true.
  Proof.
    intros h. induction l as [|x l ih]; cbn; [reflexivity|].
    intros hp. apply andb_prop in hp as [h1 h2]. now rewrite (h x h1), ih.
  Qed.

  Lemma map_map_forallb {A} (f : A -> A) (P : A -> bool) l :
    (forall x, P x = true -> f (f x) = f x) -> forallb P l = true -> map f (map f l) = map f l.
  Proof.
    intros h. induction l as [|x l ih]; cbn; [reflexivity|].
    intros hp. apply andb_prop in hp as [h1 h2]. now rewrite (h x h1), ih.
  Qed.

  Section Exportable.
    Context (hg : forall t, exportable t = true -> exportable (g t) = true).

    Lemma map_oterm_exportable o : exportable_oterm o = true -> exportable_oterm (option_map g o) = true.
    Proof. destruct o; cbn; auto. Qed.

    Lemma map_ctx_exportable Γ : exportable_ctx Γ = true -> exportable_ctx (map_context g Γ) = true.
    Proof.
      apply forallb_map_impl. intros [na b ty]; unfold exportable_cdecl; cbn.
      intros h; split_hyps; split_goal; auto using map_oterm_exportable.
    Qed.

    Lemma map_decl_terms_exportable d : exportable_decl d = true -> exportable_decl (map_decl_terms g d) = true.
    Proof.
      destruct d as [c|m]; cbn; intros h; split_hyps; split_goal; auto using map_oterm_exportable, map_ctx_exportable.
      eapply forallb_map_impl; [|eassumption]. intros b hb.
      unfold exportable_ibody in *; cbn. split_hyps; split_goal; auto using map_ctx_exportable.
      - eapply forallb_map_impl; [|eassumption]. intros c hc. unfold exportable_cbody in *; cbn.
        split_hyps; split_goal; auto using map_ctx_exportable.
        eapply forallb_map_impl; [|eassumption]. auto.
      - eapply forallb_map_impl; [|eassumption]. intros p hp. unfold exportable_pbody in *; cbn. auto.
    Qed.

    Lemma map_env_terms_exportable Σ : exportable_env Σ = true -> exportable_env (map_env_terms g Σ) = true.
    Proof.
      unfold exportable_env, map_env_terms; cbn [declarations].
      apply forallb_map_impl. intros [kn d]. apply map_decl_terms_exportable.
    Qed.
  End Exportable.

  Section Idem.
    Context (hg : forall t, exportable t = true -> g (g t) = g t).

    Lemma map_ctx_idem Γ : exportable_ctx Γ = true ->
      map (map_decl g) (map (map_decl g) Γ) = map (map_decl g) Γ.
    Proof.
      intros h. apply (map_map_forallb _ exportable_cdecl); [|exact h].
      intros [na [b|] ty]; unfold exportable_cdecl, map_decl; cbn; intros hd; split_hyps;
        f_equal; auto. f_equal. auto.
    Qed.

    Lemma map_cbody_idem c : exportable_cbody c = true ->
      map_cbody_terms g (map_cbody_terms g c) = map_cbody_terms g c.
    Proof.
      destruct c as [cn args idx cty ar]; unfold exportable_cbody, map_cbody_terms; cbn.
      intros h; split_hyps. f_equal; auto using map_ctx_idem.
      apply (map_map_forallb _ exportable); [|assumption]. auto.
    Qed.

    Lemma map_pbody_idem p : exportable_pbody p = true ->
      map_pbody_terms g (map_pbody_terms g p) = map_pbody_terms g p.
    Proof. destruct p; unfold exportable_pbody, map_pbody_terms; cbn. intros h. f_equal. auto. Qed.

    Lemma map_ibody_idem b : exportable_ibody b = true ->
      map_ibody_terms g (map_ibody_terms g b) = map_ibody_terms g b.
    Proof.
      destruct b as [na ind s ity kelim ctors projs rel]; unfold exportable_ibody, map_ibody_terms; cbn.
      intros h; split_hyps. f_equal; auto using map_ctx_idem.
      - apply (map_map_forallb _ exportable_cbody); [|assumption]. exact map_cbody_idem.
      - apply (map_map_forallb _ exportable_pbody); [|assumption]. exact map_pbody_idem.
    Qed.

    Lemma map_decl_terms_idem d : exportable_decl d = true ->
      map_decl_terms g (map_decl_terms g d) = map_decl_terms g d.
    Proof.
      destruct d as [[ty b u r]|[fin np nr ps bs u var]]; cbn; intros h; split_hyps.
      - unfold map_cst_terms; cbn. f_equal. f_equal; [now auto|].
        destruct b; cbn in *; [f_equal; now auto|reflexivity].
      - unfold map_mib_terms; cbn. f_equal. f_equal; [now apply map_ctx_idem|].
        apply (map_map_forallb _ exportable_ibody); [|assumption]. exact map_ibody_idem.
    Qed.

    Lemma map_env_terms_idem Σ : exportable_env Σ = true ->
      map_env_terms g (map_env_terms g Σ) = map_env_terms g Σ.
    Proof.
      unfold exportable_env, map_env_terms; cbn. intros h. f_equal.
      induction (declarations Σ) as [|[kn d] ds ih]; cbn in *; [reflexivity|].
      split_hyps. rewrite map_decl_terms_idem by assumption. f_equal. now apply ih.
    Qed.
  End Idem.

  (** [canon_env] touches no term. *)
  Lemma map_env_terms_canon Σ : map_env_terms g (canon_env Σ) = canon_env (map_env_terms g Σ).
  Proof.
    unfold map_env_terms, canon_env; cbn. f_equal. rewrite !map_map. apply map_ext.
    intros [kn [c|m]]; reflexivity.
  Qed.
End MapEnv.

Theorem norm_env_exportable Σ : exportable_env Σ = true -> exportable_env (norm_env Σ) = true.
Proof. apply map_env_terms_exportable, norm_term_exportable. Qed.

Lemma norm_env_canon_comm Σ : norm_env (canon_env Σ) = canon_env (norm_env Σ).
Proof. apply map_env_terms_canon. Qed.

Theorem norm_template_exportable Σ : exportable_env Σ = true -> exportable_env (norm_template Σ) = true.
Proof. intros h. unfold norm_template. rewrite exportable_env_canon. now apply norm_env_exportable. Qed.

Theorem norm_template_idem Σ : exportable_env Σ = true -> norm_template (norm_template Σ) = norm_template Σ.
Proof.
  intros h. unfold norm_template. rewrite norm_env_canon_comm, canon_env_idem.
  f_equal. apply map_env_terms_idem; [apply norm_term_idem|exact h].
Qed.

Theorem canon_norm_template Σ : canon_env (norm_template Σ) = norm_template Σ.
Proof. apply canon_env_idem. Qed.

(** The normal form does not see the parser's canonical form. *)
Theorem norm_template_canon Σ : norm_template (canon_env Σ) = norm_template Σ.
Proof. unfold norm_template. now rewrite norm_env_canon_comm, canon_env_idem. Qed.

(** ** The shape the checker produces

    [it_mkLambda_or_LetIn_T Δ t] binds [Δ] (innermost first) over [t] in
    Template syntax: the translation of PCUIC's [it_mkLambda_or_LetIn].
    The checker's eta-expansion of a head [h] over a nonempty telescope
    [Δ] is [it_mkLambda_or_LetIn_T Δ (mkApps h (ext_list Δ))], and
    [eta_head] gives back [h]. *)

Definition it_mkLambda_or_LetIn_T (Δ : context) (t : term) : term :=
  fold_left (fun acc d =>
    match d.(decl_body) with
    | None => tLambda d.(decl_name) d.(decl_type) acc
    | Some b => tLetIn d.(decl_name) b d.(decl_type) acc
    end) Δ t.

Lemma peel_it_mkLambda_or_LetIn_T Δ t :
  peel_binders (it_mkLambda_or_LetIn_T Δ t) = (fst (peel_binders t) ++ Δ, snd (peel_binders t)).
Proof.
  induction Δ as [|[na [b|] ty] Δ ih] in t |- *; cbn.
  - destruct (peel_binders t); cbn. now rewrite app_nil_r.
  - rewrite ih. cbn. destruct (peel_binders t) as [Γ body]; cbn. now rewrite <- app_assoc.
  - rewrite ih. cbn. destruct (peel_binders t) as [Γ body]; cbn. now rewrite <- app_assoc.
Qed.

Lemma ext_list_rec_rels acc p Δ :
  Forall (fun t => exists n, t = tRel n) acc -> Forall (fun t => exists n, t = tRel n) (ext_list_rec acc p Δ).
Proof.
  induction Δ as [|[na [b|] ty] Δ ih] in acc, p |- *; cbn; intros h; auto.
  apply ih. constructor; eauto.
Qed.

Lemma rels_eqb_refl l : Forall (fun t => exists n, t = tRel n) l -> rels_eqb l l = true.
Proof.
  induction 1 as [|x l [n ->] _ ih]; cbn; [reflexivity|]. now rewrite PeanoNat.Nat.eqb_refl.
Qed.

Lemma eta_head_shape Δ h : is_head h = true -> Δ <> [] ->
  eta_head (it_mkLambda_or_LetIn_T Δ (mkApps h (ext_list Δ))) = Some h.
Proof.
  intros hh hΔ. unfold eta_head. rewrite peel_it_mkLambda_or_LetIn_T.
  assert (hrels : rels_eqb (ext_list Δ) (ext_list Δ) = true)
    by (apply rels_eqb_refl, ext_list_rec_rels; constructor).
  replace (peel_binders (mkApps h (ext_list Δ))) with ([] : context, mkApps h (ext_list Δ))
    by (destruct h; try discriminate; now destruct (ext_list Δ)).
  cbn [fst snd app]. destruct Δ as [|d Δ]; [contradiction|].
  revert hrels. generalize (ext_list (d :: Δ)). intros l hrels.
  destruct h; try discriminate; destruct l; cbn in *; now rewrite ?hrels.
Qed.
