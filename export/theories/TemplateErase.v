(* Distributed under the terms of the MIT license. *)
(** * What the Template normal form identifies

    [TemplateContract.norm_template] is the normal form under which a
    [rocq4all] input is compared with the checked environment.  This file
    characterises its kernel, so that the comparison can be read without
    reading [norm_template]: two exportable terms have the same normal
    form exactly when they have a common erasure, where an erasure is
    built from three rules, closed under reflexivity, transitivity and
    congruence ([erases]):

    - [er_cast]: a cast [t : A] is [t] (the type [A] is dropped);
    - [er_flat]: an application of an application is the flat
      application (a cast removed from the head of an application exposes
      one);
    - [er_eta]: [λΔ. h ext(Δ)], the eta-expansion of an inductive type or
      constructor [h] over a nonempty telescope [Δ]
      ([TemplateContract.it_mkLambda_or_LetIn_T], [ext_list]), is [h]: the
      binder names and types of [Δ], and the values and types of its
      [let]s, are dropped;

    and the congruence rule of [tCase] ([er_case]) does not compare the
    [pinvert] annotation.  Nothing else is identified: [norm_term_erased],
    [norm_term t = norm_term t' <-> erased t t'] for exportable [t], [t'],
    with [erased t t' := exists u, erases t u /\ erases t' u].

    At the level of environments, [env_erased]: the universe sets equal
    as sets, the declarations pairwise of the same name and equal field
    by field except that terms are [erased] and universe declarations
    are [univdecl_equiv] (constraint sets as sets).  [norm_template_erased]:
    [norm_template Σ = norm_template Σ' <-> env_erased Σ Σ'] for exportable
    [Σ], [Σ'].

    The proof: [erases_norm], every erasure step keeps [norm_term] (the
    normal form is compositional, [norm_app] and the other equations, and
    the eta shape contracts to its head, [contract_heads_eta]); and
    [erases_norm_term], a term erases to its normal form (each of
    [erase_pinvert], [strip_casts] and [contract_heads] is a sequence of
    erasure steps; [eta_head_inv], what [eta_head] recognises is the shape
    of [er_eta]). *)
From Stdlib Require Import List Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonEnv TemplateContract.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The erasure relation *)

Inductive erases : term -> term -> Prop :=
| er_refl t : erases t t
| er_trans t u v : erases t u -> erases u v -> erases t v
(** The three erasures. *)
| er_cast a k b : erases (tCast a k b) a
| er_flat f l l' : erases (tApp (tApp f l) l') (tApp f (l ++ l'))
| er_eta Δ h : Δ <> [] -> is_head h = true ->
    erases (it_mkLambda_or_LetIn_T Δ (mkApps h (ext_list Δ))) h
(** Congruence; [er_case] does not compare [pinvert]. *)
| er_evar n l l' : erases_list l l' -> erases (tEvar n l) (tEvar n l')
| er_cast_c a k b a' b' : erases a a' -> erases b b' -> erases (tCast a k b) (tCast a' k b')
| er_prod na a b a' b' : erases a a' -> erases b b' -> erases (tProd na a b) (tProd na a' b')
| er_lambda na a b a' b' : erases a a' -> erases b b' -> erases (tLambda na a b) (tLambda na a' b')
| er_letin na a b c a' b' c' : erases a a' -> erases b b' -> erases c c' ->
    erases (tLetIn na a b c) (tLetIn na a' b' c')
| er_app f l f' l' : erases f f' -> erases_list l l' -> erases (tApp f l) (tApp f' l')
| er_case ci u ps ctx r inv ps' r' inv' c brs c' brs' :
    erases_list ps ps' -> erases r r' -> erases c c' -> erases_brs brs brs' ->
    erases (tCase ci {| puinst := u; pparams := ps; pcontext := ctx; preturn := r; pinvert := inv |} c brs)
           (tCase ci {| puinst := u; pparams := ps'; pcontext := ctx; preturn := r'; pinvert := inv' |} c' brs')
| er_proj p c c' : erases c c' -> erases (tProj p c) (tProj p c')
| er_fix mfix mfix' k : erases_defs mfix mfix' -> erases (tFix mfix k) (tFix mfix' k)
| er_cofix mfix mfix' k : erases_defs mfix mfix' -> erases (tCoFix mfix k) (tCoFix mfix' k)
| er_str n p x x' : erases x x' -> erases (tStr n p x) (tStr n p x')
| er_array u l d ty l' d' ty' : erases_list l l' -> erases d d' -> erases ty ty' ->
    erases (tArray u l d ty) (tArray u l' d' ty')
with erases_list : list term -> list term -> Prop :=
| erl_nil : erases_list [] []
| erl_cons t t' l l' : erases t t' -> erases_list l l' -> erases_list (t :: l) (t' :: l')
with erases_brs : list (branch term) -> list (branch term) -> Prop :=
| erb_nil : erases_brs [] []
| erb_cons ctx b b' brs brs' : erases b b' -> erases_brs brs brs' ->
    erases_brs ({| bcontext := ctx; bbody := b |} :: brs) ({| bcontext := ctx; bbody := b' |} :: brs')
with erases_defs : mfixpoint term -> mfixpoint term -> Prop :=
| erd_nil : erases_defs [] []
| erd_cons na ty b r ty' b' ds ds' : erases ty ty' -> erases b b' -> erases_defs ds ds' ->
    erases_defs ({| dname := na; dtype := ty; dbody := b; rarg := r |} :: ds)
                ({| dname := na; dtype := ty'; dbody := b'; rarg := r |} :: ds').

Scheme erases_mut := Minimality for erases Sort Prop
  with erases_list_mut := Minimality for erases_list Sort Prop
  with erases_brs_mut := Minimality for erases_brs Sort Prop
  with erases_defs_mut := Minimality for erases_defs Sort Prop.
Combined Scheme erases_mutind from erases_mut, erases_list_mut, erases_brs_mut, erases_defs_mut.

(** Two terms with a common erasure. *)
Definition erased (t t' : term) : Prop := exists u, erases t u /\ erases t' u.

(** ** The normal form is compositional *)

Lemma norm_evar n l : norm_term (tEvar n l) = tEvar n (map norm_term l).
Proof. unfold norm_term; cbn. now rewrite !map_map. Qed.

Lemma norm_cast a k b : norm_term (tCast a k b) = norm_term a.
Proof. reflexivity. Qed.

Lemma norm_prod na a b : norm_term (tProd na a b) = tProd na (norm_term a) (norm_term b).
Proof. reflexivity. Qed.

Lemma norm_lambda na a b : norm_term (tLambda na a b) = contract_node (tLambda na (norm_term a) (norm_term b)).
Proof. reflexivity. Qed.

Lemma norm_letin na a b c :
  norm_term (tLetIn na a b c) = contract_node (tLetIn na (norm_term a) (norm_term b) (norm_term c)).
Proof. reflexivity. Qed.

Lemma norm_app f l : norm_term (tApp f l) = mkApps (norm_term f) (map norm_term l).
Proof. unfold norm_term; cbn. rewrite contract_heads_mkApps, !map_map. reflexivity. Qed.

Definition norm_branch (b : branch term) : branch term :=
  {| bcontext := bcontext b; bbody := norm_term (bbody b) |}.

Lemma norm_case ci p c brs :
  norm_term (tCase ci p c brs) =
  tCase ci {| puinst := puinst p; pparams := map norm_term (pparams p); pcontext := pcontext p;
              preturn := norm_term (preturn p); pinvert := None |}
    (norm_term c) (map norm_branch brs).
Proof. unfold norm_term; cbn. now rewrite !map_map. Qed.

Lemma norm_proj p c : norm_term (tProj p c) = tProj p (norm_term c).
Proof. reflexivity. Qed.

Lemma norm_fix mfix k : norm_term (tFix mfix k) = tFix (map (map_def norm_term norm_term) mfix) k.
Proof. unfold norm_term; cbn. now rewrite !map_map. Qed.

Lemma norm_cofix mfix k : norm_term (tCoFix mfix k) = tCoFix (map (map_def norm_term norm_term) mfix) k.
Proof. unfold norm_term; cbn. now rewrite !map_map. Qed.

Lemma norm_array u l d ty :
  norm_term (tArray u l d ty) = tArray u (map norm_term l) (norm_term d) (norm_term ty).
Proof. unfold norm_term; cbn. now rewrite !map_map. Qed.

Lemma norm_str n p x : norm_term (tStr n p x) = tStr n p (norm_term x).
Proof. reflexivity. Qed.

Lemma norm_head h : is_head h = true -> norm_term h = h.
Proof. now destruct h. Qed.

(** ** Telescopes *)

Definition rels (l : list term) : Prop := Forall (fun t => exists n, t = tRel n) l.

Lemma map_rels_id (g : term -> term) l : (forall n, g (tRel n) = tRel n) -> rels l -> map g l = l.
Proof. intros hg. induction 1 as [|t l [n ->] _ ih]; cbn; [reflexivity|]. now rewrite hg, ih. Qed.

Lemma ext_list_rels Δ : rels (ext_list Δ).
Proof. apply ext_list_rec_rels. constructor. Qed.

Lemma rels_eqb_eq l l' : rels_eqb l l' = true -> l = l'.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l' as [|b l']; cbn; intros h; try discriminate; [reflexivity| |].
  - destruct a; discriminate.
  - destruct a; try discriminate. destruct b; try discriminate.
    apply andb_prop in h as [h1 h2]. apply PeanoNat.Nat.eqb_eq in h1. subst. f_equal. now apply ih.
Qed.

Lemma ext_list_rec_app acc p Δ Δ' :
  ext_list_rec acc p (Δ ++ Δ') = ext_list_rec (ext_list_rec acc p Δ) (p + #|Δ|) Δ'.
Proof.
  induction Δ as [|d Δ ih] in acc, p |- *; cbn; [now rewrite PeanoNat.Nat.add_0_r|].
  destruct (decl_body d); rewrite ih; f_equal; lia.
Qed.

Lemma ext_list_vass Δ na A : ext_list (Δ ++ [vass na A]) = tRel #|Δ| :: ext_list Δ.
Proof. unfold ext_list. now rewrite ext_list_rec_app. Qed.

Lemma ext_list_vdef Δ na b A : ext_list (Δ ++ [vdef na b A]) = ext_list Δ.
Proof. unfold ext_list. now rewrite ext_list_rec_app. Qed.

Lemma ext_list_rec_bound acc p Δ i :
  In (tRel i) (ext_list_rec acc p Δ) -> In (tRel i) acc \/ (p <= i /\ i < p + #|Δ|).
Proof.
  induction Δ as [|d Δ ih] in acc, p |- *; cbn; [now left|].
  destruct (decl_body d); intros h; apply ih in h as [h|h].
  - now left.
  - right; lia.
  - destruct h as [[= ->]|h]; [right; lia|now left].
  - right; lia.
Qed.

Lemma ext_list_bound Δ i : In (tRel i) (ext_list Δ) -> i < #|Δ|.
Proof. intros h. apply ext_list_rec_bound in h as [[]|h]; lia. Qed.

Lemma ext_list_rec_map_decl g acc p Δ : ext_list_rec acc p (map (map_decl g) Δ) = ext_list_rec acc p Δ.
Proof. induction Δ as [|[na [b|] A] Δ ih] in acc, p |- *; cbn; auto. Qed.

Lemma ext_list_map_decl g Δ : ext_list (map (map_decl g) Δ) = ext_list Δ.
Proof. apply ext_list_rec_map_decl. Qed.

Lemma it_mk_app Δ Δ' t :
  it_mkLambda_or_LetIn_T (Δ ++ Δ') t = it_mkLambda_or_LetIn_T Δ' (it_mkLambda_or_LetIn_T Δ t).
Proof. apply fold_left_app. Qed.

Lemma it_mk_vass Δ na A t : it_mkLambda_or_LetIn_T (Δ ++ [vass na A]) t = tLambda na A (it_mkLambda_or_LetIn_T Δ t).
Proof. now rewrite it_mk_app. Qed.

Lemma it_mk_vdef Δ na b A t :
  it_mkLambda_or_LetIn_T (Δ ++ [vdef na b A]) t = tLetIn na b A (it_mkLambda_or_LetIn_T Δ t).
Proof. now rewrite it_mk_app. Qed.

(** A function that commutes with the binders commutes with a telescope. *)
Lemma it_mk_map (g : term -> term) Δ t :
  (forall na A b, g (tLambda na A b) = tLambda na (g A) (g b)) ->
  (forall na v A b, g (tLetIn na v A b) = tLetIn na (g v) (g A) (g b)) ->
  g (it_mkLambda_or_LetIn_T Δ t) = it_mkLambda_or_LetIn_T (map (map_decl g) Δ) (g t).
Proof.
  intros hl hd. unfold it_mkLambda_or_LetIn_T.
  induction Δ as [|[na [b|] A] Δ ih] in t |- *; cbn; [reflexivity| |].
  - rewrite ih. now rewrite hd.
  - rewrite ih. now rewrite hl.
Qed.

Lemma peel_binders_it_mk t :
  it_mkLambda_or_LetIn_T (fst (peel_binders t)) (snd (peel_binders t)) = t.
Proof.
  induction t; try reflexivity.
  - cbn [peel_binders]. destruct (peel_binders t2) as [Δ body]; cbn [fst snd] in *. now rewrite it_mk_vass, IHt2.
  - cbn [peel_binders]. destruct (peel_binders t3) as [Δ body]; cbn [fst snd] in *. now rewrite it_mk_vdef, IHt3.
Qed.

Lemma peel_binders_exportable t : exportable t = true -> exportable (snd (peel_binders t)) = true.
Proof.
  induction t; intros h; try exact h.
  - cbn [peel_binders exportable] in *. apply andb_prop in h as [_ h].
    destruct (peel_binders t2); cbn [fst snd] in *. auto.
  - cbn [peel_binders exportable] in *. apply andb_prop in h as [_ h].
    destruct (peel_binders t3); cbn [fst snd] in *. auto.
Qed.

Lemma snoc_not_nil {A} (l : list A) x : l ++ [x] <> [].
Proof. destruct l; cbn; discriminate. Qed.

Lemma eta_head_it_mk_app Δ h args : Δ <> [] -> args <> [] -> isApp h = false ->
  eta_head (it_mkLambda_or_LetIn_T Δ (mkApps h args)) =
  if is_head h && rels_eqb args (ext_list Δ) then Some h else None.
Proof.
  intros hΔ ha hh. rewrite (mkApps_tApp _ _ hh) by now destruct args.
  unfold eta_head. rewrite peel_it_mkLambda_or_LetIn_T. cbn [peel_binders fst snd app].
  destruct Δ; [now exfalso; apply hΔ|reflexivity].
Qed.

Lemma eta_head_let_head na v A h : is_head h = true -> eta_head (tLetIn na v A h) = Some h.
Proof. now destruct h. Qed.

Lemma is_head_isApp h : is_head h = true -> isApp h = false.
Proof. now destruct h. Qed.

(** What [eta_head] recognises, in an exportable term, is the shape of
    [er_eta]. *)
Lemma eta_head_inv t h : exportable t = true -> eta_head t = Some h ->
  exists Δ, Δ <> [] /\ is_head h = true /\ t = it_mkLambda_or_LetIn_T Δ (mkApps h (ext_list Δ)).
Proof.
  intros hex. pose proof (peel_binders_it_mk t) as ht. pose proof (peel_binders_exportable t hex) as hb.
  unfold eta_head. destruct (peel_binders t) as [Δ body]; cbn [fst snd] in ht, hb.
  destruct Δ as [|d Δ]; [discriminate|].
  destruct body; cbn [is_head andb]; try (now intros [=]).
  - destruct (is_head _ && rels_eqb _ (ext_list (d :: Δ))) eqn:e; [|now intros [=]]. intros [= <-].
    apply andb_prop in e as [e1 e2]. exists (d :: Δ). split; [discriminate|]. split; [exact e1|].
    rewrite <- ht. f_equal.
    rewrite <- (rels_eqb_eq _ _ e2). symmetry. apply mkApps_tApp; [now apply is_head_isApp|].
    cbn in hb. apply andb_prop in hb as [hb _]. apply andb_prop in hb as [hb _]. apply andb_prop in hb as [_ hb].
    now apply negb_true_iff.
  - destruct (is_nil (ext_list (d :: Δ))) eqn:e; [|now intros [=]]. intros [= <-].
    exists (d :: Δ). split; [discriminate|]. split; [reflexivity|]. rewrite <- ht. f_equal.
    destruct (ext_list (d :: Δ)); [reflexivity|discriminate].
  - destruct (is_nil (ext_list (d :: Δ))) eqn:e; [|now intros [=]]. intros [= <-].
    exists (d :: Δ). split; [discriminate|]. split; [reflexivity|]. rewrite <- ht. f_equal.
    destruct (ext_list (d :: Δ)); [reflexivity|discriminate].
Qed.

(** ** The eta shape contracts to its head *)

Lemma contract_heads_rel n : contract_heads (tRel n) = tRel n.
Proof. reflexivity. Qed.

(** A chain whose body applies a head to a variable bound outside the
    chain is not contracted: [contract_heads] only maps its components. *)
Lemma contract_heads_chain Δ h args i :
  is_head h = true -> rels args -> In (tRel i) args -> #|Δ| <= i ->
  contract_heads (it_mkLambda_or_LetIn_T Δ (mkApps h args)) =
  it_mkLambda_or_LetIn_T (map (map_decl contract_heads) Δ) (mkApps h args).
Proof.
  intros hh hr hi. assert (ha : args <> []) by now destruct args.
  induction Δ as [|d Δ ih] using rev_ind; intros hlen.
  - cbn. rewrite contract_heads_mkApps, is_head_contract_heads by assumption.
    now rewrite (map_rels_id _ _ contract_heads_rel hr).
  - rewrite List.length_app in hlen; cbn in hlen. specialize (ih ltac:(lia)).
    rewrite map_app. destruct d as [na [b|] A]; cbn [map_decl decl_name decl_body decl_type option_map].
    + change {| decl_name := na; decl_body := Some b; decl_type := A |} with (vdef na b A).
      change {| decl_name := na; decl_body := Some (contract_heads b); decl_type := contract_heads A |}
        with (vdef na (contract_heads b) (contract_heads A)).
      rewrite !it_mk_vdef. cbn [contract_heads]. rewrite ih. unfold contract_node.
      rewrite <- it_mk_vdef, eta_head_it_mk_app; [|apply snoc_not_nil|exact ha|now apply is_head_isApp].
      destruct (rels_eqb args (ext_list _)) eqn:er; [|now rewrite andb_false_r].
      exfalso. apply rels_eqb_eq in er. subst args. apply ext_list_bound in hi.
      rewrite List.length_app, List.length_map in hi. cbn in hi.
      change (TemplateBasicAst.context_decl term) with context_decl in hi. lia.
    + change {| decl_name := na; decl_body := None; decl_type := A |} with (vass na A).
      change {| decl_name := na; decl_body := None; decl_type := contract_heads A |}
        with (vass na (contract_heads A)).
      rewrite !it_mk_vass. cbn [contract_heads]. rewrite ih. unfold contract_node.
      rewrite <- it_mk_vass, eta_head_it_mk_app; [|apply snoc_not_nil|exact ha|now apply is_head_isApp].
      destruct (rels_eqb args (ext_list _)) eqn:er; [|now rewrite andb_false_r].
      exfalso. apply rels_eqb_eq in er. subst args. apply ext_list_bound in hi.
      rewrite List.length_app, List.length_map in hi. cbn in hi.
      change (TemplateBasicAst.context_decl term) with context_decl in hi. lia.
Qed.

Lemma contract_heads_eta Δ h : Δ <> [] -> is_head h = true ->
  contract_heads (it_mkLambda_or_LetIn_T Δ (mkApps h (ext_list Δ))) = h.
Proof.
  intros hΔ hh. induction Δ as [|d Δ ih] using rev_ind; [now exfalso; apply hΔ|].
  destruct d as [na [b|] A].
  - change {| decl_name := na; decl_body := Some b; decl_type := A |} with (vdef na b A).
    rewrite ext_list_vdef, it_mk_vdef. cbn [contract_heads].
    destruct Δ as [|d Δ].
    + cbn [it_mkLambda_or_LetIn_T fold_left ext_list ext_list_rec mkApps].
      rewrite (is_head_contract_heads h hh). unfold contract_node. now rewrite eta_head_let_head.
    + rewrite ih by discriminate. unfold contract_node. now rewrite eta_head_let_head.
  - change {| decl_name := na; decl_body := None; decl_type := A |} with (vass na A).
    rewrite ext_list_vass, it_mk_vass. cbn [contract_heads].
    rewrite (contract_heads_chain _ _ _ #|Δ|);
      [|exact hh|rewrite <- (ext_list_vass Δ na A); apply ext_list_rels|now left|lia].
    unfold contract_node.
    rewrite <- it_mk_vass, eta_head_it_mk_app; [|apply snoc_not_nil|discriminate|now apply is_head_isApp].
    rewrite hh. cbn [andb].
    rewrite ext_list_vass, List.length_map, ext_list_map_decl.
    change (TemplateBasicAst.context_decl term) with context_decl. rewrite <- (ext_list_vass Δ na A).
    now rewrite rels_eqb_refl by apply ext_list_rels.
Qed.

Lemma erase_pinvert_head_app h l : is_head h = true -> rels l -> erase_pinvert (mkApps h l) = mkApps h l.
Proof.
  intros hh hr. destruct l as [|a l]; [now destruct h|].
  destruct h; try discriminate; cbn [mkApps erase_pinvert];
    change (erase_pinvert a :: map erase_pinvert l) with (map erase_pinvert (a :: l));
    now rewrite (map_rels_id _ _ (fun _ => eq_refl) hr).
Qed.

Lemma strip_casts_head_app h l : is_head h = true -> rels l -> strip_casts (mkApps h l) = mkApps h l.
Proof.
  intros hh hr. destruct l as [|a l]; [now destruct h|].
  destruct h; try discriminate; cbn [mkApps strip_casts];
    change (strip_casts a :: map strip_casts l) with (map strip_casts (a :: l));
    now rewrite (map_rels_id _ _ (fun _ => eq_refl) hr).
Qed.

Lemma norm_eta Δ h : Δ <> [] -> is_head h = true ->
  norm_term (it_mkLambda_or_LetIn_T Δ (mkApps h (ext_list Δ))) = h.
Proof.
  intros hΔ hh. unfold norm_term.
  rewrite (it_mk_map erase_pinvert) by reflexivity.
  rewrite erase_pinvert_head_app by auto using ext_list_rels.
  rewrite (it_mk_map strip_casts) by reflexivity.
  rewrite strip_casts_head_app by auto using ext_list_rels.
  rewrite <- (ext_list_map_decl erase_pinvert Δ) at 1.
  rewrite <- (ext_list_map_decl strip_casts (map (map_decl erase_pinvert) Δ)) at 1.
  apply contract_heads_eta; [|exact hh]. destruct Δ; [now exfalso; apply hΔ|cbn; discriminate].
Qed.

(** ** Every erasure keeps the normal form *)

Lemma erases_norm :
  (forall t t', erases t t' -> norm_term t = norm_term t') /\
  (forall l l', erases_list l l' -> map norm_term l = map norm_term l') /\
  (forall brs brs', erases_brs brs brs' -> map norm_branch brs = map norm_branch brs') /\
  (forall ds ds', erases_defs ds ds' -> map (map_def norm_term norm_term) ds = map (map_def norm_term norm_term) ds').
Proof.
  apply erases_mutind; intros.
  - reflexivity.
  - congruence.
  - apply norm_cast.
  - rewrite !norm_app, mkApps_app, map_app. reflexivity.
  - rewrite norm_eta by assumption. now rewrite norm_head.
  - rewrite !norm_evar. congruence.
  - rewrite !norm_cast. assumption.
  - rewrite !norm_prod. congruence.
  - rewrite !norm_lambda. congruence.
  - rewrite !norm_letin. congruence.
  - rewrite !norm_app. congruence.
  - rewrite !norm_case. cbn [puinst pparams pcontext preturn pinvert]. congruence.
  - rewrite !norm_proj. congruence.
  - rewrite !norm_fix. congruence.
  - rewrite !norm_cofix. congruence.
  - rewrite !norm_str. congruence.
  - rewrite !norm_array. congruence.
  - reflexivity.
  - cbn [map]. congruence.
  - reflexivity.
  - cbn [map]. unfold norm_branch at 1 3. cbn [bcontext bbody]. congruence.
  - reflexivity.
  - cbn [map]. unfold map_def at 1 3. cbn [dname dtype dbody rarg]. congruence.
Qed.

Theorem erases_norm_term_eq t t' : erases t t' -> norm_term t = norm_term t'.
Proof. apply erases_norm. Qed.

(** ** A term erases to its normal form *)

Lemma erases_list_map (g : term -> term) l : Forall (fun t => erases t (g t)) l -> erases_list l (map g l).
Proof. induction 1; constructor; auto. Qed.

Lemma erases_brs_map (g : term -> term) brs :
  Forall (fun b => erases (bbody b) (g (bbody b))) brs ->
  erases_brs brs (map (fun b => {| bcontext := bcontext b; bbody := g (bbody b) |}) brs).
Proof. induction 1 as [|[ctx b] brs hb _ ih]; cbn; constructor; auto. Qed.

Lemma erases_defs_map (g : term -> term) ds :
  Forall (fun d => erases (dtype d) (g (dtype d)) /\ erases (dbody d) (g (dbody d))) ds ->
  erases_defs ds (map (map_def g g) ds).
Proof. induction 1 as [|[na ty b r] ds [h1 h2] _ ih]; cbn; constructor; auto. Qed.

Lemma Forall_forallb_impl {A} (P : A -> bool) (Q : A -> Prop) l :
  Forall (fun x => P x = true -> Q x) l -> forallb P l = true -> Forall Q l.
Proof.
  induction 1 as [|x l hx _ ih]; cbn; [constructor|].
  intros h. apply andb_prop in h as [h1 h2]. constructor; auto.
Qed.

Lemma erases_mkApps g l : l <> [] -> erases (tApp g l) (mkApps g l).
Proof. intros hl. destruct l; [congruence|]. destruct g; try apply er_refl. apply er_flat. Qed.

Lemma erases_erase_pinvert t : erases t (erase_pinvert t).
Proof.
  induction t using term_export_ind; cbn [erase_pinvert]; try solve [constructor; auto using erases_list_map].
  - destruct p as [u ps ctx r inv]; cbn in *. constructor; auto using erases_list_map, erases_brs_map.
  - constructor. apply (erases_defs_map erase_pinvert). assumption.
  - constructor. apply (erases_defs_map erase_pinvert). assumption.
Qed.

Ltac forall_exportable :=
  repeat match goal with
  | h : Forall (fun x => exportable x = true -> _) ?l, e : forallb exportable ?l = true |- _ =>
    pose proof (Forall_forallb_impl _ _ _ h e); clear h
  | h : Forall (fun b => exportable (bbody b) = true -> _) ?l, e : forallb (fun b => exportable (bbody b)) ?l = true |- _ =>
    pose proof (Forall_forallb_impl _ _ _ h e); clear h
  end.

Lemma Forall_defs_impl (g : term -> term) ds :
  Forall (fun d => (exportable (dtype d) = true -> erases (dtype d) (g (dtype d))) /\
                   (exportable (dbody d) = true -> erases (dbody d) (g (dbody d)))) ds ->
  forallb (fun d => exportable (dtype d) && exportable (dbody d)) ds = true ->
  erases_defs ds (map (map_def g g) ds).
Proof.
  intros h he. apply erases_defs_map. eapply Forall_forallb_impl; [|exact he].
  revert h. apply List.Forall_impl. intros d [h1 h2] hd. apply andb_prop in hd as [? ?]. auto.
Qed.

Lemma erases_strip_casts t : exportable t = true -> erases t (strip_casts t).
Proof.
  induction t using term_export_ind; cbn [strip_casts exportable]; intros hex; try discriminate; split_hyps;
    forall_exportable; try solve [constructor; auto using erases_list_map].
  - eapply er_trans; [apply er_cast|auto].
  - eapply er_trans; [apply er_app; [auto|apply (erases_list_map strip_casts); assumption]|].
    apply erases_mkApps. now destruct args.
  - destruct p as [u ps ctx r inv]; cbn in *. split_hyps. forall_exportable.
    constructor; auto using erases_list_map, erases_brs_map.
  - constructor. apply (Forall_defs_impl strip_casts); assumption.
  - constructor. apply (Forall_defs_impl strip_casts); assumption.
Qed.

Lemma erases_contract_node t : exportable t = true -> erases t (contract_node t).
Proof.
  intros hex. unfold contract_node. destruct (eta_head t) as [h|] eqn:e; [|apply er_refl].
  destruct (eta_head_inv t h hex e) as (Δ & hΔ & hh & ->). now apply er_eta.
Qed.

Lemma erases_contract_heads t : exportable t = true -> erases t (contract_heads t).
Proof.
  induction t using term_export_ind; cbn [contract_heads exportable]; intros hex; try discriminate; split_hyps;
    forall_exportable; try solve [constructor; auto using erases_list_map].
  - eapply er_trans; [apply er_lambda; auto|]. apply erases_contract_node. cbn.
    now rewrite !contract_heads_exportable.
  - eapply er_trans; [apply er_letin; auto|]. apply erases_contract_node. cbn.
    now rewrite !contract_heads_exportable.
  - eapply er_trans; [apply er_app; [auto|apply (erases_list_map contract_heads); assumption]|].
    apply erases_mkApps. now destruct args.
  - destruct p as [u ps ctx r inv]; cbn in *. split_hyps. forall_exportable.
    constructor; auto using erases_list_map, erases_brs_map.
  - constructor. apply (Forall_defs_impl contract_heads); assumption.
  - constructor. apply (Forall_defs_impl contract_heads); assumption.
Qed.

Theorem erases_norm_term t : exportable t = true -> erases t (norm_term t).
Proof.
  intros h. unfold norm_term. eapply er_trans; [apply erases_erase_pinvert|].
  eapply er_trans; [apply erases_strip_casts, erase_pinvert_exportable, h|].
  apply erases_contract_heads, strip_casts_exportable, erase_pinvert_exportable, h.
Qed.

(** ** The kernel of the normal form *)

Theorem norm_term_erased t t' : exportable t = true -> exportable t' = true ->
  norm_term t = norm_term t' <-> erased t t'.
Proof.
  intros h h'. split.
  - intros e. exists (norm_term t). split; [apply erases_norm_term, h|].
    rewrite e. apply erases_norm_term, h'.
  - intros (u & hu & hu'). rewrite (erases_norm_term_eq _ _ hu). symmetry. exact (erases_norm_term_eq _ _ hu').
Qed.

(** ** Environments *)

Definition oterm_erased (o o' : option term) : Prop :=
  match o, o' with
  | None, None => True
  | Some t, Some t' => erased t t'
  | _, _ => False
  end.

Definition cdecl_erased (d d' : context_decl) : Prop :=
  decl_name d = decl_name d' /\ oterm_erased (decl_body d) (decl_body d') /\ erased (decl_type d) (decl_type d').

Definition ctx_erased : context -> context -> Prop := Forall2 cdecl_erased.

Definition cbody_erased (c c' : constructor_body) : Prop :=
  cstr_name c = cstr_name c' /\ ctx_erased (cstr_args c) (cstr_args c') /\
  Forall2 erased (cstr_indices c) (cstr_indices c') /\ erased (cstr_type c) (cstr_type c') /\
  cstr_arity c = cstr_arity c'.

Definition pbody_erased (p p' : projection_body) : Prop :=
  proj_name p = proj_name p' /\ proj_relevance p = proj_relevance p' /\ erased (proj_type p) (proj_type p').

Definition ibody_erased (b b' : one_inductive_body) : Prop :=
  ind_name b = ind_name b' /\ ctx_erased (ind_indices b) (ind_indices b') /\ ind_sort b = ind_sort b' /\
  erased (ind_type b) (ind_type b') /\ ind_kelim b = ind_kelim b' /\
  Forall2 cbody_erased (ind_ctors b) (ind_ctors b') /\ Forall2 pbody_erased (ind_projs b) (ind_projs b') /\
  ind_relevance b = ind_relevance b'.

Definition mib_erased (m m' : mutual_inductive_body) : Prop :=
  ind_finite m = ind_finite m' /\ ind_npars m = ind_npars m' /\ ctx_erased (ind_params m) (ind_params m') /\
  Forall2 ibody_erased (ind_bodies m) (ind_bodies m') /\
  univdecl_equiv (ind_universes m) (ind_universes m') /\ ind_variance m = ind_variance m' /\ ind_npars_rec m = ind_npars_rec m'.

Definition cst_erased (c c' : constant_body) : Prop :=
  erased (cst_type c) (cst_type c') /\ oterm_erased (cst_body c) (cst_body c') /\
  univdecl_equiv (cst_universes c) (cst_universes c') /\ cst_relevance c = cst_relevance c' /\
  cst_quot c = cst_quot c' /\ cst_height c = cst_height c' /\ cst_abbrev c = cst_abbrev c' /\ cst_opaque c = cst_opaque c'.

Definition decl_erased (d d' : global_decl) : Prop :=
  match d, d' with
  | ConstantDecl c, ConstantDecl c' => cst_erased c c'
  | InductiveDecl m, InductiveDecl m' => mib_erased m m'
  | _, _ => False
  end.

(** Two environments equal up to the erasure: universe sets as sets, the
    declarations pairwise of the same name and [decl_erased]. *)
Definition env_erased (Σ Σ' : global_env) : Prop :=
  LevelSet.Equal (fst (universes Σ)) (fst (universes Σ')) /\
  UnivConstraintSet.Equal (snd (universes Σ)) (snd (universes Σ')) /\
  Forall2 (fun kd kd' => fst kd = fst kd' /\ decl_erased (snd kd) (snd kd')) (declarations Σ) (declarations Σ') /\
  retroknowledge Σ = retroknowledge Σ'.

(** *** Lists *)

Lemma Forall2_iff_P {A} (P : A -> bool) (R R' : A -> A -> Prop) l l' :
  forallb P l = true -> forallb P l' = true ->
  (forall a a', P a = true -> P a' = true -> (R a a' <-> R' a a')) ->
  Forall2 R l l' <-> Forall2 R' l l'.
Proof.
  intros hl hl' h. induction l as [|a l ih] in l', hl, hl' |- *; destruct l' as [|a' l']; cbn in *.
  - split; intros; constructor.
  - split; intros hf; inversion hf.
  - split; intros hf; inversion hf.
  - apply andb_prop in hl as [h1 h2]. apply andb_prop in hl' as [h1' h2'].
    split; intros hf; inversion hf; subst; constructor; try (apply h; auto); apply ih; auto.
Qed.

Lemma map_eq_Forall2 {A B} (f : A -> B) l l' : map f l = map f l' <-> Forall2 (fun a a' => f a = f a') l l'.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l' as [|a' l']; cbn.
  - split; constructor.
  - split; [discriminate|intros h; inversion h].
  - split; [discriminate|intros h; inversion h].
  - split.
    + intros [= e1 e2]. constructor; [exact e1|now apply ih].
    + intros h; inversion h; subst. f_equal; [assumption|now apply ih].
Qed.

Lemma map_eq_erased {A B} (f : A -> B) (P : A -> bool) (R : A -> A -> Prop) l l' :
  forallb P l = true -> forallb P l' = true ->
  (forall a a', P a = true -> P a' = true -> (f a = f a' <-> R a a')) ->
  map f l = map f l' <-> Forall2 R l l'.
Proof. intros hl hl' h. rewrite map_eq_Forall2. now apply (Forall2_iff_P P). Qed.

Lemma Forall2_map_iff {A B} (f : A -> B) (R : B -> B -> Prop) l l' :
  Forall2 R (map f l) (map f l') <-> Forall2 (fun a a' => R (f a) (f a')) l l'.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l' as [|a' l']; cbn.
  - split; constructor.
  - split; intros h; inversion h.
  - split; intros h; inversion h.
  - split; intros h; inversion h; subst; constructor; auto; now apply ih.
Qed.

(** *** Declarations *)

Lemma oterm_norm_erased o o' : exportable_oterm o = true -> exportable_oterm o' = true ->
  option_map norm_term o = option_map norm_term o' <-> oterm_erased o o'.
Proof.
  destruct o as [t|], o' as [t'|]; cbn [option_map exportable_oterm oterm_erased]; intros h h'.
  - rewrite <- (norm_term_erased _ _ h h'). split; [now intros [=]|now intros ->].
  - split; [discriminate|contradiction].
  - split; [discriminate|contradiction].
  - tauto.
Qed.

Lemma cdecl_norm_erased d d' : exportable_cdecl d = true -> exportable_cdecl d' = true ->
  map_decl norm_term d = map_decl norm_term d' <-> cdecl_erased d d'.
Proof.
  destruct d as [na b A], d' as [na' b' A']; unfold exportable_cdecl, cdecl_erased, map_decl;
    cbn [decl_name decl_body decl_type].
  intros h h'. apply andb_prop in h as [hb hA]. apply andb_prop in h' as [hb' hA'].
  rewrite <- (oterm_norm_erased _ _ hb hb'), <- (norm_term_erased _ _ hA hA').
  split; [intros [=]; repeat split; assumption|intros (-> & e1 & e2); now rewrite e1, e2].
Qed.

Lemma ctx_norm_erased Γ Γ' : exportable_ctx Γ = true -> exportable_ctx Γ' = true ->
  map_context norm_term Γ = map_context norm_term Γ' <-> ctx_erased Γ Γ'.
Proof. intros h h'. apply (map_eq_erased _ exportable_cdecl); auto using cdecl_norm_erased. Qed.

Lemma cbody_norm_erased c c' : exportable_cbody c = true -> exportable_cbody c' = true ->
  map_cbody_terms norm_term c = map_cbody_terms norm_term c' <-> cbody_erased c c'.
Proof.
  destruct c as [n args idx ty ar], c' as [n' args' idx' ty' ar'];
    unfold exportable_cbody, cbody_erased, map_cbody_terms;
    cbn [cstr_name cstr_args cstr_indices cstr_type cstr_arity].
  intros h h'. split_hyps.
  rewrite <- ctx_norm_erased, <- (map_eq_erased norm_term exportable erased), <- norm_term_erased;
    auto using norm_term_erased.
  split; [intros [=]; repeat split; assumption|intros (-> & e1 & e2 & e3 & ->); now rewrite e1, e2, e3].
Qed.

Lemma pbody_norm_erased p p' : exportable_pbody p = true -> exportable_pbody p' = true ->
  map_pbody_terms norm_term p = map_pbody_terms norm_term p' <-> pbody_erased p p'.
Proof.
  destruct p as [n r ty], p' as [n' r' ty']; unfold exportable_pbody, pbody_erased, map_pbody_terms;
    cbn [proj_name proj_relevance proj_type].
  intros h h'. rewrite <- norm_term_erased by assumption.
  split; [intros [=]; repeat split; assumption|intros (-> & -> & e); now rewrite e].
Qed.

Lemma ibody_norm_erased b b' : exportable_ibody b = true -> exportable_ibody b' = true ->
  map_ibody_terms norm_term b = map_ibody_terms norm_term b' <-> ibody_erased b b'.
Proof.
  destruct b as [n idx s ty ke cs ps r], b' as [n' idx' s' ty' ke' cs' ps' r'];
    unfold exportable_ibody, ibody_erased, map_ibody_terms;
    cbn [ind_name ind_indices ind_sort ind_type ind_kelim ind_ctors ind_projs ind_relevance].
  intros h h'. split_hyps.
  rewrite <- ctx_norm_erased, <- norm_term_erased,
    <- (map_eq_erased (map_cbody_terms norm_term) exportable_cbody cbody_erased),
    <- (map_eq_erased (map_pbody_terms norm_term) exportable_pbody pbody_erased);
    auto using cbody_norm_erased, pbody_norm_erased.
  split; [intros [=]; repeat split; assumption|intros (-> & e1 & -> & e2 & -> & e3 & e4 & ->); now rewrite e1, e2, e3, e4].
Qed.

Lemma mib_norm_erased m m' : exportable_decl (InductiveDecl m) = true -> exportable_decl (InductiveDecl m') = true ->
  mib_equiv (map_mib_terms norm_term m) (map_mib_terms norm_term m') <-> mib_erased m m'.
Proof.
  destruct m as [fin np nr ps bs u var], m' as [fin' np' nr' ps' bs' u' var'];
    unfold exportable_decl, mib_equiv, mib_erased, map_mib_terms;
    cbn [ind_finite ind_npars ind_npars_rec ind_params ind_bodies ind_universes ind_variance].
  intros h h'. split_hyps.
  rewrite <- ctx_norm_erased, <- (map_eq_erased (map_ibody_terms norm_term) exportable_ibody ibody_erased);
    auto using ibody_norm_erased.
  reflexivity.
Qed.

Lemma cst_norm_erased c c' : exportable_decl (ConstantDecl c) = true -> exportable_decl (ConstantDecl c') = true ->
  constant_equiv (map_cst_terms norm_term c) (map_cst_terms norm_term c') <-> cst_erased c c'.
Proof.
  destruct c as [ty b u r q height abbrev op], c' as [ty' b' u' r' q' height' abbrev' op']; unfold exportable_decl, constant_equiv, cst_erased, map_cst_terms;
    cbn [cst_type cst_body cst_universes cst_relevance cst_quot cst_height].
  intros h h'. split_hyps. rewrite <- norm_term_erased, <- oterm_norm_erased by assumption. reflexivity.
Qed.

Lemma decl_norm_erased d d' : exportable_decl d = true -> exportable_decl d' = true ->
  decl_equiv (map_decl_terms norm_term d) (map_decl_terms norm_term d') <-> decl_erased d d'.
Proof.
  destruct d as [c|m], d' as [c'|m']; cbn [map_decl_terms decl_equiv decl_erased]; intros h h'.
  - now apply cst_norm_erased.
  - reflexivity.
  - reflexivity.
  - now apply mib_norm_erased.
Qed.

(** *** The parser's canonical form is [env_equiv] *)

Lemma canon_env_eq_equiv A B : exportable_env A = true -> exportable_env B = true ->
  canon_env A = canon_env B <-> env_equiv A B.
Proof.
  intros hA hB. split.
  - intros e. transitivity (canon_env A); [apply env_equiv_canon|]. rewrite e. symmetry. apply env_equiv_canon.
  - intros e. pose proof (parse_print_env_canon A hA) as p. rewrite (print_env_ext _ _ e), (parse_print_env_canon B hB) in p.
    congruence.
Qed.

Theorem norm_template_erased Σ Σ' : exportable_env Σ = true -> exportable_env Σ' = true ->
  norm_template Σ = norm_template Σ' <-> env_erased Σ Σ'.
Proof.
  intros h h'. unfold norm_template.
  rewrite canon_env_eq_equiv by now apply norm_env_exportable.
  unfold env_equiv, env_erased, norm_env, map_env_terms; cbn [universes declarations retroknowledge].
  rewrite Forall2_map_iff.
  rewrite (Forall2_iff_P (fun kd => exportable_decl (snd kd)) _
    (fun kd kd' => fst kd = fst kd' /\ decl_erased (snd kd) (snd kd'))); [reflexivity|exact h|exact h'|].
  intros [k d] [k' d'] hd hd'. unfold kdecl_equiv; cbn. now rewrite decl_norm_erased.
Qed.
