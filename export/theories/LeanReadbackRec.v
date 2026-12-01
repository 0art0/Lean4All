(* Distributed under the terms of the MIT license. *)
(** * Reading recursor bodies back

    The pieces of the read-back of a recursor ([LeanBack.rec_heads],
    [LeanBack.rule_of]) applied to the body [LeanTranslate.build_recursor]
    writes, once annotated: the abstractions over its type, the recursor's
    own references under a fixpoint ([unabstract] of [abstract_self]), the
    elimination of the major premise and the rule heads in its branches,
    and the recursors read attached to their blocks; and what
    [LeanAdmissible] requires of a recursor ([rec_shape]). *)
From Stdlib Require Import List NArith Bool Lia Sorted Permutation SetoidList.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes UnivConstraintType.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJson ExportJsonTerm TemplateContract LeanAst LeanQuotient LeanTranslate
  LeanNorm LeanNormProps LeanBack LeanErase LeanBackInj LeanBackSpec LeanTranslateRun
  LeanReadbackTerm.
Import ListNotations.
Local Open Scope bs_scope.

Set Default Goal Selector "!".

(** ** Recursor bodies: plain pieces *)

(** *** Abstraction of the recursor's own references *)

Lemma abstract_mkApps k d f l :
  abstract_self k d (mkApps f l) = mkApps (abstract_self k d f) (map (abstract_self k d) l).
Proof.
  destruct l as [|x l]; [reflexivity|]. destruct f; try reflexivity. cbn [mkApps abstract_self].
  unfold app. now rewrite map_app, mkApps_app.
Qed.

Lemma abs_plain k d t : plainb t = true ->
  plainb (abstract_self k d t) = true /\ isApp (abstract_self k d t) = isApp t.
Proof.
  intros hp. revert t hp d. apply (plain_ind (fun t => forall d,
    plainb (abstract_self k d t) = true /\ isApp (abstract_self k d t) = isApp t)); try (intros; split; reflexivity).
  - intros k' u d. cbn. destruct Kername.eqb; split; reflexivity.
  - intros f xs hf hxs _ _ ihf ihxs d. destruct (ihf d) as [f1 f2]. cbn [abstract_self]. unfold app.
    rewrite app_not_app; [|now rewrite f2|now destruct xs]. split; [|reflexivity].
    rewrite plainb_tApp; [|now rewrite f2|now destruct xs]. rewrite f1. cbn. rewrite forallb_map.
    apply forallb_forall. intros x hx. exact (proj1 (proj1 (Forall_forall _ _) ihxs x hx d)).
  - intros na a b _ _ iha ihb d. cbn. now rewrite (proj1 (iha d)), (proj1 (ihb (S d))).
  - intros na a b _ _ iha ihb d. cbn. now rewrite (proj1 (iha d)), (proj1 (ihb (S d))).
  - intros na v a b _ _ _ ihv iha ihb d. cbn. now rewrite (proj1 (ihv d)), (proj1 (iha d)), (proj1 (ihb (S d))).
Qed.

Lemma abs_erase k d t : plainb t = true -> er (abstract_self k d t) = abstract_self k d (er t).
Proof.
  intros hp. revert t hp d. apply (plain_ind (fun t => forall d, er (abstract_self k d t) = abstract_self k d (er t)));
    try reflexivity.
  - intros k' u d. cbn. now destruct Kername.eqb.
  - intros f xs hf hxs _ _ ihf ihxs d. cbn [abstract_self erase_relevance]. unfold app. rewrite erase_mkApps, ihf.
    rewrite !map_map. f_equal. apply map_ext_in. intros x hx. exact (proj1 (Forall_forall _ _) ihxs x hx d).
  - intros na a b _ _ iha ihb d. cbn. now rewrite iha, ihb.
  - intros na a b _ _ iha ihb d. cbn. now rewrite iha, ihb.
  - intros na v a b _ _ _ ihv iha ihb d. cbn. now rewrite ihv, iha, ihb.
Qed.

Lemma plain_peel_body T : plainb T = true -> plainb (snd (peel_binders T)) = true.
Proof.
  induction T; cbn [peel_binders plainb]; try (intros h; exact h).
  - intros h. apply andb_prop in h as [_ h]. specialize (IHT2 h). destruct (peel_binders T2). exact IHT2.
  - intros h. apply andb_prop in h as [_ h]. specialize (IHT3 h). destruct (peel_binders T3). exact IHT3.
Qed.

Lemma peel_binders_abstract k d T : plainb T = true ->
  exists D', peel_binders (abstract_self k d T) =
    (D', abstract_self k (d + List.length (fst (peel_binders T))) (snd (peel_binders T))) /\
    map flag_of D' = map flag_of (fst (peel_binders T)).
Proof.
  induction T in d |- *; intros hp; cbn [plainb] in hp; try discriminate hp;
    try (exists []; cbn; rewrite ?PeanoNat.Nat.add_0_r; split; reflexivity).
  - apply andb_prop in hp as [_ hb]. destruct (IHT2 (S d) hb) as (D' & e & hf). cbn [abstract_self peel_binders].
    rewrite e. exists (D' ++ [vass na (abstract_self k d T1)])%list. destruct (peel_binders T2) as [D b]. cbn [fst snd] in *.
    split.
    + f_equal. f_equal. rewrite List.length_app. cbn. lia.
    + rewrite !map_app, hf. reflexivity.
  - apply andb_prop in hp as [_ hb]. destruct (IHT3 (S d) hb) as (D' & e & hf). cbn [abstract_self peel_binders].
    rewrite e. exists (D' ++ [vdef na (abstract_self k d T1) (abstract_self k d T2)])%list.
    destruct (peel_binders T3) as [D b]. cbn [fst snd] in *.
    split.
    + f_equal. f_equal. rewrite List.length_app. cbn. lia.
    + rewrite !map_app, hf. reflexivity.
  - rewrite !andb_true_iff in hp. destruct hp as [[[h1 h2] h3] h4]. exists [].
    cbn [abstract_self peel_binders fst snd List.length]. rewrite PeanoNat.Nat.add_0_r.
    destruct (abs_plain k d T h3) as [_ ha]. rewrite app_not_app; [|rewrite ha; now apply negb_true_iff|now destruct args].
    cbn [peel_binders]. split; reflexivity.
  - exists []. cbn. rewrite ?PeanoNat.Nat.add_0_r. destruct Kername.eqb; split; reflexivity.
Qed.

Lemma ext_list_flags D D' : map flag_of D = map flag_of D' -> ext_list D = ext_list D'.
Proof. intros e. rewrite !ext_list_x, e. reflexivity. Qed.

Lemma ext_list_rec_lt acc p D :
  Forall (fun t => In t acc \/ exists j, t = tRel j /\ p <= j < p + List.length D) (ext_list_rec acc p D).
Proof.
  induction D as [|d D ih] in acc, p |- *; cbn [ext_list_rec].
  - apply Forall_forall. intros x hx. now left.
  - destruct (decl_body d).
    + eapply Forall_impl; [exact (ih acc (S p))|].
      intros x [h|(j & -> & hj)]; [now left|right; exists j; cbn; split; [reflexivity|lia]].
    + eapply Forall_impl; [exact (ih (tRel p :: acc) (S p))|]. intros x [[<-|h]|(j & -> & hj)].
      * right. exists p. cbn. split; [reflexivity|lia].
      * now left.
      * right. exists j. cbn. split; [reflexivity|lia].
Qed.

Lemma ext_list_lt D : Forall (fun t => exists j, t = tRel j /\ j < List.length D) (ext_list D).
Proof.
  eapply Forall_impl; [exact (ext_list_rec_lt [] 0 D)|]. intros x [[]|(j & -> & hj)]. exists j. split; [reflexivity|lia].
Qed.

Lemma rels_eqb_nil_r a l : rels_eqb (a :: l) [] = false.
Proof. now destruct a. Qed.

Lemma rels_eqb_abstract k D args l : Forall (fun t => plainb t = true) args ->
  Forall (fun t => exists j, t = tRel j /\ j < D) l ->
  rels_eqb (map (abstract_self k D) args) l = rels_eqb args l.
Proof.
  intros hp hl. induction hl as [|y l (j & -> & hj) _ ih] in args, hp |- *; destruct args as [|x args]; try reflexivity.
  - cbn [map]. now rewrite !rels_eqb_nil_r.
  - inversion hp as [|? ? hx hps]; subst. destruct x; cbn [map abstract_self rels_eqb]; try reflexivity.
    + now rewrite ih.
    + cbn [plainb] in hx. rewrite !andb_true_iff in hx. destruct hx as [[[h1 h2] h3] _].
      unfold app. destruct (abs_plain k D x h3) as [_ ha].
      rewrite app_not_app; [reflexivity|rewrite ha; now apply negb_true_iff|destruct args0; [discriminate h2|discriminate]].
    + destruct Kername.eqb; unfold LeanQuotient.rel; cbn [rels_eqb]; [|reflexivity].
      replace (Nat.eqb D j) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
Qed.

Lemma abstract_head k d h : is_head h = true -> abstract_self k d h = h.
Proof. now destruct h. Qed.

Lemma eta_head_abstract k d T : plainb T = true -> eta_head (abstract_self k d T) = eta_head T.
Proof.
  intros hp. unfold eta_head. destruct (peel_binders_abstract k d T hp) as (D' & e & hf). rewrite e.
  pose proof (plain_peel_body T hp) as hpb.
  destruct (peel_binders T) as [D body]. cbn [fst snd] in *.
  rewrite (ext_list_flags D' D hf).
  destruct D as [|d0 D]; [destruct D'; [reflexivity|discriminate hf]|]. destruct D' as [|d1 D']; [discriminate hf|].
  pose proof (ext_list_lt (d0 :: D)) as hb.
  destruct body; cbn [plainb] in hpb; try discriminate hpb; cbn [abstract_self]; try reflexivity.
  - rewrite !andb_true_iff in hpb. destruct hpb as [[[h1 h2] h3] h4]. unfold app.
    destruct (abs_plain k (d + List.length (d0 :: D)) body h3) as [_ ha].
    rewrite app_not_app; [|rewrite ha; now apply negb_true_iff|now destruct args].
    rewrite rels_eqb_abstract.
    + destruct body; cbn [is_head abstract_self andb]; try reflexivity; try (destruct Kername.eqb; reflexivity).
      discriminate h1.
    + apply Forall_forall, forallb_forall. exact h4.
    + eapply Forall_impl; [exact hb|]. intros x (j & -> & hj). exists j. split; [reflexivity|lia].
  - destruct Kername.eqb; reflexivity.
Qed.

Lemma contract_node_abstract k d T : plainb T = true ->
  contract_node (abstract_self k d T) = abstract_self k d (contract_node T).
Proof.
  intros hp. unfold contract_node. rewrite (eta_head_abstract k d T hp). destruct (eta_head T) as [h|] eqn:e; [|reflexivity].
  symmetry. apply abstract_head. exact (eta_head_is_head _ _ e).
Qed.

Lemma contract_abstract k d t : plainb t = true ->
  contract_heads (abstract_self k d t) = abstract_self k d (contract_heads t).
Proof.
  intros hp. revert t hp d. apply (plain_ind (fun t => forall d,
    contract_heads (abstract_self k d t) = abstract_self k d (contract_heads t))); try reflexivity.
  - intros k' u d. cbn. now destruct Kername.eqb.
  - intros f xs hf hxs hpf _ ihf ihxs d. cbn [abstract_self contract_heads].
    destruct (abs_plain k d f hpf) as [_ ha].
    rewrite app_not_app; [|now rewrite ha|now destruct xs]. cbn [contract_heads].
    rewrite abstract_mkApps, ihf, !map_map. f_equal. apply map_ext_in. intros x hx.
    exact (proj1 (Forall_forall _ _) ihxs x hx d).
  - intros na a b _ _ iha ihb d. cbn. now rewrite iha, ihb.
  - intros na a b hpa hpb iha ihb d. cbn [abstract_self contract_heads]. rewrite iha, ihb.
    change (tLambda na (abstract_self k d (contract_heads a)) (abstract_self k (S d) (contract_heads b))) with
      (abstract_self k d (tLambda na (contract_heads a) (contract_heads b))).
    apply contract_node_abstract. cbn. now rewrite (proj1 (plainb_contract a hpa)), (proj1 (plainb_contract b hpb)).
  - intros na v a b hpv hpa hpb ihv iha ihb d. cbn [abstract_self contract_heads]. rewrite ihv, iha, ihb.
    change (tLetIn na (abstract_self k d (contract_heads v)) (abstract_self k d (contract_heads a))
      (abstract_self k (S d) (contract_heads b))) with
      (abstract_self k d (tLetIn na (contract_heads v) (contract_heads a) (contract_heads b))).
    apply contract_node_abstract. cbn.
    now rewrite (proj1 (plainb_contract v hpv)), (proj1 (plainb_contract a hpa)), (proj1 (plainb_contract b hpb)).
Qed.

Lemma existsb_false {A} (f : A -> bool) l : existsb f l = false <-> Forall (fun x => f x = false) l.
Proof.
  induction l as [|x l ih]; cbn; [split; [constructor|reflexivity]|]. rewrite orb_false_iff, ih.
  split; [intros [h1 h2]; now constructor|intros h; now inversion h].
Qed.

Lemma bad_mkApps k u f l :
  bad_self_reference k u (mkApps f l) = bad_self_reference k u f || existsb (bad_self_reference k u) l.
Proof.
  destruct l as [|x l]; [now rewrite orb_false_r|]. destruct f; try reflexivity.
  cbn [mkApps bad_self_reference]. now rewrite existsb_app, orb_assoc.
Qed.

Lemma pclosed_mkApps d f l : pclosed d (mkApps f l) = pclosed d f && forallb (pclosed d) l.
Proof.
  destruct l as [|x l]; [now rewrite andb_true_r|]. destruct f; try reflexivity.
  cbn [mkApps pclosed]. now rewrite forallb_app, andb_assoc.
Qed.

Lemma bad_head k u h : is_head h = true -> bad_self_reference k u h = false.
Proof. now destruct h. Qed.

Lemma pclosed_head d h : is_head h = true -> pclosed d h = true.
Proof. now destruct h. Qed.

Lemma bad_contract k u t : plainb t = true -> bad_self_reference k u t = false ->
  bad_self_reference k u (contract_heads t) = false.
Proof.
  revert t. apply (plain_ind (fun t => bad_self_reference k u t = false ->
    bad_self_reference k u (contract_heads t) = false));
    try (intros; assumption).
  - intros f xs _ _ _ _ ihf ihxs h. cbn [bad_self_reference] in h. apply orb_false_iff in h as [h1 h2].
    cbn [contract_heads]. rewrite bad_mkApps, (ihf h1). cbn [orb]. apply existsb_false. apply existsb_false in h2.
    apply Forall_map. eapply Forall_impl; [exact (Forall_and ihxs h2)|]. intros x [h3 h4]. exact (h3 h4).
  - intros na a b _ _ iha ihb h. cbn [bad_self_reference contract_heads] in h |- *. apply orb_false_iff in h as [h1 h2].
    now rewrite (iha h1), (ihb h2).
  - intros na a b _ _ iha ihb h. cbn [bad_self_reference contract_heads] in h |- *. apply orb_false_iff in h as [h1 h2].
    destruct (contract_node_cases (tLambda na (contract_heads a) (contract_heads b))) as [e|e].
    + rewrite e. cbn. now rewrite (iha h1), (ihb h2).
    + now apply bad_head.
  - intros na v a b _ _ _ ihv iha ihb h. cbn [bad_self_reference contract_heads] in h |- *.
    rewrite !orb_false_iff in h. destruct h as [[h1 h2] h3].
    destruct (contract_node_cases (tLetIn na (contract_heads v) (contract_heads a) (contract_heads b))) as [e|e].
    + rewrite e. cbn. now rewrite (ihv h1), (iha h2), (ihb h3).
    + now apply bad_head.
Qed.

Lemma pclosed_contract d t : plainb t = true -> pclosed d t = true -> pclosed d (contract_heads t) = true.
Proof.
  intros hp. revert t hp d. apply (plain_ind (fun t => forall d, pclosed d t = true -> pclosed d (contract_heads t) = true));
    try (intros; assumption).
  - intros f xs _ _ _ _ ihf ihxs d h. cbn [pclosed] in h. apply andb_prop in h as [h1 h2].
    cbn [contract_heads]. rewrite pclosed_mkApps, (ihf d h1). cbn [andb]. rewrite forallb_map.
    apply forallb_forall. intros x hx. apply (proj1 (Forall_forall _ _) ihxs x hx).
    exact (proj1 (forallb_forall _ _) h2 x hx).
  - intros na a b _ _ iha ihb d h. cbn [pclosed contract_heads] in h |- *. apply andb_prop in h as [h1 h2].
    now rewrite (iha d h1), (ihb (S d) h2).
  - intros na a b _ _ iha ihb d h. cbn [pclosed contract_heads] in h |- *. apply andb_prop in h as [h1 h2].
    destruct (contract_node_cases (tLambda na (contract_heads a) (contract_heads b))) as [e|e].
    + rewrite e. cbn. now rewrite (iha d h1), (ihb (S d) h2).
    + now apply pclosed_head.
  - intros na v a b _ _ _ ihv iha ihb d h. cbn [pclosed contract_heads] in h |- *.
    rewrite !andb_true_iff in h. destruct h as [[h1 h2] h3].
    destruct (contract_node_cases (tLetIn na (contract_heads v) (contract_heads a) (contract_heads b))) as [e|e].
    + rewrite e. cbn. now rewrite (ihv d h1), (iha d h2), (ihb (S d) h3).
    + now apply pclosed_head.
Qed.

Lemma bad_erase k u t : plainb t = true -> bad_self_reference k u (er t) = bad_self_reference k u t.
Proof.
  revert t. apply plain_ind; try reflexivity.
  - intros f xs _ _ _ _ ihf ihxs. cbn [erase_relevance bad_self_reference]. rewrite ihf. f_equal.
    induction ihxs as [|x l hx _ ih]; [reflexivity|]. cbn. now rewrite hx, ih.
  - intros na a b _ _ iha ihb. cbn. now rewrite iha, ihb.
  - intros na a b _ _ iha ihb. cbn. now rewrite iha, ihb.
  - intros na v a b _ _ _ ihv iha ihb. cbn. now rewrite ihv, iha, ihb.
Qed.

Lemma instance_eqb_eq u v : Instance.eqb u v = true -> u = v.
Proof.
  unfold Instance.eqb. induction u as [|a u ih] in v |- *; destruct v as [|b v]; cbn; try discriminate; [reflexivity|].
  intros h. apply andb_prop in h as [h1 h2]. apply ReflectEq.eqb_eq in h1. subst b. f_equal. now apply ih.
Qed.

Lemma kername_eqb_sym k k' : Kername.eqb k k' = Kername.eqb k' k.
Proof.
  destruct (Kername.eqb k k') eqn:e; destruct (Kername.eqb k' k) eqn:e'; try reflexivity.
  - apply kername_eqb_eq in e. subst. now rewrite kername_eqb_refl in e'.
  - apply kername_eqb_eq in e'. subst. now rewrite kername_eqb_refl in e.
Qed.

Lemma abstract_app_plain k d f xs : plainb (tApp f xs) = true ->
  abstract_self k d (tApp f xs) = tApp (abstract_self k d f) (map (abstract_self k d) xs).
Proof.
  intros hp. cbn [plainb] in hp. rewrite !andb_true_iff in hp. destruct hp as [[[h1 h2] h3] _].
  cbn [abstract_self]. destruct (abs_plain k d f h3) as [_ ha].
  apply app_not_app; [rewrite ha; now apply negb_true_iff|]. intros e. apply map_eq_nil in e. subst. discriminate h2.
Qed.

Lemma app_abs_plain k d f xs : plainb (tApp f xs) = true ->
  app (abstract_self k d f) (map (abstract_self k d) xs) = tApp (abstract_self k d f) (map (abstract_self k d) xs).
Proof. intros hp. exact (abstract_app_plain k d f xs hp). Qed.

(** The inverse of [abstract_self] on plain terms, closed below its
    depth and referring to the recursor at its own instance only. *)
Lemma unabs_plain k u y0 : plainb y0 = true -> forall d W, plainb W = true -> pclosed d W = true ->
  bad_self_reference k u W = false -> er y0 = abstract_self k d W ->
  exists y, unabstract (tConst k u) d y0 = Some y /\ plainb y = true /\ er y = W.
Proof.
  revert y0. apply (plain_ind (fun y0 => forall d W, plainb W = true -> pclosed d W = true ->
    bad_self_reference k u W = false -> er y0 = abstract_self k d W ->
    exists y, unabstract (tConst k u) d y0 = Some y /\ plainb y = true /\ er y = W)).
  - intros n d W hp hc hb e. cbn [erase_relevance] in e.
    destruct W as [i| | | | | | | |f xs|k' u'| | | | | | | | | | | | ]; cbn [plainb] in hp; try discriminate hp;
      cbn [abstract_self] in e; try discriminate e.
    + injection e as e. subst i. cbn [pclosed] in hc. apply Nat.ltb_lt in hc. cbn [unabstract].
      rewrite (proj2 (Nat.eqb_neq n d) ltac:(lia)), (proj2 (Nat.ltb_lt n d) hc). now exists (tRel n).
    + rewrite (app_abs_plain k d f xs) in e; [discriminate e|cbn; exact hp].
    + destruct (Kername.eqb k' k) eqn:ek; [|discriminate e]. unfold LeanQuotient.rel in e. injection e as <-.
      cbn [bad_self_reference] in hb. rewrite ek in hb. cbn [andb negb] in hb. apply negb_false_iff, instance_eqb_eq in hb.
      apply kername_eqb_eq in ek. subst. cbn [unabstract]. rewrite Nat.eqb_refl. now exists (tConst k u).
  - intros s d W hp hc hb e. cbn [erase_relevance] in e.
    destruct W as [i| | | | | | | |f xs|k' u'| | | | | | | | | | | | ]; cbn [plainb] in hp; try discriminate hp;
      cbn [abstract_self] in e; try discriminate e.
    + injection e as <-. now exists (tSort s).
    + rewrite (app_abs_plain k d f xs) in e; [discriminate e|cbn; exact hp].
    + destruct (Kername.eqb k' k); discriminate e.
  - intros k0 u0 d W hp hc hb e. cbn [erase_relevance] in e.
    destruct W as [i| | | | | | | |f xs|k' u'| | | | | | | | | | | | ]; cbn [plainb] in hp; try discriminate hp;
      cbn [abstract_self] in e; try discriminate e.
    + rewrite (app_abs_plain k d f xs) in e; [discriminate e|cbn; exact hp].
    + destruct (Kername.eqb k' k) eqn:ek; [discriminate e|]. injection e as <- <-. cbn [unabstract same_head].
      rewrite kername_eqb_sym, ek. now exists (tConst k0 u0).
  - intros i0 u0 d W hp hc hb e. cbn [erase_relevance] in e.
    destruct W as [i| | | | | | | |f xs|k' u'| | | | | | | | | | | | ]; cbn [plainb] in hp; try discriminate hp;
      cbn [abstract_self] in e; try discriminate e.
    + rewrite (app_abs_plain k d f xs) in e; [discriminate e|cbn; exact hp].
    + destruct (Kername.eqb k' k); discriminate e.
    + injection e as <- <-. now exists (tInd i0 u0).
  - intros i0 j0 u0 d W hp hc hb e. cbn [erase_relevance] in e.
    destruct W as [i| | | | | | | |f xs|k' u'| | | | | | | | | | | | ]; cbn [plainb] in hp; try discriminate hp;
      cbn [abstract_self] in e; try discriminate e.
    + rewrite (app_abs_plain k d f xs) in e; [discriminate e|cbn; exact hp].
    + destruct (Kername.eqb k' k); discriminate e.
    + injection e as <- <- <-. now exists (tConstruct i0 j0 u0).
  - intros f xs hf hxs hpf hpxs ihf ihxs d W hp hc hb e. cbn [erase_relevance] in e.
    destruct W as [i| | | | | | | |fw xw|k' u'| | | | | | | | | | | | ]; cbn [plainb] in hp; try discriminate hp;
      cbn [abstract_self] in e; try discriminate e.
    2: { destruct (Kername.eqb k' k); discriminate e. }
    pose proof hp as hp'. rewrite (app_abs_plain k d fw xw) in e by (cbn; exact hp).
    injection e as ef exs. rewrite !andb_true_iff in hp. destruct hp as [[[hw1 hw2] hw3] hw4].
    cbn [pclosed] in hc. apply andb_prop in hc as [hc1 hc2]. cbn [bad_self_reference] in hb.
    apply orb_false_iff in hb as [hb1 hb2].
    destruct (ihf d fw hw3 hc1 hb1 ef) as (yf & hyf & hpyf & heyf).
    assert (hys : exists ys, omap (unabstract (tConst k u) d) xs = Some ys /\ Forall (fun y => plainb y = true) ys /\
      map er ys = xw).
    { apply forallb_Forall_iff in hw4. apply forallb_Forall_iff in hc2. apply existsb_false in hb2.
      clear -ihxs exs hw4 hc2 hb2. revert xw exs hw4 hc2 hb2.
      induction ihxs as [|x l hx _ ih]; intros xw exs hw4 hc2 hb2; destruct xw as [|w xw]; try discriminate exs.
      - now exists [].
      - injection exs as ex exs. inversion hw4; inversion hc2; inversion hb2; subst.
        destruct (hx d w ltac:(assumption) ltac:(assumption) ltac:(assumption) ex) as (y & hy & hpy & hey).
        destruct (ih xw exs ltac:(assumption) ltac:(assumption) ltac:(assumption)) as (ys & hys & hpys & heys).
        exists (y :: ys). cbn [omap]. rewrite hy, hys. split; [reflexivity|]. split; [now constructor|].
        cbn. now rewrite hey, heys. }
    destruct hys as (ys & hys & hpys & heys).
    exists (tApp yf ys). cbn [unabstract]. rewrite hyf, hys. split; [reflexivity|]. split.
    + assert (hna : isApp yf = false) by (rewrite <- isApp_erase, heyf; now apply negb_true_iff).
      rewrite plainb_tApp; [|exact hna|intros ->; subst xw; discriminate hw2]. rewrite hpyf. cbn.
      now apply forallb_Forall_iff.
    + cbn [erase_relevance]. now rewrite heyf, heys.
  - intros na a b hpa hpb iha ihb d W hp hc hb e. cbn [erase_relevance] in e.
    destruct W as [i| | | | | | | |f xs|k' u'| | | | | | | | | | | | ]; cbn [plainb] in hp; try discriminate hp;
      cbn [abstract_self] in e; try discriminate e.
    + injection e as en ea eb. apply andb_prop in hp as [hp1 hp2]. cbn [pclosed] in hc. cbn [bad_self_reference] in hb.
      apply andb_prop in hc as [hc1 hc2]. apply orb_false_iff in hb as [hb1 hb2].
      destruct (iha d _ hp1 hc1 hb1 ea) as (ya & h1 & h2 & h3). destruct (ihb (S d) _ hp2 hc2 hb2 eb) as (yb & h4 & h5 & h6).
      exists (tProd na ya yb). cbn [unabstract]. rewrite h1, h4. split; [reflexivity|]. cbn. rewrite h2, h5.
      split; [reflexivity|]. now rewrite h3, h6, en.
    + rewrite (app_abs_plain k d f xs) in e; [discriminate e|cbn; exact hp].
    + destruct (Kername.eqb k' k); discriminate e.
  - intros na a b hpa hpb iha ihb d W hp hc hb e. cbn [erase_relevance] in e.
    destruct W as [i| | | | | | | |f xs|k' u'| | | | | | | | | | | | ]; cbn [plainb] in hp; try discriminate hp;
      cbn [abstract_self] in e; try discriminate e.
    + injection e as en ea eb. apply andb_prop in hp as [hp1 hp2]. cbn [pclosed] in hc. cbn [bad_self_reference] in hb.
      apply andb_prop in hc as [hc1 hc2]. apply orb_false_iff in hb as [hb1 hb2].
      destruct (iha d _ hp1 hc1 hb1 ea) as (ya & h1 & h2 & h3). destruct (ihb (S d) _ hp2 hc2 hb2 eb) as (yb & h4 & h5 & h6).
      exists (tLambda na ya yb). cbn [unabstract]. rewrite h1, h4. split; [reflexivity|]. cbn. rewrite h2, h5.
      split; [reflexivity|]. now rewrite h3, h6, en.
    + rewrite (app_abs_plain k d f xs) in e; [discriminate e|cbn; exact hp].
    + destruct (Kername.eqb k' k); discriminate e.
  - intros na v a b hpv hpa hpb ihv iha ihb d W hp hc hb e. cbn [erase_relevance] in e.
    destruct W as [i| | | | | | | |f xs|k' u'| | | | | | | | | | | | ]; cbn [plainb] in hp; try discriminate hp;
      cbn [abstract_self] in e; try discriminate e.
    + injection e as en ev ea eb. rewrite !andb_true_iff in hp. destruct hp as [[hp0 hp1] hp2].
      cbn [pclosed] in hc. cbn [bad_self_reference] in hb. rewrite !andb_true_iff in hc. destruct hc as [[hc0 hc1] hc2].
      rewrite !orb_false_iff in hb. destruct hb as [[hb0 hb1] hb2].
      destruct (ihv d _ hp0 hc0 hb0 ev) as (yv & h0 & h0' & h0'').
      destruct (iha d _ hp1 hc1 hb1 ea) as (ya & h1 & h2 & h3). destruct (ihb (S d) _ hp2 hc2 hb2 eb) as (yb & h4 & h5 & h6).
      exists (tLetIn na yv ya yb). cbn [unabstract]. rewrite h0, h1, h4. split; [reflexivity|]. cbn. rewrite h0', h2, h5.
      split; [reflexivity|]. now rewrite h0'', h3, h6, en.
    + rewrite (app_abs_plain k d f xs) in e; [discriminate e|cbn; exact hp].
    + destruct (Kername.eqb k' k); discriminate e.
  - intros ind value d W hp hc hb e. cbn [erase_relevance] in e.
    destruct W as [i| | | | | | | |f xs|k' u'| | | | | | | | | | |other number| ];
      cbn [plainb] in hp;try discriminate hp;cbn [abstract_self] in e;try discriminate e.
    + rewrite (app_abs_plain k d f xs) in e;[discriminate e|cbn;exact hp].
    + destruct (Kername.eqb k' k);discriminate e.
    + injection e as <- <-. exists (tNat ind value);repeat split;reflexivity.
Qed.

(** ** Pieces of a recursor's body *)

(** The recursor's own references, abstracted ([Some (k, own)]) in the
    body of a recursive recursor, and their reading back. *)
Definition ab (o : option (kername * Instance.t)) (d : nat) (t : term) : term :=
  match o with Some (k, _) => abstract_self k d t | None => t end.

Definition rd (o : option (kername * Instance.t)) (d : nat) (t : term) : option term :=
  match o with Some (k, u) => unabstract (tConst k u) d (norm_term t) | None => Some (norm_term t) end.

Definition nobad (o : option (kername * Instance.t)) (t : term) : bool :=
  match o with Some (k, u) => negb (bad_self_reference k u t) | None => true end.

Lemma read_piece o d x z : plainb x = true -> plainb z = true -> pclosed d z = true -> nobad o z = true ->
  er x = er (ab o d z) -> exists y, rd o d x = Some y /\ plainb y = true /\ er y = er (norm_term z).
Proof.
  intros hx hz hc hb e. destruct o as [[k u]|]; cbn [rd ab nobad] in *.
  - apply negb_true_iff in hb. unfold norm_term at 1. rewrite erase_pinvert_plain, strip_casts_plain by exact hx.
    set (W := er (contract_heads z)).
    assert (hW : er (contract_heads x) = abstract_self k d W).
    { rewrite contract_erase, e, abs_erase, contract_abstract by (try apply plainb_erase; assumption).
      unfold W. now rewrite contract_erase. }
    destruct (plainb_contract z hz) as [hpz _].
    destruct (unabs_plain k u (contract_heads x) (proj1 (plainb_contract x hx)) d W) as (y & h1 & h2 & h3).
    + now apply plainb_erase.
    + unfold W. rewrite (shape_erase _ d hpz). now apply pclosed_contract.
    + unfold W. rewrite (bad_erase k u _ hpz). now apply bad_contract.
    + exact hW.
    + exists y. split; [exact h1|]. split; [exact h2|]. rewrite h3. unfold W, norm_term.
      now rewrite erase_pinvert_plain, strip_casts_plain by exact hz.
  - exists (norm_term x). split; [reflexivity|]. split.
    + unfold norm_term. rewrite erase_pinvert_plain, strip_casts_plain by exact hx. exact (proj1 (plainb_contract x hx)).
    + now apply norm_erase_eq.
Qed.

(** *** The skeleton of a recursor's body *)

(** Variables and projections of the major premise. *)
Definition tatom (t : term) : bool :=
  match t with tRel _ => true | tProj _ (tRel 0) => true | _ => false end.

Lemma erd_atom x a : tatom a = true -> erd x = erd a -> x = a.
Proof.
  intros ha e. destruct a as [n| | | | | | | | | | | | |pr c| | | | | | | | ]; try discriminate ha.
  - destruct x; cbn in e; try discriminate e. now injection e as ->.
  - destruct c as [[|n]| | | | | | | | | | | | | | | | | | | | | ]; try discriminate ha.
    destruct x as [| | | | | | | | | | | | |pr' c'| | | | | | | | ]; cbn in e; try discriminate e.
    injection e as -> e'. destruct c'; cbn in e'; try discriminate e'. now injection e' as ->.
Qed.

Lemma erd_atoms xs l : forallb tatom l = true -> map erd xs = map erd l -> xs = l.
Proof.
  induction l as [|a l ih] in xs |- *; destruct xs as [|x xs]; try discriminate; [reflexivity|].
  cbn. intros h [= e es]. apply andb_prop in h as [h1 h2]. f_equal; [now apply erd_atom|now apply ih].
Qed.

Lemma map_eq_app' {A B} (f : A -> B) l l1 l2 : map f l = (l1 ++ l2)%list ->
  exists k1 k2, l = (k1 ++ k2)%list /\ map f k1 = l1 /\ map f k2 = l2.
Proof.
  induction l1 as [|y l1 ih] in l |- *; intros e.
  - now exists [], l.
  - destruct l as [|x l]; [discriminate|]. injection e as e1 e2. destruct (ih l e2) as (k1 & k2 & -> & h1 & h2).
    exists (x :: k1), k2. split; [reflexivity|]. split; [cbn; now rewrite e1, h1|exact h2].
Qed.

Lemma erd_mkApps_inv X h args : rshb X = true -> erd X = erd (mkApps h args) -> args <> [] ->
  forallb tatom args = true -> plainb h = true ->
  exists h', X = mkApps h' args /\ rshb h' = true /\ erd h' = erd h.
Proof.
  intros hr e hne ha hp. destruct args as [|a0 args0]; [congruence|]. set (args := a0 :: args0) in *.
  destruct (isApp h) eqn:hh.
  - destruct h as [| | | | | | | |h0 ys| | | | | | | | | | | | | ]; try discriminate hh.
    change (mkApps (tApp h0 ys) args) with (tApp h0 (ys ++ args)%list) in e. cbn [erd] in e.
    destruct X as [| | | | | | | |hx zs| | | | | | | | | | | | | ]; cbn [erd] in e; try discriminate e.
    cbn [rshb] in hr. rewrite !andb_true_iff in hr. destruct hr as [[[hr1 hr2] hr3] hr4].
    injection e as e1 e2. rewrite map_app in e2. destruct (map_eq_app' _ _ _ _ e2) as (k1 & k2 & -> & h1 & h2).
    rewrite (erd_atoms k2 args ha h2).
    cbn [plainb] in hp. rewrite !andb_true_iff in hp. destruct hp as [[[_ hp2] _] _].
    assert (hk1 : k1 <> []) by (intros ->; cbn in h1; symmetry in h1; apply map_eq_nil in h1; subst ys; discriminate hp2).
    exists (tApp hx k1). split; [destruct k1; [congruence|reflexivity]|]. split.
    + cbn [rshb]. rewrite hr1, hr3. apply forallb_Forall_iff in hr4. apply Forall_app in hr4 as [h3 _].
      destruct k1; [congruence|]. cbn. exact (proj2 (forallb_Forall_iff rshb (_ :: k1)) h3).
    + cbn [erd]. now rewrite e1, h1.
  - rewrite (mkApps_tApp h args hh eq_refl) in e. cbn [erd] in e.
    destruct X as [| | | | | | | |hx zs| | | | | | | | | | | | | ]; cbn [erd] in e; try discriminate e.
    cbn [rshb] in hr. rewrite !andb_true_iff in hr. destruct hr as [[[hr1 hr2] hr3] hr4].
    injection e as e1 e2.
    rewrite (erd_atoms zs args ha e2). exists hx. split; [|split; [exact hr3|exact e1]].
    apply negb_true_iff in hr1. symmetry. exact (mkApps_tApp hx args hr1 eq_refl).
Qed.

Lemma erd_lambdas_inv X Q Z : rshb X = true -> erd X = erd (lambdas Q Z) ->
  exists QX ZX, X = lambdas QX ZX /\
    Forall2 (fun qx q => binder_name (decl_name qx) = binder_name (decl_name q) /\
      erd (decl_type qx) = erd (decl_type q) /\ rshb (decl_type qx) = true) QX Q /\
    erd ZX = erd Z /\ rshb ZX = true.
Proof.
  induction Q as [|q Q ih] in X |- *; intros hr e.
  - exists [], X. split; [reflexivity|]. split; [constructor|]. split; [exact e|exact hr].
  - cbn [lambdas fold_right] in e. fold (lambdas Q Z) in e.
    destruct X as [| | | | | |na A B| | | | | | | | | | | | | | | ]; cbn [rshb erd] in hr, e; try discriminate e.
    injection e as en eA eB. apply andb_prop in hr as [hA hB].
    destruct (ih B hB eB) as (QX & ZX & -> & h1 & h2 & h3). exists (vass na A :: QX), ZX. split; [reflexivity|].
    split; [constructor; [exact (conj en (conj eA hA))|exact h1]|]. split; [exact h2|exact h3].
Qed.

Lemma erd_tCase_inv X ci p c brs : rshb X = true -> erd X = erd (tCase ci p c brs) ->
  exists ci' p' c' brs', X = tCase ci' p' c' brs' /\ ci_ind ci' = ci_ind ci /\ ci_npar ci' = ci_npar ci /\
    erd c' = erd c /\ rshb c' = true /\
    Forall2 (fun b' b => List.length (bcontext b') = List.length (bcontext b) /\ erd (bbody b') = erd (bbody b) /\
      rshb (bbody b') = true) brs' brs.
Proof.
  intros hr e. destruct X as [| | | | | | | | | | | |ci' p' c' brs'| | | | | | | | | ]; cbn [rshb erd] in hr, e;
    try discriminate e.
  injection e as eci enp ec ebrs. apply andb_prop in hr as [hr2 hr3].
  exists ci', p', c', brs'. split; [reflexivity|]. split; [exact eci|]. split; [exact enp|].
  split; [exact ec|]. split; [exact hr2|].
  apply forallb_Forall_iff in hr3. clear -ebrs hr3. induction brs' as [|b' l' ih] in brs, ebrs, hr3 |- *;
    destruct brs as [|b l]; try discriminate ebrs; [constructor|].
  cbn [map] in ebrs. injection ebrs as eb1 eb2 el. inversion hr3; subst. constructor; [|now apply ih].
  split; [apply (f_equal (@List.length _)) in eb1; now rewrite !length_map in eb1|]. now split.
Qed.

Lemma erd_tFix_inv X d : rshb X = true -> erd X = erd (tFix [d] 0) ->
  exists d', X = tFix [d'] 0 /\ binder_name (dname d') = binder_name (dname d) /\ erd (dtype d') = erd (dtype d) /\
    erd (dbody d') = erd (dbody d) /\ rarg d' = rarg d /\ rshb (dtype d') = true /\ rshb (dbody d') = true.
Proof.
  intros hr e. destruct X as [| | | | | | | | | | | | | |mfix i| | | | | | | ]; cbn [rshb erd] in hr, e; try discriminate e.
  injection e as em ei. subst i. destruct mfix as [|d' [|]]; cbn [map] in em; try discriminate em.
  injection em as en et eb ea. cbn in hr. rewrite andb_true_r in hr. apply andb_prop in hr as [h1 h2].
  exists d'. split; [reflexivity|]. split; [exact en|]. now repeat split.
Qed.

Lemma erase_pinvert_mkApps f l : erase_pinvert (mkApps f l) = mkApps (erase_pinvert f) (map erase_pinvert l).
Proof.
  destruct l as [|x l]; [reflexivity|]. destruct f; try reflexivity. cbn [mkApps erase_pinvert]. now rewrite map_app.
Qed.

Lemma strip_casts_mkApps f l : strip_casts (mkApps f l) = mkApps (strip_casts f) (map strip_casts l).
Proof.
  destruct l as [|x l]; [reflexivity|]. destruct f; try reflexivity. cbn [mkApps strip_casts].
  now rewrite map_app, mkApps_app.
Qed.

Lemma norm_mkApps f l : norm_term (mkApps f l) = mkApps (norm_term f) (map norm_term l).
Proof.
  unfold norm_term. rewrite erase_pinvert_mkApps, strip_casts_mkApps, contract_heads_mkApps, !map_map. reflexivity.
Qed.

Lemma norm_atom a : tatom a = true -> norm_term a = a.
Proof.
  destruct a as [| | | | | | | | | | | | |p c| | | | | | | | ]; try discriminate; [reflexivity|].
  destruct c as [[|]| | | | | | | | | | | | | | | | | | | | | ]; try discriminate. reflexivity.
Qed.

Lemma norm_atoms l : forallb tatom l = true -> map norm_term l = l.
Proof.
  induction l as [|a l ih]; [reflexivity|]. cbn. intros h. apply andb_prop in h as [h1 h2]. now rewrite norm_atom, ih.
Qed.

Lemma isApp_unabstract r d t t' : isApp r = false -> unabstract r d t = Some t' -> isApp t' = isApp t.
Proof.
  intros hr. destruct t; cbn [unabstract]; try discriminate; intros h;
    repeat match type of h with context [match ?m with _ => _ end] => destruct m; try discriminate h end;
    injection h as <-; try reflexivity; exact hr.
Qed.

Lemma omap_app' {A B} (f : A -> option B) l1 l2 l1' l2' :
  omap f l1 = Some l1' -> omap f l2 = Some l2' -> omap f (l1 ++ l2)%list = Some (l1' ++ l2')%list.
Proof.
  induction l1 as [|x l1 ih] in l1' |- *; cbn [omap List.app]; [intros [= <-] h; exact h|].
  destruct (f x) as [y|]; [|discriminate]. destruct (omap f l1) as [ys|] eqn:e; [|discriminate].
  intros [= <-] h. rewrite (ih ys eq_refl h). reflexivity.
Qed.

Lemma omap_nil_inv {A B} (f : A -> option B) l : omap f l = Some [] -> l = [].
Proof. destruct l as [|x l]; [reflexivity|]. cbn. destruct (f x); [|discriminate]. destruct (omap f l); discriminate. Qed.

Lemma unabs_mkApps r d f l f' l' : isApp r = false -> unabstract r d f = Some f' -> omap (unabstract r d) l = Some l' ->
  unabstract r d (mkApps f l) = Some (mkApps f' l').
Proof.
  intros hr hf hl. destruct l as [|x l]; [cbn in hl; injection hl as <-; exact hf|].
  destruct l' as [|x' l']; [apply omap_nil_inv in hl; discriminate hl|].
  destruct (isApp f) eqn:ha.
  - destruct f as [| | | | | | | |g ys| | | | | | | | | | | | | ]; try discriminate ha. cbn [unabstract] in hf.
    destruct (unabstract r d g) as [g'|] eqn:hg; [|discriminate].
    destruct (omap (unabstract r d) ys) as [ys'|] eqn:hys; [|discriminate]. injection hf as <-.
    change (mkApps (tApp g ys) (x :: l)) with (tApp g (ys ++ x :: l)%list). cbn [unabstract]. rewrite hg.
    rewrite (omap_app' _ _ _ _ _ hys hl). reflexivity.
  - rewrite (mkApps_tApp f (x :: l) ha eq_refl). cbn [unabstract]. rewrite hf, hl.
    rewrite mkApps_tApp; [reflexivity| |reflexivity]. rewrite (isApp_unabstract r d f f' hr hf). exact ha.
Qed.

(** Atoms below the depth [D]. *)
Definition tatom_lt (D : nat) (t : term) : bool :=
  match t with tRel j => Nat.ltb j D | tProj _ (tRel 0) => Nat.ltb 0 D | _ => false end.

Lemma atom_lt_atom D a : tatom_lt D a = true -> tatom a = true.
Proof. destruct a as [| | | | | | | | | | | | |p c| | | | | | | | ]; try discriminate; [reflexivity|].
  now destruct c as [[|]| | | | | | | | | | | | | | | | | | | | | ]. Qed.

Lemma unabs_atom r D a : tatom_lt D a = true -> unabstract r D a = Some a.
Proof.
  destruct a as [j| | | | | | | | | | | | |p c| | | | | | | | ]; try discriminate; cbn [tatom_lt unabstract].
  - intros h. apply Nat.ltb_lt in h. rewrite (proj2 (Nat.eqb_neq j D) ltac:(lia)), (proj2 (Nat.ltb_lt j D) h). reflexivity.
  - destruct c as [[|]| | | | | | | | | | | | | | | | | | | | | ]; try discriminate. intros h. apply Nat.ltb_lt in h.
    cbn [unabstract].
    rewrite (proj2 (Nat.eqb_neq 0 D) ltac:(lia)), (proj2 (Nat.ltb_lt 0 D) h). reflexivity.
Qed.

Lemma unabs_atoms r D l : forallb (tatom_lt D) l = true -> omap (unabstract r D) l = Some l.
Proof.
  induction l as [|a l ih]; [reflexivity|]. cbn. intros h. apply andb_prop in h as [h1 h2].
  now rewrite unabs_atom, ih.
Qed.

Lemma abstract_atom k d a : tatom a = true -> abstract_self k d a = a.
Proof.
  destruct a as [| | | | | | | | | | | | |p c| | | | | | | | ]; try discriminate; [reflexivity|].
  destruct c as [[|]| | | | | | | | | | | | | | | | | | | | | ]; try discriminate. reflexivity.
Qed.

Lemma abstract_atoms k d l : forallb tatom l = true -> map (abstract_self k d) l = l.
Proof.
  induction l as [|a l ih]; [reflexivity|]. cbn. intros h. apply andb_prop in h as [h1 h2].
  now rewrite abstract_atom, ih.
Qed.

Lemma ab_app o D z args : forallb tatom args = true -> ab o D (mkApps z args) = mkApps (ab o D z) args.
Proof. intros h. destruct o as [[k u]|]; cbn [ab]; [|reflexivity]. now rewrite abstract_mkApps, abstract_atoms. Qed.

Lemma ab_plain o D z : plainb z = true -> plainb (ab o D z) = true.
Proof. intros h. destruct o as [[k u]|]; cbn [ab]; [exact (proj1 (abs_plain k D z h))|exact h]. Qed.

(** An application of a plain piece to atoms, annotated: its reading. *)
Lemma rd_app o D X z args : rshb X = true -> erd X = erd (ab o D (mkApps z args)) -> args <> [] ->
  forallb (tatom_lt D) args = true -> plainb z = true -> pclosed D z = true -> nobad o z = true ->
  exists hX y, norm_term X = mkApps (norm_term hX) args /\ plainb hX = true /\
    rd o D X = Some (mkApps y args) /\ plainb y = true /\ er y = er (norm_term z).
Proof.
  intros hr e hne hat hz hc hb.
  assert (ha : forallb tatom args = true).
  { apply forallb_forall. intros a ha. apply atom_lt_atom with D. exact (proj1 (forallb_forall _ _) hat a ha). }
  rewrite ab_app in e by exact ha.
  destruct (erd_mkApps_inv X (ab o D z) args hr e hne ha (ab_plain o D z hz)) as (hX & -> & hrX & heX).
  destruct (ann_plain _ _ hrX heX (ab_plain o D z hz)) as [hpX heX'].
  destruct (read_piece o D hX z hpX hz hc hb heX') as (y & hy & hpy & hey).
  assert (hn : norm_term (mkApps hX args) = mkApps (norm_term hX) args) by now rewrite norm_mkApps, norm_atoms.
  exists hX, y. split; [exact hn|]. split; [exact hpX|]. split; [|split; [exact hpy|exact hey]].
  destruct o as [[k u]|]; cbn [rd] in hy |- *.
  - rewrite hn. apply unabs_mkApps; [reflexivity|exact hy|now apply unabs_atoms].
  - injection hy as <-. now rewrite hn.
Qed.

(** *** Chains of abstractions over the body *)

(** A body under which no abstraction contracts: an elimination, or an
    application whose last argument is not the innermost variable. *)
Definition safe_body (t : term) : bool :=
  match t with
  | tCase _ _ _ _ => true
  | tApp _ args => match last args (tRel 0) with tRel 0 => false | _ => true end
  | _ => false
  end.

Lemma rels_eqb_eq_l l l' : rels_eqb l l' = true -> l = l'.
Proof.
  induction l as [|x l ih] in l' |- *; destruct l' as [|y l']; try reflexivity.
  - discriminate.
  - now destruct x.
  - destruct x; try discriminate. destruct y; try discriminate. cbn. intros h. apply andb_prop in h as [h1 h2].
    apply Nat.eqb_eq in h1. subst. f_equal. now apply ih.
Qed.

Lemma ext_list_rec_acc acc p D : ext_list_rec acc p D = (ext_list_rec [] p D ++ acc)%list.
Proof.
  induction D as [|d D ih] in acc, p |- *; [reflexivity|]. cbn [ext_list_rec].
  destruct (decl_body d); [apply ih|]. rewrite ih, (ih [tRel p]). now rewrite <- app_assoc.
Qed.

Lemma ext_list_last D : D <> [] -> Forall (fun d => decl_body d = None) D -> last (ext_list D) (tRel 0) = tRel 0.
Proof.
  destruct D as [|d D]; [congruence|]. intros _ h. inversion h as [|? ? hd _]; subst.
  unfold ext_list. cbn [ext_list_rec]. rewrite hd, ext_list_rec_acc. apply last_last.
Qed.

Lemma peel_binders_lambdas Q W : (forall na A B, W <> tLambda na A B) -> (forall na v A B, W <> tLetIn na v A B) ->
  peel_binders (lambdas Q W) = (List.rev (map (fun d => vass (decl_name d) (decl_type d)) Q), W).
Proof.
  intros h1 h2. induction Q as [|q Q ih].
  - destruct W; try reflexivity; [exfalso; eapply h1; reflexivity|exfalso; eapply h2; reflexivity].
  - cbn [lambdas fold_right peel_binders]. fold (lambdas Q W). rewrite ih. reflexivity.
Qed.

Lemma eta_head_safe Q W : Q <> [] -> safe_body W = true -> eta_head (lambdas Q W) = None.
Proof.
  intros hQ hs. unfold eta_head. rewrite peel_binders_lambdas by (intros; intros ->; discriminate hs).
  set (D := List.rev (map (fun d => vass (decl_name d) (decl_type d)) Q)).
  assert (hD : D <> []) by (unfold D; intros e; apply (f_equal (@List.rev _)) in e; rewrite rev_involutive in e;
    apply map_eq_nil in e; contradiction).
  assert (hv : Forall (fun d => decl_body d = None) D).
  { unfold D. apply Forall_forall. intros x hx. apply in_rev in hx. apply in_map_iff in hx as (d & <- & _). reflexivity. }
  destruct D as [|d D']; [congruence|].
  destruct W; try discriminate hs; [|reflexivity].
  destruct (is_head W && rels_eqb args (ext_list (d :: D'))) eqn:e; [|reflexivity].
  apply andb_prop in e as [_ e]. apply rels_eqb_eq_l in e. cbn [safe_body] in hs.
  rewrite e, ext_list_last in hs by assumption.
  discriminate hs.
Qed.

(** The reading of a chain of abstractions, the body read at its depth. *)
Fixpoint ctx_in (o : option (kername * Instance.t)) (D : nat) (ds : Env.context) : Prop :=
  match ds with
  | [] => True
  | d :: ds => plainb (decl_type d) = true /\ pclosed D (decl_type d) = true /\ nobad o (decl_type d) = true /\
      ctx_in o (S D) ds
  end.

Fixpoint abctx (o : option (kername * Instance.t)) (D : nat) (ds : Env.context) : Env.context :=
  match ds with
  | [] => []
  | d :: ds => vass (decl_name d) (ab o D (decl_type d)) :: abctx o (S D) ds
  end.

Definition ctx_out (Q ds : Env.context) : Prop :=
  Forall2 (fun q d => binder_name (decl_name q) = binder_name (decl_name d) /\ plainb (decl_type q) = true /\
    er (decl_type q) = er (norm_term (decl_type d))) Q ds.

Lemma norm_tLambda na A B : norm_term (tLambda na A B) = contract_node (tLambda na (norm_term A) (norm_term B)).
Proof. reflexivity. Qed.

Lemma rd_chain o ds : forall D X Zr (P : term -> Prop), rshb X = true ->
  erd X = erd (lambdas (abctx o D ds) Zr) -> ctx_in o D ds ->
  (forall ZX, rshb ZX = true -> erd ZX = erd Zr ->
     safe_body (norm_term ZX) = true /\ exists W, rd o (D + List.length ds) ZX = Some W /\ P W) ->
  exists QN ZX Q W, norm_term X = lambdas QN (norm_term ZX) /\ List.length QN = List.length ds /\
    safe_body (norm_term ZX) = true /\ rd o D X = Some (lambdas Q W) /\ ctx_out Q ds /\ P W.
Proof.
  induction ds as [|d ds ih]; intros D X Zr P hr e hc hZ.
  - destruct (hZ X hr e) as (hs & W & hW & hP). rewrite Nat.add_0_r in hW.
    exists [], X, [], W. split; [reflexivity|]. split; [reflexivity|]. split; [exact hs|].
    split; [exact hW|]. split; [constructor|exact hP].
  - cbn [abctx lambdas fold_right] in e. fold (lambdas (abctx o (S D) ds) Zr) in e.
    destruct X as [| | | | | |na A B| | | | | | | | | | | | | | | ]; cbn [rshb erd] in hr, e; try discriminate e.
    injection e as en eA eB. apply andb_prop in hr as [hrA hrB].
    destruct hc as (hp & hcl & hb & hc).
    destruct (ih (S D) B Zr P hrB eB hc) as (QN & ZX & Q & W & hN & hl & hs & hW & hQ & hP).
    { intros ZX hr' e'. replace (S D + List.length ds) with (D + List.length (d :: ds)) by (cbn; lia).
      exact (hZ ZX hr' e'). }
    destruct (ann_plain _ _ hrA eA (ab_plain o D _ hp)) as [hpA heA].
    destruct (read_piece o D A (decl_type d) hpA hp hcl hb heA) as (y & hy & hpy & hey).
    assert (hN' : norm_term (tLambda na A B) = tLambda na (norm_term A) (lambdas QN (norm_term ZX))).
    { rewrite norm_tLambda, hN. unfold contract_node.
      pose proof (eta_head_safe (vass na (norm_term A) :: QN) (norm_term ZX) ltac:(discriminate) hs) as eh.
      cbn [lambdas fold_right decl_name decl_type vass] in eh. fold (lambdas QN (norm_term ZX)) in eh.
      rewrite eh. reflexivity. }
    exists (vass na (norm_term A) :: QN), ZX, (vass na y :: Q), W. split; [exact hN'|].
    split; [cbn; now rewrite hl|]. split; [exact hs|]. split.
    + destruct o as [[k u]|]; cbn [rd] in hy, hW |- *.
      * rewrite hN'. cbn [unabstract]. rewrite hy. rewrite hN in hW. rewrite hW. reflexivity.
      * injection hy as <-. injection hW as hW. rewrite hN', <- hN, hW. reflexivity.
    + split; [|exact hP]. constructor; [|exact hQ]. cbn [decl_name decl_type vass]. split; [exact en|]. now split.
Qed.

(** *** Eliminations *)

Lemma norm_tCase ci p c brs : norm_term (tCase ci p c brs) =
  tCase ci {| puinst := puinst p; pparams := map norm_term (pparams p); pcontext := pcontext p;
              preturn := norm_term (preturn p); pinvert := None |} (norm_term c)
    (map (fun b => {| bcontext := bcontext b; bbody := norm_term (bbody b) |}) brs).
Proof. unfold norm_term. cbn. now rewrite !map_map. Qed.

Lemma ab_case o D ci p c brs : ab o D (tCase ci p c brs) =
  tCase ci {| puinst := puinst p; pparams := map (ab o D) (pparams p); pcontext := pcontext p;
              preturn := ab o (D + List.length (pcontext p)) (preturn p); pinvert := pinvert p |} (ab o D c)
    (map (fun b => {| bcontext := bcontext b; bbody := ab o (D + List.length (bcontext b)) (bbody b) |}) brs).
Proof.
  destruct o as [[k u]|]; cbn [ab abstract_self]; [reflexivity|]. rewrite map_id.
  destruct p; f_equal. cbn. rewrite <- (map_id brs) at 1. apply map_ext. now intros [].
Qed.

(** The elimination of the major premise, annotated: its reading. *)
Lemma rd_case o n X ci0 P0 brs0 zas : 0 < n -> rshb X = true ->
  erd X = erd (ab o n (tCase ci0 P0 (tRel 0) brs0)) ->
  Forall2 (fun b0 za => bbody b0 = mkApps (fst za) (snd za) /\ snd za <> [] /\
    forallb (tatom_lt (n + List.length (bcontext b0))) (snd za) = true /\ plainb (fst za) = true /\
    pclosed (n + List.length (bcontext b0)) (fst za) = true /\ nobad o (fst za) = true) brs0 zas ->
  safe_body (norm_term X) = true /\
  exists ci' P brsY, rd o n X = Some (tCase ci' P (tRel 0) brsY) /\
    ci_ind ci' = ci_ind ci0 /\ ci_npar ci' = ci_npar ci0 /\
    Forall2 (fun bza bq => List.length (bcontext bq) = List.length (bcontext (fst bza)) /\
      exists y, bbody bq = mkApps y (snd (snd bza)) /\ plainb y = true /\ er y = er (norm_term (fst (snd bza))))
      (combine brs0 zas) brsY.
Proof.
  intros hn0 hr e hbrs. rewrite ab_case in e.
  replace (ab o n (tRel 0)) with (tRel 0) in e by now destruct o as [[k u]|].
  destruct (erd_tCase_inv _ _ _ _ _ hr e) as (ci' & p' & c' & brs' & -> & eci & enp & ec & hrc & hb').
  rewrite (erd_atom c' (tRel 0) eq_refl ec) in *.
  (* the branches *)
  assert (hbr : exists brsY, Forall2 (fun b' bq => bcontext bq = bcontext b' /\
      rd o (n + List.length (bcontext b')) (bbody b') = Some (bbody bq)) brs' brsY /\
    Forall2 (fun bza bq => List.length (bcontext bq) = List.length (bcontext (fst bza)) /\
      exists y, bbody bq = mkApps y (snd (snd bza)) /\ plainb y = true /\ er y = er (norm_term (fst (snd bza))))
      (combine brs0 zas) brsY).
  { clear -hb' hbrs.
    revert brs0 zas hb' hbrs. induction brs' as [|b' l' ih]; intros brs0 zas hb' hbrs.
    { destruct brs0; [|inversion hb']. inversion hbrs; subst. exists []. split; constructor. }
    destruct brs0 as [|b0 l0]; [inversion hb'|]. destruct zas as [|za zs]; [inversion hbrs|].
    cbn [map] in hb'. inversion hb' as [|? ? ? ? (hl & eb & hrb) hb'']; subst. cbn [bcontext bbody] in hl, eb.
    inversion hbrs as [|? ? ? ? (e0 & hne & hat & hp & hc & hb) hbrs']; subst.
    rewrite e0, <- hl in eb.
    destruct (rd_app o (n + List.length (bcontext b')) (bbody b') (fst za) (snd za) hrb eb hne)
      as (hX & y & hN & hpX & hy & hpy & hey); [now rewrite hl|exact hp|now rewrite hl|exact hb|].
    destruct (ih l0 zs hb'' hbrs') as (brsY & h1 & h3).
    exists ({| bcontext := bcontext b'; bbody := mkApps y (snd za) |} :: brsY). split.
    - constructor; [|exact h1]. split; [reflexivity|exact hy].
    - cbn [combine]. constructor; [|exact h3]. cbn. split; [exact hl|]. now exists y. }
  destruct hbr as (brsY & hbY & hcomb).
  split; [rewrite norm_tCase; reflexivity|].
  exists ci', {| puinst := puinst p'; pparams := map norm_term (pparams p'); pcontext := pcontext p';
                 preturn := norm_term (preturn p'); pinvert := None |}, brsY.
  split; [|split; [exact eci|split; [exact enp|exact hcomb]]].
  destruct o as [[k u]|]; cbn [rd]; rewrite norm_tCase.
  - assert (hbs : omap (fun b => match unabstract (tConst k u) (n + List.length (bcontext b)) (bbody b) with
        | Some body => Some {| bcontext := bcontext b; bbody := body |} | None => None end)
      (map (fun b => {| bcontext := bcontext b; bbody := norm_term (bbody b) |}) brs') = Some brsY).
    { clear -hbY. induction hbY as [|b' bq l l' [e1 e2] _ ih]; [reflexivity|]. cbn [map omap bcontext bbody].
      cbn [rd] in e2. rewrite e2, ih. destruct bq. cbn in e1 |- *. now rewrite e1. }
    cbn [unabstract]. rewrite (unabs_atom _ n (tRel 0) (proj2 (Nat.ltb_lt 0 n) hn0)). cbn [norm_term].
    rewrite hbs. reflexivity.
  - f_equal. f_equal. clear -hbY. induction hbY as [|b' bq l l' [e1 e2] _ ih]; [reflexivity|]. cbn [map].
    cbn [rd] in e2. injection e2 as e2. rewrite ih. destruct bq. cbn in e1, e2 |- *. now rewrite e1, e2.
Qed.

(** *** Closed bodies *)

Lemma pclosed_mono t : plainb t = true -> forall d d', d <= d' -> pclosed d t = true -> pclosed d' t = true.
Proof.
  revert t. apply (plain_ind (fun t => forall d d', d <= d' -> pclosed d t = true -> pclosed d' t = true));
    try (intros; assumption).
  - intros n d d' hd h. cbn in h |- *. apply Nat.ltb_lt in h. apply Nat.ltb_lt. lia.
  - intros f xs _ _ _ _ ihf ihxs d d' hd h. cbn [pclosed] in h |- *. apply andb_prop in h as [h1 h2].
    rewrite (ihf d d' hd h1). cbn. apply forallb_forall. intros x hx.
    exact (proj1 (Forall_forall _ _) ihxs x hx d d' hd (proj1 (forallb_forall _ _) h2 x hx)).
  - intros na a b _ _ iha ihb d d' hd h. cbn in h |- *. apply andb_prop in h as [h1 h2].
    now rewrite (iha d d' hd h1), (ihb (S d) (S d') ltac:(lia) h2).
  - intros na a b _ _ iha ihb d d' hd h. cbn in h |- *. apply andb_prop in h as [h1 h2].
    now rewrite (iha d d' hd h1), (ihb (S d) (S d') ltac:(lia) h2).
  - intros na v a b _ _ _ ihv iha ihb d d' hd h. cbn in h |- *. rewrite !andb_true_iff in h. destruct h as [[h1 h2] h3].
    now rewrite (ihv d d' hd h1), (iha d d' hd h2), (ihb (S d) (S d') ltac:(lia) h3).
Qed.

Lemma lift_plain n t : plainb t = true -> forall d, pclosed d t = true -> lift n d t = t.
Proof.
  revert t. apply (plain_ind (fun t => forall d, pclosed d t = true -> lift n d t = t)); try reflexivity.
  - intros i d h. cbn in h |- *. apply Nat.ltb_lt in h. now rewrite (proj2 (Nat.leb_gt d i) h).
  - intros f xs _ _ _ _ ihf ihxs d h. cbn [pclosed] in h. apply andb_prop in h as [h1 h2]. cbn [lift].
    rewrite (ihf d h1). f_equal. rewrite <- (map_id xs) at 2. apply map_ext_in. intros x hx.
    exact (proj1 (Forall_forall _ _) ihxs x hx d (proj1 (forallb_forall _ _) h2 x hx)).
  - intros na a b _ _ iha ihb d h. cbn in h |- *. apply andb_prop in h as [h1 h2]. now rewrite (iha d h1), (ihb (S d) h2).
  - intros na a b _ _ iha ihb d h. cbn in h |- *. apply andb_prop in h as [h1 h2]. now rewrite (iha d h1), (ihb (S d) h2).
  - intros na v a b _ _ _ ihv iha ihb d h. cbn in h |- *. rewrite !andb_true_iff in h. destruct h as [[h1 h2] h3].
    now rewrite (ihv d h1), (iha d h2), (ihb (S d) h3).
Qed.

Lemma lift_atom n D a : tatom_lt D a = true -> lift n D a = a.
Proof.
  destruct a as [j| | | | | | | | | | | | |p c| | | | | | | | ]; try discriminate; cbn [tatom_lt lift].
  - intros h. apply Nat.ltb_lt in h. now rewrite (proj2 (Nat.leb_gt D j) h).
  - destruct c as [[|]| | | | | | | | | | | | | | | | | | | | | ]; try discriminate. intros h. apply Nat.ltb_lt in h.
    cbn [lift]. now rewrite (proj2 (Nat.leb_gt D 0) h).
Qed.

Lemma lift_atoms n D l : forallb (tatom_lt D) l = true -> map (lift n D) l = l.
Proof.
  induction l as [|a l ih]; [reflexivity|]. cbn. intros h. apply andb_prop in h as [h1 h2]. now rewrite lift_atom, ih.
Qed.

Lemma lift_mkApps n k f l : lift n k (mkApps f l) = mkApps (lift n k f) (map (lift n k) l).
Proof.
  destruct l as [|x l]; [reflexivity|]. destruct f; try reflexivity. cbn [mkApps lift]. now rewrite map_app.
Qed.


Lemma ab_lambdas o D Q Z : ab o D (lambdas Q Z) = lambdas (abctx o D Q) (ab o (D + List.length Q) Z).
Proof.
  induction Q as [|q Q ih] in D |- *.
  - cbn. now rewrite Nat.add_0_r.
  - cbn [lambdas fold_right abctx List.length]. fold (lambdas Q Z).
    fold (lambdas (abctx o (S D) Q) (ab o (D + S (List.length Q)) Z)).
    replace (D + S (List.length Q)) with (S D + List.length Q) by lia. rewrite <- ih.
    destruct o as [[k u]|]; reflexivity.
Qed.

Definition last_not_rel0 (args : list term) : bool :=
  match last args (tRel 0) with tRel 0 => false | _ => true end.

Lemma safe_mkApps y args : args <> [] -> last_not_rel0 args = true -> safe_body (mkApps y args) = true.
Proof.
  intros hne hl. unfold last_not_rel0 in hl. destruct (isApp y) eqn:ha.
  - destruct y as [| | | | | | | |h ys| | | | | | | | | | | | | ]; try discriminate ha. destruct args as [|a args]; [congruence|].
    cbn [mkApps safe_body]. rewrite last_app by discriminate. exact hl.
  - rewrite mkApps_tApp; [exact hl|exact ha|now destruct args].
Qed.

(** The two forms of the body under the abstractions, read. *)
Definition case_read (ci0 : case_info) (brs0 : list (branch term)) (zas : list (term * list term)) (W : term) :
    Prop :=
  exists ci' P brsY, W = tCase ci' P (tRel 0) brsY /\ ci_ind ci' = ci_ind ci0 /\ ci_npar ci' = ci_npar ci0 /\
    Forall2 (fun bza bq => List.length (bcontext bq) = List.length (bcontext (fst bza)) /\
      exists y, bbody bq = mkApps y (snd (snd bza)) /\ plainb y = true /\ er y = er (norm_term (fst (snd bza))))
      (combine brs0 zas) brsY.

Definition single_read (z : term) (args : list term) (W : term) : Prop :=
  exists y, W = mkApps y args /\ plainb y = true /\ er y = er (norm_term z).

Lemma rd_body_case o ds X ci0 P0 brs0 zas : 0 < List.length ds -> rshb X = true ->
  erd X = erd (ab o 0 (lambdas ds (tCase ci0 P0 (tRel 0) brs0))) -> ctx_in o 0 ds ->
  Forall2 (fun b0 za => bbody b0 = mkApps (fst za) (snd za) /\ snd za <> [] /\
    forallb (tatom_lt (List.length ds + List.length (bcontext b0))) (snd za) = true /\ plainb (fst za) = true /\
    pclosed (List.length ds + List.length (bcontext b0)) (fst za) = true /\ nobad o (fst za) = true) brs0 zas ->
  exists Q W, rd o 0 X = Some (lambdas Q W) /\ ctx_out Q ds /\ case_read ci0 brs0 zas W.
Proof.
  intros hn hr e hc hbrs. rewrite ab_lambdas in e.
  destruct (rd_chain o ds 0 X _ (case_read ci0 brs0 zas) hr e hc) as (QN & ZX & Q & W & _ & _ & _ & hW & hQ & hP).
  - intros ZX hr' e'. cbn [Nat.add].
    destruct (rd_case o (List.length ds) ZX ci0 P0 brs0 zas hn hr' e' hbrs) as [hs h].
    split; [exact hs|]. destruct h as (ci' & P & brsY & h1 & h2). eexists. split; [exact h1|].
    now exists ci', P, brsY.
  - now exists Q, W.
Qed.

Lemma rd_body_single o ds X z args : rshb X = true ->
  erd X = erd (ab o 0 (lambdas ds (mkApps z args))) -> ctx_in o 0 ds -> args <> [] ->
  forallb (tatom_lt (List.length ds)) args = true -> last_not_rel0 args = true -> plainb z = true ->
  pclosed (List.length ds) z = true -> nobad o z = true ->
  exists Q W, rd o 0 X = Some (lambdas Q W) /\ ctx_out Q ds /\ single_read z args W.
Proof.
  intros hr e hc hne hat hl hz hcl hb. rewrite ab_lambdas in e.
  destruct (rd_chain o ds 0 X _ (single_read z args) hr e hc) as (QN & ZX & Q & W & _ & _ & _ & hW & hQ & hP).
  - intros ZX hr' e'. cbn [Nat.add].
    destruct (rd_app o (List.length ds) ZX z args hr' e' hne hat hz hcl hb) as (hX & y & hN & hpX & hy & hpy & hey).
    split; [rewrite hN; now apply safe_mkApps|]. exists (mkApps y args). split; [exact hy|]. now exists y.
  - now exists Q, W.
Qed.

(** ** What admissibility gives for a recursor *)

(** The domain of the [n]-th product of [e]. *)
Fixpoint pi_dom (n : nat) (e : xexpr) {struct e} : option xexpr :=
  match e with
  | XPi _ a b => match n with 0 => Some a | S n => pi_dom n b end
  | _ => None
  end.

(** The position of the major premise among the products of the type of
    [r], after the parameters, the motive, the minor premises and the
    indices. *)
Definition major_index (r : xrec) : nat := xrec_nparams r + 1 + xrec_nminors r + xrec_nindices r.

(** What the proof needs of a recursor [r] of [i], beyond its typing:
    its type and rules are closed, and the major premise (the last
    product of its type) is [i] at [i]'s own universes. *)
Definition rec_shape (i : xind) (r : xrec) : Prop :=
  xclosed 0 (xrec_type r) = true /\ Forall (fun q => xclosed 0 (xru_rhs q) = true) (xrec_rules r) /\
  exists d, pi_dom (major_index r) (xrec_type r) = Some d /\
    fst (deapp_x d []) = XConst (xi_name i) (map LvParam (xi_univs i)).

(** *** The major premise of a recursor *)

Lemma deapp_mkApps_fst f l : fst (deapp (mkApps f l)) = fst (deapp f).
Proof.
  destruct l as [|x l]; [reflexivity|]. destruct f; try reflexivity. cbn [mkApps deapp].
  destruct (deapp f) as [h ys]. reflexivity.
Qed.

Lemma deapp_tr syms env e : forall acc t, tr syms env e = IOk t ->
  exists th, tr syms env (fst (deapp_x e acc)) = IOk th /\ fst (deapp t) = fst (deapp th).
Proof.
  induction e; intros acc t h; cbn [deapp_x fst]; try (exists t; split; [exact h|reflexivity]).
  cbn [tr] in h. destruct (tr syms env e2) as [ta| |]; cbn [ibind] in h; try discriminate.
  destruct (tr syms env e1) as [tf| |] eqn:hf; cbn [ibind] in h; try discriminate. injection h as <-.
  destruct (IHe1 (e2 :: acc) tf eq_refl) as (th & h1 & h2). exists th. split; [exact h1|].
  rewrite <- h2. exact (deapp_mkApps_fst tf [ta]).
Qed.

Lemma tr_pi_dom syms env e : forall j d t, tr syms env e = IOk t -> pi_dom j e = Some d ->
  exists dd, nth_error (fst (products t)) j = Some dd /\ tr syms env d = IOk (decl_type dd).
Proof.
  induction e; intros j d t h hd; cbn [pi_dom] in hd; try discriminate hd.
  cbn [tr] in h. destruct (tr syms env e2) as [tb| |] eqn:hb; cbn [ibind] in h; try discriminate.
  destruct (tr syms env e1) as [ta| |] eqn:ha; cbn [ibind] in h; try discriminate. injection h as <-.
  cbn [products]. destruct (products tb) as [ds c] eqn:hp. cbn [fst].
  destruct j as [|j].
  - injection hd as <-. exists (vass (binder n) ta). split; [reflexivity|exact ha].
  - destruct (IHe2 j d tb eq_refl hd) as (dd & h1 & h2). rewrite hp in h1. exists dd. split; [exact h1|exact h2].
Qed.

Lemma products_erase t : products (er t) = (map er_decl (fst (products t)), er (snd (products t))).
Proof.
  induction t; cbn [erase_relevance products fst snd map]; try reflexivity.
  rewrite IHt2. destruct (products t2) as [ds c]. reflexivity.
Qed.

Lemma deapp_erase t : fst (deapp (er t)) = er (fst (deapp t)).
Proof.
  induction t; cbn [erase_relevance deapp]; try reflexivity.
  destruct (deapp (er t)) as [h ys] eqn:e1. destruct (deapp t) as [h' ys'] eqn:e2. cbn in IHt |- *. exact IHt.
Qed.

Lemma er_ind_inv x ii u : er x = tInd ii u -> x = tInd ii u.
Proof. destruct x; cbn; try discriminate; intros [= -> ->]; reflexivity. Qed.

Lemma deapp_contract x : plainb x = true -> is_head (fst (deapp x)) = true ->
  fst (deapp (contract_heads x)) = fst (deapp x).
Proof.
  intros hp hh. destruct x; cbn [plainb] in hp; try discriminate hp; cbn [deapp fst] in hh |- *; try reflexivity;
    try discriminate hh.
  rewrite !andb_true_iff in hp. destruct hp as [[[h1 _] h3] _].
  destruct x; try discriminate h1; cbn [deapp fst] in hh |- *; try discriminate hh;
    cbn [contract_heads]; rewrite deapp_mkApps_fst; reflexivity.
Qed.

Lemma refs_head (P : kername -> Prop) t ii u : Forall P (term_refs t) -> fst (deapp t) = tInd ii u -> P (inductive_mind ii).
Proof.
  induction t; intros h e; cbn [deapp fst] in e; try discriminate e.
  - destruct (deapp t) as [hd ys] eqn:et in e. cbn in e. cbn [term_refs] in h. apply Forall_app in h as [h1 _].
    apply IHt; [exact h1|]. now rewrite et.
  - injection e as -> ->. cbn in h. now inversion h.
Qed.

Lemma imap_level_params env ns ius : Forall2 (fun n u => uassoc n env = Some u) ns ius ->
  imap (level env) (map LvParam ns) = IOk ius.
Proof.
  induction 1 as [|n u ns ius hu _ ih]; [reflexivity|]. cbn [map imap level]. rewrite hu. cbn. now rewrite ih.
Qed.

Lemma peel_lambdas_lambdas Q W : peel_lambdas (List.length Q) (lambdas Q W) =
  Some (map (fun d => vass (decl_name d) (decl_type d)) Q, W).
Proof.
  induction Q as [|q Q ih]; [reflexivity|]. cbn [List.length peel_lambdas lambdas fold_right]. fold (lambdas Q W).
  rewrite ih. reflexivity.
Qed.

Lemma norm_tFix d : norm_term (tFix [d] 0) = tFix [map_def norm_term norm_term d] 0.
Proof. reflexivity. Qed.

Lemma tatom_exportable a : tatom a = true -> exportable a = true.
Proof.
  destruct a as [| | | | | | | | | | | | |p c| | | | | | | | ]; try discriminate; [reflexivity|].
  destruct c as [[|]| | | | | | | | | | | | | | | | | | | | | ]; try discriminate. reflexivity.
Qed.

Lemma ugen_instance ns m pos idx :
  instance_of (map snd (fst (fst (ugen ns m pos idx)))) =
  IOk (map (fun i => Universe.of_level (Level.lvar i)) (seq idx (List.length (unmasked_from ns m pos)))).
Proof.
  induction ns as [|n ns ih] in pos, idx |- *; [reflexivity|]. cbn [ugen unmasked_from].
  destruct (N.testbit m (N.of_nat pos)).
  - specialize (ih (S pos) idx). destruct (ugen ns m (S pos) idx) as [[e nm] k]. exact ih.
  - specialize (ih (S pos) (S idx)). destruct (ugen ns m (S pos) (S idx)) as [[e nm] k]. cbn in ih |- *.
    now rewrite ih.
Qed.

Lemma own_instance_uctx ns m env uctx own : universe_context ns m = IOk (env, uctx) ->
  instance_of (map snd env) = IOk own -> own_instance_of (canon_univdecl uctx) = own.
Proof.
  intros hu ho. destruct (uctx_at _ _ _ _ hu) as (cs & -> & _ & ->). rewrite ugen_instance in ho. injection ho as <-.
  cbn. rewrite length_map, unmasked_at_from. reflexivity.
Qed.

(** *** Closed bodies, lifted *)

Lemma lift_ctx_in o n D Q Z : ctx_in o D Q -> lift n D (lambdas Q Z) = lambdas Q (lift n (D + List.length Q) Z).
Proof.
  induction Q as [|q Q ih] in D |- *; intros hc; [cbn; now rewrite Nat.add_0_r|].
  destruct hc as (hp & hcl & _ & hc). cbn [lambdas fold_right lift]. fold (lambdas Q Z).
  rewrite (lift_plain n _ hp D hcl), (ih (S D) hc). cbn [List.length]. now rewrite Nat.add_succ_r.
Qed.

Lemma lift_app_body n D z args : plainb z = true -> pclosed D z = true -> forallb (tatom_lt D) args = true ->
  lift n D (mkApps z args) = mkApps z args.
Proof. intros hp hc ha. now rewrite lift_mkApps, (lift_plain n z hp D hc), lift_atoms. Qed.

Lemma vars_lt c t : c <= t -> forallb (fun x => match x with tRel i => Nat.ltb i t | _ => false end) (vars c t) = true.
Proof.
  intros h. unfold vars, list_init. apply forallb_forall. intros x hx. apply in_map_iff in hx as (j & <- & hj).
  apply in_seq in hj. apply Nat.ltb_lt. lia.
Qed.

Lemma lift_case_body n D ci P brs zas : 0 < D ->
  Forall2 (fun b0 za => bbody b0 = mkApps (fst za) (snd za) /\
    forallb (tatom_lt (D + List.length (bcontext b0))) (snd za) = true /\
    plainb (fst za) = true /\ pclosed (D + List.length (bcontext b0)) (fst za) = true) brs zas ->
  exists P', lift n D (tCase ci P (tRel 0) brs) = tCase ci P' (tRel 0) brs.
Proof.
  intros hD hbrs. cbn [lift]. eexists. f_equal.
  - cbn. now rewrite (proj2 (Nat.leb_gt D 0) hD).
  - induction hbrs as [|b0 za l zs (e & ha & hp & hc) _ ih]; [reflexivity|]. cbn [map]. rewrite ih. f_equal.
    destruct b0 as [bctx body]. unfold map_branch. cbn in *. f_equal. rewrite e, Nat.add_comm.
    exact (lift_app_body n _ _ _ hp hc ha).
Qed.

(** *** Substitution of the fields *)

Lemma subst_mkApps s k f l : subst s k (mkApps f l) = mkApps (subst s k f) (map (subst s k) l).
Proof.
  destruct l as [|x l]; [reflexivity|]. destruct f; try reflexivity. cbn [mkApps subst].
  now rewrite map_app, mkApps_app.
Qed.

Lemma subst_plain s t : plainb t = true -> forall d, pclosed d t = true -> subst s d t = t.
Proof.
  revert t. apply (plain_ind (fun t => forall d, pclosed d t = true -> subst s d t = t)); try reflexivity.
  - intros i d h. cbn in h |- *. apply Nat.ltb_lt in h. now rewrite (proj2 (Nat.leb_gt d i) h).
  - intros f xs hf hxs _ _ ihf ihxs d h. cbn [pclosed] in h. apply andb_prop in h as [h1 h2]. cbn [subst].
    rewrite (ihf d h1). replace (map (subst s d) xs) with xs; [exact (app_not_app f xs hf hxs)|].
    symmetry. rewrite <- (map_id xs) at 2. apply map_ext_in. intros x hx.
    exact (proj1 (Forall_forall _ _) ihxs x hx d (proj1 (forallb_forall _ _) h2 x hx)).
  - intros na a b _ _ iha ihb d h. cbn in h |- *. apply andb_prop in h as [h1 h2]. now rewrite (iha d h1), (ihb (S d) h2).
  - intros na a b _ _ iha ihb d h. cbn in h |- *. apply andb_prop in h as [h1 h2]. now rewrite (iha d h1), (ihb (S d) h2).
  - intros na v a b _ _ _ ihv iha ihb d h. cbn in h |- *. rewrite !andb_true_iff in h. destruct h as [[h1 h2] h3].
    now rewrite (ihv d h1), (iha d h2), (ihb (S d) h3).
Qed.

Lemma lift0_fields fs : Forall (fun x => tatom x = true) fs -> map (lift0 0) fs = fs.
Proof.
  induction 1 as [|x l hx _ ih]; [reflexivity|]. cbn [map]. rewrite ih. f_equal.
  destruct x as [| | | | | | | | | | | | |p c| | | | | | | | ]; try discriminate hx; [reflexivity|].
  destruct c as [[|]| | | | | | | | | | | | | | | | | | | | | ]; try discriminate hx. reflexivity.
Qed.

Lemma subst_vars_rev fs : Forall (fun x => tatom x = true) fs ->
  map (subst0 (List.rev fs)) (vars (List.length fs) (List.length fs)) = fs.
Proof.
  intros ha. apply nth_error_ext. intros j. unfold vars, list_init. rewrite !nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec j (List.length fs)) as [hj|hj].
  - cbn [option_map]. unfold subst0, LeanQuotient.rel. cbn [subst Nat.leb]. rewrite Nat.sub_0_r.
    replace (nth_error (List.rev fs) (List.length fs - 1 - (0 + j))) with (nth_error fs j).
    2:{ rewrite nth_error_rev by exact hj. f_equal. lia. }
    destruct (nth_error fs j) as [x|] eqn:hx; [|apply nth_error_None in hx; lia].
    f_equal. apply nth_error_In in hx. pose proof (proj1 (Forall_forall _ _) ha x hx) as hx'.
    destruct x as [| | | | | | | | | | | | |p c| | | | | | | | ]; try discriminate hx'; [reflexivity|].
    destruct c as [[|]| | | | | | | | | | | | | | | | | | | | | ]; try discriminate hx'. reflexivity.
  - symmetry. apply nth_error_None. exact hj.
Qed.

(** The body of the eta-record and indexed forms, after the substitution
    of the fields ([rec_body]). *)
Lemma subst_fields rhs fs prefix total : plainb rhs = true -> pclosed 0 rhs = true ->
  Forall (fun x => tatom x = true) fs ->
  subst0 (List.rev fs) (mkApps rhs (map (lift0 (List.length fs)) (vars prefix total) ++
    vars (List.length fs) (List.length fs))%list) = mkApps rhs (vars prefix total ++ fs)%list.
Proof.
  intros hp hc ha. unfold subst0. rewrite subst_mkApps, (subst_plain _ rhs hp 0 hc), map_app. f_equal. f_equal.
  - unfold vars, list_init. rewrite !map_map. apply map_ext_in. intros j hj. apply in_seq in hj.
    unfold LeanQuotient.rel, lift0. cbn [lift subst]. replace (Nat.leb 0 (total - 1 - j)) with true by reflexivity.
    replace (Nat.leb 0 (List.length fs + (total - 1 - j))) with true by reflexivity.
    rewrite (proj2 (nth_error_None (List.rev fs) (List.length fs + (total - 1 - j) - 0))) by (rewrite List.length_rev; lia).
    f_equal. rewrite List.length_rev. lia.
  - exact (subst_vars_rev fs ha).
Qed.

Lemma bad_lambdas k u Q Z : bad_self_reference k u (lambdas Q Z) = false ->
  Forall (fun d => bad_self_reference k u (decl_type d) = false) Q /\ bad_self_reference k u Z = false.
Proof.
  induction Q as [|q Q ih]; intros h; [split; [constructor|exact h]|]. cbn [lambdas fold_right bad_self_reference] in h.
  fold (lambdas Q Z) in h. apply orb_false_iff in h as [h1 h2]. destruct (ih h2) as [h3 h4].
  split; [constructor; [exact h1|exact h3]|exact h4].
Qed.

Lemma bad_case_branches k u ci p c brs : bad_self_reference k u (tCase ci p c brs) = false ->
  Forall (fun b => bad_self_reference k u (bbody b) = false) brs.
Proof.
  cbn [bad_self_reference]. intros h. apply orb_false_iff in h as [_ h]. now apply existsb_false in h.
Qed.

Lemma bad_mkApps_head k u f l : bad_self_reference k u (mkApps f l) = false -> bad_self_reference k u f = false.
Proof. rewrite bad_mkApps. intros h. now apply orb_false_iff in h as [h _]. Qed.

Lemma ctx_in_products o t D : plainb t = true -> pclosed D t = true -> nobad o t = true ->
  ctx_in o D (fst (products t)).
Proof.
  induction t in D |- *; intros hp hc hb; cbn [products fst]; try exact I.
  cbn [plainb pclosed] in hp, hc. apply andb_prop in hp as [hp1 hp2]. apply andb_prop in hc as [hc1 hc2].
  assert (hb' : nobad o t1 = true /\ nobad o t2 = true).
  { destruct o as [[k u]|]; cbn [nobad bad_self_reference] in hb |- *; [|split; reflexivity].
    apply negb_true_iff, orb_false_iff in hb as [h1 h2]. now rewrite h1, h2. }
  destruct hb' as [hb1 hb2]. specialize (IHt2 (S D) hp2 hc2 hb2).
  destruct (products t2) as [ds c] eqn:hpr. cbn [fst ctx_in decl_type vass] in IHt2 |- *.
  split; [exact hp1|]. split; [exact hc1|]. split; [exact hb1|exact IHt2].
Qed.

Lemma nobad_of o t : (forall k u, o = Some (k, u) -> bad_self_reference k u t = false) -> nobad o t = true.
Proof. intros h. destruct o as [[k u]|]; cbn; [now rewrite (h k u eq_refl)|reflexivity]. Qed.

Lemma order_rules_nth ctors rules out : order_rules ctors rules = Some out ->
  Forall2 (fun c o => filter (fun r => name_eqb (xru_ctor r) c) rules = [o]) ctors out.
Proof.
  unfold order_rules. destruct (negb _); [discriminate|]. intros h. apply omap_Forall2 in h.
  eapply Forall2_impl; [exact h|]. intros c o h'. cbv beta in h' |- *. revert h'.
  destruct (filter (fun r => name_eqb (xru_ctor r) c) rules) as [|x [|]]; intros h'; try discriminate h'.
  now injection h' as ->.
Qed.

Lemma filter_singleton_in {A} (f : A -> bool) l x y : filter f l = [x] -> In y l -> f y = true -> y = x.
Proof.
  intros h hy hf. assert (hin : In y (filter f l)) by (apply filter_In; now split). rewrite h in hin.
  now destruct hin as [<-|[]].
Qed.

Lemma NoDup_map_name_key l : NoDup l -> NoDup (map name_key l).
Proof.
  induction 1 as [|x l hx _ ih]; cbn; constructor; [|exact ih].
  intros h. apply in_map_iff in h as (y & e & hy). apply name_key_inj in e. subst y. contradiction.
Qed.

Lemma names_of_canon ds xs : canon_x ds = Some xs -> NoDup (map name_key (all_names ds)).
Proof.
  intros h. pose proof (canon_x_cnames _ _ h) as hn. rewrite <- (map_map canon_name name_key) in hn.
  apply NoDup_map_inv in hn. apply NoDup_map_inv in hn. now apply NoDup_map_name_key.
Qed.

Lemma ctx_in_types o t D : plainb t = true -> pclosed D t = true ->
  Forall (fun d => nobad o (decl_type d) = true) (fst (products t)) -> ctx_in o D (fst (products t)).
Proof.
  induction t in D |- *; intros hp hc hb; cbn [products fst] in hb |- *; try exact I.
  cbn [plainb pclosed] in hp, hc. apply andb_prop in hp as [hp1 hp2]. apply andb_prop in hc as [hc1 hc2].
  destruct (products t2) as [ds c] eqn:hpr. cbn [fst ctx_in decl_type vass] in hb, IHt2 |- *.
  inversion hb as [|? ? hb1 hb2]; subst. split; [exact hp1|]. split; [exact hc1|]. split; [exact hb1|].
  apply IHt2; [exact hp2|exact hc2|exact hb2].
Qed.

Lemma vars_tatom_lt c t D : c <= t -> t <= D -> forallb (tatom_lt D) (vars c t) = true.
Proof.
  intros h1 h2. unfold vars, list_init. apply forallb_forall. intros x hx. apply in_map_iff in hx as (j & <- & hj).
  apply in_seq in hj. cbn. apply Nat.ltb_lt. lia.
Qed.

Lemma lift_vars_tatom_lt nf c t D : c <= t -> t + nf <= D ->
  forallb (tatom_lt D) (map (lift0 nf) (vars c t)) = true.
Proof.
  intros h1 h2. unfold vars, list_init. rewrite map_map. apply forallb_forall. intros x hx.
  apply in_map_iff in hx as (j & <- & hj). apply in_seq in hj. cbn. apply Nat.ltb_lt. lia.
Qed.

(** The arguments of a branch: the variables of the prefix lifted over the
    fields, then the fields. *)
Lemma branch_args_ok prefix total nf : 0 < prefix -> prefix <= total ->
  let args := (map (lift0 nf) (vars prefix total) ++ vars nf nf)%list in
  args <> [] /\ forallb (tatom_lt (total + nf)) args = true.
Proof.
  intros hp ht args. split.
  - unfold args, vars, list_init. destruct prefix; [lia|]. cbn. discriminate.
  - unfold args. rewrite forallb_app. apply andb_true_intro. split.
    + apply lift_vars_tatom_lt; lia.
    + apply vars_tatom_lt; lia.
Qed.

Lemma indexed_fields_bound cd nf prefix total ni fs : LeanBack.indexed_fields cd nf prefix total ni = Some fs ->
  List.length fs = nf /\ Forall (fun x => exists j, x = tRel (total - 1 - prefix - j) /\ j < ni) fs.
Proof.
  unfold LeanBack.indexed_fields. destruct imap as [l| |] eqn:hl; try discriminate. intros hfs.
  assert (gen : forall js l, imap (fun j => find_rel (nf - 1 - j) (list_init ni (fun j => LeanQuotient.rel (total - 1 -
    prefix - j)))
      (Env.cstr_indices cd) 0) js = IOk l ->
    List.length l = List.length js /\
    Forall (fun o => forall x, o = Some x -> exists j, x = tRel (total - 1 - prefix - j) /\ j < ni) l).
  { intros js. induction js as [|j js ih]; intros l0; cbn [imap].
    - intros [= <-]. split; [reflexivity|constructor].
    - destruct (find_rel _ _ _ _) as [o| |] eqn:ho; cbn [ibind]; try discriminate.
      destruct (imap _ js) as [l'| |]; cbn [ibind]; try discriminate. intros [= <-].
      destruct (ih l' eq_refl) as [h1 h2]. split; [cbn; now rewrite h1|]. constructor; [|exact h2].
      intros x ->. apply find_rel_in in ho. unfold list_init in ho. apply in_map_iff in ho as (j' & <- & hj').
      apply in_seq in hj'. exists j'. split; [reflexivity|lia]. }
  destruct (gen _ _ hl) as [hlen hl']. rewrite length_seq in hlen. clear hl gen.
  assert (ha : forall (l : list (option term)) (fs : list term), all_some l = Some fs ->
    Forall2 (fun o x => o = Some x) l fs).
  { intros l0. induction l0 as [|o l0 ih]; intros fs0; cbn [all_some]; [intros [= <-]; constructor|].
    destruct o as [x|]; [|discriminate]. destruct (all_some l0) as [fs'|] eqn:e; cbn; [|discriminate].
    intros [= <-]. constructor; [reflexivity|now apply ih]. }
  pose proof (ha _ _ hfs) as h2. split; [rewrite <- (Forall2_length h2); exact hlen|].
  clear -h2 hl'. induction h2 as [|o x l fs e _ ih]; [constructor|]. inversion hl'; subst. constructor; [|now apply ih].
  match goal with h : forall x, Some _ = Some x -> _ |- _ => exact (h x eq_refl) end.
Qed.

Lemma deapp_snd_erase t : snd (deapp (er t)) = map er (snd (deapp t)).
Proof.
  induction t; cbn [erase_relevance deapp]; try reflexivity.
  destruct (deapp (er t)) as [h ys] eqn:e1. destruct (deapp t) as [h' ys'] eqn:e2. cbn in IHt |- *.
  rewrite IHt, map_app. reflexivity.
Qed.

Lemma is_rel_erase j x : is_rel j (er x) = is_rel j x.
Proof. now destruct x. Qed.

(** The indices of two constructor types equal up to relevance. *)
Lemma indices_erase t t' : er t = er t' ->
  Forall2 (fun a a' => forall j, is_rel j a = is_rel j a') (snd (deapp (snd (products t)))) (snd (deapp (snd
    (products t')))).
Proof.
  intros e. apply (f_equal (fun t => snd (deapp (snd (products t))))) in e. rewrite !products_erase in e. cbn [snd] in e.
  rewrite !deapp_snd_erase in e. revert e. generalize (snd (deapp (snd (products t)))) as l.
  generalize (snd (deapp (snd (products t')))) as l'. intros l' l. revert l'.
  induction l as [|a l ih]; intros [|a' l'] e; try discriminate; [constructor|]. injection e as e1 e2.
  constructor; [|now apply ih]. intros j. now rewrite <- is_rel_erase, e1, is_rel_erase.
Qed.

Lemma find_rel_ext target indices ts ts' k : Forall2 (fun a a' => is_rel target a = is_rel target a') ts ts' ->
  find_rel target indices ts k = find_rel target indices ts' k.
Proof.
  intros h. induction h as [|a a' l l' e _ ih] in k |- *; [reflexivity|]. cbn [find_rel]. rewrite e.
  destruct (is_rel target a'); [reflexivity|apply ih].
Qed.

Lemma imap_ext_in {A B} (f g : A -> ires B) l : (forall x, In x l -> f x = g x) -> imap f l = imap g l.
Proof.
  induction l as [|x l ih]; intros h; [reflexivity|]. cbn [imap]. rewrite (h x (or_introl eq_refl)), ih; [reflexivity|].
  intros y hy. apply h. now right.
Qed.

Lemma indexed_fields_ext cd cd' nf prefix total ni :
  Forall2 (fun a a' => forall j, j < nf -> is_rel j a = is_rel j a') (Env.cstr_indices cd) (Env.cstr_indices cd') ->
  LeanBack.indexed_fields cd nf prefix total ni = LeanBack.indexed_fields cd' nf prefix total ni.
Proof.
  intros h. unfold LeanBack.indexed_fields. rewrite (imap_ext_in _ (fun j => find_rel (nf - 1 - j)
    (list_init ni (fun j => LeanQuotient.rel (total - 1 - prefix - j))) (Env.cstr_indices cd') 0)); [reflexivity|].
  intros j hj. apply in_seq in hj. apply find_rel_ext. eapply Forall2_impl; [exact h|]. intros a a' ha. apply ha. lia.
Qed.

Lemma term_refs_mkApps f l : term_refs (mkApps f l) = (term_refs f ++ flat_map term_refs l)%list.
Proof.
  destruct l as [|x l]; [cbn; now rewrite app_nil_r|]. destruct f; try reflexivity. cbn [mkApps term_refs].
  now rewrite flat_map_app, app_assoc.
Qed.

Lemma Forall_flat_map_inv {A B} (P : B -> Prop) (f : A -> list B) l : Forall P (flat_map f l) ->
  Forall (fun x => Forall P (f x)) l.
Proof. apply Forall_flat_map. Qed.

(** The references of a term are those of its abstraction, and the
    recursor itself. *)
Lemma refs_unabstract (P : kername -> Prop) k t : forall d, Forall P (term_refs (abstract_self k d t)) -> P k ->
  Forall P (term_refs t).
Proof.
  induction t using term_export_ind; intros d0 h hk; cbn [abstract_self term_refs] in h |- *; try exact h;
    repeat match goal with h : Forall _ (_ ++ _) |- _ => apply Forall_app in h as [? ?] end;
    try (repeat apply Forall_app_intro; eauto; fail).
  - unfold LeanQuotient.app in h. rewrite term_refs_mkApps in h. apply Forall_app in h as [h1 h2].
    apply Forall_app_intro; [eauto|]. apply (proj2 (LeanTranslateRun.Forall_flat_map _ _ _)).
    apply (proj1 (LeanTranslateRun.Forall_flat_map _ _ _)) in h2. rewrite List.Forall_map in h2.
    eapply Forall_impl; [exact (Forall_and H h2)|]. intros x [hx hx']. eauto.
  - destruct (Kername.eqb kn k) eqn:e; [|exact h]. apply kername_eqb_eq in e. subst. now constructor.
  - repeat apply Forall_app_intro; eauto. apply (proj2 (LeanTranslateRun.Forall_flat_map _ _ _)).
    match goal with hb : Forall P (flat_map _ (map _ _)) |- _ =>
      apply (proj1 (LeanTranslateRun.Forall_flat_map _ _ _)) in hb; rewrite List.Forall_map in hb;
      eapply Forall_impl; [exact (Forall_and H1 hb)|] end.
    intros x [hx hx']. eauto.
Qed.

Lemma refs_lambdas_inv (P : kername -> Prop) Q Z : Forall P (term_refs (lambdas Q Z)) -> Forall P (term_refs Z).
Proof.
  induction Q as [|q Q ih]; intros h; [exact h|]. cbn [lambdas fold_right term_refs] in h. fold (lambdas Q Z) in h.
  apply Forall_app in h as [_ h]. exact (ih h).
Qed.

(** *** Attaching the recursors read *)

Definition with_recs (i : xind) (rs : list xrec) : xind :=
  {| xi_name := xi_name i; xi_univs := xi_univs i; xi_type := xi_type i; xi_nparams := xi_nparams i;
     xi_nindices := xi_nindices i; xi_recursive := xi_recursive i; xi_ctors := xi_ctors i; xi_recs := rs |}.

Definition strip (d : xdecl) : xdecl := match d with XDInd i => XDInd (without_recs i) | d => d end.

(** The recursors of [rs] named for the inductive [n], in order. *)
Definition recs_for (n : lean_name) (rs : list (lean_name * xrec)) : list xrec :=
  map snd (filter (fun p => name_eqb n (fst p)) rs).

Definition attach_list (rs : list (lean_name * xrec)) (d : xdecl) : xdecl :=
  match d with XDInd j => XDInd (with_recs j (xi_recs j ++ recs_for (xi_name j) rs)%list) | d => d end.

Lemma name_eqb_sym a b : name_eqb a b = name_eqb b a.
Proof.
  destruct (name_eqb a b) eqn:e; destruct (name_eqb b a) eqn:e'; try reflexivity.
  - apply name_eqb_eq in e. subst. now rewrite (proj2 (name_eqb_eq b b) eq_refl) in e'.
  - apply name_eqb_eq in e'. subst. now rewrite (proj2 (name_eqb_eq a a) eq_refl) in e.
Qed.

Definition shape_of (d : xdecl) : xdecl := match d with XDInd i => XDInd (with_recs i []) | d => d end.

Lemma attach_shape iname r xs : map shape_of (attach iname r xs) = map shape_of xs.
Proof.
  unfold attach. rewrite map_map. apply map_ext. intros [c|i|q]; try reflexivity. cbn.
  destruct (name_eqb (xi_name i) iname); reflexivity.
Qed.

Lemma existsb_shape (iname : lean_name) xs xs' : map shape_of xs = map shape_of xs' ->
  existsb (fun d => match d with XDInd i => name_eqb (xi_name i) iname | _ => false end) xs =
  existsb (fun d => match d with XDInd i => name_eqb (xi_name i) iname | _ => false end) xs'.
Proof.
  revert xs'. induction xs as [|d xs ih]; intros [|d' xs'] e; try discriminate; [reflexivity|].
  injection e as e1 e2. cbn [existsb]. rewrite (ih xs' e2). f_equal.
  destruct d, d'; try discriminate e1; try reflexivity. injection e1 as en eu et enp eni erc ec. cbn. now rewrite en.
Qed.

Lemma forallb_shape heads (iname : lean_name) r xs xs' : map shape_of xs = map shape_of xs' ->
  forallb (fun d => match d with
    | XDInd i => negb (name_eqb (xi_name i) iname) || is_canon_rec heads (map xk_name (xi_ctors i)) r
    | _ => true end) xs =
  forallb (fun d => match d with
    | XDInd i => negb (name_eqb (xi_name i) iname) || is_canon_rec heads (map xk_name (xi_ctors i)) r
    | _ => true end) xs'.
Proof.
  revert xs'. induction xs as [|d xs ih]; intros [|d' xs'] e; try discriminate; [reflexivity|].
  injection e as e1 e2. cbn [forallb]. rewrite (ih xs' e2). f_equal.
  destruct d, d'; try discriminate e1; try reflexivity. injection e1 as en eu et enp eni erc ec. cbn.
  now rewrite en, ec.
Qed.

Lemma fold_attach rs xs : fold_left (fun xs p => attach (fst p) (snd p) xs) rs xs = map (attach_list rs) xs.
Proof.
  revert xs. induction rs as [|[n r] rs ih]; intros xs; cbn [fold_left fst snd].
  - unfold attach_list. rewrite <- (map_id xs) at 1. apply map_ext. intros [c|i|q]; try reflexivity. cbn.
    unfold recs_for. cbn. rewrite app_nil_r. now destruct i.
  - rewrite ih. unfold attach. rewrite map_map. apply map_ext. intros [c|i|q]; try reflexivity. cbn [attach_list].
    unfold recs_for. cbn [filter fst snd]. rewrite (name_eqb_sym (xi_name i) n).
    destruct (name_eqb n (xi_name i)); cbn; [|reflexivity]. unfold with_recs. cbn. now rewrite <- app_assoc.
Qed.

(** [attach_all] succeeds when every recursor names an inductive of the
    declarations, all of whose readings have it in normal form. *)
Lemma attach_all_ok heads rs xs :
  (forall iname r, In (iname, r) rs ->
     existsb (fun d => match d with XDInd i => name_eqb (xi_name i) iname | _ => false end) xs = true /\
     forallb (fun d => match d with
       | XDInd i => negb (name_eqb (xi_name i) iname) || is_canon_rec heads (map xk_name (xi_ctors i)) r
       | _ => true end) xs = true) ->
  attach_all heads rs xs = inr (map (attach_list rs) xs).
Proof.
  rewrite <- fold_attach. revert xs. induction rs as [|[n r] rs ih]; intros xs h; [reflexivity|].
  cbn [attach_all fold_left fst snd]. destruct (h n r (or_introl eq_refl)) as [h1 h2]. rewrite h1, h2.
  apply ih. intros iname r' hin. destruct (h iname r' (or_intror hin)) as [h3 h4].
  rewrite (existsb_shape _ _ xs (attach_shape n r xs)), (forallb_shape _ _ _ _ xs (attach_shape n r xs)).
  now split.
Qed.

Lemma with_recs_self i : with_recs i (xi_recs i) = i.
Proof. now destruct i. Qed.

(** The normal form of an inductive with other recursors. *)
Lemma canon_ind_recs heads m i y L :
  canon_decl_at heads m (XDInd (without_recs i)) = Some (XDInd y) ->
  canon_decl_at heads m (XDInd (with_recs i L)) =
    option_map (fun rs => XDInd (with_recs y (sort_by (fun r => render_name (xrec_name r)) rs)))
      (omap (canon_rec_at heads (map xk_name (xi_ctors y)) m) L).
Proof.
  cbn [canon_decl_at without_recs with_recs xi_univs xi_type xi_nparams xi_ctors xi_recs xi_name xi_nindices xi_recursive].
  destruct (cenv_at (xi_univs i) m) as [ce|]; [|discriminate].
  destruct (canon_term heads ce (xi_type i)) as [ty|]; [|discriminate].
  destruct (pi_names (xi_nparams i) ty) as [ps|]; [|discriminate].
  destruct (omap (canon_ctor heads ce ps) (xi_ctors i)) as [cs|]; [|discriminate]. cbn [omap]. intros [= <-].
  cbn [xi_ctors]. destruct (omap _ L); reflexivity.
Qed.
