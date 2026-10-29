(* Distributed under the terms of the MIT license. *)
(** * Constructor types: the block named again

    The checker returns a constructor type with its own block abstracted
    to a variable; [LeanBack.back_ctor] reads it with the block in place
    of the variable, in normal form.  [TemplateLeanRoundtrip] shows that
    this is the normal form of the translated type, parameter by
    parameter ([named_ctx], [norm_subst_prods]).

    Here: the block named in products, closed terms, lifting and the
    certificate bodies that the reading of a constructor's parameters
    needs. *)
From Stdlib Require Import List NArith Bool Lia.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require TemplateErase.
From MetaRocq.Export Require Import ExportJson ExportJsonTerm TemplateContract LeanAst LeanQuotient
  LeanTranslate
  LeanNorm LeanNormProps LeanBack LeanErase LeanBackInj LeanTranslateRun LeanReadbackTerm LeanReadbackRec.
Import ListNotations.
Local Open Scope bs_scope.

Set Default Goal Selector "!".

(** ** The normal form of a plain term *)

Lemma norm_plain_eq t : plainb t = true -> norm_term t = contract_heads t.
Proof. intros hp. unfold norm_term. now rewrite erase_pinvert_plain, strip_casts_plain. Qed.

Lemma norm_plain t : plainb t = true -> plainb (norm_term t) = true /\ isApp (norm_term t) = isApp t.
Proof. intros hp. rewrite norm_plain_eq by exact hp. now apply plainb_contract. Qed.

Lemma norm_pclosed d t : plainb t = true -> pclosed d t = true -> pclosed d (norm_term t) = true.
Proof. intros hp hc. rewrite norm_plain_eq by exact hp. now apply pclosed_contract. Qed.

(** ** Parameters: products, lifting, the certificate's body *)

(** *** Lifting commutes with the normal form *)

Lemma lift_plain n k t : plainb t = true -> plainb (lift n k t) = true /\ isApp (lift n k t) = isApp t.
Proof. intros hp. split; [now apply plainb_lift|apply isApp_lift]. Qed.

Lemma peel_binders_lift n k T : plainb T = true ->
  exists D', peel_binders (lift n k T) =
    (D', lift n (k + List.length (fst (peel_binders T))) (snd (peel_binders T))) /\
    map flag_of D' = map flag_of (fst (peel_binders T)).
Proof.
  induction T in k |- *; intros hp; cbn [plainb] in hp; try discriminate hp;
    try (exists []; cbn; rewrite ?Nat.add_0_r; split; reflexivity).
  - apply andb_prop in hp as [_ hb]. destruct (IHT2 (S k) hb) as (D' & e & hf). cbn [lift peel_binders].
    rewrite e. exists (D' ++ [vass na (lift n k T1)])%list. destruct (peel_binders T2) as [D b].
    cbn [fst snd] in *.
    split.
    + f_equal. f_equal. rewrite List.length_app. cbn. lia.
    + rewrite !map_app, hf. reflexivity.
  - apply andb_prop in hp as [_ hb]. destruct (IHT3 (S k) hb) as (D' & e & hf). cbn [lift peel_binders].
    rewrite e. exists (D' ++ [vdef na (lift n k T1) (lift n k T2)])%list.
    destruct (peel_binders T3) as [D b]. cbn [fst snd] in *.
    split.
    + f_equal. f_equal. rewrite List.length_app. cbn. lia.
    + rewrite !map_app, hf. reflexivity.
Qed.

Lemma rels_eqb_lift n k args l : Forall (fun t => plainb t = true) args ->
  Forall (fun t => exists j, t = tRel j /\ j < k) l ->
  rels_eqb (map (lift n k) args) l = rels_eqb args l.
Proof.
  intros hp hl.
  induction hl as [|y l (j & -> & hj) _ ih] in args, hp |- *; destruct args as [|x args]; try reflexivity.
  - cbn [map]. now rewrite !rels_eqb_nil_r.
  - inversion hp as [|? ? hx hps]; subst. destruct x; cbn [map lift rels_eqb]; try reflexivity.
    destruct (Nat.leb_spec k n0).
    + replace (Nat.eqb (n + n0) j) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (Nat.eqb n0 j) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
    + now rewrite ih.
Qed.

Lemma lift_head n k h : is_head h = true -> lift n k h = h.
Proof. now destruct h. Qed.

Lemma eta_head_lift n k T : plainb T = true -> eta_head (lift n k T) = eta_head T.
Proof.
  intros hp. unfold eta_head. destruct (peel_binders_lift n k T hp) as (D' & e & hf). rewrite e.
  pose proof (plain_peel_body T hp) as hpb.
  destruct (peel_binders T) as [D body]. cbn [fst snd] in *.
  rewrite (ext_list_flags D' D hf).
  destruct D as [|d0 D]; [destruct D'; [reflexivity|discriminate hf]|].
  destruct D' as [|d1 D']; [discriminate hf|].
  pose proof (ext_list_lt (d0 :: D)) as hb.
  destruct body; cbn [plainb] in hpb; try discriminate hpb; cbn [lift]; try reflexivity.
  - rewrite !andb_true_iff in hpb. destruct hpb as [[[h1 h2] h3] h4].
    rewrite rels_eqb_lift.
    + destruct body; cbn [is_head lift andb]; try reflexivity.
    + apply Forall_forall, forallb_forall. exact h4.
    + eapply Forall_impl; [exact hb|]. intros x (j & -> & hj). exists j. split; [reflexivity|lia].
Qed.

Lemma contract_node_lift n k T : plainb T = true -> contract_node (lift n k T) = lift n k (contract_node T).
Proof.
  intros hp. unfold contract_node. rewrite (eta_head_lift n k T hp).
  destruct (eta_head T) as [h|] eqn:e; [|reflexivity].
  symmetry. apply lift_head. exact (eta_head_is_head _ _ e).
Qed.

Lemma contract_lift n k t : plainb t = true -> contract_heads (lift n k t) = lift n k (contract_heads t).
Proof.
  intros hp. revert t hp k. apply (plain_ind (fun t => forall k,
    contract_heads (lift n k t) = lift n k (contract_heads t))); try reflexivity.
  - intros f xs hf hxs hpf _ ihf ihxs k. cbn [lift contract_heads].
    rewrite lift_mkApps, ihf, !map_map. f_equal. apply map_ext_in. intros x hx.
    exact (proj1 (Forall_forall _ _) ihxs x hx k).
  - intros na a b _ _ iha ihb k. cbn. now rewrite iha, ihb.
  - intros na a b hpa hpb iha ihb k. cbn [lift contract_heads]. rewrite iha, ihb.
    change (tLambda na (lift n k (contract_heads a)) (lift n (S k) (contract_heads b))) with
      (lift n k (tLambda na (contract_heads a) (contract_heads b))).
    apply contract_node_lift. cbn.
    now rewrite (proj1 (plainb_contract a hpa)), (proj1 (plainb_contract b hpb)).
  - intros na v a b hpv hpa hpb ihv iha ihb k. cbn [lift contract_heads]. rewrite ihv, iha, ihb.
    change (tLetIn na (lift n k (contract_heads v)) (lift n k (contract_heads a)) (lift n (S k)
      (contract_heads b)))
      with (lift n k (tLetIn na (contract_heads v) (contract_heads a) (contract_heads b))).
    apply contract_node_lift. cbn.
    now rewrite (proj1 (plainb_contract v hpv)), (proj1 (plainb_contract a hpa)),
      (proj1 (plainb_contract b hpb)).
Qed.

Lemma norm_lift n k t : plainb t = true -> norm_term (lift n k t) = lift n k (norm_term t).
Proof.
  intros hp. rewrite !norm_plain_eq by (try apply plainb_lift; exact hp). exact (contract_lift n k t hp).
Qed.

Lemma erase_lift n k t : plainb t = true -> er (lift n k t) = lift n k (er t).
Proof.
  intros hp. revert t hp k. apply (plain_ind (fun t => forall k, er (lift n k t) = lift n k (er t)));
    try reflexivity.
  - intros f xs _ _ _ _ ihf ihxs k. cbn [lift erase_relevance]. rewrite ihf, !map_map. f_equal.
    apply map_ext_in. intros x hx. exact (proj1 (Forall_forall _ _) ihxs x hx k).
  - intros na a b _ _ iha ihb k. cbn. now rewrite iha, ihb.
  - intros na a b _ _ iha ihb k. cbn. now rewrite iha, ihb.
  - intros na v a b _ _ _ ihv iha ihb k. cbn. now rewrite ihv, iha, ihb.
Qed.

(** *** Products *)

Lemma plainb_prods_iff Q v : plainb (prods Q v) = true <->
  Forall (fun q => plainb (decl_type q) = true) Q /\ plainb v = true.
Proof.
  induction Q as [|q Q ih]; cbn [prods fold_right plainb]; [split; [intros h; split;
    [constructor|exact h]|now intros []]|].
  fold (prods Q v). rewrite andb_true_iff, ih. split.
  - intros [h1 [h2 h3]]. split; [now constructor|exact h3].
  - intros [h1 h3]. inversion h1; subst. now split.
Qed.

(** The types of [Q] closed at increasing depths from [d]. *)
Fixpoint pclosed_ctx (d : nat) (Q : Env.context) : bool :=
  match Q with [] => true | q :: Q => pclosed d (decl_type q) && pclosed_ctx (S d) Q end.

Lemma pclosed_prods d Q v : pclosed d (prods Q v) = pclosed_ctx d Q && pclosed (d + List.length Q) v.
Proof.
  induction Q as [|q Q ih] in d |- *; cbn [prods fold_right pclosed pclosed_ctx List.length];
    [now rewrite Nat.add_0_r|].
  fold (prods Q v). rewrite ih, andb_assoc.
  now replace (S d + List.length Q) with (d + S (List.length Q)) by lia.
Qed.

Lemma norm_prods Q v : norm_term (prods Q v) = prods (map (vass_map norm_term) Q) (norm_term v).
Proof.
  induction Q as [|q Q ih]; [reflexivity|]. cbn [prods fold_right map]. fold (prods Q v).
  fold (prods (map (vass_map norm_term) Q) (norm_term v)). rewrite TemplateErase.norm_prod, ih. reflexivity.
Qed.

(** The block named [s] in the types of a context, at increasing depths
    from [d], in normal form: what [back_ctor] reads of the parameters. *)
Fixpoint named_ctx (s : term) (d : nat) (Q : Env.context) : Env.context :=
  match Q with
  | [] => []
  | q :: Q => vass (decl_name q) (norm_term (subst [s] d (decl_type q))) :: named_ctx s (S d) Q
  end.

Lemma norm_subst_prods s d Q v : norm_term (subst [s] d (prods Q v)) =
  prods (named_ctx s d Q) (norm_term (subst [s] (d + List.length Q) v)).
Proof.
  induction Q as [|q Q ih] in d |- *; cbn [prods fold_right named_ctx List.length]; [now rewrite Nat.add_0_r|].
  fold (prods Q v). cbn [subst]. rewrite TemplateErase.norm_prod, ih.
  now replace (S d + List.length Q) with (d + S (List.length Q)) by lia.
Qed.

Lemma named_ctx_names s d Q : map decl_name (named_ctx s d Q) = map decl_name Q.
Proof. induction Q as [|q Q ih] in d |- *; [reflexivity|]. cbn. now rewrite ih. Qed.

Lemma named_ctx_length s d Q : List.length (named_ctx s d Q) = List.length Q.
Proof. induction Q as [|q Q ih] in d |- *; [reflexivity|]. cbn. now rewrite ih. Qed.

Lemma nth_named_ctx_inv s d Q j q : nth_error (named_ctx s d Q) j = Some q ->
  exists x, nth_error Q j = Some x /\ q = vass (decl_name x) (norm_term (subst [s] (d + j) (decl_type x))).
Proof.
  induction Q as [|q0 Q ih] in d, j |- *; destruct j; cbn; try discriminate.
  - intros [= <-]. exists q0. split; [reflexivity|]. now rewrite Nat.add_0_r.
  - intros h. destruct (ih (S d) j h) as (x & hx & ->). exists x. split; [exact hx|].
    now replace (S d + j) with (d + S j) by lia.
Qed.

(** A closed term does not see the block. *)
Lemma subst_pclosed s d t : plainb t = true -> pclosed d t = true -> subst s d t = t.
Proof.
  intros hp. revert t hp d. apply (plain_ind (fun t => forall d, pclosed d t = true -> subst s d t = t));
    try (intros; reflexivity).
  - intros n d hc. cbn in hc |- *. apply Nat.ltb_lt in hc. destruct (Nat.leb_spec d n); [lia|reflexivity].
  - intros f xs hf hxs _ _ ihf ihxs d hc. cbn [pclosed] in hc. apply andb_prop in hc as [h1 h2].
    cbn [subst]. rewrite (ihf d h1).
    replace (map (subst s d) xs) with xs; [exact (app_not_app f xs hf hxs)|].
    assert (h2' : forall x, In x xs -> pclosed d x = true) by (apply forallb_forall; exact h2).
    clear -ihxs h2'. induction ihxs as [|x l hx _ ih]; [reflexivity|]. cbn. f_equal.
    + symmetry. apply hx, h2'. now left.
    + apply ih. intros y hy. apply h2'. now right.
  - intros na a b _ _ iha ihb d h. cbn in h. apply andb_prop in h as [h1 h2]. cbn.
    now rewrite (iha d h1), (ihb (S d) h2).
  - intros na a b _ _ iha ihb d h. cbn in h. apply andb_prop in h as [h1 h2]. cbn.
    now rewrite (iha d h1), (ihb (S d) h2).
  - intros na v a b _ _ _ ihv iha ihb d h. cbn in h. rewrite !andb_true_iff in h. destruct h as [[h1 h2] h3].
    cbn. now rewrite (ihv d h1), (iha d h2), (ihb (S d) h3).
Qed.

Lemma replace_domains_prods Q P v : List.length P = List.length Q ->
  replace_domains (map decl_type P) (prods Q v) = Some (prods (cert_binders Q P) v).
Proof.
  unfold cert_binders.
  induction Q as [|q Q ih] in P |- *; destruct P as [|p P]; try discriminate; [reflexivity|].
  intros e. cbn [map replace_domains prods fold_right combine]. fold (prods Q v).
  rewrite (ih P ltac:(now injection e)). reflexivity.
Qed.

Lemma products_prods_length Q v : List.length (fst (products (prods Q v))) =
  List.length Q + List.length (fst (products v)).
Proof. rewrite products_prods, List.length_app, List.length_map. reflexivity. Qed.

(** *** Reading products *)

(** The types of [P] and [Q] read alike. *)
Fixpoint same_reads (G : benv) (be : back_env) (P Q : Env.context) : Prop :=
  match P, Q with
  | [], [] => True
  | p :: P, q :: Q =>
    lean_of_term G be (decl_type p) = lean_of_term G be (decl_type q) /\
    same_reads G be P Q
  | _, _ => False
  end.

Lemma read_rename G be P Q v : forall x, same_reads G be P Q ->
  lean_of_term G be (prods Q v) = Some x ->
  exists x', rename_pis (map (fun p => name_of_binder (decl_name p)) P) x = Some x' /\
    lean_of_term G be (prods P v) = Some x'.
Proof.
  induction P as [|p P ih] in Q |- *; destruct Q as [|q Q]; intros x hs hx; try contradiction.
  - exists x. split; [reflexivity|exact hx].
  - destruct hs as [h1 h2]. cbn [prods fold_right lean_of_term] in hx |- *. fold (prods Q v) in hx.
    fold (prods P v). rewrite h1.
    destruct (lean_of_term G be (decl_type q)) as [a|]; [|discriminate].
    destruct (lean_of_term G be (prods Q v)) as [b|] eqn:hb; [|discriminate]. injection hx as <-.
    destruct (ih Q b h2 hb) as (b' & e1 & e2). rewrite e2.
    exists (XPi (name_of_binder (decl_name p)) a b').
    split; [cbn [map rename_pis]; now rewrite e1|reflexivity].
Qed.

Lemma read_pi_names G be Q v : forall x, lean_of_term G be (prods Q v) = Some x ->
  pi_names (List.length Q) x = Some (map (fun q => name_of_binder (decl_name q)) Q).
Proof.
  induction Q as [|q Q ih]; intros x hx; [reflexivity|]. cbn [prods fold_right lean_of_term] in hx.
  fold (prods Q v) in hx. destruct (lean_of_term G be (decl_type q)) as [a|]; [|discriminate].
  destruct (lean_of_term G be (prods Q v)) as [b|] eqn:hb; [|discriminate]. injection hx as <-.
  cbn [List.length pi_names map]. now rewrite (ih b eq_refl).
Qed.

Lemma read_prods_inv G be Q v : forall x, lean_of_term G be (prods Q v) = Some x ->
  exists y, lean_of_term G be v = Some y.
Proof.
  induction Q as [|q Q ih]; intros x hx; [now exists x|]. cbn [prods fold_right lean_of_term] in hx.
  fold (prods Q v) in hx. destruct (lean_of_term G be (decl_type q)) as [a|]; [|discriminate].
  destruct (lean_of_term G be (prods Q v)) as [b|] eqn:hb; [|discriminate].
  exact (ih b eq_refl).
Qed.

(** *** The certificate's body *)

(** The parameters, with the last one's variable as the body: no
    contraction. *)
Lemma norm_lambdas_rel0 Z : norm_term (lambdas Z (tRel 0)) = lambdas (map (vass_map norm_term) Z) (tRel 0).
Proof.
  assert (hpeel : forall Z, peel_binders (lambdas Z (tRel 0)) =
    (List.rev (map (fun z => vass (decl_name z) (decl_type z)) Z), tRel 0)).
  { clear. intros Z. induction Z as [|z Z ih]; [reflexivity|]. cbn [lambdas fold_right peel_binders].
    fold (lambdas Z (tRel 0)). rewrite ih. reflexivity. }
  induction Z as [|z Z ih]; [reflexivity|]. cbn [lambdas fold_right map]. fold (lambdas Z (tRel 0)).
  rewrite TemplateErase.norm_lambda, ih. fold (lambdas (map (vass_map norm_term) Z) (tRel 0)).
  unfold contract_node, eta_head.
  change (tLambda (decl_name z) (norm_term (decl_type z)) (lambdas (map (vass_map norm_term) Z) (tRel 0)))
    with
    (lambdas (vass_map norm_term z :: map (vass_map norm_term) Z) (tRel 0)).
  rewrite hpeel. destruct (List.rev _); reflexivity.
Qed.

Lemma erase_lambdas_inv B Z w : plainb B = true -> er B = er (lambdas Z w) ->
  exists Z' w', B = lambdas Z' w' /\
  map er_decl Z' = map er_decl (map (fun z => vass (decl_name z) (decl_type z)) Z) /\
    er w' = er w /\ List.length Z' = List.length Z.
Proof.
  induction Z as [|z Z ih] in B |- *; intros hp e.
  - exists [], B. now repeat split.
  - cbn [lambdas fold_right erase_relevance] in e. fold (lambdas Z w) in e.
    destruct B; try discriminate e. injection e as e1 e2 e3. cbn [plainb] in hp.
    apply andb_prop in hp as [_ hp].
    destruct (ih B2 hp e3) as (Z' & w' & -> & h1 & h2 & h3). exists (vass na B1 :: Z'), w'.
    split; [reflexivity|]. split; [|split; [exact h2|cbn; now rewrite h3]]. cbn [map]. rewrite h1. f_equal.
    unfold er_decl, erase_aname in *. cbn. f_equal; [|exact e2]. destruct na, (decl_name z). cbn in *.
    congruence.
Qed.

(** *** [rename] up to relevance *)

Lemma erase_rename ps ps' t t' R R' : map er_decl ps = map er_decl ps' -> er t = er t' ->
  rename ps t = IOk R -> rename ps' t' = IOk R' -> er R = er R'.
Proof.
  induction ps as [|p ps ih] in ps', t, t', R, R' |- *; destruct ps' as [|p' ps']; try discriminate;
    intros hps het.
  - cbn [rename]. intros [= <-] [= <-]. exact het.
  - cbn [rename]. destruct t; try discriminate. destruct t'; try discriminate.
    destruct (rename ps t2) as [b| |] eqn:hb; cbn [ibind]; try discriminate.
    destruct (rename ps' t'2) as [b'| |] eqn:hb'; cbn [ibind]; try discriminate. intros [= <-] [= <-].
    cbn [map] in hps. injection hps as hn _ ht hps.
    cbn [erase_relevance] in het. injection het as _ _ het. cbn [erase_relevance]. unfold erase_aname.
    rewrite hn, ht.
    now rewrite (ih ps' t2 t'2 b b' hps het hb hb').
Qed.
