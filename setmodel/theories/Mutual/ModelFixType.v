(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICReflect PCUICContextSubst PCUICUnivSubst PCUICSigmaCalculus PCUICCtxInst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require PCUICAstUtils PCUICLiftSubst.
From MetaRocq.SafeChecker.GuardChecker Require PCUICFixShapeInst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelAbsSyntax ModelFix ModelFixOk ModelFixSol.
From MetaRocq.SetModel Require Import GuardShape.

(** * The solutions of the blocks into types

    A recursor-shaped block whose definitions are into types is solved by
    the well-founded recursion of [fix_sol_rec], on the nodes of its
    definitions: the arguments of a definition up to those after its
    recursive argument.  At a node, the value of the recursive argument is a
    constructor's value; the definition's match takes that constructor's
    branch, which is the obligation of the branch, the calls replaced by
    induction hypotheses, and so in the definition's type. *)

Module ModelFixType (Import Z : IZFU).
Include ModelFixSol.ModelFixSol Z.
Import L.

Set Default Goal Selector "!".

Lemma sat_ass_app_r g v E Δ Δ' : sat_ass g v E (Δ ++ Δ') -> sat_ass g v (fun i => E (#|Δ| + i)) Δ'.
Proof.
  induction Δ as [|d Δ IH] in E |- *; cbn; [intros h; exact h|].
  intros [h1 _]. exact (IH _ h1).
Qed.

(** The tuples of the domains of a renamed type. *)
Lemma dsetn_rename g v m t f E e : e ∈ dsetn g v m (rename f t) E -> e ∈ dsetn g v m t (fun n => E (f n)).
Proof.
  induction m as [|m IH] in t, f, E, e |- *; [intros he; exact he|].
  up_induct t. intros he. destruct t; try (exfalso; exact nu); try (cbn in he; destruct (ZFinempty _ he)).
  cbn [rename] in he.
  destruct (Sort.is_propositional sB) eqn:hs; [cbn in he; rw hs in he; destruct (ZFinempty _ he)|].
  destruct (fstS (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ hs) he) as [a [ha [e' [he' ee]]]].
  refine (transpS (fun x => x ∈ _) (sym ee) _).
  apply pair_in_dsetn; [exact hs|exact (transpS (fun X => a ∈ X) (interp_rename _ _ _ _ _) ha)|].
  refine (dsetn_env _ _ _ _ _ _ _ _ (IH _ _ _ _ he')). intros [|i]; [reflexivity|].
  unfold shiftn. destruct (Nat.ltb_spec (S i) 1); [lia|]. replace (S i - 1) with i by lia. reflexivity.
Qed.

Lemma dsetn_lift0 g v m t n E e : e ∈ dsetn g v m (lift0 n t) E -> e ∈ dsetn g v m t (fun i => E (n + i)).
Proof.
  rw lift_rename. intros he. refine (dsetn_env _ _ _ _ _ _ _ _ (dsetn_rename _ _ _ _ _ _ _ he)).
  intros i. reflexivity.
Qed.

(** The environment of a node, the block's functions bound under the
    node's arguments, against the node's own environment. *)
Lemma tenvn_fix_lt m nfix l γ e i :
  i < m -> tenvn m (ctx_env nfix l γ) e i ≡ tenvn m γ e i.
Proof. apply tenvn_lt. Qed.

Lemma tenvn_fix_ge m nfix l γ e i :
  #|l| = nfix -> m + nfix <= i -> tenvn m (ctx_env nfix l γ) e i ≡ tenvn m γ e (i - nfix).
Proof.
  intros hl hi. have h1 : m <= i by lia. have h2 : m <= i - nfix by lia.
  refine (trans (tenvn_ge m _ e i h1) (sym (trans (tenvn_ge m γ e (i - nfix) h2) _))).
  unfold ctx_env. rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : nfix <= i - m)).
  now replace (i - m - nfix) with (i - nfix - m) by lia.
Qed.


(** Two declarations whose types have the same meaning are satisfied by
    the same values, in a telescope. *)
Lemma tsat_swap_ty g v T1 T2 na s s' X Y γ bs :
  (forall γ, interp g v γ X = interp g v γ Y) ->
  tsat g v (T1 ++ vass na s X :: T2) γ bs -> tsat g v (T1 ++ vass na s' Y :: T2) γ bs.
Proof.
  intros hXY. induction T1 as [|d T1 IH] in γ, bs |- *; cbn [Datatypes.app tsat].
  - cbn [decl_body vass decl_type]. intros [h1 h2]. split; [rw -hXY; exact h1|exact h2].
  - destruct (decl_body d); [apply IH|]. intros [h1 h2]. split; [exact h1|exact (IH _ _ h2)].
Qed.

(** ** Tools: [headok] along products *)

Lemma headok_ext g v t : forall γ γ', (forall n, γ n ≡ γ' n) -> headok g v γ t -> headok g v γ' t.
Proof.
  induction t; intros γ γ' e h; cbn [headok] in h |- *; try exact h.
  - (* tUp *)
    exact (IHt _ _ e h).
  - (* tProd *)
    destruct h as [hA hB]. split; [exact (IHt1 _ _ e hA)|].
    intros a ha. have ha' := transpS (fun X => a ∈ X) (interp_ext _ _ _ _ _ (fun n => sym (e n))) ha.
    destruct (hB a ha') as [h1 h2].
    have e' := scons_ext a a γ γ' (eqS_refl _) e.
    split; [exact (transpS (fun X => X ∈ _) (interp_ext _ _ _ _ _ e') h1)|exact (IHt2 _ _ e' h2)].
  - (* tLetIn *)
    refine (IHt3 _ _ _ h). apply scons_ext; [exact (interp_ext _ _ _ _ _ e)|exact e].
  - (* tApp *)
    exact (IHt3 _ _ e h).
  - (* tFix *)
    assert (et : fix_tys g v γ mfix ≡ fix_tys g v γ' mfix).
    { apply map_eqS. apply All_refl. intros d. constructor. exact (interp_ext _ _ _ _ _ e). }
    assert (eb : forall k vals, nth k (fix_bods g v γ mfix) (fun _ => ∅) vals ≡
                                nth k (fix_bods g v γ' mfix) (fun _ => ∅) vals).
    { apply nth_map_fun_ext. apply All_refl. intros d. constructor. intros vals.
      apply interp_ext. intros i. unfold ctx_env. destruct (_ <? _); [reflexivity|apply e]. }
    destruct h as [l [hl hu]]. exists l. split; [exact (fix_sol_ext _ _ _ _ _ _ et eb hl)|].
    intros l' hl'. apply hu. exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) hl').
  - (* tUpA *)
    exact (IHt2 _ _ e h).
Qed.

(** [headok] of the type of a closed form, read under values of its
    binders. *)
Lemma headok_peel g v Γ : forall s T E E',
  headok g v E (it_mkProd_or_LetIn Γ s T) -> sat_ass g v E' Γ -> (forall i, E' (#|Γ| + i) ≡ E i) ->
  headok g v E' T.
Proof.
  induction Γ as [|d Γ IH]; intros s T E E' h hs he.
  - exact (headok_ext _ _ _ _ _ (fun i => sym (he i)) h).
  - change (d :: Γ) with ([d] ++ Γ) in h. rw it_mkProd_or_LetIn_app in h.
    destruct hs as [hs hx].
    have h' := IH _ _ _ _ h hs (fun i => he i).
    cbn [it_mkProd_or_LetIn fold_left fst snd] in h'. unfold mkProd_or_LetIn in h'.
    destruct (decl_body d) as [b|].
    + cbn [headok] in h'. refine (headok_ext _ _ _ _ _ _ h'). intros [|i]; [exact (sym hx)|reflexivity].
    + cbn [headok] in h'. destruct h' as [_ h']. destruct (h' _ hx) as [_ h''].
      refine (headok_ext _ _ _ _ _ _ h''). intros [|i]; reflexivity.
Qed.

Lemma headok_peel_dom g v d Γ s T E E' : d.(decl_body) = None ->
  headok g v E (it_mkProd_or_LetIn (d :: Γ) s T) -> sat_ass g v E' Γ -> (forall i, E' (#|Γ| + i) ≡ E i) ->
  headok g v E' d.(decl_type).
Proof.
  intros hd h hs he.
  change (d :: Γ) with ([d] ++ Γ) in h. rw it_mkProd_or_LetIn_app in h.
  have h' := headok_peel _ _ _ _ _ _ _ h hs he.
  cbn [it_mkProd_or_LetIn fold_left fst snd] in h'. unfold mkProd_or_LetIn in h'. rw hd in h'.
  exact (fstS h').
Qed.

Lemma dsetp_env_ext g v m t γ γ' : (forall i, γ i ≡ γ' i) -> dsetp g v m t γ ≡ dsetp g v m t γ'.
Proof.
  induction m as [|m IH] in t, γ, γ' |- *; [intros; reflexivity|].
  up_induct t. destruct t; try (exfalso; exact nu); try (intros; reflexivity). cbn [dsetp]. intros e.
  apply fequal. apply repl_ext; [exact (interp_ext _ _ _ _ _ e)|]. intros a _.
  apply repl_ext; [|intros; reflexivity]. apply IH. apply scons_ext; [reflexivity|exact e].
Qed.

Lemma relprods_prefix a b t : relprods (a + b) t -> relprods a t.
Proof.
  induction a as [|a IH] in t |- *; [reflexivity|].
  up_induct t. destruct t; cbn; try discriminate; try (exfalso; exact nu).
  intros h. apply andb_prop in h as [h1 h2]. now rw h1 (IH _ h2).
Qed.

Lemma headok_dsetn g v m : forall t γ e, headok g v γ t -> e ∈ dsetn g v m t γ ->
  headok g v (tenvn m γ e) (dconcln m t).
Proof.
  induction m as [|m IH]; [intros t γ e h he; exact h|].
  intros t. up_induct t. intros γ e h he.
  destruct t; try (exfalso; exact nu); try (cbn in he; destruct (ZFinempty _ he)).
  destruct (Sort.is_propositional sB) eqn:hs; [cbn in he; rw hs in he; destruct (ZFinempty _ he)|].
  apply (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ hs) in he. destruct he as [a [ha [e' [he' ee]]]].
  cbn [headok] in h. destruct h as [_ h]. destruct (h a ha) as [_ hB].
  cbn [tenvn dconcln]. destruct (sym ee).
  refine (transp2S (fun x y => headok g v (tenvn m (scons x γ) y) (dconcln m t2)) (sym (pfst_pair a e'))
            (sym (psnd_pair a e')) _).
  exact (IH _ _ _ hB he').
Qed.

(** ** Tools: products of a context *)

Lemma relprods_it_mkProd Γ s T : Forall (fun d => d.(decl_body) = None) Γ -> Sort.is_propositional s = false ->
  relprods #|Γ| (it_mkProd_or_LetIn Γ s T).
Proof.
  induction Γ as [|d Γ IH] using rev_ind; intros hΓ hs; [reflexivity|].
  apply List.Forall_app in hΓ as [hΓ hd]. inversion hd as [|? ? hd' _]; subst.
  rw it_mkProd_or_LetIn_app length_app Nat.add_1_r. cbn [it_mkProd_or_LetIn fold_left fst snd].
  unfold mkProd_or_LetIn. rw hd'. cbn [relprods strip_up]. rw it_sort_of_prod_propositional hs. cbn.
  exact (IH hΓ hs).
Qed.

Lemma strip_prods_it_mkProd Γ s T : Forall (fun d => d.(decl_body) = None) Γ ->
  FixShape.strip_prods #|Γ| (it_mkProd_or_LetIn Γ s T) = Some (Γ, T).
Proof.
  induction Γ as [|d Γ IH] using rev_ind; intros hΓ; [reflexivity|].
  apply List.Forall_app in hΓ as [hΓ hd]. inversion hd as [|? ? hd' _]; subst.
  rw it_mkProd_or_LetIn_app length_app Nat.add_1_r. cbn [it_mkProd_or_LetIn fold_left fst snd].
  unfold mkProd_or_LetIn. rw hd'. cbn [FixShape.strip_prods strip_up]. rw (IH hΓ). cbn.
  destruct d as [na b ty srt]; cbn in hd' |- *. subst b. reflexivity.
Qed.

(** ** Tools: tuples of domains *)

Lemma dsetp_dsetn g v m t γ e : relprods m t -> e ∈ dsetp g v m t γ -> e ∈ dsetn g v m t γ.
Proof.
  induction m as [|m IH] in t, γ, e |- *; [intros _ h; exact h|].
  up_induct t. intros hr. destruct (relprods_S _ _ nu hr) as (na & s1 & s2 & A & B & -> & hs2 & hr').
  intros h. destruct (in_dsetp_prod _ _ _ _ _ _ _ _ _ _ h) as [a [ha [e' [he' ee]]]].
  refine (transpS (fun x => x ∈ _) (sym ee) _). exact (pair_in_dsetn _ _ _ _ _ _ _ _ _ _ _ hs2 ha (IH _ _ _ hr' he')).
Qed.

Lemma tlist_tupcat l b r : tlist (#|l| + b) (tupcat l r) ≡ l ++ tlist b r.
Proof.
  induction l as [|a l IH]; cbn [tlist tupcat length Nat.add Datatypes.app]; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (pfst_pair _ _) (trans (fequal (tlist _) (psnd_pair _ _)) IH)).
Qed.

Lemma tlist_tup l : tlist #|l| (tup l) ≡ l.
Proof.
  have h := tlist_tupcat l 0 ∅. rw Nat.add_0_r tupcat_nil app_nil_r in h. exact h.
Qed.

Lemma tenvn_tupcat l b γ r i : tenvn (#|l| + b) γ (tupcat l r) i ≡ tenvn b (tenvn #|l| γ (tup l)) r i.
Proof.
  induction l as [|a l IH] in γ |- *; cbn [tenvn tupcat tup length Nat.add]; [reflexivity|].
  refine (trans (transp2S (fun x y => tenvn (#|l| + b) (scons x γ) y i ≡ tenvn (#|l| + b) (scons a γ) (tupcat l r) i)
                   (sym (pfst_pair a (tupcat l r))) (sym (psnd_pair a (tupcat l r))) (eqS_refl _)) _).
  refine (trans (IH _) _). apply tenvn_ext. intros j.
  exact (transp2S (fun x y => tenvn #|l| (scons a γ) (tup l) j ≡ tenvn #|l| (scons x γ) y j)
           (sym (pfst_pair a (tup l))) (sym (psnd_pair a (tup l))) (eqS_refl _)).
Qed.

Lemma tlist_tup' l n : #|l| = n -> tlist n (tup l) ≡ l.
Proof. intros <-. apply tlist_tup. Qed.

Lemma tenvn_tup' l n E i : #|l| = n -> tenvn n E (tup l) i ≡ ctx_env n (List.rev l) E i.
Proof. intros <-. apply tenvn_tup. Qed.

Lemma dconcln_add a b t : dconcln (a + b) t = dconcln b (dconcln a t).
Proof.
  induction a as [|a IH] in t |- *; [reflexivity|].
  induction t; cbn [dconcln Nat.add]; try (destruct b; reflexivity).
  - exact IHt.
  - apply IH.
  - (* the conclusion is read through an arity lift *) exact IHt2.
Qed.

Lemma tupcat_in_dsetn g v l : forall b t γ r, tup l ∈ dsetn g v #|l| t γ ->
  r ∈ dsetn g v b (dconcln #|l| t) (tenvn #|l| γ (tup l)) -> tupcat l r ∈ dsetn g v (#|l| + b) t γ.
Proof.
  induction l as [|x l IH]; [intros b t γ r hl hr; exact hr|].
  intros b t. up_induct t. intros γ r hl hr.
  destruct t; try (exfalso; exact nu); try (cbn in hl; destruct (ZFinempty _ hl)).
  destruct (Sort.is_propositional sB) eqn:hs; [cbn in hl; rw hs in hl; destruct (ZFinempty _ hl)|].
  apply (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ hs) in hl. destruct hl as [a [ha [e' [he' ee]]]].
  destruct (pair_inj _ _ _ _ ee) as [ex el].
  have hx := transpS (fun y => y ∈ _) (sym ex) ha.
  have hl' := transp2S (fun y z => z ∈ dsetn g v #|l| t2 (scons y γ)) (sym ex) (sym el) he'.
  cbn [tupcat length Nat.add]. apply pair_in_dsetn; [exact hs|exact hx|]. apply IH; [exact hl'|].
  cbn [dconcln tenvn length] in hr.
  exact (transp2S (fun y z => r ∈ dsetn g v b (dconcln #|l| t2) (tenvn #|l| (scons y γ) z))
           (pfst_pair x (tup l)) (psnd_pair x (tup l)) hr).
Qed.

Section CurriedDom.
  Context (g : genv) (v : valuation).

  (** An inhabited application of a curried function to fewer arguments
      than it is curried along is at values of their domains. *)
  Lemma apps_curn_dom_pre a b t γ F l z :
    relprods (a + b) t -> #|l| = a -> z ∈ apps (curn g v (a + b) t γ F) l -> tup l ∈ dsetn g v a t γ.
  Proof.
    induction a as [|a IH] in t, γ, F, l, z |- *.
    - destruct l; [|discriminate]. intros. exact empty_in_oneS.
    - up_induct t. intros hr. destruct (relprods_S _ _ nu hr) as (na & s1 & s2 & A & B & -> & hs2 & hr').
      destruct l as [|x l]; [discriminate|]. intros hl hz. cbn in hl.
      cbn [apps curn Nat.add] in hz. rw hs2 in hz.
      destruct (apps_inhabited _ _ _ hz) as [y hy]. have hx := app_lam_dom _ _ _ _ hy.
      have hz' := transpS (fun f => z ∈ apps f l) (app_lam _ _ _ hx) hz.
      exact (pair_in_dsetn _ _ _ _ _ _ _ _ _ _ _ hs2 hx (IH _ _ _ l _ hr' ltac:(lia) hz')).
  Qed.

  (** A curried function applied to all its arguments is the function of
      their tuple, when that is inhabited only at a tuple of the domains. *)
  Lemma apps_curn_eq n T E F l :
    relprods n T -> #|l| = n -> (forall z, z ∈ F (tup l) -> tup l ∈ dsetn g v n T E) ->
    apps (curn g v n T E F) l ≡ F (tup l).
  Proof.
    intros hr hl hF. apply ZFext.
    - intros z hz. have hd := apps_curn_dom g v _ _ _ _ _ _ hr hl hz.
      exact (transpS (fun X => z ∈ X) (apps_curn_full g v _ _ _ _ _ hr hl hd) hz).
    - intros z hz. have hd := hF z hz.
      exact (transpS (fun X => z ∈ X) (sym (apps_curn_full g v _ _ _ _ _ hr hl hd)) hz).
  Qed.
End CurriedDom.

Lemma interp_subst_lift g v E bterms n L t :
  #|bterms| = n ->
  interp g v E (subst (List.rev bterms) 0 (lift L n t)) ≡
  interp g v (ctx_env n (List.rev (map (interp g v E) bterms)) (fun i => E (L + i))) t.
Proof.
  intros hn. refine (trans (interp_subst _ _ _ _ _ _) _). refine (trans (interp_lift _ _ _ _ _ _) _).
  apply interp_ext. intros i. unfold ctx_env.
  destruct (Nat.ltb_spec i n) as [hi|hi].
  - rw subst_env_0 List.length_rev hn (proj2 (Nat.ltb_lt _ _) hi).
    rw -map_rev (nth_indep _ _ (interp g v E (tRel 0))); [rw length_map List.length_rev; lia|].
    rw map_nth. reflexivity.
  - rw subst_env_0 List.length_rev hn (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : n <= L + i)).
    now replace (L + i - n) with (L + (i - n)) by lia.
Qed.

(** ** Tools: annotated applications *)

Lemma interp_mkApps_rel g v γ f l : Forall (fun a => Sort.is_propositional a.(aa_scod) = false) l ->
  interp g v γ (mkApps f l) ≡ apps (interp g v γ f) (map (fun a => interp g v γ a.(aa_arg)) l).
Proof.
  induction l as [|a l IH] in f |- *; intros hl; [reflexivity|].
  inversion hl as [|? ? ha hl']; subst. cbn [mkApps map apps].
  refine (trans (IH _ hl') _). unfold mkApp. cbn [interp]. now rw ha.
Qed.

Lemma interp_mkApps_unif g v γ s f l :
  Forall (fun a => Sort.is_propositional a.(aa_scod) = Sort.is_propositional s) l ->
  interp g v γ (mkApps f l) ≡ appsA s (interp g v γ f) (map (fun a => interp g v γ a.(aa_arg)) l).
Proof.
  intros hl. destruct l as [|a l]; [reflexivity|]. cbn [map appsA]. destruct (Sort.is_propositional s) eqn:hs.
  - apply mkApps_prop; [discriminate|]. eapply Forall_impl; [exact hl|]. intros x hx. now rw hx.
  - change (apps (interp g v γ f) (interp g v γ (aa_arg a) :: map (fun a => interp g v γ (aa_arg a)) l))
      with (apps (interp g v γ f) (map (fun a => interp g v γ a.(aa_arg)) (a :: l))).
    apply interp_mkApps_rel. eapply Forall_impl; [exact hl|]. intros x hx. now rw hx.
Qed.

(** ** What [branch_call] checks of a call it replaces *)

Record find_ih_res (k nih m k' : nat) (spine : list app_annot) (idx : list term) (bargs rest : list app_annot)
    (l : list FixShape.ih_entry) (q : nat) (r : term) : Type := {
  fr_i : nat;
  fr_e : FixShape.ih_entry;
  fr_nth : nth_error l fr_i = Some fr_e;
  fr_pos : fr_e.(FixShape.ih_pos) = m;
  fr_def : fr_e.(FixShape.ih_def) = k';
  fr_len : #|bargs| = #|fr_e.(FixShape.ih_tele)|;
  fr_idx : idx = map (fun t => subst (List.rev (map aa_arg bargs)) 0
                         (lift (k + nih - (q + fr_i)) #|fr_e.(FixShape.ih_tele)| t)) fr_e.(FixShape.ih_idx);
  fr_spine : forallb (fun a => Sort.is_propositional a.(aa_scod) == Sort.is_propositional fr_e.(FixShape.ih_sort)) spine;
  fr_bargs : forallb (fun a => Sort.is_propositional a.(aa_scod) == Sort.is_propositional fr_e.(FixShape.ih_ysort)) bargs;
  fr_r : r = mkApps (tRel (k + nih - 1 - (q + fr_i)))
    (app_spine (lift_context (k + nih - (q + fr_i)) 0 fr_e.(FixShape.ih_tele)) fr_e.(FixShape.ih_sort)
       (lift (k + nih - (q + fr_i)) #|fr_e.(FixShape.ih_tele)| fr_e.(FixShape.ih_body)) (map aa_arg bargs) ++ rest) }.

Lemma find_ih_spec k nih m k' spine idx bargs rest l : forall q r,
  FixShape.find_ih k nih m k' spine idx bargs rest l q = Some r -> find_ih_res k nih m k' spine idx bargs rest l q r.
Proof.
  induction l as [|e l IH]; intros q r h; cbn in h; [discriminate|].
  destruct ((FixShape.ih_pos e =? m) && (FixShape.ih_def e =? k')) eqn:hm.
  - apply andb_prop in hm as [hm1 hm2]. apply Nat.eqb_eq in hm1, hm2.
    destruct ((#|bargs| =? #|FixShape.ih_tele e|) && _ && _ && _) eqn:hc; [|discriminate].
    apply andb_prop in hc as [hc h4]. apply andb_prop in hc as [hc h3]. apply andb_prop in hc as [h1 h2].
    apply Nat.eqb_eq in h1. apply eqb_eq in h2. injection h as <-.
    unshelve econstructor; [exact 0|exact e|..]; try assumption; try reflexivity; rw Nat.add_0_r; [exact h2|reflexivity].
  - destruct (IH _ _ h) as [i e' hn hp hd hl hi hs hb hr].
    unshelve econstructor; [exact (S i)|exact e'|..]; try assumption.
    + rw hi. now replace (S q + i) with (q + S i) by lia.
    + rw hr. now replace (S q + i) with (q + S i) by lia.
Qed.

Record branch_call_res (nB nfixed nrest nidx : nat) (nidxs : list nat) (ihs : list FixShape.ih_entry)
    (k k' : nat) (stk : list app_annot) (r : term) : Type := {
  bc_len : nfixed + nth k' nidxs 0 < #|stk|;
  bc_fixed : forall j, j < nfixed -> ∑ a, (nth_error stk j = Some a) ×
    (a.(aa_arg) = tRel (k + #|ihs| + nB + nrest + nidx + nfixed - j));
  bc_recarg : app_annot;
  bc_jj : nat;
  bc_bargs : list app_annot;
  bc_nth : nth_error stk (nfixed + nth k' nidxs 0) = Some bc_recarg;
  bc_dec : decompose_app bc_recarg.(aa_arg) = (tRel bc_jj, bc_bargs);
  bc_jj_lo : k + #|ihs| <= bc_jj;
  bc_jj_hi : bc_jj < k + #|ihs| + nB;
  bc_find : FixShape.find_ih k #|ihs| (bc_jj - k - #|ihs|) k' (firstn (nfixed + nth k' nidxs 0 + 1) stk)
    (map aa_arg (firstn (nth k' nidxs 0) (skipn nfixed stk))) bc_bargs
    (skipn (nfixed + nth k' nidxs 0 + 1) stk) ihs 0 = Some r }.

Lemma branch_call_spec nB nfixed nrest nidx nidxs ihs k k' stk r :
  FixShape.branch_call nB nfixed nrest nidx nidxs ihs k k' stk = Some r ->
  branch_call_res nB nfixed nrest nidx nidxs ihs k k' stk r.
Proof.
  unfold FixShape.branch_call. cbv zeta.
  destruct (#|stk| <=? nfixed + nth k' nidxs 0) eqn:hl; [discriminate|]. apply Nat.leb_gt in hl.
  destruct (forallb _ (seq 0 nfixed)) eqn:hf; cbn [negb]; [|discriminate].
  destruct (nth_error stk (nfixed + nth k' nidxs 0)) as [a|] eqn:ha; [|discriminate].
  destruct (decompose_app (aa_arg a)) as [hd bargs] eqn:hdec.
  destruct hd; try discriminate.
  destruct ((k + #|ihs| <=? n) && (n <? k + #|ihs| + nB)) eqn:hn; [|discriminate].
  apply andb_prop in hn as [hn1 hn2]. apply Nat.leb_le in hn1. apply Nat.ltb_lt in hn2.
  intros h. unshelve econstructor; [exact a|exact n|exact bargs|..]; try assumption.
  intros j hj. have hin := proj1 (forallb_forall _ _) hf j ltac:(apply in_seq; lia). cbn in hin.
  destruct (nth_error stk j) as [b|] eqn:hb; [|discriminate]. apply eqb_eq in hin. exact (b; (eq_refl, hin)).
Qed.

(** ** The values of the induction hypotheses of a branch

    Built outermost first, each read in the environment of the branch and
    of the hypotheses before it. *)
Fixpoint ihfold (F : FixShape.ih_entry -> (nat -> ZFSet) -> ZFSet) (BE : nat -> ZFSet) (acc : list ZFSet)
    (l : list FixShape.ih_entry) : list ZFSet :=
  match l with
  | [] => acc
  | ie :: l => ihfold F BE (F ie (ctx_env #|acc| acc BE) :: acc) l
  end.

Lemma ihfold_app F BE acc l1 l2 : ihfold F BE acc (l1 ++ l2) = ihfold F BE (ihfold F BE acc l1) l2.
Proof. induction l1 as [|ie l1 IH] in acc |- *; [reflexivity|apply IH]. Qed.

Lemma ihfold_suffix F BE l : forall acc, ∑ X, (ihfold F BE acc l = X ++ acc) × (#|X| = #|l|).
Proof.
  induction l as [|ie l IH]; intros acc; [exists []; split; reflexivity|].
  destruct (IH (F ie (ctx_env #|acc| acc BE) :: acc)) as [X [hX hl]].
  exists (X ++ [F ie (ctx_env #|acc| acc BE)]). split; [cbn; rw hX -app_assoc; reflexivity|].
  rw length_app hl. cbn. lia.
Qed.

Lemma ihfold_length F BE l : #|ihfold F BE [] l| = #|l|.
Proof. destruct (ihfold_suffix F BE l []) as [X [hX hl]]. rw hX app_nil_r. exact hl. Qed.

Lemma ihfold_env F BE l q ie : nth_error l q = Some ie ->
  let A := ihfold F BE [] (firstn q l) in
  let Ea := ctx_env #|l| (ihfold F BE [] l) BE in
  (#|A| = q) × (Ea (#|l| - S q) = F ie (ctx_env q A BE)) × Box (forall i, Ea (#|l| - q + i) ≡ ctx_env q A BE i).
Proof.
  intros hq A Ea. have hql := nth_error_Some_length hq.
  have hAl : #|A| = q by (unfold A; rw ihfold_length length_firstn; lia).
  have hl : l = firstn q l ++ ie :: skipn (S q) l.
  { rw -{1}(firstn_skipn q l). f_equal. clear -hq. induction l as [|a l IH] in q, hq |- *; [destruct q; discriminate|].
    destruct q as [|q]; cbn in hq |- *; [now injection hq as ->|exact (IH _ hq)]. }
  have hfold : ihfold F BE [] l = ihfold F BE (F ie (ctx_env q A BE) :: A) (skipn (S q) l).
  { rw {1}hl ihfold_app. cbn [ihfold]. fold A. now rw hAl. }
  destruct (ihfold_suffix F BE (skipn (S q) l) (F ie (ctx_env q A BE) :: A)) as [X [hX hXl]].
  rw length_skipn in hXl.
  split; [exact hAl|split].
  - unfold Ea, ctx_env. rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : #|l| - S q < #|l|)) hfold hX.
    rw app_nth2; [lia|]. now replace (#|l| - S q - #|X|) with 0 by lia.
  - constructor. intros i. unfold Ea, ctx_env.
    destruct (Nat.ltb_spec i q) as [hi|hi].
    + rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : #|l| - q + i < #|l|)) hfold hX.
      rw app_nth2; [lia|]. now replace (#|l| - q + i - #|X|) with (S i) by lia.
    + rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : #|l| <= #|l| - q + i)).
      now replace (#|l| - q + i - #|l|) with (i - q) by lia.
Qed.

Lemma appsA_rel s F l : Sort.is_propositional s = false -> appsA s F l = apps F l.
Proof. intros hs. destruct l; cbn; [reflexivity|now rw hs]. Qed.

Lemma pair_inhabited a b : exS ZFSet (fun y => y ∈ ⟨ a ; b ⟩).
Proof. exists (setSingl a). apply (sndS (ZFinpairing _ _ _)). left. reflexivity. Qed.

Lemma nth_map_firstn {A} (f : A -> ZFSet) l n j a : j < n -> nth_error l j = Some a -> nth j (map f (firstn n l)) ∅ = f a.
Proof.
  induction l as [|b l IH] in n, j |- *; [destruct j; discriminate|].
  destruct n as [|n]; [lia|]. destruct j as [|j]; cbn; [now intros _ [= ->]|]. intros hj hn. apply IH; [lia|exact hn].
Qed.

Lemma skipn_nth_error {A} (l : list A) n x : nth_error l n = Some x -> skipn n l = x :: skipn (S n) l.
Proof.
  induction l as [|b l IH] in n |- *; [destruct n; discriminate|].
  destruct n as [|n]; cbn; [now intros [= ->]|]. apply IH.
Qed.

Lemma firstn_split3 {A} (l : list A) a b x : nth_error l (a + b) = Some x ->
  firstn (a + b + 1) l = firstn a l ++ firstn b (skipn a l) ++ [x].
Proof.
  intros h. rw firstn_add firstn_add (skipn_nth_error _ _ _ h) app_assoc. reflexivity.
Qed.

Section FixType.
  Context {cf : checker_flags} (Σ : global_env_ext) (g : genv) (hg : genv_ok g).
  Context (hctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
  Context (hclosed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl).
  Context (hbranch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    forall cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
    g.(g_branch) ind k u v pv cv ≡ branch_sem g mdecl idecl k u v pv cv).
  Context (hind_sub : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> satisfies v (global_ext_constraints Σ) ->
    x ∈ g.(g_ind) ind u v args -> x ∈ ind_sem g mdecl idecl u v args).
  Context (mfix : mfixpoint) (shapes : list FixShape.fix_def_shape) (kn : kername)
    (mdecl : mutual_inductive_body) (obs : list fix_obligation).
  Context (hmap : map_option_out (map (FixShape.def_shape Σ) mfix) = Some shapes).
  Context (hlookup : lookup_env Σ kn = Some (InductiveDecl mdecl)).
  Context (hkn : forall k sh, nth_error shapes k = Some sh -> sh.(FixShape.fs_ind).(inductive_mind) = kn).
  Context (hdefs : forall k sh, nth_error shapes k = Some sh ->
    ∑ obk, (FixShape.def_obligations kn mdecl #|mfix| shapes sh = Some obk) ×
      (forall P : fix_obligation -> Type, All P obs -> All P obk)).
  (** The definitions are into types up to their arguments after the
      recursive one. *)
  Context (hrelm : forall k d sh, nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    relprods (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype)).
  (** The parameters of a value of an inductive type fit, the eliminations
      of a proposition into a type are those of a singleton, and the matches
      of the definitions are at a consistent instance and at an allowed
      elimination (their typing says so). *)
  Context (hpfit : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> satisfies v (global_ext_constraints Σ) ->
    x ∈ g.(g_ind) ind u v args -> pars_fit g mdecl (subst_instance_valuation u v) args).
  Context (hsingle_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0).
  Context (hsingle_args : forall ind mdecl idecl (s : sort) cdecl u v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
    all_in (fun x => x ≡ ∅) bs).
  Context (hcasety : forall k sh, nth_error shapes k = Some sh ->
    consistent_instance_ext Σ mdecl.(ind_universes) sh.(FixShape.fs_p).(puinst) ×
    (forall idecl, nth_error mdecl.(ind_bodies) sh.(FixShape.fs_ind).(inductive_ind) = Some idecl ->
       is_allowed_ind_elimination idecl.(ind_kelim) sh.(FixShape.fs_p).(psort))).

  Lemma ty_shapes_length : #|shapes| = #|mfix|.
  Proof. rw -(map_option_out_length _ _ hmap) length_map. reflexivity. Qed.

  Lemma ty_shape_facts k d sh :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh -> shape_facts Σ d sh.
  Proof.
    intros hk hsh. destruct (map_option_out_nth _ _ _ _ _ hmap hk) as [sh' [h1 h2]].
    rw hsh in h2. injection h2 as <-. exact (def_shape_facts _ _ _ h1).
  Qed.

  Lemma ty_def_of_shape k sh : nth_error shapes k = Some sh -> ∑ d, nth_error mfix k = Some d.
  Proof.
    intros hsh. destruct (nth_error mfix k) as [d|] eqn:hk; [exact (d; eq_refl)|].
    apply nth_error_None in hk. have := nth_error_Some_length hsh. rw ty_shapes_length. lia.
  Qed.

  Lemma ty_shape_of_def k d : nth_error mfix k = Some d -> ∑ sh, nth_error shapes k = Some sh.
  Proof.
    intros hk. destruct (nth_error shapes k) as [sh|] eqn:hsh; [exact (sh; eq_refl)|].
    apply nth_error_None in hsh. have := nth_error_Some_length hk. rw ty_shapes_length in hsh. lia.
  Qed.

  Lemma ty_sf_mdecl k d sh (sf : shape_facts Σ d sh) : nth_error shapes k = Some sh -> sf_mdecl _ _ _ sf = mdecl.
  Proof. intros hsh. exact (shape_mdecl _ _ _ _ _ sf hlookup (hkn _ _ hsh)). Qed.

  Lemma ty_declared k sh idecl : nth_error shapes k = Some sh ->
    nth_error mdecl.(ind_bodies) sh.(FixShape.fs_ind).(inductive_ind) = Some idecl ->
    declared_inductive Σ sh.(FixShape.fs_ind) mdecl idecl.
  Proof.
    intros hsh hj. split; [|exact hj]. rw (hkn _ _ hsh). exact (lookup_global_Some_if_In _ _ _ hlookup).
  Qed.

  (** The number of uniform parameters of the block. *)
  Local Abbreviation nup := (FixShape.uniform_prefix kn mdecl).

  Lemma ty_nup k d sh (sf : shape_facts Σ d sh) : nth_error shapes k = Some sh -> sh.(FixShape.fs_nup) = nup.
  Proof. intros hsh. exact (shape_nup _ _ _ _ _ sf hlookup (hkn _ _ hsh)). Qed.

  (** The number of arguments of a node, and the match under them. *)
  Definition tm (k : nat) : nat :=
    match nth_error mfix k, nth_error shapes k with
    | Some d, Some sh => S d.(rarg) + #|sh.(FixShape.fs_rest)|
    | _, _ => 0
    end.

  Definition tinner (k : nat) : term :=
    match nth_error shapes k with
    | Some sh => tCase sh.(FixShape.fs_ci) sh.(FixShape.fs_p) (tRel #|sh.(FixShape.fs_rest)|) sh.(FixShape.fs_brs)
    | None => tRel 0
    end.

  Lemma tm_eq k d sh : nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    tm k = S d.(rarg) + #|sh.(FixShape.fs_rest)|.
  Proof. intros hk hsh. unfold tm. now rw hk hsh. Qed.

  Lemma tinner_eq k sh : nth_error shapes k = Some sh ->
    tinner k = tCase sh.(FixShape.fs_ci) sh.(FixShape.fs_p) (tRel #|sh.(FixShape.fs_rest)|) sh.(FixShape.fs_brs).
  Proof. intros hsh. unfold tinner. now rw hsh. Qed.

  (** The binders of a definition as its type declares them, the
      recursive argument's at its declared, possibly lifted, type. *)
  Lemma shape_strip d sh (sf : shape_facts Σ d sh) :
    FixShape.strip_prods (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype) =
    Some (sh.(FixShape.fs_rest) ++ vass (sf_na _ _ _ sf) (sf_sA0 _ _ _ sf) (sf_X _ _ _ sf) :: sf_Δ _ _ _ sf,
          sh.(FixShape.fs_core)).
  Proof. exact (strip_prods_add _ _ _ _ _ _ _ (sf_stripB _ _ _ sf) (strip_prods_s_strip _ _ _ _ _ _ (sf_rest _ _ _ sf))). Qed.

  (** The values of those binders are values of the shape's telescope,
      whose recursive argument is at the inductive. *)
  Lemma shape_sat v d sh (sf : shape_facts Σ d sh) γ e :
    e ∈ dsetp g v (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype) γ ->
    sat_ass g v (tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e) (sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele)).
  Proof.
    intros he. rw (sf_tele _ _ _ sf).
    refine (sat_ass_swap_ty g v _ _ _ _ _ _ _ _ _ (strip_prods_sat g v _ _ _ _ γ e (shape_strip _ _ sf) he)).
    intros γ'. apply sf_X_interp.
  Qed.

  Lemma shape_tlist v d sh (sf : shape_facts Σ d sh) γ e :
    e ∈ dsetp g v (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype) γ ->
    tsat g v (List.rev (sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele))) γ
      (tlist (S d.(rarg) + #|sh.(FixShape.fs_rest)|) e).
  Proof.
    intros he. have h := strip_prods_tlist g v _ _ _ _ γ e (shape_strip _ _ sf) he.
    rw (sf_tele _ _ _ sf). rw List.rev_app_distr in h. rw List.rev_app_distr.
    cbn [List.rev] in h |- *. rw -!app_assoc in h. rw -!app_assoc. cbn [Datatypes.app] in h |- *.
    refine (tsat_swap_ty g v _ _ _ _ _ _ _ _ _ _ h). intros γ'. apply sf_X_interp.
  Qed.

  Lemma shape_tele_length d sh (sf : shape_facts Σ d sh) : #|sh.(FixShape.fs_tele)| = S d.(rarg).
  Proof. rw (sf_tele _ _ _ sf). exact (strip_prods_length _ _ _ _ (sf_stripB _ _ _ sf)). Qed.

  Context (v : valuation) (γ : nat -> ZFSet).
  Context (hobm : All (fun ob => Box (interp g v γ (ob_lambda ob) ∈ interp g v γ (ob_pi ob))) obs).
  Context (hvsat : satisfies v (global_ext_constraints Σ)).

  (** ** The constructor at a node

      At a node of a definition, the value of the recursive argument is the
      value of a constructor, whose branch has an obligation. *)
  Record node_data (d : def sort term) (sh : FixShape.fix_def_shape) (sf : shape_facts Σ d sh) (e : ZFSet) : Type := {
    nd_idecl : one_inductive_body;
    nd_inds : list term;
    nd_c : nat;
    nd_cdecl : constructor_body;
    nd_br : branch term;
    nd_ob : fix_obligation;
    nd_bs : list ZFSet;
    nd_decl : declared_inductive Σ sh.(FixShape.fs_ind) mdecl nd_idecl;
    nd_wfp : wf_predicateb mdecl nd_idecl sh.(FixShape.fs_p);
    nd_pctx : #|sh.(FixShape.fs_p).(pcontext)| = S sh.(FixShape.fs_nidxT);
    nd_psort : Sort.is_propositional sh.(FixShape.fs_p).(psort) = Sort.is_propositional sh.(FixShape.fs_score);
    nd_pars : map_option_out (map (FixShape.abstract (#|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)|) #|mfix| 0
      FixShape.no_call 0 []) sh.(FixShape.fs_p).(pparams)) = Some sh.(FixShape.fs_pars);
    nd_ctor : nth_error nd_idecl.(ind_ctors) nd_c = Some nd_cdecl;
    nd_brn : nth_error sh.(FixShape.fs_brs) nd_c = Some nd_br;
    nd_bo : FixShape.branch_obligation kn mdecl nd_idecl #|mfix| shapes sh (ob_pred sh nd_inds) nd_c nd_cdecl nd_br =
      Some nd_ob;
    nd_obm : interp g v γ (ob_lambda nd_ob) ∈ interp g v γ (ob_pi nd_ob);
    nd_obin : forall P : fix_obligation -> Type, All P obs -> P nd_ob;
    nd_bsl : #|nd_bs| = context_assumptions nd_cdecl.(cstr_args);
    nd_bsat : tsat g (subst_instance_valuation sh.(FixShape.fs_p).(puinst) v) (ctel nd_cdecl)
      (penv g (subst_instance_valuation sh.(FixShape.fs_p).(puinst) v) mdecl
         (map (interp g v (tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e)) sh.(FixShape.fs_pars))) nd_bs;
    nd_x : tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e #|sh.(FixShape.fs_rest)| ≡ ctor_val nd_idecl nd_c nd_bs;
    nd_ci : cindices g (subst_instance_valuation sh.(FixShape.fs_p).(puinst) v) mdecl nd_cdecl
        (map (interp g v (tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e)) sh.(FixShape.fs_pars)) nd_bs ≡
      map (interp g v (tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e))
        (map (lift0 (S #|sh.(FixShape.fs_rest)|)) (skipn mdecl.(ind_npars) (sf_args _ _ _ sf)));
    nd_pfit : tsat g (subst_instance_valuation sh.(FixShape.fs_p).(puinst) v) (ptel mdecl) junk
      (map (interp g v (tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e)) sh.(FixShape.fs_pars)) }.

  Lemma node_dec k d sh (sf : shape_facts Σ d sh) e (Q : SProp) :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    e ∈ dsetp g v (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype) γ ->
    (node_data d sh sf e -> Q) -> Q.
  Proof.
    intros hk hsh he hQ.
    have hmd := ty_sf_mdecl _ _ _ sf hsh.
    destruct (hdefs _ _ hsh) as [obk [hdo hall]].
    destruct (def_obligations_facts _ _ _ _ _ _ hdo) as [idecl inds hnth hkel hwfp hwfb hpars hpu hpctx hps hobs'].
    have hd := ty_declared _ _ _ hsh hnth.
    set (nrest := #|sh.(FixShape.fs_rest)|).
    set (N := tenvn (S d.(rarg) + nrest) γ e).
    (* the value of the recursive argument *)
    have hsat := shape_sat v _ _ sf γ e he.
    have hx := sat_ass_app_r _ _ _ _ _ hsat. rw (sf_tele _ _ _ sf) in hx. destruct hx as [_ hx].
    cbv beta iota delta [vass decl_body decl_type] in hx. cbn [interp] in hx. rw Nat.add_0_r in hx.
    set (a := map (interp g v (fun n => N (#|FixShape.fs_rest sh| + S n))) (sf_args _ _ _ sf)) in hx.
    have hxs := hind_sub _ _ _ _ _ _ _ hd (or_intror hkel) hvsat hx.
    have hpf := hpfit _ _ _ _ _ _ _ hd (or_intror hkel) hvsat hx. destruct hpf as [_ hpf].
    unfold ind_sem in hxs. apply ZFincomp in hxs. destruct hxs as [_ [c [bs [hxc hfit]]]].
    unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) c) as [cdecl|] eqn:hc; [|destruct hfit].
    destruct hfit as [hbsl [hts hci]].
    (* its branch *)
    have hbrl : #|idecl.(ind_ctors)| = #|sh.(FixShape.fs_brs)|.
    { have h := wf_branchesP idecl sh.(FixShape.fs_brs). rw hwfb in h. inversion h as [h'|]. exact (Forall2_length h'). }
    destruct (nth_error sh.(FixShape.fs_brs) c) as [br|] eqn:hbr.
    2:{ apply nth_error_None in hbr. have := nth_error_Some_length hc. lia. }
    destruct (hobs' c cdecl br hc hbr) as [ob [hob hobn]].
    destruct (All_nth_error _ _ _ _ _ (hall _ hobm) hobn) as [hobm'].
    (* the parameters and indices, at the node *)
    assert (hNs : forall n, N (#|FixShape.fs_rest sh| + S n) ≡ N (S nrest + n)).
    { intros n. now rw Nat.add_succ_r. }
    have hnp := sf_npars _ _ _ sf. rw hmd in hnp.
    assert (hpv : firstn mdecl.(ind_npars) a ≡ map (interp g v N) sh.(FixShape.fs_pars)).
    { rw (sf_pars _ _ _ sf) hmd. refine (sym (trans (map_interp_lift0k _ _ _ _ _) _)).
      unfold a. rw firstn_map. apply map_interp_env. intros n. exact (sym (hNs n)). }
    assert (hiv : skipn mdecl.(ind_npars) a ≡
                  map (interp g v N) (map (lift0 (S nrest)) (skipn mdecl.(ind_npars) (sf_args _ _ _ sf)))).
    { refine (sym (trans (map_interp_lift0k _ _ _ _ _) _)).
      unfold a. rw skipn_map. apply map_interp_env. intros n. exact (sym (hNs n)). }
    rw -hpu in hts hci hpf.
    apply hQ. unshelve econstructor.
    - exact idecl.
    - exact inds.
    - exact c.
    - exact cdecl.
    - exact br.
    - exact ob.
    - exact bs.
    - exact hd.
    - exact hwfp.
    - exact hpctx.
    - exact hps.
    - exact hpars.
    - exact hc.
    - exact hbr.
    - exact hob.
    - exact hobm'.
    - intros P hP. exact (All_nth_error _ _ _ _ _ (hall _ hP) hobn).
    - exact (eqS_nat _ _ hbsl).
    - exact (transpS (fun pv => tsat g _ (ctel cdecl) (penv g _ mdecl pv) bs) hpv hts).
    - exact hxc.
    - exact (trans (fequal (fun pv => cindices g (subst_instance_valuation sh.(FixShape.fs_p).(puinst) v) mdecl cdecl pv bs)
                (sym hpv)) (trans hci hiv)).
    - exact (transpS (fun pv => tsat g _ (ptel mdecl) junk pv) hpv hpf).
  Qed.

  (** ** The match at a node

      The block's functions bound under the arguments of a node, the
      definition's match at the node is the branch of the constructor of the
      value of its recursive argument. *)
  Definition Eo (m : nat) (l : list ZFSet) (e : ZFSet) : nat -> ZFSet := tenvn m (ctx_env #|mfix| (List.rev l) γ) e.

  Lemma loc_node m l e : #|l| = #|mfix| -> LocRel m #|mfix| (Eo m l e) (tenvn m γ e).
  Proof.
    intros hl. split.
    - intros i hi. exact (sym (tenvn_fix_lt _ _ _ _ _ _ hi)).
    - intros i hi. rw Nat.add_0_r. have hrl : #|List.rev l| = #|mfix| by rw List.length_rev.
      exact (sym (tenvn_fix_ge m #|mfix| (List.rev l) γ e i hrl hi)).
  Qed.

  Lemma pars_node d sh (sf : shape_facts Σ d sh) l e :
    #|l| = #|mfix| ->
    map_option_out (map (FixShape.abstract (#|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)|) #|mfix| 0
      FixShape.no_call 0 []) sh.(FixShape.fs_p).(pparams)) = Some sh.(FixShape.fs_pars) ->
    map (interp g v (Eo (S d.(rarg) + #|sh.(FixShape.fs_rest)|) l e)) sh.(FixShape.fs_p).(pparams) ≡
    map (interp g v (tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e)) sh.(FixShape.fs_pars).
  Proof.
    intros hl hp. have h2 := map_option_out_map_inv _ _ _ hp. clear hp.
    have hm : #|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)| = S d.(rarg) + #|sh.(FixShape.fs_rest)|
      by (rw (shape_tele_length _ _ sf); lia).
    rw hm in h2.
    induction h2 as [|t r l1 l2 htr _ IH]; cbn; [reflexivity|].
    refine (fequal2 (fun x y => x :: y) _ IH).
    exact (sym (abstract_loc_sem g v _ _ FixShape.no_call (fun _ _ _ => eq_refl) t r _ _ htr (loc_node _ _ _ hl))).
  Qed.

  Lemma case_node k d sh (sf : shape_facts Σ d sh) e (nd : node_data d sh sf e) l :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh -> #|l| = #|mfix| ->
    let m := S d.(rarg) + #|sh.(FixShape.fs_rest)| in
    interp g v (Eo m l e) (tCase sh.(FixShape.fs_ci) sh.(FixShape.fs_p) (tRel #|sh.(FixShape.fs_rest)|) sh.(FixShape.fs_brs)) ≡
    interp g v (branch_env g v mdecl (nd_cdecl _ _ _ _ nd) sh.(FixShape.fs_p).(puinst)
                  (map (interp g v (tenvn m γ e)) sh.(FixShape.fs_pars)) (nd_bs _ _ _ _ nd) (Eo m l e)) (nd_br _ _ _ _ nd).(bbody).
  Proof.
    intros hk hsh hl m. destruct nd as [idecl inds c cdecl br ob bs hd hwfp hpctx hps hpars hc hbr hbo hobm' hobin hbsl hbs hx hci hpf].
    cbn [nd_cdecl nd_bs nd_br].
    destruct (branch_obligation_inv _ _ _ _ _ _ _ _ _ _ _ hbo) as [hbl _].
    destruct (shape_rel _ _ _ sf (hrelm _ _ _ hk hsh)) as [_ [_ hsc]].
    have hps' : Sort.is_propositional sh.(FixShape.fs_p).(psort) = false by (rw hps; exact hsc).
    destruct (hcasety _ _ hsh) as [hcons hel].
    have hmd := ty_sf_mdecl _ _ _ sf hsh.
    assert (hpvl : #|map (interp g v (tenvn m γ e)) sh.(FixShape.fs_pars)| = context_assumptions mdecl.(ind_params)).
    { rw length_map (sf_pars _ _ _ sf) length_map length_firstn -(ic_npars _ _ _ (hclosed _ _ _ hd)) -hmd.
      have := sf_npars _ _ _ sf. lia. }
    rw interp_tCase hps hsc.
    have hd' : declared_inductive Σ sh.(FixShape.fs_ci).(ci_ind) mdecl idecl by (rw (sf_ci _ _ _ sf); exact hd).
    assert (hcv : interp g v (Eo m l e) (tRel #|sh.(FixShape.fs_rest)|) ≡ ctor_val idecl c bs).
    { cbn [interp]. refine (trans (tenvn_fix_lt _ _ _ _ _ _ _) hx). unfold m. lia. }
    refine (trans (fequal (fun pv => case_val g v (Eo m l e) sh.(FixShape.fs_ci) sh.(FixShape.fs_p) sh.(FixShape.fs_brs) pv
                             (interp g v (Eo m l e) (tRel #|sh.(FixShape.fs_rest)|)))
                    (pars_node d sh sf l e hl hpars)) _).
    exact (case_select Σ g hbranch hsingle_ctors hsingle_args v _ _ _ _ mdecl idecl c cdecl br bs _ _ _
             hd' hc hbr hbl hbsl hps' (hel _ (proj2 hd)) hcons hvsat hpvl hpf hbs hcv).
  Qed.

  Lemma ctx_env_nil E i : ctx_env 0 [] E i = E i.
  Proof. unfold ctx_env. cbn. now rw Nat.sub_0_r. Qed.

  (** The environment of a branch at a node, without induction hypotheses,
      against the one with the block's functions. *)
  Lemma branch_loc cdecl pu pv bs m l e :
    #|l| = #|mfix| ->
    LocRel (#|cdecl.(cstr_args)| + m) #|mfix| (branch_env g v mdecl cdecl pu pv bs (Eo m l e))
      (ctx_env 0 [] (branch_env g v mdecl cdecl pu pv bs (tenvn m γ e))).
  Proof.
    intros hl. set (nB := #|cdecl.(cstr_args)|). split.
    - intros i hi. rw ctx_env_nil. destruct (Nat.ltb_spec i nB) as [h|h].
      + refine (trans (branch_env_arg _ _ _ _ _ _ _ _ _ h) (sym (branch_env_arg _ _ _ _ _ _ _ _ _ h))).
      + replace i with (nB + (i - nB)) by lia.
        refine (trans (branch_env_shift _ _ _ _ _ _ _ _ _) (sym (trans (branch_env_shift _ _ _ _ _ _ _ _ _) _))).
        apply tenvn_fix_lt. lia.
    - intros i hi. rw ctx_env_nil Nat.add_0_r.
      have e1 := branch_env_shift g v mdecl cdecl pu pv bs (tenvn m γ e) (i - #|mfix| - nB).
      have e2 := branch_env_shift g v mdecl cdecl pu pv bs (Eo m l e) (i - nB).
      fold nB in e1, e2.
      replace (nB + (i - #|mfix| - nB)) with (i - #|mfix|) in e1 by lia.
      replace (nB + (i - nB)) with i in e2 by lia.
      refine (trans e1 (sym (trans e2 _))).
      have hrl : #|List.rev l| = #|mfix| by rw List.length_rev.
      refine (trans (tenvn_fix_ge m #|mfix| (List.rev l) γ e (i - nB) hrl ltac:(lia)) _).
      now replace (i - nB - #|mfix|) with (i - #|mfix| - nB) by lia.
  Qed.

  (** The nodes of the block, by definition. *)
  Lemma node_cases k e (Q : SProp) :
    fnodes g v γ mfix tm (k, e) ->
    (forall d sh, nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
       e ∈ dsetn g v (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype) γ -> Q) -> Q.
  Proof.
    intros ht hQ. destruct (fnodes_inv _ _ _ _ _ _ ht) as [hk [he]]. cbn in hk, he.
    destruct (nth_error mfix k) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
    destruct (ty_shape_of_def _ _ hd) as [sh hsh].
    unfold fdty in he. rw hd (tm_eq _ _ _ hd hsh) in he. exact (hQ d sh eq_refl hsh he).
  Qed.

  Lemma fstep_node k d sh e rec :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    fstep g v γ mfix tm tinner (k, e) rec =
    interp g v (Eo (S d.(rarg) + #|sh.(FixShape.fs_rest)|) (fvals g v γ mfix tm rec) e)
      (tCase sh.(FixShape.fs_ci) sh.(FixShape.fs_p) (tRel #|sh.(FixShape.fs_rest)|) sh.(FixShape.fs_brs)).
  Proof. intros hk hsh. unfold fstep, finner. cbn [fst snd]. rw (tm_eq _ _ _ hk hsh) (tinner_eq _ _ hsh). reflexivity. Qed.

  Lemma fconcl_node k d sh e :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    fconcl g v γ mfix tm (k, e) = interp g v (tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e) sh.(FixShape.fs_core).
  Proof.
    intros hk hsh. have sf := ty_shape_facts _ _ _ hk hsh. unfold fconcl, fdty. cbn [fst snd].
    rw hk (tm_eq _ _ _ hk hsh) (strip_prods_concl _ _ _ _ (shape_strip _ _ sf)). reflexivity.
  Qed.

  Lemma tm_rel k : k < #|mfix| -> relprods (tm k) (fdty mfix k).
  Proof.
    intros hk. destruct (nth_error mfix k) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
    destruct (ty_shape_of_def _ _ hd) as [sh hsh]. unfold fdty. rw hd (tm_eq _ _ _ hd hsh). exact (hrelm _ _ _ hd hsh).
  Qed.

  Lemma tm_strip k : k < #|mfix| -> FixShape.strip_lambdas (tm k) (fdbody mfix k) = Some (tinner k).
  Proof.
    intros hk. destruct (nth_error mfix k) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
    destruct (ty_shape_of_def _ _ hd) as [sh hsh]. have sf := ty_shape_facts _ _ _ hd hsh.
    unfold fdbody. rw hd (tm_eq _ _ _ hd hsh) (tinner_eq _ _ hsh). exact (sf_body _ _ _ sf).
  Qed.

  (** ** Blocks over a family with recursive arguments

      The types of the family may be propositions (a large elimination of a
      recursive proposition, such as an accessibility predicate, is a
      singleton elimination).  The block hypotheses of [fix_ok_prop_block] (the same uniform
      parameters [Pf] and instance [u0] of the type of every recursive
      argument, under the common fixed arguments [Δf]; recursive arguments
      of the constructors at the block's own instance and uniform
      parameters; the non-uniform parameters and indices of a value of the
      block in the binders [Δ_idx] of the definitions), with
      the induction principle on the values of the block, and [headok] of
      the types of the definitions and of the closed forms of the
      obligations, and the replacement property of the obligations
      ([PabsT]): a call and the induction hypothesis replacing it agree
      where the arguments of the hypothesis are in its domains. *)
  Section Rec.
  (** The context [Γ0] of the block, satisfied by [γ], and the replacement
      property of the obligations, typed in it. *)
  Context (Γ0 : context) (hγ0 : sat_ctx g v γ Γ0).
  Context (hobabs : All (fun ob => PabsT Σ g Γ0 (ob_lambda ob)) obs).
  Context (Δf : context) (hfixed : forall k sh, nth_error shapes k = Some sh -> sh.(FixShape.fs_fixed) = Δf).
  Context (Pf : list term) (u0 : Instance.t).
  Context (hpars : forall k sh, nth_error shapes k = Some sh ->
    firstn sh.(FixShape.fs_nup) sh.(FixShape.fs_pars) =
      map (lift0 (S #|sh.(FixShape.fs_rest)| + sh.(FixShape.fs_nidx))) Pf /\
    sh.(FixShape.fs_u) = u0).
  Context (hu0 : #|u0| = #|abstract_instance mdecl.(ind_universes)|).
  Context (hrecarg : forall j idecl c cdecl q dd Δd ind' u' args' s',
    nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) c = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn ->
    u' = abstract_ind_instance mdecl /\
    map PCUICInductiveRenaming.strip_lifts (firstn nup args') = firstn nup (to_extended_list_k mdecl.(ind_params) (#|Δd| + (#|cdecl.(cstr_args)| - S q)))).
  Context (hrec : forall P, rec_step g kn mdecl u0 v P ->
    forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u0 v a -> P j a x).
  Context (hok : forall k, k < #|mfix| -> headok g v γ (fdty mfix k)).
  Context (hobh : All (fun ob => Box (headok g v γ (ob_pi ob))) obs).

  (** The values of the fixed arguments, in front of those of [Γ]. *)
  Definition Fv (δs : list ZFSet) : nat -> ZFSet := ctx_env #|Δf| (List.rev δs) γ.

  Context (hidx : forall δs, #|δs| = #|Δf| -> tsat g v (List.rev Δf) γ δs ->
    forall k sh ivs x, nth_error shapes k = Some sh ->
    x ∈ g.(g_ind) sh.(FixShape.fs_ind) u0 v (map (interp g v (Fv δs)) Pf ++ ivs) ->
    #|ivs| = sh.(FixShape.fs_nidx) ->
    tsat g v (List.rev (firstn sh.(FixShape.fs_nidx) (tl sh.(FixShape.fs_tele)))) (Fv δs) ivs).

  Lemma ty_Δf_length d sh (sf : shape_facts Σ d sh) k : nth_error shapes k = Some sh ->
    #|Δf| = d.(rarg) - sh.(FixShape.fs_nidx).
  Proof. intros hsh. rw -(hfixed _ _ hsh) (sf_fixed _ _ _ sf) length_skipn (sf_Δlen _ _ _ sf). reflexivity. Qed.

  (** The values at a node: its fixed values [δs], in their binders, and
      the context of the definition beyond them. *)
  Lemma node_vals k d sh (sf : shape_facts Σ d sh) e :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    let m := S d.(rarg) + #|sh.(FixShape.fs_rest)| in
    e ∈ dsetp g v m d.(dtype) γ ->
    let δs := firstn #|Δf| (tlist m e) in
    (#|δs| = #|Δf|) ×
    Box (tsat g v (List.rev Δf) γ δs ∧
         (forall j, tenvn m γ e (S (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|) + j) ≡ Fv δs j)).
  Proof.
    intros hk hsh m he δs.
    set (l := tlist m e).
    have hll : #|l| = m := tlist_length _ _.
    have hfl := ty_Δf_length _ _ sf _ hsh. have hnl := sf_nidx_le _ _ _ sf.
    have hδl : #|δs| = #|Δf| by (unfold δs; rw length_firstn; fold l; lia).
    split; [exact hδl|]. constructor.
    have hts := shape_tlist v _ _ sf γ e he.
    change (tsat g v (List.rev (FixShape.fs_rest sh ++ FixShape.fs_tele sh)) γ l) in hts.
    have hfx := hfixed _ _ hsh.
    have hΔsplit : sf_Δ _ _ _ sf = firstn sh.(FixShape.fs_nidx) (sf_Δ _ _ _ sf) ++ Δf.
    { rw -hfx (sf_fixed _ _ _ sf) firstn_skipn. reflexivity. }
    have hΔa := strip_prods_ass _ _ _ _ (sf_strip _ _ _ sf).
    rw hΔsplit in hΔa. apply List.Forall_app in hΔa as [_ hfa].
    have hsplit : l = δs ++ skipn #|Δf| l by (unfold δs; fold l; rw firstn_skipn; reflexivity).
    rw hsplit (sf_tele _ _ _ sf) List.rev_app_distr in hts. cbn [List.rev] in hts.
    rw hΔsplit !List.rev_app_distr -!app_assoc in hts.
    destruct (tsat_app_ass_inv _ _ _ _ _ _ _ (Forall_rev hfa) ltac:(rw List.length_rev; exact hδl) hts) as [hδs _].
    assert (hN : forall j, tenvn m γ e (S (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|) + j) ≡ Fv δs j).
    { intros j. refine (trans (fequal (fun e => tenvn m γ e _) (tup_tlist g v _ _ _ _ he)) _). fold l.
      rw -hll. refine (trans (tenvn_tup _ _ _) _). rw hll.
      rw hsplit List.rev_app_distr.
      have hl1 : #|List.rev (skipn #|Δf| l)| = S (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|)
        by (rw List.length_rev length_skipn; lia).
      replace m with (S (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|) + #|Δf|) by lia.
      refine (trans (ctx_env_app _ _ _ _ _ _ hl1) _). rw ctx_env_after. reflexivity. }
    split; [exact hδs|exact hN].
  Qed.

  Lemma Pf_length k sh : nth_error shapes k = Some sh -> #|Pf| = nup.
  Proof.
    intros hsh. destruct (ty_def_of_shape _ _ hsh) as [d hk]. have sf := ty_shape_facts _ _ _ hk hsh.
    rw -(ty_nup _ _ _ sf hsh). exact (shape_Pf_len _ _ _ sf _ (proj1 (hpars _ _ hsh))).
  Qed.

  (** The arguments of the type of a definition's recursive argument, at
      fixed values [δs] and values [ivs] of [Δ_idx]: the uniform parameters
      [Pf] and [ivs]. *)
  Lemma ty_args_sem k d sh (sf : shape_facts Σ d sh) δs ivs :
    nth_error shapes k = Some sh -> #|ivs| = sh.(FixShape.fs_nidx) ->
    map (interp g v (ctx_env #|ivs| (List.rev ivs) (Fv δs))) (sf_args _ _ _ sf) ≡ map (interp g v (Fv δs)) Pf ++ ivs.
  Proof. intros hsh. exact (shape_args_sem _ _ _ sf _ (proj1 (hpars _ _ hsh)) g v (Fv δs) ivs). Qed.

  (** ** The recursive arguments of a branch

      The values of the arguments of a recursive argument of a branch, in
      their binders, give a value of the block (its value applied to them),
      as the constructor declares it, at the uniform parameters [Pf] and at
      values in the binders [Δ_idx] of the definition its induction
      hypothesis is for. *)
  Lemma ih_child k d sh idecl c cdecl br inds N bs δs mq dd decl Δd ind0 u0' args0 s0 Δ T sT i' u' args' sI k' sh' bvals :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    declared_inductive Σ sh.(FixShape.fs_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) c = Some cdecl ->
    #|br.(bcontext)| = #|cdecl.(cstr_args)| ->
    sh.(FixShape.fs_p).(puinst) = u0 ->
    #|δs| = #|Δf| -> tsat g v (List.rev Δf) γ δs ->
    let p' := ob_pred sh inds in
    let brctx := (case_branch_type sh.(FixShape.fs_ind) mdecl idecl p' br
                    (FixShape.motive (case_predicate_context sh.(FixShape.fs_ind) mdecl idecl p') p') c cdecl).1 in
    let pv := map (interp g v N) sh.(FixShape.fs_pars) in
    let w := subst_instance_valuation u0 v in
    let E := tenv g w (ctel cdecl) (penv g w mdecl pv) bs in
    let BE := branch_env g v mdecl cdecl u0 pv bs N in
    tsat g w (ctel cdecl) (penv g w mdecl pv) bs ->
    firstn nup pv ≡ map (interp g v (Fv δs)) Pf ->
    nth_error cdecl.(cstr_args) mq = Some dd ->
    decl = match nth_error brctx mq with Some d => d | None => dd end ->
    dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind0 u0' args0, s0) ->
    kn = ind0.(inductive_mind) ->
    FixShape.strip_prods_s #|Δd| decl.(decl_type) sProp = Some (Δ, T, sT) ->
    FixShape.strip_up_s T sT = (tInd i' u' args', sI) ->
    nth_error shapes k' = Some sh' -> sh'.(FixShape.fs_ind) = ind0 ->
    sh'.(FixShape.fs_nidx) + nup = #|args'| ->
    #|bvals| = #|Δ| ->
    tsat g v (List.rev Δ) (fun i => BE (S mq + i)) bvals ->
    let ivs := map (interp g v (tenv g v (List.rev Δ) (fun i => BE (S mq + i)) bvals)) (skipn nup args') in
    (tup bvals ∈ dsetp g w #|Δd| dd.(decl_type) (fun i => E (S mq + i))) ∧
    (appsA sT (BE mq) bvals ≡ uncn #|Δd| dd.(decl_type) (E mq) (tup bvals)) ∧
    (map (interp g w (tenvn #|Δd| (fun i => E (S mq + i)) (tup bvals))) args0 ≡ map (interp g v (Fv δs)) Pf ++ ivs) ∧
    (appsA sT (BE mq) bvals ∈ g.(g_ind) sh'.(FixShape.fs_ind) u0 v (map (interp g v (Fv δs)) Pf ++ ivs)) ∧
    tsat g v (List.rev (firstn sh'.(FixShape.fs_nidx) (tl sh'.(FixShape.fs_tele)))) (Fv δs) ivs.
  Proof.
    intros hk hsh hd hc hbl hpu hδl hδs p' brctx pv w E BE hts hpv hdd hdecl hass hdec hkn' hstrip hup hsh' hshi hnargs
      hbvl hts2 ivs.
    have hcl := hclosed _ _ _ hd. destruct (ctor_closed _ hcl hc) as [hca _].
    have sf := ty_shape_facts _ _ _ hk hsh.
    have hpl : #|sh.(FixShape.fs_pars)| = mdecl.(ind_npars).
    { rw (sf_pars _ _ _ sf) length_map length_firstn. have := sf_npars _ _ _ sf.
      rw (ty_sf_mdecl _ _ _ sf hsh). lia. }
    have hcsl : context_assumptions (subst_instance p'.(puinst) mdecl.(ind_params)) = #|p'.(pparams)|.
    { rw context_assumptions_subst_instance. cbn. rw hpl. exact (eq_sym (ic_npars _ _ _ hcl)). }
    set (cs := mk_ctx_subst (subst_instance p'.(puinst) mdecl.(ind_params)) p'.(pparams)).
    have hcs : context_subst (subst_instance p'.(puinst) mdecl.(ind_params)) p'.(pparams) cs
      := mk_ctx_subst_spec hcsl.
    have hΔl := strip_prods_s_length _ _ _ _ _ _ hstrip.
    (* the recursive argument, as the constructor declares it *)
    have hm := nth_error_Some_length hdd.
    have hdecl' : nth_error (case_branch_context sh.(FixShape.fs_ind) mdecl p' (forget_types br.(bcontext)) cdecl) mq =
                  Some decl.
    { destruct (nth_error brctx mq) as [d0|] eqn:hn.
      2:{ apply nth_error_None in hn. unfold brctx in hn. rw case_branch_type_fst in hn.
          unfold case_branch_context, case_branch_context_gen in hn. rw MRList.map2_length in hn.
          unfold pre_case_branch_context_gen in hn.
          rw inst_case_context_length cstr_branch_context_length in hn. unfold forget_types in hn.
          rw length_map in hn. lia. }
      subst decl. unfold brctx in hn. rw case_branch_type_fst in hn. exact hn. }
    have hbn : #|forget_types br.(bcontext)| = #|cdecl.(cstr_args)| by (unfold forget_types; rw length_map; exact hbl).
    have hbvd : #|bvals| = #|Δd| by lia.
    have hrc := recarg_corr g hg (declared_name Σ) v sh.(FixShape.fs_ind) mdecl cdecl p' (forget_types br.(bcontext))
                  cs N bs mq decl dd Δd ind0 u0' args0 s0 Δ T sT i' u' args' sI bvals hcs (ic_params _ _ _ hcl) hca hbn
                  hdecl' hdd hdec hstrip hup hbvd.
    unfold p' in hrc. cbn [ob_pred puinst pparams] in hrc. rw hpu in hrc.
    destruct hrc as [[[h12 hargs]] ->].
    have he' := fstS h12 hts2.
    (* the value of the recursive argument is in the block *)
    have hql' : nth_error (ctel cdecl) (#|cdecl.(cstr_args)| - S mq) = Some dd.
    { unfold ctel. rw -nth_error_rev; [exact hm|exact hdd]. }
    have hmem := tsat_nth _ _ _ _ _ _ _ hts hql' hass.
    have hlen : #|ctel cdecl| = #|cdecl.(cstr_args)| by (unfold ctel; now rw List.length_rev).
    rw hlen in hmem.
    replace (#|cstr_args cdecl| - S (#|cstr_args cdecl| - S mq)) with mq in hmem by lia.
    replace (#|cstr_args cdecl| - (#|cstr_args cdecl| - S mq)) with (S mq) in hmem by lia.
    have hres := uncn_in_p _ _ _ _ _ _ _ hmem he'.
    rw (decompose_prods_concl_interp _ _ _ _ _ _ _ _ hdec) in hres. cbn [interp] in hres.
    destruct (hrecarg _ _ _ _ _ _ _ _ _ _ _ (proj2 hd) hc hdd hass hdec (eq_sym hkn')) as [hu0' hR4].
    rw hu0' in hres.
    have hres' := transpS (fun X => _ ∈ X) (g_ind_abstract g hg mdecl u0 v ind0 _ hu0) hres.
    set (a' := map (interp g w (tenvn #|Δd| (fun i => E (S mq + i)) (tup bvals))) args0) in *.
    set (x' := uncn #|Δd| dd.(decl_type) (E mq) (tup bvals)) in *.
    (* its parameters are those of the definitions *)
    assert (hfa0 : map (interp g w (tenvn #|Δd| (fun i => E (S mq + i)) (tup bvals)))
                     (to_extended_list_k mdecl.(ind_params) (#|Δd| + (#|cstr_args cdecl| - S mq))) ≡ pv).
    { replace (#|Δd| + (#|cstr_args cdecl| - S mq)) with ((#|Δd| + (#|cstr_args cdecl| - S mq)) + 0) by lia.
      rw to_extended_list_k_lift map_map.
      refine (trans (map_eqS _ _ _ (All_refl _ _ (fun t => box (interp_lift0 _ _ _ _ _)))) _).
      refine (to_extended_list_sem g w w _ junk _ _ _ _).
      - unfold pv. rw length_map hpl. exact (ic_npars _ _ _ hcl).
      - intros i hi. cbn beta.
        rw -Nat.add_assoc. refine (trans (tenvn_shift _ _ _ _) _).
        replace (S mq + (#|cstr_args cdecl| - S mq + i)) with (#|ctel cdecl| + i) by lia.
        unfold E. refine (trans (tenv_shift _ _ _ _ _ _) _). reflexivity. }
    assert (hfa : firstn nup a' ≡ map (interp g v (Fv δs)) Pf).
    { unfold a'. rw firstn_map.
      rw (_ : map (interp g w (tenvn #|Δd| (fun i => E (S mq + i)) (tup bvals))) (firstn nup args0) =
              map (interp g w (tenvn #|Δd| (fun i => E (S mq + i)) (tup bvals))) (map PCUICInductiveRenaming.strip_lifts (firstn nup args0))).
      { rw map_map. apply map_ext. intros t. rw interp_strip_lifts. reflexivity. }
      rw hR4 -firstn_map. exact (trans (fequal (firstn nup) hfa0) hpv). }
    have hal : #|a'| = #|args'|.
    { have h := eqS_nat _ _ (fequal (@length ZFSet) hargs). rw !length_map in h. unfold a'. rw length_map. lia. }
    assert (hiv : ivs ≡ skipn nup a').
    { unfold ivs. rw map_skipn. exact (fequal (skipn nup) hargs). }
    assert (ha : a' ≡ map (interp g v (Fv δs)) Pf ++ ivs).
    { rw -(firstn_skipn nup a'). exact (fequal2 (fun l l' => l ++ l') hfa (sym hiv)). }
    have hivl : #|ivs| = sh'.(FixShape.fs_nidx) by (unfold ivs; rw length_map length_skipn; lia).
    assert (hmem' : x' ∈ g.(g_ind) sh'.(FixShape.fs_ind) u0 v (map (interp g v (Fv δs)) Pf ++ ivs)).
    { rw hshi. exact (transpS (fun a => x' ∈ g.(g_ind) _ u0 v a) ha hres'). }
    have hti := hidx δs hδl hδs _ _ _ _ hsh' hmem' hivl.
    assert (hBm : BE mq ≡ E mq) by (unfold BE; exact (branch_env_arg _ _ _ _ _ _ _ _ _ hm)).
    assert (hx' : appsA sT (BE mq) bvals ≡ x').
    { unfold x'. destruct bvals as [|b0 bvals0].
      - cbn [appsA]. cbn in hbvd. rw -hbvd. cbn [uncn]. exact hBm.
      - cbn [appsA]. destruct (Sort.is_propositional sT) eqn:hsI.
        + have hty := branch_context_nth _ _ _ _ _ _ _ _ hbn hdecl' hdd. rw hty in hstrip.
          have hsp := recarg_type_spine _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstrip hup.
          have hdc := fst (projT2 (projT2 (decompose_prods_strip_s _ _ _ _ _ hsp hdec))).
          have hs0 := inst_ty_strip_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstrip hdc eq_refl.
          rw hsI in hs0.
          exact (sym (uncn_prop g w _ _ _ _ _ _ _ _ _ hdc (eq_sym hs0)
                        ltac:(cbn in hbvd; lia) hmem he')).
        + refine (trans (fequal (fun f => apps f _) hBm) _).
          have hty := branch_context_nth _ _ _ _ _ _ _ _ hbn hdecl' hdd. rw hty in hstrip.
          have hsp := recarg_type_spine _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstrip hup.
          exact (sym (uncn_tup _ _ _ _ _ _ (fst (projT2 (decompose_prods_strip _ _ _ _ _ hsp hdec))) hbvd)). }
    split; [exact he'|split; [exact hx'|split; [exact ha|split; [|exact hti]]]].
    exact (transpS (fun y => y ∈ _) (sym hx') hmem').
  Qed.

  (** ** The values at a node

      The values of the arguments of a node, outermost first: the fixed
      ones, the indices, the recursive argument and those after it. *)
  Definition ndl (t : fnode) : list ZFSet := tlist (tm t.1) t.2.
  Definition nfixedv (t : fnode) : list ZFSet := firstn #|Δf| (ndl t).
  Definition nidxv (t : fnode) : list ZFSet :=
    match nth_error shapes t.1 with
    | Some sh => firstn sh.(FixShape.fs_nidx) (skipn #|Δf| (ndl t))
    | None => []
    end.
  Definition nxv (t : fnode) : ZFSet :=
    match nth_error shapes t.1 with
    | Some sh => hd ∅ (skipn sh.(FixShape.fs_nidx) (skipn #|Δf| (ndl t)))
    | None => ∅
    end.
  Definition nind (k : nat) : nat :=
    match nth_error shapes k with
    | Some sh => sh.(FixShape.fs_ind).(inductive_ind)
    | None => 0
    end.

  Lemma node_split k d sh e : nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    let l := ndl (k, e) in
    l = nfixedv (k, e) ++ nidxv (k, e) ++ [nxv (k, e)] ++ skipn (S d.(rarg)) l /\
    #|nfixedv (k, e)| = #|Δf| /\ #|nidxv (k, e)| = sh.(FixShape.fs_nidx) /\
    #|skipn (S d.(rarg)) l| = #|sh.(FixShape.fs_rest)|.
  Proof.
    intros hk hsh l. have sf := ty_shape_facts _ _ _ hk hsh.
    have hfl := ty_Δf_length _ _ sf _ hsh. have hnl := sf_nidx_le _ _ _ sf.
    have hll : #|l| = S d.(rarg) + #|sh.(FixShape.fs_rest)|.
    { unfold l, ndl. cbn [fst snd]. rw tlist_length. exact (tm_eq _ _ _ hk hsh). }
    unfold nfixedv, nidxv, nxv. cbn [fst]. rw hsh. fold l.
    destruct (skipn sh.(FixShape.fs_nidx) (skipn #|Δf| l)) as [|x rs] eqn:hx.
    { have h := f_equal (@length ZFSet) hx. rw !length_skipn in h. cbn in h. lia. }
    have hrs : skipn (S d.(rarg)) l = rs.
    { replace (S d.(rarg)) with ((#|Δf| + sh.(FixShape.fs_nidx)) + 1) by lia.
      rw -(skipn_skipn 1 (#|Δf| + _)) -(skipn_skipn _ #|Δf|) hx. reflexivity. }
    rw hrs. cbn [hd].
    split; [|split; [rw length_firstn; lia|split; [rw length_firstn length_skipn; lia|]]].
    - change ([x] ++ rs) with (x :: rs). rw -hx !firstn_skipn. reflexivity.
    - rw -hrs length_skipn. lia.
  Qed.

  (** The value of the recursive argument at a node, in the block, at the
      uniform parameters [Pf] and the values of [Δ_idx] at the node, and the
      parameters of the definition's match there. *)
  Lemma node_xa k d sh (sf : shape_facts Σ d sh) e :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    let m := S d.(rarg) + #|sh.(FixShape.fs_rest)| in
    e ∈ dsetp g v m d.(dtype) γ ->
    (tenvn m γ e #|sh.(FixShape.fs_rest)| ≡ nxv (k, e)) ∧
    (forall i, i < S sh.(FixShape.fs_nidx) ->
       tenvn m γ e (#|sh.(FixShape.fs_rest)| + i) ≡ nth i (nxv (k, e) :: List.rev (nidxv (k, e))) ∅) ∧
    (nxv (k, e) ∈ g.(g_ind) sh.(FixShape.fs_ind) u0 v (map (interp g v (Fv (nfixedv (k, e)))) Pf ++ nidxv (k, e))) ∧
    map (interp g v (tenvn m γ e)) sh.(FixShape.fs_pars) ≡
      firstn mdecl.(ind_npars) (map (interp g v (Fv (nfixedv (k, e)))) Pf ++ nidxv (k, e)).
  Proof.
    intros hk hsh m he.
    have hmd := ty_sf_mdecl _ _ _ sf hsh.
    destruct (node_split k d sh e hk hsh) as [hl [hδl [hivl hrsl]]].
    destruct (node_vals k d sh sf e hk hsh he) as [_ [[_ hNF]]].
    have hδe : firstn #|Δf| (tlist m e) = nfixedv (k, e).
    { unfold nfixedv, ndl. cbn [fst snd]. now rw (tm_eq _ _ _ hk hsh). }
    rw hδe in hNF.
    set (δs := nfixedv (k, e)) in *. set (ivs := nidxv (k, e)) in *. set (x := nxv (k, e)) in *.
    set (rs := skipn (S d.(rarg)) (ndl (k, e))) in *.
    assert (hN : forall i, tenvn m γ e i ≡ ctx_env m (List.rev (δs ++ ivs ++ [x] ++ rs)) γ i).
    { intros i. rw -hl. have h1 : ndl (k, e) = tlist m e by (unfold ndl; cbn [fst snd]; now rw (tm_eq _ _ _ hk hsh)).
      rw h1. refine (trans (fequal (fun e => tenvn m γ e i) (tup_tlist g v _ _ _ _ he)) _).
      have h2 := tenvn_tup (tlist m e) γ i. rw tlist_length in h2. exact h2. }
    have hfl := ty_Δf_length _ _ sf _ hsh. have hnl := sf_nidx_le _ _ _ sf.
    assert (hN2 : forall i, tenvn m γ e (#|sh.(FixShape.fs_rest)| + i) ≡
                            ctx_env (S sh.(FixShape.fs_nidx)) (x :: List.rev ivs) (Fv δs) i).
    { intros i. refine (trans (hN _) _).
      have er : List.rev (δs ++ ivs ++ [x] ++ rs) = List.rev rs ++ (x :: List.rev ivs) ++ List.rev δs.
      { rw !List.rev_app_distr. cbn [List.rev Datatypes.app]. now rw -!app_assoc. }
      rw er.
      have hl1 : #|List.rev rs| = #|sh.(FixShape.fs_rest)| by (rw List.length_rev; exact hrsl).
      replace m with (#|sh.(FixShape.fs_rest)| + (S sh.(FixShape.fs_nidx) + #|Δf|)) by lia.
      refine (trans (ctx_env_app _ _ _ _ _ _ hl1) _). rw ctx_env_after.
      exact (ctx_env_app (S sh.(FixShape.fs_nidx)) (x :: List.rev ivs) #|Δf| (List.rev δs) γ i
               ltac:(cbn; rw List.length_rev hivl; reflexivity)). }
    assert (hx0 : tenvn m γ e #|sh.(FixShape.fs_rest)| ≡ x).
    { have h := hN2 0. rw Nat.add_0_r in h. exact h. }
    (* the arguments of the type of the recursive argument *)
    assert (hE : forall n, tenvn m γ e (#|sh.(FixShape.fs_rest)| + S n) ≡ ctx_env #|ivs| (List.rev ivs) (Fv δs) n).
    { intros n. refine (trans (hN2 (S n)) _). rw -hivl. reflexivity. }
    have hargs := ty_args_sem _ _ _ sf δs ivs hsh hivl.
    split; [exact hx0|split; [|split]].
    - intros i hi. refine (trans (hN2 i) _). unfold ctx_env.
      rw (proj2 (Nat.ltb_lt _ _) hi). reflexivity.
    - (* the value of the recursive argument, as the definition's type declares it *)
      have hsat := shape_sat v _ _ sf γ e he.
      have hx := sat_ass_app_r _ _ _ _ _ hsat. rw (sf_tele _ _ _ sf) in hx. destruct hx as [_ hx].
      cbv beta iota delta [vass decl_body decl_type] in hx. cbn [interp] in hx. rw Nat.add_0_r in hx.
      have hx' := transpS (fun y => y ∈ _) hx0 hx.
      destruct (hpars _ _ hsh) as [_ hu]. rw hu in hx'.
      refine (transpS (fun a => x ∈ g.(g_ind) _ u0 v a) _ hx').
      exact (trans (map_interp_env _ _ _ _ _ hE) hargs).
    - (* the parameters of the match *)
      rw (sf_pars _ _ _ sf) hmd. refine (trans (map_interp_lift0k _ _ _ _ _) _).
      refine (trans _ (fequal (firstn mdecl.(ind_npars)) hargs)). rw firstn_map.
      apply map_interp_env. intros n. replace (S #|sh.(FixShape.fs_rest)| + n) with (#|sh.(FixShape.fs_rest)| + S n) by lia.
      exact (hE n).
  Qed.

  Definition wv : valuation := subst_instance_valuation u0 v.

  (** The value of a recursive argument of a constructor's value, at values
      of its arguments, is in the block. *)
  Lemma rec_arg_mem j idecl c cdecl pv bs q dd Δd ind' u' args' s' ed :
    nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) c = Some cdecl ->
    let E := tenv g wv (ctel cdecl) (penv g wv mdecl pv) bs in
    tsat g wv (ctel cdecl) (penv g wv mdecl pv) bs ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn ->
    ed ∈ dsetp g wv #|Δd| dd.(decl_type) (fun i => E (S q + i)) ->
    uncn #|Δd| dd.(decl_type) (E q) ed ∈
      g.(g_ind) ind' u0 v (map (interp g wv (tenvn #|Δd| (fun i => E (S q + i)) ed)) args').
  Proof.
    intros hj hc E hts hdd hass hdec hkn' hed.
    have hm := nth_error_Some_length hdd.
    have hql' : nth_error (ctel cdecl) (#|cdecl.(cstr_args)| - S q) = Some dd.
    { unfold ctel. rw -nth_error_rev; [exact hm|exact hdd]. }
    have hmem := tsat_nth _ _ _ _ _ _ _ hts hql' hass.
    have hlen : #|ctel cdecl| = #|cdecl.(cstr_args)| by (unfold ctel; now rw List.length_rev).
    rw hlen in hmem.
    replace (#|cstr_args cdecl| - S (#|cstr_args cdecl| - S q)) with q in hmem by lia.
    replace (#|cstr_args cdecl| - (#|cstr_args cdecl| - S q)) with (S q) in hmem by lia.
    have hres := uncn_in_p _ _ _ _ _ _ _ hmem hed.
    rw (decompose_prods_concl_interp _ _ _ _ _ _ _ _ hdec) in hres. cbn [interp] in hres.
    destruct (hrecarg _ _ _ _ _ _ _ _ _ _ _ hj hc hdd hass hdec hkn') as [hu0' _].
    rw hu0' in hres.
    exact (transpS (fun X => _ ∈ X) (g_ind_abstract g hg mdecl u0 v ind' _ hu0) hres).
  Qed.

  (** ** Children

      [c] is a child of [t] when it is a node at the same fixed values whose
      recursive argument is a recursive argument of the constructor's value
      at [t], at the indices it has: for every decomposition of that value,
      the [q]-th argument of the constructor is recursive and [c] is at a
      tuple of values of its domains. *)
  Definition recarg_child (cdecl : constructor_body) (E : nat -> ZFSet) (q : nat) (x : ZFSet) (a : list ZFSet)
      (j : nat) : SProp :=
    match nth_error cdecl.(cstr_args) q with
    | Some dd =>
      match dd.(decl_body), FixShape.decompose_prods dd.(decl_type) sProp with
      | None, (Δd, tInd ind' _ args', _) =>
        (if inductive_mind ind' == kn then TrueS else FalseS) ∧ (j ≡ inductive_ind ind') ∧
        (∃ ed ∈ dsetp g wv #|Δd| dd.(decl_type) (fun i => E (S q + i)),
          (x ≡ uncn #|Δd| dd.(decl_type) (E q) ed) ∧
          (a ≡ map (interp g wv (tenvn #|Δd| (fun i => E (S q + i)) ed)) args'))
      | _, _ => FalseS
      end
    | None => FalseS
    end.

  Definition child (c t : fnode) : SProp :=
    fnodes g v γ mfix tm c ∧ (nfixedv c ≡ nfixedv t) ∧
    forall idecl k cdecl pv bs, nth_error mdecl.(ind_bodies) (nind t.1) = Some idecl ->
      nth_error idecl.(ind_ctors) k = Some cdecl -> #|bs| = context_assumptions cdecl.(cstr_args) ->
      tsat g wv (ctel cdecl) (penv g wv mdecl pv) bs ->
      nxv t ≡ ctor_val idecl k bs ->
      pv ≡ firstn mdecl.(ind_npars) (map (interp g v (Fv (nfixedv t))) Pf ++ nidxv t) ->
      exS nat (fun q => recarg_child cdecl (tenv g wv (ctel cdecl) (penv g wv mdecl pv) bs) q (nxv c)
                          (map (interp g v (Fv (nfixedv t))) Pf ++ nidxv c) (nind c.1)).

  (** The children are well founded, by the induction on the values of the
      block. *)
  Lemma child_wf (P : fnode -> SProp) :
    (forall t, fnodes g v γ mfix tm t -> (forall c, child c t -> P c) -> P t) ->
    forall t, fnodes g v γ mfix tm t -> P t.
  Proof.
    intros hP [k0 e0] ht0. apply (node_cases k0 e0 _ ht0). intros d0 sh0 hk0 hsh0 he0.
    have sf0 := ty_shape_facts _ _ _ hk0 hsh0.
    set (δs := nfixedv (k0, e0)).
    pose (Q := fun (j : nat) (a : list ZFSet) (x : ZFSet) =>
      forall k e, fnodes g v γ mfix tm (k, e) -> nfixedv (k, e) ≡ δs -> nxv (k, e) ≡ x ->
        map (interp g v (Fv δs)) Pf ++ nidxv (k, e) ≡ a -> nind k = j -> P (k, e)).
    assert (hstep : rec_step g kn mdecl u0 v Q).
    { intros j idecl c cdecl pv iv bs hj hc hpvl _ hfit hIH k e ht hδ hx ha hjk.
      apply hP; [exact ht|]. intros [k' e'] [hc' [hδ' hch]].
      unfold ctor_fits in hfit. rw hc in hfit. destruct hfit as [hbsl [hts hci]].
      apply (node_cases k e _ ht). intros d sh hk hsh _.
      assert (hpv : pv ≡ firstn mdecl.(ind_npars) (map (interp g v (Fv (nfixedv (k, e)))) Pf ++ nidxv (k, e))).
      { have h := fequal (firstn mdecl.(ind_npars)) ha.
        rw (firstn_app_left _ pv iv (eq_sym hpvl)) in h.
        refine (trans (sym h) _).
        exact (fequal (fun δs => firstn mdecl.(ind_npars) (map (interp g v (Fv δs)) Pf ++ nidxv (k, e))) (sym hδ)). }
      have hj' : nth_error mdecl.(ind_bodies) (nind k) = Some idecl by now rw hjk.
      destruct (hch idecl c cdecl pv bs hj' hc (eqS_nat _ _ hbsl) hts hx hpv) as [q hq].
      unfold recarg_child in hq.
      destruct (nth_error (cstr_args cdecl) q) as [dd|] eqn:hdd; [|destruct hq].
      destruct (decl_body dd) eqn:hb; [destruct hq|].
      destruct (FixShape.decompose_prods (decl_type dd) sProp) as [[Δd T] s'] eqn:hdec.
      destruct T; try solve [destruct hq].
      destruct hq as [hkn' [hjq [ed [hed [hxe hae]]]]].
      destruct (inductive_mind ind == kn) eqn:hkk; [|destruct hkn']. apply eqb_eq in hkk.
      have hmem := rec_arg_mem j idecl c cdecl pv bs q dd Δd ind ui args s' ed hj hc hts hdd hb hdec hkk hed.
      assert (hmem' : uncn #|Δd| (decl_type dd) (tenv g wv (ctel cdecl) (penv g wv mdecl pv) bs q) ed ∈
                   g.(g_ind) {| inductive_mind := kn; inductive_ind := inductive_ind ind |} u0 v
                     (map (interp g wv (tenvn #|Δd| (fun i => tenv g wv (ctel cdecl) (penv g wv mdecl pv) bs (S q + i)) ed)) args))
        by (rw -hkk; destruct ind; exact hmem).
      refine (hIH q dd Δd ind ui args s' hdd hb hdec hkk ed hed hmem k' e' hc' (trans hδ' hδ) hxe _ (eqS_nat _ _ hjq)).
      refine (trans _ hae). exact (fequal (fun δs => map (interp g v (Fv δs)) Pf ++ nidxv (k', e')) (sym hδ)). }
    destruct (node_xa k0 d0 sh0 sf0 e0 hk0 hsh0 (dsetn_dsetp g v _ _ _ _ he0)) as [_ [_ [hxm _]]].
    have hind : sh0.(FixShape.fs_ind) = {| inductive_mind := kn; inductive_ind := nind k0 |}.
    { unfold nind. rw hsh0 -(hkn _ _ hsh0). now destruct (FixShape.fs_ind sh0). }
    rw hind in hxm.
    exact (hrec Q hstep _ _ _ hxm k0 e0 ht0 (eqS_refl _) (eqS_refl _) (eqS_refl _) eq_refl).
  Qed.

  (** Fixed values, indices in the binders of a definition's indices and a
      value of the block there are a tuple of the domains of its first
      arguments. *)
  Lemma pre_dsetn k d sh δs ivs x :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    #|δs| = #|Δf| -> tsat g v (List.rev Δf) γ δs ->
    #|ivs| = sh.(FixShape.fs_nidx) ->
    tsat g v (List.rev (firstn sh.(FixShape.fs_nidx) (tl sh.(FixShape.fs_tele)))) (Fv δs) ivs ->
    x ∈ g.(g_ind) sh.(FixShape.fs_ind) u0 v (map (interp g v (Fv δs)) Pf ++ ivs) ->
    tup (δs ++ ivs ++ [x]) ∈ dsetn g v (S d.(rarg)) d.(dtype) γ.
  Proof.
    intros hk hsh hδl hδs hivl hivs hx. have sf := ty_shape_facts _ _ _ hk hsh.
    have hfl := ty_Δf_length _ _ sf _ hsh. have hnl := sf_nidx_le _ _ _ sf.
    apply dsetp_dsetn; [exact (relprods_prefix _ _ _ (hrelm _ _ _ hk hsh))|].
    apply (strip_prods_tup g v _ _ _ _ γ _ (sf_stripB _ _ _ sf)); [rw !length_app; cbn; lia|].
    have htel := sf_tele _ _ _ sf.
    have hΔa := strip_prods_ass _ _ _ _ (sf_strip _ _ _ sf).
    have hfx := hfixed _ _ hsh.
    have hΔsplit : sf_Δ _ _ _ sf = firstn sh.(FixShape.fs_nidx) (sf_Δ _ _ _ sf) ++ Δf.
    { rw -hfx (sf_fixed _ _ _ sf) firstn_skipn. reflexivity. }
    cbn [List.rev]. rw hΔsplit List.rev_app_distr -!app_assoc.
    rw hΔsplit in hΔa. apply List.Forall_app in hΔa as [hia hfa].
    apply tsat_app_ass; [exact (Forall_rev hfa)|rw List.length_rev; exact hδl|exact hδs|].
    rw hδl. fold (Fv δs).
    apply tsat_app_ass.
    { exact (Forall_rev hia). }
    { rw List.length_rev length_firstn. have := sf_Δlen _ _ _ sf. lia. }
    { rw htel in hivs. exact hivs. }
    cbn. split; [|exact ttS]. rw (sf_X_interp _ _ _ sf). destruct (hpars _ _ hsh) as [_ hshu]. rw hshu.
    exact (transpS (fun a => x ∈ g.(g_ind) _ u0 v a) (sym (ty_args_sem _ _ _ sf δs ivs hsh hivl)) hx).
  Qed.

  (** The values at a node built from the arguments of a call. *)
  Lemma child_vals k' d' sh' pre r δs ivs x :
    nth_error mfix k' = Some d' -> nth_error shapes k' = Some sh' ->
    pre ≡ δs ++ ivs ++ [x] -> #|δs| = #|Δf| -> #|ivs| = sh'.(FixShape.fs_nidx) -> #|pre| = S d'.(rarg) ->
    (nfixedv (k', tupcat pre r) ≡ δs) ∧ (nidxv (k', tupcat pre r) ≡ ivs) ∧ (nxv (k', tupcat pre r) ≡ x).
  Proof.
    intros hk hsh hpre hδl hivl hpl.
    assert (hL : ndl (k', tupcat pre r) ≡ δs ++ ivs ++ [x] ++ tlist #|sh'.(FixShape.fs_rest)| r).
    { unfold ndl. cbn [fst snd]. rw (tm_eq _ _ _ hk hsh) -hpl.
      refine (trans (tlist_tupcat _ _ _) _). refine (trans (fequal (fun l => l ++ _) hpre) _). now rw -!app_assoc. }
    unfold nfixedv, nidxv, nxv. cbn [fst]. rw hsh.
    set (R := tlist #|sh'.(FixShape.fs_rest)| r) in hL.
    have e1 : firstn #|Δf| (δs ++ ivs ++ [x] ++ R) = δs by (apply firstn_app_left; lia).
    have e2 : skipn #|Δf| (δs ++ ivs ++ [x] ++ R) = ivs ++ [x] ++ R by (apply skipn_all_app_eq; lia).
    have e3 : firstn sh'.(FixShape.fs_nidx) (ivs ++ [x] ++ R) = ivs by (apply firstn_app_left; lia).
    have e4 : skipn sh'.(FixShape.fs_nidx) (ivs ++ [x] ++ R) = [x] ++ R by (apply skipn_all_app_eq; lia).
    split; [|split].
    - refine (trans (fequal (firstn #|Δf|) hL) _). rw e1. reflexivity.
    - refine (trans (fequal (fun l => firstn _ (skipn #|Δf| l)) hL) _). rw e2 e3. reflexivity.
    - refine (trans (fequal (fun l => hd ∅ (skipn _ (skipn #|Δf| l))) hL) _). rw e2 e4. reflexivity.
  Qed.

  (** ** The induction hypotheses of a branch at a node

      At values [ed] of the arguments of an induction hypothesis of the
      branch a node takes, the arguments of the call it replaces, up to the
      recursive argument ([pre]), are a tuple of the domains of the
      definition called; the hypothesis's body there is the type of that
      definition after its recursive argument; and the nodes extending
      [pre] are children of the node. *)
  Lemma ih_node k d sh (sf : shape_facts Σ d sh) e (nd : node_data d sh sf e) ihs q ie Eq ed d' sh' :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    let m := S d.(rarg) + #|sh.(FixShape.fs_rest)| in
    e ∈ dsetn g v m d.(dtype) γ ->
    let idecl := nd_idecl _ _ _ _ nd in
    let cdecl := nd_cdecl _ _ _ _ nd in
    let p' := ob_pred sh (nd_inds _ _ _ _ nd) in
    let brctx := (case_branch_type sh.(FixShape.fs_ind) mdecl idecl p' (nd_br _ _ _ _ nd)
                    (FixShape.motive (case_predicate_context sh.(FixShape.fs_ind) mdecl idecl p') p')
                    (nd_c _ _ _ _ nd) cdecl).1 in
    FixShape.ih_entries kn nup shapes (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|)
      #|cdecl.(cstr_args)| cdecl.(cstr_args) brctx = Some ihs ->
    nth_error ihs q = Some ie ->
    let N := tenvn m γ e in
    let BE := branch_env g v mdecl cdecl sh.(FixShape.fs_p).(puinst) (map (interp g v N) sh.(FixShape.fs_pars))
                (nd_bs _ _ _ _ nd) N in
    (forall i, Eq (q + i) ≡ BE i) ->
    ed ∈ dsetn g v #|FixShape.ih_tele ie| (FixShape.ih_type ie) Eq ->
    nth_error mfix (FixShape.ih_def ie) = Some d' -> nth_error shapes (FixShape.ih_def ie) = Some sh' ->
    let pre := nfixedv (k, e) ++ map (interp g v (tenvn #|FixShape.ih_tele ie| Eq ed)) (FixShape.ih_idx ie) ++
               [appsA (FixShape.ih_ysort ie) (BE (FixShape.ih_pos ie)) (tlist #|FixShape.ih_tele ie| ed)] in
    (#|pre| = S d'.(rarg)) ×
    Box ((tup pre ∈ dsetn g v (S d'.(rarg)) d'.(dtype) γ) ∧
         (interp g v (tenvn #|FixShape.ih_tele ie| Eq ed) (FixShape.ih_body ie) ≡
          interp g v (tenvn (S d'.(rarg)) γ (tup pre)) sh'.(FixShape.fs_B)) ∧
         (∀ r ∈ dsetn g v #|sh'.(FixShape.fs_rest)| sh'.(FixShape.fs_B) (tenvn (S d'.(rarg)) γ (tup pre)),
            child (FixShape.ih_def ie, tupcat pre r) (k, e))).
  Proof.
    intros hk hsh m he idecl cdecl p' brctx hihs hq N BE hqE hed hk' hsh' pre.
    have hmd := ty_sf_mdecl _ _ _ sf hsh.
    have hxa := node_xa k d sh sf e hk hsh (dsetn_dsetp g v _ _ _ _ he).
    destruct (node_vals k d sh sf e hk hsh (dsetn_dsetp g v _ _ _ _ he)) as [hδl hNV].
    have hδe : firstn #|Δf| (tlist m e) = nfixedv (k, e).
    { unfold nfixedv, ndl. cbn [fst snd]. now rw (tm_eq _ _ _ hk hsh). }
    rw hδe in hδl hNV.
    destruct (hpars _ _ hsh) as [_ hshu].
    destruct nd as [idecl0 inds c cdecl0 br ob bs hd hwfp hpctx hps hparsa hc hbr hbo hobm' hobin hbsl hbs hx hci hpf].
    cbn [nd_idecl nd_cdecl nd_inds nd_br nd_c nd_bs] in *. subst idecl cdecl.
    destruct (branch_obligation_inv _ _ _ _ _ _ _ _ _ _ _ hbo) as [hbl _].
    have hpu : sh.(FixShape.fs_p).(puinst) = u0.
    { destruct (hdefs _ _ hsh) as [obk [hdo _]]. rw (df_u _ _ _ _ _ _ (def_obligations_facts _ _ _ _ _ _ hdo)). exact hshu. }
    destruct (hcasety _ _ hsh) as [hcons hel].
    subst pre BE. rw hpu in hqE hbs hpf hcons |- *.
    set (BE := branch_env g v mdecl cdecl0 u0 (map (interp g v N) sh.(FixShape.fs_pars)) bs N) in *.
    destruct (ih_entries_spec _ _ _ _ _ _ _ _ hihs q ie hq)
      as [mq dd decl Δd ind0 u0' args0 s0 Δ T sI i' u' args' sI' k' sh'' hdd hdecl hass hdec hkn' hstrip hup hsh''
          hshi hnargs ->].
    cbn [FixShape.ih_tele FixShape.ih_def FixShape.ih_pos FixShape.ih_ysort FixShape.ih_idx FixShape.ih_body
         FixShape.ih_entry_for] in *.
    rw hsh'' in hsh'. injection hsh' as ->.
    have sf' := ty_shape_facts _ _ _ hk' hsh''.
    have hΔa := strip_prods_ass _ _ _ _ (strip_prods_s_strip _ _ _ _ _ _ hstrip).
    have hΔl := strip_prods_s_length _ _ _ _ _ _ hstrip.
    set (tele := lift_context (mq + 1 + q) 0 Δ) in *.
    have htela : Forall (fun d => d.(decl_body) = None) tele := lift_context_ass _ _ _ hΔa.
    have htell : #|tele| = #|Δ| by (unfold tele; rw lift_context_length; reflexivity).
    set (bvals := tlist #|tele| ed) in *.
    have hbvl : #|bvals| = #|tele| := tlist_length _ _.
    have hidxl : #|skipn nup args'| = sh'.(FixShape.fs_nidx) by (rw length_skipn; lia).
    have hpl : #|nfixedv (k, e) ++ map (interp g v (tenvn #|tele| Eq ed)) (map (lift (mq + 1 + q) #|Δ|)
                 (skipn nup args')) ++ [appsA sI (BE mq) bvals]| = S d'.(rarg).
    { rw !length_app !length_map hidxl hδl. cbn [length].
      rw (ty_Δf_length _ _ sf' _ hsh''). have := sf_nidx_le _ _ _ sf'. lia. }
    split; [exact hpl|]. constructor.
    destruct hNV as [[hδs hNF]].
    have hpvF := sndS (sndS (sndS hxa)).
    have hPfl := Pf_length _ _ hsh.
    assert (hpvP : firstn nup (map (interp g v N) sh.(FixShape.fs_pars)) ≡ map (interp g v (Fv (nfixedv (k, e)))) Pf).
    { refine (trans (fequal (firstn nup) hpvF) _).
      rw firstn_firstn (Nat.min_l _ _ (FixShape.uniform_prefix_le kn mdecl))
        (firstn_app_left _ (map (interp g v (Fv (nfixedv (k, e)))) Pf) (nidxv (k, e))).
      - rw length_map. exact (eq_sym hPfl).
      - reflexivity. }
    (* the values of the hypothesis's arguments *)
    have hstripI : FixShape.strip_prods #|tele| (FixShape.ih_type (FixShape.ih_entry_for nup
        (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|) #|cstr_args cdecl0| mq q Δ sI T args' k' sh'))
        = Some (tele, FixShape.ih_body (FixShape.ih_entry_for nup
        (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|) #|cstr_args cdecl0| mq q Δ sI T args' k' sh'))
      := strip_prods_it_mkProd _ _ _ htela.
    have hedp := dsetn_dsetp g v _ _ _ _ hed.
    have htsI := strip_prods_tlist g v _ _ _ _ _ _ hstripI hedp. fold bvals in htsI.
    have hsem := ih_entry_sem g v nup (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|)
                   #|cdecl0.(cstr_args)| mq q Δ sI T args' k' sh' BE Eq bvals hqE hidxl
                   ltac:(rw (context_assumptions_ass _ hΔa); lia) (eq_sym (context_assumptions_ass _ hΔa)).
    cbv zeta in hsem. destruct hsem as [hiff [hidxs hbody]].
    cbn [FixShape.ih_tele FixShape.ih_idx FixShape.ih_body FixShape.ih_entry_for] in hiff, hidxs, hbody.
    fold tele in hiff, hidxs, hbody.
    have hts2 := fstS hiff htsI.
    assert (hEb : forall i, tenvn #|tele| Eq ed i ≡ tenv g v (List.rev tele) Eq bvals i).
    { intros i. refine (trans (fequal (fun e => tenvn _ Eq e i) (tup_tlist g v _ _ _ _ hedp)) _). fold bvals.
      rw -hbvl. refine (trans (tenvn_tup _ _ _) _). rw hbvl.
      refine (sym (trans (tenv_ass _ _ _ _ _ _ (Forall_rev htela) ltac:(rw List.length_rev; exact hbvl)) _)).
      rw List.length_rev. reflexivity. }
    (* the recursive argument, in the block *)
    have hch := ih_child k d sh idecl0 c cdecl0 br inds N bs (nfixedv (k, e)) mq dd decl Δd ind0 u0' args0 s0 Δ T sI i' u' args'
                  sI' k' sh' bvals hk hsh hd hc hbl hpu hδl hδs.
    cbv zeta in hch.
    destruct (hch hbs hpvP hdd hdecl hass hdec hkn' hstrip hup hsh'' hshi ltac:(lia) ltac:(lia) hts2)
      as [hA [hB [hC [hD hE]]]].
    set (ivs := map (interp g v (tenv g v (List.rev Δ) (fun i => BE (S mq + i)) bvals)) (skipn nup args')) in *.
    set (x' := appsA sI (BE mq) bvals) in *.
    have hivl : #|ivs| = sh'.(FixShape.fs_nidx) by (unfold ivs; rw length_map; exact hidxl).
    set (pre := nfixedv (k, e) ++ map (interp g v (tenvn #|tele| Eq ed)) (map (lift (mq + 1 + q) #|Δ|)
                 (skipn nup args')) ++ [x']) in *.
    assert (hpre : pre ≡ nfixedv (k, e) ++ ivs ++ [x']).
    { unfold pre. refine (fequal (fun l => nfixedv (k, e) ++ l ++ [x']) _).
      refine (trans (map_interp_env _ _ _ _ _ hEb) hidxs). }
    have hpd := pre_dsetn k' d' sh' (nfixedv (k, e)) ivs x' hk' hsh'' hδl hδs hivl hE hD.
    have hpd' := transpS (fun l => tup l ∈ _) (sym hpre) hpd.
    (* the type after the recursive argument *)
    assert (hB' : interp g v (tenvn #|tele| Eq ed) (FixShape.ih_body (FixShape.ih_entry_for nup
        (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|) #|cstr_args cdecl0| mq q Δ sI T args' k' sh'))
        ≡ interp g v (tenvn (S d'.(rarg)) γ (tup pre)) sh'.(FixShape.fs_B)).
    { refine (trans (interp_ext _ _ _ _ _ hEb) _). cbn [FixShape.ih_body FixShape.ih_entry_for]. fold tele.
      refine (trans hbody _). fold ivs. apply interp_ext. intros i.
      refine (sym (trans (fequal (fun l => tenvn _ γ (tup l) i) hpre) _)).
      have e1 := tenvn_tup (nfixedv (k, e) ++ ivs ++ [x']) γ i.
      rw !length_app hδl hivl in e1. cbn [length] in e1.
      replace (S d'.(rarg)) with (#|Δf| + (sh'.(FixShape.fs_nidx) + 1)).
      2:{ rw (ty_Δf_length _ _ sf' _ hsh''). have := sf_nidx_le _ _ _ sf'. lia. }
      refine (trans e1 _).
      have er : List.rev (nfixedv (k, e) ++ ivs ++ [x']) = (x' :: List.rev ivs) ++ List.rev (nfixedv (k, e)).
      { rw !List.rev_app_distr. reflexivity. }
      rw er. replace (#|Δf| + (sh'.(FixShape.fs_nidx) + 1)) with (S sh'.(FixShape.fs_nidx) + #|Δf|) by lia.
      have hl2 : #|x' :: List.rev ivs| = S sh'.(FixShape.fs_nidx) by (cbn; rw List.length_rev hivl; reflexivity).
      refine (trans (ctx_env_app _ _ #|Δf| (List.rev (nfixedv (k, e))) γ i hl2) _).
      apply ctx_env_ext. intros j.
      have eb := branch_env_shift g v mdecl cdecl0 u0 (map (interp g v N) sh.(FixShape.fs_pars)) bs N
                   (S (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|) + j).
      rw Nat.add_assoc in eb. exact (sym (trans eb (hNF j))). }
    split; [exact hpd'|split; [exact hB'|]].
    (* the children *)
    intros r hr.
    destruct (child_vals k' d' sh' pre r (nfixedv (k, e)) ivs x' hk' hsh'' hpre hδl hivl hpl) as [hcδ [hci' hcx]].
    split; [|split; [exact hcδ|]].
    { apply fnodes_intro; [exact (nth_error_Some_length hk')|].
      unfold fdty. rw hk' (tm_eq _ _ _ hk' hsh'') -hpl. apply tupcat_in_dsetn; [rw hpl; exact hpd'|].
      rw hpl (strip_prods_concl _ _ _ _ (sf_stripB _ _ _ sf')). exact hr. }
    intros idecl2 c2 cdecl2 pv2 bs2 hj2 hc2 hbsl2 hts2' hx2 hpv2.
    cbn [fst] in hj2. unfold nind in hj2. rw hsh in hj2. rw (proj2 hd) in hj2. injection hj2 as <-.
    have hpp : pv2 ≡ map (interp g v N) sh.(FixShape.fs_pars) := trans hpv2 (sym hpvF).
    (* the constructor and its arguments: those of the node *)
    destruct (shape_rel _ _ _ sf (hrelm _ _ _ hk hsh)) as [_ [_ hsc]].
    have hps' : Sort.is_propositional sh.(FixShape.fs_p).(psort) = false by (rw hps; exact hsc).
    have hel' := hel _ (proj2 hd).
    have hxx := trans (sym hx) (trans (fstS hxa) hx2).
    assert (hcc : c2 = c).
    { destruct (Sort.is_propositional idecl0.(ind_sort)) eqn:hip.
      - (* a proposition into a type: a singleton *)
        rw (hsingle_ctors _ _ _ _ c cdecl0 hd hip hps' hel' hc).
        exact (hsingle_ctors _ _ _ _ c2 cdecl2 hd hip hps' hel' hc2).
      - exact (eq_sym (ctor_val_tag _ _ _ _ _ hip hxx)). }
    subst c2. rw hc in hc2. injection hc2 as <-.
    assert (hbb : bs ≡ bs2).
    { destruct (Sort.is_propositional idecl0.(ind_sort)) eqn:hip.
      - have hpvl : #|map (interp g v N) sh.(FixShape.fs_pars)| = context_assumptions mdecl.(ind_params).
        { rw length_map (sf_pars _ _ _ sf) length_map length_firstn -(ic_npars _ _ _ (hclosed _ _ _ hd)) -hmd.
          have := sf_npars _ _ _ sf. lia. }
        unfold wv in hts2'.
        have hts2p := transpS (fun pv => tsat g _ (ctel cdecl0) (penv g _ mdecl pv) bs2) hpp hts2'.
        have hc0 := hsingle_ctors _ _ _ _ c cdecl0 hd hip hps' hel' hc. subst c.
        have h1 := hsingle_args _ _ _ _ cdecl0 u0 v _ bs hd hip hps' hel' hc hcons hvsat hpvl hpf hbsl hbs.
        have h2 := hsingle_args _ _ _ _ cdecl0 u0 v _ bs2 hd hip hps' hel' hc hcons hvsat hpvl hpf hbsl2 hts2p.
        exact (trans (sym (all_empty_repeat _ _ hbsl h1)) (all_empty_repeat _ _ hbsl2 h2)).
      - exact (ctor_val_args _ _ _ bs bs2 hip ltac:(lia) hxx). }
    assert (hEE : forall i, tenv g wv (ctel cdecl0) (penv g wv mdecl pv2) bs2 i ≡
                            tenv g wv (ctel cdecl0) (penv g wv mdecl (map (interp g v N) sh.(FixShape.fs_pars))) bs i).
    { intros i. exact (fequal2 (fun pv bs => tenv g wv (ctel cdecl0) (penv g wv mdecl pv) bs i) hpp (sym hbb)). }
    exists mq. unfold recarg_child. rw hdd hass hdec.
    have hkk : (inductive_mind ind0 == kn) = true by (rw -hkn'; apply eqb_refl).
    rw hkk. split; [exact ttS|split].
    { cbn [snd]. unfold nind. rw hsh'' hshi. reflexivity. }
    exists (tup bvals). split.
    { refine (transpS (fun X => _ ∈ X) (dsetp_env_ext _ _ _ _ _ _ (fun i => sym (hEE (S mq + i)))) hA). }
    split.
    - refine (trans hcx (trans hB _)). exact (fequal (fun y => uncn _ _ y _) (sym (hEE mq))).
    - refine (trans (fequal (fun l => _ ++ l) hci') (trans (sym hC) _)).
      apply map_interp_env. apply tenvn_ext. intros i. exact (sym (hEE (S mq + i))).
  Qed.

  (** The values of a branch's context and of the definition's arguments
      at a node satisfy them. *)
  Lemma branch_sat k d sh (sf : shape_facts Σ d sh) e (nd : node_data d sh sf e) :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    let m := S d.(rarg) + #|sh.(FixShape.fs_rest)| in
    e ∈ dsetp g v m d.(dtype) γ ->
    let idecl := nd_idecl _ _ _ _ nd in
    let cdecl := nd_cdecl _ _ _ _ nd in
    let p' := ob_pred sh (nd_inds _ _ _ _ nd) in
    let brctx := (case_branch_type sh.(FixShape.fs_ind) mdecl idecl p' (nd_br _ _ _ _ nd)
                    (FixShape.motive (case_predicate_context sh.(FixShape.fs_ind) mdecl idecl p') p')
                    (nd_c _ _ _ _ nd) cdecl).1 in
    let N := tenvn m γ e in
    let BE := branch_env g v mdecl cdecl sh.(FixShape.fs_p).(puinst) (map (interp g v N) sh.(FixShape.fs_pars))
                (nd_bs _ _ _ _ nd) N in
    (#|brctx| = #|cdecl.(cstr_args)|) × Box (sat_ass g v BE (brctx ++ sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele))).
  Proof.
    intros hk hsh m he idecl cdecl p' brctx N BE.
    have hmd := ty_sf_mdecl _ _ _ sf hsh.
    destruct nd as [idecl0 inds c cdecl0 br ob bs hd hwfp hpctx hps hparsa hc hbr hbo hobm' hobin hbsl hbs hx hci].
    cbn [nd_idecl nd_cdecl nd_inds nd_br nd_c nd_bs] in *. subst idecl cdecl.
    destruct (branch_obligation_inv _ _ _ _ _ _ _ _ _ _ _ hbo) as [hbl _].
    have hcl := hclosed _ _ _ hd. destruct (ctor_closed _ hcl hc) as [hca _].
    have hpl : #|sh.(FixShape.fs_pars)| = mdecl.(ind_npars).
    { rw (sf_pars _ _ _ sf) length_map length_firstn. have := sf_npars _ _ _ sf. rw hmd. lia. }
    have hcsl : context_assumptions (subst_instance p'.(puinst) mdecl.(ind_params)) = #|p'.(pparams)|.
    { rw context_assumptions_subst_instance. cbn. rw hpl. exact (eq_sym (ic_npars _ _ _ hcl)). }
    set (cs := mk_ctx_subst (subst_instance p'.(puinst) mdecl.(ind_params)) p'.(pparams)).
    have hcs : context_subst (subst_instance p'.(puinst) mdecl.(ind_params)) p'.(pparams) cs
      := mk_ctx_subst_spec hcsl.
    have hbrl : #|brctx| = #|cdecl0.(cstr_args)|.
    { unfold brctx. rw case_branch_type_fst. unfold case_branch_context, case_branch_context_gen.
      rw MRList.map2_length. unfold pre_case_branch_context_gen.
      rw inst_case_context_length cstr_branch_context_length. unfold forget_types. rw length_map. lia. }
    split; [exact hbrl|]. constructor.
    apply sat_ass_app_intro.
    - have hbn : #|forget_types br.(bcontext)| = #|cdecl0.(cstr_args)| by (unfold forget_types; rw length_map; exact hbl).
      destruct (branch_ctx_sem g hg (declared_name Σ) v sh.(FixShape.fs_ind) mdecl cdecl0 p'
                  (forget_types br.(bcontext)) cs N bs hbn hcs (ic_params _ _ _ hcl) hca) as [hiff htenv].
      have hsa := tsat_sat_ass g v brctx N bs (sndS hiff hbs).
      refine (sat_ass_ext _ _ _ _ _ _ hsa). intros i.
      destruct (Nat.ltb_spec i #|cdecl0.(cstr_args)|) as [hi|hi].
      + refine (trans (htenv i hi) _). exact (sym (branch_env_arg g v mdecl cdecl0 _ _ bs N i hi)).
      + replace i with (#|cdecl0.(cstr_args)| + (i - #|cdecl0.(cstr_args)|)) by lia.
        refine (trans _ (sym (branch_env_shift g v mdecl cdecl0 _ _ bs N _))).
        have e4 := tenv_shift g v (List.rev brctx) N bs (i - #|cdecl0.(cstr_args)|).
        rw List.length_rev hbrl in e4. exact e4.
    - rw hbrl. refine (sat_ass_ext _ _ _ _ _ _ (shape_sat v _ _ sf γ e he)).
      intros i. exact (sym (branch_env_shift g v mdecl cdecl0 _ _ bs N i)).
  Qed.

  (** ** The values of the induction hypotheses

      The value of an induction hypothesis, for the block's functions the
      curried functions of the values [rec] at the nodes: at values of its
      arguments, the function of the definition called, applied to the
      arguments of the call up to the recursive argument. *)
  Definition ihF (rec : fnode -> ZFSet) (BE : nat -> ZFSet) (δs : list ZFSet) (ie : FixShape.ih_entry)
      (Eq : nat -> ZFSet) : ZFSet :=
    curn g v #|FixShape.ih_tele ie| (FixShape.ih_type ie) Eq (fun ed =>
      apps (nth (FixShape.ih_def ie) (fvals g v γ mfix tm rec) ∅)
        (δs ++ map (interp g v (tenvn #|FixShape.ih_tele ie| Eq ed)) (FixShape.ih_idx ie) ++
         [appsA (FixShape.ih_ysort ie) (BE (FixShape.ih_pos ie)) (tlist #|FixShape.ih_tele ie| ed)])).

  Section Node.
  Context (k : nat) (d : def sort term) (sh : FixShape.fix_def_shape) (sf : shape_facts Σ d sh) (e : ZFSet)
    (nd : node_data d sh sf e) (hk : nth_error mfix k = Some d) (hsh : nth_error shapes k = Some sh).
  Let m := S d.(rarg) + #|sh.(FixShape.fs_rest)|.
  Context (he : e ∈ dsetn g v m d.(dtype) γ).
  Let idecl := nd_idecl _ _ _ _ nd.
  Let cdecl := nd_cdecl _ _ _ _ nd.
  Let p' := ob_pred sh (nd_inds _ _ _ _ nd).
  Let brty := case_branch_type sh.(FixShape.fs_ind) mdecl idecl p' (nd_br _ _ _ _ nd)
                (FixShape.motive (case_predicate_context sh.(FixShape.fs_ind) mdecl idecl p') p')
                (nd_c _ _ _ _ nd) cdecl.
  Let N := tenvn m γ e.
  Let BE := branch_env g v mdecl cdecl sh.(FixShape.fs_p).(puinst) (map (interp g v N) sh.(FixShape.fs_pars))
              (nd_bs _ _ _ _ nd) N.
  Let δs := nfixedv (k, e).
  Context (ihs : list FixShape.ih_entry) (t : term).
  Context (hihs : FixShape.ih_entries kn nup shapes (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|)
      #|cdecl.(cstr_args)| cdecl.(cstr_args) brty.1 = Some ihs).
  Context (habs : FixShape.abstract (#|cdecl.(cstr_args)| + (#|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)|))
      #|mfix| #|ihs| (FixShape.branch_call #|cdecl.(cstr_args)| sh.(FixShape.fs_nfixed) #|sh.(FixShape.fs_rest)|
         sh.(FixShape.fs_nidx) (map FixShape.fs_nidx shapes) ihs) 0 [] (nd_br _ _ _ _ nd).(bbody) = Some t).
  Context (hob : nd_ob _ _ _ _ nd =
    {| ob_ctx := FixShape.ih_context brty.1 ihs ++ brty.1 ++ sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele);
       ob_term := t; ob_type := lift0 #|ihs| brty.2; ob_sort := p'.(psort) |}).

  Definition ihv (rec : fnode -> ZFSet) : list ZFSet := ihfold (ihF rec BE δs) BE [] ihs.

  (** A hypothesis's value is in its type when the values at the children
      are in theirs. *)
  Lemma ihF_mem q ie Eq rec :
    nth_error ihs q = Some ie -> (forall i, Eq (q + i) ≡ BE i) -> headok g v Eq (FixShape.ih_type ie) ->
    (forall c, child c (k, e) -> rec c ∈ fconcl g v γ mfix tm c) ->
    ihF rec BE δs ie Eq ∈ interp g v Eq (FixShape.ih_type ie).
  Proof.
    intros hq hqE hhead hrc.
    destruct (ih_entries_spec _ _ _ _ _ _ _ _ hihs q ie hq)
      as [mq dd decl Δd ind0 u0' args0 s0 Δ T sI i' u' args' sI' k' sh' hdd hdecl hass hdec hkn' hstrip hup hsh'
          hshi hnargs hie].
    have hdef : FixShape.ih_def ie = k' by (rw hie; reflexivity).
    have hsort : FixShape.ih_sort ie = sh'.(FixShape.fs_sB) by (rw hie; reflexivity).
    have htel : FixShape.ih_tele ie = lift_context (mq + 1 + q) 0 Δ by (rw hie; reflexivity).
    destruct (ty_def_of_shape _ _ hsh') as [d' hk'].
    have sf' := ty_shape_facts _ _ _ hk' hsh'.
    destruct (shape_rel _ _ _ sf' (hrelm _ _ _ hk' hsh')) as [hsB' [hrest' _]].
    have hΔa := strip_prods_ass _ _ _ _ (strip_prods_s_strip _ _ _ _ _ _ hstrip).
    have htela : Forall (fun d => d.(decl_body) = None) (FixShape.ih_tele ie) by (rw htel; exact (lift_context_ass _ _ _ hΔa)).
    unfold ihF. apply curn_in.
    { unfold FixShape.ih_type. apply relprods_it_mkProd; [exact htela|rw hsort; exact hsB']. }
    { exact hhead. }
    intros ed hed.
    unfold FixShape.ih_type. rw (strip_prods_concl _ _ _ _ (strip_prods_it_mkProd _ _ _ htela)).
    rw -hdef in hk' hsh'.
    destruct (ih_node k d sh sf e nd ihs q ie Eq ed d' sh' hk hsh he hihs hq hqE hed hk' hsh') as [hpl [[hpd [hB hch]]]].
    refine (transpS (fun X => _ ∈ X) (sym hB) _).
    rw (nth_fvals _ _ _ _ _ _ _ (nth_error_Some_length hk')). unfold fdty. rw hk' (tm_eq _ _ _ hk' hsh').
    refine (transpS (fun X => X ∈ _) (sym (apps_curn g v (S d'.(rarg)) #|sh'.(FixShape.fs_rest)| _ γ _ _
              (relprods_prefix _ _ _ (hrelm _ _ _ hk' hsh')) hpl hpd)) _).
    rw (strip_prods_concl _ _ _ _ (sf_stripB _ _ _ sf')).
    apply curn_in; [exact hrest'| |].
    { have hok' := hok _ (nth_error_Some_length hk'). unfold fdty in hok'. rw hk' in hok'.
      have h := headok_dsetn g v _ _ _ _ hok' hpd.
      rw (strip_prods_concl _ _ _ _ (sf_stripB _ _ _ sf')) in h. exact h. }
    intros r hr. have hc := hrc _ (hch r hr).
    rw (fconcl_node _ _ _ _ hk' hsh') in hc.
    rw (strip_prods_concl _ _ _ _ (strip_prods_s_strip _ _ _ _ _ _ (sf_rest _ _ _ sf'))).
    rw -hpl in hc |- *.
    exact (transpS (fun X => _ ∈ X) (interp_ext _ _ _ _ _ (fun i => tenvn_tupcat _ _ γ r i)) hc).
  Qed.
  Lemma nth_error_split' {A} (l : list A) q a : nth_error l q = Some a -> l = firstn q l ++ a :: skipn (S q) l.
  Proof.
    intros hq. rw -{1}(firstn_skipn q l). f_equal. clear -hq. induction l as [|b l IH] in q, hq |- *; [destruct q; discriminate|].
    destruct q as [|q]; cbn in hq |- *; [now injection hq as ->|exact (IH _ hq)].
  Qed.

  (** [headok] of a hypothesis's type, from that of the obligation's
      closed type, the hypotheses before it in their types. *)
  Lemma ihF_head q ie rec :
    nth_error ihs q = Some ie ->
    let A := ihfold (ihF rec BE δs) BE [] (firstn q ihs) in
    (forall q' ie', q' < q -> nth_error ihs q' = Some ie' ->
       let A' := ihfold (ihF rec BE δs) BE [] (firstn q' ihs) in
       ihF rec BE δs ie' (ctx_env q' A' BE) ∈ interp g v (ctx_env q' A' BE) (FixShape.ih_type ie')) ->
    headok g v (ctx_env q A BE) (FixShape.ih_type ie).
  Proof.
    intros hq A hprev.
    have hql := nth_error_Some_length hq.
    have hAl : #|A| = q by (unfold A; rw ihfold_length length_firstn; lia).
    destruct (nd_obin _ _ _ _ nd (fun ob => Box (headok g v γ (ob_pi ob))) hobh) as [h].
    rw hob in h. unfold ob_pi in h. cbn [ob_ctx ob_sort ob_type] in h.
    set (f := fun e0 => FixShape.ih_decl (match nth_error brty.1 e0.(FixShape.ih_pos) with
                                          | Some d0 => d0.(decl_name)
                                          | None => {| binder_name := nAnon; binder_relevance := Relevant |}
                                          end) e0).
    set (Γq := FixShape.ih_context brty.1 (firstn q ihs) ++ brty.1 ++ sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele)).
    have hctx : FixShape.ih_context brty.1 ihs ++ brty.1 ++ sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele) =
                List.rev (map f (skipn (S q) ihs)) ++ (f ie :: Γq).
    { unfold Γq, FixShape.ih_context. fold f. rw {1}(nth_error_split' _ _ _ hq) map_app List.rev_app_distr.
      cbn [map List.rev]. now rw -!app_assoc. }
    rw hctx it_mkProd_or_LetIn_app in h.
    have hl1 : #|firstn q ihs| = q by (rw length_firstn; lia).
    assert (hqBE : forall i, ctx_env q A BE (q + i) ≡ BE i) by (intros i; rw -hAl ctx_env_after; reflexivity).
    destruct (branch_sat k d sh sf e nd hk hsh (dsetn_dsetp g v _ _ _ _ he)) as [hbrl [hbs]].
    refine (headok_peel_dom g v (f ie) Γq _ _ _ _ eq_refl h _ _).
    - apply sat_ass_app_intro.
      + apply sat_ass_ih_context. intros q' e' hq'.
        have hq'l := nth_error_Some_length hq'. rw hl1 in hq'l.
        have hq'' : nth_error ihs q' = Some e' := nth_error_firstn _ _ _ _ _ hq'.
        destruct (ihfold_env (ihF rec BE δs) BE (firstn q ihs) q' e' hq') as [_ [heq [hsh']]].
        have hmin : firstn q' (firstn q ihs) = firstn q' ihs by (rw firstn_firstn; f_equal; lia).
        rw hmin in heq hsh'.
        rw hl1 in heq hsh' |- *. fold A in heq. fold A in hsh'. rw heq.
        refine (transpS (fun X => _ ∈ X) (interp_ext _ _ _ _ _ (fun i => sym (hsh' i))) _).
        exact (hprev q' e' hq'l hq'').
      + unfold FixShape.ih_context. rw List.length_rev length_map hl1.
        refine (sat_ass_ext _ _ _ _ _ (fun i => sym (hqBE i)) hbs).
    - intros i. unfold Γq. rw !length_app. unfold FixShape.ih_context. rw List.length_rev length_map hl1 hbrl.
      have hm' : #|FixShape.fs_rest sh| + #|FixShape.fs_tele sh| = m by (unfold m; rw (shape_tele_length _ _ sf); lia).
      rw hm' -!Nat.add_assoc. refine (trans (hqBE _) _).
      unfold BE. refine (trans (branch_env_shift _ _ _ _ _ _ _ _ _) _).
      have hs := tenvn_shift m γ e i. unfold N, m in hs |- *.
      replace (S (rarg d) + (#|FixShape.fs_rest sh| + i)) with (S (rarg d) + #|FixShape.fs_rest sh| + i) by lia.
      exact hs.
  Qed.

  Lemma ih_all rec : (forall c, child c (k, e) -> rec c ∈ fconcl g v γ mfix tm c) ->
    forall q ie, nth_error ihs q = Some ie ->
      let A := ihfold (ihF rec BE δs) BE [] (firstn q ihs) in
      ihF rec BE δs ie (ctx_env q A BE) ∈ interp g v (ctx_env q A BE) (FixShape.ih_type ie).
  Proof.
    intros hrc.
    assert (h : forall n q ie, q < n -> nth_error ihs q = Some ie ->
      let A := ihfold (ihF rec BE δs) BE [] (firstn q ihs) in
      ihF rec BE δs ie (ctx_env q A BE) ∈ interp g v (ctx_env q A BE) (FixShape.ih_type ie)).
    { induction n as [|n IH]; intros q ie hn hq A; [destruct (Nat.nlt_0_r _ hn)|].
      have hAl : #|A| = q by (unfold A; rw ihfold_length length_firstn; have := nth_error_Some_length hq; lia).
      apply (ihF_mem q ie _ rec hq); [intros i; rw -hAl ctx_env_after; reflexivity| |exact hrc].
      apply ihF_head; [exact hq|]. intros q' ie' hq' hq'n. exact (IH q' ie' ltac:(lia) hq'n). }
    intros q ie hq. exact (h (S q) q ie (Nat.lt_succ_diag_r q) hq).
  Qed.

  Lemma ih_sat rec : (forall c, child c (k, e) -> rec c ∈ fconcl g v γ mfix tm c) ->
    sat_ass g v (ctx_env #|ihs| (ihv rec) BE) (FixShape.ih_context brty.1 ihs).
  Proof.
    intros hrc. apply sat_ass_ih_context. intros q ie hq.
    destruct (ihfold_env (ihF rec BE δs) BE ihs q ie hq) as [_ [heq [hsh']]].
    unfold ihv. rw heq.
    refine (transpS (fun X => _ ∈ X) (interp_ext _ _ _ _ _ (fun i => sym (hsh' i))) _).
    exact (ih_all rec hrc q ie hq).
  Qed.

  (** At a node, the branch with the values of the hypotheses is in the
      type of the definition after its arguments. *)
  Lemma node_mem rec : (forall c, child c (k, e) -> rec c ∈ fconcl g v γ mfix tm c) ->
    interp g v (ctx_env #|ihs| (ihv rec) BE) t ∈ interp g v N sh.(FixShape.fs_core).
  Proof.
    intros hrc. have hmd := ty_sf_mdecl _ _ _ sf hsh.
    have hon := ob_at_node Σ g hg hctor hclosed v γ d sh sf idecl (nd_inds _ _ _ _ nd) (nd_c _ _ _ _ nd) cdecl
                  (nd_br _ _ _ _ nd) ihs t e (nd_bs _ _ _ _ nd) (ihv rec).
    cbv zeta in hon. rw hmd in hon.
    destruct (shape_rel _ _ _ sf (hrelm _ _ _ hk hsh)) as [_ [_ hsc]].
    destruct (branch_obligation_inv _ _ _ _ _ _ _ _ _ _ _ (nd_bo _ _ _ _ nd)) as [hbl _].
    have hobn := nd_obm _ _ _ _ nd. rw hob in hobn.
    have hres := hon (nd_decl _ _ _ _ nd) (nd_ctor _ _ _ _ nd) (nd_wfp _ _ _ _ nd) (nd_pctx _ _ _ _ nd) hbl hobn
                   (dsetn_dsetp g v _ _ _ _ he) (nd_bsl _ _ _ _ nd) (nd_bsat _ _ _ _ nd) (nd_x _ _ _ _ nd)
                   (nd_ci _ _ _ _ nd) (ihfold_length _ _ _) (ih_sat rec hrc).
    rw hsc in hres. exact hres.
  Qed.

  Let Eo0 (rec : fnode -> ZFSet) : nat -> ZFSet :=
    branch_env g v mdecl cdecl sh.(FixShape.fs_p).(puinst) (map (interp g v N) sh.(FixShape.fs_pars))
      (nd_bs _ _ _ _ nd) (Eo m (fvals g v γ mfix tm rec) e).
  Let Ea0 (rec : fnode -> ZFSet) : nat -> ZFSet := ctx_env #|ihs| (ihv rec) BE.
  Let nloc := #|cdecl.(cstr_args)| + (#|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)|).

  (** The fixed values at the node. *)
  Lemma fixed_vals j : j < #|Δf| ->
    N (#|sh.(FixShape.fs_rest)| + sh.(FixShape.fs_nidx) + #|Δf| - j) ≡ nth j δs ∅.
  Proof.
    intros hj. destruct (node_vals k d sh sf e hk hsh (dsetn_dsetp g v _ _ _ _ he)) as [hδl [[_ hNF]]].
    have hδe : firstn #|Δf| (tlist m e) = δs.
    { unfold δs, nfixedv, ndl. cbn [fst snd]. now rw (tm_eq _ _ _ hk hsh). }
    rw hδe in hδl hNF.
    have h := hNF (#|Δf| - S j).
    replace (S (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|) + (#|Δf| - S j)) with
      (#|sh.(FixShape.fs_rest)| + sh.(FixShape.fs_nidx) + #|Δf| - j) in h by lia.
    refine (trans h _). unfold Fv, ctx_env. rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : #|Δf| - S j < #|Δf|)).
    rw rev_nth; [lia|]. now replace (#|δs| - S (#|Δf| - S j)) with j by lia.
  Qed.

  (** A call the branch's handler replaces denotes, the block's functions
      the curried functions of the values at the nodes, what the induction
      hypothesis applied to the call's arguments does, when these are in
      the hypothesis's domains. *)
  Lemma call_sem rec k0 k' stk r Eo' Ea' so :
    FixShape.branch_call #|cdecl.(cstr_args)| sh.(FixShape.fs_nfixed) #|sh.(FixShape.fs_rest)| sh.(FixShape.fs_nidx)
      (map FixShape.fs_nidx shapes) ihs k0 k' stk = Some r ->
    (forall i, Eo' (k0 + i) ≡ Eo0 rec i) -> (forall i, Ea' (k0 + i) ≡ Ea0 rec i) ->
    StkRel g v Eo' Ea' so stk -> ArgsIn g v Ea' (spine_annots r) ->
    interp g v Ea' r ≡ interp g v Eo' (mkApps (tRel (k0 + nloc + #|mfix| - 1 - k')) so).
  Proof.
    intros hc hBo hBa hst hargin.
    destruct (branch_call_spec _ _ _ _ _ _ _ _ _ _ hc) as [hlen hfx recarg jj bargs hnth hdec hjlo hjhi hfind].
    destruct (find_ih_spec _ _ _ _ _ _ _ _ _ _ _ hfind) as [qi ie hqi hpos hdef hlenb hcidx hspine hbargs hr].
    rw Nat.add_0_l in hcidx hr. subst r.
    destruct (ih_entries_spec _ _ _ _ _ _ _ _ hihs qi ie hqi)
      as [mq dd decl Δd ind0 u0' args0 s0 Δ T sI i' u' args' sI' k'' sh' hdd hdecl hass hdec' hkn' hstrip hup hsh'
          hshi hnargs hie].
    have hk'' : k'' = k' by (rw -hdef hie; reflexivity). subst k''.
    destruct (ty_def_of_shape _ _ hsh') as [d' hk']. have sf' := ty_shape_facts _ _ _ hk' hsh'.
    destruct (shape_rel _ _ _ sf' (hrelm _ _ _ hk' hsh')) as [hsB' _].
    have hsort : FixShape.ih_sort ie = sh'.(FixShape.fs_sB) by (rw hie; reflexivity).
    have htel : FixShape.ih_tele ie = lift_context (mq + 1 + qi) 0 Δ by (rw hie; reflexivity).
    have hidxe : FixShape.ih_idx ie = map (lift (mq + 1 + qi) #|Δ|) (skipn nup args') by (rw hie; reflexivity).
    have hΔa := strip_prods_ass _ _ _ _ (strip_prods_s_strip _ _ _ _ _ _ hstrip).
    have htela : Forall (fun d => d.(decl_body) = None) (FixShape.ih_tele ie) by (rw htel; exact (lift_context_ass _ _ _ hΔa)).
    have htell : #|FixShape.ih_tele ie| = #|Δ| by (rw htel lift_context_length; reflexivity).
    have hnidx' : nth k' (map FixShape.fs_nidx shapes) 0 = sh'.(FixShape.fs_nidx)
      := nth_error_nth _ _ _ (map_nth_error _ _ _ hsh').
    rw hnidx' in hlen hnth hspine hcidx |- *.
    have hsl := All2_length hst.
    set (n1 := sh.(FixShape.fs_nfixed) + sh'.(FixShape.fs_nidx) + 1) in *.
    rw -(firstn_skipn n1 so) mkApps_app mkApps_app.
    refine (mkApps_rel g v Eo' Ea' _ _ _ _ _ (All2_skipn _ _ _ _ _ n1 hst)).
    (* the hypothesis applied to the arguments *)
    set (A := ihfold (ihF rec BE δs) BE [] (firstn qi ihs)).
    set (Eq := ctx_env qi A BE).
    destruct (ihfold_env (ihF rec BE δs) BE ihs qi ie hqi) as [hAl [hv [hEq]]]. fold A Eq in hv, hEq.
    set (bvals := map (interp g v Ea') (map aa_arg bargs)).
    have hbl : #|bvals| = #|FixShape.ih_tele ie| by (unfold bvals; rw !length_map; exact hlenb).
    assert (hGa : interp g v Ea' (mkApps (tRel (k0 + #|ihs| - 1 - qi))
               (app_spine (lift_context (k0 + #|ihs| - qi) 0 (FixShape.ih_tele ie)) (FixShape.ih_sort ie)
                  (lift (k0 + #|ihs| - qi) #|FixShape.ih_tele ie| (FixShape.ih_body ie)) (map aa_arg bargs)))
             ≡ apps (ihF rec BE δs ie Eq) bvals).
    { unfold app_spine. refine (trans (interp_mkApps_spineA g v _ _ _ _ _ _ _ _) _).
      { rw context_assumptions_rev context_assumptions_lift_context (context_assumptions_ass _ htela) length_map. exact hlenb. }
      rw appsA_rel; [rw hsort; exact hsB'|]. fold bvals. cbn [interp].
      refine (fequal (fun f => apps f bvals) _).
      have hqil := nth_error_Some_length hqi.
      replace (k0 + #|ihs| - 1 - qi) with (k0 + (#|ihs| - S qi)) by lia.
      refine (trans (hBa _) _). unfold Ea0, ihv. rw hv. reflexivity. }
    (* the original call *)
    have hst1 := All2_firstn _ _ _ _ _ n1 hst.
    assert (hrel1 : Forall (fun a => Sort.is_propositional a.(aa_scod) = false) (firstn n1 so)).
    { clear -hst1 hspine hsort hsB'. rw hsort hsB' in hspine.
      induction hst1 as [|ao aa so' sa' [hs _] _ IH]; constructor.
      - cbn in hspine. apply andb_prop in hspine as [h1 _]. rw hs. destruct (Sort.is_propositional (aa_scod aa)); [discriminate|reflexivity].
      - apply IH. cbn in hspine. now apply andb_prop in hspine as [_ h2]. }
    have hk'l := nth_error_Some_length hk'.
    assert (hGo : interp g v Eo' (mkApps (tRel (k0 + nloc + #|mfix| - 1 - k')) (firstn n1 so)) ≡
                  apps (nth k' (fvals g v γ mfix tm rec) ∅) (map (fun a => interp g v Ea' a.(aa_arg)) (firstn n1 stk))).
    { refine (trans (interp_mkApps_rel _ _ _ _ _ hrel1) _). apply fequal2.
      - cbn [interp]. replace (k0 + nloc + #|mfix| - 1 - k') with (k0 + (#|cdecl.(cstr_args)| + (m + (#|mfix| - 1 - k')))).
        2:{ unfold nloc, m. rw (shape_tele_length _ _ sf). lia. }
        refine (trans (hBo _) _). unfold Eo0. refine (trans (branch_env_shift _ _ _ _ _ _ _ _ _) _).
        unfold Eo. refine (trans (tenvn_shift _ _ _ _) _). unfold ctx_env.
        rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : #|mfix| - 1 - k' < #|mfix|)).
        rw rev_nth; [rw length_fvals; lia|]. rw length_fvals. now replace (#|mfix| - S (#|mfix| - 1 - k')) with k' by lia.
      - clear -hst1. induction hst1 as [|ao aa so' sa' [_ [h]] _ IH]; [reflexivity|].
        exact (fequal2 (fun x y => x :: y) (sym h) IH). }
    refine (trans hGa (sym (trans hGo _))).
    (* the arguments of the original call, up to the recursive argument *)
    have hnf : sh.(FixShape.fs_nfixed) = #|Δf|.
    { rw (sf_nfixed _ _ _ sf) (ty_Δf_length _ _ sf _ hsh). reflexivity. }
    have hδl : #|δs| = #|Δf| by (destruct (node_split k d sh e hk hsh) as [_ [h _]]; exact h).
    assert (hstk1 : map (fun a => interp g v Ea' a.(aa_arg)) (firstn n1 stk) ≡
      δs ++ map (interp g v (tenvn #|FixShape.ih_tele ie| Eq (tup bvals))) (FixShape.ih_idx ie) ++
        [appsA (FixShape.ih_ysort ie) (BE (FixShape.ih_pos ie)) (tlist #|FixShape.ih_tele ie| (tup bvals))]).
    { unfold n1. rw (firstn_split3 _ _ _ _ hnth) !map_app.
      refine (fequal2 (fun a b => a ++ b) _ (fequal2 (fun a b => a ++ b) _ _)).
      - apply list_eqS_nth; [rw length_map length_firstn hδl hnf; lia|].
        intros j hj. rw length_map length_firstn in hj.
        destruct (hfx j ltac:(lia)) as [a [ha ea]].
        rw (nth_map_firstn _ stk sh.(FixShape.fs_nfixed) j a ltac:(lia) ha) ea. cbn [interp].
        rw hnf in hj.
        replace (k0 + #|ihs| + #|cstr_args cdecl| + #|FixShape.fs_rest sh| + FixShape.fs_nidx sh + FixShape.fs_nfixed sh - j)
          with (k0 + (#|ihs| + (#|cstr_args cdecl| + (#|FixShape.fs_rest sh| + FixShape.fs_nidx sh + #|Δf| - j)))) by lia.
        refine (trans (hBa _) _). unfold Ea0. rw ctx_env_after.
        refine (trans (branch_env_shift _ _ _ _ _ _ _ _ _) _). exact (fixed_vals j ltac:(lia)).
      - rw -map_map hcidx map_map. apply map_eqS. apply All_refl. intros t0. constructor.
        have hbt : #|map aa_arg bargs| = #|FixShape.ih_tele ie| by (rw length_map; exact hlenb).
        refine (trans (interp_subst_lift g v Ea' _ _ _ _ hbt) _).
        apply interp_ext. intros i. fold bvals.
        refine (sym (trans (tenvn_tup' _ _ _ _ hbl) _)). apply ctx_env_ext. intros j.
        refine (sym (trans _ (hEq j))). replace (k0 + #|ihs| - qi + j) with (k0 + (#|ihs| - qi + j)).
        2:{ have := nth_error_Some_length hqi. lia. }
        refine (trans (hBa _) _). unfold Ea0, ihv. reflexivity.
      - refine (fequal (fun x => [x]) _). rw (decompose_app_inv hdec).
        refine (trans (interp_mkApps_unif g v Ea' (FixShape.ih_ysort ie) _ _ _) _).
        { apply Forall_forall. intros a hin. have h := proj1 (forallb_forall _ _) hbargs a hin. cbn in h. now apply eqb_eq in h. }
        rw -map_map. fold bvals. refine (fequal2 (fun f l => appsA _ f l) _ (sym (tlist_tup' _ _ hbl))).
        cbn [interp]. rw hpos. have hj' : jj = k0 + (#|ihs| + (jj - k0 - #|ihs|)) by lia.
        rw {1}hj'. refine (trans (hBa _) _). unfold Ea0. rw ctx_env_after. reflexivity. }
    refine (trans (fequal (fun l => apps _ l) hstk1) _).
    (* both are the value of the hypothesis at the arguments *)
    unfold ihF. rw hdef.
    refine (sym (apps_curn_eq g v _ _ _ _ _ _ hbl _)).
    { unfold FixShape.ih_type. apply relprods_it_mkProd; [exact htela|rw hsort; exact hsB']. }
    intros _ _.
    (* the arguments of the hypothesis are in its domains *)
    rw spine_annots_mkApps in hargin. cbn [spine_annots] in hargin. rw app_nil_l in hargin.
    have hargl : #|map aa_arg bargs| = #|lift_context (k0 + #|ihs| - qi) 0 (FixShape.ih_tele ie)|
      by (rw length_map lift_context_length; exact hlenb).
    have hmem := spine_ArgsIn_dsetn g v _ (FixShape.ih_sort ie) _ (map aa_arg bargs) Ea'
                   (lift_context_ass (k0 + #|ihs| - qi) 0 _ htela) hargl ltac:(rw hsort; exact hsB') (fstS (fstS (ArgsIn_app _ _ _ _ _) hargin)).
    fold bvals in hmem.
    have hpe : it_mkProd_or_LetIn (lift_context (k0 + #|ihs| - qi) 0 (FixShape.ih_tele ie)) (FixShape.ih_sort ie)
               (lift (k0 + #|ihs| - qi) #|FixShape.ih_tele ie| (FixShape.ih_body ie)) =
             lift0 (k0 + #|ihs| - qi) (FixShape.ih_type ie)
      by (unfold FixShape.ih_type; rw PCUICLiftSubst.lift_it_mkProd_or_LetIn Nat.add_0_r; reflexivity).
    rw hpe lift_context_length in hmem.
    refine (dsetn_env _ _ _ _ _ _ _ _ (dsetn_lift0 _ _ _ _ _ _ _ hmem)). intros j.
    refine (trans _ (hEq j)). replace (k0 + #|ihs| - qi + j) with (k0 + (#|ihs| - qi + j)).
    2:{ have := nth_error_Some_length hqi. lia. }
    refine (trans (hBa _) _). unfold Ea0, ihv. reflexivity.
  Qed.

  (** The node equation: the definition's match at the node is the body of
      the branch's obligation, at the values of the hypotheses, when the
      values at the children are in their types (the replacement property
      of the obligation holds at values that satisfy its context). *)
  Lemma node_eq rec : (forall c, child c (k, e) -> rec c ∈ fconcl g v γ mfix tm c) ->
    fstep g v γ mfix tm tinner (k, e) rec ≡ interp g v (Ea0 rec) t.
  Proof.
    intros hrc. rw (fstep_node k d sh e rec hk hsh).
    have hl := length_fvals g v γ mfix tm rec.
    refine (trans (case_node k d sh sf e nd (fvals g v γ mfix tm rec) hk hsh hl) _). apply sym.
    have hm : #|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)| = m by (unfold m; rw (shape_tele_length _ _ sf); lia).
    destruct (branch_loc cdecl sh.(FixShape.fs_p).(puinst) (map (interp g v N) sh.(FixShape.fs_pars)) (nd_bs _ _ _ _ nd)
                m (fvals g v γ mfix tm rec) e hl) as [hlo hhi].
    pose (BR := fun Bo Ba : nat -> ZFSet => (forall i, Bo i ≡ Eo0 rec i) ∧ (forall i, Ba i ≡ Ea0 rec i)).
    assert (hext : forall Bo Ba Bo' Ba', (forall i, Bo i ≡ Bo' i) -> (forall i, Ba i ≡ Ba' i) -> BR Bo Ba -> BR Bo' Ba').
    { intros Bo Ba Bo' Ba' eo ea [h1 h2]. split; intros i; [exact (trans (sym (eo i)) (h1 i))|exact (trans (sym (ea i)) (h2 i))]. }
    assert (hlocr : forall Bo Ba, BR Bo Ba -> forall i, i < nloc -> Ba (#|ihs| + i) ≡ Bo i).
    { intros Bo Ba [h1 h2] i hi. refine (trans (h2 _) (trans _ (sym (h1 i)))).
      unfold Ea0. rw ctx_env_after. have h := hlo i ltac:(unfold nloc in hi; lia). rw ctx_env_nil in h. exact h. }
    assert (hout : forall Bo Ba, BR Bo Ba -> forall i, nloc + #|mfix| <= i -> Ba (i - #|mfix| + #|ihs|) ≡ Bo i).
    { intros Bo Ba [h1 h2] i hi. refine (trans (h2 _) (trans _ (sym (h1 i)))).
      unfold Ea0. rw Nat.add_comm ctx_env_after. have h := hhi i ltac:(unfold nloc in hi; lia).
      rw ctx_env_nil Nat.add_0_r in h. exact h. }
    (* the calls and their replacements *)
    assert (hsem : forall k0 k' stk r Eo' Ea' so,
               FixShape.branch_call #|cdecl.(cstr_args)| sh.(FixShape.fs_nfixed) #|sh.(FixShape.fs_rest)|
                 sh.(FixShape.fs_nidx) (map FixShape.fs_nidx shapes) ihs k0 k' stk = Some r ->
               AgreeE BR k0 Eo' Ea' -> StkRel g v Eo' Ea' so stk -> ArgsIn g v Ea' (spine_annots r) ->
               interp g v Ea' r ≡ interp g v Eo' (mkApps (tRel (k0 + nloc + #|mfix| - 1 - k')) so)).
    { intros k0 k' stk r Eo' Ea' so hc [_ [h1 h2]] hst hin. exact (call_sem rec k0 k' stk r Eo' Ea' so hc h1 h2 hst hin). }
    have hiok := ih_entries_ok _ _ _ _ _ _ _ _ hihs.
    have hah := branch_call_site g v nloc #|mfix| _ _ _ _ _ ihs BR hext hlocr hout hiok hsem.
    assert (hass : Forall (fun e => Forall (fun d => d.(decl_body) = None) e.(FixShape.ih_tele)) ihs).
    { apply Forall_forall. intros e0 he0. destruct (In_nth_error _ _ he0) as [q hq]. exact (proj1 (hiok q e0 hq)). }
    have hcs := branch_call_syn nloc #|mfix| #|cdecl.(cstr_args)| sh.(FixShape.fs_nfixed) #|sh.(FixShape.fs_rest)|
                  sh.(FixShape.fs_nidx) (map FixShape.fs_nidx shapes) ihs hass.
    (* the replacement property of the obligation, under its context *)
    have hpa := nd_obin _ _ _ _ nd (fun ob => PabsT Σ g Γ0 (ob_lambda ob)) hobabs. cbv beta in hpa.
    rw hob in hpa. destruct (hpa _ _ _ _ eq_refl) as [[hP] [hC]].
    assert (hag : AgreeE BR 0 (Eo0 rec) (Ea0 rec)).
    { split; [intros i hi; destruct (Nat.nlt_0_r _ hi)|split; intros i; reflexivity]. }
    refine (hP v hvsat nloc #|mfix| #|ihs| _ BR _ hah hcs 0 _ (Eo0 rec) (Ea0 rec) habs hag _).
    (* the values of the hypotheses, of the branch's arguments and of the definition's satisfy it *)
    destruct (branch_sat k d sh sf e nd hk hsh (dsetn_dsetp g v _ _ _ _ he)) as [hbrl [hbs]].
    have hicl : #|FixShape.ih_context brty.1 ihs| = #|ihs|
      by (unfold FixShape.ih_context; rw List.length_rev length_map; reflexivity).
    apply (hC v (Ea0 rec) hvsat).
    - refine (sat_ctx_ext _ _ _ _ _ _ hγ0). intros n. cbn [ob_ctx]. rw !length_app hicl hbrl hm -!Nat.add_assoc.
      unfold Ea0. rw ctx_env_after. unfold BE. refine (sym (trans (branch_env_shift _ _ _ _ _ _ _ _ _) _)).
      replace (S (rarg d) + (#|FixShape.fs_rest sh| + n)) with (m + n) by (unfold m; lia).
      exact (tenvn_shift _ _ _ _).
    - cbn [ob_ctx]. apply sat_ass_app_intro; [exact (ih_sat rec hrc)|].
      rw hicl. refine (sat_ass_ext _ _ _ _ _ _ hbs). intros i. unfold Ea0. rw ctx_env_after. reflexivity.
  Qed.

  (** The values of the hypotheses only read the values at the children. *)
  Lemma ihF_ext rec rec' q ie A : nth_error ihs q = Some ie -> #|A| = q ->
    (forall c, child c (k, e) -> rec c ≡ rec' c) ->
    ihF rec BE δs ie (ctx_env q A BE) ≡ ihF rec' BE δs ie (ctx_env q A BE).
  Proof.
    intros hq hAl hch. unfold ihF. apply curn_ext. intros ed hed.
    destruct (ih_entries_spec _ _ _ _ _ _ _ _ hihs q ie hq)
      as [mq dd decl Δd ind0 u0' args0 s0 Δ T sI i' u' args' sI' k' sh' hdd hdecl hass hdec hkn' hstrip hup hsh'
          hshi hnargs hie].
    have hdef : FixShape.ih_def ie = k' by (rw hie; reflexivity).
    destruct (ty_def_of_shape _ _ hsh') as [d' hk']. have sf' := ty_shape_facts _ _ _ hk' hsh'.
    rw -hdef in hk' hsh'.
    assert (hqE : forall i, ctx_env q A BE (q + i) ≡ BE i) by (intros i; rw -hAl ctx_env_after; reflexivity).
    destruct (ih_node k d sh sf e nd ihs q ie _ ed d' sh' hk hsh he hihs hq hqE hed hk' hsh') as [hpl [[hpd [_ hchn]]]].
    have hk'l := nth_error_Some_length hk'.
    rw !(nth_fvals _ _ _ _ _ _ _ hk'l). unfold fdty. rw hk' (tm_eq _ _ _ hk' hsh').
    refine (trans (apps_curn g v (S d'.(rarg)) #|sh'.(FixShape.fs_rest)| _ γ _ _
              (relprods_prefix _ _ _ (hrelm _ _ _ hk' hsh')) hpl hpd) _).
    refine (sym (trans (apps_curn g v (S d'.(rarg)) #|sh'.(FixShape.fs_rest)| _ γ _ _
              (relprods_prefix _ _ _ (hrelm _ _ _ hk' hsh')) hpl hpd) _)).
    apply curn_ext. intros r hr. rw (strip_prods_concl _ _ _ _ (sf_stripB _ _ _ sf')) in hr.
    exact (sym (hch _ (hchn r hr))).
  Qed.

  Lemma ihv_ext rec rec' : (forall c, child c (k, e) -> rec c ≡ rec' c) -> ihv rec ≡ ihv rec'.
  Proof.
    intros hch.
    assert (h : forall q, q <= #|ihs| -> ihfold (ihF rec BE δs) BE [] (firstn q ihs) ≡
                                         ihfold (ihF rec' BE δs) BE [] (firstn q ihs)).
    { induction q as [|q IH]; intros hq; [reflexivity|].
      destruct (nth_error ihs q) as [ie|] eqn:hie; [|apply nth_error_None in hie; lia].
      have hsplit : firstn (S q) ihs = firstn q ihs ++ [ie].
      { replace (S q) with (q + 1) by lia. rw firstn_add (skipn_nth_error _ _ _ hie). reflexivity. }
      rw hsplit !ihfold_app. cbn [ihfold].
      have hAl : #|ihfold (ihF rec BE δs) BE [] (firstn q ihs)| = q by (rw ihfold_length length_firstn; lia).
      refine (fequal2 (fun x y => x :: y) _ (IH ltac:(lia))). rw hAl.
      refine (trans (ihF_ext rec rec' q ie _ hie hAl hch) _).
      have hAl' : #|ihfold (ihF rec' BE δs) BE [] (firstn q ihs)| = q by (rw ihfold_length length_firstn; lia).
      rw hAl'. exact (fequal (fun A => ihF rec' BE δs ie (ctx_env q A BE)) (IH ltac:(lia))). }
    have h' := h #|ihs| (Nat.le_refl _). rw firstn_all in h'. exact h'.
  Qed.

  End Node.

  (** A block into types over a family with recursive arguments has a
      unique solution: the values at the nodes, defined by well-founded
      recursion on the children, are the bodies of the obligations of the
      branches the matches take, at the values of the induction
      hypotheses. *)
  Theorem fix_ok_type :
    (forall l, #|l| = #|mfix| ->
      (forall k, k < #|mfix| -> nth k l ∅ ∈ interp g v γ (fdty mfix k)) ->
      forall k, k < #|mfix| ->
        interp g v (ctx_env #|mfix| (List.rev l) γ) (fdbody mfix k) ∈ interp g v γ (fdty mfix k)) ->
    exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))).
  Proof.
    intros hbody.
    apply (fix_sol_rec g v γ mfix tm tinner child child_wf); [| |exact tm_rel|exact tm_strip|exact hok|exact hbody].
    - intros [k e] rec rec' ht hrc hch. apply (node_cases k e _ ht). intros d sh hk hsh he.
      have sf := ty_shape_facts _ _ _ hk hsh.
      apply (node_dec k d sh sf e _ hk hsh (dsetn_dsetp g v _ _ _ _ he)). intros nd.
      destruct (branch_obligation_inv _ _ _ _ _ _ _ _ _ _ _ (nd_bo _ _ _ _ nd)) as [_ [ihs [t [hihs [habs hob]]]]].
      rw (ty_nup _ _ _ sf hsh) in hihs.
      assert (hrc' : forall c, child c (k, e) -> rec' c ∈ fconcl g v γ mfix tm c).
      { intros c hc. exact (transpS (fun y => y ∈ _) (hch c hc) (hrc c hc)). }
      refine (trans (node_eq k d sh sf e nd hk hsh he ihs t hihs habs hob rec hrc) _).
      refine (trans _ (sym (node_eq k d sh sf e nd hk hsh he ihs t hihs habs hob rec' hrc'))).
      exact (fequal (fun l => interp g v (ctx_env #|ihs| l _) t) (ihv_ext k d sh sf e nd hk hsh he ihs hihs rec rec' hch)).
    - intros [k e] rec ht hch. apply (node_cases k e _ ht). intros d sh hk hsh he.
      have sf := ty_shape_facts _ _ _ hk hsh.
      apply (node_dec k d sh sf e _ hk hsh (dsetn_dsetp g v _ _ _ _ he)). intros nd.
      destruct (branch_obligation_inv _ _ _ _ _ _ _ _ _ _ _ (nd_bo _ _ _ _ nd)) as [_ [ihs [t [hihs [habs hob]]]]].
      rw (ty_nup _ _ _ sf hsh) in hihs.
      rw (fconcl_node _ _ _ _ hk hsh).
      exact (transpS (fun X => X ∈ _) (sym (node_eq k d sh sf e nd hk hsh he ihs t hihs habs hob rec hch))
               (node_mem k d sh sf e nd hk hsh he ihs t hihs hob rec hch)).
  Qed.

  End Rec.
End FixType.
(** ** The closed types of the obligations satisfy [headok] *)

Lemma fix_prems_obligations_headok {cf : checker_flags} {gc : GuardChecker} {gsh : GuardShape} (Σ : global_env_ext) (g : genv) Γ mfix obs :
  fix_prems Σ g Γ mfix -> FixShape.fix_obligations Σ mfix = Some obs ->
  forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  All (fun ob => Box (headok g v γ (ob_pi ob))) obs.
Proof.
  intros hp ho v γ hv hγ.
  eapply All_impl; [exact (fix_prems_obligation_types Σ g Γ mfix obs hp ho)|]. intros ob [_ [_ [_ hm]]].
  destruct hm as [_ h]. constructor. exact (h v γ hv hγ).
Qed.

(** ** The matches of the definitions, from their typing

    A recursor-shaped definition's body is a match under abstractions; its
    typing types the match, so the match is at a consistent instance and at
    an allowed elimination. *)

Lemma typing_lambda_inv {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ t T : Σ ⨾ Γ ⊢ t : T ->
  forall na s1 s2 A B b, t = tLambda na s1 s2 A B b -> ∑ T', Σ ⨾ Γ ,, vass na s1 A ⊢ b : T'.
Proof.
  induction 1; intros na0 s10 s20 A0 B0 b0 ee; try discriminate.
  - injection ee as -> -> -> -> -> ->. eexists. eassumption.
  - exact (IHX1 _ _ _ _ _ _ ee).
  - exact (IHX1 _ _ _ _ _ _ ee).
  - exact (IHX1 _ _ _ _ _ _ ee).
Qed.

Lemma typing_strip_lambdas {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) n : forall Γ t T t',
  Σ ⨾ Γ ⊢ t : T -> FixShape.strip_lambdas n t = Some t' -> ∑ Γ' T', Σ ⨾ Γ' ⊢ t' : T'.
Proof.
  induction n as [|n IH]; intros Γ t T t' h e.
  - cbn in e. injection e as <-. exact (Γ; (T; h)).
  - destruct t; cbn in e; try discriminate.
    destruct (typing_lambda_inv _ _ _ _ h _ _ _ _ _ _ eq_refl) as [T' h'].
    exact (IH _ _ _ _ h' e).
Qed.

Lemma typing_case_inv {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ t T : Σ ⨾ Γ ⊢ t : T ->
  forall ci p c brs, t = tCase ci p c brs ->
  ∑ mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst) ×
    is_allowed_ind_elimination idecl.(ind_kelim) p.(psort).
Proof.
  induction 1; intros cix px cx brsx ee; try discriminate.
  - injection ee as -> -> -> ->.
    match goal with H : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as [? ? hcons ? ? hel ? ? ? ? ? hse] end.
    exists mdecl, idecl. split; [assumption|split; [exact hcons|now rw hse]].
  - exact (IHX1 _ _ _ _ ee).
  - exact (IHX1 _ _ _ _ ee).
  - exact (IHX1 _ _ _ _ ee).
Qed.

Lemma fix_prems_case {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv) Γ mfix k d sh :
  fix_prems Σ g Γ mfix -> nth_error mfix k = Some d -> shape_facts Σ d sh ->
  ∑ mdecl idecl, declared_inductive Σ sh.(FixShape.fs_ind) mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) sh.(FixShape.fs_p).(puinst) ×
    is_allowed_ind_elimination idecl.(ind_kelim) sh.(FixShape.fs_p).(psort).
Proof.
  intros (_ & _ & _ & hbod & _ & _) hk sf.
  destruct (All_nth_error _ _ _ _ _ hbod hk) as [[ht _] _].
  destruct (typing_strip_lambdas _ _ _ _ _ _ ht (sf_body _ _ _ sf)) as [Γ' [T' hc]].
  destruct (typing_case_inv _ _ _ _ hc _ _ _ _ eq_refl) as [mdecl [idecl [hd hrest]]].
  rw (sf_ci _ _ _ sf) in hd. exact (mdecl; (idecl; (hd, hrest))).
Qed.

(** ** Blocks into propositions or into types

    The motive of a block: its definitions are into propositions up to
    their arguments after the recursive one, or they are all into types.
    A block into types may recurse on a family of propositions, such as an
    accessibility predicate: its matches are then singleton eliminations. *)
Definition block_motive (mfix : mfixpoint) (shapes : list FixShape.fix_def_shape) : Type :=
  (forall k d sh, nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
     proprods (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype)) +
  (forall k d sh, nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
     relprods (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype)).

(** The inductive [check_one_fix] reads off a recursor-shaped definition is
    the one of its shape. *)
Lemma decompose_prod_assum_up_strip Γ t :
  decompose_prod_assum_up Γ (strip_up t) = decompose_prod_assum_up Γ t.
Proof. induction t in Γ |- *; cbn; try reflexivity. apply IHt. Qed.

Lemma strip_prods_decompose_up n t Δ T Γ :
  FixShape.strip_prods n t = Some (Δ, T) ->
  decompose_prod_assum_up Γ t = decompose_prod_assum_up (Δ ++ Γ) T.
Proof.
  induction n as [|n IH] in t, Δ, T, Γ |- *; cbn; [intros h; now injection h as <- <-|].
  rw -(decompose_prod_assum_up_strip Γ t).
  destruct (strip_up t) as [| | | | | na sA sB A t2| | | | | | | | | | | | | literal_family literal_payload | ]; try discriminate. cbn.
  destruct (FixShape.strip_prods n t2) as [[Δ0 T0]|] eqn:e; cbn; [|discriminate].
  intros h. injection h as <- <-. rw (IH _ _ _ _ e) -app_assoc. reflexivity.
Qed.

Lemma smash_context_assumptions Δ Γ : Forall (fun d => d.(decl_body) = None) Γ ->
  smash_context Δ Γ = Δ ++ Γ.
Proof.
  induction Γ as [|d Γ IH] in Δ |- *; cbn; [now rw app_nil_r|].
  intros h. inversion h as [|? ? hd hΓ]; subst. destruct d as [na [b|] ty]; cbn in hd; [discriminate|].
  rw (IH _ hΓ) -app_assoc. reflexivity.
Qed.

Lemma check_one_fix_shape Σ d sh : FixShape.def_shape Σ d = Some sh ->
  check_one_fix d = Some sh.(FixShape.fs_ind).(inductive_mind).
Proof.
  intros hs. have sf := def_shape_facts _ _ _ hs.
  have hass := strip_prods_ass _ _ _ _ (sf_stripB _ _ _ sf).
  have hdec := strip_prods_decompose_up _ _ _ _ [] (sf_stripB _ _ _ sf).
  rw (decompose_prod_assum_up_ctx (_ ++ [])) in hdec.
  have hX : strip_up (sf_X _ _ _ sf) = tInd sh.(FixShape.fs_ind) sh.(FixShape.fs_u) (sf_args _ _ _ sf).
  { rw -(FixShape.strip_up_s_fst _ (sf_sA0 _ _ _ sf)) (sf_Xup _ _ _ sf). reflexivity. }
  destruct d as [na ty b arg]. unfold check_one_fix. cbn in hdec |- *. rw hdec.
  destruct (decompose_prod_assum_up [] (FixShape.fs_B sh)) as [c' t'].
  rw /app_context smash_context_app app_nil_r (smash_context_assumptions _ _ hass).
  rw List.rev_app_distr. cbn [List.rev].
  have hl := sf_Δlen _ _ _ sf. cbn in hl.
  rw -app_assoc nth_error_app2; [rw List.length_rev; lia|].
  rw List.length_rev hl Nat.sub_diag. cbn. rw hX. destruct (FixShape.fs_ind sh). reflexivity.
Qed.

(** The inductive a well-formed recursor-shaped block recurses on is
    [Finite]. *)
Lemma wf_fixpoint_shapes Σ mfix shapes k sh : wf_fixpoint Σ mfix ->
  map_option_out (map (FixShape.def_shape Σ) mfix) = Some shapes -> nth_error shapes k = Some sh ->
  check_recursivity_kind (lookup_env Σ) sh.(FixShape.fs_ind).(inductive_mind) Finite.
Proof.
  intros hwf hs hsh.
  destruct (nth_error mfix k) as [d|] eqn:hk.
  2:{ apply nth_error_None in hk. have := nth_error_Some_length hsh.
      have hl := map_option_out_length _ _ hs. rw length_map in hl. lia. }
  have hd := PCUICFixShapeInst.def_shape_nth _ _ _ _ _ _ hs hk hsh.
  have hc := check_one_fix_shape _ _ _ hd.
  unfold wf_fixpoint, wf_fixpoint_gen in hwf. apply andb_prop in hwf as [_ hwf].
  destruct (map_option_out (map check_one_fix mfix)) as [[|ind inds]|] eqn:ho; try discriminate.
  destruct (map_option_out_nth _ _ _ _ _ ho hk) as [ind' [h1 h2]]. rw hc in h1. injection h1 as <-.
  apply andb_prop in hwf as [hwf _]. apply andb_prop in hwf as [hall hrk].
  enough (e : ind = sh.(FixShape.fs_ind).(inductive_mind)) by (rw -e; exact hrk).
  destruct k as [|k]; cbn in h2; [now injection h2|].
  have h := proj1 (forallb_forall _ _) hall _ (nth_error_In _ _ h2). exact (eqb_eq _ _ h).
Qed.

(** A recursor-shaped block recurses on a [Finite] block whose types
    eliminate into [SProp]. *)
Lemma block_facts_finite {cf : checker_flags} {gc : GuardChecker} {gsh : GuardShape} (Σ : global_env_ext) (g : genv) Γ mfix obs
  (bf : block_facts Σ mfix obs) :
  fix_prems Σ g Γ mfix -> check_recursivity_kind (lookup_env Σ) (bf_kn _ _ _ bf) Finite.
Proof.
  intros hp. destruct (fix_prems_obligations_real Σ g Γ mfix hp) as [obs' ho].
  have hs := bf_map _ _ _ bf. have hkn := bf_kn_eq _ _ _ bf.
  destruct (bf_shapes _ _ _ bf) as [|sh0 shs] eqn:e.
  - unfold FixShape.fix_obligations, FixShape.fix_obligations_lk in ho. rw hs in ho. cbn in ho. discriminate.
  - have h := wf_fixpoint_shapes _ _ _ 0 sh0 hp.2.2.2.2.1 hs eq_refl. rw (hkn 0 sh0 eq_refl) in h. exact h.
Qed.

(** A recursor-shaped block with the block hypotheses and a motive has a
    unique solution. *)
Theorem fix_ok_block {cf : checker_flags} {gc : GuardChecker} {gsh : GuardShape} (Σ : global_env_ext) (g : genv) (hg : genv_ok g)
  (hctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args)
  (hclosed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl)
  (hbranch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    forall cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
    g.(g_branch) ind k u v pv cv ≡ branch_sem g mdecl idecl k u v pv cv)
  (hind_sub : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> satisfies v (global_ext_constraints Σ) -> x ∈ g.(g_ind) ind u v args ->
    pars_fit g mdecl (subst_instance_valuation u v) args ∧ x ∈ ind_sem g mdecl idecl u v args)
  (hsingle_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0)
  (hsingle_args : forall ind mdecl idecl (s : sort) cdecl u v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
    all_in (fun x => x ≡ ∅) bs)
  (huniq : forall kn m m', declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m')
  (hrec : forall kn mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    declared_minductive Σ kn mdecl -> check_recursivity_kind (lookup_env Σ) kn Finite ->
    satisfies v (global_ext_constraints Σ) ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    rec_step g kn mdecl u v P ->
    forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a -> P j a x)
  Γ mfix :
  fix_prems Σ g Γ mfix ->
  (forall obs (bf : block_facts Σ mfix obs),
     block_hyps Σ g Γ mfix (bf_shapes _ _ _ bf) (bf_kn _ _ _ bf) (bf_mdecl _ _ _ bf) ×
     block_motive mfix (bf_shapes _ _ _ bf)) ->
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
         exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix)))).
Proof.
  intros hp hh. destruct (fix_prems_obligations_real Σ g Γ mfix hp) as [obs ho].
  have bf := fix_obligations_facts _ _ _ ho.
  destruct (hh obs bf) as [bh hmot].
  set (Δf := match bf_shapes _ _ _ bf with sh :: _ => sh.(FixShape.fs_fixed) | [] => [] end).
  assert (hfixed : forall k sh, nth_error (bf_shapes _ _ _ bf) k = Some sh -> sh.(FixShape.fs_fixed) = Δf).
  { intros k sh hk. unfold Δf. destruct (bf_shapes _ _ _ bf) as [|sh0 shs] eqn:e; [destruct k; discriminate|].
    have h := bf_fixed _ _ _ bf k 0 sh sh0. rw e in h. exact (h hk eq_refl). }
  have hind_sub' := fun ind mdecl idecl u v args x hd hinf hv hx => sndS (hind_sub ind mdecl idecl u v args x hd hinf hv hx).
  have hpfit := fun ind mdecl idecl u v args x hd hinf hv hx => fstS (hind_sub ind mdecl idecl u v args x hd hinf hv hx).
  (* the matches, from the typing of the bodies *)
  assert (hcasety : forall k sh, nth_error (bf_shapes _ _ _ bf) k = Some sh ->
    consistent_instance_ext Σ (bf_mdecl _ _ _ bf).(ind_universes) sh.(FixShape.fs_p).(puinst) ×
    (forall idecl, nth_error (bf_mdecl _ _ _ bf).(ind_bodies) sh.(FixShape.fs_ind).(inductive_ind) = Some idecl ->
       is_allowed_ind_elimination idecl.(ind_kelim) sh.(FixShape.fs_p).(psort))).
  { intros k sh hsh. destruct (nth_error mfix k) as [d|] eqn:hk.
    2:{ apply nth_error_None in hk. have := nth_error_Some_length hsh.
        have hl := map_option_out_length _ _ (bf_map _ _ _ bf). rw length_map in hl. lia. }
    destruct (map_option_out_nth _ _ _ _ _ (bf_map _ _ _ bf) hk) as [sh' [h1 h2]].
    rw hsh in h2. injection h2 as <-. have sf := def_shape_facts _ _ _ h1.
    destruct (fix_prems_case Σ g Γ mfix k d sh hp hk sf) as [mdecl [idecl [hd [hcons hel]]]].
    have hmd : mdecl = bf_mdecl _ _ _ bf.
    { apply (huniq (bf_kn _ _ _ bf)); [|exact (lookup_global_Some_if_In _ _ _ (bf_lookup _ _ _ bf))].
      rw -(bf_kn_eq _ _ _ bf _ _ hsh). exact (proj1 hd). }
    subst mdecl. split; [exact hcons|]. intros idecl' hi. rw (proj2 hd) in hi. injection hi as <-. exact hel. }
  constructor. intros v γ hv hγ.
  have hrec' := fun P hs => hrec _ _ _ v P (lookup_global_Some_if_In _ _ _ (bf_lookup _ _ _ bf))
    (block_facts_finite (gsh:=gsh) Σ g Γ mfix obs bf hp) hv (bh_u0len _ _ _ _ _ _ _ bh) hs.
  have hobm := fix_prems_obligations (gsh:=gsh) Σ g Γ mfix obs hp ho v γ hv hγ.
  destruct hmot as [hprop|hrelm].
  - exact (fix_ok_prop Σ g hg hctor hclosed mfix (bf_shapes _ _ _ bf) (bf_kn _ _ _ bf) (bf_mdecl _ _ _ bf) obs
             (bf_map _ _ _ bf) (bf_lookup _ _ _ bf) (bf_kn_eq _ _ _ bf) (bf_defs _ _ _ bf) Δf hfixed
             (bh_Pf _ _ _ _ _ _ _ bh) (bh_u0 _ _ _ _ _ _ _ bh) (bh_pars _ _ _ _ _ _ _ bh) (bh_u0len _ _ _ _ _ _ _ bh)
             (bh_recarg _ _ _ _ _ _ _ bh) hprop v γ hobm
             hrec' (bh_idx _ _ _ _ _ _ _ bh Δf hfixed v γ hv hγ)
             (fix_prems_bodies Σ g Γ mfix hp v γ hv hγ)).
  - exact (fix_ok_type Σ g hg hctor hclosed hbranch hind_sub' mfix (bf_shapes _ _ _ bf) (bf_kn _ _ _ bf)
             (bf_mdecl _ _ _ bf) obs (bf_map _ _ _ bf) (bf_lookup _ _ _ bf) (bf_kn_eq _ _ _ bf) (bf_defs _ _ _ bf)
             hrelm hpfit hsingle_ctors hsingle_args hcasety v γ hobm hv Γ hγ
             (fix_prems_obligations_abs Σ g Γ mfix obs hp ho) Δf hfixed
             (bh_Pf _ _ _ _ _ _ _ bh) (bh_u0 _ _ _ _ _ _ _ bh) (bh_pars _ _ _ _ _ _ _ bh) (bh_u0len _ _ _ _ _ _ _ bh)
             (bh_recarg _ _ _ _ _ _ _ bh) hrec' (fix_prems_headok Σ g Γ mfix hp v γ hv hγ)
             (fix_prems_obligations_headok Σ g Γ mfix obs hp ho v γ hv hγ)
             (bh_idx _ _ _ _ _ _ _ bh Δf hfixed v γ hv hγ)
             (fix_prems_bodies Σ g Γ mfix hp v γ hv hγ)).
Qed.


(** ** The block hypotheses, from the kernel's checks

    The syntactic conditions on a recursor-shaped block the block
    hypotheses and the motive follow from, with what the model of the
    environment provides.  Mirroring the checks of [def_shape] and
    [fix_obligations]:
    - R1: the products of each definition's type up to its arguments after
      the recursive one are into propositions when its [B'] is, into types
      otherwise, and the [B'] of all definitions have one propositionality;
    - R2: the uniform parameters [Pf] (under the fixed arguments) and the
      instance of the type of the recursive argument are the same for all
      definitions;
    - K7: the binders [Δ_idx] of a definition are the non-uniform
      parameters and the indices of the inductive type, instantiated at
      [Pf] and that instance;
    - K8: the recursive arguments of the block's constructors are at its
      uniform parameters.
    The kernel checks all four ([PCUICFixShapeInst]); K7 and K8 are read
    from it as the premise [fix_block_checks]. *)

(** The [q]-th declaration of a context instantiated at parameters, the lets
    of the parameters expanded. *)
Lemma inst_case_context_nth pp pu params Γ q dd :
  nth_error Γ q = Some dd ->
  ∑ decl, (nth_error (inst_case_context pp pu (expand_lets_ctx params Γ)) q = Some decl) ×
    (decl.(decl_type) = inst_ty pp pu params (#|Γ| - S q) dd.(decl_type)).
Proof.
  intros hd.
  unfold inst_case_context, expand_lets_ctx, expand_lets_k_ctx.
  set (Γ1 := lift_context (context_assumptions params) (0 + #|params|) Γ).
  set (Γ2 := subst_context (extended_subst params 0) 0 Γ1).
  have h1 : nth_error Γ1 q = Some (map_decl (lift (context_assumptions params) (#|Γ| - S q + (0 + #|params|))) dd).
  { unfold Γ1, lift_context. rw nth_error_fold_context_k_eq hd. reflexivity. }
  have h2 : nth_error Γ2 q = Some (map_decl (subst (extended_subst params 0) (#|Γ| - S q + 0))
                (map_decl (lift (context_assumptions params) (#|Γ| - S q + (0 + #|params|))) dd)).
  { unfold Γ2, subst_context. rw nth_error_fold_context_k_eq h1. unfold Γ1. rw lift_context_length. reflexivity. }
  have h3 : nth_error (subst_instance pu Γ2) q =
            Some (subst_instance pu (map_decl (subst (extended_subst params 0) (#|Γ| - S q + 0))
                (map_decl (lift (context_assumptions params) (#|Γ| - S q + (0 + #|params|))) dd))).
  { rw /subst_instance /subst_instance_context /map_context_su nth_error_map h2. reflexivity. }
  have h4 := nth_error_fold_context_k_eq (@subst_instance context subst_instance_context pu Γ2) q
               (fun k' => subst (List.rev pp) (k' + 0)).
  rw h3 in h4. cbn in h4. rw subst_instance_length in h4.
  unfold Γ2, Γ1 in h4. rw /subst_context fold_context_k_length lift_context_length in h4.
  fold (subst_context (List.rev pp) 0 (subst_instance pu Γ2)) in h4.
  eexists. split; [exact h4|]. reflexivity.
Qed.

Lemma idx_check_nth Pf u params indices Δ :
  FixShape.idx_check Pf u params indices Δ ->
  #|Δ| = #|indices| /\
  forall j a b, nth_error (List.rev Δ) j = Some a -> nth_error (List.rev indices) j = Some b ->
    b.(decl_body) = None /\ a.(decl_type) = inst_ty Pf u params j b.(decl_type).
Proof.
  intros [hass hmap].
  have hl := f_equal (@length term) hmap.
  rw !length_map inst_case_context_length expand_lets_ctx_length in hl.
  split; [exact hl|]. intros j a b ha hb.
  have hjl : j < #|indices| by (apply nth_error_Some_length in hb; rw List.length_rev in hb; exact hb).
  set (q := #|indices| - S j).
  have hq : q < #|indices| by (unfold q; lia).
  have ej : #|indices| - S q = j by (unfold q; lia).
  have hb' : nth_error indices q = Some b.
  { rw (nth_error_rev indices q hq) ej. exact hb. }
  have ha' : nth_error Δ q = Some a.
  { rw (nth_error_rev Δ q ltac:(lia)) hl ej. exact ha. }
  split; [exact (proj1 (Forall_forall _ _) hass b (nth_error_In _ _ hb'))|].
  destruct (inst_case_context_nth Pf u params indices q b hb') as [decl [hn ht]].
  have e := f_equal (fun l => nth_error l q) hmap. cbn beta in e.
  rw !nth_error_map ha' hn in e. cbn in e. injection e as e.
  rw e ht ej. reflexivity.
Qed.

(** Values of a telescope whose declarations are those of [T] instantiated
    satisfy it when they satisfy [T], at values related by [inst_rel]. *)
Lemma inst_tsat g (hg : genv_ok g) P v pp pu params cs N
  (hcs : context_subst params@[pu] pp cs) (hcp : tclosed P 0 (List.rev params)) :
  forall T Δ d Ea Eb bs, #|Δ| = #|T| ->
    (forall j a b, nth_error Δ j = Some a -> nth_error T j = Some b ->
       a.(decl_body) = None /\ b.(decl_body) = None /\ a.(decl_type) = inst_ty pp pu params (d + j) b.(decl_type)) ->
    tclosed P (d + #|params|) T -> inst_rel g v pp pu params N d Ea Eb ->
    tsat g (subst_instance_valuation pu v) T Eb bs -> tsat g v Δ Ea bs.
Proof.
  intros T. induction T as [|b T IH]; intros Δ d Ea Eb bs hl hn hc hr hs.
  - destruct Δ; [exact ttS|discriminate].
  - destruct Δ as [|a Δ]; [discriminate|]. cbn in hl.
    destruct (hn 0 a b eq_refl eq_refl) as [ha [hb ht]]. rw Nat.add_0_r in ht.
    cbn in hc. apply andb_prop in hc as [hc hcT]. apply andb_prop in hc as [hcb _].
    cbn in hs |- *. rw hb in hs. rw ha. destruct hs as [h1 h2]. split.
    + rw ht. exact (transpS (fun X => _ ∈ X) (sym (inst_ty_sem g hg P v pp pu params cs N hcs hcp d _ Ea Eb hcb hr)) h1).
    + apply (IH Δ (S d) _ (scons (hd ∅ bs) Eb)); [lia| |exact hcT|exact (inst_rel_up _ _ _ _ _ _ _ _ _ _ hr)|exact h2].
      intros j a' b' ha' hb'. replace (S d + j) with (d + S j) by lia. exact (hn (S j) a' b' ha' hb').
Qed.

(** K7 ([FixShape.idx_check]) and K8 of a block, at its uniform
    parameters. *)
Record fix_block_checks (shapes : list FixShape.fix_def_shape) (kn : kername) (mdecl : mutual_inductive_body) : Prop := {
  (* K7 *)
  fc_idx : forall k sh idecl, nth_error shapes k = Some sh ->
    nth_error mdecl.(ind_bodies) sh.(FixShape.fs_ind).(inductive_ind) = Some idecl ->
    FixShape.idx_check sh.(FixShape.fs_fpars) sh.(FixShape.fs_u) (FixShape.uniform_params mdecl sh.(FixShape.fs_nup))
      (FixShape.nu_tele mdecl idecl sh.(FixShape.fs_nup)) (firstn sh.(FixShape.fs_nidx) (tl sh.(FixShape.fs_tele)));
  (* K8 *)
  fc_recpars : forall j idecl c cdecl q dd Δd ind' u' args' s',
    nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) c = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn ->
    map PCUICInductiveRenaming.strip_lifts (firstn (FixShape.uniform_prefix kn mdecl) args') =
      firstn (FixShape.uniform_prefix kn mdecl)
        (to_extended_list_k mdecl.(ind_params) (#|Δd| + (#|cdecl.(cstr_args)| - S q))) }.

Lemma tclosed_app P k T1 T2 :
  tclosed P k (T1 ++ T2) = tclosed P k T1 && tclosed P (#|T1| + k) T2.
Proof.
  induction T1 as [|d T1 IH] in k |- *; cbn; [reflexivity|].
  rw IH Nat.add_succ_r. now rw !andb_assoc.
Qed.

(** The parameters of an inductive block are its non-uniform parameters,
    assumptions, under its [P] uniform ones. *)
Lemma uniform_params_split mdecl P :
  P <= mdecl.(ind_npars) -> mdecl.(ind_npars) = context_assumptions mdecl.(ind_params) ->
  Forall (fun d => d.(decl_body) = None) (FixShape.nonuniform_params mdecl P) ->
  (mdecl.(ind_params) = FixShape.nonuniform_params mdecl P ++ FixShape.uniform_params mdecl P) /\
  #|FixShape.nonuniform_params mdecl P| = mdecl.(ind_npars) - P /\
  context_assumptions (FixShape.uniform_params mdecl P) = P.
Proof.
  intros hP hnp hnu.
  have hs : mdecl.(ind_params) = FixShape.nonuniform_params mdecl P ++ FixShape.uniform_params mdecl P.
  { unfold FixShape.nonuniform_params, FixShape.uniform_params. now rw firstn_skipn. }
  have hl : #|FixShape.nonuniform_params mdecl P| = mdecl.(ind_npars) - P.
  { unfold FixShape.nonuniform_params. rw length_firstn. have := context_assumptions_le mdecl.(ind_params). lia. }
  split; [exact hs|split; [exact hl|]].
  have h := f_equal context_assumptions hs. rw context_assumptions_app (context_assumptions_ass _ hnu) hl -hnp in h.
  lia.
Qed.

(** The non-uniform parameters and the indices of a value of an inductive
    type are in their telescope, at its uniform parameters, when its
    parameters and its indices are in theirs. *)
Lemma nu_tele_tsat g v mdecl idecl P args :
  P <= mdecl.(ind_npars) -> mdecl.(ind_npars) = context_assumptions mdecl.(ind_params) ->
  mdecl.(ind_npars) <= #|args| ->
  Forall (fun d => d.(decl_body) = None) (FixShape.nonuniform_params mdecl P) ->
  tsat g v (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
  tsat g v (List.rev idecl.(ind_indices)) (penv g v mdecl (firstn mdecl.(ind_npars) args))
    (skipn mdecl.(ind_npars) args) ->
  tsat g v (List.rev (FixShape.nu_tele mdecl idecl P))
    (tenv g v (List.rev (FixShape.uniform_params mdecl P)) junk (firstn P args)) (skipn P args).
Proof.
  intros hP hnp hl hnu hpf hix.
  destruct (uniform_params_split mdecl P hP hnp hnu) as [hs [hnul hcaU]].
  set (U := FixShape.uniform_params mdecl P) in *. set (NU := FixShape.nonuniform_params mdecl P) in *.
  set (np := mdecl.(ind_npars)) in *. set (pv := firstn np args) in *.
  have hcaU' : context_assumptions (List.rev U) = P by rw context_assumptions_rev.
  have hcaN : context_assumptions (List.rev NU) = np - P by rw context_assumptions_rev (context_assumptions_ass _ hnu).
  have hpt : ptel mdecl = List.rev U ++ List.rev NU by (unfold ptel; rw hs List.rev_app_distr).
  rw hpt in hpf. apply (fstS (tsat_app _ _ _ _ _ _)) in hpf. destruct hpf as [_ hpf]. rw hcaU' in hpf.
  (* the values *)
  have hfP : firstn P pv = firstn P args by (unfold pv; rw firstn_firstn (Nat.min_l _ _ hP)).
  have hsP : skipn P args = skipn P pv ++ skipn np args.
  { unfold pv. rw skipn_firstn_comm. rw -{1}(firstn_skipn (np - P) (skipn P args)) skipn_skipn.
    now replace (np - P + P) with np by lia. }
  have hsPl : #|skipn P pv| = np - P by (unfold pv; rw length_skipn length_firstn; lia).
  (* the environments *)
  assert (hEu : forall i, tenv g v (List.rev U) junk (firstn P args) i ≡ tenv g v (List.rev U) junk pv i).
  { intros i. rw -{1}(firstn_skipn P pv) hfP. apply sym, tenv_args_app.
    rw hcaU' length_firstn. lia. }
  assert (hEn : forall i, tenv g v (List.rev NU) (tenv g v (List.rev U) junk (firstn P args)) (skipn P args) i ≡
                          penv g v mdecl pv i).
  { intros i. rw hsP. refine (trans (tenv_args_app _ _ _ _ _ _ _ i) _); [rw hcaN hsPl; lia|].
    refine (trans (tenv_ext _ _ _ _ _ _ hEu i) _).
    unfold penv. rw hpt. refine (sym (trans (tenv_app _ _ _ _ _ _ i) _)). rw hcaU'. reflexivity. }
  unfold FixShape.nu_tele, app_context. fold NU. rw List.rev_app_distr.
  apply (sndS (tsat_app _ _ _ _ _ _)). split.
  - rw hsP. refine (sndS (tsat_args_app_iff g v (List.rev NU) _ (skipn P pv) (skipn np args) _) _).
    { rw hcaN hsPl. lia. }
    exact (tsat_ext _ _ _ _ _ _ (fun i => sym (hEu i)) hpf).
  - rw hcaN skipn_skipn. replace (P + (np - P)) with np by lia.
    exact (tsat_ext _ _ _ _ _ _ (fun i => sym (hEn i)) hix).
Qed.

Section Checks.
  Context {cf : checker_flags} {gc : GuardChecker} {gsh : GuardShape} (Σ : global_env_ext) (g : genv) (hg : genv_ok g).
  Context (hclosed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl).
  Context (huniq : forall kn m m', declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m').
  (** The recursive arguments of a declared block are at its own instance. *)
  Context (hrecinst : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl).
  (** The indices of a value of a declared inductive type are in its
      telescope of indices, which is well-scoped. *)
  Context (hidxsem : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> consistent_instance_ext Σ mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints Σ) -> x ∈ g.(g_ind) ind u v args ->
    tsat g (subst_instance_valuation u v) (List.rev idecl.(ind_indices))
      (penv g (subst_instance_valuation u v) mdecl (firstn mdecl.(ind_npars) args)) (skipn mdecl.(ind_npars) args)).
  (** Its parameters are in their telescope. *)
  Context (hparsem : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> satisfies v (global_ext_constraints Σ) -> x ∈ g.(g_ind) ind u v args -> pars_fit g mdecl (subst_instance_valuation u v) args).
  Context (hidxcl : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices))).

  Lemma bf_shape_facts mfix obs (bf : block_facts Σ mfix obs) k sh :
    nth_error (bf_shapes _ _ _ bf) k = Some sh -> ∑ d, (nth_error mfix k = Some d) × shape_facts Σ d sh.
  Proof.
    intros hsh. destruct (nth_error mfix k) as [d|] eqn:hk.
    2:{ apply nth_error_None in hk. have := nth_error_Some_length hsh.
        have hl := map_option_out_length _ _ (bf_map _ _ _ bf). rw length_map in hl. lia. }
    destruct (map_option_out_nth _ _ _ _ _ (bf_map _ _ _ bf) hk) as [sh' [h1 h2]].
    rw hsh in h2. injection h2 as <-. exact (d; (eq_refl, def_shape_facts _ _ _ h1)).
  Qed.

  (** The matches of the definitions, at the block's inductive. *)
  Lemma block_case_facts Γ mfix obs (bf : block_facts Σ mfix obs) :
    fix_prems Σ g Γ mfix ->
    forall k sh, nth_error (bf_shapes _ _ _ bf) k = Some sh ->
    consistent_instance_ext Σ (bf_mdecl _ _ _ bf).(ind_universes) sh.(FixShape.fs_p).(puinst) ×
    (forall idecl, nth_error (bf_mdecl _ _ _ bf).(ind_bodies) sh.(FixShape.fs_ind).(inductive_ind) = Some idecl ->
       is_allowed_ind_elimination idecl.(ind_kelim) sh.(FixShape.fs_p).(psort)).
  Proof.
    intros hp k sh hsh. destruct (bf_shape_facts mfix obs bf k sh hsh) as [d [hk sf]].
    destruct (fix_prems_case Σ g Γ mfix k d sh hp hk sf) as [mdecl [idecl [hd [hcons hel]]]].
    have hmd : mdecl = bf_mdecl _ _ _ bf.
    { apply (huniq (bf_kn _ _ _ bf)); [|exact (lookup_global_Some_if_In _ _ _ (bf_lookup _ _ _ bf))].
      rw -(bf_kn_eq _ _ _ bf _ _ hsh). exact (proj1 hd). }
    subst mdecl. split; [exact hcons|]. intros idecl' hi. rw (proj2 hd) in hi. injection hi as <-. exact hel.
  Qed.

  (** The block hypotheses and the motive of a recursor-shaped block that
      passes the checks.  R1 and R2 are the kernel's checks
      ([fix_obligations_sorted_prods], [fix_obligations_propositional],
      [def_shape_checks], [fix_obligations_shapes]). *)
  Theorem block_hyps_of Γ mfix obs (bf : block_facts Σ mfix obs) :
    fix_prems Σ g Γ mfix ->
    fix_block_checks (bf_shapes _ _ _ bf) (bf_kn _ _ _ bf) (bf_mdecl _ _ _ bf) ->
    block_hyps Σ g Γ mfix (bf_shapes _ _ _ bf) (bf_kn _ _ _ bf) (bf_mdecl _ _ _ bf) ×
    block_motive mfix (bf_shapes _ _ _ bf).
  Proof.
    intros hp fc.
    destruct (fix_prems_obligations_real Σ g Γ mfix hp) as [obs' ho].
    have hs := bf_map _ _ _ bf.
    set (shapes := bf_shapes _ _ _ bf) in *. set (kn := bf_kn _ _ _ bf) in *. set (mdecl := bf_mdecl _ _ _ bf) in *.
    have hdm : declared_minductive Σ kn mdecl := lookup_global_Some_if_In _ _ _ (bf_lookup _ _ _ bf).
    (* a shape: the block is not empty *)
    assert (hne : ∑ sh0, nth_error shapes 0 = Some sh0).
    { have ho' := ho. unfold FixShape.fix_obligations, FixShape.fix_obligations_lk in ho'. rw hs in ho'.
      destruct shapes as [|sh0 shs]; [cbn in ho'; discriminate|exact (sh0; eq_refl)]. }
    destruct hne as [sh0 hsh0].
    (* R2: the parameters and the instance of the first definition *)
    set (Pf := sh0.(FixShape.fs_fpars)). set (u := sh0.(FixShape.fs_u)).
    have hfu : forall k sh, nth_error shapes k = Some sh -> sh.(FixShape.fs_fpars) = Pf /\ sh.(FixShape.fs_u) = u.
    { intros k sh hsh. destruct (PCUICFixShapeInst.fix_obligations_shapes _ _ _ _ ho hs k 0 sh sh0 hsh hsh0)
        as (_ & hu & hf). split; [exact hf|exact hu]. }
    have hpars : forall k sh, nth_error shapes k = Some sh ->
      firstn sh.(FixShape.fs_nup) sh.(FixShape.fs_pars) =
        map (lift0 (S #|sh.(FixShape.fs_rest)| + sh.(FixShape.fs_nidx))) Pf /\
      sh.(FixShape.fs_u) = u.
    { intros k sh hsh. destruct (bf_shape_facts mfix obs bf k sh hsh) as [d [hk _]].
      destruct (hfu k sh hsh) as [hf hu]. split; [|exact hu]. rw -hf.
      exact (proj2 (PCUICFixShapeInst.def_shape_checks _ _ _ (PCUICFixShapeInst.def_shape_nth _ _ _ _ _ _ hs hk hsh))). }
    (* the facts of a shape *)
    assert (hfacts : forall k sh, nth_error shapes k = Some sh ->
      ∑ idecl, (declared_inductive Σ sh.(FixShape.fs_ind) mdecl idecl) ×
        (nth_error mdecl.(ind_bodies) sh.(FixShape.fs_ind).(inductive_ind) = Some idecl) ×
        ind_informative idecl × consistent_instance_ext Σ mdecl.(ind_universes) u).
    { intros k sh hsh.
      destruct (bf_defs _ _ _ bf k sh hsh) as [obk [hdo _]].
      destruct (def_obligations_facts _ _ _ _ _ _ hdo) as [idecl inds hnth hkel _ _ _ hpu _ _ _].
      have hd : declared_inductive Σ sh.(FixShape.fs_ind) mdecl idecl.
      { split; [|exact hnth]. rw (bf_kn_eq _ _ _ bf _ _ hsh). exact hdm. }
      destruct (block_case_facts Γ mfix obs bf hp k sh hsh) as [hcons _].
      rw hpu (proj2 (hpars _ _ hsh)) in hcons.
      exact (idecl; (hd, (hnth, (or_intror hkel, hcons)))). }
    split.
    - unshelve econstructor.
      + exact Pf.
      + exact u.
      + exact hpars.
      + destruct (hfacts 0 sh0 hsh0) as [_ [_ [_ [_ hcons]]]].
        exact (consistent_instance_length hcons).
      + intros j idecl c cdecl q dd Δd ind' u' args' s' hj hc hq hb hdec hm. split.
        * exact (hrecinst {| inductive_mind := kn; inductive_ind := j |} mdecl idecl c cdecl q dd Δd ind' u' args' s'
                   (conj hdm hj) hc hq hb hdec hm).
        * exact (fc_recpars _ _ _ fc j idecl c cdecl q dd Δd ind' u' args' s' hj hc hq hb hdec hm).
      + intros Δf hfixed v γ hv hγ δs hδl hδs k sh ivs x hsh hx hivl.
        destruct (hfacts k sh hsh) as [idecl [hd [hnth [hinf hcons]]]].
        destruct (bf_shape_facts mfix obs bf k sh hsh) as [d [hk sf]].
        have hmd : sf_mdecl _ _ _ sf = mdecl.
        { have h := sf_lookup _ _ _ sf. have hl : lookup_env Σ kn = Some (InductiveDecl mdecl) := bf_lookup _ _ _ bf.
          rw (bf_kn_eq _ _ _ bf _ _ hsh) hl in h. now injection h as ->. }
        have hcl := hclosed _ _ _ hd.
        set (F := ctx_env #|Δf| (List.rev δs) γ) in *.
        have hP := sf_nup_le _ _ _ sf. rw hmd in hP.
        set (P := sh.(FixShape.fs_nup)) in *.
        have hPfl : #|Pf| = P.
        { have e := f_equal (@length term) (proj1 (hpars _ _ hsh)).
          rw length_firstn (sf_pars _ _ _ sf) !length_map length_firstn in e. have := sf_npars _ _ _ sf.
          rw hmd in e |- *. lia. }
        have hic := fc_idx _ _ _ fc k sh idecl hsh hnth. rw (proj1 (hfu k sh hsh)) (proj2 (hfu k sh hsh)) in hic.
        (* the non-uniform parameters and the indices of [x] *)
        have hnu : Forall (fun d => d.(decl_body) = None) (FixShape.nonuniform_params mdecl P).
        { have h := proj1 hic. unfold FixShape.nu_tele, app_context in h. apply List.Forall_app in h as [_ h]. exact h. }
        destruct (uniform_params_split mdecl P hP (ic_npars _ _ _ hcl) hnu) as [hps [hnul hcaU]].
        have hal : mdecl.(ind_npars) <= #|map (interp g v F) Pf ++ ivs|.
        { rw length_app length_map hPfl hivl (sf_nidx _ _ _ sf). have := sf_npars _ _ _ sf. rw hmd. lia. }
        have hs' := nu_tele_tsat g _ mdecl idecl P _ hP (ic_npars _ _ _ hcl) hal hnu
                      (sndS (hparsem _ _ _ _ v _ x hd hinf hv hx)) (hidxsem _ _ _ _ v _ x hd hinf hcons hv hx).
        rw (firstn_app_left _ (map (interp g v F) Pf) ivs) in hs'; [rw length_map; exact (eq_sym hPfl)|].
        rw (skipn_all_app_eq _ (map (interp g v F) Pf) ivs) in hs'; [rw length_map; exact (eq_sym hPfl)|].
        destruct (idx_check_nth _ _ _ _ _ hic) as [hil hidx].
        have hΔa : Forall (fun d => d.(decl_body) = None) (firstn sh.(FixShape.fs_nidx) (tl sh.(FixShape.fs_tele))).
        { rw (sf_tele _ _ _ sf). cbn [tl]. have h := strip_prods_ass _ _ _ _ (sf_strip _ _ _ sf).
          rw -(firstn_skipn sh.(FixShape.fs_nidx) (sf_Δ _ _ _ sf)) in h. apply List.Forall_app in h as [h _]. exact h. }
        have hcsl : context_assumptions (subst_instance u (FixShape.uniform_params mdecl P)) = #|Pf|.
        { rw context_assumptions_subst_instance hPfl. exact hcaU. }
        (* the closedness of the telescopes *)
        have hcp := ic_params _ _ _ hcl. rw hps List.rev_app_distr tclosed_app in hcp.
        apply andb_prop in hcp as [hcpU hcpN].
        apply (inst_tsat g hg (declared_name Σ) v Pf u (FixShape.uniform_params mdecl P) _ F (mk_ctx_subst_spec hcsl)
                 hcpU (List.rev (FixShape.nu_tele mdecl idecl P)) _ 0 F
                 (tenv g (subst_instance_valuation u v) (List.rev (FixShape.uniform_params mdecl P)) junk
                    (map (interp g v F) Pf))).
        * rw !List.length_rev. exact hil.
        * intros j a b ha hb. destruct (hidx j a b ha hb) as [hb0 ht].
          split; [|split; [exact hb0|exact ht]].
          exact (proj1 (Forall_forall _ _) (Forall_rev hΔa) a (nth_error_In _ _ ha)).
        * unfold FixShape.nu_tele, app_context. rw List.rev_app_distr tclosed_app.
          rw List.length_rev Nat.add_0_r in hcpN. rw Nat.add_0_l hcpN /=.
          have hic' := hidxcl _ _ _ hd. rw hps length_app in hic'.
          rw List.length_rev. exact hic'.
        * split; [|split].
          -- intros i hi. destruct (Nat.nlt_0_r _ hi).
          -- intros i. reflexivity.
          -- intros i _. reflexivity.
        * exact hs'.
    - (* R1 *)
      have hsorted := PCUICFixShapeInst.fix_obligations_sorted_prods _ _ _ _ ho hs.
      destruct (PCUICFixShapeInst.fix_obligations_propositional _ _ _ _ ho hs) as [b hb].
      destruct b eqn:hpr.
      + left. intros k d sh hk hsh. have h := hsorted k d sh hk hsh.
        rw (hb k sh hsh) in h. exact h.
      + right. intros k d sh hk hsh. have h := hsorted k d sh hk hsh.
        rw (hb k sh hsh) in h. exact h.
  Qed.
End Checks.

End ModelFixType.
