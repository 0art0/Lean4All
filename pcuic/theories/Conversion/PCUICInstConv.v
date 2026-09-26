(* Distributed under the terms of the MIT license. *)
(** Syntactic instantiation lemmas for contexts, telescopes, and expanded
   lets. Typing and typed conversion are transported in [PCUICInstTyp].
   Longer notes: [proof-commentary.md#pcuicinstconv]. *)
From Stdlib Require Import Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICTactics PCUICAstUtils PCUICCases PCUICInduction
  PCUICLiftSubst PCUICUnivSubst
  PCUICTyping
  PCUICEquality PCUICGlobalEnv PCUICClosed PCUICClosedConv PCUICClosedTyp PCUICWeakeningEnvConv PCUICWeakeningEnvTyp
  PCUICSigmaCalculus PCUICRenameDef PCUICInstDef
  PCUICGuardCondition PCUICOnFreeVars PCUICOnFreeVarsConv PCUICRenameConv.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
Set Equations With UIP.
Set Keyed Unification.
Set Default Goal Selector "!".
Implicit Types cf : checker_flags.

(** * Instantiation and the σ-calculus: syntactic commutation lemmas *)

Open Scope sigma_scope.

(** ** Still borrowed: from upstream Conversion/PCUICUnivSubstitutionConv.v

    [subst_instance_to_extended_list] belongs in PCUICUnivSubstitutionConv,
    which has not been ported to this branch yet.  It is reproduced here so
    that this file is self-contained; move it to its proper home once that
    module lands. *)

Lemma subst_instance_to_extended_list u l
  : List.map (subst_instance u) (to_extended_list l)
    = to_extended_list (subst_instance u l).
Proof.
  - unfold to_extended_list, to_extended_list_k.
    change [] with (List.map (subst_instance u) (@nil term)) at 2.
    unf_term. generalize (@nil term), 0. induction l as [|[aa [ab|] ac] bb].
    + reflexivity.
    + intros l n; cbn. now rw IHbb.
    + intros l n; cbn. now rw IHbb.
Qed.

(* A constructor's type is CLOSED and names its block, so nothing is
   substituted for the block's inductives: only the parameters' length. *)
Definition inst_constructor_body mdecl f c :=
  map_constructor_body #|mdecl.(ind_params)| (fun k => inst (up k f)) c.

Definition rigid_head t :=
  match t with
  | tVar _
  | tSort _
  | tConst _ _
  (* the two saturated nodes carry their arguments *)
  | tInd _ _ _
  | tConstruct _ _ _ _ => true
  | _ => false
  end.



Lemma inst_context_snoc s Γ d : inst_context s (Γ ,, d) = inst_context s Γ ,, map_decl (inst (⇑^#|Γ| s)) d.
Proof.
  unfold snoc. apply inst_context_snoc0.
Qed.
#[global]
Hint Rewrite inst_context_snoc : sigma.

Lemma inst_context_alt s Γ :
  inst_context s Γ =
  mapi (fun k' d => map_decl (inst (⇑^(Nat.pred #|Γ| - k') s)) d) Γ.
Proof.
  unfold inst_context. apply: fold_context_k_alt.
Qed.

Lemma inst_context_length s Γ : #|inst_context s Γ| = #|Γ|.
Proof. apply fold_context_k_length. Qed.
#[global]
Hint Rewrite inst_context_length : sigma wf.

(** Substitution in contexts is just a particular kind of instantiation. *)

Lemma subst_context_inst_context s k Γ :
  subst_context s k Γ = inst_context (⇑^k (s ⋅n ids)) Γ.
Proof.
  rw /subst_context.
  now setoid_rewrite subst_inst'; setoid_rewrite Upn_Upn.
Qed.

Lemma subst_context0_inst_context s Γ :
  subst_context s 0 Γ = inst_context (s ⋅n ids) Γ.
Proof.
  now rw subst_context_inst_context Upn_0.
Qed.

(* [inst_mkApps] is DROPPED here: a spine is a list of ANNOTATIONS, and
   PCUICSigmaCalculus.v already states and registers the lemma in that shape. *)

Lemma lift0_inst n t : lift0 n t = t.[↑^n].
Proof. by rw lift_rename rename_inst lift_renaming_0 -ren_shiftk. Qed.
#[global]
Hint Rewrite lift0_inst : sigma.

Lemma rename_decl_inst_decl : forall f d, rename_decl f d = inst_decl (ren f) d.
Proof.
  intros f d.
  unfold rename_decl, inst_decl.
  destruct d. unfold map_decl.
  autorewrite with sigma.
  f_equal.
Qed.

#[global]
Hint Rewrite rename_decl_inst_decl : sigma.

(* Upstream proves this by induction using the [rename_context_snoc] sigma
   hint, which lives in PCUICRenameConv; here we go through [fold_context_k_ext]
   instead.  The statement is unchanged. *)
Lemma rename_context_inst_context :
  forall f Γ,
    rename_context f Γ = inst_context (ren f) Γ.
Proof.
  intros f Γ.
  unfold rename_context, inst_context.
  apply fold_context_k_ext => i t.
  rw rename_inst. apply inst_ext.
  now rw -ren_shiftn up_Upn.
Qed.
#[global]
Hint Rewrite rename_context_inst_context : sigma.

Lemma inst_subst0 a b τ : (subst0 a b).[τ] = (subst0 (map (inst τ) a) b.[⇑^#|a| τ]).
Proof.
  simpl. rw !subst_inst !Upn_0. sigma.
  apply inst_ext.
  rw Upn_comp //; now len.
Qed.
#[global]
Hint Rewrite inst_subst0 : sigma.

Lemma subst10_inst a b τ : (b {0 := a}).[τ] = (b.[⇑ τ] {0 := a.[τ]}).
Proof.
  unfold subst10. sigma. simpl. rw subst_consn_tip /= //.
Qed.
#[global]
Hint Rewrite subst10_inst : sigma.


Lemma inst_closed0 σ t : closedn 0 t -> t.[σ] = t.
Proof. intros. rw -{2}[t](inst_closed σ 0) //. now sigma. Qed.

Lemma mapi_context_eqP_onctx_k_spec {P : nat -> term -> Type} {k}
  {ctx : context} {f g : nat -> term -> term} :
  onctx_k P k ctx ->
  (forall i x, P (i + k) x -> f i x = g i x) ->
  mapi_context f ctx = mapi_context g ctx.
Proof.
  move=> Ha Hfg.
  rw !mapi_context_fold.
  rw !fold_context_k_alt.
  eapply Alli_mapi_spec; tea.
  move=> /= n x ond.
  eapply map_decl_eq_spec; tea.
  intros t Ht.
  now eapply Hfg.
Qed.

Lemma inst_ext_closed s s' k t :
  (forall x, x < k -> s x = s' x) ->
  closedn k t ->
  inst s t = inst s' t.
Proof.
  clear.
  intros Hs clt. revert k t clt s s' Hs.
  apply: term_closedn_list_ind; simpl in |- *; intros; try easy ;
    try (try rw H; try rw H0 ; try rw H1 ; easy);
    try solve [f_equal; solve_all].
  (* One goal per annotated node, each with one field under its binder, so the
     same step serves for all four. *)
  1-4: f_equal; eauto using up_ext_closed.
  - destruct X as [ppars pret].
    f_equal; eauto.
    * unfold test_predicate in *. simpl in *. solve_all.
      eapply map_predicate_shift_eq_spec; solve_all.
      match goal with h : forall s s', _ -> _ = _ |- _ => now eapply h, up_ext_closed end.
    * red in X0.
      eapply All_map_eq. solve_all.
      eapply map_branch_shift_eq_spec; solve_all.
      match goal with h : forall s s', _ -> _ = _ |- _ => now eapply h, up_ext_closed end.
  - f_equal; eauto. red in X. solve_all.
    eapply b; eauto. len. now apply up_ext_closed.
  - f_equal; eauto. red in X. solve_all.
    eapply b; eauto. len; now apply up_ext_closed.
Qed.

Lemma subst_id s Γ t :
  closedn #|s| t ->
  assumption_context Γ ->
  s = List.rev (to_extended_list Γ) ->
  subst s 0 t = t.
Proof.
  intros cl ass eq.
  autorewrite with sigma.
  rw -{2}(subst_ids t).
  eapply inst_ext_closed; eauto.
  intros.
  unfold ids, subst_consn. simpl.
  destruct (snd (nth_error_Some' s x) H). rw e.
  subst s.
  rw /to_extended_list /to_extended_list_k in e.
  rw List.length_rev in cl, H. autorewrite with len in *.
  rw reln_alt_eq in e.
  rw app_nil_r List.rev_involutive in e.
  clear -ass e. revert e.
  rw -{2}(Nat.add_0_r x).
  generalize 0.
  induction Γ in x, ass, x0 |- * => n.
  - simpl in *. rw nth_error_nil => //.
  - depelim ass; simpl.
    destruct x; simpl in *; try congruence.
    move=> e; specialize (IHΓ ass); simpl in e.
    specialize (IHΓ _ _ _ e). subst x0. f_equal. lia.
Qed.

Lemma map_inst_idsn l l' n :
  #|l| = n ->
  map (inst (l ⋅n l')) (idsn n) = l.
Proof.
  induction n in l, l' |- *.
  - destruct l => //.
  - destruct l as [|l a] using rev_case => // /=.
    rw length_app /= Nat.add_1_r => [=].
    intros; subst n.
    simpl. rw map_app.
    f_equal; auto.
    + rw subst_consn_app.
      now apply IHn.
    + simpl.
      rw subst_consn_lt /= ?List.length_app /= //; try lia.
      now rw /subst_fn nth_error_app_ge /= // Nat.sub_diag /=.
Qed.

Lemma inst_decl_closed :
  forall σ k d,
    closed_decl k d ->
    inst_decl (⇑^k σ) d = d.
Proof.
  intros σ k d.
  move/(ondeclP reflectT_pred) => ond.
  eapply map_decl_id_spec; tea => /=.
  apply inst_closed.
Qed.

Lemma closed_tele_inst :
  forall σ ctx,
    closed_ctx ctx ->
    mapi (fun i decl => inst_decl (⇑^i σ) decl) (List.rev ctx) =
    List.rev ctx.
Proof.
  intros σ ctx.
  rw test_context_k_eq.
  rw /mapi. simpl. generalize 0.
  induction ctx using rev_ind; try easy.
  move => n.
  rw /closedn_ctx !rev_app_distr /id /=.
  move /andb_and => [closedx Hctx].
  rw inst_decl_closed //.
  f_equal. now rw IHctx.
Qed.

Lemma inst_closedn_ctx f n Γ :
  closedn_ctx n Γ ->
  inst_context (⇑^n f) Γ = Γ.
Proof.
  rw test_context_k_eq.
  apply alli_fold_context_k.
  intros. rw -Upn_Upn Nat.add_comm.
  now rw [map_decl _ _]inst_decl_closed.
Qed.

Lemma inst_destArity :
  forall ctx t σ args s,
    destArity ctx t = Some (args, s) ->
    destArity (inst_context σ ctx) t.[⇑^#|ctx| σ] =
    Some (inst_context σ args, s).
Proof.
  intros ctx t σ args s h.
  induction t in ctx, σ, args, s, h |- * using term_forall_list_ind.
  all: simpl in *. all: try discriminate.
  - inversion h. reflexivity.
  - erewrite <- IHt2 ; try eassumption.
    simpl. autorewrite with sigma. reflexivity.
  - erewrite <- IHt3. all: try eassumption.
    simpl. autorewrite with sigma. reflexivity.
Qed.

Lemma Up_subst_instance u σ :
  ⇑ (subst_instance u ∘ σ) ≐1 subst_instance u ∘ ⇑ σ.
Proof.
  intros i => /=.
  rw - !up_Up /up.
  nat_compare_specs => //.
  now rw rename_subst_instance.
Qed.

Lemma upn_subst_instance u n σ :
  up n (subst_instance u ∘ σ) ≐1 subst_instance u ∘ up n σ.
Proof.
  intros i => /=.
  rw /up.
  nat_compare_specs => //.
  now rw rename_subst_instance.
Qed.

Lemma Upn_subst_instance u n σ :
  ⇑^n (subst_instance u ∘ σ) ≐1 subst_instance u ∘ ⇑^n σ.
Proof.
  rw - !up_Upn. rw upn_subst_instance.
  intros i. now rw up_Upn.
Qed.

Lemma inst_subst_instance :
  forall u t σ,
    (subst_instance u t).[subst_instance u ∘ σ] =
    subst_instance u t.[σ].
Proof.
  intros u t σ.
  rw /subst_instance /=.
  (* Every node commutes field by field, so one step serves for all of them
     apart from the case, whose predicate and branches need their maps
     unfolded. *)
  induction t in σ |- * using term_forall_list_ind; simpl; auto;
    autorewrite with map;
    try solve [f_equal; eauto; solve_all; eauto;
               now rw ?Up_subst_instance ?upn_subst_instance].
  1:{ rw IHt. f_equal.
      * rw /inst_predicate /map_predicate /=. f_equal; solve_all;
          now rw upn_subst_instance.
      * red in X0; solve_all.
        rw /inst_branch /map_branch /=.
        f_equal; solve_all; now rw upn_subst_instance. }
  (* The two mfixpoints: a definition's sort moves under the instance and is
     untouched by instantiation. *)
  1-2: f_equal; solve_all;
         rw /map_def_su /map_def /=; f_equal; auto;
         now rw ?upn_subst_instance.
Qed.

(* A definition of a mutual block records the sort of its type, and so does the
   declaration [fix_context] makes of it. *)
Lemma map_vass_map_def_inst g l s :
  (mapi (fun i (d : def sort term) => vass (dname d) (dsort d) (lift0 i (dtype d)))
        (map (map_def (inst s) g) l)) =
  (mapi (fun i d => map_decl (inst (⇑^i s)) d)
        (mapi (fun i (d : def sort term) => vass (dname d) (dsort d) (lift0 i (dtype d))) l)).
Proof.
  rw mapi_mapi mapi_map. apply mapi_ext.
  intros. unfold map_decl, vass; simpl; f_equal.
  rw !lift0_inst.
  now sigma.
Qed.

Lemma inst_fix_context:
  forall (mfix : list (def sort term)) s,
    fix_context (map (map_def (inst s) (inst (⇑^#|mfix| s))) mfix) =
    inst_context s (fix_context mfix).
Proof.
  intros mfix s. unfold fix_context.
  rw map_vass_map_def_inst rev_mapi.
  fold (fix_context mfix).
  rw (inst_context_alt s (fix_context mfix)).
   now rw mapi_length fix_context_length.
Qed.

Lemma inst_fix_context_up :
  forall (mfix : list (def sort term)) s,
    fix_context (map (map_def (inst s) (inst (up #|mfix| s))) mfix) =
    inst_context s (fix_context mfix).
Proof.
  intros mfix s. unfold fix_context.
  rw map_vass_map_def_inst rev_mapi.
  fold (fix_context mfix).
  rw (inst_context_alt s (fix_context mfix)).
   now rw mapi_length fix_context_length.
Qed.

Lemma mapi_context_inst σ ctx :
  mapi_context (fun k : nat => inst (up k σ)) ctx =
  inst_context σ ctx.
Proof.
  now rw mapi_context_fold; setoid_rewrite up_Upn.
Qed.

Lemma inst_predicate_pcontext f (p : predicate term) :
  (pcontext p) = pcontext (inst_predicate f p).
Proof. rw /inst_predicate /= //. Qed.

Lemma inst_predicate_preturn f p :
  inst (⇑^#|p.(pcontext)| f) (preturn p) =
  preturn (inst_predicate f p).
Proof. rw -up_Upn. reflexivity. Qed.

(* [⇑^(S k)] and [⇑ (⇑^k)] agree pointwise; stated as an equation between two
   substitutions, since rewriting with the pointwise equality itself drags in
   setoid rewriting and is ruinously slow. *)
Lemma inst_Upn_S f k t : inst (⇑^(S k) f) t = inst (⇑ (⇑^k f)) t.
Proof. exact (inst_ext _ _ (Upn_S f k) t). Qed.

(* An annotated [tLambda] records its codomain, so [mkLambda_or_LetIn] threads
   the body's TYPE and that type's sort along with the body; a substitution
   leaves the sorts alone. *)
Lemma inst_mkLambda_or_LetIn f d T s t :
  inst f (mkLambda_or_LetIn d T s t) =
  mkLambda_or_LetIn (inst_decl f d) (inst (⇑ f) T) s (inst (⇑ f) t).
Proof.
  destruct d as [na [] ty ds]; rw /= /mkLambda_or_LetIn /=; f_equal; now rw up_Up.
Qed.

Lemma inst_type_of_lambda_or_LetIn f d T s :
  type_of_lambda_or_LetIn (inst_decl f d) (inst (⇑ f) T, s)
  = (inst f (type_of_lambda_or_LetIn d (T, s)).1,
     (type_of_lambda_or_LetIn d (T, s)).2).
Proof.
  destruct d as [na [b|] ty ds]; rw /type_of_lambda_or_LetIn /=.
  - f_equal. now rw subst10_inst.
  (* [f_equal] first: rewriting [up_Up] in the pair itself is ruinously slow. *)
  - f_equal. now rw up_Up.
Qed.

Lemma inst_it_mkLambda_or_LetIn f ctx T s t :
  inst f (it_mkLambda_or_LetIn ctx T s t) =
  it_mkLambda_or_LetIn (inst_context f ctx) (inst (⇑^#|ctx| f) T) s
    (inst (⇑^#|ctx| f) t).
Proof.
  move: T s t.
  induction ctx; simpl => T s t.
  - now rw !Upn_0.
  - change (a :: ctx) with ([a] ++ ctx).
    rw it_mkLambda_or_LetIn_app /= inst_context_snoc0 /snoc /=.
    rw IHctx.
    change (map_decl (inst (⇑^#|ctx| f)) a :: inst_context f ctx)
      with ([map_decl (inst (⇑^#|ctx| f)) a] ++ inst_context f ctx).
    rw it_mkLambda_or_LetIn_app /=.
    rw (inst_Upn_S f #|ctx| T) (inst_Upn_S f #|ctx| t).
    rw inst_type_of_lambda_or_LetIn /= inst_mkLambda_or_LetIn //.
Qed.

(* Not in upstream: the [mkProd_or_LetIn] mirror of the two lemmas above. *)
Lemma inst_mkProd_or_LetIn f d s t :
  inst f (mkProd_or_LetIn d s t) =
  mkProd_or_LetIn (inst_decl f d) s (inst (⇑ f) t).
Proof.
  destruct d as [na [] ty ds]; rw /= /mkProd_or_LetIn /=; f_equal; now rw up_Up.
Qed.

Lemma inst_it_mkProd_or_LetIn f ctx s t :
  inst f (it_mkProd_or_LetIn ctx s t) =
  it_mkProd_or_LetIn (inst_context f ctx) s (inst (⇑^#|ctx| f) t).
Proof.
  move: s t.
  induction ctx; simpl => s t.
  - now rw Upn_0.
  - change (a :: ctx) with ([a] ++ ctx).
    rw it_mkProd_or_LetIn_app /= inst_context_snoc0 /snoc /=.
    rw IHctx.
    change (map_decl (inst (⇑^#|ctx| f)) a :: inst_context f ctx)
      with ([map_decl (inst (⇑^#|ctx| f)) a] ++ inst_context f ctx).
    rw it_mkProd_or_LetIn_app /=.
    rw (inst_Upn_S f #|ctx| t) inst_mkProd_or_LetIn /sort_of_prod_or_LetIn /=.
    destruct (decl_body a) => //.
Qed.

Lemma inst_reln f ctx n acc :
  forallb (closedn (n + #|ctx|)) acc ->
  map (inst (⇑^(n + #|ctx|) f)) (reln acc n ctx) =
  reln acc n ctx.
Proof.
  induction ctx in n, acc |- *; simpl; auto.
  - intros clacc. solve_all.
    now rw inst_closed.
  - intros clacc.
    destruct a as [? [] ?].
    * rw Nat.add_succ_r.
      change (S (n + #|ctx|)) with (S n + #|ctx|).
      rw Nat.add_1_r IHctx // /= -Nat.add_succ_r //.
    * rw Nat.add_succ_r Nat.add_1_r. rw (IHctx (S n)) /= // -Nat.add_succ_r //.
      simpl. rw clacc andb_true_r.
      eapply Nat.ltb_lt. lia.
Qed.

Lemma inst_to_extended_list f ctx :
  map (inst (⇑^#|ctx| f)) (to_extended_list ctx) = to_extended_list ctx.
Proof.
  unfold to_extended_list, to_extended_list_k.
  now apply (inst_reln _ _ 0).
Qed.

Lemma inst_subst :
  forall f s n t,
    inst (⇑^n f) (subst s n t) =
    subst (map (inst f) s) n (inst (⇑^n (⇑^#|s| f)) t).
Proof.
  intros f s n t.
  autorewrite with sigma.
  eapply inst_ext. intro i. unfold Upn.
  unfold subst_consn, shiftk, subst_compose. simpl.
  destruct (Nat.ltb_spec i n).
  - rw idsn_lt //. simpl.
    rw idsn_lt //.
  - rw nth_error_idsn_None //. len.
    rw !inst_assoc. unfold subst_compose. simpl.
    destruct (Nat.ltb_spec (i - n) #|s|).
    * rw idsn_lt //. simpl.
      rw nth_error_idsn_None //; try lia.
      rw nth_error_map.
      replace (n + (i - n) - n) with (i - n) by lia.
      destruct nth_error eqn:hnth => /=.
      ** sigma. apply inst_ext.
        intros k. cbn.
        elim: (Nat.ltb_spec (n + k) n); try lia.
        intros. eapply nth_error_Some_length in hnth.
        rw nth_error_idsn_None //. unfold subst_compose.
        lia_f_equal.
      ** eapply nth_error_None in hnth. lia.
    * len.
      rw nth_error_idsn_None; try lia.
      rw inst_assoc. simpl.
      destruct nth_error eqn:hnth.
      ** eapply nth_error_Some_length in hnth. lia.
      ** simpl.
        eapply nth_error_None in hnth.
        rw nth_error_idsn_None; try lia.
        unfold subst_compose. simpl.
        assert (n + (i - n - #|s|) - n = (i - n - #|s|)) as -> by lia.
        apply inst_ext => k.
        rw nth_error_idsn_None //; try lia.
        destruct nth_error eqn:hnth'; simpl; len.
        eapply nth_error_Some_length in hnth'. len in hnth'.
Qed.

Lemma inst_context_subst_k f s k Γ :
  inst_context (up k f) (subst_context s k Γ) =
  subst_context (map (inst f) s) k (inst_context (⇑^(k + #|s|) f) Γ).
Proof.
  rw !inst_context_alt !subst_context_alt.
  rw !mapi_mapi. apply mapi_ext => i x.
  rw /subst_decl !compose_map_decl.
  apply map_decl_ext => t.
  len.
  generalize (Nat.pred #|Γ| - i).
  intros. rw up_Upn -Upn_Upn inst_subst.
  now sigma.
Qed.

Lemma inst_context_subst f s Γ :
  inst_context f (subst_context s 0 Γ) =
  subst_context (map (inst f) s) 0 (inst_context (⇑^#|s| f) Γ).
Proof.
  now rw -inst_context_subst_k up_Upn Upn_0.
Qed.

Lemma closedn_ctx_expand_lets (k : nat) (Γ Δ : list context_decl) :
  closedn_ctx k (Γ ,,, Δ) ->
  closedn_ctx (k + context_assumptions Γ) (expand_lets_ctx Γ Δ).
Proof.
  rw closedn_ctx_app.
  move/andP => [HΓ HΔ].
  now apply closedn_ctx_expand_lets.
Qed.

Lemma inst_case_predicate_context {cf} {Σ : global_env_ext} {wfΣ : wf Σ} {ind mdecl idecl f p} :
  declared_inductive Σ ind mdecl idecl ->
  wf_predicate mdecl idecl p ->
  inst_context f (case_predicate_context ind mdecl idecl p) =
  case_predicate_context ind mdecl idecl (inst_predicate f p).
Proof.
  intros decli wfp.
  unfold case_predicate_context. simpl.
  unfold id. unfold case_predicate_context_gen.
  rw /inst_context.
  rw -map2_set_binder_name_fold //.
  - len. len.
    now rw -(wf_predicate_length_pcontext wfp).
  - f_equal. rw -/(inst_context f _).
    rw /pre_case_predicate_context_gen /inst_case_context.
    rw /ind_predicate_context /= !subst_instance_cons !subst_context_snoc inst_context_snoc.
    rw inst_context_subst map_rev. f_equal.
    * rw /map_decl /=. f_equal.
      len. rw inst_closedn_ctx //.
      epose proof (closedn_ctx_expand_lets 0 (ind_params mdecl) (ind_indices idecl)
      (declared_inductive_closed_pars_indices decli)).
      simpl in H.
      rw closedn_subst_instance_context.
      rw (wf_predicate_length_pars wfp).
      now rw (declared_minductive_ind_npars decli).
    * rw /map_decl /= /subst_decl /map_decl /=.
      f_equal. len. rw -map_rev.
      (* The declaration's type is the saturated [tInd] NODE of the block, so
         what has to be shown is the equality of its ARGUMENTS, one by one, and
         each is closed under the parameters and the indices. *)
      f_equal.
      rw !map_map_compose. apply map_ext_in => x hx.
      rw !subst_inst inst_assoc.
      eapply (inst_ext_closed _ _ (context_assumptions (ind_params mdecl) + #|ind_indices idecl|)).
      + intros y hy.
        rw Upn_compose subst_consn_compose. sigma.
        rw Upn_subst_consn_lt; len.
        { rw ?(wf_predicate_length_pars wfp).
          rw (declared_minductive_ind_npars decli). lia. }
        rw Upn_subst_consn_lt //; len.
        { rw ?(wf_predicate_length_pars wfp).
          rw (declared_minductive_ind_npars decli). lia. }
      + rw closedn_subst_instance.
        move: (closedn_to_extended_list
                 (smash_context [] (ind_params mdecl),,,
                  expand_lets_ctx (ind_params mdecl) (ind_indices idecl))) => /forallb_All hall.
        eapply All_In in hall; [|exact hx].
        destruct hall as [hclx].
        relativize (_ + _); [exact hclx|]. now len.
Qed.

Lemma inst_wf_predicate mdecl idecl f p :
  wf_predicate mdecl idecl p ->
  wf_predicate mdecl idecl (inst_predicate f p).
Proof.
  intros []. split => //. now len.
Qed.

Lemma inst_wf_branch cdecl f br :
  wf_branch cdecl br ->
  wf_branch cdecl (map_branch_shift inst up f br).
Proof.
  unfold wf_branch, wf_branch_gen; auto.
Qed.

Lemma inst_wf_branches cdecl f brs :
  wf_branches cdecl brs ->
  wf_branches cdecl (map (fun br => map_branch_shift inst up f br) brs).
Proof.
  unfold wf_branches, wf_branches_gen.
  intros h. solve_all.
Qed.

Lemma inst_closed_decl k f (d : context_decl) :
  closed_decl k d -> map_decl (inst (up k f)) d = d.
Proof.
  rw /map_decl.
  destruct d as [? [] ? ?] => /=.
  - move/andP=> [] clt clty.
    rw up_Upn !inst_closed //.
  - move=> clt. rw !up_Upn !inst_closed //.
Qed.

Lemma inst_closed_constructor_body mdecl cdecl f :
  closed_constructor_body mdecl cdecl ->
  inst_constructor_body mdecl f cdecl = cdecl.
Proof.
  rw /closed_constructor_body /inst_constructor_body /map_constructor_body.
  move/andP=> [] /andP [] clctx clind clty.
  destruct cdecl; cbn -[fold_context_k] in *; f_equal.
  + move: clctx. rw test_context_k_eq.
    apply alli_fold_context_k => i d cldecl.
    rw inst_closed_decl //.
    red; rw -cldecl; lia_f_equal.
  (* The indices are closed under the parameters and the arguments, at the very
     bound the substitution shifts by, and the stored type is CLOSED. *)
  + solve_all. rw up_Upn inst_closed //.
  + now rw up_Upn inst_closed.
Qed.

(* The arguments are substituted under the PARAMETERS alone. *)
Lemma inst_cstr_args mdecl f cdecl :
  cstr_args (inst_constructor_body mdecl f cdecl) =
  inst_context (up #|mdecl.(ind_params)| f) (cstr_args cdecl).
Proof.
  simpl. unfold inst_context.
  apply fold_context_k_ext => i t.
  now rw !up_Upn !Upn_Upn.
Qed.

Lemma inst_closedn_terms f n ts :
  forallb (closedn n) ts -> map (inst (up n f)) ts = ts.
Proof.
  solve_all.
  now rw up_Upn inst_closed.
Qed.

Lemma inst_closed_extended_subst f Γ :
  closed_ctx Γ ->
  map (inst (up (context_assumptions Γ) f)) (extended_subst Γ 0) = extended_subst Γ 0.
Proof.
  intros cl. apply inst_closedn_terms.
  now apply (closedn_extended_subst_gen Γ 0 0).
Qed.

Lemma inst_lift :
  forall f n k t,
    inst (⇑^(n + k) f) (lift n k t) = lift n k (inst (⇑^k f) t).
Proof.
  intros f n k t. sigma.
  eapply inst_ext.
  rw -Upn_Upn Nat.add_comm Upn_Upn.
  now rw !Upn_compose shiftn_Upn.
Qed.

Lemma inst_context_lift f n k Γ :
  inst_context (up (n + k) f) (lift_context n k Γ) =
  lift_context n k (inst_context (up k f) Γ).
Proof.
  rw !inst_context_alt !lift_context_alt.
  rw !mapi_mapi. apply mapi_ext => i x.
  rw /lift_decl !compose_map_decl.
  apply map_decl_ext => t; len.
  generalize (Nat.pred #|Γ| - i).
  intros.
  rw !up_Upn -Upn_Upn.
  rw (Nat.add_comm n k) Nat.add_assoc Nat.add_comm.
  now rw inst_lift Upn_Upn.
Qed.

(* [inst_inds] is DELETED: [inds] is gone with the substitution of a block's
   inductives, since a constructor's type is closed and names its block. *)

Lemma closed_ctx_args n bctx ctx :
  #|bctx| = #|ctx| ->
  closedn_ctx n ctx ->
  closedn_ctx n (map2 set_binder_name bctx ctx).
Proof.
  induction ctx in bctx |- *; destruct bctx; simpl; auto.
  move=> [=] hlen.
  move/andP=> [cla clctx].
  rw IHctx // /=.
  rw map2_length //.
  now rw hlen.
Qed.

Lemma inst_context_set_binder_name f ctx ctx' :
  #|ctx| = #|ctx'| ->
  inst_context f (map2 set_binder_name ctx ctx') =
  map2 set_binder_name ctx (inst_context f ctx').
Proof.
  induction ctx in ctx' |- *; destruct ctx'; simpl; auto.
  rw !inst_context_snoc /= /snoc.
  intros [=]. f_equal; auto.
  rw /set_binder_name /map_decl /=; f_equal.
  - rw map2_length // H0 //.
  - rw map2_length // H0 //.
Qed.

Lemma inst_context_subst_instance f u Γ :
  inst_context (subst_instance u ∘ f) (subst_instance u Γ) =
  subst_instance u (inst_context f Γ).
Proof.
  (* A declaration records a SORT, so substituting an instance in a context maps
     the sorts too ([map_context_su]) and the generic fold/map interchange
     lemmas, which are about [map_context], no longer apply. *)
  rw /inst_context /subst_instance /subst_instance_context /map_context_su.
  rw !fold_context_k_alt map_mapi mapi_map.
  apply mapi_ext => i d. len.
  rw /map_decl /map_decl_su /=. f_equal.
  - destruct (decl_body d) => //=. rw Upn_subst_instance. now rw inst_subst_instance.
  - rw Upn_subst_instance. now rw inst_subst_instance.
Qed.

Lemma inst_inst_case_context f pars puinst ctx :
  on_free_vars_ctx (closedP #|pars| xpredT) ctx ->
  inst_context f (inst_case_context pars puinst ctx) =
  inst_case_context (map (inst f) pars) puinst
    (inst_context (⇑^#|pars| f) ctx).
Proof.
  intros clctx. rw /inst_case_context.
  rw inst_context_subst map_rev List.length_rev.
  rw !inst_closedn_ctx //.
  - now rw closedn_subst_instance_context closedn_ctx_on_free_vars.
  - now rw closedn_ctx_on_free_vars.
Qed.

Lemma inst_inst_case_context_wf f pars puinst ctx :
  test_context_k (fun k : nat => on_free_vars (closedP k xpredT)) #|pars| ctx ->
  inst_context f (inst_case_context pars puinst ctx) =
    inst_case_context (map (inst f) pars) puinst ctx.
Proof.
  rw test_context_k_closed_on_free_vars_ctx => H.
  rw inst_inst_case_context //. f_equal.
  now rw inst_closedn_ctx // closedn_ctx_on_free_vars.
Qed.

Lemma inst_cstr_branch_context f ind mdecl cdecl :
  closed_ctx (ind_params mdecl) ->
  inst_context (up (context_assumptions (ind_params mdecl)) f) (cstr_branch_context ind mdecl cdecl) =
  cstr_branch_context ind mdecl (inst_constructor_body mdecl f cdecl).
Proof.
  intros clctx.
  rw /cstr_branch_context.
  rw /expand_lets_ctx /expand_lets_k_ctx.
  rw inst_context_subst.
  rw inst_closed_extended_subst //. f_equal.
  rw -up_Upn up_up Nat.add_comm. len.
  rw inst_context_lift. f_equal.
  (* What is left is the substitution in the arguments under the parameters,
     since the block's inductives are no longer substituted away. *)
  rw /inst_context. apply fold_context_k_ext => i t.
  now rw !up_Upn Upn_Upn.
Qed.

Lemma closedn_ctx_cstr_branch_context {cf} {Σ : global_env_ext} {wfΣ : wf Σ} {c mdecl idecl cdecl} :
  declared_constructor Σ c mdecl idecl cdecl ->
  closedn_ctx (context_assumptions (ind_params mdecl)) (cstr_branch_context c.1 mdecl cdecl).
Proof.
  intros cl.
  rw /cstr_branch_context.
  apply (closedn_ctx_expand_lets 0).
  rw closedn_ctx_app.
  rw (declared_inductive_closed_params cl) /=.
  (* The arguments are closed under the parameters outright: there is no
     substitution of the block's inductives left to peel. *)
  exact (declared_constructor_closed_args cl).
Qed.

Lemma inst_case_branch_context_gen {cf} {Σ : global_env_ext} {wfΣ : wf Σ} {ind i idecl mdecl f p bctx cdecl} :
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  #|bctx| = #|cstr_args cdecl| ->
  #|pparams p| = context_assumptions (ind_params mdecl) ->
  inst_context f (case_branch_context ind mdecl p bctx cdecl) =
  case_branch_context ind mdecl (inst_predicate f p) bctx
    (inst_constructor_body mdecl f cdecl).
Proof.
  intros declc hlen hlen'.
  unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
  rw inst_context_set_binder_name; len => //. f_equal.
  rw inst_inst_case_context_wf.
  { rw test_context_k_closed_on_free_vars_ctx.
    rw -closedn_ctx_on_free_vars hlen'.
    apply (closedn_ctx_cstr_branch_context declc). }
  f_equal. f_equal.
  rw inst_closed_constructor_body //.
  apply (declared_constructor_closed declc).
Qed.
Lemma up_0 f : up 0 f ≐1 f.
Proof.
  rw /up /=; setoid_rewrite Nat.sub_0_r.
  intros i. now rw rename_ren_id.
Qed.

Lemma forallb_map_spec {A B : Type} {p : A -> bool}
      {l : list A} {f g : A -> B} :
  (forall x : A, p x -> f x = g x) ->
  forallb p l ->
  map f l = map g l.
Proof.
  induction l; simpl; trivial.
  rw andb_and. intros Hx [px pl].
  f_equal. - now apply Hx. - now apply IHl.
Qed.

(* The telescope maps, moved up from the end of the file: the COMPUTED spine
   of a case branch's type walks a telescope, so they are needed here. *)
Definition inst_telescope r (Γ : context) :=
  mapi (fun i => map_decl (inst (up i r))) Γ.

Lemma inst_subst_telescope f s Γ :
  inst_telescope f (subst_telescope s 0 Γ) =
  subst_telescope (map (inst f) s) 0
    (inst_telescope (⇑^#|s| f) Γ).
Proof using Type.
  rw /inst_telescope /subst_telescope.
  rw !mapi_compose. apply mapi_ext => k' d.
  rw !compose_map_decl; apply map_decl_ext => t'.
  rw Nat.add_0_r. rw !up_Upn.
  now rw inst_subst.
Qed.

Instance inst_telescope_ext : Proper (`≐1` ==> `≐1`) inst_telescope.
Proof using Type.
  intros f g Hfg Γ.
  rw /inst_telescope. apply mapi_ext => n x.
  now rw Hfg.
Qed.

Lemma inst_telescope_upn0 f Γ : inst_telescope (⇑^0 f) Γ = inst_telescope f Γ.
Proof using Type. now sigma. Qed.

Lemma inst_telescope_cons f d Γ :
  inst_telescope f (d :: Γ) = inst_decl f d :: inst_telescope (⇑^1 f) Γ.
Proof using Type.
  rw /inst_telescope mapi_cons /inst_decl.
  f_equal; sigma => //.
  apply mapi_ext => i x. now rw -up_Upn up_up Nat.add_1_r.
Qed.

Lemma inst_context_telescope r Γ : List.rev (inst_context r Γ) = inst_telescope r (List.rev Γ).
Proof using Type.
  rw !inst_context_alt /inst_telescope.
  rw mapi_rev.
  f_equal. apply mapi_ext => k' d.
  apply map_decl_ext => t. sigma. lia_f_equal.
Qed.

(** ** A substitution and a COMPUTED spine

   An application's annotations are not given but computed by [app_spine] from
   the telescope the head's type presents, so instantiating such an application
   instantiates the telescope, the type the walk ends at and the arguments.
   [app_spine_tel] walks the telescope outermost declaration first, carrying the
   arguments taken so far in [σ], and one declaration is consumed per element of
   [σ]; that is why the telescope is instantiated at [⇑^(#|σ| + i)] and why the
   two depths below are 0 and 1, as in [closedn_app_spine_tel]. *)

(* The sorts a walk accumulates read the declarations' own sorts and whether
   they are lets, neither of which a substitution changes. *)
Lemma it_sort_of_prod_mapi (g : nat -> term -> term) Δ s :
  it_sort_of_prod (mapi (fun i => map_decl (g i)) Δ) s = it_sort_of_prod Δ s.
Proof using Type.
  rw /it_sort_of_prod /mapi.
  generalize 0 as k. induction Δ as [|d Δ ih] in s |- * => k //=.
  rw ih /sort_of_prod_or_LetIn /map_decl /=.
  now destruct (decl_body d).
Qed.

Lemma it_sort_of_prod_rev_mapi (g : nat -> term -> term) Δ s :
  it_sort_of_prod (List.rev (mapi (fun i => map_decl (g i)) Δ)) s
  = it_sort_of_prod (List.rev Δ) s.
Proof using Type.
  revert s. induction Δ as [|d Δ ih] using rev_ind => s //=.
  rw mapi_app !rev_app_distr /= /sort_of_prod_or_LetIn /map_decl /=.
  destruct (decl_body d) => /=; apply ih.
Qed.

Lemma inst_app_spine_tel f Δt s T σ args :
  map (map_annot_shift inst up f) (app_spine_tel Δt s T σ args) =
  app_spine_tel (mapi (fun i => map_decl (inst (⇑^(#|σ| + i) f))) Δt) s
    (inst (⇑^(#|σ| + #|Δt|) f) T) (map (inst f) σ) (map (inst f) args).
Proof using Type.
  induction Δt as [|d Δt ih] in σ, args |- * => //=.
  destruct d as [na [b|] ty ds] => /=.
  (* A let consumes no argument; its body joins the substitution. *)
  - rw mapi_rec_Sk (ih (subst0 σ b :: σ) args) /=.
    f_equal.
    + apply mapi_ext => i x. now rw Nat.add_succ_r.
    + now rw Nat.add_succ_r.
    + f_equal. rw Nat.add_0_r. now rw inst_subst0.
  - destruct args as [|a args'] => //=.
    rw mapi_rec_Sk.
    assert (etel : mapi_rec (fun (n : nat) (x : context_decl) =>
                               map_decl (inst (⇑^(#|σ| + S n) f)) x) Δt 0
                 = mapi (fun i : nat => map_decl (inst (⇑^(#|a :: σ| + i) f))) Δt).
    { apply mapi_ext => i x. cbn. now rw Nat.add_succ_r. }
    rw etel (ih (a :: σ) args') /=.
    f_equal.
    + rw /map_annot_shift /=. f_equal.
      (* the sorts the walk accumulates are unchanged *)
      ++ now rw it_sort_of_prod_rev_mapi.
      (* the domain is substituted at depth 0 *)
      ++ rw Nat.add_0_r. now rw inst_subst0.
      (* the codomain lives under this node's binder, hence depth 1 *)
      ++ rw up_Upn inst_subst /=. f_equal.
         rw inst_it_mkProd_or_LetIn.
         rw -(List.rev_involutive (inst_context (⇑^1 (⇑^#|σ| f)) (List.rev Δt)))
           inst_context_telescope List.rev_involutive /inst_telescope.
         f_equal.
         * f_equal. apply mapi_ext => i x. apply map_decl_ext => t.
           rw !up_Upn -!Upn_Upn. do 2 f_equal. lia.
         * len. rw -!Upn_Upn. do 2 f_equal. lia.
    + now rw Nat.add_succ_r.
Qed.

Lemma inst_app_spine f Δ s T args :
  map (map_annot_shift inst up f) (app_spine Δ s T args) =
  app_spine (inst_context f Δ) s (inst (⇑^#|Δ| f) T) (map (inst f) args).
Proof using Type.
  rw /app_spine inst_app_spine_tel /=.
  rw inst_context_telescope /inst_telescope List.length_rev. f_equal.
  apply mapi_ext => i x. apply map_decl_ext => t. now rw up_Upn.
Qed.

(* The RENAMING version of the same fact, through [rename f ≐1 inst (ren f)];
   [PCUICRenameConv.v] cannot state it, since the bridge to substitutions lives
   here. *)
Lemma map_annot_shift_rename_inst f a :
  map_annot_shift rename shiftn f a = map_annot_shift inst up (ren f) a.
Proof using Type.
  rw /map_annot_shift /=. f_equal.
  - apply rename_inst.
  - rw rename_inst. apply inst_ext. symmetry. apply ren_shiftn.
  - apply rename_inst.
Qed.

Lemma rename_app_spine f Δ s T args :
  map (map_annot_shift rename shiftn f) (app_spine Δ s T args) =
  app_spine (rename_context f Δ) s (rename (shiftn #|Δ| f) T)
    (map (rename f) args).
Proof using Type.
  rw (map_ext _ _ _ (map_annot_shift_rename_inst f)) inst_app_spine.
  rw -rename_context_inst_context. f_equal.
  - rw rename_inst. apply inst_ext. intros i. rw -ren_shiftn up_Upn //.
  - apply map_ext => x. symmetry. apply rename_inst.
Qed.

Lemma inst_case_branch_type {cf} {Σ : global_env_ext} {wfΣ : wf Σ} f (ci : case_info) i mdecl idecl p br cdecl :
  declared_constructor Σ (ci.(ci_ind), i) mdecl idecl cdecl ->
  wf_predicate mdecl idecl p ->
  wf_branch cdecl br ->
  let pctx := case_predicate_context ci mdecl idecl p in
  (* the motive abstracts the return type over the predicate context, and
     records the predicate's own sort *)
  let ptm := case_motive pctx p in
  let p' := inst_predicate f p in
  let pctx' := case_predicate_context ci mdecl idecl p' in
  let ptm' := case_motive pctx' p' in
  case_branch_type ci mdecl idecl
     (inst_predicate f p)
     (inst_branch f br)
     ptm' i (inst_constructor_body mdecl f cdecl) =
  map_pair (inst_context f) (inst (up #|bcontext br| f))
  (case_branch_type ci mdecl idecl p br ptm i cdecl).
Proof.
  (* five [let]s now: the two predicate contexts, the two motives and the
     instantiated predicate *)
  intros decli wfp wfb pctx ptm p' pctx' ptm'.
  rw /case_branch_type /case_branch_type_gen /map_pair /=.
  rw (inst_case_branch_context_gen decli) //.
  - len. apply (wf_branch_length wfb).
  - rw -(declared_minductive_ind_npars decli).
    apply (wf_predicate_length_pars wfp).
  (* The branch's type is an application of a COMPUTED spine, so instantiating
     it instantiates the motive, the telescope the spine walks and the
     arguments. *)
  - rw (wf_branch_length wfb) inst_mkApps inst_app_spine /=.
    (* the first [f_equal] splits the PAIR, whose context component the rewrite
       above has already settled; the second splits the application into its
       head and its spine *)
    f_equal. f_equal.
    (* the motive, lifted over the constructor's arguments *)
    * rw /ptm' /ptm /case_motive lift_it_mkLambda_or_LetIn.
      rw lift_it_mkLambda_or_LetIn inst_it_mkLambda_or_LetIn. len.
      rw /pctx' /p' -(inst_case_predicate_context decli) //.
      rw /pctx /=.
      epose proof (inst_context_lift f #|cstr_args cdecl| 0) as H.
      rw Nat.add_0_r in H. setoid_rewrite (up_0 f) in H. rw -H.
      (* what is left is the return type, under the predicate context *)
      f_equal. len.
      rw case_predicate_context_length //.
      cbn. rw !up_Upn -Upn_Upn.
      rw (Nat.add_comm #|pcontext p| #|cstr_args cdecl|) inst_lift //.
    * f_equal.
      (* the telescope: the predicate context, lifted *)
      + len.
        rw -/(case_predicate_context ci mdecl idecl (inst_predicate f p))
          -(inst_case_predicate_context decli) //.
        epose proof (inst_context_lift f #|cstr_args cdecl| 0) as H.
        rw Nat.add_0_r in H. setoid_rewrite (up_0 f) in H. now rw -H.
      + rw map_app /=. len. f_equal.
        (* the indices: each declared index is CLOSED under the parameters and
           the constructor's arguments, so the substitution passes through it
           on both sides.  Nothing substitutes the block's inductives away. *)
        ++ rw !map_map_compose /id.
          generalize (declared_constructor_closed_indices decli).
          apply forallb_map_spec => t clt.
          rw !up_Upn.
          rw /expand_lets /expand_lets_k.
          rw -inst_subst_instance. len.
          rw inst_subst map_rev List.length_rev. f_equal.
          rw (wf_predicate_length_pars wfp) (declared_minductive_ind_npars decli).
          replace (t@[puinst p].[fun x : nat =>
                     ((⇑^(#|ind_params mdecl| + #|cstr_args cdecl|) f) x)@[puinst p]])
            with (t@[puinst p]).
          2:{ symmetry. etransitivity.
              { eapply inst_ext. intros x. rw -(Upn_subst_instance _ _ _ _).
                reflexivity. }
              rw inst_closed ?closedn_subst_instance //. }
          rw -Upn_Upn inst_closed //.
          rw -(context_assumptions_subst_instance (puinst p) (ind_params mdecl))
             -(subst_instance_length (puinst p) (ind_params mdecl))
             -/(expand_lets_k (ind_params mdecl)@[puinst p] #|cstr_args cdecl|
                  t@[puinst p]).
          epose proof (closedn_expand_lets_eq 0 (ind_params mdecl)@[puinst p]
                         #|cstr_args cdecl| t@[puinst p]) as He.
          forward He.
          { rw closedn_subst_instance_context.
            apply (declared_inductive_closed_params decli). }
          rw Nat.add_0_l in He. rw He closedn_subst_instance. len.
          rw Nat.add_comm //.
        (* the scrutinee: a saturated constructor NODE, whose arguments are the
           lifted parameters and the arguments' own variables *)
        ++ unfold id. f_equal. f_equal.
          rw map_app !map_map_compose. len. f_equal.
          { apply map_ext => x. rw up_Upn. now sigma. }
          rw up_Upn inst_to_extended_list.
          now rw /to_extended_list /to_extended_list_k reln_fold.
Qed.

#[global]
(* [def] records the sort of its type, so [map_def] takes that parameter too. *)
Instance map_def_ext {S A B} : Proper (`≐1` ==> `≐1` ==> `≐1`) (@map_def S A B).
Proof.
  intros f g Hfg f' g' Hfg' x.
  unfold map_def; destruct x; simpl.
  now rw Hfg Hfg'.
Qed.

Lemma inst_decompose_prod_assum f Γ t :
  decompose_prod_assum (inst_context f Γ) (inst (up #|Γ| f) t)
  = let '(Γ, t) := decompose_prod_assum Γ t in
    let '(Γ', t') := decompose_prod_assum [] (inst (up #|Γ| f) t) in
    (Γ' ++ inst_context f Γ, t').
Proof.
  induction t in Γ |- *. all: simpl; try (rw ?app_nil_r; reflexivity).
  - simpl.
    now rw decompose_prod_assum_ctx.
  (* a declaration records the sort of its type *)
  - specialize (IHt2 (Γ ,, vass na sA t1)).
    rw inst_context_snoc /= in IHt2.
    rewrite <-up_Upn in IHt2.
    simpl. now rw up_up IHt2.
  - specialize (IHt3 (Γ ,, vdef na sB t1 t2)).
    rw inst_context_snoc /= in IHt3.
    simpl. rewrite <- up_Upn in IHt3.
    simpl. now rw up_up IHt3.
Qed.

(* An inductive type is a fully applied NODE, so there is no spine to see
   through. *)
Lemma decompose_prod_assum_tInd ctx ind u args :
  decompose_prod_assum ctx (tInd ind u args) = (ctx, tInd ind u args).
Proof.
  apply (decompose_prod_assum_it_mkProd ctx [] (Sort.type0)).
  apply is_ind_app_head_tInd.
Qed.

Lemma inst_app_context f Γ Δ :
  inst_context f (Γ ,,, Δ) =
  inst_context f Γ ,,, inst_context (up #|Γ| f) Δ.
Proof.
  rw /inst_context fold_context_k_app /app_context. f_equal.
  apply fold_context_k_ext. intros i x. now rw up_Upn Nat.add_comm Upn_Upn.
Qed.

Lemma inst_smash_context f Γ Δ :
  inst_context f (smash_context Γ Δ) =
  smash_context (inst_context (up #|Δ| f) Γ) (inst_context f Δ).
Proof.
  rw up_Upn.
  induction Δ as [|[na [b|] ty] Δ] in Γ |- *; simpl; auto;
    rw ?Upn_0 // ?inst_context_snoc IHΔ /=; len.
  - f_equal. now rw inst_context_subst /= -Upn_Upn.
  - f_equal. rw inst_app_context /map_decl /= /app_context.
    f_equal.
    * now rw up_Upn -Upn_Upn.
    * rw /inst_context fold_context_k_tip /map_decl /=. do 2 f_equal.
      now rw Upn_0.
Qed.

Lemma nth_error_inst_context f Γ n :
  nth_error (inst_context f Γ) n =
  option_map (map_decl (inst (up (#|Γ| - S n) f))) (nth_error Γ n).
Proof.
  induction Γ in n |- *; intros.
  - simpl. unfold inst_context, fold_context_k; simpl; rw nth_error_nil. easy.
  - simpl. destruct n; rw inst_context_snoc.
    + simpl. rw up_Upn. lia_f_equal.
    + simpl. rw Nat.sub_succ -IHΓ; simpl in *; (lia || congruence).
Qed.

Lemma inst_check_one_fix f (mfix : mfixpoint) d x :
  check_one_fix d = Some x ->
  check_one_fix (map_def (inst f) (inst (up #|mfix| f)) d) = Some x.
Proof.
  destruct d; simpl.
  move: (inst_decompose_prod_assum f [] dtype).
  rw up_0. intros ->.
  destruct decompose_prod_assum.
  destruct decompose_prod_assum as [Γ' t'].
  rw smash_context_app (smash_context_acc (inst_context _ _)).
  rw -(inst_smash_context f []).
  destruct nth_error eqn:hnth => //.
  have hlen := nth_error_Some_length hnth. len in hlen.
  simpl in hlen.
  destruct (nth_error (List.rev (_ ++ inst_context _ _)) _) eqn:hnth'.
  2:{ eapply nth_error_None in hnth'. len in hnth'. }
  rw nth_error_rev_inv in hnth; len; auto.
  len in hnth. simpl in hnth.
  rw nth_error_rev_inv in hnth'; len; auto; try lia.
  len in hnth'. simpl in hnth'.
  rw nth_error_app_ge in hnth'; len; try lia. len in hnth'.
  simpl in hnth'.
  replace (context_assumptions Γ' + context_assumptions c - S rarg - context_assumptions Γ') with
    (context_assumptions c - S rarg) in hnth' by lia.
  rw /= nth_error_inst_context /= hnth /= in hnth'. noconf hnth'.
  simpl.
  (* [check_one_fix] MATCHES the argument's type, since an inductive type is a
     fully applied node, and a substitution leaves that head alone. *)
  destruct (decl_type c0) => //=.
Qed.

Lemma inst_check_one_cofix f (mfix : mfixpoint) d x :
  check_one_cofix d = Some x ->
  check_one_cofix (map_def (inst f) (inst (up #|mfix| f)) d) = Some x.
Proof.
  destruct d; simpl.
  move: (inst_decompose_prod_assum f [] dtype).
  rw up_0. intros ->.
  destruct decompose_prod_assum.
  destruct decompose_prod_assum eqn:dp.
  (* As in [check_one_fix]: the conclusion is MATCHED, and a substitution leaves
     a node's head inductive alone. *)
  destruct t eqn:ht => /= //.
  simp sigma in dp. rw decompose_prod_assum_tInd in dp. noconf dp => //.
Qed.

Lemma inst_wf_fixpoint Σ f mfix :
  wf_fixpoint Σ mfix ->
  wf_fixpoint Σ (map (map_def (inst f) (inst (up #|mfix| f))) mfix).
Proof.
  unfold wf_fixpoint, wf_fixpoint_gen.
  move/andb_and => [] hmfix ho.
  apply/andP; split.
  { rw forallb_map; eapply forallb_impl; tea; cbn => x hx hl.
    destruct (dbody x) => /= //. }
  rw map_map_compose.
  destruct (map_option_out (map check_one_fix mfix)) as [[]|] eqn:hmap => //.
  eapply map_option_out_impl in hmap.
  2:{ intros x y. apply (inst_check_one_fix f mfix). }
  now rw hmap.
Qed.

Lemma inst_wf_cofixpoint Σ f mfix :
  wf_cofixpoint Σ mfix ->
  wf_cofixpoint Σ (map (map_def (inst f) (inst (up #|mfix| f))) mfix).
Proof.
  unfold wf_cofixpoint, wf_cofixpoint_gen.
  rw map_map_compose.
  destruct (map_option_out (map check_one_cofix mfix)) as [[]|] eqn:hmap => //.
  eapply map_option_out_impl in hmap.
  2:{ intros x y. apply (inst_check_one_cofix f mfix). }
  now rw hmap.
Qed.

Lemma inst_extended_subst f Γ :
  map (inst (up (context_assumptions Γ) f)) (extended_subst Γ 0) =
  extended_subst (inst_context f Γ) 0.
Proof.
  induction Γ as [|[na [b|] ty] Γ]; auto; rw inst_context_snoc /=; len.
  - rw !inst_subst0.
    rw IHΓ. len. f_equal. f_equal.
    rw up_Upn -Upn_Upn Nat.add_comm.
    now rw inst_lift.
  - f_equal; auto.
    rw !(lift_extended_subst _ 1).
    rw map_map_compose.
    setoid_rewrite up_Upn; setoid_rewrite lift0_inst; setoid_rewrite inst_assoc.
    setoid_rewrite (Upn_Upn 1); setoid_rewrite shiftn_Upn;
    setoid_rewrite <- up_Upn; setoid_rewrite <-inst_assoc.
    setoid_rewrite <- lift0_inst.
    rw -map_map_compose. now f_equal.
Qed.

(* Not in upstream: instantiation commutes with [expand_lets]. *)
Lemma inst_expand_lets f Γ t :
  inst (⇑^(context_assumptions Γ) f) (expand_lets Γ t) =
  expand_lets (inst_context f Γ) (inst (⇑^#|Γ| f) t).
Proof.
  rw /expand_lets /expand_lets_k.
  rw inst_subst0. len.
  f_equal.
  - rw -up_Upn. apply inst_extended_subst.
  - rw -Upn_Upn Nat.add_comm inst_lift //.
Qed.

(** The lift in each projection's motive commutes with instantiation under
   [pcontext]. Thus the accumulator, scrutinee, and parameters use the same
   substitution throughout the recursion. *)
Lemma inst_make_projections f ci c pparams pindices puinst pcontext bctx ctx ctx_args :
  #|bctx| = #|ctx| ->
  #|ctx_args| <= #|ctx| ->
  map (inst f) (make_projections ci c pparams pindices puinst pcontext bctx ctx ctx_args) =
  make_projections ci (inst f c) (map (inst f) pparams) (map (inst f) pindices) puinst pcontext bctx ctx
    (inst_context f ctx_args).
Proof.
  intros hlenb hlen. revert hlen.
  induction ctx_args as [|d ctx_args ih]; intros hlen.
  1: reflexivity.
  simpl in hlen. forward ih by lia.
  rw inst_context_snoc.
  destruct d as [na [b|] ty]; cbn [make_projections decl_body map_decl] => //=.
  rw -ih.
  cbn [map].
  f_equal.
  cbn [inst].
  unfold map_predicate_shift, map_branch_shift; cbn [map].
  f_equal.
  - f_equal.
    rw up_Upn.
    replace (⇑^#|pcontext| f) with (⇑^(#|pcontext| + 0) f)
      by now rw Nat.add_0_r.
    rw inst_lift (inst_ext _ _ (Upn_0 f)).
    rw inst_subst0 make_projections_length.
    now rw inst_expand_lets.
  - cbn. do 2 f_equal.
    rw /up hlenb. len.
    destruct (Nat.leb_spec #|ctx| (#|ctx| - S #|ctx_args|)); [lia|reflexivity].
Qed.

(** The shape [cumul_iota_irrel] needs, where [ctx_args = ctx]: the projections
    of the instantiated context are the instantiations of the projections. *)
Corollary inst_make_projections_ctx f ci c pparams pindices puinst pcontext bctx ctx :
  #|bctx| = #|ctx| ->
  map (inst f)
    (make_projections ci c pparams pindices puinst pcontext bctx ctx ctx) =
  make_projections ci (inst f c) (map (inst f) pparams) (map (inst f) pindices) puinst pcontext bctx
    (inst_context f ctx) (inst_context f ctx).
Proof.
  intros hlenb.
  rw (inst_make_projections f ci c pparams pindices puinst pcontext bctx ctx _
             hlenb (Nat.le_refl _)).
  now rw (make_projections_ctx_length _ _ _ _ _ _ _ ctx (inst_context f ctx));
    [len|].
Qed.

Lemma inst_iota_red :
  forall f p pars args br,
  #|skipn pars args| = context_assumptions br.(bcontext) ->
  closedn_ctx #|pparams p| br.(bcontext) ->
  inst f (iota_red pars p args br) =
  iota_red pars (inst_predicate f p) (map (inst f) args) (inst_branch f br).
Proof.
  intros f p pars args br hlen hlen'.
  unfold iota_red.
  rw inst_subst0 map_rev map_skipn. f_equal.
  rw List.length_rev /expand_lets /expand_lets_k.
  rw inst_subst0. len.
  rw -Upn_Upn -hlen Nat.add_comm up_Upn inst_lift.
  rw hlen -up_Upn.
  relativize (context_assumptions _); [erewrite inst_extended_subst|now len].
  f_equal. f_equal.
  rw inst_inst_case_context.
  { now rw -closedn_ctx_on_free_vars. }
  rw /inst_case_branch_context /=.
  now rw inst_closedn_ctx.
Qed.

Lemma inst_unfold_fix :
  forall mfix idx narg fn f,
    unfold_fix mfix idx = Some (narg, fn) ->
    unfold_fix (map (map_def (inst f) (inst (up #|mfix| f))) mfix) idx
    = Some (narg, inst f fn).
Proof.
  intros mfix idx narg fn f h.
  unfold unfold_fix in *. rw nth_error_map.
  case_eq (nth_error mfix idx).
  2: intro neq ; rw neq in h ; discriminate.
  intros d e. rw e in h.
  inversion h. clear h.
  simpl.
  f_equal. f_equal.
  rw inst_subst0. rw fix_subst_length.
  f_equal.
  * unfold fix_subst. rw length_map.
    generalize #|mfix| at 2 3. intro n.
    induction n.
    - reflexivity.
    - simpl. f_equal. rw IHn. reflexivity.
  * now rw up_Upn.
Qed.

Lemma inst_unfold_cofix :
  forall mfix idx narg fn f,
    unfold_cofix mfix idx = Some (narg, fn) ->
    unfold_cofix (map (map_def (inst f) (inst (up #|mfix| f))) mfix) idx
    = Some (narg, inst f fn).
Proof.
  intros mfix idx narg fn f h.
  unfold unfold_cofix in *. rw nth_error_map.
  case_eq (nth_error mfix idx).
  2: intro neq ; rw neq in h ; discriminate.
  intros d e. rw e in h.
  inversion h.
  simpl. f_equal. f_equal.
  rw inst_subst0. rw cofix_subst_length.
  rw up_Upn.
  f_equal.
  unfold cofix_subst. rw length_map.
  generalize #|mfix| at 2 3. intro n.
  induction n.
  - reflexivity.
  - simpl. rw up_Upn.
    f_equal. rw IHn. reflexivity.
Qed.


(* A spine is a list of ANNOTATIONS, so what a substitution maps over it is
   [map_annot_shift inst up]. *)
Lemma decompose_app_inst :
  forall f t u l,
    decompose_app t = (u, l) ->
    rigid_head u ->
    decompose_app (inst f t) = (inst f u, map (map_annot_shift inst up f) l).
Proof.
  assert (aux : forall f t u l acc,
    decompose_app_rec t acc = (u, l) ->
    rigid_head u ->
    decompose_app_rec (inst f t) (map (map_annot_shift inst up f) acc) =
    (inst f u, map (map_annot_shift inst up f) l)
  ).
  { intros f t u l acc h.
    induction t in acc, h |- *.
    all: simpl in *; try solve [ inversion h ; reflexivity ].
    * noconf h => /= //.
    * simpl. intros ru. simpl in h. specialize IHt3 with (1 := h).
      now apply IHt3.
  }
  intros f t u l.
  unfold decompose_app.
  eapply aux.
Qed.

Lemma isConstruct_app_inst :
  forall t f,
    isConstruct_app t ->
    isConstruct_app (inst f t).
Proof.
  (* [isConstruct_app] is a test on the HEAD CONSTRUCTOR, since a constructor
     node is fully applied and never hides under a spine. *)
  intros t f. destruct t => //.
Qed.

Lemma is_constructor_inst :
  forall n l f,
    is_constructor n l ->
    is_constructor n (map (inst f) l).
Proof.
  intros n l f h.
  unfold is_constructor in *.
  rw nth_error_map.
  destruct nth_error.
  - simpl. apply isConstruct_app_inst. assumption.
  - simpl. discriminate.
Qed.

Lemma inst_predicate_set_pparams f p params :
  inst_predicate f (set_pparams p params) =
  set_pparams (inst_predicate f p) (map (inst f) params).
Proof. reflexivity. Qed.

(* Lemma inst_predicate_set_pcontext f p pcontext' :
  #|pcontext'| = #|p.(pcontext)| ->
  inst_predicate f (set_pcontext p pcontext') =
  set_pcontext (inst_predicate f p)
  (mapi_context (fun k => inst (up k f)) pcontext').
Proof. rewrite /inst_predicate /= /set_pcontext. simpl. intros ->. reflexivity. Qed. *)


Lemma inst_predicate_set_preturn f p pret :
  inst_predicate f (set_preturn p pret) =
  set_preturn (inst_predicate f p) (inst (up #|pcontext p| f) pret).
Proof. reflexivity. Qed.



Lemma on_free_vars_rename_S Δ t n A :
  on_free_vars (shiftnP #|Δ| xpred0) t ->
  on_free_vars (shiftnP (#|Δ ,, vass n A|) xpred0) (rename S t).
Proof.
  intro Ht. rw on_free_vars_rename.
  cbn. eapply on_free_vars_impl. 2:tea.
  cbn; intros. induction i; eauto.
Defined.

Lemma up_ext_cond (P : nat -> bool) n s s':
  (forall i, P i -> s i = s' i) ->
  forall k,
  shiftnP n P k ->
   up n s k = up n s' k.
Proof.
  move => Hs k.
  rw /up /shiftnP (Nat.leb_antisym k n).
  elim: (Nat.ltb_spec0 k n) => //= _ ?.
  now f_equal.
Qed.

Lemma inst_ext_cond (P : nat -> bool) s s' :
  (forall i, P i -> s i = s' i) ->
  forall t,
  on_free_vars P t ->
  inst s t = inst s' t.
Proof.
  intros Hs t Ht. revert P s s' Hs Ht.
  elim t using term_forall_list_ind; cbn in |- *; intros; try easy.
  (* Three goals more than before: the two saturated nodes and the fixpoints
     moved, since a projection now carries its scrutinee's parameters. *)
  10-11: rw /test_def in Ht.
  1-7,9-12:
    try rw H; try rw H0 ; try rw H1 ; try easy ;
    solve [f_equal; solve_all; eauto using up_ext_cond].

  - f_equal; solve_all.
    * eapply map_predicate_shift_eq_spec; solve_all; eauto using up_ext_cond.
    * apply map_branch_shift_eq_spec; solve_all; eauto using up_ext_cond.
Qed.

Lemma inst_on_free_vars n t σ :
  on_free_vars (shiftnP n xpred0) t -> t.[⇑^n σ] = t.
Proof.
  intros H.
  erewrite inst_ext_cond ; tea.
  1: eapply subst_ids.
  move => i.
  now rw /shiftnP /Upn orb_false_r => /Nat.ltb_spec0 /subst_idsn_consn_lt ->.
Qed.

Lemma on_free_vars_up (P Q : nat -> bool) n s:
  (forall i, Q i -> on_free_vars P (s i)) ->
  forall i,
  shiftnP n Q i ->
  on_free_vars (shiftnP n P) (up n s i).
Proof.
  intros H i.
  rw /up.
  destruct (Nat.leb_spec0 n i) as [Hi|Hi].
  + rw on_free_vars_rename.
    erewrite on_free_vars_ext.
    2: now eapply addnP_shiftnP.
    rw /shiftnP => /orP [].
    1: move => /Nat.ltb_spec0 ? ; lia.
    intros.
    now eapply H.
  + rw /= /shiftnP.
    now move: Hi => /Nat.nle_gt /Nat.ltb_spec0 ->.
Qed.

Lemma on_free_vars_inst (P Q : nat -> bool) s t :
  (forall i, Q i -> on_free_vars P (s i)) ->
  on_free_vars Q t ->
  on_free_vars P t.[s].
Proof.
  intros Hs Ht.
  induction t in P, Q, s, Hs, Ht |- * using term_forall_list_ind ; cbn in |- *; intros ; try easy.
  (* the fixpoints have moved by three goals, as in [inst_ext_cond] *)
  10-11: rw /= /test_def in Ht |- *.

  all:
    cbn in Ht ;
    try rw Hs; try rw H0 ; try rw H1 ; try easy ;
    solve [solve_all; eauto using on_free_vars_up].
Qed.


Lemma usubst_on_free_vars_shift Γ Δ σ u n :
   closed_subst Γ σ Δ ->
   is_closed_context Γ ->
   on_free_vars (shiftnP n (shiftnP #|Γ| xpred0)) u ->
   on_free_vars (shiftnP n (shiftnP #|Δ| xpred0)) u.[up n σ].
Proof.
  intros.
  eapply on_free_vars_inst ; tea.
  intros i.
  destruct X as [iΔ [d usub]].
  rw /shiftnP.
  destruct (Nat.ltb_spec0 i n) ; cbn.
  1:{
    rw /up.
    destruct (Nat.leb_spec0 n i) ; cbn.
    1: lia.
    now destruct (Nat.ltb_spec0 i n).
  }
  destruct (Nat.ltb_spec0 (i-n) #|Γ|) => // _.
  rw /up.
  destruct (Nat.leb_spec0 n i).
  2: lia.
  erewrite on_free_vars_rename.
  eapply on_free_vars_impl.
  2: now eapply nth_error_Some' in l as [].
  intros j.
  rw /shiftnP.
  nat_compare_specs => // _.
  nat_compare_specs => //=.
  nat_compare_specs => //=.
Qed.

Section Sigma.

Context `{cf: checker_flags}.

Lemma usubst_ext {Δ σ σ' Γ} :
  usubst Γ σ Δ ->
  σ ≐1 σ' ->
  usubst Γ σ' Δ.
Proof using Type.
  intros Hσ eq n decl hnth.
  specialize (Hσ n decl hnth) as hb.
  intros b hd. specialize (hb b hd).
    destruct hb as [[x' [decl' [eqn [hnth' [hsome htyp]]]]]|h].
    * left; exists x', decl'. rw -(eq n). repeat split; auto.
      all: now rw -eq.
    * right. now rw -(eq n) -eq.
Qed.

Lemma closed_subst_ext {Δ σ σ' Γ} :
  closed_subst Γ σ Δ ->
  σ ≐1 σ' ->
  closed_subst Γ σ' Δ.
  Proof.
  intros [HΔ Hσ] eq. destruct Hσ as [closed_σ Hσ]. repeat split; eauto.
  - intros n decl hnth. rewrite <- (eq n). eapply closed_σ; eauto.
  - eapply usubst_ext; eauto.
Qed.

Lemma well_subst_ext Σ Δ σ σ' Γ :
  Σ ;;; Δ ⊢ σ : Γ ->
  σ ≐1 σ' ->
  Σ ;;; Δ ⊢ σ' : Γ.
Proof using Type.
  intros Hσ eq. destruct Hσ as [typed_σ Hσ]. split.
  - intros n decl hnth. rw -(eq n).
    eapply meta_conv. 2:now rw -eq. eapply typed_σ; eauto.
  - eapply usubst_ext; eauto.
Qed.

(* A declaration records the sort of its type, which a substitution leaves
   alone. *)
Lemma usubst_Up {Γ Δ σ na s A} :
  usubst Γ σ Δ ->
  usubst (Γ ,, vass na s A) (⇑ σ) (Δ ,, vass na s A.[σ]).
Proof.
  intros h [|n] decl e.
    * simpl in *. inversion e. subst. clear e. simpl => //.
    * cbn -[rshiftk] in *.
      specialize (h _ _ e) as h1.
      intros b hb.
        specialize (h1 _ hb) as [[x' [decl' [hrel [hnth [hdecl htyp]]]]]|].
        ++ assert (hstep : forall t t', rename (rshiftk (S x')) t' = t.[↑^(S n) ∘s σ] ->
                            rename (rshiftk (S (S x'))) t' = t.[↑^(S (S n)) ∘s ⇑ σ]).
           { intros t t' HH.
             replace (S (S n)) with (S n + 1) by lia.
             rw -shiftk_compose subst_compose_assoc.
             rw -Upn_1_Up (shiftn_Upn 1) -subst_compose_assoc -inst_assoc -HH.
             sigma. now rw ren_shift compose_ren. }
           left. exists (S x'), decl'.
        split.
        ** unfold subst_compose at 1. now rw hrel.
        ** cbn -[rshiftk]. split; auto. split.
           --- destruct (decl_body decl') => //. cbn -[rshiftk] in hdecl |- *.
               noconf hdecl. f_equal. now apply hstep.
           --- now apply hstep.
      ++ right.
      unfold subst_compose at 1. rw e0.
      now rw inst_assoc.
Defined.

Lemma closed_subst_Up {Γ Δ σ na s A} :
  closed_subst Γ σ Δ ->
  is_open_term Δ A.[σ] ->
  closed_subst (Γ ,, vass na s A) (⇑ σ) (Δ ,, vass na s A.[σ]).
Proof using Type.
  intros [HΔ h] HAσ; repeat split.
  - rw on_free_vars_ctx_snoc. solve_all.
  - intros [|n] decl e.
    * now inversion e.
    * cbn -[rshiftk] in *.
      rw /subst_compose.
      eapply on_free_vars_inst.
      2: now eapply h.
      now easy.
  - eapply usubst_Up; eauto; intuition.
Qed.


Lemma usubst_Up' {Γ Δ σ na s t A} :
  usubst Γ σ Δ ->
  usubst (Γ ,, vdef na s t A) (⇑ σ) (Δ ,, vdef na s t.[σ] A.[σ]).
Proof using Type.
  intros h [|n] decl e.
    * simpl in *. inversion e. subst. clear e. simpl.
      intros b [= ->].
      left. exists 0. eexists _; intuition eauto.
      all: simpl; sigma; reflexivity.
    * cbn -[rshiftk] in *.
      specialize (h _ _ e) as h2.
      + intros b hb.
        specialize (h2 _ hb) as [[x' [decl' [hrel [hnth [hdecl htyp]]]]]|].
      ++ assert (hstep : forall v v', rename (rshiftk (S x')) v' = v.[↑^(S n) ∘s σ] ->
                          rename (rshiftk (S (S x'))) v' = v.[↑^(S (S n)) ∘s ⇑ σ]).
         { intros v v' HH.
           replace (S (S n)) with (S n + 1) by lia.
           rw -shiftk_compose subst_compose_assoc.
           rw -Upn_1_Up (shiftn_Upn 1) -subst_compose_assoc -inst_assoc -HH.
           sigma. now rw ren_shift compose_ren. }
         left. exists (S x'), decl'.
      split.
      ** unfold subst_compose at 1. now rw hrel.
      ** cbn -[rshiftk]. split; auto. split.
        --- destruct (decl_body decl') => //. cbn -[rshiftk] in hdecl |- *.
            noconf hdecl. f_equal. now apply hstep.
        --- now apply hstep.
    ++ right.
      unfold subst_compose at 1. rw e0.
      now rw inst_assoc.
Qed.

Lemma closed_subst_Up' {Γ Δ σ na s t A} :
  closed_subst Γ σ Δ ->
  is_open_term Δ A.[σ] ->
  is_open_term Δ t.[σ] ->
  closed_subst (Γ ,, vdef na s t A) (⇑ σ) (Δ ,, vdef na s t.[σ] A.[σ]).
Proof using Type.
  intros [HΔ h] HAσ Htσ; repeat split.
  - rw on_free_vars_ctx_snoc; solve_all.
    unfold is_open_decl, test_decl; solve_all.
  - intros [|n] decl e.
    * simpl in *. inversion e. subst. clear e. simpl. eauto.
    * cbn -[rshiftk] in *.
      rw /subst_compose.
      eapply on_free_vars_inst.
      2: now eapply h.
      now easy.
  - eapply usubst_Up'; eauto; intuition auto with *.
Qed.


Lemma usubst_app {Γ Δ σ Δ'} :
  usubst Γ σ Δ ->
  usubst (Γ ,,, Δ') (⇑^#|Δ'| σ) (Δ ,,, inst_context σ Δ').
Proof.
  intros hs.
  induction Δ' as [|[na [b|] ty] Δ'].
  - eapply usubst_ext; eauto.
    now rw Upn_0.
  - rw inst_context_snoc.
    eapply usubst_ext.
    2:now rw Upn_S. simpl.
    apply usubst_Up'. intuition.
  - rw inst_context_snoc. eapply usubst_ext.
    2:now rw Upn_S. simpl.
    apply usubst_Up. intuition.
Defined.

Lemma closed_subst_app {Γ Δ σ Δ'} :
  closed_subst Γ σ Δ ->
  on_free_vars_ctx (shiftnP #|Δ| xpred0) (inst_context σ Δ') ->
  closed_subst (Γ ,,, Δ') (⇑^#|Δ'| σ) (Δ ,,, inst_context σ Δ').
Proof.
  intros hs hΔ'.
  induction Δ' as [|[na [b|] ty] Δ'].
  - eapply closed_subst_ext; eauto.
    now rw Upn_0.
  - rw inst_context_snoc. rw inst_context_snoc in hΔ'.
    rw on_free_vars_ctx_snoc in hΔ'. toProp hΔ'.
    eapply closed_subst_ext.
    2:now rw Upn_S. simpl.
    apply closed_subst_Up'.
    + intuition.
    + solve_all. unfold on_free_vars_decl, test_decl in H0. toProp H0.
      cbn in H0. rw shiftnP_add in H0. rewrite <- length_app in H0.
      destruct H0; tea.
    + solve_all. unfold on_free_vars_decl, test_decl in H0. toProp H0.
      cbn in H0. rw shiftnP_add in H0. rewrite <- length_app in H0.
      destruct H0; tea.
  - rw inst_context_snoc. rw inst_context_snoc in hΔ'.
    rw on_free_vars_ctx_snoc in hΔ'. toProp hΔ'.
    eapply closed_subst_ext.
    2:now rw Upn_S. simpl.
    apply closed_subst_Up.
    + intuition.
    + solve_all. unfold on_free_vars_decl, test_decl in H0. toProp H0.
      cbn in H0. rw shiftnP_add in H0. rewrite <- length_app in H0.
      destruct H0; tea.
Defined.


Lemma usubst_app_up {Γ Δ σ Δ'} :
  usubst Γ σ Δ ->
  usubst (Γ ,,, Δ') (up #|Δ'| σ) (Δ ,,, inst_context σ Δ').
Proof using Type.
  intros hs hΔ'.
  eapply usubst_ext; [eapply usubst_app; eauto|].
  now sigma.
Qed.

Lemma closed_subst_app_up {Γ Δ σ Δ'} :
  closed_subst Γ σ Δ ->
  on_free_vars_ctx (shiftnP #|Δ| xpred0) (inst_context σ Δ') ->
  closed_subst (Γ ,,, Δ') (up #|Δ'| σ) (Δ ,,, inst_context σ Δ').
Proof using Type.
  intros hs hΔ'.
  eapply closed_subst_ext; [eapply closed_subst_app; eauto|].
  now sigma.
Qed.


Lemma usubst_up_vass {Γ Δ σ na s A} :
  usubst Γ σ Δ ->
  usubst (Γ ,, vass na s A) (up 1 σ) (Δ ,, vass na s A.[σ]).
Proof using Type.
  intros H HA.
  eapply usubst_ext; [eapply usubst_Up; tea|].
  now rw up_Upn; sigma.
Qed.

Lemma closed_subst_up_vass {Γ Δ σ na s A} :
  closed_subst Γ σ Δ ->
  is_open_term Δ A.[σ] ->
  closed_subst (Γ ,, vass na s A) (up 1 σ) (Δ ,, vass na s A.[σ]).
Proof using Type.
  intros H HA.
  eapply closed_subst_ext; [eapply closed_subst_Up; tea|].
  now rw up_Upn; sigma.
Qed.

Lemma usubst_up_vdef {Γ Δ σ na s t A} :
  usubst Γ σ Δ ->
  usubst (Γ ,, vdef na s t A) (up 1 σ) (Δ ,, vdef na s t.[σ] A.[σ]).
Proof using Type.
  intros H. eapply usubst_ext; [eapply usubst_Up'; tea|].
  now rw up_Upn; sigma.
Qed.

Lemma closed_subst_up_vdef {Γ Δ σ na s t A} :
  closed_subst Γ σ Δ ->
  is_open_term Δ A.[σ] ->
  is_open_term Δ t.[σ] ->
  closed_subst (Γ ,, vdef na s t A) (up 1 σ) (Δ ,, vdef na s t.[σ] A.[σ]).
Proof using Type.
  intros H Ha Ht.
  eapply closed_subst_ext; [eapply closed_subst_Up'; tea|].
  now rw up_Upn; sigma.
Qed.

Lemma inst_is_open_term Γ Δ σ u :
   closed_subst Γ σ Δ ->
   is_closed_context Γ ->
   is_open_term Γ u ->
   is_open_term Δ u.[σ].
Proof using Type.
  intros H ? ?.
  eapply on_free_vars_inst ; tea.
  intros i.
  rw {1}/shiftnP orb_false_r => /Nat.ltb_spec0 Hi.
  eapply nth_error_Some' in Hi as [].
  now eapply H.
Qed.

Lemma on_free_vars_ctx_inst_case_context_nil
  (P : nat -> bool)
  (pars : list term) (puinst : Instance.t)
  (pctx : list context_decl) :
  forallb (on_free_vars P) pars ->
  on_free_vars_ctx (closedP #|pars| xpredT) pctx ->
  on_free_vars_ctx P (inst_case_context pars puinst pctx).
Proof.
  intros.
  assert (on_free_vars_ctx P ([] ,,, inst_case_context pars puinst pctx)).
  { apply on_free_vars_ctx_inst_case_context.
    - cbn. rw shiftnP0; eauto.
    - eauto.
    - eauto.
  }
  rw on_free_vars_ctx_app in H1. solve_all. cbn in *. rw shiftnP0 in H2. tea.
Defined.



Lemma eq_term_upto_univ_inst Σ cmp_universe cmp_sort pb napp u v σ :
    RelationClasses.Reflexive (cmp_universe Conv) ->
    RelationClasses.Reflexive (cmp_universe pb) ->
    RelationClasses.Reflexive (cmp_sort Conv) ->
    RelationClasses.Reflexive (cmp_sort pb) ->
    eq_term_upto_univ_napp Σ cmp_universe cmp_sort pb napp u v ->
    eq_term_upto_univ_napp Σ cmp_universe cmp_sort pb napp u.[σ] v.[σ].
Proof using Type.
  intros refl_univ_conv refl_univ_pb refl_sort_conv refl_sort_pb h.
  induction u in v, pb, napp, σ, refl_univ_pb, refl_sort_pb, h |- * using term_forall_list_ind.
  all: dependent destruction h.
  all: try solve [
    simpl ; constructor ; eauto
  ].
  - simpl. reflexivity.
  - simpl. constructor.
    induction X in a, args' |- *.
    + inversion a. constructor.
    + inversion a. subst. simpl. constructor.
      all: eauto.
  (* The two saturated nodes: their variance is compared at the length of their
     OWN arguments, which a substitution does not change. *)
  - simpl. constructor.
    + rw length_map. assumption.
    + solve_all.
  - simpl. constructor.
    + rw length_map. assumption.
    + solve_all.
  - simpl. constructor. all: eauto.
    * rw /inst_predicate.
      destruct X; destruct e as [? [? [? [ectx ?]]]].
      (* the predicate records its sort, so the context equality has moved one
         component down *)
      rw (All2_length p1.1). red.
      intuition auto; simpl; solve_all.
    * unfold eq_branches, eq_branch in *; solve_all.
      rw (All2_length a2).
      now eapply b1.
  (* A projection carries the parameters of its scrutinee's type. *)
  - simpl. constructor; eauto. solve_all.
  - simpl. constructor.
    apply All2_length in e as eq. rewrite <- eq.
    generalize #|m|. intro k. unfold eq_mfixpoint in *.
    eapply All2_map. simpl. solve_all.
  - simpl. constructor.
    apply All2_length in e as eq. rewrite <- eq.
    generalize #|m|. intro k. unfold eq_mfixpoint in *.
    eapply All2_map. simpl. solve_all.
  - simpl. constructor.
    eapply onPrims_map_prop; tea. cbn; intuition eauto.
Qed.


Definition on_free_vars_decls P d d' :=
  on_free_vars_decl P d && on_free_vars_decl P d'.

Lemma on_ctx_free_vars_app P Γ Δ :
  on_ctx_free_vars P (Γ ,,, Δ) =
  on_ctx_free_vars P Δ && on_ctx_free_vars (addnP #|Δ| P) Γ.
Proof using Type.
  rw /on_ctx_free_vars.
  rw alli_app Nat.add_0_r. f_equal.
  rw alli_shift.
  apply alli_ext => i d.
  rw /addnP. rw Nat.add_comm. f_equal.
  apply on_free_vars_decl_proper => //.
  intros i'. lia_f_equal.
Qed.

Definition on_free_vars_ctxs P Γ Δ :=
  All2_fold (fun Δ Δ' => on_free_vars_decls (shiftnP #|Δ| P)) Γ Δ.

Lemma on_free_vars_ctx_prod {P Γ Δ} :
  #|Γ| = #|Δ| ->
  on_free_vars_ctx P Γ ->
  on_free_vars_ctx P Δ ->
  on_free_vars_ctxs P Γ Δ.
Proof using Type.
  move=> hlen.
  move/alli_Alli/Alli_rev_All_fold => onΓ.
  move/alli_Alli/Alli_rev_All_fold => onΔ.
  cbn in *.
  eapply All_fold_prod; tea.
  cbn; intros.
  now rw /on_free_vars_decls H (All2_fold_length X1) H0.
Qed.

Lemma on_free_vars_ctx_prod_inv {P Γ Δ} :
  on_free_vars_ctxs P Γ Δ ->
  on_free_vars_ctx P Γ /\ on_free_vars_ctx P Δ.
Proof using Type.
  induction 1 => //.
  rw !on_free_vars_ctx_snoc.
  move/andP: p => [] ->. rw -(All2_fold_length X).
  now move=> -> /=; rw !andb_true_r.
Qed.

Lemma All_fold_on_free_vars_ctx {P Γ} :
  All_fold (fun Γ d => on_free_vars_decl (shiftnP #|Γ| P) d) Γ ->
  on_free_vars_ctx P Γ.
Proof using Type.
  induction 1 => //.
  rw on_free_vars_ctx_snoc IHX //.
Qed.

Lemma on_ctx_free_vars_xpredT Γ :
  on_ctx_free_vars xpredT Γ = on_free_vars_ctx xpredT Γ.
Proof using Type.
  rw -{1}(shiftnP_xpredT #|Γ|).
  now rw on_free_vars_ctx_on_ctx_free_vars.
Qed.

Lemma addnP_xpredT n : addnP n xpredT ≐1 xpredT.
Proof using Type.
  now rw /addnP.
Qed.

End Sigma.
