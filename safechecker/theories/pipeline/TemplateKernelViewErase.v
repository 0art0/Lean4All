(* Distributed under the terms of the MIT license. *)
(** * The view of the kernel checker and the Template normal form

    [TemplateKernelView.kernel_env_view] is what the checker returns.  Here
    it is compared with its input under the normal form
    [TemplateContract.norm_term], whose kernel is the erasure of
    [TemplateErase]:

    - [norm_cast_view]: the view of a term has the normal form of the
      term (the view removes casts, which the normal form drops, and
      eta-expands heads, which it contracts);
    - [kernel_view_named_norm]: for an input the checker accepts
      ([kernel_env_ok]), the checked environment and the input have the
      same normal form once the references of every constructor to its
      own block are named ([kernel_name_env]: [direct_name_constructor] on
      every constructor);
    - [kernel_view_ctors_norm]: they have the same normal form outright
      when the view leaves every constructor of the input unchanged
      ([ctors_plain]);
    - [kernel_view_plain]: when the view leaves every type of the input
      unchanged ([types_plain]: constant types, parameters, indices,
      arities, constructors), the checked environment has the input's
      declarations, in order, with the input's constant types and
      inductive blocks, and only the bodies of constants viewed.

    The first two are needed because the checker returns a constructor
    abstracted over the block: a reference to the block by name at the
    block's own universe instance comes back as a variable, and a bare
    reference to the block as an eta-expansion of the variable, which the
    normal form does not contract (its heads are inductive types and
    constructors, not variables). *)
From Stdlib Require Import List Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck TemplateDirectCheckApplication
  TemplateDirectCheckEliminations TemplateDirectDeclarationCheck TemplateIndCheck TemplateDirectConstructorCheck
  TemplateConstructorReadback TemplateStaged TemplateDirectConversionModel
  TemplateDirectArityCheck TemplateDirectInductive TemplateKernelView.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonTerm ExportJsonEnv TemplateContract TemplateErase.
Import ListNotations.

Set Default Goal Selector "!".

Ltac kvcbn := cbn -[norm_term map_context name_block_context abstract_block_context name_inductive_block
  abstract_inductive_block direct_context_view direct_cast_view template_products kernel_constructor_view
  direct_name_constructor direct_projection_metadata].
Tactic Notation "kvcbn" "in" hyp(h) := cbn -[norm_term map_context name_block_context abstract_block_context
  name_inductive_block abstract_inductive_block direct_context_view direct_cast_view template_products
  kernel_constructor_view direct_name_constructor direct_projection_metadata] in h.

(** ** Lists and applications *)

Lemma kv_map_ext_Forall {A B} (g h : A -> B) l : Forall (fun x => g x = h x) l -> map g l = map h l.
Proof. induction 1; kvcbn; congruence. Qed.

Lemma kv_mkApps_app t l l' : mkApps (mkApps t l) l' = mkApps t (l ++ l').
Proof.
  destruct l as [|a l]; [reflexivity|]. destruct l' as [|b l']; [now rewrite app_nil_r|].
  destruct t; cbn [mkApps]; try reflexivity. now rewrite <- app_assoc.
Qed.

Lemma kv_norm_mkApps x l : norm_term (mkApps x l) = mkApps (norm_term x) (map norm_term l).
Proof.
  destruct l as [|a l]; [reflexivity|].
  destruct x; try exact (norm_app _ _).
  cbn [mkApps]. rewrite !norm_app, map_app, kv_mkApps_app. reflexivity.
Qed.

Lemma kv_norm_map_decl g d :
  (forall t, norm_term (g t) = norm_term t) ->
  map_decl norm_term (map_decl g d) = map_decl norm_term d.
Proof.
  intros hg. destruct d as [na [b|] A]; unfold map_decl; kvcbn; now rewrite ?hg.
Qed.

Lemma kv_norm_map_context g Γ :
  (forall t, norm_term (g t) = norm_term t) ->
  map_context norm_term (map (map_decl g) Γ) = map_context norm_term Γ.
Proof.
  intros hg. unfold map_context. rewrite map_map. apply kv_map_ext_Forall, Forall_forall.
  intros d _. now apply kv_norm_map_decl.
Qed.

(** ** Eta-expanded heads *)

Lemma kv_template_abstract Δ t : template_abstract Δ t = it_mkLambda_or_LetIn_T Δ t.
Proof.
  induction Δ as [|d Δ ih] in t |- *; [reflexivity|]. cbn [template_abstract]. rewrite ih. reflexivity.
Qed.

Lemma kv_context_arguments_rec acc p Δ : ext_list_rec acc p Δ = template_context_arguments Δ p ++ acc.
Proof.
  induction Δ as [|d Δ ih] in acc, p |- *; [reflexivity|].
  cbn [ext_list_rec template_context_arguments]. destruct (decl_body d); rewrite ih; [reflexivity|].
  now rewrite <- app_assoc.
Qed.

Lemma kv_context_arguments Δ : template_context_arguments Δ 0 = ext_list Δ.
Proof. unfold ext_list. rewrite kv_context_arguments_rec. now rewrite app_nil_r. Qed.

Lemma kv_norm_eta Δ h : is_head h = true ->
  norm_term (template_abstract Δ (mkApps h (template_context_arguments Δ 0))) = h.
Proof.
  intros hh. rewrite kv_template_abstract, kv_context_arguments.
  destruct Δ as [|d Δ].
  - exact (norm_head h hh).
  - apply norm_eta; [discriminate|exact hh].
Qed.

Lemma kv_global_head_norm declarations `{signatures : direct_signature_backend declarations}
    valid_instance raw v A :
  direct_global_head declarations valid_instance raw = Some (v, A) -> norm_term v = raw.
Proof.
  destruct raw; cbn [direct_global_head]; try discriminate.
  - destruct (@direct_signature_lookup declarations signatures _) as [[md id]|]; [|discriminate].
    destruct (valid_instance _ _); [|discriminate].
    unfold direct_signature_head. intros h. injection h as <- _. now apply kv_norm_eta.
  - destruct (template_constructor declarations _ _) as [[md cd]|]; [|discriminate].
    destruct (valid_instance _ _); [|discriminate].
    unfold direct_constructor_head. intros h. injection h as <- _. now apply kv_norm_eta.
Qed.

(** ** The view of a term *)

Section View.
Context (declarations : Ast.Env.global_declarations) `{signatures : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

Lemma kv_view_head t : is_head t = true -> norm_term (view t) = t.
Proof.
  intros hh. assert (head : forall v, (v = t \/ norm_term v = t) -> norm_term v = t).
  { intros v [->|e]; [exact (norm_head t hh)|exact e]. }
  destruct t; try discriminate; cbn [direct_cast_view]; apply head;
    unfold direct_global_checked_view; (destruct direct_saturated; [now left|]);
    unfold direct_global_view; (destruct direct_global_head as [[v A]|] eqn:h; [|now left]);
    right; exact (kv_global_head_norm _ _ _ _ _ h).
Qed.

(** The view of a term has the normal form of the term. *)
Theorem norm_cast_view t : norm_term (view t) = norm_term t.
Proof.
  apply (term_export_ind (fun t => norm_term (view t) = norm_term t)); clear t; intros;
    cbn [direct_cast_view]; try reflexivity.
  - (* cast *) rewrite norm_cast. assumption.
  - (* prod *) rewrite !norm_prod. congruence.
  - (* lambda *) rewrite !norm_lambda. congruence.
  - (* let *) rewrite !norm_letin. congruence.
  - (* application *) rename H into hf, H0 into hargs.
    destruct (isApp f); [reflexivity|]. destruct args as [|a args]; [reflexivity|].
    rewrite kv_norm_mkApps, norm_app, map_map. f_equal.
    + destruct direct_saturated; [reflexivity|exact hf].
    + now apply kv_map_ext_Forall.
  - (* inductive *) change (norm_term (view (tInd i u)) = norm_term (tInd i u)).
    rewrite kv_view_head by reflexivity. symmetry. now apply norm_head.
  - (* constructor *) change (norm_term (view (tConstruct i k u)) = norm_term (tConstruct i k u)).
    rewrite kv_view_head by reflexivity. symmetry. now apply norm_head.
  - (* case *) rename H into hparams, H0 into hreturn, H2 into hc, H3 into hbrs.
    rewrite !norm_case. cbn [map_predicate puinst pparams pcontext preturn].
    rewrite hreturn, hc, !map_map. f_equal; [f_equal|].
    + now apply kv_map_ext_Forall.
    + apply kv_map_ext_Forall. eapply Forall_impl; [exact hbrs|].
      intros b hb. unfold norm_branch, map_branch. kvcbn. now rewrite hb.
  - (* projection *) rewrite !norm_proj. congruence.
  - (* fixpoint *) rename H into hdefs. rewrite !norm_fix, map_map. f_equal.
    apply kv_map_ext_Forall. eapply Forall_impl; [exact hdefs|].
    intros [na ty b r] [hty hb]; cbn -[norm_term] in *. unfold map_def; kvcbn. now rewrite hty, hb.
  - (* cofixpoint *) rename H into hdefs. rewrite !norm_cofix, map_map. f_equal.
    apply kv_map_ext_Forall. eapply Forall_impl; [exact hdefs|].
    intros [na ty b r] [hty hb]; cbn -[norm_term] in *. unfold map_def; kvcbn. now rewrite hty, hb.
  - (* array *) rename H into hl, H0 into hd, H1 into hty. rewrite !norm_array, map_map. f_equal; [|congruence|congruence].
    now apply kv_map_ext_Forall.
Qed.

Lemma norm_context_view Γ :
  map_context norm_term (direct_context_view declarations valid_instance Γ) = map_context norm_term Γ.
Proof. apply kv_norm_map_context, norm_cast_view. Qed.
End View.

(** ** Naming a block and abstracting it again *)

Section Naming.
Context (kn : kername) (ninds : nat) (u : Instance.t).
Local Abbreviation name := (name_inductive_block kn ninds).
Local Abbreviation abstract := (abstract_inductive_block kn ninds).

Lemma kv_name_mkApps k a l : name k u (mkApps a l) = mkApps (name k u a) (map (name k u) l).
Proof.
  destruct l as [|b l]; [reflexivity|].
  destruct a; try reflexivity.
  cbn [mkApps name_inductive_block]. rewrite map_app, kv_mkApps_app. reflexivity.
Qed.

Lemma kv_abstract_mkApps k a l : abstract k u (mkApps a l) = mkApps (abstract k u a) (map (abstract k u) l).
Proof.
  destruct l as [|b l]; [reflexivity|].
  destruct a; try reflexivity.
  cbn [mkApps abstract_inductive_block]. rewrite map_app, kv_mkApps_app. reflexivity.
Qed.

(** Naming undoes abstracting, up to the normal form (which flattens the
    applications both rebuild with [mkApps]). *)
Theorem kv_norm_name_abstract t k : norm_term (name k u (abstract k u t)) = norm_term t.
Proof.
  revert k.
  apply (term_export_ind (fun t => forall k, norm_term (name k u (abstract k u t)) = norm_term t)); clear t;
    intros; cbn [abstract_inductive_block]; try reflexivity.
  - (* variable *) destruct (Nat.leb_spec k n) as [le|gt]; cbn [name_inductive_block].
    + destruct (Nat.ltb_spec (ninds + n) k); [lia|].
      destruct (Nat.ltb_spec (ninds + n) (k + ninds)); [lia|].
      now replace (ninds + n - ninds) with n by lia.
    + destruct (Nat.ltb_spec n k); [reflexivity|lia].
  - (* evar *) cbn [name_inductive_block]. rewrite !norm_evar, !map_map. f_equal.
    apply kv_map_ext_Forall. eapply Forall_impl; [eassumption|]. kvcbn. auto.
  - (* cast *) cbn [name_inductive_block]. rewrite !norm_cast. auto.
  - (* prod *) cbn [name_inductive_block]. rewrite !norm_prod. congruence.
  - (* lambda *) cbn [name_inductive_block]. rewrite !norm_lambda. congruence.
  - (* let *) cbn [name_inductive_block]. rewrite !norm_letin. congruence.
  - (* application *) rename H into hf, H0 into hargs.
    rewrite kv_name_mkApps, kv_norm_mkApps, norm_app, !map_map, hf. f_equal.
    apply kv_map_ext_Forall. eapply Forall_impl; [exact hargs|]. kvcbn. auto.
  - (* inductive *) destruct i as [mind idx]; cbn [inductive_mind inductive_ind].
    destruct (eqb mind kn && Nat.ltb idx ninds && eqb u0 u) eqn:h; [|reflexivity].
    apply andb_prop in h as [h hu]. apply andb_prop in h as [hk hi].
    apply eqb_eq in hk, hu. apply Nat.ltb_lt in hi. subst mind u0.
    cbn [name_inductive_block].
    destruct (Nat.ltb_spec (k + (ninds - S idx)) k); [lia|].
    destruct (Nat.ltb_spec (k + (ninds - S idx)) (k + ninds)); [|lia].
    now replace (ninds - S (k + (ninds - S idx) - k)) with idx by lia.
  - (* case *) rename H into hparams, H0 into hreturn, H1 into hinvert, H2 into hc, H3 into hbrs.
    cbn [name_inductive_block pcontext puinst pparams preturn pinvert bcontext bbody].
    rewrite !norm_case. cbn [puinst pparams pcontext preturn].
    rewrite hreturn, hc, !map_map. f_equal; [f_equal|].
    + apply kv_map_ext_Forall. eapply Forall_impl; [exact hparams|]. kvcbn. auto.
    + apply kv_map_ext_Forall. eapply Forall_impl; [exact hbrs|].
      intros b hb. unfold norm_branch. kvcbn. now rewrite hb.
  - (* projection *) cbn [name_inductive_block]. rewrite !norm_proj. congruence.
  - (* fixpoint *) rename H into hdefs. cbn [name_inductive_block].
    rewrite !norm_fix, !map_map, length_map. f_equal.
    apply kv_map_ext_Forall. eapply Forall_impl; [exact hdefs|].
    intros [na ty b r] [hty hb]; cbn -[norm_term] in *. unfold map_def; kvcbn. now rewrite hty, hb.
  - (* cofixpoint *) rename H into hdefs. cbn [name_inductive_block].
    rewrite !norm_cofix, !map_map, length_map. f_equal.
    apply kv_map_ext_Forall. eapply Forall_impl; [exact hdefs|].
    intros [na ty b r] [hty hb]; cbn -[norm_term] in *. unfold map_def; kvcbn. now rewrite hty, hb.
  - (* array *) rename H into hl, H0 into hd, H1 into hty. cbn [name_inductive_block].
    rewrite !norm_array, !map_map, hd, hty. f_equal.
    apply kv_map_ext_Forall. eapply Forall_impl; [exact hl|]. kvcbn. auto.
  - (* string literal *) cbn [name_inductive_block]. rewrite !norm_str. congruence.
Qed.

Lemma kv_mapi_rec_length {A B} (g : nat -> A -> B) l n : #|mapi_rec g l n| = #|l|.
Proof. induction l in n |- *; kvcbn; congruence. Qed.

Lemma kv_mapi_rec_norm (f g : nat -> context_decl -> context_decl) Γ n :
  (forall i d, map_decl norm_term (f i (g i d)) = map_decl norm_term d) ->
  map (map_decl norm_term) (mapi_rec f (mapi_rec g Γ n) n) = map (map_decl norm_term) Γ.
Proof. intros h. induction Γ in n |- *; kvcbn; [reflexivity|]. now rewrite h, IHΓ. Qed.

Lemma kv_norm_name_abstract_context base Γ :
  map_context norm_term (name_block_context kn ninds base u (abstract_block_context kn ninds base u Γ)) =
  map_context norm_term Γ.
Proof.
  unfold name_block_context, abstract_block_context, mapi, map_context.
  rewrite kv_mapi_rec_length. apply kv_mapi_rec_norm.
  intros i [na [b|] A]; unfold map_decl; kvcbn; now rewrite ?kv_norm_name_abstract.
Qed.

Lemma kv_abstract_block_context_length base Γ : #|abstract_block_context kn ninds base u Γ| = #|Γ|.
Proof. apply kv_mapi_rec_length. Qed.

Lemma kv_name_abstract_constructor npars c :
  map_cbody_terms norm_term (direct_name_constructor kn ninds npars u (direct_abstract_constructor kn ninds npars u c)) =
  map_cbody_terms norm_term c.
Proof.
  unfold map_cbody_terms, direct_name_constructor, direct_abstract_constructor.
  kvcbn.
  rewrite kv_norm_name_abstract_context, kv_abstract_block_context_length, kv_norm_name_abstract, !map_map.
  f_equal. apply kv_map_ext_Forall, Forall_forall. intros t _. apply kv_norm_name_abstract.
Qed.
End Naming.

(** *** Naming a normal form *)

(** Substituting the block for its variable is naming it. *)
Lemma kv_subst_name kn u t : forall d,
  subst [tInd (mkInd kn 0) u] d t = name_inductive_block kn 1 d u t.
Proof.
  apply (term_export_ind (fun t => forall d, subst [tInd (mkInd kn 0) u] d t =
    name_inductive_block kn 1 d u t)); clear t; intros; cbn [subst name_inductive_block]; try reflexivity.
  - destruct (Nat.leb_spec d n), (Nat.ltb_spec n d); try lia; [|reflexivity].
    destruct (Nat.ltb_spec n (d + 1)).
    + replace (n - d) with 0 by lia. reflexivity.
    + destruct (n - d) as [|j] eqn:e; [lia|]. cbn. now destruct j.
  - f_equal. apply kv_map_ext_Forall. eapply Forall_impl; [eassumption|]. auto.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H, H0, H1.
  - rewrite H. f_equal. apply kv_map_ext_Forall. eapply Forall_impl; [eassumption|]. auto.
  - unfold map_predicate. cbn -[subst name_inductive_block]. rewrite H0, H2. f_equal; [f_equal|].
    + apply kv_map_ext_Forall. eapply Forall_impl; [eassumption|]. auto.
    + destruct (pinvert p); [|reflexivity]. cbn in H1 |- *. f_equal. apply kv_map_ext_Forall.
      eapply Forall_impl; [eassumption|]. auto.
    + apply kv_map_ext_Forall. eapply Forall_impl; [exact H3|]. intros b hb. unfold map_branch. now rewrite hb.
  - now rewrite H.
  - f_equal. apply kv_map_ext_Forall. eapply Forall_impl; [eassumption|].
    intros [na ty b r] [hty hb]. unfold map_def. cbn in *. now rewrite hty, hb.
  - f_equal. apply kv_map_ext_Forall. eapply Forall_impl; [eassumption|].
    intros [na ty b r] [hty hb]. unfold map_def. cbn in *. now rewrite hty, hb.
  - rewrite H0, H1. f_equal. apply kv_map_ext_Forall. eapply Forall_impl; [eassumption|]. auto.
  - now rewrite H.
Qed.

(** The binders of [Δ], named, innermost first. *)
Fixpoint kv_name_binders kn u d (Δ : context) : context :=
  match Δ with
  | [] => []
  | x :: Δ => map_decl (name_inductive_block kn 1 (d + #|Δ|) u) x :: kv_name_binders kn u d Δ
  end.

Lemma kv_name_it_mk kn u d Δ t :
  name_inductive_block kn 1 d u (it_mkLambda_or_LetIn_T Δ t) =
  it_mkLambda_or_LetIn_T (kv_name_binders kn u d Δ) (name_inductive_block kn 1 (d + #|Δ|) u t).
Proof.
  induction Δ as [|x Δ ih] in t |- *; cbn [it_mkLambda_or_LetIn_T fold_left kv_name_binders List.length];
    [now rewrite Nat.add_0_r|].
  change (fold_left _ Δ ?t) with (it_mkLambda_or_LetIn_T Δ t). rewrite ih. f_equal.
  destruct x as [na [b|] A]; cbn; now replace (S (d + #|Δ|)) with (d + S #|Δ|) by lia.
Qed.

Lemma kv_ext_list_name_binders kn u d acc p Δ :
  ext_list_rec acc p (kv_name_binders kn u d Δ) = ext_list_rec acc p Δ.
Proof. induction Δ as [|[na [b|] A] Δ ih] in acc, p |- *; cbn; auto. Qed.

(** Naming commutes with the contraction of a node, up to the normal
    form: a contracted chain, named, contracts to the same head. *)
Lemma kv_norm_name_contract kn u d T :
  norm_term (name_inductive_block kn 1 d u (contract_node T)) = norm_term (name_inductive_block kn 1 d u T).
Proof.
  unfold contract_node. destruct (eta_head T) as [h|] eqn:e; [|reflexivity].
  assert (hh : is_head h = true) by exact (eta_head_is_head _ _ e).
  replace (name_inductive_block kn 1 d u h) with h by (destruct h; try discriminate; reflexivity).
  rewrite (norm_head h hh). rewrite <- (peel_binders_it_mk T). unfold eta_head in e.
  destruct (peel_binders T) as [Δ body]. cbn [fst snd].
  destruct Δ as [|x Δ0]; [discriminate|]. rewrite kv_name_it_mk.
  assert (hne : kv_name_binders kn u d (x :: Δ0) <> []) by discriminate.
  assert (hext : ext_list (kv_name_binders kn u d (x :: Δ0)) = ext_list (x :: Δ0))
    by apply kv_ext_list_name_binders.
  set (Δ := x :: Δ0) in *. set (Δn := kv_name_binders kn u d Δ) in *.
  destruct body; cbn [is_head andb] in e; try discriminate e.
  - destruct (is_head body && rels_eqb args (ext_list Δ)) eqn:e2; [|discriminate]. injection e as ->.
    apply andb_prop in e2 as [_ hr]. apply rels_eqb_eq in hr. subst args.
    cbn [name_inductive_block]. replace (name_inductive_block kn 1 (d + #|Δ|) u h) with h
      by (destruct h; try discriminate; reflexivity).
    replace (map (name_inductive_block kn 1 (d + #|Δ|) u) (ext_list Δ)) with (ext_list Δ).
    + rewrite <- hext. symmetry. exact (norm_eta Δn h hne hh).
    + symmetry. apply (map_id_IH _ (fun _ => true) (fun y => exists i, y = tRel i /\ i < #|Δ|)).
      * pose proof (ext_list_rels Δ) as hr. apply Forall_forall. intros y hy.
        destruct (proj1 (Forall_forall _ _) hr y hy) as (i & ->). exists i. split; [reflexivity|].
        exact (ext_list_bound Δ i hy).
      * intros y (i & -> & hi) _. cbn [name_inductive_block]. now rewrite (proj2 (Nat.ltb_lt i _)) by lia.
      * apply forallb_forall. now intros.
  - destruct (is_nil (ext_list Δ)) eqn:hn; [|discriminate]. injection e as <-. cbn [name_inductive_block].
    pose proof (norm_eta Δn _ hne hh) as he. rewrite hext in he. destruct (ext_list Δ); [|discriminate].
    exact (eq_sym he).
  - destruct (is_nil (ext_list Δ)) eqn:hn; [|discriminate]. injection e as <-. cbn [name_inductive_block].
    pose proof (norm_eta Δn _ hne hh) as he. rewrite hext in he. destruct (ext_list Δ); [|discriminate].
    exact (eq_sym he).
Qed.

(** Naming a normal form and normalising is normalising the named term. *)
Lemma kv_norm_name_norm kn u t : forall d,
  norm_term (name_inductive_block kn 1 d u (norm_term t)) = norm_term (name_inductive_block kn 1 d u t).
Proof.
  apply (term_export_ind (fun t => forall d, norm_term (name_inductive_block kn 1 d u (norm_term t)) =
    norm_term (name_inductive_block kn 1 d u t))); clear t; intros; try reflexivity.
  - (* evar *) rewrite norm_evar. cbn [name_inductive_block]. rewrite !norm_evar, !map_map. f_equal.
    apply kv_map_ext_Forall. eapply Forall_impl; [eassumption|]. auto.
  - (* cast *) rewrite norm_cast. cbn [name_inductive_block]. rewrite norm_cast. auto.
  - (* prod *) rewrite norm_prod. cbn [name_inductive_block]. rewrite !norm_prod. congruence.
  - (* lambda *) rewrite norm_lambda, kv_norm_name_contract. cbn [name_inductive_block]. rewrite !norm_lambda.
    congruence.
  - (* let *) rewrite norm_letin, kv_norm_name_contract. cbn [name_inductive_block]. rewrite !norm_letin.
    congruence.
  - (* application *) rename H into hf, H0 into hargs.
    rewrite norm_app, kv_name_mkApps, kv_norm_mkApps. cbn [name_inductive_block].
    rewrite kv_norm_mkApps, !map_map, hf. f_equal.
    apply kv_map_ext_Forall. eapply Forall_impl; [exact hargs|]. auto.
  - (* case *) rename H into hparams, H0 into hreturn, H2 into hc, H3 into hbrs.
    rewrite norm_case. cbn [name_inductive_block pcontext puinst pparams preturn pinvert bcontext bbody].
    rewrite !norm_case. cbn [puinst pparams pcontext preturn].
    rewrite hreturn, hc, !map_map. f_equal; [f_equal|].
    + apply kv_map_ext_Forall. eapply Forall_impl; [exact hparams|]. auto.
    + apply kv_map_ext_Forall. eapply Forall_impl; [exact hbrs|].
      intros b hb. unfold norm_branch. cbn [bcontext bbody]. now rewrite hb.
  - (* projection *) rewrite norm_proj. cbn [name_inductive_block]. rewrite !norm_proj. now rewrite H.
  - (* fixpoint *) rename H into hdefs. rewrite norm_fix. cbn [name_inductive_block].
    rewrite !norm_fix, !map_map, length_map. f_equal.
    apply kv_map_ext_Forall. eapply Forall_impl; [exact hdefs|].
    intros [na ty b r] [hty hb]; cbn -[norm_term] in *. unfold map_def; cbn -[norm_term]. now rewrite hty, hb.
  - (* cofixpoint *) rename H into hdefs. rewrite norm_cofix. cbn [name_inductive_block].
    rewrite !norm_cofix, !map_map, length_map. f_equal.
    apply kv_map_ext_Forall. eapply Forall_impl; [exact hdefs|].
    intros [na ty b r] [hty hb]; cbn -[norm_term] in *. unfold map_def; cbn -[norm_term]. now rewrite hty, hb.
  - (* array *) rename H into hl, H0 into hd, H1 into hty. rewrite norm_array. cbn [name_inductive_block].
    rewrite !norm_array, !map_map, hd, hty. f_equal.
    apply kv_map_ext_Forall. eapply Forall_impl; [exact hl|]. auto.
  - (* string literal *) rewrite norm_str. cbn [name_inductive_block]. rewrite !norm_str. now rewrite H.
Qed.

(** The constructors the checker returns, named, have the normal forms of
    the input's constructors, named. *)
Lemma kv_constructor_view_norm ds valid_instance kn ninds npars u c :
  map_cbody_terms norm_term
    (direct_name_constructor kn ninds npars u (kernel_constructor_view ds valid_instance kn ninds npars u c)) =
  map_cbody_terms norm_term (direct_name_constructor kn ninds npars u c).
Proof.
  unfold kernel_constructor_view. rewrite kv_name_abstract_constructor.
  unfold kernel_named_constructor_view, map_cbody_terms, template_direct_staged_view. kvcbn.
  rewrite norm_context_view, norm_cast_view, map_map. f_equal.
  apply kv_map_ext_Forall, Forall_forall. intros t _. apply norm_cast_view.
Qed.

(** ** Arities *)

Lemma kv_norm_products Γ Γ' t t' :
  map_context norm_term Γ = map_context norm_term Γ' -> norm_term t = norm_term t' ->
  norm_term (template_products Γ t) = norm_term (template_products Γ' t').
Proof.
  unfold map_context. induction Γ as [|d Γ ih] in Γ', t, t' |- *; destruct Γ' as [|d' Γ']; try discriminate.
  - intros _ e. exact e.
  - cbn [map]. intros e et. injection e as ena eb eA eΓ. cbn [template_products]. apply ih; [exact eΓ|].
    destruct d as [na [b|] A], d' as [na' [b'|] A']; cbn -[norm_term] in ena, eb, eA |- *;
      try discriminate; subst na'.
    + injection eb as eb. rewrite !norm_letin. congruence.
    + rewrite !norm_prod. congruence.
Qed.

(** ** Environments with named blocks *)

Definition kernel_name_body kn ninds npars u (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
     ind_type := b.(ind_type); ind_kelim := b.(ind_kelim);
     ind_ctors := map (direct_name_constructor kn ninds npars u) b.(ind_ctors);
     ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}.

(** Every constructor of a block with its references to the block named,
    at the block's own universe instance, as the checker names them. *)
Definition kernel_name_mib kn (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := m.(ind_finite); ind_npars := m.(ind_npars); ind_npars_rec := m.(ind_npars_rec); ind_params := m.(ind_params);
     ind_bodies := map (kernel_name_body kn #|m.(ind_bodies)| #|m.(ind_params)|
       (Instance.of_level_instance (abstract_instance m.(ind_universes)))) m.(ind_bodies);
     ind_universes := m.(ind_universes); ind_variance := m.(ind_variance) |}.

Definition kernel_name_decl kn (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl c => ConstantDecl c
  | InductiveDecl m => InductiveDecl (kernel_name_mib kn m)
  end.

Definition kernel_name_env (Σ : global_env) : global_env :=
  {| universes := Σ.(universes);
     declarations := map (fun kd => (kd.1, kernel_name_decl kd.1 kd.2)) Σ.(declarations);
     retroknowledge := Σ.(retroknowledge) |}.

Lemma kv_bodies_map ds valid_instance kn ninds npars u params count finite i g raws :
  kernel_bodies_view ds valid_instance kn ninds npars u params count finite i (map g raws) raws =
  mapi_rec (fun j r => kernel_body_view ds valid_instance kn ninds npars u params count finite j (g r) r) raws i.
Proof. induction raws as [|r raws ih] in i |- *; kvcbn; [reflexivity|]. now rewrite ih. Qed.

Lemma kv_map_mapi_Forall {A B C} (f : nat -> A -> B) (g : A -> C) (h : B -> C) l :
  Forall (fun x => forall i, h (f i x) = g x) l ->
  forall i, map h (mapi_rec f l i) = map g l.
Proof. induction 1; intros i; cbn [mapi_rec map]; [reflexivity|]. now rewrite H, IHForall. Qed.

Lemma kv_projection_metadata_norm ds vi kn N P u params indices finite i ctors r :
  map (map_pbody_terms norm_term)
    (direct_projection_metadata (template_direct_staged_view ds vi) kn N i u P params indices finite ctors r).(ind_projs) =
  map (map_pbody_terms norm_term) r.(ind_projs).
Proof.
  unfold direct_projection_metadata.
  destruct (direct_projections kn i P params indices (Some r.(ind_kelim)) finite
    (map (direct_name_constructor kn N #|params| u) ctors) r.(ind_projs)); [reflexivity|].
  change (map (map_pbody_terms norm_term)
    (map (direct_projection_view (template_direct_staged_view ds vi)) r.(ind_projs)) =
    map (map_pbody_terms norm_term) r.(ind_projs)).
  rewrite map_map.
  apply map_ext. intros p. unfold map_pbody_terms, direct_projection_view.
  cbn -[norm_term template_direct_staged_view]. f_equal. apply norm_cast_view.
Qed.

Lemma kv_constant_norm univs decls c :
  map_cst_terms norm_term (kernel_constant_view univs decls c) = map_cst_terms norm_term c.
Proof.
  unfold map_cst_terms, kernel_constant_view, direct_constant_view. kvcbn.
  rewrite norm_cast_view. destruct (cst_body c); kvcbn; [now rewrite norm_cast_view|reflexivity].
Qed.

Lemma kv_context_view_length declarations `{signatures : direct_signature_backend declarations}
    valid_instance Γ : #|direct_context_view declarations valid_instance Γ| = #|Γ|.
Proof. apply length_map. Qed.

Lemma kv_inductive_named_norm univs decls kn m :
  kernel_decl_ok (InductiveDecl m) ->
  map_mib_terms norm_term (kernel_name_mib kn (kernel_inductive_view univs decls kn m)) =
  map_mib_terms norm_term (kernel_name_mib kn m).
Proof.
  intros ok. kvcbn in ok.
  unfold kernel_inductive_view, kernel_signature_view, direct_finished_block, direct_arity_block,
    kernel_name_mib, map_mib_terms. kvcbn.
  rewrite kv_bodies_map, !mapi_rec_length, !length_map, !kv_context_view_length, norm_context_view, !map_map. f_equal.
  apply kv_map_mapi_Forall. eapply Forall_impl; [exact ok|]. intros b hb i.
  unfold kernel_name_body, kernel_body_view, map_ibody_terms, direct_arity_signature. kvcbn.
  rewrite norm_context_view, !map_map. f_equal.
  - unfold kernel_arity_ok in hb. rewrite hb. apply kv_norm_products.
    + apply norm_context_view.
    + apply kv_norm_products; [apply norm_context_view|reflexivity].
  - apply kv_map_ext_Forall, Forall_forall. intros c _. apply kv_constructor_view_norm.
  - apply kv_projection_metadata_norm.
Qed.

Lemma kv_decls_named_norm univs retro decls :
  Forall (fun kd => kernel_decl_ok kd.2) decls ->
  map (fun kd => (kd.1, map_decl_terms norm_term (kernel_name_decl kd.1 kd.2))) (kernel_decls_view univs retro decls) =
  map (fun kd => (kd.1, map_decl_terms norm_term (kernel_name_decl kd.1 kd.2))) decls.
Proof.
  induction 1 as [|[kn d] decls ok _ ih]; [reflexivity|]. cbn [kernel_decls_view map fst snd].
  rewrite ih. f_equal. f_equal. destruct d as [c|m]; cbn [kernel_decl_view kernel_name_decl map_decl_terms].
  - destruct (TemplateDirectEnvCheck.direct_registered_tags _ _); [|reflexivity]. cbn [kernel_name_decl map_decl_terms].
    now rewrite kv_constant_norm.
  - now rewrite kv_inductive_named_norm.
Qed.

(** The checked environment is the input, once the blocks are named, up
    to the normal form. *)
Theorem kernel_view_named_norm Σ :
  kernel_env_ok Σ -> norm_env (kernel_name_env (kernel_env_view Σ)) = norm_env (kernel_name_env Σ).
Proof.
  intros ok. unfold norm_env, map_env_terms, kernel_name_env, kernel_env_view. kvcbn.
  rewrite !map_map. kvcbn. f_equal. exact (kv_decls_named_norm _ _ _ ok).
Qed.

(** ** Plain inputs *)

Definition kernel_decl_eqb (d d' : context_decl) : bool :=
  eqb d.(decl_name) d'.(decl_name) &&
  match d.(decl_body), d'.(decl_body) with
  | Some b, Some b' => eqb b b'
  | None, None => true
  | _, _ => false
  end &&
  eqb d.(decl_type) d'.(decl_type).

Definition kernel_ctx_eqb : context -> context -> bool := forallb2 kernel_decl_eqb.

Definition kernel_ctor_eqb (c c' : constructor_body) : bool :=
  eqb c.(cstr_name) c'.(cstr_name) && kernel_ctx_eqb c.(cstr_args) c'.(cstr_args) &&
  forallb2 eqb c.(cstr_indices) c'.(cstr_indices) && eqb c.(cstr_type) c'.(cstr_type) &&
  Nat.eqb c.(cstr_arity) c'.(cstr_arity).

Definition kernel_projection_eqb (p p' : projection_body) : bool :=
  eqb p.(proj_name) p'.(proj_name) && eqb p.(proj_relevance) p'.(proj_relevance) &&
  eqb p.(proj_type) p'.(proj_type).

Lemma kernel_projections_eqb_eq ps ps' :
  forallb2 kernel_projection_eqb ps ps' = true -> ps = ps'.
Proof.
  induction ps as [|[n r t] ps ih] in ps' |- *;
    destruct ps' as [|[n' r' t'] ps']; cbn; try discriminate; [reflexivity|].
  intros h. apply andb_prop in h as [hp ht].
  unfold kernel_projection_eqb in hp; cbn in hp.
  apply andb_prop in hp as [hp hty]. apply andb_prop in hp as [hn hr].
  apply eqb_eq in hn, hr, hty. subst. f_equal. now apply ih.
Qed.

Definition kernel_body_types_eqb (b b' : one_inductive_body) : bool :=
  kernel_ctx_eqb b.(ind_indices) b'.(ind_indices) && eqb b.(ind_type) b'.(ind_type) &&
  forallb2 kernel_ctor_eqb b.(ind_ctors) b'.(ind_ctors) && forallb2 kernel_projection_eqb b.(ind_projs) b'.(ind_projs).

Definition kernel_decl_types_eqb (d d' : global_decl) : bool :=
  match d, d' with
  | ConstantDecl c, ConstantDecl c' => eqb c.(cst_type) c'.(cst_type)
  | InductiveDecl m, InductiveDecl m' =>
      kernel_ctx_eqb m.(ind_params) m'.(ind_params) && forallb2 kernel_body_types_eqb m.(ind_bodies) m'.(ind_bodies)
  | _, _ => false
  end.

Definition kernel_decl_ctors_eqb (d d' : global_decl) : bool :=
  match d, d' with
  | InductiveDecl m, InductiveDecl m' =>
      forallb2 (fun b b' => forallb2 kernel_ctor_eqb b.(ind_ctors) b'.(ind_ctors)) m.(ind_bodies) m'.(ind_bodies)
  | _, _ => true
  end.

(** [types_plain Σ]: the checker's view leaves every type of [Σ]
    unchanged: the type of every constant, and of every inductive block
    its parameters and, of every body, its indices, its arity, its
    constructors and its projection metadata.  [ctors_plain Σ]: the constructors.  Both are computed
    from [Σ] alone, without checking it. *)
Definition types_plain (Σ : global_env) : bool :=
  forallb2 (fun kd kd' => kernel_decl_types_eqb kd.2 kd'.2)
    (kernel_decls_view Σ.(universes) Σ.(retroknowledge) Σ.(declarations)) Σ.(declarations).

Definition ctors_plain (Σ : global_env) : bool :=
  forallb2 (fun kd kd' => kernel_decl_ctors_eqb kd.2 kd'.2)
    (kernel_decls_view Σ.(universes) Σ.(retroknowledge) Σ.(declarations)) Σ.(declarations).

Lemma kernel_forallb2_eqb {A} `{ReflectEq A} (l l' : list A) : forallb2 eqb l l' = true -> l = l'.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l' as [|a' l']; kvcbn; try discriminate; [reflexivity|].
  intros h. apply andb_prop in h as [ha hl]. apply eqb_eq in ha. subst. f_equal. now apply ih.
Qed.

Lemma kernel_ctx_eqb_eq Γ Γ' : kernel_ctx_eqb Γ Γ' = true -> Γ = Γ'.
Proof.
  unfold kernel_ctx_eqb.
  induction Γ as [|d Γ ih] in Γ' |- *; destruct Γ' as [|d' Γ']; kvcbn; try discriminate; [reflexivity|].
  intros h. apply andb_prop in h as [hd hΓ]. f_equal; [|now apply ih].
  destruct d as [na b A], d' as [na' b' A']. unfold kernel_decl_eqb in hd; kvcbn in hd.
  apply andb_prop in hd as [hd hA]. apply andb_prop in hd as [hna hb].
  apply eqb_eq in hna, hA. subst.
  destruct b as [b|], b' as [b'|]; try discriminate; [|reflexivity].
  apply eqb_eq in hb. now subst.
Qed.

Lemma kernel_ctor_eqb_eq c c' : kernel_ctor_eqb c c' = true -> c = c'.
Proof.
  destruct c as [n args idx ty ar], c' as [n' args' idx' ty' ar']. unfold kernel_ctor_eqb; kvcbn.
  intros h. apply andb_prop in h as [h har]. apply andb_prop in h as [h hty].
  apply andb_prop in h as [h hidx]. apply andb_prop in h as [hn hargs].
  apply eqb_eq in hn, hty. apply Nat.eqb_eq in har. apply kernel_ctx_eqb_eq in hargs.
  apply kernel_forallb2_eqb in hidx. subst. reflexivity.
Qed.

Lemma kernel_forallb2_ctor_eq l l' : forallb2 kernel_ctor_eqb l l' = true -> l = l'.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l' as [|a' l']; kvcbn; try discriminate; [reflexivity|].
  intros h. apply andb_prop in h as [ha hl]. f_equal; [now apply kernel_ctor_eqb_eq|now apply ih].
Qed.

(** What a plain input and the checked environment have in common:
    a constant's type, universes and relevance, and the whole of an
    inductive block. *)
Definition kernel_same_types (d d' : global_decl) : Prop :=
  match d, d' with
  | ConstantDecl c, ConstantDecl c' =>
      c'.(cst_type) = c.(cst_type) /\ c'.(cst_universes) = c.(cst_universes) /\
      c'.(cst_relevance) = c.(cst_relevance)
  | InductiveDecl m, InductiveDecl m' => m' = m
  | _, _ => False
  end.

(** [Σ'] has the declarations of [Σ], of the same names, in the same
    order, with the same types: [kernel_same_types]. *)
Definition kernel_plain_env (Σ Σ' : global_env) : Prop :=
  Σ'.(universes) = Σ.(universes) /\ Σ'.(retroknowledge) = Σ.(retroknowledge) /\
  Forall2 (fun kd kd' => kd'.1 = kd.1 /\ kernel_same_types kd.2 kd'.2) Σ.(declarations) Σ'.(declarations).

Lemma kv_bodies_plain ds vi kn N P u params count finite i g bs :
  (forall b, signature_name (g b) = ind_name b /\ signature_sort (g b) = ind_sort b /\
     signature_relevance (g b) = ind_relevance b) ->
  forallb2 kernel_body_types_eqb (mapi_rec (fun j r => kernel_body_view ds vi kn N P u params count finite j (g r) r) bs i) bs = true ->
  mapi_rec (fun j r => kernel_body_view ds vi kn N P u params count finite j (g r) r) bs i = bs.
Proof.
  intros hg. induction bs as [|b bs ih] in i |- *; [reflexivity|]. cbn [mapi_rec map forallb2]. intros h.
  apply andb_prop in h as [hb hbs]. f_equal; [|exact (ih _ hbs)].
  unfold kernel_body_types_eqb in hb. apply andb_prop in hb as [hb hprojs].
  apply andb_prop in hb as [hb hctors].
  apply andb_prop in hb as [hidx hty]. apply kernel_ctx_eqb_eq in hidx. apply eqb_eq in hty.
  apply kernel_projections_eqb_eq in hprojs.
  apply kernel_forallb2_ctor_eq in hctors. destruct (hg b) as (hn & hs & hr).
  revert hidx hty hctors hprojs. unfold kernel_body_view. kvcbn. intros hidx hty hctors hprojs.
  rewrite hprojs, hn, hs, hr, hidx, hty, hctors. destruct b; reflexivity.
Qed.

Lemma kv_plain_inductive univs decls kn m :
  kernel_decl_types_eqb (InductiveDecl (kernel_inductive_view univs decls kn m)) (InductiveDecl m) = true ->
  kernel_inductive_view univs decls kn m = m.
Proof.
  unfold kernel_decl_types_eqb. intros h. apply andb_prop in h as [hparams hbodies].
  revert hparams hbodies.
  unfold kernel_inductive_view, kernel_signature_view, direct_finished_block, direct_arity_block.
  kvcbn. rewrite kv_bodies_map. intros hparams%kernel_ctx_eqb_eq hbodies.
  destruct m as [fin np nr ps bs us var]; kvcbn in hparams; kvcbn in hbodies; kvcbn.
  f_equal; [exact hparams|]. eapply kv_bodies_plain; [|exact hbodies].
  intros b. repeat split.
Qed.


(** A plain input: the checked environment has its declarations, in
    order, of the same names and with the same types. *)
Theorem kernel_view_plain Σ : types_plain Σ = true -> kernel_plain_env Σ (kernel_env_view Σ).
Proof.
  unfold types_plain, kernel_plain_env, kernel_env_view. kvcbn. intros h. split; [reflexivity|]. split; [reflexivity|].
  revert h. generalize (universes Σ) as univs, (retroknowledge Σ) as retro. intros univs retro.
  induction (declarations Σ) as [|[kn d] decls ih]; cbn [kernel_decls_view forallb2]; [constructor|].
  intros h. apply andb_prop in h as [hd hdecls]. constructor; [|exact (ih hdecls)]. kvcbn. split; [reflexivity|].
  destruct d as [c|m]; cbn [kernel_decl_view kernel_same_types snd] in *.
  - destruct (TemplateDirectEnvCheck.direct_registered_tags _ _); [|repeat split].
    kvcbn in hd. apply eqb_eq in hd. unfold kernel_constant_view, direct_constant_view in *. cbn -[norm_term] in *.
    repeat split; assumption.
  - exact (kv_plain_inductive _ _ _ _ hd).
Qed.

Lemma kv_bodies_ctors_norm ds vi kn N P u count finite i decls vi' params bs :
  Forall (kernel_arity_ok params) bs ->
  forallb2 (fun b b' => forallb2 kernel_ctor_eqb b.(ind_ctors) b'.(ind_ctors))
    (mapi_rec (fun j r => kernel_body_view ds vi kn N P u
      (direct_context_view decls vi' params) count finite j (direct_arity_signature (direct_context_view decls vi' params)
        (direct_context_view decls vi' r.(ind_indices)) r) r) bs i) bs = true ->
  map (map_ibody_terms norm_term) (mapi_rec (fun j r => kernel_body_view ds vi kn N P u
      (direct_context_view decls vi' params) count finite j (direct_arity_signature (direct_context_view decls vi' params)
        (direct_context_view decls vi' r.(ind_indices)) r) r) bs i) =
  map (map_ibody_terms norm_term) bs.
Proof.
  intros ok. induction ok as [|b bs hb _ ih] in i |- *; [reflexivity|]. cbn [mapi_rec map forallb2]. intros h.
  apply andb_prop in h as [hctors hbs]. f_equal; [|exact (ih _ hbs)].
  apply kernel_forallb2_ctor_eq in hctors.
  unfold kernel_body_view, map_ibody_terms, direct_arity_signature in *. kvcbn in hctors. kvcbn.
  rewrite hctors, norm_context_view, kv_projection_metadata_norm. f_equal.
  unfold kernel_arity_ok in hb. rewrite hb. apply kv_norm_products.
  - apply norm_context_view.
  - apply kv_norm_products; [apply norm_context_view|reflexivity].
Qed.

Lemma kv_ctors_inductive_norm univs decls kn m :
  kernel_decl_ok (InductiveDecl m) ->
  kernel_decl_ctors_eqb (InductiveDecl (kernel_inductive_view univs decls kn m)) (InductiveDecl m) = true ->
  map_mib_terms norm_term (kernel_inductive_view univs decls kn m) = map_mib_terms norm_term m.
Proof.
  intros ok. kvcbn in ok. unfold kernel_decl_ctors_eqb.
  unfold kernel_inductive_view, kernel_signature_view, direct_finished_block, direct_arity_block, map_mib_terms.
  kvcbn. rewrite kv_bodies_map, norm_context_view. intros h. f_equal.
  eapply kv_bodies_ctors_norm; eassumption.
Qed.


(** An input whose constructors are plain: the checked environment is the
    input up to the normal form. *)
Theorem kernel_view_ctors_norm Σ :
  kernel_env_ok Σ -> ctors_plain Σ = true -> norm_env (kernel_env_view Σ) = norm_env Σ.
Proof.
  unfold kernel_env_ok, ctors_plain, norm_env, map_env_terms, kernel_env_view. kvcbn. intros ok h.
  f_equal. revert h. generalize (universes Σ) as univs, (retroknowledge Σ) as retro. intros univs retro.
  induction ok as [|[kn d] decls okd _ ih]; cbn [kernel_decls_view forallb2]; [reflexivity|].
  intros h. apply andb_prop in h as [hd hdecls]. cbn [map]. rewrite (ih hdecls). f_equal. f_equal.
  destruct d as [c|m]; cbn [kernel_decl_view map_decl_terms snd].
  - destruct (TemplateDirectEnvCheck.direct_registered_tags _ _); [|reflexivity]. cbn [map_decl_terms].
    now rewrite kv_constant_norm.
  - now rewrite kv_ctors_inductive_norm.
Qed.

Lemma kernel_types_ctors_plain Σ : types_plain Σ = true -> ctors_plain Σ = true.
Proof.
  unfold types_plain, ctors_plain. generalize (kernel_decls_view (universes Σ) (retroknowledge Σ) (declarations Σ)).
  induction (declarations Σ) as [|[kn d] decls ih]; intros [|[kn' d'] decls']; kvcbn; try discriminate; [reflexivity|].
  intros h. apply andb_prop in h as [hd hdecls]. rewrite (ih _ hdecls), andb_true_r.
  destruct d' as [c'|m'], d as [c|m]; try discriminate; [reflexivity|]. cbn -[norm_term] in *.
  apply andb_prop in hd as [_ hbodies]. revert hbodies.
  generalize (ind_bodies m') (ind_bodies m). intros bs' bs.
  induction bs' as [|b' bs' ihb] in bs |- *; destruct bs as [|b bs]; kvcbn; try discriminate; [reflexivity|].
  intros h. apply andb_prop in h as [hb hbs]. rewrite (ihb _ hbs), andb_true_r.
  unfold kernel_body_types_eqb in hb. apply andb_prop in hb as [hb _]. now apply andb_prop in hb as [_ ->].
Qed.

(** ** In terms of the erasure *)

Corollary kernel_view_named_erased Σ :
  kernel_env_ok Σ -> norm_template (kernel_name_env (kernel_env_view Σ)) = norm_template (kernel_name_env Σ).
Proof. intros ok. unfold norm_template. now rewrite kernel_view_named_norm. Qed.

Corollary kernel_view_ctors_erased Σ :
  exportable_env Σ = true -> exportable_env (kernel_env_view Σ) = true ->
  kernel_env_ok Σ -> ctors_plain Σ = true -> env_erased Σ (kernel_env_view Σ).
Proof.
  intros hΣ hv ok plain. apply norm_template_erased; [exact hΣ|exact hv|].
  unfold norm_template. now rewrite kernel_view_ctors_norm.
Qed.

(** ** Naming keeps a term exportable *)

Lemma kv_mkApps_tApp t l : isApp t = false -> l <> [] -> mkApps t l = tApp t l.
Proof. intros ht hl. destruct l as [|a l]; [congruence|]. destruct t; try discriminate; reflexivity. Qed.

Lemma kv_forallb_map (g : term -> bool) (h : term -> term) l :
  Forall (fun t => g t = true -> g (h t) = true) l -> forallb g l = true -> forallb g (map h l) = true.
Proof.
  induction 1 as [|t l ht _ ih]; [reflexivity|]. cbn [forallb map]. intros e.
  apply andb_prop in e as [e1 e2]. now rewrite ht, ih.
Qed.

Lemma kv_defs_exportable (f g : term -> term) mfix :
  Forall (fun d => (exportable d.(dtype) = true -> exportable (f d.(dtype)) = true) /\
    (exportable d.(dbody) = true -> exportable (g d.(dbody)) = true)) mfix ->
  forallb (fun d => exportable d.(dtype) && exportable d.(dbody)) mfix = true ->
  forallb (fun d => exportable d.(dtype) && exportable d.(dbody)) (map (map_def f g) mfix) = true.
Proof.
  induction 1 as [|d ds [hty hb] _ ih]; [reflexivity|]. cbn [map forallb]. intros e.
  apply andb_prop in e as [ed eds]. apply andb_prop in ed as [e1 e2].
  destruct d as [na ty b r]. cbn -[forallb map] in *. rewrite hty, hb by assumption. exact (ih eds).
Qed.

Section NamingExport.
Context (kn : kername) (ninds : nat) (u : Instance.t).
Local Abbreviation name := (name_inductive_block kn ninds).

Lemma kv_name_not_app k t : isApp t = false -> isApp (name k u t) = false.
Proof.
  destruct t; try discriminate; intros _; cbn [name_inductive_block isApp]; try reflexivity.
  destruct (Nat.ltb _ _); [reflexivity|]. destruct (Nat.ltb _ _); reflexivity.
Qed.

Lemma kv_name_exportable t k : exportable t = true -> exportable (name k u t) = true.
Proof.
  revert k.
  apply (term_export_ind (fun t => forall k, exportable t = true -> exportable (name k u t) = true)); clear t;
    intros; cbn [name_inductive_block exportable] in *; try discriminate; try reflexivity.
  - destruct (Nat.ltb _ _); [reflexivity|]. destruct (Nat.ltb _ _); reflexivity.
  - apply andb_prop in H1 as [h1 h2]. now rewrite H, H0.
  - apply andb_prop in H1 as [h1 h2]. now rewrite H, H0.
  - apply andb_prop in H1 as [h1 h2]. now rewrite H, H0.
  - apply andb_prop in H2 as [h h3]. apply andb_prop in h as [h1 h2]. now rewrite H, H0, H1.
  - (* application *) rename H into hf, H0 into hargs, H1 into e.
    apply andb_prop in e as [e eargs]. apply andb_prop in e as [e ef]. apply andb_prop in e as [eapp enil].
    destruct args as [|a args]; [discriminate|].
    apply negb_true_iff in eapp.
    rewrite kv_mkApps_tApp; [|now apply kv_name_not_app|discriminate].
    cbn [exportable]. rewrite kv_name_not_app, hf by assumption. cbn [negb is_nil map andb].
    apply (kv_forallb_map exportable (name k u) (a :: args)); [|exact eargs].
    eapply Forall_impl; [exact hargs|]. cbn. auto.
  - (* case *) rename H into hparams, H0 into hreturn, H1 into hinvert, H2 into hc, H3 into hbrs, H4 into e.
    cbn [pparams preturn pinvert puinst pcontext bbody] in *.
    apply andb_prop in e as [e ebrs]. apply andb_prop in e as [e ec]. apply andb_prop in e as [e einv].
    apply andb_prop in e as [eparams eret].
    rewrite (kv_forallb_map exportable _ _), hreturn, hc by
      (first [assumption | eapply Forall_impl; [exact hparams|]; cbn; auto]).
    cbn [andb].
    destruct (pinvert p) as [l|]; cbn [option_map option_Forall] in *.
    + rewrite (kv_forallb_map exportable _ _); [|eapply Forall_impl; [exact hinvert|]; cbn; auto|exact einv].
      cbn [andb]. clear -hbrs ebrs. induction hbrs as [|b brs hb _ ih]; [reflexivity|].
      cbn [map forallb bbody] in *. apply andb_prop in ebrs as [e1 e2]. now rewrite hb, ih.
    + cbn [andb]. clear -hbrs ebrs. induction hbrs as [|b brs hb _ ih]; [reflexivity|].
      cbn [map forallb bbody] in *. apply andb_prop in ebrs as [e1 e2]. now rewrite hb, ih.
  - (* projection *) auto.
  - (* fixpoint *) apply kv_defs_exportable; [|assumption].
    eapply Forall_impl; [eassumption|]. intros d [h1 h2]. split; auto.
  - (* cofixpoint *) apply kv_defs_exportable; [|assumption].
    eapply Forall_impl; [eassumption|]. intros d [h1 h2]. split; auto.
  - (* string literal *) auto.
Qed.

Lemma kv_mapi_rec_exportable (f : nat -> context_decl -> context_decl) Γ n :
  (forall i d, exportable_cdecl d = true -> exportable_cdecl (f i d) = true) ->
  forallb exportable_cdecl Γ = true -> forallb exportable_cdecl (mapi_rec f Γ n) = true.
Proof.
  intros hf. induction Γ as [|d Γ ih] in n |- *; [reflexivity|]. cbn [mapi_rec forallb].
  intros e. apply andb_prop in e as [e1 e2]. now rewrite hf, ih.
Qed.

Lemma kv_name_cdecl_exportable k d : exportable_cdecl d = true -> exportable_cdecl (map_decl (name k u) d) = true.
Proof.
  destruct d as [na [b|] A]; unfold exportable_cdecl, map_decl; cbn [decl_body decl_type option_map exportable_oterm].
  - intros e. apply andb_prop in e as [e1 e2]. now rewrite !kv_name_exportable.
  - intros e. now rewrite kv_name_exportable.
Qed.

Lemma kv_name_constructor_exportable npars c :
  exportable_cbody c = true -> exportable_cbody (direct_name_constructor kn ninds npars u c) = true.
Proof.
  unfold exportable_cbody, direct_name_constructor. cbn [cstr_args cstr_indices cstr_type].
  intros e. apply andb_prop in e as [e ety]. apply andb_prop in e as [eargs eidx].
  rewrite kv_name_exportable by exact ety.
  rewrite (kv_forallb_map exportable _ _); [|apply Forall_forall; intros; now apply kv_name_exportable|exact eidx].
  unfold exportable_ctx, name_block_context, mapi. now rewrite kv_mapi_rec_exportable by auto using kv_name_cdecl_exportable.
Qed.
End NamingExport.

Lemma kv_forallb_map_gen {A B} (g : B -> bool) (g' : A -> bool) (h : A -> B) l :
  (forall a, g' a = true -> g (h a) = true) -> forallb g' l = true -> forallb g (map h l) = true.
Proof.
  intros hh. induction l as [|a l ih]; [reflexivity|]. cbn [forallb map]. intros e.
  apply andb_prop in e as [e1 e2]. now rewrite hh, ih.
Qed.

Lemma kernel_name_env_exportable Σ : exportable_env Σ = true -> exportable_env (kernel_name_env Σ) = true.
Proof.
  unfold exportable_env, kernel_name_env. cbn [declarations].
  apply kv_forallb_map_gen. intros [kn [c|m]]; cbn [snd kernel_name_decl]; [auto|].
  unfold exportable_decl, kernel_name_mib. cbn [ind_params ind_bodies].
  intros e. apply andb_prop in e as [eparams ebodies]. rewrite eparams. cbn [andb].
  revert ebodies. apply kv_forallb_map_gen. intros b.
  unfold exportable_ibody, kernel_name_body. cbn [ind_indices ind_type ind_ctors ind_projs].
  intros e. apply andb_prop in e as [e eprojs]. apply andb_prop in e as [e ectors].
  rewrite e, eprojs. cbn [andb]. rewrite andb_true_r.
  revert ectors. apply kv_forallb_map_gen. intros c. apply kv_name_constructor_exportable.
Qed.

(** The checked environment is the input up to the erasure, once the
    references of constructors to their blocks are named. *)
Corollary kernel_view_named_env_erased Σ :
  exportable_env Σ = true -> exportable_env (kernel_env_view Σ) = true ->
  kernel_env_ok Σ -> env_erased (kernel_name_env Σ) (kernel_name_env (kernel_env_view Σ)).
Proof.
  intros hΣ hv ok. apply norm_template_erased; [now apply kernel_name_env_exportable..|].
  symmetry. now apply kernel_view_named_erased.
Qed.
