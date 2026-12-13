From MetaRocq.Export Require LeanImport.
(* Distributed under the terms of the MIT license. *)
(** * The proved round trip of the Lean dialect

    (R2) [lean_roundtrip_proved]: on an admissible Lean export
    ([LeanAdmissible.lean_admissible], a property of the input alone),
    the read-back of the environment the checker returns
    ([LeanBack.back_lean]) is the normal form of the input
    ([LeanNorm.norm_lean]).

    The proof: the checker returns [kernel_env_view raw]
    ([run_template_nested_kernel_environment_view], R1).  [raw] is what a run
    of the translation pushes ([LeanTranslateRun.run_import]: each
    declaration of the input at sort mask 0 and at every mask at which it
    is referred to, once, with its translated terms up to relevances and
    with the forms of their projections, every reference being to a
    declaration pushed).  The view of a constant has the normal form of
    the constant ([kv_constant_norm]); the view of an inductive block has
    the normal form of the block but for its constructors
    ([kv_inductive_named_norm]), whose types, viewed, abstracted and
    normalised, have, with the block in place of its variable as
    [LeanBack.back_ctor] reads them, the normal form of the input
    ([norm_named_view]: naming commutes with the normal form,
    [kv_norm_name_norm], and undoes the abstraction), parameter by
    parameter ([view_prods]); a
    recursor is a constant, whose body reads back to its rules
    ([LeanReadback.back_entry_rec]), and so are the certificate of a
    constructor's parameters and the certificate of a quotient primitive;
    the quotient primitives are the fixed constants
    ([LeanReadback.qconst_ok]).
    These declarations read back to the normal form of the input
    ([LeanReadback.back_lean_core]): at mask 0 as the declarations of the
    result, at other masks as the input's declarations in normal form at
    that mask. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment
  TemplateNestedKernel TemplateKernelView TemplateKernelViewErase TemplateStaged
  TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckApplication
  TemplateDirectCheckEliminations TemplateConversion TemplateIndCheck TemplateDirectConstructorCheck
  TemplateDirectArityCheck TemplateDirectInductive
  TemplateDirectDeclarationCheck.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require TemplateExportSupport.
From MetaRocq.Export Require ExportJsonEnv TemplateContract LeanAst LeanQuotient LeanTranslate LeanNorm
  LeanBack LeanTranslateRun LeanReadbackTerm LeanReadbackRec LeanReadbackCtor LeanReadback LeanAdmissible.
From Partial Require Import Util Partial.
From MetaRocq.Export Require TemplateErase.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Import TemplateContract(norm_term, norm_template, map_decl_terms, norm_env, map_env_terms, map_cst_terms,
  map_mib_terms, map_ibody_terms, map_cbody_terms, is_head, contract_node, contract_node_cases, map_id_IH).
Import TemplateErase(norm_prod, norm_lambda, norm_letin, norm_app, norm_head).
Import LeanAst(lfile, quot_kind(..)).
Import LeanTranslate(import_result(..), import_lean, xdecl(..), xconst(..), xquot(..), xq_kind, xq_name,
  xq_univs, xq_type, istate(..)).
Import LeanQuotient(kn).
Import LeanNorm(norm_lean).
Import LeanBack(back_lean).
Import LeanTranslateRun(run_import, sks_empty_wf, import_lean_ok, good_const, Inv, plainb).
Import LeanReadback(back_lean_core, normed_const).
Import LeanReadbackTerm(pclosed).
Import LeanAdmissible(lean_admissible, lean_admissible_spec).

Set Default Goal Selector "!".

(** ** Contexts of assumptions *)

Definition vass_ctx (Γ : Ast.Env.context) : Prop := Forall (fun d => TemplateBasicAst.decl_body d = None) Γ.

(** ** The normal form of a constructor type, viewed and abstracted *)

Lemma ta_binder Δ t : Δ <> [] ->
  (exists na A b, template_abstract Δ t = Ast.tLambda na A b) \/
  (exists na v A b, template_abstract Δ t = Ast.tLetIn na v A b).
Proof.
  revert t. induction Δ as [|d Δ ih]; intros t hne; [congruence|]. cbn [template_abstract].
  destruct Δ as [|d' Δ'].
  - cbn [template_abstract].
    destruct (TemplateBasicAst.decl_body d); [right; now do 4 eexists|left; now do 3 eexists].
  - apply ih. discriminate.
Qed.

(** ** Naming and abstracting a closed term *)

Lemma name_closed kn n u t d : plainb t = true -> pclosed d t = true -> name_inductive_block kn n d u t = t.
Proof.
  intros hp. revert t hp d. apply (LeanReadbackTerm.plain_ind (fun t => forall d, pclosed d t = true ->
    name_inductive_block kn n d u t = t)); try (intros; reflexivity).
  - intros i d h. cbn in h |- *. now rewrite h.
  - intros f xs hf hxs _ _ ihf ihxs d h. cbn [pclosed] in h. apply andb_prop in h as [h1 h2].
    cbn [name_inductive_block]. rewrite (ihf d h1).
    replace (map (name_inductive_block kn n d u) xs) with xs;
      [exact (LeanTranslateRun.app_not_app f xs hf hxs)|].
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

Section NormView.
Context (D : Ast.Env.global_declarations) `{sig : direct_signature_backend D}
  (vi : universes_decl -> Instance.t -> bool) (k : kername) (u : Instance.t).

Local Abbreviation V := (direct_cast_view D vi).
Local Abbreviation abs := (abstract_inductive_block k 1).

Lemma global_head_shape h v A : direct_global_head D vi h = Some (v, A) ->
  exists Δ, v = template_abstract Δ (Ast.mkApps h (template_context_arguments Δ 0)).
Proof.
  destruct h; cbn [direct_global_head]; try discriminate.
  - destruct (@direct_signature_lookup D sig _) as [[md id]|]; [|discriminate].
    destruct (vi _ _); [|discriminate]. unfold direct_signature_head. intros [= <- _]. now eexists.
  - destruct (template_constructor D _ _) as [[md cd]|]; [|discriminate].
    destruct (vi _ _); [|discriminate]. unfold direct_constructor_head. intros [= <- _]. now eexists.
Qed.

(** A constructor type, viewed, abstracted and normalised, with the
    block in place of its variable ([LeanBack.back_ctor]), has the
    normal form of the type. *)
Lemma norm_named_view d t :
  norm_term (Ast.subst [Ast.tInd (LeanQuotient.ind k) u] d (norm_term (abs d u (V t)))) = norm_term t.
Proof. unfold LeanQuotient.ind. now rewrite kv_subst_name, kv_norm_name_norm, kv_norm_name_abstract, norm_cast_view. Qed.

(** *** Indices: variables stay variables *)

Definition top_ok (t : Ast.term) : Prop :=
  match t with Ast.tCast _ _ _ => False | Ast.tApp _ [] => False | _ => True end.

Lemma mkApps_cons_rel j g y ys : LeanTranslate.is_rel j (Ast.mkApps g (y :: ys)) = false /\
  top_ok (Ast.mkApps g (y :: ys)).
Proof. destruct g; cbn; split; try reflexivity; try exact I; now destruct args. Qed.

Lemma rel_binder j t :
  ((exists na A b, t = Ast.tLambda na A b) \/ (exists na v A b, t = Ast.tLetIn na v A b)) ->
  LeanTranslate.is_rel j t = false /\ top_ok t.
Proof. intros [(na & A & b & ->)|(na & v & A & b & ->)]; split; first [reflexivity|exact I]. Qed.

Lemma rel_norm j s : top_ok s -> LeanTranslate.is_rel j (norm_term s) = LeanTranslate.is_rel j s.
Proof.
  destruct s; intros hs; try reflexivity; try contradiction.
  - rewrite norm_lambda.
    destruct (contract_node_cases (Ast.tLambda na (norm_term s1) (norm_term s2))) as [e|e];
      rewrite ?e; [reflexivity|]. destruct contract_node; try discriminate e; reflexivity.
  - rewrite norm_letin.
    destruct (contract_node_cases (Ast.tLetIn na (norm_term s1) (norm_term s2) (norm_term s3)))
      as [e|e]; rewrite ?e; [reflexivity|]. destruct contract_node; try discriminate e; reflexivity.
  - destruct args as [|y ys]; [contradiction|]. rewrite norm_app. cbn [map].
    exact (proj1 (mkApps_cons_rel _ _ _ _)).
Qed.

Lemma rel_abs j d s : j < d -> top_ok s ->
  LeanTranslate.is_rel j (abs d u s) = LeanTranslate.is_rel j s /\ top_ok (abs d u s).
Proof.
  intros hj. destruct s; intros hs; try contradiction; cbn [abstract_inductive_block]; try (split;
    [reflexivity|exact I]).
  - cbn [LeanTranslate.is_rel]. split; [|exact I]. destruct (Nat.leb_spec d n).
    + destruct (Nat.eqb_spec (1 + n) j), (Nat.eqb_spec n j); try reflexivity; lia.
    + reflexivity.
  - destruct args as [|y ys]; [contradiction|]. cbn [map]. exact (mkApps_cons_rel _ _ _ _).
  - destruct (_ && _ && _); (split; [cbn|exact I]); [apply Nat.eqb_neq; lia|reflexivity].
Qed.

Lemma rel_view j s : top_ok s -> LeanTranslate.is_rel j (V s) = LeanTranslate.is_rel j s /\ top_ok (V s).
Proof.
  assert (hhead : forall h, is_head h = true ->
    LeanTranslate.is_rel j (direct_global_checked_view D vi h) = false /\
    top_ok (direct_global_checked_view D vi h)).
  { intros h hh. unfold direct_global_checked_view, direct_global_view.
    destruct direct_saturated; [destruct h; try discriminate; split; first [reflexivity|exact I]|].
    destruct (direct_global_head D vi h) as [[v A]|] eqn:hg; [|destruct h; try discriminate; split;
      first [reflexivity|exact I]].
    destruct (global_head_shape h v A hg) as (Δ & ->). destruct Δ as [|x Δ].
    - cbn. destruct h; try discriminate; split; first [reflexivity|exact I].
    - apply rel_binder, ta_binder. discriminate. }
  destruct s; intros hs; try contradiction; cbn [direct_cast_view]; try (split; [reflexivity|exact I]).
  - destruct (Ast.isApp s); [split; [reflexivity|exact hs]|]. destruct args as [|y ys]; [contradiction|].
    cbn [map]. exact (mkApps_cons_rel j _ _ _).
  - exact (hhead (Ast.tInd _ _) eq_refl).
  - exact (hhead (Ast.tConstruct _ _ _) eq_refl).
Qed.

Lemma rel_name j d s : j < d -> top_ok s ->
  LeanTranslate.is_rel j (name_inductive_block k 1 d u s) = LeanTranslate.is_rel j s /\
  top_ok (name_inductive_block k 1 d u s).
Proof.
  intros hj. destruct s; intros hs; try contradiction; cbn [name_inductive_block]; try (split;
    [reflexivity|exact I]).
  - destruct (Nat.ltb_spec n d); [split; [reflexivity|exact I]|].
    destruct (Nat.ltb_spec n (d + 1)); split; try exact I; cbn.
    + symmetry. apply Nat.eqb_neq. lia.
    + destruct (Nat.eqb_spec (n - 1) j), (Nat.eqb_spec n j); try reflexivity; lia.
  - destruct args as [|y ys]; [contradiction|]. cbn [map]. exact (mkApps_cons_rel _ _ _ _).
Qed.

(** An index of a constructor, named, viewed, abstracted and normalised,
    is the variable [j] if and only if it was. *)
Lemma rel_index j d a : j < d -> plainb a = true ->
  LeanTranslate.is_rel j (norm_term (abs d u (V (name_inductive_block k 1 d u a)))) = LeanTranslate.is_rel
    j a.
Proof.
  intros hj hp. assert (ha : top_ok a).
  { destruct a; cbn [plainb] in hp; try discriminate hp; try exact I. destruct args; [|exact I].
    cbn in hp. rewrite andb_false_r, andb_false_l in hp. discriminate hp. }
  destruct (rel_name j d a hj ha) as [e1 t1]. destruct (rel_view j _ t1) as [e2 t2].
  destruct (rel_abs j d _ hj t2) as [e3 t3]. now rewrite (rel_norm j _ t3), e3, e2, e1.
Qed.

(** *** Products: the view keeps them *)

Definition is_prod (t : Ast.term) : bool := match t with Ast.tProd _ _ _ => true | _ => false end.

Lemma mkApps_cons_prod g y ys : is_prod (Ast.mkApps g (y :: ys)) = false /\ top_ok (Ast.mkApps g (y :: ys)).
Proof. destruct g; cbn; split; try reflexivity; try exact I; now destruct args. Qed.

Lemma prod_norm s : top_ok s -> is_prod (norm_term s) = is_prod s.
Proof.
  destruct s; intros hs; try reflexivity; try contradiction.
  - rewrite norm_lambda.
    destruct (contract_node_cases (Ast.tLambda na (norm_term s1) (norm_term s2))) as [e|e];
      rewrite ?e; [reflexivity|]. destruct contract_node; try discriminate e; reflexivity.
  - rewrite norm_letin.
    destruct (contract_node_cases (Ast.tLetIn na (norm_term s1) (norm_term s2) (norm_term s3)))
      as [e|e]; rewrite ?e; [reflexivity|]. destruct contract_node; try discriminate e; reflexivity.
  - destruct args as [|y ys]; [contradiction|]. rewrite norm_app. cbn [map].
    exact (proj1 (mkApps_cons_prod _ _ _)).
Qed.

Lemma prod_abs d s : top_ok s -> is_prod (abs d u s) = is_prod s /\ top_ok (abs d u s).
Proof.
  destruct s; intros hs; try contradiction; cbn [abstract_inductive_block]; try (split; [reflexivity|exact I]).
  - destruct args as [|y ys]; [contradiction|]. cbn [map]. exact (mkApps_cons_prod _ _ _).
  - destruct (_ && _ && _); split; first [reflexivity|exact I].
Qed.

Lemma prod_view s : top_ok s -> is_prod (V s) = is_prod s /\ top_ok (V s).
Proof.
  assert (hhead : forall h, is_head h = true ->
    is_prod (direct_global_checked_view D vi h) = false /\ top_ok (direct_global_checked_view D vi h)).
  { intros h hh. unfold direct_global_checked_view, direct_global_view.
    destruct direct_saturated; [destruct h; try discriminate; split; first [reflexivity|exact I]|].
    destruct (direct_global_head D vi h) as [[v A]|] eqn:hg; [|destruct h; try discriminate; split;
      first [reflexivity|exact I]].
    destruct (global_head_shape h v A hg) as (Δ & ->). destruct Δ as [|x Δ].
    - cbn. destruct h; try discriminate; split; first [reflexivity|exact I].
    - destruct (ta_binder (x :: Δ) (Ast.mkApps h (template_context_arguments (x :: Δ) 0)) ltac:(discriminate))
        as [(na & A' & b & ->)|(na & v' & A' & b & ->)]; split; first [reflexivity|exact I]. }
  destruct s; intros hs; try contradiction; cbn [direct_cast_view]; try (split; [reflexivity|exact I]).
  - destruct (Ast.isApp s); [split; [reflexivity|exact hs]|]. destruct args as [|y ys]; [contradiction|].
    cbn [map]. exact (mkApps_cons_prod _ _ _).
  - exact (hhead (Ast.tInd _ _) eq_refl).
  - exact (hhead (Ast.tConstruct _ _ _) eq_refl).
Qed.

Lemma noprod_view d t : plainb t = true -> is_prod t = false ->
  fst (LeanQuotient.products (norm_term (abs d u (V t)))) = [].
Proof.
  intros hp hn. assert (ht : top_ok t).
  { destruct t; cbn [plainb] in hp; try discriminate hp; try exact I. destruct args; [|exact I].
    cbn in hp. rewrite andb_false_r, andb_false_l in hp. discriminate hp. }
  destruct (prod_view _ ht) as [e1 h1]. destruct (prod_abs d _ h1) as [e2 h2].
  pose proof (prod_norm _ h2) as e3. rewrite e2, e1, hn in e3.
  destruct (norm_term _); try discriminate e3; reflexivity.
Qed.

(** A constructor type, viewed, abstracted and normalised, has as many
    products as the type. *)
Lemma products_view d t : plainb t = true ->
  #|fst (LeanQuotient.products (norm_term (abs d u (V t))))| = #|fst (LeanQuotient.products t)|.
Proof.
  induction t in d |- *; intros hp; try (rewrite noprod_view by first [exact hp|reflexivity]; reflexivity).
  cbn [plainb] in hp. apply andb_prop in hp as [_ hp]. cbn [direct_cast_view abstract_inductive_block].
  rewrite norm_prod. cbn [LeanQuotient.products]. specialize (IHt2 (S d) hp).
  destruct (LeanQuotient.products (norm_term (abs (S d) u (V t2)))), (LeanQuotient.products t2).
  cbn in *. now rewrite IHt2.
Qed.

(** *** Parameters *)

(** The types of [Q], named, viewed, abstracted and normalised at
    increasing depths from [d]. *)
Fixpoint view_ctx (d : nat) (Q : Ast.Env.context) : Ast.Env.context :=
  match Q with
  | [] => []
  | q :: Q => Ast.Env.vass (TemplateBasicAst.decl_name q)
      (norm_term (abs d u (V (name_inductive_block k 1 d u (TemplateBasicAst.decl_type q))))) :: view_ctx
        (S d) Q
  end.

Lemma view_prods Q v d : norm_term (abs d u (V (name_inductive_block k 1 d u (LeanQuotient.prods Q v)))) =
  LeanQuotient.prods (view_ctx d Q) (norm_term (abs (d + #|Q|) u (V (name_inductive_block k 1 (d + #|Q|) u
    v)))).
Proof.
  induction Q as [|q Q ih] in d |- *; cbn [LeanQuotient.prods fold_right view_ctx List.length];
    [now rewrite Nat.add_0_r|].
  fold (LeanQuotient.prods Q v). cbn [name_inductive_block direct_cast_view abstract_inductive_block].
  rewrite norm_prod, ih. fold (LeanQuotient.prods (view_ctx (S d) Q)
    (norm_term (abs (S d + #|Q|) u (V (name_inductive_block k 1 (S d + #|Q|) u v))))).
  now replace (S d + #|Q|) with (d + S #|Q|) by lia.
Qed.

Lemma view_ctx_names d Q : map TemplateBasicAst.decl_name (view_ctx d Q) = map TemplateBasicAst.decl_name Q.
Proof. induction Q as [|q Q ih] in d |- *; [reflexivity|]. cbn. now rewrite ih. Qed.

(** The parameters, named again, have the normal forms of the input's. *)
Lemma view_ctx_named d Q : Forall (fun q => plainb (TemplateBasicAst.decl_type q) = true) Q ->
  LeanReadbackCtor.pclosed_ctx d Q = true ->
  LeanReadbackCtor.named_ctx (Ast.tInd (LeanQuotient.ind k) u) d (view_ctx d Q) =
  map (LeanReadbackTerm.vass_map norm_term) Q.
Proof.
  intros h. induction h as [|q Q hp _ ih] in d |- *; [reflexivity|]. cbn [LeanReadbackCtor.pclosed_ctx].
  intros hc. apply andb_prop in hc as [hc1 hc2]. cbn [view_ctx map LeanReadbackCtor.named_ctx].
  rewrite (ih (S d) hc2). f_equal. unfold LeanReadbackTerm.vass_map. cbn [TemplateBasicAst.decl_type
    TemplateBasicAst.decl_name Ast.Env.vass]. f_equal. rewrite name_closed by assumption.
  apply norm_named_view.
Qed.

End NormView.

Lemma mapi_lvar (names : list name) k :
  map Universe.of_level (mapi_rec (fun i _ => Level.lvar i) names k) =
  map (fun i => Universe.of_level (Level.lvar i)) (seq k #|names|).
Proof. induction names as [|n names ih] in k |- *; [reflexivity|]. cbn. f_equal. apply ih. Qed.

Lemma own_instance_eq names cs :
  Instance.of_level_instance (abstract_instance (Polymorphic_ctx (names, cs))) =
  LeanBack.own_instance_of (Polymorphic_ctx (names, cs)).
Proof.
  cbn. unfold Instance.of_level_instance, mapi. apply mapi_lvar.
Qed.


(** ** The declarations of the view *)

Lemma kdv_struct univs R L k dv : In (k, dv) (kernel_decls_view univs R L) ->
  exists L1 d0 L2, L = L1 ++ (k, d0) :: L2 /\ dv = kernel_decl_view univs R (kernel_decls_view univs R L2) k d0.
Proof.
  induction L as [|[k' d'] L ih]; cbn [kernel_decls_view]; [intros []|]. intros [[= -> <-]|hin].
  - now exists [], d', L.
  - destruct (ih hin) as (L1 & d0 & L2 & -> & ->). now exists ((k', d') :: L1), d0, L2.
Qed.

Lemma name_block_context_length kn ninds base u Γ : #|name_block_context kn ninds base u Γ| = #|Γ|.
Proof. unfold name_block_context, mapi. apply mapi_rec_length. Qed.

(** ** The view of the translated declarations *)

Lemma plain_indices t : plainb t = true ->
  Forall (fun a => plainb a = true) (snd (LeanQuotient.deapp (snd (LeanQuotient.products t)))).
Proof.
  induction t; intros hp; cbn [LeanQuotient.products fst snd LeanQuotient.deapp]; try (now constructor);
    cbn [plainb] in hp; try discriminate hp.
  - apply andb_prop in hp as [_ hp]. specialize (IHt2 hp). destruct (LeanQuotient.products t2). exact IHt2.
  - rewrite !andb_true_iff in hp. destruct hp as [[[h1 _] _] h4].
    destruct t; try discriminate h1; cbn [LeanQuotient.deapp snd List.app];
      now apply LeanTranslateRun.forallb_Forall_iff.
Qed.

Section Assemble.
Variable ds : list xdecl.
Hypothesis Hds : forall d, In d ds -> LeanTranslateRun.decl_shape d.
Hypothesis Hnames : NoDup (map LeanTranslate.name_key (LeanNorm.all_names ds)).

(** The declarations the translation pushes ([LeanTranslateRun.Inv]). *)
Definition pushed (L : Ast.Env.global_declarations) (k : kername) (d : Ast.Env.global_decl) : Prop :=
  (exists c mk, In (XDConst c) ds /\ k = kn (LeanTranslate.xc_name c) mk /\ good_const ds c mk d) \/
  (exists i mk, In (XDInd i) ds /\ k = kn (LeanTranslate.xi_name i) mk /\
     LeanTranslateRun.good_ind ds (fun c => In (LeanTranslate.ctor_params_name (LeanTranslate.xk_name c) mk)
       (map fst L)) i mk d) \/
  (exists i r mk, LeanTranslateRun.rec_in ds i r /\ k = LeanQuotient.kn_rec (LeanTranslate.xrec_name r) mk /\
     LeanTranslateRun.good_rec ds i r mk d) \/
  (exists i c mk, In (XDInd i) ds /\ In c (LeanTranslate.xi_ctors i) /\
     k = LeanTranslate.ctor_params_name (LeanTranslate.xk_name c) mk /\
     LeanTranslateRun.good_cert ds i c mk d /\
     In (kn (LeanTranslate.xi_name i) mk) (map fst L)) \/
  (exists q mk, In (XDQuot q) ds /\ k = kn (xq_name q) mk /\ LeanTranslateRun.good_qprim q mk d /\
     In (LeanBack.quot_cert_of k) (map fst L)) \/
  (exists q mk, In (XDQuot q) ds /\ k = LeanBack.quot_cert_of (kn (xq_name q) mk) /\
     LeanTranslateRun.good_qcert ds q mk d /\ In (kn (xq_name q) mk) (map fst L)).

Variable univs : ContextSet.t.
Variable L : Ast.Env.global_declarations.
Hypothesis HL : forall k d, In (k, d) L -> pushed L k d.
Hypothesis HLrefs : forall k d, In (k, d) L -> ~ LeanTranslateRun.prim_key ds k ->
  forall k', In k' (LeanTranslateRun.decl_refs d) -> In k' (map fst L).
Variable Nn : Ast.Env.global_env.
Hypothesis HNn : map fst (Ast.Env.declarations Nn) = map fst L.

Lemma vass_ctx_app Γ Δ : vass_ctx Γ -> vass_ctx Δ -> vass_ctx (Γ ++ Δ).
Proof. intros h1 h2. exact (LeanTranslateRun.Forall_app_intro _ _ _ h1 h2). Qed.

Lemma refs_pres k d : In (k, d) L -> ~ LeanTranslateRun.prim_key ds k ->
  Forall (fun k' => In k' (map fst (Ast.Env.declarations Nn))) (LeanTranslateRun.decl_refs d).
Proof. intros hin hnp. apply Forall_forall. intros k' hk'. rewrite HNn.
  exact (HLrefs k d hin hnp k' hk'). Qed.

(** Only quotient primitives have keys of quotient primitives. *)
Lemma not_prim_kn d mk : In d ds -> (forall q, d <> XDQuot q) ->
  ~ LeanTranslateRun.prim_key ds (kn (LeanNorm.xdecl_name d) mk).
Proof.
  intros hd hnq (q & m & hq & e). apply LeanTranslateRun.kn_inj in e as [e _]. apply (hnq q).
  apply (LeanTranslateRun.quot_decl ds Hnames q d hq hd). now rewrite e.
Qed.

Lemma not_prim_other k : (forall n m, k <> kn n m) -> ~ LeanTranslateRun.prim_key ds k.
Proof. intros h (q & m & _ & e). exact (h _ _ e). Qed.

Lemma normed_view_ind R L1 L2 i mk m :
  L = L1 ++ (kn (LeanTranslate.xi_name i) mk, Ast.Env.InductiveDecl m) :: L2 -> In (XDInd i) ds ->
  LeanTranslateRun.good_ind ds (fun c => In (LeanTranslate.ctor_params_name (LeanTranslate.xk_name c) mk)
    (map fst L)) i mk (Ast.Env.InductiveDecl m) -> kernel_decl_ok (Ast.Env.InductiveDecl m) ->
  LeanReadback.normed_ind ds Nn i mk (ExportJsonEnv.canon_decl (map_decl_terms norm_term
    (Ast.Env.InductiveDecl (kernel_inductive_view univs (kernel_decls_view univs R L2) (kn
      (LeanTranslate.xi_name i) mk) m)))).
Proof.
  intros eL hi hg hok.
  assert (hincl : incl L2 L) by (intros x hx; rewrite eL; apply in_app_iff; right; now right).
  assert (hin : In (kn (LeanTranslate.xi_name i) mk, Ast.Env.InductiveDecl m) L) by (rewrite eL;
    apply in_app_iff;
    right; now left).
  pose proof hg as (_ & env & uctx & hu & m0 & b & [= <-] & hfin & hnp & hpar & hb & hmu & hmv & hty & hlen &
    hilen & hiv & hcs).
  destruct (LeanReadbackTerm.uctx_at _ _ _ _ hu) as (cs & -> & _ & _).
  pose proof (kv_inductive_named_norm univs (kernel_decls_view univs R L2) (kn (LeanTranslate.xi_name i) mk)
    m hok)
    as hnorm.
  exists m, b. split.
  { eapply LeanTranslateRun.good_ind_mono; [|exact hg]. intros c h. cbn beta. unfold LeanReadback.Pres.
    rewrite HNn. exact h. }
  split; [exact hb|].
  split; [exact (refs_pres _ _ hin (not_prim_kn (XDInd i) mk hi (fun q e => ltac:(discriminate e))))|].
  set (k := kn (LeanTranslate.xi_name i) mk) in *.
  set (decls := kernel_decls_view univs R L2) in *.
  set (vi := kernel_instanceb univs (Ast.Env.ind_universes m)).
  set (sig := kernel_signature_view decls vi m).
  set (dsS := stage_arities decls k sig).
  set (u := Instance.of_level_instance (abstract_instance (signature_universes sig))).
  set (P := direct_context_view decls vi (Ast.Env.ind_params m)).
  assert (hsigb : signature_bodies sig = [direct_arity_signature P (direct_context_view decls vi
      (Ast.Env.ind_indices b)) b]).
  { unfold sig, kernel_signature_view, direct_arity_block. cbn [signature_bodies]. rewrite hb. reflexivity. }
  assert (hkiv : kernel_inductive_view univs decls k m = direct_finished_block sig
      (kernel_bodies_view dsS vi k 1 #|signature_params sig| u (signature_params sig) (signature_npars sig) (signature_finite sig) 0 (signature_bodies sig) (Ast.Env.ind_bodies
        m))).
  { unfold kernel_inductive_view. fold vi sig dsS u. now rewrite hsigb. }
  rewrite hkiv. rewrite hsigb, hb. cbn [kernel_bodies_view].
  set (sb := direct_arity_signature P (direct_context_view decls vi (Ast.Env.ind_indices b)) b).
  eexists; eexists. split; [reflexivity|].
  cbn [ExportJsonEnv.canon_decl map_decl_terms ExportJsonEnv.canon_mib map_mib_terms direct_finished_block
    Ast.Env.ind_finite Ast.Env.ind_npars Ast.Env.ind_universes Ast.Env.ind_variance Ast.Env.ind_bodies map].
  unfold sig at 1 2 3 4, kernel_signature_view, direct_arity_block.
  cbn [signature_finite signature_npars signature_universes signature_variance].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split.
  - (* the arity, by the normal form of the named view *)
    apply (f_equal (fun mm => map Ast.Env.ind_type (Ast.Env.ind_bodies mm))) in hnorm.
    rewrite hkiv, hsigb in hnorm.
    cbn [direct_finished_block Ast.Env.ind_bodies kernel_bodies_view map_mib_terms
      kernel_name_mib] in hnorm. rewrite !hb in hnorm.
    cbn [map kernel_name_body map_ibody_terms kernel_body_view Ast.Env.ind_type] in hnorm.
    injection hnorm as e. cbn [map_ibody_terms kernel_body_view Ast.Env.ind_type]. exact e.
  - (* the constructors *)
    cbn [map_ibody_terms kernel_body_view Ast.Env.ind_ctors]. rewrite map_map.
    assert (hcb : forall cb, In cb (Ast.Env.ind_ctors b) ->
      exists c, In c (LeanTranslate.xi_ctors i) /\ exists cert, LeanTranslateRun.good_ctor ds env
        (LeanTranslateRun.params_of (LeanTranslate.xi_nparams i) (Ast.Env.ind_type b)) cert c cb).
    { clear -hcs. induction hcs as [|c cb cs' cbs' h _ ih]; intros x hx; [destruct hx|].
      destruct hx as [<-|hx]; [exists c; split; [now left|now eexists]|].
      destruct (ih x hx) as (c' & hc' & h'). exists c'. split; [now right|exact h']. }
    assert (hu' : u = LeanBack.own_instance_of (Ast.Env.ind_universes m)).
    { unfold u, sig, kernel_signature_view, direct_arity_block. cbn [signature_universes].
      rewrite hmu. unfold LeanTranslateRun.uplain. destruct (_ && _); apply own_instance_eq. }
    clear hcs. induction (Ast.Env.ind_ctors b) as [|cb cbs ih]; [constructor|]. cbn [map]. constructor.
    + destruct (hcb cb (or_introl eq_refl)) as (c & hc & cert & hgc).
      pose proof hgc as (_ & _ & hidx & _ & _ & hpl & _).
      cbn [map_cbody_terms kernel_constructor_view direct_abstract_constructor kernel_named_constructor_view
        direct_name_constructor Ast.Env.cstr_name Ast.Env.cstr_type Ast.Env.cstr_indices Ast.Env.cstr_args].
      split; [reflexivity|]. split.
      * intros Q v e hpv hcv. unfold template_direct_staged_view. rewrite <- hu', e.
        rewrite (@view_prods (staged_completed_view dsS) (staged_direct_signatures dsS) vi k u Q v 0).
        cbn [Nat.add]. rewrite (name_closed _ _ _ v #|Q| hpv hcv).
        eexists _, _. split; [reflexivity|]. split; [apply view_ctx_names|]. split; [|split].
        -- apply norm_named_view.
        -- exact (@products_view (staged_completed_view dsS) (staged_direct_signatures dsS) vi k u #|Q| v hpv).
        -- intros hQ hcQ. exact (view_ctx_named _ vi k u 0 Q hQ hcQ).
      * rewrite kv_context_view_length, name_block_context_length, !map_map.
        pose proof (plain_indices _ hpl) as hpi. apply (LeanTranslateRun.Forall_skipn _
          #|LeanTranslateRun.params_of (LeanTranslate.xi_nparams i) (Ast.Env.ind_type b)|) in hpi.
        rewrite <- hidx in hpi.
        clear -hpi. induction hpi as [|a l ha _ ih]; [constructor|]. cbn [map]. constructor; [|exact ih].
        intros j hj. unfold template_direct_staged_view. apply (rel_index _ vi k u j _ a); [lia|exact ha].
    + apply ih. intros x hx. apply hcb. now right.
Qed.


End Assemble.

Lemma kdv_names univs R L : map fst (kernel_decls_view univs R L) = map fst L.
Proof. induction L as [|[k d] L ih]; cbn [kernel_decls_view map fst]; [reflexivity|]. now rewrite ih. Qed.

(** Every declaration of the checked environment, normalized, is
    normalized from one the translation pushed. *)
Lemma normed_view ds (Hds : forall d, In d ds -> LeanTranslateRun.decl_shape d)
  (Hnames : NoDup (map LeanTranslate.name_key (LeanNorm.all_names ds))) univs R
  (HR : forall k, TemplateDirectEnvCheck.direct_registered_tags R k = []) L
  (HL : forall k d, In (k, d) L -> pushed ds L k d)
  (HLrefs : forall k d, In (k, d) L -> ~ LeanTranslateRun.prim_key ds k ->
     forall k', In k' (LeanTranslateRun.decl_refs d) -> In k' (map fst L))
  Nn (HNn : map fst (Ast.Env.declarations Nn) = map fst L) :
  Forall (fun kd => kernel_decl_ok kd.2) L ->
  forall k d, In (k, d) (map (fun kd => (fst kd,
    ExportJsonEnv.canon_decl (map_decl_terms norm_term (snd kd))))
    (kernel_decls_view univs R L)) -> LeanReadback.normed ds Nn k d.
Proof.
  intros hok k d hin. apply in_map_iff in hin as ([k' dv] & [= <- <-] & hin).
  destruct (kdv_struct univs R L k' dv hin) as (L1 & d0 & L2 & eL & ->).
  assert (hin0 : In (k', d0) L) by (rewrite eL; apply in_app_iff; right; now left).
  assert (hrp : forall k', (forall n m, k' <> kn n m) -> In (k', d0) L ->
    Forall (LeanReadback.Pres Nn) (LeanTranslateRun.decl_refs d0)).
  { intros k0 hk0 hin1. exact (refs_pres ds L HLrefs Nn HNn _ _ hin1 (not_prim_other ds k0 hk0)). }
  destruct (HL k' d0 hin0) as
    [(c & mk & hc & -> & hgc)|[(i & mk & hi & -> & hgi)|[(i & r & mk & hr & -> & hgr)|
    [(i & c & mk & hi & hc & -> & hgc & hpk)|[(q & mk & hq & -> & hgq & hpc)|
    (q & mk & hq & -> & hgq & hpp)]]]]].
  - left. exists c, mk. split; [exact hc|]. split; [reflexivity|].
    pose proof hgc as (_ & env & uctx & _ & cb & -> & _). exists (Ast.Env.ConstantDecl cb).
    split; [exact hgc|].
    split; [cbn [kernel_decl_view]; rewrite HR; cbn [map_decl_terms]; now rewrite kv_constant_norm|].
    exact (refs_pres ds L HLrefs Nn HNn _ _ hin0 (not_prim_kn ds Hnames (XDConst c) mk hc
      (fun q e => ltac:(discriminate e)))).
  - right; left. exists i, mk. split; [exact hi|]. split; [reflexivity|].
    pose proof hgi as (_ & env & uctx & _ & m & _ & -> & _).
    apply (normed_view_ind ds Hnames univs L HLrefs Nn HNn R L1 L2 i mk m eL hi hgi).
    exact (proj1 (Forall_forall _ _) hok _ hin0).
  - right; right; left. exists i, r, mk. split; [exact hr|]. split; [reflexivity|].
    pose proof hgr as (_ & env & uctx & _ & cb & -> & _). exists (Ast.Env.ConstantDecl cb).
    split; [exact hgr|].
    split; [cbn [kernel_decl_view]; rewrite HR; cbn [map_decl_terms]; now rewrite kv_constant_norm|].
    exact (hrp _ (fun n m e => LeanTranslateRun.kn_kn_rec _ _ _ _ (eq_sym e)) hin0).
  - right; right; right; left. exists i, c, mk. split; [exact hi|]. split; [exact hc|]. split; [reflexivity|].
    pose proof hgc as (env & uctx & _ & cb & _ & _ & _ & _ & _ & _ & -> & _).
    exists (Ast.Env.ConstantDecl cb).
    split; [exact hgc|]. split; [cbn [kernel_decl_view]; rewrite HR; cbn [map_decl_terms]; now rewrite kv_constant_norm|].
    split; [exact (hrp _ (fun n m e => LeanTranslateRun.cert_kn _ _ _ _ e) hin0)|].
    unfold LeanReadback.Pres. rewrite HNn. exact hpk.
  - do 4 right; left. exists q, mk. split; [exact hq|]. split; [reflexivity|].
    pose proof hgq as (hm & env & uctx & hu & hk). split; [exact hm|].
    assert (hc : exists cb, d0 = Ast.Env.ConstantDecl cb /\
      Ast.Env.cst_universes cb = LeanTranslateRun.quot_univs mk uctx).
    { unfold LeanTranslateRun.quot_univs. destruct (N.eqb mk 0); [rewrite hk; eexists; split; reflexivity|].
      destruct hk as (boxed & T & B0 & cb & B & _ & -> & hcu & _). now exists cb. }
    destruct hc as (cb & -> & hcu).
    split; [|split; [unfold LeanReadback.Pres; rewrite HNn; exact hpc|]].
    + exists env, uctx. split; [exact hu|]. cbn [kernel_decl_view]. rewrite HR. cbn. now rewrite hcu.
    + cbn [kernel_decl_view]. rewrite HR. cbn [map_decl_terms ExportJsonEnv.canon_decl].
      rewrite kv_constant_norm. exact (LeanReadback.qconst_ok q mk cb (Hds _ hq) hgq).
  - do 5 right. exists q, mk. split; [exact hq|]. split; [reflexivity|].
    pose proof hgq as (_ & env & uctx & _ & cb & _ & _ & -> & _).
    exists (Ast.Env.ConstantDecl cb).
    split; [exact hgq|]. split; [cbn [kernel_decl_view]; rewrite HR; cbn [map_decl_terms]; now rewrite kv_constant_norm|].
    split; [exact (hrp _ (fun n m e => LeanTranslateRun.qcert_kn _ _ _ e) hin0)|].
    unfold LeanReadback.Pres. rewrite HNn. exact hpp.
Qed.

(** (R2). *)
Theorem lean_roundtrip_of_view f raw Σt :
  lean_admissible f = true -> import_lean f ↦ ImportOk raw ->
  (Σt = kernel_env_view raw /\ kernel_env_ok raw) ->
  back_lean f Σt = Some (norm_lean f).
Proof.
  intros hadm himp hcheck.
  destruct (lean_admissible_spec f hadm)
    as (ds & xs & hr & hc & hds & hcoreI & hquot & hctor & hcoreR & hrecs & hrecn & hnames).
  pose proof (LeanTranslateRun.import_lean_ok_retro f raw himp) as hretro.
  destruct (import_lean_ok f raw (LeanAdmissible.lean_admissible_ordinary f hadm) himp) as (ds' & st & R & hr' & hg & ->).
  (* The Lean import registers no primitive type: the checker views every
     constant. *)
  assert (hR : forall k, TemplateDirectEnvCheck.direct_registered_tags R k = []).
  { cbn in hretro. destruct hretro as (h1 & h2 & h3 & h4). intros k.
    unfold TemplateDirectEnvCheck.direct_registered_tags, TemplateDirectEnvCheck.direct_registered,
      TemplateDirectEnvCheck.direct_primitive_constant. cbn. now rewrite h1, h2, h3, h4. } rewrite hr in hr'. injection hr' as <-.
  destruct (run_import ds hds hcoreI hnames (KernameMap.empty _) hcoreR (sks_empty_wf ds) st hg)
    as (hinv & hcov & hcovr & hnb).
  pose proof hinv as (hnd & hgood0 & _).
  assert (hgood : forall k d, In (k, d) (LeanTranslate.st_decls st) ->
    pushed ds (LeanTranslate.st_decls st) k d).
  { intros k d hin. destruct (hgood0 k d hin) as [(c & mk & h1 & h2 & h3 & _)|[(i & mk & h1 & h2 & h3 & _)|
      [(i & r & mk & h1 & h2 & h3 & _)|[(i & c & mk & h1 & h2 & h3 & h4 & _)|
      [(q & mk & h1 & h2 & h3 & h4 & h5)|(q & mk & h1 & h2 & h3 & h4)]]]]].
    - left. now exists c, mk.
    - right; left. now exists i, mk.
    - right; right; left. now exists i, r, mk.
    - right; right; right; left. exists i, c, mk. split; [exact h1|]. split; [exact h2|]. split; [exact h3|].
      split; [exact h4|]. apply (LeanTranslateRun.run_cert_block ds hnames st i c mk hinv hnb h1 h2).
      unfold LeanTranslateRun.certified. rewrite <- h3. apply in_map_iff. now exists (k, d).
    - do 4 right; left. exists q, mk. split; [exact h1|]. split; [exact h2|]. split; [exact h3|].
      destruct h4 as [h4|h4]; [exact (h5 h4)|now apply hnb in h4].
    - do 5 right. exists q, mk. split; [exact h1|]. split; [exact h2|]. split; [exact h3|].
      apply (LeanTranslateRun.run_qcert_prim ds hnames st q mk hinv hnb h1).
      rewrite <- h2. apply in_map_iff. now exists (k, d). }
  pose proof (LeanTranslateRun.run_refs ds hnames st hinv hnb) as hrefs.
  destruct hcheck as [-> hok].
  unfold kernel_env_ok in hok. cbn [Ast.Env.declarations] in hok.
  assert (hdecls : Ast.Env.declarations (norm_template (kernel_env_view
      {| Ast.Env.universes := ContextSet.empty; Ast.Env.declarations := LeanTranslate.st_decls st;
         Ast.Env.retroknowledge := R |})) =
    map (fun kd => (fst kd, ExportJsonEnv.canon_decl (map_decl_terms norm_term (snd kd))))
      (kernel_decls_view ContextSet.empty R (LeanTranslate.st_decls st))).
  { unfold norm_template, ExportJsonEnv.canon_env, norm_env, map_env_terms, kernel_env_view.
    cbn [Ast.Env.declarations]. now rewrite map_map. }
  assert (hnames' : map fst (Ast.Env.declarations (norm_template (kernel_env_view
      {| Ast.Env.universes := ContextSet.empty; Ast.Env.declarations := LeanTranslate.st_decls st;
         Ast.Env.retroknowledge := R |}))) =
    map fst (LeanTranslate.st_decls st)).
  { rewrite hdecls, map_map. cbn [fst].
    change (fun x : kername * Ast.Env.global_decl => x.1) with (@fst kername Ast.Env.global_decl).
    apply kdv_names. }
  apply (LeanReadback.back_lean_core f ds xs _ hr hc hds hcoreI hquot hctor hcoreR hrecs hrecn).
  - rewrite hnames'. exact hnd.
  - rewrite hdecls. exact (normed_view ds hds hnames _ R hR _ hgood hrefs _ hnames' hok).
  - intros d hd. pose proof (LeanTranslateRun.run_decl_key ds hnames st d hinv hd (hcov d hd)) as hk.
    rewrite <- hnames' in hk. apply in_map_iff in hk as ([k dv] & e & hin). cbn in e. subst k.
    now exists dv.
  - intros i r hr0.
    pose proof (LeanTranslateRun.done_pushed_rec ds hnames st i r 0 hinv hr0 (hcovr i r hr0)) as hk.
    rewrite <- hnames' in hk. apply in_map_iff in hk as ([k dv] & e & hin). cbn in e. subst k.
    now exists dv.
Qed.

Theorem lean_roundtrip_proved {tgc : TemplateGuardChecker} sprop f raw Σt :
  lean_admissible f = true -> import_lean f ↦ ImportOk raw ->
  run_template_nested_kernel_environment sprop raw ↦ Some Σt ->
  back_lean f Σt = Some (norm_lean f).
Proof.
  intros; eapply lean_roundtrip_of_view; eauto using run_template_nested_kernel_environment_view.
Qed.

(** The checked environment of a Lean import is exportable: it is the
    translation of a well-formed PCUIC environment
    ([run_template_nested_kernel_environment_sound]) with the import's
    retroknowledge, which registers no primitive type
    ([LeanTranslateRun.import_lean_ok_retro]); hence
    [TemplateExportSupport.wf_trans_global_env_supported_noprim]. *)
Lemma lean_exportable_of_view {gc : GuardChecker} f raw Σt :
  import_lean f ↦ ImportOk raw ->
  (Σt = kernel_env_view raw /\ kernel_env_ok raw) ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env), wf Σ * (trans_global_env Σ = Some Σt) ∥ ->
  ExportJsonEnv.exportable_env Σt = true.
Proof.
  intros himp hcheck hsound.
  pose proof (LeanTranslateRun.import_lean_ok_retro f raw himp) as hretro.
  destruct hcheck as [eΣt _].
  destruct hsound as [[cf [Σ [wfΣ tr]]]].
  apply (TemplateExportSupport.wf_trans_global_env_supported_noprim Σ Σt wfΣ); [|exact tr].
  apply PCUICPrimitiveFree.no_primitive_types_retro_spec.
  assert (e : Σ.(PCUICEnvironment.retroknowledge) = raw.(Ast.Env.retroknowledge)).
  { subst Σt. unfold trans_global_env in tr. destruct trans_global_decls; cbn in tr; [|discriminate].
    injection tr; intros; assumption. }
  rewrite e. exact hretro.
Qed.

Lemma integrated_lean_exportable_of_view {gc : GuardChecker} f raw Σt :
  LeanImport.import_lean f ↦ ImportOk raw ->
  (Σt = kernel_env_view raw /\ kernel_env_ok raw) ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env), wf Σ * (trans_global_env Σ = Some Σt) ∥ ->
  ExportJsonEnv.exportable_env Σt = true.
Proof.
  intros himp hcheck hsound.
  pose proof (LeanImport.import_retro f raw himp) as hretro.
  destruct hcheck as [eΣt _].
  destruct hsound as [[cf [Σ [wfΣ tr]]]].
  apply (TemplateExportSupport.wf_trans_global_env_supported_noprim Σ Σt wfΣ); [|exact tr].
  apply PCUICPrimitiveFree.no_primitive_types_retro_spec.
  assert (e : Σ.(PCUICEnvironment.retroknowledge) = raw.(Ast.Env.retroknowledge)).
  { subst Σt. unfold trans_global_env in tr. destruct trans_global_decls; cbn in tr; [|discriminate].
    injection tr; intros; assumption. }
  rewrite e. exact hretro.
Qed.

Lemma lean_checked_exportable {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop f raw (certificate : direct_kernel_environment_certificate sprop) Σt :
  import_lean f ↦ ImportOk raw ->
  run_template_nested_kernel_environment sprop raw ↦ Some Σt ->
  ExportJsonEnv.exportable_env Σt = true.
Proof.
  intros himp hcheck. eapply lean_exportable_of_view; [exact himp| |].
  - exact (run_template_nested_kernel_environment_view sprop raw Σt hcheck).
  - destruct (run_template_nested_kernel_environment_sound sprop raw certificate Σt hcheck)
      as [[cf [Σ [wfΣ [translated]]]]].
    apply sq. exists cf, Σ. now split.
Qed.
