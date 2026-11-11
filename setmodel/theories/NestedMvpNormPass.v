(* Distributed under the terms of the MIT license. *)
(** * The normalizing pass on a block (item 3, option N-B, D2 and D5)

    [mvp_norm_block lk ncs kn md] replays, on every constructor field of the
    block [md], the reduction certificate the table [ncs] gives for the
    field's type (no entry: [nc_id]) and rebuilds the block with the reducts.
    Nothing but the types of the constructor fields (and the stored
    constructor types, rebuilt by the formula of [cstr_eq]) changes.

    The pass is decidable and partial.  It refuses
    - a block with a let-in among its parameters or constructor fields;
    - a body with projections;
    - a field whose replay fails;
    - a CHANGED field whose declared type is recognised as a recursive
      argument of the block ([mvp_nonrecb]: the head of the declared type,
      under its products, is the block);
    - a block whose variance check fails once rebuilt.

    What is proved here, for a block [md] that is well formed over a well
    formed environment (production positivity criterion):
    - [mvp_norm_conv]: every field of [md] is convertible ([convSpec0]) to
      the field of the result at the same position, in the declared context
      of the field, in the environment of the block's arities;
    - [mvp_norm_on_inductive]: the result is a well formed block at the
      TRIVIAL positivity criterion [mvp_triv_pc] (ruling 5: positivity of the
      normalized block is not asked; the typed facts the model needs of it do
      not depend on the criterion).  The proof is by context conversion along
      the constructor telescopes. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICPositivityDefault PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC Require PCUICEquality PCUICAlphaAdmissible PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require PCUICTelescopeType.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require SupportedNestedSpec.
From MetaRocq.SetModel Require Import NestedMvpNorm.
Set Default Goal Selector "!".

(** ** The trivial positivity criterion *)
Definition mvp_triv_pc : PositivityCriterion := {| positive_constructor _ _ _ _ _ := unit |}.

Definition mvp_triv_pst : @PositivityStable mvp_triv_pc.
Proof. split; intros; exact tt. Defined.

Lemma mvp_triv_accepts {cf : checker_flags} {gc : GuardChecker} : accepts_production_positivity mvp_triv_pc.
Proof. intros Σ kn md i T _. exact tt. Qed.

(** ** A partial map *)
Fixpoint mvp_omap {A B} (f : A -> option B) (l : list A) : option (list B) :=
  match l with
  | [] => Some []
  | x :: l => match f x, mvp_omap f l with Some y, Some l' => Some (y :: l') | _, _ => None end
  end.

Lemma mvp_omap_All2 {A B} (f : A -> option B) l l' : mvp_omap f l = Some l' -> All2 (fun x y => f x = Some y) l l'.
Proof.
  induction l as [|x l ih] in l' |- *; cbn.
  - intros [= <-]. constructor.
  - destruct (f x) as [y|] eqn:e; [|discriminate]. destruct (mvp_omap f l) as [l0|]; [|discriminate].
    intros [= <-]. constructor; [exact e|]. now apply ih.
Qed.

Fixpoint mvp_omapi {A B} (f : nat -> A -> option B) (i : nat) (l : list A) : option (list B) :=
  match l with
  | [] => Some []
  | x :: l => match f i x, mvp_omapi f (S i) l with Some y, Some l' => Some (y :: l') | _, _ => None end
  end.

Lemma mvp_omapi_nth {A B} (f : nat -> A -> option B) l : forall i l', mvp_omapi f i l = Some l' ->
  #|l'| = #|l| /\ forall n x, nth_error l n = Some x -> exists y, nth_error l' n = Some y /\ f (i + n) x = Some y.
Proof.
  induction l as [|x l ih]; intros i l'; cbn.
  - intros [= <-]. split; [reflexivity|]. intros [|n] y; discriminate.
  - destruct (f i x) as [y|] eqn:e; [|discriminate]. destruct (mvp_omapi f (S i) l) as [l0|] eqn:e0; [|discriminate].
    intros [= <-]. destruct (ih _ _ e0) as [hl hn]. split; [cbn; now rewrite hl|].
    intros [|n] z; cbn.
    + intros [= <-]. exists y. rewrite Nat.add_0_r. now split.
    + intros hz. destruct (hn n z hz) as [y' [h1 h2]]. exists y'. split; [exact h1|].
      rewrite -h2. f_equal. lia.
Qed.

(** ** The pass *)
Section Pass.
Context (lk : kername -> option global_decl) (ncs : list (term × mvp_nc)) (kn : kername).

Definition mvp_ncert (t : term) : mvp_nc :=
  match find (fun p => p.1 == t) ncs with Some p => p.2 | None => nc_id end.

(** The declared type is not recognised as a recursive argument of [kn]. *)
Definition mvp_nonrecb (t : term) : bool :=
  match (decompose_prods t sProp).1.2 with
  | tInd ind _ _ => negb (ind.(inductive_mind) == kn)
  | _ => true
  end.

Definition mvp_norm_decl (d : context_decl) : option context_decl :=
  match d.(decl_body) with
  | Some _ => None
  | None =>
    match mvp_nred lk (mvp_ncert d.(decl_type)) d.(decl_type) with
    | Some t' => if (t' == d.(decl_type)) || mvp_nonrecb d.(decl_type)
                 then Some (vass d.(decl_name) d.(decl_sort) t') else None
    | None => None
    end
  end.

Definition mvp_ctor_type (md : mutual_inductive_body) (i : nat) (b : one_inductive_body)
  (args : context) (idx : list term) : term :=
  it_mkProd_or_LetIn md.(ind_params) (it_sort_of_prod args b.(ind_sort))
    (it_mkProd_or_LetIn args b.(ind_sort)
       (tInd (mkInd kn i) (abstract_ind_instance md)
          (to_extended_list_k md.(ind_params) #|args| ++ idx))).

Definition mvp_norm_ctor (md : mutual_inductive_body) (i : nat) (b : one_inductive_body)
  (c : constructor_body) : option constructor_body :=
  match mvp_omap mvp_norm_decl c.(cstr_args) with
  | Some args' =>
    Some {| cstr_name := c.(cstr_name); cstr_args := args'; cstr_indices := c.(cstr_indices);
            cstr_type := mvp_ctor_type md i b args' c.(cstr_indices); cstr_arity := c.(cstr_arity) |}
  | None => None
  end.

Definition mvp_norm_body (md : mutual_inductive_body) (i : nat) (b : one_inductive_body) :
  option one_inductive_body :=
  match b.(ind_projs), mvp_omap (mvp_norm_ctor md i b) b.(ind_ctors) with
  | [], Some cs' =>
    Some {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
            ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
            ind_ctors := cs'; ind_projs := []; ind_relevance := b.(ind_relevance) |}
  | _, _ => None
  end.

Definition mvp_norm_block (md : mutual_inductive_body) : option mutual_inductive_body :=
  match mvp_omapi (mvp_norm_body md) 0 md.(ind_bodies) with
  | Some bs' =>
    let md' := {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars);
                  ind_npars_rec := md.(ind_npars_rec); ind_params := md.(ind_params);
                  ind_bodies := bs'; ind_universes := md.(ind_universes);
                  ind_variance := md.(ind_variance) |} in
    if forallb SupportedNestedSpec.is_assumption md.(ind_params) && pcuic_inductive_variance_ok kn md' then Some md' else None
  | None => None
  end.

End Pass.

(** ** What the pass does to one declaration *)
Lemma mvp_norm_decl_inv lk ncs kn d d' : mvp_norm_decl lk ncs kn d = Some d' ->
  { t' : term | mvp_nred lk (mvp_ncert ncs d.(decl_type)) d.(decl_type) = Some t' /\
      d = vass d.(decl_name) d.(decl_sort) d.(decl_type) /\ d' = vass d.(decl_name) d.(decl_sort) t' /\
      (t' = d.(decl_type) \/ mvp_nonrecb kn d.(decl_type)) }.
Proof.
  unfold mvp_norm_decl. destruct d as [na [b|] ty s]; cbn; [discriminate|].
  destruct (mvp_nred lk (mvp_ncert ncs ty) ty) as [t'|]; [|discriminate].
  destruct ((t' == ty) || mvp_nonrecb kn ty) eqn:e; [|discriminate]. intros [= <-].
  exists t'. split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
  move: e. case: eqb_spec => [e' _|_ e]; [left; exact e'|right; exact e].
Qed.

(** ** Conversion of telescopes *)
Section Conv.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (lk : kername -> option global_decl) (ncs : list (term × mvp_nc)) (kn : kername).
Context (Σ : global_env_ext) (wfΣ : wf Σ) (hlk : forall k, lk k = lookup_env Σ.1 k).

(** Two telescopes of assumptions that differ by the types only, each type
    convertible to its counterpart in the LEFT prefix, provided it is typed
    there. *)
Inductive nconv_ctx (Γ : context) : context -> context -> Type :=
| nconv_nil : nconv_ctx Γ [] []
| nconv_cons Δ Δ' na s A A' : nconv_ctx Γ Δ Δ' ->
    (Σ ;;; Γ ,,, Δ |- A : tSort s -> convSpec0 typing Σ (Γ ,,, Δ) A A' (tSort s)) ->
    nconv_ctx Γ (vass na s A :: Δ) (vass na s A' :: Δ').

Lemma mvp_norm_args_nconv Γ Δ Δ' : mvp_omap (mvp_norm_decl lk ncs kn) Δ = Some Δ' -> nconv_ctx Γ Δ Δ'.
Proof.
  intros h. apply mvp_omap_All2 in h. induction h as [|d d' Δ Δ' hd h ih]; [constructor|].
  destruct (mvp_norm_decl_inv _ _ _ _ _ hd) as [t' [hr [e1 [e2 _]]]]. rewrite e1 e2.
  constructor; [exact ih|]. intros ht. exact (mvp_nred_sound lk Σ wfΣ (mvp_lk_weak lk _ hlk) _ _ _ _ _ ht hr).
Qed.

Lemma nconv_ctx_refl Γ Δ : forallb SupportedNestedSpec.is_assumption Δ -> nconv_ctx Γ Δ Δ.
Proof.
  induction Δ as [|[na [b|] ty s] Δ ih]; cbn; [constructor|discriminate|].
  intros h. constructor; [exact (ih h)|]. intros ht. exact (mvp_nc_refl Σ ht).
Qed.

Lemma nconv_ctx_length Γ Δ Δ' : nconv_ctx Γ Δ Δ' -> #|Δ'| = #|Δ|.
Proof. induction 1; cbn; [reflexivity|now f_equal]. Qed.

Lemma nconv_it_sort Γ Δ Δ' : nconv_ctx Γ Δ Δ' -> forall s, it_sort_of_prod Δ' s = it_sort_of_prod Δ s.
Proof. induction 1 as [|Δ Δ' na s A A' hc ih hA]; intros s0; [reflexivity|]. cbn. apply ih. Qed.

(** The product telescopes are convertible, by congruence on the domains and
    the codomains. *)
Lemma nconv_it_mkProd Γ Δ Δ' : nconv_ctx Γ Δ Δ' -> forall s B B' T,
  Σ ;;; Γ |- it_mkProd_or_LetIn Δ s B : T ->
  (forall Tb, Σ ;;; Γ ,,, Δ |- B : Tb -> convSpec0 typing Σ (Γ ,,, Δ) B B' Tb) ->
  convSpec0 typing Σ Γ (it_mkProd_or_LetIn Δ s B) (it_mkProd_or_LetIn Δ' s B') T.
Proof.
  induction 1 as [|Δ Δ' na s A A' hc ih hA]; intros sB B B' T ht hB.
  - exact (hB _ ht).
  - cbn in ht |- *. apply ih; [exact ht|].
    intros Tb hp. destruct (PCUICAlphaAdmissible.inversion_tProd hp) as [hj hB0].
    refine (PCUICAlphaAdmissible.conv_retarget _ hp).
    refine (conv_Prod typing Σ _ na na A A' B B' s s sB sB _ _ _ _ _ hj _ _).
    + reflexivity.
    + reflexivity.
    + exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
    + reflexivity.
    + exact (typing_wf_sort wfΣ hB0).
    + exact (hA (unlift_TypUniv hj)).
    + exact (hB _ hB0).
Qed.

(** The right telescope is well formed, and convertible as a context. *)
Lemma nconv_wf Γ Δ Δ' : nconv_ctx Γ Δ Δ' -> wf_local Σ (Γ ,,, Δ) ->
  wf_local Σ (Γ ,,, Δ') × PCUICContextConversionTyp.conv_ctx Σ (Γ ,,, Δ') (Γ ,,, Δ).
Proof.
  induction 1 as [|Δ Δ' na s A A' hc ih hA]; intros hw.
  - split; [exact hw|exact (PCUICContextConversionTyp.conv_ctx_refl hw)].
  - destruct (All_local_env_tip hw) as [hw0 hd]. destruct (ih hw0) as [hw' hcc].
    pose proof (hA0 := unlift_TypUniv hd). cbn in hA0.
    pose proof (hconv := hA hA0).
    pose proof (hconv' := PCUICContextConversionTyp.context_conversion_convSpec0 (wfΣ := wfΣ) hcc hw' hconv).
    destruct (conv_typing wfΣ _ _ _ _ hconv') as [hA1 hA'].
    split.
    + refine (localenv_cons_abs hw' _).
      refine (conv_boundary_vass_sort (na := na) (na' := na) (s := s) (s' := s) (A := A) _ _ _ hA'); [reflexivity|reflexivity|].
      destruct hd as [_ [s0 [_ he]]]. cbn in he |- *.
      split; [exact tt|]. exists s. split; [exact hA1|]. destruct he as [[e hr]]. constructor. cbn in e |- *. subst s0. split; [reflexivity|exact hr].
    + refine (All2_fold_cons _ hcc _).
      refine (all_decls_alpha_vass _ _ _); [reflexivity|reflexivity|].
      split; [exact (conv_Sym _ _ _ _ _ _ hconv')|exact hA1].
Qed.

Lemma nconv_ctx_assumptions Γ Δ Δ' : nconv_ctx Γ Δ Δ' -> context_assumptions Δ' = context_assumptions Δ.
Proof. induction 1; cbn; [reflexivity|now f_equal]. Qed.

(** The sorts of the arguments are those of the declared telescope. *)
Lemma nconv_sorts Γ Δ Δ' : nconv_ctx Γ Δ Δ' -> forall us, wf_local Σ (Γ ,,, Δ) ->
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us -> sorts_local_ctx (lift_typing typing) Σ Γ Δ' us.
Proof.
  induction 1 as [|Δ Δ' na s A A' hc ih hA]; intros us hw hs; [exact hs|].
  destruct us as [|u us]; cbn in hs |- *; [exact hs|]. destruct hs as [hs [_ hu]].
  destruct (All_local_env_tip hw) as [hw0 _].
  split; [exact (ih _ hw0 hs)|]. split; [|exact hu].
  destruct (nconv_wf Γ _ _ (nconv_cons Γ Δ Δ' na s A A' hc hA) hw) as [hw' _].
  exact (snd (All_local_env_tip hw')).
Qed.

End Conv.

(** ** The normalized block is well formed, at the trivial criterion *)
Lemma mvp_omap_Forall2 {A B} (f : A -> option B) l l' : mvp_omap f l = Some l' ->
  Forall2 (fun x y => f x = Some y) l l'.
Proof. intros h. apply All2_Forall2. exact (mvp_omap_All2 f l l' h). Qed.

Lemma mvp_omapi_Forall2 {A B} (f : nat -> A -> option B) l : forall i l', mvp_omapi f i l = Some l' ->
  Forall2 (fun x y => exists j, f j x = Some y) l l'.
Proof.
  induction l as [|x l ih]; intros i l'; cbn.
  - intros [= <-]. constructor.
  - destruct (f i x) as [y|] eqn:e; [|discriminate].
    destruct (mvp_omapi f (S i) l) as [l0|] eqn:e'; [|discriminate]. intros [= <-].
    constructor; [exists i; exact e|exact (ih _ _ e')].
Qed.

Lemma mvp_omapi_nth_rev {A B} (f : nat -> A -> option B) l : forall i l', mvp_omapi f i l = Some l' ->
  forall n y, nth_error l' n = Some y -> { x | nth_error l n = Some x /\ f (i + n) x = Some y }.
Proof.
  induction l as [|x l ih]; intros i l'; cbn.
  - intros [= <-] [|n] y; discriminate.
  - destruct (f i x) as [y|] eqn:e; [|discriminate]. destruct (mvp_omapi f (S i) l) as [l0|] eqn:e0; [|discriminate].
    intros [= <-] [|n] z; cbn.
    + intros [= <-]. exists x. rewrite Nat.add_0_r. now split.
    + intros hz. destruct (ih _ _ e0 n z hz) as [x' [h1 h2]]. exists x'. split; [exact h1|].
      rewrite -h2. f_equal. lia.
Qed.

Lemma mvp_omapi_map {A B C} (f : nat -> A -> option B) (g : A -> C) (g' : B -> C) l :
  (forall i x y, f i x = Some y -> g' y = g x) ->
  forall i l', mvp_omapi f i l = Some l' -> map g' l' = map g l.
Proof.
  intros hf. induction l as [|x l ih]; intros i l'; cbn.
  - now intros [= <-].
  - destruct (f i x) as [y|] eqn:e; [|discriminate]. destruct (mvp_omapi f (S i) l) as [l0|] eqn:e0; [|discriminate].
    intros [= <-]. cbn. f_equal; [exact (hf _ _ _ e)|exact (ih _ _ e0)].
Qed.

Lemma mvp_ctx_inst_map (P Q : context -> term -> term -> Type) Γ Γ' inst Δ :
  PCUICEnvTyping.ctx_inst P Γ inst Δ -> (forall t T, P Γ t T -> Q Γ' t T) -> PCUICEnvTyping.ctx_inst Q Γ' inst Δ.
Proof. intros h hpq. induction h; constructor; auto. Qed.

Lemma mvp_All2_compose {A B C} (R : A -> C -> Type) (R' : B -> C -> Type) (F : A -> B -> Type) l l' cs :
  All2 F l l' -> All2 R l cs -> (forall x y c, F x y -> R x c -> R' y c) -> All2 R' l' cs.
Proof.
  intros hf. induction hf in cs |- *; intros hr himp; destruct cs; inversion hr; subst; constructor; eauto.
Qed.

Lemma mvp_norm_body_inv lk ncs kn md i b b' : mvp_norm_body lk ncs kn md i b = Some b' ->
  { cs' | mvp_omap (mvp_norm_ctor lk ncs kn md i b) b.(ind_ctors) = Some cs' /\ b.(ind_projs) = [] /\
    b' = {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
            ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
            ind_ctors := cs'; ind_projs := []; ind_relevance := b.(ind_relevance) |} }.
Proof.
  unfold mvp_norm_body. destruct (ind_projs b) eqn:hp; [|discriminate].
  destruct (mvp_omap _ (ind_ctors b)) as [cs'|] eqn:hc; [|discriminate]. intros [= <-].
  exists cs'. repeat split.
Qed.

Lemma mvp_norm_block_inv lk ncs kn md md' : mvp_norm_block lk ncs kn md = Some md' ->
  [/\ md'.(ind_finite) = md.(ind_finite), md'.(ind_npars) = md.(ind_npars),
      md'.(ind_npars_rec) = md.(ind_npars_rec) & md'.(ind_params) = md.(ind_params)] /\
  [/\ md'.(ind_universes) = md.(ind_universes), md'.(ind_variance) = md.(ind_variance),
      mvp_omapi (mvp_norm_body lk ncs kn md) 0 md.(ind_bodies) = Some md'.(ind_bodies),
      forallb SupportedNestedSpec.is_assumption md.(ind_params) = true &
      pcuic_inductive_variance_ok kn md' = true].
Proof.
  unfold mvp_norm_block. destruct (mvp_omapi _ 0 (ind_bodies md)) as [bs'|] eqn:hb; [|discriminate].
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:hc; [|discriminate] end.
  intros [= <-]. move/andP: hc => [hpa hv]. cbn. now repeat split.
Qed.

Lemma mvp_norm_arities lk ncs kn md md' : mvp_norm_block lk ncs kn md = Some md' ->
  arities_decl md' = arities_decl md.
Proof.
  intros h. destruct (mvp_norm_block_inv _ _ _ _ _ h) as [[e1 e2 e3 e4] [e5 e6 e7 _ _]].
  unfold arities_decl. rewrite e1 e2 e3 e4 e5 e6. f_equal.
  refine (mvp_omapi_map _ arities_body arities_body _ _ _ _ e7).
  intros i x y hy. destruct (mvp_norm_body_inv _ _ _ _ _ _ _ hy) as [cs' [_ [_ ->]]]. reflexivity.
Qed.

Section OnInd.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
#[local] Instance mvp_norm_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := gcc).
Context (lk : kername -> option global_decl) (ncs : list (term × mvp_nc)) (kn : kername).
Context (Σ : global_env_ext) (md md' : mutual_inductive_body).
Let Σa := arities_env Σ kn md.
Context (wfa : wf Σa.1) (hlk : forall k, lk k = lookup_env Σa.1 k).
Context (hpa : forallb SupportedNestedSpec.is_assumption md.(ind_params))
  (hpar : ind_params md' = ind_params md) (huni : ind_universes md' = ind_universes md)
  (har : arities_decl md' = arities_decl md).

Lemma mvp_norm_on_constructor i b b' c c' cu :
  ind_sort b' = ind_sort b -> ind_relevance b' = ind_relevance b ->
  on_constructor (lift_typing typing) Σ kn md i b b.(ind_indices) c cu ->
  mvp_norm_ctor lk ncs kn md i b c = Some c' ->
  on_constructor (pc := mvp_triv_pc) (lift_typing typing) Σ kn md' i b' b.(ind_indices) c' cu.
Proof.
  intros hs hr oc. unfold mvp_norm_ctor.
  destruct (mvp_omap _ (cstr_args c)) as [args'|] eqn:ha; [|discriminate]. intros [= <-].
  pose proof (hn := mvp_norm_args_nconv lk ncs kn Σa wfa hlk (ind_params md) _ _ ha).
  pose proof (hlen := nconv_ctx_length _ _ _ _ hn).
  destruct (on_ctype oc) as [_ [s' [ht hrel]]]. cbn in ht.
  rewrite (cstr_eq oc) in ht.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σa) (wfΣ := wfa) _ [] _ _ _ ht) as [T1 h1].
  pose proof (hw := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (Σ := Σa) (wfΣ := wfa) _ _ _ _ _ h1).
  rewrite app_context_nil_l in hw.
  destruct (nconv_wf Σa wfa _ _ _ hn hw) as [hw' hcc].
  assert (ear : arities_env Σ kn md' = Σa) by (unfold Σa, arities_env; now rewrite har).
  constructor; cbn.
  - rewrite -(cstr_args_length oc). exact (nconv_ctx_assumptions _ _ _ _ hn).
  - rewrite hpar hs. unfold mvp_ctor_type, cstr_concl, abstract_ind_instance. cbn. rewrite hpar huni. reflexivity.
  - rewrite ear hr. split; [exact tt|]. exists s'. split; [|exact hrel]. cbn.
    refine (snd (conv_typing wfa _ _ _ _ _)).
    unfold mvp_ctor_type. rewrite (nconv_it_sort _ _ _ _ hn).
    refine (nconv_it_mkProd Σa wfa [] _ _ (nconv_ctx_refl Σa [] _ hpa) _ _ _ _ ht _).
    intros Tb hb. rewrite app_context_nil_l in hb |- *.
    refine (nconv_it_mkProd Σa wfa _ _ _ hn _ _ _ _ hb _).
    intros Tc hc. rewrite hlen. exact (mvp_nc_refl Σa hc).
  - rewrite ear hpar. exact (nconv_sorts Σa wfa _ _ _ hn _ hw (on_cargs oc)).
  - rewrite ear hpar hlen. refine (mvp_ctx_inst_map _ _ _ _ _ _ (on_cindices oc) _).
    intros t T [ht0 [s0 [hT hb]]]. cbn in ht0, hT.
    split; [|exists s0; split; [|exact hb]]; cbn.
    + exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfa) hcc hw' ht0).
    + exact (PCUICContextConversionTyp.context_conversion_typing (wfΣ := wfa) hcc hw' hT).
  - exact tt.
  - exact I.
Qed.

Lemma mvp_norm_cover k cs cs' i b :
  All2 (fun c c' => mvp_norm_ctor lk ncs kn md i b c = Some c') cs cs' ->
  check_sprop_elimination k cs -> check_sprop_elimination k cs'.
Proof.
  intros h. unfold check_sprop_elimination. destruct k as [[]|]; auto.
  all: destruct h as [|c c' cs cs' hc h]; auto; destruct h; auto.
  all: unfold mvp_norm_ctor in hc; destruct (mvp_omap _ (cstr_args c)) as [args'|] eqn:ha; [|discriminate];
    injection hc as <-; apply mvp_omap_All2 in ha.
  all: intros hcov n d' hn hb hrel; cbn in hn |- *.
  all: destruct (All2_nth_error_Some_r _ _ ha hn) as [d [hd hdd]].
  all: destruct (mvp_norm_decl_inv _ _ _ _ _ hdd) as [t' [_ [e1 [e2 _]]]].
  all: refine (hcov n d hd _ _); [rewrite e1; reflexivity|rewrite e2 in hrel; exact hrel].
Qed.

Lemma mvp_norm_on_body i b b' :
  on_ind_body (lift_typing typing) Σ kn md i b -> mvp_norm_body lk ncs kn md i b = Some b' ->
  on_ind_body (pc := mvp_triv_pc) (lift_typing typing) Σ kn md' i b'.
Proof.
  intros ob hb. destruct (mvp_norm_body_inv _ _ _ _ _ _ _ hb) as [cs' [hc [hp ->]]].
  apply mvp_omap_All2 in hc.
  refine (@Build_on_ind_body _ _ _ _ _ _ _ _ _ _ (ind_cunivs ob) _ _ _ _); cbn.
  - rewrite hpar. exact (ind_arity_eq ob).
  - rewrite hpar. exact (ind_type_sort_eq ob).
  - exact (onArity ob).
  - refine (mvp_All2_compose _ _ _ _ _ _ hc (onConstructors ob) _).
    intros c c' cu hcc oc. refine (mvp_norm_on_constructor i b _ c c' cu _ _ oc hcc); reflexivity.
  - exact tt.
  - destruct (ind_sorts ob) as [h1 [h2]]. split; [exact h1|]. constructor.
    destruct (Sort.to_family (ind_sort b)); [|exact h2|exact h2].
    exact (mvp_norm_cover _ _ _ _ _ hc h2).
  - exact (ind_relevance_compat ob).
Qed.

End OnInd.

Theorem mvp_norm_on_inductive {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  lk ncs kn (Σ : global_env_ext) md md' :
  wf (arities_env Σ kn md).1 -> (forall k, lk k = lookup_env (arities_env Σ kn md).1 k) ->
  on_inductive (lift_typing typing) Σ kn md -> mvp_norm_block lk ncs kn md = Some md' ->
  on_inductive (pc := mvp_triv_pc) (lift_typing typing) Σ kn md'.
Proof.
  intros wfa hlk oi h. pose proof (har := mvp_norm_arities _ _ _ _ _ h).
  destruct (mvp_norm_block_inv _ _ _ _ _ h) as [[e1 e2 e3 e4] [e5 e6 e7 hpa hv]].
  constructor.
  - apply forall_nth_error_Alli. intros i b' hb'. cbn.
    destruct (mvp_omapi_nth_rev _ _ _ _ e7 _ _ hb') as [b [hb hbb]]. cbn in hbb.
    exact (mvp_norm_on_body lk ncs kn Σ md md' wfa hlk hpa e4 e5 har i b b'
             (Alli_nth_error _ _ _ _ _ _ (onInductives oi) hb) hbb).
  - rewrite e4. exact (onParams oi).
  - rewrite e4 e2. exact (onNpars oi).
  - exact hv.
  - rewrite e3 e2. exact (onNparsRec oi).
Qed.

(** ** The field conversions, in the environment of the normalized block *)

(** Telescopes of assumptions whose types are convertible, each in the LEFT
    prefix. *)
Inductive tconv_ctx {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context) :
  context -> context -> Type :=
| tconv_nil : tconv_ctx Σ Γ [] []
| tconv_cons Δ Δ' na s A A' : tconv_ctx Σ Γ Δ Δ' ->
    convSpec0 typing Σ (Γ ,,, Δ) A A' (tSort s) ->
    tconv_ctx Σ Γ (vass na s A :: Δ) (vass na s A' :: Δ').

Lemma nconv_tconv {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ Δ Δ' :
  nconv_ctx Σ Γ Δ Δ' -> wf_local Σ (Γ ,,, Δ) -> tconv_ctx Σ Γ Δ Δ'.
Proof.
  induction 1 as [|Δ Δ' na s A A' hc ih hA]; intros hw; [constructor|].
  destruct (All_local_env_tip hw) as [hw0 hd]. constructor; [exact (ih hw0)|].
  exact (hA (unlift_TypUniv hd)).
Qed.

Lemma tconv_ctx_map {cf : checker_flags} {gc : GuardChecker} (Σ Σ' : global_env_ext) Γ Δ Δ' :
  (forall Γ t u A, convSpec0 typing Σ Γ t u A -> convSpec0 typing Σ' Γ t u A) ->
  tconv_ctx Σ Γ Δ Δ' -> tconv_ctx Σ' Γ Δ Δ'.
Proof. intros h. induction 1; constructor; auto. Qed.

Lemma mvp_fresh_lookup decls kn : fresh_global kn decls -> lookup_global decls kn = None.
Proof.
  induction 1 as [|[k d] decls hk _ ih]; [reflexivity|]. cbn in hk |- *.
  destruct (eqb_spec kn k) as [e|_]; [now symmetry in e|exact ih].
Qed.

Lemma mvp_lookup_agree_fresh (Σ : global_env) kn d : fresh_global kn Σ.(declarations) ->
  lookup_agree Σ (add_global_decl Σ (kn, d)).
Proof.
  intros hf. split.
  - split; intros x hx; exact hx.
  - intros c d0 h. unfold lookup_env. cbn. destruct (eqb_spec c kn) as [->|_]; [|exact h].
    unfold lookup_env in h. rewrite (mvp_fresh_lookup _ _ hf) in h. discriminate.
  - intros x hx. right. exact hx.
  - apply Retroknowledge.extends_refl.
Qed.

(** The lookup the gate replays the certificates with: the environment
    extended by the ARITIES of the block, where the fields are typed. *)
Definition mvp_norm_lk (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) :
  kername -> option global_decl :=
  lookup_global ((kn, InductiveDecl (arities_decl md)) :: rest).

Section Block.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context (univs : ContextSet.t) (retro : Retroknowledge.t) (rest : global_declarations) (kn : kername)
  (md md' : mutual_inductive_body) (ncs : list (term × mvp_nc)).
Let Σr := mk_global_env univs rest retro.
Let φ := md.(ind_universes).
Let Σn : global_env := mk_global_env univs ((kn, InductiveDecl md') :: rest) retro.
Context (hu : on_global_univs univs) (hrest : on_global_decls (lift_typing typing) univs retro rest)
  (fkn : fresh_global kn rest) (hud : on_udecl univs φ)
  (oi : on_inductive (lift_typing typing) (Σr, φ) kn md)
  (hn : mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md = Some md')
  (ne : md.(ind_bodies) <> []).

Lemma mvp_norm_wf_arities : wf (arities_env (Σr, φ) kn md).1.
Proof. exact (wf_arities_env hu hrest fkn hud oi). Qed.

Lemma mvp_norm_oi : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σr, φ) kn md'.
Proof. exact (mvp_norm_on_inductive _ ncs kn (Σr, φ) md md' mvp_norm_wf_arities (fun _ => eq_refl) oi hn). Qed.

Lemma mvp_norm_wf : wf (positivity_criterion := mvp_triv_pc) Σn.
Proof.
  pose proof (wfr := wf_production_transfer mvp_triv_accepts Σr (MRSquash.box hu, hrest)).
  split; [exact wfr.1|]. cbn. constructor; [exact wfr.2|].
  destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [_ [e5 _ _ _ _]].
  refine (Build_on_global_decls_data _ _ _ _ _ _ fkn _ _); cbn.
  - rewrite e5. exact hud.
  - rewrite e5. exact mvp_norm_oi.
Qed.

Lemma mvp_norm_conv_up Γ t u A : convSpec0 typing (arities_env (Σr, φ) kn md) Γ t u A ->
  convSpec0 typing (Σn, φ) Γ t u A.
Proof.
  intros h.
  refine (PCUICCompletion.conv_complete (positivity_stable := mvp_triv_pst) (Σ := (Σn, φ)) (kn := kn) (md := md')
            mvp_norm_wf (or_introl eq_refl) _ _).
  - destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [_ [_ _ e7 _ _]].
    intros e. rewrite e in e7. destruct (mvp_omapi_nth _ _ _ _ e7) as [hl _].
    apply ne. destruct (ind_bodies md); [reflexivity|discriminate].
  - refine (weakening_env_convSpec0_lookup _ _ _ _ _ h _ _).
    unfold arities_env. cbn. rewrite (mvp_norm_arities _ _ _ _ _ hn).
    apply (lookup_agree_add Σr Σn). exact (mvp_lookup_agree_fresh Σr kn (InductiveDecl md') fkn).
Qed.

(** Every field of the declared block is convertible to its counterpart of
    the normalized block, in the context of the DECLARED fields before it. *)
Theorem mvp_norm_fields i b b' k c c' :
  nth_error md.(ind_bodies) i = Some b -> nth_error md'.(ind_bodies) i = Some b' ->
  nth_error b.(ind_ctors) k = Some c -> nth_error b'.(ind_ctors) k = Some c' ->
  tconv_ctx (Σn, φ) md.(ind_params) c.(cstr_args) c'.(cstr_args).
Proof.
  intros hb hb' hc hc'.
  destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [_ [_ _ e7 hpa _]].
  destruct (mvp_omapi_nth_rev _ _ _ _ e7 _ _ hb') as [b0 [hb0 hbb]]. cbn in hbb.
  assert (b0 = b) by congruence. subst b0.
  destruct (mvp_norm_body_inv _ _ _ _ _ _ _ hbb) as [cs' [hcs [_ eb']]]. subst b'. cbn in hc'.
  apply mvp_omap_All2 in hcs.
  destruct (All2_nth_error_Some_r _ _ hcs hc') as [c0 [hc0 hcc]].
  assert (c0 = c) by congruence. subst c0.
  unfold mvp_norm_ctor in hcc. destruct (mvp_omap _ (cstr_args c)) as [args'|] eqn:ha; [|discriminate].
  injection hcc as <-. cbn.
  pose proof (wfa := mvp_norm_wf_arities).
  pose proof (ob := Alli_nth_error _ _ _ _ _ _ (onInductives oi) hb).
  destruct (All2_nth_error_Some _ _ (onConstructors ob) hc) as [cu [_ oc]].
  destruct (on_ctype oc) as [_ [s' [ht _]]]. cbn in ht. rewrite (cstr_eq oc) in ht.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body (wfΣ := wfa) _ [] _ _ _ ht) as [T1 h1].
  pose proof (hw := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (wfΣ := wfa) _ _ _ _ _ h1).
  rewrite app_context_nil_l in hw.
  refine (tconv_ctx_map _ _ _ _ _ mvp_norm_conv_up _).
  refine (nconv_tconv _ _ _ _ _ hw).
  exact (mvp_norm_args_nconv _ ncs kn _ wfa (fun _ => eq_refl) _ _ _ ha).
Qed.

End Block.
