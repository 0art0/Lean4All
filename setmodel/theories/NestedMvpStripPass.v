(* Distributed under the terms of the MIT license. *)
(** * The lift-dropping pass on a block (run 13, (U))

    [mvp_strip_block kn md] replaces every constructor field
    [x : tUp s s' X] (declared at the sort [s']) whose body [X] is a container
    occurrence mentioning the block ([X = tInd ind u args], [ind] not of the
    block, [kn] occurring in [X]) by the field [x : X] declared at the sort
    [s], and rebuilds the stored constructor types by the formula of
    [cstr_eq].  Both sorts must be non-propositional.

    The pass is decidable and partial.  It refuses
    - a block with a let-in among its parameters or constructor fields;
    - a body with projections;
    - a block whose variance check fails once rebuilt.

    What is proved here, for a block [md] that is well formed at the trivial
    positivity criterion (the output of the normalizing pass):
    - [mvp_strip_on_inductive]: the result is well formed at the trivial
      criterion.  A stripped field lives at the SMALLER sort [s], so the
      constructor stays small ([s <= s' <= ind_sort]); the later fields, the
      indices and the conclusion are retyped by the identity substitution
      from the stripped context to the declared one, whose stripped position
      is typed by [type_Raise].
    The model reads [tUp _ _ X] as [X], so the interpretations of a declared
    field and of its stripped counterpart are equal by computation. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICClosedTyp PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses
  PCUICPositivityDefault PCUICConversionBoundary PCUICAnnotatedCumulTyping PCUICSigmaCalculus PCUICInstDef.
From MetaRocq.PCUIC Require PCUICEquality PCUICAlphaAdmissible PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require PCUICInstTyp PCUICWeakeningTyp.
From MetaRocq.SafeChecker Require Import PCUICTelescopeType.
From MetaRocq.SetModel Require SupportedNestedSpec.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpNormPass.
Set Default Goal Selector "!".

Section Pass.
Context (kn : kername).

(** The lift [tUp s s' X] is dropped: [X] is an occurrence of a container
    that mentions the block, and neither sort is propositional. *)
Definition mvp_strip_upb (s s' : sort) (X : term) : bool :=
  match X with
  | tInd ind _ _ => negb (ind.(inductive_mind) == kn) && negb (no_ind_occ kn X) &&
                    negb (Sort.is_propositional s) && negb (Sort.is_propositional s')
  | _ => false
  end.

Definition mvp_strip_decl (d : context_decl) : context_decl :=
  match d.(decl_body), d.(decl_type) with
  | None, tUp s s' X => if mvp_strip_upb s s' X && (d.(decl_sort) == s') then vass d.(decl_name) s X else d
  | _, _ => d
  end.

Definition mvp_strip_ctor (md : mutual_inductive_body) (i : nat) (b : one_inductive_body)
  (c : constructor_body) : constructor_body :=
  let args' := map mvp_strip_decl c.(cstr_args) in
  {| cstr_name := c.(cstr_name); cstr_args := args'; cstr_indices := c.(cstr_indices);
     cstr_type := mvp_ctor_type kn md i b args' c.(cstr_indices); cstr_arity := c.(cstr_arity) |}.

Definition mvp_strip_body (md : mutual_inductive_body) (i : nat) (b : one_inductive_body) :
  option one_inductive_body :=
  match b.(ind_projs) with
  | [] =>
    if forallb (fun c => forallb SupportedNestedSpec.is_assumption c.(cstr_args)) b.(ind_ctors) then
    Some {| ind_name := b.(ind_name); ind_indices := b.(ind_indices); ind_sort := b.(ind_sort);
            ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
            ind_ctors := map (mvp_strip_ctor md i b) b.(ind_ctors); ind_projs := [];
            ind_relevance := b.(ind_relevance) |}
    else None
  | _ => None
  end.

Definition mvp_strip_block (md : mutual_inductive_body) : option mutual_inductive_body :=
  match mvp_omapi (mvp_strip_body md) 0 md.(ind_bodies) with
  | Some bs' =>
    let md' := {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars);
                  ind_npars_rec := md.(ind_npars_rec); ind_params := md.(ind_params);
                  ind_bodies := bs'; ind_universes := md.(ind_universes);
                  ind_variance := md.(ind_variance) |} in
    if forallb SupportedNestedSpec.is_assumption md.(ind_params) && pcuic_inductive_variance_ok kn md' then Some md' else None
  | None => None
  end.

End Pass.

(** ** One declaration *)
Lemma mvp_strip_decl_cases kn d :
  (mvp_strip_decl kn d = d) +
  { s : sort & { s' : sort & { X : term |
      [/\ d = vass d.(decl_name) s' (tUp s s' X), mvp_strip_decl kn d = vass d.(decl_name) s X,
          Sort.is_propositional s = false & Sort.is_propositional s' = false] } } }.
Proof.
  unfold mvp_strip_decl. destruct d as [na [b|] ty ds]; cbn; [now left|].
  destruct ty; try (now left).
  destruct (mvp_strip_upb kn s s' ty && (ds == s')) eqn:e; [|now left].
  right. move/andP: e => [hu he]. have es : ds = s' by (now apply/eqb_spec). subst ds.
  exists s, s', ty. unfold mvp_strip_upb in hu. destruct ty; try discriminate.
  move/andP: hu => [/andP [_ h1] h2]. split; [reflexivity|reflexivity|now destruct s|now destruct s'].
Qed.

Lemma mvp_strip_decl_body kn d : (mvp_strip_decl kn d).(decl_body) = d.(decl_body).
Proof. destruct (mvp_strip_decl_cases kn d) as [->|[s [s' [X [e1 -> _ _]]]]]; [reflexivity|]. now rewrite e1. Qed.

Lemma mvp_strip_decl_name kn d : (mvp_strip_decl kn d).(decl_name) = d.(decl_name).
Proof. destruct (mvp_strip_decl_cases kn d) as [->|[s [s' [X [e1 -> _ _]]]]]; reflexivity. Qed.

Lemma mvp_strip_relevance (s s' : sort) : Sort.is_propositional s = false -> Sort.is_propositional s' = false ->
  relevance_of_sort s = relevance_of_sort s'.
Proof. destruct s, s'; cbn; try discriminate; reflexivity. Qed.

(** ** The stripped telescope *)
Section Ctx.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (kn : kername) (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma mvp_nth_assumption Γ x d : forallb SupportedNestedSpec.is_assumption Γ -> nth_error Γ x = Some d ->
  d.(decl_body) = None.
Proof.
  intros h hx. have hin := nth_error_In _ _ hx. move: (proj1 (forallb_forall _ _) h d hin).
  rw /SupportedNestedSpec.is_assumption. now destruct (decl_body d).
Qed.

(** The identity substitution from a context of assumptions, given the
    typing of each variable at its declared type. *)
Lemma mvp_well_subst_ids Γ0 Δ0 : forallb SupportedNestedSpec.is_assumption Γ0 ->
  (forall x d, nth_error Γ0 x = Some d -> Σ ;;; Δ0 |- tRel x : lift0 (S x) d.(decl_type)) ->
  Σ ;;; Δ0 ⊢ ids : Γ0.
Proof.
  intros ha h. split.
  - intros x d hx. rewrite subst_ids. exact (h x d hx).
  - intros x d hx b hb. rewrite (mvp_nth_assumption _ _ _ ha hx) in hb. discriminate.
Qed.

Lemma mvp_strip_ctx Γ Δ :
  forallb SupportedNestedSpec.is_assumption Γ -> forallb SupportedNestedSpec.is_assumption Δ ->
  wf_local Σ (Γ ,,, Δ) ->
  wf_local Σ (Γ ,,, map (mvp_strip_decl kn) Δ) ×
  (Σ ;;; Γ ,,, map (mvp_strip_decl kn) Δ ⊢ ids : Γ ,,, Δ) ×
  Forall (fun d => leq_sort (global_ext_constraints Σ) (mvp_strip_decl kn d).(decl_sort) d.(decl_sort) /\
                   Sort.is_propositional (mvp_strip_decl kn d).(decl_sort) = Sort.is_propositional d.(decl_sort)) Δ.
Proof.
  intros hΓ. induction Δ as [|d Δ ih]; intros hΔ hw.
  - cbn. split; [exact hw|split; [|constructor]].
    apply mvp_well_subst_ids; [exact hΓ|]. intros x d hx. exact (type_Rel _ _ _ _ hw hx).
  - cbn in hΔ. move/andP: hΔ => [hd0 hΔ].
    destruct (All_local_env_tip hw) as [hw0 hd].
    destruct (ih hΔ hw0) as [hw' [hs hF]].
    have hall : forallb SupportedNestedSpec.is_assumption (Γ ,,, Δ).
    { rw /app_context forallb_app hΔ hΓ. reflexivity. }
    (* the later positions, by weakening the substitution of the prefix *)
    have later : forall d', wf_local Σ (Γ ,,, map (mvp_strip_decl kn) Δ ,, d') ->
      forall x decl, nth_error (Γ ,,, Δ) x = Some decl ->
      Σ ;;; Γ ,,, map (mvp_strip_decl kn) Δ ,, d' |- tRel (S x) : lift0 (S (S x)) decl.(decl_type).
    { intros d' hw1 x decl hx. have h1 := hs.1 x decl hx. rewrite subst_ids in h1. cbn in h1.
      have h2 := PCUICWeakeningTyp.weakening Σ _ [d'] _ _ wfΣ hw1 h1. cbn in h2.
      rewrite (simpl_lift0 _ (S x)). exact (h2 _). }
    destruct d as [na [b|] A s]; [discriminate|].
    destruct (mvp_strip_decl_cases kn (vass na s A)) as [e|[s0 [s' [X [e1 e2 hp hp']]]]].
    + cbn [map]. rewrite e.
      have hA := unlift_TypUniv hd. cbn in hA.
      have hA' : Σ ;;; Γ ,,, map (mvp_strip_decl kn) Δ |- A : tSort s.
      { rewrite -(subst_ids A) -(subst_ids (tSort s)). exact (PCUICInstTyp.type_inst (Σ := Σ) (wfΣ := wfΣ) hw' hs hA). }
      have hw1 : wf_local Σ (Γ ,,, map (mvp_strip_decl kn) Δ ,, vass na s A).
      { refine (localenv_cons_abs hw' _).
        destruct hd as [_ [s1 [_ he]]]. cbn in he |- *. destruct he as [[es hr]]. cbn in es. subst s1.
        split; [exact tt|]. exists s. split; [exact hA'|]. constructor. split; [reflexivity|exact hr]. }
      split; [exact hw1|split].
      * apply mvp_well_subst_ids; [cbn; first [exact hall|rw hd0; exact hall]|].
        intros [|x] decl hx.
        -- exact (type_Rel _ _ 0 _ hw1 hx).
        -- exact (later _ hw1 x decl hx).
      * constructor; [|exact hF]. rewrite e. split; [reflexivity|reflexivity].
    + injection e1 as es eA. subst s A. cbn [map]. rewrite e2.
      have hA := unlift_TypUniv hd. cbn in hA.
      destruct (inversion_tUp hA) as [hX [hws' hle]].
      have hX' : Σ ;;; Γ ,,, map (mvp_strip_decl kn) Δ |- X : tSort s0.
      { rewrite -(subst_ids X) -(subst_ids (tSort s0)). exact (PCUICInstTyp.type_inst (Σ := Σ) (wfΣ := wfΣ) hw' hs hX). }
      have hw1 : wf_local Σ (Γ ,,, map (mvp_strip_decl kn) Δ ,, vass na s0 X).
      { refine (localenv_cons_abs hw' _).
        destruct hd as [_ [s1 [_ he]]]. cbn in he |- *. destruct he as [[es hr]]. cbn in es. subst s1.
        split; [exact tt|]. exists s0. split; [exact hX'|]. constructor. split; [reflexivity|].
        rewrite (mvp_strip_relevance _ _ hp hp'). exact hr. }
      split; [exact hw1|split].
      * apply mvp_well_subst_ids; [cbn; first [exact hall|rw hd0; exact hall]|].
        intros [|x] decl hx.
        -- cbn in hx. injection hx as <-. cbn.
           refine (type_Raise _ _ _ _ _ _ (type_Rel _ _ 0 _ hw1 eq_refl) _ hws' hle).
           exact (PCUICWeakeningTyp.weakening Σ _ [_] _ _ wfΣ hw1 hX').
        -- exact (later _ hw1 x decl hx).
      * constructor; [|exact hF]. rewrite e2. cbn. split; [exact hle|rewrite hp hp'; reflexivity].
Qed.

End Ctx.

(** ** Sort lists *)
Lemma mvp_strip_assumptions kn Δ : context_assumptions (map (mvp_strip_decl kn) Δ) = context_assumptions Δ.
Proof.
  induction Δ as [|d Δ ih]; [reflexivity|]. cbn. rewrite mvp_strip_decl_body ih. reflexivity.
Qed.

Lemma mvp_sorts_local_ctx_eq {cf : checker_flags} P Σ Γ Δ cu :
  forallb SupportedNestedSpec.is_assumption Δ -> sorts_local_ctx P Σ Γ Δ cu -> cu = assumption_sorts Δ.
Proof.
  induction Δ as [|d Δ ih] in cu |- *; cbn.
  - destruct cu; [reflexivity|]. intros _ [].
  - move=> /andP [hd hΔ]. destruct d as [na [b|] ty ds]; [discriminate|]. cbn.
    destruct cu as [|u cu]; [intros []|]. intros [h [_ [e]]]. subst u. f_equal. exact (ih _ hΔ h).
Qed.

Lemma mvp_strip_sorts_prop kn Δ :
  Forall (fun d => Sort.is_propositional (mvp_strip_decl kn d).(decl_sort) = Sort.is_propositional d.(decl_sort)) Δ ->
  forallb Sort.is_propositional (assumption_sorts (map (mvp_strip_decl kn) Δ)) =
  forallb Sort.is_propositional (assumption_sorts Δ).
Proof.
  induction 1 as [|d Δ hd hΔ ih]; [reflexivity|]. cbn. rewrite mvp_strip_decl_body.
  destruct (decl_body d); [exact ih|]. cbn. rewrite hd ih. reflexivity.
Qed.

Lemma mvp_strip_sorts_small kn φ s Δ :
  Forall (fun d => leq_sort φ (mvp_strip_decl kn d).(decl_sort) d.(decl_sort) /\
                   Sort.is_propositional (mvp_strip_decl kn d).(decl_sort) = Sort.is_propositional d.(decl_sort)) Δ ->
  Forall (fun a => Sort.is_propositional a \/ leq_sort φ a s) (assumption_sorts Δ) ->
  Forall (fun a => Sort.is_propositional a \/ leq_sort φ a s) (assumption_sorts (map (mvp_strip_decl kn) Δ)).
Proof.
  induction 1 as [|d Δ [hle hp] hΔ ih]; [auto|]. cbn. rewrite mvp_strip_decl_body.
  destruct (decl_body d); [exact ih|]. intros h. inversion h as [|? ? ha hr]; subst.
  constructor; [|exact (ih hr)]. rewrite hp. destruct ha as [ha|ha]; [now left|right].
  now transitivity (decl_sort d).
Qed.

Lemma mvp_it_body_sort {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ : global_env_ext) (wfΣ : wf Σ) d Δ :
  forall Γ s B T, SupportedNestedSpec.is_assumption d ->
  Σ ;;; Γ |- it_mkProd_or_LetIn (d :: Δ) s B : T -> Σ ;;; Γ ,,, (d :: Δ) |- B : tSort s.
Proof.
  intros Γ s B T hd h. rewrite it_mkProd_or_LetIn_cons in h.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σ) (wfΣ := wfΣ) _ _ _ _ _ h) as [T' h1].
  destruct d as [na [b|] ty ds]; [discriminate|]. cbn in h1.
  exact (PCUICTelescopeWf.inversion_Prod_codom (Σ := Σ) h1).
Qed.

(** ** The stripped block is a well-formed inductive *)
Section OnInd.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
#[local] Instance mvp_strip_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := gcc).
Context (kn : kername) (Σ : global_env_ext) (md md' : mutual_inductive_body).
Let Σa := arities_env Σ kn md.
Context (wfa : wf Σa.1).
Context (hpa : forallb SupportedNestedSpec.is_assumption md.(ind_params))
  (hpar : ind_params md' = ind_params md) (huni : ind_universes md' = ind_universes md)
  (har : arities_decl md' = arities_decl md) (hfin : ind_finite md' = ind_finite md).

Lemma mvp_strip_on_constructor i b b' c cu :
  ind_sort b' = ind_sort b -> ind_relevance b' = ind_relevance b ->
  relevance_of_sort (ind_sort b) = ind_relevance b ->
  forallb SupportedNestedSpec.is_assumption (cstr_args c) ->
  on_constructor (pc := mvp_triv_pc) (lift_typing typing) Σ kn md i b b.(ind_indices) c cu ->
  on_constructor (pc := mvp_triv_pc) (lift_typing typing) Σ kn md' i b' b.(ind_indices)
    (mvp_strip_ctor kn md i b c) (assumption_sorts (map (mvp_strip_decl kn) (cstr_args c))).
Proof.
  intros hs hr hrc hca oc.
  destruct (on_ctype oc) as [_ [s' [ht hrel]]]. cbn in ht.
  rewrite (cstr_eq oc) in ht.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σa) (wfΣ := wfa) _ [] _ _ _ ht) as [T1 h1].
  pose proof (hw := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (Σ := Σa) (wfΣ := wfa) _ _ _ _ _ h1).
  rewrite app_context_nil_l in hw h1.
  destruct (mvp_strip_ctx kn Σa wfa _ _ hpa hca hw) as [hw' [hsub hF]].
  have hB' : cstr_args c <> [] -> Σa ;;; ind_params md ,,, map (mvp_strip_decl kn) (cstr_args c) |- cstr_concl kn md i c : tSort (ind_sort b).
  { intros hne. have hB : Σa ;;; ind_params md ,,, cstr_args c |- cstr_concl kn md i c : tSort (ind_sort b).
    { destruct (cstr_args c) as [|d Δ] eqn:ea; [congruence|]. cbn in hca. move/andP: hca => [hd _].
      exact (mvp_it_body_sort Σa wfa _ _ _ _ _ _ hd h1). }
    rewrite -(subst_ids (cstr_concl kn md i c)) -(subst_ids (tSort (ind_sort b))).
    exact (PCUICInstTyp.type_inst (Σ := Σa) (wfΣ := wfa) hw' hsub hB). }
  assert (ear : arities_env Σ kn md' = Σa) by (unfold Σa, arities_env; now rewrite har).
  have hlen : #|map (mvp_strip_decl kn) (cstr_args c)| = #|cstr_args c| by apply List.length_map.
  have hty : cstr_type (mvp_strip_ctor kn md i b c) =
    it_mkProd_or_LetIn (ind_params md) (it_sort_of_prod (map (mvp_strip_decl kn) (cstr_args c)) (ind_sort b))
      (it_mkProd_or_LetIn (map (mvp_strip_decl kn) (cstr_args c)) (ind_sort b) (cstr_concl kn md i c)).
  { cbn. unfold mvp_ctor_type, cstr_concl. cbn. rewrite hlen. reflexivity. }
  constructor.
  - cbn. rewrite mvp_strip_assumptions. exact (cstr_args_length oc).
  - rewrite hty hpar hs. unfold cstr_concl, abstract_ind_instance. cbn. rewrite hpar huni hlen. reflexivity.
  - rewrite ear hr hty. split; [exact tt|].
    destruct (cstr_args c) as [|d0 Δ0] eqn:ea.
    + (* no field: the constructor type is the declared one *)
      exists s'. split; [|exact hrel]. cbn. exact ht.
    + exists (it_sort_of_prod (ind_params md) (it_sort_of_prod (map (mvp_strip_decl kn) (d0 :: Δ0)) (ind_sort b))).
      have hB'' := hB' ltac:(discriminate).
      split.
      * cbn. refine (type_it_mkProd_or_LetIn wfa (ind_params md) [] _ _ _ _).
        -- rewrite app_context_nil_l. exact (wf_local_app_l _ _ _ hw').
        -- rewrite app_context_nil_l. exact (type_it_mkProd_or_LetIn wfa _ _ _ _ hw' hB'').
      * constructor; split; [exact I|]. rewrite !relevance_it_sort_of_prod. exact hrc.
  - rewrite ear hpar. exact (sorts_local_ctx_of_wf_local (Σ := Σa) _ hw').
  - rewrite ear hpar. cbn. rewrite hlen. refine (mvp_ctx_inst_map _ _ _ _ _ _ (on_cindices oc) _).
    intros t T [ht0 [s0 [hT hb]]]. cbn in ht0, hT.
    split; [|exists s0; split; [|exact hb]]; cbn.
    + rewrite -(subst_ids t) -(subst_ids T). exact (PCUICInstTyp.type_inst (Σ := Σa) (wfΣ := wfa) hw' hsub ht0).
    + rewrite -(subst_ids T) -(subst_ids (tSort s0)). exact (PCUICInstTyp.type_inst (Σ := Σa) (wfΣ := wfa) hw' hsub hT).
  - exact tt.
  - exact I.
Qed.

Lemma mvp_ctor_wf i b c cu :
  on_constructor (pc := mvp_triv_pc) (lift_typing typing) Σ kn md i b b.(ind_indices) c cu ->
  wf_local Σa (ind_params md ,,, cstr_args c).
Proof.
  intros oc. destruct (on_ctype oc) as [_ [s' [ht _]]]. cbn in ht. rewrite (cstr_eq oc) in ht.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body (Σ := Σa) (wfΣ := wfa) _ [] _ _ _ ht) as [T1 hb1].
  pose proof (hw := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (Σ := Σa) (wfΣ := wfa) _ _ _ _ _ hb1).
  rewrite app_context_nil_l in hw. exact hw.
Qed.

Lemma mvp_strip_cover k cs i b :
  check_sprop_elimination k cs -> check_sprop_elimination k (map (mvp_strip_ctor kn md i b) cs).
Proof.
  unfold check_sprop_elimination. destruct k as [[]|]; auto.
  all: destruct cs as [|c [|c1 cs]]; cbn; auto.
  all: intros hcov n d' hn hb hrel; cbn in hn |- *.
  all: apply nth_error_map_Some_inv in hn as [d [hd ->]] || (rewrite nth_error_map in hn;
         destruct (nth_error (cstr_args c) n) as [d|] eqn:hd; [|discriminate]; injection hn as <-).
  all: refine (hcov n d hd _ _); [rewrite -(mvp_strip_decl_body kn d); exact hb
        |rewrite -(mvp_strip_decl_name kn d); exact hrel].
Qed.

Lemma mvp_strip_on_ctors i b b' :
  ind_sort b' = ind_sort b -> ind_relevance b' = ind_relevance b ->
  relevance_of_sort (ind_sort b) = ind_relevance b -> forall cs cus,
  forallb (fun c => forallb SupportedNestedSpec.is_assumption c.(cstr_args)) cs ->
  All2 (on_constructor (pc := mvp_triv_pc) (lift_typing typing) Σ kn md i b b.(ind_indices)) cs cus ->
  All2 (on_constructor (pc := mvp_triv_pc) (lift_typing typing) Σ kn md' i b' b.(ind_indices))
    (map (mvp_strip_ctor kn md i b) cs) (map (fun c => assumption_sorts (map (mvp_strip_decl kn) (cstr_args c))) cs).
Proof.
  intros hs hr hrc cs cus hca hall.
  induction hall as [|c cu cs cus oc hrest ih]; cbn; constructor; cbn in hca; move/andP: hca => [hc hca'].
  - exact (mvp_strip_on_constructor i b b' c cu hs hr hrc hc oc).
  - exact (ih hca').
Qed.

Lemma mvp_strip_on_body i b b' :
  on_ind_body (pc := mvp_triv_pc) (lift_typing typing) Σ kn md i b -> mvp_strip_body kn md i b = Some b' ->
  on_ind_body (pc := mvp_triv_pc) (lift_typing typing) Σ kn md' i b'.
Proof.
  intros ob. unfold mvp_strip_body. destruct (ind_projs b) eqn:hp; [|discriminate].
  destruct (forallb _ (ind_ctors b)) eqn:hca; [|discriminate]. intros [= <-].
  pose proof (hall := onConstructors ob).
  refine (@Build_on_ind_body _ _ _ _ _ _ _ _ _ _
            (map (fun c => assumption_sorts (map (mvp_strip_decl kn) (cstr_args c))) (ind_ctors b)) _ _ _ _); cbn.
  - rewrite hpar. exact (ind_arity_eq ob).
  - rewrite hpar. exact (ind_type_sort_eq ob).
  - exact (onArity ob).
  - refine (mvp_strip_on_ctors i b _ _ _ (ind_relevance_compat ob) _ _ hca hall); reflexivity.
  - exact tt.
  - destruct (ind_sorts ob) as [[h1] [h2]]. split.
    + constructor. destruct h1 as [h1|[hk hn]]; [now left|right]. split; [exact hk|].
      destruct hall; [reflexivity|discriminate].
    + constructor. revert h2. destruct (Sort.to_family (ind_sort b)).
      * apply mvp_strip_cover.
      * (* propositional: the elimination is computed from the same sorts *)
        enough (e : elim_sort_prop_ind (ind_finite md)
                      (map (fun c => assumption_sorts (map (mvp_strip_decl kn) (cstr_args c))) (ind_ctors b))
                    = elim_sort_prop_ind (ind_finite md) (ind_cunivs ob)) by (rewrite ?hfin e; auto).
        destruct hall as [|c cu cs cus oc [|c1 cu1 cs1 cus1 oc1 hr]]; try reflexivity.
        cbn. cbn in hca. move/andP: hca => [hc _].
        rewrite (mvp_sorts_local_ctx_eq _ _ _ _ _ hc (on_cargs oc)).
        pose proof (hw := mvp_ctor_wf i b c cu oc).
        destruct (mvp_strip_ctx kn Σa wfa _ _ hpa hc hw) as [_ [_ hF]].
        rewrite mvp_strip_sorts_prop; [|reflexivity].
        eapply Forall_impl; [exact hF|]. intros d [_ e]. exact e.
      * (* a type: the stripped fields are no larger *)
        unfold check_constructors_smaller. intros h. clear hp h1.
        induction hall as [|c cu cs cus oc hrest ih]; cbn; constructor; inversion h as [|? ? hcu hcus]; subst.
        -- cbn in hca. move/andP: hca => [hc _].
           pose proof (hw := mvp_ctor_wf i b c cu oc).
           destruct (mvp_strip_ctx kn Σa wfa _ _ hpa hc hw) as [_ [_ hF]].
           rewrite (mvp_sorts_local_ctx_eq _ _ _ _ _ hc (on_cargs oc)) in hcu.
           exact (mvp_strip_sorts_small kn _ _ _ hF hcu).
        -- cbn in hca. move/andP: hca => [_ hca']. exact (ih hca' hcus).
  - exact (ind_relevance_compat ob).
Qed.

End OnInd.

(** ** The block *)
Lemma mvp_strip_block_inv kn md md' : mvp_strip_block kn md = Some md' ->
  [/\ md'.(ind_finite) = md.(ind_finite), md'.(ind_npars) = md.(ind_npars),
      md'.(ind_npars_rec) = md.(ind_npars_rec) & md'.(ind_params) = md.(ind_params)] /\
  [/\ md'.(ind_universes) = md.(ind_universes), md'.(ind_variance) = md.(ind_variance),
      mvp_omapi (mvp_strip_body kn md) 0 md.(ind_bodies) = Some md'.(ind_bodies),
      forallb SupportedNestedSpec.is_assumption md.(ind_params) = true &
      pcuic_inductive_variance_ok kn md' = true].
Proof.
  unfold mvp_strip_block. destruct (mvp_omapi _ 0 (ind_bodies md)) as [bs'|] eqn:hb; [|discriminate].
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:hc; [|discriminate] end.
  intros [= <-]. move/andP: hc => [hpa hv]. cbn. now repeat split.
Qed.

Lemma mvp_strip_body_arity kn md i b b' : mvp_strip_body kn md i b = Some b' -> arities_body b' = arities_body b.
Proof.
  unfold mvp_strip_body. destruct (ind_projs b); [|discriminate].
  destruct (forallb _ _); [|discriminate]. intros [= <-]. reflexivity.
Qed.

Lemma mvp_strip_arities kn md md' : mvp_strip_block kn md = Some md' -> arities_decl md' = arities_decl md.
Proof.
  intros h. destruct (mvp_strip_block_inv _ _ _ h) as [[e1 e2 e3 e4] [e5 e6 e7 _ _]].
  unfold arities_decl. rewrite e1 e2 e3 e4 e5 e6. f_equal.
  exact (mvp_omapi_map _ arities_body arities_body _ (fun i x y hy => mvp_strip_body_arity _ _ _ _ _ hy) _ _ e7).
Qed.

Theorem mvp_strip_on_inductive {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  kn (Σ : global_env_ext) md md' :
  wf (arities_env Σ kn md).1 ->
  on_inductive (pc := mvp_triv_pc) (lift_typing typing) Σ kn md -> mvp_strip_block kn md = Some md' ->
  on_inductive (pc := mvp_triv_pc) (lift_typing typing) Σ kn md'.
Proof.
  intros wfa oi h. pose proof (har := mvp_strip_arities _ _ _ h).
  destruct (mvp_strip_block_inv _ _ _ h) as [[e1 e2 e3 e4] [e5 e6 e7 hpa hv]].
  constructor.
  - apply forall_nth_error_Alli. intros i b' hb'. cbn.
    destruct (mvp_omapi_nth_rev _ _ _ _ e7 _ _ hb') as [b [hb hbb]]. cbn in hbb.
    exact (mvp_strip_on_body kn Σ md md' wfa hpa e4 e5 har e1 i b b'
             (Alli_nth_error _ _ _ _ _ _ (onInductives oi) hb) hbb).
  - rewrite e4. exact (onParams oi).
  - rewrite e4 e2. exact (onNpars oi).
  - exact hv.
  - rewrite e3 e2. exact (onNparsRec oi).
Qed.

(** ** The normalized then stripped block, in the environment it extends *)
Section Block.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context (univs : ContextSet.t) (retro : Retroknowledge.t) (rest : global_declarations) (kn : kername)
  (md md1 md2 : mutual_inductive_body) (ncs : list (term × mvp_nc)).
Let Σr := mk_global_env univs rest retro.
Let φ := md.(ind_universes).
Let Σn : global_env := mk_global_env univs ((kn, InductiveDecl md2) :: rest) retro.
Context (hu : on_global_univs univs) (hrest : on_global_decls (lift_typing typing) univs retro rest)
  (fkn : fresh_global kn rest) (hud : on_udecl univs φ)
  (oi : on_inductive (lift_typing typing) (Σr, φ) kn md)
  (hn : mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md = Some md1)
  (hs : mvp_strip_block kn md1 = Some md2)
  (ne : md.(ind_bodies) <> []).

Lemma mvp_ns_arities : arities_decl md2 = arities_decl md.
Proof. rewrite (mvp_strip_arities _ _ _ hs). exact (mvp_norm_arities _ _ _ _ _ hn). Qed.

Lemma mvp_ns_oi : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (Σr, φ) kn md2.
Proof.
  refine (mvp_strip_on_inductive kn (Σr, φ) md1 md2 _ _ hs).
  - unfold arities_env. cbn. rewrite (mvp_norm_arities _ _ _ _ _ hn). exact (wf_arities_env hu hrest fkn hud oi).
  - exact (mvp_norm_oi univs retro rest kn md md1 ncs hu hrest fkn hud oi hn).
Qed.

Lemma mvp_ns_wf : wf (positivity_criterion := mvp_triv_pc) Σn.
Proof.
  pose proof (wfr := wf_production_transfer mvp_triv_accepts Σr (MRSquash.box hu, hrest)).
  split; [exact wfr.1|]. cbn. constructor; [exact wfr.2|].
  destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [_ [e5 _ _ _ _]].
  destruct (mvp_strip_block_inv _ _ _ hs) as [_ [e5' _ _ _ _]].
  refine (Build_on_global_decls_data _ _ _ _ _ _ fkn _ _); cbn.
  - rewrite e5' e5. exact hud.
  - rewrite e5' e5. exact mvp_ns_oi.
Qed.

Lemma mvp_ns_conv_up Γ t u A : convSpec0 typing (arities_env (Σr, φ) kn md) Γ t u A ->
  convSpec0 typing (Σn, φ) Γ t u A.
Proof.
  intros h.
  refine (PCUICCompletion.conv_complete (positivity_stable := mvp_triv_pst) (Σ := (Σn, φ)) (kn := kn) (md := md2)
            mvp_ns_wf (or_introl eq_refl) _ _).
  - destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [_ [_ _ e7 _ _]].
    destruct (mvp_strip_block_inv _ _ _ hs) as [_ [_ _ e7' _ _]].
    intros e. rewrite e in e7'. destruct (mvp_omapi_nth _ _ _ _ e7') as [hl _].
    destruct (mvp_omapi_nth _ _ _ _ e7) as [hl' _].
    apply ne. destruct (ind_bodies md); [reflexivity|]. cbn in hl'.
    destruct (ind_bodies md1); [discriminate|discriminate].
  - refine (weakening_env_convSpec0_lookup _ _ _ _ _ h _ _).
    unfold arities_env. cbn. rewrite mvp_ns_arities.
    apply (lookup_agree_add Σr Σn). exact (mvp_lookup_agree_fresh Σr kn (InductiveDecl md2) fkn).
Qed.

(** The declared fields against the normalized ones, now in the environment
    of the stripped block. *)
Theorem mvp_ns_fields i b b' k c c' :
  nth_error md.(ind_bodies) i = Some b -> nth_error md1.(ind_bodies) i = Some b' ->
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
  pose proof (wfa := wf_arities_env hu hrest fkn hud oi).
  pose proof (ob := Alli_nth_error _ _ _ _ _ _ (onInductives oi) hb).
  destruct (All2_nth_error_Some _ _ (onConstructors ob) hc) as [cu [_ oc]].
  destruct (on_ctype oc) as [_ [s' [ht _]]]. cbn in ht. rewrite (cstr_eq oc) in ht.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body (wfΣ := wfa) _ [] _ _ _ ht) as [T1 h1].
  pose proof (hw := PCUICTelescopeWf.it_mkProd_or_LetIn_wf_local (wfΣ := wfa) _ _ _ _ _ h1).
  rewrite app_context_nil_l in hw.
  refine (tconv_ctx_map _ _ _ _ _ mvp_ns_conv_up _).
  refine (nconv_tconv _ _ _ _ _ hw).
  exact (mvp_norm_args_nconv _ ncs kn _ wfa (fun _ => eq_refl) _ _ _ ha).
Qed.

End Block.

(** A stripped field was a lift of a container occurrence of another
    inductive. *)
Lemma mvp_strip_decl_ind kn d : (mvp_strip_decl kn d = d) \/
  exists s s' ind u args, d.(decl_type) = tUp s s' (tInd ind u args) /\ ind.(inductive_mind) <> kn.
Proof.
  unfold mvp_strip_decl. destruct (decl_body d); [now left|].
  destruct (decl_type d) eqn:et; try (now left).
  match goal with |- context [mvp_strip_upb kn ?s ?s' ?X] => destruct X eqn:eX end;
    cbn; try (now left).
  match goal with |- context [inductive_mind ?ind == kn] =>
    destruct (eqb_spec (inductive_mind ind) kn) as [e|ne] end;
    cbn; [now left|].
  right. do 5 eexists. split; [reflexivity|exact ne].
Qed.
