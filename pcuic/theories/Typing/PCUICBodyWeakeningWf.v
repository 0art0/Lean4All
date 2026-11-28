(* Distributed under the terms of the MIT license. *)
(** Well-formedness of a global environment survives giving back the bodies
    that were dropped from it.

    [strip_rel retro typed Σs Σ] relates a list of declarations [Σs] to a
    list [Σ] entry by entry: an entry is either the same in both, or a
    constant of [Σ] whose copy in [Σs] has no body ([strip_constant]).  A
    dropped constant is no quotient constant and no primitive constant of
    [retro], and [typed] records whatever the producer of [Σs] knows about
    the dropped body; the theorem asks it to give the full declaration's
    typing in the full prefix.

    [strip_on_global_env] says that if [Σs] is well formed (production
    positivity criterion) then so is [Σ]: every derivation over a prefix of
    [Σs] is one over the matching prefix of [Σ] by [body_weakening_env_all],
    the production positivity criterion only gains [pos_delta] steps, and
    the dropped constants come with their typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils
  PCUICTyping PCUICGuardSpecification PCUICGuardObligations PCUICCumulativitySpec
  PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICPositivityReduction
  PCUICPositivitySpecification PCUICPositivityDefault PCUICBodyWeakeningEnv.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect.

Set Default Goal Selector "!".
Implicit Types (cf : checker_flags).

(** The bodiless copy of a constant. *)
Definition strip_constant (d : constant_body) : constant_body :=
  {| cst_type := d.(cst_type); cst_body := None; cst_universes := d.(cst_universes);
     cst_relevance := d.(cst_relevance); cst_quot := d.(cst_quot);
     cst_height := d.(cst_height); cst_abbrev := d.(cst_abbrev); cst_opaque := d.(cst_opaque) |}.

(** [kn] is no primitive constant of [retro]. *)
Definition not_primitive (retro : Retroknowledge.t) (kn : kername) : Prop :=
  forall p, primitive_constant {| universes := ContextSet.empty; declarations := [];
    retroknowledge := retro |} p <> Some kn.

Definition strip_env univs retro (Σ : global_declarations) : global_env :=
  {| universes := univs; declarations := Σ; retroknowledge := retro |}.

Inductive strip_rel (retro : Retroknowledge.t)
    (typed : global_declarations -> kername -> constant_body -> Type) :
    global_declarations -> global_declarations -> Type :=
| strip_nil : strip_rel retro typed [] []
| strip_keep Σs Σ kn d : strip_rel retro typed Σs Σ ->
    strip_rel retro typed ((kn, d) :: Σs) ((kn, d) :: Σ)
| strip_drop Σs Σ kn d : strip_rel retro typed Σs Σ ->
    d.(cst_quot) = None -> not_primitive retro kn -> typed Σ kn d ->
    strip_rel retro typed ((kn, ConstantDecl (strip_constant d)) :: Σs)
      ((kn, ConstantDecl d) :: Σ).

Section StripFacts.
  Context (retro : Retroknowledge.t)
    (typed : global_declarations -> kername -> constant_body -> Type).

  Lemma strip_rel_names Σs Σ : strip_rel retro typed Σs Σ -> map fst Σs = map fst Σ.
  Proof. induction 1; cbn; congruence. Qed.

  (** A lookup in the stripped list finds the same declaration, or the
      stripped copy of a dropped constant. *)
  Lemma strip_rel_lookup Σs Σ c ds : strip_rel retro typed Σs Σ ->
    lookup_global Σs c = Some ds ->
    exists d, lookup_global Σ c = Some d /\
      (d = ds \/ exists df, d = ConstantDecl df /\ ds = ConstantDecl (strip_constant df) /\
        df.(cst_quot) = None /\ not_primitive retro c).
  Proof.
    induction 1; cbn; [discriminate|..].
    all: destruct (eqb_spec c kn) as [->|ne]; [|exact IHX].
    - intros [= <-]. eexists; split; [reflexivity|now left].
    - intros [= <-]. eexists; split; [reflexivity|right]. eexists; repeat split; eauto.
  Qed.

  Lemma strip_rel_lookup_none Σs Σ c : strip_rel retro typed Σs Σ ->
    lookup_global Σ c = None -> lookup_global Σs c = None.
  Proof.
    intros h. rw -!lookup_global_None (strip_rel_names _ _ h). exact id.
  Qed.

  Lemma strip_rel_in_inductive Σs Σ kn m : strip_rel retro typed Σs Σ ->
    In (kn, InductiveDecl m) Σs -> In (kn, InductiveDecl m) Σ.
  Proof.
    induction 1; cbn; [easy|..]; intros [h|h];
      first [right; now apply IHX | inversion h; subst; now left].
  Qed.

  Context (univs : ContextSet.t).
  Local Abbreviation env := (strip_env univs retro).

  Lemma strip_rel_inductive_lookup Σs Σ : strip_rel retro typed Σs Σ ->
    inductive_lookup_agree (env Σs) (env Σ).
  Proof.
    intros h kn m hl. destruct (strip_rel_lookup _ _ _ _ h hl) as [d [hd [->|[df [_ [? _]]]]]].
    - exact hd.
    - discriminate.
  Qed.

  Lemma strip_rel_body_agree Σs Σ : strip_rel retro typed Σs Σ -> NoDup (map fst Σs) ->
    body_agree (env Σs) (env Σ).
  Proof.
    intros h nd.
    have nd' : NoDup (map fst Σ) by rw -(strip_rel_names _ _ h).
    constructor.
    - apply incl_cs_refl.
    - apply Retroknowledge.extends_refl.
    - now apply strip_rel_inductive_lookup.
    - intros kn m. now apply strip_rel_in_inductive.
    - intros c ds hin.
      exists (match lookup_global Σ c with Some (ConstantDecl d') => d' | _ => ds end).
      unfold declared_constant in *; cbn in *.
      apply lookup_global_Some_iff_In_NoDup in hin; [|exact nd].
      destruct (strip_rel_lookup _ _ _ _ h hin) as [d [hd [->|[df [-> [[= ->] [hq _]]]]]]];
        rw hd; (split; [now apply lookup_global_Some_iff_In_NoDup|]).
      + now left.
      + right. cbn. repeat split; auto.
    - intros p c ds hp hin. unfold declared_constant in *; cbn in *.
      apply lookup_global_Some_iff_In_NoDup in hin; [|exact nd].
      apply lookup_global_Some_iff_In_NoDup; [exact nd'|].
      destruct (strip_rel_lookup _ _ _ _ h hin) as [d [hd [->|[df [-> [_ [_ hn]]]]]]];
        [exact hd|].
      now destruct (hn p).
  Qed.

  (** A constant that has a body in the stripped list has it in the full one. *)
  Lemma strip_rel_lookup_body Σs Σ c d b : strip_rel retro typed Σs Σ ->
    lookup_global Σs c = Some (ConstantDecl d) -> d.(cst_body) = Some b ->
    lookup_global Σ c = Some (ConstantDecl d).
  Proof.
    intros h hl hb. destruct (strip_rel_lookup _ _ _ _ h hl) as [d' [hd [->|[df [-> [[= ->] _]]]]]].
    - exact hd.
    - discriminate.
  Qed.
End StripFacts.

(** ** The production positivity criterion only gains unfoldings *)

Lemma positivity_step_strip (Σ Σ' : global_env) φ Γ t u :
  (forall c d b, lookup_env Σ c = Some (ConstantDecl d) -> d.(cst_body) = Some b ->
    lookup_env Σ' c = Some (ConstantDecl d)) ->
  inductive_lookup_agree Σ Σ' ->
  positivity_step (Σ, φ) Γ t u -> positivity_step (Σ', φ) Γ t u.
Proof.
  intros body ind step.
  assert (inductive : forall i md id, lookup_inductive Σ i = Some (md, id) ->
    lookup_inductive Σ' i = Some (md, id)).
  { intros i md idecl. unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen.
    destruct (lookup_env Σ (inductive_mind i)) as [[|m]|] eqn:found; try discriminate.
    rw (ind _ _ found). exact (fun h => h). }
  induction step.
  - apply pos_beta.
  - apply pos_zeta.
  - eapply pos_delta; [|eassumption..]. eapply body; eassumption.
  - eapply pos_iota; [|eassumption..]. now apply inductive.
  - eapply pos_cofix_proj; eassumption.
  - eapply pos_proj; eassumption.
  - eapply pos_fix; eassumption.
  - eapply pos_fix_arg; eassumption.
  - apply pos_up_app.
  - eapply pos_up_case; [|eassumption..]. now apply inductive.
  - apply pos_up_proj.
  - eapply pos_up_fix_arg; eassumption.
  - now apply pos_step_app.
  - eapply pos_step_case; [|eassumption..]. now apply inductive.
  - now apply pos_step_proj.
  - now apply pos_step_upA.
  - eapply pos_upA_beta; eassumption.
  - eapply pos_upA_app; eassumption.
  - eapply pos_upA_case; [|eassumption..]. now apply inductive.
  - now apply pos_upA_proj.
  - eapply pos_upA_fix_arg; eassumption.
  - apply pos_upA_up.
  - eapply pos_upA_cofix; eassumption.
Qed.

Lemma positivity_reduction_strip (Σ Σ' : global_env) φ Γ t u :
  (forall c d b, lookup_env Σ c = Some (ConstantDecl d) -> d.(cst_body) = Some b ->
    lookup_env Σ' c = Some (ConstantDecl d)) ->
  inductive_lookup_agree Σ Σ' ->
  positivity_reduction (Σ, φ) Γ t u -> positivity_reduction (Σ', φ) Γ t u.
Proof.
  intros body ind red. induction red.
  - apply pos_red_refl.
  - eapply pos_red_step; [|eassumption].
    eapply positivity_step_strip; eassumption.
Qed.

Lemma positive_constructor_body {cf} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    {gbs : GuardBodyStable} (Σ Σ' : global_env) φ kn md i T :
  body_agree Σ Σ' ->
  (forall c d b, lookup_env Σ c = Some (ConstantDecl d) -> d.(cst_body) = Some b ->
    lookup_env Σ' c = Some (ConstantDecl d)) ->
  (forall name, lookup_env Σ' name = None -> lookup_env Σ name = None) ->
  comparison_positive_constructor (convSpec0 typing) (Σ, φ) kn md i [] T ->
  comparison_positive_constructor (convSpec0 typing) (Σ', φ) kn md i [] T.
Proof.
  intros ba body fresh positive.
  eapply comparison_positive_constructor_impl; [| | | | | |exact positive].
  - intros. eapply positivity_reduction_strip; [exact body|exact (ba_inductive _ _ ba)|eassumption].
  - intros univs Γ t u A converted.
    exact ((body_weakening_env_all Σ univs).2 _ _ _ _ converted Σ' ba).
  - intros. eapply positivity_reduction_strip; [exact body|exact (ba_inductive _ _ ba)|eassumption].
  - intros. now eapply body_agree_declared_inductive.
  - exact fresh.
  - intros Γ t captures. eapply nested_capture_free_lookup; [exact fresh|exact captures].
Qed.

(** ** [on_global_decl_impl_full] with constants looked up up to their body

    Only the quotient constants a quotient declaration names are looked up,
    and the stripping keeps those. *)
Lemma on_global_decl_impl_body {pc : PositivityCriterion} {cf : checker_flags} P1 P2
    (Σ Σ' : global_env_ext) kn d :
  (forall Γ j, P1 Σ Γ j -> P2 Σ' Γ j) ->
  (forall mdecl Γ j, d = InductiveDecl mdecl ->
    P1 (arities_env Σ kn mdecl) Γ j -> P2 (arities_env Σ' kn mdecl) Γ j) ->
  (forall u, wf_sort Σ u -> wf_sort Σ' u) ->
  (forall l s, @check_constructors_smaller (global_ext_constraints Σ) l s ->
    @check_constructors_smaller (global_ext_constraints Σ) l s ->
    @check_constructors_smaller (global_ext_constraints Σ') l s) ->
  (forall md, positive_inductive Σ kn md -> positive_inductive Σ' kn md) ->
  Retroknowledge.extends Σ.1.(retroknowledge) Σ'.1.(retroknowledge) ->
  (forall c d k, lookup_env Σ.1 c = Some (ConstantDecl d) -> d.(cst_quot) = Some k ->
    lookup_env Σ'.1 c = Some (ConstantDecl d)) ->
  inductive_lookup_agree Σ.1 Σ'.1 ->
  @on_global_decl _ P1 Σ kn d -> @on_global_decl _ P2 Σ' kn d.
Proof.
  intros XP XPar Xu Xc Xpos Xretro XlookupQ XlookupI Xv.
  destruct d; simpl.
  - destruct Xv as [Xv [Xq]]. split; [apply XP => //|]. constructor.
    move: Xq. rw /on_quot_decl. destruct c.(cst_quot) as [k|] => //.
    intros [hb [hu [hs hn]]]. split; [exact hb|]. split; [exact hu|].
    split; [eapply quot_schema_extends; eassumption|].
    assert (Xname : forall name k',
      quot_name_kind Σ.1 name k' ->
      forall name', option_extends name name' -> quot_name_kind Σ'.1 name' k').
    { intros [c'|] k' hn' name' ext; [|destruct hn'].
      depelim ext. cbn in hn' |- *.
      destruct (lookup_env Σ.1 c') as [[d'|]|] eqn:hl => //.
      rw (XlookupQ _ _ _ hl hn'). exact hn'. }
    assert (Xsame : forall name name', name = Some kn -> option_extends name name' -> name' = Some kn).
    { intros name name' -> ext. now depelim ext. }
    assert (Xeq : forall name, quot_eq_shape Σ.1 name ->
      forall name', option_extends name name' -> quot_eq_shape Σ'.1 name').
    { intros [e|] he' name' ext; [|destruct he'].
      depelim ext. cbn in he' |- *.
      destruct (lookup_env Σ.1 e) as [[|m]|] eqn:hl => //.
      rw (XlookupI _ _ hl). exact he'. }
    destruct Xretro as [_ [_ [_ [_ [hq [hm he]]]]]].
    destruct k; cbn in hn |- * => //.
    + exact (Xsame _ _ hn hq).
    + exact (conj (Xsame _ _ (proj1 hn) hm) (Xname _ _ (proj2 hn) _ hq)).
    + exact (conj (Xname _ _ (proj1 hn) _ hq)
        (conj (Xname _ _ (proj1 (proj2 hn)) _ hm) (Xeq _ (proj2 (proj2 hn)) _ he))).
    + exact (conj (Xname _ _ (proj1 hn) _ hq) (Xname _ _ (proj2 hn) _ hm)).
  - revert Xv. intros [onI onP onNP onV onNR positive].
    assert (onPos : (arities_decl m = m) + positive_inductive Σ' kn m).
    { destruct positive as [stage|positive]; [now left|right; now apply Xpos]. }
    constructor; auto.
    2: { eapply All_local_env_impl with (1 := onP). intros; apply XP => //. }
    eapply Alli_impl; tea. intros.
    refine {| ind_arity_eq := X.(ind_arity_eq);
              ind_type_sort_eq := X.(ind_type_sort_eq);
              ind_cunivs := X.(ind_cunivs) |}.
    + eapply XP => //. now apply onArity in X.
    + pose proof X.(onConstructors) as X1.
      apply All2_impl with (1 := X1).
      intros ? ? [hl he hct hca hci hlet]; unshelve econstructor; eauto.
      * apply XPar; eauto.
      * eapply sorts_local_ctx_impl with (1 := hca).
        intros; apply XPar => //.
      * eapply ctx_inst_impl with (1 := hci).
        intros; apply XPar => //.
    + exact (onProjections X).
    + pose proof (ind_sorts X) as X1. unfold check_ind_sorts in *.
      destruct X1 as [permissions [bounds]]. split; [exact permissions|].
      constructor. destruct Sort.to_family; auto.
    + apply (ind_relevance_compat X).
Qed.

(** ** Well-formedness of the full environment *)

Section Lift.
  Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    {gbs : GuardBodyStable}.
  Context (univs : ContextSet.t) (retro : Retroknowledge.t).
  Local Abbreviation env := (strip_env univs retro).

  (** What a dropped constant needs: its full declaration is typed in the
      full prefix, at its own universe declaration.  A checker that checked
      the body before dropping it has this, over the stripped prefix and so,
      by [body_weakening_env_all], over the full one. *)
  Definition body_typed (Σ : global_declarations) (kn : kername) (d : constant_body) : Type :=
    lift_typing typing (env Σ, d.(cst_universes)) []
      (TermoptTypRel d.(cst_body) d.(cst_type) d.(cst_relevance)).

  (** A body checked over the stripped prefix is typed over the full one. *)
  Lemma body_typed_of_stripped Σs Σ kn d :
    strip_rel retro body_typed Σs Σ -> NoDup (map fst Σs) ->
    lift_typing typing (env Σs, d.(cst_universes)) []
      (TermoptTypRel d.(cst_body) d.(cst_type) d.(cst_relevance)) ->
    body_typed Σ kn d.
  Proof.
    intros h nd hj. have ba := strip_rel_body_agree _ _ univs _ _ h nd.
    apply lift_typing_impl with (1 := hj). intros t T ht.
    exact ((body_weakening_env_all (env Σs) _).1 _ _ _ ht _ ba).
  Qed.

  Lemma strip_on_global_decl Σs Σ φ kn d :
    strip_rel retro body_typed Σs Σ -> NoDup (map fst Σs) -> fresh_global kn Σs ->
    on_global_decl (pc:=pcuic_positivity_criterion)
      (lift_typing typing) (env Σs, φ) kn d ->
    on_global_decl (pc:=pcuic_positivity_criterion)
      (lift_typing typing) (env Σ, φ) kn d.
  Proof.
    intros h nd fresh.
    have ba := strip_rel_body_agree _ _ univs _ _ h nd.
    apply on_global_decl_impl_body.
    - intros Γ j hj. apply lift_typing_impl with (1 := hj). intros t T ht.
      exact ((body_weakening_env_all (env Σs) φ).1 _ _ _ ht _ ba).
    - intros mdecl Γ j _ hj. apply lift_typing_impl with (1 := hj). intros t T ht.
      have nd' : NoDup (map fst ((kn, InductiveDecl (arities_decl mdecl)) :: Σs)).
      { cbn. constructor; [|exact nd]. now apply fresh_global_iff_not_In. }
      have ba' := strip_rel_body_agree _ _ univs _ _ (strip_keep _ _ _ _ kn (InductiveDecl (arities_decl mdecl)) h) nd'.
      exact ((body_weakening_env_all _ φ).1 _ _ _ ht _ ba').
    - intros u hu. exact hu.
    - intros l s hs _. exact hs.
    - intros md positive.
      eapply Alli_impl; [exact positive|]. intros i body constructors.
      eapply All_impl; [exact constructors|]. intros cd.
      apply positive_constructor_body; [exact ba|..].
      + intros c d' b. exact (strip_rel_lookup_body _ _ _ _ _ _ _ h).
      + intros name. exact (strip_rel_lookup_none _ _ _ _ _ h).
    - apply Retroknowledge.extends_refl.
    - intros c d' k hl hq.
      destruct (strip_rel_lookup _ _ _ _ c _ h hl) as [d'' [hd [->|[df [-> [[= ->] [hq' _]]]]]]].
      + exact hd.
      + cbn in hq. congruence.
    - exact (strip_rel_inductive_lookup _ _ univs _ _ h).
  Qed.

  Lemma strip_fresh Σs Σ kn : strip_rel retro body_typed Σs Σ ->
    fresh_global kn Σs -> fresh_global kn Σ.
  Proof.
    intros h. rw !fresh_global_iff_not_In (strip_rel_names _ _ _ _ h). exact id.
  Qed.

  Lemma strip_on_global_decls Σs Σ : strip_rel retro body_typed Σs Σ ->
    on_global_decls (pc:=pcuic_positivity_criterion)
      (lift_typing typing) univs retro Σs ->
    on_global_decls (pc:=pcuic_positivity_criterion)
      (lift_typing typing) univs retro Σ.
  Proof.
    induction 1 as [|Σs Σ kn d h ih|Σs Σ kn d h ih hq hp ht]; intros ong.
    - constructor.
    - depelim ong. destruct o as [fresh ud ond ondd].
      have nd : NoDup (map fst Σs) by (eapply NoDup_on_global_decls; exact ong).
      constructor; [now apply ih|]. constructor.
      + exact (strip_fresh _ _ _ h fresh).
      + exact ond.
      + exact (strip_on_global_decl _ _ _ _ _ h nd fresh ondd).
    - depelim ong. destruct o as [fresh ud ond ondd].
      constructor; [now apply ih|]. constructor.
      + exact (strip_fresh _ _ _ h fresh).
      + exact ond.
      + split; [exact ht|]. constructor. clear ondd. rw /on_quot_decl hq. exact I.
  Qed.

  (** Giving back the dropped bodies of a well-formed environment yields a
      well-formed environment, for the production positivity criterion. *)
  Theorem strip_on_global_env Σs Σ : strip_rel retro body_typed Σs Σ ->
    wf (positivity_criterion:=pcuic_positivity_criterion) (env Σs) ->
    wf (positivity_criterion:=pcuic_positivity_criterion) (env Σ).
  Proof.
    intros h [hu hd]. split; [exact hu|]. exact (strip_on_global_decls _ _ h hd).
  Qed.
End Lift.
