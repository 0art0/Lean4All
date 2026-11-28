(* Distributed under the terms of the MIT license. *)
(** Declaration-side uniformity. Certificates inspect original constructor
    sources, before substituting actual parameters. They contain neither a
    fresh marker nor an abstracted output. The recursive-head predicate can
    describe one inductive or every member of a mutual block.

    The original abstraction certificates and the declaration policy are
    separate. [uniform_comparison_positivity_criterion] strengthens constructor
    checking with the recorded prefix; public environment checkers return
    well-formedness for that stronger criterion. Declaration proofs of SProp
    are opaque, including recursive occurrences within their proof bodies.

    The fixed-prefix factorization is constructive and preserves the exact
    abstraction output, hence any existing instantiated-positivity payload.
    [uniform_block] covers every mutual member; the existing singleton
    opening has adapters in both directions. [certified_uniform_prefix]
    stores a verified lower bound on the proof side.

    This certificate is NOT a necessary declaration invariant. In particular,
    positivity may open a phantom container without inspecting an actual
    parameter containing a neutral application of the new inductive. Source
    abstraction would have to traverse that application and has no such rule.
    [PCUICUniformParametersObstructionTests] proves, using production
    reduction, that the following Rocq-accepted declaration has no
    [uniform_block] certificate at ANY prefix, even zero:

      Inductive phantom (A : Type) : Type := phantom_intro.
      Inductive hidden (F : Type -> Type) : Type :=
      | hidden_intro : phantom (F (hidden F)) -> hidden F.

    Rejection of this phantom-hidden form is an explicit language-policy
    choice. The source certificate may therefore be required by the stricter
    declaration criterion; it is not derivable from the old one. This policy
    change does not establish that one maximal specialization replaces every
    opening choice. Executable openings retain candidate search, bounded by
    the recorded prefix; they never recover a larger prefix. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From Stdlib Require Import ssreflect ssrbool Lia.

Module NestedUniformParameters
  (T : Term) (E : EnvironmentSig T) (TU : TermUtils T E)
  (ET : EnvTypingSig T E TU) (C : ConversionSig T E TU ET)
  (L : LookupSig T E) (G : GlobalMapsSig T E TU ET C L).
  Import T E TU ET C L G.
  Local Open Scope type_scope.
  Set Default Goal Selector "!".
  Local Set Warnings "-register-all".

  Section Certificates.
    Context {positivity_reduction : PositivityReduction}.
    Context (Σ : global_env_ext) (kn : kername) (u : Instance.t).
    Context (recursive_head : inductive -> Type).
    Context (nonproof : context -> term -> Type).
    Context (compare : context -> term -> term -> Type).

    (** [nonproof] is retained at exactly the nodes guarded by typed
        abstraction. In particular this interface does not unfold SProp
        proofs or replace typed conversion with untyped reduction. *)
    Inductive uniform_source (nrec : nat) : list term -> context -> term -> Type :=
    | us_closed parameters Γ t :
        no_ind_occ kn t -> uniform_source nrec parameters Γ t
    | us_recursive parameters Γ ind args :
        recursive_head ind ->
        nonproof Γ (tInd ind u args) ->
        All2 (compare Γ) (firstn nrec args) parameters ->
        All (fun t => Box (no_ind_occ kn t)) args ->
        uniform_source nrec parameters Γ (tInd ind u args)
    | us_inductive parameters Γ ind v args :
        nonproof Γ (tInd ind v args) ->
        ind.(inductive_mind) <> kn ->
        All (uniform_source nrec parameters Γ) args ->
        uniform_source nrec parameters Γ (tInd ind v args)
    | us_product parameters Γ na sA sB A B :
        nonproof Γ (tProd na sA sB A B) ->
        uniform_source nrec parameters Γ A ->
        uniform_source nrec (map (lift 1 0) parameters) (vass na sA A :: Γ) B ->
        uniform_source nrec parameters Γ (tProd na sA sB A B)
    | us_lambda parameters Γ na sA sB A B b :
        nonproof Γ (tLambda na sA sB A B b) ->
        uniform_source nrec parameters Γ A ->
        uniform_source nrec (map (lift 1 0) parameters) (vass na sA A :: Γ) b ->
        uniform_source nrec parameters Γ (tLambda na sA sB A B b)
    | us_reduction parameters Γ t reduct :
        nonproof Γ t -> positivity_red Σ Γ t reduct ->
        uniform_source nrec parameters Γ reduct ->
        uniform_source nrec parameters Γ t
    | us_up parameters Γ s s' A :
        nonproof Γ (tUp s s' A) ->
        uniform_source nrec parameters Γ A ->
        uniform_source nrec parameters Γ (tUp s s' A)
    (** An arity lift is read through like a sort lift (TO_REVIEW note 108). *)
    | us_upA parameters Γ T s' f :
        nonproof Γ (tUpA T s' f) ->
        uniform_source nrec parameters Γ f ->
        uniform_source nrec parameters Γ (tUpA T s' f).

    (** Reification follows the certified traversal. Keeping the traversal
        matters: an arbitrary different reduction witness need not produce
        the same abstracted syntax. *)
    Definition uniform_render nrec (marker : inductive -> inductive) :
      forall parameters Γ t, uniform_source nrec parameters Γ t -> term.
    Proof.
      fix render 4. intros parameters Γ t checked.
      destruct checked as [parameters Γ t absent |
        parameters Γ ind args head relevant same absent |
        parameters Γ ind v args relevant foreign children |
        parameters Γ na sA sB A B relevant domain codomain |
        parameters Γ na sA sB A B b relevant domain body |
        parameters Γ t reduct relevant reduced rest |
        parameters Γ s s' A relevant inner |
        parameters Γ upT ups upf relevant inner].
      - exact t.
      - exact (tInd (marker ind) u (skipn nrec args)).
      - refine (tInd ind v _). try clear relevant; try clear foreign.
        revert args children.
        fix fields 2. intros args children.
        destruct children as [|arg args one rest].
        + exact [].
        + exact (render _ _ _ one :: fields _ rest).
      - exact (tProd na sA sB (render _ _ _ domain) (render _ _ _ codomain)).
      - exact (tLambda na sA sB (render _ _ _ domain) B (render _ _ _ body)).
      - exact (render _ _ _ rest).
      - exact (tUp s s' (render _ _ _ inner)).
      - exact (tUpA upT ups (render _ _ _ inner)).
    Defined.

    Definition uniform_render_list nrec (marker : inductive -> inductive) parameters Γ :
      forall args, All (uniform_source nrec parameters Γ) args -> list term.
    Proof.
      fix fields 2. intros args children.
      destruct children as [|arg args one rest].
      - exact [].
      - exact (uniform_render nrec marker parameters Γ arg one :: fields _ rest).
    Defined.

    (** A certified prefix may be shortened. This is uniformity monotonicity,
        not monotonicity of positivity after parameter instantiation. *)
    Lemma uniform_source_prefix n m (bound : m <= n) :
      forall parameters Γ t, uniform_source n parameters Γ t ->
        uniform_source m (firstn m parameters) Γ t.
    Proof.
      fix descend 4. intros parameters Γ t checked.
      destruct checked as [parameters Γ t absent |
        parameters Γ ind args head relevant same absent |
        parameters Γ ind v args relevant foreign children |
        parameters Γ na sA sB A B relevant domain codomain |
        parameters Γ na sA sB A B b relevant domain body |
        parameters Γ t reduct relevant reduced rest |
        parameters Γ s s' A relevant inner |
        parameters Γ upT ups upf relevant inner].
      - now apply us_closed.
      - apply us_recursive; try assumption.
        pose proof (All2_firstn _ _ _ _ _ m same) as shorter.
        rw firstn_firstn (Nat.min_l _ _ bound) in shorter. exact shorter.
      - apply us_inductive; try assumption.
        try clear relevant; try clear foreign.
        revert args children. fix fields 2. intros args children.
        destruct children; constructor; [now apply descend | now apply fields].
      - apply us_product; [exact relevant | now apply descend |].
        rw -firstn_map. now apply descend.
      - apply us_lambda; [exact relevant | now apply descend |].
        rw -firstn_map. now apply descend.
      - eapply us_reduction; [exact relevant | exact reduced | now apply descend].
      - apply us_up; [exact relevant | now apply descend].
      - apply us_upA; [exact relevant | now apply descend].
    Qed.
  End Certificates.

  Section Transport.
    Context {positivity_reduction : PositivityReduction}.
    Context (Σ Σ' : global_env_ext) (kn : kername) (u : Instance.t).
    Context (head head' : inductive -> Type).
    Context (nonproof nonproof' : context -> term -> Type).
    Context (compare compare' : context -> term -> term -> Type).
    Context (heads : forall ind, head ind -> head' ind).
    Context (nodes : forall Γ t, nonproof Γ t -> nonproof' Γ t).
    Context (comparisons : forall Γ t v, compare Γ t v -> compare' Γ t v).
    Context (reductions : forall Γ t v, positivity_red Σ Γ t v -> positivity_red Σ' Γ t v).

    Lemma uniform_source_impl n : forall parameters Γ t,
      uniform_source Σ kn u head nonproof compare n parameters Γ t ->
      uniform_source Σ' kn u head' nonproof' compare' n parameters Γ t.
    Proof.
      fix transport 4. intros parameters Γ t checked.
      destruct checked as [parameters Γ t absent |
        parameters Γ ind args owner relevant same absent |
        parameters Γ ind v args relevant foreign children |
        parameters Γ na sA sB A B relevant domain codomain |
        parameters Γ na sA sB A B b relevant domain body |
        parameters Γ t reduct relevant reduced rest |
        parameters Γ s s' A relevant inner |
        parameters Γ upT ups upf relevant inner].
      - now apply us_closed.
      - apply us_recursive; [now apply heads | now apply nodes | | exact absent].
        eapply All2_impl; [exact same |]. intros a b eq. now apply comparisons.
      - apply us_inductive; [now apply nodes | exact foreign |].
        try clear relevant; try clear foreign.
        revert args children. fix fields 2. intros args children.
        destruct children; constructor; [now apply transport | now apply fields].
      - apply us_product; [now apply nodes | now apply transport | now apply transport].
      - apply us_lambda; [now apply nodes | now apply transport | now apply transport].
      - eapply us_reduction; [now apply nodes | now apply reductions | now apply transport].
      - apply us_up; [now apply nodes | now apply transport].
      - apply us_upA; [now apply nodes | now apply transport].
    Defined.
    Lemma uniform_render_impl n marker : forall parameters Γ t
        (checked : uniform_source Σ kn u head nonproof compare n parameters Γ t),
      uniform_render Σ' kn u head' nonproof' compare' n marker parameters Γ t
        (uniform_source_impl n parameters Γ t checked) =
      uniform_render Σ kn u head nonproof compare n marker parameters Γ t checked.
    Proof.
      fix transport 4. intros parameters Γ t checked.
      destruct checked as [parameters Γ t absent |
        parameters Γ ind args owner relevant same absent |
        parameters Γ ind v args relevant foreign children |
        parameters Γ na sA sB A B relevant domain codomain |
        parameters Γ na sA sB A B b relevant domain body |
        parameters Γ t reduct relevant reduced rest |
        parameters Γ s s' A relevant inner |
        parameters Γ upT ups upf relevant inner].
      - reflexivity.
      - reflexivity.
      - cbn [uniform_source_impl uniform_render]. f_equal.
        clear relevant foreign. revert args children.
        fix fields 2. intros args children. destruct children.
        + reflexivity.
        + cbn. f_equal; [apply transport | apply fields].
      - cbn [uniform_source_impl uniform_render]. f_equal; apply transport.
      - cbn [uniform_source_impl uniform_render]. f_equal; apply transport.
      - cbn [uniform_source_impl uniform_render]. apply transport.
      - cbn [uniform_source_impl uniform_render]. f_equal; apply transport.
      - cbn [uniform_source_impl uniform_render]. f_equal; apply transport.
    Qed.
  End Transport.

  Section Abstraction.
    Context {positivity_reduction : PositivityReduction}.
    Context (Σ : global_env_ext) (owner : inductive) (u : Instance.t) (nrec : nat).
    Context (cmp : global_env_ext -> context -> term -> term -> term -> Type).

    Definition reduction_uniform_source :=
      uniform_source Σ owner.(inductive_mind) u (fun ind => Box (ind = owner))
        (fun _ _ => unit) (fun Γ arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r) nrec.
    Definition comparison_uniform_source :=
      uniform_source Σ owner.(inductive_mind) u (fun ind => Box (ind = owner))
        (nested_comparison_nonproof cmp Σ)
        (fun Γ arg formal => ∑ A, cmp Σ Γ  arg formal A) nrec.

    (** Exact factorization preserves the output consumed by positivity. *)
    Lemma reduction_abstraction_factor marker :
      forall parameters Γ source output,
      abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
      { checked : reduction_uniform_source parameters Γ source |
        uniform_render Σ owner.(inductive_mind) u (fun ind => Box (ind = owner)) (fun _ _ => unit) (fun Γ arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r) nrec (fun _ => marker) parameters Γ source checked = output }.
    Proof.
      fix factor 5. intros parameters Γ source output checked.
      destruct checked as [parameters Γ t absent |
        parameters Γ args same absent |
        parameters Γ ind v args outputs foreign children |
        parameters Γ na sA sB A B A' B' domain codomain |
        parameters Γ na sA sB A B b A' b' domain body |
        parameters Γ t reduct output reduced rest |
        parameters Γ s s' A A' inner |
        parameters Γ upT ups upf upf' inner].
      - unshelve eexists; [now apply us_closed | reflexivity].
      - unshelve eexists.
        + apply us_recursive; [now constructor | exact tt | exact same | exact absent].
        + reflexivity.
      - assert (certificates : { cs : All (reduction_uniform_source parameters Γ) args |
          uniform_render_list Σ owner.(inductive_mind) u (fun ind => Box (ind = owner)) (fun _ _ => unit) (fun Γ arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r) nrec (fun _ => marker) parameters Γ args cs = outputs }).
        { try clear relevant; try clear foreign.
        revert args outputs children. fix fields 3. intros args outputs children.
          destruct children as [|arg output args outputs one rest].
          - exists All_nil; reflexivity.
          - destruct (factor _ _ _ _ one) as [certificate eq].
            destruct (fields _ _ rest) as [certificates eqs].
            exists (All_cons certificate certificates).
            cbn [uniform_render_list]. now rw eq eqs. }
        destruct certificates as [certificates eq]. unshelve eexists.
        + apply us_inductive; [exact tt | exact foreign | exact certificates].
        + change (tInd ind v (uniform_render_list Σ owner.(inductive_mind) u (fun ind => Box (ind = owner)) (fun _ _ => unit) (fun Γ arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r) nrec (fun _ => marker) parameters Γ args certificates) = tInd ind v outputs).
          now rw eq.
      - destruct (factor _ _ _ _ domain) as [ca ea].
        destruct (factor _ _ _ _ codomain) as [cb eb]. unshelve eexists.
        + apply us_product; [exact tt | exact ca | exact cb].
        + cbn [uniform_render]. now rw ea eb.
      - destruct (factor _ _ _ _ domain) as [ca ea].
        destruct (factor _ _ _ _ body) as [cb eb]. unshelve eexists.
        + apply us_lambda; [exact tt | exact ca | exact cb].
        + cbn [uniform_render]. now rw ea eb.
      - destruct (factor _ _ _ _ rest) as [certificate eq]. unshelve eexists.
        + eapply us_reduction; [exact tt | exact reduced | exact certificate].
        + exact eq.

      - destruct (factor _ _ _ _ inner) as [certificate eq]. unshelve eexists.
        + apply us_up; [exact tt | exact certificate].
        + cbn [uniform_render]. now rw eq.
      - destruct (factor _ _ _ _ inner) as [certificate eq]. unshelve eexists.
        + apply us_upA; [exact tt | exact certificate].
        + cbn [uniform_render]. now rw eq.
    Qed.

    Lemma reduction_abstraction_uniform marker :
      forall parameters Γ source output,
      abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
      reduction_uniform_source parameters Γ source.
    Proof.
      intros parameters Γ source output checked.
      destruct (reduction_abstraction_factor marker parameters Γ source output checked)
        as [certificate eq]. exact certificate.
    Qed.

    Lemma reduction_uniform_render_sound marker :
      forall parameters Γ source (checked : reduction_uniform_source parameters Γ source),
      abstract_nested_constructor Σ owner marker u nrec parameters Γ source
        (uniform_render Σ owner.(inductive_mind) u (fun ind => Box (ind = owner)) (fun _ _ => unit) (fun Γ arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r) nrec (fun _ => marker) parameters Γ source checked).
    Proof.
      fix rebuild 4. intros parameters Γ source checked.
      destruct checked as [parameters Γ t absent |
        parameters Γ ind args [head] relevant same absent |
        parameters Γ ind v args relevant foreign children |
        parameters Γ na sA sB A B relevant domain codomain |
        parameters Γ na sA sB A B b relevant domain body |
        parameters Γ t reduct relevant reduced rest |
        parameters Γ s s' A relevant inner |
        parameters Γ upT ups upf relevant inner].
      - cbn [uniform_render]. now apply anc_closed.
      - subst ind. cbn [uniform_render]. apply anc_recursive; assumption.
      - change (abstract_nested_constructor Σ owner marker u nrec parameters Γ (tInd ind v args)
          (tInd ind v (uniform_render_list Σ owner.(inductive_mind) u (fun ind => Box (ind = owner)) (fun _ _ => unit) (fun Γ arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r) nrec (fun _ => marker) parameters Γ args children))).
        apply anc_inductive; try assumption.
        try clear relevant; try clear foreign.
        revert args children. fix fields 2. intros args children.
        destruct children; cbn [uniform_render_list]; constructor;
          [apply rebuild | apply fields].
      - cbn [uniform_render]. apply anc_product; try assumption; apply rebuild.
      - cbn [uniform_render]. apply anc_lambda; try assumption; apply rebuild.
      - cbn [uniform_render]. eapply anc_reduction; try eassumption; apply rebuild.

      - cbn [uniform_render]. apply anc_up; apply rebuild.
      - cbn [uniform_render]. apply anc_upA; apply rebuild.
    Qed.

    (** Rebuild for ANY marker: uniformity itself needs no freshness premise.
        Freshness is still required by the consuming nested-positivity rule. *)
    Lemma reduction_uniform_abstraction marker :
      forall parameters Γ source, reduction_uniform_source parameters Γ source ->
      ∑ output, abstract_nested_constructor Σ owner marker u nrec parameters Γ source output.
    Proof.
      intros parameters Γ source checked. eexists.
      exact (reduction_uniform_render_sound marker parameters Γ source checked).
    Qed.

    (** In particular [payload] may be positivity of instantiated fields.
        This equivalence preserves that payload at the SAME prefix length;
        it does not justify changing a use to a larger stored prefix. *)
    Theorem reduction_abstraction_payload_iff marker parameters Γ source
        (payload : term -> Type) :
      ∥ ∑ output, abstract_nested_constructor Σ owner marker u nrec parameters Γ source output * payload output ∥ <->
      ∥ ∑ checked : reduction_uniform_source parameters Γ source,
          payload (uniform_render Σ owner.(inductive_mind) u (fun ind => Box (ind = owner)) (fun _ _ => unit) (fun Γ arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r) nrec (fun _ => marker) parameters Γ source checked) ∥.
    Proof.
      split.
      - intros [[output [abstracted positive]]].
        destruct (reduction_abstraction_factor _ _ _ _ _ abstracted) as [checked eq].
        apply sq. exists checked. now rw eq.
      - intros [[checked positive]]. apply sq. eexists; split; [apply reduction_uniform_render_sound | exact positive].
    Qed.

    Theorem reduction_uniform_iff marker parameters Γ source :
      ∥ reduction_uniform_source parameters Γ source ∥ <->
      ∥ ∑ output, abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ∥.
    Proof.
      split.
      - intros [checked]. apply sq. now apply reduction_uniform_abstraction.
      - intros [[output checked]]. apply sq. eapply reduction_abstraction_uniform; eassumption.
    Qed.

    (** Exact factorization preserves the output consumed by positivity. *)
    Lemma comparison_abstraction_factor marker :
      forall parameters Γ source output,
      comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source output ->
      { checked : comparison_uniform_source parameters Γ source |
        uniform_render Σ owner.(inductive_mind) u (fun ind => Box (ind = owner)) (nested_comparison_nonproof cmp Σ) (fun Γ arg formal => ∑ A, cmp Σ Γ  arg formal A) nrec (fun _ => marker) parameters Γ source checked = output }.
    Proof.
      fix factor 5. intros parameters Γ source output checked.
      destruct checked as [parameters Γ t absent |
        parameters Γ args relevant same absent |
        parameters Γ ind v args outputs relevant foreign children |
        parameters Γ na sA sB A B A' B' relevant domain codomain |
        parameters Γ na sA sB A B b A' b' relevant domain body |
        parameters Γ t reduct output relevant reduced rest |
        parameters Γ s s' A A' relevant inner |
        parameters Γ upT ups upf upf' relevant inner].
      - unshelve eexists; [now apply us_closed | reflexivity].
      - unshelve eexists.
        + apply us_recursive; [now constructor | exact relevant | exact same | exact absent].
        + reflexivity.
      - assert (certificates : { cs : All (comparison_uniform_source parameters Γ) args |
          uniform_render_list Σ owner.(inductive_mind) u (fun ind => Box (ind = owner)) (nested_comparison_nonproof cmp Σ) (fun Γ arg formal => ∑ A, cmp Σ Γ  arg formal A) nrec (fun _ => marker) parameters Γ args cs = outputs }).
        { try clear relevant; try clear foreign.
        revert args outputs children. fix fields 3. intros args outputs children.
          destruct children as [|arg output args outputs one rest].
          - exists All_nil; reflexivity.
          - destruct (factor _ _ _ _ one) as [certificate eq].
            destruct (fields _ _ rest) as [certificates eqs].
            exists (All_cons certificate certificates).
            cbn [uniform_render_list]. now rw eq eqs. }
        destruct certificates as [certificates eq]. unshelve eexists.
        + apply us_inductive; [exact relevant | exact foreign | exact certificates].
        + change (tInd ind v (uniform_render_list Σ owner.(inductive_mind) u (fun ind => Box (ind = owner)) (nested_comparison_nonproof cmp Σ) (fun Γ arg formal => ∑ A, cmp Σ Γ  arg formal A) nrec (fun _ => marker) parameters Γ args certificates) = tInd ind v outputs).
          now rw eq.
      - destruct (factor _ _ _ _ domain) as [ca ea].
        destruct (factor _ _ _ _ codomain) as [cb eb]. unshelve eexists.
        + apply us_product; [exact relevant | exact ca | exact cb].
        + cbn [uniform_render]. now rw ea eb.
      - destruct (factor _ _ _ _ domain) as [ca ea].
        destruct (factor _ _ _ _ body) as [cb eb]. unshelve eexists.
        + apply us_lambda; [exact relevant | exact ca | exact cb].
        + cbn [uniform_render]. now rw ea eb.
      - destruct (factor _ _ _ _ rest) as [certificate eq]. unshelve eexists.
        + eapply us_reduction; [exact relevant | exact reduced | exact certificate].
        + exact eq.
      - destruct (factor _ _ _ _ inner) as [certificate eq]. unshelve eexists.
        + apply us_up; [exact relevant | exact certificate].
        + cbn [uniform_render]. now rw eq.
      - destruct (factor _ _ _ _ inner) as [certificate eq]. unshelve eexists.
        + apply us_upA; [exact relevant | exact certificate].
        + cbn [uniform_render]. now rw eq.
    Qed.

    Lemma comparison_abstraction_uniform marker :
      forall parameters Γ source output,
      comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source output ->
      comparison_uniform_source parameters Γ source.
    Proof.
      intros parameters Γ source output checked.
      destruct (comparison_abstraction_factor marker parameters Γ source output checked)
        as [certificate eq]. exact certificate.
    Qed.

    Lemma comparison_uniform_render_sound marker :
      forall parameters Γ source (checked : comparison_uniform_source parameters Γ source),
      comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source
        (uniform_render Σ owner.(inductive_mind) u (fun ind => Box (ind = owner)) (nested_comparison_nonproof cmp Σ) (fun Γ arg formal => ∑ A, cmp Σ Γ  arg formal A) nrec (fun _ => marker) parameters Γ source checked).
    Proof.
      fix rebuild 4. intros parameters Γ source checked.
      destruct checked as [parameters Γ t absent |
        parameters Γ ind args [head] relevant same absent |
        parameters Γ ind v args relevant foreign children |
        parameters Γ na sA sB A B relevant domain codomain |
        parameters Γ na sA sB A B b relevant domain body |
        parameters Γ t reduct relevant reduced rest |
        parameters Γ s s' A relevant inner |
        parameters Γ upT ups upf relevant inner].
      - cbn [uniform_render]. now apply canc_closed.
      - subst ind. cbn [uniform_render]. apply canc_recursive; assumption.
      - change (comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ (tInd ind v args)
          (tInd ind v (uniform_render_list Σ owner.(inductive_mind) u (fun ind => Box (ind = owner)) (nested_comparison_nonproof cmp Σ) (fun Γ arg formal => ∑ A, cmp Σ Γ  arg formal A) nrec (fun _ => marker) parameters Γ args children))).
        apply canc_inductive; try assumption.
        try clear relevant; try clear foreign.
        revert args children. fix fields 2. intros args children.
        destruct children; cbn [uniform_render_list]; constructor;
          [apply rebuild | apply fields].
      - cbn [uniform_render]. apply canc_product; try assumption; apply rebuild.
      - cbn [uniform_render]. apply canc_lambda; try assumption; apply rebuild.
      - cbn [uniform_render]. eapply canc_reduction; try eassumption; apply rebuild.

      - cbn [uniform_render]. apply canc_up; [exact relevant | apply rebuild].
      - cbn [uniform_render]. apply canc_upA; [exact relevant | apply rebuild].
    Qed.

    (** Rebuild for ANY marker: uniformity itself needs no freshness premise.
        Freshness is still required by the consuming nested-positivity rule. *)
    Lemma comparison_uniform_abstraction marker :
      forall parameters Γ source, comparison_uniform_source parameters Γ source ->
      ∑ output, comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source output.
    Proof.
      intros parameters Γ source checked. eexists.
      exact (comparison_uniform_render_sound marker parameters Γ source checked).
    Qed.

    (** In particular [payload] may be positivity of instantiated fields.
        This equivalence preserves that payload at the SAME prefix length;
        it does not justify changing a use to a larger stored prefix. *)
    Theorem comparison_abstraction_payload_iff marker parameters Γ source
        (payload : term -> Type) :
      ∥ ∑ output, comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source output * payload output ∥ <->
      ∥ ∑ checked : comparison_uniform_source parameters Γ source,
          payload (uniform_render Σ owner.(inductive_mind) u (fun ind => Box (ind = owner)) (nested_comparison_nonproof cmp Σ) (fun Γ arg formal => ∑ A, cmp Σ Γ  arg formal A) nrec (fun _ => marker) parameters Γ source checked) ∥.
    Proof.
      split.
      - intros [[output [abstracted positive]]].
        destruct (comparison_abstraction_factor _ _ _ _ _ abstracted) as [checked eq].
        apply sq. exists checked. now rw eq.
      - intros [[checked positive]]. apply sq. eexists; split; [apply comparison_uniform_render_sound | exact positive].
    Qed.

    Definition comparison_certified_payload marker parameters Γ source
        (payload : term -> Type) :=
      ∑ checked : comparison_uniform_source parameters Γ source,
        payload (uniform_render Σ owner.(inductive_mind) u
          (fun ind => Box (ind = owner)) (nested_comparison_nonproof cmp Σ)
          (fun Γ arg formal => ∑ A, cmp Σ Γ  arg formal A)
          nrec (fun _ => marker) parameters Γ source checked).

    Lemma comparison_payload_factor marker parameters Γ source payload :
      (∑ output, comparison_abstract_nested_constructor cmp Σ owner marker u nrec
        parameters Γ source output * payload output) ->
      comparison_certified_payload marker parameters Γ source payload.
    Proof.
      intros [output [abstracted positive]].
      destruct (comparison_abstraction_factor _ _ _ _ _ abstracted) as [checked eq].
      exists checked. now rw eq.
    Qed.

    Lemma comparison_payload_rebuild marker parameters Γ source payload :
      comparison_certified_payload marker parameters Γ source payload ->
      ∑ output, comparison_abstract_nested_constructor cmp Σ owner marker u nrec
        parameters Γ source output * payload output.
    Proof.
      intros [checked positive]. eexists; split;
        [apply comparison_uniform_render_sound | exact positive].
    Qed.

    Theorem comparison_uniform_iff marker parameters Γ source :
      ∥ comparison_uniform_source parameters Γ source ∥ <->
      ∥ ∑ output, comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ source output ∥.
    Proof.
      split.
      - intros [checked]. apply sq. now apply comparison_uniform_abstraction.
      - intros [[output checked]]. apply sq. eapply comparison_abstraction_uniform; eassumption.
    Qed.
  End Abstraction.

  (** Descending finite search retains the evidence returned by the checker.
      It does not assume that arbitrary typed comparisons terminate. A partial
      executable checker must supply completed observations before using this
      pure selection layer. *)
  Section PrefixSelection.
    Context (certificate : nat -> Type).
    Context (check : forall n, option (certificate n)).

    Fixpoint certified_prefix_scan bound : option (∑ n, certificate n) :=
      match check bound with
      | Some proof => Some (bound; proof)
      | None => match bound with
        | 0 => None
        | S previous => certified_prefix_scan previous
        end
      end.

    Lemma certified_prefix_scan_spec bound :
      match certified_prefix_scan bound with
      | Some (n; _) => n <= bound /\
          forall m, n < m <= bound -> check m = None
      | None => forall m, m <= bound -> check m = None
      end.
    Proof.
      induction bound as [|bound ih]; cbn [certified_prefix_scan].
      - destruct (check 0) eqn:checked.
        + split; [lia | intros m impossible; lia].
        + intros m bounded. assert (m = 0) by lia. now subst m.
      - destruct (check (S bound)) eqn:checked.
        + split; [lia | intros m impossible; lia].
        + destruct (certified_prefix_scan bound) as [[n proof]|].
          * destruct ih as [bounded maximal]. split; [lia |].
            intros m range. destruct (Nat.eq_dec m (S bound)) as [eq|neq].
            -- now subst m.
            -- apply maximal; lia.
          * intros m bounded. destruct (Nat.eq_dec m (S bound)) as [eq|neq].
            -- now subst m.
            -- apply ih; lia.
    Qed.

    Lemma certified_prefix_scan_impossible bound
        (impossible : forall n, n <= bound -> certificate n -> False) :
      certified_prefix_scan bound = None.
    Proof.
      revert impossible. induction bound as [|bound ih]; intro impossible; cbn [certified_prefix_scan].
      - destruct (check 0) as [cert|]; [exfalso; exact (impossible 0 (Nat.le_refl 0) cert) | reflexivity].
      - destruct (check (S bound)) as [cert|].
        + exfalso; exact (impossible (S bound) (Nat.le_refl _) cert).
        + apply ih. intros n bounded cert. eapply (impossible n); [lia | exact cert].
    Qed.

    (** Completeness is a separate obligation of the supplied checker, not
        an axiom of the source relation or a new typing premise. *)
    Lemma certified_prefix_scan_maximal bound n proof
        (complete : forall m, m <= bound -> check m = None -> certificate m -> False)
        (found : certified_prefix_scan bound = Some (n; proof)) :
      n <= bound /\ forall m, m <= bound -> certificate m -> m <= n.
    Proof.
      pose proof (certified_prefix_scan_spec bound) as spec. rw found in spec.
      destruct spec as [bounded maximal]. split; [exact bounded |].
      intros m mb cert. destruct (Nat.le_gt_cases m n); [assumption |].
      exfalso. eapply complete; [exact mb | apply maximal; lia | exact cert].
    Qed.

    Lemma certified_prefix_scan_empty bound
        (complete : forall m, m <= bound -> check m = None -> certificate m -> False)
        (empty : certified_prefix_scan bound = None) :
      forall m, m <= bound -> certificate m -> False.
    Proof.
      pose proof (certified_prefix_scan_spec bound) as spec. rw empty in spec.
      intros m bounded cert. eapply complete; [exact bounded | now apply spec | exact cert].
    Qed.
  End PrefixSelection.

  Section Declarations.
    Context {positivity_reduction : PositivityReduction}.
    Context (cmp : global_env_ext -> context -> term -> term -> term -> Type).

    (** Unlike [nested_constructor_source], this source records the member's
        actual index in a mutual block. Parameter lets are eliminated once. *)
    Definition uniform_constructor_source kn md i body cd :=
      expand_lets md.(ind_params)
        (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort)
          (cstr_concl kn md i cd)).

    Lemma uniform_constructor_source_zero kn md body cd :
      uniform_constructor_source kn md 0 body cd = nested_constructor_source kn md body cd.
    Proof. reflexivity. Qed.

    Definition uniform_block_head kn md (ind : inductive) :=
      Box (ind.(inductive_mind) = kn /\ ind.(inductive_ind) < #|md.(ind_bodies)|).

    Definition uniform_block_source (Σ : global_env) kn md nrec :=
      uniform_source (Σ, md.(ind_universes)) kn (abstract_ind_instance md)
        (uniform_block_head kn md)
        (nested_comparison_nonproof cmp (Σ, md.(ind_universes)))
        (fun Γ arg formal => ∑ A, cmp (Σ, md.(ind_universes)) Γ  arg formal A)
        nrec (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
        (smash_context [] md.(ind_params)).

    Definition uniform_block_render Σ kn md nrec marker source
        (checked : uniform_block_source Σ kn md nrec source) :=
      uniform_render (Σ, md.(ind_universes)) kn (abstract_ind_instance md)
        (uniform_block_head kn md)
        (nested_comparison_nonproof cmp (Σ, md.(ind_universes)))
        (fun Γ arg formal => ∑ A, cmp (Σ, md.(ind_universes)) Γ  arg formal A)
        nrec (fun _ => marker)
        (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
        (smash_context [] md.(ind_params)) source checked.

    (** A single count applies to every constructor of every mutual member.
        It is a certified lower bound, not a claim of maximality. *)
    Record uniform_block Σ kn md nrec := {
      uniform_count_bound : Box (nrec <= md.(ind_npars));
      uniform_parameter_count : Box (md.(ind_npars) = context_assumptions md.(ind_params));
      uniform_constructors : Alli (fun i body =>
        All (fun cd => uniform_block_source Σ kn md nrec
          (uniform_constructor_source kn md i body cd)) body.(ind_ctors)) 0 md.(ind_bodies)
    }.

    (** Evidence-carrying selection API. Executable declarations instead store
        [ind_npars_rec], validated by the constructor-level criterion below. *)
    Record certified_uniform_prefix Σ kn md := {
      uniform_npars_rec : nat;
      uniform_prefix_correct : uniform_block Σ kn md uniform_npars_rec
    }.

    Lemma uniform_block_prefix Σ kn md n m : m <= n ->
      uniform_block Σ kn md n -> uniform_block Σ kn md m.
    Proof.
      intros bound [[count] params constructors]. constructor.
      - constructor; lia.
      - exact params.
      - eapply Alli_impl; [exact constructors |]. intros i body checked.
        eapply All_impl; [exact checked |]. intros cd one.
        unfold uniform_block_source in *. apply (uniform_source_prefix _ _ _ _ _ _ n m bound) in one.
        rw firstn_firstn (Nat.min_l _ _ bound) in one. exact one.
    Qed.

    (** The approved source-shape restriction has a precise boundary: some
        certified count exists exactly when prefix zero can be certified. *)
    Theorem uniform_block_has_prefix_iff_zero Σ kn md :
      ∥ ∑ n, uniform_block Σ kn md n ∥ <-> ∥ uniform_block Σ kn md 0 ∥.
    Proof.
      split.
      - intros [[n checked]]. apply sq. eapply uniform_block_prefix; [lia | exact checked].
      - intros [checked]. apply sq. exists 0; exact checked.
    Qed.

    Definition uniform_block_maximum_with Σ kn md
        (check : forall n, option (uniform_block Σ kn md n)) :
        option (certified_uniform_prefix Σ kn md) :=
      match certified_prefix_scan (uniform_block Σ kn md) check md.(ind_npars) with
      | Some (n; checked) => Some {| uniform_npars_rec := n; uniform_prefix_correct := checked |}
      | None => None
      end.

    Theorem uniform_block_maximum_with_rejects Σ kn md check :
      (forall n, uniform_block Σ kn md n -> False) ->
      uniform_block_maximum_with Σ kn md check = None.
    Proof.
      intro impossible. unfold uniform_block_maximum_with.
      rw (certified_prefix_scan_impossible _ check md.(ind_npars)
        (fun n _ => impossible n)). reflexivity.
    Qed.

    Theorem uniform_block_maximum_with_maximal Σ kn md check result
        (complete : forall n, n <= md.(ind_npars) ->
          check n = None -> uniform_block Σ kn md n -> False)
        (found : uniform_block_maximum_with Σ kn md check = Some result) :
      forall n, uniform_block Σ kn md n -> n <= (uniform_npars_rec _ _ _ result).
    Proof.
      unfold uniform_block_maximum_with in found.
      destruct (certified_prefix_scan _ check md.(ind_npars)) as [[count cert]|] eqn:scanned;
        [|discriminate]. inversion found; subst result. cbn.
      destruct (certified_prefix_scan_maximal _ _ _ _ _ complete scanned) as [_ maximal].
      intros n checked. apply maximal; [|exact checked].
      destruct (uniform_count_bound _ _ _ _ checked); assumption.
    Qed.

    (** Arity-only staging keeps bounds and metadata but has no constructor
        obligation. This does not certify the completed declaration. *)
    Lemma uniform_block_arities Σ kn md nrec :
      nrec <= md.(ind_npars) ->
      md.(ind_npars) = context_assumptions md.(ind_params) ->
      All (fun body => Box (body.(ind_ctors) = [])) md.(ind_bodies) ->
      uniform_block Σ kn md nrec.
    Proof.
      intros bound params empty. constructor; [now constructor | now constructor |].
      generalize 0 as start. induction empty as [|body bodies [ctors] empty ih]; intro start.
      - constructor.
      - constructor; [rw ctors; constructor | apply ih].
    Qed.
    Lemma singleton_head kn md body (single : md.(ind_bodies) = [body]) ind :
      uniform_block_head kn md ind -> Box (ind = mkInd kn 0).
    Proof.
      intros [[name index]]. destruct ind as [name' index']; cbn in *.
      subst name'. constructor. f_equal. rw single in index; cbn in index; lia.
    Qed.

    Lemma singleton_head_back kn md body (single : md.(ind_bodies) = [body]) ind :
      Box (ind = mkInd kn 0) -> uniform_block_head kn md ind.
    Proof.
      intros [->]. constructor; split; [reflexivity |]. rw single; cbn; lia.
    Qed.

    Lemma singleton_uniform_source Σ kn md body nrec source
        (single : md.(ind_bodies) = [body]) :
      uniform_block_source Σ kn md nrec source ->
      comparison_uniform_source (Σ, md.(ind_universes)) (mkInd kn 0)
        (abstract_ind_instance md) nrec cmp
        (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
        (smash_context [] md.(ind_params)) source.
    Proof.
      intro checked. eapply uniform_source_impl; [ | | | | exact checked].
      - intros ind head. eapply singleton_head; eassumption.
      - intros; assumption.
      - intros; assumption.
      - intros; assumption.
    Defined.

    Lemma singleton_uniform_source_back Σ kn md body nrec source
        (single : md.(ind_bodies) = [body]) :
      comparison_uniform_source (Σ, md.(ind_universes)) (mkInd kn 0)
        (abstract_ind_instance md) nrec cmp
        (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
        (smash_context [] md.(ind_params)) source ->
      uniform_block_source Σ kn md nrec source.
    Proof.
      intro checked. eapply uniform_source_impl; [ | | | | exact checked].
      - intros ind head. eapply singleton_head_back; eassumption.
      - intros; assumption.
      - intros; assumption.
      - intros; assumption.
    Defined.

    (** Changing between singleton and whole-block head predicates preserves
        the traversal's rendered syntax, not merely existence of an output. *)
    Lemma singleton_block_abstraction_factor Σ kn md body nrec marker source output
        (single : md.(ind_bodies) = [body]) :
      comparison_abstract_nested_constructor cmp (Σ, md.(ind_universes))
        (mkInd kn 0) marker (abstract_ind_instance md) nrec
        (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
        (smash_context [] md.(ind_params)) source output ->
      { checked : uniform_block_source Σ kn md nrec source |
        uniform_block_render Σ kn md nrec marker source checked = output }.
    Proof.
      intro abstracted.
      destruct (comparison_abstraction_factor _ _ _ _ _ _ _ _ _ _ abstracted)
        as [checked eq].
      exists (singleton_uniform_source_back Σ kn md body nrec source single checked).
      unfold uniform_block_render, singleton_uniform_source_back.
      etransitivity; [apply uniform_render_impl | exact eq].
    Qed.

    Lemma singleton_block_render_sound Σ kn md body nrec marker source
        (single : md.(ind_bodies) = [body])
        (checked : uniform_block_source Σ kn md nrec source) :
      comparison_abstract_nested_constructor cmp (Σ, md.(ind_universes))
        (mkInd kn 0) marker (abstract_ind_instance md) nrec
        (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
        (smash_context [] md.(ind_params)) source
        (uniform_block_render Σ kn md nrec marker source checked).
    Proof.
      pose proof (comparison_uniform_render_sound _ _ _ _ _ marker _ _ _
        (singleton_uniform_source Σ kn md body nrec source single checked)) as sound.
      unfold singleton_uniform_source in sound.
      rw uniform_render_impl in sound. exact sound.
    Qed.

    Theorem singleton_block_payload_iff Σ kn md body nrec marker source payload
        (single : md.(ind_bodies) = [body]) :
      ∥ ∑ output,
        comparison_abstract_nested_constructor cmp (Σ, md.(ind_universes))
          (mkInd kn 0) marker (abstract_ind_instance md) nrec
          (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
          (smash_context [] md.(ind_params)) source output * payload output ∥ <->
      ∥ ∑ checked : uniform_block_source Σ kn md nrec source,
        payload (uniform_block_render Σ kn md nrec marker source checked) ∥.
    Proof.
      split.
      - intros [[output [abstracted positive]]].
        destruct (singleton_block_abstraction_factor _ _ _ _ _ _ _ _ single abstracted)
          as [checked eq]. apply sq. exists checked. now rw eq.
      - intros [[checked positive]]. apply sq. eexists; split.
        + eapply singleton_block_render_sound; exact single.
        + exact positive.
    Qed.

    (** Existing successful source abstractions already supply the singleton
        declaration certificate. Neither actual parameters nor their owner
        appear in the resulting proposition. *)
    Lemma comparison_abstractions_uniform_block Σ kn md body nrec marker :
      md.(ind_bodies) = [body] ->
      nrec <= md.(ind_npars) ->
      md.(ind_npars) = context_assumptions md.(ind_params) ->
      All (fun cd => ∑ output,
        comparison_abstract_nested_constructor cmp (Σ, md.(ind_universes))
          (mkInd kn 0) marker (abstract_ind_instance md) nrec
          (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
          (smash_context [] md.(ind_params))
          (nested_constructor_source kn md body cd) output) body.(ind_ctors) ->
      uniform_block Σ kn md nrec.
    Proof.
      intros single bound params checked. constructor; [now constructor | now constructor |].
      rw single. constructor; [ | constructor].
      eapply All_impl; [exact checked |]. intros cd [output abstracted].
      eapply singleton_uniform_source_back; [exact single |].
      eapply comparison_abstraction_uniform; exact abstracted.
    Qed.

    (** A stored maximum can bound the old opening search without losing a
        successful candidate. This keeps its exact output and positivity
        payload; it does not replace the search by a single specialization. *)
    Theorem uniform_maximum_bounds_successful_opening Σ kn md body marker
        check result nrec (payload : constructor_body -> term -> Type)
        (complete : forall n, n <= md.(ind_npars) ->
          check n = None -> uniform_block Σ kn md n -> False)
        (selected : uniform_block_maximum_with Σ kn md check = Some result)
        (single : md.(ind_bodies) = [body])
        (bound : nrec <= md.(ind_npars))
        (params : md.(ind_npars) = context_assumptions md.(ind_params)) :
      All (fun cd => ∑ output,
        comparison_abstract_nested_constructor cmp (Σ, md.(ind_universes))
          (mkInd kn 0) marker (abstract_ind_instance md) nrec
          (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
          (smash_context [] md.(ind_params))
          (nested_constructor_source kn md body cd) output * payload cd output)
        body.(ind_ctors) ->
      nrec <= uniform_npars_rec _ _ _ result.
    Proof.
      intro checked. eapply uniform_block_maximum_with_maximal;
        [exact complete | exact selected |].
      eapply comparison_abstractions_uniform_block;
        [exact single | exact bound | exact params |].
      eapply All_impl; [exact checked |]. intros cd [output [abstracted positive]].
      exists output; exact abstracted.
    Qed.

    (** Recover source abstraction at a fresh marker chosen by a nested use.
        Positivity of the instantiated fields is a separate obligation. *)
    Lemma uniform_block_comparison_abstractions Σ kn md body nrec marker :
      md.(ind_bodies) = [body] -> uniform_block Σ kn md nrec ->
      All (fun cd => ∑ output,
        comparison_abstract_nested_constructor cmp (Σ, md.(ind_universes))
          (mkInd kn 0) marker (abstract_ind_instance md) nrec
          (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
          (smash_context [] md.(ind_params))
          (nested_constructor_source kn md body cd) output) body.(ind_ctors).
    Proof.
      intros single [_ _ checked]. rw single in checked.
      inversion checked; subst.
      eapply All_impl; [eassumption |]. intros cd uniform.
      apply comparison_uniform_abstraction.
      eapply singleton_uniform_source; eassumption.
    Qed.

    Theorem singleton_uniform_block_iff Σ kn md body nrec marker
        (single : md.(ind_bodies) = [body])
        (bound : nrec <= md.(ind_npars))
        (params : md.(ind_npars) = context_assumptions md.(ind_params)) :
      ∥ uniform_block Σ kn md nrec ∥ <->
      ∥ All (fun cd => ∑ output,
        comparison_abstract_nested_constructor cmp (Σ, md.(ind_universes))
          (mkInd kn 0) marker (abstract_ind_instance md) nrec
          (firstn nrec (to_extended_list (smash_context [] md.(ind_params))))
          (smash_context [] md.(ind_params))
          (nested_constructor_source kn md body cd) output) body.(ind_ctors) ∥.
    Proof.
      split; intros [checked]; apply sq.
      - eapply uniform_block_comparison_abstractions; eassumption.
      - eapply comparison_abstractions_uniform_block; eassumption.
    Qed.
  End Declarations.
  (** Constructor checking supplies the parameter telescope separately from
      the source certificate. The certificate is checked in the staged
      arity environment, where all mutual heads are available. *)
  Section DeclarationSources.
    Context {positivity_reduction : PositivityReduction}.
    Context (Σ : global_env_ext) (kn : kername) (u : Instance.t).
    Context (recursive_head : inductive -> Type).
    Context (nonproof : context -> term -> Type).
    Context (proof : context -> term -> Type).
    Context (compare : context -> term -> term -> Type).

    (** [nonproof] is retained at exactly the nodes guarded by typed
        abstraction. In particular this interface does not unfold SProp
        proofs or replace typed conversion with untyped reduction. *)
    Inductive declaration_source (nrec : nat) : list term -> context -> term -> Type :=
    | dus_proof parameters Γ t :
        proof Γ t -> declaration_source nrec parameters Γ t
    | dus_closed parameters Γ t :
        no_ind_occ kn t -> declaration_source nrec parameters Γ t
    | dus_recursive parameters Γ ind args :
        recursive_head ind ->
        nonproof Γ (tInd ind u args) ->
        All2 (compare Γ) (firstn nrec args) parameters ->
        All (fun t => Box (no_ind_occ kn t)) args ->
        declaration_source nrec parameters Γ (tInd ind u args)
    | dus_inductive parameters Γ ind v args :
        nonproof Γ (tInd ind v args) ->
        ind.(inductive_mind) <> kn ->
        All (declaration_source nrec parameters Γ) args ->
        declaration_source nrec parameters Γ (tInd ind v args)
    | dus_product parameters Γ na sA sB A B :
        nonproof Γ (tProd na sA sB A B) ->
        declaration_source nrec parameters Γ A ->
        declaration_source nrec (map (lift 1 0) parameters) (vass na sA A :: Γ) B ->
        declaration_source nrec parameters Γ (tProd na sA sB A B)
    | dus_lambda parameters Γ na sA sB A B b :
        nonproof Γ (tLambda na sA sB A B b) ->
        declaration_source nrec parameters Γ A ->
        declaration_source nrec (map (lift 1 0) parameters) (vass na sA A :: Γ) b ->
        declaration_source nrec parameters Γ (tLambda na sA sB A B b)
    | dus_reduction parameters Γ t reduct :
        nonproof Γ t -> positivity_red Σ Γ t reduct ->
        declaration_source nrec parameters Γ reduct ->
        declaration_source nrec parameters Γ t
    | dus_up parameters Γ s s' A :
        nonproof Γ (tUp s s' A) ->
        declaration_source nrec parameters Γ A ->
        declaration_source nrec parameters Γ (tUp s s' A)
    (** The arity lift twin of [dus_up] (TO_REVIEW note 108). *)
    | dus_upA parameters Γ T s' f :
        nonproof Γ (tUpA T s' f) ->
        declaration_source nrec parameters Γ f ->
        declaration_source nrec parameters Γ (tUpA T s' f).

  End DeclarationSources.
  Section DeclarationTransport.
    Context {positivity_reduction : PositivityReduction}.
    Context (Σ Σ' : global_env_ext) (kn : kername) (u : Instance.t).
    Context (head head' : inductive -> Type).
    Context (nonproof nonproof' : context -> term -> Type).
    Context (proof proof' : context -> term -> Type).
    Context (proofs : forall Γ t, proof Γ t -> proof' Γ t).
    Context (compare compare' : context -> term -> term -> Type).
    Context (heads : forall ind, head ind -> head' ind).
    Context (nodes : forall Γ t, nonproof Γ t -> nonproof' Γ t).
    Context (comparisons : forall Γ t v, compare Γ t v -> compare' Γ t v).
    Context (reductions : forall Γ t v, positivity_red Σ Γ t v -> positivity_red Σ' Γ t v).

    Lemma declaration_source_impl n : forall parameters Γ t,
      declaration_source Σ kn u head nonproof proof compare n parameters Γ t ->
      declaration_source Σ' kn u head' nonproof' proof' compare' n parameters Γ t.
    Proof.
      fix transport 4. intros parameters Γ t checked.
      destruct checked as [parameters Γ t opaque | parameters Γ t absent |
        parameters Γ ind args owner relevant same absent |
        parameters Γ ind v args relevant foreign children |
        parameters Γ na sA sB A B relevant domain codomain |
        parameters Γ na sA sB A B b relevant domain body |
        parameters Γ t reduct relevant reduced rest |
        parameters Γ s s' A relevant inner |
        parameters Γ upT ups upf relevant inner].
      - apply dus_proof. now apply proofs.
      - now apply dus_closed.
      - apply dus_recursive; [now apply heads | now apply nodes | | exact absent].
        eapply All2_impl; [exact same |]. intros a b eq. now apply comparisons.
      - apply dus_inductive; [now apply nodes | exact foreign |].
        try clear relevant; try clear foreign.
        revert args children. fix fields 2. intros args children.
        destruct children; constructor; [now apply transport | now apply fields].
      - apply dus_product; [now apply nodes | now apply transport | now apply transport].
      - apply dus_lambda; [now apply nodes | now apply transport | now apply transport].
      - eapply dus_reduction; [now apply nodes | now apply reductions | now apply transport].

      - apply dus_up; [now apply nodes | now apply transport].
      - apply dus_upA; [now apply nodes | now apply transport].
    Defined.
  End DeclarationTransport.
  Section ConstructorUniformity.
    Context {red : PositivityReduction}.
    Context (cmp : global_env_ext -> context -> term -> term -> term -> Type).

    Definition nested_comparison_proof Σ Γ t :=
      ∑ A, cmp Σ Γ  t t A * cmp Σ Γ  A A (tSort sSProp).

    Definition constructor_uniform_source (Σ : global_env_ext) kn md :=
      declaration_source (arities_env Σ kn md) kn (abstract_ind_instance md)
        (uniform_block_head kn md)
        (nested_comparison_nonproof cmp (arities_env Σ kn md))
        (nested_comparison_proof (arities_env Σ kn md))
        (fun Γ arg formal => ∑ A, cmp (arities_env Σ kn md) Γ  arg formal A)
        md.(ind_npars_rec)
        (firstn md.(ind_npars_rec) (to_extended_list (smash_context [] md.(ind_params))))
        (smash_context [] md.(ind_params)).

    Definition constructor_uniform (Σ : global_env_ext) kn md T :=
      ∑ source s, Box (T = it_mkProd_or_LetIn md.(ind_params) s source) *
        constructor_uniform_source Σ kn md (expand_lets md.(ind_params) source).

    Definition uniform_comparison_positivity_criterion : PositivityCriterion :=
      {| positive_inductive Σ kn md :=
          positive_mutual_inductive_body (fun i cd =>
            comparison_positive_constructor cmp Σ kn md i [] cd.(cstr_type) *
            constructor_uniform Σ kn md cd.(cstr_type)) md |}.

    Lemma constructor_uniform_impl Σ Σ' kn md T
        (comparisons : forall Γ  t u A,
          cmp (arities_env Σ kn md) Γ  t u A ->
          cmp (arities_env Σ' kn md) Γ  t u A)
        (reductions : forall Γ t u,
          positivity_red (arities_env Σ kn md) Γ t u ->
          positivity_red (arities_env Σ' kn md) Γ t u) :
      constructor_uniform Σ kn md T -> constructor_uniform Σ' kn md T.
    Proof.
      intros [tail [s [shape checked]]]. exists tail, s. split; [exact shape|].
      eapply declaration_source_impl; [| | | | |exact checked].
      - intros Γ t [A [termtype sorttype]]. exists A. split;now apply comparisons.
      - intros ind head. exact head.
      - intros Γ t [A [sort [[termtype sorttype] nonproof]]].
        exists A, sort. split; [split|]; [now apply comparisons|now apply comparisons|exact nonproof].
      - intros Γ t u [A compared]. exists A. now apply comparisons.
      - exact reductions.
    Qed.

    Lemma constructor_uniform_arities Σ kn source target T
        (same : arities_decl source = arities_decl target) :
      constructor_uniform Σ kn source T -> constructor_uniform Σ kn target T.
    Proof.
      pose proof (f_equal ind_params same) as parameters.
      pose proof (f_equal ind_npars_rec same) as count.
      pose proof (f_equal abstract_ind_instance same) as instance.
      pose proof (f_equal (fun md => #|md.(ind_bodies)|) same) as members.
      cbn [arities_decl] in parameters, count.
      change (abstract_ind_instance source = abstract_ind_instance target) in instance.
      cbn [arities_decl] in members. rw !length_map in members.
      assert (environment : arities_env Σ kn source = arities_env Σ kn target).
      { unfold arities_env. now rw same. }
      intros [tail [s [[shape] checked]]]. exists tail, s. split.
      - constructor. now rw -parameters.
      - unfold constructor_uniform_source in *.
        rw -parameters -count -instance -environment.
        eapply declaration_source_impl; [| | | | |exact checked].
        + intros Γ t opaque. exact opaque.
        + intros ind [valid]. constructor. unfold uniform_block_head in *.
          destruct valid as [name index]. split; [exact name|now rw -members].
        + intros Γ t nonproof. exact nonproof.
        + intros Γ t u compared. exact compared.
        + intros Γ t u reduced. exact reduced.
    Qed.
  End ConstructorUniformity.

  Section CertifiedOpening.
    Context {positivity_reduction : PositivityReduction}.
    Context (cmp : global_env_ext -> context -> term -> term -> term -> Type).

    (** The existing nested rule can consume source certificates directly.
        All side conditions, including capture avoidance, and the checked
        positivity payload are retained at the original prefix length. *)
    Lemma cpa_nested_certified (Σ : global_env_ext) kn md heads Γ ind u args container body nrec :
        declared_inductive Σ ind container body ->
        container.(ind_bodies) = [body] ->
        nested_indices_nonrecursive kn u container.(ind_params) (firstn container.(ind_npars) args) body ->
        ind.(inductive_ind) = 0 ->
        ind.(inductive_mind) <> kn ->
        container.(ind_npars) = context_assumptions container.(ind_params) ->
        nrec <= container.(ind_npars) ->
        #|args| = ind_realargs body ->
        All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) (skipn nrec args) ->
        closedn #|Γ| (tInd ind u args) ->
        nested_capture_free Σ Γ (tInd ind u args) ->
        (** Quantifying over fresh markers makes the witness independent of the
            fresh name chosen by an environment extension. *)
        (forall marker,
          lookup_env Σ marker.(inductive_mind) = None ->
          marker.(inductive_mind) <> kn -> marker.(inductive_ind) = 0 ->
          All (fun head => Box (marker.(inductive_mind) <> (fst head).(inductive_mind))) heads ->
          All (fun occurrence_term => Box (no_ind_occ marker.(inductive_mind) occurrence_term)) args ->
          All (fun cd => Box (no_ind_occ marker.(inductive_mind)
            (nested_constructor_source ind.(inductive_mind) container body cd))) body.(ind_ctors) ->
          All (fun cd => comparison_certified_payload
            (Σ.1, container.(ind_universes)) ind (abstract_ind_instance container) nrec cmp
            marker (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
            (smash_context [] container.(ind_params))
            (nested_constructor_source ind.(inductive_mind) container body cd)
            (fun abstracted => comparison_positive_container cmp Σ kn md
              ((marker, u) :: heads) (Γ ,,, nested_open_context u container nrec args) marker u
              (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted)))
            body.(ind_ctors)) ->
        comparison_positive_argument cmp Σ kn md heads Γ (tInd ind u args).
    Proof.
      intros declared single independent zero foreign parameters prefix count
        absent closed captures constructors.
      eapply cpa_nested; try eassumption.
      intros marker fresh different index freshheads freshargs freshsources.
      specialize (constructors marker fresh different index freshheads freshargs freshsources).
      eapply All_impl; [exact constructors |]. intros cd checked.
      now apply comparison_payload_rebuild.
    Qed.
  End CertifiedOpening.

End NestedUniformParameters.
