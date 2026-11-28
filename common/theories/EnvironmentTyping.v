(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require CMorphisms CRelationClasses.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UnivConstraintType Universes Environment Reflect Primitive.
From Equations Require Import Equations.

From MetaRocq.Utils Require Import MRNoConfusion.

Module Lookup (T : Term) (E : EnvironmentSig T).

  Import T E.

  (** ** Environment lookup *)

  Definition declared_constant_gen (lookup : kername -> option global_decl) (id : kername) decl : Prop :=
    lookup id = Some (ConstantDecl decl).

  Definition declared_constant (Σ : global_env) id decl := In (id,ConstantDecl decl) (declarations Σ).

  Definition declared_minductive_gen (lookup : kername -> option global_decl) mind decl :=
    lookup mind = Some (InductiveDecl decl).

  Definition declared_minductive Σ mind decl := In (mind,InductiveDecl decl) (declarations Σ).

  Definition declared_inductive_gen lookup ind mdecl decl :=
    declared_minductive_gen lookup (inductive_mind ind) mdecl /\
    List.nth_error mdecl.(ind_bodies) (inductive_ind ind) = Some decl.

  Definition declared_inductive Σ ind mdecl decl :=
    declared_minductive Σ (inductive_mind ind) mdecl /\
    List.nth_error mdecl.(ind_bodies) (inductive_ind ind) = Some decl.

  Definition declared_constructor_gen lookup cstr mdecl idecl cdecl : Prop :=
    declared_inductive_gen lookup (fst cstr) mdecl idecl /\
    List.nth_error idecl.(ind_ctors) (snd cstr) = Some cdecl.

  Definition declared_constructor Σ cstr mdecl idecl cdecl :=
    declared_inductive Σ (fst cstr) mdecl idecl /\
    List.nth_error idecl.(ind_ctors) (snd cstr) = Some cdecl.

  Definition declared_projection_gen lookup (proj : projection) mdecl idecl cdecl pdecl
  : Prop :=
    declared_constructor_gen lookup (proj.(proj_ind), 0) mdecl idecl cdecl /\
    List.nth_error idecl.(ind_projs) proj.(proj_arg) = Some pdecl /\
    mdecl.(ind_npars) = proj.(proj_npars).

  Definition declared_projection Σ (proj : projection) mdecl idecl cdecl pdecl
  : Prop :=
    declared_constructor Σ (proj.(proj_ind), 0) mdecl idecl cdecl /\
    List.nth_error idecl.(ind_projs) proj.(proj_arg) = Some pdecl /\
    mdecl.(ind_npars) = proj.(proj_npars).

  Definition lookup_constant_gen (lookup : kername -> option global_decl) kn :=
    match lookup kn with
    | Some (ConstantDecl d) => Some d
    | _ => None
    end.

  Definition lookup_constant Σ := lookup_constant_gen (lookup_env Σ).

  Definition lookup_minductive_gen (lookup : kername -> option global_decl) mind :=
    match lookup mind with
    | Some (InductiveDecl decl) => Some decl
    | _ => None
    end.

  Definition lookup_minductive Σ := lookup_minductive_gen (lookup_env Σ).

  Definition lookup_inductive_gen lookup ind :=
    match lookup_minductive_gen lookup (inductive_mind ind) with
    | Some mdecl =>
      match nth_error mdecl.(ind_bodies) (inductive_ind ind) with
      | Some idecl => Some (mdecl, idecl)
      | None => None
      end
    | None => None
    end.

  Definition lookup_inductive Σ := lookup_inductive_gen (lookup_env Σ).

  Definition lookup_constructor_gen lookup ind k :=
    match lookup_inductive_gen lookup ind with
    | Some (mdecl, idecl) =>
      match nth_error idecl.(ind_ctors) k with
      | Some cdecl => Some (mdecl, idecl, cdecl)
      | None => None
      end
    | _ => None
    end.

  Definition lookup_constructor Σ := lookup_constructor_gen (lookup_env Σ).

  Definition lookup_projection_gen lookup p :=
    match lookup_constructor_gen lookup p.(proj_ind) 0 with
    | Some (mdecl, idecl, cdecl) =>
      match nth_error idecl.(ind_projs) p.(proj_arg) with
      | Some pdecl => Some (mdecl, idecl, cdecl, pdecl)
      | None => None
      end
    | _ => None
    end.

  Definition lookup_projection Σ := lookup_projection_gen (lookup_env Σ).

  Lemma declared_constant_lookup_gen {lookup kn cdecl} :
    declared_constant_gen lookup kn cdecl ->
    lookup_constant_gen lookup kn = Some cdecl.
  Proof.
    unfold declared_constant_gen, lookup_constant_gen.
    now intros ->.
  Qed.

  Lemma lookup_constant_declared_gen {lookup kn cdecl} :
    lookup_constant_gen lookup kn = Some cdecl ->
    declared_constant_gen lookup kn cdecl.
  Proof.
    unfold declared_constant_gen, lookup_constant_gen.
    destruct lookup as [[]|] => //. congruence.
  Qed.

  Lemma declared_minductive_lookup_gen {lookup ind mdecl} :
    declared_minductive_gen lookup ind mdecl ->
    lookup_minductive_gen lookup ind = Some mdecl.
  Proof.
    rw /declared_minductive_gen /lookup_minductive_gen.
    now intros ->.
  Qed.

  Lemma lookup_minductive_declared_gen {lookup ind mdecl} :
    lookup_minductive_gen lookup ind = Some mdecl ->
    declared_minductive_gen lookup ind mdecl.
  Proof.
    rw /declared_minductive_gen /lookup_minductive_gen.
    destruct lookup as [[]|] => //. congruence.
  Qed.

  Lemma declared_inductive_lookup_gen {lookup ind mdecl idecl} :
    declared_inductive_gen lookup ind mdecl idecl ->
    lookup_inductive_gen lookup ind = Some (mdecl, idecl).
  Proof.
    rw /declared_inductive_gen /lookup_inductive_gen.
    intros []. now rw (declared_minductive_lookup_gen H) H0.
  Qed.

  Lemma lookup_inductive_declared_gen {lookup ind mdecl idecl} :
    lookup_inductive_gen lookup ind = Some (mdecl, idecl) ->
    declared_inductive_gen lookup ind mdecl idecl.
  Proof.
    rw /declared_inductive_gen /lookup_inductive_gen.
    destruct lookup_minductive_gen as [[]|] eqn:hl => //=.
    destruct nth_error eqn:hnth => //. intros [= <- <-].
    split => //.
    apply (lookup_minductive_declared_gen hl).
  Qed.

  Lemma declared_constructor_lookup_gen {lookup id mdecl idecl cdecl} :
    declared_constructor_gen lookup id mdecl idecl cdecl ->
    lookup_constructor_gen lookup id.1 id.2 = Some (mdecl, idecl, cdecl).
  Proof.
    intros []. unfold lookup_constructor_gen.
    rw (declared_inductive_lookup_gen (lookup := lookup) H) /= H0 //.
  Qed.

  Lemma lookup_constructor_declared_gen {lookup id mdecl idecl cdecl} :
    lookup_constructor_gen lookup id.1 id.2 = Some (mdecl, idecl, cdecl) ->
    declared_constructor_gen lookup id mdecl idecl cdecl.
  Proof.
    unfold lookup_constructor_gen.
    destruct lookup_inductive_gen as [[]|] eqn:hl => //=.
    destruct nth_error eqn:hnth => //. intros [= <- <-].
    split => //.
    apply (lookup_inductive_declared_gen hl). congruence.
  Qed.

  Lemma declared_projection_lookup_gen {lookup p mdecl idecl cdecl pdecl} :
    declared_projection_gen lookup p mdecl idecl cdecl pdecl ->
    lookup_projection_gen lookup p = Some (mdecl, idecl, cdecl, pdecl).
  Proof.
    intros [? []]. unfold lookup_projection_gen.
    rw (declared_constructor_lookup_gen (lookup := lookup) H) /= H0 //.
  Qed.

  Lemma lookup_projection_declared_gen {lookup p mdecl idecl cdecl pdecl} :
    ind_npars mdecl = p.(proj_npars) ->
    lookup_projection_gen lookup p = Some (mdecl, idecl, cdecl, pdecl) ->
    declared_projection_gen lookup p mdecl idecl cdecl pdecl.
  Proof.
    intros hp. unfold lookup_projection_gen.
    destruct lookup_constructor_gen as [[[] ?]|] eqn:hl => //=.
    destruct nth_error eqn:hnth => //. intros [= <- <-]. subst c p0.
    split => //.
    apply (lookup_constructor_declared_gen (id:=(proj_ind p, 0)) hl).
  Qed.

  Definition on_udecl_decl {A} (F : universes_decl -> A) d : A :=
  match d with
  | ConstantDecl cb => F cb.(cst_universes)
  | InductiveDecl mb => F mb.(ind_universes)
  end.

  Definition universes_decl_of_decl := on_udecl_decl (fun x => x).

  (* Definition LevelSet_add_list l := LevelSet.union (LevelSetProp.of_list l). *)

  Definition global_levels (univs : ContextSet.t) : LevelSet.t :=
    LevelSet.union (ContextSet.levels univs) (LevelSet.singleton (Level.lzero)).

  Lemma global_levels_InSet Σ :
    LevelSet.In Level.lzero (global_levels Σ).
  Proof.
    apply LevelSet.union_spec; right.
    now apply LevelSet.singleton_spec.
  Qed.

  Lemma global_levels_memSet univs :
    LevelSet.mem Level.lzero (global_levels univs) = true.
  Proof.
    apply LevelSet.mem_spec, global_levels_InSet.
  Qed.

  (** Fold over declarations to compute environment constraints. *)

  Definition global_constraints (Σ : global_env) : UnivConstraintSet.t :=
    snd Σ.(universes).

  Definition global_uctx (Σ : global_env) : ContextSet.t :=
    (global_levels Σ.(universes), global_constraints Σ).

  Definition global_ext_levels (Σ : global_env_ext) : LevelSet.t :=
    LevelSet.union (levels_of_udecl (snd Σ)) (global_levels Σ.1.(universes)).

  Definition global_ext_constraints (Σ : global_env_ext) : UnivConstraintSet.t :=
    UnivConstraintSet.union
      (constraints_of_udecl (snd Σ))
      (global_constraints Σ.1).

  Coercion global_ext_constraints : global_env_ext >-> UnivConstraintSet.t.

  Definition global_ext_uctx (Σ : global_env_ext) : ContextSet.t :=
    (global_ext_levels Σ, global_ext_constraints Σ).


  Lemma global_ext_levels_InSet Σ :
    LevelSet.In Level.lzero (global_ext_levels Σ).
  Proof.
    apply LevelSet.union_spec; right.
    now apply global_levels_InSet.
  Qed.

  (** Check that [uctx] instantiated at [u] is consistent with
    the current universe graph. *)

  Definition consistent_instance `{checker_flags} (lvs : LevelSet.t) (φ : UnivConstraintSet.t) uctx (u : Instance.t) :=
    match uctx with
    | Monomorphic_ctx => List.length u = 0
    | Polymorphic_ctx c =>
      (* levels of the instance already declared *)
      forallb (fun l : Universe.t => LevelSet.subset (Universe.levels l) lvs) u /\
      List.length u = List.length c.1 /\
      valid_constraints φ (subst_instance_cstrs u c.2)
    end.

  Definition consistent_instance_ext `{checker_flags} Σ :=
    consistent_instance (global_ext_levels Σ) (global_ext_constraints Σ).

  Lemma consistent_instance_length {cf : checker_flags} {Σ : global_env_ext} {univs u} :
    consistent_instance_ext Σ univs u ->
    #|u| = #|abstract_instance univs|.
  Proof.
    unfold consistent_instance_ext, consistent_instance.
    destruct univs; simpl; auto.
    intros [_ [H _]].
    destruct cst; simpl in *.
    now rw H; cbn; autorewrite with len.
  Qed.

  Definition wf_universe Σ (u : Universe.t) : Prop :=
    forall l, LevelExprSet.In l u -> LevelSet.In (LevelExpr.get_level l) (global_ext_levels Σ).

  Definition wf_sort `{checker_flags} Σ (s : sort) : Prop :=
    match s with
    | sSProp => use_sprop = true
    | sProp => use_sprop = false
    | sType u => wf_universe Σ u
    end.

  Lemma wf_sort_propositional_exclusive `{checker_flags} Σ :
    ~ (wf_sort Σ sProp /\ wf_sort Σ sSProp).
  Proof. cbn. intros [hProp hSProp]. congruence. Qed.

  Definition wf_universe_dec Σ u : {wf_universe Σ u} + {~wf_universe Σ u}.
  Proof.
    cbv [wf_universe LevelExprSet.In LevelExprSet.this Universe.t_set].
    destruct u as [[t _] _].
    induction t as [|t ts [IHt|IHt]]; [ left | | right ].
    { inversion 1. }
    { destruct (LevelSetProp.In_dec (LevelExpr.get_level t) (global_ext_levels Σ)) as [H|H]; [ left | right ].
      { inversion 1; subst; auto. }
      { intro H'; apply H, H'; now constructor. } }
    { intro H; apply IHt; intros; apply H; now constructor. }
  Defined.

  Definition wf_sort_dec `{checker_flags} Σ s : {wf_sort Σ s} + {~wf_sort Σ s}.
  Proof.
    destruct s; cbn.
    - destruct use_sprop; [left | right]; congruence.
    - destruct use_sprop; [right | left]; congruence.
    - apply wf_universe_dec.
  Defined.

  Lemma declared_ind_declared_constructors `{cf : checker_flags} {Σ ind mib oib} :
    declared_inductive Σ ind mib oib ->
    Alli (fun i => declared_constructor Σ (ind, i) mib oib) 0 (ind_ctors oib).
  Proof using.
    move=> inddecl.
    apply: forall_nth_error_Alli=> /= i x eq => //.
  Qed.

End Lookup.

Module Type LookupSig (T : Term) (E : EnvironmentSig T).
  Include Lookup T E.
End LookupSig.

Module EnvTyping (T : Term) (E : EnvironmentSig T) (TU : TermUtils T E).

  Import T E TU.

  (** Well-formedness of local environments embeds a sorting for each variable *)

  (* A declaration RECORDS the sort of its type, so what is well formed has to
     be well formed AT that sort: otherwise nothing determines it, and the
     sort an [All_decls_alpha] compares two declarations' types at is one
     neither of them is typed at. *)
  Abbreviation on_local_decl P Γ d :=
    (P Γ (j_decl_s d (Some d.(decl_sort)))) (only parsing).

  (* A [def] RECORDS the sort of its type, as a declaration does, so what is
     well formed has to be well formed AT that sort: [fix_context] builds a
     [vass] out of it, and [conv_mfixpoint] compares two definitions' types AT
     the sort they share.  Without this the recorded sort is constrained by
     nothing.  Same criterion as [on_local_decl] above. *)
  Definition on_def_type (P : context -> judgment -> Type) Γ (d : def Sort.t term) :=
    P Γ (TypUnivRel d.(dtype) d.(dsort) d.(dname).(binder_relevance)).

  Definition on_def_body (P : context -> judgment -> Type) types Γ (d : def Sort.t term) :=
    P (Γ ,,, types) (TermTypRel d.(dbody) (lift0 #|types| d.(dtype)) d.(dname).(binder_relevance)).

  (* Various kinds of lifts *)

  Definition lift_wf_term wf_term (j : judgment) := option_default wf_term (j_term j) (unit : Type) × wf_term (j_typ j).
  Abbreviation lift_wf_term1 wf_term := (fun (Γ : context) => lift_wf_term (wf_term Γ)).

  Definition lift_wfu_term wf_term wf_univ (j : judgment) := option_default wf_term (j_term j) (unit : Type) × wf_term (j_typ j) × option_default wf_univ (j_univ j) (unit : Type).

  Definition lift_wfb_term wfb_term (j : judgment) := option_default wfb_term (j_term j) true && wfb_term (j_typ j).
  Abbreviation lift_wfb_term1 wfb_term := (fun (Γ : context) => lift_wfb_term (wfb_term Γ)).

  Definition lift_wfbu_term wfb_term wfb_univ (j : judgment) := option_default wfb_term (j_term j) true && wfb_term (j_typ j) && option_default wfb_univ (j_univ j) true.

  (** Logical side conditions are explicit Type-valued data, rather than
      propositions supplied to a Type-polymorphic product. *)
  Definition lift_sorting checking sorting : judgment -> Type :=
    fun j => option_default (fun tm => checking tm (j_typ j)) (j_term j) (unit : Type) ×
                                ∑ s, sorting (j_typ j) s ×
                                  Box (option_default (fun u => u = s) (j_univ j) True /\
                                       isSortRelOpt s (j_rel j)).

  Abbreviation lift_sorting1 checking sorting := (fun Γ => lift_sorting (checking Γ) (sorting Γ)).
  Abbreviation lift_sorting2 checking sorting := (fun Σ Γ => lift_sorting (checking Σ Γ) (sorting Σ Γ)).

  Abbreviation typing_sort typing := (fun T s => typing T (tSort s)).
  Abbreviation typing_sort1 typing := (fun Γ T s => typing Γ T (tSort s)).
  Abbreviation typing_sort2 typing := (fun Σ Γ T s => typing Σ Γ T (tSort s)).

  Definition lift_typing0 typing := lift_sorting typing (typing_sort typing).
  Abbreviation lift_typing1 typing := (fun Γ => lift_typing0 (typing Γ)).
  Abbreviation lift_typing typing := (fun Σ Γ => lift_typing0 (typing Σ Γ)).

  Abbreviation Prop_local_conj P Q := (fun Γ t T => P Γ t T × Q Γ t T).
  Abbreviation Prop_conj P Q := (fun Σ Γ t T => P Σ Γ t T × Q Σ Γ t T).

  Definition lift_typing_conj (P Q : context -> _) := lift_typing1 (Prop_local_conj P Q).

  Lemma lift_wf_term_it_impl {P Q} {tm tm' : option term} {t t' : term} {u u' r r'} :
    forall tu: lift_wf_term P (Judge tm t u r),
    match tm', tm with None, _ => unit | Some tm', Some tm => P tm -> Q tm' | _, _ => Empty_set end ->
    (P t -> Q t') ->
    lift_wf_term Q (Judge tm' t' u' r').
  Proof.
    intros (Htm & Hs) HPQc HPQs.
    split; auto.
    destruct tm, tm' => //=. now apply HPQc.
  Qed.

  Lemma lift_wf_term_f_impl P Q tm t u u' r r' :
    forall f,
    lift_wf_term P (Judge tm t u r) ->
    (forall t, P t -> Q (f t)) ->
    lift_wf_term Q (Judge (option_map f tm) (f t) u' r').
  Proof.
    unfold lift_wf_term; cbn.
    intros f (Hb & Ht) HPQ.
    split; auto.
    destruct tm; cbn in *; auto.
  Defined.

  Lemma lift_wf_term_impl P Q j :
    lift_wf_term P j ->
    (forall t, P t -> Q t) ->
    lift_wf_term Q j.
  Proof.
    unfold lift_wf_term; cbn.
    intros (Hb & Ht) HPQ.
    split; auto.
    destruct j_term; cbn in *; auto.
  Defined.

  Lemma lift_wfbu_term_f_impl (P Q : term -> bool) tm t u r :
    forall f fu,
    lift_wfbu_term P (P ∘ tSort) (Judge tm t u r) ->
    (forall u, f (tSort u) = tSort (fu u)) ->
    (forall t, P t -> Q (f t)) ->
    lift_wfbu_term Q (Q ∘ tSort) (Judge (option_map f tm) (f t) (option_map fu u) r).
  Proof.
    unfold lift_wfbu_term; cbn.
    intros. rtoProp.
    repeat split; auto.
    1: destruct tm; cbn in *; auto.
    destruct u; rw //= -H0 //. auto.
  Defined.

  Lemma lift_wf_wfb_term (p : _ -> bool) j :
    reflectT (lift_wf_term (fun t => Box (p t)) j) (lift_wfb_term p j).
  Proof.
    apply reflectT_and.
    - apply reflect_option_default, reflectT_pred.
    - apply reflectT_pred.
  Qed.

  Lemma lift_wfu_wfbu_term (p : _ -> bool) (pu : _ -> bool) j :
    reflectT (lift_wfu_term (fun t => Box (p t)) (fun u => Box (pu u)) j)
      (lift_wfbu_term p pu j).
  Proof.
    unfold lift_wfu_term, lift_wfbu_term.
    rw -andbA.
    apply reflectT_and.
    - apply reflect_option_default, reflectT_pred.
    - apply reflectT_and.
      + apply reflectT_pred.
      + apply reflect_option_default, reflectT_pred.
  Qed.

  Lemma unlift_TermTyp {Pc Ps tm ty u r} :
    lift_sorting Pc Ps (Judge (Some tm) ty u r) ->
    Pc tm ty.
  Proof.
    apply fst.
  Defined.

  Definition unlift_TypUniv {Pc Ps tm ty u r} :
    lift_sorting Pc Ps (Judge tm ty (Some u) r) ->
    Ps ty u
    := fun H => eq_rect_r _ H.2.π2.1 (unbox H.2.π2.2).p1.

  Definition lift_sorting_extract {c s tm ty r} (w : lift_sorting c s (Judge tm ty None r)) :
    lift_sorting c s (Judge tm ty (Some w.2.π1) r)
    := (w.1, (w.2.π1; (w.2.π2.1, (box (conj eq_refl (unbox w.2.π2.2).p2))))).

  Lemma lift_sorting_forget_univ {Pc Ps tm ty u r} :
    lift_sorting Pc Ps (Judge tm ty u r) ->
    lift_sorting Pc Ps (Judge tm ty None r).
  Proof.
    intros (checked & s & sorted & conditions).
    split; [exact checked|].
    exists s. split; [exact sorted|].
    exact (box_map (fun h => conj I h.p2) conditions).
  Qed.

  Lemma lift_sorting_forget_body {Pc Ps tm ty u r} :
    lift_sorting Pc Ps (Judge tm ty u r) ->
    lift_sorting Pc Ps (Judge None ty u r).
  Proof.
    intros (? & ? & ? & [[? ?]]).
    repeat (eexists; tea).
  Qed.

  Lemma lift_sorting_forget_rel {Pc Ps tm ty u r} :
    lift_sorting Pc Ps (Judge tm ty u r) ->
    lift_sorting Pc Ps (Judge tm ty u None).
  Proof.
    intros (? & ? & ? & [[? ?]]).
    repeat (eexists; tea).
  Qed.

  Lemma lift_sorting_ex_it_impl_gen {Pc Qc Ps Qs} {tm tm' : option term} {t t' : term} {r r' : option relevance} :
    forall tu: lift_sorting Pc Ps (Judge tm t None r),
    let s := tu.2.π1 in
    match tm', tm with None, _ => unit | Some tm', Some tm => Pc tm t -> Qc tm' t' | _, _ => Empty_set end ->
    (Ps t s -> isSortRelOpt s r -> ∑ s', Qs t' s' × Box (isSortRelOpt s' r')) ->
    lift_sorting Qc Qs (Judge tm' t' None r').
  Proof.
    intros (? & ? & Hs & [[e er]]) s HPQc HPQs.
    split.
    - destruct tm, tm' => //=. now apply HPQc.
    - specialize (HPQs Hs er) as (s' & H & He).
      exists s'. exact (H, box (conj I (unbox He))).
  Qed.

  Lemma lift_sorting_it_impl_gen {Pc Qc Ps Qs} {tm tm' : option term} {t t' : term} {u r} :
    forall tu: lift_sorting Pc Ps (Judge tm t u r),
    let s := tu.2.π1 in
    match tm', tm with None, _ => unit | Some tm', Some tm => Pc tm t -> Qc tm' t' | _, _ => Empty_set end ->
    (Ps t s -> Qs t' s) ->
    lift_sorting Qc Qs (Judge tm' t' u r).
  Proof.
    intros (? & ? & Hs & e) s HPQc HPQs.
    split.
    - destruct tm, tm' => //=. now apply HPQc.
    - eexists. split; [now apply HPQs|].
      destruct u => //.
  Qed.

  Lemma lift_sorting_fu_it_impl {Pc Qc Ps Qs} {tm : option term} {t : term} {u r} :
    forall f fu, forall tu: lift_sorting Pc Ps (Judge tm t u r),
    let s := tu.2.π1 in
    option_default (fun rel => isSortRel s rel -> isSortRel (fu s) rel) r True ->
    option_default (fun tm => Pc tm t -> Qc (f tm) (f t)) tm unit ->
    (Ps t s -> Qs (f t) (fu s)) ->
    lift_sorting Qc Qs (Judge (option_map f tm) (f t) (option_map fu u) r).
  Proof.
    intros ?? (? & ? & Hs & [[e er]]) s Hr HPQc HPQs.
    split.
    - destruct tm => //=. now apply HPQc.
    - eexists. split; [now apply HPQs|].
      constructor; split.
      + destruct u => //.
        cbn. f_equal => //.
      + destruct r => //.
        now apply Hr.
  Qed.

  Lemma lift_sorting_f_it_impl {Pc Qc Ps Qs} {j : judgment} :
    forall f, forall tu: lift_sorting Pc Ps j,
    let s := tu.2.π1 in
    option_default (fun tm => Pc tm (j_typ j) -> Qc (f tm) (f (j_typ j))) (j_term j) unit ->
    (Ps (j_typ j) s -> Qs (f (j_typ j)) s) ->
    lift_sorting Qc Qs (judgment_map f j).
  Proof.
    intro f.
    replace (judgment_map f j) with (Judge (option_map f (j_term j)) (f (j_typ j)) (option_map id (j_univ j)) (j_rel j)).
    2: unfold judgment_map; destruct j_univ => //.
    intro tu.
    apply lift_sorting_fu_it_impl with (fu := id) (tu := tu).
    destruct tu as (? & s & ?); cbn; clear.
    destruct j_rel => //.
  Qed.

  Lemma lift_sorting_it_impl {Pc Qc Ps Qs} {j} :
    forall tu: lift_sorting Pc Ps j,
    let s := tu.2.π1 in
    option_default (fun tm => Pc tm (j_typ j) -> Qc tm (j_typ j)) (j_term j) unit ->
    (Ps (j_typ j) s -> Qs (j_typ j) s) ->
    lift_sorting Qc Qs j.
  Proof.
    relativize (lift_sorting Qc Qs j).
    1: apply lift_sorting_f_it_impl with (f := id).
    destruct j, j_term => //.
  Qed.

  Lemma lift_sorting_fu_impl {Pc Qc Ps Qs tm t u r} :
    forall f fu,
    lift_sorting Pc Ps (Judge tm t u r) ->
    (forall r s, isSortRelOpt s r -> isSortRelOpt (fu s) r) ->
    (forall t T, Pc t T -> Qc (f t) (f T)) ->
    (forall t u, Ps t u -> Qs (f t) (fu u)) ->
    lift_sorting Qc Qs (Judge (option_map f tm) (f t) (option_map fu u) r).
  Proof.
    intros ?? tu Hr ??.
    apply lift_sorting_fu_it_impl with (tu := tu); auto.
    1: destruct r => //=; apply Hr with (r := Some _).
    destruct tm => //=. auto.
  Qed.

  Lemma lift_typing_fu_impl {P Q tm t u r} :
    forall f fu,
    lift_typing0 P (Judge tm t u r) ->
    (forall t T, P t T -> Q (f t) (f T)) ->
    (forall u, f (tSort u) = tSort (fu u)) ->
    (forall r s, isSortRelOpt s r -> isSortRelOpt (fu s) r) ->
    lift_typing0 Q (Judge (option_map f tm) (f t) (option_map fu u) r).
  Proof.
    intros ?? HT HPQ Hf Hr.
    apply lift_sorting_fu_impl with (1 := HT); tas.
    intros; rw -Hf; now apply HPQ.
  Qed.

  Lemma lift_sorting_f_impl {Pc Qc Ps Qs j} :
    forall f,
    lift_sorting Pc Ps j ->
    (forall t T, Pc t T -> Qc (f t) (f T)) ->
    (forall t u, Ps t u -> Qs (f t) u) ->
    lift_sorting Qc Qs (judgment_map f j).
  Proof.
    intros ? tu ??.
    apply lift_sorting_f_it_impl with (tu := tu); auto.
    destruct j_term => //=. auto.
  Qed.

  Lemma lift_typing_f_impl {P Q j} :
    forall f,
    lift_typing0 P j ->
    (forall t T, P t T -> Q (f t) (f T)) ->
    (forall u, f (tSort u) = tSort u) ->
    lift_typing0 Q (judgment_map f j).
  Proof.
    intros ? HT HPQ Hf.
    apply lift_sorting_f_impl with (1 := HT); tas.
    intros; rw -Hf; now apply HPQ.
  Qed.

  Lemma lift_typing_map {P} f j :
    lift_typing0 (fun t T => P (f t) (f T)) j ->
    (forall u, f (tSort u) = tSort u) ->
    lift_typing0 P (judgment_map f j).
  Proof.
    intros HT Hf.
    apply lift_typing_f_impl with (1 := HT) => //.
  Qed.

  Lemma lift_typing_mapu {P} f fu {tm ty u r} :
    lift_typing0 (fun t T => P (f t) (f T)) (Judge tm ty u r) ->
    (forall u, f (tSort u) = tSort (fu u)) ->
    (forall r s, isSortRelOpt s r -> isSortRelOpt (fu s) r) ->
    lift_typing0 P (Judge (option_map f tm) (f ty) (option_map fu u) r).
  Proof.
    intros HT.
    eapply lift_typing_fu_impl with (1 := HT) => //.
  Qed.

  Lemma lift_sorting_impl {Pc Qc Ps Qs j} :
    lift_sorting Pc Ps j ->
    (forall t T, Pc t T -> Qc t T) ->
    (forall t u, Ps t u -> Qs t u) ->
    lift_sorting Qc Qs j.
  Proof.
    intros tu ??.
    apply lift_sorting_it_impl with (tu := tu); auto.
    destruct j_term => //=. auto.
  Qed.

  Lemma lift_typing_impl {P Q j} :
    lift_typing0 P j ->
    (forall t T, P t T -> Q t T) ->
    lift_typing0 Q j.
  Proof.
    intros HT HPQ.
    apply lift_sorting_impl with (1 := HT); tas.
    intros; now apply HPQ.
  Qed.

  Lemma lift_typing_subject {P Q j} :
    lift_typing0 P j ->
    (forall t T, P t T -> Q t) ->
    lift_wf_term Q j.
  Proof.
    intros (? & ? & ? & _) HPQ.
    split; eauto.
    destruct j_term => //=.
    eauto.
  Qed.

  Lemma lift_typing_subjtyp {P Q Q' j} :
    lift_typing0 P j ->
    (forall t T, P t T -> Q t × Q T) ->
    (forall u, Q (tSort u) -> Q' u) ->
    lift_wfu_term Q Q' j.
  Proof.
    intros (Htm & s & Hty & [[e er]]) HPQ HQQ'.
    repeat split.
    - destruct j_term => //=. eapply fst, HPQ, Htm.
    - eapply fst, HPQ, Hty.
    - destruct j_univ => //=. rw e. eapply HQQ', snd, HPQ, Hty.
  Qed.

  Section TypeLocal.
    Context (typing : forall (Γ : context), judgment -> Type).

    Inductive All_local_env : context -> Type :=
    | localenv_nil :
        All_local_env []

    | localenv_cons_abs Γ na s t :
        All_local_env Γ ->
        typing Γ (j_vass_s na t s) ->
        All_local_env (Γ ,, vass na s t)

    | localenv_cons_def Γ na s b t :
        All_local_env Γ ->
        typing Γ (Judge (Some b) t (Some s) (Some na.(binder_relevance))) ->
        All_local_env (Γ ,, vdef na s b t).

  Derive Signature NoConfusion for All_local_env.
  End TypeLocal.
  (* Scheme All for All_local_env. *)
  Arguments localenv_nil {_}.
  Arguments localenv_cons_def {_ _ _ _ _ _} _ _.
  Arguments localenv_cons_abs {_ _ _ _ _} _ _.

  Definition localenv_cons {typing Γ na bo t s} :
    All_local_env typing Γ ->
    typing Γ (Judge bo t (Some s) (Some na.(binder_relevance))) ->
    All_local_env typing (Γ ,, mkdecl na bo t s)
    := match bo with None => localenv_cons_abs | Some b => localenv_cons_def end.

  Definition All_local_env_snoc {P Γ decl} : All_local_env P Γ -> on_local_decl P Γ decl -> All_local_env P (Γ ,, decl) :=
    match decl with mkdecl na bo t s => localenv_cons end.

  Lemma All_local_env_tip {typing Γ decl} : All_local_env typing (Γ ,, decl) -> All_local_env typing Γ × on_local_decl typing Γ decl.
  Proof.
    intros wfΓ; depelim wfΓ.
    all: split; assumption.
  Defined.

  Lemma All_local_env_ind1 typing P :
    P [] ->
    (forall Γ decl, P Γ -> on_local_decl typing Γ decl -> P (Γ ,, decl)) ->
    forall Γ, All_local_env typing Γ -> P Γ.
  Proof.
    induction Γ => //.
    move/All_local_env_tip => [] ??.
    now apply X0.
  Defined.

  Lemma All_local_env_All_fold P Γ :
    All_local_env P Γ <~>
    All_fold (fun Γ decl => P Γ (j_decl_s decl (Some decl.(decl_sort)))) Γ.
  Proof using Type.
    split.
    - induction 1 using All_local_env_ind1; constructor; auto.
    - induction 1; [constructor|].
      destruct d as [na [b|] ty]; cbn in p; constructor; auto.
  Qed.

  Lemma All_local_env_map (P : context -> judgment -> Type) f Γ :
    All_local_env (fun Γ j => P (map (map_decl f) Γ) (judgment_map f j)) Γ ->
    All_local_env P (map (map_decl f) Γ).
  Proof using Type.
    induction 1; econstructor; eauto.
  Qed.

  Lemma All_local_env_fold P f Γ :
    All_local_env (fun Γ j => P (fold_context_k f Γ) (judgment_map (f #|Γ|) j)) Γ <~>
    All_local_env P (fold_context_k f Γ).
  Proof.
    split.
    - induction 1; simpl; try unfold snoc; rw ?fold_context_k_snoc0; try constructor; auto.
    - induction Γ; simpl; try unfold snoc; rw ?fold_context_k_snoc0; intros H.
      * constructor.
      * destruct a as [na [b|] ty]; depelim H; specialize (IHΓ H); constructor; simpl; auto.
  Qed.

  Lemma All_local_env_impl_gen (P Q : context -> judgment -> Type) l :
    All_local_env P l ->
    (forall Γ (decl : context_decl),
       P Γ (j_decl_s decl (Some decl.(decl_sort))) ->
       Q Γ (j_decl_s decl (Some decl.(decl_sort)))) ->
    All_local_env Q l.
  Proof.
    intros H X.
    induction H using All_local_env_ind1. 1: constructor.
    apply All_local_env_snoc; auto.
  Qed.

  Lemma All_local_env_impl (P Q : context -> judgment -> Type) l :
    All_local_env P l ->
    (forall Γ j, P Γ j -> Q Γ j) ->
    All_local_env Q l.
  Proof.
    induction 1; intros; simpl; econstructor; eauto.
  Qed.

  Lemma All_local_env_impl_ind {P Q : context -> judgment -> Type} {l} :
    All_local_env P l ->
    (forall Γ j, All_local_env Q Γ -> P Γ j -> Q Γ j) ->
    All_local_env Q l.
  Proof.
    induction 1; intros; simpl; econstructor; eauto.
  Qed.

  Lemma All_local_env_skipn {P Γ} n : All_local_env P Γ -> All_local_env P (skipn n Γ).
  Proof.
    intros hΓ.
    induction n in Γ, hΓ |- * => //.
    destruct Γ; cbn; eauto.
    apply All_local_env_tip in hΓ as [].
    eauto.
  Defined.
  #[global]
  Hint Resolve All_local_env_skipn : wf.

  Lemma All_local_env_app_skipn {P Γ Δ} n : All_local_env P (Γ ,,, Δ) ->
    All_local_env P (Γ ,,, skipn n Δ).
  Proof.
    intros hΓ.
    induction n in Δ, hΓ |- * => //.
    destruct Δ; cbn; eauto.
    apply All_local_env_tip in hΓ as [].
    eauto.
  Qed.

  Lemma All_local_env_nth_error {P Γ n decl} : All_local_env P Γ -> nth_error Γ n = Some decl -> on_local_decl P (skipn (S n) Γ) decl.
  Proof.
    induction Γ in n |- *; destruct n => //= /All_local_env_tip [] wfΓ ondecl Hnth //=.
    - injection Hnth as [= ->]. assumption.
    - now eapply IHΓ.
  Defined.

  Lemma All_local_env_cst {P Γ} :
    All_local_env (fun _ => P) Γ <~> All (fun d => P (j_decl_s d (Some d.(decl_sort)))) Γ.
  Proof.
    split.
    - induction 1 using All_local_env_ind1; constructor => //.
    - induction 1. 1: constructor.
      apply All_local_env_snoc => //.
  Defined.

  Section All_local_env_rel.

    Definition All_local_rel P Γ Γ'
      := (All_local_env (fun Δ j => P (Γ ,,, Δ) j) Γ').

    Definition All_local_rel_nil {P Γ} : All_local_rel P Γ []
      := localenv_nil.

    Definition All_local_rel_snoc {P Γ Γ' decl} :
      All_local_rel P Γ Γ' -> on_local_decl P (Γ ,,, Γ') decl ->
      All_local_rel P Γ (Γ' ,, decl)
      := All_local_env_snoc.

    Definition All_local_rel_abs {P Γ Γ' A na s} :
      All_local_rel P Γ Γ' -> P (Γ ,,, Γ') (j_vass_s na A s)
      -> All_local_rel P Γ (Γ',, vass na s A)
      := localenv_cons.

    Definition All_local_rel_def {P Γ Γ' t A na s} :
      All_local_rel P Γ Γ' ->
      P (Γ ,,, Γ') (Judge (Some t) A (Some s) (Some na.(binder_relevance))) ->
      All_local_rel P Γ (Γ',, vdef na s t A)
      := localenv_cons.

    Definition All_local_rel_tip {P Γ Γ' decl} :
      All_local_rel P Γ (Γ' ,, decl) -> All_local_rel P Γ Γ' × on_local_decl P (Γ ,,, Γ') decl
      := All_local_env_tip.

    Definition All_local_rel_ind1 typing Γ P :
      P [] ->
      (forall Δ decl, P Δ -> on_local_decl typing (Γ ,,, Δ) decl -> P (Δ ,, decl)) ->
      forall Δ, All_local_rel typing Γ Δ -> P Δ
      := All_local_env_ind1 _ P.

    Lemma All_local_rel_local :
      forall P Γ,
        All_local_env P Γ ->
        All_local_rel P [] Γ.
    Proof.
      intros P Γ h. eapply All_local_env_impl.
      - exact h.
      - intros.
        rw app_context_nil_l. assumption.
    Defined.

    Lemma All_local_local_rel P Γ :
      All_local_rel P [] Γ -> All_local_env P Γ.
    Proof.
      intro X. eapply All_local_env_impl. exact X.
      intros Γ0 j XX; cbn in XX; rw app_context_nil_l in XX; assumption.
    Defined.

    Lemma All_local_app_rel {P Γ Γ'} :
      All_local_env P (Γ ,,, Γ') -> All_local_env P Γ × All_local_rel P Γ Γ'.
    Proof.
      induction Γ'.
      - intros hΓ.
        split.
        1: exact hΓ.
        constructor.
      - move => /= /All_local_env_tip [] hΓ ona.
        edestruct IHΓ' ; auto.
        split ; auto.
        apply All_local_rel_snoc; auto.
    Defined.

    Definition All_local_env_app_inv {P Γ Γ'} := @All_local_app_rel P Γ Γ'.

    Lemma All_local_rel_app_inv {P Γ Γ' Γ''} :
      All_local_rel P Γ (Γ' ,,, Γ'') -> All_local_rel P Γ Γ' × All_local_rel P (Γ ,,, Γ') Γ''.
    Proof.
      intro H.
      eapply All_local_env_app_inv in H as [H H'].
      split; tas.
      apply All_local_env_impl with (1 := H').
      intros; now rw -app_context_assoc.
    Defined.

    Lemma All_local_env_app {P Γ Γ'} :
      All_local_env P Γ -> All_local_rel P Γ Γ' -> All_local_env P (Γ ,,, Γ').
    Proof.
      induction 2 using All_local_rel_ind1 => //=.
      apply All_local_env_snoc; tas.
    Defined.

    Lemma All_local_rel_app {P Γ Γ' Γ''} :
      All_local_rel P Γ Γ' -> All_local_rel P (Γ ,,, Γ') Γ'' -> All_local_rel P Γ (Γ' ,,, Γ'').
    Proof.
      induction 2 using All_local_rel_ind1 => //=.
      apply All_local_rel_snoc; tas. now rw app_context_assoc.
    Defined.

    Lemma All_local_env_prod_inv :
      forall P Q Γ,
        All_local_env (fun Δ j => P Δ j × Q Δ j) Γ ->
        All_local_env P Γ × All_local_env Q Γ.
    Proof using Type.
      intros P Q Γ h.
      split; apply All_local_env_impl with (1 := h).
      all: now intros ??[].
    Qed.

    Lemma All_local_env_lift_prod_inv :
      forall P Q Δ,
        All_local_env (lift_typing1 (Prop_local_conj P Q)) Δ ->
        All_local_env (lift_typing1 P) Δ × All_local_env (lift_typing1 Q) Δ.
    Proof using Type.
      intros P Q Δ h.
      split; apply All_local_env_impl with (1 := h); intros ?? H; apply lift_typing_impl with (1 := H).
      all: move => ??[] //.
    Qed.

  End All_local_env_rel.

  Section TypeLocalOver.
    Context (checking : context -> term -> term -> Type).
    Context (sorting : context -> term -> sort -> Type).
    Context (cproperty : forall (Γ : context),
                All_local_env (lift_sorting1 checking sorting) Γ ->
                forall (t T : term), checking Γ t T -> Type).
    Context (sproperty : forall (Γ : context),
                All_local_env (lift_sorting1 checking sorting) Γ ->
                forall (t : term) (u : sort), sorting Γ t u -> Type).

    Inductive All_local_env_over_sorting :
        forall (Γ : context), All_local_env (lift_sorting1 checking sorting) Γ -> Type :=
    | localenv_over_nil :
        All_local_env_over_sorting [] localenv_nil

    | localenv_over_cons_abs Γ na s t
        (all : All_local_env (lift_sorting1 checking sorting) Γ) :
        All_local_env_over_sorting Γ all ->
        forall (tu : lift_sorting1 checking sorting Γ (j_vass_s na t s))
          (Hs: sproperty Γ all _ _ tu.2.π2.1),
          All_local_env_over_sorting (Γ ,, vass na s t)
                              (localenv_cons_abs all tu)

    | localenv_over_cons_def Γ na s b t
        (all : All_local_env (lift_sorting1 checking sorting) Γ) :
        All_local_env_over_sorting Γ all ->
        forall (tu : lift_sorting1 checking sorting Γ
                       (Judge (Some b) t (Some s) (Some na.(binder_relevance))))
          (Hc: cproperty Γ all _ _ tu.1)
          (Hs: sproperty Γ all _ _ tu.2.π2.1),
          All_local_env_over_sorting (Γ ,, vdef na s b t)
                              (localenv_cons_def all tu).

  End TypeLocalOver.
  (* Scheme All for All_local_env_over_sorting. *)
  Derive Signature for All_local_env_over_sorting.

  Definition All_local_env_over typing property :=
    (All_local_env_over_sorting typing (typing_sort1 typing) property (fun Γ H t u tu => property _ H _ _ tu)).

  Lemma All_local_env_over_sorting_2 c s Pc Ps Γ (H : All_local_env (lift_sorting1 c s) Γ) :
    All_local_env_over_sorting _ _ (fun Γ _ t T _ => Pc Γ t T) (fun Γ _ t s _ => Ps Γ t s) _ H ->
    All_local_env (lift_sorting1 (Prop_local_conj c Pc) (Prop_local_conj s Ps)) Γ.
  Proof.
    induction 1; constructor; eauto.
    - destruct tu as (Htm & u & Hty & e).
      repeat (eexists; tea).
    - destruct tu as (Htm & u & Hty & e).
      repeat (eexists; tea).
  Defined.

  Definition on_wf_local_decl {typing Γ}
    (P : forall Γ (wfΓ : All_local_env (lift_typing1 typing) Γ) t T, typing Γ t T -> Type)
    (wfΓ : All_local_env (lift_typing1 typing) Γ) {d : context_decl}
    (H : on_local_decl (lift_typing1 typing) Γ d) :=
  match d return (on_local_decl (lift_typing1 typing) Γ d) -> Type with
  | {| decl_name := na; decl_body := Some b; decl_type := ty |}
  => fun H => P Γ wfΓ b ty H.1 × P Γ wfΓ ty _ H.2.π2.1
  | {| decl_name := na; decl_body := None; decl_type := ty |}
  => fun H => P Γ wfΓ ty _ H.2.π2.1
  end H.


  Lemma nth_error_All_local_env_over {typing} {P Γ n decl} (eq : nth_error Γ n = Some decl) {wfΓ : All_local_env (lift_typing1 typing) Γ} :
    All_local_env_over typing P Γ wfΓ ->
    let Γ' := skipn (S n) Γ in
    let wfΓ' := All_local_env_skipn _ wfΓ in
    let p := All_local_env_nth_error wfΓ eq in
    (All_local_env_over typing P Γ' wfΓ' * on_wf_local_decl P wfΓ' p)%type.
  Proof.
    induction 1 in n, decl, eq |- *.
    - exfalso. destruct n => //.
    - destruct n; simpl.
    + simpl in *. split; tas. clear -Hs.
      destruct f_equal; cbn.
      assumption.
    + apply IHX.
    - destruct n; simpl.
    + simpl in *. split; tas. clear -Hc Hs.
      destruct f_equal; cbn.
      split; assumption.
    + apply IHX.
  Defined.

  Lemma All_local_env_over_2 typing P Γ (H : All_local_env (lift_typing1 typing) Γ) :
    All_local_env_over _ (fun Γ _ t T _ => P Γ t T) _ H ->
    All_local_env (lift_typing_conj typing P) Γ.
  Proof.
    apply All_local_env_over_sorting_2 with (Ps := fun Γ t u => P Γ t (tSort u)).
  Defined.

  Section TypeCtxInst.
    Context (typing : forall (Γ : context), term -> term -> Type).

    (* Γ |- s : Δ, where Δ is a telescope (reverse context) *)
    Inductive ctx_inst (Γ : context) : list term -> context -> Type :=
    | ctx_inst_nil : ctx_inst Γ [] []
    | ctx_inst_ass na s t i inst Δ :
        typing Γ i t ->
        ctx_inst Γ inst (subst_telescope [i] 0 Δ) ->
        ctx_inst Γ (i :: inst) (vass na s t :: Δ)
    | ctx_inst_def na s b t inst Δ :
        ctx_inst Γ inst (subst_telescope [b] 0 Δ) ->
        ctx_inst Γ inst (vdef na s b t :: Δ).
    Derive Signature NoConfusion for ctx_inst.
  End TypeCtxInst.
  Scheme All for ctx_inst.

  Lemma ctx_inst_impl_gen Γ inst Δ args P :
    { P' & ctx_inst P' Γ inst Δ } ->
    (forall t T,
        All (fun P' => P' Γ t T) args ->
        P Γ t T) ->
    All (fun P' => ctx_inst P' Γ inst Δ) args ->
    ctx_inst P Γ inst Δ.
  Proof.
    intros [? Hexists] HPQ H.
    induction Hexists; constructor; tea.
    all: first [ apply IHHexists; clear IHHexists
               | apply HPQ ].
    all: eapply All_impl; tea; cbn; intros *; inversion 1; subst; eauto.
  Qed.

  Lemma ctx_inst_impl P Q Γ inst Δ :
    ctx_inst P Γ inst Δ ->
    (forall t T, P Γ t T -> Q Γ t T) ->
    ctx_inst Q Γ inst Δ.
  Proof.
    intros H HPQ. induction H; econstructor; auto.
  Qed.

  Definition option_default_size {A f} (fsize : forall (a : A), f a -> size) o (w : option_default f o (unit : Type)) : size :=
    match o as tm return option_default _ tm (unit : Type) -> size with
    | Some tm => fun w => fsize _ w
    | None => fun w => 0
    end w.

  Section lift_sorting_size_gen.
    Context {checking : term -> term -> Type}.
    Context {sorting : term -> sort -> Type}.
    Context (csize : forall (t T : term), checking t T -> size).
    Context (ssize : forall (t : term) (u : sort), sorting t u -> size).

    Definition lift_sorting_size_gen base j (w : lift_sorting checking sorting j) : size :=
      base + option_default_size (fun tm => csize tm _) (j_term j) w.1 + ssize _ _ w.2.π2.1.


    Lemma lift_sorting_size_gen_impl {Qc Qs j} :
      forall tu: lift_sorting checking sorting j,
      (forall t T, forall Hty: checking t T, csize _ _ Hty <= lift_sorting_size_gen 0 _ tu -> Qc t T) ->
      (forall t u, forall Hty: sorting t u, ssize _ _ Hty <= lift_sorting_size_gen 0 _ tu -> Qs t u) ->
      lift_sorting Qc Qs j.
    Proof.
      intros (Htm & s & Hty & es) HPQc HPQs.
      unfold lift_sorting_size_gen in *; cbn in *.
      repeat (eexists; tea).
      - destruct (j_term j) => //=.
        eapply HPQc with (Hty := Htm); cbn.
        lia.
      - eapply HPQs with (Hty := Hty); cbn.
        lia.
    Qed.

  End lift_sorting_size_gen.

  Definition on_def_type_size_gen {c s} (ssize : forall Γ t u, s Γ t u -> size) base
                                      Γ d (w : on_def_type (lift_sorting1 c s) Γ d) : size :=
    base + ssize _ _ _ w.2.π2.1.
  Definition on_def_body_size_gen {c s} (csize : forall Γ t u, c Γ t u -> size) (ssize : forall Γ t u, s Γ t u -> size) base
                                      types Γ d (w : on_def_body (lift_sorting1 c s) types Γ d) : size :=
    base + csize _ _ _ w.1 + ssize _ _ _ w.2.π2.1.

  Abbreviation lift_sorting_size csize ssize := (lift_sorting_size_gen csize ssize 1).
  Abbreviation typing_sort_size typing_size := (fun t s (tu: typing_sort _ t s) => typing_size t (tSort s) tu).
  Abbreviation lift_typing_size typing_size := (lift_sorting_size_gen typing_size%function (typing_sort_size typing_size%function) 0).
  Abbreviation typing_sort_size1 typing_size := (fun Γ t s (tu: typing_sort1 _ Γ t s) => typing_size Γ t (tSort s) tu).
  Abbreviation on_def_type_sorting_size ssize := (on_def_type_size_gen ssize 1).
  Abbreviation on_def_type_size typing_size := (on_def_type_size_gen (typing_sort_size1 typing_size) 0).
  Abbreviation on_def_body_sorting_size csize ssize := (on_def_body_size_gen csize ssize 1).
  Abbreviation on_def_body_size typing_size := (on_def_body_size_gen typing_size%function (typing_sort_size1 typing_size%function) 0).
  (* Will probably not pass the guard checker if in a list, must be unrolled like in on_def_* *)

  Lemma lift_sorting_size_impl {checking sorting Qc Qs j} csize ssize :
    forall tu: lift_sorting checking sorting j,
    (forall t T, forall Hty: checking t T, csize _ _ Hty < lift_sorting_size csize ssize _ tu -> Qc t T) ->
    (forall t u, forall Hty: sorting t u,  ssize _ _ Hty < lift_sorting_size csize ssize _ tu -> Qs t u) ->
    lift_sorting Qc Qs j.
  Proof.
    intros tu Xc Xs.
    eapply lift_sorting_size_gen_impl with (tu := tu).
    all: intros.
    1: eapply Xc. 2: eapply Xs.
    all: apply le_n_S, H.
  Qed.

  Lemma lift_typing_size_impl {P Q j} Psize :
    forall tu: lift_typing0 P j,
    (forall t T, forall Hty: P t T, Psize _ _ Hty <= lift_typing_size Psize _ tu -> Q t T) ->
    lift_typing0 Q j.
  Proof.
    intros.
    eapply lift_sorting_size_gen_impl with (csize := Psize).
    all: intros t T; apply X.
  Qed.

  Section All_local_env_size.
    Context {checking : forall (Γ : context), term -> term -> Type}.
    Context {sorting : forall (Γ : context), term -> sort -> Type}.
    Context (csize : forall Γ t T, checking Γ t T -> size).
    Context (ssize : forall Γ t u, sorting Γ t u -> size).

    Fixpoint All_local_env_size_gen base Γ (w : All_local_env (lift_sorting1 checking sorting) Γ) : size :=
      match w with
      | localenv_nil => base
      | localenv_cons_abs Γ' na s t w' p => ssize _ _ _ p.2.π2.1 + All_local_env_size_gen base _ w'
      | localenv_cons_def Γ' na s b t w' p => csize _ _ _ p.1 + ssize _ _ _ p.2.π2.1 + All_local_env_size_gen base _ w'
      end.

    Lemma All_local_env_size_pos base Γ w : base <= All_local_env_size_gen base Γ w.
    Proof using Type.
      induction w.
      all: simpl ; lia.
    Qed.
  End All_local_env_size.

  Abbreviation All_local_rel_size_gen c s csize ssize base := (fun Γ Δ (w : All_local_rel (lift_sorting1 c s) Γ Δ) =>
    All_local_env_size_gen (fun Δ => csize (Γ ,,, Δ)) (fun Δ => ssize (Γ ,,, Δ)) base Δ w).

  Lemma All_local_env_size_app c s csize ssize base Γ Γ' (wfΓ : All_local_env (lift_sorting1 c s) Γ) (wfΓ' : All_local_rel (lift_sorting1 c s) Γ Γ') :
    All_local_env_size_gen csize ssize base _ (All_local_env_app wfΓ wfΓ') + base = All_local_env_size_gen csize ssize base _ wfΓ + All_local_rel_size_gen c s csize ssize base _ _ wfΓ'.
  Proof.
    induction Γ'.
    - dependent inversion wfΓ'.
      reflexivity.
    - revert IHΓ'.
      dependent inversion wfΓ' ; subst ; intros.
      + cbn.
        etransitivity.
        2: rw Nat.add_comm -Nat.add_assoc [X in _ + X]Nat.add_comm -IHΓ' Nat.add_assoc ; reflexivity.
        reflexivity.
      + cbn.
        etransitivity.
        2: rw Nat.add_comm -Nat.add_assoc [X in _ + X]Nat.add_comm -IHΓ' Nat.add_assoc ; reflexivity.
        reflexivity.
  Qed.

  Implicit Types (Σ : global_env_ext) (Γ : context) (t : term).

  Section Regular.
    Context {typing : context -> term -> term -> Type}.
    Context (typing_size : forall Γ t T, typing Γ t T -> size).

    Definition All_local_env_size := All_local_env_size_gen typing_size (typing_sort1 typing_size) 0.
    Definition All_local_rel_size Γ Γ' (wfΓ : All_local_rel (lift_typing1 typing) Γ Γ') := All_local_rel_size_gen typing (typing_sort1 typing) typing_size (typing_sort_size1 typing_size) 0 Γ Γ' wfΓ.
  End Regular.

  Section Bidirectional.
    Context {checking : context -> term -> term -> Type} {sorting : context -> term -> sort -> Type}.
    Context (checking_size : forall Γ t T, checking Γ t T -> size).
    Context (sorting_size : forall Γ t s, sorting Γ t s -> size).

    Definition All_local_env_sorting_size := All_local_env_size_gen checking_size sorting_size 1.
    Definition All_local_rel_sorting_size := All_local_rel_size_gen _ _ checking_size sorting_size 1.
  End Bidirectional.

End EnvTyping.

Module Type EnvTypingSig (T : Term) (E : EnvironmentSig T) (TU : TermUtils T E).
  Include EnvTyping T E TU.
End EnvTypingSig.

Module Conversion (T : Term) (E : EnvironmentSig T) (TU : TermUtils T E) (ET : EnvTypingSig T E TU).
  Import T E TU ET.

  Section Conversion.
  Context (conv_gen : global_env_ext -> context -> term -> term -> term -> Type).
  (* A declaration RECORDS the sort of its type, and that sort is DUPLICATED
     data like every other annotation: two related declarations need only
     carry sorts this relation identifies, not identical ones.  Sharing them
     would not be closed under the universe instance congruence, which relates
     [t@[u]] and [t@[u']] at equal universes and not at identical ones. *)
  Context (cmp_sort_gen : global_env_ext -> Sort.t -> Sort.t -> Prop).

  Inductive All_decls_alpha  {Ps : Sort.t -> Sort.t -> Prop}
      {P : term -> term -> term -> Type} :
    context_decl -> context_decl -> Type :=
  (* The two types are compared AT the LEFT declaration's sort, and the two
     sorts are compared by [Ps]: an annotated binder node built from the left
     declaration is then built at the sort the comparison is indexed by, and
     one built from the right declaration is brought to it by the sort
     comparison. *)
  | all_decls_alpha_vass {na na' : binder_annot name} {t t' : term} {s s'}
    (eqna : eq_binder_annot na na')
    (eqs : Ps s s')
    (eqt : P  t t' (tSort s)) :
    All_decls_alpha (vass na s t) (vass na' s' t')

  | all_decls_alpha_vdef {na na' : binder_annot name} {b t b' t' : term} {s s'}
    (eqna : eq_binder_annot na na')
    (eqs : Ps s s')
    (eqb : P  b b' t) (* Compare definition bodies at the left declared type. *)
    (eqt : P  t t' (tSort s)) :
    All_decls_alpha (vdef na s b t) (vdef na' s' b' t').
  (* Scheme All for All_decls_alpha. *)
  Derive Signature NoConfusion for All_decls_alpha.

  Arguments All_decls_alpha  Ps P : clear implicits.

  Definition conv_decls  (Σ : global_env_ext) (Γ Γ' : context) : forall (x y : context_decl), Type :=
    All_decls_alpha  (cmp_sort_gen Σ) (conv_gen Σ Γ).

  Definition conv_context  (Σ : global_env_ext) :=
    All2_fold (conv_decls  Σ).


  End Conversion.

  Arguments All_decls_alpha  Ps P : clear implicits.






  Lemma All_decls_alpha_impl  {Ps} {P Q : term -> term -> term -> Type} {t t'} :
    (forall  t t' A, P  t t' A -> Q  t t' A) ->
    All_decls_alpha  Ps P t t' -> All_decls_alpha  Ps Q t t'.
  Proof. induction 2; econstructor; eauto. Qed.
End Conversion.

Module Type ConversionSig (T : Term) (E : EnvironmentSig T) (TU : TermUtils T E) (ET : EnvTypingSig T E TU).
  Include Conversion T E TU ET.
End ConversionSig.


Module GlobalMaps (T: Term) (E: EnvironmentSig T) (TU : TermUtils T E) (ET: EnvTypingSig T E TU) (C: ConversionSig T E TU ET) (L: LookupSig T E).
  (** *** Typing of inductive declarations *)
  Import T E TU ET C L.

  (** The weak-head reduction positivity checking may use on the type of a
      constructor argument, as Lean's and Rocq's kernels do: an argument type
      whose head is a constant, a redex or a match is reduced before it is
      read.  It is a class so that each syntax supplies its own relation, and
      the many statements about well-formed environments do not have to name
      it. *)
  Class PositivityReduction :=
    positivity_red : global_env_ext -> context -> term -> term -> Type.

  (** One positivity certificate for the completed mutual declaration. *)
  Class PositivityCriterion := {
    positive_inductive : global_env_ext -> kername -> mutual_inductive_body -> Type
  }.

  Definition check_inductive_body
      (check : nat -> constructor_body -> bool) i (body : one_inductive_body) :=
    forallb (check i) body.(ind_ctors).

  Definition check_mutual_inductive_body
      (check : nat -> constructor_body -> bool) (mdecl : mutual_inductive_body) :=
    alli (check_inductive_body check) 0 mdecl.(ind_bodies).

  Definition positive_inductive_body
      (positive : nat -> constructor_body -> Type) i (body : one_inductive_body) :=
    All (positive i) body.(ind_ctors).

  Definition positive_mutual_inductive_body
      (positive : nat -> constructor_body -> Type) (mdecl : mutual_inductive_body) :=
    Alli (positive_inductive_body positive) 0 mdecl.(ind_bodies).

  Definition positivity_criterion_of_bool
      (check : global_env_ext -> kername -> mutual_inductive_body -> bool) :
      PositivityCriterion :=
    {| positive_inductive Σ kn mdecl := Box (check Σ kn mdecl = true) |}.

  Lemma check_inductive_body_spec check i body :
    reflectT (positive_inductive_body (fun i cd => check i cd = true) i body)
      (check_inductive_body check i body).
  Proof.
    unfold positive_inductive_body, check_inductive_body.
    destruct (forallb (check i) body.(ind_ctors)) eqn:checked.
    - constructor. exact (forallb_All _ _ checked).
    - constructor. intro positive.
      pose proof (All_forallb _ _ positive) as accepted.
      rewrite checked in accepted. discriminate.
  Qed.

  Lemma check_mutual_inductive_body_spec check mdecl :
    reflectT
      (positive_mutual_inductive_body (fun i cd => check i cd = true) mdecl)
      (check_mutual_inductive_body check mdecl).
  Proof. apply allbiP, check_inductive_body_spec. Qed.

  Lemma positive_mutual_inductive_body_constructor positive mdecl i body j cd :
    positive_mutual_inductive_body positive mdecl ->
    nth_error mdecl.(ind_bodies) i = Some body ->
    nth_error body.(ind_ctors) j = Some cd ->
    positive i cd.
  Proof.
    intros accepted selected constructor_at.
    pose proof (Alli_nth_error _ _ _ _ _ _ accepted selected) as body_positive.
    exact (All_nth_error _ _ _ _ _ body_positive constructor_at).
  Qed.

  (** The declaration lookup relation needed by positivity, including typed
      comparison. It does not assume well-formedness of the target. *)
  (* Keep this proof-only relation in Prop: an informative, template-polymorphic
     product instantiated in Prop cannot be extracted to OCaml. *)
  Definition positivity_lookup_agree (Σ Σ' : global_env) : Prop :=
    [/\ Σ.(universes) ⊂_cs Σ'.(universes),
       (forall c d, lookup_env Σ c = Some d -> lookup_env Σ' c = Some d),
       (forall x, In x Σ.(declarations) -> In x Σ'.(declarations)) &
       Retroknowledge.extends Σ.(retroknowledge) Σ'.(retroknowledge)].

  Section GlobalMaps.

    Context {cf: checker_flags}.
    Context {pc : PositivityCriterion}.
    Context {positivity_reduction : PositivityReduction}.
    Context (Pcmp: global_env_ext -> context -> term -> term -> term -> Type).
    Context (P : global_env_ext -> context -> judgment -> Type).
    Definition on_context Σ ctx :=
      All_local_env (P Σ) ctx.

    (** For well-formedness of inductive declarations we need a way to check that a assumptions
      of a given context is typable in a sort [u]. We also force well-typing of the let-ins
      in any universe to imply wf_local. *)
    (* Each declaration of the walked context RECORDS a sort, and these two
       walks are what makes such a context well formed, so they type a
       declaration AT the sort it records: an assumption's recorded sort is the
       one the walk is indexed by, and a let's is its own.  Without that the
       recorded sorts of a declared context would be constrained by nothing,
       exactly as [All_local_env] would leave them. *)
    Fixpoint type_local_ctx Σ (Γ Δ : context) (u : sort) : Type :=
      match Δ with
      | [] => Box (wf_sort Σ u)
      | {| decl_name := na; decl_body := None; decl_type := t; decl_sort := s |} :: Δ =>
          type_local_ctx Σ Γ Δ u ×
          P Σ (Γ ,,, Δ) (TypUnivRel t s na.(binder_relevance)) × Box (s = u)
      | {| decl_body := Some _; |} as d :: Δ =>
          type_local_ctx Σ Γ Δ u × P Σ (Γ ,,, Δ) (j_decl_s d (Some d.(decl_sort)))
      end.

    Fixpoint sorts_local_ctx Σ (Γ Δ : context) (us : list sort) : Type :=
      match Δ, us with
      | [], [] => unit
      | {| decl_name := na; decl_body := None; decl_type := t; decl_sort := s |} :: Δ, u :: us =>
        sorts_local_ctx Σ Γ Δ us ×
        P Σ (Γ ,,, Δ) (TypUnivRel t s na.(binder_relevance)) × Box (s = u)
      | {| decl_body := Some _ |} as d :: Δ, us =>
        sorts_local_ctx Σ Γ Δ us × P Σ (Γ ,,, Δ) (j_decl_s d (Some d.(decl_sort)))
      | _, _ => Empty_set
      end.

    Implicit Types (mdecl : mutual_inductive_body) (idecl : one_inductive_body) (cdecl : constructor_body).

    Definition on_type Σ Γ T := P Σ Γ (Typ T).
    Definition on_type_rel Σ Γ T r := P Σ Γ (TypRel T r).

    Open Scope type_scope.

    Definition univs_ext_constraints univs φ :=
      UnivConstraintSet.union (constraints_of_udecl φ) univs.

    Definition satisfiable_udecl (univs : ContextSet.t) φ
      := consistent (univs_ext_constraints (ContextSet.constraints univs) φ).

    (* Check that: *)
    (*   - declared levels are fresh *)
    (*   - all levels used in constraints are declared *)
    Definition on_udecl (univs : ContextSet.t) (udecl : universes_decl)
      := let levels := levels_of_udecl udecl in
        let global_levels := global_levels univs in
        let all_levels := LevelSet.union levels global_levels in
        LevelSet.For_all (fun l => ~ LevelSet.In l global_levels) levels
        /\ UnivConstraintSet.For_all (declared_univ_cstr_levels all_levels) (constraints_of_udecl udecl)
        /\ satisfiable_udecl univs udecl.

    (** Positivity checking of the inductive, ensuring that the inductive itself
      can only appear at the right of an arrow in each argument's types. *)
    (*
    Definition positive_cstr_arg ninds npars narg (arg : term) : bool :=
      (* We decompose the constructor's arguments' type and verify the inductive references
        only appear in the conclusion, if any. *)
      let (ctx, concl) := decompose_prod_assum [] arg in
      (* Again, we smash the context, as Rocq does *)
      let ctx := smash_context [] ctx in
      alli (fun i d => noccur_between (npars + narg + i) ninds d.(decl_type)) 0 (List.rev ctx) &&
      let (hd, args) := decompose_app concl in
      match hd with
      | tRel i =>
        if noccur_between (npars + narg + #|ctx|) ninds (tRel i) then
          (* Call to an unrelated variable *)
          true
        else (* Recursive call to the inductive *)
          (* Rocq disallows the inductive to be applied to another inductive in the block *)
          forallb (noccur_between (npars + narg + #|ctx|) ninds) args
      | tInd ind u =>
        if forallb (noccur_between (npars + narg + #|ctx|) ninds) args then
          (* Unrelated inductive *)
          true
        else (* Nested inductive *)
          true
      end.

    Definition positive_cstr_args ninds npars (args : context) : bool :=
      alli (fun i decl => positive_cstr_arg nind npars i decl.(decl_type))
      (* We smash the context, just as Rocq's kernel computes positivity on
        weak-head normalized types *)
      (List.rev (smash_context [] args))
    *)

    (** A positive constructor argument has a zeta-normalized inductive conclusion. *)

    Definition ind_realargs (o : one_inductive_body) :=
      match destArity [] o.(ind_type) with
      | Some (ctx, _) => #|smash_context [] ctx|
      | _ => 0
      end.

    (** The universe instance a declaration stores its own terms at.  A use of
        the block instantiates it with [subst_instance]. *)
    Definition abstract_ind_instance mdecl :=
      Instance.of_level_instance (abstract_instance mdecl.(ind_universes)).

    (** An occurrence of the block being declared, as a fully applied [tInd]
        node.  It names the block, so positivity matches on the name and the
        body index where it used to match on a de Bruijn index into a context of
        arities.  The universe instance is the block's own: a recursive
        occurrence is the SAME inductive, not another instance of it. *)
    Definition mdecl_at_i kn mdecl idecl (ind : inductive) : Prop :=
      ind.(inductive_mind) = kn /\
      nth_error mdecl.(ind_bodies) ind.(inductive_ind) = Some idecl.

    (** A term of the constructor's telescope in which the block does not occur
        at all: closed in [Γ], and free of any [tInd] or [tConstruct] of [kn].
        The two halves used to be one, since a reference to the block was a
        variable above [#|Γ|]. *)
    Definition no_block_occ kn (Γ : context) t := closedn #|Γ| t && no_ind_occ kn t.

    (** The two relations below used to be written with a notation each.  The
        notations are gone because the block's name is an argument now, and a
        notation that takes it reads either a comma or a bar next to a term,
        which the parser already uses for pairs and for other notations. *)
    Abbreviation subst0 t := (subst t 0).
    Set Warnings "-postfix-notation-not-level-1".
    Notation "M { j := N }" := (subst [N] j M) (at level 10, right associativity).

    (** [Σ] is the environment the block is declared in, and the one an
        argument's type is reduced in: reduction only unfolds constants, and
        none of them can mention the block. *)
    Inductive positive_cstr_arg Σ kn mdecl Γ : term -> Type :=
    | pos_arg_closed ty :
      no_block_occ kn Γ ty ->
      positive_cstr_arg Σ kn mdecl Γ ty

    | pos_arg_concl l ind idecl :
      (** Mutual inductive references in the conclusion are ok *)
      #|l| = ind_realargs idecl -> All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) l ->
      mdecl_at_i kn mdecl idecl ind ->
      positive_cstr_arg Σ kn mdecl Γ (tInd ind (abstract_ind_instance mdecl) l)

    | pos_arg_let na s b ty ty' T :
      positive_cstr_arg Σ kn mdecl Γ (ty' {0 := b}) ->
      positive_cstr_arg Σ kn mdecl Γ (tLetIn na s b ty ty' T)

    | pos_arg_ass na sA sB ty ty' :
      no_block_occ kn Γ ty ->
      positive_cstr_arg Σ kn mdecl (vass na sA ty :: Γ) ty' ->
      positive_cstr_arg Σ kn mdecl Γ (tProd na sA sB ty ty')

    (** An argument's type is read after weak-head reduction, as in Lean
        ([check_positivity] calls [whnf] first) and Rocq ([whd_all] in
        [check_strict_positivity]).  So [constType (I a) (I a)], with
        [constType X Y := X], is a recursive occurrence, and
        [constType (I a) a] does not mention the block. *)
    | pos_arg_red ty ty' :
      positivity_red Σ Γ ty ty' ->
      positive_cstr_arg Σ kn mdecl Γ ty' ->
      positive_cstr_arg Σ kn mdecl Γ ty

    (** An explicit universe lift is read through: [tUp s s' A] is the code
        [A] seen in a larger sort, and has the occurrences of [A]. *)
    | pos_arg_up s s' ty :
      positive_cstr_arg Σ kn mdecl Γ ty ->
      positive_cstr_arg Σ kn mdecl Γ (tUp s s' ty).

    (** A constructor type [t] is positive w.r.t. an inductive block [kn],
      [mdecl] and inductive [i] when it's zeta normal-form is of the shape
      Π Δ. concl and:
        - All of the arguments in Δ are positive.
        - The conclusion is the [i]-th inductive of [kn], fully applied to
          [indices] which do not mention any of the inductive types in the
          block. I.e. [indices] are closed terms in [params ,,, args]. *)

    (** The constructor's own telescope is not reduced: as in Lean, it must
        be manifest products ending in the inductive. *)
    Inductive positive_cstr Σ kn mdecl i Γ : term -> Type :=
    | pos_concl l :
      All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) l ->
      positive_cstr Σ kn mdecl i Γ (tInd (mkInd kn i) (abstract_ind_instance mdecl) l)

    | pos_let na s b ty ty' T :
      positive_cstr Σ kn mdecl i Γ (ty' {0 := b}) ->
      positive_cstr Σ kn mdecl i Γ (tLetIn na s b ty ty' T)

    | pos_ass na sA sB ty ty' :
      positive_cstr_arg Σ kn mdecl Γ ty ->
      positive_cstr Σ kn mdecl i (vass na sA ty :: Γ) ty' ->
      positive_cstr Σ kn mdecl i Γ (tProd na sA sB ty ty').

    Definition lift_level n l :=
      match l with
      | Level.lzero | Level.level _ => l
      | Level.lvar k => Level.lvar (n + k)
      end.

    Definition on_fst {A B} (f : A -> A) (x : A * B) : A * B := (f x.1, x.2).

    Definition lift_universe n u :=
      Universe.map (on_fst (lift_level n)) u.

    Definition lift_instance n l :=
      map (lift_universe n) l.

    Definition lift_constraint n (c : Universe.t * ConstraintType.t * Universe.t) :=
      let '((l, r), l') := c in
      ((lift_universe n l, r), lift_universe n l').

    Definition lift_constraints n cstrs :=
      UnivConstraintSet.fold (fun elt acc => UnivConstraintSet.add (lift_constraint n elt) acc)
        cstrs UnivConstraintSet.empty.

    Definition level_var_instance n (inst : list name) : LevelInstance.t :=
      mapi_rec (fun i _ => Level.lvar i) inst n.

    (** The variance declaration of a block is checked by the field
        [onVariance] of [on_inductive], through the syntax-specific
        [TermUtils.inductive_variance_ok]; for PCUIC this is
        [pcuic_inductive_variance_ok] (PCUICAst.v). *)

    (* Constructor conclusion shape: the inductive of the block this
       constructor belongs to, FULLY APPLIED to variables for the (non-let)
       parameters followed by the indices.

       The inductive is NAMED rather than taken as a variable of a context of
       arities: a fully applied [tInd] carries its arguments, so it cannot be
       obtained by substituting a head into an application spine, which is what
       [inds] used to do.  The arguments are plain terms for the same reason the
       node's are: the declaration supplies the telescope they run along.  The
       instance is the block's abstract one, so that [subst_instance] turns the
       stored type into the type a use of the constructor has. *)
    Definition cstr_concl kn mdecl i cdecl :=
      tInd (mkInd kn i) (abstract_ind_instance mdecl)
        (to_extended_list_k mdecl.(ind_params) #|cstr_args cdecl|
         ++ cstr_indices cdecl).

    (** [r] is [p] under any number of root lifts.  A uniform argument may
        reduce to its parameter coerced to a larger sort; the lift does not
        change the value, and the kernel, which has no lifts, reads it as the
        parameter (TO_REVIEW.md, 56).  An arity lift is read through as well
        (TO_REVIEW.md, 106): at a uniform position a typed one is trivial. *)
    Inductive up_of (p : term) : term -> Type :=
    | up_of_refl : up_of p p
    | up_of_up s s' r : up_of p r -> up_of p (tUp s s' r)
    | up_of_upA T s' r : up_of p r -> up_of p (tUpA T s' r).

    (** Reduction of a uniform argument may also peel root lifts, before or
        between reduction steps: the kernel, which has no lifts, reduces the
        argument's erasure (TO_REVIEW.md, 58). *)
    Inductive up_reduct Σ Γ : term -> term -> Type :=
    | up_reduct_red a b : positivity_red Σ Γ a b -> up_reduct Σ Γ a b
    | up_reduct_peel s s' a b : up_reduct Σ Γ a b -> up_reduct Σ Γ (tUp s s' a) b
    | up_reduct_peelA T s' a b : up_reduct Σ Γ a b -> up_reduct Σ Γ (tUpA T s' a) b
    | up_reduct_trans a b c : up_reduct Σ Γ a b -> up_reduct Σ Γ b c -> up_reduct Σ Γ a c.

    Lemma up_of_map (f : term -> term)
      (hf : forall s s' a, ∑ r, { r' | f (tUp s s' a) = tUp r r' (f a) })
      (hfA : forall T s' a, ∑ T', { r' | f (tUpA T s' a) = tUpA T' r' (f a) }) p r :
      up_of p r -> up_of (f p) (f r).
    Proof.
      induction 1 as [|s s' r up ih|T s' r up ih]; [constructor| |].
      - destruct (hf s s' r) as [q [q' ->]]. now constructor.
      - destruct (hfA T s' r) as [q [q' ->]]. now constructor.
    Qed.

    Lemma up_reduct_map Σ Γ Σ' Γ' (f : term -> term)
      (hf : forall s s' a, ∑ r, { r' | f (tUp s s' a) = tUp r r' (f a) })
      (hfA : forall T s' a, ∑ T', { r' | f (tUpA T s' a) = tUpA T' r' (f a) })
      (hr : forall a b, positivity_red Σ Γ a b -> up_reduct Σ' Γ' (f a) (f b)) a b :
      up_reduct Σ Γ a b -> up_reduct Σ' Γ' (f a) (f b).
    Proof.
      induction 1 as [a b red|s s' a b red ih|T s' a b red ih|a b c ab ihab bc ihbc].
      - now apply hr.
      - destruct (hf s s' a) as [q [q' ->]]. now apply up_reduct_peel.
      - destruct (hfA T s' a) as [q [q' ->]]. now apply up_reduct_peelA.
      - eapply up_reduct_trans; eassumption.
    Qed.

    (** Abstraction checks a candidate uniform prefix in the ORIGINAL constructor,
        before actual parameters can hide a non-uniform recursive call. The list
        [parameters] is expressed in [Γ], and lifted under each product. *)
    Inductive abstract_nested_constructor (Σ : global_env_ext)
        (owner marker : inductive) (u : Instance.t) (nrec : nat) :
        list term -> context -> term -> term -> Type :=
    | anc_closed parameters Γ t :
        no_ind_occ owner.(inductive_mind) t ->
        abstract_nested_constructor Σ owner marker u nrec parameters Γ t t
    | anc_recursive parameters Γ args :
        All2 (fun arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r)
          (firstn nrec args) parameters ->
        All (fun occurrence_term => Box (no_ind_occ owner.(inductive_mind) occurrence_term)) args ->
        abstract_nested_constructor Σ owner marker u nrec parameters Γ
          (tInd owner u args) (tInd marker u (skipn nrec args))
    | anc_inductive parameters Γ ind v args args' :
        ind.(inductive_mind) <> owner.(inductive_mind) ->
        All2 (abstract_nested_constructor Σ owner marker u nrec parameters Γ) args args' ->
        abstract_nested_constructor Σ owner marker u nrec parameters Γ
          (tInd ind v args) (tInd ind v args')
    | anc_product parameters Γ na sA sB A B A' B' :
        abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
        abstract_nested_constructor Σ owner marker u nrec
          (map (lift 1 0) parameters) (vass na sA A :: Γ) B B' ->
        abstract_nested_constructor Σ owner marker u nrec parameters Γ
          (tProd na sA sB A B) (tProd na sA sB A' B')
    (** Higher-order container parameters can hide the original recursive head
        under lambdas (e.g. [conv_ctx_inst (fun Γ t u A => convSpec0 ...)]).
        This is syntactic head abstraction, not a positivity rule for lambdas.
        The instantiated container fields are still checked separately. *)
    | anc_lambda parameters Γ na sA sB A B b A' b' :
        abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
        abstract_nested_constructor Σ owner marker u nrec
          (map (lift 1 0) parameters) (vass na sA A :: Γ) b b' ->
        abstract_nested_constructor Σ owner marker u nrec parameters Γ
          (tLambda na sA sB A B b) (tLambda na sA sB A' B b')
    | anc_reduction parameters Γ t reduct abstracted :
        positivity_red Σ Γ t reduct ->
        abstract_nested_constructor Σ owner marker u nrec parameters Γ reduct abstracted ->
        abstract_nested_constructor Σ owner marker u nrec parameters Γ t abstracted
    | anc_up parameters Γ s s' A A' :
        abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
        abstract_nested_constructor Σ owner marker u nrec parameters Γ
          (tUp s s' A) (tUp s s' A')
    (** An arity lift is read through like a sort lift: its stored arity
        and sort are kept and its body is abstracted (TO_REVIEW note 108,
        after note 106). *)
    | anc_upA parameters Γ T s' f f' :
        abstract_nested_constructor Σ owner marker u nrec parameters Γ f f' ->
        abstract_nested_constructor Σ owner marker u nrec parameters Γ
          (tUpA T s' f) (tUpA T s' f').

    (** Proof-aware abstraction uses typed conversion for uniform parameters.
        Reflexive comparisons retain typing evidence without tying positivity
        to the auxiliary predicate [P] used by generic environment inductions.
        In PCUIC these comparisons are equivalent to typing their sources.
        Every structural/computational rule excludes SProp proof inhabitants. *)
    Definition nested_comparison_nonproof Σ Γ t :=
      ∑ A s, (Pcmp Σ Γ  t t A × Pcmp Σ Γ  A A (tSort s)) × Box (s <> sSProp).

    Definition nested_comparison_uniform Σ Γ :=
      All2 (fun arg formal => ∑ A, Pcmp Σ Γ  arg formal A).

    Inductive comparison_abstract_nested_constructor (Σ : global_env_ext)
        (owner marker : inductive) (u : Instance.t) (nrec : nat) :
        list term -> context -> term -> term -> Type :=
    | canc_closed parameters Γ t :
        no_ind_occ owner.(inductive_mind) t ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ t t
    | canc_recursive parameters Γ args :
        nested_comparison_nonproof Σ Γ (tInd owner u args) ->
        nested_comparison_uniform Σ Γ (firstn nrec args) parameters ->
        All (fun occurrence_term => Box (no_ind_occ owner.(inductive_mind) occurrence_term)) args ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ
          (tInd owner u args) (tInd marker u (skipn nrec args))
    | canc_inductive parameters Γ ind v args args' :
        nested_comparison_nonproof Σ Γ (tInd ind v args) ->
        ind.(inductive_mind) <> owner.(inductive_mind) ->
        All2 (comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ) args args' ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ
          (tInd ind v args) (tInd ind v args')
    | canc_product parameters Γ na sA sB A B A' B' :
        nested_comparison_nonproof Σ Γ (tProd na sA sB A B) ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
        comparison_abstract_nested_constructor Σ owner marker u nrec
          (map (lift 1 0) parameters) (vass na sA A :: Γ) B B' ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ
          (tProd na sA sB A B) (tProd na sA sB A' B')
    | canc_lambda parameters Γ na sA sB A B b A' b' :
        nested_comparison_nonproof Σ Γ (tLambda na sA sB A B b) ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
        comparison_abstract_nested_constructor Σ owner marker u nrec
          (map (lift 1 0) parameters) (vass na sA A :: Γ) b b' ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ
          (tLambda na sA sB A B b) (tLambda na sA sB A' B b')
    | canc_reduction parameters Γ t reduct abstracted :
        nested_comparison_nonproof Σ Γ t ->
        positivity_red Σ Γ t reduct ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ reduct abstracted ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ t abstracted
    | canc_up parameters Γ s s' A A' :
        nested_comparison_nonproof Σ Γ (tUp s s' A) ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ
          (tUp s s' A) (tUp s s' A')
    (** The arity lift twin of [canc_up] (TO_REVIEW note 108). *)
    | canc_upA parameters Γ T s' f f' :
        nested_comparison_nonproof Σ Γ (tUpA T s' f) ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ f f' ->
        comparison_abstract_nested_constructor Σ owner marker u nrec parameters Γ
          (tUpA T s' f) (tUpA T s' f').

    (** Eliminate parameter lets once, retaining only parameter assumptions. *)
    Definition nested_constructor_source kn md body cd :=
      expand_lets md.(ind_params)
        (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort)
          (cstr_concl kn md 0 cd)).

    Definition nested_constructor_instance u (parameters : list term) abstracted :=
      subst (List.rev parameters) 0 (subst_instance u abstracted).

    (** Opening a container instantiates only its uniform prefix of [nrec]
        parameters.  The remaining (nonuniform) parameters stay abstract: they
        form [nested_open_context], pushed above the context of the
        occurrence, and the opened constructors refer to them as variables
        ([nested_open_arguments]).  Instantiating them with the actual
        arguments would be unsound: the marker standing for the recursive
        calls of the container ranges over every value of these parameters,
        so a field [F A] must be positive for an abstract [F], not just for
        the [F] of the occurrence (Rocq's [ienv_decompose_prod] over the
        nonuniform parameters, and [arg_is_nested] of Lamiaux et al.). *)
    Definition nested_open_context u (container : mutual_inductive_body) nrec (args : list term) : context :=
      subst_context (List.rev (firstn nrec args)) 0
        (subst_instance u (firstn (container.(ind_npars) - nrec) (smash_context [] container.(ind_params)))).
    Definition nested_open_arguments (container : mutual_inductive_body) nrec (args : list term) : list term :=
      map (lift0 (container.(ind_npars) - nrec)) (firstn nrec args) ++
      map tRel (List.rev (seq 0 (container.(ind_npars) - nrec))).

    (** Index domains and local definitions are inspected after parameter
        instantiation. They may depend on data parameters, but not on the
        recursive block: this admits indexed proof containers such as [All]
        while excluding equality at the recursive type. *)
    Definition nested_indices_nonrecursive kn u parameter_context parameters body :=
      test_context (no_ind_occ kn)
        (subst_context (List.rev parameters) 0
          (subst_instance u (expand_lets_ctx parameter_context body.(ind_indices)))).

    (** Markers are not declarations: their heads stand for recursive positions
        of containers currently being inspected. They carry no actual parameters,
        since those were removed by [anc_recursive]. *)
    Definition nesting_head := (inductive * Instance.t)%type.

    (** A binder of the local context is recursive when its type mentions a
        name that is not declared in [Σ] (the block being checked and the
        fresh markers standing for opened containers are exactly the names
        undeclared in a well-scoped context), or an earlier recursive binder.  [nested_capture_free Σ Γ t]
        then asks [t] to mention no recursive binder, the [rc_notin]
        conditions of "Nested Inductive Types: Justified and Usable Nested
        Inductive Types in Lean and Rocq" (section 3.1): a nested occurrence
        may capture earlier arguments of the constructor, which become
        indices of the mutual encoding, only when they are not recursive. *)
    Definition nested_declared Σ (name : kername) : bool :=
      match lookup_env Σ name with Some _ => true | None => false end.
    Definition nested_recursive_decl Σ (d : context_decl) : bool :=
      negb (all_ind_occ (nested_declared Σ) d.(decl_type)).
    Fixpoint nested_capture_free_flags (flags : list bool) (k : nat) (t : term) : bool :=
      match flags with
      | [] => true
      | recursive :: flags =>
        (if recursive then noccur_plain k 1 t else true) && nested_capture_free_flags flags (S k) t
      end.
    (** Recursive flags are closed under dependency: a binder is also
        recursive when its type (or body) mentions an earlier recursive
        binder.  Keeping such a binder [y : B x] as an index of the mutual
        encoding would need the recursive [x] as well.  The formal [rc_notin]
        rule of the paper (over [check_lax] flags) lacks this closure. *)
    Definition nested_rec_flag Σ (flags : list bool) (d : context_decl) : bool :=
      nested_recursive_decl Σ d || negb (nested_capture_free_flags flags 0 d.(decl_type)) ||
      match d.(decl_body) with
      | Some b => negb (all_ind_occ (nested_declared Σ) b) || negb (nested_capture_free_flags flags 0 b)
      | None => false
      end.
    (** [Γ] lists the innermost binder first: the type of its head lives in
        the tail, whose flags are therefore computed first. *)
    Fixpoint nested_rec_flags Σ (Γ : context) : list bool :=
      match Γ with
      | [] => []
      | d :: Γ => let flags := nested_rec_flags Σ Γ in nested_rec_flag Σ flags d :: flags
      end.
    Definition nested_capture_free Σ (Γ : context) (t : term) : bool :=
      nested_capture_free_flags (nested_rec_flags Σ Γ) 0 t.

    Inductive nested_positive_argument (Σ : global_env_ext) (kn : kername)
        (md : mutual_inductive_body) : list nesting_head -> context -> term -> Type :=
    | npa_closed heads Γ t :
        no_block_occ kn Γ t -> nested_positive_argument Σ kn md heads Γ t
    | npa_recursive heads Γ args ind body :
        #|args| = ind_realargs body -> All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args ->
        mdecl_at_i kn md body ind ->
        nested_positive_argument Σ kn md heads Γ
          (tInd ind (abstract_ind_instance md) args)
    | npa_product heads Γ na sA sB A B :
        no_block_occ kn Γ A ->
        nested_positive_argument Σ kn md heads (vass na sA A :: Γ) B ->
        nested_positive_argument Σ kn md heads Γ (tProd na sA sB A B)
    | npa_let heads Γ na s b A B T :
        nested_positive_argument Σ kn md heads Γ (subst [b] 0 B) ->
        nested_positive_argument Σ kn md heads Γ (tLetIn na s b A B T)
    | npa_reduction heads Γ t reduct :
        positivity_red Σ Γ t reduct ->
        nested_positive_argument Σ kn md heads Γ reduct ->
        nested_positive_argument Σ kn md heads Γ t
    | npa_head heads Γ ind u args :
        In (ind, u) heads -> All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args ->
        nested_positive_argument Σ kn md heads Γ (tInd ind u args)
    | npa_nested heads Γ ind u args container body nrec :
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
          All (fun cd => ∑ abstracted,
            abstract_nested_constructor Σ ind marker (abstract_ind_instance container) nrec
              (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
              (smash_context [] container.(ind_params))
              (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
            nested_positive_container Σ kn md ((marker, u) :: heads)
              (Γ ,,, nested_open_context u container nrec args) marker u
              (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted))
            body.(ind_ctors)) ->
        nested_positive_argument Σ kn md heads Γ (tInd ind u args)
    (** An explicit universe lift is read through. *)
    | npa_up heads Γ s s' A :
        nested_positive_argument Σ kn md heads Γ A ->
        nested_positive_argument Σ kn md heads Γ (tUp s s' A)
    (** An arity lift is read through. No typed argument is an arity lift,
        whose type is a product: the rule makes the predicate total on the
        untyped field instances of a nested container
        (TO_REVIEW note 101). *)
    | npa_upA heads Γ T s' f :
        nested_positive_argument Σ kn md heads Γ f ->
        nested_positive_argument Σ kn md heads Γ (tUpA T s' f)
    with nested_positive_container (Σ : global_env_ext) (kn : kername)
        (md : mutual_inductive_body) :
        list nesting_head -> context -> inductive -> Instance.t -> term -> Type :=
    | npc_conclusion heads Γ marker u args :
        All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args ->
        nested_positive_container Σ kn md heads Γ marker u (tInd marker u args)
    | npc_product heads Γ marker u na sA sB A B :
        nested_positive_argument Σ kn md heads Γ A ->
        nested_positive_container Σ kn md heads (vass na sA A :: Γ) marker u B ->
        nested_positive_container Σ kn md heads Γ marker u (tProd na sA sB A B)
    | npc_let heads Γ marker u na s b A B T :
        nested_positive_container Σ kn md heads Γ marker u (subst [b] 0 B) ->
        nested_positive_container Σ kn md heads Γ marker u (tLetIn na s b A B T)
    | npc_reduction heads Γ marker u t reduct :
        positivity_red Σ Γ t reduct ->
        nested_positive_container Σ kn md heads Γ marker u reduct ->
        nested_positive_container Σ kn md heads Γ marker u t.

    (** Public argument condition: temporary heads are introduced only by
        the nesting rule, never supplied by a caller. *)
    Definition nested_positive_cstr_arg Σ kn md Γ t :=
      nested_positive_argument Σ kn md [] Γ t.

    (** The public constructor condition starts with no temporary heads. *)
    Inductive nested_positive_constructor Σ kn md i Γ : term -> Type :=
    | npc_outer_conclusion args :
        All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args ->
        nested_positive_constructor Σ kn md i Γ
          (tInd (mkInd kn i) (abstract_ind_instance md) args)
    | npc_outer_product na sA sB A B :
        nested_positive_argument Σ kn md [] Γ A ->
        nested_positive_constructor Σ kn md i (vass na sA A :: Γ) B ->
        nested_positive_constructor Σ kn md i Γ (tProd na sA sB A B)
    | npc_outer_let na s b A B T :
        nested_positive_constructor Σ kn md i Γ (subst [b] 0 B) ->
        nested_positive_constructor Σ kn md i Γ (tLetIn na s b A B T).

    Theorem positive_argument_is_nested Σ kn md Γ t :
      positive_cstr_arg Σ kn md Γ t ->
      forall heads, nested_positive_argument Σ kn md heads Γ t.
    Proof.
      induction 1; intro heads.
      - now apply npa_closed.
      - eapply npa_recursive; eassumption.
      - now apply npa_let.
      - eapply npa_product; [eassumption|apply IHX].
      - eapply npa_reduction; [eassumption|apply IHX].
      - now apply npa_up.
    Qed.

    Theorem positive_constructor_is_nested Σ kn md i Γ t :
      positive_cstr Σ kn md i Γ t -> nested_positive_constructor Σ kn md i Γ t.
    Proof.
      induction 1.
      - now apply npc_outer_conclusion.
      - now apply npc_outer_let.
      - eapply npc_outer_product; [now apply positive_argument_is_nested|assumption].
    Qed.

    (** Typed counterpart of nested positivity. Container restrictions and
        non-nested rules are unchanged. Original constructor sources are
        abstracted at their declaration's abstract universe context. *)
    Inductive comparison_positive_argument (Σ : global_env_ext) (kn : kername)
        (md : mutual_inductive_body) : list nesting_head -> context -> term -> Type :=
    | cpa_closed heads Γ t :
        no_block_occ kn Γ t -> comparison_positive_argument Σ kn md heads Γ t
    | cpa_recursive heads Γ args ind body :
        #|args| = ind_realargs body -> All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args ->
        mdecl_at_i kn md body ind ->
        comparison_positive_argument Σ kn md heads Γ
          (tInd ind (abstract_ind_instance md) args)
    | cpa_product heads Γ na sA sB A B :
        no_block_occ kn Γ A ->
        comparison_positive_argument Σ kn md heads (vass na sA A :: Γ) B ->
        comparison_positive_argument Σ kn md heads Γ (tProd na sA sB A B)
    | cpa_let heads Γ na s b A B T :
        comparison_positive_argument Σ kn md heads Γ (subst [b] 0 B) ->
        comparison_positive_argument Σ kn md heads Γ (tLetIn na s b A B T)
    | cpa_reduction heads Γ t reduct :
        positivity_red Σ Γ t reduct ->
        comparison_positive_argument Σ kn md heads Γ reduct ->
        comparison_positive_argument Σ kn md heads Γ t
    | cpa_head heads Γ ind u args :
        In (ind, u) heads -> All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args ->
        comparison_positive_argument Σ kn md heads Γ (tInd ind u args)
    | cpa_nested heads Γ ind u args container body nrec :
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
          All (fun cd => ∑ abstracted,
            comparison_abstract_nested_constructor (Σ.1, container.(ind_universes)) ind marker (abstract_ind_instance container) nrec
              (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
              (smash_context [] container.(ind_params))
              (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
            comparison_positive_container Σ kn md ((marker, u) :: heads)
              (Γ ,,, nested_open_context u container nrec args) marker u
              (nested_constructor_instance u (nested_open_arguments container nrec args) abstracted))
            body.(ind_ctors)) ->
        comparison_positive_argument Σ kn md heads Γ (tInd ind u args)
    (** An explicit universe lift is read through. *)
    | cpa_up heads Γ s s' A :
        comparison_positive_argument Σ kn md heads Γ A ->
        comparison_positive_argument Σ kn md heads Γ (tUp s s' A)
    (** An arity lift is read through, as in [npa_upA]
        (TO_REVIEW note 101). *)
    | cpa_upA heads Γ T s' f :
        comparison_positive_argument Σ kn md heads Γ f ->
        comparison_positive_argument Σ kn md heads Γ (tUpA T s' f)
    with comparison_positive_container (Σ : global_env_ext) (kn : kername)
        (md : mutual_inductive_body) :
        list nesting_head -> context -> inductive -> Instance.t -> term -> Type :=
    | cpc_conclusion heads Γ marker u args :
        All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args ->
        comparison_positive_container Σ kn md heads Γ marker u (tInd marker u args)
    | cpc_product heads Γ marker u na sA sB A B :
        comparison_positive_argument Σ kn md heads Γ A ->
        comparison_positive_container Σ kn md heads (vass na sA A :: Γ) marker u B ->
        comparison_positive_container Σ kn md heads Γ marker u (tProd na sA sB A B)
    | cpc_let heads Γ marker u na s b A B T :
        comparison_positive_container Σ kn md heads Γ marker u (subst [b] 0 B) ->
        comparison_positive_container Σ kn md heads Γ marker u (tLetIn na s b A B T)
    | cpc_reduction heads Γ marker u t reduct :
        positivity_red Σ Γ t reduct ->
        comparison_positive_container Σ kn md heads Γ marker u reduct ->
        comparison_positive_container Σ kn md heads Γ marker u t.

    (** Public argument condition: temporary heads are introduced only by
        the nesting rule, never supplied by a caller. *)
    Definition comparison_positive_cstr_arg Σ kn md Γ t :=
      comparison_positive_argument Σ kn md [] Γ t.

    (** The public constructor condition starts with no temporary heads. *)
    Inductive comparison_positive_constructor Σ kn md i Γ : term -> Type :=
    | cpc_outer_conclusion args :
        All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args ->
        comparison_positive_constructor Σ kn md i Γ
          (tInd (mkInd kn i) (abstract_ind_instance md) args)
    | cpc_outer_product na sA sB A B :
        comparison_positive_argument Σ kn md [] Γ A ->
        comparison_positive_constructor Σ kn md i (vass na sA A :: Γ) B ->
        comparison_positive_constructor Σ kn md i Γ (tProd na sA sB A B)
    | cpc_outer_let na s b A B T :
        comparison_positive_constructor Σ kn md i Γ (subst [b] 0 B) ->
        comparison_positive_constructor Σ kn md i Γ (tLetIn na s b A B T).

    Theorem positive_argument_is_comparison_nested Σ kn md Γ t :
      positive_cstr_arg Σ kn md Γ t ->
      forall heads, comparison_positive_argument Σ kn md heads Γ t.
    Proof.
      induction 1; intro heads.
      - now apply cpa_closed.
      - eapply cpa_recursive; eassumption.
      - now apply cpa_let.
      - eapply cpa_product; [eassumption|apply IHX].
      - eapply cpa_reduction; [eassumption|apply IHX].
      - now apply cpa_up.
    Qed.

    Theorem positive_constructor_is_comparison_nested Σ kn md i Γ t :
      positive_cstr Σ kn md i Γ t -> comparison_positive_constructor Σ kn md i Γ t.
    Proof.
      induction 1.
      - now apply cpc_outer_conclusion.
      - now apply cpc_outer_let.
      - eapply cpc_outer_product; [now apply positive_argument_is_comparison_nested|assumption].
    Qed.

    (** Concrete criteria; the consuming calculus selects its production
        default without changing term typing or conversion. *)
    Definition nested_positivity_criterion : PositivityCriterion :=
      {| positive_inductive Σ kn md :=
           positive_mutual_inductive_body
             (fun i cd => nested_positive_constructor Σ kn md i [] cd.(cstr_type)) md |}.

    Definition comparison_positivity_criterion : PositivityCriterion :=
      {| positive_inductive Σ kn md :=
           positive_mutual_inductive_body
             (fun i cd => comparison_positive_constructor Σ kn md i [] cd.(cstr_type)) md |}.

  (** Weakening transports the certificate for the same completed declaration. *)
  Class PositivityStable := {
    positive_inductive_weaken : forall Σ Σ' φ kn md,
      positivity_lookup_agree Σ Σ' ->
      positive_inductive (Σ, φ) kn md ->
      positive_inductive (Σ', φ) kn md
  }.

    Record on_constructor Σ kn mdecl i idecl ind_indices cdecl cunivs := {
      (* cdecl.1 fresh ?? *)
      cstr_args_length : context_assumptions (cstr_args cdecl) = cstr_arity cdecl;

      cstr_eq : cstr_type cdecl =
       it_mkProd_or_LetIn mdecl.(ind_params)
         (it_sort_of_prod (cstr_args cdecl) idecl.(ind_sort))
        (it_mkProd_or_LetIn (cstr_args cdecl) idecl.(ind_sort)
          (cstr_concl kn mdecl i cdecl));
      (* The type of the constructor canonically has this shape: parameters, real
        arguments ending with a reference to the inductive applied to the
        (non-lets) parameters and arguments *)

      (* The constructor's type, its arguments and its indices are typed in the
         environment extended with the block's ARITIES, and in a context that
         holds the parameters alone.  A reference to the block is a [tInd] node
         naming it, so there is nothing for a context of arities to bind; the
         extension is what makes the lookup of that node succeed, and dropping
         the constructors from it is what keeps a constructor's type from
         speaking about a constructor of the same block. *)
      on_ctype : on_type_rel (arities_env Σ kn mdecl) [] (cstr_type cdecl) idecl.(ind_relevance);
      on_cargs :
        sorts_local_ctx (arities_env Σ kn mdecl) mdecl.(ind_params)
                      cdecl.(cstr_args) cunivs;
      on_cindices :
        ctx_inst (fun Γ t T => P (arities_env Σ kn mdecl) Γ (TermTyp t T))
                      (mdecl.(ind_params) ,,, cdecl.(cstr_args))
                      cdecl.(cstr_indices)
                      (List.rev (lift_context #|cdecl.(cstr_args)| 0 ind_indices));

      on_lets_in_type : True
    }.

    Arguments on_ctype {Σ kn mdecl i idecl ind_indices cdecl cunivs}.
    Arguments on_cargs {Σ kn mdecl i idecl ind_indices cdecl cunivs}.
    Arguments on_cindices {Σ kn mdecl i idecl ind_indices cdecl cunivs}.
    Arguments cstr_args_length {Σ kn mdecl i idecl ind_indices cdecl cunivs}.
    Arguments cstr_eq {Σ kn mdecl i idecl ind_indices cdecl cunivs}.

    Definition on_constructors Σ kn mdecl i idecl ind_indices :=
      All2 (on_constructor Σ kn mdecl i idecl ind_indices).

    (** Projection types correspond to non-let constructor arguments. *)

    Record on_proj mdecl idecl mind i k (p : projection_body) (decl : context_decl) :=
      { on_proj_name : (* All projections are be named after a constructor argument. *)
          binder_name (decl_name decl) = nNamed p.(proj_name);
        on_proj_type :
          (** The stored projection type already has the previous arguments
              replaced by projections.  Nothing substitutes the block's
              inductives away any more: a constructor argument names them, and
              a record's own type cannot occur in the type of one of its fields,
              so the names left are of other blocks. *)
          let u := abstract_ind_instance mdecl in
          let ind := {| inductive_mind := mind; inductive_ind := i |} in
          (* [proj_type] lives in [record value] ,,, [smash_context [] ind_params],
             of length [1 + ind_npars], which is the context [on_projection]
             reads the field's declaration out of.  So the record value is
             [tRel 0] and the parameters are [tRel 1 .. tRel ind_npars], the
             SMASHED ones: [to_extended_list_k ind_params 1] would reach up to
             [#|ind_params|], which is more when a parameter is a let.  An
             annotated [tProj] records the instance and the parameters of the
             scrutinee's type, which are exactly those; they are the arguments of
             the fully applied [tInd] that type is, and [type_Proj] asks for
             [ind_npars] of them. *)
          let params := to_extended_list_k (smash_context [] mdecl.(ind_params)) 1 in
          p.(proj_type) =
            subst (projs ind mdecl.(ind_npars) u
                      params (map proj_sort idecl.(ind_projs)) k) 0
              (lift 1 k (decl_type decl));
        (** Projection nodes store this sort when they occur in later field types. *)
        on_proj_sort : p.(proj_sort) = decl.(decl_sort);
        on_proj_relevance : p.(proj_relevance) = decl.(decl_name).(binder_relevance) }.

    Definition on_projection mdecl idecl mind i cdecl (k : nat) (p : projection_body) :=
      let Γ := smash_context [] (cdecl.(cstr_args) ++ mdecl.(ind_params)) in
      match nth_error Γ (context_assumptions cdecl.(cstr_args) - S k) with
      | None => False
      | Some decl => on_proj mdecl idecl mind i k p decl
      end.

    Record on_projections mdecl mind i idecl (ind_indices : context) cdecl :=
      { on_projs_record : #|idecl.(ind_ctors)| = 1;
        (** The inductive must be a record *)

        on_projs_noidx : #|ind_indices| = 0;
        (** The inductive cannot have indices *)

        on_projs_elim : idecl.(ind_kelim) = Some IntoAny;
        (** This ensures that all projections are definable *)

        on_projs_bifinite : mdecl.(ind_finite) = BiFinite;
        (** As in Rocq and Lean, a recursive record has no projections, hence
            no eta *)

        on_projs_all : #|idecl.(ind_projs)| = context_assumptions (cstr_args cdecl);
        (** There are as many projections as (non-let) constructor arguments *)

        on_projs : Alli (fun k p => Box (on_projection mdecl idecl mind i cdecl k p)) 0 idecl.(ind_projs) }.

    (** As in Rocq, a propositional argument counts as living in [Set], so it
        fits in every predicative inductive sort. *)
    Definition constructor_arg_smaller φ argsort ind_sort :=
      Sort.is_propositional argsort \/ leq_sort φ argsort ind_sort.

    Definition check_constructors_smaller φ cunivss ind_sort :=
      Forall (fun cunivs =>
        Forall (fun argsort => constructor_arg_smaller φ argsort ind_sort) cunivs) cunivss.

    (** Stored elimination permissions admit the inductive's own sort and
        remain bounded by the permitted elimination class. Constructor-free
        arity views have absent elimination metadata. *)

    Definition constructor_univs := list sort.
    (* The sorts of the arguments context (without lets) *)

    (** [tRel k] under any number of root lifts.  An index is elaborated
        against its type, so an index that is a type may be coerced to a
        larger sort; the lift does not change the value it carries, and the
        kernel, which has no lifts, reads it as [tRel k] (TO_REVIEW.md, 55).
        An index that is a function into types may be coerced by an arity
        lift, which is read through in the same way (TO_REVIEW.md, 106). *)
    Inductive up_rel (k : nat) : term -> Prop :=
    | up_rel_rel : up_rel k (tRel k)
    | up_rel_up s s' t : up_rel k t -> up_rel k (tUp s s' t)
    | up_rel_upA T s' t : up_rel k t -> up_rel k (tUpA T s' t).

    (** A data argument may be eliminated when the result indices already
        supply its value. Positions include let declarations. *)
    Definition constructor_indices_cover (cd : constructor_body) : Prop :=
      forall k d, nth_error cd.(cstr_args) k = Some d ->
        d.(decl_body) = None -> d.(decl_name).(binder_relevance) = Relevant ->
        Exists (up_rel k) cd.(cstr_indices).

    Definition constructor_fields_are_proofs (cd : constructor_body) : bool :=
      forallb (fun d => match d.(decl_body) with
        | Some _ => true
        | None => match d.(decl_name).(binder_relevance) with
          | Irrelevant => true | Relevant => false end
        end) cd.(cstr_args).

    Definition check_sprop_elimination kelim (ctors : list constructor_body) : Prop :=
      match kelim with
      | None | Some IntoSProp => True
      | Some _ =>
        match ctors with
        | [] => True
        | [cd] => constructor_indices_cover cd
        | _ => False
        end
      end.

    (** A sufficient sort-only bound. [check_sprop_elimination] additionally
        permits data fields supplied by constructor indices. *)
    Definition elim_sort_sprop_ind (ind_finite:recursivity_kind) (ind_ctors_sort : list constructor_univs) :=
      match ind_ctors_sort with
      | [] => (* Empty inductive proposition: *) IntoAny
      | [ s ] =>
        if forallb Sort.is_sprop s then
          IntoAny (* Every constructor field is a strict proposition. *)
        else
          IntoSProp (* Squashed: some arguments are outside SProp, restrict to SProp *)
      | _ => (* Squashed: at least 2 constructors *) IntoSProp
      end.

    Definition elim_sort_prop_ind (ind_finite : recursivity_kind)
        (ind_ctors_sort : list constructor_univs) :=
      match ind_ctors_sort with
      | [] => IntoAny
      | [s] => if forallb Sort.is_propositional s then IntoAny else IntoProp
      | _ => IntoProp
      end.

    Definition check_ind_sorts (Σ : global_env_ext)
              kelim (ctors : list constructor_body) cdecls ind_finite ind_sort : Type :=
      Box ((is_allowed_ind_elimination kelim ind_sort = true) \/
        (kelim = None /\ cdecls = [])) ×
      Box (match Sort.to_family ind_sort with
      | Sort.fSProp =>
        (check_sprop_elimination kelim ctors : Prop)
      | Sort.fProp =>
        (ind_eliminations_subset kelim (elim_sort_prop_ind ind_finite cdecls) : Prop)
      | Sort.fType =>
        (** Predicative constructor arguments are bounded by the inductive sort. *)
        check_constructors_smaller Σ cdecls ind_sort
      end).

    Record on_ind_body Σ mind mdecl i idecl :=
      { (** The type of the inductive must be an arity, sharing the same params
            as the rest of the block, and maybe having a context of indices. *)
        ind_arity_eq : idecl.(ind_type)
                      = it_mkProd_or_LetIn mdecl.(ind_params)
                                (it_sort_of_prod idecl.(ind_indices) (Sort.super idecl.(ind_sort)))
                                (it_mkProd_or_LetIn idecl.(ind_indices)
                                   (Sort.super idecl.(ind_sort)) (tSort idecl.(ind_sort)));
      (* The sort recorded for the arity is the one the two folds above
         compute. *)
      ind_type_sort_eq : idecl.(ind_type_sort)
                      = it_sort_of_prod mdecl.(ind_params)
                          (it_sort_of_prod idecl.(ind_indices) (Sort.super idecl.(ind_sort)));

        (** It must be well-typed in the empty context. *)
        onArity : on_type_rel Σ [] idecl.(ind_type) rel_of_Type;

        (** The sorts of the arguments contexts of each constructor *)
        ind_cunivs : list constructor_univs;

        (** Constructors are well-typed *)
        onConstructors :
          on_constructors Σ mind mdecl i idecl idecl.(ind_indices) idecl.(ind_ctors) ind_cunivs;

        (** Projections, if any, are well-typed *)
        onProjections :
          match idecl.(ind_projs), idecl.(ind_ctors) return Type with
          | [], _ => unit
          | _, [ o ] =>
              on_projections mdecl mind i idecl idecl.(ind_indices) o
          | _, _ => Empty_set
          end;

        (** The universes and elimination sorts must be correct w.r.t.
            the universe of the inductive and the universes in its constructors, which
            are declared in [on_constructors]. *)
        ind_sorts :
          check_ind_sorts Σ idecl.(ind_kelim) idecl.(ind_ctors)
            ind_cunivs mdecl.(ind_finite) idecl.(ind_sort);

        ind_relevance_compat : isSortRel idecl.(ind_sort) idecl.(ind_relevance);

      }.

    (** We allow empty blocks for simplicity
        (no well-typed reference to them can be made). *)

    Record on_inductive Σ mind mdecl :=
      { onInductives : Alli (on_ind_body Σ mind mdecl) 0 mdecl.(ind_bodies);
        (** We check that the context of parameters is well-formed and that
            the size annotation counts assumptions only (no let-ins). *)
        onParams : on_context Σ mdecl.(ind_params);
        onNpars : context_assumptions mdecl.(ind_params) = mdecl.(ind_npars);
        (** The variance declaration is well formed, as the syntax defines it
            ([TermUtils.inductive_variance_ok]). *)
        onVariance : inductive_variance_ok mind mdecl = true;
        (** Recursive uniform parameters form a prefix of all parameters. *)
        onNparsRec : mdecl.(ind_npars_rec) <= mdecl.(ind_npars);
        (** The temporary arities view is installed before checking constructors. *)
        on_inductive_positive : (arities_decl mdecl = mdecl) +
          positive_inductive Σ mind mdecl;
      }.

    (** *** Typing of constant declarations *)

    (** A quotient constant is an axiom whose type is the schema of its kind
        over the names the environment records, and whose universes are the
        levels of that schema.  The schema is typed by the ordinary check on
        the constant's type, which is what ties the recorded names to
        declarations of the expected shape: [Quot.mk]'s schema is a type only
        if [Quot] has its own schema, and [Quot.lift]'s only if [Eq] is an
        inductive in [SProp] with one parameter and two indices in it. *)
    (** A recorded name names a constant of the kind the schema reads it
        as.  [Quot.mk] needs [Quot], and the two eliminators need both
        [Quot] and [Quot.mk], as declared earlier in the environment. *)
    Definition quot_name_kind (Σ : global_env) (name : option kername) (k : quot_kind) : Prop :=
      match name with
      | Some c =>
        match lookup_env Σ c with
        | Some (ConstantDecl d) => d.(cst_quot) = Some k
        | _ => False
        end
      | None => False
      end.

    (** The shape of [Eq] that [Quot.lift]'s schema applies, as Lean's
        [check_eq_type] asks for it: the recorded name is an inductive block
        at one level with no constraints, with two parameters and one body
        in [SProp] whose parameters and index are a type [α] and two terms
        of it, with one constructor [refl] that has no field and whose
        index is the first parameter term ([Eq α a a], the index [tRel 0]
        over the parameters [α; a]).  Typing the schema needs the telescope
        and the sort; the constructor's shape is what makes the quotient
        reduction sound for the intended semantics: without it an [Eq']
        whose constructor is [forall α a b, Eq' α a b] would pass, every
        [respect_ty] would be inhabited, and [Quot.lift] would compute on
        functions that respect nothing.  The rest mirrors Lean
        (TO_REVIEW.md, 1.10) and the model's [eq_shape]
        (setmodel/theories/ConsistencySpec.v). *)
    Definition quot_eq_shape (Σ : global_env) (name : option kername) : Prop :=
      match name with
      | Some e =>
        match lookup_env Σ e with
        | Some (InductiveDecl m) =>
          quot_universes QuotType m.(ind_universes) /\
          m.(ind_npars) = 2 /\
          match m.(ind_bodies) with
          | [b] =>
            b.(ind_sort) = sSProp /\
            match b.(ind_ctors) with
            | [c] => c.(cstr_args) = [] /\ c.(cstr_indices) = [tRel 0]
            | _ => False
            end /\
            map decl_body (m.(ind_params) ,,, b.(ind_indices)) = [None; None; None] /\
            map decl_type (m.(ind_params) ,,, b.(ind_indices)) =
              [tRel 1; tRel 0; tSort (sType (Universe.make (LevelExpr.make (Level.lvar 0))))]
          | _ => False
          end
        | _ => False
        end
      | None => False
      end.

    (** Conversely, the quotient type and its constructor are the recorded
        constants: a constant of kind [QuotType] is the one [retro_quot]
        names and a constant of kind [QuotMk] is the one [retro_quot_mk]
        names, as in Lean where there is exactly one [Quot] and one
        [Quot.mk].  This ties the [Quot.mk] spine an eliminator step matches
        (keyed on the kind) to the [Quot.mk] spine the eliminator's schema
        mentions (keyed on the recorded name); see TO_REVIEW.md, ruling
        1.11.  The eliminators need no such tie.  [Quot.lift] also needs
        [Eq] of the shape its schema applies. *)
    Definition quot_names_kinds (Σ : global_env) (kn : kername) (k : quot_kind) : Prop :=
      match k with
      | QuotType => Σ.(retroknowledge).(Retroknowledge.retro_quot) = Some kn
      | QuotMk =>
        Σ.(retroknowledge).(Retroknowledge.retro_quot_mk) = Some kn /\
        quot_name_kind Σ Σ.(retroknowledge).(Retroknowledge.retro_quot) QuotType
      | QuotLift =>
        quot_name_kind Σ Σ.(retroknowledge).(Retroknowledge.retro_quot) QuotType /\
        quot_name_kind Σ Σ.(retroknowledge).(Retroknowledge.retro_quot_mk) QuotMk /\
        quot_eq_shape Σ Σ.(retroknowledge).(Retroknowledge.retro_eq)
      | QuotInd =>
        quot_name_kind Σ Σ.(retroknowledge).(Retroknowledge.retro_quot) QuotType /\
        quot_name_kind Σ Σ.(retroknowledge).(Retroknowledge.retro_quot_mk) QuotMk
      end.

    Definition on_quot_decl (Σ : global_env_ext) (kn : kername) d : Prop :=
      match d.(cst_quot) with
      | None => True
      | Some k =>
        d.(cst_body) = None /\
        quot_universes k d.(cst_universes) /\
        quot_schema Σ.1.(retroknowledge) k = Some d.(cst_type) /\
        quot_names_kinds Σ.1 kn k
      end.

    Definition on_constant_decl Σ kn d :=
      P Σ [] (TermoptTypRel d.(cst_body) d.(cst_type) d.(cst_relevance))
      × Box (on_quot_decl Σ kn d).

    Definition on_global_decl Σ kn decl :=
      match decl with
      | ConstantDecl d => on_constant_decl Σ kn d
      | InductiveDecl inds => on_inductive Σ kn inds
      end.

    (** *** Typing of global environment

        All declarations should be typeable and the global
        set of universe constraints should be consistent. *)

    (** Well-formed global environments have no name clash. *)

    Definition fresh_global (s : kername) (g : global_declarations) : Prop :=
      Forall (fun g => g.1 <> s) g.

    Record on_global_decls_data (univs : ContextSet.t) retro (Σ : global_declarations) (kn : kername) (d : global_decl) :=
        {
          kn_fresh :  fresh_global kn Σ ;
          udecl := universes_decl_of_decl d ;
          on_udecl_udecl : on_udecl univs udecl ;
          on_global_decl_d : on_global_decl (mk_global_env univs Σ retro, udecl) kn d
        }.

    Inductive on_global_decls (univs : ContextSet.t) (retro : Retroknowledge.t): global_declarations -> Type :=
    | globenv_nil : on_global_decls univs retro []
    | globenv_decl Σ kn d :
        on_global_decls univs retro Σ ->
        on_global_decls_data univs retro Σ kn d ->
        on_global_decls univs retro (Σ ,, (kn, d)).

    Derive Signature for on_global_decls.

    Lemma fresh_global_iff_not_In kn Σ
      : fresh_global kn Σ <-> ~ In kn (map fst Σ).
    Proof using Type.
      rw /fresh_global; split; [ induction 1 | induction Σ; constructor ]; cbn in *.
      all: tauto.
    Qed.

    Lemma fresh_global_iff_lookup_global_None kn Σ
      : fresh_global kn Σ <-> lookup_global Σ kn = None.
    Proof using Type. rw fresh_global_iff_not_In lookup_global_None //. Qed.

    Lemma fresh_global_iff_lookup_globals_nil kn Σ
      : fresh_global kn Σ <-> lookup_globals Σ kn = [].
    Proof using Type. rw fresh_global_iff_not_In lookup_globals_nil //. Qed.

    Lemma NoDup_on_global_decls univs retro decls
      : on_global_decls univs retro decls -> NoDup (List.map fst decls).
    Proof using Type.
      induction 1; cbn in *; constructor => //.
      let H := match goal with H : on_global_decls_data _ _ _ _ _ |- _ => H end in
      move: H.
      case.
      rw fresh_global_iff_not_In; auto.
    Qed.

    Definition on_global_univs (c : ContextSet.t) :=
      let levels := global_levels c in
      let cstrs := ContextSet.constraints c in
      UnivConstraintSet.For_all (declared_univ_cstr_levels levels) cstrs /\
      LS.For_all (negb ∘ Level.is_var) levels /\
      consistent cstrs.

    Definition on_global_env (g : global_env) : Type :=
      Box (on_global_univs g.(universes)) × on_global_decls g.(universes) g.(retroknowledge) g.(declarations).

    Definition on_global_env_ext (Σ : global_env_ext) :=
      on_global_env Σ.1 × Box (on_udecl Σ.(universes) Σ.2).

    Lemma on_global_env_ext_empty_ext g :
      on_global_env g -> on_global_env_ext (empty_ext g).
    Proof.
      intro H; split => //.
      unfold empty_ext, snd. repeat split.
      - unfold levels_of_udecl. intros x e. lsets.
      - unfold constraints_of_udecl. intros x e. ucsets.
      - unfold satisfiable_udecl, univs_ext_constraints, constraints_of_udecl, fst_ctx, fst => //.
        destruct H as [[Hglob] decls]. destruct Hglob as (cstrs & _ & consistent).
        destruct consistent; eexists.
        intros v e. specialize (H v e); tea.
    Qed.

  End GlobalMaps.



  Arguments cstr_args_length {P Σ kn mdecl i idecl ind_indices cdecl cunivs}.
  Arguments cstr_eq {P Σ kn mdecl i idecl ind_indices cdecl cunivs}.
  Arguments on_ctype {P Σ kn mdecl i idecl ind_indices cdecl cunivs}.
  Arguments on_cargs {P Σ kn mdecl i idecl ind_indices cdecl cunivs}.
  Arguments on_cindices {P Σ kn mdecl i idecl ind_indices cdecl cunivs}.

  Arguments ind_arity_eq {P Σ mind mdecl i idecl}.
  Arguments ind_type_sort_eq {P Σ mind mdecl i idecl}.
  Arguments ind_cunivs {P Σ mind mdecl i idecl}.
  Arguments onArity {P Σ mind mdecl i idecl}.
  Arguments onConstructors {P Σ mind mdecl i idecl}.
  Arguments onProjections {P Σ mind mdecl i idecl}.
  Arguments ind_sorts {P Σ mind mdecl i idecl}.
  Arguments ind_relevance_compat {P Σ mind mdecl i idecl}.

  Arguments onInductives {_ _ Σ mind mdecl}.
  Arguments onParams {_ _ Σ mind mdecl}.
  Arguments onNpars {_ _ Σ mind mdecl}.
  Arguments onNparsRec {_ _ Σ mind mdecl}.
  Arguments onVariance {_ _ Σ mind mdecl}.
  Arguments on_inductive_positive {_ _ Σ mind mdecl}.


  Local Ltac destr_prod :=
    repeat match goal with H : _ × _ |- _ => destruct H end.
  Lemma type_local_ctx_impl_gen {cf : checker_flags} Σ Γ Δ u args P :
    { P' & type_local_ctx P' Σ Γ Δ u } ->
    (forall Γ j,
        All (fun P' => P' Σ Γ j) args ->
        P Σ Γ j) ->
    All (fun P' => type_local_ctx P' Σ Γ Δ u) args ->
    type_local_ctx P Σ Γ Δ u.
  Proof.
    intros Hexists HP HPQ. revert HP Hexists; induction Δ in Γ, HPQ |- *; simpl; auto.
    { intros ? [? ?]; auto. }
    { intros HP Hexists; cbn in *.
      specialize (fun H1 Γ P' H2 H => IHΔ Γ H H1 (P'; H2)).
      forward IHΔ => //=; [].
      destruct Hexists as [? Hexists].
      all: destruct a as [na [b|] ty].
      all: repeat match goal with H : _ × _ |- _ => destruct H | H : Box _ |- _ => destruct H end.
      all: repeat split; eauto.
      all: simpl in *.
      all: first [ eapply IHΔ; clear IHΔ | apply HP; clear HP ]; tea.
      all: eapply All_impl; tea => //=; intros.
      all: repeat match goal with H : _ × _ |- _ => destruct H | H : Box _ |- _ => destruct H end => //=. }
  Qed.

  Lemma type_local_ctx_impl {cf : checker_flags} (P Q : global_env_ext -> context -> judgment -> Type) Σ Σ' Γ Δ u :
    type_local_ctx P Σ Γ Δ u ->
    (forall u, wf_sort Σ u -> wf_sort Σ' u) ->
    (forall Γ j, P Σ Γ j -> Q Σ' Γ j) ->
    type_local_ctx Q Σ' Γ Δ u.
  Proof.
    intros HP HPQ Hmap. induction Δ in Γ, HP |- *; simpl in *.
    - exact (box_map (HPQ u) HP).
    - destruct a as [na [b|] ty]; cbn in HP |- *.
      all: destruct HP as [Hctx Hdecl]; split; [now apply IHΔ|].
      + exact (Hmap _ _ Hdecl).
      + destruct Hdecl as [Hdecl Heq]. exact (Hmap _ _ Hdecl, Heq).
  Qed.

  Lemma sorts_local_ctx_impl_gen Σ Γ Δ u args P :
    { P' & sorts_local_ctx P' Σ Γ Δ u } ->
    (forall Γ j,
        All (fun P' => P' Σ Γ j) args ->
        P Σ Γ j) ->
    All (fun P' => sorts_local_ctx P' Σ Γ Δ u) args ->
    sorts_local_ctx P Σ Γ Δ u.
  Proof.
    intros Hexists HP HPQ. revert HP Hexists; induction Δ in Γ, HPQ, u |- *; simpl; auto.
    { intros ? [? ?]; auto. }
    { intros HP Hexists; cbn in *.
      specialize (fun H1 Γ u P' H2 H => IHΔ Γ u H H1 (P'; H2)).
      forward IHΔ => //=; []; cbn in *.
      destruct Hexists as [? Hexists].
      destruct a as [na [b|] ty]; [ | destruct u ].
      all: repeat match goal with H : _ × _ |- _ => destruct H | H : Box _ |- _ => destruct H end.
      all: repeat split; eauto.
      all: simpl in *.
      all: first [ eapply IHΔ; clear IHΔ | apply HP; clear HP ]; tea.
      all: eapply All_impl; tea => //=; intros.
      all: repeat match goal with H : _ × _ |- _ => destruct H | H : Box _ |- _ => destruct H end => //=. }
  Qed.

  Lemma sorts_local_ctx_impl (P Q : global_env_ext -> context -> judgment -> Type) Σ Σ' Γ Δ u :
    sorts_local_ctx P Σ Γ Δ u ->
    (forall Γ j, P Σ Γ j -> Q Σ' Γ j) ->
    sorts_local_ctx Q Σ' Γ Δ u.
  Proof.
    intros HP HPQ. revert HP; induction Δ in Γ, HPQ, u |- *; simpl; auto.
    destruct a as [na [b|] ty]; simpl; auto.
    2: destruct u => //.
    all: intros (? & ?); now split.
  Qed.


  (** A constructor's type, arguments and indices are typed in the environment
      extended with its block's arities, so an implication between predicates
      has to be available there as well.  The extension is the same on both
      sides: [arities_env] only prepends one declaration, and it is the
      declaration the two environments are being compared at. *)
  (** Positivity transports along any inclusion of the reduction relation,
      as the reduction an environment extension preserves. *)
  Lemma positive_cstr_arg_red_impl {positivity_reduction : PositivityReduction}
      Σ Σ' kn mdecl Γ t :
    (forall Γ t u, positivity_red Σ Γ t u -> positivity_red Σ' Γ t u) ->
    positive_cstr_arg Σ kn mdecl Γ t -> positive_cstr_arg Σ' kn mdecl Γ t.
  Proof.
    intros hr positive. induction positive.
    - now apply pos_arg_closed.
    - now eapply pos_arg_concl.
    - now apply pos_arg_let.
    - now apply pos_arg_ass.
    - eapply pos_arg_red; [apply hr|]; eassumption.
    - now apply pos_arg_up.
  Qed.

  Lemma positive_cstr_red_impl {positivity_reduction : PositivityReduction}
      Σ Σ' kn mdecl i Γ t :
    (forall Γ t u, positivity_red Σ Γ t u -> positivity_red Σ' Γ t u) ->
    positive_cstr Σ kn mdecl i Γ t -> positive_cstr Σ' kn mdecl i Γ t.
  Proof.
    intros hr positive. induction positive.
    - now apply pos_concl.
    - now apply pos_let.
    - apply pos_ass; [|assumption]. eapply positive_cstr_arg_red_impl; eassumption.
  Qed.

  Section ComparisonAbstractionTransport.
    Context {positivity_reduction : PositivityReduction}.
    Context (cmp cmp' : global_env_ext -> context -> term -> term -> term -> Type).
    Context (Σ Σ' : global_env_ext).
    Context (comparison : forall Γ  t u A, cmp Σ Γ  t u A -> cmp' Σ' Γ  t u A).
    Context (reduction : forall Γ t u, positivity_red Σ Γ t u -> positivity_red Σ' Γ t u).

    Lemma nested_comparison_nonproof_impl Γ t :
      nested_comparison_nonproof cmp Σ Γ t -> nested_comparison_nonproof cmp' Σ' Γ t.
    Proof.
      intros [A [s [[typed sorted] relevant]]]. exists A, s.
      split; [split; now apply comparison | exact relevant].
    Qed.

    Lemma comparison_abstract_nested_constructor_impl owner marker u nrec :
      forall parameters Γ t output,
      comparison_abstract_nested_constructor cmp Σ owner marker u nrec parameters Γ t output ->
      comparison_abstract_nested_constructor cmp' Σ' owner marker u nrec parameters Γ t output.
    Proof.
      fix transport 5. intros parameters Γ t output abstracted.
      destruct abstracted as [parameters Γ t absent |
        parameters Γ args nonproof uniform absent |
        parameters Γ ind v args outputs nonproof different children |
        parameters Γ na sA sB A B A' B' nonproof domain codomain |
        parameters Γ na sA sB A B b A' b' nonproof domain body |
        parameters Γ t reduct output nonproof reduced rest |
        parameters Γ s s' A A' nonproof inner |
        parameters Γ upT ups upf upf' nonproof inner].
      - now apply canc_closed.
      - apply canc_recursive; [now apply nested_comparison_nonproof_impl | | exact absent].
        eapply All2_impl; [exact uniform |]. intros a b [A compared]. exists A. now apply comparison.
      - apply canc_inductive; [now apply nested_comparison_nonproof_impl | exact different |].
        clear nonproof. revert args outputs children. fix pairs 3. intros xs ys children.
        destruct children; constructor; [eapply transport | eapply pairs]; eassumption.
      - apply canc_product; [now apply nested_comparison_nonproof_impl | eapply transport | eapply transport]; eassumption.
      - apply canc_lambda; [now apply nested_comparison_nonproof_impl | eapply transport | eapply transport]; eassumption.
      - eapply canc_reduction; [now apply nested_comparison_nonproof_impl | now apply reduction | eapply transport; exact rest].
      - apply canc_up; [now apply nested_comparison_nonproof_impl | eapply transport; exact inner].
      - apply canc_upA; [now apply nested_comparison_nonproof_impl | eapply transport; exact inner].
    Qed.
  End ComparisonAbstractionTransport.

  Section NestedPositivityTransport.
    Context {positivity_reduction : PositivityReduction}.
    Context (Σ Σ' : global_env_ext).
    Context (hr : forall Γ t u, positivity_red Σ Γ t u -> positivity_red Σ' Γ t u).

    Lemma abstract_nested_constructor_red_impl owner marker u nrec :
      forall parameters Γ t abstracted,
      abstract_nested_constructor Σ owner marker u nrec parameters Γ t abstracted ->
      abstract_nested_constructor Σ' owner marker u nrec parameters Γ t abstracted.
    Proof.
      fix transport 5. intros parameters Γ t abstracted positive.
      destruct positive as [parameters Γ t absent |
        parameters Γ args uniform absent |
        parameters Γ ind v args args' different children |
        parameters Γ na sA sB A B A' B' domain codomain |
        parameters Γ na sA sB A B b A' b' domain body |
        parameters Γ t reduct abstracted reduced rest |
        parameters Γ s s' A A' inner |
        parameters Γ upT ups upf upf' inner].
      - now apply anc_closed.
      - apply anc_recursive; [|exact absent].
        eapply All2_impl; [exact uniform|]. intros x y [r [red up]]. exists r. split; [|exact up].
        clear -hr red. induction red; [apply up_reduct_red; now apply hr|now apply up_reduct_peel|now apply up_reduct_peelA|eapply up_reduct_trans; eassumption].
      - apply anc_inductive; [exact different|].
        revert args args' children. fix pairs 3. intros xs ys children. destruct children.
        + constructor.
        + constructor; [eapply transport; eassumption|eapply pairs; eassumption].
      - apply anc_product; [eapply transport; exact domain|eapply transport; exact codomain].
      - apply anc_lambda; [eapply transport; exact domain|eapply transport; exact body].
      - eapply anc_reduction; [apply hr; exact reduced|eapply transport; exact rest].
      - apply anc_up. eapply transport; exact inner.
      - apply anc_upA. eapply transport; exact inner.
    Qed.

    Context (hd : forall ind container body, declared_inductive Σ ind container body ->
      declared_inductive Σ' ind container body).
    Context (hf : forall name, lookup_env Σ' name = None -> lookup_env Σ name = None).
    (** Capture freedom transfers along the extension: the declared names only
        grow, so the recursive binders only shrink ([all_ind_occ] is monotone,
        proved where the term syntax is known). *)
    Context (hcapture : forall Γ t, nested_capture_free Σ Γ t -> nested_capture_free Σ' Γ t).
    Context (kn : kername) (md : mutual_inductive_body).

    Fixpoint nested_positive_argument_impl heads Γ t
        (positive : nested_positive_argument Σ kn md heads Γ t) {struct positive} :
        nested_positive_argument Σ' kn md heads Γ t
    with nested_positive_container_impl heads Γ marker u t
        (positive : nested_positive_container Σ kn md heads Γ marker u t) {struct positive} :
        nested_positive_container Σ' kn md heads Γ marker u t.
    Proof.
      - destruct positive as [heads Γ t absent |
          heads Γ args ind body count absent current |
          heads Γ na sA sB A B absent codomain |
          heads Γ na s b A B T rest |
          heads Γ t reduct reduced rest |
          heads Γ ind u args active absent |
          heads Γ ind u args container body nrec declared single independent zero foreign
            parameters prefix count absent closed captures constructors |
          heads Γ s s' A inner |
          heads Γ T s' f inner].
        + now apply npa_closed.
        + eapply npa_recursive; eassumption.
        + apply npa_product; [exact absent|eapply nested_positive_argument_impl; exact codomain].
        + apply npa_let. eapply nested_positive_argument_impl; exact rest.
        + eapply npa_reduction; [apply hr; exact reduced|eapply nested_positive_argument_impl; exact rest].
        + now apply npa_head.
        + eapply npa_nested; try eassumption.
          * now apply hd.
          * now apply hcapture.
          * intros marker fresh different index freshheads freshargs freshsources.
            specialize (constructors marker (hf _ fresh) different index freshheads freshargs freshsources).
            revert constructors. generalize (ind_ctors body).
            fix fields 2. intros cds constructors. destruct constructors as [|cd cds payload rest].
            -- constructor.
            -- constructor; [|eapply fields; eassumption].
               destruct payload as [abstracted [abstracted_ok checked]]. exists abstracted. split.
               ++ eapply abstract_nested_constructor_red_impl; eassumption.
               ++ eapply nested_positive_container_impl; exact checked.
        + apply npa_up. eapply nested_positive_argument_impl; exact inner.
        + apply npa_upA. eapply nested_positive_argument_impl; exact inner.
      - destruct positive as [heads Γ marker u args absent |
          heads Γ marker u na sA sB A B domain codomain |
          heads Γ marker u na s b A B T rest |
          heads Γ marker u t reduct reduced rest].
        + now apply npc_conclusion.
        + apply npc_product.
          * eapply nested_positive_argument_impl; exact domain.
          * eapply nested_positive_container_impl; exact codomain.
        + apply npc_let. eapply nested_positive_container_impl; exact rest.
        + eapply npc_reduction; [apply hr; exact reduced|eapply nested_positive_container_impl; exact rest].
    Defined.

    Lemma nested_positive_constructor_impl i Γ t :
      nested_positive_constructor Σ kn md i Γ t ->
      nested_positive_constructor Σ' kn md i Γ t.
    Proof.
      induction 1.
      - now apply npc_outer_conclusion.
      - eapply npc_outer_product; [eapply nested_positive_argument_impl; eassumption|assumption].
      - now apply npc_outer_let.
    Qed.
  End NestedPositivityTransport.

  Section ComparisonPositivityTransport.
    Context {positivity_reduction : PositivityReduction}.
    Context (cmp cmp' : global_env_ext -> context -> term -> term -> term -> Type).
    Context (Σ Σ' : global_env_ext).
    Context (hr : forall Γ t u, positivity_red Σ Γ t u -> positivity_red Σ' Γ t u).
    Context (hc : forall univs Γ  t u A,
      cmp (Σ.1, univs) Γ  t u A -> cmp' (Σ'.1, univs) Γ  t u A).
    Context (ha : forall univs Γ t u,
      positivity_red (Σ.1, univs) Γ t u -> positivity_red (Σ'.1, univs) Γ t u).
    Context (hd : forall ind container body, declared_inductive Σ ind container body ->
      declared_inductive Σ' ind container body).
    Context (hf : forall name, lookup_env Σ' name = None -> lookup_env Σ name = None).
    (** Capture freedom transfers along the extension: the declared names only
        grow, so the recursive binders only shrink ([all_ind_occ] is monotone,
        proved where the term syntax is known). *)
    Context (hcapture : forall Γ t, nested_capture_free Σ Γ t -> nested_capture_free Σ' Γ t).
    Context (kn : kername) (md : mutual_inductive_body).

    Fixpoint comparison_positive_argument_impl heads Γ t
        (positive : comparison_positive_argument cmp Σ kn md heads Γ t) {struct positive} :
        comparison_positive_argument cmp' Σ' kn md heads Γ t
    with comparison_positive_container_impl heads Γ marker u t
        (positive : comparison_positive_container cmp Σ kn md heads Γ marker u t) {struct positive} :
        comparison_positive_container cmp' Σ' kn md heads Γ marker u t.
    Proof.
      - destruct positive as [heads Γ t absent |
          heads Γ args ind body count absent current |
          heads Γ na sA sB A B absent codomain |
          heads Γ na s b A B T rest |
          heads Γ t reduct reduced rest |
          heads Γ ind u args active absent |
          heads Γ ind u args container body nrec declared single independent zero foreign
            parameters prefix count absent closed captures constructors |
          heads Γ s s' A inner |
          heads Γ T s' f inner].
        + now apply cpa_closed.
        + eapply cpa_recursive; eassumption.
        + apply cpa_product; [exact absent|eapply comparison_positive_argument_impl; exact codomain].
        + apply cpa_let. eapply comparison_positive_argument_impl; exact rest.
        + eapply cpa_reduction; [apply hr; exact reduced|eapply comparison_positive_argument_impl; exact rest].
        + now apply cpa_head.
        + eapply cpa_nested; try eassumption.
          * now apply hd.
          * now apply hcapture.
          * intros marker fresh different index freshheads freshargs freshsources.
            specialize (constructors marker (hf _ fresh) different index freshheads freshargs freshsources).
            revert constructors. generalize (ind_ctors body).
            fix fields 2. intros cds constructors. destruct constructors as [|cd cds payload rest].
            -- constructor.
            -- constructor; [|eapply fields; eassumption].
               destruct payload as [abstracted [abstracted_ok checked]]. exists abstracted. split.
               ++ eapply comparison_abstract_nested_constructor_impl; [apply hc | apply ha | exact abstracted_ok].
               ++ eapply comparison_positive_container_impl; exact checked.
        + apply cpa_up. eapply comparison_positive_argument_impl; exact inner.
        + apply cpa_upA. eapply comparison_positive_argument_impl; exact inner.
      - destruct positive as [heads Γ marker u args absent |
          heads Γ marker u na sA sB A B domain codomain |
          heads Γ marker u na s b A B T rest |
          heads Γ marker u t reduct reduced rest].
        + now apply cpc_conclusion.
        + apply cpc_product.
          * eapply comparison_positive_argument_impl; exact domain.
          * eapply comparison_positive_container_impl; exact codomain.
        + apply cpc_let. eapply comparison_positive_container_impl; exact rest.
        + eapply cpc_reduction; [apply hr; exact reduced|eapply comparison_positive_container_impl; exact rest].
    Defined.

    Lemma comparison_positive_constructor_impl i Γ t :
      comparison_positive_constructor cmp Σ kn md i Γ t ->
      comparison_positive_constructor cmp' Σ' kn md i Γ t.
    Proof.
      induction 1.
      - now apply cpc_outer_conclusion.
      - eapply cpc_outer_product; [eapply comparison_positive_argument_impl; eassumption|assumption].
      - now apply cpc_outer_let.
    Qed.
  End ComparisonPositivityTransport.


  Lemma on_global_decl_impl_full {pc : PositivityCriterion} {cf : checker_flags} P1 P2 (Σ Σ':global_env_ext) kn d :
    (forall Γ j, P1 Σ Γ j -> P2 Σ' Γ j) ->
    (forall mdecl Γ j, d = InductiveDecl mdecl ->
      P1 (arities_env Σ kn mdecl) Γ j -> P2 (arities_env Σ' kn mdecl) Γ j) ->
    (forall u, wf_sort Σ u -> wf_sort Σ' u) ->
    (forall l s, @check_constructors_smaller (global_ext_constraints Σ) l s ->
      @check_constructors_smaller (global_ext_constraints Σ) l s ->
      @check_constructors_smaller (global_ext_constraints Σ') l s) ->
    (forall md, positive_inductive Σ kn md -> positive_inductive Σ' kn md) ->
    Retroknowledge.extends Σ.1.(retroknowledge) Σ'.1.(retroknowledge) ->
    (forall c decl, lookup_env Σ.1 c = Some decl -> lookup_env Σ'.1 c = Some decl) ->
    @on_global_decl _ P1 Σ kn d -> @on_global_decl _ P2 Σ' kn d.
  Proof.
    intros XP XPar Xu Xc Xpos Xretro Xlookup Xv.
    destruct d; simpl.
    - destruct Xv as [Xv [Xq]]. split; [apply XP => //|]. constructor.
      move: Xq. rw /on_quot_decl. destruct c.(cst_quot) as [k|] => //.
      intros [hb [hu [hs hn]]]. split; [exact hb|]. split; [exact hu|].
      split; [eapply quot_schema_extends; eassumption|].
      (* The recorded names persist, and so do the constants they name. *)
      assert (Xname : forall name k',
        quot_name_kind Σ.1 name k' ->
        forall name', option_extends name name' -> quot_name_kind Σ'.1 name' k').
      { intros [c'|] k' hn' name' ext; [|destruct hn'].
        depelim ext. cbn in hn' |- *.
        destruct (lookup_env Σ.1 c') as [[d'|]|] eqn:hl => //.
        rw (Xlookup _ _ hl). exact hn'. }
      assert (Xsame : forall name name', name = Some kn -> option_extends name name' -> name' = Some kn).
      { intros name name' -> ext. now depelim ext. }
      assert (Xeq : forall name, quot_eq_shape Σ.1 name ->
        forall name', option_extends name name' -> quot_eq_shape Σ'.1 name').
      { intros [e|] he' name' ext; [|destruct he'].
        depelim ext. cbn in he' |- *.
        destruct (lookup_env Σ.1 e) as [[|m]|] eqn:hl => //.
        rw (Xlookup _ _ hl). exact he'. }
      destruct Xretro as [_ [_ [_ [_ [hq [hm he]]]]]].
      destruct k; cbn in hn |- * => //.
      + exact (Xsame _ _ hn hq).
      + exact (conj (Xsame _ _ (proj1 hn) hm) (Xname _ _ (proj2 hn) _ hq)).
      + exact (conj (Xname _ _ (proj1 hn) _ hq)
          (conj (Xname _ _ (proj1 (proj2 hn)) _ hm) (Xeq _ (proj2 (proj2 hn)) _ he))).
      + exact (conj (Xname _ _ (proj1 hn) _ hq) (Xname _ _ (proj2 hn) _ hm)).
    - revert Xv.  intros [onI onP onNP onV onNR positive].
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
        intros ? ? [? ? ? ?]; unshelve econstructor; eauto.
        * apply XPar; eauto.
        * eapply sorts_local_ctx_impl with (1 := on_cargs0).
          intros; apply XPar => //.
        * eapply ctx_inst_impl with (1 := on_cindices0).
          intros; apply XPar => //.
      + exact (onProjections X).
      + pose proof (ind_sorts X) as X1. unfold check_ind_sorts in *.
        destruct X1 as [permissions [bounds]]. split; [exact permissions|].
        constructor. destruct Sort.to_family; auto.
      + apply (ind_relevance_compat X).
  Qed.

  Lemma on_global_decl_impl_only_config {pc : PositivityCriterion}  P Q Σ kn d :
    (forall Γ j,
      @on_global_env _ P Σ.1 ->
      P Σ Γ j -> Q Σ Γ j) ->
    (forall mdecl Γ j, d = InductiveDecl mdecl ->
      @on_global_env _ P Σ.1 ->
      P (arities_env Σ kn mdecl) Γ j -> Q (arities_env Σ kn mdecl) Γ j) ->
    @on_global_env _ P Σ.1 ->
    @on_global_decl _ P Σ kn d -> @on_global_decl _ Q Σ kn d.
  Proof.
    destruct Σ as [Σ u]. cbn.
    intros HP HPar wfΣ valid.
    eapply (on_global_decl_impl_full (cf := default_checker_flags)).
    - intros Γ j positive. eapply HP; eassumption.
    - intros mdecl Γ j same positive. eapply HPar; eassumption.
    - intros. assumption.
    - intros l s positive _. exact positive.
    - intros. assumption.
    - apply Retroknowledge.extends_refl.
    - intros; assumption.
    - exact valid.
  Qed.

  Lemma on_global_decl_impl_simple {pc : PositivityCriterion} P Q Σ kn d :
    (forall Γ j, on_global_env P Σ.1 -> P Σ Γ j -> Q Σ Γ j) ->
    (forall mdecl Γ j, d = InductiveDecl mdecl -> on_global_env P Σ.1 ->
      P (arities_env Σ kn mdecl) Γ j -> Q (arities_env Σ kn mdecl) Γ j) ->
    on_global_env P Σ.1 ->
    on_global_decl P Σ kn d -> on_global_decl Q Σ kn d.
  Proof.
    intros X Xar.
    apply on_global_decl_impl_only_config; tas.
  Qed.


  Local Lemma Alli_map_gen {A B} {R : nat -> B -> Type} (f : A -> B) k l :
    Alli (fun n a => R n (f a)) k l -> Alli R k (map f l).
  Proof. induction 1; constructor; auto. Qed.

  (** Stripping a block down to its arities preserves well-formedness, and
      transports it to another predicate at the same time, because the fields a
      stripped block has left speak about the arities alone: they are typed in
      the environment the block is declared in, and not in the extension of it
      the block's constructors are typed in.  That is what makes the
      environment a constructor is typed in well-formed, and so what keeps the
      well-formedness of a global environment from depending on itself. *)
  Lemma on_global_decl_arities_decl {pc : PositivityCriterion} P Q Σ kn mdecl :
    (forall Γ j, P Σ Γ j -> Q Σ Γ j) ->
    @on_global_decl _ P Σ kn (InductiveDecl mdecl) ->
    @on_global_decl _ Q Σ kn (InductiveDecl (arities_decl mdecl)).
  Proof.
    intros XP [onI onP onNP onV onNR _]. constructor; cbn.
    - apply Alli_map_gen. eapply Alli_impl; tea => n idecl X.
      refine {| ind_cunivs := [] |}.
      + exact X.(ind_arity_eq).
      + exact X.(ind_type_sort_eq).
      + apply XP. exact X.(onArity).
      + constructor.
      + exact tt.
      + rw /check_ind_sorts /=.
        split; [constructor; right; split; reflexivity|].
        constructor. destruct Sort.to_family; constructor.
      + apply (ind_relevance_compat X).
    - eapply All_local_env_impl with (1 := onP). intros; apply XP => //.
    - exact onNP.
    - exact (inductive_variance_ok_arities_decl _ _ onV).
    - exact onNR.
    - left. apply arities_decl_idempotent.
  Qed.

  Lemma on_global_env_impl_config {pc : PositivityCriterion} P Q :
    (forall Σ Γ j,
        @on_global_env _ P Σ.1 ->
        @on_global_env _ Q Σ.1 ->
        P Σ Γ j -> Q Σ Γ j) ->
    forall Σ, @on_global_env _ P Σ -> @on_global_env _ Q Σ.
  Proof.
    intros X Σ [cu IH]. split; auto.
    revert cu IH; generalize (universes Σ) as univs, (retroknowledge Σ) as retro, (declarations Σ). clear Σ.
    induction g; intros; auto. constructor; auto.
    depelim IH. specialize (IHg cu IH). constructor; auto.
    destruct o. constructor; auto.
    eapply @on_global_decl_impl_only_config with (4 := on_global_decl_d0).
    { intros. eapply X; [tea| split; tea |tea]. }
    2: split; eauto.
    (* The constructors of the block are typed in the environment extended with
       its arities, which is well-formed for both predicates: the arities are
       typed in the environment the block is declared in, so the stripped
       declaration transports from [P] to [Q] on its own. *)
    intros mdecl Γ j -> wfP hP.
    eapply X; [..|exact hP].
    all: rw /arities_env /on_global_env /=; split; auto.
    all: constructor; auto.
    all: constructor; cbn; auto.
    - eapply on_global_decl_arities_decl; [|exact on_global_decl_d0]. auto.
    - eapply on_global_decl_arities_decl; [|exact on_global_decl_d0].
      intros Γ' j' h. eapply X; [split; tea|split; tea|exact h].
  Qed.

  Lemma on_global_env_impl {pc : PositivityCriterion} P Q :
    (forall Σ Γ j,
        on_global_env P Σ.1 ->
        on_global_env Q Σ.1 ->
        P Σ Γ j -> Q Σ Γ j) ->
    forall Σ, on_global_env P Σ -> on_global_env Q Σ.
  Proof. intros; eapply on_global_env_impl_config; eauto; reflexivity. Qed.

  (** Pointwise inclusion transports the completed-block certificate. *)
  Lemma on_global_decl_criterion_transfer {pc pc' : PositivityCriterion} P Σ kn d :
    (forall md, @positive_inductive pc Σ kn md -> @positive_inductive pc' Σ kn md) ->
    on_global_decl (pc:=pc) P Σ kn d -> on_global_decl (pc:=pc') P Σ kn d.
  Proof.
    intros link valid. destruct d; [exact valid|].
    destruct valid as [bodies params npars variance nrec positive].
    constructor; try assumption.
    destruct positive as [staged|positive]; [now left|right; now apply link].
  Qed.

  Lemma on_global_env_criterion_transfer {pc pc' : PositivityCriterion} P :
    (forall Σ kn md, @positive_inductive pc Σ kn md -> @positive_inductive pc' Σ kn md) ->
    forall Σ, on_global_env (pc:=pc) P Σ -> on_global_env (pc:=pc') P Σ.
  Proof.
    intros link Σ [cu IH]. split; auto.
    revert cu IH; generalize (universes Σ) as univs, (retroknowledge Σ) as retro, (declarations Σ). clear Σ.
    induction g; intros; auto; [constructor|].
    depelim IH. constructor; auto.
    destruct o. constructor; auto.
    eapply (on_global_decl_criterion_transfer (pc:=pc) (pc':=pc')); [|exact on_global_decl_d0]. intros. now apply link.
  Qed.

  Lemma lookup_on_global_env {pc : PositivityCriterion} {P} {Σ : global_env} {c decl} :
    on_global_env P Σ ->
    lookup_env Σ c = Some decl ->
    ∑ Σ' : global_env_ext, on_global_env P Σ' × strictly_extends_decls Σ' Σ × on_global_decl P Σ' c decl.
  Proof.
    unfold on_global_env.
    destruct Σ as [univs Σ retro]; cbn. intros [cu ond].
    induction ond; cbn in * => //.
    destruct o. rename udecl0 into udecl.
    case: eqb_specT => [-> [= <-]| ne].
    - exists ({| universes := univs; declarations := Σ; retroknowledge := retro |}, udecl); cbn.
      split; try constructor; tas.
      split => //=. now exists [(kn, d)].
    - intros hl.
      specialize (IHond hl) as [[Σ' udecl'] [ong [[equ ext extretro] ond']]].
      exists (Σ', udecl'). cbn in equ |- *. subst univs. split; cbn; auto; try apply ong.
      split; cbn; auto. split; cbn; auto.
      cbn in ext. destruct ext as [Σ'' ->]. cbn in *.
      now exists ((kn, d) :: Σ'').
  Qed.


End GlobalMaps.

Module Type GlobalMapsSig (T: Term) (E: EnvironmentSig T) (TU : TermUtils T E) (ET: EnvTypingSig T E TU) (C: ConversionSig T E TU ET) (L: LookupSig T E).
  Include GlobalMaps T E TU ET C L.
End GlobalMapsSig.

Module Type ConversionParSig (T : Term) (E : EnvironmentSig T) (TU : TermUtils T E) (ET : EnvTypingSig T E TU).

  Import T E TU ET.

  (** The guard condition on recursive blocks is a parameter of the
      development, as [checker_flags]: the conversion and typing relations
      take an instance of it as a class argument. *)
  Parameter Inline guard_checker : Type.
  Existing Class guard_checker.

  Parameter Inline conv_gen : forall {cf : checker_flags} {gc : guard_checker}, (forall (Σ:global_env_ext) (Γ : context), term -> term -> Type) ->
    global_env_ext -> context -> term -> term -> term -> Type.

End ConversionParSig.

Module Type Typing (T : Term) (E : EnvironmentSig T) (TU : TermUtils T E) (ET : EnvTypingSig T E TU)
  (CT : ConversionSig T E TU ET) (CS : ConversionParSig T E TU ET).

  Import T E TU ET CT CS.

  Parameter Inline typing : forall `{checker_flags} {gc : guard_checker}, global_env_ext -> context -> term -> term -> Type.

  Notation " Σ ;;; Γ |- t : T " :=
    (typing Σ Γ t T) (at level 50, Γ, t, T at next level) : type_scope.

  Abbreviation wf_local Σ Γ := (All_local_env (lift_typing Σ) Γ).

End Typing.

Module DeclarationTyping (T : Term) (E : EnvironmentSig T) (TU : TermUtils T E)
  (ET : EnvTypingSig T E TU) (CT : ConversionSig T E TU ET)
  (CS : ConversionParSig T E TU ET) (Ty : Typing T E TU ET CT CS)
  (L : LookupSig T E) (GM : GlobalMapsSig T E TU ET CT L).

  Import T E L TU ET CT GM CS Ty.

  Definition isTypeRel `{checker_flags} {gc : guard_checker} (Σ : global_env_ext) (Γ : context) (t : term) (rel : relevance) :=
    on_type_rel (lift_typing typing) Σ Γ t rel.

  Definition isType `{checker_flags} {gc : guard_checker} (Σ : global_env_ext) (Γ : context) (t : term) :=
    on_type (lift_typing typing) Σ Γ t.

  Lemma isTypeRel_isType `{checker_flags} {gc : guard_checker} (Σ : global_env_ext) (Γ : context) (t : term) (r : relevance) : isTypeRel Σ Γ t r -> isType Σ Γ t.
  Proof. apply lift_sorting_forget_rel. Defined.

  Coercion isTypeRel_isType : isTypeRel >-> isType.

  (** This predicate enforces that there exists typing derivations for every typable term in env. *)

  Definition Forall_decls_typing {pc : PositivityCriterion} `{checker_flags}
            (P : global_env_ext -> context -> term -> term -> Type)
    := on_global_env (lift_typing P).

  (** *** Typing of local environments *)

  Definition type_local_decl `{checker_flags} {gc : guard_checker} Σ Γ (d : context_decl) :=
    match d.(decl_body) with
    | None => isType Σ Γ d.(decl_type)
    | Some body => Σ ;;; Γ |- body : d.(decl_type)
    end.

  (** ** Induction principle for typing up-to a global environment *)

  Lemma refine_type `{checker_flags} {gc : guard_checker} Σ Γ t T U : Σ ;;; Γ |- t : T -> T = U -> Σ ;;; Γ |- t : U.
  Proof. now intros Ht ->. Qed.

  Definition wf_local_rel `{checker_flags} {gc : guard_checker} Σ := All_local_rel (lift_typing1 (typing Σ)).

  (** Functoriality of global environment typing derivations + folding of the well-formed
    environment assumption. *)
  Lemma on_wf_global_env_impl_config {pc : PositivityCriterion} {cf1 : checker_flags} {gc : guard_checker} {Σ : global_env}
    {wfΣ : @on_global_env _ (lift_typing (@typing cf1 gc)) Σ} P Q :
    (forall Σ Γ j, @on_global_env _ (lift_typing (@typing cf1 gc)) Σ.1 ->
        @on_global_env _ (lift_typing P) Σ.1 ->
        @on_global_env _ (lift_typing Q) Σ.1 ->
        lift_typing P Σ Γ j -> lift_typing Q Σ Γ j) ->
    @on_global_env _ (lift_typing P) Σ -> @on_global_env _ (lift_typing Q) Σ.
  Proof.
    intros X [cu IH]. destruct wfΣ as [_ wfΣ]. split; auto.
    revert cu IH wfΣ; generalize (universes Σ) as univs, (retroknowledge Σ) as retro, (declarations Σ). clear Σ.
    induction g; intros; auto. constructor; auto.
    depelim IH. depelim wfΣ.
    specialize (IHg cu IH wfΣ).
    constructor; auto.
    destruct o. constructor; auto.
    eapply @on_global_decl_impl_only_config with (4 := on_global_decl_d0) => //.
    { intros. eapply X; cycle -1; tea; split; tea. }
    (* The environment a constructor is typed in is the one extended with the
       block's arities, and it is well-formed for the three predicates: the
       arities themselves are typed in the environment the block is declared
       in. *)
    intros mdecl Γ j -> wfP hP.
    pose proof (ond := on_global_decl_d _ _ _ _ _ _ o0).
    eapply X; [..|exact hP].
    all: rw /arities_env /on_global_env /=; split; auto.
    all: constructor; auto.
    all: constructor; cbn; auto.
    - eapply on_global_decl_arities_decl; [|exact ond]. auto.
    - eapply on_global_decl_arities_decl; [|exact on_global_decl_d0]. auto.
    - eapply on_global_decl_arities_decl; [|exact on_global_decl_d0].
      intros Γ' j' h. eapply X; [split; tea|split; tea|split; tea|exact h].
  Qed.

  Lemma on_wf_global_env_impl {pc : PositivityCriterion} `{checker_flags} {gc : guard_checker} {Σ : global_env} {wfΣ : on_global_env (lift_typing typing) Σ} P Q :
    (forall Σ Γ j, on_global_env (lift_typing typing) Σ.1 ->
        on_global_env (lift_typing P) Σ.1 ->
        on_global_env (lift_typing Q) Σ.1 ->
        lift_typing P Σ Γ j -> lift_typing Q Σ Γ j) ->
    on_global_env (lift_typing P) Σ -> on_global_env (lift_typing Q) Σ.
  Proof.
    unshelve eapply on_wf_global_env_impl_config; eauto; reflexivity.
  Qed.

  Section Properties.
    Context {pc : PositivityCriterion}.
    Context {P: global_env_ext -> context -> judgment -> Type}.

  Let wf := on_global_env P.

  Lemma declared_constant_from_gen {Σ kn cdecl} :
    declared_constant_gen (lookup_env Σ) kn cdecl ->
    declared_constant Σ kn cdecl.
  Proof using Type.
    intro H. eapply lookup_global_Some_if_In.
    red in H. unfold lookup_env in H.
    apply lookup_constant_declared_gen => //.
    unfold lookup_constant_gen. now rw H.
  Qed.

  Lemma declared_constant_to_gen {Σ kn cdecl}
  {wfΣ : wf Σ} :
  declared_constant Σ kn cdecl ->
  declared_constant_gen (lookup_env Σ) kn cdecl.
  Proof using P pc.
    intro H; eapply lookup_global_Some_iff_In_NoDup in H.
    - apply lookup_constant_declared_gen => //.
      unfold lookup_constant_gen, lookup_env.
      destruct (lookup_global _ _) => //.
      destruct g => //. now inversion H.
    - destruct wfΣ; now eapply NoDup_on_global_decls.
  Qed.

  Lemma declared_minductive_to_gen {Σ ind mdecl}
   {wfΣ : wf Σ} :
    declared_minductive Σ ind mdecl ->
    declared_minductive_gen (lookup_env Σ) ind mdecl.
  Proof using P pc.
    intro H; eapply lookup_global_Some_iff_In_NoDup in H.
    - apply lookup_minductive_declared_gen => //.
      unfold lookup_minductive_gen, lookup_env.
      destruct (lookup_global _ _) => //.
      destruct g => //. now inversion H.
    - destruct wfΣ; now eapply NoDup_on_global_decls.
  Qed.

  Lemma declared_minductive_from_gen {Σ ind mdecl} :
    declared_minductive_gen (lookup_env Σ) ind mdecl ->
    declared_minductive Σ ind mdecl.
  Proof using Type.
    intro H; eapply lookup_global_Some_if_In.
    apply lookup_minductive_declared_gen => //.
    apply declared_minductive_lookup_gen in H => //.
  Qed.

  Lemma declared_inductive_to_gen {Σ ind mdecl idecl}
  {wfΣ : wf Σ} :
    declared_inductive Σ ind mdecl idecl ->
    declared_inductive_gen (lookup_env Σ) ind mdecl idecl.
  Proof using P pc.
    intros []; split => //.
    eapply declared_minductive_to_gen; eauto.
    Unshelve. all:eauto.
  Qed.

  Lemma declared_inductive_from_gen {Σ ind mdecl idecl}:
    declared_inductive_gen (lookup_env Σ) ind mdecl idecl ->
    declared_inductive Σ ind mdecl idecl.
  Proof using Type.
    intros []; split => //.
    eapply declared_minductive_from_gen; eauto.
  Qed.

  Lemma declared_constructor_to_gen {Σ id mdecl idecl cdecl}
    {wfΣ : wf Σ} :
    declared_constructor Σ id mdecl idecl cdecl ->
    declared_constructor_gen (lookup_env Σ) id mdecl idecl cdecl.
  Proof using P pc.
    intros []; split => //.
    eapply declared_inductive_to_gen; eauto.
    Unshelve. all:eauto.
  Qed.

  Lemma declared_constructor_from_gen {Σ id mdecl idecl cdecl} :
    declared_constructor_gen (lookup_env Σ) id mdecl idecl cdecl ->
    declared_constructor Σ id mdecl idecl cdecl.
  Proof using Type.
    intros []; split => //.
    eapply declared_inductive_from_gen; eauto.
  Qed.

  Lemma declared_projection_to_gen {Σ p mdecl idecl cdecl pdecl}
    {wfΣ : wf Σ} :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    declared_projection_gen (lookup_env Σ) p mdecl idecl cdecl pdecl.
  Proof using P pc.
    intros [? []]. split => //.
    eapply declared_constructor_to_gen; eauto.
    Unshelve. all:eauto.
  Qed.

  Lemma declared_projection_from_gen {Σ p mdecl idecl cdecl pdecl} :
    declared_projection_gen (lookup_env Σ) p mdecl idecl cdecl pdecl ->
    declared_projection Σ p mdecl idecl cdecl pdecl.
  Proof using Type.
    intros [? []]. split => //.
    eapply declared_constructor_from_gen; eauto.
  Qed.
  End Properties.
End DeclarationTyping.

Module Type DeclarationTypingSig (T : Term) (E : EnvironmentSig T) (TU : TermUtils T E)
       (ET : EnvTypingSig T E TU) (CT : ConversionSig T E TU ET)
       (CS : ConversionParSig T E TU ET) (Ty : Typing T E TU ET CT CS)
       (L : LookupSig T E) (GM : GlobalMapsSig T E TU ET CT L).
  Include DeclarationTyping T E TU ET CT CS Ty L GM.
End DeclarationTypingSig.
