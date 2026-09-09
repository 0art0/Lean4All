(* Distributed under the terms of the MIT license. *)
(** * The [type_Construct] case of validity.

    [PCUICValidity.v] parks five of the sixteen typing rules behind the
    hypothesis [validity_global], exactly the rules whose conclusion type is
    read off a global declaration.  This file closes one of them,

      [validity_Construct : wf_local Σ Γ ->
                            declared_constructor Σ (ind, i) mdecl idecl cdecl ->
                            consistent_instance_ext Σ (ind_universes mdecl) u ->
                            isType Σ Γ (type_of_constructor mdecl cdecl (ind, i) u)].

    Upstream this is the [type_Construct] case of [PCUICValidity.validity], and
    the corollary [PCUICInductiveInversion.declared_constructor_valid_ty].  The
    argument is the same one, and it needs nothing from the deleted files:

    - [on_declared_constructor] gives [on_constructor], whose [on_ctype] types
      [cstr_type cdecl] in [arities_context (ind_bodies mdecl)] and in the
      environment [(Σ.1, ind_universes mdecl)];
    - [typing_subst_instance_decl] of [Typing/PCUICUnivSubstitutionTyp.v] moves
      that to [Σ] at the instance [u] (upstream packages this as
      [PCUICContexts.instantiate_minductive], a file not on this branch, so it
      is reproved here as [instantiate_minductive]);
    - [substitution] of [PCUICSubstitution.v] then substitutes the inductive
      definitions for the arities context, which is exactly what
      [type_of_constructor] does, along a [subslet] for [inds];
    - [weaken_ctx] of [Typing/PCUICWeakeningTyp.v] moves the result from the
      empty context to [Γ].

    The [subslet] for [inds] is upstream's [PCUICArities.subslet_inds], another
    file not on this branch.  It is reproved here (section 1) in a slightly
    different way: upstream reads the typing of each [tInd] off
    [on_declared_minductive], whereas [type_Ind] gives it directly from the
    declaration, so no inductive-goodness data is needed at all.

    This file has to sit after [Typing/PCUICUnivSubstitutionTyp.v] in the build
    order, which is well after [PCUICValidity.v]; the parent statement is
    assembled elsewhere.

    Nothing here is admitted and this file declares no axiom. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv
     PCUICWeakeningEnv PCUICWeakeningEnvTyp
     PCUICClosed PCUICClosedTyp
     PCUICWeakeningTyp PCUICSubslet PCUICSubstitution
     PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Set Default Goal Selector "!".

(* ========================================================================== *)
(** * 1. The substitution of the inductive definitions for the arities        *)
(* ========================================================================== *)

(** [inds] only depends on its list argument through its length, and the
    induction below peels one body at a time off the right, so it is convenient
    to have the length as a separate argument. *)
Definition inds_gen (mind : kername) (u : Instance.t) (n : nat) : list term :=
  (fix aux n := match n with
                | 0 => []
                | S n => tInd (mkInd mind n) u :: aux n
                end) n.

Lemma inds_inds_gen mind u l : inds mind u l = inds_gen mind u #|l|.
Proof. reflexivity. Qed.

Lemma inds_gen_S mind u n :
  inds_gen mind u (S n) = tInd (mkInd mind n) u :: inds_gen mind u n.
Proof. reflexivity. Qed.

(** [arities_context] is a [rev_map], so appending one body on the right of the
    list of bodies conses one declaration on the left of the context. *)
Lemma arities_context_app_one l x :
  arities_context (l ++ [x]) =
  arities_context l ,, vass (mkBindAnn (nNamed x.(ind_name)) rel_of_Type) x.(ind_type).
Proof.
  unfold arities_context. rewrite !rev_map_spec map_app rev_app_distr. reflexivity.
Qed.

Section SubsletInds.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The generic form: any list of bodies whose [tInd]s are well typed at their
    own [ind_type] gives a [subslet].  Note that the typings asked for here are
    the ones [type_Ind] produces, so no [on_inductive] data is consumed. *)
Lemma subslet_inds_gen {mind u} (l : list one_inductive_body) :
  (forall n x, nth_error l n = Some x ->
               Σ ;;; [] |- tInd (mkInd mind n) u : (ind_type x)@[u]) ->
  subslet Σ [] (inds_gen mind u #|l|) (subst_instance u (arities_context l)).
Proof using wfΣ.
  induction l as [|x l IH] using rev_ind; intros hl.
  - constructor.
  - rewrite length_app Nat.add_1_r inds_gen_S arities_context_app_one.
    (* [subst_instance] of a context is a map, so it commutes with the cons *)
    cbn [subst_instance subst_instance_context map_context map List.map snoc].
    constructor.
    + apply IH. intros n y hn.
      apply hl. now apply nth_error_app_left.
    + (* the head: [tInd] at the last body, whose type is closed, so the
         substitution under it does nothing *)
      assert (hx : nth_error (l ++ [x]) #|l| = Some x).
      { rewrite nth_error_app_ge // Nat.sub_diag //. }
      specialize (hl _ _ hx).
      rewrite subst_closedn //.
      exact (@type_closed cf Σ wfΣ [] _ _ hl).
Qed.

(** Upstream's [PCUICArities.subslet_inds]. *)
Lemma subslet_inds {ind u mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  subslet Σ [] (inds (inductive_mind ind) u (ind_bodies mdecl))
    (subst_instance u (arities_context (ind_bodies mdecl))).
Proof using wfΣ.
  intros isdecl cu.
  rewrite inds_inds_gen. apply subslet_inds_gen.
  intros n x hn.
  eapply (type_Ind _ _ (mkInd (inductive_mind ind) n) u mdecl x).
  - constructor.
  - split; [apply isdecl|exact hn].
  - exact cu.
Qed.

End SubsletInds.

(* ========================================================================== *)
(** * 2. Instantiating a judgement of the inductive's own environment         *)
(* ========================================================================== *)

(** Upstream's [PCUICContexts.instantiate_minductive]. *)
Lemma instantiate_minductive {cf} {Σ : global_env_ext} {wfΣ : wf Σ}
  {mind mdecl u Γ t T} :
  declared_minductive Σ mind mdecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  (Σ.1, ind_universes mdecl) ;;; Γ |- t : T ->
  Σ ;;; Γ@[u] |- t@[u] : T@[u].
Proof.
  intros isdecl cu ht.
  unshelve eapply declared_minductive_to_gen in isdecl; tea.
  eapply (typing_subst_instance_decl _ _ _ _ _ (InductiveDecl mdecl)); tea.
Qed.

(* ========================================================================== *)
(** * 3. Validity for [type_Construct]                                        *)
(* ========================================================================== *)

Lemma validity_Construct {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {Γ ind i u mdecl idecl cdecl} :
  wf_local Σ Γ ->
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  isType Σ Γ (type_of_constructor mdecl cdecl (ind, i) u).
Proof.
  intros wfΓ isdecl cu.
  destruct (on_declared_constructor isdecl) as [[oni oib] [cs [declc onc]]].
  unfold type_of_constructor. cbn [fst].
  pose proof (on_ctype onc) as Hc.
  apply isTypeRel_isType in Hc.
  eapply lift_typing_fu_impl with (f := fun t => subst0 _ t@[u])
    (fu := subst_instance_sort u) (1 := Hc) => //=.
  2: intros ?; now eapply relevance_subst_opt.
  intros t T Hs.
  eapply (instantiate_minductive (mind := inductive_mind ind) (mdecl := mdecl)) in Hs;
    [|apply isdecl|exact cu].
  eapply (weaken_ctx (Γ := []) Γ); [exact wfΓ|].
  eapply (substitution (Γ := []) (Γ' := (arities_context (ind_bodies mdecl))@[u])
                       (s := inds (inductive_mind ind) u (ind_bodies mdecl)) (Δ := [])).
  - eapply subslet_inds; [apply isdecl|exact cu].
  - now rewrite app_context_nil_l.
Qed.
