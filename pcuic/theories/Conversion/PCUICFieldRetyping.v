(* Distributed under the terms of the MIT license. *)
(** Retyping the fields of a constructor of a cumulative block.

    Two nodes of a movable cumulative block have arguments related entry by
    entry ([args_chain], TO_REVIEW note 128): a parameter that is a type is
    related by a [Chain] only.  A constructor built at one node is read at
    the other one ([conv_Construct_irr], TO_REVIEW note 129), which asks for
    the walk of its fields along the telescope of the other node.  That walk
    is proved here for the field types of a grammar ([field_ok]): a
    parameter that is a type, the block's own type at its parameters, and
    a type that mentions neither a parameter nor a universe of the block. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosed PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICIndCommutation PCUICIndMovable
  PCUICChainCollapse PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICContextSubst PCUICCtxInst PCUICCaseInstantiation PCUICSigmaCalculus.
From Stdlib Require Import ssreflect ssrbool.

Import TypingCertificates.

Set Default Goal Selector "!".

Lemma firstn_S_nth {A} (l : list A) n x :
  nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof.
  induction l as [|a l ih] in n |- *; destruct n; cbn; try discriminate.
  - intros [= ->]. reflexivity.
  - intro h. now rewrite (ih _ h).
Qed.

Lemma is_rels_subst k n : forall args fs ps,
  is_rels k n args = true -> #|fs| = k -> n <= #|ps| ->
  map (subst0 (fs ++ ps)) args = List.rev (firstn n ps).
Proof.
  induction n as [|n ih]; intros [|a args] fs ps h hk hn; cbn in h; try discriminate.
  - reflexivity.
  - destruct a; try discriminate.
  - destruct a; try discriminate.
    apply andb_true_iff in h as [hj h]. apply Nat.eqb_eq in hj. subst n0.
    destruct (nth_error ps n) as [x|] eqn:ex;
      [|apply nth_error_None in ex; lia].
    cbn [map]. rewrite (ih _ fs ps h hk ltac:(lia)).
    rewrite (subst0_rel_nth (fs ++ ps) (k + n) x).
    { rewrite nth_error_app_ge; [lia|].
      replace (k + n - #|fs|) with n by lia. exact ex. }
    rewrite (firstn_S_nth _ _ _ ex) rev_app_distr. reflexivity.
Qed.

Lemma is_rels_instance u k n : forall args,
  is_rels k n args = true -> map (subst_instance u) args = args.
Proof.
  induction n as [|n ih]; intros [|a args] h; cbn in h; try discriminate.
  - reflexivity.
  - destruct a; discriminate.
  - destruct a; try discriminate.
    apply andb_true_iff in h as [_ h]. cbn [map]. now rewrite (ih _ h).
Qed.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section FieldRetyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma rev_firstn_nth (pars idx : list term) n m j : #|pars| = n -> m + 1 + j < n ->
  nth j (List.rev (firstn (n - S m) (pars ++ idx)) ++ []) (tRel 0)
  = nth (m + 1 + j) (List.rev pars) (tRel 0).
Proof.
  intros hl hlt. rewrite app_nil_r firstn_app.
  replace (n - S m - #|pars|) with 0 by lia. rewrite firstn_O app_nil_r.
  rewrite -{2}(firstn_skipn (n - S m) pars) rev_app_distr.
  rewrite app_nth2; rewrite List.length_rev length_skipn; [lia|].
  f_equal. lia.
Qed.

(** The substitution a walk over a telescope with no let produces. *)
Lemma make_context_subst_no_let : forall (Δ : context) args s0 s,
  context_assumptions Δ = #|Δ| ->
  make_context_subst Δ args s0 = Some s -> s = List.rev args ++ s0.
Proof.
  induction Δ as [|[na [b|] ty sd] Δ ih]; intros args s0 s hl; cbn.
  - destruct args; [|discriminate]. intro h. injection h as <-. reflexivity.
  - cbn in hl. pose proof (context_assumptions_length_bound Δ). lia.
  - cbn in hl. destruct args as [|a args]; [discriminate|]. intro h.
    rewrite (ih _ _ _ ltac:(lia) h). cbn. rewrite -app_assoc. reflexivity.
Qed.

(** A conversion read at any type of its left side. *)
Definition rconv Γ (t t' : term) : Type :=
  forall A, typing Σ Γ t A -> convSpec0 typing Σ Γ t t' A.

Lemma rconv_sym {Γ t t' T} : rconv Γ t t' -> typing Σ Γ t T -> rconv Γ t' t.
Proof.
  intros h ht A hA.
  exact (conversion_retype wfΣ (conv_Sym typing Σ Γ _ _ _ (h T ht)) hA).
Qed.

Lemma rconv_trans {Γ t t' t''} : rconv Γ t t' -> rconv Γ t' t'' -> rconv Γ t t''.
Proof.
  intros h h' A hA. pose proof (h A hA) as c.
  exact (conv_trans wfΣ c (h' A (conv_typing wfΣ _ _ _ _ c).2)).
Qed.

Lemma no_let_assumption_context (Δ : context) :
  context_assumptions Δ = #|Δ| -> assumption_context Δ.
Proof.
  induction Δ as [|[na [b|] ty sd] Δ ih]; cbn; intro h.
  - constructor.
  - pose proof (context_assumptions_length_bound Δ). lia.
  - constructor. apply ih. lia.
Qed.

(** The indices of a constructor's conclusion, with the telescope's lets
    expanded: no let in a movable telescope, so they are the declared indices
    under the substitution the arguments make. *)
Lemma cstr_node_indices_no_let i mdecl cdecl u (pars fields : list term) :
  context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)| ->
  context_assumptions cdecl.(cstr_args) = #|cdecl.(cstr_args)| ->
  cstr_node_indices i mdecl cdecl u (pars ++ fields)
  = map (fun t => subst0 (List.rev fields ++ List.rev pars) t@[u]) cdecl.(cstr_indices).
Proof.
  intros hp ha. unfold cstr_node_indices.
  change (subst_instance u cdecl.(cstr_indices))
    with (map (subst_instance u) cdecl.(cstr_indices)).
  rewrite map_map rev_app_distr. apply map_ext. intro t.
  rewrite expand_lets_assumption_context; [|reflexivity].
  apply no_let_assumption_context. unfold cstr_telescope.
  rewrite context_assumptions_app !context_assumptions_subst_instance hp ha. now len.
Qed.

End FieldRetyping.
End AbstractPositivity.

