(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEquality PCUICCumulativitySpec PCUICTyping
  PCUICOpenStatementsCore PCUICWfUniverses
  PCUICUnivSubst
  PCUICWeakeningEnvTyp PCUICWeakeningTyp PCUICSubstitution
  PCUICContextConversionTyp PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp
  PCUICLiftSubst PCUICOnFreeVars PCUICOnFreeVarsSpec PCUICClosed PCUICClosedTyp
  PCUICUnivInstanceCongr PCUICReduction PCUICValidity
  PCUICAbstractInstance PCUICValidityCtor PCUICValidityDecl
  PCUICIndSpine PCUICValidityFull PCUICIotaTyping PCUICSubstCongr.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Derive Signature for typing.

(** Presupposition of typed conversion: both subjects inhabit the comparison's
   type. Global well-formedness is necessary for delta reduction;
   [cumul_typing_gaps] lists the remaining retyping dependencies. The proof
   treats both comparison tags uniformly. Longer notes:
   [proof-commentary.md#pcuiccumultyping]. *)

Lemma wf_sort_super {cf : checker_flags} (Σ : global_env_ext) s :
  wf_sort Σ s -> wf_sort Σ (Sort.super s).
Proof.
  destruct s as [|u].
  - intros _ l hl.
    apply LevelExprSet.singleton_spec in hl. subst l.
    apply global_ext_levels_InSet.
  - intros hu l hl.
    unfold Universe.succ in hl.
    apply (proj1 (Universe.map_spec _ _ _)) in hl as [l' [hl' ->]].
    cbn. now apply hu.
Qed.

Lemma compare_sort_leq_sort {cf : checker_flags} (Σ : global_env_ext) pb s s' :
  compare_sort Σ pb s s' -> leq_sort Σ s s'.
Proof.
  destruct pb; cbn; [|trivial].
  destruct s as [|u], s' as [|u']; cbn; try trivial.
  apply eq_universe_leq_universe.
Qed.

Lemma compare_sort_super {cf : checker_flags} (Σ : global_env_ext) s s' :
  compare_sort Σ Conv s s' -> compare_sort Σ Conv (Sort.super s) (Sort.super s').
Proof.
  apply cmp_sort_super.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** What universe substitution supplies to the two constant cases.

    The chain cases 25 ([cumul_delta]) and 8 ([cumul_Const]) need:
    [on_declared_constant] (global-environment weakening, PCUICWeakeningEnvTyp)
    puts the declaration's own typing at [Σ.1] with the declaration's
    universes, [typing_subst_instance_decl] instantiates it at the rule's
    instance, and [weaken_ctx] (PCUICWeakeningTyp) moves it from [[]] to [Γ].
    The two lemmas below are that chain, once for the body and once for the
    type.                                                                     *)
(* ------------------------------------------------------------------------ *)

(** Only [type_Const] and [type_Cumul] can conclude at a [tConst] subject, so
    the universe instance's consistency is read off the derivation by a plain
    induction.  [cumul_delta] and [cumul_Const] both need it and neither
    carries it: their [typing] premise is all there is. *)
Lemma inversion_Const_consistent {cf : checker_flags} {Σ : global_env_ext} {Γ c u T} :
  Σ ;;; Γ |- tConst c u : T ->
  ∑ decl, declared_constant Σ c decl
        × consistent_instance_ext Σ decl.(cst_universes) u.
Proof.
  intros H. depind H.
  - exists decl. split; assumption.
  - exact IHtyping1.
Qed.

(** Pushing a universe instance through [type_of_constructor].  The [inds]
    substitution is a list of bare [tInd]s, so instantiating it is the same as
    instantiating its instance argument ([subst_instance_inds]), and
    [subst_instance_two] composes the two instances on the constructor's own
    type.  This is [type_Construct]'s computation in
    [Typing/PCUICUnivSubstitutionTyp.v], isolated. *)
Lemma subst_instance_type_of_constructor {mdecl cdecl c u v} :
  (type_of_constructor mdecl cdecl c u)@[v]
  = type_of_constructor mdecl cdecl c u@[v].
Proof.
  unfold type_of_constructor; cbn.
  now rewrite subst_instance_subst subst_instance_two
    [(inds _ _ _)@[v]]subst_instance_inds.
Qed.

Lemma declared_constant_lookup {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {c decl} :
  declared_constant Σ c decl -> lookup_env Σ.1 c = Some (ConstantDecl decl).
Proof.
  intro isdecl. unshelve eapply declared_constant_to_gen in isdecl; tea.
Qed.

Lemma declared_constant_body_typing {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {Γ c decl body u} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  decl.(cst_body) = Some body ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  Σ ;;; Γ |- body@[u] : decl.(cst_type)@[u].
Proof.
  intros wfΓ isdecl hbody cu.
  pose proof (on_declared_constant wfΣ isdecl) as ond.
  unfold on_constant_decl in ond. rewrite hbody in ond.
  pose proof (unlift_TermTyp ond) as hb. cbn in hb.
  eapply (weaken_ctx (Γ := []) Γ wfΓ).
  eapply (typing_subst_instance_decl Σ [] body decl.(cst_type) c
            (ConstantDecl decl) u).
  - exact wfΣ.
  - exact (declared_constant_lookup (wfΣ := wfΣ) isdecl).
  - exact hb.
  - exact cu.
Qed.

(** The [type_Cumul] premise of case 8.  Nothing else in that case depends on
    the constant's body, so this is exactly the part of it that universe
    substitution supplies. *)
Lemma declared_constant_type_typing {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {Γ c decl u} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  ∑ s, Σ ;;; Γ |- decl.(cst_type)@[u] : tSort s.
Proof.
  intros wfΓ isdecl cu.
  pose proof (on_declared_constant wfΣ isdecl) as ond.
  destruct ond as (_ & s & hs & _). cbn in hs.
  exists s@[u].
  eapply (weaken_ctx (Γ := []) Γ wfΓ).
  exact (typing_subst_instance_decl Σ [] decl.(cst_type) (tSort s) c
           (ConstantDecl decl) u wfΣ
           (declared_constant_lookup (wfΣ := wfΣ) isdecl) hs cu).
Qed.

(** Weakening a conversion between CLOSED terms out of the empty context.
    [weaken_ctx] does this for typing; the conversion analogue needs the
    openness facts, which [cumulSpec0_is_open] reads off the derivation. *)
Lemma closed_of_is_open_nil {t} : is_open_term ([] : context) t -> closed t.
Proof. unfold is_open_term. cbn. now rewrite closed_on_free_vars_none. Qed.

Lemma weaken_ctx_cumulSpec0 {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ} {pb M N A} Δ :
  wf_local Σ Δ ->
  @cumulSpec0 cf typing Σ [] pb M N A ->
  @cumulSpec0 cf typing Σ Δ pb M N A.
Proof.
  intros wfΔ h.
  destruct (cumulSpec0_is_open (Γ := []) eq_refl h) as (hM & hN & hA).
  epose proof (X := weakening_cumulSpec0 (Σ := Σ) (Γ := []) (Γ' := [])
                      (Γ'' := Δ) (pb := pb) (M := M) (N := N) (A := A)).
  rewrite !app_context_nil_l in X.
  forward X by exact wfΔ.
  forward X by reflexivity.
  specialize (X h). cbn in X.
  rewrite (lift_closed #|Δ| 0 M (closed_of_is_open_nil hM)) in X.
  rewrite (lift_closed #|Δ| 0 N (closed_of_is_open_nil hN)) in X.
  rewrite (lift_closed #|Δ| 0 A (closed_of_is_open_nil hA)) in X.
  exact X.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** Typing obligations for [cumulSpec0_typing].

    [PCUICNormalCumulTyping] supplies four fields from deep normalization;
    this generic interface also serves clients without that assumption. *)
(* ------------------------------------------------------------------------ *)

Record cumul_typing_gaps {cf : checker_flags} (Σ : global_env_ext) : Type := {

  (** Reduct typing uses the constructor-spine fields through
     [PCUICIotaTyping]. Sorting needed by the local congruence and reduction
     cases is carried by their rules; validity is not a record field. *)
  gaps_branch_spine : branch_spine_subst_stmt Σ ;
  gaps_iota_irrel_spine : iota_irrel_rhs_stmt Σ ;
  gaps_fix_rhs : FixRhsStatement Σ ;
  gaps_cofix_case_rhs : CoFixCaseRhsStatement Σ ;
  gaps_cofix_proj_rhs : CoFixProjRhsStatement Σ ;
  gaps_proj_arg : proj_arg_typing_stmt Σ ;

  (** Projection substitution congruence can be supplied by
     [conv_subst_proj_of_ind_params]. One-hole congruence is already a
     theorem and is applied directly in the application case. *)
  gaps_conv_subst_proj : ConvSubstProjStatement Σ ;

  (** (G8) Case 13 ([cumul_Case], right). *)
  gaps_Case_right : CaseRightStatement Σ
}.

Arguments gaps_branch_spine {cf Σ} _.
Arguments gaps_iota_irrel_spine {cf Σ} _.
Arguments gaps_fix_rhs {cf Σ} _.
Arguments gaps_cofix_case_rhs {cf Σ} _.
Arguments gaps_cofix_proj_rhs {cf Σ} _.
Arguments gaps_proj_arg {cf Σ} _.
Arguments gaps_conv_subst_proj {cf Σ} _.
Arguments gaps_Case_right {cf Σ} _.

(* ------------------------------------------------------------------------ *)
(** ** The workhorse.                                                        *)
(* ------------------------------------------------------------------------ *)

Lemma cumulSpec0_typing_of_gaps {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ)
  (gaps : cumul_typing_gaps Σ)
  Γ pb t u A :
  @cumulSpec0 cf typing Σ Γ pb t u A -> (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).
Proof.
  revert Γ pb t u A.
  apply (cumulSpec0_ind_all typing Σ
           (fun Γ pb t u A => (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A))).

  (* --- 1. cumul_Trans ---------------------------------------------------- *)
  - intros Γ pb t u v A hcl _ [ht _] _ [_ hv]. exact (ht, hv).

  (* --- 2. cumul_Sym ------------------------------------------------------ *)
  - intros Γ pb t u A _ [ht hu]. exact (hu, ht).

  (* --- 3. cumul_Refl ----------------------------------------------------- *)
  - intros Γ pb t A ht. exact (ht, ht).

  (* --- 4. cumul_Cumul ---------------------------------------------------- *)
  - intros Γ pb t u A B s _ [ht hu] hB hAB _.
    (* the rule's premises are literally [type_Cumul]'s last two, and the IH
       types both sides at [A]; so each half is one [type_Cumul] step. *)
    exact (type_Cumul Σ Γ t A B s ht hB hAB,
           type_Cumul Σ Γ u A B s hu hB hAB).

  (* --- 5. cumul_Ind ------------------------------------------------------ *)
  (* Both halves are [type_Ind], the second one followed by [type_Cumul]: the
     rule carries no argument spine, so the right-hand side is a bare head
     whose type the declaration assigns outright.  This is exactly how case 8
     ([cumul_Const]) closes. *)
  - intros Γ pb i ui ui' mdecl idecl wfl hdecl hcons hcons' hui.
    split.
    + exact (type_Ind Σ Γ i ui mdecl idecl wfl hdecl hcons).
    + pose proof (on_declared_inductive hdecl) as [_ oib].
      destruct (onArity oib) as (_ & s0 & hs0 & _). cbn in hs0.
      pose proof (look := declared_minductive_lookup_env (wfΣ := wfΣ) (proj1 hdecl)).
      eapply (type_Cumul Σ Γ _ (idecl.(ind_type)@[ui']) _ s0@[ui]).
      * exact (type_Ind Σ Γ i ui' mdecl idecl wfl hdecl hcons').
      * (* the declared arity, instantiated and weakened; [validity_Ind] of
           PCUICValidityDecl.v is this same chain *)
        eapply (weaken_ctx (Γ := []) Γ wfl).
        exact (typing_subst_instance_decl Σ [] idecl.(ind_type) (tSort s0)
                 (inductive_mind i) (InductiveDecl mdecl) ui wfΣ look hs0 hcons).
      * (* the typed universe-instance congruence at the declaration's own
           universes, read from [ui] to [ui'] so that its type index is
           already [tSort s0@[ui]], then reversed by [cumul_Sym]. *)
        eapply (weaken_ctx_cumulSpec0 (Σ := Σ) Γ wfl).
        eapply cumul_Sym.
        exact (typing_univ_instance_congr_decl Σ [] idecl.(ind_type) (tSort s0)
                 (inductive_mind i) (InductiveDecl mdecl) ui ui'
                 wfΣ look hs0 hcons hcons' hui).

  (* --- 6. cumul_Construct ------------------------------------------------ *)
  (* Same shape as case 5, with one extra step.  [type_of_constructor] is not
     a field of the declaration but a substitution into one, so the derivation
     that types it at the declaration's own universes is [validity_Construct]
     of PCUICValidityCtor.v rather than a projection.  It is taken at the
     ABSTRACT instance [uabs mdecl], because [typing_univ_instance_congr_decl]
     wants a subject typed under [ind_universes mdecl] and then instantiates
     it; [subst_instance_id_mdecl] says the abstract instance composed with a
     consistent [v] is [v], and [subst_instance_type_of_constructor] pushes
     the outer instance inside.  So both [ui] and [ui'] are reached from the
     one derivation. *)
  - intros Γ pb i k ui ui' mdecl idecl cdecl wfl hdecl hcons hcons' hui.
    split.
    + exact (type_Construct Σ Γ i k ui mdecl idecl cdecl wfl hdecl hcons).
    + pose proof (declm := proj1 (proj1 hdecl)).
      pose proof (look := declared_minductive_lookup_env (wfΣ := wfΣ) declm).
      assert (hua : consistent_instance_ext (Σ.1, ind_universes mdecl)
                      (ind_universes mdecl) (uabs mdecl))
        by exact (abstract_instance_consistent _ _ declm).
      destruct (validity_Construct (Σ := (Σ.1, ind_universes mdecl)) (Γ := [])
                  localenv_nil hdecl hua) as (_ & s0 & hs0 & _).
      cbn in hs0.
      assert (eui : (type_of_constructor mdecl cdecl (i, k) (uabs mdecl))@[ui]
                    = type_of_constructor mdecl cdecl (i, k) ui).
      { rewrite subst_instance_type_of_constructor. f_equal.
        exact (subst_instance_id_mdecl Σ ui mdecl hcons). }
      assert (eui' : (type_of_constructor mdecl cdecl (i, k) (uabs mdecl))@[ui']
                     = type_of_constructor mdecl cdecl (i, k) ui').
      { rewrite subst_instance_type_of_constructor. f_equal.
        exact (subst_instance_id_mdecl Σ ui' mdecl hcons'). }
      eapply (type_Cumul Σ Γ _ (type_of_constructor mdecl cdecl (i, k) ui') _
                s0@[ui]).
      * exact (type_Construct Σ Γ i k ui' mdecl idecl cdecl wfl hdecl hcons').
      * eapply (weaken_ctx (Γ := []) Γ wfl).
        pose proof (h := typing_subst_instance_decl Σ []
                           (type_of_constructor mdecl cdecl (i, k) (uabs mdecl))
                           (tSort s0) (inductive_mind i) (InductiveDecl mdecl)
                           ui wfΣ look hs0 hcons).
        rewrite eui in h. exact h.
      * eapply (weaken_ctx_cumulSpec0 (Σ := Σ) Γ wfl).
        eapply cumul_Sym.
        pose proof (h := typing_univ_instance_congr_decl Σ []
                           (type_of_constructor mdecl cdecl (i, k) (uabs mdecl))
                           (tSort s0) (inductive_mind i) (InductiveDecl mdecl)
                           ui ui' wfΣ look hs0 hcons hcons' hui).
        rewrite eui in h. rewrite eui' in h. exact h.

  (* --- 7. cumul_Sort ----------------------------------------------------- *)
  - intros Γ pb s s' wfl ws ws' hs.
    split.
    + (* [tSort s : tSort (Sort.super s)] by [type_Sort], then [type_Cumul]
         through [cumul_Sort] at the two super-sorts. *)
      eapply type_Cumul with (A := tSort (Sort.super s))
                             (s := Sort.super (Sort.super s')).
      * exact (type_Sort Σ Γ s wfl ws).
      * exact (type_Sort Σ Γ (Sort.super s') wfl (wf_sort_super Σ s' ws')).
      * exact (cumul_Sort typing Σ Γ _ (Sort.super s) (Sort.super s')
                 wfl (wf_sort_super Σ s ws) (wf_sort_super Σ s' ws')
                 (compare_sort_super Σ s s' hs)).
    + exact (type_Sort Σ Γ s' wfl ws').

  (* --- 8. cumul_Const ---------------------------------------------------- *)
  - intros Γ pb c decl ui ui' wfl hdecl hcons hcons' hui.
    split.
    + exact (type_Const Σ Γ c ui decl wfl hdecl hcons).
    + (* Type the right constant at its own universe instance, then use
   universe-instance congruence and [type_Cumul] to reach the left instance's
   declared type. *)
      pose proof (ond := on_declared_constant wfΣ hdecl).
      destruct ond as (_ & s0 & hs0 & _). cbn in hs0.
      pose proof (look := declared_constant_lookup (wfΣ := wfΣ) hdecl).
      eapply (type_Cumul Σ Γ _ (decl.(cst_type)@[ui']) _ s0@[ui]).
      * exact (type_Const Σ Γ c ui' decl wfl hdecl hcons').
      * eapply (weaken_ctx (Γ := []) Γ wfl).
        exact (typing_subst_instance_decl Σ [] decl.(cst_type) (tSort s0) c
                 (ConstantDecl decl) ui wfΣ look hs0 hcons).
      * (* The typed universe-instance congruence, at the declaration's own
           universes and in the empty context, weakened to [Γ].  Read from
           [ui] to [ui'] so that its type index is already [tSort s0@[ui]],
           then reversed by [cumul_Sym], which also moves [Conv] to [pb]. *)
        eapply (weaken_ctx_cumulSpec0 (Σ := Σ) Γ wfl).
        eapply cumul_Sym.
        exact (typing_univ_instance_congr_decl Σ [] decl.(cst_type) (tSort s0)
                 c (ConstantDecl decl) ui ui' wfΣ look hs0
                 hcons hcons' hui).

  (* --- 9. cumul_App ------------------------------------------------------ *)
  - intros Γ pb t t' u u' na A B s hProd _ [ht ht'] hcvu [hu hu'].
    split.
    + (* the rule carries [type_App]'s own paranoid premise
         [Σ ;;; Γ |- tProd na A B : tSort s], which is what validity would
         otherwise have to supply.  The two IHs give the remaining two
         premises, so [type_App] applies directly. *)
      exact (type_App Σ Γ t na A B s u hProd ht hu).
    + (* The right application has type [B{0:=u'}]. One-hole substitution
   congruence relates it to [B{0:=u}], while product inversion and typing
   substitution sort the target for [type_Cumul]. *)
      destruct (inversion_Prod_codom hProd) as [s2 hB].
      eapply type_Cumul with (A := B {0 := u'}) (s := s2).
      * exact (type_App Σ Γ t' na A B s u' hProd ht' hu').
      * exact (substitution0 hB hu).
      * exact (cumul_Sym typing Σ Γ _ (B {0 := u}) (B {0 := u'}) (tSort s2)
                 (conv_subst0_statement Σ wfΣ Γ na A B s2 u u' hB hu hu' hcvu)).

  (* --- 10. cumul_Lambda --------------------------------------------------- *)
  - intros Γ pb na na' ty ty' codom s s2 t t' hna hj hcvty [hty hty'] hcod _
      [ht ht'].
    split.
    + (* the rule carries the SORT-PINNED [lift_typing typing Σ Γ
         (j_vass_s na ty s)]; [type_Lambda]'s first premise is the same
         judgement with the sort forgotten, so [lift_sorting_forget_univ]
         is all that is needed (relevance included).  The body IH supplies
         the second premise. *)
      exact (type_Lambda Σ Γ na ty t codom (lift_sorting_forget_univ hj) ht).
    + (* Transport the body and codomain sorting to the right binder context, type
   the lambda there, then convert its product type back to the left one.
   [cumul_Lambda_right] packages these steps. *)
      exact (cumul_Lambda_right hna hj hcvty hty hty' ht' hcod).

  (* --- 11. cumul_Prod ---------------------------------------------------- *)
  - intros Γ pb na na' a a' b b' s1 s2 hna hj hcv [ha ha'] _ [hb hb'].
    split.
    + (* the rule carries [lift_typing typing Σ Γ (j_vass_s na a s1)],
         which is exactly [type_Prod]'s first premise (relevance included);
         the codomain IH supplies the second. *)
      exact (type_Prod Σ Γ na a b s1 s2 hj hb).
    + (* Build the right binder judgment from its domain typing and binder
   relevance. Reverse the domain conversion to transport the codomain typing
   into that context, then apply [type_Prod]. *)
      assert (hj' : lift_typing typing Σ Γ (j_vass_s na' a' s1)).
      { destruct hj as (_ & s & _ & e & er). cbn in e. subst s.
        split; [exact tt|].
        exists s1. split; [exact ha'|].
        split; [reflexivity|].
        cbn in er |- *. now rewrite -hna. }
      eapply type_Prod; [exact hj'|].
      eapply (context_cumulativity_typing (Γ := Γ ,, vass na a)).
      * constructor.
        -- exact (cumul_ctx_pb_refl (typing_wf_local ha)).
        -- eapply all_decls_alpha_vass; [exact (eq_sym hna)|].
           split; [exact (cumul_Sym typing Σ Γ _ a a' (tSort s1) hcv)|exact ha].
      * exact (All_local_env_snoc (decl := vass na' a') (typing_wf_local ha)
                 (lift_sorting_forget_univ hj')).
      * exact hb'.

  (* --- 12. cumul_LetIn --------------------------------------------------- *)
  - intros Γ pb na na' t t' ty ty' codom s s2 u u' hna hj
      hcvt [ht ht'] hcvty [hty hty'] hcod _ [hu hu'].
    split.
    + (* the rule carries the SORT-PINNED
         [lift_typing typing Σ Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance)))];
         [type_LetIn]'s first premise is [j_vdef na t ty], the same judgement
         with the sort forgotten, so [lift_sorting_forget_univ] suffices
         (relevance included).  The body IH supplies the second premise. *)
      exact (type_LetIn Σ Γ na t ty u codom (lift_sorting_forget_univ hj) hu).
    + (* Use the supplied codomain sorting and [typing_wf_sort] to retype the right
   let. Let congruence and zeta align its result type; [cumul_LetIn_right]
   packages the construction. *)
      exact (cumul_LetIn_right hna hj hcvt hcvty ht ht' hty hty' hu' hcod).

  (* --- 13. cumul_Case ---------------------------------------------------- *)
  - intros Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm'
      hdecl hret hside hbrty hret' hside' hbrty' hp hcvc [hc hc'] hbrs.
    split.
    + (* left: the rule mirrors [type_Case] exactly *)
      exact (type_Case Σ Γ ci p c brs indices ps mdecl idecl
               hdecl hret hc hside hbrty).
    + (* The mirrored right predicate and branch premises rebuild the case. The
   remaining field retypes the scrutinee at the right spine and converts the
   right motive result to the left result type. *)
      destruct (gaps_Case_right gaps Γ ci p p' pty ps ps' c c' brs brs' typs
                  indices indices' mdecl idecl hdecl hret hside hbrty
                  hret' hside' hbrty'
                  (cumul_predicate_impl hp (fun Δ x y z h => fst h))
                  hcvc
                  (cumul_branches_impl hbrs (fun Δ x y z h => fst h)))
        as (s & hc2 & hs & hcong).
      eapply type_Cumul with (s := s).
      * exact (type_Case Σ Γ ci p' c' brs' indices' ps' mdecl idecl
                 hdecl hret' hc2 hside' hbrty').
      * exact hs.
      * exact hcong.

  (* --- 14. cumul_Proj ---------------------------------------------------- *)
  - intros Γ pb p c c' ui mdecl idecl cdecl pdecl args s hdecl hlen hs hcvc
      [hc hc'].
    destruct (gaps_conv_subst_proj gaps Γ p mdecl idecl cdecl pdecl ui args c c'
                hdecl hlen hc hc' hcvc) as (s0 & hs0 & hs0' & hsub).
    split.
    + exact (type_Proj Σ Γ p c ui mdecl idecl cdecl pdecl args s hdecl hc hlen
               hs).
    + (* [type_Proj] gives
         [tProj p c' : subst0 (c' :: List.rev args) pdecl.(proj_type)@[u]];
         reaching [subst0 (c :: List.rev args) ...] needs a substitution
         congruence for typed conversion, of which [cumulSpec0] has no rule,
         and the SORT of the conclusion type for the second premise of
         [type_Cumul].  Both come from (G5), which produces its own sort
         together with the two typings at it, so the rule's own [hs] is not
         what this half runs on; [s0] is.  The half is one [type_Cumul]
         step. *)
      eapply type_Cumul
        with (A := subst0 (c' :: List.rev args) pdecl.(proj_type)@[ui]) (s := s0).
      * exact (type_Proj Σ Γ p c' ui mdecl idecl cdecl pdecl args s0 hdecl hc'
                 hlen hs0').
      * exact hs0.
      * exact (cumul_Sym typing Σ Γ _ _ _ _ hsub).

  (* --- 15. cumul_Fix ----------------------------------------------------- *)
  - intros Γ pb mfix mfix' idx decl hnth wfl hg hg' hty hbod hty' hbod' hwf hwf' hmfix.
    split.
    + exact (type_Fix Σ Γ mfix idx decl wfl hg hnth hty hbod hwf).
    + (* The rule carries the guard, [wf_fixpoint], [on_def_type] and
         [on_def_body] for [mfix'] as well, so [type_Fix] applies to [mfix'] at
         [decl'.(dtype)] for the [decl'] that [cumul_mfixpoint] pairs with
         [decl].  [cumul_mfixpoint] also gives [decl.(dtype) ≤s[Conv]
         decl'.(dtype) : tSort s] with both sides typed at [tSort s], so
         [cumul_Sym] + [type_Cumul] retype at [decl.(dtype)]. *)
      destruct (All2_nth_error_Some _ _ hmfix hnth)
        as [decl' [hnth' [s [[hcty [hdty hdty']] _]]]].
      eapply type_Cumul with (A := decl'.(dtype)) (s := s).
      * exact (type_Fix Σ Γ mfix' idx decl' wfl hg' hnth' hty' hbod' hwf').
      * exact hdty.
      * exact (cumul_Sym typing Σ Γ _ _ _ _ hcty).

  (* --- 16. cumul_CoFix --------------------------------------------------- *)
  - intros Γ pb mfix mfix' idx decl hnth wfl hg hg' hty hbod hty' hbod' hwf hwf' hmfix.
    split.
    + exact (type_CoFix Σ Γ mfix idx decl wfl hg hnth hty hbod hwf).
    + (* identical to [cumul_Fix] *)
      destruct (All2_nth_error_Some _ _ hmfix hnth)
        as [decl' [hnth' [s [[hcty [hdty hdty']] _]]]].
      eapply type_Cumul with (A := decl'.(dtype)) (s := s).
      * exact (type_CoFix Σ Γ mfix' idx decl' wfl hg' hnth' hty' hbod' hwf').
      * exact hdty.
      * exact (cumul_Sym typing Σ Γ _ _ _ _ hcty).

  (* --- 17. cumul_beta ---------------------------------------------------- *)
  - intros Γ pb na A t a B sB hj hbod hB ha.
    split.
    + (* NO GAP.  [type_App]-s paranoid premise
         [Σ ;;; Γ |- tProd na A B : tSort s] is what this half needs, and the
         rule now carries the codomain's sort [hB], so [type_Prod] builds it
         and the half closes by
           [type_App _ _ _ na A B (sort_of_product s1 s2) a
              (type_Prod ...) (type_Lambda ...) ha],
         the [j_vass_s na A s1] needed by [type_Prod] being read straight off
         [hj : lift_typing typing Σ Γ (j_vass na A)].  Carrying the sort in
         the RULE is free here, where carrying it in the CONGRUENCES would not
         be. *)
      assert (hjs : ∑ s1, lift_typing typing Σ Γ (j_vass_s na A s1)).
      { destruct hj as (_ & s1 & hA & _ & er). cbn in hA, er.
        exists s1. split; [exact tt|]. exists s1.
        split; [exact hA|]. split; [reflexivity|]. exact er. }
      destruct hjs as [s1 hj1].
      exact (type_App Σ Γ (tLambda na A t) na A B (Sort.sort_of_product s1 sB) a
               (type_Prod Σ Γ na A B s1 sB hj1 hB)
               (type_Lambda Σ Γ na A t B hj hbod) ha).
    + (* Substitution for typing, which [PCUICSubstitution.v] derives from
         [type_inst]. *)
      exact (substitution0 hbod ha).

  (* --- 18. cumul_zeta ---------------------------------------------------- *)
  - intros Γ pb na A t a B sB hj hbod hB.
    split.
    + (* NO GAP.  [type_LetIn hj hbod] applies verbatim but concludes at
         [tLetIn na a A B], not at [B{0:=a}], so this closes with
           [type_Cumul _ _ _ (tLetIn na a A B) (B{0:=a}) sB _ _
              (cumul_zeta typing Σ Γ _ na A B a (tSort sB) _ hj hB _)]
         -- note [(tSort sB){0:=a}] is [tSort sB] by computation.  The two
         things it needs are [hB], the codomain's sort, which the rule
         carries, and
         [Σ ;;; Γ |- B{0:=a} : tSort sB], which is [substitution_let] of it. *)
      eapply type_Cumul with (A := tLetIn na a A B) (s := sB).
      * exact (type_LetIn Σ Γ na a A t B hj hbod).
      * exact (substitution_let hB).
      * exact (cumul_zeta typing Σ Γ _ na A B a (tSort sB) _ hj hB
                 (type_Sort Σ (Γ ,, vdef na a A) sB (typing_wf_local hB)
                    (typing_wf_sort wfΣ hB))).
    + (* By the let-in form of substitution for typing. *)
      exact (substitution_let hbod).

  (* --- 19. cumul_rel ----------------------------------------------------- *)
  - intros Γ pb i body decl wfl hnth hbody.
    split.
    + exact (type_Rel Σ Γ i decl wfl hnth).
    + (* Weakening for typing, from [Typing/PCUICWeakeningTyp.v].  Its
         [All_local_env_nth_error_weaken] packages two steps:
         [All_local_env_nth_error] on [wfl] and [hnth]
         gives [on_local_decl _ (skipn (S i) Γ) decl], and weakening lifts it
         back into [Γ], yielding
         [lift_typing typing Σ Γ (j_decl (map_decl (lift0 (S i)) decl))].
         With [hbody] its term component is literally the goal. *)
      pose proof (All_local_env_nth_error_weaken wfΣ wfl hnth) as hj.
      destruct hj as [hb _]. rewrite /= hbody /= in hb. exact hb.

  (* --- 20. cumul_iota_rel ------------------------------------------------ *)
  - intros Γ pb ci mdecl idecl c ui args p ps brs br indices predctx ptm
      hdecl hty hrel hret hside hbrty hbr hlen.
    split.
    + (* the rule mirrors [type_Case] exactly, and its conclusion type is
         [mkApps ptm (indices ++ [mkApps (tConstruct _ c ui) args])], i.e. the
         one [type_Case] assigns to the whole scrutinee. *)
      exact (type_Case Σ Γ ci p (mkApps (tConstruct ci.(ci_ind) c ui) args) brs
               indices ps mdecl idecl hdecl hret hty hside hbrty).
    + (* Subject reduction for iota, i.e. substitution for typing together
         with the branch-context / [case_branch_type] computation.
         [hbrty] does type [br.(bbody)] at [(case_branch_type ...).2] in the
         branch context, so this is genuinely a substitution + spine
         obligation and not an inversion one.  It is (G2a), which asks for
         exactly this rule's right-hand side under exactly this rule's
         premises. *)
      eapply (iota_rhs_typing (gaps_branch_spine gaps)); eassumption.

  (* --- 21. cumul_iota_irrel ---------------------------------------------- *)
  - intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm
      hdecl helim hty hirr hret hside hbrty hcd hbr cbty hcv [hlift hcbty]
      ci_br get_proj.
    split.
    + (* the rule carries the full [type_Case] premise set, and here the
         scrutinee [c] is already the whole term, so the conclusion type
         [mkApps ptm (indices ++ [c])] is literally [type_Case]'s. *)
      exact (type_Case Σ Γ ci p c brs indices ps mdecl idecl
               hdecl hret hty hside hbrty).
    + (* The lengths agree: [iota_red 0 p (get_proj c) br] receives exactly
         the [context_assumptions br.(bcontext)] terms [expand_lets] leaves to
         fill, for any branch context, let-ins included
         ([make_projections_case_branch_length]).  What the half needs
         is typing of [make_projections] (the projection encoding of the
         branch arguments, each entry of which is a [tCase] at an irrelevant
         [case_info]) and subject reduction for the irrelevant iota rule.
         The [is_irrelevant]
         premise is about the type of the scrutinee, not about
         [mkApps ptm (indices ++ [c])], so [cumul_PI] does not shortcut it,
         and it would give a conversion anyway.  Both are accounted for: the
         [red1] step is [red_iota_irrel] itself, the rule's premises being
         [PCUICReduction.red_iota_irrel]'s verbatim since both carry the type
         comparison at [Conv], and (G2a') is the retyping. *)
      eapply (iota_irrel_rhs_typing (gaps_iota_irrel_spine gaps)); try eassumption.
      exact (type_Case Σ Γ ci p c brs indices ps mdecl idecl
               hdecl hret hty hside hbrty).

  (* --- 22. cumul_fix ----------------------------------------------------- *)
  - intros Γ pb mfix idx args narg fn arg Targ T hty hfix hctor hnth harg hrel.
    split.
    + (* left: exactly the [typing] premise the rule carries *)
      exact hty.
    + (* Subject reduction for fix unfolding, which in turn needs
         substitution and inversion.  Note
         [hty] types the whole application at [T] and the conclusion is at
         the same [T], so no conversion step, and hence no help from
         [cumul_Cumul], is involved; the missing content is entirely SR.
         It is (G2b), which keeps all of the rule's guard premises so that the
         field is as weak as the rule allows. *)
      eapply (gaps_fix_rhs gaps); eassumption.

  (* --- 23. cumul_cofix_case ---------------------------------------------- *)
  - intros Γ pb ip p mfix idx args narg fn brs T hty hcofix.
    split.
    + exact hty.
    + (* Subject reduction for cofix unfolding under a case.  Same remark as
         case 22: the type index is the same [T] on both sides.  It is
         (G2c). *)
      eapply (gaps_cofix_case_rhs gaps); eassumption.

  (* --- 24. cumul_cofix_proj ---------------------------------------------- *)
  - intros Γ pb p mfix idx args narg fn T hty hcofix.
    split.
    + exact hty.
    + (* Subject reduction for cofix unfolding under a projection.  Same
         remark as case 22.  It is (G2d). *)
      eapply (gaps_cofix_proj_rhs gaps); eassumption.

  (* --- 25. cumul_delta --------------------------------------------------- *)
  - intros Γ pb c decl body isdecl ui hty hbody.
    split.
    + exact hty.
    + (* [declared_constant_body_typing] above is the composition of three
         ingredients: [on_declared_constant] (global-environment weakening,
         PCUICWeakeningEnvTyp) gives [Σ ;;; [] |- body : decl.(cst_type)] at
         the declaration's own universes, [typing_subst_instance_decl]
         (Typing/PCUICUnivSubstitutionTyp) instantiates it at [ui], and
         [weaken_ctx] (Typing/PCUICWeakeningTyp) moves it from [[]] to [Γ].
         The one thing the rule does not carry is
         [consistent_instance_ext Σ decl.(cst_universes) ui]; it is read off
         the rule's own [typing] premise by [inversion_Const_consistent], and
         the constant it names is [decl] because [lookup_env] is a function.
         This is the obligation that makes [wf Σ] necessary in the
         statement, and it is the only case that uses it. *)
      destruct (inversion_Const_consistent hty) as [decl' [isdecl' cu]].
      pose proof (declared_constant_lookup (wfΣ := wfΣ) isdecl) as l1.
      pose proof (declared_constant_lookup (wfΣ := wfΣ) isdecl') as l2.
      rewrite l1 in l2. noconf l2.
      exact (declared_constant_body_typing (wfΣ := wfΣ)
               (typing_wf_local hty) isdecl hbody cu).

  (* --- 26. cumul_proj ---------------------------------------------------- *)
  - intros Γ pb p args ui arg T hty hnth.
    split.
    + exact hty.
    + (* Inversion of the typing of
         [tProj p (mkApps (tConstruct _ 0 ui) args)] onto the constructor
         spine, and subject reduction for the projection rule.  As in case 22 the
         type index is the same [T] on both sides, so no conversion step is
         involved and [cumul_Cumul] is of no use.  It is (G2e), and unlike the
         other four it really is an inversion: the argument's type has to be
         read off the constructor spine. *)
      eapply (proj_rhs_typing (gaps_proj_arg gaps)); eassumption.

  (* --- 27. cumul_PI ------------------------------------------------------ *)
  - intros Γ pb t u A ht hu hirr. exact (ht, hu).

  (* --- 28. cumul_η_fun --------------------------------------------------- *)
  - intros Γ pb na t u A B hj ht hu _ _. exact (ht, hu).

  (* --- 29. cumul_η_record ------------------------------------------------ *)
  - intros Γ pb t u p mdecl idecl cdecl pdecl univ args hdecl ind ht hu
      nargs build_record get_proj _ _.
    exact (ht, hu).
Qed.

(** Consumers only need the endpoints, not the stronger spine obligations. *)
Definition CumulTypingStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A ->
    (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).

Definition cumul_typing_boundary_of_gaps {cf : checker_flags} (Σ : global_env_ext)
    (wfΣ : wf Σ) (gaps : cumul_typing_gaps Σ) : CumulTypingStatement Σ :=
  cumulSpec0_typing_of_gaps Σ wfΣ gaps.

Lemma cumulSpec0_typing {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ)
    (boundary : CumulTypingStatement Σ) Γ pb t u A :
  cumulSpec0 typing Σ Γ pb t u A -> (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).
Proof. exact (boundary Γ pb t u A). Qed.

(* Export the two comparison-mode instances of [cumulSpec0_typing]. Both
   retain the necessary global well-formedness hypothesis. *)
Lemma Conversion_implies_typing `{cf : checker_flags} (Σ : global_env_ext) Γ t u A :
  wf Σ ->
  CumulTypingStatement Σ ->
  Σ ;;; Γ |- t =s u : A ->
  (Σ ;;; Γ |- t : A) * (Σ ;;; Γ |- u : A).
Proof.
  intros wfΣ gaps h. exact (cumulSpec0_typing Σ wfΣ gaps Γ Conv t u A h).
Qed.

Lemma Cumulativity_implies_typing `{cf : checker_flags} (Σ : global_env_ext) Γ t u A :
  wf Σ ->
  CumulTypingStatement Σ ->
  Σ ;;; Γ |- t <=s u : A ->
  (Σ ;;; Γ |- t : A) * (Σ ;;; Γ |- u : A).
Proof.
  intros wfΣ gaps h. exact (cumulSpec0_typing Σ wfΣ gaps Γ Conv t u A h).
Qed.

(* The historical rule-by-rule dependency table is in [proof-commentary.md].
   The consumer interface is [CumulTypingStatement] above. *)
