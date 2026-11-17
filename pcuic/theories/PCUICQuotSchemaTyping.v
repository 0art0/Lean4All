(* Distributed under the terms of the MIT license. *)
(** The quotient schemas are well typed.

    A quotient constant's declared type is a schema built from the
    retroknowledge's [Quot], [Quot.mk] and [Eq] names.  Once the
    environment declares [Quot] and [Quot.mk] as quotient constants of
    the right kinds and [Eq] with the shape the specification asks for,
    each schema is typed in the empty context at its own sort, under any
    universe context whose levels make the schema's sorts well formed.
    The direct checker uses this to accept a quotient declaration from
    syntactic checks alone: the typing half of [on_constant_decl] follows
    from the name ties, instead of from a typing derivation the checker
    would otherwise have to find. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICUnivSubst
  PCUICWfUniverses PCUICWeakeningEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Local Abbreviation lu := (Universe.make (LevelExpr.make (Level.lvar 0))).
Local Abbreviation lv := (Universe.make (LevelExpr.make (Level.lvar 1))).

(** The sort of a quotient schema: the sort of its outermost product. *)
Definition quot_sort (quot quot_mk eq : kername) k : sort :=
  match quot_type quot quot_mk eq k with
  | tProd _ s1 s2 _ _ => Sort.sort_of_product s1 s2
  | _ => sSProp
  end.

(** Substituting the abstract instance of a schema's own universe
    context leaves the schema unchanged. *)

Lemma level_expr_add_0 e : LevelExpr.add 0 e = e.
Proof. destruct e as [t n]; unfold LevelExpr.add; cbn; f_equal; lia. Qed.

Lemma subst_instance_lvar u n x :
  nth_error u n = Some x ->
  subst_instance u (Universe.make (LevelExpr.make (Level.lvar n))) = x.
Proof.
  intros h. apply Universe.equal_exprsets => l.
  rw subst_instance_universe_make'. cbn. rw h.
  unfold Universe.plus. rw Universe.map_spec. split.
  - intros [e [hin ->]]. now rw level_expr_add_0.
  - intros hin. exists l. split => //. now rw level_expr_add_0.
Qed.

Lemma subst_instance_universe_lvar u n x :
  nth_error u n = Some x ->
  subst_instance_universe u (Universe.make (LevelExpr.make (Level.lvar n))) = x.
Proof. exact (subst_instance_lvar u n x). Qed.

Lemma subst_instance_type1 u :
  subst_instance u (Universe.make LevelExpr.type1) = Universe.make LevelExpr.type1.
Proof. apply closedu_subst_instance_universe; reflexivity. Qed.

Lemma subst_instance_sort_lu u x :
  nth_error u 0 = Some x -> subst_instance_sort u (sType lu) = sType x.
Proof.
  intros h. change (subst_instance_sort u (sType lu)) with (sType (subst_instance u lu)).
  now rw (subst_instance_lvar u 0 x h).
Qed.

Lemma subst_instance_sort_lv u x :
  nth_error u 1 = Some x -> subst_instance_sort u (sType lv) = sType x.
Proof.
  intros h. change (subst_instance_sort u (sType lv)) with (sType (subst_instance u lv)).
  now rw (subst_instance_lvar u 1 x h).
Qed.

Lemma subst_instance_sort_sprop u : subst_instance_sort u sSProp = sSProp.
Proof. reflexivity. Qed.

Lemma subst_instance_super u s :
  subst_instance_sort u (Sort.super s) = Sort.super (subst_instance_sort u s).
Proof. apply subst_instance_univ_super. Qed.

Lemma quot_type_subst_lu quot quot_mk eq k :
  k <> QuotLift ->
  subst_instance [lu] (quot_type quot quot_mk eq k) = quot_type quot quot_mk eq k.
Proof.
  intros hk. destruct k; try contradiction.
  all: unfold quot_type; cbv zeta.
  all: unfold subst_instance; cbn [subst_instance_constr map subst_instance_instance
    mkApps mkApp aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg].
  all: rw !product_subst_instance !subst_instance_super
    !(subst_instance_sort_lu [lu] lu eq_refl) !subst_instance_sort_sprop.
  all: try rw !(subst_instance_universe_lvar [lu] 0 lu eq_refl).
  all: reflexivity.
Qed.

Lemma quot_type_subst_luv quot quot_mk eq k :
  subst_instance [lu; lv] (quot_type quot quot_mk eq k) = quot_type quot quot_mk eq k.
Proof.
  destruct k.
  all: unfold quot_type; cbv zeta.
  all: unfold subst_instance; cbn [subst_instance_constr map subst_instance_instance
    mkApps mkApp aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg].
  all: rw !product_subst_instance !subst_instance_super
    !(subst_instance_sort_lu [lu; lv] lu eq_refl) !subst_instance_sort_sprop.
  all: try rw !(subst_instance_sort_lv [lu; lv] lv eq_refl).
  all: try rw !(subst_instance_universe_lvar [lu; lv] 0 lu eq_refl).
  all: try rw !(subst_instance_universe_lvar [lu; lv] 1 lv eq_refl).
  all: reflexivity.
Qed.

(** Typing rules whose conclusion type is an equation, so that a derivation
    is built by syntax-directed application and the equation is closed by
    computation. *)
Section PrimedRules.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.

Lemma type_Rel' Γ n decl T :
  wf_local Σ Γ -> nth_error Γ n = Some decl ->
  T = lift0 (S n) decl.(decl_type) -> Σ ;;; Γ |- tRel n : T.
Proof. intros wf h ->. now econstructor. Qed.

Lemma type_Sort' Γ s T :
  wf_local Σ Γ -> wf_sort Σ s -> T = tSort (Sort.super s) -> Σ ;;; Γ |- tSort s : T.
Proof. intros wf h ->. now constructor. Qed.

Lemma type_Prod' Γ na A B s1 s2 T :
  lift_typing typing Σ Γ (j_vass_s na A s1) ->
  Σ ;;; Γ ,, vass na s1 A |- B : tSort s2 ->
  T = tSort (Sort.sort_of_product s1 s2) -> Σ ;;; Γ |- tProd na s1 s2 A B : T.
Proof. intros hA hB ->. now econstructor. Qed.

Lemma type_App' Γ t na A B sA sB u T :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ;;; Γ ,, vass na sA A |- B : tSort sB ->
  Σ ;;; Γ |- t : tProd na sA sB A B ->
  Σ ;;; Γ |- u : A ->
  T = B {0 := u} -> Σ ;;; Γ |- tApp na sA sB A B t u : T.
Proof. intros hA hB ht hu ->. now econstructor. Qed.

Lemma type_Const' Γ cst u decl T :
  wf_local Σ Γ -> declared_constant Σ cst decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  T = decl.(cst_type)@[u] -> Σ ;;; Γ |- tConst cst u : T.
Proof. intros wf h hu ->. now econstructor. Qed.

Lemma type_Ind' Γ ind u args mdecl idecl T :
  wf_local Σ Γ -> declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  T = tSort (idecl.(ind_sort)@[u]) -> Σ ;;; Γ |- tInd ind u args : T.
Proof. intros wf h hu hargs ->. now econstructor. Qed.
End PrimedRules.

Section QuotSchemaTyping.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (quot quot_mk eq : kername)
  (hrq : Σ.1.(retroknowledge).(Retroknowledge.retro_quot) = Some quot)
  (hrm : Σ.1.(retroknowledge).(Retroknowledge.retro_quot_mk) = Some quot_mk)
  (hre : Σ.1.(retroknowledge).(Retroknowledge.retro_eq) = Some eq).

(** A one-level context without constraints is consistently instantiated
    by any well-formed universe. *)
Lemma consistent_instance_ext_one ctx u :
  #|fst ctx| = 1 -> UnivConstraintSet.Empty (snd ctx) -> wf_universe Σ u ->
  consistent_instance_ext Σ (Polymorphic_ctx ctx) [u].
Proof.
  intros hl he hu. unfold consistent_instance_ext, consistent_instance.
  split; [|split].
  - apply declared_instance_univs_equiv. now constructor.
  - cbn. lia.
  - intros v hv c hc. apply In_subst_instance_cstrs in hc as [c' [_ hc']].
    now apply he in hc'.
Qed.

(** A quotient constant of the retroknowledge is declared with its schema. *)
Lemma quot_name_kind_declared name k :
  quot_name_kind Σ.1 name k ->
  ∑ c d, [× name = Some c, declared_constant Σ c d,
    d.(cst_type) = quot_type quot quot_mk eq k & quot_universes k d.(cst_universes)].
Proof.
  unfold quot_name_kind. destruct name as [c|] => //.
  destruct (lookup_env Σ.1 c) as [[d|]|] eqn:hl => //. intros hk.
  exists c, d.
  destruct (lookup_on_global_env wfΣ hl) as [Σ' [wfΣ' [ext [_ hq]]]].
  destruct hq as [hq]. unfold on_quot_decl in hq. rw hk in hq. destruct hq as [_ [hun [hs _]]].
  unfold quot_schema in hs.
  assert (hretro : Σ'.1.(retroknowledge) = Σ.1.(retroknowledge)).
  { destruct ext as [_ _ e]. exact e. }
  rw hretro hrq hrm hre in hs. injection hs as hs.
  split => //. now apply declared_constant_from_gen.
Qed.

(** A quotient constant of a kind other than [Quot.lift] has its schema as a
    type under the one-level instance [lu]. *)
Lemma quot_const_typed c d k Γ :
  wf_local Σ Γ -> declared_constant Σ c d ->
  d.(cst_type) = quot_type quot quot_mk eq k -> k <> QuotLift ->
  quot_universes k d.(cst_universes) -> wf_universe Σ lu ->
  Σ ;;; Γ |- tConst c [lu] : quot_type quot quot_mk eq k.
Proof.
  intros wfΓ hd hty hk hun hu.
  rw -(quot_type_subst_lu quot quot_mk eq k hk) -hty.
  eapply type_Const; [exact wfΓ|..]; tea.
  revert hun. unfold quot_universes.
  destruct (cst_universes d) as [|ctx] => // -[hl he].
  apply consistent_instance_ext_one => //. rw hl. now destruct k.
Qed.

(** The shape of the equality type gives its declaration, its universes, its
    sort and its telescope: a type, then two terms of that type. *)
Lemma quot_eq_declared :
  quot_eq_shape Σ.1 (Some eq) ->
  ∑ m b, [× declared_inductive Σ (mkInd eq 0) m b,
    quot_universes QuotType m.(ind_universes), b.(ind_sort) = sSProp &
    ∑ n0 s0 n1 s1 n2 s2,
      m.(ind_params) ,,, b.(ind_indices) =
        [vass n0 s0 (tRel 1); vass n1 s1 (tRel 0); vass n2 s2 (tSort (sType lu))]].
Proof.
  unfold quot_eq_shape.
  destruct (lookup_env Σ.1 eq) as [[|m]|] eqn:hl => //.
  intros [hun [hnp hb]].
  destruct (ind_bodies m) as [|b [|]] eqn:hbs => //.
  destruct hb as [hs [hc [hbody htype]]].
  exists m, b. split => //.
  - apply declared_inductive_from_gen. split => //. cbn. now rw hbs.
  - revert hbody htype.
    destruct (ind_params m ,,, ind_indices b)
      as [|[n0 [b0|] t0 s0] [|[n1 [b1|] t1 s1] [|[n2 [b2|] t2 s2] [|]]]] => //.
    cbn. intros _ [= -> -> ->]. now exists n0, s0, n1, s1, n2, s2.
Qed.

(** Instantiating the telescope of the equality type with a type and two of
    its terms. *)
Lemma ctx_inst_eq_telescope Γ n0 s0 n1 s1 n2 s2 A a b s :
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- a : A -> Σ ;;; Γ |- b : A ->
  ctx_inst (typing Σ) Γ [A; a; b]
    [vass n2 s2 (tSort s); vass n1 s1 (tRel 0); vass n0 s0 (tRel 1)].
Proof.
  intros hA ha hb.
  econstructor; [exact hA|].
  change (ctx_inst (typing Σ) Γ [a; b] [vass n1 s1 (lift0 0 A); vass n0 s0 (lift0 1 A)]).
  rw lift0_p.
  econstructor; [exact ha|].
  change (ctx_inst (typing Σ) Γ [b] [vass n0 s0 (subst [a] 0 (lift0 1 A))]).
  rw (simpl_subst_k [a] A 0 1 eq_refl).
  econstructor; [exact hb|]. constructor.
Qed.

(** The equality type applied to a type and two of its terms. *)
Lemma eq_ind_typed Γ A a b :
  quot_eq_shape Σ.1 (Some eq) -> wf_universe Σ lv ->
  wf_local Σ Γ -> Σ ;;; Γ |- A : tSort (sType lv) ->
  Σ ;;; Γ |- a : A -> Σ ;;; Γ |- b : A ->
  Σ ;;; Γ |- tInd (mkInd eq 0) [lv] [A; a; b] : tSort sSProp.
Proof.
  intros hshape hv wfΓ hA ha hb.
  destruct (quot_eq_declared hshape)
    as [m [bd [hd hun hs [n0 [s0 [n1 [s1 [n2 [s2 hctx]]]]]]]]].
  have htel : List.rev (ind_telescope m bd [lv]) =
    [vass n2 (subst_instance [lv] s2) (tSort (sType lv));
     vass n1 (subst_instance [lv] s1) (tRel 0);
     vass n0 (subst_instance [lv] s0) (tRel 1)].
  { unfold ind_telescope. rw hctx.
    change (List.rev [vass n0 (subst_instance [lv] s0) (tRel 1);
      vass n1 (subst_instance [lv] s1) (tRel 0);
      vass n2 (subst_instance [lv] s2) (tSort (subst_instance_sort [lv] (sType lu)))] =
      [vass n2 (subst_instance [lv] s2) (tSort (sType lv));
       vass n1 (subst_instance [lv] s1) (tRel 0);
       vass n0 (subst_instance [lv] s0) (tRel 1)]).
    now rw (subst_instance_sort_lu [lv] lv eq_refl). }
  eapply type_Ind'; [exact wfΓ | exact hd | | | now rw hs].
  - revert hun. unfold quot_universes.
    destruct (ind_universes m) as [|ctx] => // -[hl he].
    now apply consistent_instance_ext_one.
  - rw htel. now apply ctx_inst_eq_telescope.
Qed.

Ltac typj h :=
  exact (tt, (_; (h, box (conj eq_refl eq_refl)))).

Ltac wfs :=
  repeat first [assumption | apply wf_sort_super | apply wf_sort_product].

Ltac tyt :=
  lazymatch goal with
  | |- ?Σ ;;; ?Γ |- tRel ?n : ?T =>
      eapply type_Rel'; [assumption | reflexivity | reflexivity]
  | |- ?Σ ;;; ?Γ |- tSort ?s : ?T =>
      eapply type_Sort'; [assumption | wfs | reflexivity]
  | |- ?Σ ;;; ?Γ |- tProd ?na ?s1 ?s2 ?A ?B : ?T =>
      let hA := fresh "hA" in
      (have hA : Σ ;;; Γ |- A : tSort s1 by tyt);
      let hw := fresh "hw" in
      (have hw : wf_local Σ (Γ ,, vass na s1 A) by (apply localenv_cons_abs; [assumption | typj hA]));
      eapply type_Prod'; [typj hA | tyt | reflexivity]
  | |- ?Σ ;;; ?Γ |- tApp ?na ?sA ?sB ?A ?B ?t ?u : ?T =>
      let hA := fresh "hA" in
      (have hA : Σ ;;; Γ |- A : tSort sA by tyt);
      let hw := fresh "hw" in
      (have hw : wf_local Σ (Γ ,, vass na sA A) by (apply localenv_cons_abs; [assumption | typj hA]));
      eapply type_App'; [typj hA | tyt | tyt | tyt | reflexivity]
  | |- ?Σ ;;; ?Γ |- tConst ?c ?u : ?T =>
      match goal with
      | h : forall Δ, wf_local Σ Δ -> Σ ;;; Δ |- tConst c u : _ |- _ =>
          apply h; assumption
      end
  | |- ?Σ ;;; ?Γ |- tInd ?i ?u [?A; ?a; ?b] : ?T =>
      eapply eq_ind_typed; [assumption | assumption | assumption | tyt | tyt | tyt]
  end.

(** The schema of a quotient declaration is typed at its sort once the
    constants it mentions are declared with their own schemas. *)
Lemma quot_schema_typed k kn :
  wf_sort Σ sSProp -> wf_sort Σ (sType lu) ->
  (k = QuotLift -> wf_sort Σ (sType lv)) ->
  quot_names_kinds Σ.1 kn k ->
  Σ ;;; [] |- quot_type quot quot_mk eq k : tSort (quot_sort quot quot_mk eq k).
Proof.
  intros hsprop hu hv hn.
  have hnil : wf_local Σ [] by constructor.
  have hcq : quot_name_kind Σ.1 (Retroknowledge.retro_quot Σ.1.(retroknowledge)) QuotType ->
    forall Γ, wf_local Σ Γ -> Σ ;;; Γ |- tConst quot [lu] : quot_type quot quot_mk eq QuotType.
  { rw hrq. intros hq Γ wfΓ.
    destruct (quot_name_kind_declared _ _ hq) as [c [d [[= <-] hd hty hun]]].
    eapply quot_const_typed; tea. discriminate. }
  have hcm : quot_name_kind Σ.1 (Retroknowledge.retro_quot_mk Σ.1.(retroknowledge)) QuotMk ->
    forall Γ, wf_local Σ Γ -> Σ ;;; Γ |- tConst quot_mk [lu] : quot_type quot quot_mk eq QuotMk.
  { rw hrm. intros hm Γ wfΓ.
    destruct (quot_name_kind_declared _ _ hm) as [c [d [[= <-] hd hty hun]]].
    eapply quot_const_typed; tea. discriminate. }
  destruct k.
  - unfold quot_sort, quot_type; cbv zeta; cbv [mkApps mkApp aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg]. tyt.
  - destruct hn as [_ hq]. specialize (hcq hq).
    unfold quot_sort, quot_type in hcq |- *; cbv zeta in hcq |- *;
      cbv [mkApps mkApp aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg] in hcq |- *. tyt.
  - destruct hn as [hq [hm hshape]]. specialize (hcq hq). specialize (hcm hm).
    have hv' : wf_sort Σ (sType lv) by apply hv.
    rw hre in hshape.
    unfold quot_sort, quot_type in hcq, hcm |- *; cbv zeta in hcq, hcm |- *;
      cbv [mkApps mkApp aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg] in hcq, hcm |- *. tyt.
  - destruct hn as [hq hm]. specialize (hcq hq). specialize (hcm hm).
    unfold quot_sort, quot_type in hcq, hcm |- *; cbv zeta in hcq, hcm |- *;
      cbv [mkApps mkApp aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg] in hcq, hcm |- *. tyt.
Qed.

End QuotSchemaTyping.

(** The sorts a well-formed schema mentions: SProp, the level of its kind,
    and the second level of [Quot.lift]. *)
Lemma quot_schema_wf_sorts {cf : checker_flags} {Σ : global_env_ext} quot quot_mk eq k :
  wf_universes Σ (quot_type quot quot_mk eq k) ->
  wf_sort Σ sSProp /\ wf_sort Σ (sType lu) /\ (k = QuotLift -> wf_sort Σ (sType lv)).
Proof.
  have hs : forall s, on_sortb (wf_universeb Σ) s -> wf_sort Σ s.
  { intros s h. exact (elimT (wf_sort_reflect Σ (s := s)) h). }
  destruct k; unfold quot_type; cbv zeta; cbv [mkApps mkApp aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg];
    unfold wf_universes; cbn [on_universes]; intros h; rtoProp.
  all: repeat split; try (intros e; discriminate e); try (intros _); apply hs; assumption.
Qed.
