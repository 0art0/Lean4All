(* Distributed under the terms of the MIT license. *)
(** * Run 24: pushing an outer lift into a container ([conv_up_Ind] as a normalization step)

    [mvp_nupind lk mi t] rewrites [tUp (Type S0) (Type U') (tInd i u args)]
    to [tInd i u' args'] where [u' := mvp_mask_inst U' mi u] replaces the
    instance positions selected by the certificate mask [mi] by [U'], and
    [args'] lifts each parameter/index whose sort moves ([mvp_upsort]).  The
    step is decidable and checked entirely here (no oracle):
    - the inductive is found by [lk], has a variance [v] and every masked
      position of [v] is [Irrelevant] ([mvp_maskb]; unmasked positions keep
      their universe, so [cmp_universe_variance] holds by reflexivity);
    - [ind_movable] (FAS);
    - polymorphic universes whose constraints become EMPTY at [u'] (so [u']
      is consistent from [wf_universe U'] alone);
    - the telescope [rev (params ,,, indices)] is a list of sort assumptions
      ([mvp_tsorts]: no dependency, so [ctx_inst] is a pointwise typing);
    - [Type S0] is literally the inductive's sort at [u];
    - each entry's sort at [u'] is either the same as at [u] or a syntactic
      upper bound [A'] of [A] with [A ⊆ S0], [U' ⊆ A'] and every expression of
      [A'] in [U'] or [A] ([mvp_upsortb], read through valuations by
      [mvp_usub_val]/[mvp_ucov_val]);
    - the inductive's sort at [u'] is [Type X] with [U' ⊆ X] and every
      expression of [X] in [U'] or [S0] (so [X] and [U'] are equal under any
      valuation satisfying [S0 <= U']).
    Soundness ([mvp_nupind_sound]) is FAS's [conv_up_Ind] then
    [conversion_retype]; no normalization or injectivity hypothesis
    ([PCUICErasedRaise.raise_args_ind_to] needs [DeepNormalizationIn], which
    the public theorems do not assume, so it is not used). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICWfUniverses PCUICGuardSpecification PCUICConversionBoundary.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICGlobalEnv.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnv PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound.
From Equations.Prop Require Import DepElim.
Set Default Goal Selector "!".

Definition mvp_usub (a b : Universe.t) : bool := LevelExprSet.subset a b.
Definition mvp_ucov (x a b : Universe.t) : bool :=
  forallb (fun e => LevelExprSet.mem e a || LevelExprSet.mem e b) (LevelExprSet.elements x).

Lemma mvp_ucov_spec x a b : mvp_ucov x a b ->
  forall e, LevelExprSet.In e x -> LevelExprSet.In e a \/ LevelExprSet.In e b.
Proof.
  move=> /forallb_forall h e he.
  have hin : In e (LevelExprSet.elements x).
  { apply LevelExprSet.elements_spec1 in he. apply SetoidList.InA_alt in he as [y [-> hy]]. exact hy. }
  move: (h e hin) => /orP [/LevelExprSet.mem_spec|/LevelExprSet.mem_spec]; auto.
Qed.

Lemma mvp_usub_val v a b : mvp_usub a b -> val v a <= val v b.
Proof.
  move=> /LevelExprSet.subset_spec h. apply val_ge_caract. intros e he. exact (val_In_le _ _ _ (h _ he)).
Qed.

Lemma mvp_ucov_val v x a b : mvp_ucov x a b -> val v x <= Nat.max (val v a) (val v b).
Proof.
  move=> /mvp_ucov_spec h. apply val_ge_caract. intros e he.
  destruct (h e he) as [h'|h']; pose proof (val_In_le _ v _ h'); lia.
Qed.

Lemma mvp_ucov_wf Σ x a b : mvp_ucov x a b -> wf_universe Σ a -> wf_universe Σ b -> wf_universe Σ x.
Proof. move=> /mvp_ucov_spec h ha hb e he. destruct (h e he); auto. Qed.


Fixpoint mvp_tsorts (D : context) : option (list sort) :=
  match D with
  | [] => Some []
  | d :: D =>
    match d.(decl_body), d.(decl_type) with
    | None, tSort l => option_map (cons l) (mvp_tsorts D)
    | _, _ => None
    end
  end.

Lemma mvp_tsorts_subst D ls s k : mvp_tsorts D = Some ls -> subst_telescope s k D = D.
Proof.
  rewrite /subst_telescope /mapi. generalize 0 as n.
  induction D as [|[na b T sd] D IH] in ls |- *; intros n; cbn; [done|].
  destruct b; [discriminate|]. destruct T; try discriminate.
  destruct (mvp_tsorts D) as [ls'|] eqn:h; [|discriminate]. intros _.
  rewrite (IH ls' (S n) eq_refl). reflexivity.
Qed.

Lemma mvp_tsorts_inst D ls u : mvp_tsorts D = Some ls ->
  mvp_tsorts (subst_instance u D) = Some (map (subst_instance u) ls).
Proof.
  induction D as [|[na b T sd] D IH] in ls |- *; cbn; [by intros [= <-]|].
  destruct b; [discriminate|]. destruct T; try discriminate.
  destruct (mvp_tsorts D) as [ls'|] eqn:h; [|discriminate]. intros [= <-].
  cbn. rewrite (IH ls' eq_refl). reflexivity.
Qed.

Section CI.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context).

Lemma mvp_tsorts_ctx_inst D ls args : mvp_tsorts D = Some ls ->
  ctx_inst (typing Σ) Γ args D -> All2 (fun a l => Σ ;;; Γ |- a : tSort l) args ls.
Proof.
  intros h hi. induction hi as [|na s t i inst Δ hi hinst IH|na s b t inst Δ hinst IH] in ls, h |- *.
  - cbn in h. injection h as <-. constructor.
  - cbn in h. destruct t; try discriminate.
    destruct (mvp_tsorts Δ) as [ls'|] eqn:h'; [|discriminate]. injection h as <-.
    rewrite (mvp_tsorts_subst _ _ _ _ h') in IH. constructor; [exact hi|exact (IH _ h')].
  - discriminate.
Qed.

Lemma mvp_ctx_inst_tsorts D ls args : mvp_tsorts D = Some ls ->
  All2 (fun a l => Σ ;;; Γ |- a : tSort l) args ls -> ctx_inst (typing Σ) Γ args D.
Proof.
  induction D as [|[na b T sd] D IH] in ls, args |- *; cbn.
  - intros [= <-] h. depelim h. constructor.
  - destruct b; [discriminate|]. destruct T; try discriminate.
    destruct (mvp_tsorts D) as [ls'|] eqn:h'; [|discriminate]. intros [= <-] h. depelim h.
    constructor; [exact t|]. rewrite (mvp_tsorts_subst _ _ _ _ h'). exact (IH _ _ eq_refl h).
Qed.
End CI.


Definition mvp_is_irr (vk : Variance.t) : bool := match vk with Variance.Irrelevant => true | _ => false end.

Fixpoint mvp_maskb (v : list Variance.t) (mi : list bool) : bool :=
  match v, mi with
  | [], [] => true
  | vk :: v, b :: mi => (negb b || mvp_is_irr vk) && mvp_maskb v mi
  | _, _ => false
  end.

Definition mvp_mask_inst (U' : Universe.t) (mi : list bool) (u : Instance.t) : Instance.t :=
  map2 (fun b x => if b then U' else x) mi u.

Definition mvp_upsort (u u' : Instance.t) (l : sort) (a : term) : term :=
  if subst_instance u l == subst_instance u' l then a else tUp (subst_instance u l) (subst_instance u' l) a.

Definition mvp_upsortb (S0 U' : Universe.t) (lu lu' : sort) : bool :=
  (lu == lu') ||
  match lu, lu' with
  | sType A, sType A' => mvp_usub A S0 && mvp_usub U' A' && mvp_ucov A' U' A
  | _, _ => false
  end.

Lemma mvp_maskb_cmp φ v mi u U' : mvp_maskb v mi -> #|mi| = #|u| ->
  PCUICEquality.cmp_universe_instance_variance (eq_universe φ) v u (mvp_mask_inst U' mi u).
Proof.
  rewrite /mvp_mask_inst. induction v as [|vk v IH] in mi, u |- *; destruct mi as [|b mi]; destruct u as [|x u]; cbn; try discriminate.
  - intros _ _. constructor.
  - move=> /andP [hb h] [= hl]. constructor; [|exact (IH _ _ h hl)].
    destruct b; cbn in hb.
    + destruct vk; try discriminate. exact I.
    + destruct vk; cbn; try exact I; intros val _; reflexivity.
Qed.

Section Step.
Context (lk : kername -> option global_decl).

Definition mvp_nupind (mi : list bool) (t : term) : option term :=
  match t with
  | tUp (sType S0) (sType U') (tInd i u args) =>
    match lk i.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) i.(inductive_ind), mdecl.(ind_variance), mdecl.(ind_universes) with
      | Some idecl, Some v, Polymorphic_ctx c =>
        let u' := mvp_mask_inst U' mi u in
        match mvp_tsorts (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))) with
        | Some ls =>
          if (#|mi| == #|u|) && mvp_maskb v mi && ind_movable i mdecl idecl
             && UnivConstraintSet.is_empty (subst_instance_cstrs u' c.2)
             && (sType S0 == subst_instance u idecl.(ind_sort))
             && forallb (fun l => mvp_upsortb S0 U' (subst_instance u l) (subst_instance u' l)) ls
             && match subst_instance u' idecl.(ind_sort) with
                | sType X => mvp_usub U' X && mvp_ucov X U' S0
                | _ => false
                end
          then Some (tInd i u' (map2 (mvp_upsort u u') ls args)) else None
        | None => None
        end
      | _, _, _ => None
      end
    | _ => None
    end
  | _ => None
  end.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k d, lk k = Some d -> lookup_env Σ.1 k = Some d).

Lemma mvp_upsort_args Γ S0 U' u u' ls args :
  wf_universe Σ U' ->
  (forall v, satisfies v (global_ext_constraints Σ) -> val v S0 <= val v U') ->
  forallb (fun l => mvp_upsortb S0 U' (subst_instance u l) (subst_instance u' l)) ls ->
  All2 (fun a l => Σ ;;; Γ |- a : tSort l) args (map (subst_instance u) ls) ->
  All2 (fun a l => Σ ;;; Γ |- a : tSort l) (map2 (mvp_upsort u u') ls args) (map (subst_instance u') ls)
  × All2 up_shape args (map2 (mvp_upsort u u') ls args).
Proof.
  intros hwU hle. induction ls as [|l ls IH] in args |- *; intros hb ha; depelim ha.
  - split; constructor.
  - cbn in hb. move/andP: hb => [hb hbs]. destruct (IH _ hbs ha) as [h1 h2]. cbn.
    rewrite /mvp_upsort. destruct (subst_instance u l == subst_instance u' l) eqn:he.
    + apply eqb_eq in he. rewrite -he. split; constructor; try assumption. constructor.
    + rewrite /mvp_upsortb he in hb. cbn in hb.
      destruct (subst_instance u l) as [| |A] eqn:eA; try discriminate.
      destruct (subst_instance u' l) as [| |A'] eqn:eA'; try discriminate.
      move/andP: hb => [/andP [hs1 hs2] hc].
      have hwA : wf_universe Σ A := typing_wf_sort (positivity_stable := pst) (gcc := gcc) wfΣ t.
      split; constructor; try assumption; [|constructor].
      refine (type_Up _ _ _ (sType A) (sType A') t _ _).
      { exact (mvp_ucov_wf _ _ _ _ hc hwU hwA). }
      cbn. intros val hv.
      pose proof (mvp_usub_val val _ _ hs1). pose proof (mvp_usub_val val _ _ hs2). pose proof (hle val hv). lia.
Qed.
Lemma mvp_rev_tel mdecl idecl u :
  List.rev (ind_telescope mdecl idecl u) = subst_instance u (List.rev (ind_params mdecl ,,, ind_indices idecl)).
Proof. rewrite /ind_telescope /subst_instance /subst_instance_context /map_context_su. by rewrite map_rev. Qed.

Lemma mvp_mask_inst_forallb (P : Universe.t -> bool) U' mi u :
  forallb P u -> P U' -> forallb P (mvp_mask_inst U' mi u).
Proof.
  rewrite /mvp_mask_inst. induction mi as [|b mi IH] in u |- *; destruct u as [|x u]; cbn; try done.
  move=> /andP [hx hu] hU. rewrite (IH _ hu hU) andb_true_r. by destruct b.
Qed.

Lemma mvp_mask_inst_length U' mi u : #|mi| = #|u| -> #|mvp_mask_inst U' mi u| = #|u|.
Proof.
  rewrite /mvp_mask_inst. induction mi as [|b mi IH] in u |- *; destruct u as [|x u]; cbn; try done.
  intros [= h]. by rewrite (IH _ h).
Qed.

Lemma mvp_nupind_sound mi Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_nupind mi t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  destruct t as [| | | |s s' A| | | | | | | | | | | | | |]; cbn [mvp_nupind]; try discriminate.
  destruct s as [| |S0]; try discriminate. destruct s' as [| |U']; try discriminate.
  destruct A as [| | | | | | | | | |i u args| | | | | | | |]; try discriminate.
  destruct (lk _) as [[|mdecl]|] eqn:hl; try discriminate.
  destruct nth_error as [idecl|] eqn:hn; try discriminate.
  destruct (ind_variance mdecl) as [v|] eqn:hv; try discriminate.
  destruct (ind_universes mdecl) as [|c] eqn:hu; try discriminate.
  destruct (mvp_tsorts _) as [ls|] eqn:hts; [|discriminate].
  destruct (_ && _) eqn:hb; [|discriminate]. intros ht [= <-].
  move: hb => /andP [/andP [/andP [/andP [/andP [/andP [hlen hmask] hmov] hcs] hs0] hups] hX].
  apply eqb_eq in hlen. apply eqb_eq in hs0.
  set u' := mvp_mask_inst U' mi u in hcs hups hX |- *.
  destruct (subst_instance u' (ind_sort idecl)) as [| |X] eqn:eX; try discriminate.
  move/andP: hX => [hX1 hX2].
  destruct (inversion_tUp ht) as [hA [hs' hle]].
  destruct (PCUICAlphaAdmissible.inversion_tInd hA) as [mdecl0 [idecl0 [hw [hd [hc hinst]]]]].
  have hd0 : declared_inductive Σ i mdecl idecl.
  { split; [|exact hn]. apply lookup_global_Some_if_In.
    pose proof (hlk i.(inductive_mind) _ hl) as e. rewrite /lookup_env in e. exact e. }
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd) (declared_inductive_to_gen (wfΣ := wfΣ) hd0)) as [<- <-].
  have hle' : forall w, satisfies w (global_ext_constraints Σ) -> val w S0 <= val w U' := hle.
  have hall := mvp_tsorts_ctx_inst Σ Γ _ _ _ (mvp_tsorts_inst _ _ u hts) (eq_rect _ _ hinst _ (mvp_rev_tel mdecl idecl u)).
  destruct (mvp_upsort_args Γ S0 U' u u' ls args hs' hle' hups hall) as [h1 h2].
  have hinst' : ctx_inst (typing Σ) Γ (map2 (mvp_upsort u u') ls args) (List.rev (ind_telescope mdecl idecl u')).
  { rewrite mvp_rev_tel. exact (mvp_ctx_inst_tsorts Σ Γ _ _ _ (mvp_tsorts_inst _ _ u' hts) h1). }
  have hc' : consistent_instance_ext Σ (ind_universes mdecl) u'.
  { move: hc. rewrite /consistent_instance_ext /consistent_instance hu. move=> [hcl [hclen _]]. split; [|split].
    - apply mvp_mask_inst_forallb; [exact hcl|]. apply/LevelSet.subset_spec. apply subset_levels.
      intros lk0 hin. exact (hs' lk0 hin).
    - rewrite mvp_mask_inst_length //.
    - intros val _ x hx. apply UnivConstraintSet.is_empty_spec in hcs. exfalso. exact (hcs x hx). }
  have hcmp := mvp_maskb_cmp (global_ext_constraints Σ) v mi u U' hmask hlen.
  have heq : eq_sort Σ (subst_instance u' (ind_sort idecl)) (sType U').
  { rewrite eX. cbn. intros val hval.
    pose proof (mvp_usub_val val _ _ hX1). pose proof (mvp_ucov_val val _ _ _ hX2). pose proof (hle' val hval). lia. }
  rewrite hs0 in ht hle |- *.
  pose proof (conv_up_Ind typing Σ Γ i u u' args (map2 (mvp_upsort u u') ls args) mdecl idecl v (sType U')
    hw hd hv hmov hc hc' hcmp hinst hinst' h2 hs' hle heq) as cc.
  exact (PCUICNormalSound.conversion_retype wfΣ cc ht).
Qed.
End Sound.
End Step.
