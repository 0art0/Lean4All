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
  rw /subst_telescope /mapi. generalize 0 as n.
  induction D as [|[na b T sd] D IH] in ls |- *; intros n; cbn; [done|].
  destruct b; [discriminate|]. destruct T; try discriminate.
  destruct (mvp_tsorts D) as [ls'|] eqn:h; [|discriminate]. intros _.
  rw (IH ls' (S n) eq_refl). reflexivity.
Qed.

Lemma mvp_tsorts_inst D ls u : mvp_tsorts D = Some ls ->
  mvp_tsorts (subst_instance u D) = Some (map (subst_instance u) ls).
Proof.
  induction D as [|[na b T sd] D IH] in ls |- *; cbn; [by intros [= <-]|].
  destruct b; [discriminate|]. destruct T; try discriminate.
  destruct (mvp_tsorts D) as [ls'|] eqn:h; [|discriminate]. intros [= <-].
  cbn. rw (IH ls' eq_refl). reflexivity.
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
    rw (mvp_tsorts_subst _ _ _ _ h') in IH. constructor; [exact hi|exact (IH _ h')].
  - discriminate.
Qed.

Lemma mvp_ctx_inst_tsorts D ls args : mvp_tsorts D = Some ls ->
  All2 (fun a l => Σ ;;; Γ |- a : tSort l) args ls -> ctx_inst (typing Σ) Γ args D.
Proof.
  induction D as [|[na b T sd] D IH] in ls, args |- *; cbn.
  - intros [= <-] h. depelim h. constructor.
  - destruct b; [discriminate|]. destruct T; try discriminate.
    destruct (mvp_tsorts D) as [ls'|] eqn:h'; [|discriminate]. intros [= <-] h. depelim h.
    constructor; [exact t|]. rw (mvp_tsorts_subst _ _ _ _ h'). exact (IH _ _ eq_refl h).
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
  rw /mvp_mask_inst. induction v as [|vk v IH] in mi, u |- *; destruct mi as [|b mi]; destruct u as [|x u]; cbn; try discriminate.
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
    rw /mvp_upsort. destruct (subst_instance u l == subst_instance u' l) eqn:he.
    + apply eqb_eq in he. rw -he. split; constructor; try assumption. constructor.
    + rw /mvp_upsortb he in hb. cbn in hb.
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
Proof. rw /ind_telescope /subst_instance /subst_instance_context /map_context_su. by rw map_rev. Qed.

Lemma mvp_mask_inst_forallb (P : Universe.t -> bool) U' mi u :
  forallb P u -> P U' -> forallb P (mvp_mask_inst U' mi u).
Proof.
  rw /mvp_mask_inst. induction mi as [|b mi IH] in u |- *; destruct u as [|x u]; cbn; try done.
  move=> /andP [hx hu] hU. rw (IH _ hu hU) andb_true_r. by destruct b.
Qed.

Lemma mvp_mask_inst_length U' mi u : #|mi| = #|u| -> #|mvp_mask_inst U' mi u| = #|u|.
Proof.
  rw /mvp_mask_inst. induction mi as [|b mi IH] in u |- *; destruct u as [|x u]; cbn; try done.
  intros [= h]. by rw (IH _ h).
Qed.

Lemma mvp_nupind_sound mi Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_nupind mi t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  destruct t as [| | | |s s' A| | | | | | | | | | | | | | | ]; cbn [mvp_nupind]; try discriminate.
  destruct s as [| |S0]; try discriminate. destruct s' as [| |U']; try discriminate.
  destruct A as [| | | | | | | | | |i u args| | | | | | | | | ]; try discriminate.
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
    pose proof (hlk i.(inductive_mind) _ hl) as e. rw /lookup_env in e. exact e. }
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd) (declared_inductive_to_gen (wfΣ := wfΣ) hd0)) as [<- <-].
  have hle' : forall w, satisfies w (global_ext_constraints Σ) -> val w S0 <= val w U' := hle.
  have hall := mvp_tsorts_ctx_inst Σ Γ _ _ _ (mvp_tsorts_inst _ _ u hts) (eq_rect _ _ hinst _ (mvp_rev_tel mdecl idecl u)).
  destruct (mvp_upsort_args Γ S0 U' u u' ls args hs' hle' hups hall) as [h1 h2].
  have hinst' : ctx_inst (typing Σ) Γ (map2 (mvp_upsort u u') ls args) (List.rev (ind_telescope mdecl idecl u')).
  { rw mvp_rev_tel. exact (mvp_ctx_inst_tsorts Σ Γ _ _ _ (mvp_tsorts_inst _ _ u' hts) h1). }
  have hc' : consistent_instance_ext Σ (ind_universes mdecl) u'.
  { move: hc. rw /consistent_instance_ext /consistent_instance hu. move=> [hcl [hclen _]]. split; [|split].
    - apply mvp_mask_inst_forallb; [exact hcl|]. apply/LevelSet.subset_spec. apply subset_levels.
      intros lk0 hin. exact (hs' lk0 hin).
    - rw mvp_mask_inst_length //.
    - intros val _ x hx. apply UnivConstraintSet.is_empty_spec in hcs. exfalso. exact (hcs x hx). }
  have hcmp := mvp_maskb_cmp (global_ext_constraints Σ) v mi u U' hmask hlen.
  have heq : eq_sort Σ (subst_instance u' (ind_sort idecl)) (sType U').
  { rw eX. cbn. intros val hval.
    pose proof (mvp_usub_val val _ _ hX1). pose proof (mvp_ucov_val val _ _ _ hX2). pose proof (hle' val hval). lia. }
  rw hs0 in ht hle |- *.
  pose proof (conv_up_Ind typing Σ Γ i u u' args (map2 (mvp_upsort u u') ls args) mdecl idecl v (sType U')
    hw hd hv hmov hc hc' hcmp hinst hinst' h2 hs' hle heq) as cc.
  exact (PCUICNormalSound.conversion_retype wfΣ cc ht).
Qed.
End Sound.
End Step.

(** * Run 48: pushing an outer lift into a container whose telescope has arity entries

    [NestedMvpUpInd.mvp_nupind] (run 24) asks every entry of the telescope
    [rev (params ,,, indices)] to be a literal sort.  [mvp_nupinda] is the
    same step for a telescope read entry by entry at the two instances [u]
    and [u' := mvp_mask_inst U' mi u] ([mvp_uptel], which follows the
    substitutions of [ctx_inst], so dependent telescopes are read at the
    actual arguments).  For each argument [a], with [T] and [T'] the entry
    type at [u] and at [u'] ([mvp_upent]):
    - [T == T'] syntactically: the argument is kept ([up_shape_id]);
    - [T = tSort l], [T' = tSort l'] with [mvp_upsortb S0 U' l l']: the
      argument becomes [tUp l l' a] (the run 24 case, [up_shape_up]);
    - [T = tProd na sA (super l) A (tSort l)] and
      [T' = tProd na sA (super l') A (tSort l')], same name, domain sort and
      domain, [mvp_upsortb S0 U' l l'], the domain [A] syntactically an
      EARLIER argument whose entry type was [tSort sA], the binder relevance
      that of [sA]: the argument becomes the arity lift [tUpA T l' a]
      ([up_shape_upA], typed by [type_UpA]).
    This is the telescope of [sigT@{u v} (A : Type u) (P : A -> Type v)]:
    [Up (sigT@{u,v} A P)] becomes [sigT@{u,v'} A (tUpA (A -> Type v) v' P)].
    Everything else is the text of [mvp_nupind]; soundness
    ([mvp_nupinda_sound]) is FAS's [conv_up_Ind] then [conversion_retype],
    with no normalization or injectivity hypothesis.

    The flag [keep] leaves a lift on the moved node: the result is
    [tUp (ind_sort@[u']) U' (tInd i u' args')], a lift between two sorts
    that the step has just shown equal ([conv_up_refl], backwards).  A
    compiled occurrence needs it: the copy of a container occurrence lives
    in a capture-lifted sort, and the compiler rewrites the source of a
    lift whose source is literally the instantiated container sort (run
    41, [mvp_lcs]); without a lift node the bare copy reference would have
    to sit literally in the parameter sort [U']. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec PCUICWfUniverses PCUICGuardSpecification PCUICConversionBoundary.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICGlobalEnv PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnv PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound.
From Equations.Prop Require Import DepElim.
Set Default Goal Selector "!".

(** [known] lists the earlier arguments with their entry types at [u]. *)
Definition mvp_upknown (known : list (term * term)) (A : term) (sA : sort) : bool :=
  existsb (fun x => (x.1 == A) && (x.2 == tSort sA)) known.

Definition mvp_upent (S0 U' : Universe.t) (known : list (term * term)) (T T' a : term) : option term :=
  if T == T' then Some a else
  match T, T' with
  | tSort l, tSort l' => if mvp_upsortb S0 U' l l' then Some (tUp l l' a) else None
  | tProd na sA sB A (tSort l), tProd na' sA' sB' A' (tSort l') =>
    if (na' == na) && (sA' == sA) && (A' == A) && (sB == Sort.super l) && (sB' == Sort.super l')
       && mvp_upsortb S0 U' l l' && (relevance_of_sort sA == na.(binder_relevance))
       && mvp_upknown known A sA
    then Some (tUpA T l' a) else None
  | _, _ => None
  end.

Fixpoint mvp_uptel (S0 U' : Universe.t) (known : list (term * term)) (Δ Δ' : context) (args : list term)
    {struct args} : option (list term) :=
  match args, Δ, Δ' with
  | [], [], [] => Some []
  | a :: args, d :: Δ, d' :: Δ' =>
    match d.(decl_body), d'.(decl_body) with
    | None, None =>
      match mvp_upent S0 U' known d.(decl_type) d'.(decl_type) a with
      | Some a' =>
        option_map (cons a')
          (mvp_uptel S0 U' ((a, d.(decl_type)) :: known) (subst_telescope [a] 0 Δ) (subst_telescope [a'] 0 Δ') args)
      | None => None
      end
    | _, _ => None
    end
  | _, _, _ => None
  end.

Section Step.
Context (lk : kername -> option global_decl).

Definition mvp_nupinda (keep : bool) (mi : list bool) (t : term) : option term :=
  match t with
  | tUp (sType S0) (sType U') (tInd i u args) =>
    match lk i.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) i.(inductive_ind), mdecl.(ind_variance), mdecl.(ind_universes) with
      | Some idecl, Some v, Polymorphic_ctx c =>
        let u' := mvp_mask_inst U' mi u in
        let D := List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)) in
        if (#|mi| == #|u|) && mvp_maskb v mi && ind_movable i mdecl idecl
           && UnivConstraintSet.is_empty (subst_instance_cstrs u' c.2)
           && (sType S0 == subst_instance u idecl.(ind_sort))
           && match subst_instance u' idecl.(ind_sort) with
              | sType X => mvp_usub U' X && mvp_ucov X U' S0
              | _ => false
              end
        then option_map (fun args' => if keep then tUp (subst_instance u' idecl.(ind_sort)) (sType U') (tInd i u' args')
                                      else tInd i u' args')
               (mvp_uptel S0 U' [] (subst_instance u D) (subst_instance u' D) args)
        else None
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

Lemma mvp_upsortb_neq S0 U' l l' : (l == l') = false -> mvp_upsortb S0 U' l l' ->
  { A : Universe.t & { A' : Universe.t | l = sType A /\ l' = sType A' /\
    mvp_usub A S0 /\ mvp_usub U' A' /\ mvp_ucov A' U' A } }.
Proof.
  rw /mvp_upsortb. move=> ->. cbn [orb].
  destruct l as [| |A]; try discriminate. destruct l' as [| |A']; try discriminate.
  move=> /andP [/andP [h1 h2] h3]. exists A, A'. by repeat split.
Qed.

Lemma mvp_upknown_typed Γ known A sA :
  All (fun x => Σ ;;; Γ |- x.1 : x.2) known -> mvp_upknown known A sA -> Σ ;;; Γ |- A : tSort sA.
Proof.
  rw /mvp_upknown. induction 1 as [|[x Tx] k hx hk IH]; cbn [existsb fst snd]; [discriminate|].
  destruct ((x == A) && (Tx == tSort sA)) eqn:e; [|exact IH].
  intros _. move/andP: e => [e1 e2]. apply eqb_eq in e1, e2. subst. exact hx.
Qed.

Lemma mvp_upent_sound Γ S0 U' known T T' a a' :
  wf_local Σ Γ ->
  wf_universe Σ U' ->
  (forall v, satisfies v (global_ext_constraints Σ) -> val v S0 <= val v U') ->
  All (fun x => Σ ;;; Γ |- x.1 : x.2) known ->
  Σ ;;; Γ |- a : T ->
  mvp_upent S0 U' known T T' a = Some a' ->
  (Σ ;;; Γ |- a' : T') × up_shape a a'.
Proof.
  intros hw hwU hle hk ha. rw /mvp_upent.
  destruct (T == T') eqn:eT.
  { apply eqb_eq in eT. subst T'. intros [= <-]. split; [exact ha|constructor]. }
  destruct T as [| | |l| |na sA sB A B| | | | | | | | | | | | | | ]; try discriminate.
  - destruct T' as [| | |l'| | | | | | | | | | | | | | | | ]; try discriminate.
    destruct (mvp_upsortb S0 U' l l') eqn:hb; [|discriminate]. intros [= <-].
    have hne : (l == l') = false.
    { destruct (l == l') eqn:e; [|reflexivity]. apply eqb_eq in e. subst l'. by rw eqb_refl in eT. }
    destruct (mvp_upsortb_neq _ _ _ _ hne hb) as (X & X' & -> & -> & hs1 & hs2 & hc).
    have hwA : wf_universe Σ X := typing_wf_sort (positivity_stable := pst) (gcc := gcc) wfΣ ha.
    split; [|constructor].
    refine (type_Up _ _ _ (sType X) (sType X') ha _ _).
    { exact (mvp_ucov_wf _ _ _ _ hc hwU hwA). }
    cbn. intros val hv.
    pose proof (mvp_usub_val val _ _ hs1). pose proof (mvp_usub_val val _ _ hs2). pose proof (hle val hv). lia.
  - destruct B as [| | |l| | | | | | | | | | | | | | | | ]; try discriminate.
    destruct T' as [| | | | |na' sA' sB' A' B'| | | | | | | | | | | | | | ]; try discriminate.
    destruct B' as [| | |l'| | | | | | | | | | | | | | | | ]; try discriminate.
    destruct (_ && _) eqn:hb; [|discriminate]. intros [= <-].
    move: hb => /andP [/andP [/andP [/andP [/andP [/andP [/andP [e1 e2] e3] e4] e5] hb] er] hkn].
    apply eqb_eq in e1, e2, e3, e4, e5, er. subst na' sA' A' sB sB'.
    have hne : (l == l') = false.
    { destruct (l == l') eqn:e; [|reflexivity]. apply eqb_eq in e. subst l'. by rw eqb_refl in eT. }
    destruct (mvp_upsortb_neq _ _ _ _ hne hb) as (X & X' & -> & -> & hs1 & hs2 & hc).
    have tA : Σ ;;; Γ |- A : tSort sA := mvp_upknown_typed Γ known A sA hk hkn.
    have hwT := typing_wf_universes (positivity_stable := pst) (gcc := gcc) wfΣ ha.
    have hwA : wf_universe Σ X.
    { move: hwT => /andP [_ hT]. cbn in hT. move/and4P: hT => [_ _ _ hT]. exact (ssrbool.elimT (@wf_universeP Σ X) hT). }
    have hwX' : wf_universe Σ X' := mvp_ucov_wf _ _ _ _ hc hwU hwA.
    have hleq : leq_sort (global_ext_constraints Σ) (sType X) (sType X').
    { cbn. intros val hv.
      pose proof (mvp_usub_val val _ _ hs1). pose proof (mvp_usub_val val _ _ hs2). pose proof (hle val hv). lia. }
    have lA : lift_typing typing Σ Γ (j_vass_s na A sA).
    { split; [exact tt|]. exists sA. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
    have hw' : wf_local Σ (Γ ,, vass na sA A) by (apply All_local_env_snoc; [exact hw|exact lA]).
    have tP : forall Y, wf_universe Σ Y ->
      Σ ;;; Γ |- tProd na sA (Sort.super (sType Y)) A (tSort (sType Y)) : tSort (Sort.sort_of_product sA (Sort.super (sType Y))).
    { intros Y hY. refine (type_Prod _ _ _ _ _ _ _ lA _). exact (type_Sort _ _ (sType Y) hw' hY). }
    split; [|constructor].
    exact (type_UpA Σ Γ na sA (Sort.super (sType X)) A (tSort (sType X)) (sType X) (sType X') _ _ a
      ha (tP X hwA) eq_refl eq_refl hwX' hleq (tP X' hwX')).
Qed.

Lemma mvp_uptel_sound Γ S0 U' :
  wf_local Σ Γ ->
  wf_universe Σ U' ->
  (forall v, satisfies v (global_ext_constraints Σ) -> val v S0 <= val v U') ->
  forall args known Δ Δ' args',
  All (fun x => Σ ;;; Γ |- x.1 : x.2) known ->
  mvp_uptel S0 U' known Δ Δ' args = Some args' ->
  ctx_inst (typing Σ) Γ args Δ ->
  ctx_inst (typing Σ) Γ args' Δ' × All2 up_shape args args'.
Proof.
  intros hw hwU hle. induction args as [|a args IH]; intros known Δ Δ' args' hk; cbn [mvp_uptel].
  - destruct Δ; [|discriminate]. destruct Δ'; [|discriminate]. intros [= <-] _. split; constructor.
  - destruct Δ as [|[na b T sd] Δ]; [discriminate|].
    destruct Δ' as [|[na' b' T' sd'] Δ']; [discriminate|].
    cbn [decl_body decl_type]. destruct b; [discriminate|]. destruct b'; [discriminate|].
    destruct (mvp_upent S0 U' known T T' a) as [a'|] eqn:he; [|discriminate].
    destruct (mvp_uptel _ _ _ _ _ args) as [r|] eqn:hr; [|discriminate].
    intros [= <-] hi. depelim hi.
    destruct (mvp_upent_sound Γ S0 U' known T T' a a' hw hwU hle hk t0 he) as [h1 h2].
    destruct (IH ((a, T) :: known) _ _ r (All_cons (P := fun x => Σ ;;; Γ |- x.1 : x.2) (x := (a, T)) t0 hk) hr hi) as [h3 h4].
    split; [|constructor; assumption].
    exact (ctx_inst_ass (typing Σ) Γ na' sd' T' a' r Δ' h1 h3).
Qed.

Lemma mvp_nupinda_sound keep mi Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_nupinda keep mi t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  destruct t as [| | | |s s' A| | | | | | | | | | | | | | | ]; cbn [mvp_nupinda]; try discriminate.
  destruct s as [| |S0]; try discriminate. destruct s' as [| |U']; try discriminate.
  destruct A as [| | | | | | | | | |i u args| | | | | | | | | ]; try discriminate.
  destruct (lk _) as [[|mdecl]|] eqn:hl; try discriminate.
  destruct nth_error as [idecl|] eqn:hn; try discriminate.
  destruct (ind_variance mdecl) as [v|] eqn:hv; try discriminate.
  destruct (ind_universes mdecl) as [|c] eqn:hu; try discriminate.
  cbv zeta.
  destruct (_ && _) eqn:hb; [|discriminate].
  set u' := mvp_mask_inst U' mi u in hb |- *.
  destruct (mvp_uptel _ _ _ _ _ _) as [args'|] eqn:hup; [|discriminate]. intros ht [= <-].
  move: hb => /andP [/andP [/andP [/andP [/andP [hlen hmask] hmov] hcs] hs0] hX].
  apply eqb_eq in hlen. apply eqb_eq in hs0.
  destruct (subst_instance u' (ind_sort idecl)) as [| |X] eqn:eX; try discriminate.
  move/andP: hX => [hX1 hX2].
  destruct (inversion_tUp ht) as [hA [hs' hle]].
  destruct (PCUICAlphaAdmissible.inversion_tInd hA) as [mdecl0 [idecl0 [hw [hd [hc hinst]]]]].
  have hd0 : declared_inductive Σ i mdecl idecl.
  { split; [|exact hn]. apply lookup_global_Some_if_In.
    pose proof (hlk i.(inductive_mind) _ hl) as e. rw /lookup_env in e. exact e. }
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd) (declared_inductive_to_gen (wfΣ := wfΣ) hd0)) as [<- <-].
  have hle' : forall w, satisfies w (global_ext_constraints Σ) -> val w S0 <= val w U' := hle.
  destruct (mvp_uptel_sound Γ S0 U' hw hs' hle' args [] _ _ args' All_nil hup
    (eq_rect _ _ hinst _ (mvp_rev_tel mdecl idecl u))) as [h1 h2].
  have hinst' : ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')).
  { rw mvp_rev_tel. exact h1. }
  have hc' : consistent_instance_ext Σ (ind_universes mdecl) u'.
  { move: hc. rw /consistent_instance_ext /consistent_instance hu. move=> [hcl [hclen _]]. split; [|split].
    - apply mvp_mask_inst_forallb; [exact hcl|]. apply/LevelSet.subset_spec. apply subset_levels.
      intros lk0 hin. exact (hs' lk0 hin).
    - rw mvp_mask_inst_length //.
    - intros val _ x hx. apply UnivConstraintSet.is_empty_spec in hcs. exfalso. exact (hcs x hx). }
  have hcmp := mvp_maskb_cmp (global_ext_constraints Σ) v mi u U' hmask hlen.
  have heq : eq_sort Σ (subst_instance u' (ind_sort idecl)) (sType U').
  { rw eX. cbn. intros val hval.
    pose proof (mvp_usub_val val _ _ hX1). pose proof (mvp_ucov_val val _ _ _ hX2). pose proof (hle' val hval). lia. }
  rw hs0 in ht hle |- *.
  pose proof (conv_up_Ind typing Σ Γ i u u' args args' mdecl idecl v (sType U')
    hw hd hv hmov hc hc' hcmp hinst hinst' h2 hs' hle heq) as cc.
  destruct keep; [|exact (PCUICNormalSound.conversion_retype wfΣ cc ht)].
  have tI : Σ ;;; Γ |- tInd i u' args' : tSort (subst_instance u' (ind_sort idecl))
    := type_Ind Σ Γ i u' args' mdecl idecl hw hd hc' hinst'.
  have cr := conv_up_refl (gc := gc) typing Σ Γ (tInd i u' args') _ (sType U') tI hs' heq.
  rw -eX. refine (PCUICNormalSound.conversion_retype wfΣ _ ht).
  exact (conv_Trans typing Σ Γ _ _ _ _ (PCUICClosedTyp.wf_local_closed_context hw) cc (conv_Sym typing Σ Γ _ _ _ cr)).
Qed.
End Sound.
End Step.
