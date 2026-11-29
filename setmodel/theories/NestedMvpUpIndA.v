(* Distributed under the terms of the MIT license. *)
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
From MetaRocq.SetModel Require Import NestedMvpUpInd.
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
  rewrite /mvp_upsortb. move=> ->. cbn [orb].
  destruct l as [| |A]; try discriminate. destruct l' as [| |A']; try discriminate.
  move=> /andP [/andP [h1 h2] h3]. exists A, A'. by repeat split.
Qed.

Lemma mvp_upknown_typed Γ known A sA :
  All (fun x => Σ ;;; Γ |- x.1 : x.2) known -> mvp_upknown known A sA -> Σ ;;; Γ |- A : tSort sA.
Proof.
  rewrite /mvp_upknown. induction 1 as [|[x Tx] k hx hk IH]; cbn [existsb fst snd]; [discriminate|].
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
  intros hw hwU hle hk ha. rewrite /mvp_upent.
  destruct (T == T') eqn:eT.
  { apply eqb_eq in eT. subst T'. intros [= <-]. split; [exact ha|constructor]. }
  destruct T as [| | |l| |na sA sB A B| | | | | | | | | | | | |]; try discriminate.
  - destruct T' as [| | |l'| | | | | | | | | | | | | | |]; try discriminate.
    destruct (mvp_upsortb S0 U' l l') eqn:hb; [|discriminate]. intros [= <-].
    have hne : (l == l') = false.
    { destruct (l == l') eqn:e; [|reflexivity]. apply eqb_eq in e. subst l'. by rewrite eqb_refl in eT. }
    destruct (mvp_upsortb_neq _ _ _ _ hne hb) as (X & X' & -> & -> & hs1 & hs2 & hc).
    have hwA : wf_universe Σ X := typing_wf_sort (positivity_stable := pst) (gcc := gcc) wfΣ ha.
    split; [|constructor].
    refine (type_Up _ _ _ (sType X) (sType X') ha _ _).
    { exact (mvp_ucov_wf _ _ _ _ hc hwU hwA). }
    cbn. intros val hv.
    pose proof (mvp_usub_val val _ _ hs1). pose proof (mvp_usub_val val _ _ hs2). pose proof (hle val hv). lia.
  - destruct B as [| | |l| | | | | | | | | | | | | | |]; try discriminate.
    destruct T' as [| | | | |na' sA' sB' A' B'| | | | | | | | | | | | |]; try discriminate.
    destruct B' as [| | |l'| | | | | | | | | | | | | | |]; try discriminate.
    destruct (_ && _) eqn:hb; [|discriminate]. intros [= <-].
    move: hb => /andP [/andP [/andP [/andP [/andP [/andP [/andP [e1 e2] e3] e4] e5] hb] er] hkn].
    apply eqb_eq in e1, e2, e3, e4, e5, er. subst na' sA' A' sB sB'.
    have hne : (l == l') = false.
    { destruct (l == l') eqn:e; [|reflexivity]. apply eqb_eq in e. subst l'. by rewrite eqb_refl in eT. }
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
  destruct t as [| | | |s s' A| | | | | | | | | | | | | |]; cbn [mvp_nupinda]; try discriminate.
  destruct s as [| |S0]; try discriminate. destruct s' as [| |U']; try discriminate.
  destruct A as [| | | | | | | | | |i u args| | | | | | | |]; try discriminate.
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
    pose proof (hlk i.(inductive_mind) _ hl) as e. rewrite /lookup_env in e. exact e. }
  destruct (PCUICGlobalEnv.declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) hd) (declared_inductive_to_gen (wfΣ := wfΣ) hd0)) as [<- <-].
  have hle' : forall w, satisfies w (global_ext_constraints Σ) -> val w S0 <= val w U' := hle.
  destruct (mvp_uptel_sound Γ S0 U' hw hs' hle' args [] _ _ args' All_nil hup
    (eq_rect _ _ hinst _ (mvp_rev_tel mdecl idecl u))) as [h1 h2].
  have hinst' : ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')).
  { rewrite mvp_rev_tel. exact h1. }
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
  pose proof (conv_up_Ind typing Σ Γ i u u' args args' mdecl idecl v (sType U')
    hw hd hv hmov hc hc' hcmp hinst hinst' h2 hs' hle heq) as cc.
  destruct keep; [|exact (PCUICNormalSound.conversion_retype wfΣ cc ht)].
  have tI : Σ ;;; Γ |- tInd i u' args' : tSort (subst_instance u' (ind_sort idecl))
    := type_Ind Σ Γ i u' args' mdecl idecl hw hd hc' hinst'.
  have cr := conv_up_refl (gc := gc) typing Σ Γ (tInd i u' args') _ (sType U') tI hs' heq.
  rewrite -eX. refine (PCUICNormalSound.conversion_retype wfΣ _ ht).
  exact (conv_Trans typing Σ Γ _ _ _ _ (PCUICClosedTyp.wf_local_closed_context hw) cc (conv_Sym typing Σ Γ _ _ _ cr)).
Qed.
End Sound.
End Step.
