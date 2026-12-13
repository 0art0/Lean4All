(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICSigmaCalculus PCUICLiftSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets
  ModelWfRec ModelEqAt ConsistencySpec SupportedPositivity.

(** * Recursive inductive types in the model

    A block whose constructors mention it denotes the least fixed point of
    the operator that sends an interpretation of the block's types to the
    sets of constructor values their telescopes admit under it.  The fixed
    point is taken impredicatively over predicates on (valuation, body,
    arguments, value), so no set of all arguments is needed; a fibre is cut
    out of a bound by comprehension.  The operator is monotone because the
    block occurs strictly positively in the types of its constructors. *)

Module ModelRecursive (Import Z : IZFU).
Include ModelEqAt.ModelEqAt Z.
Import L.

Set Default Goal Selector "!".

(** ** Structural semantic positivity

    [mpos_arg] reads block-free fields and recursive product/let spines.
    The shape restriction excludes general head reduction; harmless lets
    are handled using substitution and the existing semantic let rule. *)

Inductive mpos_arg (kn : kername) (mdecl : mutual_inductive_body) (Γ : context) : term -> Type :=
| mpos_closed ty : no_ind_occ kn ty -> mpos_arg kn mdecl Γ ty
| mpos_concl l ind idecl :
    #|l| = ind_realargs idecl -> All (fun t => is_true (no_ind_occ kn t)) l ->
    mdecl_at_i kn mdecl idecl ind ->
    mpos_arg kn mdecl Γ (tInd ind (abstract_ind_instance mdecl) l)
| mpos_let na s b ty ty' T :
    mpos_arg kn mdecl Γ (subst [b] 0 ty') ->
    mpos_arg kn mdecl Γ (tLetIn na s b ty ty' T)
| mpos_ass na sA sB ty ty' :
    no_ind_occ kn ty ->
    mpos_arg kn mdecl (vass na sA ty :: Γ) ty' ->
    mpos_arg kn mdecl Γ (tProd na sA sB ty ty')
(* run 103 (D99-1): an explicit universe lift of a positive argument; the
   model erases lifts ([interp] of [tUp _ _ A] is [interp] of [A]). *)
| mpos_up s s' ty :
    mpos_arg kn mdecl Γ ty ->
    mpos_arg kn mdecl Γ (tUp s s' ty).

(** On an accepted recursive spine, a head step can only unfold a let.
    Preserve its shape and rebuild semantic positivity with [mpos_let]. *)
Lemma positivity_step_shape kn mdecl Σ Γ t u :
  positivity_step Σ Γ t u -> prod_ind_shape kn t ->
  prod_ind_shape kn u * (mpos_arg kn mdecl Γ u -> mpos_arg kn mdecl Γ t).
Proof.
  destruct 1; intros shape; cbn in shape; try discriminate;
    try solve [rw prod_ind_shape_mkApps_fix in shape; discriminate].
  split.
  - exact (prod_ind_shape_zeta kn na sB b B t T shape).
  - intros positive. now apply mpos_let.
Qed.

Lemma positivity_reduction_shape kn mdecl Σ Γ t u :
  positivity_reduction Σ Γ t u -> prod_ind_shape kn t ->
  prod_ind_shape kn u * (mpos_arg kn mdecl Γ u -> mpos_arg kn mdecl Γ t).
Proof.
  induction 1 as [t|t u v step rest IH]; intros shape.
  - split; [exact shape|trivial].
  - destruct (positivity_step_shape kn mdecl Σ Γ t u step shape) as [hu back].
    destruct (IH hu) as [hv back']. split; [exact hv|].
    intros positive. exact (back (back' positive)).
Qed.

Lemma mpos_of_positive {Σ kn mdecl Γ t} :
  positive_cstr_arg Σ kn mdecl Γ t ->
  no_ind_occ kn t || prod_ind_shape kn t -> mpos_arg kn mdecl Γ t.
Proof.
  induction 1 as [Γ ty hty|Γ l ind idecl hl hall hat|Γ na s b ty ty' T _ IH
                 |Γ na sA sB ty ty' hty _ IH|Γ ty ty' hr _ IH|Γ s s' ty _ IH]; intros hpre.
  - apply mpos_closed. unfold no_block_occ in hty. now rtoProp.
  - apply (mpos_concl _ _ _ _ _ idecl); [exact hl| |exact hat].
    eapply All_impl; [exact hall|]. intros x [hx]. unfold no_block_occ in hx. now rtoProp.
  - destruct (no_ind_occ kn (tLetIn na s b ty ty' T)) eqn:h; [exact (mpos_closed _ _ _ _ h)|].
    apply mpos_let, IH. apply orb_true_iff. right.
    apply prod_ind_shape_zeta with (na := na) (s := s) (A := ty) (T := T).
    exact hpre.
  - destruct (no_ind_occ kn (tProd na sA sB ty ty')) eqn:h; [exact (mpos_closed _ _ _ _ h)|].
    apply mpos_ass; [unfold no_block_occ in hty; now rtoProp|]. apply IH.
    cbn in hpre. now rw hpre orb_true_r.
  - destruct (no_ind_occ kn ty) eqn:h; [exact (mpos_closed _ _ _ _ h)|]. cbn in hpre.
    change (positivity_reduction Σ Γ ty ty') in hr.
    destruct (positivity_reduction_shape _ mdecl _ _ _ _ hr hpre) as [shape back].
    apply back, IH. apply orb_true_iff. now right.
  - (* A lift is not of the shape [forall Δ, I ...]: it is block-free. *)
    destruct (no_ind_occ kn (tUp s s' ty)) eqn:h; [exact (mpos_closed _ _ _ _ h)|discriminate hpre].
Qed.

Lemma mpos_of_comparison {cf : checker_flags} {gc : GuardChecker} {Σ kn mdecl Γ t} :
  comparison_positive_argument (convSpec0 typing) Σ kn mdecl [] Γ t ->
  no_ind_occ kn t || prod_ind_shape kn t -> mpos_arg kn mdecl Γ t.
Proof.
 revert Γ t. fix IH 3. intros Γ t positive hpre.
 destruct (no_ind_occ kn t) eqn:absent; [exact (mpos_closed _ _ _ _ absent)|].
 cbn in hpre. depelim positive.
 - apply mpos_closed. unfold no_block_occ in i. now rtoProp.
 - eapply mpos_concl; [eassumption| |eassumption].
   eapply All_impl; [eassumption|]. intros x [hx]. unfold no_block_occ in hx. now rtoProp.
 - apply mpos_ass; [unfold no_block_occ in i; now rtoProp|].
   apply (IH _ _ positive). cbn in hpre. now rw hpre orb_true_r.
 - apply mpos_let. apply (IH _ _ positive). apply orb_true_iff. right.
   eapply prod_ind_shape_zeta; exact hpre.
 - change (positivity_reduction Σ Γ t reduct) in p.
   destruct (positivity_reduction_shape _ mdecl _ _ _ _ p hpre) as [shape back].
   apply back. apply (IH _ _ positive). apply orb_true_iff. now right.
 - contradiction.
 - cbn in hpre. apply eqb_eq in hpre. contradiction.
 - (* A lift is not of the shape [forall Δ, I ...]. *)
   discriminate hpre.
 - (* Neither is an arity lift. *)
   discriminate hpre.
Qed.

(** ** Positive occurrences are monotone

    The genv a block's constructors are interpreted in, with the block's
    types read off a family [R].  Everything else is the genv [g0]. *)

Section Positive.
  Context (g0 : genv) (kn : kername) (bnd : nat -> ZFSet).

  Definition fib (R : fam) (j : nat) (args : list ZFSet) : ZFSet :=
    { x ϵ bnd j ∣ R j args x }.

  Definition gfam (R : fam) : genv :=
    mk_genv g0.(g_const)
      (fun ind u v args =>
         if ind.(inductive_mind) == kn
         then fib R ind.(inductive_ind) args
         else g0.(g_ind) ind u v args)
      g0.(g_ctor) g0.(g_branch).

  Lemma fib_mono R R' j args : fam_le R R' -> fib R j args ⊂ fib R' j args.
  Proof.
    intros hR x hx. apply ZFincomp in hx. destruct hx as [hb hx].
    apply ZFincomp. split; [exact hb|exact (hR j args x hx)].
  Qed.

  Lemma gfam_agree R R' : genv_agree (fun c => negb (kn == c)) (gfam R) (gfam R').
  Proof.
    have fr : forall c, negb (kn == c) -> (c == kn) = false.
    { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
    split; [|split; [|split]]; intros *; cbn; try (intros; reflexivity).
    intros h. now rw (fr _ h).
  Qed.

  Lemma interp_gfam_noocc R R' v γ t :
    no_ind_occ kn t -> interp (gfam R) v γ t ≡ interp (gfam R') v γ t.
  Proof.
    intros h. apply (interp_genv_noocc (gfam R) (gfam R') v t γ kn); [|exact (gfam_agree R R')|exact h].
    intros; reflexivity.
  Qed.

  Lemma map_interp_gfam_noocc R R' v γ l :
    All (fun t => no_ind_occ kn t) l -> map (interp (gfam R) v γ) l ≡ map (interp (gfam R') v γ) l.
  Proof.
    induction 1 as [|t l ht _ IH]; [reflexivity|].
    exact (fequal2 (fun x y => x :: y) (interp_gfam_noocc R R' v γ t ht) IH).
  Qed.

  Lemma no_block_occ_noocc Γ t : is_true (no_block_occ kn Γ t) -> no_ind_occ kn t.
  Proof. unfold no_block_occ. intros h. rtoProp. assumption. Qed.

  (** A strictly positive argument type grows with the family. *)
  Lemma pos_arg_mono mdecl Γ t :
    mpos_arg kn mdecl Γ t ->
    forall R R', fam_le R R' -> forall v γ, interp (gfam R) v γ t ⊂ interp (gfam R') v γ t.
  Proof.
    induction 1 as [Γ ty hty|Γ l ind idecl hl hall hat|Γ na s b ty ty' T _ IH|Γ na sA sB ty ty' hty _ IH|Γ su su' ty _ IH];
      intros R R' hR v γ x hx.
    - refine (transpS (fun X => x ∈ X) (interp_gfam_noocc R R' v γ ty _) hx).
      exact hty.
    - destruct hat as [hkn _]. cbn in hx |- *. rw hkn eqb_refl in hx |- *.
      apply (fib_mono R R' _ _ hR).
      refine (transpS (fun a => x ∈ fib R _ a) (map_interp_gfam_noocc R R' v γ l _) hx).
      eapply All_impl; [exact hall|]. intros t ht. exact ht.
    - cbn in hx |- *.
      refine (transpS (fun X => x ∈ X) (interp_subst0 _ _ _ _ _) _).
      apply (IH R R' hR v γ).
      exact (transpS (fun X => x ∈ X) (sym (interp_subst0 _ _ _ _ _)) hx).
    - have hA := interp_gfam_noocc R R' v γ ty hty.
      cbn in hx |- *. destruct (Sort.is_propositional sB).
      + apply ZFincomp in hx. destruct hx as [h1 h2]. apply ZFincomp. split; [exact h1|].
        intros a ha. apply (IH R R' hR v (scons a γ)).
        exact (h2 a (transpS (fun X => a ∈ X) (sym hA) ha)).
      + apply ZFincomp in hx. destruct hx as [h1 h2]. apply ZFincomp. split.
        * exact (transpS (fun X => x ∈ X ⇒ 𝕍 _) hA h1).
        * intros a ha. have ha' := transpS (fun X => a ∈ X) (sym hA) ha.
          refine (transpS (fun X => setAppArr X (𝕍 _) x a ∈ _) hA _).
          exact (IH R R' hR v (scons a γ) _ (h2 a ha')).
    - cbn in hx |- *. exact (IH R R' hR v γ x hx).
  Qed.
End Positive.

(** ** Positivity of a telescope

    The positivity of a constructor's type, read off as a telescope: every
    assumption's type is strictly positive once the [let]s before it are
    substituted, and so is the conclusion. *)

Inductive postel (kn : kername) (mdecl : mutual_inductive_body) (i : nat) :
    list context_decl -> term -> Type :=
| pt_nil (Σ : global_env_ext) Γ t :
    (forall ind u args, t = tInd ind u args -> All (fun occurrence_term => MRSquash.Box (no_block_occ kn Γ occurrence_term)) args) ->
    postel kn mdecl i [] t
| pt_ass Γ d T t : d.(decl_body) = None -> mpos_arg kn mdecl Γ d.(decl_type) ->
    postel kn mdecl i T t -> postel kn mdecl i (d :: T) t
| pt_def d b T t : d.(decl_body) = Some b -> no_ind_occ kn b ->
    postel kn mdecl i (subst_telescope [b] 0 T) (subst [b] #|T| t) -> postel kn mdecl i (d :: T) t.

Lemma plain_tel_subst kn b k Δ :
  no_ind_occ kn b -> plain_tel kn Δ -> plain_tel kn (subst_context [b] k Δ).
Proof.
  intros hb. apply plain_tel_subst_values. cbn. now rw hb.
Qed.

Lemma postel_of {cf : checker_flags} {gc : GuardChecker} Σ kn mdecl i n : forall Γ Δ s t, #|Δ| = n -> plain_tel kn Δ ->
  comparison_positive_constructor (convSpec0 typing) Σ kn mdecl i Γ (it_mkProd_or_LetIn Δ s t) -> postel kn mdecl i (List.rev Δ) t.
Proof.
  induction n as [n IH] using (well_founded_induction_type Wf_nat.lt_wf). intros Γ Δ s t hn hpl h.
  destruct Δ as [|d Δ'] using rev_ind; [|].
  - apply (pt_nil _ _ _ Σ Γ t). intros ind u args ->. now inversion h.
  -
  rw List.rev_app_distr. cbn [List.rev app].
  rw it_mkProd_or_LetIn_app in h. cbn in h. unfold mkProd_or_LetIn in h.
  rw length_app in hn. cbn in hn.
  pose proof (proj1 (Forall_app _ _ _ hpl)) as hpl'.
  pose proof (Forall_inv (proj2 (Forall_app _ _ _ hpl))) as hpd.
  pose proof (proj1 hpd) as hd1. pose proof (proj2 hpd) as hd2. cbv beta in hd1, hd2.
  destruct (decl_body d) as [b|] eqn:hb.
  + inversion h as [| | ? ? ? ? ? ? h']; subst.
    rw subst_it_mkProd_or_LetIn in h'. cbn in h'.
    apply (pt_def _ _ _ d b); [exact hb|exact hd1|].
    rw subst_telescope_subst_context List.length_rev. rw Nat.add_0_r in h'.
    exact (IH #|Δ'| ltac:(lia) Γ _ _ _ (subst_context_length _ _ _)
             (plain_tel_subst _ _ _ _ hd1 hpl') h').
  + inversion h as [| ? ? ? ? ? ha h' |]; subst.
    exact (pt_ass _ _ _ _ _ _ _ hb (mpos_of_comparison ha (hd2 eq_refl))
             (IH #|Δ'| ltac:(lia) _ Δ' _ t eq_refl hpl' h')).
Qed.

Section PosSem.
  Context (g0 : genv) (kn : kername) (bnd : nat -> ZFSet).
  Context (mdecl : mutual_inductive_body) (i : nat).

  Lemma subst_env0 g v b E : forall n, subst_env g v [b] 0 E n ≡ scons (interp g v E b) E n.
  Proof.
    intros n. refine (trans (subst_env_single g v b 0 E n) _). refine (trans (ins_0 _ _ n) _).
    apply scons_ext; [|intros; reflexivity]. apply interp_ext. intros m. reflexivity.
  Qed.

  Lemma tsat_subst_tel g v b T E bs :
    tsat g v (subst_telescope [b] 0 T) E bs ↔ tsat g v T (scons (interp g v E b) E) bs.
  Proof.
    have e : subst_telescope [b] 0 T = map_tel (fun j => subst [b] (j + 0)) T by reflexivity.
    rw e. refine (bi_trans (fstS (map_tel_sem g v _ T _ _ bs (sem_shift_subst g v [b] 0 E))) _).
    split; apply tsat_ext; intros n; [|apply sym]; apply subst_env0.
  Qed.

  (** The values of the conclusion's arguments, past the [let]s substituted
      away, are the same as before. *)
  Lemma interp_subst_tel_concl g v b T E bs t :
    interp g v (tenv g v (subst_telescope [b] 0 T) E bs) (subst [b] #|T| t) ≡
    interp g v (tenv g v T (scons (interp g v E b) E) bs) t.
  Proof.
    have e : subst_telescope [b] 0 T = map_tel (fun j => subst [b] (j + 0)) T by reflexivity.
    refine (trans (interp_subst g v _ _ _ _) _). apply interp_ext. intros m.
    unfold subst_env. destruct (Nat.ltb_spec m #|T|) as [hm|hm].
    - rw e. refine (trans (sndS (map_tel_sem g v _ T _ _ bs (sem_shift_subst g v [b] 0 E)) m hm) _).
      apply tenv_ext. apply subst_env0.
    - cbn [length]. destruct (Nat.ltb_spec (m - #|T|) 1) as [h1|h1].
      + replace m with (#|T| + 0) by lia. replace (#|T| + 0 - #|T|) with 0 by lia.
        refine (trans _ (sym (tenv_shift g v T _ bs 0))). cbn.
        apply interp_ext. intros n.
        have hl : #|subst_telescope [b] 0 T| = #|T| by (rw e; unfold map_tel; now rw mapi_length).
        rw -hl. exact (tenv_shift g v _ E bs n).
      + replace m with (#|T| + S (m - #|T| - 1)) by lia.
        refine (trans _ (sym (tenv_shift g v T _ bs _))). cbn.
        replace (#|T| + S (m - #|T| - 1) - 1) with (#|T| + (m - #|T| - 1)) by lia.
        have hl : #|subst_telescope [b] 0 T| = #|T| by (rw e; unfold map_tel; now rw mapi_length).
        rw -{1}hl. exact (tenv_shift g v _ E bs _).
  Qed.

  Lemma postel_mono T t :
    postel kn mdecl i T t -> forall ind u l, t = tInd ind u l ->
    forall R R', fam_le R R' -> forall v γ bs,
      (tsat (gfam g0 kn bnd R) v T γ bs -> tsat (gfam g0 kn bnd R') v T γ bs) ∧
      map (interp (gfam g0 kn bnd R) v (tenv (gfam g0 kn bnd R) v T γ bs)) l ≡
      map (interp (gfam g0 kn bnd R') v (tenv (gfam g0 kn bnd R') v T γ bs)) l.
  Proof.
    induction 1 as [Σ0 Γ t hp|Γ d T t hb ha _ IH|d b T t hb free _ IH];
      intros ind u l -> R R' hR v γ bs.
    - split; [easy|]. cbn.
      have hl := hp ind u l eq_refl.
      apply map_interp_gfam_noocc.
      eapply All_impl; [exact hl|]. intros t ht. exact (no_block_occ_noocc _ _ _ (MRSquash.unbox ht)).
    - cbn. rw hb. destruct (IH ind u l eq_refl R R' hR v (scons (hd ∅ bs) γ) (tl bs)) as [h1 h2].
      split; [|exact h2]. intros [hx hs]. split; [|exact (h1 hs)].
      exact (pos_arg_mono g0 kn bnd mdecl Γ _ ha R R' hR v γ _ hx).
    - cbn. rw hb.
      destruct (IH ind u (map (subst [b] #|T|) l) eq_refl R R' hR v γ bs) as [h1 h2]. split.
      + intros h. apply (tsat_subst_tel _ v b T γ bs).
        apply h1. apply (tsat_subst_tel _ v b T γ bs). exact h.
      + assert (hc : forall g, map (interp g v (tenv g v (subst_telescope [b] 0 T) γ bs))
                                 (map (subst [b] #|T|) l) ≡
                            map (interp g v (tenv g v T (scons (interp g v γ b) γ) bs)) l).
        { intros g. rw map_map. clear h1 h2 IH. induction l as [|t l IHl]; [reflexivity|].
          exact (fequal2 (fun x y => x :: y) (interp_subst_tel_concl _ _ _ _ _ _ _) IHl). }
        exact (trans (sym (hc _)) (trans h2 (hc _))).
  Qed.
End PosSem.

(** ** Two interpretations of a block

    The same reasoning, for two global interpretations that agree on
    everything but the block, where the first's types of the block, at the
    block's own instance, are included in the second's.  This covers both a
    growing family and the comparison of the fixed point with the global
    interpretation it ends up in. *)

Section Pos2.
  Context (kn : kername) (mdecl : mutual_inductive_body) (g1 g2 : genv) (v : valuation).
  Context (hc : forall c u v', g1.(g_const) c u v' ≡ g2.(g_const) c u v').
  Context (ha : genv_agree (fun c => negb (kn == c)) g1 g2).
  Context (hk : forall ind args, ind.(inductive_mind) = kn ->
    g1.(g_ind) ind (abstract_ind_instance mdecl) v args ⊂
    g2.(g_ind) ind (abstract_ind_instance mdecl) v args).

  Lemma noocc_eq2 γ t : no_ind_occ kn t -> interp g1 v γ t ≡ interp g2 v γ t.
  Proof. intros h. exact (interp_genv_noocc g1 g2 v t γ kn hc ha h). Qed.

  Lemma map_noocc_eq2 γ l : All (fun t => no_ind_occ kn t) l ->
    map (interp g1 v γ) l ≡ map (interp g2 v γ) l.
  Proof.
    induction 1 as [|t l ht _ IH]; [reflexivity|].
    exact (fequal2 (fun x y => x :: y) (noocc_eq2 γ t ht) IH).
  Qed.

  Lemma pos_arg_sub2 Γ t :
    mpos_arg kn mdecl Γ t -> forall γ, interp g1 v γ t ⊂ interp g2 v γ t.
  Proof.
    induction 1 as [Γ ty hty|Γ l ind idecl hl hall hat|Γ na s b ty ty' T _ IH|Γ na sA sB ty ty' hty _ IH|Γ su su' ty _ IH];
      intros γ x hx.
    - exact (transpS (fun X => x ∈ X) (noocc_eq2 γ ty hty) hx).
    - destruct hat as [hkn _]. cbn in hx |- *.
      apply (hk ind _ hkn).
      refine (transpS (fun a => x ∈ g_ind g1 ind _ v a) (map_noocc_eq2 γ l _) hx).
      eapply All_impl; [exact hall|]. intros t ht. exact ht.
    - cbn in hx |- *.
      refine (transpS (fun X => x ∈ X) (interp_subst0 _ _ _ _ _) _).
      apply (IH γ).
      exact (transpS (fun X => x ∈ X) (sym (interp_subst0 _ _ _ _ _)) hx).
    - have hA := noocc_eq2 γ ty hty.
      cbn in hx |- *. destruct (Sort.is_propositional sB).
      + apply ZFincomp in hx. destruct hx as [h1 h2]. apply ZFincomp. split; [exact h1|].
        intros a ha'. apply (IH (scons a γ)).
        exact (h2 a (transpS (fun X => a ∈ X) (sym hA) ha')).
      + apply ZFincomp in hx. destruct hx as [h1 h2]. apply ZFincomp. split.
        * exact (transpS (fun X => x ∈ X ⇒ 𝕍 _) hA h1).
        * intros a ha'. have ha'' := transpS (fun X => a ∈ X) (sym hA) ha'.
          refine (transpS (fun X => setAppArr X (𝕍 _) x a ∈ _) hA _).
          exact (IH (scons a γ) _ (h2 a ha'')).
    - cbn in hx |- *. exact (IH γ x hx).
  Qed.

  Lemma postel_sub2 i T t :
    postel kn mdecl i T t -> forall ind u l, t = tInd ind u l -> forall γ bs,
      (tsat g1 v T γ bs -> tsat g2 v T γ bs) ∧
      map (interp g1 v (tenv g1 v T γ bs)) l ≡ map (interp g2 v (tenv g2 v T γ bs)) l.
  Proof.
    induction 1 as [Σ0 Γ t hp|Γ d T t hb hpa _ IH|d b T t hb free _ IH]; intros ind u l -> γ bs.
    - split; [easy|]. cbn.
      have hl := hp ind u l eq_refl.
      apply map_noocc_eq2.
      eapply All_impl; [exact hl|]. intros t ht. exact (no_block_occ_noocc _ _ _ (MRSquash.unbox ht)).
    - cbn. rw hb. destruct (IH ind u l eq_refl (scons (hd ∅ bs) γ) (tl bs)) as [h1 h2].
      split; [|exact h2]. intros [hx hs]. split; [|exact (h1 hs)].
      exact (pos_arg_sub2 Γ _ hpa γ _ hx).
    - cbn. rw hb.
      destruct (IH ind u (map (subst [b] #|T|) l) eq_refl γ bs) as [h1 h2]. split.
      + intros h. apply (tsat_subst_tel _ v b T γ bs).
        apply h1. apply (tsat_subst_tel _ v b T γ bs). exact h.
      + assert (hcc : forall g, map (interp g v (tenv g v (subst_telescope [b] 0 T) γ bs))
                                 (map (subst [b] #|T|) l) ≡
                            map (interp g v (tenv g v T (scons (interp g v γ b) γ) bs)) l).
        { intros g. rw map_map. clear h1 h2 IH. induction l as [|t l IHl]; [reflexivity|].
          exact (fequal2 (fun x y => x :: y) (interp_subst_tel_concl (fun _ => ∅) _ _ _ _ _ _ _) IHl). }
        exact (trans (sym (hcc _)) (trans h2 (hcc _))).
  Qed.
End Pos2.

(** ** Pointwise equal global interpretations *)

Definition genv_eq (g g' : genv) : SProp :=
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ∧
  (forall ind u v args, g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ∧
  (forall ind k u v args, g.(g_ctor) ind k u v args ≡ g'.(g_ctor) ind k u v args) ∧
  (forall ind k u v pv cv, g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) ind k u v pv cv).

Lemma map_interp_box g g' v γ l :
  All (fun t => Box (forall γ, interp g v γ t ≡ interp g' v γ t)) l ->
  map (interp g v γ) l ≡ map (interp g' v γ) l.
Proof.
  induction 1 as [|t l [h] _ IH]; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (h γ) IH).
Qed.

Lemma interp_genv_eq_box g g' v t : genv_eq g g' -> Box (forall γ, interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hg.
  induction t using term_forall_list_ind; constructor; intros γ;
    destruct hg as [hc [hi [hk hb]]]; cbn in *; try reflexivity.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply IHt1|intros a _; now apply IHt2].
    + apply setPi_ext; [now apply IHt1|intros a _; now apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|intros a _; now apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _) _). apply interp_ext.
    intros [|j0]; [now apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ) (IHt4 γ)).
  - now apply hc.
  - refine (trans (fequal (g_ind g i u v) _) (hi i u v _)).
    apply map_interp_box. exact X.
  - refine (trans (fequal (g_ctor g i n u v) _) (hk i n u v _)).
    apply map_interp_box. exact X.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g' v γ ind p l (map (interp g' v γ) (pparams p)) (interp g' v γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_interp_box. exact hpars.
    + now apply IHt.
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j.
      refine (trans (h _) _). apply interp_ext.
      intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
      exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _)).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ)).
  - apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. apply h.
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor. intros vals. apply h.
  - destruct IHt as [IHt]. exact (IHt γ).
  - destruct IHt2 as [IHt2]. exact (IHt2 γ).
  - apply interp_native_ext. intros ctor arguments. apply hk.
  - (* string literal *) destruct IHt as [IHt]. exact (IHt γ).
Qed.

Lemma tagree_trans g1 v1 g2 v2 g3 v3 T :
  tagree g1 v1 g2 v2 T -> tagree g2 v2 g3 v3 T -> tagree g1 v1 g3 v3 T.
Proof.
  induction T as [|d T IH]; cbn; [intros; exact ttS|].
  destruct (decl_body d).
  - intros [h1 [h2 h3]] [h1' [h2' h3']]. split; [intros γ; exact (trans (h1 γ) (h1' γ))|].
    split; [intros γ; exact (trans (h2 γ) (h2' γ))|exact (IH h3 h3')].
  - intros [h1 h3] [h1' h3']. split; [intros γ; exact (trans (h1 γ) (h1' γ))|exact (IH h3 h3')].
Qed.

Lemma tagree_genv_eq g g' v T : genv_eq g g' -> tagree g v g' v T.
Proof.
  intros hg. induction T as [|d T IH]; cbn; [exact ttS|].
  split; [intros γ; destruct (interp_genv_eq_box g g' v (decl_type d) hg) as [h]; exact (h γ)|].
  destruct (decl_body d) as [b|]; [|exact IH].
  split; [intros γ; destruct (interp_genv_eq_box g g' v b hg) as [h]; exact (h γ)|exact IH].
Qed.

Lemma ind_agree_genv_eq g g' v mdecl idecl : genv_eq g g' -> ind_agree g v g' v mdecl idecl.
Proof.
  intros hg. split; [exact (tagree_genv_eq _ _ _ _ hg)|].
  intros k cdecl _. split; [exact (tagree_genv_eq _ _ _ _ hg)|].
  intros γ. induction (cstr_indices cdecl) as [|t l IH]; [reflexivity|].
  destruct (interp_genv_eq_box g g' v t hg) as [h].
  exact (fequal2 (fun x y => x :: y) (h γ) IH).
Qed.

(** ** An inductive type at a valuation *)

Definition ind_sem_v (g : genv) mdecl idecl (w : valuation) (args : list ZFSet) : ZFSet :=
  let pv := firstn mdecl.(ind_npars) args in
  { x ϵ ind_carrier g w mdecl idecl pv ∣ is_ctor_val g w mdecl idecl pv (skipn mdecl.(ind_npars) args) x }.

Lemma ind_sem_v_eq g mdecl idecl u v args :
  ind_sem g mdecl idecl u v args = ind_sem_v g mdecl idecl (subst_instance_valuation u v) args.
Proof. reflexivity. Qed.

Lemma ctor_in_carrier g w mdecl idecl pv iv k bs :
  ctor_fits g w mdecl idecl pv iv k bs -> ctor_val idecl k bs ∈ ind_carrier g w mdecl idecl pv.
Proof.
  intros hfit. unfold ind_carrier, ctor_val.
  destruct (Sort.is_propositional (ind_sort idecl)); [exact empty_in_oneS|].
  unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk;
    [|destruct hfit].
  destruct hfit as [hl [hs _]].
  apply (in_union_list_mapi_rec _ _ k cdecl _ 0 hk). cbn.
  apply in_repl. exists (enc bs). split; [|reflexivity].
  apply in_tset. exists bs. split; [reflexivity|]. split; [|exact hs].
  refine (trans hl _). unfold ctel. now rw context_assumptions_rev.
Qed.

Lemma in_ind_sem_v g mdecl idecl w args x :
  x ∈ ind_sem_v g mdecl idecl w args ↔
  is_ctor_val g w mdecl idecl (firstn mdecl.(ind_npars) args) (skipn mdecl.(ind_npars) args) x.
Proof.
  unfold ind_sem_v. split.
  - intros h. apply ZFincomp in h. exact (sndS h).
  - intros h. apply ZFincomp. split; [|exact h].
    destruct h as [k [bs [e hfit]]].
    exact (transpS (fun y => y ∈ _) (sym e) (ctor_in_carrier _ _ _ _ _ _ _ _ hfit)).
Qed.

Lemma map_interp_ext g v γ γ' l :
  (forall i, γ i ≡ γ' i) -> map (interp g v γ) l ≡ map (interp g v γ') l.
Proof.
  intros e. induction l as [|t l IH]; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (interp_ext g v t γ γ' e) IH).
Qed.

Lemma app_eqS_skip (a1 a2 b1 b2 : list ZFSet) :
  #|a1| = #|b1| -> a1 ++ a2 ≡ b1 ++ b2 -> a2 ≡ b2.
Proof.
  intros hl e. pose proof (fequal (skipn #|a1|) e) as e'.
  have e1 : skipn #|a1| (a1 ++ a2) = a2 by apply skipn_all_app.
  have e2 : skipn #|a1| (b1 ++ b2) = b2 by (rw hl; apply skipn_all_app).
  rw e1 e2 in e'. exact e'.
Qed.

(** ** The operator of a block

    A family of the block's types is indexed by the valuation, the body and
    its arguments.  At a valuation, body [j] of the block holds at [args] the
    constructor values its telescopes admit when the block is read off the
    family, provided the parameters among [args] fit the parameters'
    telescope.  The values are cut out of [𝕍 n] for a type in [Type@{n}], and
    out of [oneS] for a proposition.  The least fixed point is taken over the
    families that only depend on the values of the universes, so that the
    global interpretation the block ends up in is instance invariant. *)

Definition vfam : Type := valuation -> fam.

Definition vfam_le (R R' : vfam) : SProp := forall w, fam_le (R w) (R' w).

Definition vfam_inv (R : vfam) : SProp := forall w w', vagree w w' -> fam_le (R w) (R w').

Lemma vagree_sym' v v' : vagree v v' -> vagree v' v.
Proof. intros [h1 h2]. split; intros; [now rw h1|now rw h2]. Qed.

Lemma vagree_inst' u1 u2 v1 v2 :
  inst_agree u1 u2 v1 v2 -> vagree (subst_instance_valuation u1 v1) (subst_instance_valuation u2 v2).
Proof. intros [hm hp]. split; [exact hm|intros n; exact (hp n)]. Qed.

Section Block.
  Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body).

  Definition bbnd (w : valuation) (j : nat) : ZFSet :=
    match nth_error mdecl.(ind_bodies) j with
    | Some idecl => if Sort.is_propositional idecl.(ind_sort) then oneS else 𝕍 (lvl w idecl.(ind_sort))
    | None => ∅
    end.

  Definition gV (R : vfam) : genv :=
    mk_genv g0.(g_const)
      (fun ind u v args =>
         if ind.(inductive_mind) == kn
         then fib (bbnd (subst_instance_valuation u v)) (R (subst_instance_valuation u v))
                ind.(inductive_ind) args
         else g0.(g_ind) ind u v args)
      g0.(g_ctor) g0.(g_branch).

  (** Positivity below a bound [B] (design note R245): the constructors grow
      with the family between families below [B].  Only families whose
      fibres are small can be asked of a nested block (R244). *)
  Definition ctor_mono_below (B : vfam) : SProp :=
    forall R R' w j idecl pv iv k bs,
      vfam_le R R' -> vfam_le R' B -> nth_error mdecl.(ind_bodies) j = Some idecl ->
      #|pv| = mdecl.(ind_npars) ->
      tsat (gV R) w (ptel mdecl) junk pv ->
      ctor_fits (gV R) w mdecl idecl pv iv k bs -> ctor_fits (gV R') w mdecl idecl pv iv k bs.

  Lemma ctor_mono_below_down B B' : vfam_le B' B -> ctor_mono_below B -> ctor_mono_below B'.
  Proof.
    intros hB h R R' w j idecl pv iv k bs hR hR'.
    exact (h R R' w j idecl pv iv k bs hR (fun w0 j0 a0 x0 y => hB w0 j0 a0 x0 (hR' w0 j0 a0 x0 y))).
  Qed.

  Definition blockΨ (R : vfam) : vfam :=
    fun w j args x =>
      match nth_error mdecl.(ind_bodies) j with
      | Some idecl =>
        (if mdecl.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
        tsat (gV R) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ∧
        x ∈ ind_sem_v (gV R) mdecl idecl w args ∧ projs_ok idecl x
      | None => FalseS
      end.

  (** ** Positivity on a set of valuations (run 259, design note R259)

      Positivity may hold only at the valuations that satisfy the global
      universe constraints: a block nested through a container at a higher
      level fits in its bound only where the constraints relate the levels.
      [G] is such a set of valuations; it is closed under agreement and under
      the change of instance, as every valuation the operator reads at [w]
      is [subst_instance_valuation u w]. *)
  Definition gclosed (G : valuation -> Prop) : Prop :=
    (forall w w', vagree w w' -> G w -> G w') /\
    (forall u w, G w -> G (subst_instance_valuation u w)).

  Definition vfam_le_on (G : valuation -> Prop) (R R' : vfam) : SProp :=
    forall w j args x, G w -> R w j args x -> R' w j args x.

  Definition ctor_mono_below_on (G : valuation -> Prop) (B : vfam) : SProp :=
    forall R R' w j idecl pv iv k bs, G w ->
      vfam_le_on G R R' -> vfam_le_on G R' B -> nth_error mdecl.(ind_bodies) j = Some idecl ->
      #|pv| = mdecl.(ind_npars) ->
      tsat (gV R) w (ptel mdecl) junk pv ->
      ctor_fits (gV R) w mdecl idecl pv iv k bs -> ctor_fits (gV R') w mdecl idecl pv iv k bs.

  Lemma ctor_mono_below_on_down G B B' :
    vfam_le_on G B' B -> ctor_mono_below_on G B -> ctor_mono_below_on G B'.
  Proof.
    intros hB h R R' w j idecl pv iv k bs hw hR hR'.
    exact (h R R' w j idecl pv iv k bs hw hR
             (fun w0 j0 a0 x0 g y => hB w0 j0 a0 x0 g (hR' w0 j0 a0 x0 g y))).
  Qed.

  Lemma ctor_mono_below_on_true B : ctor_mono_below B -> ctor_mono_below_on (fun _ => True) B.
  Proof.
    intros h R R' w j idecl pv iv k bs _ hR hR'.
    exact (h R R' w j idecl pv iv k bs (fun w0 j0 a0 x0 => hR w0 j0 a0 x0 I)
             (fun w0 j0 a0 x0 => hR' w0 j0 a0 x0 I)).
  Qed.

  Lemma gclosed_true : gclosed (fun _ => True).
  Proof. split; intros; exact I. Qed.

  (** What the fixed point needs of positivity on [G] (R245, R259): a bound
      [B], closed under the operator on [G], invariant, below which the
      constructors grow at the valuations of [G]. *)
  Inductive ctor_mono_on (G : valuation -> Prop) : SProp :=
  | ctor_mono_on_intro (B : vfam) : gclosed G -> vfam_inv B -> vfam_le_on G (blockΨ B) B ->
      ctor_mono_below_on G B -> ctor_mono_on G.

  (** A valuation where the block is positive on some closed set of
      valuations containing it. *)
  Inductive lfp_wit (w : valuation) : SProp :=
  | lfp_wit_intro (G : valuation -> Prop) : G w -> ctor_mono_on G -> lfp_wit w.

  (** The least fixed point (R259): at a valuation where the block is
      positive on some closed [G], the values in every invariant family
      closed and positive on a closed [G] containing the valuation; empty
      at the other valuations. *)
  Definition block_lfp : vfam :=
    fun w j args x => lfp_wit w ∧
      forall G, gclosed G -> G w -> forall R, vfam_inv R -> vfam_le_on G (blockΨ R) R ->
        ctor_mono_below_on G R -> R w j args x.

  Lemma block_lfp_least_on G R : gclosed G -> vfam_inv R -> vfam_le_on G (blockΨ R) R ->
    ctor_mono_below_on G R -> vfam_le_on G block_lfp R.
  Proof. intros hG hi hR hm w j args x hw h. exact (sndS h G hG hw R hi hR hm). Qed.

  Lemma block_lfp_least R : vfam_inv R -> vfam_le (blockΨ R) R -> ctor_mono_below R ->
    vfam_le block_lfp R.
  Proof.
    intros hi hR hm w j args x h.
    exact (sndS h (fun _ => True) gclosed_true I R hi (fun w0 j0 a0 x0 _ y => hR w0 j0 a0 x0 y)
             (ctor_mono_below_on_true R hm)).
  Qed.

  Lemma block_lfp_wit w j args x : block_lfp w j args x -> lfp_wit w.
  Proof. intros h. exact (fstS h). Qed.

  Lemma lfp_wit_vagree w w' : vagree w w' -> lfp_wit w -> lfp_wit w'.
  Proof.
    intros hw [G hG hm]. have hm' := hm. destruct hm' as [B [hc _] _ _ _].
    exact (lfp_wit_intro w' G (hc w w' hw hG) hm).
  Qed.

  Lemma block_lfp_inv : vfam_inv block_lfp.
  Proof.
    intros w w' hw j args x h. split; [exact (lfp_wit_vagree w w' hw (fstS h))|].
    intros G hG hw' R hi hR hm.
    exact (hi w w' hw j args x (sndS h G hG (proj1 hG w' w (vagree_sym' _ _ hw) hw') R hi hR hm)).
  Qed.

  Lemma lvl_vagree w w' (s : sort) : vagree w w' -> lvl w s = lvl w' s.
  Proof. intros h. unfold lvl. now rw (to_csort_agree w w' s h). Qed.

  Lemma bbnd_vagree w w' j : vagree w w' -> bbnd w j = bbnd w' j.
  Proof.
    intros h. unfold bbnd. destruct (nth_error (ind_bodies mdecl) j); [|reflexivity].
    destruct Sort.is_propositional; [reflexivity|]. now rw (lvl_vagree w w' _ h).
  Qed.

  Lemma fib_vagree R w w' j args :
    vfam_inv R -> vagree w w' -> fib (bbnd w) (R w) j args ≡ fib (bbnd w') (R w') j args.
  Proof.
    intros hi hw. unfold fib. rw (bbnd_vagree w w' j hw).
    apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; destruct hx as [h1 h2];
      (split; [exact h1|]).
    - exact (hi w w' hw j args x h2).
    - exact (hi w' w (vagree_sym' _ _ hw) j args x h2).
  Qed.

  (** Families that agree on a closed set of valuations read alike there. *)
  Inductive inS (P : Prop) : SProp := inS_intro : P -> inS P.

  Lemma fib_ext_at R S w j args : (forall j args x, R w j args x -> S w j args x) ->
    (forall j args x, S w j args x -> R w j args x) -> fib (bbnd w) (R w) j args ≡ fib (bbnd w) (S w) j args.
  Proof.
    intros h1 h2. unfold fib.
    apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; destruct hx as [hb hx];
      (split; [exact hb|]); [exact (h1 _ _ _ hx)|exact (h2 _ _ _ hx)].
  Qed.

  Lemma gV_eq_at G R S w : gclosed G -> G w ->
    (forall w', G w' -> forall j args x, R w' j args x -> S w' j args x) ->
    (forall w', G w' -> forall j args x, S w' j args x -> R w' j args x) ->
    genv_eq_at w (gV R) (gV S).
  Proof.
    intros hG hw h1 h2. split; [|split; [|split]]; intros *; cbn; try reflexivity.
    destruct (inductive_mind ind == kn); [|reflexivity].
    have hu := proj2 hG u w hw.
    exact (fib_ext_at R S _ _ _ (h1 _ hu) (h2 _ hu)).
  Qed.

  Lemma blockΨ_eq_at R S w j args x : genv_eq_at w (gV R) (gV S) ->
    blockΨ R w j args x -> blockΨ S w j args x.
  Proof.
    intros he. unfold blockΨ.
    destruct (nth_error (ind_bodies mdecl) j) as [idecl|]; [|intros hf; exact hf].
    have ha := ind_agree_eq_at (gV R) (gV S) w mdecl idecl he.
    intros [hle [hp [hx hpo]]]. split; [exact hle|split; [|split; [|exact hpo]]].
    - exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
    - apply in_ind_sem_v in hx. apply in_ind_sem_v.
      exact (is_ctor_val_agree _ _ _ _ _ _ _ _ _ ha hx).
  Qed.


  Context (hg0 : genv_ok g0).

  Lemma gV_ok R : vfam_inv R -> genv_ok (gV R).
  Proof.
    intros hi. destruct hg0 as [hc [hind [hk hb]]].
    split; [|split; [|split]]; intros *; cbn; intros h.
    - exact (hc _ _ _ _ _ h).
    - destruct (inductive_mind ind == kn); [|exact (hind _ _ _ _ _ _ h)].
      exact (fib_vagree R _ _ _ _ hi (vagree_inst' _ _ _ _ h)).
    - exact (hk _ _ _ _ _ _ _ h).
    - exact (hb _ _ _ _ _ _ _ _ h).
  Qed.

  Lemma blockΨ_inv R : vfam_inv R -> vfam_inv (blockΨ R).
  Proof.
    intros hi w w' hw j args x. unfold blockΨ.
    destruct (nth_error (ind_bodies mdecl) j) as [idecl|]; [|intros hf; exact hf].
    have ha := ind_agree_vagree (gV R) w w' mdecl idecl (gV_ok R hi) hw.
    intros [hle [hp [hx hpo]]]. split; [exact hle|split; [|split; [|exact hpo]]].
    - exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
    - apply in_ind_sem_v in hx. apply in_ind_sem_v.
      exact (is_ctor_val_agree _ _ _ _ _ _ _ _ _ ha hx).
  Qed.

  Context (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
  Context (hpar : forall R R' w, tagree (gV R) w (gV R') w (ptel mdecl)).
  Lemma gV_agree R R' : genv_agree (fun c => negb (kn == c)) (gV R) (gV R').
  Proof.
    have fr : forall c, negb (kn == c) -> (c == kn) = false.
    { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
    split; [|split; [|split]]; intros *; cbn; try (intros; reflexivity).
    intros h. now rw (fr _ h).
  Qed.

  Lemma gV_sub R R' w : vfam_le R R' -> forall ind args, ind.(inductive_mind) = kn ->
    (gV R).(g_ind) ind (abstract_ind_instance mdecl) w args ⊂
    (gV R').(g_ind) ind (abstract_ind_instance mdecl) w args.
  Proof.
    intros hR ind args hk. cbn. rw hk eqb_refl. apply fib_mono. apply hR.
  Qed.

  (** The block's constructors grow with the family: what the fixed point
      needs of positivity ([blockΨ_mono]).  Every block whose constructors
      are positive in the syntactic sense [postel] has it
      ([ctor_fits_vmono]); a block nested through a container has it from
      the container's accessibility (design note R243). *)
  Definition ctor_mono_all : SProp :=
    forall R R' w j idecl pv iv k bs,
      vfam_le R R' -> nth_error mdecl.(ind_bodies) j = Some idecl ->
      #|pv| = mdecl.(ind_npars) ->
      tsat (gV R) w (ptel mdecl) junk pv ->
      ctor_fits (gV R) w mdecl idecl pv iv k bs -> ctor_fits (gV R') w mdecl idecl pv iv k bs.

  Lemma ctor_mono_below_of_all B : ctor_mono_all -> ctor_mono_below B.
  Proof. intros h R R' w j idecl pv iv k bs hR _. exact (h R R' w j idecl pv iv k bs hR). Qed.

  (** What the fixed point needs of positivity (R245): a bound [B], closed
      under the operator, invariant, below which the constructors grow.  A
      block positive in the syntactic sense takes the full family; a block
      nested through a container takes a family with small fibres. *)
  Inductive ctor_mono : SProp :=
  | ctor_mono_intro (B : vfam) : vfam_inv B -> vfam_le (blockΨ B) B -> ctor_mono_below B ->
      ctor_mono.

  Definition vfam_full : vfam := fun _ _ _ _ => TrueS.

  Lemma ctor_mono_of_all : ctor_mono_all -> ctor_mono.
  Proof.
    intros h. apply (ctor_mono_intro vfam_full).
    - intros w w' _ j args x _. exact ttS.
    - intros w j args x _. exact ttS.
    - exact (ctor_mono_below_of_all vfam_full h).
  Qed.

    (** The telescope form of [ctor_mono]: along every constructor telescope,
      satisfaction is monotone and the conclusion's arguments are unchanged
      when the family grows.  [postel] gives it ([postel_sub2]); so does the
      nested-aware [postel_n] (in [ModelBlockN]). *)
  Definition tel_mono : SProp :=
    forall R R' w j idecl k cdecl, vfam_le R R' ->
      nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
      forall ind u l, cstr_concl kn mdecl j cdecl = tInd ind u l -> forall γ bs,
      (tsat (gV R) w (ptel mdecl ++ ctel cdecl) γ bs -> tsat (gV R') w (ptel mdecl ++ ctel cdecl) γ bs) ∧
      map (interp (gV R) w (tenv (gV R) w (ptel mdecl ++ ctel cdecl) γ bs)) l ≡
      map (interp (gV R') w (tenv (gV R') w (ptel mdecl ++ ctel cdecl) γ bs)) l.

  (** [tel_mono] below a bound. *)
  Definition tel_mono_below (B : vfam) : SProp :=
    forall R R' w j idecl k cdecl, vfam_le R R' -> vfam_le R' B ->
      nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
      forall ind u l, cstr_concl kn mdecl j cdecl = tInd ind u l -> forall γ bs,
      (tsat (gV R) w (ptel mdecl ++ ctel cdecl) γ bs -> tsat (gV R') w (ptel mdecl ++ ctel cdecl) γ bs) ∧
      map (interp (gV R) w (tenv (gV R) w (ptel mdecl ++ ctel cdecl) γ bs)) l ≡
      map (interp (gV R') w (tenv (gV R') w (ptel mdecl ++ ctel cdecl) γ bs)) l.

  Lemma ctor_mono_below_of_tel B (ht : tel_mono_below B) : ctor_mono_below B.
  Proof.
    intros R R' w j idecl pv iv k bs hR hRB hj hpv hp hfit. unfold ctor_fits in hfit |- *.
    destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
    destruct hfit as [hl [hs hi]].
    have hca : context_assumptions (ptel mdecl) = #|pv|
      by (unfold ptel; rw context_assumptions_rev; lia).
    have hskip : skipn (context_assumptions (ptel mdecl)) (pv ++ bs) = bs
      by (rw hca; apply skipn_all_app).
    assert (htot : tsat (gV R) w (ptel mdecl ++ ctel cdecl) junk (pv ++ bs)).
    { apply tsat_app. split.
      - exact (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca)) hp).
      - rw hskip. refine (tsat_ext _ _ _ _ _ _ _ hs). intros n.
        unfold penv. apply sym. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
    destruct (ht R R' w j idecl k cdecl hR hRB hj hk _ _ _ eq_refl junk (pv ++ bs)) as [hm he].
    pose proof (hm htot) as htot'. apply tsat_app in htot'. destruct htot' as [hp' hs'].
    rw hskip in hs'.
    assert (hpe : forall n, tenv (gV R') w (ptel mdecl) junk (pv ++ bs) n ≡ penv (gV R') w mdecl pv n).
    { intros n. unfold penv. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
    split; [exact hl|split].
    - exact (tsat_ext _ _ _ _ _ _ hpe hs').
    - refine (trans _ hi). unfold cindices.
      assert (hen : forall g n, tenv g w (ptel mdecl ++ ctel cdecl) junk (pv ++ bs) n ≡
                             tenv g w (ctel cdecl) (penv g w mdecl pv) bs n).
      { intros g n. refine (trans (tenv_app _ _ _ _ _ _ n) _). rw hskip.
        apply tenv_ext. intros m. unfold penv. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) m). }
      unfold cstr_concl in he. rw !map_app in he.
      unshelve epose proof (app_eqS_skip _ _ _ _ _ he) as he'; [now rw !length_map|].
      refine (trans (map_interp_ext _ _ _ _ _ (fun n => sym (hen (gV R') n))) _).
      refine (trans (sym he') _).
      exact (map_interp_ext _ _ _ _ _ (hen (gV R))).
  Qed.


  Lemma ctor_mono_of_tel (ht : tel_mono) : ctor_mono_all.
  Proof.
    intros R R' w j idecl pv iv k bs hR.
    exact (ctor_mono_below_of_tel vfam_full (fun R R' w j idecl k cdecl hR _ => ht R R' w j idecl k cdecl hR)
      R R' w j idecl pv iv k bs hR (fun _ _ _ _ _ => ttS)).
  Qed.

Section PosMono.
  Context (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)).

  Lemma ctor_fits_vmono R R' w j idecl pv iv k bs :
    vfam_le R R' -> nth_error mdecl.(ind_bodies) j = Some idecl ->
    #|pv| = mdecl.(ind_npars) ->
    tsat (gV R) w (ptel mdecl) junk pv ->
    ctor_fits (gV R) w mdecl idecl pv iv k bs -> ctor_fits (gV R') w mdecl idecl pv iv k bs.
  Proof.
    exact (ctor_mono_of_tel (fun R R' w j idecl k cdecl hR hj hk =>
      postel_sub2 kn mdecl (gV R) (gV R') w (fun _ _ _ => eqS_refl _) (gV_agree R R')
        (gV_sub R R' w hR) j _ _ (hpos j idecl k cdecl hj hk)) R R' w j idecl pv iv k bs).
  Qed.

  Lemma ctor_mono_of_postel : ctor_mono.
  Proof. exact (ctor_mono_of_all ctor_fits_vmono). Qed.
  End PosMono.

  Lemma blockΨ_mono_below B R R' : ctor_mono_below B -> vfam_le R R' -> vfam_le R' B ->
    vfam_le (blockΨ R) (blockΨ R').
  Proof.
    intros hB hR hR' w j args x. unfold blockΨ.
    destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|intros h; exact h].
    intros [hle [hp [hx hpo]]]. split; [exact hle|split; [|split; [|exact hpo]]].
    - exact (tsat_agree _ _ _ _ _ _ _ _ (hpar R R' w) (fun _ => eqS_refl _) hp).
    - apply in_ind_sem_v in hx. apply in_ind_sem_v.
      destruct hx as [k [bs [e hfit]]]. exists k. exists bs. split; [exact e|].
      destruct (Nat.leb_spec mdecl.(ind_npars) #|args|) as [hl|hl]; [|destruct hle].
      apply (hB R R' w j idecl _ _ k bs hR hR' hj); [rw length_firstn; lia|exact hp|exact hfit].
  Qed.

  (** The old, unbounded monotonicity, for blocks positive in the syntactic
      sense. *)
  Lemma blockΨ_mono_all R R' : ctor_mono_all -> vfam_le R R' -> vfam_le (blockΨ R) (blockΨ R').
  Proof.
    intros hf hR. exact (blockΨ_mono_below vfam_full R R' (ctor_mono_below_of_all _ hf) hR
      (fun _ _ _ _ _ => ttS)).
  Qed.

  Lemma ctor_mono_on_true : ctor_mono -> ctor_mono_on (fun _ => True).
  Proof.
    intros [B hBi hBc hBm]. apply (ctor_mono_on_intro _ B gclosed_true hBi).
    - intros w j args x _ h. exact (hBc w j args x h).
    - exact (ctor_mono_below_on_true B hBm).
  Qed.

  (** ** The fixed point on a set of valuations (R259) *)
  Lemma blockΨ_mono_below_on G B R R' : ctor_mono_below_on G B ->
    vfam_le_on G R R' -> vfam_le_on G R' B -> vfam_le_on G (blockΨ R) (blockΨ R').
  Proof.
    intros hB hR hR' w j args x hw. unfold blockΨ.
    destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|intros h; exact h].
    intros [hle [hp [hx hpo]]]. split; [exact hle|split; [|split; [|exact hpo]]].
    - exact (tsat_agree _ _ _ _ _ _ _ _ (hpar R R' w) (fun _ => eqS_refl _) hp).
    - apply in_ind_sem_v in hx. apply in_ind_sem_v.
      destruct hx as [k [bs [e hfit]]]. exists k. exists bs. split; [exact e|].
      destruct (Nat.leb_spec mdecl.(ind_npars) #|args|) as [hl|hl]; [|destruct hle].
      apply (hB R R' w j idecl _ _ k bs hw hR hR' hj); [rw length_firstn; lia|exact hp|exact hfit].
  Qed.

  (** Where the block is positive, the fixed point is closed. *)
  Lemma block_lfp_closed_at w j args x : lfp_wit w -> blockΨ block_lfp w j args x -> block_lfp w j args x.
  Proof.
    intros hwit h. split; [exact hwit|]. intros G hG hw R hi hR hm. apply (hR w j args x hw).
    exact (blockΨ_mono_below_on G R block_lfp R hm (block_lfp_least_on G R hG hi hR hm)
      (fun _ _ _ _ _ y => y) w j args x hw h).
  Qed.

  Lemma block_lfp_below_on G : ctor_mono_on G -> ctor_mono_below_on G block_lfp.
  Proof.
    intros [B hG hBi hBc hBm].
    exact (ctor_mono_below_on_down G B block_lfp (block_lfp_least_on G B hG hBi hBc hBm) hBm).
  Qed.

  Section MonoOn.
  Context (G : valuation -> Prop) (hGc : gclosed G) (hmG : ctor_mono_on G).

  (** On [G] the fixed point unfolds: a value is read off the family
      [block_lfp ∧ (G → blockΨ block_lfp)]. *)
  Lemma block_lfp_unfold_on : vfam_le_on G block_lfp (blockΨ block_lfp).
  Proof.
    intros w j args x hw h.
    have hm' := hmG. destruct hm' as [B _ hBi hBc hBm].
    pose (Q := fun w0 j0 a0 x0 => block_lfp w0 j0 a0 x0 ∧ (G w0 -> blockΨ block_lfp w0 j0 a0 x0)).
    assert (hQL : vfam_le_on G Q block_lfp) by (intros w0 j0 a0 x0 _ q; exact (fstS q)).
    pose proof (block_lfp_least_on G B hGc hBi hBc hBm) as hLB.
    assert (hQi : vfam_inv Q).
    { intros w0 w1 hw01 j0 a0 x0 [q1 q2]. split; [exact (block_lfp_inv w0 w1 hw01 j0 a0 x0 q1)|].
      intros g1. exact (blockΨ_inv block_lfp block_lfp_inv w0 w1 hw01 j0 a0 x0
        (q2 (proj1 hGc w1 w0 (vagree_sym' _ _ hw01) g1))). }
    assert (hQΨ : vfam_le_on G (blockΨ Q) Q).
    { intros w0 j0 a0 x0 gw q.
      have q' := blockΨ_mono_below_on G B Q block_lfp hBm hQL hLB w0 j0 a0 x0 gw q.
      split; [exact (block_lfp_closed_at w0 j0 a0 x0 (lfp_wit_intro w0 G gw hmG) q')|].
      intros _. exact q'. }
    pose proof (ctor_mono_below_on_down G B Q (fun w0 j0 a0 x0 g q => hLB w0 j0 a0 x0 g (hQL w0 j0 a0 x0 g q)) hBm) as hQm.
    exact (sndS (sndS h G hGc hw Q hQi hQΨ hQm) hw).
  Qed.

  End MonoOn.

  (** The fixed point unfolds at every valuation: it is empty where the
      block is positive on no closed set. *)
  Lemma block_lfp_unfold_any : vfam_le block_lfp (blockΨ block_lfp).
  Proof.
    intros w j args x h. destruct (fstS h) as [G hw hm].
    have hm' := hm. destruct hm' as [B hGc _ _ _].
    exact (block_lfp_unfold_on G hGc hm w j args x hw h).
  Qed.

  Context (hmono : ctor_mono).

  Lemma block_lfp_below : ctor_mono_below block_lfp.
  Proof.
    destruct hmono as [B hBi hBc hBm].
    exact (ctor_mono_below_down B block_lfp (block_lfp_least B hBi hBc hBm) hBm).
  Qed.

  (** Below the fixed point, a closed family needs no positivity of its own. *)
  Lemma block_lfp_least_le R : vfam_inv R -> vfam_le (blockΨ R) R -> vfam_le R block_lfp ->
    vfam_le block_lfp R.
  Proof.
    intros hi hR hl. exact (block_lfp_least R hi hR (ctor_mono_below_down _ _ hl block_lfp_below)).
  Qed.

  (** With an operator monotone on all invariant families, the fixed point is
      below every closed invariant family, positive or not (the pre-R245
      [block_lfp_least]). *)
  Lemma block_lfp_least_mono
      (hΨ : forall R S, vfam_inv R -> vfam_inv S -> vfam_le R S -> vfam_le (blockΨ R) (blockΨ S))
      R : vfam_inv R -> vfam_le (blockΨ R) R -> vfam_le block_lfp R.
  Proof.
    intros hi hR.
    assert (hLc : vfam_le (blockΨ block_lfp) block_lfp).
    { intros w j args x h. split; [exact (lfp_wit_intro w _ I (ctor_mono_on_true hmono))|].
      intros G hG hw R' hi' hR' hm'. apply (hR' w j args x hw).
      pose (R'' := fun w0 j0 a0 x0 => G w0 -> R' w0 j0 a0 x0).
      assert (hi'' : vfam_inv R'').
      { intros w0 w1 h01 j0 a0 x0 y g1.
        exact (hi' w0 w1 h01 j0 a0 x0 (y (proj1 hG w1 w0 (vagree_sym' _ _ h01) g1))). }
      assert (hl'' : vfam_le block_lfp R'')
        by (intros w0 j0 a0 x0 y gw; exact (block_lfp_least_on G R' hG hi' hR' hm' w0 j0 a0 x0 gw y)).
      refine (blockΨ_eq_at R'' R' w j args x (gV_eq_at G R'' R' w hG hw _ _)
        (hΨ _ _ block_lfp_inv hi'' hl'' w j args x h)).
      - intros w0 gw j0 a0 x0 y. exact (y gw).
      - intros w0 gw j0 a0 x0 y _. exact y. }
    pose (Q := fun w j args x => R w j args x ∧ block_lfp w j args x).
    assert (hQi : vfam_inv Q).
    { intros w w' hw j args x [h1 h2].
      split; [exact (hi w w' hw j args x h1)|exact (block_lfp_inv w w' hw j args x h2)]. }
    assert (hQc : vfam_le (blockΨ Q) Q).
    { intros w j args x h. split.
      - apply hR. exact (hΨ Q R hQi hi (fun _ _ _ _ q => fstS q) w j args x h).
      - apply hLc. exact (hΨ Q _ hQi block_lfp_inv (fun _ _ _ _ q => sndS q) w j args x h). }
    intros w j args x h.
    exact (fstS (block_lfp_least_le Q hQi hQc (fun _ _ _ _ q => sndS q) w j args x h)).
  Qed.

  Lemma blockΨ_mono R R' : vfam_le R R' -> vfam_le R' block_lfp -> vfam_le (blockΨ R) (blockΨ R').
  Proof using hnpars hpar hmono. exact (blockΨ_mono_below block_lfp R R' block_lfp_below). Qed.

  Lemma block_lfp_closed : vfam_le (blockΨ block_lfp) block_lfp.
  Proof using hnpars hpar hmono.
    intros w j args x h.
    exact (block_lfp_closed_at w j args x (lfp_wit_intro w _ I (ctor_mono_on_true hmono)) h).
  Qed.

  Lemma block_lfp_unfold : vfam_le block_lfp (blockΨ block_lfp).
  Proof using hg0 hnpars hpar hmono.
    exact block_lfp_unfold_any.
  Qed.

  (** The fixed point equation: where the parameters fit, the constructor
      values are within the bound and their fields that are proofs hold the
      one proof, a type of the block is the set of the constructor values
      its telescopes admit, read in the block itself. *)
  Lemma fib_lfp w j idecl args :
    nth_error mdecl.(ind_bodies) j = Some idecl -> mdecl.(ind_npars) <= #|args| ->
    tsat (gV block_lfp) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
    ind_sem_v (gV block_lfp) mdecl idecl w args ⊂ bbnd w j ->
    (forall x, x ∈ ind_sem_v (gV block_lfp) mdecl idecl w args -> projs_ok idecl x) ->
    fib (bbnd w) (block_lfp w) j args ≡ ind_sem_v (gV block_lfp) mdecl idecl w args.
  Proof.
    intros hj hle hp hb hpo. apply ZFext.
    - intros x hx. apply ZFincomp in hx. destruct hx as [_ hx].
      pose proof (block_lfp_unfold w j args x hx) as h.
      unfold blockΨ in h. rw hj in h. exact (fstS (sndS (sndS h))).
    - intros x hx. apply ZFincomp. split; [exact (hb x hx)|].
      apply block_lfp_closed. unfold blockΨ. rw hj.
      split; [|split; [exact hp|split; [exact hx|exact (hpo x hx)]]].
      destruct (Nat.leb_spec mdecl.(ind_npars) #|args|); [exact ttS|lia].
  Qed.

  (** A nonempty fibre has parameters that fit. *)
  Lemma fib_lfp_params w j idecl args x :
    nth_error mdecl.(ind_bodies) j = Some idecl ->
    x ∈ fib (bbnd w) (block_lfp w) j args ->
    (if mdecl.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
    tsat (gV block_lfp) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ∧
    x ∈ ind_sem_v (gV block_lfp) mdecl idecl w args ∧ projs_ok idecl x.
  Proof.

    intros hj hx. apply ZFincomp in hx. destruct hx as [_ hx].
    pose proof (block_lfp_unfold w j args x hx) as h.
    unfold blockΨ in h. rw hj in h. exact h.
  Qed.

  (** ** A block's types at two valuations that agree outside irrelevant levels

      The least fixed point of a block is taken at each valuation.  When the
      constructors' telescopes read alike at two valuations that agree
      outside a set of levels, which is what the variance check of a block
      with [Irrelevant] levels gives of its typed telescopes ([hstep], proved
      at each construction from the typing of the constructors), the fixed
      points at the two valuations hold the same values at parameters that
      fit both (TO_REVIEW note 116.4).  The valuations [Gd] are those where
      the typing is known. *)
  Section BlockIrr.
    Context (rel : valuation -> valuation -> Prop).
    Context (rel_trans : forall w1 w2 w3, rel w1 w2 -> rel w2 w3 -> rel w1 w3).
    Context (rel_vagree : forall w w', vagree w w' -> rel w w').
    Context (Gd : valuation -> Prop).
    Context (hGd_inv : forall w w', vagree w w' -> Gd w -> Gd w').

    (** The fibres of a family are those at the other valuation. *)
    Definition fib_irr (R : vfam) : SProp :=
      forall w w' j args, Gd w -> Gd w' -> rel w w' ->
        tsat (gV R) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
        tsat (gV R) w' (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
        fib (bbnd w) (R w) j args ⊂ fib (bbnd w') (R w') j args.

    Context (hbnd : forall R, vfam_inv R -> vfam_le R (block_lfp) -> fib_irr R ->
      forall w j idecl args, Gd w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
      mdecl.(ind_npars) <= #|args| ->
      tsat (gV R) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
      ind_sem_v (gV R) mdecl idecl w args ⊂ bbnd w j).
    Context (hstep : forall R, vfam_inv R -> vfam_le R (block_lfp) -> fib_irr R ->
      forall w w' j idecl pv iv k bs, Gd w -> Gd w' -> rel w w' ->
        nth_error mdecl.(ind_bodies) j = Some idecl -> #|pv| = mdecl.(ind_npars) ->
        tsat (gV R) w (ptel mdecl) junk pv -> tsat (gV R) w' (ptel mdecl) junk pv ->
        ctor_fits (gV R) w mdecl idecl pv iv k bs ->
        ctor_fits (gV R) w' mdecl idecl pv iv k bs).

    (** The values of the fixed point that are in it, and within the bound,
        at every such valuation their parameters fit.  The bound is carried
        by the family, so that it is asked of the families below the fixed
        point whose fibres are invariant, never of the fixed point itself. *)
    Definition Rirr : vfam := fun w j args x =>
      block_lfp w j args x ∧
      (Gd w -> forall w', rel w w' -> Gd w' ->
         tsat (gV (block_lfp)) w' (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
         block_lfp w' j args x ∧ x ∈ bbnd w' j).

    Lemma Rirr_le : vfam_le Rirr (block_lfp).
    Proof. intros w j args x h. exact (fstS h). Qed.

    Lemma Rirr_inv : vfam_inv Rirr.
    Proof.
      intros w w2 hw j args x [hL hS]. split; [exact (block_lfp_inv w w2 hw j args x hL)|].
      intros hG w' ha hG' hfit.
      exact (hS (hGd_inv _ _ (vagree_sym' _ _ hw) hG) w'
               (rel_trans _ _ _ (rel_vagree _ _ hw) ha) hG' hfit).
    Qed.

    Lemma Rirr_fib : fib_irr Rirr.
    Proof.
      intros w w' j args hG hG' ha _ hf x hx. apply ZFincomp in hx. destruct hx as [_ [hL hS]].
      have hf' := tsat_agree _ _ _ _ _ _ _ _ (hpar Rirr (block_lfp) w') (fun _ => eqS_refl _) hf.
      destruct (hS hG w' ha hG' hf') as [hL' hb']. apply ZFincomp. split; [exact hb'|].
      split; [exact hL'|]. intros _ w'' ha'' hG'' hf''.
      exact (hS hG w'' (rel_trans _ _ _ ha ha'') hG'' hf'').
    Qed.

    Lemma Rirr_closed : vfam_le (blockΨ Rirr) Rirr.
    Proof.
      intros w j args x hΨ. split.
      - apply (block_lfp_closed).
        exact (blockΨ_mono Rirr _ Rirr_le (fun _ _ _ _ y => y) w j args x hΨ).
      - intros hG w' ha hG' hfit'.
        unfold blockΨ in hΨ. destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|destruct hΨ].
        destruct hΨ as [hle [hp [hx hpo]]].
        apply in_ind_sem_v in hx. destruct hx as [k [bs [e hfit]]].
        have hlen : #|firstn mdecl.(ind_npars) args| = mdecl.(ind_npars).
        { rw length_firstn. destruct (Nat.leb_spec mdecl.(ind_npars) #|args|); [lia|destruct hle]. }
        have hle' : mdecl.(ind_npars) <= #|args|.
        { destruct (Nat.leb_spec mdecl.(ind_npars) #|args|); [assumption|destruct hle]. }
        have hp' := tsat_agree _ _ _ _ _ _ _ _ (hpar (block_lfp) Rirr w') (fun _ => eqS_refl _) hfit'.
        have hfit2 := hstep Rirr Rirr_inv Rirr_le Rirr_fib w w' j idecl _ _ k bs hG hG' ha hj hlen hp hp' hfit.
        split.
        + apply (block_lfp_closed).
          unfold blockΨ. rw hj.
          split; [exact hle|split; [exact hfit'|split; [|exact hpo]]].
          apply in_ind_sem_v. exists k. exists bs. split; [exact e|].
          exact (block_lfp_below Rirr _ w' j idecl _ _ k bs Rirr_le (fun _ _ _ _ y => y) hj hlen hp' hfit2).
        + apply (hbnd Rirr Rirr_inv Rirr_le Rirr_fib w' j idecl args hG' hj hle' hp').
          apply in_ind_sem_v. exists k. exists bs. split; [exact e|exact hfit2].
    Qed.

    (** A value of the fixed point at one valuation is one at the other, at
        parameters that fit there. *)
    Theorem block_lfp_irr w w' j args x :
      Gd w -> Gd w' -> rel w w' ->
      tsat (gV (block_lfp)) w' (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
      block_lfp w j args x -> block_lfp w' j args x ∧ x ∈ bbnd w' j.
    Proof.
      intros hG hG' ha hf hx.
      exact (sndS (block_lfp_least_le Rirr Rirr_inv Rirr_closed Rirr_le w j args x hx) hG w' ha hG' hf).
    Qed.

    Corollary fib_lfp_irr : fib_irr (block_lfp).
    Proof.
      intros w w' j args hG hG' ha hfit hfit' x hx. apply ZFincomp in hx. destruct hx as [_ hL]. apply ZFincomp.
      destruct (block_lfp_irr w w' j args x hG hG' ha hfit' hL) as [hL' hb'].
      split; [exact hb'|exact hL'].
    Qed.
  End BlockIrr.

End Block.

Lemma ind_sem_v_prop_sub g mdecl w j idecl args :
  nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) ->
  ind_sem_v g mdecl idecl w args ⊂ bbnd mdecl w j.
Proof.
  intros hj hprop x hx. unfold bbnd. rw hj hprop.
  apply ZFincomp in hx. destruct hx as [hx _]. unfold ind_carrier in hx. now rw hprop in hx.
Qed.

End ModelRecursive.
