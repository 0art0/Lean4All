(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets.
From MetaRocq.SetModel Require Import GuardShape PositivityShape SupportedSpec SupportedDec ModelNestedShape ModelSatClos.

(** * Nested blocks checked under the environment's constraints (run 260)

    [nested_okcb] is [nested_okgb] with the constraints [φ] of the
    environment and the earlier blocks [bf_of rest]: a free field may be an
    earlier inductive whose sort is below the block's, or propositional
    ([ModelNestedAuto.bndb]); levels are compared under [φ]
    ([ModelSatLvl.lvl_eqcb], [lvl_leqcb]).  The guard is [mono_sat] of the
    environment's constraints.  Run 261: [φ] is first closed below the
    block's sort ([ModelSatClos.clos_cs]), so chains of constraints count. *)

Module ModelNestedShapeC (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShape.ModelNestedShape Z C.
Import L.

Set Default Goal Selector "!".

(** Run 261: the declaration found is the one the environment declares. *)
Lemma ind_find_declared univs retro decls kn md : ind_find kn decls = Some md ->
  declared_minductive (mk_global_env univs decls retro) kn md.
Proof.
  unfold declared_minductive. cbn.
  induction decls as [|[kn' [cb|md']] rest IH]; cbn; try discriminate.
  - destruct (kn == kn'); [discriminate|intros h; right; exact (IH h)].
  - destruct (kn == kn') eqn:e; [|intros h; right; exact (IH h)].
    apply eqb_eq in e. subst kn'. intros h; injection h as <-. left; reflexivity.
Qed.

(** Run 261: in the model of the declarations before a block, the types of
    an earlier relevant informative block without local constraints are in
    the universe of its sort (its [ind_sem] is small, [gm_small]). *)
Lemma bf_of_small {cf : checker_flags} univs retro rest kn' md j idecl u w args :
  env_model (mk_global_env univs rest retro) ->
  bf_of rest kn' = Some md -> nth_error md.(ind_bodies) j = Some idecl -> bsmallb md idecl ->
  mono_sat (global_constraints (mk_global_env univs rest retro)) w ->
  (genv_of rest).(g_ind) (mkInd kn' j) u w args ∈ 𝕍 (lvl (subst_instance_valuation u w) idecl.(ind_sort)).
Proof.
  intros hm hf hj hs hw. unfold bf_of in hf.
  destruct (ind_find kn' rest) as [md'|] eqn:he; [injection hf as <-|discriminate].
  have hd : declared_inductive (mk_global_env univs rest retro) (mkInd kn' j) md' idecl
    by (split; [exact (ind_find_declared univs retro rest kn' md' he)|exact hj]).
  unfold bsmallb in hs. apply andb_prop in hs as [hs he0]. apply andb_prop in hs as [hp hi].
  have hp' : Sort.is_propositional idecl.(ind_sort) = false by (destruct (Sort.is_propositional _); easy).
  have hinf : ind_informative idecl.
  { unfold ind_informative. destruct (ind_ctors idecl), (ind_kelim idecl); try discriminate hi;
      [right; discriminate|left; discriminate|left; discriminate]. }
  set (v' := subst_instance_valuation u w).
  set (n := lvl v' idecl.(ind_sort)).
  set (P := pars_fit (genv_of rest) md' v' args).
  assert (hsem : P -> ind_sem (genv_of rest) md' idecl u w args ∈ 𝕍 n).
  { intros [hl hfit].
    have hcl := gm_closed _ _ _ hm _ _ _ hd. have hnp := ic_npars _ _ _ hcl.
    have hlen : #|firstn (ind_npars md') args| = context_assumptions (ind_params md').
    { rw -hnp length_firstn. destruct (ind_npars md' <=? #|args|) eqn:hle; [apply Nat.leb_le in hle; lia|].
      destruct hl. }
    have hsat : satisfies v' (global_ext_constraints (mk_global_env univs rest retro, ind_universes md')).
    { apply satisfies_union. split.
      - intros c hc. exfalso. apply UnivConstraintSet.is_empty_spec in he0. exact (he0 c hc).
      - exact (proj2 (mono_sat_closed _) u w hw v' (fun _ => eq_refl)). }
    unfold ind_sem. fold v'. apply setComp_sorting. unfold ind_carrier. rw hp'.
    apply union_list_in_univ. apply all_in_mapi_rec. intros k cdecl hk. cbn.
    destruct (gm_small _ _ _ hm _ _ _ _ _ v' _ hd hk hsat hp' hlen hfit) as [hsm].
    pose proof (tset_in_univ (genv_of rest) _ n _ _ hsm) as ht.
    apply repl_in_univ; [exact ht|].
    intros e hel. apply setMkPair_sorting; [apply tag_in_univ|].
    exact (ZFuniv_trans _ _ _ hel ht). }
  set (R := repl (ZFcomp oneS (fun _ => P)) (fun _ => ind_sem (genv_of rest) md' idecl u w args)).
  assert (hR : R ∈ 𝕍 n).
  { apply repl_in_univ; [apply setComp_sorting, oneS_in_univ|].
    intros y hy. apply ZFincomp in hy. exact (hsem (sndS hy)). }
  assert (hU : ⋃ R ∈ 𝕍 n) by (apply union_in_univ; [exact hR|intros a ha; exact (ZFuniv_trans _ _ _ ha hR)]).
  apply (ZFuniv_trans _ _ (𝒫 (⋃ R))); [apply ZFinpower|exact (ZFuniv_power _ _ hU)].
  intros x hx. destruct (em_sub _ hm _ _ _ u w args x hd hinf hx) as [hb].
  apply ZFinunion. exists (ind_sem (genv_of rest) md' idecl u w args). split; [|exact (fstS (sndS hb))].
  apply (repl_in _ (fun _ => _) ∅). apply ZFincomp. split; [exact empty_in_oneS|exact (fstS hb)].
Qed.

(** ** Earlier constants (run 261)

    The first constant declaration of a name; in the model of the
    declarations before a block, a monomorphic one has its value in its
    type ([gm_type]). *)
Lemma cst_find_declared univs retro decls kn cb : cst_find kn decls = Some cb ->
  declared_constant (mk_global_env univs decls retro) kn cb.
Proof.
  unfold declared_constant. cbn.
  induction decls as [|[kn' [cb'|md']] rest IH]; cbn; try discriminate.
  - destruct (kn == kn') eqn:e; [|intros h; right; exact (IH h)].
    apply eqb_eq in e. subst kn'. intros h; injection h as <-. left; reflexivity.
  - destruct (kn == kn'); [discriminate|intros h; right; exact (IH h)].
Qed.

Lemma cst_find_type {cf : checker_flags} univs retro rest c cb u w γ :
  env_model (mk_global_env univs rest retro) -> cst_find c rest = Some cb -> cokb cb u ->
  mono_sat (global_constraints (mk_global_env univs rest retro)) w ->
  (genv_of rest).(g_const) c u w ∈ interp (genv_of rest) w γ (subst_instance u cb.(cst_type)).
Proof.
  intros hm hf hk hw. unfold cokb in hk.
  destruct (cst_universes cb) eqn:hu; [|discriminate]. apply Nat.eqb_eq in hk.
  have hd := cst_find_declared univs retro rest c cb hf.
  have hc : consistent_instance_ext (mk_global_env univs rest retro, Monomorphic_ctx) (cst_universes cb) u
    by (rw hu; exact hk).
  have hsat : satisfies w (global_ext_constraints (mk_global_env univs rest retro, Monomorphic_ctx)).
  { apply satisfies_union. split.
    - intros x hx. cbn in hx. apply UnivConstraintSet.empty_spec in hx. contradiction.
    - exact (hw w (fun _ => eq_refl)). }
  destruct (gm_type _ _ _ hm Monomorphic_ctx c cb u w γ hd hc hsat) as [h]. exact h.
Qed.

(** Run 265: a found constant's value is its body (one unfolding step). *)
Lemma cst_find_body {cf : checker_flags} univs retro rest c cb b u w γ :
  env_model (mk_global_env univs rest retro) -> cst_find c rest = Some cb -> cb.(cst_body) = Some b ->
  (genv_of rest).(g_const) c u w ≡ interp (genv_of rest) w γ (subst_instance u b).
Proof.
  intros hm hf hb. have hd := cst_find_declared univs retro rest c cb hf.
  destruct (gm_body _ _ _ hm c cb b u w γ hd hb) as [h]. exact h.
Qed.

Definition nested_okcb (φ : UnivConstraintSet.t) (rest : global_declarations) kn mdecl : bool :=
  nested_okgb (clos_cs φ (blk_sort mdecl)) (bf_of rest) (fun c => cst_find c rest) (cs_ofx (Some φ) rest) kn mdecl.

(** Under the environment's own constraints, with its earlier recursive
    blocks (run 260) and, in the model of the declarations before the
    block, its earlier small blocks (run 261).  Run 263: the containers
    are registered with the environment check ([cs_ofx (Some φ)]), sound in the
    models of the tails. *)
Theorem nested_shape_autoc {cf : checker_flags} univs retro rest kn mdecl :
  (forall k, env_model (mk_global_env univs (skipn k rest) retro)) ->
  cont_okbx (Some (snd univs)) ((kn, InductiveDecl mdecl) :: rest) -> nested_okcb (snd univs) rest kn mdecl ->
  GMB.nested_shape (g:=genv_of rest) univs retro kn mdecl rest.
Proof.
  intros hm. apply (nested_shape_gen _ _ _ _ _ _ _ _ (Some (snd univs))).
  - intros w h. exact (clos_cs_sat _ _ _ (h w (fun _ => eq_refl))).
  - intros kn' md j idecl u w args h. exact (bf_of_ok rest kn' md j idecl u w args h).
  - intros kn' md j idecl u w args. exact (bf_of_small univs retro rest kn' md j idecl u w args (hm 0)).
  - intros c cb u w γ. exact (cst_find_type univs retro rest c cb u w γ (hm 0)).
  - intros c cb b u w γ hf _ hb. exact (cst_find_body univs retro rest c cb b u w γ (hm 0) hf hb).
  - intros φ' e w h. injection e as <-. exact (h w (fun _ => eq_refl)).
  - intros k _. split.
    + intros kn' md j idecl u w args. exact (bf_of_small univs retro (skipn k rest) kn' md j idecl u w args (hm k)).
    + intros c cb u w γ. exact (cst_find_type univs retro (skipn k rest) c cb u w γ (hm k)).
Qed.

Fixpoint nested_env_okcb (φ : UnivConstraintSet.t) (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (kn, InductiveDecl mdecl) :: rest =>
      (* run 264: lazy under [vm_compute] (a plain block skips [nested_okcb]) *)
      (if (if (if supported_declb kn mdecl then sprop_elim_proofsb mdecl else false) then (if plain_positivityb kn mdecl then true else nested_okcb φ rest kn mdecl) else false) then nested_env_okcb φ rest else false)
  | (_, ConstantDecl _) :: rest => nested_env_okcb φ rest
  end.

(** Run 264: one pass computing [cont_okbx], [nested_env_okcb] and
    [cs_ofx] together.  The definitions recompute the registration of a
    tail for every declaration ([cont_okbx]) and every nested block
    ([nested_okcb]); [env_chk] registers every tail once and shares it.
    [env_chk_spec]: same values. *)
Fixpoint env_chk (φ : UnivConstraintSet.t) (decls : global_declarations) : bool * bool * list centry :=
  match decls with
  | [] => (true, true, [])
  | (kn, d) :: rest =>
    let '(co, no, cs) := env_chk φ rest in
    let co' := if forallb (ce_freshb kn) cs then co else false in
    match d with
    | ConstantDecl _ => (co', no, cs)
    | InductiveDecl mdecl =>
      (co',
       (if (if (if supported_declb kn mdecl then sprop_elim_proofsb mdecl else false)
            then (if plain_positivityb kn mdecl then true
                  else nested_okgb (clos_cs φ (blk_sort mdecl)) (bf_of rest) (fun c => cst_find c rest) cs kn mdecl)
            else false) then no else false),
       match reg_ofx (Some φ) rest cs kn mdecl with Some c => c :: cs | None => cs end)
    end
  end.

Lemma env_chk_spec φ decls :
  env_chk φ decls = (cont_okbx (Some φ) decls, nested_env_okcb φ decls, cs_ofx (Some φ) decls).
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; [reflexivity| |]; cbn [env_chk]; rw IH; reflexivity.
Qed.

Lemma env_chk_ok φ decls cs : env_chk φ decls = (true, true, cs) ->
  cont_okbx (Some φ) decls /\ nested_env_okcb φ decls.
Proof. rw env_chk_spec. intros e. injection e as h1 h2 _. now rw h1 h2. Qed.

Theorem shape_env_autoc {cf : checker_flags} univs retro decls :
  cont_okbx (Some (snd univs)) decls -> nested_env_okcb (snd univs) decls -> shape_env univs retro decls.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; [intros; exact I| |].
  - cbn. move=> /andP [_ hr] h. exact (IH hr h).
  - intros hc. have hr : cont_okbx (Some (snd univs)) rest by (cbn in hc; move/andP: hc => [_ hr]; exact hr).
    cbn [nested_env_okcb shape_env]. move/andP => [/andP [/andP [hs hsp] hpn] hn].
    split; [|exact (IH hr hn)]. split; [exact (proj1 (supported_declb_spec _ _) hs)|]. intros hm.
    split; [|exact (proj1 (sprop_elim_proofsb_spec _) hsp)].
    move/orP: hpn => [hp|hp].
    + left. exact (proj1 (plain_positivityb_spec _ _) hp).
    + right. exact (nested_shape_autoc univs retro rest kn mdecl hm hc hp).
Qed.

Theorem env_model_wf_nestedc {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} (P : global_declarations -> term -> Prop) univs retro decls :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  cont_okbx (Some (snd univs)) decls -> nested_env_okcb (snd univs) decls ->
  axioms_ok P decls ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hretro hval hu hdecls hc hn hax.
  exact (env_model_wf_pos P univs retro decls comparison_positivity_sound hretro hval hu hdecls
    (shape_env_autoc univs retro decls hc hn) hax).
Qed.


End ModelNestedShapeC.
