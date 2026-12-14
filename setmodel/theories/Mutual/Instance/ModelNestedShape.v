(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets.
From MetaRocq.SetModel Require Import GuardShape PositivityShape SupportedSpec SupportedDec ModelNestedAuto ModelContKind ModelContRedex.

(** * Nested blocks checked by booleans (run 255, T3/T4)

    [nested_okb] checks a block whose fields are free (in the block's
    universe), self occurrences, or uses of an earlier registered container
    ([ModelNestedAuto.cs_of]) at the container's family position with the
    block in the family's body.  With the containers' facts
    ([ModelNestedAuto.cs_env], established by induction from [cont_okb])
    it gives [GMB.nested_shape] ([nested_shape_auto]); the environment check
    [nested_env_okb] gives [shape_env] ([shape_env_auto]), hence a model of
    every well-formed environment that passes it ([env_model_wf_nested]),
    the production criterion of PCUIC included.

    Only monomorphic blocks with a closed sort shared by all their bodies
    are checked. *)

Module ModelNestedShape (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelContRedex.ModelContRedex Z C.
Import L.

Set Default Goal Selector "!".

(** ** Computed parts of [nested_shape] *)

Definition recarg_declb kn mdecl (dd : context_decl) : bool :=
  match dd.(decl_body) with
  | Some _ => true
  | None =>
      match FixShape.decompose_prods dd.(decl_type) sProp with
      | (_, tInd ind' u' args', _) =>
          if ind'.(inductive_mind) == kn then
            dom_noocc kn dd.(decl_type) && (u' == abstract_ind_instance mdecl) && forallb (no_ind_occ kn) args'
          else true
      | _ => true
      end
  end.

Definition recarg_okb kn mdecl : bool :=
  forallb (fun idecl => forallb (fun cdecl => forallb (recarg_declb kn mdecl) cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Lemma recarg_okb_spec kn mdecl : recarg_okb kn mdecl -> recarg_ok kn mdecl.
Proof.
  intros h i idecl k cdecl q dd Δd ind' u' args' s' hi hk hq hbd hdec hkn.
  have h1 := proj1 (forallb_forall _ _) h _ (nth_error_In _ _ hi).
  have h2 := proj1 (forallb_forall _ _) h1 _ (nth_error_In _ _ hk).
  have h3 := proj1 (forallb_forall _ _) h2 _ (nth_error_In _ _ hq).
  move: h3. rw /recarg_declb hbd hdec hkn eqb_refl.
  move=> /andP [/andP [hd hu] ha]. split; [exact hd|]. split; [exact (eqb_eq _ _ hu)|exact ha].
Qed.

Fixpoint kfree_from kn mdecl i (l : list one_inductive_body) : bool :=
  match l with
  | [] => true
  | idecl :: l => forallb (ctor_kfree kn mdecl i) idecl.(ind_ctors) && kfree_from kn mdecl (S i) l
  end.

Lemma kfree_from_spec kn mdecl l : forall i, kfree_from kn mdecl i l ->
  forall j idecl k cdecl, nth_error l j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  ctor_kfree kn mdecl (i + j) cdecl.
Proof.
  induction l as [|a l IH]; intros i h j idecl k cdecl hj hk; [destruct j; discriminate|].
  cbn in h. move/andP: h => [ha hl]. destruct j as [|j].
  - cbn in hj. injection hj as <-. rw Nat.add_0_r.
    exact (proj1 (forallb_forall _ _) ha _ (nth_error_In _ _ hk)).
  - rw Nat.add_succ_r -Nat.add_succ_l. exact (IH (S i) hl j idecl k cdecl hj hk).
Qed.

Definition mono_univsb (mdecl : mutual_inductive_body) : bool :=
  match mdecl.(ind_universes) with Monomorphic_ctx => true | _ => false end.

(** ** The block check *)

(** Run 260: the check under constraints [φ] and earlier recursive blocks
    [bf] ([block_okb]); [nested_okb] is its instance with no constraint and
    no earlier block, [ModelNestedShapeC.nested_okcb] reads both from the environment.
    Run 261: and earlier constants [cdf]. *)
Definition nested_okgb φ bf cdf (cs : list centry) kn (mdecl : mutual_inductive_body) : bool :=
  (if (if (if (if rel_blockb kn mdecl then block_okb kn mdecl cs (blk_sort mdecl) φ bf cdf else false) then forallb (fun idecl => idecl.(ind_sort) == blk_sort mdecl) mdecl.(ind_bodies) else false) then kfree_from kn mdecl 0 mdecl.(ind_bodies) else false) then recarg_okb kn mdecl else false).

Definition nested_okb (cs : list centry) kn (mdecl : mutual_inductive_body) : bool :=
  nested_okgb UnivConstraintSet.empty (fun _ => None) (fun _ => None) cs kn mdecl.

Lemma nested_shape_gen {cf : checker_flags} univs retro rest kn mdecl φ bf cdf xo :
  (forall w, mono_sat (global_constraints (mk_global_env univs rest retro)) w -> satisfies w φ) ->
  (forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl ->
     block_noocc kn' md = false \/ Sort.is_propositional idecl.(ind_sort) = true ->
     (genv_of rest).(g_ind) (mkInd kn' j) u w args ⊂ bbnd md (subst_instance_valuation u w) j) ->
  (forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl -> bsmallb md idecl ->
     mono_sat (global_constraints (mk_global_env univs rest retro)) w ->
     (genv_of rest).(g_ind) (mkInd kn' j) u w args ∈ 𝕍 (lvl (subst_instance_valuation u w) idecl.(ind_sort))) ->
  (forall c cb u w γ, cdf c = Some cb -> cokb cb u ->
     mono_sat (global_constraints (mk_global_env univs rest retro)) w ->
     (genv_of rest).(g_const) c u w ∈ interp (genv_of rest) w γ (subst_instance u cb.(cst_type))) ->
  (forall c cb b u w γ, cdf c = Some cb -> cokb cb u -> cb.(cst_body) = Some b ->
     (genv_of rest).(g_const) c u w ≡ interp (genv_of rest) w γ (subst_instance u b)) ->
  cons_ok xo (mono_sat (global_constraints (mk_global_env univs rest retro))) ->
  tails_ok xo (mono_sat (global_constraints (mk_global_env univs rest retro))) ((kn, InductiveDecl mdecl) :: rest) ->
  cont_okbx xo ((kn, InductiveDecl mdecl) :: rest) -> nested_okgb φ bf cdf (cs_ofx xo rest) kn mdecl ->
  GMB.nested_shape (g:=genv_of rest) univs retro kn mdecl rest.
Proof.
  intros hφ hbf hbs hcd hcdb hφx ht. cbn [cont_okbx]. move/andP => [hf hr]. unfold nested_okgb.
  move/andP => [/andP [/andP [/andP [hrel hb] hsort] hkf] hra].
  set (Gs := mono_sat (global_constraints (mk_global_env univs rest retro))).
  pose proof (cs_envx xo Gs (mono_sat_closed _) hφx rest hr (fun k => ht (S k))) as hcs.
  pose proof (cont_env_transp _ _ _ kn (base_agree_ne (genv_of rest) kn mdecl) _ hf hcs) as hcs0.
  have hg0 := block_base_ok _ kn mdecl (genv_of_ok rest).
  assert (hcf : forall c cb u w γ, cdf c = Some cb -> cokb cb u -> no_ind_occ kn (subst_instance u cb.(cst_type)) ->
      Gs w -> (block_base (genv_of rest) kn mdecl).(g_const) c u w ∈
        interp (block_base (genv_of rest) kn mdecl) w γ (subst_instance u cb.(cst_type))).
  { intros c cb u w γ hc hk hn hw.
    destruct (interp_genv_noocc_box (genv_of rest) (block_base (genv_of rest) kn mdecl) w
                (subst_instance u cb.(cst_type)) kn (fun _ _ _ => ltac:(reflexivity))
                (base_agree_ne (genv_of rest) kn mdecl)) as [he].
    exact (transpS (fun X => _ ∈ X) (he γ hn) (hcd c cb u w γ hc hk hw)). }
  assert (hcb : forall c cb b u w γ, cdf c = Some cb -> cokb cb u -> cb.(cst_body) = Some b ->
      no_ind_occ kn (subst_instance u b) -> (block_base (genv_of rest) kn mdecl).(g_const) c u w ≡
        interp (block_base (genv_of rest) kn mdecl) w γ (subst_instance u b)).
  { intros c cb b u w γ hc hk hbd hn.
    destruct (interp_genv_noocc_box (genv_of rest) (block_base (genv_of rest) kn mdecl) w
                (subst_instance u b) kn (fun _ _ _ => ltac:(reflexivity))
                (base_agree_ne (genv_of rest) kn mdecl)) as [he].
    exact (trans (hcdb c cb b u w γ hc hk hbd) (he γ hn)). }
  split; [exact (proj1 (rel_blockb_spec _ _) hrel)|].
  split; [constructor; exact (block_ctor_mono _ kn mdecl _ Gs (mono_sat_closed _) hcs0 _ φ bf cdf hg0 hφ hbf hbs hcf hcb hb)|].
  split; [|split; [intros i idecl k cdecl hi hk; exact (kfree_from_spec kn mdecl _ 0 hkf i idecl k cdecl hi hk)|
                   exact (recarg_okb_spec _ _ hra)]].
  constructor. intros u v j idecl args hu _ hm hj _ _.
  have hs := block_small _ kn mdecl _ Gs (mono_sat_closed _) hcs0 _ φ bf cdf hg0 hφ hbf hbs hcf hcb hb
    (subst_instance_valuation u v) hm j args.
  have es : idecl.(ind_sort) = blk_sort mdecl.
  { exact (eqb_eq _ _ (proj1 (forallb_forall _ _) hsort _ (nth_error_In _ _ hj))). }
  rw es. have hl := consistent_instance_length hu.
  exact (transpS (fun x => x ∈ _)
    (fib_vagree mdecl _ _ _ _ args (block_lfp_inv _ kn mdecl) (vagree_abstract mdecl u v hl)) hs).
Qed.

Theorem nested_shape_auto {cf : checker_flags} univs retro rest kn mdecl :
  cont_okb ((kn, InductiveDecl mdecl) :: rest) -> nested_okb (cs_of rest) kn mdecl ->
  GMB.nested_shape (g:=genv_of rest) univs retro kn mdecl rest.
Proof.
  apply (nested_shape_gen _ _ _ _ _ _ _ _ None).
  - intros w _ c hc. apply UnivConstraintSet.empty_spec in hc. contradiction.
  - intros kn' md j idecl u w args h. discriminate.
  - intros kn' md j idecl u w args h. discriminate.
  - intros c cb u w γ h. discriminate.
  - intros c cb b u w γ h. discriminate.
  - intros φ' e. discriminate.
  - intros k e. destruct (e eq_refl).
Qed.

(** ** The environment check *)

Fixpoint nested_env_okb (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (kn, InductiveDecl mdecl) :: rest =>
      supported_declb kn mdecl && sprop_elim_proofsb mdecl &&
      (plain_positivityb kn mdecl || nested_okb (cs_of rest) kn mdecl) && nested_env_okb rest
  | (_, ConstantDecl _) :: rest => nested_env_okb rest
  end.

Theorem shape_env_auto {cf : checker_flags} univs retro decls :
  cont_okb decls -> nested_env_okb decls -> shape_env univs retro decls.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; [intros; exact I| |].
  - cbn. move=> /andP [_ hr] h. exact (IH hr h).
  - intros hc. have hr : cont_okb rest by (cbn in hc; move/andP: hc => [_ hr]; exact hr).
    cbn [nested_env_okb shape_env]. move/andP => [/andP [/andP [hs hsp] hpn] hn].
    split; [|exact (IH hr hn)]. split; [exact (proj1 (supported_declb_spec _ _) hs)|]. intros hm.
    split; [|exact (proj1 (sprop_elim_proofsb_spec _) hsp)].
    move/orP: hpn => [hp|hp].
    + left. exact (proj1 (plain_positivityb_spec _ _) hp).
    + right. exact (nested_shape_auto univs retro rest kn mdecl hc hp).
Qed.

(** ** The model of an environment that passes the checks *)

Theorem env_model_wf_nested {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} (P : global_declarations -> term -> Prop) univs retro decls :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  cont_okb decls -> nested_env_okb decls ->
  axioms_ok P decls ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hretro hval hu hdecls hc hn hax.
  exact (env_model_wf_pos P univs retro decls comparison_positivity_sound hretro hval hu hdecls
    (shape_env_auto univs retro decls hc hn) hax).
Qed.

End ModelNestedShape.
