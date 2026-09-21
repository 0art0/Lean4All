(* Distributed under the terms of the MIT license. *)

(** The field types of a propositional record are propositions. A record
    with projections eliminates into any sort ([on_projs_elim]), and a
    propositional inductive does so only when all the arguments of its single
    constructor are propositions (singleton elimination). The stored
    projection type is then sorted in [Prop], like the field it comes from. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICInduction
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv
     PCUICContextSubst PCUICSigmaCalculus PCUICClosed PCUICClosedConv PCUICClosedTyp
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWeakeningConv PCUICWeakeningTyp
     PCUICSubslet PCUICSubstitution PCUICInstConv PCUICOnFreeVars
     PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp
     PCUICWfUniverses PCUICAbstractInstance
     PCUICCasePredicate PCUICValidityCase PCUICValidityCtor
     PCUICValidityProj PCUICProjTypeValid.

From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Lemma smash_assumption_context_id (Δ : context) :
  assumption_context Δ -> forall acc, smash_context acc Δ = acc ++ Δ.
Proof.
  induction 1 as [|na t Δ0 h ih]; intro acc; cbn.
  - now rw app_nil_r.
  - rw ih. now rw -app_assoc.
Qed.

Lemma assumption_context_assumptions_len Γ :
  assumption_context Γ -> context_assumptions Γ = #|Γ|.
Proof. induction 1; cbn; congruence. Qed.

Section FieldSort.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The declared sort of each argument of a context without definitions. *)
Lemma sorts_local_ctx_nth {Σ' Γ Δ us} : assumption_context Δ ->
  sorts_local_ctx (lift_typing typing) Σ' Γ Δ us ->
  forall n d, nth_error Δ n = Some d ->
  ∑ u, (nth_error us n = Some u) × typing Σ' (Γ ,,, skipn (S n) Δ) (decl_type d) (tSort u).
Proof.
  intros hass. induction Δ as [|d0 Δ IH] in us, hass |- *; intros h n d e;
    [destruct n; discriminate e|].
  destruct d0 as [na [b|] t]; [exfalso; inversion hass; discriminate|].
  destruct us as [|u us]; [cbn in h; contradiction|].
  cbn in h. destruct h as [h1 h2].
  assert (hass' : assumption_context Δ) by now inversion hass.
  destruct n as [|n].
  - cbn in e. injection e as <-. exists u. split; [reflexivity|].
    destruct h2 as (_ & s & hs & e1 & _). cbn in *. subst. exact hs.
  - cbn in e. destruct (IH us hass' h1 n d e) as (u' & e' & ht). exists u'. split; [exact e'|].
    exact ht.
Qed.

(** Singleton elimination: the single constructor of a propositional record
    has propositional arguments.

    Stated on the declaration data directly, rather than on a projection
    declaration. A rule that MATCHES on the inductive forces
    [case_side_conditions.no_projs], that is [ind_projs = []], so it can
    never produce a [declared_projection] for it; and the projection
    declaration was only ever used here to read off [ind_kelim = IntoAny]
    and the single constructor, which such a rule has of its own. *)
Lemma prop_record_ctor_sorts_gen {ind mdecl idecl cdecl} :
  declared_inductive Σ ind mdecl idecl ->
  idecl.(ind_ctors) = [cdecl] ->
  idecl.(ind_kelim) = IntoAny ->
  idecl.(ind_sort) = sProp ->
  ∑ cs, sorts_local_ctx (lift_typing typing) (Σ.1, ind_universes mdecl)
    (arities_context (ind_bodies mdecl) ,,, ind_params mdecl) (cstr_args cdecl) cs ×
    (forallb Sort.is_prop cs = true).
Proof using wfΣ.
  intros decli hctors hkelim hsort.
  assert (declc : declared_constructor Σ (ind, 0) mdecl idecl cdecl)
    by (split; [exact decli|rw hctors; reflexivity]).
  destruct (on_declared_constructor declc) as [[_ _] [cs [ecs onc]]].
  exists cs. split; [exact (on_cargs onc)|].
  cbn zeta in ecs.
  match type of ecs with context [ind_cunivs ?o] =>
    pose proof (hs := ind_sorts o); pose proof (hc := onConstructors o);
    revert ecs hs hc; generalize (ind_cunivs o) end.
  intros cunivs ecs hs hc.
  rw hsort in hs. cbn in hs.
  rw hkelim in hs.
  unfold on_constructors in hc. rw hctors in hc.
  destruct cunivs as [|c0 [|c1 rest]]; cbn in ecs; try discriminate ecs.
  2:{ exfalso. inversion hc as [|? ? ? ? _ hc']. inversion hc'. }
  injection ecs as ->. cbn in hs.
  destruct (forallb Sort.is_prop cs); [reflexivity|discriminate hs].
Qed.

(** The original form, for the projection clients: a projection declaration
    supplies the single constructor and [IntoAny] that the general form asks
    for outright. *)
Lemma prop_record_ctor_sorts {p mdecl idecl cdecl pdecl} :
  declared_projection Σ p mdecl idecl cdecl pdecl -> idecl.(ind_sort) = sProp ->
  ∑ cs, sorts_local_ctx (lift_typing typing) (Σ.1, ind_universes mdecl)
    (arities_context (ind_bodies mdecl) ,,, ind_params mdecl) (cstr_args cdecl) cs ×
    (forallb Sort.is_prop cs = true).
Proof using wfΣ.
  intros hd hsort.
  destruct (on_declared_projection hd) as [[_ hctors] [[[_ onps] _] _]].
  exact (prop_record_ctor_sorts_gen (proj1 (proj1 hd)) hctors
           (on_projs_elim _ _ _ _ _ _ onps) hsort).
Qed.

(** The stored type of a projection of a propositional record is a
    proposition in the projection context: the field it comes from is, and
    the construction of [declared_projections] keeps the sort. *)
Theorem projection_type_prop {pr mdecl idecl cdecl pdecl} :
  assumption_context cdecl.(cstr_args) ->
  declared_projection Σ pr mdecl idecl cdecl pdecl -> idecl.(ind_sort) = sProp ->
  typing (Σ.1, ind_universes mdecl) (projection_context_gen pr.(proj_ind) mdecl idecl)
    pdecl.(proj_type) (tSort sProp).
Proof using wfΣ.
  intros hLF isdecl hsort.
  destruct (prop_record_ctor_sorts isdecl hsort) as (cs & hcs & hprop).
  destruct (on_declared_projection isdecl) as [[_ hctors] [[[_ onps] _] _]].
  set (ind := pr.(proj_ind)). set (i := pr.(proj_arg)).
  pose proof (decli := proj1 (proj1 isdecl)).
  pose proof (hpdecl := proj1 (proj2 isdecl)). fold i in hpdecl.
  pose proof (hok := declared_projections decli hctors onps).
  assert (IH : forall j, j < i -> forall x, nth_error (ind_projs idecl) j = Some x ->
    proj_ok (Σ := Σ) ind mdecl idecl cdecl j x).
  { intros j _ x e. exact (nth_error_alli e hok). }
  destruct (on_declared_inductive decli) as [onmib oib].
  assert (hnpars : context_assumptions (ind_params mdecl) = ind_npars mdecl)
    by exact (onNpars onmib).
  assert (hprojslen : #|ind_projs idecl| = context_assumptions (cstr_args cdecl))
    by exact (on_projs_all _ _ _ _ _ _ onps).
  assert (clpars : closed_ctx (ind_params mdecl))
    by exact (declared_inductive_closed_params decli).
  assert (hilt : i < context_assumptions (cstr_args cdecl)).
  { rw -hprojslen. now eapply nth_error_Some_length. }
  destruct (nth_error (smash_context [] (cstr_args cdecl))
              (context_assumptions (cstr_args cdecl) - S i)) as [decl|] eqn:hdecl.
  2:{ exfalso. apply nth_error_None in hdecl.
      rw smash_context_length /= in hdecl. lia. }
  (* the field, sorted in [Prop] *)
  assert (hsm : smash_context [] (cstr_args cdecl) = cstr_args cdecl)
    by exact (smash_assumption_context_id _ hLF []).
  assert (hca : context_assumptions (cstr_args cdecl) = #|cstr_args cdecl|)
    by exact (assumption_context_assumptions_len _ hLF).
  pose proof (hdecl' := hdecl). rw hsm in hdecl'.
  destruct (sorts_local_ctx_nth hLF hcs _ _ hdecl') as (sd & esd & hsd).
  assert (esp : sd = sProp).
  { pose proof (forallb_nth_error _ _ (context_assumptions (cstr_args cdecl) - S i) hprop) as h.
    rw esd in h. cbn in h. destruct sd; try discriminate h. reflexivity. }
  subst sd.
  assert (hsk : skipn (S (context_assumptions (cstr_args cdecl) - S i)) (cstr_args cdecl)
              = skipn (context_assumptions (cstr_args cdecl) - i)
                  (smash_context [] (cstr_args cdecl))).
  { rw hsm. f_equal. lia. }
  rw hsk in hsd.
  pose proof (nth_error_alli hpdecl (on_projs _ _ _ _ _ _ onps)) as onp.
  cbn [Nat.add] in onp.
  red in onp.
  assert (hidxlt : context_assumptions (cstr_args cdecl) - S i
                   < context_assumptions (cstr_args cdecl)) by lia.
  rw (nth_error_smash_args_params (mdecl := mdecl) hidxlt hdecl) in onp.
  replace (context_assumptions (cstr_args cdecl) -
           S (context_assumptions (cstr_args cdecl) - S i)) with i in onp by lia.
  destruct onp as [_ onpty _]. cbn in onpty.
  rw /subst_decl /lift_decl /map_decl /= inductive_eta in onpty.
  assert (hD : projection_type mdecl ind i (decl_type decl) = pdecl.(proj_type)).
  { rw /projection_type /=. symmetry. exact onpty. }
  assert (hB : isType (Σ.1, ind_universes mdecl)
       (arities_context (ind_bodies mdecl) ,,, ind_params mdecl ,,,
        skipn (context_assumptions (cstr_args cdecl) - i)
          (smash_context [] (cstr_args cdecl))) (decl_type decl))
    by (eapply has_sort_isType; exact hsd).
  assert (clty : closedn (i + #|ind_params mdecl| + #|ind_bodies mdecl|)
                   (decl_type decl)).
  { eapply closed_upwards; [exact (isType_closed hB)|].
    rw !app_context_length length_skipn arities_context_length
            smash_context_length /=. lia. }
  assert (hE : projection_type mdecl ind i (decl_type decl)
             = projection_type' mdecl ind i (decl_type decl))
    by exact (projection_type_eq clpars hnpars clty).
  assert (hsB' : (Σ.1, ind_universes mdecl) ;;;
      [] ,,, arities_context (ind_bodies mdecl) ,,,
      (ind_params mdecl ,,, skipn (context_assumptions (cstr_args cdecl) - i)
                              (smash_context [] (cstr_args cdecl)))
      |- decl_type decl : tSort sProp).
  { rw app_context_nil_l app_context_assoc. exact hsd. }
  eapply (substitution (Γ := []) (Γ' := arities_context (ind_bodies mdecl))
            (subslet_inds_abs decli)) in hsB'.
  rw app_context_nil_l subst_context_app (closed_ctx_subst _ 0 _ clpars) in hsB'.
  rw Nat.add_0_r in hsB'.
  assert (hlenD : #|ind_params mdecl ,,,
                    skipn (context_assumptions (cstr_args cdecl) - i)
                      (smash_context [] (cstr_args cdecl))|
                  = i + #|ind_params mdecl|).
  { rw app_context_length length_skipn smash_context_length /=. lia. }
  rw hlenD in hsB'. cbn in hsB'.
  assert (wfP : wf_local (Σ.1, ind_universes mdecl) (ind_params mdecl))
    by exact (onParams onmib).
  eapply (weaken_ctx (smash_context [] (ind_params mdecl))) in hsB';
    [|now apply wf_local_smash_context].
  rw app_context_assoc in hsB'.
  eapply (substitution (Γ := smash_context [] (ind_params mdecl))
            (Γ' := ind_params mdecl)
            (subslet_extended_subst_nil _ wfP)) in hsB'.
  assert (hlenY : #|subst_context
                      (inds (inductive_mind ind) (uabs mdecl) (ind_bodies mdecl))
                      #|ind_params mdecl|
                      (skipn (context_assumptions (cstr_args cdecl) - i)
                         (smash_context [] (cstr_args cdecl)))| = i).
  { rw subst_context_length length_skipn smash_context_length /=. lia. }
  rw hlenY in hsB'. cbn in hsB'.
  eapply (weakening_typing
            (Γ'' := [vass {| binder_name := nNamed (ind_name idecl);
                             binder_relevance := ind_relevance idecl |}
                       (mkApps (tInd ind (uabs mdecl))
                          (to_extended_list (smash_context [] (ind_params mdecl))))])) in hsB'.
  2:{ exact (wf_projection_context_gen decli onps). }
  assert (hlenY2 : #|subst_context (extended_subst (ind_params mdecl) 0) 0
                      (subst_context
                         (inds (inductive_mind ind) (uabs mdecl) (ind_bodies mdecl))
                         #|ind_params mdecl|
                         (skipn (context_assumptions (cstr_args cdecl) - i)
                            (smash_context [] (cstr_args cdecl))))| = i).
  { rw !subst_context_length length_skipn smash_context_length /=. lia. }
  rw hlenY2 in hsB'. cbn [length] in hsB'.
  rw -(subst_context_lift_context_comm _ 1 0 1
              (extended_subst (ind_params mdecl) 0) eq_refl) in hsB'.
  rw (commut_lift_subst_rec _ _ 1 i i (Nat.le_refl i)) Nat.add_1_r in hsB'.
  cbn in hsB'.
  rw -hD hE /projection_type' /=.
  pose proof (hsub := declared_projections_subslet_ind decli cdecl hctors
    (on_projections_decl onps) i IH onps ltac:(lia) hnpars hprojslen).
  eapply (substitution (Δ := []) (wf_subslet_subslet _ _ _ _ hsub)) in hsB'.
  cbn in hsB'. exact hsB'.
Qed.

End FieldSort.
