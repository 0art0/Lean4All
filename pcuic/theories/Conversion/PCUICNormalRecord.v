(* Distributed under the terms of the MIT license. *)
(** Record telescopes from declaration invariants and deep normalization. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICSubslet PCUICRecordEta
  PCUICConstructSpine PCUICClosed PCUICClosedTyp PCUICTypeJoin
  PCUICWeakeningEnvTyp PCUICAbstractInstance PCUICCasePredicate.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalSpine PCUICChainProdInj
  PCUICAlgoConvHybridCompleteness PCUICUnivSubstitutionConv.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Parameters.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma subslet_prod_telescope {Γ Δ ss} :
  subslet Σ Γ ss Δ -> assumption_context Δ ->
  forall B, ∑ tys,
    prod_telescope (Σ := Σ) Γ (it_mkProd_or_LetIn Δ B) (List.rev ss) tys (subst0 ss B) ×
    All2 (fun a A => typing Σ Γ a A) (List.rev ss) tys.
Proof using Type.
  intro h. induction h; intros hass B.
  - exists []. rewrite subst_empty. split; constructor.
  - assert (hass' : assumption_context Δ) by now inversion hass.
    destruct (IHh hass' (tProd na T B)) as [tys [hp ht]].
    exists (tys ++ [subst0 s T]). cbn [List.rev]. split.
    + cbn [it_mkProd_or_LetIn mkProd_or_LetIn].
      eapply prod_telescope_app; [exact hp|].
      cbn [subst0 subst].
      change (prod_telescope (Σ := Σ) Γ (tProd na (subst0 s T) (subst s 1 B))
        [t] [subst0 s T] (subst0 ([t] ++ s) B)).
      rewrite subst_app_simpl. apply pt_prod, pt_nil.
    + apply All2_app; [exact ht|]. constructor; [exact t0|constructor].
  - exfalso. now inversion hass.
Qed.

Context {norm : DeepNormalizationIn Σ}.

Theorem deep_ctor_param_telescope (hParams : ind_params_let_free Σ) :
  @ctor_param_telescope cf Σ.
Proof using wfΣ norm.
  intros Γ p mdecl idecl cdecl pdecl u args w hd hlen hw.
  pose proof (hass := hParams _ _ _ (proj1 (proj1 hd))).
  destruct (deep_ind_params_subslet Γ p.(proj_ind) mdecl idecl u w args
    (proj1 (proj1 hd)) hw hlen) as [hu hs].
  pose proof (hassu := assumption_context_subst_instance u _ hass).
  rewrite (smash_context_assumption_context _ hassu []) in hs. cbn in hs.
  destruct (type_of_constructor_shape (u := u) (proj1 hd))
    as (Δ & l & heq & hcount & hargs & hpars & hΔ & hidx).
  rewrite hΔ in heq.
  change (type_of_constructor mdecl cdecl (p.(proj_ind), 0) u =
    it_mkProd_or_LetIn (ctor_telescope p.(proj_ind) mdecl cdecl u)
      (mkApps (tInd p.(proj_ind) u) l)) in heq.
  rewrite (ctor_telescope_split (declared_inductive_closed_params (proj1 (proj1 hd)))
    hass hu) it_mkProd_or_LetIn_app in heq.
  destruct (subslet_prod_telescope hs hassu
    (it_mkProd_or_LetIn (cstr_branch_context p.(proj_ind) mdecl cdecl)@[u]
      (mkApps (tInd p.(proj_ind) u) l))) as [tys [hp ht]].
  rewrite List.rev_involutive in hp, ht.
  exists tys. eexists. rewrite heq. exact (hp, ht).
Qed.

End Parameters.

Lemma subst_record_projs ind n k w ss :
 map (subst0 (w :: ss)) (projs ind n k) = map (subst0 [w]) (projs ind n k).
Proof.
 induction k; cbn; [reflexivity|].
 rewrite Nat.sub_diag /= IHk. reflexivity.
Qed.

Lemma subst_projection_domain ind n i w pars isub ty :
 subst0 (w :: pars)
   (subst isub (S #|pars|) (subst0 (projs ind n i) (lift 1 i ty))) =
 subst0 (map (subst0 [w]) (projs ind n i) ++ pars ++ isub) ty.
Proof.
 change (S #|pars|) with (0 + #|w :: pars|)%nat.
 rewrite -subst_app_simpl.
 change ((w :: pars) ++ isub) with (w :: (pars ++ isub)).
 rewrite distr_subst projs_length Nat.add_0_r subst_record_projs.
 change (w :: (pars ++ isub)) with ([w] ++ (pars ++ isub)).
 rewrite (subst_app_simpl [w]) /=.
 rewrite -(commut_lift_subst_rec ty (pars ++ isub) 1 i i) //.
 rewrite simpl_subst_k //.
 rewrite (subst_app_simpl (map (subst0 [w]) (projs ind n i))) length_map projs_length. reflexivity.
Qed.

Section Telescope.
Context {cf : checker_flags} {Σ : global_env_ext}.
(** Let-free constructor walks have a unique residual type. *)
Lemma prod_telescope_rigid_unique {Γ T xs tys U} :
 prod_telescope (Σ := Σ) Γ T xs tys U -> rigid_pi_telescope T = true ->
 forall tys' U', prod_telescope (Σ := Σ) Γ T xs tys' U' -> tys = tys' /\ U = U'.
Proof.
 intros hp. induction hp; intros hr tys' U' hq; depelim hq;
   try solve [exfalso; exact (rigid_not_let hr)].
 - auto.
 - cbn in hr. destruct (IHhp (rigid_pi_subst _ _ _ hr) _ _ hq) as [-> ->]. auto.
Qed.
(** Read each domain after substituting the arguments preceding it. *)
Lemma assumption_prod_telescope {Γ Δ ss tys B} :
 assumption_context Δ -> #|ss| = #|Δ| -> #|tys| = #|Δ| ->
 (forall i d, nth_error Δ i = Some d ->
   nth_error tys (#|Δ| - S i) = Some (subst0 (skipn (S i) ss) d.(decl_type))) ->
 prod_telescope (Σ := Σ) Γ (it_mkProd_or_LetIn Δ B)
   (List.rev ss) tys (subst0 ss B).
Proof.
 induction Δ as [|[na [b|] A] Δ IH] in ss, tys, B |- *;
   intros hass hs ht heq.
 - destruct ss, tys; cbn in *; try discriminate. rewrite subst_empty. constructor.
 - exfalso. now inversion hass.
 - destruct ss as [|a ss]; cbn in hs; [discriminate|].
   destruct tys as [|tys ty] using rev_case.
   { cbn in ht. discriminate. }
   assert (hs' : #|ss| = #|Δ|) by lia.
   assert (ht' : #|tys| = #|Δ|) by (rewrite length_app /= in ht; lia).
   assert (he : ty = subst0 ss A).
   { specialize (heq 0 (vass na A) eq_refl).
     cbn in heq. rewrite nth_error_app_ge in heq; [lia|].
     replace (S #|Δ| - 1 - #|tys|)%nat with 0%nat in heq by lia.
     cbn in heq. now injection heq. }
   subst ty. cbn [List.rev it_mkProd_or_LetIn mkProd_or_LetIn].
   eapply prod_telescope_app.
   + apply (IH ss tys (tProd na A B)); [now inversion hass|exact hs'|exact ht'|].
     intros i d hd.
     specialize (heq (S i) d hd). cbn in heq.
     rewrite nth_error_app_lt in heq.
     { pose proof (nth_error_Some_length hd). lia. }
     exact heq.
   + change (prod_telescope (Σ := Σ) Γ
       (tProd na (subst0 ss A) (subst ss 1 B)) [a] [subst0 ss A]
       (subst0 ([a] ++ ss) B)).
     rewrite subst_app_simpl. apply pt_prod, pt_nil.
Qed.
End Telescope.

Lemma subst_instance_projs u ind n k :
 subst_instance u (projs ind n k) = projs ind n k.
Proof. induction k; cbn; congruence. Qed.

Lemma rev_record_projections {A} ind n w (xs : list A) :
 List.rev (mapi (fun i _ => tProj (mkProjection ind n i) w) xs) =
 map (subst0 [w]) (projs ind n #|xs|).
Proof.
 induction xs using rev_ind; [reflexivity|].
 rewrite mapi_app List.rev_app_distr /= Nat.add_0_r IHxs length_app /= Nat.add_1_r.
 cbn. rewrite Nat.sub_diag /= lift0_id. reflexivity.
Qed.

Lemma skipn_projs ind n k i : skipn i (projs ind n k) = projs ind n (k - i).
Proof.
 induction k in i |- *; destruct i; cbn; try reflexivity.
 apply IHk.
Qed.


Section ProjectionDomain.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
(** Stored projection types agree with instantiated constructor domains. *)
Lemma declared_projection_domain {p mdecl idecl cdecl pdecl u args w k pd d} :
 declared_projection Σ p mdecl idecl cdecl pdecl ->
 assumption_context mdecl.(ind_params) -> assumption_context cdecl.(cstr_args) ->
 consistent_instance_ext Σ mdecl.(ind_universes) u ->
 #|args| = mdecl.(ind_npars) ->
 nth_error idecl.(ind_projs) k = Some pd ->
 nth_error cdecl.(cstr_args) (#|cdecl.(cstr_args)| - S k) = Some d ->
 subst0 (w :: List.rev args) pd.(proj_type)@[u] =
 subst0 (map (subst0 [w]) (projs p.(proj_ind) mdecl.(ind_npars) k) ++
   List.rev args ++ inds (inductive_mind p.(proj_ind)) u mdecl.(ind_bodies))
   d.(decl_type)@[u].
Proof using wfΣ.
 intros hd hp hc hu hlen hpd hdecl.
 destruct (on_declared_projection hd) as [[_ _] [[[_ onps] _] _]].
 pose proof (hproj := nth_error_alli hpd (on_projs _ _ _ _ _ _ onps)).
 cbn in hproj. unfold on_projection in hproj.
 rewrite (smash_context_assumption_context _ (assumption_context_app_inv _ _ hc hp) []) in hproj.
 cbn in hproj.
 rewrite (assumption_context_assumptions_length _ hc) nth_error_app_lt in hproj.
 { pose proof (nth_error_Some_length hdecl). lia. }
 rewrite hdecl in hproj.
 rewrite (on_proj_type _ _ _ _ _ _ hproj).
 rewrite !subst_instance_subst subst_instance_lift subst_instance_projs.
 rewrite subst_instance_inds (subst_instance_id_mdecl Σ u mdecl hu).
 rewrite -hlen -List.length_rev.
 destruct p as [[mind idx] np pi]. apply subst_projection_domain.
Qed.
End ProjectionDomain.

Section RecordTelescope.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
 {norm : PCUICNormal.DeepNormalizationIn Σ}.

(** The field walk follows the declaration's projection order. *)
Theorem deep_record_proj_telescope
 (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ) :
 @record_proj_telescope cf Σ.
Proof using wfΣ norm.
 intros Γ p mdecl idecl cdecl pdecl u args w ptys T hd hlen hw hpar.
 pose proof (hp := ind_params_let_free_of_telescope hIndLF _ _ _ (proj1 (proj1 hd))).
 pose proof (hc := hCtorLF _ _ _ _ _ (proj1 hd)).
 destruct (on_declared_projection hd) as [[onmib _] [[[_ onps] _] _]].
 pose proof (hplen := onNpars onmib).
 rewrite (assumption_context_assumptions_length _ hp) in hplen.
 pose proof (hprojs := on_projs_all _ _ _ _ _ _ onps).
 rewrite (assumption_context_assumptions_length _ hc) in hprojs.
 pose proof (hnoidx := on_projs_noidx _ _ _ _ _ _ onps).
 assert (hci : #|cstr_indices cdecl| = 0).
 { rewrite (cstr_indices_length (proj1 hd)).
   destruct (ind_indices idecl); cbn in *; congruence. }
 destruct (PCUICNormalSpine.deep_ind_params_subslet Γ p.(proj_ind) mdecl idecl u w args
   (proj1 (proj1 hd)) hw hlen) as [hu hs].
 pose proof (hpu := assumption_context_subst_instance u _ hp).
 rewrite (smash_context_assumption_context _ hpu []) in hs. cbn in hs.
 destruct (type_of_constructor_shape (u := u) (proj1 hd))
   as (Δ & l & heq & hcount & hl & hpars & hΔ & hidx).
 set (isub := inds (inductive_mind p.(proj_ind)) u mdecl.(ind_bodies)).
 set (Cu := subst_context isub #|ind_params mdecl| (cstr_args cdecl)@[u]).
 assert (hshape : Δ = (ind_params mdecl)@[u] ,,, Cu).
 { rewrite hΔ /Cu /isub PCUICUnivSubstitutionConv.subst_instance_app_ctx subst_context_app'.
   rewrite Nat.add_0_l length_map.
   rewrite closed_ctx_subst; [|reflexivity].
   rewrite closedn_subst_instance_context.
   exact (declared_inductive_closed_params (proj1 (proj1 hd))). }
 rewrite hshape it_mkProd_or_LetIn_app in heq.
 destruct (subslet_prod_telescope hs hpu
   (it_mkProd_or_LetIn Cu (mkApps (tInd p.(proj_ind) u) l))) as [tys [hp0 _]].
 rewrite List.rev_involutive -heq in hp0.
 assert (hr : rigid_pi_telescope (type_of_constructor mdecl cdecl (p.(proj_ind), 0) u) = true).
 { exact (ctor_type_rigid (wfΣ := wfΣ) hIndLF hCtorLF (proj1 hd)). }
 destruct (prod_telescope_rigid_unique hpar hr _ _ hp0) as [_ ->].
 set (ps := mapi (fun i (_ : projection_body) => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) w) idecl.(ind_projs)).
 set (fts := mapi (fun i pd => subst0 (w :: List.rev args) pd.(proj_type)@[u]) idecl.(ind_projs)).
 change (prod_telescope (Σ := Σ) Γ
   (subst0 (List.rev args) (it_mkProd_or_LetIn Cu (mkApps (tInd p.(proj_ind) u) l)))
   ps fts (mkApps (tInd p.(proj_ind) u) args)).
 rewrite subst_it_mkProd_or_LetIn.
 assert (hpctx : subst_context (List.rev args) 0 Cu =
   subst_context (List.rev args ++ isub) 0 (cstr_args cdecl)@[u]).
 { unfold Cu. rewrite subst_app_context List.length_rev hlen hplen. reflexivity. }
 rewrite hpctx.
 assert (hpslen : #|ps| = #|cstr_args cdecl|) by (unfold ps; now rewrite mapi_length).
 assert (hassΔ : assumption_context Δ).
 { rewrite hΔ. apply assumption_context_subst_ctx, assumption_context_subst_instance.
   now apply assumption_context_app_inv. }
 assert (hfull : #|args ++ ps| = #|Δ|).
 { rewrite hshape /Cu. len. }
 specialize (hpars (args ++ ps) (List.rev (args ++ ps))
   (context_subst_assumption hassΔ hfull)).
 rewrite List.rev_app_distr firstn_all2 in hpars.
 { rewrite length_map hl hci. lia. }
 rewrite -hlen firstn_app firstn_all Nat.sub_diag firstn_O app_nil_r in hpars.
 assert (hresult : subst0 (List.rev ps)
   (subst (List.rev args) (#|Cu| + 0) (mkApps (tInd p.(proj_ind) u) l)) =
   mkApps (tInd p.(proj_ind) u) args).
 { replace (#|Cu| + 0)%nat with (0 + #|List.rev ps|)%nat by (unfold Cu; len; lia).
   rewrite -subst_app_simpl subst_mkApps /= hpars. reflexivity. }
 rewrite -hresult -{1}(List.rev_involutive ps).
 apply assumption_prod_telescope.
 - apply assumption_context_subst_ctx, assumption_context_subst_instance. exact hc.
 - len.
 - unfold fts. len.
 - intros i d hid.
   rewrite nth_error_subst_context in hid.
   change (nth_error (cstr_args cdecl)@[u] i) with
     (nth_error (map (map_decl (subst_instance u)) (cstr_args cdecl)) i) in hid.
   rewrite nth_error_map in hid.
   destruct (nth_error (cstr_args cdecl) i) as [d0|] eqn:hi; [|discriminate].
   cbn in hid. noconf hid.
   rewrite /fts !subst_context_length !length_map nth_error_mapi.
   assert (hlt : i < #|cstr_args cdecl|) by exact (nth_error_Some_length hi).
   destruct (nth_error (ind_projs idecl) (#|cstr_args cdecl| - S i)) as [pd|] eqn:hpd.
   2:{ exfalso. apply nth_error_None in hpd. lia. }
   cbn. f_equal.
   rewrite (declared_projection_domain (d := d0) hd hp hc hu hlen hpd).
   { replace (#|cstr_args cdecl| - S (#|cstr_args cdecl| - S i))%nat with i by lia. exact hi. }
   rewrite /ps rev_record_projections skipn_map skipn_projs hprojs.
   cbn [subst_decl map_decl decl_type].
   rewrite Nat.add_0_r.
   rewrite (subst_app_simpl (map (subst0 [w]) (projs (proj_ind p) (ind_npars mdecl) (#|cstr_args cdecl| - S i))))
     length_map projs_length. reflexivity.
Qed.
End RecordTelescope.
