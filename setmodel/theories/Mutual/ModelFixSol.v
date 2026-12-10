(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICReflect PCUICContextSubst PCUICUnivSubst PCUICSigmaCalculus PCUICCtxInst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SafeChecker.GuardChecker Require PCUICGuardCorrectProofs.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelFix ModelFixOk ModelAbsTyped.
From MetaRocq.SetModel Require Import GuardShape.

(** * The solutions of the blocks the kernel accepts

    A block of fixpoints whose definitions have the shape of the minor
    premises of a recursor has a unique solution, under hypotheses on the
    block the kernel does not check yet (the block hypotheses of
    [fix_ok]).  When its definitions are into propositions, the solution
    is the one proof of each ([fix_sol_prop]): the types are inhabited, by
    an induction on the values of the inductive type the block recurses
    on, each step an obligation of the block at induction hypotheses that
    are the one proof as well. *)

Module ModelFixSol (Import Z : IZFU).
Include ModelAbsTyped.ModelAbsTyped Z.
Import L.

Set Default Goal Selector "!".

(** ** Products into propositions *)

Lemma proprods_strip a b t Δ T :
  FixShape.strip_prods a t = Some (Δ, T) -> proprods (a + b) t -> proprods b T.
Proof.
  induction a as [|a IH] in t, Δ |- *; [cbn; intros h; now injection h as _ <-|].
  up_induct t. intros h. destruct (strip_prods_S _ _ _ _ nu h) as (na & sA & sB & A & B & Δ' & -> & h' & ->).
  cbn [Nat.add proprods]. intros hp. apply andb_prop in hp as [_ hp]. exact (IH _ _ h' hp).
Qed.

Lemma strip_prods_s_prop n t s Δ T s' :
  FixShape.strip_prods_s n t s = Some (Δ, T, s') -> Sort.is_propositional s -> proprods n t ->
  Sort.is_propositional s'.
Proof.
  induction n as [|n IH] in t, s, Δ, T, s' |- *; [cbn; intros h; now injection h as _ _ <-|].
  up_induct t. destruct t; cbn; try discriminate; try (exfalso; exact nu).
  destruct (FixShape.strip_prods_s n t2 sB) as [[[Δ0 T0] s0]|] eqn:e; cbn; [|discriminate].
  intros h. injection h as _ _ <-. intros _ hp. apply andb_prop in hp as [hs hp]. exact (IH _ _ _ _ _ e hs hp).
Qed.

(** A definition whose first products, up to those of [Δ_rest], are into
    propositions has a propositional [B'], and its type after the
    recursive argument is a proposition as well. *)
Lemma shape_prop Σ d sh (sf : shape_facts Σ d sh) :
  proprods (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype) ->
  Sort.is_propositional sh.(FixShape.fs_sB) × proprods #|sh.(FixShape.fs_rest)| sh.(FixShape.fs_B) ×
  Sort.is_propositional sh.(FixShape.fs_score).
Proof.
  intros hp. replace (S d.(rarg) + #|sh.(FixShape.fs_rest)|) with (d.(rarg) + S #|sh.(FixShape.fs_rest)|) in hp by lia.
  have h := proprods_strip _ _ _ _ _ (sf_strip _ _ _ sf) hp. cbn [FixShape.proprods] in h.
  rw (sf_Tup _ _ _ sf) in h. cbn in h.
  apply andb_prop in h as [h1 h2]. split; [exact h1|split; [exact h2|]].
  exact (strip_prods_s_prop _ _ _ _ _ _ (sf_rest _ _ _ sf) h1 h2).
Qed.

(** ** Instances *)

(** A block's own instance, read at the valuation an instance of the right
    length determines, is that instance. *)
Lemma g_ind_abstract g (hg : genv_ok g) mdecl u v ind a :
  #|u| = #|abstract_instance mdecl.(ind_universes)| ->
  g.(g_ind) ind (abstract_ind_instance mdecl) (subst_instance_valuation u v) a ≡ g.(g_ind) ind u v a.
Proof.
  intros hl. destruct hg as [_ [hi _]]. apply hi. split; [reflexivity|]. intros i.
  have h := proj2 (inst_agree_abstract u (ind_universes mdecl) v hl) i.
  rw nth_subst_instance_val in h. exact h.
Qed.

(** ** Contexts of assumptions *)

Lemma lift_context_ass n k Δ :
  Forall (fun d => d.(decl_body) = None) Δ -> Forall (fun d => d.(decl_body) = None) (lift_context n k Δ).
Proof.
  intros h. apply ass_of_length.
  rw lift_context_length context_assumptions_lift_context (context_assumptions_ass _ h). reflexivity.
Qed.

Lemma sat_ctx_ass_app g v E Δ Γ :
  Forall (fun d => d.(decl_body) = None) Δ -> sat_ass g v E Δ ->
  sat_ctx g v (fun n => E (#|Δ| + n)) Γ -> sat_ctx g v E (Δ ++ Γ).
Proof.
  induction Δ as [|d Δ IH] in E |- *; cbn; [intros _ _ h; exact h|].
  intros hΔ [h1 h2] h3. inversion hΔ as [|? ? hd hΔ']; subst. rw hd in h2 |- *.
  split; [|split; [exact h2|exact ttS]]. apply IH; [exact hΔ'|exact h1|exact h3].
Qed.

(** The indices of a definition, read at their values. *)
Lemma map_interp_idx g v n ivs E :
  #|ivs| = n -> (forall i, i < n -> E i ≡ nth i (List.rev ivs) ∅) ->
  map (interp g v E) (List.rev (map tRel (seq 0 n))) ≡ ivs.
Proof.
  intros hl h. apply list_eqS_nth; [rw length_map List.length_rev length_map length_seq; lia|].
  intros i hi. rw length_map List.length_rev length_map length_seq in hi.
  rw (nth_indep _ _ (interp g v E (tRel 0))); [rw length_map List.length_rev length_map length_seq; lia|].
  rw map_nth rev_nth; [rw length_map length_seq; lia|].
  rw length_map length_seq. rw (map_nth tRel) seq_nth; [lia|]. cbn [interp Nat.add].
  refine (trans (h (n - S i) ltac:(lia)) _). rw rev_nth; [lia|]. rw hl. now replace (n - S (n - S i)) with i by lia.
Qed.

Lemma tsat_app_ass g v T1 T2 γ l1 l2 :
  Forall (fun d => d.(decl_body) = None) T1 -> #|l1| = #|T1| ->
  tsat g v T1 γ l1 -> tsat g v T2 (ctx_env #|l1| (List.rev l1) γ) l2 -> tsat g v (T1 ++ T2) γ (l1 ++ l2).
Proof.
  intros hT hl h1 h2. have hca : context_assumptions T1 = #|l1| by (rw (context_assumptions_ass _ hT); lia).
  apply (sndS (tsat_app _ _ _ _ _ _)). split.
  - apply (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca))). exact h1.
  - rw hca skipn_all_app. refine (tsat_ext _ _ _ _ _ _ _ h2). intros i.
    refine (sym (trans (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) i) _)).
    rw hl. exact (tenv_ass g v T1 γ l1 i hT hl).
Qed.

Lemma tsat_app_ass_inv g v T1 T2 γ l1 l2 :
  Forall (fun d => d.(decl_body) = None) T1 -> #|l1| = #|T1| -> tsat g v (T1 ++ T2) γ (l1 ++ l2) ->
  tsat g v T1 γ l1 ∧ tsat g v T2 (ctx_env #|l1| (List.rev l1) γ) l2.
Proof.
  intros hT hl h. have hca : context_assumptions T1 = #|l1| by (rw (context_assumptions_ass _ hT); lia).
  apply (fstS (tsat_app _ _ _ _ _ _)) in h. destruct h as [h1 h2]. split.
  - exact (fstS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca)) h1).
  - rw hca skipn_all_app in h2. refine (tsat_ext _ _ _ _ _ _ _ h2). intros i.
    refine (trans (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) i) _).
    rw hl. exact (tenv_ass g v T1 γ l1 i hT hl).
Qed.

Lemma proprods_prefix a b t : proprods (a + b) t -> proprods a t.
Proof.
  induction a as [|a IH] in t |- *; [reflexivity|].
  up_induct t. destruct t; cbn; try discriminate; try (exfalso; exact nu). intros h. apply andb_prop in h as [h1 h2]. now rw h1 (IH _ h2).
Qed.

Lemma map_interp_lift0k g v k l E : map (interp g v E) (map (lift0 k) l) ≡ map (interp g v (fun n => E (k + n))) l.
Proof. rw map_map. apply map_eqS. apply All_refl. intros t. constructor. apply interp_lift0. Qed.

(** ** Sorts of the products of a constructor's argument *)

(** The products a decomposition finds are those [strip_prods_s] strips;
    the type and sort it reaches are under the lifts at the head of the
    stripped type. *)
Lemma decompose_prods_strip_s t s Δ T s' :
  type_spine t ->
  FixShape.decompose_prods t s = (Δ, T, s') ->
  ∑ T'' s'', (FixShape.strip_prods_s #|Δ| t s = Some (Δ, T'', s'')) ×
    (FixShape.strip_up_s T'' s'' = (T, s')).
Proof.
  induction t in s, Δ, T, s' |- *; cbn;
    try (intros _ h; injection h as <- <- <-; eexists _, _; split; reflexivity).
  - intros hsp h. destruct (IHt _ _ _ _ hsp h) as [T'' [s'' [h1 h2]]].
    destruct #|Δ| as [|n] eqn:hn.
    + cbn in h1. injection h1 as _ e1 e2. subst T'' s''.
      eexists _, _. split; [destruct Δ; [reflexivity|discriminate]|exact h2].
    + exists T'', s''. split; [exact h1|exact h2].
  - intros hsp. destruct (FixShape.decompose_prods t2 sB) as [[Δ' T'] s''] eqn:e. intros h. injection h as <- <- <-.
    destruct (IHt2 _ _ _ _ hsp e) as [T'' [s3 [h1 h2]]]. exists T'', s3.
    rw length_app Nat.add_comm. cbn. rw h1. split; [reflexivity|exact h2].
  - discriminate.
Qed.

Lemma inst_ty_prod_sort pp pu params d na sA sB A B :
  ∑ sA' sB', (inst_ty pp pu params d (tProd na sA sB A B) =
    tProd na sA' sB' (inst_ty pp pu params d A) (inst_ty pp pu params (S d) B)) ×
    (Sort.is_propositional sB' = Sort.is_propositional sB).
Proof. eexists _, _. split; [reflexivity|]. apply is_propositional_subst_instance. Qed.

(** The products of a constructor's argument, as a branch context declares
    them, end in a codomain of the same propositionality. *)
Lemma inst_ty_strip_sort pp pu params n : forall d T s s' Δ T' sI Δc Tc sc,
  FixShape.strip_prods_s n (inst_ty pp pu params d T) s = Some (Δ, T', sI) ->
  FixShape.strip_prods_s n T s' = Some (Δc, Tc, sc) ->
  Sort.is_propositional s = Sort.is_propositional s' -> Sort.is_propositional sI = Sort.is_propositional sc.
Proof.
  induction n as [|n IH]; intros d T s s' Δ T' sI Δc Tc sc h1 h2 hs.
  - cbn in h1, h2. injection h1 as _ _ <-. injection h2 as _ _ <-. exact hs.
  - clear hs. revert d h1 h2. revert s'. induction T as [ |  |  |  | s0 s0' A IHA | na sA sB T1 IHT1 T2 IHT2 |  |  |  |  |  |  |  |  |  |  |  | T0 IHT0 sU f0 IHf0 | literal_family literal_payload | ]; intros s' d h1 h2;
      try (cbn in h2; discriminate).
    { destruct (inst_ty_up pp pu params d s0 s0' A) as [s1 [s1' e]]. rw e in h1. exact (IHA s' d h1 h2). }
    destruct (inst_ty_prod_sort pp pu params d na sA sB T1 T2) as [sA' [sB' [e hsB]]]. rw e in h1.
    cbn in h1, h2.
    destruct (FixShape.strip_prods_s n (inst_ty pp pu params (S d) T2) sB') as [[[Δ1 T1'] s1]|] eqn:e1;
      cbn in h1; [|discriminate].
    destruct (FixShape.strip_prods_s n T2 sB) as [[[Δ2 T2'] s2]|] eqn:e2; cbn in h2; [|discriminate].
    injection h1 as _ _ <-. injection h2 as _ _ <-. exact (IH _ _ _ _ _ _ _ _ _ _ e1 e2 hsB).
Qed.

(** ** The uniform parameters of a shape

    Facts on the shape [sh] of a definition on the block [kn], whose
    uniform parameters are [Pf] (under the fixed arguments), shared by the
    blocks into propositions and those into types. *)
Lemma shape_mdecl Σ kn mdecl d sh (sf : shape_facts Σ d sh) :
  lookup_env Σ kn = Some (InductiveDecl mdecl) -> sh.(FixShape.fs_ind).(inductive_mind) = kn ->
  sf_mdecl _ _ _ sf = mdecl.
Proof. intros hl hk. have h := sf_lookup _ _ _ sf. rw hk hl in h. now injection h as ->. Qed.

Lemma shape_nup Σ kn mdecl d sh (sf : shape_facts Σ d sh) :
  lookup_env Σ kn = Some (InductiveDecl mdecl) -> sh.(FixShape.fs_ind).(inductive_mind) = kn ->
  sh.(FixShape.fs_nup) = FixShape.uniform_prefix kn mdecl.
Proof. intros hl hk. rw (sf_nup _ _ _ sf) (shape_mdecl _ _ _ _ _ sf hl hk) hk. reflexivity. Qed.

Section ShapePars.
  Context (Σ : global_env) (d : def sort term) (sh : FixShape.fix_def_shape) (sf : shape_facts Σ d sh).
  Context (Pf : list term) (hp : firstn sh.(FixShape.fs_nup) sh.(FixShape.fs_pars) =
    map (lift0 (S #|sh.(FixShape.fs_rest)| + sh.(FixShape.fs_nidx))) Pf).

  Lemma shape_Pf_len : #|Pf| = sh.(FixShape.fs_nup).
  Proof.
    have h := f_equal (@length term) hp. rw length_firstn (sf_pars _ _ _ sf) !length_map length_firstn in h.
    have h2 := sf_npars _ _ _ sf. have h3 := sf_nup_le _ _ _ sf. lia.
  Qed.

  (** The uniform parameters of the type of the recursive argument are
      [Pf]. *)
  Lemma shape_fpars :
    map (lift0 (S #|sh.(FixShape.fs_rest)|)) (firstn sh.(FixShape.fs_nup) (sf_args _ _ _ sf)) =
    map (lift0 (S #|sh.(FixShape.fs_rest)| + sh.(FixShape.fs_nidx))) Pf.
  Proof.
    have hp' := hp. rw (sf_pars _ _ _ sf) firstn_map firstn_firstn in hp'.
    rw (Nat.min_l _ _ (sf_nup_le _ _ _ sf)) in hp'. exact hp'.
  Qed.

  (** The arguments of the type of the recursive argument, at values [E]
      of the fixed arguments and [ivs] of [Δ_idx]: the uniform parameters
      [Pf] and [ivs]. *)
  Lemma shape_args_sem g v E ivs : #|ivs| = sh.(FixShape.fs_nidx) ->
    map (interp g v (ctx_env #|ivs| (List.rev ivs) E)) (sf_args _ _ _ sf) ≡ map (interp g v E) Pf ++ ivs.
  Proof.
    intros hivl.
    rw -(firstn_skipn sh.(FixShape.fs_nup) (sf_args _ _ _ sf)) map_app.
    refine (fequal2 (fun a b => a ++ b) _ _).
    - have hfp := shape_fpars.
      set (E2 := fun i => ctx_env #|ivs| (List.rev ivs) E (i - S #|sh.(FixShape.fs_rest)|)).
      refine (trans (sym (trans (map_interp_lift0k g v (S #|sh.(FixShape.fs_rest)|) _ E2) _)) _).
      { apply map_interp_env. intros n. unfold E2. now replace (S #|FixShape.fs_rest sh| + n - S #|FixShape.fs_rest sh|) with n by lia. }
      rw hfp. refine (trans (map_interp_lift0k _ _ _ _ _) _).
      apply map_interp_env. intros n. unfold E2.
      replace (S #|FixShape.fs_rest sh| + FixShape.fs_nidx sh + n - S #|FixShape.fs_rest sh|) with (#|ivs| + n) by lia.
      rw ctx_env_after. reflexivity.
    - rw map_skipn.
      rw (_ : forall γ (l : list term), map (interp g v γ) l = map (interp g v γ) (map PCUICInductiveRenaming.strip_lifts l));
        [intros γ l; rw map_map; apply map_ext => t; rw interp_strip_lifts //|].
      rw -!map_skipn (sf_idx _ _ _ sf).
      apply (map_interp_idx g v _ ivs _ hivl).
      intros i hi. unfold ctx_env. rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : i < #|ivs|)). reflexivity.
  Qed.
End ShapePars.

(** ** Blocks into propositions

    The hypotheses on a block that [fix_ok] takes, for a block whose
    definitions are into propositions: its shapes [shapes] on the block
    [kn], their common fixed arguments [Δf], the uniform parameters [Pf]
    (under [Δf]) and instance [u0] of the type of their recursive
    arguments, the recursive arguments of the block's constructors at its
    own instance and at its uniform parameters, and the non-uniform
    parameters and indices of a value of the block, at the parameters
    [Pf], in the binders [Δ_idx] of the definitions. *)

Section FixProp.
  Context {cf : checker_flags} (Σ : global_env_ext) (g : genv) (hg : genv_ok g).
  Context (hctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
  Context (hclosed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl).
  Context (mfix : mfixpoint) (shapes : list FixShape.fix_def_shape) (kn : kername)
    (mdecl : mutual_inductive_body) (obs : list fix_obligation).
  Context (hmap : map_option_out (map (FixShape.def_shape Σ) mfix) = Some shapes).
  Context (hlookup : lookup_env Σ kn = Some (InductiveDecl mdecl)).
  (** The number of uniform parameters of the block. *)
  Local Abbreviation nup := (FixShape.uniform_prefix kn mdecl).
  Context (hkn : forall k sh, nth_error shapes k = Some sh -> sh.(FixShape.fs_ind).(inductive_mind) = kn).
  Context (hdefs : forall k sh, nth_error shapes k = Some sh ->
    ∑ obk, (FixShape.def_obligations kn mdecl #|mfix| shapes sh = Some obk) ×
      (forall P : fix_obligation -> Type, All P obs -> All P obk)).
  Context (Δf : context) (hfixed : forall k sh, nth_error shapes k = Some sh -> sh.(FixShape.fs_fixed) = Δf).
  Context (Pf : list term) (u0 : Instance.t).
  Context (hpars : forall k sh, nth_error shapes k = Some sh ->
    firstn sh.(FixShape.fs_nup) sh.(FixShape.fs_pars) =
      map (lift0 (S #|sh.(FixShape.fs_rest)| + sh.(FixShape.fs_nidx))) Pf /\
    sh.(FixShape.fs_u) = u0).
  Context (hu0 : #|u0| = #|abstract_instance mdecl.(ind_universes)|).
  Context (hrecarg : forall j idecl c cdecl q dd Δd ind' u' args' s',
    nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) c = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn ->
    u' = abstract_ind_instance mdecl /\
    map PCUICInductiveRenaming.strip_lifts (firstn nup args') = firstn nup (to_extended_list_k mdecl.(ind_params) (#|Δd| + (#|cdecl.(cstr_args)| - S q)))).
  Context (hprop : forall k d sh, nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    proprods (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype)).

  Lemma shapes_length : #|shapes| = #|mfix|.
  Proof. rw -(map_option_out_length _ _ hmap) length_map. reflexivity. Qed.

  Lemma shape_facts_nth k d sh :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh -> shape_facts Σ d sh.
  Proof.
    intros hk hsh. destruct (map_option_out_nth _ _ _ _ _ hmap hk) as [sh' [h1 h2]].
    rw hsh in h2. injection h2 as <-. exact (def_shape_facts _ _ _ h1).
  Qed.

  Lemma def_of_shape k sh : nth_error shapes k = Some sh -> ∑ d, nth_error mfix k = Some d.
  Proof.
    intros hsh. destruct (nth_error mfix k) as [d|] eqn:hk; [exact (d; eq_refl)|].
    apply nth_error_None in hk. have := nth_error_Some_length hsh. rw shapes_length. lia.
  Qed.

  Lemma sf_mdecl_eq k d sh (sf : shape_facts Σ d sh) : nth_error shapes k = Some sh -> sf_mdecl _ _ _ sf = mdecl.
  Proof. intros hsh. exact (shape_mdecl _ _ _ _ _ sf hlookup (hkn _ _ hsh)). Qed.

  Lemma declared_mind : declared_minductive Σ kn mdecl.
  Proof. exact (lookup_global_Some_if_In _ _ _ hlookup). Qed.

  Lemma nup_eq k d sh (sf : shape_facts Σ d sh) : nth_error shapes k = Some sh -> sh.(FixShape.fs_nup) = nup.
  Proof. intros hsh. exact (shape_nup _ _ _ _ _ sf hlookup (hkn _ _ hsh)). Qed.

  Lemma Pf_len k d sh (sf : shape_facts Σ d sh) : nth_error shapes k = Some sh -> #|Pf| = nup.
  Proof. intros hsh. rw -(nup_eq _ _ _ sf hsh). exact (shape_Pf_len _ _ _ sf _ (proj1 (hpars _ _ hsh))). Qed.

  Context (v : valuation) (γ : nat -> ZFSet).
  Context (hobm : All (fun ob => Box (interp g v γ (ob_lambda ob) ∈ interp g v γ (ob_pi ob))) obs).
  Context (hrec : forall P, rec_step g kn mdecl u0 v P ->
    forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u0 v a -> P j a x).

  Section Fixed.
  Context (δs : list ZFSet) (hδl : #|δs| = #|Δf|) (hδs : tsat g v (List.rev Δf) γ δs).

  (** The values of the fixed arguments, in front of those of [Γ]. *)
  Definition Fenv : nat -> ZFSet := ctx_env #|Δf| (List.rev δs) γ.

  Context (hidx : forall k sh ivs x, nth_error shapes k = Some sh ->
    x ∈ g.(g_ind) sh.(FixShape.fs_ind) u0 v (map (interp g v Fenv) Pf ++ ivs) ->
    #|ivs| = sh.(FixShape.fs_nidx) ->
    tsat g v (List.rev (firstn sh.(FixShape.fs_nidx) (tl sh.(FixShape.fs_tele)))) Fenv ivs).

  (** The arguments of the type of a definition's recursive argument, at
      the fixed values and at indices [ivs]: the uniform parameters [Pf]
      and the values of [Δ_idx]. *)
  Lemma args_sem k d sh (sf : shape_facts Σ d sh) ivs :
    nth_error shapes k = Some sh -> #|ivs| = sh.(FixShape.fs_nidx) ->
    map (interp g v (ctx_env #|ivs| (List.rev ivs) Fenv)) (sf_args _ _ _ sf) ≡ map (interp g v Fenv) Pf ++ ivs.
  Proof. intros hsh. exact (shape_args_sem _ _ _ sf _ (proj1 (hpars _ _ hsh)) g v Fenv ivs). Qed.

  (** What the induction on the values of the block shows: at the fixed
      values [δs], a value [x] of the block at indices in the binders of a
      definition's indices inhabits the definition's type after its
      recursive argument. *)
  Definition Pp (j : nat) (a : list ZFSet) (x : ZFSet) : SProp :=
    x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u0 v a ->
    forall k d sh, nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
      sh.(FixShape.fs_ind).(inductive_ind) = j ->
      forall ivs, a ≡ map (interp g v Fenv) Pf ++ ivs -> #|ivs| = sh.(FixShape.fs_nidx) ->
      tsat g v (List.rev (firstn sh.(FixShape.fs_nidx) (tl sh.(FixShape.fs_tele)))) Fenv ivs ->
      ∅ ∈ interp g v (ctx_env (S sh.(FixShape.fs_nidx)) (x :: List.rev ivs) Fenv) sh.(FixShape.fs_B).

  (** The induction hypotheses of a branch, all the one proof, satisfy
      their context when [Pp] holds of the recursive arguments. *)
  Lemma ih_prop k d sh idecl c cdecl br inds ihs N bs :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    declared_inductive Σ sh.(FixShape.fs_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) c = Some cdecl ->
    #|br.(bcontext)| = #|cdecl.(cstr_args)| ->
    sh.(FixShape.fs_p).(puinst) = u0 ->
    let p' := ob_pred sh inds in
    let brctx := (case_branch_type sh.(FixShape.fs_ind) mdecl idecl p' br
                    (FixShape.motive (case_predicate_context sh.(FixShape.fs_ind) mdecl idecl p') p') c cdecl).1 in
    FixShape.ih_entries kn nup shapes (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|)
      #|cdecl.(cstr_args)| cdecl.(cstr_args) brctx = Some ihs ->
    let pv := map (interp g v N) sh.(FixShape.fs_pars) in
    let w := subst_instance_valuation u0 v in
    let E := tenv g w (ctel cdecl) (penv g w mdecl pv) bs in
    tsat g w (ctel cdecl) (penv g w mdecl pv) bs ->
    firstn nup pv ≡ map (interp g v Fenv) Pf ->
    (forall j, N (S (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|) + j) ≡ Fenv j) ->
    rec_ih g kn u0 v w Pp cdecl E ->
    sat_ass g v (ctx_env #|ihs| (repeat ∅ #|ihs|) (branch_env g v mdecl cdecl sh.(FixShape.fs_p).(puinst) pv bs N))
      (FixShape.ih_context brctx ihs).
  Proof.
    intros hk hsh hd hc hbl hpu p' brctx hihs pv w E hts hpv hNF hIH.
    have hcl := hclosed _ _ _ hd. destruct (ctor_closed _ hcl hc) as [hca _].
    have sf := shape_facts_nth _ _ _ hk hsh.
    have hpl : #|sh.(FixShape.fs_pars)| = mdecl.(ind_npars).
    { rw (sf_pars _ _ _ sf) length_map length_firstn. have := sf_npars _ _ _ sf.
      rw (sf_mdecl_eq _ _ _ sf hsh). lia. }
    have hcsl : context_assumptions (subst_instance p'.(puinst) mdecl.(ind_params)) = #|p'.(pparams)|.
    { rw context_assumptions_subst_instance. cbn. rw hpl. exact (eq_sym (ic_npars _ _ _ hcl)). }
    set (cs := mk_ctx_subst (subst_instance p'.(puinst) mdecl.(ind_params)) p'.(pparams)).
    have hcs : context_subst (subst_instance p'.(puinst) mdecl.(ind_params)) p'.(pparams) cs
      := mk_ctx_subst_spec hcsl.
    have hbrl : #|brctx| = #|cdecl.(cstr_args)|.
    { unfold brctx. rw case_branch_type_fst. unfold case_branch_context, case_branch_context_gen.
      rw MRList.map2_length. unfold pre_case_branch_context_gen.
      rw inst_case_context_length cstr_branch_context_length. unfold forget_types. rw length_map. lia. }
    rw hpu. set (BE := branch_env g v mdecl cdecl u0 pv bs N).
    apply sat_ass_ih_context. intros q e hq.
    have hql := nth_error_Some_length hq.
    destruct (ih_entries_spec _ _ _ _ _ _ _ _ hihs q e hq)
      as [m dd decl Δd ind0 u0' args0 s0 Δ T sT i' u' args' sI k' sh' hdd hdecl hass hdec hkn' hstrip hup hsh'
          hshi hnargs ->].
    (* the hypothesis is the one proof *)
    have e0 : ctx_env #|ihs| (repeat ∅ #|ihs|) BE (#|ihs| - S q) = ∅.
    { unfold ctx_env. rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : #|ihs| - S q < #|ihs|)). apply nth_repeat. }
    rw e0.
    set (Eq := fun i => ctx_env #|ihs| (repeat ∅ #|ihs|) BE (#|ihs| - q + i)).
    assert (hqE : forall i, Eq (q + i) ≡ BE i).
    { intros i. unfold Eq. replace (#|ihs| - q + (q + i)) with (#|ihs| + i) by lia. rw ctx_env_after. reflexivity. }
    have hΔa := strip_prods_ass _ _ _ _ (strip_prods_s_strip _ _ _ _ _ _ hstrip).
    have hΔl := strip_prods_s_length _ _ _ _ _ _ hstrip.
    destruct (def_of_shape _ _ hsh') as [d' hk'].
    have sf' := shape_facts_nth _ _ _ hk' hsh'.
    destruct (shape_prop _ _ _ sf' (hprop _ _ _ hk' hsh')) as [hsB' _].
    unfold FixShape.ih_type. apply empty_in_it_mkProd.
    { cbn [FixShape.ih_tele FixShape.ih_entry_for]. exact (lift_context_ass _ _ _ hΔa). }
    { exact hsB'. }
    intros bvals hbl' hts'.
    cbn [FixShape.ih_tele FixShape.ih_entry_for] in hbl'. rw lift_context_length in hbl'.
    have hidxl : #|skipn nup args'| = sh'.(FixShape.fs_nidx) by (rw length_skipn; lia).
    have hsem := ih_entry_sem g v nup (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|)
                   #|cdecl.(cstr_args)| m q Δ sT T args' k' sh' BE Eq bvals hqE hidxl
                   ltac:(rw (context_assumptions_ass _ hΔa); exact hbl') (eq_sym (context_assumptions_ass _ hΔa)).
    cbv zeta in hsem. destruct hsem as [hiff [_ hbody]].
    have hts2 := fstS hiff hts'.
    (* the recursive argument, as the constructor declares it *)
    have hm := nth_error_Some_length hdd.
    have hdecl' : nth_error (case_branch_context sh.(FixShape.fs_ind) mdecl p' (forget_types br.(bcontext)) cdecl) m =
                  Some decl.
    { destruct (nth_error brctx m) as [d0|] eqn:hn; [|apply nth_error_None in hn; lia].
      subst decl. unfold brctx in hn. rw case_branch_type_fst in hn. exact hn. }
    have hbn : #|forget_types br.(bcontext)| = #|cdecl.(cstr_args)| by (unfold forget_types; rw length_map; exact hbl).
    have hbvd : #|bvals| = #|Δd| by lia.
    have hrc := recarg_corr g hg (declared_name Σ) v sh.(FixShape.fs_ind) mdecl cdecl p' (forget_types br.(bcontext))
                  cs N bs m decl dd Δd ind0 u0' args0 s0 Δ T sT i' u' args' sI bvals hcs (ic_params _ _ _ hcl) hca hbn
                  hdecl' hdd hdec hstrip hup hbvd.
    unfold p' in hrc. cbn [ob_pred puinst pparams] in hrc. rw hpu in hrc.
    destruct hrc as [[[h12 hargs]] ->].
    have he' := fstS h12 hts2.
    (* the value of the recursive argument is in the block *)
    have hql' : nth_error (ctel cdecl) (#|cdecl.(cstr_args)| - S m) = Some dd.
    { unfold ctel. rw -nth_error_rev; [exact hm|exact hdd]. }
    have hmem := tsat_nth _ _ _ _ _ _ _ hts hql' hass.
    have hlen : #|ctel cdecl| = #|cdecl.(cstr_args)| by (unfold ctel; now rw List.length_rev).
    rw hlen in hmem.
    replace (#|cstr_args cdecl| - S (#|cstr_args cdecl| - S m)) with m in hmem by lia.
    replace (#|cstr_args cdecl| - (#|cstr_args cdecl| - S m)) with (S m) in hmem by lia.
    have hres := uncn_in_p _ _ _ _ _ _ _ hmem he'.
    rw (decompose_prods_concl_interp _ _ _ _ _ _ _ _ hdec) in hres. cbn [interp] in hres.
    destruct (hrecarg _ _ _ _ _ _ _ _ _ _ _ (proj2 hd) hc hdd hass hdec (eq_sym hkn')) as [hu0' hR4].
    rw hu0' in hres.
    have hres' := transpS (fun X => _ ∈ X) (g_ind_abstract g hg mdecl u0 v ind0 _ hu0) hres.
    destruct ind0 as [kn0 j0]. cbn in hkn'. subst kn0.
    have hP := hIH m dd Δd _ _ _ _ hdd hass hdec eq_refl (tup bvals) he' hres'.
    set (a' := map (interp g w (tenvn #|Δd| (fun i => E (S m + i)) (tup bvals))) args0) in *.
    set (x' := uncn #|Δd| dd.(decl_type) (E m) (tup bvals)) in *.
    (* its parameters are those of the definitions *)
    assert (hfa0 : map (interp g w (tenvn #|Δd| (fun i => E (S m + i)) (tup bvals)))
                     (to_extended_list_k mdecl.(ind_params) (#|Δd| + (#|cstr_args cdecl| - S m))) ≡ pv).
    { replace (#|Δd| + (#|cstr_args cdecl| - S m)) with ((#|Δd| + (#|cstr_args cdecl| - S m)) + 0) by lia.
      rw to_extended_list_k_lift map_map.
      refine (trans (map_eqS _ _ _ (All_refl _ _ (fun t => box (interp_lift0 _ _ _ _ _)))) _).
      refine (to_extended_list_sem g w w _ junk _ _ _ _).
      - unfold pv. rw length_map hpl. exact (ic_npars _ _ _ hcl).
      - intros i hi. cbn beta.
        rw -Nat.add_assoc. refine (trans (tenvn_shift _ _ _ _) _).
        replace (S m + (#|cstr_args cdecl| - S m + i)) with (#|ctel cdecl| + i) by lia.
        unfold E. refine (trans (tenv_shift _ _ _ _ _ _) _). reflexivity. }
    assert (hfa : firstn nup a' ≡ map (interp g v Fenv) Pf).
    { unfold a'. rw firstn_map.
      rw (_ : map (interp g w (tenvn #|Δd| (fun i => E (S m + i)) (tup bvals))) (firstn nup args0) =
              map (interp g w (tenvn #|Δd| (fun i => E (S m + i)) (tup bvals))) (map PCUICInductiveRenaming.strip_lifts (firstn nup args0))).
      { rw map_map. apply map_ext. intros t. rw interp_strip_lifts. reflexivity. }
      rw hR4 -firstn_map. exact (trans (fequal (firstn nup) hfa0) hpv). }
    have hal : #|a'| = #|args'|.
    { have h := eqS_nat _ _ (fequal (@length ZFSet) hargs). rw !length_map in h. unfold a'. rw length_map. lia. }
    set (ivs := skipn nup a').
    assert (ha : a' ≡ map (interp g v Fenv) Pf ++ ivs).
    { rw -(firstn_skipn nup a'). exact (fequal (fun l => l ++ ivs) hfa). }
    have hivl : #|ivs| = sh'.(FixShape.fs_nidx) by (unfold ivs; rw length_skipn; lia).
    assert (hmem' : x' ∈ g.(g_ind) sh'.(FixShape.fs_ind) u0 v (map (interp g v Fenv) Pf ++ ivs)).
    { rw hshi. exact (transpS (fun a => x' ∈ g.(g_ind) _ u0 v a) ha hres'). }
    have hti := hidx _ _ _ _ hsh' hmem' hivl.
    have hB := hP hres' k' d' sh' hk' hsh' ltac:(rw hshi; reflexivity) ivs ha hivl hti.
    (* the hypothesis's body is the type of the definition after its
       recursive argument, at the recursive argument applied *)
    refine (transpS (fun X => ∅ ∈ X) (sym (trans hbody _)) hB).
    assert (hFix : forall j, BE (#|cstr_args cdecl| + S (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|) + j) ≡ Fenv j).
    { intros j. rw -Nat.add_assoc. unfold BE. refine (trans (branch_env_shift _ _ _ _ _ _ _ _ _) _). exact (hNF j). }
    assert (hiv : map (interp g v (tenv g v (List.rev Δ) (fun i => BE (S m + i)) bvals)) (skipn nup args') ≡ ivs).
    { rw map_skipn. exact (fequal (skipn nup) hargs). }
    assert (hBm : BE m ≡ E m) by (unfold BE; exact (branch_env_arg _ _ _ _ _ _ _ _ _ hm)).
    assert (hx' : appsA sT (BE m) bvals ≡ x').
    { unfold x'. destruct bvals as [|b0 bvals0].
      - cbn [appsA]. cbn in hbvd. rw -hbvd. cbn [uncn]. exact hBm.
      - cbn [appsA]. destruct (Sort.is_propositional sT) eqn:hsI.
        + have hty := branch_context_nth _ _ _ _ _ _ _ _ hbn hdecl' hdd. rw hty in hstrip.
          have hsp := recarg_type_spine _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstrip hup.
          have hdc := fst (projT2 (projT2 (decompose_prods_strip_s _ _ _ _ _ hsp hdec))).
          have hs0 := inst_ty_strip_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstrip hdc eq_refl.
          rw hsI in hs0.
          exact (sym (uncn_prop g w _ _ _ _ _ _ _ _ _ hdc (eq_sym hs0)
                        ltac:(cbn in hbvd; lia) hmem he')).
        + refine (trans (fequal (fun f => apps f _) hBm) _).
          have hty := branch_context_nth _ _ _ _ _ _ _ _ hbn hdecl' hdd. rw hty in hstrip.
          have hsp := recarg_type_spine _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstrip hup.
          exact (sym (uncn_tup _ _ _ _ _ _ (fst (projT2 (decompose_prods_strip _ _ _ _ _ hsp hdec))) hbvd)). }
    apply interp_ext. intros i. refine (trans (ctx_env_ext _ _ _ _ hFix i) _).
    exact (fequal (fun l => ctx_env _ l Fenv i) (fequal2 (fun y l => y :: List.rev l) hx' hiv)).
  Qed.

  (** The induction step: at a constructor's value whose recursive
      arguments satisfy [Pp], each definition's type after its recursive
      argument is inhabited, by the obligation of the constructor's branch
      at the arguments of the definition, the induction hypotheses all the
      one proof. *)
  Lemma step_prop : rec_step g kn mdecl u0 v Pp.
  Proof.
    intros j idecl c cdecl pv iv bs hj hc hpvl hpvs hfit hIH hx k d sh hk hsh hjk ivs ha hivl hivs.
    have sf := shape_facts_nth _ _ _ hk hsh.
    have hmd := sf_mdecl_eq _ _ _ sf hsh.
    have hd : declared_inductive Σ sh.(FixShape.fs_ind) mdecl idecl.
    { split; [rw (hkn _ _ hsh); exact declared_mind|rw hjk; exact hj]. }
    have hind : sh.(FixShape.fs_ind) = {| inductive_mind := kn; inductive_ind := j |}.
    { rw -(hkn _ _ hsh) -hjk. now destruct (FixShape.fs_ind sh). }
    destruct (hpars _ _ hsh) as [hshp hshu].
    destruct (hdefs _ _ hsh) as [obk [hdo hall]].
    destruct (def_obligations_facts _ _ _ _ _ _ hdo) as [idecl' inds hnth _ hwfp hwfb _ hpu hpctx _ hobs'].
    rw (proj2 hd) in hnth. injection hnth as <-.
    rw hshu in hpu.
    have hbrl : #|idecl.(ind_ctors)| = #|sh.(FixShape.fs_brs)|.
    { have h := wf_branchesP idecl sh.(FixShape.fs_brs). rw hwfb in h. inversion h as [h'|]. exact (Forall2_length h'). }
    destruct (nth_error sh.(FixShape.fs_brs) c) as [br|] eqn:hbr.
    2:{ apply nth_error_None in hbr. have := nth_error_Some_length hc. lia. }
    destruct (hobs' c cdecl br hc hbr) as [ob [hob hobn]].
    destruct (All_nth_error _ _ _ _ _ (hall _ hobm) hobn) as [hobm'].
    destruct (branch_obligation_inv _ _ _ _ _ _ _ _ _ _ _ hob) as [hbl [ihs [t [hihs [_ ->]]]]].
    rw (nup_eq _ _ _ sf hsh) in hihs.
    unfold ctor_fits in hfit. rw hc in hfit. destruct hfit as [hbsl [hts hci]].
    have hbsl' := eqS_nat _ _ hbsl.
    destruct (shape_prop _ _ _ sf (hprop _ _ _ hk hsh)) as [_ [hpr hsc]].
    (* the parameters and indices of the value: the uniform parameters
       [Pf], followed by the values of [Δ_idx] *)
    have hPfl := Pf_len _ _ _ sf hsh.
    have hle : nup <= mdecl.(ind_npars) := FixShape.uniform_prefix_le kn mdecl.
    assert (hpv : pv ≡ firstn mdecl.(ind_npars) (map (interp g v Fenv) Pf ++ ivs)).
    { have h := fequal (firstn mdecl.(ind_npars)) ha.
      rw (firstn_app_left _ pv iv (eq_sym hpvl)) in h. exact h. }
    assert (hiv : iv ≡ skipn mdecl.(ind_npars) (map (interp g v Fenv) Pf ++ ivs)).
    { have h := fequal (skipn mdecl.(ind_npars)) ha.
      rw (skipn_all_app_eq _ pv iv (eq_sym hpvl)) in h. exact h. }
    set (x := ctor_val idecl c bs) in *.
    set (env0 := ctx_env (S sh.(FixShape.fs_nidx)) (x :: List.rev ivs) Fenv).
    apply (empty_in_prods g v _ _ env0 hpr). intros e' he'.
    rw (strip_prods_concl _ _ _ _ (strip_prods_s_strip _ _ _ _ _ _ (sf_rest _ _ _ sf))).
    (* the arguments of the definition: the fixed ones, the indices, the
       value, and those after it *)
    set (rs := tlist #|sh.(FixShape.fs_rest)| e').
    have hrsl : #|rs| = #|sh.(FixShape.fs_rest)| := tlist_length _ _.
    have hstr := strip_prods_s_strip _ _ _ _ _ _ (sf_rest _ _ _ sf).
    have hrs := strip_prods_tlist g v _ _ _ _ _ _ hstr he'.
    assert (htv : tvals #|sh.(FixShape.fs_rest)| e' ≡ List.rev rs).
    { refine (trans (fequal (tvals _) (tup_tlist g v _ _ _ _ he')) _). fold rs. rw -hrsl. exact (tvals_tup rs). }
    have htel := sf_tele _ _ _ sf.
    have hΔa := strip_prods_ass _ _ _ _ (sf_strip _ _ _ sf).
    have hfx := hfixed _ _ hsh.
    have hΔsplit : sf_Δ _ _ _ sf = firstn sh.(FixShape.fs_nidx) (sf_Δ _ _ _ sf) ++ Δf.
    { rw -hfx (sf_fixed _ _ _ sf) firstn_skipn. reflexivity. }
    have hΔl := sf_Δlen _ _ _ sf. have hnl := sf_nidx_le _ _ _ sf.
    have hΔfl : #|Δf| = d.(rarg) - sh.(FixShape.fs_nidx) by (rw -hfx (sf_fixed _ _ _ sf) length_skipn; lia).
    set (l := δs ++ ivs ++ [x] ++ rs).
    have hll : #|l| = S d.(rarg) + #|sh.(FixShape.fs_rest)| by (unfold l; rw !length_app; cbn; lia).
    have hstrip := strip_prods_add _ _ _ _ _ _ _ (sf_stripB _ _ _ sf) hstr.
    (* the arguments are values of the definition's binders *)
    assert (hsat : tsat g v (List.rev (sh.(FixShape.fs_rest) ++
              vass (sf_na _ _ _ sf) (sf_sA0 _ _ _ sf) (sf_X _ _ _ sf) :: sf_Δ _ _ _ sf)) γ l).
    { rw List.rev_app_distr. cbn [List.rev]. rw hΔsplit List.rev_app_distr -!app_assoc.
      have hΔa' := hΔa. rw hΔsplit in hΔa'. apply List.Forall_app in hΔa' as [hia hfa].
      apply tsat_app_ass; [exact (Forall_rev hfa)|rw List.length_rev; exact hδl|exact hδs|].
      rw hδl. fold Fenv.
      apply tsat_app_ass.
      { exact (Forall_rev hia). }
      { rw List.length_rev length_firstn. lia. }
      { rw htel in hivs. exact hivs. }
      apply tsat_app_ass; [constructor; [reflexivity|constructor]|reflexivity| |].
      - cbn. split; [|exact ttS]. rw (sf_X_interp _ _ _ sf) hind hshu.
        refine (transpS (fun a => x ∈ g.(g_ind) _ u0 v a) _ hx).
        exact (trans ha (sym (args_sem _ _ _ sf _ hsh hivl))).
      - refine (tsat_ext _ _ _ _ _ _ _ hrs). intros i.
        cbn [length List.rev Datatypes.app]. rw hivl. exact (ctx_env_app 1 [x] _ (List.rev ivs) Fenv i eq_refl). }
    have he := strip_prods_tup g v _ _ _ _ γ l hstrip hll hsat.
    (* the values at the node *)
    set (N := tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ (tup l)).
    assert (hN : forall i, N i ≡ tenvn #|sh.(FixShape.fs_rest)| env0 e' i).
    { intros i. refine (trans _ (sym (tenvn_ctx_env _ _ _ _))).
      refine (trans _ (fequal (fun l0 => ctx_env _ l0 env0 i) (sym htv))).
      have e1 := tenvn_tup l γ i. rw hll in e1. refine (trans e1 _).
      have hrl : List.rev l = List.rev rs ++ (x :: List.rev ivs) ++ List.rev δs.
      { unfold l. rw !List.rev_app_distr. cbn. now rw -!app_assoc. }
      rw hrl. replace (S d.(rarg) + #|FixShape.fs_rest sh|) with
        (#|FixShape.fs_rest sh| + (S (FixShape.fs_nidx sh) + #|Δf|)) by lia.
      have hl1 : #|List.rev rs| = #|FixShape.fs_rest sh| by (rw List.length_rev; exact hrsl).
      have hl2 : #|x :: List.rev ivs| = S (FixShape.fs_nidx sh) by (cbn; rw List.length_rev hivl; reflexivity).
      refine (trans (ctx_env_app _ _ _ _ _ _ hl1) _).
      apply ctx_env_ext. intros j0.
      refine (trans (ctx_env_app _ _ _ _ _ _ hl2) _).
      reflexivity. }
    have hshift : forall n, tenvn #|sh.(FixShape.fs_rest)| env0 e' (#|sh.(FixShape.fs_rest)| + n) ≡ env0 n
      := tenvn_shift _ _ _.
    assert (hNx : N #|sh.(FixShape.fs_rest)| ≡ x).
    { refine (trans (hN _) _). have h := hshift 0. rw Nat.add_0_r in h. exact h. }
    assert (hNF : forall j, N (S (sh.(FixShape.fs_nidx) + #|sh.(FixShape.fs_rest)|) + j) ≡ Fenv j).
    { intros j0. replace (S (FixShape.fs_nidx sh + #|FixShape.fs_rest sh|) + j0) with
        (#|FixShape.fs_rest sh| + (S (FixShape.fs_nidx sh) + j0)) by lia.
      refine (trans (hN _) (trans (hshift _) _)). unfold env0. rw ctx_env_after. reflexivity. }
    assert (hlift : forall l, map (interp g v N) (map (lift0 (S #|sh.(FixShape.fs_rest)|)) l) ≡
                              map (interp g v (ctx_env #|ivs| (List.rev ivs) Fenv)) l).
    { intros l0. refine (trans (map_interp_lift0k _ _ _ _ _) _). apply map_interp_env. intros n.
      replace (S #|FixShape.fs_rest sh| + n) with (#|FixShape.fs_rest sh| + S n) by lia.
      refine (trans (hN _) (trans (hshift _) _)). unfold env0. rw -hivl. reflexivity. }
    assert (hpvN : map (interp g v N) sh.(FixShape.fs_pars) ≡ pv).
    { rw (sf_pars _ _ _ sf). refine (trans (hlift _) _). rw hmd -firstn_map.
      exact (trans (fequal (firstn mdecl.(ind_npars)) (args_sem _ _ _ sf _ hsh hivl)) (sym hpv)). }
    assert (hpvP : firstn nup (map (interp g v N) sh.(FixShape.fs_pars)) ≡ map (interp g v Fenv) Pf).
    { refine (trans (fequal (firstn nup) (trans hpvN hpv)) _).
      rw firstn_firstn (Nat.min_l _ _ hle) (firstn_app_left _ (map (interp g v Fenv) Pf) ivs).
      - rw length_map. exact (eq_sym hPfl).
      - reflexivity. }
    have hpp := sym hpvN.
    have hts' := transpS (fun pv => tsat g (subst_instance_valuation u0 v) (ctel cdecl)
                   (penv g (subst_instance_valuation u0 v) mdecl pv) bs) hpp hts.
    have hIH' := transpS (fun pv => rec_ih g kn u0 v (subst_instance_valuation u0 v) Pp cdecl
                   (tenv g (subst_instance_valuation u0 v) (ctel cdecl) (penv g (subst_instance_valuation u0 v) mdecl pv) bs))
                   hpp hIH.
    assert (hci' : cindices g (subst_instance_valuation u0 v) mdecl cdecl (map (interp g v N) sh.(FixShape.fs_pars)) bs ≡
              map (interp g v N) (map (lift0 (S #|sh.(FixShape.fs_rest)|)) (skipn mdecl.(ind_npars) (sf_args _ _ _ sf)))).
    { refine (trans (transpS (fun pv => cindices _ _ _ _ pv bs ≡ iv) hpp hci) (trans hiv _)).
      refine (sym (trans (hlift _) _)). rw -skipn_map.
      exact (fequal (skipn mdecl.(ind_npars)) (args_sem _ _ _ sf _ hsh hivl)). }
    have hih := ih_prop k d sh idecl c cdecl br inds ihs N bs hk hsh hd hc hbl hpu hihs hts' hpvP hNF hIH'.
    (* the obligation of the branch at the node *)
    have hon := ob_at_node Σ g hg hctor hclosed v γ d sh sf idecl inds c cdecl br ihs t (tup l) bs (repeat ∅ #|ihs|).
    cbv zeta in hon. rw hmd hpu in hon. rw hpu in hih.
    have hres := hon hd hc hwfp hpctx hbl hobm' he hbsl' hts' hNx hci' (repeat_length _ _) hih.
    rw hsc in hres. exact (transpS (fun X => ∅ ∈ X) (interp_ext _ _ _ _ _ hN) hres).
  Qed.

  Lemma values_prop j a x : x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u0 v a -> Pp j a x.
  Proof. exact (hrec Pp step_prop j a x). Qed.
  End Fixed.

  Context (hidx : forall δs, #|δs| = #|Δf| -> tsat g v (List.rev Δf) γ δs ->
    forall k sh ivs x, nth_error shapes k = Some sh ->
    x ∈ g.(g_ind) sh.(FixShape.fs_ind) u0 v (map (interp g v (Fenv δs)) Pf ++ ivs) ->
    #|ivs| = sh.(FixShape.fs_nidx) ->
    tsat g v (List.rev (firstn sh.(FixShape.fs_nidx) (tl sh.(FixShape.fs_tele)))) (Fenv δs) ivs).

  (** The types of the definitions are inhabited. *)
  Lemma inh_prop k d : nth_error mfix k = Some d -> ∅ ∈ interp g v γ d.(dtype).
  Proof.
    intros hk.
    destruct (nth_error shapes k) as [sh|] eqn:hsh.
    2:{ apply nth_error_None in hsh. have := nth_error_Some_length hk. rw shapes_length in hsh. lia. }
    have sf := shape_facts_nth _ _ _ hk hsh.
    have hp := hprop _ _ _ hk hsh.
    apply (empty_in_prods g v (S d.(rarg))); [exact (proprods_prefix _ _ _ hp)|]. intros e he.
    rw (strip_prods_concl _ _ _ _ (sf_stripB _ _ _ sf)).
    have hts := strip_prods_tlist g v _ _ _ _ γ e (sf_stripB _ _ _ sf) he.
    set (el := tlist (S d.(rarg)) e) in *.
    have hel : #|el| = S d.(rarg) := tlist_length _ _.
    have hfx := hfixed _ _ hsh.
    have hΔsplit : sf_Δ _ _ _ sf = firstn sh.(FixShape.fs_nidx) (sf_Δ _ _ _ sf) ++ Δf.
    { rw -hfx (sf_fixed _ _ _ sf) firstn_skipn. reflexivity. }
    have hΔl := sf_Δlen _ _ _ sf. have hnl := sf_nidx_le _ _ _ sf.
    have hΔfl : #|Δf| = d.(rarg) - sh.(FixShape.fs_nidx) by (rw -hfx (sf_fixed _ _ _ sf) length_skipn; lia).
    have hΔa := strip_prods_ass _ _ _ _ (sf_strip _ _ _ sf).
    rw hΔsplit in hΔa. apply List.Forall_app in hΔa as [hia hfa].
    (* the fixed values, the indices and the value *)
    set (δs := firstn #|Δf| el). set (ivs := firstn sh.(FixShape.fs_nidx) (skipn #|Δf| el)).
    have hδl : #|δs| = #|Δf| by (unfold δs; rw length_firstn; lia).
    have hivl : #|ivs| = sh.(FixShape.fs_nidx) by (unfold ivs; rw length_firstn length_skipn; lia).
    destruct (skipn sh.(FixShape.fs_nidx) (skipn #|Δf| el)) as [|x [|y l']] eqn:hx.
    1,3: have h := f_equal (@length ZFSet) hx; rw !length_skipn in h; cbn [length] in h; lia.
    have hsplit : el = δs ++ ivs ++ [x].
    { unfold δs, ivs. rw -hx !firstn_skipn. reflexivity. }
    rw hsplit in hts. cbn [List.rev] in hts. rw hΔsplit List.rev_app_distr -!app_assoc in hts.
    destruct (tsat_app_ass_inv _ _ _ _ _ _ _ (Forall_rev hfa) ltac:(rw List.length_rev; exact hδl) hts) as [hδs hts1].
    rw hδl in hts1.
    have hil : #|ivs| = #|List.rev (firstn sh.(FixShape.fs_nidx) (sf_Δ _ _ _ sf))|
      by (rw List.length_rev length_firstn; lia).
    destruct (tsat_app_ass_inv _ _ _ _ _ _ _ (Forall_rev hia) hil hts1)
      as [hivs hts2].
    cbn in hts2. destruct hts2 as [hxm _]. rw (sf_X_interp _ _ _ sf) in hxm.
    have ha := args_sem δs _ _ _ sf _ hsh hivl.
    have hxm' := transpS (fun a => x ∈ _ a) ha hxm. cbn [interp] in hxm'.
    destruct (hpars _ _ hsh) as [_ hshu]. rw hshu in hxm'.
    have hind : sh.(FixShape.fs_ind) = {| inductive_mind := kn; inductive_ind := sh.(FixShape.fs_ind).(inductive_ind) |}.
    { rw -(hkn _ _ hsh). now destruct (FixShape.fs_ind sh). }
    assert (hivs' : tsat g v (List.rev (firstn sh.(FixShape.fs_nidx) (tl sh.(FixShape.fs_tele)))) (Fenv δs) ivs).
    { rw (sf_tele _ _ _ sf). exact hivs. }
    rw hind in hxm'.
    have hB := values_prop δs hδl hδs (hidx δs hδl hδs) _ _ _ hxm' hxm' k d sh hk hsh eq_refl ivs (eqS_refl _) hivl hivs'.
    refine (transpS (fun X => ∅ ∈ X) (interp_ext _ _ _ _ _ _) hB). intros i.
    refine (trans _ (sym (tenvn_ctx_env _ _ _ _))).
    assert (htv : tvals (S d.(rarg)) e ≡ List.rev el).
    { refine (trans (fequal (tvals _) (tup_tlist g v _ _ _ _ he)) _). fold el. rw -hel. exact (tvals_tup el). }
    refine (trans _ (fequal (fun l0 => ctx_env _ l0 γ i) (sym htv))).
    rw hsplit !List.rev_app_distr. cbn [List.rev Datatypes.app].
    replace (S d.(rarg)) with (S sh.(FixShape.fs_nidx) + #|Δf|) by lia.
    have hl2 : #|x :: List.rev ivs| = S (FixShape.fs_nidx sh) by (cbn; rw List.length_rev hivl; reflexivity).
    refine (sym (trans (ctx_env_app _ _ _ _ _ _ hl2) _)). reflexivity.
  Qed.

  (** The block has the unique solution of the one proofs, its bodies
      being in their types when the functions are. *)
  Theorem fix_ok_prop :
    (forall l, #|l| = #|mfix| ->
      (forall k, k < #|mfix| -> nth k l ∅ ∈ interp g v γ (fdty mfix k)) ->
      forall k, k < #|mfix| ->
        interp g v (ctx_env #|mfix| (List.rev l) γ) (fdbody mfix k) ∈ interp g v γ (fdty mfix k)) ->
    exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))).
  Proof.
    intros hbody. apply fix_sol_prop; [| |exact hbody]; intros k hk; unfold fdty.
    all: destruct (nth_error mfix k) as [d|] eqn:hk'; [|apply nth_error_None in hk'; lia].
    all: destruct (nth_error shapes k) as [sh|] eqn:hsh;
      [|apply nth_error_None in hsh; rw shapes_length in hsh; lia].
    - apply (proprods_sub _ _ (S d.(rarg) + #|sh.(FixShape.fs_rest)|)); [lia|exact (hprop _ _ _ hk' hsh)].
    - exact (inh_prop _ _ hk').
  Qed.
End FixProp.

(** ** Curried functions applied to arguments

    Towards blocks into types: the function [curn] builds from the values
    at the nodes, applied to the values of its first arguments, is the
    function of the values at the nodes extending them ([apps_curn]); an
    application of it that is inhabited is at values of its domains
    ([apps_curn_dom]). *)

(** A tuple [l], continued by the tuple [e]. *)
Fixpoint tupcat (l : list ZFSet) (e : ZFSet) : ZFSet :=
  match l with
  | [] => e
  | a :: l => ⟨ a ; tupcat l e ⟩
  end.

Lemma tupcat_nil l : tupcat l ∅ = tup l.
Proof. induction l as [|a l IH]; cbn; [reflexivity|now rw IH]. Qed.

Lemma apps_empty l : apps ∅ l ≡ ∅.
Proof.
  induction l as [|a l IH]; cbn; [reflexivity|].
  exact (trans (fequal (fun f => apps f l) (app_empty a)) IH).
Qed.

Section Curried.
  Context (g : genv) (v : valuation).

  Lemma apps_curn a b t γ F l :
    relprods a t -> #|l| = a -> tup l ∈ dsetn g v a t γ ->
    apps (curn g v (a + b) t γ F) l ≡
    curn g v b (dconcln a t) (tenvn a γ (tup l)) (fun e2 => F (tupcat l e2)).
  Proof.
    induction a as [|a IH] in t, γ, F, l |- *.
    - destruct l; [|discriminate]. intros. reflexivity.
    - up_induct t. intros hr. destruct (relprods_S _ _ nu hr) as (na & s1 & s2 & A & B & -> & hs2 & hr').
      destruct l as [|x l]; [discriminate|]. intros hl hd. cbn in hl.
      apply (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ hs2) in hd. destruct hd as [a0 [ha0 [e' [he' ee]]]].
      destruct (pair_inj _ _ _ _ ee) as [ex el].
      have hx := transpS (fun y => y ∈ _) (sym ex) ha0.
      have hl' := transp2S (fun y z => z ∈ dsetn g v a B (scons y γ)) (sym ex) (sym el) he'.
      cbn [apps curn Nat.add]. rw hs2. refine (trans (fequal (fun f => apps f l) (app_lam _ _ _ hx)) _).
      refine (trans (IH _ _ _ l hr' ltac:(lia) hl') _).
      cbn [dconcln tenvn tup tupcat].
      exact (transp2S (fun y z => curn g v b (dconcln a B) (tenvn a (scons x γ) (tup l)) _ ≡
                                  curn g v b (dconcln a B) (tenvn a (scons y γ) z) _)
               (sym (pfst_pair x (tup l))) (sym (psnd_pair x (tup l))) (eqS_refl _)).
  Qed.

  Lemma apps_curn_full a t γ F l :
    relprods a t -> #|l| = a -> tup l ∈ dsetn g v a t γ -> apps (curn g v a t γ F) l ≡ F (tup l).
  Proof.
    intros hr hl hd. have h := apps_curn a 0 t γ F l hr hl hd. rw Nat.add_0_r in h.
    cbn [curn] in h. rw tupcat_nil in h. exact h.
  Qed.

  Lemma apps_curn_dom a t γ F l z :
    relprods a t -> #|l| = a -> z ∈ apps (curn g v a t γ F) l -> tup l ∈ dsetn g v a t γ.
  Proof.
    induction a as [|a IH] in t, γ, F, l, z |- *.
    - destruct l; [|discriminate]. intros. exact empty_in_oneS.
    - up_induct t. intros hr. destruct (relprods_S _ _ nu hr) as (na & s1 & s2 & A & B & -> & hs2 & hr').
      destruct l as [|x l]; [discriminate|]. intros hl hz. cbn in hl.
      cbn [apps curn] in hz. rw hs2 in hz.
      destruct (apps_inhabited _ _ _ hz) as [y hy]. have hx := app_lam_dom _ _ _ _ hy.
      have hz' := transpS (fun f => z ∈ apps f l) (app_lam _ _ _ hx) hz.
      exact (pair_in_dsetn _ _ _ _ _ _ _ _ _ _ _ hs2 hx (IH _ _ _ l _ hr' ltac:(lia) hz')).
  Qed.

  (** An inhabited application of a function of a type whose first
      products are into types is at values of their domains. *)
  Lemma apps_dom a t γ f l z :
    relprods a t -> f ∈ interp g v γ t -> #|l| = a -> z ∈ apps f l -> tup l ∈ dsetn g v a t γ.
  Proof.
    intros hr hf hl hz. have e := curn_uncn g v a t γ f hr hf.
    exact (apps_curn_dom a t γ _ l z hr hl (transpS (fun f => z ∈ apps f l) (sym e) hz)).
  Qed.
  Lemma dsetn_dsetp m t γ e : e ∈ dsetn g v m t γ -> e ∈ dsetp g v m t γ.
  Proof.
    induction m as [|m IH] in t, γ, e |- *; [intros h; exact h|].
    up_induct t. intros h. destruct t; try (exfalso; exact nu); try (cbn in h; destruct (ZFinempty _ h)).
    destruct (Sort.is_propositional sB) eqn:hs; [cbn in h; rw hs in h; destruct (ZFinempty _ h)|].
    apply (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ hs) in h. destruct h as [a [ha [e' [he' ee]]]].
    refine (transpS (fun x => x ∈ _) (sym ee) _). exact (pair_in_dsetp _ _ _ _ _ _ _ _ _ _ _ ha (IH _ _ _ he')).
  Qed.
End Curried.

(** ** Values of inductive types in a type *)

(** The values of an inductive type in a type determine their
    constructor and its arguments. *)
Lemma ctor_val_tag idecl c c' bs bs' :
  Sort.is_propositional idecl.(ind_sort) = false -> ctor_val idecl c bs ≡ ctor_val idecl c' bs' -> c = c'.
Proof.
  intros hrel e. unfold ctor_val in e. rw hrel in e.
  exact (eqS_nat _ _ (tag_inj _ _ (fstS (pair_inj _ _ _ _ e)))).
Qed.

Lemma ctor_val_args idecl c c' bs bs' :
  Sort.is_propositional idecl.(ind_sort) = false -> #|bs| = #|bs'| ->
  ctor_val idecl c bs ≡ ctor_val idecl c' bs' -> bs ≡ bs'.
Proof.
  intros hrel hl e. refine (trans (sym (dec_ctor_val idecl c bs hrel)) _).
  refine (trans (fequal (branch_bs idecl #|bs|) e) _). rw hl. exact (dec_ctor_val idecl c' bs' hrel).
Qed.

Lemma ctor_val_nonempty idecl c bs :
  Sort.is_propositional idecl.(ind_sort) = false -> ctor_val idecl c bs ≡ ∅ -> FalseS.
Proof. intros hrel e. unfold ctor_val in e. rw hrel in e. exact (pair_not_empty _ _ e). Qed.

Section CaseRel.
  Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).
  Context (hbranch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    forall cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
    g.(g_branch) ind k u v pv cv ≡ branch_sem g mdecl idecl k u v pv cv).

  (** A match on a value of an inductive type in a type is its branch. *)
  Lemma case_select_rel v γ ci (p : predicate term) brs mdecl idecl k cdecl br bs pv cv :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error brs k = Some br ->
    #|br.(bcontext)| = #|cdecl.(cstr_args)| ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    cv ≡ ctor_val idecl k bs ->
    case_val g v γ ci p brs pv cv ≡ interp g v (branch_env g v mdecl cdecl p.(puinst) pv bs γ) br.(bbody).
  Proof.
    intros hd hk hbr hbcl hbl hip hcv. unfold case_val.
    refine (trans (fequal (fun x => case_sel x (mapi (fun k br =>
              interp g v (ctx_env #|bcontext br| (g_branch g (ci_ind ci) k (puinst p) v pv x) γ)
                (bbody br)) brs)) hcv) _).
    unfold ctor_val at 1. rw hip.
    assert (hkl : k < #|brs|) by (now apply nth_error_Some_length in hbr).
    eapply trans; [apply case_sel_ctor; rw mapi_length; exact hkl|].
    rw (nth_mapi _ _ _ _ _ hbr).
    apply (branch_val_eq Σ g hbranch v γ (ci_ind ci) p mdecl idecl k cdecl br bs pv _ hd hk hbcl).
    rw -hbl. exact (dec_ctor_val idecl k bs hip).
  Qed.
End CaseRel.

(** ** Blocks into types: tools *)

Lemma relprods_strip a b t Δ T :
  FixShape.strip_prods a t = Some (Δ, T) -> relprods (a + b) t -> relprods b T.
Proof.
  induction a as [|a IH] in t, Δ |- *; [cbn; intros h; now injection h as _ <-|].
  up_induct t. intros h. destruct (strip_prods_S _ _ _ _ nu h) as (na & sA & sB & A & B & Δ' & -> & h' & ->).
  cbn [Nat.add relprods]. intros hp. apply andb_prop in hp as [_ hp]. exact (IH _ _ h' hp).
Qed.

Lemma strip_prods_s_rel n t s Δ T s' :
  FixShape.strip_prods_s n t s = Some (Δ, T, s') -> Sort.is_propositional s = false -> relprods n t ->
  Sort.is_propositional s' = false.
Proof.
  induction n as [|n IH] in t, s, Δ, T, s' |- *; [cbn; intros h; now injection h as _ _ <-|].
  up_induct t. destruct t; cbn; try discriminate; try (exfalso; exact nu).
  destruct (FixShape.strip_prods_s n t2 sB) as [[[Δ0 T0] s0]|] eqn:e; cbn; [|discriminate].
  intros h. injection h as _ _ <-. intros _ hp. apply andb_prop in hp as [hs hp].
  apply (IH _ _ _ _ _ e); [now destruct (Sort.is_propositional sB)|exact hp].
Qed.

(** A definition whose first products, up to those of [Δ_rest], are into
    types has [B'] in a type. *)
Lemma shape_rel Σ d sh (sf : shape_facts Σ d sh) :
  relprods (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype) ->
  Sort.is_propositional sh.(FixShape.fs_sB) = false × relprods #|sh.(FixShape.fs_rest)| sh.(FixShape.fs_B) ×
  Sort.is_propositional sh.(FixShape.fs_score) = false.
Proof.
  intros hp. replace (S d.(rarg) + #|sh.(FixShape.fs_rest)|) with (d.(rarg) + S #|sh.(FixShape.fs_rest)|) in hp by lia.
  have h := relprods_strip _ _ _ _ _ (sf_strip _ _ _ sf) hp. cbn [FixShape.relprods] in h.
  rw (sf_Tup _ _ _ sf) in h. cbn in h.
  apply andb_prop in h as [h1 h2]. have h1' : Sort.is_propositional (FixShape.fs_sB sh) = false by now destruct Sort.is_propositional.
  split; [exact h1'|split; [exact h2|]].
  exact (strip_prods_s_rel _ _ _ _ _ _ (sf_rest _ _ _ sf) h1' h2).
Qed.

Lemma tenvn_lt m E E' e i : i < m -> tenvn m E e i ≡ tenvn m E' e i.
Proof.
  intros hi. refine (trans (tenvn_ctx_env _ _ _ _) (trans _ (sym (tenvn_ctx_env _ _ _ _)))).
  unfold ctx_env. now rw (proj2 (Nat.ltb_lt _ _) hi).
Qed.

Lemma tenvn_ge m E e i : m <= i -> tenvn m E e i ≡ E (i - m).
Proof. intros hi. have h := tenvn_shift m E e (i - m). now replace (m + (i - m)) with i in h by lia. Qed.

(** With no induction hypotheses, no call is replaced. *)
Lemma branch_call_nil nB nfixed nrest nidx nidxs k k' stk :
  FixShape.branch_call nB nfixed nrest nidx nidxs [] k k' stk = None.
Proof.
  unfold FixShape.branch_call. destruct (_ <=? _); [reflexivity|]. destruct (negb _); [reflexivity|].
  destruct (nth_error stk _) as [a|]; [|reflexivity].
  destruct (decompose_app (aa_arg a)) as [[] bargs]; try reflexivity.
  destruct (_ && _); reflexivity.
Qed.

(** A term from which [abstract] removes the functions of a block, with no
    induction hypothesis, reads the same in two environments that agree
    on the local variables and, past the block's functions, on the
    context's. *)
Section AbsLoc.
  Context (g : genv) (v : valuation) (nloc nfix : nat)
    (call : nat -> nat -> list app_annot -> option term).
  Context (hcall : forall k k' stk, call k k' stk = None).

  Definition LocRel (Bo Ba : nat -> ZFSet) : SProp :=
    (forall i, i < nloc -> Ba (0 + i) ≡ Bo i) ∧ (forall i, nloc + nfix <= i -> Ba (i - nfix + 0) ≡ Bo i).

  Lemma LocRel_ext Bo Ba Bo' Ba' : (forall i, Bo i ≡ Bo' i) -> (forall i, Ba i ≡ Ba' i) ->
    LocRel Bo Ba -> LocRel Bo' Ba'.
  Proof.
    intros eo ea [h1 h2]. split.
    - intros i hi. exact (trans (sym (ea _)) (trans (h1 i hi) (eo i))).
    - intros i hi. exact (trans (sym (ea _)) (trans (h2 i hi) (eo i))).
  Qed.

  Lemma abstract_loc_sem t r Eo Ea :
    FixShape.abstract nloc nfix 0 call 0 [] t = Some r -> LocRel Eo Ea -> interp g v Ea r ≡ interp g v Eo t.
  Proof.
    intros e hr.
    assert (hc : forall k k' stk r Eo Ea so, call k k' stk = Some r -> AgreeE LocRel k Eo Ea ->
               StkRel g v Eo Ea so stk -> interp g v Ea r ≡ interp g v Eo (mkApps (tRel (k + nloc + nfix - 1 - k')) so)).
    { intros k k' stk r' Eo' Ea' so hk. rw hcall in hk. discriminate. }
    assert (hl : forall Bo Ba, LocRel Bo Ba -> forall i, i < nloc -> Ba (0 + i) ≡ Bo i).
    { intros Bo Ba h. exact (fstS h). }
    assert (ho : forall Bo Ba, LocRel Bo Ba -> forall i, nloc + nfix <= i -> Ba (i - nfix + 0) ≡ Bo i).
    { intros Bo Ba h. exact (sndS h). }
    destruct (abstract_sem g v nloc nfix 0 call LocRel LocRel_ext hl ho hc t) as [hA].
    assert (hag : AgreeE LocRel 0 Eo Ea).
    { split; [intros i hi; destruct (Nat.nlt_0_r _ hi)|exact hr]. }
    exact (hA 0 [] r Eo Ea [] e hag All2_nil).
  Qed.
End AbsLoc.

(** ** What the premises of [type_Fix] provide *)

Lemma fix_context_ass mfix : Forall (fun d => d.(decl_body) = None) (fix_context mfix).
Proof.
  unfold fix_context, mapi. apply Forall_rev.
  assert (h : forall (f : nat -> def sort term -> context_decl), (forall i d, (f i d).(decl_body) = None) ->
            forall l n, Forall (fun d => d.(decl_body) = None) (mapi_rec f l n)).
  { intros f hf l. induction l as [|d l IH]; intros n; cbn; constructor; [apply hf|apply IH]. }
  apply h. intros. reflexivity.
Qed.

Section Prems.
  Context {cf : checker_flags} {gc : GuardChecker} {gsh : GuardShape} (Σ : global_env_ext) (g : genv).

  (** A block whose obligations are typed is recursor-shaped: the guard
      accepts its skeleton, and its annotations pass the check, as
      otherwise its obligation would be [annotation_mismatch], which no
      derivation types. *)
  Lemma fix_prems_obligations_real Γ mfix :
    fix_prems Σ g Γ mfix -> ∑ obs, FixShape.fix_obligations Σ mfix = Some obs.
  Proof.
    intros (_ & _ & _ & _ & _ & hobs). rw gsh_obligations in hobs.
    destruct (FixShape.fix_obligations Σ mfix) as [obs|] eqn:e; [now exists obs|exfalso].
    unfold FixShape.fix_obligation_list in hobs. rw e in hobs.
    inversion hobs as [|? ? p]. exact (PCUICGuardCorrectProofs.typing_annotation_mismatch (tpx_tp Σ g p.1).1).
  Qed.

  (** The premises of [type_Fix] on the obligations of a recursor-shaped
      block.  The model reads the obligations through this lemma only. *)
  Lemma fix_prems_obligation_types Γ mfix obs :
    fix_prems Σ g Γ mfix -> FixShape.fix_obligations Σ mfix = Some obs ->
    All (fun ob => ((Σ ⨾ Γ ⊢ ob_lambda ob : ob_pi ob) × Pty Σ g Γ (ob_lambda ob) (ob_pi ob)) ×
                   ((Σ ⨾ Γ ⊢ ob_pi ob : tSort (ob_pi_sort ob)) × Pty Σ g Γ (ob_pi ob) (tSort (ob_pi_sort ob)))) obs.
  Proof.
    intros (_ & _ & _ & _ & _ & hobs) ho. rw gsh_obligations in hobs. unfold FixShape.fix_obligation_list in hobs. rw ho in hobs.
    eapply All_impl; [exact hobs|]. intros ob [h1 h2]. exact (tpx_tp Σ g h1, tpx_tp Σ g h2).
  Qed.

  (** The closures of the obligations have the typed replacement property. *)
  Lemma fix_prems_obligations_abs Γ mfix obs :
    fix_prems Σ g Γ mfix -> FixShape.fix_obligations Σ mfix = Some obs ->
    All (fun ob => PabsT Σ g Γ (ob_lambda ob)) obs.
  Proof.
    intros (_ & _ & _ & _ & _ & hobs) ho. rw gsh_obligations in hobs. unfold FixShape.fix_obligation_list in hobs. rw ho in hobs.
    eapply All_impl; [exact hobs|]. intros ob [[_ [_ [h _]]] _]. exact h.
  Qed.

  (** The closed forms of the obligations are in their types. *)
  Lemma fix_prems_obligations Γ mfix obs :
    fix_prems Σ g Γ mfix -> FixShape.fix_obligations Σ mfix = Some obs ->
    forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    All (fun ob => Box (interp g v γ (ob_lambda ob) ∈ interp g v γ (ob_pi ob))) obs.
  Proof.
    intros hp ho v γ hv hγ.
    eapply All_impl; [exact (fix_prems_obligation_types Γ mfix obs hp ho)|]. intros ob [[_ [_ hm]] _].
    destruct (box2_fst hm) as [h]. constructor. exact (h v γ hv hγ).
  Qed.

  (** The bodies are in their types when the functions are. *)
  Lemma fix_prems_bodies Γ mfix :
    fix_prems Σ g Γ mfix ->
    forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    forall l, #|l| = #|mfix| ->
      (forall k, k < #|mfix| -> nth k l ∅ ∈ interp g v γ (fdty mfix k)) ->
      forall k, k < #|mfix| ->
        interp g v (ctx_env #|mfix| (List.rev l) γ) (fdbody mfix k) ∈ interp g v γ (fdty mfix k).
  Proof.
    intros (_ & _ & _ & hbod & _ & _) v γ hv hγ l hl hin k hk.
    unfold fdty, fdbody. destruct (nth_error mfix k) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
    destruct (All_nth_error _ _ _ _ _ hbod hd) as [[_ [_ hm]] _].
    destruct (box2_fst hm) as [h].
    assert (hE : sat_ctx g v (ctx_env #|mfix| (List.rev l) γ) (fix_context mfix ++ Γ)).
    { apply sat_ctx_ass_app.
      - exact (fix_context_ass mfix).
      - apply sat_ass_fix_context; [exact hl|]. intros k' hk'.
        have h' := hin k' hk'. unfold fdty in h'.
        destruct (nth_error mfix k') as [d'|] eqn:hd'; [|apply nth_error_None in hd'; lia].
        rw (nth_fix_tys g v γ mfix k' d' hd'). exact h'.
      - refine (sat_ctx_ext _ _ _ _ _ _ hγ). intros i. rw fix_context_length ctx_env_after. reflexivity. }
    have h' := h v _ hv hE. refine (transpS (fun X => _ ∈ X) _ h').
    cbn. rw fix_context_length. refine (trans (interp_lift0 _ _ _ _ _) _). apply interp_ext. intros i. rw ctx_env_after. reflexivity.
  Qed.

  (** The types of the definitions satisfy [headok]. *)
  Lemma fix_prems_headok Γ mfix :
    fix_prems Σ g Γ mfix ->
    forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    forall k, k < #|mfix| -> headok g v γ (fdty mfix k).
  Proof.
    intros (_ & _ & hty & _ & _ & _) v γ hv hγ k hk.
    unfold fdty. destruct (nth_error mfix k) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
    destruct (All_nth_error _ _ _ _ _ hty hd) as [_ [_ [[_ [_ [_ hk']]] _]]].
    exact (hk' v γ hv hγ).
  Qed.
End Prems.

(** ** The block hypotheses

    What [fix_ok] assumes of a recursor-shaped block, beyond what the
    kernel checks: the type of the recursive argument of every definition
    has the same uniform parameters [Pf] (under the fixed arguments) and
    instance [u0], of the right length; the recursive arguments of the
    constructors of the block are at its own instance and at its uniform
    parameters; and the non-uniform parameters and indices of a value of
    the block, at the parameters [Pf], are in the binders [Δ_idx] of the
    definitions. *)
Record block_hyps {cf : checker_flags} (Σ : global_env_ext) (g : genv) (Γ : context) (mfix : mfixpoint)
    (shapes : list FixShape.fix_def_shape) (kn : kername) (mdecl : mutual_inductive_body) : Type := {
  bh_Pf : list term;
  bh_u0 : Instance.t;
  bh_pars : forall k sh, nth_error shapes k = Some sh ->
    firstn sh.(FixShape.fs_nup) sh.(FixShape.fs_pars) =
      map (lift0 (S #|sh.(FixShape.fs_rest)| + sh.(FixShape.fs_nidx))) bh_Pf /\
    sh.(FixShape.fs_u) = bh_u0;
  bh_u0len : #|bh_u0| = #|abstract_instance mdecl.(ind_universes)|;
  bh_recarg : forall j idecl c cdecl q dd Δd ind' u' args' s',
    nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) c = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn ->
    u' = abstract_ind_instance mdecl /\
    map PCUICInductiveRenaming.strip_lifts (firstn (FixShape.uniform_prefix kn mdecl) args') =
      firstn (FixShape.uniform_prefix kn mdecl)
        (to_extended_list_k mdecl.(ind_params) (#|Δd| + (#|cdecl.(cstr_args)| - S q)));
  bh_idx : forall Δf, (forall k sh, nth_error shapes k = Some sh -> sh.(FixShape.fs_fixed) = Δf) ->
    forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    forall δs, #|δs| = #|Δf| -> tsat g v (List.rev Δf) γ δs ->
    forall k sh ivs x, nth_error shapes k = Some sh ->
    x ∈ g.(g_ind) sh.(FixShape.fs_ind) bh_u0 v (map (interp g v (ctx_env #|Δf| (List.rev δs) γ)) bh_Pf ++ ivs) ->
    #|ivs| = sh.(FixShape.fs_nidx) ->
    tsat g v (List.rev (firstn sh.(FixShape.fs_nidx) (tl sh.(FixShape.fs_tele)))) (ctx_env #|Δf| (List.rev δs) γ) ivs }.

(** ** Blocks into propositions have unique solutions *)

Theorem fix_ok_prop_block {cf : checker_flags} {gc : GuardChecker} {gsh : GuardShape} (Σ : global_env_ext) (g : genv) (hg : genv_ok g)
  (hctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args)
  (hclosed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl)
  (hrec : forall kn mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    declared_minductive Σ kn mdecl -> #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    rec_step g kn mdecl u v P ->
    forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a -> P j a x)
  Γ mfix :
  fix_prems Σ g Γ mfix ->
  (forall obs (bf : block_facts Σ mfix obs),
     block_hyps Σ g Γ mfix (bf_shapes _ _ _ bf) (bf_kn _ _ _ bf) (bf_mdecl _ _ _ bf) ×
     (forall k d sh, nth_error mfix k = Some d -> nth_error (bf_shapes _ _ _ bf) k = Some sh ->
        proprods (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype))) ->
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
         exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix)))).
Proof.
  intros hp hh. destruct (fix_prems_obligations_real Σ g Γ mfix hp) as [obs ho].
  have bf := fix_obligations_facts _ _ _ ho.
  destruct (hh obs bf) as [bh hprop].
  set (Δf := match bf_shapes _ _ _ bf with sh :: _ => sh.(FixShape.fs_fixed) | [] => [] end).
  assert (hfixed : forall k sh, nth_error (bf_shapes _ _ _ bf) k = Some sh -> sh.(FixShape.fs_fixed) = Δf).
  { intros k sh hk. unfold Δf. destruct (bf_shapes _ _ _ bf) as [|sh0 shs] eqn:e; [destruct k; discriminate|].
    have h := bf_fixed _ _ _ bf k 0 sh sh0. rw e in h. exact (h hk eq_refl). }
  constructor. intros v γ hv hγ.
  exact (fix_ok_prop Σ g hg hctor hclosed mfix (bf_shapes _ _ _ bf) (bf_kn _ _ _ bf) (bf_mdecl _ _ _ bf) obs
           (bf_map _ _ _ bf) (bf_lookup _ _ _ bf) (bf_kn_eq _ _ _ bf) (bf_defs _ _ _ bf) Δf hfixed
           (bh_Pf _ _ _ _ _ _ _ bh) (bh_u0 _ _ _ _ _ _ _ bh) (bh_pars _ _ _ _ _ _ _ bh) (bh_u0len _ _ _ _ _ _ _ bh)
           (bh_recarg _ _ _ _ _ _ _ bh) hprop v γ (fix_prems_obligations Σ g Γ mfix obs hp ho v γ hv hγ)
           (fun P hs => hrec _ _ _ _ P (lookup_global_Some_if_In _ _ _ (bf_lookup _ _ _ bf)) (bh_u0len _ _ _ _ _ _ _ bh) hs)
           (bh_idx _ _ _ _ _ _ _ bh Δf hfixed v γ hv hγ)
           (fix_prems_bodies Σ g Γ mfix hp v γ hv hγ)).
Qed.

End ModelFixSol.
