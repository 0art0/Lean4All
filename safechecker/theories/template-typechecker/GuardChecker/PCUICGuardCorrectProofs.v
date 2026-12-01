(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICWeakeningEnv
     PCUICAnnotationSkeleton PCUICGuardCorrectSpec
     PCUICNamelessDef.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICFixShapeSubst
     PCUICFixShapeSkeleton PCUICStructuralGuard.
Import FixShape.

(** * The properties of the structural guard of [PCUICStructuralGuard.v]

    The structural guard holds when the check
    [fix_obligations_lk] succeeds on the nameless annotation skeleton of the
    block, the inductive blocks being looked up through their nameless
    skeletons.  The check reads the global environment only
    to look up the inductive block the fixpoints recurse on, so the guard is
    stable under any environment that answers that lookup the same way, and
    so are the obligations, which run the same check on the block itself.
    The guard reads no annotation, so it satisfies the annotation laws of
    [GuardCheckerCorrect].  It does not read the local context.  It accepts
    every block whose check on the annotations succeeds
    ([PCUICFixShapeSkeletonCheck.fix_obligations_skeleton]), so [type_Fix]
    accepts the blocks it accepted when the guard was that check
    ([fix_guard_premises] there).  The laws are assembled into
    [GuardCheckerCorrect] in [PCUICStructuralGuardCorrect.v]. *)

Set Default Goal Selector "!".

(** ** Changing the environment *)

Ltac nope := try discriminate; try (intros ?; discriminate).

Lemma def_shape_lk_lookup lk lk' d sh :
  def_shape_lk lk d = Some sh ->
  lk' sh.(fs_ind).(inductive_mind) = lk sh.(fs_ind).(inductive_mind) ->
  def_shape_lk lk' d = Some sh.
Proof.
  rw /def_shape_lk. destruct strip_prods as [[Δ T]|]; cbn [obind]; nope.
  destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | native_ind native_value | ]; nope. destruct (strip_up_s X sA0) as [X' sA] eqn:ex.
  have hx := f_equal fst ex. rw strip_up_s_fst in hx. cbn in hx. try rw hx.
  destruct X' as [| | | | | | | | | | ind u args| | | | | | | | native_ind native_value | ]; nope. intros h hl.
  have hsh : fs_ind sh = ind.
  { move: h. destruct (lk (inductive_mind ind)) as [m|]; cbn [obind]; nope.
    intros e. rw /obind in e.
    repeat (match type of e with context [match ?x with _ => _ end] => destruct x end;
            try discriminate e).
    injection e as <-. reflexivity. }
  rw hsh in hl. rw hl. exact h.
Qed.

Lemma def_shape_lk_kn lk d sh :
  def_shape_lk lk d = Some sh -> def_kn d = Some sh.(fs_ind).(inductive_mind).
Proof.
  rw /def_shape_lk /def_kn. destruct strip_prods as [[Δ T]|]; cbn [obind]; nope.
  destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | native_ind native_value | ]; nope. destruct (strip_up_s X sA0) as [X' sA] eqn:ex.
  have hx := f_equal fst ex. rw strip_up_s_fst in hx. cbn in hx. try rw hx.
  destruct X' as [| | | | | | | | | | ind u args| | | | | | | | native_ind native_value | ]; nope. intros h.
  move: h. destruct (lk (inductive_mind ind)) as [m|]; cbn [obind]; nope.
  intros e. rw /obind in e.
  repeat (match type of e with context [match ?x with _ => _ end] => destruct x end;
          try discriminate e).
  injection e as <-. reflexivity.
Qed.

Lemma def_shape_lk_at lk lk' d kn :
  def_kn d = Some kn -> lk' kn = lk kn -> def_shape_lk lk' d = def_shape_lk lk d.
Proof.
  rw /def_kn /def_shape_lk. destruct strip_prods as [[Δ T]|]; cbn [obind]; [|reflexivity].
  destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | native_ind native_value | ]; nope. destruct (strip_up_s X sA0) as [X' sA] eqn:ex.
  have hx := f_equal fst ex. rw strip_up_s_fst in hx. cbn in hx. try rw hx.
  destruct X' as [| | | | | | | | | | ind u args| | | | | | | | native_ind native_value | ]; nope. intros [= <-] e. rw e //.
Qed.

Lemma def_shape_lk_none lk d : def_kn d = None -> def_shape_lk lk d = None.
Proof.
  intros h. destruct (def_shape_lk lk d) as [sh|] eqn:e; [|reflexivity].
  rw (def_shape_lk_kn _ _ _ e) in h. discriminate.
Qed.

Lemma map_option_out_none {A B} (f : A -> option B) l x :
  In x l -> f x = None -> map_option_out (map f l) = None.
Proof.
  induction l as [|y l IH]; [easy|]. intros [<-|hin] hx; cbn.
  - rw hx. reflexivity.
  - destruct (f y); [|reflexivity]. rw (IH hin hx). reflexivity.
Qed.

(** The check looks the environment up at the inductive every definition
    recurses on ([def_kn]) only. *)
Lemma fix_obligations_lk_lookups lk lk' mfix kn :
  (forall d, In d mfix -> def_kn d = Some kn) -> lk' kn = lk kn ->
  fix_obligations_lk lk' mfix = fix_obligations_lk lk mfix.
Proof.
  intros hkn e. rw /fix_obligations_lk.
  rw (_ : map (def_shape_lk lk') mfix = map (def_shape_lk lk) mfix).
  { apply map_ext_in => d hd. exact (def_shape_lk_at _ _ _ _ (hkn d hd) e). }
  destruct (map_option_out (map (def_shape_lk lk) mfix)) as [[|sh rest]|] eqn:hs;
    cbn [obind]; try reflexivity.
  have hall := map_option_out_map_Some _ _ _ hs.
  destruct mfix as [|d0 mfix']; [depelim hall|]. depelim hall.
  have hm : inductive_mind (fs_ind sh) = kn.
  { have h0 := def_shape_lk_kn _ _ _ e0. rw (hkn d0 (or_introl eq_refl)) in h0. congruence. }
  rw hm e //.
Qed.

(** A successful check looks up one block only, which has an eliminator. *)
Lemma fix_obligations_lk_block lk mfix obs :
  fix_obligations_lk lk mfix = Some obs ->
  exists kn mdecl idecl,
    lk kn = Some mdecl /\
    In idecl mdecl.(ind_bodies) /\ idecl.(ind_kelim) <> None /\
    (forall d, In d mfix -> def_kn d = Some kn) /\
    (forall lk', lk' kn = lk kn -> fix_obligations_lk lk' mfix = Some obs).
Proof.
  rw /fix_obligations_lk. intros h.
  apply obind_Some in h as [shapes [hs h]].
  have hall := map_option_out_map_Some _ _ _ hs.
  destruct shapes as [|sh rest]; [discriminate|].
  destruct forallb eqn:hf; [|discriminate].
  destruct uniform_block eqn:hu; [|discriminate].
  destruct (lk _) as [mdecl|] eqn:e; try discriminate.
  destruct recargs_prefix_ok eqn:hra; [|discriminate].
  exists (inductive_mind (fs_ind sh)), mdecl.
  have h' := h. apply obind_Some in h' as [obss [hobs _]].
  have hobs' := map_option_out_map_Some _ _ _ hobs. depelim hobs'.
  move: e0. rw /def_obligations. destruct (nth_error _ _) as [idecl|] eqn:hn; cbn; [|discriminate].
  destruct (ind_kelim idecl) eqn:hk; cbn; [|discriminate]. intros _.
  exists idecl. split; [exact e|]. split; [eapply nth_error_In; exact hn|]. split; [congruence|].
  have hmind : All (fun sh' => inductive_mind (fs_ind sh') = inductive_mind (fs_ind sh)) (sh :: rest).
  { constructor; [reflexivity|]. eapply forallb_All in hf. eapply All_impl; [exact hf|].
    cbn. intros x hx. move/andP: hx => [hx _]. now apply/eqb_spec. }
  split.
  { intros d hd.
    have hkn : All (fun d => def_kn d = Some (inductive_mind (fs_ind sh))) mfix.
    { eapply All2_All_left; [eapply All2_All_mix_right; [exact hmind|exact hall]|].
      cbn. intros x sh' [hx hm]. rw (def_shape_lk_kn _ _ _ hx) hm //. }
    destruct (All_In _ _ _ hd hkn) as [hd0]. exact hd0. }
  intros lk' hl.
  have hs' : map_option_out (map (def_shape_lk lk') mfix) = Some (sh :: rest).
  { rw -(map_id (sh :: rest)). apply map_option_out_map_All2.
    eapply All2_impl; [eapply All2_All_mix_right; [exact hmind|exact hall]|].
    cbn. intros d sh' [hd hm]. eapply def_shape_lk_lookup; [exact hd|]. rw hm. exact hl. }
  rw hs' /= hf hu hl e hra //.
Qed.

Lemma lookup_ind_Some Σ kn mdecl :
  lookup_ind Σ kn = Some mdecl <-> lookup_env Σ kn = Some (InductiveDecl mdecl).
Proof.
  rw /lookup_ind. destruct (lookup_env Σ kn) as [[|m]|]; split; try discriminate; congruence.
Qed.

Lemma fix_obligations_block Σ mfix obs :
  fix_obligations Σ mfix = Some obs ->
  exists kn mdecl idecl,
    lookup_env Σ kn = Some (InductiveDecl mdecl) /\
    In idecl mdecl.(ind_bodies) /\ idecl.(ind_kelim) <> None /\
    (forall Σ', lookup_env Σ' kn = lookup_env Σ kn -> fix_obligations Σ' mfix = Some obs).
Proof.
  intros h. apply fix_obligations_lk_block in h as (kn & mdecl & idecl & hl & hin & hk & _ & hall).
  exists kn, mdecl, idecl. split; [now apply lookup_ind_Some|]. do 2 (split; [assumption|]).
  intros Σ' e. apply hall. rw /lookup_ind e //.
Qed.

Lemma lookup_env_arities_env Σ kn md c :
  c <> kn -> lookup_env (arities_env Σ kn md).1 c = lookup_env Σ.1 c.
Proof.
  intros hc. rw /arities_env /lookup_env /=.
  destruct (eqb_spec c kn); [contradiction|reflexivity].
Qed.

(** A block of the arities environment has no eliminator, so a guarded
    block of that environment is another one. *)
Lemma fix_obligations_arities Σ kn md mfix obs :
  fix_obligations (arities_env Σ kn md).1 mfix = Some obs ->
  fix_obligations Σ.1 mfix = Some obs.
Proof.
  intros h. apply fix_obligations_block in h as [kn' [mdecl [idecl [hl [hin [hk hall]]]]]].
  apply hall. destruct (eqb_spec kn' kn) as [->|hne].
  - exfalso. move: hl. rw /arities_env /lookup_env /= eqb_refl. intros [= <-].
    move: hin. rw /arities_decl /=. intros hin. apply in_map_iff in hin as [i [<- _]].
    now apply hk.
  - symmetry. now apply lookup_env_arities_env.
Qed.

(** ** The guard does not read the local context *)

Lemma guard_local_context b Σ Γ Γ' mfix :
  @guard structural_guard_checker b Σ Γ mfix -> @guard structural_guard_checker b Σ Γ' mfix.
Proof. rw !structural_guard_spec. exact id. Qed.

(** ** The skeleton check *)

Lemma skeleton_lookup_ind_Some Σ kn m :
  skeleton_lookup_ind Σ kn = Some m ->
  exists m0, lookup_env Σ kn = Some (InductiveDecl m0) /\
    m = nl_mutual_inductive_body (guard_block_skeleton m0).
Proof.
  rw /skeleton_lookup_ind /lookup_ind. destruct (lookup_env Σ kn) as [[|m0]|]; cbn; try discriminate.
  intros [= <-]. now exists m0.
Qed.

(** A block the guard accepts recurses on a declared inductive block with an
    eliminator. *)
Lemma skeleton_accepted_block Σ mfix :
  skeleton_accepted Σ mfix ->
  exists kn mdecl idecl,
    lookup_env Σ kn = Some (InductiveDecl mdecl) /\
    In idecl mdecl.(ind_bodies) /\ idecl.(ind_kelim) <> None /\
    (forall d, In d mfix -> def_kn (guard_skeleton_def d) = Some kn).
Proof.
  rw /skeleton_accepted. destruct fix_obligations_lk as [obs|] eqn:e; [intros _|discriminate].
  apply fix_obligations_lk_block in e as (kn & ms & ids & hl & hin & hk & hkn & _).
  apply skeleton_lookup_ind_Some in hl as [m [hl ->]].
  move: hin. rw /guard_block_skeleton /=. intros hin.
  apply in_map_iff in hin as [i' [<- hin]]. apply in_map_iff in hin as [i [<- hin]].
  exists kn, m, i. split; [exact hl|]. split; [exact hin|]. split; [exact hk|].
  intros d hd. apply hkn. now apply in_map.
Qed.

(** An environment that answers the lookup of every block with an
    eliminator the same way accepts the same blocks, with the same
    obligations. *)
Definition answers_alike (Σ Σ' : global_env) (f : global_env -> kername -> option mutual_inductive_body) :=
  forall kn mdecl, lookup_env Σ kn = Some (InductiveDecl mdecl) ->
    (exists idecl, In idecl mdecl.(ind_bodies) /\ idecl.(ind_kelim) <> None) ->
    f Σ' kn = f Σ kn.

Lemma skeleton_accepted_lookups Σ Σ' mfix :
  skeleton_accepted Σ mfix -> answers_alike Σ Σ' skeleton_lookup_ind ->
  skeleton_accepted Σ' mfix.
Proof.
  intros h hag. have h' := h.
  apply skeleton_accepted_block in h' as (kn & m & i & hl & hin & hk & hkn).
  move: h. rw /skeleton_accepted (fix_obligations_lk_lookups (skeleton_lookup_ind Σ)
    (skeleton_lookup_ind Σ') _ kn) //.
  - intros d hd. apply in_map_iff in hd as [d' [<- hd']]. exact (hkn _ hd').
  - apply (hag kn m hl). now exists i.
Qed.

Lemma fix_obligations_lookups Σ Σ' mfix :
  skeleton_accepted Σ mfix -> answers_alike Σ Σ' lookup_ind ->
  fix_obligations Σ' mfix = fix_obligations Σ mfix.
Proof.
  intros h hag.
  apply skeleton_accepted_block in h as (kn & m & i & hl & hin & hk & hkn).
  have e : lookup_ind Σ' kn = lookup_ind Σ kn by (apply (hag kn m hl); now exists i).
  destruct (existsb (fun d => match def_kn d with None => true | Some _ => false end) mfix) eqn:hidden.
  - (* a definition hiding its recursive argument fails the check everywhere *)
    apply existsb_exists in hidden as [d [hd hn]].
    destruct (def_kn d) eqn:ek; [discriminate|].
    rw /fix_obligations /fix_obligations_lk.
    rw (map_option_out_none _ _ _ hd (def_shape_lk_none (lookup_ind Σ') _ ek)).
    rw (map_option_out_none _ _ _ hd (def_shape_lk_none (lookup_ind Σ) _ ek)) //.
  - apply (fix_obligations_lk_lookups _ _ _ kn); [|exact e].
    intros d hd. destruct (def_kn d) as [kn'|] eqn:ek.
    + have h := hkn d hd. rw (def_kn_guard_skeleton _ _ ek) in h. exact h.
    + exfalso. have h : existsb (fun d => match def_kn d with None => true | Some _ => false end) mfix = true.
      { apply existsb_exists. exists d. rw ek //. }
      congruence.
Qed.

Lemma answers_alike_skeleton Σ Σ' :
  answers_alike Σ Σ' lookup_ind -> answers_alike Σ Σ' skeleton_lookup_ind.
Proof. intros h kn m hl hk. rw /skeleton_lookup_ind (h kn m hl hk) //. Qed.

Lemma answers_alike_agree Σ Σ' : lookup_agree Σ Σ' -> answers_alike Σ Σ' lookup_ind.
Proof. intros [_ hlook _ _] kn m hl _. rw /lookup_ind (hlook _ _ hl) hl //. Qed.

(** A block of the arities environment has no eliminator. *)
Lemma arities_env_eliminator Σ kn md c m :
  lookup_env (arities_env Σ kn md).1 c = Some (InductiveDecl m) ->
  (exists idecl, In idecl m.(ind_bodies) /\ idecl.(ind_kelim) <> None) -> c <> kn.
Proof.
  intros hl [idecl [hin hk]] ->. move: hl. rw /arities_env /lookup_env /= eqb_refl. intros [= <-].
  move: hin. rw /arities_decl /=. intros hin. apply in_map_iff in hin as [i [<- _]].
  now apply hk.
Qed.

Lemma answers_alike_arities Σ kn md :
  answers_alike (arities_env Σ kn md).1 Σ.1 lookup_ind.
Proof.
  intros c m hl hk. have hc := arities_env_eliminator _ _ _ _ _ hl hk.
  rw /lookup_ind (lookup_env_arities_env _ _ _ _ hc) //.
Qed.

Lemma answers_alike_arities_swap Σ kn md md' :
  answers_alike (arities_env Σ kn md).1 (arities_env Σ kn md').1 lookup_ind.
Proof.
  intros c m hl hk. have hc := arities_env_eliminator _ _ _ _ _ hl hk.
  rw /lookup_ind !lookup_env_arities_env //.
Qed.

(** No derivation types [annotation_mismatch], whatever the guard. *)
Lemma typing_annotation_mismatch {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ A} :
  Σ ⨾ Γ ⊢ ob_lambda annotation_mismatch : A -> False.
Proof. intro h. cbn in h. depind h; eauto. Qed.

(** ** The structural guard *)

Section StructuralLaws.
Context {cf : checker_flags}.
#[local] Existing Instance structural_guard_checker.

Lemma structural_guard_extends b (Σ Σ' : global_env_ext) Γ mfix :
  lookup_agree Σ.1 Σ'.1 -> guard b Σ Γ mfix -> guard b Σ' Γ mfix.
Proof.
  intros hag h. apply structural_guard_spec in h; apply structural_guard_spec.
  destruct b; cbn [GuardDef.structural_guard fst] in *; try discriminate.
  eapply skeleton_accepted_lookups; [eassumption|].
  apply answers_alike_skeleton, answers_alike_agree. assumption.
Qed.

Lemma structural_guard_complete b (Σ : global_env_ext) kn md Γ mfix :
  declared_minductive Σ kn md -> guard b (arities_env Σ kn md) Γ mfix -> guard b Σ Γ mfix.
Proof.
  intros _ h. apply structural_guard_spec in h; apply structural_guard_spec.
  destruct b; cbn [GuardDef.structural_guard fst] in *; try discriminate.
  eapply skeleton_accepted_lookups; [eassumption|].
  apply answers_alike_skeleton, answers_alike_arities.
Qed.

(** *** The annotation laws

    The guard reads the skeleton of the block and of the blocks it looks
    up, which [skeleton_def] and [guard_declaration_skeleton] keep. *)
Lemma structural_term_reannotation b Σ Γ mfix out :
  map skeleton_def mfix = map skeleton_def out ->
  guard b Σ Γ mfix -> guard b Σ Γ out.
Proof.
  intros e h. apply structural_guard_spec in h; apply structural_guard_spec.
  destruct b; cbn [GuardDef.structural_guard] in *; [|exact h].
  rw /skeleton_accepted map_guard_skeleton -e -map_guard_skeleton. exact h.
Qed.

Lemma structural_environment_reannotation b (Σ Σ' : global_env_ext) Γ mfix :
  guard_annotation_lookup_agreement Σ.1 Σ'.1 ->
  guard b Σ Γ mfix -> guard b Σ' Γ mfix.
Proof.
  intros hag h. apply structural_guard_spec in h; apply structural_guard_spec.
  destruct b; cbn [GuardDef.structural_guard] in *; [|exact h].
  eapply skeleton_accepted_lookups; [exact h|]. intros kn m hl _.
  destruct (hag _ _ hl) as [decl' [hl' he]]. destruct decl' as [c|m']; [discriminate|].
  have he' : guard_block_skeleton m = guard_block_skeleton m'.
  { cbn [guard_declaration_skeleton] in he. congruence. }
  rw /skeleton_lookup_ind /lookup_ind hl hl' /= he' //.
Qed.

(** *** The obligations

    Typed obligations are those of a block whose annotations pass the
    check. *)

Lemma typed_obligations_real (Σ : global_env_ext) Γ mfix {P : fix_obligation -> Type} :
  (forall ob, P ob -> Σ ⨾ Γ ⊢ ob_lambda ob : ob_pi ob) ->
  All P (guard_obligations Σ mfix) ->
  ∑ obs, fix_obligations Σ.1 mfix = Some obs.
Proof.
  intros hP h. rw structural_obligations_spec in h.
  destruct (fix_obligations Σ.1 mfix) as [obs|] eqn:e; [now exists obs|exfalso].
  rw /fix_obligation_list e in h.
  inversion h as [|? ? p]. exact (typing_annotation_mismatch (hP _ p)).
Qed.

(** A guarded block has the same obligations in an environment that answers
    the lookups the same way, so the typing premise [type_Fix] asks for them
    is about the same terms there. *)
Lemma structural_obligations_lookups (Σ Σ' : global_env_ext) Γ mfix :
  answers_alike Σ.1 Σ'.1 lookup_ind -> guard Fix Σ Γ mfix ->
  guard_obligations Σ' mfix = guard_obligations Σ mfix.
Proof.
  intros hag h. apply structural_guard_spec in h. cbn [GuardDef.structural_guard] in h.
  rw !structural_obligations_spec /fix_obligation_list (fix_obligations_lookups _ _ _ h hag) //.
Qed.

(** The structural guard rejects every block of cofixpoints. *)
Lemma structural_cofix_guard_false Σ Γ mfix : cofix_guard Σ Γ mfix -> False.
Proof. intros h. apply structural_guard_spec in h. discriminate h. Qed.

End StructuralLaws.
