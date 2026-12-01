(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
     PCUICSigmaCalculus PCUICUnivSubst PCUICClosed PCUICCases PCUICAnnotationSkeleton
     PCUICGuardCorrectSpec PCUICInstConv PCUICWeakeningConv
     PCUICTyping PCUICAnnotatedSpine.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICFixShapeSubst
     PCUICFixShapeSkeleton PCUICFixShapeNameless PCUICFixShapeInst PCUICGuardCorrectProofs
     PCUICStructuralGuard.
Import FixShape.

(** * The skeleton check accepts what the annotated check accepts

    [skeleton_accepted] runs the check [fix_obligations_lk] on the nameless
    annotation skeleton of a block, the inductive blocks being looked up
    through their nameless skeletons.  A block that passes the check on its
    annotations passes it on its skeleton ([fix_obligations_lk_skel]): the
    checks the skeleton cannot pass are those that compare an annotation,
    and the skeleton has the same placeholder in every annotation.  Erasing
    the binder names then keeps the check passing
    ([PCUICFixShapeNameless.fix_obligations_lk_nl]), whence
    [fix_obligations_skeleton].

    The run on the skeleton computes the skeleton of every value the run on
    the annotations computes, with one exception: a recursive call becomes
    an induction hypothesis applied to annotated arguments, whose annotations
    [app_spine] reads off the telescope of the hypothesis.  The values of the
    run on the skeleton are then [phi] of those of the other run, [phi]
    being the skeleton except at the applications of an induction
    hypothesis, which it annotates as [app_spine] does. *)

Set Default Goal Selector "!".

Local Abbreviation sk := annotation_skeleton.
Local Abbreviation rsc := recursive_skeleton_context.

(** ** The skeleton and the operations of the check *)

Lemma skel_lift n k t : sk (lift n k t) = lift n k (sk t).
Proof. rw !lift_rename annotation_skeleton_rename //. Qed.

Lemma skel_subst s k t : sk (subst s k t) = subst (map sk s) k (sk t).
Proof.
  rw !subst_inst_aux. apply annotation_skeleton_inst_gen. apply annotation_skeleton_up.
  intros i. rw /subst_fn nth_error_map length_map. destruct nth_error; reflexivity.
Qed.

Lemma rsc_fold f g Γ : (forall k t, sk (f k t) = g k (sk t)) ->
  rsc (fold_context_k f Γ) = fold_context_k g (rsc Γ).
Proof.
  intros h. rw /recursive_skeleton_context /map_context_su /fold_context_k map_rev.
  f_equal. rw -map_rev map_mapi mapi_map. apply mapi_ext => k d.
  rw /map_decl_su /map_decl /=. f_equal; [|apply h].
  destruct (decl_body d); cbn; f_equal. apply h.
Qed.

Lemma rsc_lift_context n k Γ : rsc (lift_context n k Γ) = lift_context n k (rsc Γ).
Proof. apply rsc_fold => i t. apply skel_lift. Qed.

Lemma rsc_subst_context s k Γ : rsc (subst_context s k Γ) = subst_context (map sk s) k (rsc Γ).
Proof. apply rsc_fold => i t. apply skel_subst. Qed.

Lemma rsc_subst_instance u Γ : rsc Γ@[u] = (rsc Γ)@[u].
Proof.
  rw /recursive_skeleton_context /subst_instance /subst_instance_context /map_context_su !map_map.
  apply map_ext => d. rw /map_decl_su /=. f_equal.
  - destruct (decl_body d); cbn; f_equal. apply annotation_skeleton_subst_instance.
  - apply annotation_skeleton_subst_instance.
  - symmetry. apply subst_instance_sort_type0.
Qed.

Lemma rsc_app Γ Δ : rsc (Γ ++ Δ) = rsc Γ ++ rsc Δ.
Proof. apply map_app. Qed.

Lemma rsc_skipn n Γ : rsc (skipn n Γ) = skipn n (rsc Γ).
Proof. rw /recursive_skeleton_context /map_context_su map_skipn //. Qed.

Lemma rsc_firstn n Γ : rsc (firstn n Γ) = firstn n (rsc Γ).
Proof. rw /recursive_skeleton_context /map_context_su firstn_map //. Qed.

Lemma extended_subst_skel Γ n : map sk (extended_subst Γ n) = extended_subst (rsc Γ) n.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH] in n |- *; cbn; [reflexivity| |].
  - rw skel_subst skel_lift IH.
    rw (_ : #|extended_subst (rsc Γ) n| = #|extended_subst Γ n|).
    { rw -IH length_map //. }
    rw context_assumptions_recursive_skeleton //.
  - f_equal. apply IH.
Qed.

Lemma rsc_expand_lets_k_ctx Γ k Δ :
  rsc (expand_lets_k_ctx Γ k Δ) = expand_lets_k_ctx (rsc Γ) k (rsc Δ).
Proof.
  rw /expand_lets_k_ctx rsc_subst_context rsc_lift_context extended_subst_skel
    context_assumptions_recursive_skeleton length_recursive_skeleton_context //.
Qed.

Lemma rsc_inst_case_context pars u Γ :
  rsc (inst_case_context pars u Γ) = inst_case_context (map sk pars) u (rsc Γ).
Proof. rw /inst_case_context rsc_subst_context rsc_subst_instance map_rev //. Qed.

Lemma map_decl_type_rsc Γ : map decl_type (rsc Γ) = map sk (map decl_type Γ).
Proof. rw /recursive_skeleton_context /map_context_su !map_map //. Qed.

(** The skeleton has no lifts: it reads a type as [strip_up] does. *)
Lemma skel_strip_up t : sk (strip_up t) = sk t.
Proof. induction t; cbn; auto. Qed.

Lemma strip_up_skel t : strip_up (sk t) = sk t.
Proof. induction t; cbn; auto. Qed.

Lemma strip_up_s_skel t s : strip_up_s (sk t) s = (sk t, s).
Proof. induction t in s |- *; cbn; auto. Qed.

(** It has no arity lift either: it reads a term compared with a variable
    as [strip_lifts] does (TO_REVIEW note 92). *)
Lemma skel_strip_lifts t : sk (strip_lifts t) = sk t.
Proof. induction t; cbn; auto. Qed.

Lemma strip_lifts_skel t : strip_lifts (sk t) = sk t.
Proof. induction t; cbn; auto. Qed.

Lemma skel_tRel t n : sk t = tRel n -> strip_lifts t = tRel n.
Proof. induction t; cbn; intros h; auto; congruence. Qed.

Lemma map_skel_tRels l ns : map sk l = map tRel ns -> map strip_lifts l = map tRel ns.
Proof.
  induction l in ns |- *; destruct ns; cbn; try discriminate; [reflexivity|].
  intros [= h1 h2]. rw (skel_tRel _ _ h1) (IHl _ h2) //.
Qed.

(** ** The shape of the skeleton of a definition *)

Lemma rsc_snoc Γ na s A :
  rsc (Γ ++ [vass na s A]) = rsc Γ ++ [vass na Sort.type0 (sk A)].
Proof. rw rsc_app //. Qed.

Lemma strip_prods_skel n t Δ T :
  strip_prods n t = Some (Δ, T) -> strip_prods n (sk t) = Some (rsc Δ, sk T).
Proof.
  induction n in t, Δ, T |- *; cbn; [now intros [= <- <-]|].
  rw strip_up_skel -(skel_strip_up t).
  destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  cbn [annotation_skeleton strip_prods].
  destruct (strip_prods n B) as [[Δ' T']|] eqn:e; cbn [obind]; [|discriminate].
  intros [= <- <-]. rw (IHn _ _ _ e) /= rsc_snoc //.
Qed.

Lemma strip_lambdas_skel n t b :
  strip_lambdas n t = Some b -> strip_lambdas n (sk t) = Some (sk b).
Proof.
  induction n in t, b |- *; cbn; [now intros [= <-]|].
  destruct t; try discriminate. cbn [annotation_skeleton strip_lambdas]. apply IHn.
Qed.

(** The core under the abstractions is not a lift, which the skeleton
    would remove. *)
Lemma peel_lambdas_skel t n c :
  (forall s s' A, c <> tUp s s' A) ->
  (forall T s' f, c <> tUpA T s' f) ->
  peel_lambdas t = (n, c) -> peel_lambdas (sk t) = (n, sk c).
Proof.
  intros hc hc'. induction t in n, c, hc, hc' |- *; cbn [peel_lambdas annotation_skeleton];
    try (intros [= <- <-]; reflexivity).
  all: try (intros [= _ <-]; exfalso; first [eapply hc; reflexivity|eapply hc'; reflexivity]).
  intros h. destruct (peel_lambdas t3) as [n' c'] eqn:e in h. injection h as <- <-.
  cbn [peel_lambdas annotation_skeleton]. rw (IHt3 _ _ hc hc' e) //.
Qed.

Definition skel_sort (n : nat) (s : sort) : sort :=
  match n with 0 => s | S _ => Sort.type0 end.

Lemma strip_prods_s_skel n t z Δ T z' z0 :
  strip_prods_s n t z = Some (Δ, T, z') ->
  strip_prods_s n (sk t) z0 = Some (rsc Δ, sk T, skel_sort n z0).
Proof.
  induction n in t, z, Δ, T, z', z0 |- *; cbn; [now intros [= <- <- <-]|].
  rw strip_up_skel -(skel_strip_up t).
  destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  cbn [annotation_skeleton strip_prods_s].
  destruct (strip_prods_s n B sB) as [[[Δ' T'] z'']|] eqn:e; cbn [obind]; [|discriminate].
  intros [= <- <- <-]. rw (IHn _ _ _ _ _ Sort.type0 e) /= rsc_snoc.
  destruct n; reflexivity.
Qed.

Lemma decompose_prods_skel t s Δ T s' z0 :
  decompose_prods t s = (Δ, T, s') ->
  exists s'', decompose_prods (sk t) z0 = (rsc Δ, sk T, s'').
Proof.
  induction t in s, Δ, T, s', z0 |- *; cbn [decompose_prods annotation_skeleton];
    try (intros [= <- <- <-]; eexists; reflexivity).
  all: try (intros h; now eauto).
  destruct (decompose_prods t2 sB) as [[Δ' T'] s1] eqn:e. intros [= <- <- <-].
  destruct (IHt2 _ _ _ _ Sort.type0 e) as [s'' ->]. exists s''. rw rsc_snoc //.
Qed.

Lemma decompose_prods_not_up t s Δ T s' :
  decompose_prods t s = (Δ, T, s') -> forall a b A, T <> tUp a b A.
Proof.
  induction t in s, Δ, T, s' |- *; cbn [decompose_prods]; try (intros [= <- <- <-]; discriminate).
  all: try (intros h; now eauto).
  destruct (decompose_prods t2 sB) as [[Δ' T'] s1] eqn:e. intros [= <- <- <-]. eauto.
Qed.

Lemma decompose_prods_not_upA t s Δ T s' :
  decompose_prods t s = (Δ, T, s') -> forall T0 b f, T <> tUpA T0 b f.
Proof.
  induction t in s, Δ, T, s' |- *; cbn [decompose_prods]; try (intros [= <- <- <-]; discriminate).
  all: try (intros h; now eauto).
  destruct (decompose_prods t2 sB) as [[Δ' T'] s1] eqn:e. intros [= <- <- <-]. eauto.
Qed.

Lemma relprods_skel m t : relprods m t \/ proprods m t -> relprods m (sk t).
Proof.
  induction m in t |- *; [reflexivity|]. cbn [relprods proprods].
  rw strip_up_skel -(skel_strip_up t).
  destruct (strip_up t); cbn; try (intros [|]; discriminate).
  intros h. apply IHm. destruct h as [h|h]; move/andP: h => [_ h]; auto.
Qed.

Lemma is_propositional_type0 : Sort.is_propositional Sort.type0 = false.
Proof. reflexivity. Qed.

Lemma sorted_prods_skel b m t : sorted_prods b m t -> sorted_prods (Sort.is_propositional Sort.type0) m (sk t).
Proof. rw is_propositional_type0 /sorted_prods. destruct b; intros h; apply relprods_skel; auto. Qed.

Lemma lower_list_skel n l : map sk (lower_list n l) = lower_list n (map sk l).
Proof.
  rw /lower_list !map_map. apply map_ext => t. rw skel_subst. f_equal.
  induction n; cbn; congruence.
Qed.

(** The uniform parameters of the skeleton of a block. *)
Lemma reln_rsc acc n Γ : reln acc n (rsc Γ) = reln acc n Γ.
Proof. induction Γ as [|[na [b|] ty s] Γ IH] in acc, n |- *; cbn; auto. Qed.

Lemma reln_tRels acc n Γ ns : acc = map tRel ns -> exists ns', reln acc n Γ = map tRel ns'.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH] in acc, n, ns |- *; cbn; [now exists ns|..]; intros ->.
  - now apply (IH _ _ ns).
  - now apply (IH _ _ (n :: ns)).
Qed.

Lemma eqb_map_skel_tRels l ns : (map strip_lifts (map sk l) == map tRel ns) = (map strip_lifts l == map tRel ns).
Proof.
  rw (_ : map strip_lifts (map sk l) = map sk l). { rw map_map. apply map_ext, strip_lifts_skel. }
  destruct (eqb_spec (map sk l) (map tRel ns)) as [e|e];
    destruct (eqb_spec (map strip_lifts l) (map tRel ns)) as [e'|e']; auto.
  - exfalso. apply e', map_skel_tRels, e.
  - exfalso. apply e.
    rw (_ : map sk l = map sk (map strip_lifts l)).
    { rw map_map. apply map_ext => x. rw skel_strip_lifts //. }
    rw e' map_map //.
Qed.

Lemma recarg_prefix_ok_skel P kn mdecl cdecl q :
  recarg_prefix_ok P kn (guard_block_skeleton mdecl) (guard_constructor_skeleton cdecl) q =
  recarg_prefix_ok P kn mdecl cdecl q.
Proof.
  rw /recarg_prefix_ok /guard_block_skeleton /guard_constructor_skeleton /=.
  rw /recursive_skeleton_context /map_context_su nth_error_map length_map.
  destruct (nth_error (cstr_args cdecl) q) as [dd|]; cbn; [|reflexivity].
  destruct (decl_body dd); cbn; [reflexivity|].
  destruct (decompose_prods (decl_type dd) sProp) as [[Δd T] s] eqn:e.
  destruct (decompose_prods_skel _ _ _ _ _ sProp e) as [s'' ->].
  rw length_map. destruct T; try reflexivity.
  all: try (exfalso; eapply decompose_prods_not_up; [exact e|reflexivity]).
  all: try (exfalso; eapply decompose_prods_not_upA; [exact e|reflexivity]).
  cbn [annotation_skeleton].
  destruct (kn == _); [|reflexivity].
  rw -/(map_context_su (fun _ => Sort.type0) sk (ind_params mdecl)) -/(rsc (ind_params mdecl)).
  rw /to_extended_list_k reln_rsc firstn_map.
  destruct (reln_tRels [] (#|Δd| + (#|cstr_args cdecl| - S q)) (ind_params mdecl) [] eq_refl) as [ns hns].
  rw hns firstn_map eqb_map_skel_tRels //.
Qed.

Lemma recargs_prefix_ok_skel P kn mdecl :
  recargs_prefix_ok P kn (guard_block_skeleton mdecl) = recargs_prefix_ok P kn mdecl.
Proof.
  rw /recargs_prefix_ok /guard_block_skeleton /= forallb_map. apply forallb_ext => idecl.
  rw /guard_inductive_skeleton /= forallb_map. apply forallb_ext => cdecl.
  rw /guard_constructor_skeleton /= length_recursive_skeleton_context.
  apply forallb_ext => q. apply recarg_prefix_ok_skel.
Qed.

Lemma uniform_prefix_skel kn mdecl :
  uniform_prefix kn (guard_block_skeleton mdecl) = uniform_prefix kn mdecl.
Proof.
  rw /uniform_prefix. change (ind_npars (guard_block_skeleton mdecl)) with (ind_npars mdecl).
  generalize (ind_npars mdecl) as P.
  induction P as [|P IH]; cbn [uniform_prefix_from]; [reflexivity|].
  rw recargs_prefix_ok_skel IH //.
Qed.

Lemma nu_tele_skel mdecl idecl P :
  nu_tele (guard_block_skeleton mdecl) (guard_inductive_skeleton idecl) P = rsc (nu_tele mdecl idecl P).
Proof. rw /nu_tele /nonuniform_params /app_context rsc_app rsc_firstn //. Qed.

Lemma uniform_params_skel mdecl P :
  uniform_params (guard_block_skeleton mdecl) P = rsc (uniform_params mdecl P).
Proof. rw /uniform_params rsc_skipn //. Qed.

Lemma indices_ok_skel mdecl ind u fp P D :
  indices_ok mdecl ind u fp P D ->
  indices_ok (guard_block_skeleton mdecl) ind u (map sk fp) P (rsc D).
Proof.
  rw /indices_ok. change (ind_bodies (guard_block_skeleton mdecl)) with
    (map guard_inductive_skeleton (ind_bodies mdecl)).
  rw nth_error_map. destruct nth_error as [idecl|]; [|discriminate]. cbn [option_map].
  move/andP => [/andP [hb hc] he0]. have he := eqb_eq _ _ he0.
  rw nu_tele_skel uniform_params_skel /expand_lets_ctx -rsc_expand_lets_k_ctx length_map.
  rw (closedn_ctx_recursive_skeleton _ _ hc) andb_true_r.
  rw /recursive_skeleton_context /map_context_su forallb_map.
  rw -/(map_context_su (fun _ => Sort.type0) sk) -/rsc -rsc_inst_case_context !map_decl_type_rsc he eqb_refl.
  rw andb_true_r. move: hb. apply forallb_impl => d _. destruct d as [na [b|] ty s]; auto.
Qed.

Definition skel_predicate (p : predicate term) : predicate term :=
  {| puinst := p.(puinst); psort := Sort.type0;
     pparams := map sk p.(pparams); pindices := map sk p.(pindices);
     pcontext := erased_context p.(pcontext); preturn := sk p.(preturn) |}.

Definition skel_branch (b : branch term) : branch term :=
  {| bcontext := erased_context b.(bcontext); bbody := sk b.(bbody) |}.

Lemma skel_tCase ci p c brs :
  sk (tCase ci p c brs) = tCase ci (skel_predicate p) (sk c) (map skel_branch brs).
Proof. reflexivity. Qed.

Definition skel_shape (sh : fix_def_shape) : fix_def_shape :=
  {| fs_ind := sh.(fs_ind); fs_nfixed := sh.(fs_nfixed); fs_nidx := sh.(fs_nidx);
     fs_nup := sh.(fs_nup); fs_nidxT := sh.(fs_nidxT);
     fs_fixed := rsc sh.(fs_fixed); fs_tele := rsc sh.(fs_tele); fs_rest := rsc sh.(fs_rest);
     fs_B := sk sh.(fs_B); fs_sB := Sort.type0;
     fs_pars := map sk sh.(fs_pars); fs_fpars := map sk sh.(fs_fpars); fs_u := sh.(fs_u);
     fs_core := sk sh.(fs_core); fs_score := Sort.type0;
     fs_ci := sh.(fs_ci); fs_p := skel_predicate sh.(fs_p);
     fs_brs := map skel_branch sh.(fs_brs) |}.

Definition skel_lookup (lk : kername -> option mutual_inductive_body) (kn : kername) :=
  option_map guard_block_skeleton (lk kn).

Lemma def_shape_skel lk d sh :
  def_shape_lk lk d = Some sh ->
  def_shape_lk (skel_lookup lk) (skeleton_def d) = Some (skel_shape sh).
Proof.
  rw /def_shape_lk /skeleton_def /map_def_su. cbn [dtype dbody rarg].
  destruct (strip_prods (rarg d) (dtype d)) as [[Δ T]|] eqn:e; cbn [obind]; [|discriminate].
  rw (strip_prods_skel _ _ _ _ e). cbn [obind].
  rw strip_up_skel -(skel_strip_up T).
  destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  cbn [annotation_skeleton]. rw strip_up_s_skel -(skel_strip_up X) -(strip_up_s_fst X sA0).
  destruct (strip_up_s X sA0) as [X' sA] eqn:ex. cbn [fst].
  destruct X' as [| | | | | | | | | | ind ui args| | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  cbn [annotation_skeleton]. rw /skel_lookup. destruct (lk (inductive_mind ind)) as [mdecl|]; cbn [obind option_map]; [|discriminate].
  change (ind_npars (guard_block_skeleton mdecl)) with (ind_npars mdecl).
  rw uniform_prefix_skel length_map.
  set (P := uniform_prefix (inductive_mind ind) mdecl).
  destruct ((ind_npars mdecl <=? #|args|) && _ && _) eqn:ec; [|discriminate].
  move/andP: (ec) => [/andP [-> ->] hidx]. have {}hidx := eqb_eq _ _ hidx.
  rw -map_skipn -map_rev eqb_map_skel_tRels map_rev hidx eqb_refl. cbn [andb].
  destruct (strip_lambdas (S (rarg d)) (dbody d)) as [body|] eqn:eb; cbn [obind]; [|discriminate].
  rw (strip_lambdas_skel _ _ _ eb). cbn [obind].
  destruct (peel_lambdas body) as [nrest core] eqn:ep.
  destruct (strip_prods_s nrest B sB) as [[[Δr B'] sB']|] eqn:er; cbn [obind]; [|discriminate].
  destruct core as [| | | | | | | | | | | | ci p c brs | | | | | | nlit_ind nlit_value | ]; try discriminate.
  destruct c as [i| | | | | | | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  rw (peel_lambdas_skel _ _ (tCase ci p (tRel i) brs) ltac:(intros ??? h; discriminate h)
    ltac:(intros ??? h; discriminate h) ep).
  rw (strip_prods_s_skel _ _ _ _ _ _ Sort.type0 er). cbn [obind].
  rw skel_tCase. cbn [annotation_skeleton].
  destruct ((i =? nrest) && (ci_ind ci == ind)) eqn:eci; [|discriminate].
  destruct (_ && sorted_prods _ _ (dtype d) && indices_ok _ _ _ _ _ _) eqn:ech; [|discriminate].
  move/andP: (ech) => [/andP [hp0 hsp] hix]. have hpl := eqb_eq _ _ hp0.
  have hl : map (lift0 (#|args| - P)) (map sk (lower_list (#|args| - P) (firstn P args))) =
            map sk (firstn P args).
  { rw -{2}hpl !map_map. apply map_ext => x. rw skel_lift //. }
  rw firstn_map -lower_list_skel hl eqb_refl.
  rw (_ : skel_sort nrest Sort.type0 = Sort.type0); [now destruct nrest|].
  rw (sorted_prods_skel _ _ _ hsp) -rsc_firstn (indices_ok_skel _ _ _ _ _ _ hix).
  intros [= <-]. rw /skel_shape /=. f_equal. f_equal.
  - rw rsc_skipn //.
  - rw firstn_map !map_map. apply map_ext => x. symmetry. apply skel_lift.
Qed.

(** ** The values of the run on the skeleton *)

(** The annotation of an application in a skeleton. *)
Definition triv (x : term) : app_annot :=
  mk_app_annot {| binder_name := nAnon; binder_relevance := Relevant |} Sort.type0 Sort.type0
    (tSort Sort.type0) (tSort Sort.type0) x.

Lemma lift_mkApps n c t l :
  lift n c (mkApps t l) = mkApps (lift n c t) (map (map_annot_k (lift n) c) l).
Proof. induction l in t |- *; [reflexivity|]. cbn [mkApps map]. rw IHl //. Qed.

Lemma lift_app_spine n c Δ s T args :
  map (map_annot_k (lift n) c) (app_spine Δ s T args) =
  app_spine (lift_context n c Δ) s (lift n (#|Δ| + c) T) (map (lift n c) args).
Proof.
  rw (map_ext _ (map_annot_shift rename shiftn (lift_renaming n c))).
  { intros a. rw /map_annot_k /map_annot_shift !lift_rename. f_equal.
    apply rename_ext. intros i. rw shiftn_lift_renaming //. }
  rw rename_app_spine rename_context_lift_context lift_rename. f_equal.
  - apply rename_ext. intros i. rw shiftn_lift_renaming //.
  - apply map_ext => x. rw lift_rename //.
Qed.

Lemma lift_context_lift_context_le n c L Γ : c <= L ->
  lift_context n c (lift_context L 0 Γ) = lift_context (n + L) 0 Γ.
Proof.
  intros h. rw /lift_context fold_context_k_compose. apply fold_context_k_ext => i t.
  cbn. rw simpl_lift; lia_f_equal.
Qed.

Section Phi.
  (** The induction hypotheses of the run on the skeleton, at depth [k]
      the variables [k] to [k + #|ihs| - 1]. *)
  Context (ihs : list ih_entry).

  Definition in_ih (k j : nat) : bool := (k <=? j) && (j <? k + #|ihs|).

  (** The annotations of the arguments of the induction hypothesis [tRel j]
      at depth [k], as [find_ih] makes them. *)
  Definition ih_annots (k j : nat) (args : list term) : list app_annot :=
    match nth_error ihs (k + #|ihs| - 1 - j) with
    | Some e =>
      let L := k + #|ihs| - (k + #|ihs| - 1 - j) in
      app_spine (lift_context L 0 e.(ih_tele)) e.(ih_sort) (lift L #|e.(ih_tele)| e.(ih_body))
        (firstn #|e.(ih_tele)| args) ++ map triv (skipn #|e.(ih_tele)| args)
    | None => map triv args
    end.

  Definition phi_rel (k j : nat) (args : list term) : term :=
    mkApps (tRel j) (if in_ih k j then ih_annots k j args else map triv args).

  (** [phi k args t]: the value at depth [k] of [t] applied to [args]
      (already values). *)
  Fixpoint phi (k : nat) (args : list term) (t : term) {struct t} : term :=
    let w x := mkApps x (map triv args) in
    match t with
    | tRel j => phi_rel k j args
    | tApp _ _ _ _ _ f a => phi k (phi k [] a :: args) f
    | tVar n => w (tVar n)
    | tEvar n l => w (tEvar n (map (phi k []) l))
    | tSort s => w (tSort s)
    | tUp _ _ A => w (phi k [] A)
    | tProd na _ _ A B => w (tProd na Sort.type0 Sort.type0 (phi k [] A) (phi (S k) [] B))
    | tLambda na _ _ A _ b =>
      w (tLambda na Sort.type0 Sort.type0 (phi k [] A) (tSort Sort.type0) (phi (S k) [] b))
    | tLetIn na _ b A t _ =>
      w (tLetIn na Sort.type0 (phi k [] b) (phi k [] A) (phi (S k) [] t) (tSort Sort.type0))
    | tConst c u => w (tConst c u)
    | tNat ind value => w (tNat ind value)
    | tStr n p e => w (tStr n p (phi k [] e))
    | tInd ind u l => w (tInd ind u (map (phi k []) l))
    | tConstruct ind c u l => w (tConstruct ind c u (map (phi k []) l))
    | tCase ci p c brs =>
      w (tCase ci
           {| puinst := p.(puinst); psort := Sort.type0;
              pparams := map (phi k []) p.(pparams);
              pindices := map (phi k []) p.(pindices);
              pcontext := erased_context p.(pcontext);
              preturn := phi (#|p.(pcontext)| + k) [] p.(preturn) |}
           (phi k [] c)
           (map (fun b => {| bcontext := erased_context b.(bcontext);
                             bbody := phi (#|b.(bcontext)| + k) [] b.(bbody) |}) brs))
    | tProj p _ _ _ c => w (tProj p Instance.empty [] Sort.type0 (phi k [] c))
    | tFix ds i => w (tFix (map (map_def_su (fun _ => Sort.type0) (phi k []) (phi (#|ds| + k) [])) ds) i)
    | tCoFix ds i => w (tCoFix (map (map_def_su (fun _ => Sort.type0) (phi k []) (phi (#|ds| + k) [])) ds) i)
    | tUpA _ _ f => w (phi k [] f)
    | tPrim p => w (tPrim (map_prim (phi k []) p))
    end.

  Lemma phi_mkApps k args h l :
    phi k args (mkApps h l) = phi k (map (fun a => phi k [] a.(aa_arg)) l ++ args) h.
  Proof. induction l in h, args |- *; [reflexivity|]. cbn [mkApps]. rw IHl //. Qed.

  (** Without induction hypotheses, the value is the skeleton. *)
  Lemma phi_nil k args t : #|ihs| = 0 -> phi k args t = mkApps (sk t) (map triv args).
  Proof.
    intros h0.
    induction t in k, args |- * using term_forall_list_ind; cbn [phi annotation_skeleton].
    1: { rw /phi_rel /in_ih h0. destruct (Nat.leb_spec k n), (Nat.ltb_spec n (k + 0)); cbn; auto. lia. }
    all: try reflexivity.
    all: try solve [match goal with
         | H : forall k args, phi k args ?f = _, H' : forall k args, phi k args ?a = _
           |- phi ?k (phi ?k [] ?a :: ?args) ?f = _ => rw (H' k []) (H k) //
         end].
    all: f_equal; f_equal; unfold map_def_su in *; solve_all;
      repeat match goal with H : forall k args, phi k args ?x = _ |- context [phi ?k [] ?x] =>
        rw (H k []) end; try reflexivity.
    all: f_equal; solve_all; rw (b _ []) //.
  Qed.

  Definition is_app (t : term) : bool :=
    match t with tApp _ _ _ _ _ _ _ => true | _ => false end.

  Lemma decompose_app_rec_head t l : is_app (decompose_app_rec t l).1 = false.
  Proof. induction t in l |- *; cbn; auto. Qed.

  Lemma decompose_app_mkApps_head h l : is_app h = false -> decompose_app (mkApps h l) = (h, l).
  Proof.
    intros hh. rw /decompose_app decompose_app_rec_mkApps app_nil_r. destruct h; try discriminate; reflexivity.
  Qed.

  Lemma phi_head k args h : is_app h = false -> (forall j, h <> tRel j) ->
    phi k args h = mkApps (phi k [] h) (map triv args).
  Proof. destruct h; cbn; try reflexivity; try discriminate. intros _ hj. now destruct (hj n). Qed.

  Lemma phi_head_app k A B h : is_app h = false -> (forall j, h <> tRel j) ->
    phi k (A ++ B) h = mkApps (phi k A h) (map triv B).
  Proof.
    intros h1 h2. have e1 := phi_head k (A ++ B) h h1 h2. have e2 := phi_head k A h h1 h2.
    rw e1 e2 map_app mkApps_app //.
  Qed.

  (** An induction hypothesis heads an application with at least the
      arguments of its telescope. *)
  Definition HC (k : nat) (x : term) : Prop :=
    forall j l, decompose_app x = (tRel j, l) -> in_ih k j ->
    forall e, nth_error ihs (k + #|ihs| - 1 - j) = Some e -> #|ih_tele e| <= #|l|.

  (** ... and so do its arguments. *)
  Definition Inv (k : nat) (x : term) : Prop :=
    HC k x /\ Forall (fun a => HC k a.(aa_arg)) (decompose_app x).2.

  Lemma phi_HC k x args : HC k x -> phi k args x = mkApps (phi k [] x) (map triv args).
  Proof.
    intros hc. rw (mkApps_decompose_app x).
    destruct (decompose_app x) as [h l] eqn:e. cbn [fst snd].
    have hh : is_app h = false.
    { have := decompose_app_rec_head x []. rw /decompose_app in e. rw e //. }
    rw !phi_mkApps app_nil_r.
    destruct h as [n| | | | | | | | | | | | | | | | | | nlit_ind nlit_value | ]; cycle 1.
    all: try (apply phi_head_app; auto; intros j; discriminate).
    cbn [phi]. rw /phi_rel -mkApps_app.
    destruct (in_ih k n) eqn:hin; [|rw map_app //]. f_equal.
    rw /ih_annots. destruct (nth_error ihs _) as [ie|] eqn:hn; [|rw map_app //].
    have hle := hc _ _ e hin _ hn.
    have h0 : #|ih_tele ie| - #|map (fun a => phi k [] (aa_arg a)) l| = 0 by rw length_map; lia.
    rw firstn_app h0 firstn_O app_nil_r skipn_app_le; [rw length_map; lia|].
    rw map_app -app_assoc //.
  Qed.

  Ltac p2_ih := match goal with
    | H : forall c k args, c <= k -> phi (k + ?n) (map (lift ?n c) args) (lift ?n c ?x) = _
      |- phi ?K' [] (lift ?n ?c ?x) = lift ?n ?c (phi ?K [] ?x) =>
        let e := fresh in
        have e := H c K [] ltac:(lia); cbn [map] in e; replace K' with (K + n) by lia; exact e
    end.

  Lemma in_ih_lift n k j : in_ih (k + n) (n + j) = in_ih k j.
  Proof.
    rw /in_ih. destruct (Nat.leb_spec k j), (Nat.leb_spec (k + n) (n + j)); try lia;
      destruct (Nat.ltb_spec j (k + #|ihs|)), (Nat.ltb_spec (n + j) (k + n + #|ihs|)); cbn; lia.
  Qed.

  Lemma in_ih_range k j : in_ih k j -> k <= j < k + #|ihs|.
  Proof. rw /in_ih. move/andP => [/Nat.leb_le h1 /Nat.ltb_lt h2]. lia. Qed.

  Lemma phi_lift_rel n c k j args : c <= k ->
    phi (k + n) (map (lift n c) args) (lift n c (tRel j)) = lift n c (phi_rel k j args).
  Proof.
    intros hc. rw /phi_rel lift_mkApps. cbn [lift].
    destruct (Nat.leb_spec c j) as [h|h]; cbn [phi lift]; rw /phi_rel; f_equal.
    - rw in_ih_lift. destruct (in_ih k j) eqn:hin; [|rw !map_map //].
      have hr := in_ih_range _ _ hin.
      rw /ih_annots (_ : k + n + #|ihs| - 1 - (n + j) = k + #|ihs| - 1 - j); [lia|].
      destruct (nth_error ihs _) as [e|] eqn:hn; [|rw !map_map //].
      rw map_app lift_app_spine lift_context_lift_context_le; [lia|].
      rw lift_context_length simpl_lift; [lia|lia|].
      rw firstn_map skipn_map !map_map.
      rw (_ : n + (k + #|ihs| - (k + #|ihs| - 1 - j)) = k + n + #|ihs| - (k + #|ihs| - 1 - j)); [lia|].
      reflexivity.
    - rw (_ : in_ih (k + n) j = false).
      { rw /in_ih. destruct (Nat.leb_spec (k + n) j); [lia|reflexivity]. }
      rw (_ : in_ih k j = false).
      { rw /in_ih. destruct (Nat.leb_spec k j); [lia|reflexivity]. }
      rw !map_map //.
  Qed.

  Lemma phi_lift n t c k args : c <= k ->
    phi (k + n) (map (lift n c) args) (lift n c t) = lift n c (phi k args t).
  Proof.
    induction t in c, k, args |- * using term_forall_list_ind; intros hc.
    1: { cbn [phi]. now apply phi_lift_rel. }
    all: cbn [phi lift]; rw ?lift_mkApps ?map_map.
    all: try solve [match goal with
      | H : forall c k args, _ -> phi (k + ?n) _ (lift ?n c ?f) = _,
        H' : forall c k args, _ -> phi (k + ?n) _ (lift ?n c ?a) = _
        |- phi (?k + ?n) (phi _ [] (lift ?n ?c ?a) :: map _ ?args) (lift ?n ?c ?f) = _ =>
          rw (H' c k []) // -(H c k (phi k [] a :: args)) //
      end].
    all: cbn [lift]; f_equal; try (apply map_ext => x; reflexivity).
    all: f_equal; unfold map_def_su, map_def in *; rw ?map_map; solve_all; try p2_ih.
    all: rw /map_predicate_k /map_branch_k /= ?length_erased_context; f_equal; rw ?map_map; solve_all;
      try p2_ih.
    all: unfold id; p2_ih.
  Qed.

  Lemma HC_lift k m x : HC k x -> HC (k + m) (lift0 m x).
  Proof.
    intros hc j l' e hin ie hn.
    rw (mkApps_decompose_app x) in e. destruct (decompose_app x) as [h l] eqn:ex. cbn [fst snd] in e.
    have hh : is_app h = false.
    { have := decompose_app_rec_head x []. rw /decompose_app in ex. rw ex //. }
    rw lift_mkApps decompose_app_mkApps_head in e.
    { destruct h; try discriminate; reflexivity. }
    injection e as e1 <-. destruct h; try discriminate. cbn in e1. injection e1 as <-.
    rw in_ih_lift in hin. rw length_map. apply (hc n l ex hin).
    rw -hn. f_equal. have := in_ih_range _ _ hin. lia.
  Qed.

  Ltac p3_ih := match goal with
    | H : forall m args, phi (?k + m) _ (subst ?s m (lift ?N (m + #|?s|) ?x)) = _
      |- phi ?K' [] (subst ?s ?m' (lift ?N ?c' ?x)) = subst ?s' ?m' (sk (lift ?N ?c' ?x)) =>
        let e := fresh in
        have e := H m' []; cbn [map mkApps] in e;
        replace K' with (k + m') by lia; replace c' with (m' + #|s|) by lia; exact e
    end.

  (** Substituting values for the variables of a term without induction
      hypotheses. *)
  Lemma phi_subst_lift k N s x m args : All (HC k) s -> k + #|ihs| <= N ->
    phi (k + m) (map (subst (map (phi k []) s) m) args) (subst s m (lift N (m + #|s|) x)) =
    subst (map (phi k []) s) m (mkApps (sk (lift N (m + #|s|) x)) (map triv args)).
  Proof.
    intros hs hN.
    induction x in m, args |- * using term_forall_list_ind.
    1: { cbn [lift]. rw subst_mkApps map_map.
         destruct (Nat.leb_spec (m + #|s|) n) as [h|h]; cbn [subst annotation_skeleton].
         - destruct (Nat.leb_spec m (N + n)); [|lia].
           rw nth_error_map (proj2 (nth_error_None s (N + n - m))); [lia|].
           cbn [option_map phi]. rw /phi_rel length_map.
           rw (_ : in_ih (k + m) (N + n - #|s|) = false).
           { rw /in_ih. destruct (Nat.ltb_spec (N + n - #|s|) (k + m + #|ihs|)); [lia|].
             apply andb_false_r. }
           rw map_map //.
         - destruct (Nat.leb_spec m n) as [h'|h'].
           + rw nth_error_map. destruct (nth_error s (n - m)) as [u|] eqn:hu; cycle 1.
             { apply nth_error_None in hu. lia. }
             cbn [option_map]. have hcu : HC k u := nth_error_all hu hs.
             rw (phi_HC (k + m) (lift0 m u)); [now apply HC_lift|].
             have e := phi_lift m u 0 k [] ltac:(lia). cbn [map] in e. rw e map_map //.
           + cbn [phi]. rw /phi_rel (_ : in_ih (k + m) n = false).
             { rw /in_ih. destruct (Nat.leb_spec (k + m) n); [lia|reflexivity]. }
             rw map_map //. }
    all: cbn [lift subst phi annotation_skeleton]; rw ?subst_mkApps ?map_map.
    all: try solve [match goal with
      | H : forall m args, phi (?k + m) _ (subst ?s m (lift ?N (m + #|?s|) ?f)) = _,
        H' : forall m args, phi (?k + m) _ (subst ?s m (lift ?N (m + #|?s|) ?a)) = _
        |- phi _ (phi _ [] (subst ?s ?m (lift ?N _ ?a)) :: map _ ?args) (subst ?s ?m (lift ?N _ ?f)) = _ =>
          rw (H' m []) (H m (sk (lift N (m + #|s|) a) :: args)) subst_mkApps; cbn [map];
          rw map_map; reflexivity
      end].
    all: cbn [subst]; f_equal; try (apply map_ext => x; reflexivity).
    all: f_equal; unfold map_def_su, map_def in *; rw ?map_map; solve_all; try p3_ih.
    all: rw /map_predicate_k /map_branch_k /= ?length_erased_context; f_equal; rw ?map_map; solve_all;
      try p3_ih.
    all: unfold id; rw ?length_map ?Nat.add_0_r; try p3_ih.
  Qed.

  (** ** Replacing recursive calls in the skeleton *)

  Lemma app_spine_tel_nil Δt s T σ : app_spine_tel Δt s T σ [] = [].
  Proof. induction Δt as [|d Δt IH] in σ |- *; cbn; [reflexivity|]. destruct decl_body; auto. Qed.

  Lemma phi_rel_nil k j : phi_rel k j [] = tRel j.
  Proof.
    rw /phi_rel /ih_annots. destruct in_ih; [|reflexivity].
    destruct nth_error; [|reflexivity]. rw firstn_nil skipn_nil /app_spine app_spine_tel_nil //.
  Qed.

  Definition stk_val (k : nat) (stk : list app_annot) : list app_annot :=
    map (fun a => triv (phi k [] a.(aa_arg))) stk.

  Definition stk_inv (k : nat) (stk : list app_annot) : Prop :=
    Forall (fun a => Inv k a.(aa_arg)) stk.

  Lemma phi_ret k t' stk : is_app t' = false -> (forall j, t' = tRel j -> in_ih k j = false) ->
    stk_inv k stk ->
    phi k [] (mkApps t' stk) = mkApps (phi k [] t') (stk_val k stk) /\ Inv k (mkApps t' stk).
  Proof.
    intros ha hj hs. split.
    - rw phi_mkApps app_nil_r /stk_val.
      rw (_ : map (fun a => triv (phi k [] (aa_arg a))) stk =
              map triv (map (fun a => phi k [] (aa_arg a)) stk)); [rw map_map //|].
      destruct t' as [j| | | | | | | | | | | | | | | | | | nlit_ind nlit_value | ]; try (apply phi_head; auto; intros ?; discriminate).
      cbn [phi]. rw /phi_rel (hj j eq_refl) //.
    - rw /Inv decompose_app_mkApps_head //. split.
      + intros j l e hin. rw decompose_app_mkApps_head // in e. injection e as e1 _.
        rw (hj j e1) in hin. discriminate.
      + cbn. eapply Forall_impl; [exact hs|]. now intros a [].
  Qed.

  Lemma map_option_out_skel {A B C D} (f : A -> option B) (g : C -> option D) (F : A -> C) (G : B -> D) l l' :
    All (fun x => forall y, f x = Some y -> g (F x) = Some (G y)) l ->
    map_option_out (map f l) = Some l' -> map_option_out (map g (map F l)) = Some (map G l').
  Proof.
    intros hall h. apply map_option_out_map_Some in h. rw map_map.
    apply map_option_out_map_All2. eapply All2_impl; [eapply All2_All_mix_left; [exact hall|exact h]|].
    cbn. intros x y [hx e]. exact (hx _ e).
  Qed.

  Section Abstract.
    Context (nloc nfix : nat) (call call' : nat -> nat -> list app_annot -> option term).

    Hypothesis hcall : forall k i stk r, stk_inv k stk -> call k i stk = Some r ->
      call' k i (stk_val k stk) = Some (phi k [] r) /\ Inv k r.

    (** A call of the run on the skeleton takes further arguments as they
        come: a lift applied to arguments, which the annotated run treats
        as an application of the lift, is an application of what is under
        it in the skeleton. *)
    Hypothesis hcall_app : forall k i st extra r, call' k i st = Some r ->
      call' k i (st ++ extra) = Some (mkApps r extra).

    Lemma abstract_app t : forall k st extra r,
      abstract nloc nfix #|ihs| call' k st t = Some r ->
      abstract nloc nfix #|ihs| call' k (st ++ extra) t = Some (mkApps r extra).
    Proof.
      induction t; intros k0 st extra r h; cbn [abstract] in h |- *.
      1: { destruct ((k0 + nloc <=? n) && (n <? k0 + nloc + nfix)); [now apply hcall_app|].
           injection h as <-. rw mkApps_app //. }
      (* tApp: the arguments are pushed on the stack *)
      8: { obind_inv. repeat (match goal with ha : ?x = Some _ |- context [?x] => rw ha end; cbn [obind]).
           exact (IHt3 _ (_ :: st) extra _ h). }
      all: obind_inv;
        repeat (match goal with ha : ?x = Some _ |- context [?x] => rw ha end; cbn [obind]);
        rw mkApps_app //.
    Qed.

    Ltac fin_ret := match goal with
      | hs : stk_inv ?k ?stk |- Some _ = Some (phi ?k [] (mkApps ?t' ?stk)) /\ Inv ?k (mkApps ?t' ?stk) =>
        let e1 := fresh in let e2 := fresh in
        destruct (phi_ret k t' stk eq_refl ltac:(intros ? [=]) hs) as [e1 e2]; rw e1; split; [reflexivity|exact e2]
      end.

    Ltac list_sk IH ha :=
      eapply (map_option_out_skel _ _ _ (phi _ [])); [|exact ha];
      eapply All_impl; [exact IH|]; cbn; intros ? ih ? hx; exact (proj1 (ih _ [] _ (Forall_nil _) hx)).

    Ltac ih_sk := match goal with
      | ha : abstract _ _ _ call ?k [] ?A = Some ?x,
        IH : forall k stk r, _ -> abstract _ _ _ call k stk ?A = Some r -> _ |- _ =>
          rw (proj1 (IH k [] x (Forall_nil _) ha)); cbn [obind]; clear ha
      end.

    Lemma abstract_skel t : forall k stk r, stk_inv k stk ->
      abstract nloc nfix #|ihs| call k stk t = Some r ->
      abstract nloc nfix #|ihs| call' k (stk_val k stk) (sk t) = Some (phi k [] r) /\ Inv k r.
    Proof.
      induction t using term_forall_list_ind; intros k stk r hs h.
      all: cbn [abstract] in h; cbn [abstract annotation_skeleton].
      - destruct ((k + nloc <=? n) && (n <? k + nloc + nfix)) eqn:hc; [now apply hcall|].
        injection h as <-. move/andP: hc => hc.
        rw /abstract_var. destruct (Nat.ltb_spec n k); [|destruct (Nat.ltb_spec n (k + nloc))].
        all: match goal with |- Some (mkApps (tRel ?j) _) = _ /\ _ =>
          have hj : in_ih k j = false by
            (rw /in_ih; destruct (Nat.leb_spec k j), (Nat.ltb_spec j (k + #|ihs|)); cbn; auto;
             exfalso; apply hc; split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia) end.
        all: match goal with |- Some (mkApps (tRel ?j) _) = _ /\ _ =>
          destruct (phi_ret k (tRel j) stk eq_refl ltac:(now intros ? [= <-]) hs) as [e1 e2] end.
        all: rw e1; split; [cbn [phi]; rw phi_rel_nil //|exact e2].
      - injection h as <-. fin_ret.
      - obind_inv. erewrite (map_option_out_skel _ _ _ (phi k [])); [|eapply All_impl; [exact X|]|exact ha].
        2: { cbn. intros ? ih ? hx. exact (proj1 (ih _ [] _ (Forall_nil _) hx)). }
        cbn [obind]. fin_ret.
      - injection h as <-. fin_ret.
      - obind_inv. ih_sk. ih_sk. fin_ret.
      - obind_inv. ih_sk. ih_sk. fin_ret.
      - obind_inv. ih_sk. ih_sk. ih_sk. fin_ret.
      - obind_inv. cbn [obind mkApps].
        destruct (IHt4 k [] _ (Forall_nil _) ha1) as [e1 hinv]. rw e1. cbn [obind].
        have hs' : stk_inv k (mk_app_annot n sA sB a a0 a1 :: stk) by constructor.
        exact (IHt3 _ _ _ hs' h).
      - injection h as <-. fin_ret.
      - obind_inv. erewrite (map_option_out_skel _ _ _ (phi k [])); [|eapply All_impl; [exact X|]|exact ha].
        2: { cbn. intros ? ih ? hx. exact (proj1 (ih _ [] _ (Forall_nil _) hx)). }
        cbn [obind]. fin_ret.
      - obind_inv. erewrite (map_option_out_skel _ _ _ (phi k [])); [|eapply All_impl; [exact X|]|exact ha].
        2: { cbn. intros ? ih ? hx. exact (proj1 (ih _ [] _ (Forall_nil _) hx)). }
        cbn [obind]. fin_ret.
      - (* tCase *)
        obind_inv. destruct X as [hpars [hinds [_ hret]]].
        cbn [pparams pindices preturn pcontext psort puinst].
        erewrite (map_option_out_skel _ _ _ (phi k [])); [|eapply All_impl; [exact hpars|]|exact ha].
        2: { cbn. intros ? ih ? hx. exact (proj1 (ih _ [] _ (Forall_nil _) hx)). }
        cbn [obind].
        erewrite (map_option_out_skel _ _ _ (phi k [])); [|eapply All_impl; [exact hinds|]|exact ha0].
        2: { cbn. intros ? ih ? hx. exact (proj1 (ih _ [] _ (Forall_nil _) hx)). }
        cbn [obind map map_option_out]. rw length_erased_context. ih_sk. ih_sk.
        erewrite (map_option_out_skel _ _
          (fun b => {| bcontext := erased_context b.(bcontext); bbody := sk b.(bbody) |})
          (fun b => {| bcontext := erased_context b.(bcontext);
                       bbody := phi (#|b.(bcontext)| + k) [] b.(bbody) |})); [|eapply All_impl; [exact X0|]|exact ha3].
        2: { cbn. intros br [_ ihb] y hy. obind_inv. cbn [bcontext bbody].
             match goal with hx : abstract _ _ _ call _ [] (bbody br) = Some _ |- _ =>
               rw length_erased_context (proj1 (ihb _ [] _ (Forall_nil _) hx)) // end. }
        cbn [obind]. fin_ret.
      - (* tProj *)
        obind_inv. cbn [map map_option_out obind]. ih_sk. fin_ret.
      - obind_inv; rw length_map;
        erewrite (map_option_out_skel _ _ (map_def_su (fun _ => Sort.type0) sk sk)
          (map_def_su (fun _ => Sort.type0) (phi k []) (phi (#|m| + k) []))); [|eapply All_impl; [exact X|]|exact ha];
        [cbn [obind]; rw (All2_length (map_option_out_map_Some _ _ _ ha)); fin_ret|];
        cbn; intros d [iht ihb] y hy; obind_inv; cbn [dtype dbody];
        match goal with
        | h1 : abstract _ _ _ call _ [] (dtype d) = Some _, h2 : abstract _ _ _ call _ [] (dbody d) = Some _ |- _ =>
          rw (proj1 (iht _ [] _ (Forall_nil _) h1)) /= (proj1 (ihb _ [] _ (Forall_nil _) h2)) //
        end.
      - obind_inv; rw length_map;
        erewrite (map_option_out_skel _ _ (map_def_su (fun _ => Sort.type0) sk sk)
          (map_def_su (fun _ => Sort.type0) (phi k []) (phi (#|m| + k) []))); [|eapply All_impl; [exact X|]|exact ha];
        [cbn [obind]; rw (All2_length (map_option_out_map_Some _ _ _ ha)); fin_ret|];
        cbn; intros d [iht ihb] y hy; obind_inv; cbn [dtype dbody];
        match goal with
        | h1 : abstract _ _ _ call _ [] (dtype d) = Some _, h2 : abstract _ _ _ call _ [] (dbody d) = Some _ |- _ =>
          rw (proj1 (iht _ [] _ (Forall_nil _) h1)) /= (proj1 (ihb _ [] _ (Forall_nil _) h2)) //
        end.
      - (* tPrim *)
        destruct p as [? []]; cbn in h |- *; obind_inv; try fin_ret.
        destruct X as [hty [hdef hval]]. ih_sk. ih_sk.
        erewrite (map_option_out_skel _ _ _ (phi k [])); [|eapply All_impl; [exact hval|]|exact ha2].
        2: { cbn. intros ? ih ? hx. exact (proj1 (ih _ [] _ (Forall_nil _) hx)). }
        cbn [obind]. fin_ret.
      - (* tUp: the lift disappears in the skeleton, and the arguments it
           is applied to go to what is under it *)
        obind_inv.
        match goal with IH : forall k stk r, _ -> abstract _ _ _ call k stk ?A = Some r -> _,
                        ha : abstract _ _ _ call k [] ?A = Some _ |- _ =>
          destruct (IH k [] _ (Forall_nil _) ha) as [e1 _] end.
        have e1' := abstract_app _ _ [] (stk_val k stk) _ e1. cbn [app] in e1'. rw e1'.
        match goal with |- _ = Some (phi k [] (mkApps ?t' stk)) /\ _ =>
          destruct (phi_ret k t' stk eq_refl ltac:(intros ? [=]) hs) as [e2 e3] end.
        rw e2. split; [|exact e3]. reflexivity.
      - (* arity lift: it disappears in the skeleton as a lift does *)
        obind_inv.
        match goal with IH : forall k stk r, _ -> abstract _ _ _ call k stk t2 = Some r -> _,
                        ha : abstract _ _ _ call k [] t2 = Some _ |- _ =>
          destruct (IH k [] _ (Forall_nil _) ha) as [e1 _] end.
        have e1' := abstract_app _ _ [] (stk_val k stk) _ e1. cbn [app] in e1'. rw e1'.
        match goal with |- _ = Some (phi k [] (mkApps ?t' stk)) /\ _ =>
          destruct (phi_ret k t' stk eq_refl ltac:(intros ? [=]) hs) as [e2 e3] end.
        rw e2. split; [|exact e3]. reflexivity.
      - injection h as <-. fin_ret.
      - (* tStr *)
        obind_inv. ih_sk. fin_ret.
    Qed.
  End Abstract.

  (** ** The induction hypotheses of the two runs *)


  Lemma aa_arg_app_spine Γ s T args :
    context_assumptions Γ = #|args| -> map aa_arg (app_spine Γ s T args) = args.
  Proof. intros h. apply map_app_spine_tel_args. rw context_assumptions_rev. symmetry; exact h. Qed.

  (** The entry [e'] of the run on the skeleton for the entry [e] at
      position [q] of the other run. *)
  Definition ih_rel (q : nat) (e' e : ih_entry) : Prop :=
    e'.(ih_pos) = e.(ih_pos) /\ e'.(ih_def) = e.(ih_def) /\
    #|e'.(ih_tele)| = #|e.(ih_tele)| /\ context_assumptions e.(ih_tele) = #|e.(ih_tele)| /\
    Sort.is_propositional e'.(ih_sort) = false /\
    (#|e.(ih_tele)| <> 0 -> Sort.is_propositional e'.(ih_ysort) = false) /\
    exists X, e.(ih_idx) = map (lift (S e.(ih_pos) + q) #|e.(ih_tele)|) X /\
              e'.(ih_idx) = map sk e.(ih_idx).

  Fixpoint ihs_rel (q : nat) (l' l : list ih_entry) : Prop :=
    match l', l with
    | [], [] => True
    | e' :: l', e :: l => ih_rel q e' e /\ ihs_rel (S q) l' l
    | _, _ => False
    end.

  Lemma ihs_rel_length q l' l : ihs_rel q l' l -> #|l'| = #|l|.
  Proof. induction l' in q, l |- *; destruct l; cbn; intuition eauto. f_equal. eauto. Qed.

  Lemma find_ih_skel k m k' spine idx bargs rest l l' q t :
    ihs_rel q l' l -> (forall i e, nth_error l' i = Some e -> nth_error ihs (q + i) = Some e) ->
    q + #|l| <= #|ihs| ->
    Forall (fun a => HC k a.(aa_arg)) bargs -> stk_inv k rest ->
    find_ih k #|ihs| m k' spine idx bargs rest l q = Some t ->
    find_ih k #|ihs| m k' (stk_val k spine) (map (phi k []) idx) (stk_val k bargs) (stk_val k rest) l' q =
      Some (phi k [] t) /\ Inv k t.
  Proof.
    induction l as [|e l IH] in l', q |- *; destruct l' as [|e' l']; cbn [ihs_rel]; try contradiction;
      [discriminate|].
    intros [hr hrel] hnth hq hb hrest. cbn [find_ih].
    destruct hr as (hpos & hdef & htele & hca & hsort & hysort & X & hX & hidx).
    rw hpos hdef.
    destruct ((ih_pos e =? m) && (ih_def e =? k')) eqn:hpd; cycle 1.
    { apply IH; auto; [|cbn in hq; lia]. intros i e0 h0. have := hnth (S i) e0 h0. rw Nat.add_succ_r //. }
    destruct ((#|bargs| =? #|ih_tele e|) && _ && _ && _) eqn:hc; [|discriminate].
    move/andP: hc => [/andP [/andP [/Nat.eqb_eq hn hidx0] hsp] hba]. have {}hidx0 := eqb_eq _ _ hidx0.
    intros [= <-]. have he' : nth_error ihs q = Some e'.
    { have := hnth 0 e' eq_refl. rw Nat.add_0_r //. }
    cbn [length] in hq.
    set (B := map aa_arg bargs).
    have hB : All (HC k) (List.rev B).
    { apply All_rev. eapply Forall_All.
      - intros element evidence. exact evidence.
      - now apply Forall_map. }
    have hlB : #|B| = #|ih_tele e| by rw /B length_map.
    have hmap : map aa_arg (stk_val k bargs) = map (phi k []) B by rw /stk_val /B !map_map.
    rw hmap.
    rw (_ : (#|stk_val k bargs| =? #|ih_tele e'|) = true).
    { rw /stk_val length_map htele hn. apply Nat.eqb_refl. }
    have hidx1 : map (phi k []) idx = map (fun t => subst0 (List.rev (map (phi k []) B))
                   (lift (k + #|ihs| - q) #|ih_tele e'| t)) (ih_idx e').
    { rw hidx0 hidx hX !map_map htele. apply map_ext => x.
      rw skel_lift !simpl_lift; [lia..|].
      have e0 := phi_subst_lift k (k + #|ihs| - q + (S (ih_pos e) + q)) (List.rev B) x 0 [] hB ltac:(lia).
      cbn [map mkApps] in e0. rw Nat.add_0_r List.length_rev hlB map_rev skel_lift in e0.
      rw /B map_map in e0. exact e0. }
    rw hidx1 eqb_refl.
    rw (_ : forallb _ (stk_val k spine) = true).
    { rw /stk_val forallb_map. apply forallb_forall => a _. cbn. rw hsort //. }
    rw (_ : forallb _ (stk_val k bargs) = true).
    { rw /stk_val forallb_map. apply forallb_forall => a ha. cbn. rw hysort //.
      destruct bargs; [destruct ha|]. cbn in hn. lia. }
    cbn [andb].
    have hlen : context_assumptions (lift_context (k + #|ihs| - q) 0 (ih_tele e)) = #|B|.
    { rw context_assumptions_lift_context hca hlB //. }
    have hin : in_ih k (k + #|ihs| - 1 - q).
    { rw /in_ih. apply/andP; split; [apply/Nat.leb_le|apply/Nat.ltb_lt]; lia. }
    have hq' : k + #|ihs| - 1 - (k + #|ihs| - 1 - q) = q by lia.
    split.
    - f_equal. rw phi_mkApps app_nil_r -(map_map aa_arg (phi k [])) map_app aa_arg_app_spine //.
      cbn [phi]. rw /phi_rel hin /ih_annots hq' he' map_app firstn_app_left; [len; lia|].
      rw skipn_app_le; [len; lia|]. rw skipn_all2; [len; lia|]. rw /stk_val !map_map //.
    - split.
      + intros j0 l0 e0 hin0 e1 hn1. rw decompose_app_mkApps_head // in e0. injection e0 as <- <-.
        rw hq' he' in hn1. injection hn1 as <-.
        rw length_app -(length_map aa_arg (app_spine _ _ _ _)) aa_arg_app_spine //. lia.
      + rw decompose_app_mkApps_head //. cbn [snd]. apply app_Forall.
        * apply Forall_map_inv. rw aa_arg_app_spine //. now apply Forall_map.
        * eapply Forall_impl; [exact hrest|]. now intros a [].
  Qed.

  Lemma branch_call_skel nB nF nR nI nIs ihso k k' stk t :
    ihs_rel 0 ihs ihso -> stk_inv k stk ->
    branch_call nB nF nR nI nIs ihso k k' stk = Some t ->
    branch_call nB nF nR nI nIs ihs k k' (stk_val k stk) = Some (phi k [] t) /\ Inv k t.
  Proof.
    intros hrel hs. have hl := ihs_rel_length _ _ _ hrel.
    rw /branch_call -hl /stk_val length_map.
    set (nI' := nth k' nIs 0).
    destruct (#|stk| <=? nF + nI') eqn:hst; [discriminate|].
    set (fo := forallb _ (seq 0 nF)). destruct fo eqn:hfo; cbn [negb]; [|discriminate].
    rw (_ : forallb _ (seq 0 nF) = true).
    { apply forallb_forall. intros m hm.
      have := proj1 (forallb_forall _ _) hfo m hm.
      rw nth_error_map. destruct (nth_error stk m) as [a|]; cbn; [|discriminate].
      intros ea. rw (eqb_eq _ _ ea). cbn [phi]. rw phi_rel_nil. apply eqb_refl. }
    cbn [negb]. rw nth_error_map.
    destruct (nth_error stk (nF + nI')) as [r|] eqn:hr; cbn [option_map]; [|discriminate].
    destruct (decompose_app (aa_arg r)) as [hd bargs] eqn:hdec.
    destruct hd; try discriminate.
    have hra := decompose_app_inv hdec.
    destruct ((k + #|ihs| <=? n) && (n <? k + #|ihs| + nB)) eqn:hrange; [|discriminate].
    have hinr : Inv k (aa_arg r) by exact (proj1 (Forall_forall _ _) hs r (nth_error_In _ _ hr)).
    cbn [aa_arg triv]. rw hra phi_mkApps app_nil_r. cbn [phi]. rw /phi_rel.
    rw (_ : in_ih k n = false).
    { rw /in_ih. move/andP: hrange => [/Nat.leb_le h1 _]. destruct (Nat.ltb_spec n (k + #|ihs|)); [lia|].
      apply andb_false_r. }
    rw decompose_app_mkApps_head // hrange.
    intros h.
    rw (_ : map triv (map (fun a => phi k [] (aa_arg a)) bargs) = stk_val k bargs); [rw /stk_val map_map //|].
    rw (_ : map aa_arg (firstn nI' (skipn nF (map (fun a => triv (phi k [] (aa_arg a))) stk))) =
            map (phi k []) (map aa_arg (firstn nI' (skipn nF stk)))).
    { rw -map_skipn firstn_map !map_map //. }
    rw firstn_map -map_skipn. fold (stk_val k (firstn (nF + nI' + 1) stk)) (stk_val k (skipn (nF + nI' + 1) stk)).
    apply (find_ih_skel _ _ _ _ _ _ _ ihso ihs 0); auto.
    all: try lia.
    all: try (destruct hinr as [_ hb]; rw hdec in hb; exact hb).
    all: try now apply Forall_skipn.
  Qed.
End Phi.

(** ** Calls take further arguments as they come *)

Lemma forallb_ext_In {A} (f g : A -> bool) l :
  (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof.
  induction l as [|x l IH]; cbn; intros h; [reflexivity|].
  rw (h x (or_introl eq_refl)) IH //. intros y hy. exact (h y (or_intror hy)).
Qed.

Lemma find_ih_app k nih m k' spine idx bargs rest l q extra r :
  find_ih k nih m k' spine idx bargs rest l q = Some r ->
  find_ih k nih m k' spine idx bargs (rest ++ extra) l q = Some (mkApps r extra).
Proof.
  induction l as [|e l IH] in q |- *; cbn; [discriminate|].
  destruct (_ && _); [|apply IH].
  destruct (_ && _ && _ && _); [|discriminate].
  intros [= <-]. rw -mkApps_app -app_assoc //.
Qed.

Lemma branch_call_app nB nF nR nI nIs ihs k k' stk extra r :
  branch_call nB nF nR nI nIs ihs k k' stk = Some r ->
  branch_call nB nF nR nI nIs ihs k k' (stk ++ extra) = Some (mkApps r extra).
Proof.
  rw /branch_call.
  destruct (Nat.leb_spec #|stk| (nF + nth k' nIs 0)) as [h1|h1]; [discriminate|].
  rw (_ : (#|stk ++ extra| <=? nF + nth k' nIs 0) = false); [rw length_app; apply Nat.leb_gt; lia|].
  intros h.
  rw (forallb_ext_In _ (fun m => match nth_error stk m with
                        | Some a => a.(aa_arg) == tRel (k + #|ihs| + nB + nR + nI + nF - m)
                        | None => false end)).
  { intros m hm. apply in_seq in hm. cbv beta. rw nth_error_app1 //. lia. }
  revert h.
  destruct (negb _); [discriminate|].
  rw nth_error_app1; [lia|].
  destruct (nth_error stk _) as [ra|]; [|discriminate].
  destruct (decompose_app (aa_arg ra)) as [[jj| | | | | | | | | | | | | | | | | | nlit_ind nlit_value | ] bargs]; try discriminate.
  destruct (_ && _); [|discriminate].
  rw firstn_app (_ : nF + nth k' nIs 0 + 1 - #|stk| = 0); [lia|].
  rw firstn_O app_nil_r (skipn_app_le (nF + nth k' nIs 0 + 1)); [lia|].
  rw (skipn_app_le nF); [lia|].
  rw firstn_app (_ : nth k' nIs 0 - #|skipn nF stk| = 0); [rw length_skipn; lia|].
  rw firstn_O app_nil_r.
  apply find_ih_app.
Qed.

Lemma no_call_app k i st extra r : no_call k i st = Some r -> no_call k i (st ++ extra) = Some (mkApps r extra).
Proof. discriminate. Qed.

(** ** The induction hypotheses of the skeleton *)

Lemma strip_prods_s_assumptions n t z Δ T z' :
  strip_prods_s n t z = Some (Δ, T, z') -> context_assumptions Δ = #|Δ|.
Proof.
  induction n in t, z, Δ, T, z' |- *; cbn; [now intros [= <- _ _]|].
  destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate. cbn.
  destruct (strip_prods_s n B sB) as [[[Δ' T'] z'']|] eqn:e; cbn; [|discriminate].
  intros [= <- _ _]. rw context_assumptions_app length_app (IHn _ _ _ _ _ e) /=. lia.
Qed.

Lemma ihs_rel_app q l1' l1 l2' l2 :
  ihs_rel q l1' l1 -> ihs_rel (q + #|l1|) l2' l2 -> ihs_rel q (l1' ++ l2') (l1 ++ l2).
Proof.
  induction l1' in q, l1 |- *; destruct l1; cbn; try contradiction.
  - now rw Nat.add_0_r.
  - intros [h1 h2] h3. split; [exact h1|]. apply IHl1'; [exact h2|]. cbn in h3. rw Nat.add_succ_r in h3. exact h3.
Qed.

Lemma ih_entries_for_skel npars nidx nB m ind' Δ sI sI' iT iT' args' k' l q :
  context_assumptions Δ = #|Δ| -> (#|Δ| <> 0 -> Sort.is_propositional sI' = false) ->
  ihs_rel q
    (ih_entries_for npars nidx nB m ind' (rsc Δ) sI' iT' (map sk args') k'
       (map skel_shape l) q)
    (ih_entries_for npars nidx nB m ind' Δ sI iT args' k' l q).
Proof.
  intros hca hs. induction l as [|sh l IH] in k', q |- *; cbn; [exact I|].
  destruct (fs_ind sh == ind'); [|apply IH]. cbn. split; [|apply IH].
  rw /ih_rel /ih_entry_for /=. rw !lift_context_length length_recursive_skeleton_context.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [rw context_assumptions_lift_context //|]. split; [reflexivity|]. split; [exact hs|].
  exists (skipn npars args'). split.
  - f_equal. lia_f_equal.
  - rw skipn_map !map_map. apply map_ext => x. rw skel_lift //.
Qed.

Definition skel_decl : context_decl -> context_decl := map_decl_su (fun _ => Sort.type0) sk.

Lemma ih_entries_at_skel kn npars shapes nidx nB m q dd decl l :
  ih_entries_at kn npars shapes nidx nB m q dd decl = Some l ->
  exists l', ih_entries_at kn npars (map skel_shape shapes) nidx nB m q (skel_decl dd) (skel_decl decl) = Some l' /\
    ihs_rel q l' l.
Proof.
  rw /ih_entries_at /skel_decl /map_decl_su /=.
  destruct (decl_body dd); cbn; [intros [= <-]; now exists []|].
  destruct (decompose_prods (decl_type dd) sProp) as [[Δd Td] sd] eqn:e.
  destruct (decompose_prods_skel _ _ _ _ _ sProp e) as [s'' ->].
  destruct Td; cbn [annotation_skeleton]; try (intros [= <-]; now exists []).
  all: try (exfalso; eapply decompose_prods_not_up; [exact e|reflexivity]).
  all: try (exfalso; eapply decompose_prods_not_upA; [exact e|reflexivity]).
  destruct (kn == _); [|intros [= <-]; now exists []].
  destruct (strip_prods_s #|Δd| (decl_type decl) sProp) as [[[Δ T0] sI0]|] eqn:es; [|discriminate].
  rw length_recursive_skeleton_context (strip_prods_s_skel _ _ _ _ _ _ sProp es) strip_up_s_skel.
  rw -(skel_strip_up T0) -(strip_up_s_fst T0 sI0).
  destruct (strip_up_s T0 sI0) as [T1 sI] eqn:eu. cbn [fst].
  destruct T1; try discriminate. cbn [annotation_skeleton].
  destruct forallb eqn:hf; [|discriminate]. intros [= <-].
  rw forallb_map length_map. cbn [skel_shape fs_ind fs_nidx]. rw hf.
  eexists; split; [reflexivity|].
  have hlen := strip_prods_s_length _ _ _ _ _ _ es.
  apply ih_entries_for_skel.
  - exact (strip_prods_s_assumptions _ _ _ _ _ _ es).
  - rw hlen. destruct #|Δd|; [contradiction|reflexivity].
Qed.

Lemma ih_entries_from_skel kn npars shapes nidx nB brctx dctx m q l :
  ih_entries_from kn npars shapes nidx nB brctx m dctx q = Some l ->
  exists l', ih_entries_from kn npars (map skel_shape shapes) nidx nB (rsc brctx) m (rsc dctx) q = Some l' /\
    ihs_rel q l' l.
Proof.
  induction dctx as [|dd dctx IH] in m, q, l |- *; cbn.
  - intros [= <-]. now exists [].
  - intros h. apply obind_Some in h as [outer [ho h]].
    apply obind_Some in h as [here [hh [= <-]]].
    destruct (IH _ _ _ ho) as [outer' [ho' hro]]. rw ho' /=.
    rw (ihs_rel_length _ _ _ hro).
    rw /recursive_skeleton_context /map_context_su nth_error_map.
    rw -/(map_context_su (fun _ => Sort.type0) sk brctx) -/(rsc brctx).
    destruct (nth_error brctx m) as [d|]; cbn [option_map].
    + destruct (ih_entries_at_skel _ _ _ _ _ _ _ _ _ _ hh) as [here' [hh' hrh]].
      rw hh' /=. eexists; split; [reflexivity|]. apply ihs_rel_app; auto.
    + destruct (ih_entries_at_skel _ _ _ _ _ _ _ _ _ _ hh) as [here' [hh' hrh]].
      rw hh' /=. eexists; split; [reflexivity|]. apply ihs_rel_app; auto.
Qed.

(** ** The obligations of the skeleton *)

Lemma map2_set_binder_name_rsc (names : list aname) Γ :
  map2 set_binder_name names (rsc Γ) = rsc (map2 set_binder_name names Γ).
Proof. induction names in Γ |- *; destruct Γ; cbn; auto. f_equal. apply IHnames. Qed.

Lemma forget_types_erased Γ : forget_types (erased_context Γ) = forget_types Γ.
Proof. rw /forget_types /erased_context map_map //. Qed.

Lemma case_branch_context_skel ind mdecl pars u bctx cdecl :
  case_branch_context_gen ind (guard_block_skeleton mdecl) (map sk pars) u bctx
    (guard_constructor_skeleton cdecl) =
  rsc (case_branch_context_gen ind mdecl pars u bctx cdecl).
Proof.
  rw /case_branch_context_gen /pre_case_branch_context_gen /cstr_branch_context /expand_lets_ctx.
  change (ind_params (guard_block_skeleton mdecl)) with (rsc (ind_params mdecl)).
  change (cstr_args (guard_constructor_skeleton cdecl)) with (rsc (cstr_args cdecl)).
  rw -rsc_expand_lets_k_ctx -rsc_inst_case_context map2_set_binder_name_rsc //.
Qed.

Lemma map_option_out_mapi_ex {A B C D} (f : nat -> A -> option B) (g : nat -> C -> option D)
    (h : A -> C) l n out :
  (forall i x y, f i x = Some y -> exists y', g i (h x) = Some y') ->
  map_option_out (mapi_rec f l n) = Some out -> exists out', map_option_out (mapi_rec g (map h l) n) = Some out'.
Proof.
  intros hfg. induction l in n, out |- *; cbn; [now exists []|].
  destruct (f n a) eqn:e; [|discriminate].
  destruct (map_option_out (mapi_rec f l (S n))) eqn:e'; [|discriminate]. intros _.
  destruct (hfg _ _ _ e) as [y' ->]. destruct (IHl _ _ e') as [out' ->]. now eexists.
Qed.

Lemma map_option_out_map_ex {A B C D} (f : A -> option B) (g : C -> option D) (h : A -> C) l out :
  (forall x y, f x = Some y -> exists y', g (h x) = Some y') ->
  map_option_out (map f l) = Some out -> exists out', map_option_out (map g (map h l)) = Some out'.
Proof.
  intros hfg. induction l in out |- *; cbn; [now exists []|].
  destruct (f a) eqn:e; [|discriminate].
  destruct (map_option_out (map f l)) eqn:e'; [|discriminate]. intros _.
  destruct (hfg _ _ e) as [y' ->]. destruct (IHl _ eq_refl) as [out' ->]. now eexists.
Qed.

Lemma combine_map {A B C D} (f : A -> C) (g : B -> D) l l' :
  combine (map f l) (map g l') = map (fun '(a, b) => (f a, g b)) (combine l l').
Proof. induction l in l' |- *; destruct l'; cbn; auto. rw IHl //. Qed.

Lemma branch_obligation_skel kn mdecl idecl nfix shapes sh p' p'' c cdecl br ob :
  pparams p'' = map sk (pparams p') -> puinst p'' = puinst p' ->
  branch_obligation kn mdecl idecl nfix shapes sh p' c cdecl br = Some ob ->
  exists ob', branch_obligation kn (guard_block_skeleton mdecl) (guard_inductive_skeleton idecl) nfix
    (map skel_shape shapes) (skel_shape sh) p'' c (guard_constructor_skeleton cdecl) (skel_branch br) = Some ob'.
Proof.
  intros hpars hu. rw /branch_obligation.
  destruct (case_branch_type _ mdecl idecl p' br _ c cdecl) as [brctx bty] eqn:ecb.
  destruct (case_branch_type _ (guard_block_skeleton mdecl) _ p'' _ _ c _) as [brctx' bty'] eqn:ecb'.
  have hctx : brctx' = rsc brctx.
  { have e1 := case_branch_type_fst (fs_ind (skel_shape sh)) (guard_block_skeleton mdecl)
      (guard_inductive_skeleton idecl) p'' (skel_branch br)
      (motive (case_predicate_context (fs_ind (skel_shape sh)) (guard_block_skeleton mdecl)
         (guard_inductive_skeleton idecl) p'') p'') c (guard_constructor_skeleton cdecl).
    have e2 := case_branch_type_fst (fs_ind sh) mdecl idecl p' br
      (motive (case_predicate_context (fs_ind sh) mdecl idecl p') p') c cdecl.
    rw ecb' in e1. rw ecb in e2. cbn in e1, e2. rw e1 e2 /case_branch_context hpars hu.
    cbn [skel_branch bcontext skel_shape fs_ind].
    rw (_ : map decl_name (erased_context (bcontext br)) = forget_types (bcontext br));
      [rw /erased_context /forget_types map_map //|].
    apply case_branch_context_skel. }
  subst brctx'. cbn [skel_branch bcontext bbody].
  change (cstr_args (guard_constructor_skeleton cdecl)) with (rsc (cstr_args cdecl)).
  rw length_erased_context ?length_recursive_skeleton_context.
  destruct (_ =? _); [|discriminate].
  intros h. apply obind_Some in h as [ihs [hih h]].
  apply obind_Some in h as [t [ht _]].
  rw /ih_entries in hih |- *.
  destruct (ih_entries_from_skel _ _ _ _ _ _ _ _ _ _ hih) as [ihs' [hih' hrel]].
  cbn [skel_shape fs_nup fs_nidx fs_rest fs_tele fs_nfixed]. rw hih' /=.
  have hl := ihs_rel_length _ _ _ hrel.
  rw -hl in ht.
  rw (_ : map fs_nidx (map skel_shape shapes) = map fs_nidx shapes); [rw map_map //|].
  have hcall := fun k i stk r hs hc => branch_call_skel ihs' #|cstr_args cdecl| (fs_nfixed sh)
    #|fs_rest sh| (fs_nidx sh) (map fs_nidx shapes) ihs k i stk r hrel hs hc.
  destruct (abstract_skel ihs' _ _ _ _ hcall (branch_call_app _ _ _ _ _ _) (bbody br) 0 [] t (Forall_nil _) ht) as [e _].
  cbn [stk_val map] in e. rw e.
  now eexists.
Qed.

Lemma forallb2_names (G : aname -> aname -> bool) (X : list aname) (l1 l2 : context) :
  map decl_name l1 = map decl_name l2 ->
  forallb2 (fun na d => G na d.(decl_name)) X l1 = forallb2 (fun na d => G na d.(decl_name)) X l2.
Proof.
  induction X in l1, l2 |- *; destruct l1, l2; cbn; try discriminate; auto.
  intros [= -> e]. rw (IHX _ _ e) //.
Qed.

Lemma map_decl_name_rsc Γ : map decl_name (rsc Γ) = map decl_name Γ.
Proof. rw /recursive_skeleton_context /map_context_su map_map //. Qed.

Lemma wf_predicateb_skel mdecl idecl p :
  wf_predicateb (guard_block_skeleton mdecl) (guard_inductive_skeleton idecl) (skel_predicate p) =
  wf_predicateb mdecl idecl p.
Proof.
  rw /wf_predicateb. cbn [skel_predicate pparams pcontext]. rw length_map forget_types_erased. f_equal.
  apply forallb2_names. cbn. f_equal. apply map_decl_name_rsc.
Qed.

Lemma wf_branchesb_skel idecl brs :
  wf_branchesb (guard_inductive_skeleton idecl) (map skel_branch brs) = wf_branchesb idecl brs.
Proof.
  rw /wf_branchesb /=. generalize (ind_ctors idecl) as ctors.
  induction brs as [|b brs IH]; intros []; cbn; auto. rw IH. f_equal.
  rw /wf_branchb. cbn [skel_branch bcontext guard_constructor_skeleton cstr_args].
  rw (_ : map decl_name (erased_context (bcontext b)) = forget_types (bcontext b));
    [rw /erased_context /forget_types map_map //|].
  apply forallb2_names, map_decl_name_rsc.
Qed.

Lemma no_call_skel k i stk r : stk_inv [] k stk -> no_call k i stk = Some r ->
  no_call k i (stk_val [] k stk) = Some (phi [] k [] r) /\ Inv [] k r.
Proof. discriminate. Qed.

Lemma abstract_no_call_skel nloc nfix t r :
  abstract nloc nfix 0 no_call 0 [] t = Some r -> abstract nloc nfix 0 no_call 0 [] (sk t) = Some (sk r).
Proof.
  intros h. destruct (abstract_skel [] nloc nfix no_call no_call no_call_skel no_call_app t 0 [] r (Forall_nil _) h) as [e _].
  cbn [stk_val map length] in e. rw e phi_nil //.
Qed.

Lemma def_obligations_skel kn mdecl nfix shapes sh obs :
  def_obligations kn mdecl nfix shapes sh = Some obs ->
  exists obs', def_obligations kn (guard_block_skeleton mdecl) nfix (map skel_shape shapes) (skel_shape sh) = Some obs'.
Proof.
  rw /def_obligations. cbn [skel_shape fs_ind fs_p fs_brs fs_rest fs_tele fs_pars fs_u fs_nidxT fs_score fs_core].
  change (ind_bodies (guard_block_skeleton mdecl)) with (map guard_inductive_skeleton (ind_bodies mdecl)).
  rw nth_error_map. destruct nth_error as [idecl|]; cbn [obind option_map]; [|discriminate].
  rw wf_predicateb_skel wf_branchesb_skel. change (ind_kelim (guard_inductive_skeleton idecl)) with (ind_kelim idecl).
  destruct (_ && wf_predicateb _ _ _ && wf_branchesb _ _); [|discriminate].
  intros h. apply obind_Some in h as [pars' [hp h]]. apply obind_Some in h as [inds' [hi h]].
  rw !length_recursive_skeleton_context.
  cbn [skel_predicate pparams pindices puinst pcontext psort preturn].
  rw (_ : map_option_out (map (abstract (#|fs_rest sh| + #|fs_tele sh|) nfix 0 no_call 0 [])
            (map sk (pparams (fs_p sh)))) = Some (map sk pars')).
  { apply map_option_out_map_Some in hp. rw map_map. apply map_option_out_map_All2.
    eapply All2_impl; [exact hp|]. intros x y. apply abstract_no_call_skel. }
  cbn [obind].
  rw (_ : map_option_out (map (abstract (#|fs_rest sh| + #|fs_tele sh|) nfix 0 no_call 0 [])
            (map sk (pindices (fs_p sh)))) = Some (map sk inds')).
  { apply map_option_out_map_Some in hi. rw map_map. apply map_option_out_map_All2.
    eapply All2_impl; [exact hi|]. intros x y. apply abstract_no_call_skel. }
  cbn [obind map map_option_out]. rw length_erased_context.
  destruct ((pars' == fs_pars sh) && _ && _ && _) eqn:hc; [|discriminate].
  move/andP: hc => [/andP [/andP [hpe hue] hce] _].
  rw (eqb_eq _ _ hpe) eqb_refl hue hce eqb_refl /=.
  rw combine_map. eapply map_option_out_mapi_ex; [|exact h].
  intros i [cdecl br] y hy.
  have epars := eqb_eq _ _ hpe.
  eapply branch_obligation_skel; [| |exact hy]; cbn; rw ?epars; reflexivity.
Qed.

(** ** The theorem *)

Lemma fix_obligations_lk_skel lk mfix obs :
  fix_obligations_lk lk mfix = Some obs ->
  exists obs', fix_obligations_lk (skel_lookup lk) (map skeleton_def mfix) = Some obs'.
Proof.
  rw /fix_obligations_lk. intros h. apply obind_Some in h as [shapes [hs h]].
  rw (_ : map_option_out (map (def_shape_lk (skel_lookup lk)) (map skeleton_def mfix)) =
          Some (map skel_shape shapes)).
  { apply map_option_out_map_Some in hs. rw map_map. apply map_option_out_map_All2.
    eapply All2_impl; [exact hs|]. intros d sh. apply def_shape_skel. }
  cbn [obind]. destruct shapes as [|sh rest]; [discriminate|]. cbn [map].
  destruct forallb eqn:hf; [|discriminate].
  rw (_ : forallb _ (map skel_shape rest) = true).
  { rw forallb_map. eapply forallb_impl; [|exact hf]. intros sh' _ hx.
    move/andP: hx => [h1 h2]. apply/andP; split; [exact h1|].
    cbn [skel_shape fs_fixed]. rw (eqb_eq _ _ h2). apply eqb_refl. }
  destruct uniform_block eqn:hu; [|discriminate].
  rw (_ : uniform_block (skel_shape sh) (map skel_shape rest) = true).
  { move: hu. rw /uniform_block forallb_map. apply forallb_impl. intros sh' _ hx.
    move/andP: hx => [/andP [_ h1] h2]. cbn [skel_shape fs_score fs_u fs_fpars].
    rw (eqb_eq _ _ h2) eqb_refl h1 andb_true_r. apply eqb_refl. }
  cbn [skel_shape fs_ind fs_nup]. rw /skel_lookup.
  destruct (lk _) as [mdecl|]; [|discriminate]. cbn [option_map].
  rw recargs_prefix_ok_skel. destruct recargs_prefix_ok; [|discriminate].
  apply obind_Some in h as [obss [hobs _]].
  rw length_map.
  destruct (map_option_out_map_ex _ (def_obligations (inductive_mind (fs_ind sh)) (guard_block_skeleton mdecl)
              #|mfix| (map skel_shape (sh :: rest))) skel_shape _ _ (fun x y hx => def_obligations_skel _ _ _ _ _ _ hx) hobs)
    as [obss' e].
  cbn [map] in e. rw e. now eexists.
Qed.

(** A block that passes the check on its annotations passes it on its
    skeleton: the guard accepts every block whose annotated check succeeds. *)
Theorem fix_obligations_skeleton Σ mfix obs :
  fix_obligations Σ mfix = Some obs -> skeleton_accepted Σ mfix.
Proof.
  intros h. destruct (fix_obligations_lk_skel _ _ _ h) as [obs' e].
  apply fix_obligations_lk_nl in e.
  rw /skeleton_accepted map_guard_skeleton.
  change (skeleton_lookup_ind Σ) with (nl_lookup (skel_lookup (lookup_ind Σ))). rw e //.
Qed.

(** The premises [type_Fix] asks of a block about the structural guard:
    the guard and the typed obligations.  They hold exactly when the
    annotated check succeeds and its obligations are typed, which is what
    [type_Fix] asked before the guard read the skeleton: the change of the
    guard did not change which blocks [type_Fix] accepts.  [P] is what the
    rule asks of an obligation, which includes the typing of [ob_lambda].
    *)
Corollary fix_guard_premises {cf : checker_flags}
    (Σ : global_env_ext) Γ mfix {P : fix_obligation -> Type} :
  (forall ob, P ob -> @typing cf structural_guard_checker Σ Γ (ob_lambda ob) (ob_pi ob)) ->
  (@fix_guard structural_guard_checker Σ Γ mfix ×
     All P (@guard_obligations structural_guard_checker Σ mfix)) <~>
  (∑ obs, (fix_obligations Σ.1 mfix = Some obs) × All P obs).
Proof.
  intros hP. split.
  - intros [_ hall]. destruct (typed_obligations_real Σ Γ mfix hP hall) as [obs e].
    exists obs. split; [exact e|].
    rw structural_obligations_spec /fix_obligation_list e in hall. exact hall.
  - intros [obs [e hall]]. split.
    + apply structural_guard_spec. exact (fix_obligations_skeleton _ _ _ e).
    + rw structural_obligations_spec /fix_obligation_list e. exact hall.
Qed.
