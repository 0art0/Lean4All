(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICUnivSubstitutionConv
     PCUICGuardCorrectSpec PCUICGuardSpecification PCUICAnnotationSkeleton.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICFixShapeSubst
     PCUICFixShapeSkeleton PCUICGuardCorrectProofs PCUICFixShapeInst PCUICStructuralGuard.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Import FixShape.

(** * Recursor-shaped fixpoints under universe instantiation

    The obligations of a block at a universe instance are the obligations
    at that instance, so the guard is stable under universe instantiation. *)

Set Default Goal Selector "!".

Lemma is_propositional_subst_instance_univ u l
  : Sort.is_propositional (subst_instance_sort u l) = Sort.is_propositional l.
Proof. destruct l; reflexivity. Qed.

Section UnivSubst.
  Context (u : Instance.t).

  Lemma strip_up_si t : strip_up (subst_instance u t) = subst_instance u (strip_up t).
  Proof. induction t; cbn; auto. Qed.

  Lemma strip_up_s_si t s :
    strip_up_s (subst_instance u t) (subst_instance_sort u s) =
    let '(T, s') := strip_up_s t s in (subst_instance u T, subst_instance_sort u s').
  Proof. induction t in s |- *; cbn; auto. Qed.

  Lemma map_strip_up_si l : map strip_up (map (subst_instance u) l) = map (subst_instance u) (map strip_up l).
  Proof. rw !map_map. apply map_ext => x. apply strip_up_si. Qed.

  Lemma strip_lifts_si t : strip_lifts (subst_instance u t) = subst_instance u (strip_lifts t).
  Proof. induction t; cbn; auto. Qed.

  Lemma map_strip_lifts_si l :
    map strip_lifts (map (subst_instance u) l) = map (subst_instance u) (map strip_lifts l).
  Proof. rw !map_map. apply map_ext => x. apply strip_lifts_si. Qed.

  Lemma strip_prods_si n t Δ T :
    strip_prods n t = Some (Δ, T) ->
    strip_prods n (subst_instance u t) = Some (subst_instance u Δ, subst_instance u T).
  Proof.
    induction n in t, Δ, T |- *; cbn; [now intros [= <- <-]|].
    rw strip_up_si. destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | nlit_ind nlit_value ]; try discriminate. cbn.
    destruct (strip_prods n B) as [[Δ' T']|] eqn:e; cbn; [|discriminate].
    intros [= <- <-]. rw (IHn _ _ _ e) /= subst_instance_app //.
  Qed.

  Lemma strip_prods_s_si n t z Δ T z' :
    strip_prods_s n t z = Some (Δ, T, z') ->
    strip_prods_s n (subst_instance u t) (subst_instance_sort u z) =
    Some (subst_instance u Δ, subst_instance u T, subst_instance_sort u z').
  Proof.
    induction n in t, z, Δ, T, z' |- *; cbn; [now intros [= <- <- <-]|].
    rw strip_up_si. destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | nlit_ind nlit_value ]; try discriminate. cbn.
    destruct (strip_prods_s n B sB) as [[[Δ' T'] z'']|] eqn:e; cbn; [|discriminate].
    intros [= <- <- <-]. rw (IHn _ _ _ _ _ e) /= subst_instance_app //.
  Qed.

  Lemma strip_lambdas_si n t b :
    strip_lambdas n t = Some b -> strip_lambdas n (subst_instance u t) = Some (subst_instance u b).
  Proof.
    induction n in t, b |- *; cbn; [now intros [= <-]|].
    destruct t; try discriminate. cbn. apply IHn.
  Qed.

  Lemma peel_lambdas_si t n ci p c brs :
    peel_lambdas t = (n, tCase ci p c brs) ->
    peel_lambdas (subst_instance u t) = (n, subst_instance u (tCase ci p c brs)).
  Proof.
    induction t in n |- *; cbn [peel_lambdas]; try (intros [= <- ?]; discriminate).
    - intros h. destruct (peel_lambdas t3) as [n' c'] eqn:e in h. injection h as <- ->.
      cbn [subst_instance subst_instance_constr peel_lambdas].
      change (subst_instance_constr u t3) with (subst_instance u t3).
      rw (IHt3 _ e) //.
    - intros [= <- <- <- <-]. subst. reflexivity.
  Qed.

  Lemma proprods_si m t : proprods m (subst_instance u t) = proprods m t.
  Proof.
    induction m in t |- *; [reflexivity|]. cbn [proprods]. rw strip_up_si.
    destruct (strip_up t); try reflexivity.
    cbn [subst_instance subst_instance_constr proprods].
    rw is_propositional_subst_instance_univ. f_equal. apply IHm.
  Qed.

  Lemma relprods_si m t : relprods m (subst_instance u t) = relprods m t.
  Proof.
    induction m in t |- *; [reflexivity|]. cbn [relprods]. rw strip_up_si.
    destruct (strip_up t); try reflexivity.
    cbn [subst_instance subst_instance_constr relprods].
    rw is_propositional_subst_instance_univ. f_equal. apply IHm.
  Qed.

  Lemma sorted_prods_si b m t : sorted_prods b m (subst_instance u t) = sorted_prods b m t.
  Proof. rw /sorted_prods proprods_si relprods_si //. Qed.

  Lemma lower_list_si n l : lower_list n (map (subst_instance u) l) = map (subst_instance u) (lower_list n l).
  Proof.
    rw /lower_list !map_map. apply map_ext => t. rw subst_instance_subst. f_equal.
    clear. induction n; cbn; [reflexivity|]. f_equal. exact IHn.
  Qed.

  Lemma firstn_si n (Γ : context) : firstn n (subst_instance u Γ) = subst_instance u (firstn n Γ).
  Proof. rw /subst_instance /= /subst_instance_context /map_context_su firstn_map //. Qed.

  Lemma types_si (Γ : context) : map decl_type (subst_instance u Γ) = map (subst_instance u) (map decl_type Γ).
  Proof.
    rw /subst_instance /= /subst_instance_context /map_context_su !map_map.
    apply map_ext => d. reflexivity.
  Qed.

  Lemma indices_ok_si mdecl ind ui fp P D :
    indices_ok mdecl ind ui fp P D ->
    indices_ok mdecl ind (subst_instance u ui) (map (subst_instance u) fp) P (subst_instance u D).
  Proof.
    rw /indices_ok. destruct nth_error as [idecl|]; [|discriminate].
    move/andP => [/andP [hb hc] he0]. have he := eqb_eq _ _ he0. rw hb length_map hc /=.
    rw types_si he -types_si /inst_case_context subst_instance_subst_context subst_instance_two_context.
    rw (_ : subst_instance u (List.rev fp) = List.rev (map (subst_instance u) fp)).
    { rw /subst_instance /= /subst_instance_list map_rev //. }
    apply eqb_refl.
  Qed.

  Definition si_shape (sh : fix_def_shape) : fix_def_shape :=
    {| fs_ind := sh.(fs_ind); fs_nfixed := sh.(fs_nfixed); fs_nidx := sh.(fs_nidx);
       fs_nup := sh.(fs_nup); fs_nidxT := sh.(fs_nidxT);
       fs_fixed := subst_instance u sh.(fs_fixed);
       fs_tele := subst_instance u sh.(fs_tele);
       fs_rest := subst_instance u sh.(fs_rest);
       fs_B := subst_instance u sh.(fs_B); fs_sB := subst_instance_sort u sh.(fs_sB);
       fs_pars := map (subst_instance u) sh.(fs_pars);
       fs_fpars := map (subst_instance u) sh.(fs_fpars); fs_u := subst_instance u sh.(fs_u);
       fs_core := subst_instance u sh.(fs_core); fs_score := subst_instance_sort u sh.(fs_score);
       fs_ci := sh.(fs_ci);
       fs_p := subst_instance u sh.(fs_p);
       fs_brs := map (map_branch (subst_instance u) id) sh.(fs_brs) |}.

  Lemma def_shape_si lk d sh :
    def_shape_lk lk d = Some sh ->
    def_shape_lk lk (map_def_su (subst_instance_sort u) (subst_instance u) (subst_instance u) d) =
    Some (si_shape sh).
  Proof.
    rw /def_shape_lk /map_def_su. cbn [dtype dbody rarg].
    destruct (strip_prods (rarg d) (dtype d)) as [[Δ T]|] eqn:e; cbn [obind]; [|discriminate].
    rw (strip_prods_si _ _ _ _ e). cbn [obind].
    rw strip_up_si. destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | nlit_ind nlit_value ]; try discriminate.
    cbn [subst_instance subst_instance_constr]. rw strip_up_s_si.
    destruct (strip_up_s X sA0) as [X' sA] eqn:ex.
    destruct X' as [| | | | | | | | | | ind ui args| | | | | | | | nlit_ind nlit_value ]; try discriminate.
    cbn [subst_instance subst_instance_constr].
    destruct (lk (inductive_mind ind)) as [mdecl|]; cbn [obind]; try discriminate.
    rw length_map.
    set (P := uniform_prefix (inductive_mind ind) mdecl).
    destruct ((ind_npars mdecl <=? #|args|) && _ && _) eqn:ec; [|discriminate].
    have -> : (map strip_lifts (skipn P (map (subst_instance u) args)) ==
               List.rev (map tRel (seq 0 (#|args| - P)))) = true.
    { have ec' := ec. move/andP: ec' => [_ hidx]. have {}hidx := eqb_eq _ _ hidx.
      rw -map_skipn map_strip_lifts_si hidx map_rev map_map. apply eqb_refl. }
    move/andP: ec => [/andP [-> ->] _]. cbn [andb].
    destruct (strip_lambdas (S (rarg d)) (dbody d)) as [body|] eqn:eb; cbn [obind];
      [|intros; discriminate].
    rw (strip_lambdas_si _ _ _ eb). cbn [obind].
    destruct (peel_lambdas body) as [nrest core] eqn:ep.
    destruct (strip_prods_s nrest B sB) as [[[Δr B'] sB']|] eqn:er; cbn [obind]; [|intros; discriminate].
    destruct core as [| | | | | | | | | | | | ci p c brs | | | | | | nlit_ind nlit_value ]; try (intros; discriminate).
    destruct c as [i| | | | | | | | | | | | | | | | | | nlit_ind nlit_value ]; try (intros; discriminate).
    destruct ((i =? nrest) && (ci_ind ci == ind)) eqn:eci; [|intros; discriminate].
    rw (peel_lambdas_si _ _ _ _ _ _ ep). cbn [obind].
    rw (strip_prods_s_si _ _ _ _ _ _ er). cbn [obind subst_instance subst_instance_constr].
    rw eci.
    destruct (_ && sorted_prods _ _ (dtype d) && indices_ok _ _ _ _ _ _) eqn:ech;
      [|intros; discriminate].
    move/andP: (ech) => [/andP [hp0 hsp] hix]. have hp := eqb_eq _ _ hp0.
    rw (firstn_map P) lower_list_si.
    rw (_ : map (lift0 (#|args| - P)) (map (subst_instance u)
              (lower_list (#|args| - P) (firstn P args))) =
            map (subst_instance u) (firstn P args)).
    { rw -{2}hp !map_map. apply map_ext => x. rw subst_instance_lift //. }
    rw eqb_refl is_propositional_subst_instance_univ sorted_prods_si hsp firstn_si
       (indices_ok_si _ _ _ _ _ _ hix) /=.
    intros [= <-]. f_equal. rw /si_shape /=. len. f_equal.
    - rw /subst_instance /= /subst_instance_context /map_context /map_context_su map_skipn //.
    - rw firstn_map !map_map. apply map_ext => x. rw subst_instance_lift //.
  Qed.
End UnivSubst.

Section AbstractSI.
  Context (u : Instance.t) (nloc nfix nih : nat)
    (call call' : nat -> nat -> list app_annot -> option term).

  Hypothesis Hcall : forall k k' stk t, call k k' stk = Some t ->
    call' k k' (map (subst_instance u) stk) = Some (subst_instance u t).

  Lemma map_option_out_map_All2' {A B C D} (f : B -> option D) (h : A -> B) (g : C -> D) l l' :
    All2 (fun x y => f (h x) = Some (g y)) l l' -> map_option_out (map f (map h l)) = Some (map g l').
  Proof. intros a. rw map_map. now apply map_option_out_map_All2. Qed.

  Ltac list_si IH ha :=
    apply map_option_out_map_Some in ha;
    eapply All2_impl; [eapply All2_All_mix_left; [exact IH|exact ha]|];
    cbn; intros ?? [ih hx]; exact (ih _ [] _ hx).

  Ltac ih_si := match goal with
    h : forall (k : nat) (stk : list app_annot) (t' : term), _ -> _,
    ha : abstract _ _ _ _ ?k _ _ = Some _ |- _ => rw (h _ [] _ ha) end.

  Lemma abstract_si t : forall k stk t',
    abstract nloc nfix nih call k stk t = Some t' ->
    abstract nloc nfix nih call' k (map (subst_instance u) stk) (subst_instance u t) =
    Some (subst_instance u t').
  Proof.
    induction t using term_forall_list_ind; intros k stk t' h.
    all: cbn [abstract] in h; cbn [abstract subst_instance subst_instance_constr].
    - destruct ((k + nloc <=? n) && (n <? k + nloc + nfix)); [now apply Hcall|].
      injection h as <-. rw subst_instance_mkApps. f_equal. f_equal. rw /abstract_var. repeat destruct (_ <? _); reflexivity.
    - injection h as <-. rw subst_instance_mkApps //.
    - obind_inv. rw subst_instance_mkApps. cbn.
      apply map_option_out_map_Some in ha.
      rw map_map (map_option_out_map_All2 _ (subst_instance u) _ a) //.
      eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact ha]|].
      cbn. intros ?? [ih hx]. exact (ih _ [] _ hx).
    - injection h as <-. rw subst_instance_mkApps //.
    - obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= subst_instance_mkApps //.
    - obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= (IHt3 _ [] _ ha1) /=
        subst_instance_mkApps //.
    - obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= (IHt3 _ [] _ ha1) /=
        (IHt4 _ [] _ ha2) /= subst_instance_mkApps //.
    - obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= (IHt4 _ [] _ ha1) /=.
      exact (IHt3 _ _ _ h).
    - injection h as <-. rw subst_instance_mkApps //.
    - obind_inv. rw subst_instance_mkApps. cbn.
      apply map_option_out_map_Some in ha.
      rw map_map (map_option_out_map_All2 _ (subst_instance u) _ a) //.
      eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact ha]|].
      cbn. intros ?? [ih hx]. exact (ih _ [] _ hx).
    - obind_inv. rw subst_instance_mkApps. cbn.
      apply map_option_out_map_Some in ha.
      rw map_map (map_option_out_map_All2 _ (subst_instance u) _ a) //.
      eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact ha]|].
      cbn. intros ?? [ih hx]. exact (ih _ [] _ hx).
    - (* tCase *)
      obind_inv. destruct X as [hpars [hinds [_ hret]]].
      cbn [map_predicate pparams pindices preturn pcontext psort puinst].
      rw (map_option_out_map_All2' _ _ (subst_instance u) _ a); [list_si hpars ha|].
      cbn [obind].
      rw (map_option_out_map_All2' _ _ (subst_instance u) _ a0); [list_si hinds ha0|].
      cbn [obind]. rw (hret _ [] _ ha1) /= (IHt _ [] _ ha2) /=.
      apply map_option_out_map_Some in ha3.
      rw map_map (map_option_out_map_All2 _ (map_branch (subst_instance u) id) _ a3).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X0|exact ha3]|].
        cbn. intros br br' [[_ ihb] hb]. obind_inv. rw (ihb _ [] _ ha4) //. }
      cbn [obind]. rw subst_instance_mkApps //.
    - (* tProj *)
      obind_inv.
      rw (map_option_out_map_All2' _ _ (subst_instance u) _ a); [list_si X ha|].
      cbn [obind]. rw (IHt _ [] _ ha0) /= subst_instance_mkApps //.
    - (* tFix *)
      obind_inv. apply map_option_out_map_Some in ha.
      rw map_map length_map.
      rw (map_option_out_map_All2 _ (map_def_su (subst_instance_sort u) (subst_instance u)
                                     (subst_instance u)) _ a).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact ha]|].
        cbn. intros d d' [[iht ihb] hd]. obind_inv.
        rw (iht _ [] _ ha0) /= (ihb _ [] _ ha1) //. }
      cbn. rw subst_instance_mkApps //.
    - (* tCoFix *)
      obind_inv. apply map_option_out_map_Some in ha.
      rw map_map length_map.
      rw (map_option_out_map_All2 _ (map_def_su (subst_instance_sort u) (subst_instance u)
                                     (subst_instance u)) _ a).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact ha]|].
        cbn. intros d d' [[iht ihb] hd]. obind_inv.
        rw (iht _ [] _ ha0) /= (ihb _ [] _ ha1) //. }
      cbn. rw subst_instance_mkApps //.
    - (* tPrim *)
      destruct p as [? []]; cbn in h |- *; obind_inv; try (rw subst_instance_mkApps; reflexivity).
      destruct X as [hty [hdef hval]].
      rw (hty _ [] _ ha0) /= (hdef _ [] _ ha1) /=.
      rw (map_option_out_map_All2' _ _ (subst_instance u) _ a3); [list_si hval ha2|].
      cbn. rw subst_instance_mkApps //.
    - (* tUp *)
      obind_inv. rw (IHt _ [] _ ha) /= subst_instance_mkApps //.
    - (* tUpA *)
      obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= subst_instance_mkApps //.
    - injection h as <-. rw subst_instance_mkApps //.

  Qed.
End AbstractSI.

(** ** Induction hypotheses under universe instantiation *)

Lemma subst_instance_context_length u (Γ : context) : #|subst_instance u Γ| = #|Γ|.
Proof. rw /subst_instance /= /subst_instance_context /map_context_su length_map //. Qed.

Section IHSI.
  Context (u : Instance.t).

  Lemma subst_instance_app_spine' Δ s T args :
    map (subst_instance u) (app_spine Δ s T args) =
    app_spine (subst_instance u Δ) (subst_instance u s) (subst_instance u T)
      (map (subst_instance u) args).
  Proof.
    rw /app_spine. change (map (subst_instance u) (app_spine_tel (List.rev Δ) s T [] args))
      with (subst_instance u (app_spine_tel (List.rev Δ) s T [] args)).
    rw subst_instance_app_spine_tel. f_equal.
    rw /subst_instance /= /subst_instance_context /map_context_su map_rev //.
  Qed.

  Definition si_ih (e : ih_entry) : ih_entry :=
    {| ih_pos := e.(ih_pos); ih_def := e.(ih_def);
       ih_tele := subst_instance u e.(ih_tele); ih_sort := subst_instance_sort u e.(ih_sort);
       ih_body := subst_instance u e.(ih_body);
       ih_idx := map (subst_instance u) e.(ih_idx); ih_ysort := subst_instance_sort u e.(ih_ysort) |}.

  Lemma ih_entry_for_si npars nidx nB m q Δ sI iT args' k' sh :
    ih_entry_for npars nidx nB m q (subst_instance u Δ) (subst_instance_sort u sI)
      (subst_instance u iT) (map (subst_instance u) args')
      k' (si_shape u sh) =
    si_ih (ih_entry_for npars nidx nB m q Δ sI iT args' k' sh).
  Proof.
    rw /ih_entry_for /si_ih /si_shape /=. len. f_equal.
    - rw subst_instance_lift_context //.
    - rw subst_instance_subst subst_instance_lift. f_equal.
      change (subst_instance u (?a :: ?l)) with (subst_instance u a :: subst_instance u l).
      f_equal.
      + rw subst_instance_mkApps. f_equal.
        change (subst_instance u (app_spine ?a ?b ?c ?d)) with
          (map (subst_instance u) (app_spine a b c d)).
        rw subst_instance_app_spine' subst_instance_lift_context.
        rw subst_instance_to_extended_list subst_instance_lift_context.
        f_equal. rw subst_instance_lift //.
      + change (subst_instance u (List.rev ?l)) with (map (subst_instance u) (List.rev l)).
        rw map_rev map_map -map_skipn map_map. f_equal. apply map_ext => x.
        rw subst_instance_lift //.
    - rw -map_skipn !map_map. apply map_ext => x. rw subst_instance_lift //.
  Qed.
End IHSI.

Section IHSI2.
  Context (u : Instance.t).

  Lemma ih_entries_for_si npars nidx nB m ind' Δ sI iT args' l k' q :
    ih_entries_for npars nidx nB m ind' (subst_instance u Δ) (subst_instance_sort u sI)
      (subst_instance u iT) (map (subst_instance u) args')
      k' (map (si_shape u) l) q =
    map (si_ih u) (ih_entries_for npars nidx nB m ind' Δ sI iT args' k' l q).
  Proof.
    induction l in k', q |- *; [reflexivity|]. cbn [map ih_entries_for].
    cbn [si_shape fs_ind]. destruct (fs_ind a == ind'); [|apply IHl].
    cbn [map]. rw IHl ih_entry_for_si //.
  Qed.

  Lemma ih_entries_at_si kn npars nidx nB m q dd decl shapes l :
    ih_entries_at kn npars shapes nidx nB m q dd decl = Some l ->
    ih_entries_at kn npars (map (si_shape u) shapes) nidx nB m q dd (subst_instance u decl) =
    Some (map (si_ih u) l).
  Proof.
    rw /ih_entries_at.
    destruct (decl_body dd); [intros [= <-]; reflexivity|].
    destruct (decompose_prods (decl_type dd) sProp) as [[Δd Td] sd].
    destruct Td; try (intros [= <-]; reflexivity).
    destruct (kn == _); [|intros [= <-]; reflexivity].
    destruct (strip_prods_s #|Δd| (decl_type decl) sProp) as [[[Δ T0] sI0]|] eqn:es; [|discriminate].
    destruct (strip_up_s T0 sI0) as [T1 sI] eqn:eu.
    destruct T1; try discriminate.
    have es' := strip_prods_s_si u _ _ _ _ _ _ es.
    change (subst_instance_sort u (sProp : sort)) with (sProp : sort) in es'.
    cbn [subst_instance subst_instance_decl map_decl_su decl_type]. rw es' strip_up_s_si eu.
    cbn [subst_instance subst_instance_constr].
    destruct forallb eqn:hf; [|discriminate]. intros [= <-].
    rw forallb_map length_map. cbn [si_shape fs_ind fs_nidx]. rw hf.
    f_equal. apply ih_entries_for_si.
  Qed.

  Lemma ih_entries_from_si kn npars nidx nB brctx shapes dctx :
    forall m q l, #|brctx| = m + #|dctx| ->
    ih_entries_from kn npars shapes nidx nB brctx m dctx q = Some l ->
    ih_entries_from kn npars (map (si_shape u) shapes) nidx nB (subst_instance u brctx) m dctx q =
    Some (map (si_ih u) l).
  Proof.
    induction dctx as [|dd dctx IH]; intros m q l hm; cbn.
    - intros [= <-]. reflexivity.
    - intros h. apply obind_Some in h as [outer [ho h]].
      apply obind_Some in h as [here [hh [= <-]]].
      rw (IH (S m) q outer) //; [cbn in hm; lia|]. cbn [obind].
      rw /subst_instance /= /subst_instance_context /map_context_su nth_error_map.
      destruct (nth_error brctx m) as [d|] eqn:hd; cbn [option_map]; cycle 1.
      { apply nth_error_None in hd. cbn in hm. lia. }
      rw length_map.
      rw (ih_entries_at_si _ _ _ _ _ _ _ d _ _ hh) /=. rw map_app //.
  Qed.

  Lemma forallb_scod_si (l : list app_annot) s :
    forallb (fun a => Sort.is_propositional (aa_scod a) ==
                      Sort.is_propositional (subst_instance_sort u s)) (map (subst_instance u) l) =
    forallb (fun a => Sort.is_propositional (aa_scod a) == Sort.is_propositional s) l.
  Proof.
    induction l as [|a l IH]; cbn; [reflexivity|]. rw IH.
    change (aa_scod (subst_instance u a)) with (subst_instance_sort u (aa_scod a)).
    rw !is_propositional_subst_instance_univ //.
  Qed.

  Lemma find_ih_si k nih m k' spine idx bargs rest l q t :
    find_ih k nih m k' spine idx bargs rest l q = Some t ->
    find_ih k nih m k' (map (subst_instance u) spine) (map (subst_instance u) idx)
      (map (subst_instance u) bargs) (map (subst_instance u) rest)
      (map (si_ih u) l) q = Some (subst_instance u t).
  Proof.
    induction l in q |- *; cbn [find_ih map]; [discriminate|].
    cbn [si_ih ih_pos ih_def ih_tele ih_idx ih_sort ih_ysort].
    destruct ((ih_pos a =? m) && (ih_def a =? k')); [|apply IHl].
    destruct ((#|bargs| =? #|ih_tele a|) && _ && _ && _) eqn:hc; [|discriminate].
    move/andP: hc => [/andP [/andP [hn hidx] hsp] hba].
    rw length_map subst_instance_context_length hn !forallb_scod_si hsp hba.
    rw (_ : (map (subst_instance u) idx == _) = true); [|cbn [andb]].
    { rw (eqb_eq _ _ hidx) !map_map. apply/eqb_spec. apply map_ext => x.
      rw subst_instance_subst subst_instance_lift. f_equal.
      rw /subst_instance /subst_instance_list map_rev !map_map //. }
    intros [= <-]. f_equal. rw subst_instance_mkApps. f_equal.
    change (subst_instance u (?a ++ ?b)) with (map (subst_instance u) (a ++ b)).
    rw map_app subst_instance_app_spine' subst_instance_lift_context subst_instance_lift.
    f_equal. len. f_equal. rw !map_map. apply map_ext => x. reflexivity.
  Qed.

  Lemma branch_call_si nB nF nR nI nIs ihs k k' stk t :
    branch_call nB nF nR nI nIs ihs k k' stk = Some t ->
    branch_call nB nF nR nI nIs (map (si_ih u) ihs) k k' (map (subst_instance u) stk) =
    Some (subst_instance u t).
  Proof.
    rw /branch_call !length_map.
    set (nI' := nth k' nIs 0).
    destruct (#|stk| <=? nF + nI'); [discriminate|].
    set (fo := forallb _ (seq 0 nF)). destruct fo eqn:hfo; cbn [negb]; [|discriminate].
    rw (_ : forallb _ (seq 0 nF) = true).
    { apply forallb_forall. intros m hm.
      have := proj1 (forallb_forall _ _) hfo m hm.
      rw nth_error_map. destruct (nth_error stk m) as [a|]; cbn; [|discriminate].
      intros ea. have ea2 := eqb_eq _ _ ea.
      change (aa_arg (subst_instance u a)) with (subst_instance u (aa_arg a)).
      rw ea2. apply eqb_refl. }
    cbn [negb]. rw nth_error_map.
    destruct (nth_error stk (nF + nI')) as [r|]; cbn [option_map]; [|discriminate].
    destruct (decompose_app (aa_arg r)) as [hd bargs] eqn:hdec.
    destruct hd; try discriminate.
    have hra := decompose_app_inv hdec.
    destruct (_ && _) eqn:hrange; [|discriminate].
    intros h.
    change (aa_arg (subst_instance u r)) with (subst_instance u (aa_arg r)).
    rw hra subst_instance_mkApps. cbn [subst_instance subst_instance_constr].
    rw decompose_app_mkApps // hrange -map_skipn !firstn_map !map_map.
    have h' := find_ih_si _ _ _ _ _ _ _ _ _ _ _ h. rw !map_map map_skipn in h'. exact h'.
  Qed.

  Lemma ih_context_si brctx ihs :
    ih_context (subst_instance u brctx) (map (si_ih u) ihs) =
    subst_instance u (ih_context brctx ihs).
  Proof.
    rw /ih_context /subst_instance /= /subst_instance_context /map_context_su map_rev !map_map.
    f_equal. apply map_ext => e.
    rw nth_error_map. cbn [si_ih ih_pos].
    rw /ih_decl /ih_type /vass /map_decl_su /=.
    rw -subst_instance_it_sort_of_prod -subst_instance_it_mkProd_or_LetIn.
    destruct (nth_error brctx (ih_pos e)); reflexivity.
  Qed.
End IHSI2.

(** ** Obligations under universe instantiation *)

(** [subst_instance_case_branch_type] without its unused [wf] premise, for
    the blocks a lookup [lk] answers. *)
Lemma subst_instance_case_branch_type_lk u (ci : case_info) mdecl idecl p predctx br i cdecl :
  case_branch_type ci mdecl idecl
     (subst_instance u p)
     (map_branch (subst_instance u) id br)
     (case_motive (subst_instance u predctx) (subst_instance u p)) i cdecl =
  map_pair (subst_instance u) (subst_instance u)
  (case_branch_type ci mdecl idecl p br (case_motive predctx p) i cdecl).
Proof.
  rw /case_branch_type /case_branch_type_gen /map_pair /=.
  rw subst_instance_case_branch_context //.
  f_equal.
  rw subst_instance_mkApps.
  rw -/(subst_instance_list app_annot u _).
  f_equal.
  1:{ rw subst_instance_lift. f_equal.
      rw /case_motive subst_instance_it_mkLambda_or_LetIn /=.
      f_equal. symmetry. apply subst_instance_univ_super. }
  symmetry.
  etransitivity; [exact (subst_instance_app_spine u _ _ _ _)|].
  f_equal.
  1:{ rw subst_instance_lift_context. f_equal.
      exact (subst_instance_case_predicate_context ci mdecl idecl p u). }
  1: apply subst_instance_univ_super.
  rw subst_instance_app /=.
  f_equal.
  2:{ cbn. f_equal. f_equal. rw map_app. f_equal.
      1:{ rw !map_map_compose. apply map_ext => x. apply subst_instance_lift. }
      now rw subst_instance_to_extended_list to_extended_list_subst_instance. }
  rw /subst_instance /= /subst_instance_list !map_map_compose.
  apply map_ext => x.
  etransitivity;
    [exact (subst_instance_subst u _ (List.rev (pparams p)) #|cstr_args cdecl|)|].
  f_equal.
  1:{ rw /subst_instance /= /subst_instance_list map_rev //. }
  rw /expand_lets_k.
  etransitivity;
    [exact (subst_instance_subst u _
              (extended_subst (subst_instance_context (puinst p)
                                 (ind_params mdecl)) 0) #|cstr_args cdecl|)|].
  f_equal.
  1:{ rw subst_instance_extended_subst. do 2 f_equal.
      apply subst_instance_two_context. }
  len.
  etransitivity;
    [exact (subst_instance_lift u (subst_instance_constr (puinst p) x) _ _)|].
  f_equal. apply subst_instance_two.
Qed.

Lemma branch_obligation_si u kn mdecl idecl nfix
    shapes sh p' c cdecl br ob :
  wf_branch cdecl br ->
  branch_obligation kn mdecl idecl nfix shapes sh p' c cdecl br = Some ob ->
  branch_obligation kn mdecl idecl nfix (map (si_shape u) shapes) (si_shape u sh)
    (subst_instance u p') c cdecl (map_branch (subst_instance u) id br) = Some (si_ob u ob).
Proof.
  intros wfb.
  set (ci := {| ci_ind := sh.(fs_ind); ci_npar := 0; ci_relevance := Relevant |}).
  have hcbt := subst_instance_case_branch_type_lk u ci mdecl idecl p'
    (case_predicate_context ci mdecl idecl p') br c cdecl.
  rw subst_instance_case_predicate_context in hcbt.
  rw /branch_obligation. cbn [si_shape fs_ind fs_tele fs_rest fs_nidx fs_nfixed].
  change (motive ?a ?b) with (case_motive a b). change (sh.(fs_ind)) with (ci_ind ci).
  rw hcbt.
  destruct (case_branch_type ci mdecl idecl p' br _ c cdecl) as [brctx bty] eqn:ecbt.
  cbn [map_pair fst snd map_branch bcontext bbody id].
  change (id (bcontext br)) with (bcontext br).
  destruct (#|bcontext br| =? #|cstr_args cdecl|) eqn:hlen; [|discriminate].
  have hnB : #|bcontext br| = #|cstr_args cdecl| by now apply Nat.eqb_eq.
  have hbr : #|brctx| = #|cstr_args cdecl|.
  { have e := f_equal fst ecbt. rw case_branch_type_fst in e. cbn in e.
    rw -e case_branch_context_length //. }
  intros h. apply obind_Some in h as [ihs [hihs h]].
  apply obind_Some in h as [t [ht [= <-]]].
  rw (_ : map fs_nidx (map (si_shape u) shapes) = map fs_nidx shapes); [rw map_map //|].
  rw !subst_instance_context_length /ih_entries (ih_entries_from_si u _ _ _ _ _ _ _ 0 0 ihs) //.
  cbn [obind]. rw length_map ?subst_instance_context_length.
  have ht' := abstract_si u (#|cstr_args cdecl| + (#|fs_rest sh| + #|fs_tele sh|)) nfix #|ihs|
    (branch_call #|cstr_args cdecl| (fs_nfixed sh) #|fs_rest sh| (fs_nidx sh) (map fs_nidx shapes) ihs)
    (branch_call #|cstr_args cdecl| (fs_nfixed sh) #|fs_rest sh| (fs_nidx sh) (map fs_nidx shapes)
       (map (si_ih u) ihs))
    (fun k k' stk t h => branch_call_si u _ _ _ _ _ _ k k' stk t h) _ 0 [] t ht.
  cbn [map] in ht'. rw ht'. cbn [obind]. rw /si_ob /=. f_equal. f_equal.
  - rw ih_context_si. rw /subst_instance /= /subst_instance_context /map_context_su !map_app //.
  - rw subst_instance_lift //.
Qed.

Lemma abstract_si_list u nloc nfix l l' :
  map_option_out (map (abstract nloc nfix 0 no_call 0 []) l) = Some l' ->
  map_option_out (map (abstract nloc nfix 0 no_call 0 []) (map (subst_instance u) l)) =
  Some (map (subst_instance u) l').
Proof.
  intros h. apply map_option_out_map_Some in h.
  rw map_map. apply map_option_out_map_All2. eapply All2_impl; [exact h|].
  cbn. intros x y hx.
  exact (abstract_si u nloc nfix 0 no_call no_call
    (fun _ _ _ _ (h : no_call _ _ _ = Some _) => match h with eq_refl => I end) x 0 [] y hx).
Qed.

Lemma subst_instance_motive_return u nidx nrest t :
  subst_instance u (motive_return nidx nrest t) = motive_return nidx nrest (subst_instance u t).
Proof.
  rw /motive_return subst_instance_subst subst_instance_lift. f_equal.
  rw /subst_instance /subst_instance_list map_app !map_map //.
Qed.

Lemma def_obligations_si u kn mdecl nfix
    shapes sh obs :
  def_obligations kn mdecl nfix shapes sh = Some obs ->
  def_obligations kn mdecl nfix (map (si_shape u) shapes) (si_shape u sh) =
  Some (map (si_ob u) obs).
Proof.
  rw /def_obligations. cbn [si_shape fs_ind fs_p fs_brs fs_tele fs_rest].
  destruct (nth_error (ind_bodies mdecl) _) as [idecl|]; cbn [obind]; [|discriminate].
  destruct (match ind_kelim idecl with Some _ => true | None => false end &&
            wf_predicateb mdecl idecl (fs_p sh) && wf_branchesb idecl (fs_brs sh)) eqn:hc;
    [|discriminate].
  rw (wf_branchesb_map _ idecl) //.
  rw (_ : wf_predicateb mdecl idecl (subst_instance u (fs_p sh)) =
          wf_predicateb mdecl idecl (fs_p sh)).
  { rw /wf_predicateb /=. len. }
  rw hc. rw !subst_instance_context_length.
  intros h. apply obind_Some in h as [pars [hpars h]].
  apply obind_Some in h as [inds [hinds h]].
  cbn [subst_instance subst_instance_predicate map_predicate pparams pindices preturn pcontext psort puinst id].
  rw (abstract_si_list _ _ _ _ _ hpars) /= (abstract_si_list _ _ _ _ _ hinds) /=.
  destruct ((pars == fs_pars sh) && _ && _ && _) eqn:hk in h; [|discriminate].
  move/andP: hk => [/andP [/andP [hp hu] hn] hs].
  rw (_ : (map (subst_instance u) pars == map (subst_instance u) (fs_pars sh)) = true).
  { rw (eqb_eq _ _ hp). apply eqb_refl. }
  rw (_ : (subst_instance u (puinst (fs_p sh)) == subst_instance u (fs_u sh)) = true).
  { rw (eqb_eq _ _ hu). apply eqb_refl. }
  rw hn !is_propositional_subst_instance_univ hs /=.
  rw -subst_instance_motive_return.
  move/andP: hc => [/andP [_ hwfp] hwfb].
  rw (combine_map_r (map_branch (subst_instance u) id)).
  eapply (map_option_out_mapi_rel _ _ (fun '(a, b) => (a, map_branch (subst_instance u) id b)) _ _ 0 obs);
    [|exact h].
  intros i [cdecl br] ob hx. cbn [Nat.add].
  apply nth_error_combine_Some in hx as [hcd hbr].
  intros hb.
  have hwb : wf_branch cdecl br.
  { move/wf_branchesP: hwfb => hwfb. eapply Forall2_nth_error; eauto. }
  exact (branch_obligation_si u _ _ _ _ _ _ _ _ _ _ _ hwb hb).
Qed.

Lemma uniform_block_si u sh rest :
  uniform_block sh rest -> uniform_block (si_shape u sh) (map (si_shape u) rest).
Proof.
  intros hu. rw /uniform_block forallb_map.
  eapply All_forallb, All_impl; [eapply forallb_All; exact hu|].
  cbn. intros x h. move/andP: h => [/andP [h1 h2] h3].
  rw /si_shape /= !is_propositional_subst_instance_univ h1 (eqb_eq _ _ h2) (eqb_eq _ _ h3) !eqb_refl //.
Qed.

Theorem fix_obligations_lk_si lk mfix u obs :
  fix_obligations_lk lk mfix = Some obs ->
  fix_obligations_lk lk (subst_instance_mfix mfix u) = Some (map (si_ob u) obs).
Proof.
  rw /fix_obligations_lk /subst_instance_mfix. intros h.
  apply obind_Some in h as [shapes [hs h]].
  have hall := map_option_out_map_Some _ _ _ hs.
  rw map_map (map_option_out_map_All2 _ (si_shape u) mfix shapes).
  { eapply All2_impl; [exact hall|]. cbn. intros d sh hd. now apply def_shape_si. }
  cbn [obind]. destruct shapes as [|sh rest]; [discriminate|]. cbn [map].
  destruct forallb eqn:hf; [|discriminate].
  rw forallb_map. cbn [si_shape fs_ind fs_fixed].
  rw (_ : forallb _ rest = true).
  { eapply All_forallb, All_impl; [eapply forallb_All; exact hf|]. cbn. intros sh'.
    intros hx. move/andP: hx => [h1 h2]. rw h1 /=. rw (eqb_eq _ _ h2) eqb_refl //. }
  destruct uniform_block eqn:hu in h; [|discriminate].
  rw (uniform_block_si _ _ _ hu).
  destruct (lk _) as [mdecl|] eqn:hl; try discriminate.
  destruct recargs_prefix_ok eqn:hra in h; [|discriminate].
  change (fs_nup (si_shape u sh)) with (fs_nup sh). rw hra.
  apply obind_Some in h as [obss [hobss [= <-]]].
  rw length_map -!map_cons map_map (map_option_out_map_All2 _ (map (si_ob u)) _ obss).
  2:{ cbn [obind]. now rw concat_map. }
  apply map_option_out_map_Some in hobss.
  eapply All2_impl; [exact hobss|]. cbn. intros sh' ob' ho. rw -map_cons.
  now apply def_obligations_si.
Qed.

Theorem fix_obligations_si {cf : checker_flags} {gc : GuardChecker} {Σ : global_env} {wfΣ : wf Σ} mfix u obs :
  fix_obligations Σ mfix = Some obs ->
  fix_obligations Σ (subst_instance_mfix mfix u) = Some (map (si_ob u) obs).
Proof. exact (fix_obligations_lk_si _ mfix u obs). Qed.

(** ** The guard under universe instantiation *)

Lemma structural_fix_guard_subst_instance (Σ : global_env_ext) Γ mfix u univs :
  @fix_guard structural_guard_checker Σ Γ mfix ->
  @fix_guard structural_guard_checker (Σ.1, univs) (subst_instance u Γ) (subst_instance_mfix mfix u).
Proof.
  rw /fix_guard !structural_guard_spec /= /skeleton_accepted guard_skeleton_subst_instance_mfix.
  destruct fix_obligations_lk eqn:e; [|intros; discriminate].
  rw (fix_obligations_lk_si _ _ _ _ e) //.
Qed.
