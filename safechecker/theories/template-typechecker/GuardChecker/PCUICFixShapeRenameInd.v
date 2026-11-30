(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICReflect PCUICInductiveRenaming PCUICNamelessDef
     PCUICAnnotationSkeleton.
From MetaRocq.PCUIC Require Import PCUICInductiveRenamingFacts.
From MetaRocq.SafeChecker Require Import PCUICNestedRenamingCases.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICFixShapeSubst
     PCUICFixShapeNameless PCUICFixShapeSkeletonCheck.
Import FixShape.

(** * Recursor-shaped fixpoints under a renaming of global inductives

    The recursor-shaped guard commutes with an injective renaming [f] of
    global inductives ([nested_map_names f]), when the lookup of the target
    answers at [f kn] the renaming of the block the source answers at [kn],
    possibly followed by more bodies, with the same uniform parameters
    ([lookup_rename]): the obligations of the renamed block are the renamed
    obligations ([fix_obligations_lk_rename]).  Injectivity is needed for
    the tests on the names of inductives that decide which arguments of a
    constructor are recursive; the uniform parameters for the bodies the
    target appends to a block, which the check of the recursive arguments
    reads. *)

Set Default Goal Selector "!".

Section RenameInd.
Context (f : kername -> kername) (inj : forall x y, f x = f y -> x = y).
Local Abbreviation rn := (nested_map_names f).
Local Abbreviation rnc := (nested_map_context f).
Local Abbreviation rni := (nested_map_inductive f).
Local Abbreviation rnp := (nested_map_predicate f).
Local Abbreviation rnb := (nested_map_branch f).
Local Abbreviation rna := (nested_map_annot f).

(** ** Contexts and products *)

Lemma rnc_app Γ Δ : rnc (Γ ++ Δ) = rnc Γ ++ rnc Δ.
Proof. apply map_app. Qed.

Lemma rni_eqb ind ind' : (rni ind == rni ind') = (ind == ind').
Proof.
  destruct ind as [kn i], ind' as [kn' i']. rw /nested_map_inductive /=.
  destruct (eqb_spec (mkInd kn i) (mkInd kn' i')) as [e|ne].
  - noconf e. apply eqb_refl.
  - destruct (eqb_spec (mkInd (f kn) i) (mkInd (f kn') i')) as [e|]; [|reflexivity].
    noconf e. exfalso. apply ne. rw (inj _ _ H) //.
Qed.

Lemma rn_eqb_forward (t t' : term) : (t == t') -> (rn t == rn t').
Proof. intros h. rw (eqb_eq _ _ h). apply eqb_refl. Qed.

Lemma map_rn_eqb_forward (l l' : list term) : (l == l') -> (map rn l == map rn l').
Proof. intros h. rw (eqb_eq _ _ h). apply eqb_refl. Qed.

Lemma rnc_eqb_forward (Γ Γ' : context) : (Γ == Γ') -> (rnc Γ == rnc Γ').
Proof. intros h. rw (eqb_eq _ _ h). apply eqb_refl. Qed.

Lemma strip_up_rn t : strip_up (rn t) = rn (strip_up t).
Proof. induction t; cbn; auto. Qed.

Lemma strip_up_s_rn t s :
  strip_up_s (rn t) s = let '(T, s') := strip_up_s t s in (rn T, s').
Proof. induction t in s |- *; cbn; auto. Qed.

Lemma map_strip_up_rn l : map strip_up (map rn l) = map rn (map strip_up l).
Proof. rw !map_map. apply map_ext => x. apply strip_up_rn. Qed.

Lemma strip_lifts_rn t : strip_lifts (rn t) = rn (strip_lifts t).
Proof. induction t; cbn; auto. Qed.

Lemma map_strip_lifts_rn l : map strip_lifts (map rn l) = map rn (map strip_lifts l).
Proof. rw !map_map. apply map_ext => x. apply strip_lifts_rn. Qed.

Lemma strip_prods_rn n t Δ T :
  strip_prods n t = Some (Δ, T) -> strip_prods n (rn t) = Some (rnc Δ, rn T).
Proof.
  induction n in t, Δ, T |- *; cbn; [now intros [= <- <-]|].
  rw strip_up_rn. destruct (strip_up t) as [| | | | | na sA sB A B | | | | | | | | | | | | | nlit_ind nlit_value ] eqn:hs;
    cbn; try discriminate.
  destruct (strip_prods n B) as [[Δ' T']|] eqn:e; cbn; [|discriminate].
  intros [= <- <-]. rw (IHn _ _ _ e) /= rnc_app //.
Qed.

Lemma strip_prods_s_rn n t z Δ T z' :
  strip_prods_s n t z = Some (Δ, T, z') -> strip_prods_s n (rn t) z = Some (rnc Δ, rn T, z').
Proof.
  induction n in t, z, Δ, T, z' |- *; cbn; [now intros [= <- <- <-]|].
  rw strip_up_rn. destruct (strip_up t) as [| | | | | na sA sB A B | | | | | | | | | | | | | nlit_ind nlit_value ] eqn:hs;
    cbn; try discriminate.
  destruct (strip_prods_s n B sB) as [[[Δ' T'] z'']|] eqn:e; cbn; [|discriminate].
  intros [= <- <- <-]. rw (IHn _ _ _ _ _ e) /= rnc_app //.
Qed.

Lemma strip_lambdas_rn n t b : strip_lambdas n t = Some b -> strip_lambdas n (rn t) = Some (rn b).
Proof.
  induction n in t, b |- *; cbn; [now intros [= <-]|].
  destruct t; try discriminate. cbn. apply IHn.
Qed.

Lemma peel_lambdas_rn t : peel_lambdas (rn t) = let '(n, c) := peel_lambdas t in (n, rn c).
Proof.
  induction t; try reflexivity. cbn. rw IHt3. destruct (peel_lambdas t3); reflexivity.
Qed.

Lemma decompose_prods_rn t s :
  decompose_prods (rn t) s = let '(Δ, T, s') := decompose_prods t s in (rnc Δ, rn T, s').
Proof.
  induction t in s |- *; try reflexivity; [cbn; apply IHt| |cbn; apply IHt2]. cbn. rw IHt2.
  destruct (decompose_prods t2 sB) as [[Δ T] s']. rw rnc_app //.
Qed.

Lemma proprods_rn m t : proprods m (rn t) = proprods m t.
Proof.
  induction m in t |- *; [reflexivity|].
  induction t; try reflexivity; cbn; first [exact IHt | f_equal; apply IHm].
Qed.

Lemma relprods_rn m t : relprods m (rn t) = relprods m t.
Proof.
  induction m in t |- *; [reflexivity|].
  induction t; try reflexivity; cbn; first [exact IHt | f_equal; apply IHm].
Qed.

Lemma sorted_prods_rn b m t : sorted_prods b m (rn t) = sorted_prods b m t.
Proof. rw /sorted_prods proprods_rn relprods_rn //. Qed.

Lemma map_rn_repeat_rel n : map rn (repeat (tRel 0) n) = repeat (tRel 0) n.
Proof. induction n; cbn; congruence. Qed.

Lemma map_rn_rels l : map rn (map tRel l) = map tRel l.
Proof. rw map_map //. Qed.

Lemma lower_list_rn n l : lower_list n (map rn l) = map rn (lower_list n l).
Proof.
  rw /lower_list !map_map. apply map_ext => t. rw nested_map_names_subst map_rn_repeat_rel //.
Qed.

Lemma closedn_ctx_rnc k Γ : closedn_ctx k (rnc Γ) = closedn_ctx k Γ.
Proof.
  apply nested_map_names_context_closed. induction Γ as [|d Γ IH]; constructor; [|exact IH].
  split; [destruct (decl_body d); cbn; [intros; apply nested_map_names_closed|exact tt]
         |intros; apply nested_map_names_closed].
Qed.

Lemma decl_types_rnc Γ : map decl_type (rnc Γ) = map rn (map decl_type Γ).
Proof. rw /nested_map_context /map_context !map_map //. Qed.

(** ** Blocks related by the renaming *)

Section Agree.
Context (m m' : mutual_inductive_body) (agree : rename_mib_agree f m m').

Lemma nu_tele_rn i P :
  nu_tele m' (rename_oib f i) P = rnc (nu_tele m i P).
Proof.
  rw /nu_tele /nonuniform_params (rma_npars _ _ _ agree) (rma_params _ _ _ agree).
  rw /nested_map_context /map_context firstn_map map_app //.
Qed.

Lemma uniform_params_rn P : uniform_params m' P = rnc (uniform_params m P).
Proof.
  rw /uniform_params (rma_npars _ _ _ agree) (rma_params _ _ _ agree).
  rw /nested_map_context /map_context map_skipn //.
Qed.

Lemma indices_ok_rn ind u fp P D :
  indices_ok m ind u fp P D ->
  indices_ok m' (rni ind) u (map rn fp) P (rnc D).
Proof.
  rw /indices_ok. destruct ind as [kn i]. cbn [inductive_ind nested_map_inductive].
  destruct nth_error as [idecl|] eqn:e; [|discriminate].
  rw (rma_bodies _ _ _ agree _ _ e).
  move/andP => [/andP [hb hc] he]. rw nu_tele_rn uniform_params_rn.
  rw -rename_expand_lets_ctx closedn_ctx_rnc length_map hc.
  rw (_ : forallb _ (rnc _) = forallb (fun d => match decl_body d with None => true | Some _ => false end) (nu_tele m idecl P)).
  { rw /nested_map_context /map_context forallb_map. apply forallb_ext => d. destruct d as [? [] ? ?]; reflexivity. }
  rw hb /= -rename_inst_case_context !decl_types_rnc. now apply map_rn_eqb_forward.
Qed.

End Agree.

(** ** The lookups *)

Definition lookup_rename (lk lk' : kername -> option mutual_inductive_body) : Prop :=
  forall kn m, lk kn = Some m ->
    exists m', lk' (f kn) = Some m' /\ rename_mib_agree f m m' /\
      uniform_prefix (f kn) m' = uniform_prefix kn m.

Definition rn_shape (sh : fix_def_shape) : fix_def_shape :=
  {| fs_ind := rni sh.(fs_ind); fs_nfixed := sh.(fs_nfixed); fs_nidx := sh.(fs_nidx);
     fs_nup := sh.(fs_nup); fs_nidxT := sh.(fs_nidxT);
     fs_fixed := rnc sh.(fs_fixed);
     fs_tele := rnc sh.(fs_tele);
     fs_rest := rnc sh.(fs_rest);
     fs_B := rn sh.(fs_B); fs_sB := sh.(fs_sB);
     fs_pars := map rn sh.(fs_pars);
     fs_fpars := map rn sh.(fs_fpars); fs_u := sh.(fs_u);
     fs_core := rn sh.(fs_core); fs_score := sh.(fs_score);
     fs_ci := mk_case_info (rni sh.(fs_ci).(ci_ind)) sh.(fs_ci).(ci_npar) sh.(fs_ci).(ci_relevance);
     fs_p := rnp sh.(fs_p);
     fs_brs := map rnb sh.(fs_brs) |}.

(** The shape records the uniform parameters of its block. *)
Lemma def_shape_lk_nup lk d sh :
  def_shape_lk lk d = Some sh ->
  exists m, lk sh.(fs_ind).(inductive_mind) = Some m /\
    sh.(fs_nup) = uniform_prefix sh.(fs_ind).(inductive_mind) m.
Proof.
  rw /def_shape_lk.
  destruct (strip_prods (rarg d) (dtype d)) as [[Δ T]|]; cbn [obind]; [|discriminate].
  destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | nlit_ind nlit_value ]; try discriminate.
  destruct (strip_up_s X sA0) as [X' sA].
  destruct X' as [| | | | | | | | | | ind u args| | | | | | | | nlit_ind nlit_value ]; try discriminate.
  destruct (lk (inductive_mind ind)) as [mdecl|] eqn:el; cbn [obind]; [|discriminate].
  destruct (_ && _ && _); [|discriminate].
  destruct (strip_lambdas _ _) as [body|]; cbn [obind]; [|discriminate].
  destruct (peel_lambdas body) as [nrest core].
  destruct (strip_prods_s _ _ _) as [[[Δr B'] sB']|]; cbn [obind]; [|discriminate].
  destruct core as [| | | | | | | | | | | | ci p c brs | | | | | | nlit_ind nlit_value ]; try discriminate.
  destruct c as [i| | | | | | | | | | | | | | | | | | nlit_ind nlit_value ]; try discriminate.
  destruct (_ && _); [|discriminate]. destruct (_ && _ && _); [|discriminate].
  intros [= <-]. cbn. now exists mdecl.
Qed.

Lemma def_shape_lk_rn lk lk' d sh :
  lookup_rename lk lk' ->
  def_shape_lk lk d = Some sh ->
  def_shape_lk lk' (nested_map_def f d) = Some (rn_shape sh).
Proof.
  intros hlk. rw /def_shape_lk /nested_map_def /map_def. cbn [dtype dbody rarg].
  destruct (strip_prods (rarg d) (dtype d)) as [[Δ T]|] eqn:e; cbn [obind]; [|discriminate].
  rw (strip_prods_rn _ _ _ _ e). cbn [obind].
  rw strip_up_rn. destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | nlit_ind nlit_value ]; try discriminate.
  cbn [nested_map_names]. rw strip_up_s_rn. destruct (strip_up_s X sA0) as [X' sA] eqn:ex.
  destruct X' as [| | | | | | | | | | ind u args| | | | | | | | nlit_ind nlit_value ]; try discriminate. cbn [nested_map_names].
  destruct (lk (inductive_mind ind)) as [mdecl|] eqn:el; cbn [obind]; try discriminate.
  destruct (hlk _ _ el) as [m' [el' [ag hP]]].
  rw (_ : inductive_mind (rni ind) = f (inductive_mind ind)) // el'. cbn [obind].
  rw length_map hP (rma_npars _ _ _ ag).
  set (P := uniform_prefix (inductive_mind ind) mdecl).
  destruct ((ind_npars mdecl <=? #|args|) && _ && _) eqn:ec; [|discriminate].
  have -> : (map strip_lifts (skipn P (map rn args)) == List.rev (map tRel (seq 0 (#|args| - P)))) = true.
  { have ec' := ec. move/andP: ec' => [_ hidx]. have {}hidx := eqb_eq _ _ hidx.
    rw -map_skipn map_strip_lifts_rn hidx map_rev map_map. apply eqb_refl. }
  move/andP: ec => [/andP [-> ->] _]. cbn [andb].
  destruct (strip_lambdas (S (rarg d)) (dbody d)) as [body|] eqn:eb; cbn [obind];
    [|intros; discriminate].
  rw (strip_lambdas_rn _ _ _ eb). cbn [obind].
  rw peel_lambdas_rn.
  destruct (peel_lambdas body) as [nrest core] eqn:ep.
  destruct (strip_prods_s nrest B sB) as [[[Δr B'] sB']|] eqn:er; cbn [obind]; [|intros; discriminate].
  rw (strip_prods_s_rn _ _ _ _ _ _ er). cbn [obind].
  destruct core as [| | | | | | | | | | | | ci p c brs | | | | | | nlit_ind nlit_value ]; try (intros; discriminate).
  destruct c as [i| | | | | | | | | | | | | | | | | | nlit_ind nlit_value ]; try (intros; discriminate).
  cbn [nested_map_names ci_ind].
  destruct ((i =? nrest) && eq_inductive ci ind) eqn:eci; [|intros; discriminate].
  move/andP: (eci) => [-> hci].
  rw (_ : eq_inductive (rni ci) (rni ind) = true).
  { have := eqb_eq _ _ hci. intros ->. apply eqb_refl. }
  cbn [andb].
  destruct (_ && sorted_prods _ _ (dtype d) && indices_ok _ _ _ _ _ _) eqn:ech;
    [|intros; discriminate].
  move/andP: (ech) => [/andP [hp0 hsp] hix]. have hp := eqb_eq _ _ hp0.
  rw (firstn_map P) lower_list_rn.
  rw (_ : map (lift0 (#|args| - P)) (map rn (lower_list (#|args| - P) (firstn P args))) =
          map rn (firstn P args)).
  { rw -{2}hp !map_map. apply map_ext => x. rw nested_map_names_lift //. }
  rw eqb_refl sorted_prods_rn hsp.
  rw (_ : firstn (#|args| - P) (rnc Δ) = rnc (firstn (#|args| - P) Δ));
    [rw /nested_map_context /map_context firstn_map //|].
  have hix' := indices_ok_rn _ _ ag _ _ _ _ _ hix.
  rw hix' /=.
  intros [= <-]. rw /rn_shape /=. f_equal. f_equal.
  - rw /nested_map_context /map_context map_skipn //.
  - rw firstn_map !map_map. apply map_ext => x. rw nested_map_names_lift //.
Qed.

(** ** Abstraction of the recursive calls *)

Section AbstractRN.
  Context (nloc nfix nih : nat)
    (call call' : nat -> nat -> list app_annot -> option term).

  Hypothesis Hcall : forall k k' stk t, call k k' stk = Some t ->
    call' k k' (map rna stk) = Some (rn t).

  Lemma map_option_out_map_All2_rn {A B C D} (g : B -> option D) (h : A -> B) (j : C -> D) l l' :
    All2 (fun x y => g (h x) = Some (j y)) l l' -> map_option_out (map g (map h l)) = Some (map j l').
  Proof. intros a. rw map_map. now apply map_option_out_map_All2. Qed.

  Ltac list_rn IH ha :=
    apply map_option_out_map_Some in ha;
    eapply All2_impl; [eapply All2_All_mix_left; [exact IH|exact ha]|];
    cbn; intros ?? [ih hx]; exact (ih _ [] _ hx).

  Lemma abstract_rn t : forall k stk t',
    abstract nloc nfix nih call k stk t = Some t' ->
    abstract nloc nfix nih call' k (map rna stk) (rn t) = Some (rn t').
  Proof.
    induction t using term_forall_list_ind; intros k stk t' h.
    all: cbn [abstract] in h; cbn [abstract nested_map_names].
    - destruct ((k + nloc <=? n) && (n <? k + nloc + nfix)); [now apply Hcall|].
      injection h as <-. rw nested_map_names_mkApps. f_equal. f_equal. rw /abstract_var.
      repeat destruct (_ <? _); reflexivity.
    - injection h as <-. rw nested_map_names_mkApps //.
    - obind_inv. rw nested_map_names_mkApps. cbn.
      rw (map_option_out_map_All2_rn _ _ rn _ a); [list_rn X ha|]. reflexivity.
    - injection h as <-. rw nested_map_names_mkApps //.
    - obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= nested_map_names_mkApps //.
    - obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= (IHt3 _ [] _ ha1) /= nested_map_names_mkApps //.
    - obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= (IHt3 _ [] _ ha1) /=
        (IHt4 _ [] _ ha2) /= nested_map_names_mkApps //.
    - obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= (IHt4 _ [] _ ha1) /=.
      exact (IHt3 _ _ _ h).
    - injection h as <-. rw nested_map_names_mkApps //.
    - obind_inv. rw nested_map_names_mkApps. cbn.
      rw (map_option_out_map_All2_rn _ _ rn _ a); [list_rn X ha|]. reflexivity.
    - obind_inv. rw nested_map_names_mkApps. cbn.
      rw (map_option_out_map_All2_rn _ _ rn _ a); [list_rn X ha|]. reflexivity.
    - (* tCase *)
      obind_inv. destruct X as [hpars [hinds [_ hret]]]. cbn [pparams pindices preturn pcontext].
      rw (map_option_out_map_All2_rn _ _ rn _ a); [list_rn hpars ha|].
      cbn [obind].
      rw (map_option_out_map_All2_rn _ _ rn _ a0); [list_rn hinds ha0|].
      cbn [obind]. rw length_map (hret _ [] _ ha1) /= (IHt _ [] _ ha2) /=.
      apply map_option_out_map_Some in ha3.
      rw (map_option_out_map_All2_rn _ _ rnb _ a3).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X0|exact ha3]|].
        cbn. intros br br' [[_ ihb] hb]. obind_inv. rw length_map (ihb _ [] _ ha4) //. }
      cbn [obind]. rw nested_map_names_mkApps //.
    - (* tProj *)
      obind_inv.
      rw (map_option_out_map_All2_rn _ _ rn _ a); [list_rn X ha|].
      cbn [obind]. rw (IHt _ [] _ ha0) /= nested_map_names_mkApps //.
    - (* tFix *)
      obind_inv. apply map_option_out_map_Some in ha.
      rw length_map.
      rw (map_option_out_map_All2_rn _ _ (map_def rn rn) _ a).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact ha]|].
        cbn. intros d d' [[iht ihb] hd]. obind_inv.
        rw (iht _ [] _ ha0) /= (ihb _ [] _ ha1) //. }
      cbn. rw nested_map_names_mkApps //.
    - (* tCoFix *)
      obind_inv. apply map_option_out_map_Some in ha.
      rw length_map.
      rw (map_option_out_map_All2_rn _ _ (map_def rn rn) _ a).
      { eapply All2_impl; [eapply All2_All_mix_left; [exact X|exact ha]|].
        cbn. intros d d' [[iht ihb] hd]. obind_inv.
        rw (iht _ [] _ ha0) /= (ihb _ [] _ ha1) //. }
      cbn. rw nested_map_names_mkApps //.
    - (* tPrim *)
      destruct p as [? []]; cbn in h |- *; obind_inv; try (rw nested_map_names_mkApps; reflexivity).
      destruct X as [hty [hdef hval]].
      rw (hty _ [] _ ha0) /= (hdef _ [] _ ha1) /=.
      rw (map_option_out_map_All2_rn _ _ rn _ a3); [list_rn hval ha2|].
      cbn. rw nested_map_names_mkApps //.
    - (* tUp *)
      obind_inv. rw (IHt _ [] _ ha) /= nested_map_names_mkApps //.
    - (* tUpA *)
      obind_inv. rw (IHt1 _ [] _ ha) /= (IHt2 _ [] _ ha0) /= nested_map_names_mkApps //.
    - injection h as <-. rw nested_map_names_mkApps //.

  Qed.
End AbstractRN.

Lemma abstract_rn_list nloc nfix l l' :
  map_option_out (map (abstract nloc nfix 0 no_call 0 []) l) = Some l' ->
  map_option_out (map (abstract nloc nfix 0 no_call 0 []) (map rn l)) = Some (map rn l').
Proof.
  intros h. apply map_option_out_map_Some in h.
  rw map_map. apply map_option_out_map_All2. eapply All2_impl; [exact h|].
  cbn. intros x y hx.
  exact (abstract_rn nloc nfix 0 no_call no_call
    (fun _ _ _ _ (h : no_call _ _ _ = Some _) => match h with eq_refl => I end) x 0 [] y hx).
Qed.

(** ** Induction hypotheses *)

Definition rn_ih (e : ih_entry) : ih_entry :=
  {| ih_pos := e.(ih_pos); ih_def := e.(ih_def);
     ih_tele := rnc e.(ih_tele); ih_sort := e.(ih_sort);
     ih_body := rn e.(ih_body);
     ih_idx := map rn e.(ih_idx); ih_ysort := e.(ih_ysort) |}.

Lemma ih_entry_for_rn npars nidx nB m q Δ sI iT args' k' sh :
  ih_entry_for npars nidx nB m q (rnc Δ) sI (rn iT) (map rn args')
    k' (rn_shape sh) =
  rn_ih (ih_entry_for npars nidx nB m q Δ sI iT args' k' sh).
Proof.
  rw /ih_entry_for /rn_ih /rn_shape /= !rename_context_length. f_equal.
  - rw rename_lift_context //.
  - rw nested_map_names_subst nested_map_names_lift. f_equal. cbn [map]. f_equal.
    + rw (nested_map_names_mkApps f) rename_app_spine rename_lift_context /=.
      rw rename_to_extended_list rename_lift_context.
      rw -nested_map_names_lift //.
    + rw map_rev -map_skipn !map_map. f_equal. apply map_ext => x. rw nested_map_names_lift //.
  - rw -map_skipn !map_map. apply map_ext => x. rw nested_map_names_lift //.
Qed.

Lemma ih_entries_for_rn npars nidx nB m ind' Δ sI iT args' l k' q :
  ih_entries_for npars nidx nB m (rni ind') (rnc Δ) sI (rn iT) (map rn args')
    k' (map rn_shape l) q =
  map rn_ih (ih_entries_for npars nidx nB m ind' Δ sI iT args' k' l q).
Proof.
  induction l in k', q |- *; [reflexivity|]. cbn [map ih_entries_for].
  cbn [rn_shape fs_ind]. rw rni_eqb. destruct (fs_ind a == ind'); [|apply IHl].
  cbn [map]. rw IHl ih_entry_for_rn //.
Qed.

Lemma ih_entries_at_rn kn npars nidx nB m q dd decl shapes l :
  ih_entries_at kn npars shapes nidx nB m q dd decl = Some l ->
  ih_entries_at (f kn) npars (map rn_shape shapes) nidx nB m q (map_decl rn dd)
    (map_decl rn decl) = Some (map rn_ih l).
Proof.
  rw /ih_entries_at. cbn [map_decl decl_body decl_type].
  destruct (decl_body dd); [intros [= <-]; reflexivity|]. cbn [option_map].
  rw decompose_prods_rn.
  destruct (decompose_prods (decl_type dd) sProp) as [[Δd Td] sd].
  destruct Td; try (intros [= <-]; reflexivity). cbn [nested_map_names].
  rw (_ : inductive_mind (rni ind) = f (inductive_mind ind)) // nested_map_name_eqb //.
  destruct (kn == _); [|intros [= <-]; reflexivity].
  destruct (strip_prods_s #|Δd| (decl_type decl) sProp) as [[[Δ T0] sI0]|] eqn:es; [|discriminate].
  rw rename_context_length (strip_prods_s_rn _ _ _ _ _ _ es) strip_up_s_rn.
  destruct (strip_up_s T0 sI0) as [T1 sI].
  destruct T1; try discriminate. cbn [nested_map_names].
  destruct forallb eqn:hf; [|discriminate]. intros [= <-].
  rw forallb_map length_map.
  rw (_ : forallb _ shapes = true).
  { etransitivity; [|exact hf]. apply forallb_ext => sh. cbn [rn_shape fs_ind fs_nidx].
    have := rni_eqb (fs_ind sh) ind. cbn. intros ->. reflexivity. }
  f_equal. apply ih_entries_for_rn.
Qed.

Lemma ih_entries_from_rn kn npars nidx nB brctx shapes dctx :
  forall m q l, #|brctx| = m + #|dctx| ->
  ih_entries_from kn npars shapes nidx nB brctx m dctx q = Some l ->
  ih_entries_from (f kn) npars (map rn_shape shapes) nidx nB (rnc brctx) m (rnc dctx) q =
  Some (map rn_ih l).
Proof.
  induction dctx as [|dd dctx IH]; intros m q l hm; cbn.
  - intros [= <-]. reflexivity.
  - intros h. apply obind_Some in h as [outer [ho h]].
    apply obind_Some in h as [here [hh [= <-]]].
    change (map (map_decl rn) dctx) with (rnc dctx).
    rw (IH (S m) q outer) //; [cbn in hm; lia|]. cbn [obind].
    rw /nested_map_context /map_context nth_error_map.
    destruct (nth_error brctx m) as [d|] eqn:hd; cbn [option_map]; cycle 1.
    { apply nth_error_None in hd. cbn in hm. lia. }
    rw length_map.
    rw (ih_entries_at_rn _ _ _ _ _ _ _ d _ _ hh) /=. rw map_app //.
Qed.

Lemma forallb_scod_rn (l : list app_annot) (s : sort) :
  forallb (fun a => Sort.is_propositional (aa_scod a) == Sort.is_propositional s) (map rna l) =
  forallb (fun a => Sort.is_propositional (aa_scod a) == Sort.is_propositional s) l.
Proof. rw forallb_map //. Qed.

Lemma map_aa_arg_rn (l : list app_annot) : map aa_arg (map rna l) = map rn (map aa_arg l).
Proof. rw !map_map //. Qed.

Lemma find_ih_rn k nih m k' spine idx bargs rest l q t :
  find_ih k nih m k' spine idx bargs rest l q = Some t ->
  find_ih k nih m k' (map rna spine) (map rn idx) (map rna bargs) (map rna rest)
    (map rn_ih l) q = Some (rn t).
Proof.
  induction l in q |- *; cbn [find_ih map]; [discriminate|].
  cbn [rn_ih ih_pos ih_def ih_tele ih_idx ih_sort ih_ysort].
  destruct ((ih_pos a =? m) && (ih_def a =? k')); [|apply IHl].
  destruct ((#|bargs| =? #|ih_tele a|) && _ && _ && _) eqn:hc; [|discriminate].
  move/andP: hc => [/andP [/andP [hn hidx] hsp] hba].
  rw length_map rename_context_length hn !forallb_scod_rn hsp hba.
  rw (_ : (map rn idx == _) = true); [|cbn [andb]].
  { rw (eqb_eq _ _ hidx) !map_map. apply/eqb_spec. apply map_ext => x.
    rw nested_map_names_subst nested_map_names_lift map_rev map_map //. }
  intros [= <-]. f_equal. rw (nested_map_names_mkApps f). f_equal.
  rw map_app rename_app_spine rename_lift_context nested_map_names_lift map_aa_arg_rn //.
Qed.

Lemma branch_call_rn nB nF nR nI nIs ihs k k' stk t :
  branch_call nB nF nR nI nIs ihs k k' stk = Some t ->
  branch_call nB nF nR nI nIs (map rn_ih ihs) k k' (map rna stk) = Some (rn t).
Proof.
  rw /branch_call !length_map.
  set (nI' := nth k' nIs 0).
  destruct (#|stk| <=? nF + nI'); [discriminate|].
  set (fo := forallb _ (seq 0 nF)). destruct fo eqn:hfo; cbn [negb]; [|discriminate].
  rw (_ : forallb _ (seq 0 nF) = true).
  { apply forallb_forall. intros m hm.
    have := proj1 (forallb_forall _ _) hfo m hm.
    rw nth_error_map. destruct (nth_error stk m) as [a|]; cbn; [|discriminate].
    intros ea. exact (rn_eqb_forward _ _ ea). }
  cbn [negb]. rw nth_error_map.
  destruct (nth_error stk (nF + nI')) as [r|]; cbn [option_map]; [|discriminate].
  destruct (decompose_app (aa_arg r)) as [hd bargs] eqn:hdec.
  destruct hd; try discriminate.
  have hra := decompose_app_inv hdec.
  destruct (_ && _) eqn:hrange; [|discriminate].
  intros h.
  change (aa_arg (rna r)) with (rn (aa_arg r)).
  rw hra (nested_map_names_mkApps f). cbn [nested_map_names].
  rw decompose_app_mkApps // hrange -map_skipn !firstn_map !map_map.
  have h' := find_ih_rn _ _ _ _ _ _ _ _ _ _ _ h. rw !map_map map_skipn in h'. exact h'.
Qed.

Lemma ih_context_rn brctx ihs :
  ih_context (rnc brctx) (map rn_ih ihs) = rnc (ih_context brctx ihs).
Proof.
  rw /ih_context /nested_map_context /map_context map_rev !map_map.
  f_equal. apply map_ext => e.
  rw nth_error_map. cbn [rn_ih ih_pos].
  rw /ih_decl /ih_type /vass /map_decl /=.
  rw -/(nested_map_context f (ih_tele e)) rename_it_sort_of_prod rename_it_mkProd_or_LetIn.
  destruct (nth_error brctx (ih_pos e)); reflexivity.
Qed.


(** ** Case contexts, branch types and obligations *)

Lemma rn_motive predctx p :
  rn (motive predctx p) = motive (rnc predctx) (rnp p).
Proof. rw /motive rename_it_mkLambda_or_LetIn //. Qed.

Lemma forallb2_names_rnc {A} (P : A -> aname -> bool) L Γ :
  forallb2 (fun na d => P na d.(decl_name)) L (rnc Γ) =
  forallb2 (fun na d => P na d.(decl_name)) L Γ.
Proof. induction L in Γ |- *; destruct Γ; cbn; auto. rw IHL //. Qed.

Lemma wf_predicateb_rn m m' idecl p : rename_mib_agree f m m' ->
  wf_predicateb m' (rename_oib f idecl) (rnp p) = wf_predicateb m idecl p.
Proof.
  intros agree. rw /wf_predicateb /= length_map (rma_npars _ _ _ agree).
  rw (_ : forget_types (map_context rn (pcontext p)) = forget_types (pcontext p));
    [apply (rename_forget_types f)|].
  f_equal. destruct (forget_types (pcontext p)) as [|a L]; [reflexivity|].
  cbn [forallb2]. f_equal. apply (forallb2_names_rnc (fun na n => eqb_binder_annot na n)).
Qed.

Lemma wf_branchesb_rn idecl brs :
  wf_branchesb (rename_oib f idecl) (map rnb brs) = wf_branchesb idecl brs.
Proof.
  rw /wf_branchesb /=. generalize (ind_ctors idecl).
  induction brs; intros []; cbn; auto. rw IHbrs. f_equal.
  rw /wf_branchb /=.
  rw (_ : map decl_name (map_context rn (bcontext a)) = forget_types (bcontext a));
    [apply (rename_forget_types f)|].
  apply (forallb2_names_rnc (fun na n => eqb_binder_annot na n)).
Qed.

Lemma rn_motive_return nidx nrest t :
  rn (motive_return nidx nrest t) = motive_return nidx nrest (rn t).
Proof.
  rw /motive_return nested_map_names_subst nested_map_names_lift. f_equal.
  rw map_app !map_map //.
Qed.

Lemma combine_map_rn {A B C D} (g : A -> C) (h : B -> D) (l : list A) (l' : list B) :
  combine (map g l) (map h l') = map (fun '(a, b) => (g a, h b)) (combine l l').
Proof. induction l in l' |- *; destruct l'; cbn; auto. rw IHl //. Qed.

Lemma map_option_out_mapi_rn {A B C D} (g : nat -> A -> option B) (g' : nat -> C -> option D)
    (h : A -> C) (k : B -> D) (l : list A) n out :
  (forall i x y, g (n + i) x = Some y -> g' (n + i) (h x) = Some (k y)) ->
  map_option_out (mapi_rec g l n) = Some out ->
  map_option_out (mapi_rec g' (map h l) n) = Some (map k out).
Proof.
  induction l in n, out |- *; cbn; intros hfg.
  - intros [= <-]. reflexivity.
  - destruct (g n a) eqn:e; [|discriminate].
    destruct (map_option_out (mapi_rec g l (S n))) eqn:e'; [|discriminate].
    intros [= <-].
    have hg := hfg 0 a b. rw Nat.add_0_r in hg. rw (hg e).
    rw (IHl (S n) l0) //.
    intros i x y hf. have hh := hfg (S i) x y. rw -Nat.add_succ_comm in hh. now apply hh.
Qed.

Section Obligations.
Context (m m' : mutual_inductive_body) (agree : rename_mib_agree f m m').

Lemma branch_obligation_rn kn idecl nfix shapes sh p' c cdecl br ob :
  branch_obligation kn m idecl nfix shapes sh p' c cdecl br = Some ob ->
  branch_obligation (f kn) m' (rename_oib f idecl) nfix (map rn_shape shapes) (rn_shape sh)
    (rnp p') c (rename_cstr f cdecl) (rnb br) = Some (rename_ob f ob).
Proof.
  rw /branch_obligation. cbn [rn_shape fs_ind fs_tele fs_rest fs_nidx fs_nfixed fs_nup].
  set (ind := fs_ind sh).
  have [e1 e2] := rename_case_branch_type _ _ _ agree ind idecl p' br
    (motive (case_predicate_context ind m idecl p') p') c cdecl.
  cbn zeta in e1, e2.
  rw rn_motive (rename_case_predicate_context _ _ _ agree) in e1 e2.
  destruct (case_branch_type (rni ind) m' _ _ _ _ c _) as [brctx' bty'] eqn:ecbt'.
  destruct (case_branch_type ind m idecl p' br _ c cdecl) as [brctx bty] eqn:ecbt.
  cbn [fst snd] in e1, e2. subst brctx' bty'. clear ecbt'.
  rw (_ : bcontext (rnb br) = rnc (bcontext br)) //.
  rw (_ : cstr_args (rename_cstr f cdecl) = rnc (cstr_args cdecl)) //.
  rw !rename_context_length.
  destruct (#|bcontext br| =? #|cstr_args cdecl|) eqn:hlen; [|discriminate].
  have hnB : #|bcontext br| = #|cstr_args cdecl| by now apply Nat.eqb_eq.
  have hbr : #|brctx| = #|cstr_args cdecl|.
  { have e := f_equal fst ecbt. rw case_branch_type_fst in e. cbn in e.
    rw -e /case_branch_context /case_branch_context_gen map2_length.
    - rw /forget_types length_map /pre_case_branch_context_gen. len.
    - rw /forget_types length_map. exact hnB. }
  intros h. apply obind_Some in h as [ihs [hihs h]].
  apply obind_Some in h as [t [ht [= <-]]].
  rw (_ : map fs_nidx (map rn_shape shapes) = map fs_nidx shapes); [rw map_map //|].
  rw /ih_entries (ih_entries_from_rn _ _ _ _ _ _ _ 0 0 ihs) //.
  cbn [obind]. rw length_map.
  have ht' := abstract_rn (#|cstr_args cdecl| + (#|fs_rest sh| + #|fs_tele sh|)) nfix #|ihs|
    (branch_call #|cstr_args cdecl| (fs_nfixed sh) #|fs_rest sh| (fs_nidx sh) (map fs_nidx shapes) ihs)
    (branch_call #|cstr_args cdecl| (fs_nfixed sh) #|fs_rest sh| (fs_nidx sh) (map fs_nidx shapes)
       (map rn_ih ihs))
    (fun k k' stk t h => branch_call_rn _ _ _ _ _ _ k k' stk t h) _ 0 [] t ht.
  cbn [map] in ht'. rw ht'. cbn [obind]. rw /rename_ob /=. f_equal. f_equal.
  - rw ih_context_rn !rnc_app //.
  - rw nested_map_names_lift //.
Qed.

Lemma def_obligations_rn kn nfix shapes sh obs :
  def_obligations kn m nfix shapes sh = Some obs ->
  def_obligations (f kn) m' nfix (map rn_shape shapes) (rn_shape sh) =
  Some (map (rename_ob f) obs).
Proof.
  rw /def_obligations. cbn [rn_shape fs_ind fs_p fs_brs fs_tele fs_rest].
  destruct (nth_error (ind_bodies m) _) as [idecl|] eqn:hnth; cbn [obind]; [|discriminate].
  rw (rma_bodies _ _ _ agree _ _ hnth) /=.
  destruct (match ind_kelim idecl with Some _ => true | None => false end &&
            wf_predicateb m idecl (fs_p sh) && wf_branchesb idecl (fs_brs sh)) eqn:hc;
    [|discriminate].
  rw (wf_predicateb_rn _ _ _ _ agree) wf_branchesb_rn.
  cbn [rename_oib ind_kelim]. rw hc !rename_context_length.
  intros h. apply obind_Some in h as [pars [hpars h]].
  apply obind_Some in h as [inds [hinds h]].
  cbn [nested_map_predicate pparams pindices preturn pcontext psort puinst].
  rw (abstract_rn_list _ _ _ _ hpars) /= (abstract_rn_list _ _ _ _ hinds) /=.
  destruct ((pars == fs_pars sh) && _ && _ && _) eqn:hk in h; [|discriminate].
  move/andP: hk => [/andP [/andP [hp hu] hn] hs].
  rw (map_rn_eqb_forward _ _ hp) hu.
  rw hn hs /=. rw -rn_motive_return combine_map_rn.
  eapply (map_option_out_mapi_rn _ _ (fun '(a, b) => (rename_cstr f a, rnb b)) _ _ 0 obs);
    [|exact h].
  intros i [cdecl br] ob hb. cbn [Nat.add].
  exact (branch_obligation_rn _ _ _ _ _ _ _ _ _ _ hb).
Qed.

End Obligations.

Lemma uniform_block_rn sh rest :
  uniform_block sh rest -> uniform_block (rn_shape sh) (map rn_shape rest).
Proof.
  intros hu. rw /uniform_block forallb_map.
  eapply All_forallb, All_impl; [eapply forallb_All; exact hu|].
  cbn. intros x h. move/andP: h => [/andP [h1 h2] h3].
  rw /rn_shape /= h1 h2 (map_rn_eqb_forward _ _ h3) //.
Qed.

(** The obligations of the renamed block are the renamed obligations. *)
Theorem fix_obligations_lk_rename lk lk' mfix obs :
  lookup_rename lk lk' ->
  fix_obligations_lk lk mfix = Some obs ->
  fix_obligations_lk lk' (map (nested_map_def f) mfix) = Some (map (rename_ob f) obs).
Proof.
  intros hlk. rw /fix_obligations_lk. intros h.
  apply obind_Some in h as [shapes [hs h]].
  have hall := map_option_out_map_Some _ _ _ hs.
  rw map_map (map_option_out_map_All2 _ rn_shape mfix shapes).
  { eapply All2_impl; [exact hall|]. cbn. intros d sh hd. now apply (def_shape_lk_rn lk lk'). }
  cbn [obind]. destruct shapes as [|sh rest]; [discriminate|]. cbn [map].
  have [md [hmd hnup]] : exists md, lk (inductive_mind (fs_ind sh)) = Some md /\
      fs_nup sh = uniform_prefix (inductive_mind (fs_ind sh)) md.
  { inversion hall; subst. eapply def_shape_lk_nup; eassumption. }
  destruct forallb eqn:hf; [|discriminate].
  rw forallb_map. cbn [rn_shape fs_ind fs_fixed].
  rw (_ : forallb _ rest = true).
  { eapply All_forallb, All_impl; [eapply forallb_All; exact hf|]. cbn. intros sh'.
    intros hx. move/andP: hx => [h1 h2]. rw (eqb_eq _ _ h1) eqb_refl /=.
    exact (rnc_eqb_forward _ _ h2). }
  destruct uniform_block eqn:hu in h; [|discriminate].
  rw (uniform_block_rn _ _ hu).
  rw hmd in h.
  destruct (hlk _ _ hmd) as [md' [hmd' [agree hup]]].
  cbn [nested_map_inductive inductive_mind]. rw hmd'.
  destruct recargs_prefix_ok eqn:hra in h; [|discriminate].
  rw (_ : recargs_prefix_ok (fs_nup (rn_shape sh)) (f (inductive_mind (fs_ind sh))) md' = true).
  { cbn [rn_shape fs_nup]. rw hnup -hup. apply uniform_prefix_ok. }
  apply obind_Some in h as [obss [hobss [= <-]]].
  rw length_map -!map_cons map_map (map_option_out_map_All2 _ (map (rename_ob f)) _ obss).
  2:{ cbn [obind]. now rw concat_map. }
  apply map_option_out_map_Some in hobss.
  eapply All2_impl; [exact hobss|]. cbn. intros sh' ob' ho. rw -map_cons.
  exact (def_obligations_rn _ _ agree _ _ _ _ _ ho).
Qed.


(** ** The guard: the recursor-shaped check of the skeleton *)

Lemma nl_rn t : nl (rn t) = rn (nl t).
Proof.
  induction t using term_forall_list_ind; cbn in *;
  autorewrite with map; unfold map_def, map_def_anon, nl_predicate, nl_branch, map_decl_anon,
    map_decl, nested_map_predicate, nested_map_branch in *;
  cbn in *; autorewrite with map; solve_all; try easy.
  all: try solve [f_equal; solve_all].
  have hctx : forall Γ, onctx (fun t => nl (rn t) = rn (nl t)) Γ ->
    map (fun d => map_decl_anon nl (map_decl rn d)) Γ = map (fun d => map_decl rn (map_decl_anon nl d)) Γ.
  { intros Γ h. eapply All_map_eq. eapply All_impl; [exact h|].
    intros [na [bo|] ty s] [hty hb]; cbn in *; rw /map_decl_anon /map_decl /=; congruence. }
  f_equal.
  - f_equal; try solve [solve_all]. exact (hctx _ a1).
  - solve_all.
  - eapply All_map_eq. eapply All_impl; [exact X0|]. intros br [hc hbb]. cbn.
    f_equal; [|exact hbb]. rw !map_map. exact (hctx _ hc).
Qed.

Lemma nlctx_rnc Γ : nlctx (rnc Γ) = rnc (nlctx Γ).
Proof.
  rw /nlctx /nested_map_context /map_context !map_map. apply map_ext => d.
  rw /map_decl_anon /map_decl /=. destruct d as [na [b|] ty s]; cbn; rw !nl_rn //.
Qed.

Lemma rsc_rnc Γ : recursive_skeleton_context (rnc Γ) = rnc (recursive_skeleton_context Γ).
Proof.
  rw /recursive_skeleton_context /map_context_su /nested_map_context /map_context !map_map.
  apply map_ext => d. rw /map_decl_su /map_decl /=.
  destruct d as [na [b|] ty s]; cbn; rw !nested_map_names_skeleton //.
Qed.

Definition skel_mib (m : mutual_inductive_body) := nl_mutual_inductive_body (guard_block_skeleton m).
Definition skel_oib (b : one_inductive_body) := nl_one_inductive_body (guard_inductive_skeleton b).

Lemma skel_oib_rn b : skel_oib (rename_oib f b) = rename_oib f (skel_oib b).
Proof.
  rw /skel_oib /rename_oib /nl_one_inductive_body /guard_inductive_skeleton /=.
  rw rsc_rnc nlctx_rnc nested_map_names_skeleton nl_rn. f_equal.
  - rw !map_map. apply map_ext => c.
    rw /nl_constructor_body /guard_constructor_skeleton /rename_cstr /=.
    rw rsc_rnc nlctx_rnc nested_map_names_skeleton nl_rn !map_map. f_equal.
    apply map_ext => x. rw nested_map_names_skeleton nl_rn //.
  - rw !map_map. apply map_ext => pr.
    rw /nl_projection_body /guard_projection_skeleton /rename_proj /=.
    rw nested_map_names_skeleton nl_rn //.
Qed.

Lemma skel_mib_agree m m' : rename_mib_agree f m m' -> rename_mib_agree f (skel_mib m) (skel_mib m').
Proof.
  intros [hf hn hnr hp hu hv hb]. split; cbn; auto.
  - rw hp rsc_rnc. exact (nlctx_rnc _).
  - intros i b. rw !nth_error_map.
    destruct (nth_error (ind_bodies m) i) as [b0|] eqn:e; cbn; [|discriminate].
    intros [= <-]. rw (hb _ _ e) /=. f_equal. exact (skel_oib_rn b0).
Qed.

Lemma guard_skeleton_def_rn d :
  guard_skeleton_def (nested_map_def f d) = nested_map_def f (guard_skeleton_def d).
Proof.
  rw /guard_skeleton_def /skeleton_def /nested_map_def /map_def_anon /map_def_su /map_def /=.
  rw !nested_map_names_skeleton !nl_rn //.
Qed.

Lemma skeleton_lookup_rename Σ Σ' :
  rename_inductives_agree f Σ Σ' ->
  lookup_rename (skeleton_lookup_ind Σ) (skeleton_lookup_ind Σ').
Proof.
  intros [_ agree hup] kn md. rw /skeleton_lookup_ind /lookup_ind.
  destruct (lookup_env Σ kn) as [[|m]|] eqn:hl; cbn; try discriminate.
  intros [= <-].
  destruct (ra_lookup_inductive _ _ _ agree _ _ hl) as [m' [hl' hag]].
  exists (skel_mib m'). rw hl' /=. split; [reflexivity|]. split.
  - exact (skel_mib_agree _ _ hag).
  - rw /skel_mib !uniform_prefix_nl !uniform_prefix_skel. exact (hup _ _ _ hl hl').
Qed.

Theorem skeleton_accepted_rename Σ Σ' mfix :
  rename_inductives_agree f Σ Σ' ->
  skeleton_accepted Σ mfix -> skeleton_accepted Σ' (map (nested_map_def f) mfix).
Proof.
  intros hag. rw /skeleton_accepted map_map.
  rw (map_ext _ _ _ guard_skeleton_def_rn) -map_map.
  destruct fix_obligations_lk as [obs|] eqn:e; [|discriminate]. intros _.
  have h := fix_obligations_lk_rename _ _ _ _ (skeleton_lookup_rename _ _ hag) e.
  rw !map_map in h.
  change guard_skeleton_def with (fun d => map_def_anon nl nl (skeleton_def d)).
  rw h //.
Qed.

Theorem fix_obligations_rename Σ Σ' mfix obs :
  rename_inductives_agree f Σ Σ' ->
  fix_obligations Σ mfix = Some obs ->
  fix_obligations Σ' (map (nested_map_def f) mfix) = Some (map (rename_ob f) obs).
Proof.
  intros [_ agree hup]. apply fix_obligations_lk_rename.
  intros kn m. rw /lookup_ind.
  destruct (lookup_env Σ kn) as [[|m0]|] eqn:hl; try discriminate. intros [= <-].
  destruct (ra_lookup_inductive _ _ _ agree _ _ hl) as [m' [hl' hag]].
  exists m'. rw hl'. split; [reflexivity|]. split; [exact hag|]. exact (hup _ _ _ hl hl').
Qed.

End RenameInd.
