(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICCases PCUICNamelessDef
     PCUICLiftSubst PCUICTyping PCUICSigmaCalculus PCUICInstDef PCUICRenameDef
     PCUICClosed PCUICClosedTyp PCUICInstConv PCUICGuardCorrectSpec PCUICGuardSpecification
     PCUICGlobalEnv PCUICClosedConv PCUICOnFreeVars PCUICOnFreeVarsConv PCUICRenameConv
     PCUICUnivSubst PCUICTactics PCUICAnnotationSkeleton PCUICFixObligationSubst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShapeNameless PCUICFixShape
     PCUICFixShapeSubst PCUICFixShapeSkeleton PCUICGuardCorrectProofs PCUICStructuralGuard.
Import FixShape.

(** * Recursor-shaped fixpoints under instantiation

    The obligations of an instantiated block are the instantiated
    obligations, so the guard is stable under instantiation and renaming. *)

Set Default Goal Selector "!".

Lemma strip_up_inst σ t : strip_up (inst σ t) = strip_up (inst σ (strip_up t)).
Proof. induction t in σ |- *; cbn; auto. Qed.

Lemma strip_up_s_inst σ t s :
  strip_up_s (inst σ t) s = let '(T, s') := strip_up_s t s in strip_up_s (inst σ T) s'.
Proof. induction t in σ, s |- *; cbn; auto. Qed.

Lemma map_strip_up_inst τ l :
  map strip_up (map (inst τ) l) = map strip_up (map (inst τ) (map strip_up l)).
Proof. rw !map_map. apply map_ext => x. apply strip_up_inst. Qed.

Lemma strip_lifts_inst σ t : strip_lifts (inst σ t) = strip_lifts (inst σ (strip_lifts t)).
Proof. induction t in σ |- *; cbn; auto. Qed.

Lemma map_strip_lifts_inst τ l :
  map strip_lifts (map (inst τ) l) = map strip_lifts (map (inst τ) (map strip_lifts l)).
Proof. rw !map_map. apply map_ext => x. apply strip_lifts_inst. Qed.

Lemma strip_prods_inst n σ t Δ T :
  strip_prods n t = Some (Δ, T) ->
  strip_prods n (inst σ t) = Some (inst_context σ Δ, inst (up n σ) T).
Proof.
  induction n in σ, t, Δ, T |- *; cbn.
  - intros [= <- <-]. rw (inst_ext _ _ (up_0 σ) t) //.
  - rw strip_up_inst. destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate. cbn [inst strip_up].
    destruct (strip_prods n B) as [[Δ' T']|] eqn:e; cbn [obind]; [|discriminate].
    intros [= <- <-]. rw (IHn _ _ _ _ e). cbn [obind]. f_equal. f_equal.
    + rw inst_app_context /app_context. f_equal.
      rw /inst_context fold_context_k_tip /map_decl /= (inst_ext _ _ (Upn_0 σ) A) //.
    + rw inst_up_up Nat.add_1_r //.
Qed.

Lemma strip_prods_length n t Δ T : strip_prods n t = Some (Δ, T) -> #|Δ| = n.
Proof.
  induction n in t, Δ, T |- *; cbn; [now intros [= <- _]|].
  destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate. cbn.
  destruct (strip_prods n B) as [[Δ' T']|] eqn:e; cbn; [|discriminate].
  intros [= <- _]. rw length_app (IHn _ _ _ e) /=. lia.
Qed.

Lemma strip_lambdas_inst n σ t b :
  strip_lambdas n t = Some b -> strip_lambdas n (inst σ t) = Some (inst (up n σ) b).
Proof.
  induction n in σ, t, b |- *; cbn.
  - intros [= <-]. rw (inst_ext _ _ (up_0 σ) t) //.
  - destruct t; try discriminate. cbn [inst strip_lambdas]. intros h.
    rw (IHn _ _ _ h) inst_up_up Nat.add_1_r //.
Qed.

Lemma peel_lambdas_inst σ t n ci p c brs :
  peel_lambdas t = (n, tCase ci p c brs) ->
  peel_lambdas (inst σ t) = (n, inst (up n σ) (tCase ci p c brs)).
Proof.
  induction t in σ, n |- *; cbn [peel_lambdas]; try (intros [= <- ?]; discriminate).
  - intros h. destruct (peel_lambdas t3) as [n' c'] eqn:e in h. injection h as <- ->.
    cbn [inst peel_lambdas]. rw (IHt3 _ _ e). f_equal.
    transitivity ((tCase ci p c brs).[up (S n') σ]); [|reflexivity].
    exact (inst_ext _ _ (fun j => eq_trans (up_up _ _ _ j) (f_equal (fun k => up k σ j) (Nat.add_1_r n'))) _).
  - intros [= <- <- <- <-].
    transitivity (0, (tCase indn p0 t brs0).[σ]); [reflexivity|].
    subst. f_equal. exact (inst_ext _ _ (fun j => eq_sym (up_0 σ j)) _).
Qed.

Lemma up_up_lt a b s i : i < a + b -> up a (up b s) i = tRel i.
Proof.
  intros h. rw /up. destruct (Nat.leb_spec a i); [|reflexivity].
  rw /up. destruct (Nat.leb_spec b (i - a)); [lia|]. cbn. f_equal. lia.
Qed.

Lemma inst_context_skipn σ k Γ :
  k <= #|Γ| -> inst_context σ (skipn k Γ) = skipn k (inst_context σ Γ).
Proof.
  intros hk. rw -{2}(firstn_skipn k Γ).
  change (firstn k Γ ++ skipn k Γ) with (skipn k Γ ,,, firstn k Γ).
  rw inst_app_context /app_context skipn_app. len.
  rw (@skipn_all2 _ k (inst_context _ (firstn k Γ))); [len; rw ?length_firstn; apply Nat.le_min_l|].
  len. rw ?length_firstn. replace (k - Nat.min k #|Γ|) with 0 by lia.
  rw skipn_0 //.
Qed.

Lemma inst_predicate_ext s s' (p : predicate term) :
  s ≐1 s' -> inst_predicate s p = inst_predicate s' p.
Proof.
  intros h. apply map_predicate_shift_eq_spec; auto.
  1-2: apply map_ext => x; apply inst_ext, h.
  apply inst_ext, up_ext, h.
Qed.

Lemma inst_branch_ext s s' (br : branch term) :
  s ≐1 s' -> inst_branch s br = inst_branch s' br.
Proof. intros h. apply map_branch_shift_eq_spec, inst_ext, up_ext, h. Qed.

Lemma strip_prods_s_inst n σ t z Δ T z' :
  strip_prods_s n t z = Some (Δ, T, z') ->
  strip_prods_s n (inst σ t) z = Some (inst_context σ Δ, inst (up n σ) T, z').
Proof.
  induction n in σ, t, z, Δ, T, z' |- *; cbn.
  - intros [= <- <- <-]. rw (inst_ext _ _ (up_0 σ) t) //.
  - rw strip_up_inst. destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate. cbn [inst strip_up].
    destruct (strip_prods_s n B sB) as [[[Δ' T'] z'']|] eqn:e; cbn [obind]; [|discriminate].
    intros [= <- <- <-]. rw (IHn _ _ _ _ _ _ e). cbn [obind]. f_equal. f_equal. f_equal.
    + rw inst_app_context /app_context. f_equal.
      rw /inst_context fold_context_k_tip /map_decl /= (inst_ext _ _ (Upn_0 σ) A) //.
    + rw inst_up_up Nat.add_1_r //.
Qed.

Lemma strip_prods_s_length n t z Δ T z' : strip_prods_s n t z = Some (Δ, T, z') -> #|Δ| = n.
Proof.
  induction n in t, z, Δ, T, z' |- *; cbn; [now intros [= <- _ _]|].
  destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate. cbn.
  destruct (strip_prods_s n B sB) as [[[Δ' T'] z'']|] eqn:e; cbn; [|discriminate].
  intros [= <- _ _]. rw length_app (IHn _ _ _ _ _ e) /=. lia.
Qed.

Lemma inst_context_ext_pw s s' Γ : s ≐1 s' -> inst_context s Γ = inst_context s' Γ.
Proof.
  intros h. rw /inst_context. apply fold_context_k_ext => i t.
  apply inst_ext. intros j. rw -(@up_Upn i s j) -(@up_Upn i s' j). apply up_ext, h.
Qed.

Lemma to_extended_list_lift_context n k Γ :
  to_extended_list (lift_context n k Γ) = to_extended_list Γ.
Proof. rw /to_extended_list /to_extended_list_k /lift_context reln_fold //. Qed.

Lemma to_extended_list_inst_context s Γ :
  to_extended_list (inst_context s Γ) = to_extended_list Γ.
Proof. rw /to_extended_list /to_extended_list_k /inst_context reln_fold //. Qed.

Lemma inst_lift_up a k g t : inst (up (a + k) g) (lift a k t) = lift a k (inst (up k g) t).
Proof.
  rw (inst_ext _ _ (@up_Upn (a + k) g)) (inst_ext _ _ (@up_Upn k g)). apply inst_lift.
Qed.

(** ** The shape of an instantiated definition *)

Lemma proprods_inst σ m t : proprods m t -> proprods m (inst σ t).
Proof.
  induction m in σ, t |- *; [reflexivity|]. cbn [proprods]. rw strip_up_inst.
  destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  cbn [inst strip_up]. move/andP => [-> h]. exact (IHm _ _ h).
Qed.

Lemma relprods_inst σ m t : relprods m t -> relprods m (inst σ t).
Proof.
  induction m in σ, t |- *; [reflexivity|]. cbn [relprods]. rw strip_up_inst.
  destruct (strip_up t) as [| | | | | na sA sB A B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  cbn [inst strip_up]. move/andP => [-> h]. exact (IHm _ _ h).
Qed.

Lemma sorted_prods_inst σ b m t : sorted_prods b m t -> sorted_prods b m (inst σ t).
Proof. rw /sorted_prods. destruct b; [apply proprods_inst|apply relprods_inst]. Qed.

Lemma lower_list_lift n l : lower_list n (map (lift0 n) l) = l.
Proof.
  rw /lower_list map_map. rw -{2}(map_id l). apply map_ext => t.
  apply simpl_subst_k. rw repeat_length //.
Qed.

Lemma inst_lift0_up n r σ t : inst (up (n + r) σ) (lift0 n t) = lift0 n (inst (up r σ) t).
Proof.
  rw (inst_ext (up (n + r) σ) (up n (up r σ)) (fun i => eq_sym (up_up n r σ i)) (lift0 n t)). have h := inst_lift_up n 0 (up r σ) t.
  rw Nat.add_0_r in h. rw h (inst_ext _ _ (up_0 _)) //.
Qed.

Lemma firstn_inst_context σ n Γ : n <= #|Γ| ->
  firstn n (inst_context σ Γ) = inst_context (up (#|Γ| - n) σ) (firstn n Γ).
Proof.
  intros hn. rw -{1}(firstn_skipn n Γ).
  change (firstn n Γ ++ skipn n Γ) with (skipn n Γ ,,, firstn n Γ).
  rw inst_app_context /app_context length_skipn firstn_app_left //.
  len. rw length_firstn. lia.
Qed.

(** The types of an instantiated context are determined by its types. *)
Lemma types_inst τ Γ Γ' : map decl_type Γ = map decl_type Γ' ->
  map decl_type (inst_context τ Γ) = map decl_type (inst_context τ Γ').
Proof.
  induction Γ as [|a Γ IH] in Γ' |- *; destruct Γ' as [|c Γ']; intros h; cbn [map] in h;
    try discriminate; [reflexivity|].
  injection h as h1 h2. have hl : #|Γ| = #|Γ'| by rw -(length_map decl_type Γ) h2 length_map.
  rw (inst_context_snoc τ Γ a) (inst_context_snoc τ Γ' c). cbn [snoc map map_decl decl_type].
  rw h1 hl (IH _ h2) //.
Qed.

Lemma indices_ok_inst τ mdecl ind u fp P D :
  indices_ok mdecl ind u fp P D -> indices_ok mdecl ind u (map (inst τ) fp) P (inst_context τ D).
Proof.
  rw /indices_ok. destruct nth_error as [idecl|]; [|discriminate].
  move/andP => [/andP [hb hc] he0]. have he := eqb_eq _ _ he0. rw hb length_map hc /=.
  rw (types_inst _ _ _ he) /inst_case_context inst_context_subst List.length_rev.
  rw (inst_closedn_ctx _ _ _
        (_ : closedn_ctx #|fp| (subst_instance u (expand_lets_ctx (uniform_params mdecl P)
                                                    (nu_tele mdecl idecl P))))).
  { rw closedn_subst_instance_context //. }
  rw map_rev. apply eqb_refl.
Qed.

(** The parameters under [Δ_fixed] of an instantiated definition. *)
Lemma lower_list_inst n r σ npars args :
  map (lift0 n) (lower_list n (firstn npars args)) = firstn npars args ->
  lower_list n (firstn npars (map (inst (up (n + r) σ)) args)) =
    map (inst (up r σ)) (lower_list n (firstn npars args)) /\
  map (lift0 n) (lower_list n (firstn npars (map (inst (up (n + r) σ)) args))) =
    firstn npars (map (inst (up (n + r) σ)) args).
Proof.
  intros hp.
  have e : firstn npars (map (inst (up (n + r) σ)) args) =
           map (lift0 n) (map (inst (up r σ)) (lower_list n (firstn npars args))).
  { rw firstn_map -{1}hp !map_map. apply map_ext => t. apply inst_lift0_up. }
  rw e lower_list_lift //.
Qed.

Definition inst_shape σ (n : nat) (sh : fix_def_shape) : fix_def_shape :=
  let k := #|sh.(fs_tele)| in
  {| fs_ind := sh.(fs_ind); fs_nfixed := sh.(fs_nfixed); fs_nidx := sh.(fs_nidx);
     fs_nup := sh.(fs_nup); fs_nidxT := sh.(fs_nidxT);
     fs_fixed := inst_context σ sh.(fs_fixed);
     fs_tele := inst_context σ sh.(fs_tele);
     fs_rest := inst_context (up k σ) sh.(fs_rest);
     fs_B := inst (up k σ) sh.(fs_B); fs_sB := sh.(fs_sB);
     fs_pars := map (inst (up (#|sh.(fs_rest)| + k) σ)) sh.(fs_pars);
     fs_fpars := map (inst (up sh.(fs_nfixed) σ)) sh.(fs_fpars); fs_u := sh.(fs_u);
     fs_core := inst (up (#|sh.(fs_rest)| + k) σ) sh.(fs_core); fs_score := sh.(fs_score);
     fs_ci := sh.(fs_ci);
     fs_p := inst_predicate (up (#|sh.(fs_rest)| + k + n) σ) sh.(fs_p);
     fs_brs := map (inst_branch (up (#|sh.(fs_rest)| + k + n) σ)) sh.(fs_brs) |}.

Lemma def_shape_tele lk d sh : def_shape_lk lk d = Some sh -> #|sh.(fs_tele)| = S d.(rarg).
Proof.
  rw /def_shape_lk. destruct strip_prods as [[Δ T]|] eqn:e; cbn [obind]; [|discriminate].
  apply strip_prods_length in e.
  intros h. rw /obind in h.
  repeat (match type of h with context [match ?x with _ => _ end] => destruct x end;
          try discriminate h).
  injection h as <-. cbn. lia.
Qed.

Lemma def_shape_inst lk n σ d sh :
  def_shape_lk lk d = Some sh ->
  def_shape_lk lk (map_def (inst σ) (inst (up n σ)) d) = Some (inst_shape σ n sh).
Proof.
  intros h. have htele := def_shape_tele _ _ _ h. move: h htele.
  rw /def_shape_lk /map_def. cbn [dtype dbody rarg].
  destruct (strip_prods (rarg d) (dtype d)) as [[Δ T]|] eqn:e; cbn [obind]; [|intros; discriminate].
  have hlen := strip_prods_length _ _ _ _ e.
  rw (strip_prods_inst _ σ _ _ _ e). cbn [obind].
  rw strip_up_inst. destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try (intros; discriminate).
  cbn [inst strip_up]. rw strip_up_s_inst. destruct (strip_up_s X sA0) as [X' sA] eqn:ex.
  destruct X' as [| | | | | | | | | | ind ui args| | | | | | | | nlit_ind nlit_value | ]; try (intros; discriminate). cbn [inst strip_up_s].
  destruct (lk (inductive_mind ind)) as [mdecl|]; cbn [obind]; try (intros; discriminate).
  rw length_map.
  set (P := uniform_prefix (inductive_mind ind) mdecl).
  destruct ((ind_npars mdecl <=? #|args|) && _ && _) eqn:ec; [|intros; discriminate].
  have -> : (map strip_lifts (skipn P (map (inst (up (rarg d) σ)) args)) ==
             List.rev (map tRel (seq 0 (#|args| - P)))) = true.
  { have ec' := ec. move/andP: ec' => [/andP [_ hle] hidx].
    have {}hidx := eqb_eq _ _ hidx.
    have hm : map (fun x => strip_lifts (tRel x).[up (rarg d) σ]) (seq 0 (#|args| - P)) =
              map tRel (seq 0 (#|args| - P)).
    { apply map_ext_in => i hi. apply in_seq in hi. cbn. rw up_lt; [|reflexivity].
      move/Nat.leb_le: hle. lia. }
    rw -map_skipn map_strip_lifts_inst hidx !map_rev !map_map hm. apply eqb_refl. }
  have hle2 : #|args| - P <= rarg d.
  { move/andP: (ec) => [/andP [_ h] _]. now apply Nat.leb_le. }
  move/andP: ec => [/andP [-> ->] _]. cbn [andb].
  destruct (strip_lambdas (S (rarg d)) (dbody d)) as [body|] eqn:eb; cbn [obind]; [|intros; discriminate].
  rw (strip_lambdas_inst _ (up n σ) _ _ eb). cbn [obind].
  destruct (peel_lambdas body) as [nrest core] eqn:ep.
  destruct (strip_prods_s nrest B sB) as [[[Δr B'] sB']|] eqn:er; cbn [obind]; [|intros; discriminate].
  have hr := strip_prods_s_length _ _ _ _ _ _ er.
  destruct core as [| | | | | | | | | | | | ci p c brs | | | | | | nlit_ind nlit_value | ]; try (intros; discriminate).
  destruct c as [i| | | | | | | | | | | | | | | | | | nlit_ind nlit_value | ]; try (intros; discriminate).
  destruct ((i =? nrest) && (ci_ind ci == ind)) eqn:eci; [|intros; discriminate].
  rw (peel_lambdas_inst _ _ _ _ _ _ _ ep). cbn [obind].
  rw (strip_prods_s_inst _ _ _ _ _ _ _ er). cbn [obind inst].
  move/andP: (eci) => [/Nat.eqb_eq ei _]. rw up_up_lt; [lia|].
  rw eci.
  destruct (_ && sorted_prods _ _ (dtype d) && indices_ok _ _ _ _ _ _) eqn:ech; [|intros; discriminate].
  move/andP: (ech) => [/andP [hp0 hsp] hix]. have hpl := eqb_eq _ _ hp0.
  have [hl1 hl2] := lower_list_inst _ (rarg d - (#|args| - P)) σ _ _ hpl.
  rw (_ : #|args| - P + (rarg d - (#|args| - P)) = rarg d) in hl1 hl2;
    [lia|].
  rw hl2 eqb_refl (sorted_prods_inst _ _ _ _ hsp) /=.
  rw (_ : indices_ok mdecl ind ui _ P (firstn (#|args| - P) (inst_context σ Δ)) = true).
  { rw hl1 firstn_inst_context; [lia|]. rw hlen. now apply indices_ok_inst. }
  cbn [andb].
  intros [= <-] _. f_equal. rw /inst_shape /=. len. rw hlen hr.
  f_equal.
  - rw inst_context_skipn; [lia|]. reflexivity.
  - rw inst_context_snoc hlen /snoc /map_decl /vass /=. do 3 f_equal. apply map_ext => x. apply inst_ext, up_Upn.
  - apply inst_context_ext_pw. intros j. rw (up_up _ _ _ j) //.
  - rw inst_up_up //.
  - rw firstn_map !map_map. apply map_ext => x.
    rw (inst_ext (up (nrest + S (rarg d)) σ) (up (S nrest + 0) (up (rarg d) σ))).
    { intros j. rw (up_up _ _ _ j). f_equal. lia. }
    rw inst_lift_up (inst_ext _ _ (up_0 _)) //.
  - exact hl1.
  - rw inst_up_up. apply inst_ext. intros j. rw !(up_up _ _ _ j); f_equal; lia.
  - apply inst_predicate_ext. intros j. rw !(up_up _ _ _ j); f_equal; lia.
  - apply map_ext => br. apply inst_branch_ext. intros j. rw !(up_up _ _ _ j); f_equal; lia.
Qed.

(** ** Induction hypotheses under instantiation *)

Lemma up_up_eq a b c s : b + c = a -> up a s ≐1 up b (up c s).
Proof. intros h i. rw (up_up b c s i) h //. Qed.

Lemma inst_subst0_up f S t : inst f (subst S 0 t) = subst (map (inst f) S) 0 (inst (up #|S| f) t).
Proof.
  have h := inst_subst f S 0 t.
  rw (inst_ext _ _ (Upn_0 f)) in h. rw h. f_equal.
  apply inst_ext. intros i. rw Upn_0 up_Upn //.
Qed.

Lemma up_lt_up a b s i : i < a + b -> up a (up b s) i = tRel i.
Proof.
  intros h. rw /up. destruct (Nat.leb_spec a i); [|reflexivity].
  rw /up. destruct (Nat.leb_spec b (i - a)); [lia|]. cbn. f_equal. lia.
Qed.

Definition inst_ih s (e : ih_entry) : ih_entry :=
  {| ih_pos := e.(ih_pos); ih_def := e.(ih_def);
     ih_tele := inst_context s e.(ih_tele); ih_sort := e.(ih_sort);
     ih_body := inst (up #|e.(ih_tele)| s) e.(ih_body);
     ih_idx := map (inst (up #|e.(ih_tele)| s)) e.(ih_idx); ih_ysort := e.(ih_ysort) |}.

Lemma ih_entry_for_inst npars nidx nB m q Δ sI iT args' k' sh σ T nF n :
  m < nB -> #|sh.(fs_tele)| = 1 + sh.(fs_nidx) + nF -> T = 1 + nidx + nF ->
  sh.(fs_nidx) + npars = #|args'| ->
  let sm := up (nB - S m + T) σ in
  ih_entry_for npars nidx nB m q (inst_context sm Δ) sI
    (inst (up #|Δ| sm) iT) (map (inst (up #|Δ| sm)) args') k'
    (inst_shape σ n sh) =
  inst_ih (up (T + nB + q) σ) (ih_entry_for npars nidx nB m q Δ sI iT args' k' sh).
Proof.
  intros hm htele hT hidx sm.
  rw /ih_entry_for /inst_ih /inst_shape /=. len. f_equal.
  - (* the telescope *)
    rw (inst_context_ext_pw (up (T + nB + q) σ) (up ((m + 1 + q) + 0) sm)) .
    { apply up_up_eq. lia. }
    rw inst_context_lift (inst_context_ext_pw _ _ _ (up_0 sm)) //.
  - (* the body *)
    set (f := up #|Δ| (up (T + nB + q) σ)).
    rw inst_subst0_up. cbn [map]. len.
    f_equal.
    + f_equal.
      * (* the recursive argument applied to its arguments *)
        rw inst_mkApps. cbn [inst]. rw /f up_lt_up; [lia|]. f_equal.
        symmetry. rw inst_app_spine. len.
        set (N := #|Δ| + q + m + 1).
        have hf : f ≐1 up (N + 0) sm.
        { intros j. rw /f /sm !(up_up _ _ _ j). f_equal. lia. }
        f_equal.
        -- rw (inst_context_ext_pw _ _ _ hf) inst_context_lift (inst_context_ext_pw _ _ _ (up_0 sm)) //.
        -- rw (inst_ext (⇑^#|Δ| f) (up (N + #|Δ|) sm)).
           { intros j. rw -up_Upn /f /sm !(up_up _ _ _ j). f_equal. lia. }
           apply inst_lift_up.
        -- rw (_ : map (inst f) (to_extended_list (lift_context (m + 1 + q) 0 Δ)) =
                  to_extended_list (lift_context (m + 1 + q) 0 Δ)).
           { have e := inst_to_extended_list (up (T + nB + q) σ) (lift_context (m + 1 + q) 0 Δ).
             len in e. etransitivity; [|exact e]. apply map_ext => x. apply inst_ext. intros j. rw /f up_Upn //. }
           rw !to_extended_list_lift_context to_extended_list_inst_context //.
      * (* the indices *)
        rw map_rev !map_map skipn_map map_map. f_equal. apply map_ext => x.
        rw (inst_ext f (up ((m + 1 + q) + #|Δ|) sm)).
        { intros j. rw /f /sm !(up_up _ _ _ j). f_equal. lia. }
        now rw inst_lift_up.
    + len.
      rw (inst_ext (up _ f)
                   (up ((#|Δ| + q + nB + 1 + nidx) + S (fs_nidx sh)) (up nF σ))).
      { intros j. rw /f !(up_up _ _ _ j). f_equal. cbn [length]. rw List.length_rev length_map length_skipn. lia. }
      rw inst_lift_up. f_equal. apply inst_ext. intros j. rw (up_up _ _ _ j) htele. f_equal; lia.
  - (* the indices *)
    rw !map_map skipn_map map_map. apply map_ext => x.
    rw (inst_ext (up #|Δ| (up (T + nB + q) σ)) (up ((m + 1 + q) + #|Δ|) sm)).
    { intros j. rw /sm !(up_up _ _ _ j). f_equal. lia. }
    now rw inst_lift_up.
Qed.

Definition inst_ihs σ (base : nat) (ihs : list ih_entry) (q : nat) : list ih_entry :=
  mapi_rec (fun q' e => inst_ih (up (base + q') σ) e) ihs q.

Lemma ih_entries_for_inst npars nidx nB m ind' Δ sI iT args' σ T nF n l k' q :
  m < nB -> T = 1 + nidx + nF ->
  All (fun sh => #|sh.(fs_tele)| = 1 + sh.(fs_nidx) + nF /\
                 (sh.(fs_ind) = ind' -> sh.(fs_nidx) + npars = #|args'|)) l ->
  let sm := up (nB - S m + T) σ in
  ih_entries_for npars nidx nB m ind' (inst_context sm Δ) sI
    (inst (up #|Δ| sm) iT) (map (inst (up #|Δ| sm)) args') k'
    (map (inst_shape σ n) l) q =
  inst_ihs σ (T + nB) (ih_entries_for npars nidx nB m ind' Δ sI iT args' k' l q) q.
Proof.
  intros hm hT hall sm.
  induction hall in k', q |- *; [reflexivity|].
  destruct p as [htele hidx]. cbn [map ih_entries_for].
  cbn [fs_ind inst_shape].
  destruct (fs_ind x == ind') eqn:e.
  - cbn [mapi_rec inst_ihs]. rw /inst_ihs /= in IHhall. rw IHhall. f_equal.
    rw (ih_entry_for_inst _ _ _ _ _ _ _ _ _ _ _ σ T nF n) //.
    apply hidx. now apply/eqb_spec.
  - rw IHhall //.
Qed.

Lemma inst_ihs_length σ base l q : #|inst_ihs σ base l q| = #|l|.
Proof. rw /inst_ihs. induction l in q |- *; cbn; auto. rw IHl //. Qed.

Lemma inst_ihs_app σ base l l' q :
  inst_ihs σ base (l ++ l') q = inst_ihs σ base l q ++ inst_ihs σ base l' (q + #|l|).
Proof. rw /inst_ihs mapi_rec_app Nat.add_comm //. Qed.

Lemma ih_entries_at_inst kn npars nidx nB m q dd decl l σ T nF n shapes :
  m < nB -> T = 1 + nidx + nF ->
  All (fun sh => #|sh.(fs_tele)| = 1 + sh.(fs_nidx) + nF) shapes ->
  ih_entries_at kn npars shapes nidx nB m q dd decl = Some l ->
  ih_entries_at kn npars (map (inst_shape σ n) shapes) nidx nB m q dd
    (map_decl (inst (up (nB - S m + T) σ)) decl) = Some (inst_ihs σ (T + nB) l q).
Proof.
  intros hm hT htele. rw /ih_entries_at.
  destruct (decl_body dd); [intros [= <-]; reflexivity|].
  destruct (decompose_prods (decl_type dd) sProp) as [[Δd Td] sd].
  destruct Td; try (intros [= <-]; reflexivity).
  destruct (kn == _); [|intros [= <-]; reflexivity].
  destruct (strip_prods_s #|Δd| (decl_type decl) sProp) as [[[Δ T0] sI0]|] eqn:es; [|discriminate].
  destruct (strip_up_s T0 sI0) as [T1 sI] eqn:eu.
  destruct T1; try discriminate.
  have hlen := strip_prods_s_length _ _ _ _ _ _ es.
  cbn [map_decl decl_type]. rw (strip_prods_s_inst _ _ _ _ _ _ _ es) strip_up_s_inst eu.
  cbn [inst strip_up_s].
  destruct forallb eqn:hf; [|discriminate]. intros [= <-].
  rw forallb_map length_map.
  cbn [inst_shape fs_ind fs_nidx]. rw hf.
  f_equal. rw -hlen. apply (ih_entries_for_inst _ _ _ _ _ _ _ _ _ _ _ nF); auto.
  eapply forallb_All in hf. eapply All_impl; [eapply All_mix; [exact htele|exact hf]|].
  cbn. intros sh [ht hi]. split; auto. intros he. move: hi. rw he eqb_refl.
  now move/Nat.eqb_eq.
Qed.

Lemma ih_entries_from_inst kn npars nidx nB brctx σ T nF n shapes dctx :
  T = 1 + nidx + nF -> #|brctx| = nB ->
  All (fun sh => #|sh.(fs_tele)| = 1 + sh.(fs_nidx) + nF) shapes ->
  forall m q l, m + #|dctx| = nB ->
  ih_entries_from kn npars shapes nidx nB brctx m dctx q = Some l ->
  ih_entries_from kn npars (map (inst_shape σ n) shapes) nidx nB
    (inst_context (up T σ) brctx) m dctx q = Some (inst_ihs σ (T + nB) l q).
Proof.
  intros hT hB htele. induction dctx as [|dd dctx IH]; intros m q l hm; cbn.
  - intros [= <-]. reflexivity.
  - intros h. apply obind_Some in h as [outer [ho h]].
    apply obind_Some in h as [here [hh [= <-]]].
    rw (IH (S m) q outer); [cbn in hm; lia|exact ho|]. cbn [obind].
    rw nth_error_inst_context.
    destruct (nth_error brctx m) as [d|] eqn:hd; cbn [option_map]; cycle 1.
    { apply nth_error_None in hd. cbn in hm. lia. }
    rw inst_ihs_length.
    rw (_ : map_decl (inst (up (#|brctx| - S m) (up T σ))) d =
            map_decl (inst (up (nB - S m + T) σ)) d).
    { apply map_decl_ext => t. apply inst_ext. intros j. rw (up_up _ _ _ j) hB //. }
    have hm2 : m < nB by (cbn in hm; lia).
    have h2 := ih_entries_at_inst _ _ _ _ _ _ _ _ _ σ T nF n shapes hm2 hT htele hh.
    rw h2.
    cbn [obind]. rw inst_ihs_app //.
Qed.

(** ** Recursive calls under instantiation *)

Definition inst_annots σ (l : list app_annot) := map (map_annot_shift inst up σ) l.

Lemma find_ih_inst σ base k nih m k' spine idx bargs rest l q t :
  q + #|l| <= nih ->
  find_ih k nih m k' spine idx bargs rest l q = Some t ->
  find_ih k nih m k' (inst_annots (up (k + base + nih) σ) spine)
    (map (inst (up (k + base + nih) σ)) idx) (inst_annots (up (k + base + nih) σ) bargs)
    (inst_annots (up (k + base + nih) σ) rest) (inst_ihs σ base l q) q =
  Some (inst (up (k + base + nih) σ) t).
Proof.
  induction l in q |- *; cbn [find_ih]; [discriminate|].
  intros hq. rw /inst_ihs. cbn [mapi_rec find_ih inst_ih ih_pos ih_def ih_tele ih_idx ih_sort ih_ysort].
  destruct ((ih_pos a =? m) && (ih_def a =? k')) eqn:e.
  - destruct ((#|bargs| =? #|ih_tele a|) && _ && _ && _) eqn:hc; [|discriminate].
    move/andP: hc => [/andP [/andP [hn hidx] hsp] hba].
    rw /inst_annots length_map inst_context_length hn !forallb_map.
    cbn [map_annot_shift aa_scod]. rw hsp hba.
    rw (_ : (map (inst (up (k + base + nih) σ)) idx == _) = true); [|cbn [andb]].
    { rw (eqb_eq _ _ hidx) !map_map. apply/eqb_spec. apply map_ext => x.
      rw inst_subst0_up map_rev !map_map. cbn [map_annot_shift aa_arg]. f_equal.
      rw List.length_rev length_map (proj1 (Nat.eqb_eq _ _) hn).
      rw (inst_ext (up #|ih_tele a| (up (k + base + nih) σ))
                   (up ((k + nih - q) + #|ih_tele a|) (up (base + q) σ))).
      { intros j. rw !(up_up _ _ _ j). f_equal. cbn in hq. lia. }
      rw inst_lift_up //. }
    intros [= <-]. f_equal. rw inst_mkApps. cbn [inst ih_tele ih_sort ih_body].
    rw up_lt; [cbn in hq; lia|]. f_equal.
    rw map_app inst_app_spine. f_equal. len. f_equal.
    + symmetry.
      rw (inst_context_ext_pw _ (up ((k + nih - q) + 0) (up (base + q) σ))).
      { intros j. rw !(up_up _ _ _ j). f_equal. cbn in hq. lia. }
      rw inst_context_lift (inst_context_ext_pw _ _ _ (up_0 _)) //.
    + symmetry.
      rw (inst_ext (⇑^#|ih_tele a| (up (k + base + nih) σ))
                   (up ((k + nih - q) + #|ih_tele a|) (up (base + q) σ))).
      { intros j. rw -up_Upn !(up_up _ _ _ j). f_equal. cbn in hq. lia. }
      rw inst_lift_up //.
    + rw !map_map. apply map_ext => x. reflexivity.
  - intros h. cbn in hq. apply (IHl (S q)); [lia|exact h].
Qed.

Lemma branch_call_inst σ nB nF nR nI nIs T ihs k k' stk t :
  T = 1 + nI + nF + nR ->
  branch_call nB nF nR nI nIs ihs k k' stk = Some t ->
  branch_call nB nF nR nI nIs (inst_ihs σ (nB + T) ihs 0) k k'
    (inst_annots (up (k + (nB + T) + #|ihs|) σ) stk) =
  Some (inst (up (k + (nB + T) + #|ihs|) σ) t).
Proof.
  intros hT. set (τ := up (k + (nB + T) + #|ihs|) σ).
  rw /branch_call inst_ihs_length /inst_annots length_map.
  set (nI' := nth k' nIs 0).
  destruct (#|stk| <=? nF + nI') eqn:hs; [discriminate|].
  set (fo := forallb _ (seq 0 nF)). destruct fo eqn:hfo; cbn [negb]; [|discriminate].
  rw (_ : forallb _ (seq 0 nF) = true).
  { apply forallb_forall. intros m hm. apply in_seq in hm.
    have := proj1 (forallb_forall _ _) hfo m (proj2 (in_seq _ _ _) hm).
    rw nth_error_map. destruct (nth_error stk m) as [a|]; cbn; [|discriminate].
    intros ea. have ea2 := eqb_eq _ _ ea. rw ea2 /τ /=. rw up_lt; [lia|]. apply eqb_refl. }
  cbn [negb]. rw nth_error_map.
  destruct (nth_error stk (nF + nI')) as [r|] eqn:hr; cbn [option_map]; [|discriminate].
  destruct (decompose_app (aa_arg r)) as [hd bargs] eqn:hdec.
  destruct hd; try discriminate.
  have hra := decompose_app_inv hdec.
  destruct ((k + #|ihs| <=? n) && (n <? k + #|ihs| + nB)) eqn:hrange; [|discriminate].
  intros h. cbn [map_annot_shift aa_arg]. rw hra inst_mkApps. cbn [inst].
  rw /τ up_lt.
  { move/andP: hrange => [_ /Nat.ltb_lt]. lia. }
  rw decompose_app_mkApps // hrange.
  rw -map_skipn !firstn_map !map_map.
  have h' := find_ih_inst σ (nB + T) k #|ihs| _ _ _ _ _ _ ihs 0 t ltac:(lia) h.
  rw /inst_annots map_skipn map_map in h'. exact h'.
Qed.

(** ** The context of the induction hypotheses *)

Lemma inst_context_rev r L :
  inst_context r (List.rev L) = List.rev (mapi (fun i => map_decl (inst (up i r))) L).
Proof.
  rw -(List.rev_involutive (inst_context r (List.rev L))) inst_context_telescope
    List.rev_involutive //.
Qed.

Lemma ih_context_inst σ base T brctx ihs :
  ih_context (inst_context (up T σ) brctx) (inst_ihs σ base ihs 0) =
  inst_context (up base σ) (ih_context brctx ihs).
Proof.
  rw /ih_context inst_context_rev. f_equal.
  change (inst_ihs σ base ihs 0) with (mapi (fun q e => inst_ih (up (base + q) σ) e) ihs).
  rw map_mapi mapi_map. apply mapi_ext => q e.
  have hs : up q (up base σ) ≐1 up (base + q) σ.
  { symmetry. apply up_up_eq. lia. }
  rw nth_error_inst_context. cbn [inst_ih ih_pos].
  rw /ih_decl /ih_type /vass /map_decl /=.
  rw it_sort_of_prod_inst inst_it_mkProd_or_LetIn.
  rw (inst_context_ext_pw _ _ _ hs). f_equal.
  - destruct (nth_error brctx (ih_pos e)); reflexivity.
  - f_equal. apply inst_ext. intros j. rw -up_Upn. apply up_ext. intros i. symmetry. apply hs.
Qed.

(** ** Obligations under instantiation *)

Lemma case_branch_type_bcontext ind mdecl idecl p br br' ptm c cdecl :
  bcontext br = bcontext br' ->
  case_branch_type ind mdecl idecl p br ptm c cdecl = case_branch_type ind mdecl idecl p br' ptm c cdecl.
Proof. intros e. rw /case_branch_type e //. Qed.

Lemma inst_context_app3 σ A B C :
  inst_context σ (A ++ B ++ C) =
  inst_context (up (#|B| + #|C|) σ) A ++ inst_context (up #|C| σ) B ++ inst_context σ C.
Proof.
  change (A ++ B ++ C) with ((C ,,, B) ,,, A).
  rw !inst_app_context /app_context. len.
Qed.

Lemma inst_context_app_up σ A B :
  inst_context σ (A ++ B) = inst_context (up #|B| σ) A ++ inst_context σ B.
Proof.
  change (A ++ B) with (B ,,, A).
  rw inst_app_context /app_context. len.
Qed.

(** ** Closed blocks

    The instantiation of a branch type only needs the inductive block it is
    computed from to be closed, which [wf] gives for a declared block; the
    lemmas of [PCUICInstConv.v] are restated for any closed block, so that
    they apply to the blocks a lookup [lk] answers. *)

Record closed_block (mdecl : mutual_inductive_body) : Prop :=
  { cb_npars : ind_npars mdecl = context_assumptions mdecl.(ind_params);
    cb_closed : closed_inductive_decl mdecl }.

(** The lookup answers closed blocks only. *)
Definition closed_lookup (lk : kername -> option mutual_inductive_body) : Prop :=
  forall kn mdecl, lk kn = Some mdecl -> closed_block mdecl.

Lemma lookup_env_In Σ kn d : lookup_env Σ kn = Some d -> In (kn, d) Σ.(declarations).
Proof.
  rw /lookup_env. induction (declarations Σ) as [|[kn' d'] decls IH]; cbn; [discriminate|].
  destruct (eqb_spec kn kn') as [->|].
  - intros [= ->]. now left.
  - intros h. right. now apply IH.
Qed.

Lemma closed_lookup_ind {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) {wfΣ : wf Σ} :
  closed_lookup (lookup_ind Σ).
Proof.
  intros kn mdecl. rw /lookup_ind. destruct (lookup_env Σ kn) as [[|m]|] eqn:e; try discriminate.
  intros [= <-]. have d : declared_minductive Σ kn m.
  { unfold declared_minductive. now apply lookup_env_In. }
  split; [exact (declared_minductive_ind_npars d)|exact (declared_minductive_closed d)].
Qed.

(** The skeleton of a closed block is closed. *)
Lemma closed_block_skeleton mdecl : closed_block mdecl -> closed_block (guard_block_skeleton mdecl).
Proof.
  intros [hn hc]. split.
  - cbn. rw context_assumptions_recursive_skeleton //.
  - move: hc. rw /closed_inductive_decl. move/andP => [hp hb]. apply/andP. split.
    { cbn. now apply closedn_ctx_recursive_skeleton. }
    cbn. rw forallb_map. eapply forallb_impl; [|exact hb]. intros idecl _ hi.
    move: hi. rw /closed_inductive_body. cbn. rw length_recursive_skeleton_context.
    move/andP => [/andP [/andP [ht hi] hcs] hps].
    rw closedn_annotation_skeleton // closedn_ctx_recursive_skeleton //= !forallb_map.
    apply/andP; split.
    + eapply forallb_impl; [|exact hcs]. intros cd _ hcd. move: hcd.
      rw /closed_constructor_body /=. rw length_recursive_skeleton_context.
      move/andP => [/andP [ha hix] hty].
      rw closedn_ctx_recursive_skeleton // closedn_annotation_skeleton // andb_true_r /= forallb_map length_recursive_skeleton_context.
      eapply forallb_impl; [|exact hix]. intros t _. apply closedn_annotation_skeleton.
    + eapply forallb_impl; [|exact hps]. intros pd _. apply closedn_annotation_skeleton.
Qed.

Lemma closed_block_nl mdecl : closed_block mdecl -> closed_block (nl_mutual_inductive_body mdecl).
Proof.
  intros [hn hc]. split.
  - cbn. rw context_assumptions_nlctx //.
  - move: hc. rw /closed_inductive_decl /closed_inductive_body /closed_constructor_body /=.
    rw closedn_ctx_nlctx !forallb_map. move/andP => [hp hb]. rw hp /=.
    eapply forallb_impl; [|exact hb]. intros idecl _.
    rw !nlctx_length closedn_nl closedn_ctx_nlctx !forallb_map.
    move/andP => [/andP [/andP [ht hi] hcs] hps]. rw ht hi /=. apply/andP; split.
    + eapply forallb_impl; [|exact hcs]. intros cd _.
      rw !nlctx_length closedn_ctx_nlctx closedn_nl forallb_map.
      erewrite forallb_ext; [exact id|]. intros t. first [apply closedn_nl|symmetry; apply closedn_nl].
    + erewrite forallb_ext; [exact hps|]. intros t. first [apply closedn_nl|symmetry; apply closedn_nl].
Qed.

Lemma closed_lookup_skeleton {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) {wfΣ : wf Σ} :
  closed_lookup (skeleton_lookup_ind Σ).
Proof.
  intros kn m. rw /skeleton_lookup_ind. destruct (lookup_ind Σ kn) as [m0|] eqn:e; cbn; [|discriminate].
  intros [= <-]. apply closed_block_nl, closed_block_skeleton. exact (closed_lookup_ind Σ _ _ e).
Qed.

Section ClosedBlock.
  Context {mdecl idecl cdecl} (hb : closed_block mdecl) (i c : nat)
    (hi : nth_error mdecl.(ind_bodies) i = Some idecl)
    (hc : nth_error idecl.(ind_ctors) c = Some cdecl).

  Lemma closed_block_body : closed_inductive_body mdecl idecl.
  Proof.
    have cl := cb_closed _ hb. move/andP: cl => [_ cli].
    solve_all. eapply nth_error_all in cli; eauto. now simpl in cli.
  Qed.

  Lemma closed_block_params : closed_ctx mdecl.(ind_params).
  Proof. have cl := cb_closed _ hb. now move/andP: cl => []. Qed.

  Lemma closed_block_pars_indices : closed_ctx (ind_params mdecl ,,, ind_indices idecl).
  Proof.
    have clpars := closed_block_params. have hbody := closed_block_body.
    move/andP: hbody => [] /andP [] clind clbodies.
    move/andP: clind => [] _ indpars.
    now rw closedn_ctx_app clpars indpars.
  Qed.

  Lemma closed_block_ctor : closed_constructor_body mdecl cdecl.
  Proof.
    have hbody := closed_block_body.
    move/andP: hbody => [/andP [_ hctors] _].
    solve_all. eapply nth_error_all in hctors; eauto. now simpl in hctors.
  Qed.

  Lemma closedn_ctx_cstr_branch_context_cl ind :
    closedn_ctx (context_assumptions (ind_params mdecl)) (cstr_branch_context ind mdecl cdecl).
  Proof.
    rw /cstr_branch_context.
    apply (closedn_ctx_expand_lets 0).
    rw closedn_ctx_app closed_block_params /=.
    have h := closed_block_ctor. now move/andP: h => [/andP [hargs _] _].
  Qed.

  Lemma inst_case_predicate_context_cl {ind f p} :
    wf_predicate mdecl idecl p ->
    inst_context f (case_predicate_context ind mdecl idecl p) =
    case_predicate_context ind mdecl idecl (inst_predicate f p).
  Proof.
    intros wfp.
    unfold case_predicate_context. simpl.
    unfold id. unfold case_predicate_context_gen.
    rw /inst_context.
    rw -map2_set_binder_name_fold //.
    - len. len.
      now rw -(wf_predicate_length_pcontext wfp).
    - f_equal. rw -/(inst_context f _).
      rw /pre_case_predicate_context_gen /inst_case_context.
      rw /ind_predicate_context /= !subst_instance_cons !subst_context_snoc inst_context_snoc.
      rw inst_context_subst map_rev. f_equal.
      * rw /map_decl /=. f_equal.
        len. rw inst_closedn_ctx //.
        epose proof (closedn_ctx_expand_lets 0 (ind_params mdecl) (ind_indices idecl)
        closed_block_pars_indices).
        simpl in H.
        rw closedn_subst_instance_context.
        rw (wf_predicate_length_pars wfp).
        now rw (cb_npars _ hb).
      * rw /map_decl /= /subst_decl /map_decl /=.
        f_equal. len. rw -map_rev.
        f_equal.
        rw !map_map_compose. apply map_ext_in => x hx.
        rw !subst_inst inst_assoc.
        eapply (inst_ext_closed _ _ (context_assumptions (ind_params mdecl) + #|ind_indices idecl|)).
        + intros y hy.
          rw Upn_compose subst_consn_compose. sigma.
          rw Upn_subst_consn_lt; len.
          { rw ?(wf_predicate_length_pars wfp).
            rw (cb_npars _ hb). lia. }
          rw Upn_subst_consn_lt //; len.
          { rw ?(wf_predicate_length_pars wfp).
            rw (cb_npars _ hb). lia. }
        + rw closedn_subst_instance.
          move: (closedn_to_extended_list
                   (smash_context [] (ind_params mdecl),,,
                    expand_lets_ctx (ind_params mdecl) (ind_indices idecl))) => /forallb_All hall.
          eapply All_In in hall; [|exact hx].
          destruct hall as [hclx].
          relativize (_ + _); [exact hclx|]. now len.
  Qed.

  Lemma inst_case_branch_context_cl {ind f p bctx} :
    #|bctx| = #|cstr_args cdecl| ->
    #|pparams p| = context_assumptions (ind_params mdecl) ->
    inst_context f (case_branch_context ind mdecl p bctx cdecl) =
    case_branch_context ind mdecl (inst_predicate f p) bctx
      (inst_constructor_body mdecl f cdecl).
  Proof.
    intros hlen hlen'.
    unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
    rw inst_context_set_binder_name; len => //. f_equal.
    rw inst_inst_case_context_wf.
    { rw test_context_k_closed_on_free_vars_ctx.
      rw -closedn_ctx_on_free_vars hlen'.
      apply closedn_ctx_cstr_branch_context_cl. }
    f_equal. f_equal.
    rw inst_closed_constructor_body //.
    apply closed_block_ctor.
  Qed.

  Lemma inst_case_branch_type_cl f (ci : case_info) p br :
    wf_predicate mdecl idecl p ->
    wf_branch cdecl br ->
    let pctx := case_predicate_context ci mdecl idecl p in
    let ptm := case_motive pctx p in
    let p' := inst_predicate f p in
    let pctx' := case_predicate_context ci mdecl idecl p' in
    let ptm' := case_motive pctx' p' in
    case_branch_type ci mdecl idecl
       (inst_predicate f p)
       (inst_branch f br)
       ptm' c (inst_constructor_body mdecl f cdecl) =
    map_pair (inst_context f) (inst (up #|bcontext br| f))
    (case_branch_type ci mdecl idecl p br ptm c cdecl).
  Proof.
    intros wfp wfb pctx ptm p' pctx' ptm'.
    rw /case_branch_type /case_branch_type_gen /map_pair /=.
    rw inst_case_branch_context_cl //.
    - len. apply (wf_branch_length wfb).
    - rw -(cb_npars _ hb).
      apply (wf_predicate_length_pars wfp).
    - rw (wf_branch_length wfb) inst_mkApps inst_app_spine /=.
      f_equal. f_equal.
      * rw /ptm' /ptm /case_motive lift_it_mkLambda_or_LetIn.
        rw lift_it_mkLambda_or_LetIn inst_it_mkLambda_or_LetIn. len.
        rw /pctx' /p' -(inst_case_predicate_context_cl wfp) //.
        rw /pctx /=.
        epose proof (inst_context_lift f #|cstr_args cdecl| 0) as H.
        rw Nat.add_0_r in H. setoid_rewrite (up_0 f) in H. rw -H.
        f_equal. len.
        rw case_predicate_context_length //.
        cbn. rw !up_Upn -Upn_Upn.
        rw (Nat.add_comm #|pcontext p| #|cstr_args cdecl|) inst_lift //.
      * f_equal.
        + len.
          rw -/(case_predicate_context ci mdecl idecl (inst_predicate f p))
            -(inst_case_predicate_context_cl wfp) //.
          epose proof (inst_context_lift f #|cstr_args cdecl| 0) as H.
          rw Nat.add_0_r in H. setoid_rewrite (up_0 f) in H. now rw -H.
        + rw map_app /=. len. f_equal.
          ++ rw !map_map_compose /id.
            have hcl := closed_block_ctor. move/andP: hcl => [/andP [_ hcli] _].
            generalize hcli.
            apply forallb_map_spec => t clt.
            rw !up_Upn.
            rw /expand_lets /expand_lets_k.
            rw -inst_subst_instance. len.
            rw inst_subst map_rev List.length_rev. f_equal.
            rw (wf_predicate_length_pars wfp) (cb_npars _ hb).
            replace (t@[puinst p].[fun x : nat =>
                       ((⇑^(#|ind_params mdecl| + #|cstr_args cdecl|) f) x)@[puinst p]])
              with (t@[puinst p]).
            2:{ symmetry. etransitivity.
                { eapply inst_ext. intros x. rw -(Upn_subst_instance _ _ _ _).
                  reflexivity. }
                rw inst_closed ?closedn_subst_instance //. }
            rw -Upn_Upn inst_closed //.
            rw -(context_assumptions_subst_instance (puinst p) (ind_params mdecl))
               -(subst_instance_length (puinst p) (ind_params mdecl))
               -/(expand_lets_k (ind_params mdecl)@[puinst p] #|cstr_args cdecl|
                    t@[puinst p]).
            epose proof (closedn_expand_lets_eq 0 (ind_params mdecl)@[puinst p]
                           #|cstr_args cdecl| t@[puinst p]) as He.
            forward He.
            { rw closedn_subst_instance_context.
              apply closed_block_params. }
            rw Nat.add_0_l in He. rw He closedn_subst_instance. len.
            rw Nat.add_comm //.
          ++ unfold id. f_equal. f_equal.
            rw map_app !map_map_compose. len. f_equal.
            { apply map_ext => x. rw up_Upn. now sigma. }
            rw up_Upn inst_to_extended_list.
            now rw /to_extended_list /to_extended_list_k reln_fold.
  Qed.
End ClosedBlock.

Lemma branch_obligation_inst kn mdecl idecl nfix shapes sh p' c cdecl br ob σ nF :
  closed_block mdecl ->
  nth_error mdecl.(ind_bodies) sh.(fs_ind).(inductive_ind) = Some idecl ->
  nth_error idecl.(ind_ctors) c = Some cdecl ->
  wf_predicate mdecl idecl p' -> wf_branch cdecl br ->
  #|sh.(fs_tele)| = 1 + sh.(fs_nidx) + nF -> sh.(fs_nfixed) = nF ->
  All (fun sh => #|fs_tele sh| = 1 + fs_nidx sh + nF) shapes ->
  branch_obligation kn mdecl idecl nfix shapes sh p' c cdecl br = Some ob ->
  branch_obligation kn mdecl idecl nfix (map (inst_shape σ nfix) shapes)
    (inst_shape σ nfix sh) (inst_predicate (up (#|sh.(fs_rest)| + #|sh.(fs_tele)|) σ) p') c cdecl
    (inst_branch (up (#|sh.(fs_rest)| + #|sh.(fs_tele)| + nfix) σ) br) = Some (inst_ob σ ob).
Proof.
  intros hb hi hcd wfp wfb htele hnf hall.
  set (T := #|sh.(fs_rest)| + #|sh.(fs_tele)|).
  set (ci := {| ci_ind := sh.(fs_ind); ci_npar := 0; ci_relevance := Relevant |}).
  have hcbt := inst_case_branch_type_cl hb _ c hi hcd (up T σ) ci p' br wfp wfb.
  cbn zeta in hcbt.
  rw (inst_closed_constructor_body _ _ _ (closed_block_ctor hb _ c hi hcd)) in hcbt.
  rw /branch_obligation. cbn [inst_shape fs_ind fs_tele fs_rest fs_nidx fs_nfixed].
  rw !inst_context_length.
  rw (case_branch_type_bcontext _ _ _ _ (inst_branch (up (T + nfix) σ) br)
        (inst_branch (up T σ) br)) //.
  change (motive ?a ?b) with (case_motive a b). change (sh.(fs_ind)) with (ci_ind ci).
  rw hcbt.
  destruct (case_branch_type ci mdecl idecl p' br _ c cdecl) as [brctx bty] eqn:ecbt.
  cbn [map_pair fst snd]. cbn [inst_branch map_branch_shift bcontext bbody].
  destruct (#|bcontext br| =? #|cstr_args cdecl|) eqn:hlen; [|discriminate].
  have hnB : #|bcontext br| = #|cstr_args cdecl| by now apply Nat.eqb_eq.
  have hbr : #|brctx| = #|cstr_args cdecl|.
  { have e := f_equal fst ecbt. rw case_branch_type_fst in e. cbn in e.
    rw -e case_branch_context_length //. }
  intros h. apply obind_Some in h as [ihs [hihs h]].
  apply obind_Some in h as [t [ht [= <-]]].
  rw /ih_entries. rw (ih_entries_from_inst _ _ _ _ _ σ T nF nfix _ _ _ hbr hall 0 0 ihs);
    [rw /T htele; lia|lia|exact hihs|]. cbn [obind].
  rw inst_ihs_length.
  have hcall := branch_call_inst σ #|cstr_args cdecl| nF #|fs_rest sh| (fs_nidx sh)
    (map fs_nidx shapes) T ihs.
  have ht' := abstract_inst (#|cstr_args cdecl| + T) nfix #|ihs|
    (branch_call #|cstr_args cdecl| (fs_nfixed sh) #|fs_rest sh| (fs_nidx sh) (map fs_nidx shapes) ihs)
    (branch_call #|cstr_args cdecl| (fs_nfixed sh) #|fs_rest sh| (fs_nidx sh) (map fs_nidx shapes)
       (inst_ihs σ (#|cstr_args cdecl| + T) ihs 0)) σ _ (bbody br) 0 [] t ht.
  rw (_ : map fs_nidx (map (inst_shape σ nfix) shapes) = map fs_nidx shapes); [rw map_map //|].
  forward ht'.
  { intros k k' stk t0 hc. rw hnf in hc |- *. apply hcall; [rw /T htele; lia|exact hc]. }
  rw (Nat.add_comm T #|cstr_args cdecl|).
  rw (inst_ext (up #|bcontext br| (up (T + nfix) σ))
               (up (0 + (#|cstr_args cdecl| + T) + nfix) σ) _ (bbody br)).
  { intros j. rw (up_up _ _ _ j) hnB. f_equal. lia. }
  cbn [map] in ht'. rw ht'. cbn [obind]. rw /inst_ob /=. f_equal. f_equal.
  - rw inst_context_app3 hbr inst_context_app_up. f_equal.
    + rw ih_context_inst. apply inst_context_ext_pw. intros j.
      rw /T length_app //.
    + f_equal. rw /T length_app //.
  - apply inst_ext. intros j. f_equal. rw /ih_context. len; try (rw ?hbr /T; lia).
  - rw (inst_ext (up _ σ) (up (#|ihs| + 0) (up (#|cstr_args cdecl| + T) σ))).
    { intros j. rw (up_up _ _ _ j). f_equal. rw /ih_context. len; try (rw ?hbr /T; lia). }
    rw inst_lift_up. f_equal. apply inst_ext. intros j. rw !(up_up _ _ _ j) hnB. f_equal; lia.
Qed.

Lemma combine_map_r {A B C} (f : B -> C) (l : list A) (l' : list B) :
  combine l (map f l') = map (fun '(a, b) => (a, f b)) (combine l l').
Proof. induction l in l' |- *; destruct l'; cbn; auto. rw IHl //. Qed.


Lemma map_option_out_mapi_rel {A B C D} (f : nat -> A -> option B) (g : nat -> C -> option D)
    (h : A -> C) (k : B -> D) (l : list A) n out :
  (forall i x y, nth_error l i = Some x -> f (n + i) x = Some y -> g (n + i) (h x) = Some (k y)) ->
  map_option_out (mapi_rec f l n) = Some out ->
  map_option_out (mapi_rec g (map h l) n) = Some (map k out).
Proof.
  induction l in n, out |- *; cbn; intros hfg.
  - intros [= <-]. reflexivity.
  - destruct (f n a) eqn:e; [|discriminate].
    destruct (map_option_out (mapi_rec f l (S n))) eqn:e'; [|discriminate].
    intros [= <-].
    have hg := hfg 0 a b eq_refl. rw Nat.add_0_r in hg. rw (hg e).
    rw (IHl (S n) l0) //.
    intros i x y hx hf. have hh := hfg (S i) x y hx. rw -Nat.add_succ_comm in hh. now apply hh.
Qed.

Lemma wf_branchesb_map f idecl brs :
  (forall b, bcontext (f b) = bcontext b) ->
  wf_branchesb idecl (map f brs) = wf_branchesb idecl brs.
Proof.
  intros hf. rw /wf_branchesb. generalize (ind_ctors idecl).
  induction brs; intros []; cbn; auto. rw /wf_branchb hf IHbrs //.
Qed.

Lemma abstract_inst_list nloc nfix σ l l' :
  map_option_out (map (abstract nloc nfix 0 no_call 0 []) l) = Some l' ->
  map_option_out (map (abstract nloc nfix 0 no_call 0 []) (map (inst (up (nloc + nfix) σ)) l)) =
  Some (map (inst (up nloc σ)) l').
Proof.
  intros h. apply map_option_out_map_Some in h.
  rw map_map. apply map_option_out_map_All2. eapply All2_impl; [exact h|].
  cbn. intros x y hx.
  have := abstract_inst nloc nfix 0 no_call no_call σ (fun _ _ _ _ (h : no_call _ _ _ = Some _) => match h with eq_refl => I end) x 0 [] y hx.
  cbn [map]. rw Nat.add_0_r //.
Qed.

Lemma inst_motive_return nidx nrest j σ t : S nidx <= j ->
  inst (up (S nidx + (nrest + j)) σ) (motive_return nidx nrest t) =
  motive_return nidx nrest (inst (up (nrest + j) σ) t).
Proof.
  intros hj. rw /motive_return inst_subst0_up. f_equal.
  - rw map_app !map_map. f_equal; apply map_ext_in => i hi; apply in_seq in hi; cbn;
      rw up_lt //; lia.
  - rw length_app !length_map !length_seq.
    rw (inst_ext _ (up ((nrest + S nidx + S nidx) + (nrest + S nidx)) (up (j - S nidx) σ))).
    { intros i. rw !(up_up _ _ _ i). f_equal. lia. }
    rw inst_lift_up. f_equal. apply inst_ext. intros i. rw (up_up _ _ _ i). f_equal. lia.
Qed.

Lemma def_obligations_inst kn mdecl nfix shapes sh obs σ nF :
  closed_block mdecl ->
  #|sh.(fs_tele)| = 1 + sh.(fs_nidx) + nF -> sh.(fs_nfixed) = nF -> sh.(fs_nidxT) <= sh.(fs_nidx) ->
  All (fun sh => #|fs_tele sh| = 1 + fs_nidx sh + nF) shapes ->
  def_obligations kn mdecl nfix shapes sh = Some obs ->
  def_obligations kn mdecl nfix (map (inst_shape σ nfix) shapes) (inst_shape σ nfix sh) =
  Some (map (inst_ob σ) obs).
Proof.
  intros hb htele hnf hnT hall.
  rw /def_obligations. cbn [inst_shape fs_ind fs_p fs_brs fs_tele fs_rest]. rw !inst_context_length.
  destruct (nth_error (ind_bodies mdecl) _) as [idecl|] eqn:hid; cbn [obind]; [|discriminate].
  destruct (match ind_kelim idecl with Some _ => true | None => false end &&
            wf_predicateb mdecl idecl (fs_p sh) && wf_branchesb idecl (fs_brs sh)) eqn:hc;
    [|discriminate].
  rw (wf_branchesb_map _ idecl) //.
  rw (_ : wf_predicateb mdecl idecl (inst_predicate (up ((#|fs_rest sh| + #|fs_tele sh|) + nfix) σ) (fs_p sh)) =
          wf_predicateb mdecl idecl (fs_p sh)).
  { rw /wf_predicateb /=. len. }
  rw hc. len.
  intros h. apply obind_Some in h as [pars [hpars h]].
  apply obind_Some in h as [inds [hinds h]].
  cbn [map_predicate_shift pparams pindices preturn pcontext psort puinst].
  rw (abstract_inst_list _ _ _ _ _ hpars) /= (abstract_inst_list _ _ _ _ _ hinds) /=.
  set (T := #|fs_rest sh| + #|fs_tele sh|).
  destruct ((pars == fs_pars sh) && _ && _ && _) eqn:hk in h; [|discriminate].
  move/andP: hk => [/andP [/andP [hp hu] hn] hs].
  rw (_ : (map (inst (up T σ)) pars == map (inst (up T σ)) (fs_pars sh)) = true).
  { rw (eqb_eq _ _ hp). apply eqb_refl. }
  rw hu hn hs /=.
  move/andP: hc => [/andP [_ hwfp] hwfb].
  rw (combine_map_r (inst_branch (up (T + nfix) σ))).
  set (p' := {| pparams := pars; pindices := inds; psort := fs_score sh;
                puinst := puinst (fs_p sh); pcontext := pcontext (fs_p sh);
                preturn := motive_return (fs_nidxT sh) #|fs_rest sh| (fs_core sh) |}).
  rw (_ : {| pparams := map (inst (up T σ)) pars;
             pindices := map (inst (up T σ)) inds;
             psort := fs_score sh; puinst := puinst (fs_p sh);
             pcontext := pcontext (fs_p sh);
             preturn := motive_return (fs_nidxT sh) #|fs_rest sh| (inst (up T σ) (fs_core sh)) |} =
          inst_predicate (up T σ) p').
  { rw /p' /map_predicate_shift /=. f_equal.
    rw (inst_ext (up #|pcontext (fs_p sh)| (up T σ))
                 (up (S (fs_nidxT sh) + (#|fs_rest sh| + #|fs_tele sh|)) σ)).
    { intros j. rw (up_up _ _ _ j) (proj1 (Nat.eqb_eq _ _) hn) //. }
    rw inst_motive_return //. lia. }
  eapply (map_option_out_mapi_rel _ _ (fun '(a, b) => (a, inst_branch (up ((#|fs_rest sh| + #|fs_tele sh|) + nfix) σ) b)) _ _ 0 obs); [|exact h].
  intros i [cdecl br] ob hx. cbn [Nat.add].
  apply nth_error_combine_Some in hx as [hcd hbr].
  eapply (branch_obligation_inst _ _ _ _ _ _ _ _ _ _ _ _ nF); eauto.
  - apply/wf_predicateP. move: hwfp. rw /wf_predicateb /p' /=.
    rw -(All2_length (map_option_out_map_Some _ _ _ hpars)) //.
  - move/wf_branchesP: hwfb => hwfb. eapply Forall2_nth_error; eauto.
Qed.

Lemma def_shape_facts lk d sh : def_shape_lk lk d = Some sh ->
  #|sh.(fs_tele)| = 1 + sh.(fs_nidx) + sh.(fs_nfixed) /\ #|sh.(fs_fixed)| = sh.(fs_nfixed).
Proof.
  rw /def_shape_lk. destruct strip_prods as [[Δ T]|] eqn:e; cbn [obind]; [|discriminate].
  apply strip_prods_length in e.
  intros h. rw /obind in h.
  repeat (match type of h with context [match ?x with _ => _ end] => destruct x eqn:? end;
          try discriminate h).
  injection h as <-. cbn. rw length_skipn.
  match goal with H : (_ && _) = true |- _ => move/andP: H => [/andP [_ /Nat.leb_le ?] _] end.
  lia.
Qed.

Lemma def_shape_nidxT lk d sh : def_shape_lk lk d = Some sh -> sh.(fs_nidxT) <= sh.(fs_nidx).
Proof.
  rw /def_shape_lk. destruct strip_prods as [[Δ T]|]; cbn [obind]; [|discriminate].
  destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  destruct (strip_up_s X sA0) as [X' sA].
  destruct X' as [| | | | | | | | | | ind ui args| | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  destruct (lk (inductive_mind ind)) as [mdecl|]; cbn [obind]; try discriminate.
  have hP := uniform_prefix_le (inductive_mind ind) mdecl.
  intros h. rw /obind in h.
  repeat (match type of h with context [match ?x with _ => _ end] => destruct x end;
          try discriminate h).
  injection h as <-. cbn. lia.
Qed.

Lemma uniform_block_inst σ n sh rest :
  All (fun sh' => fs_nfixed sh' = fs_nfixed sh) (sh :: rest) ->
  uniform_block sh rest -> uniform_block (inst_shape σ n sh) (map (inst_shape σ n) rest).
Proof.
  intros hn hu. depelim hn. rw /uniform_block forallb_map.
  eapply All_forallb, All_impl; [eapply All_mix; [exact hn|eapply forallb_All; exact hu]|].
  cbn. intros x [hx h]. move/andP: h => [/andP [h1 h2] h3].
  rw /inst_shape /= h1 (eqb_eq _ _ h2) hx (eqb_eq _ _ h3) !eqb_refl //.
Qed.

Theorem fix_obligations_lk_inst lk (hlk : closed_lookup lk) mfix σ obs :
  fix_obligations_lk lk mfix = Some obs ->
  fix_obligations_lk lk (inst_mfix mfix σ) = Some (map (inst_ob σ) obs).
Proof.
  rw /fix_obligations_lk /inst_mfix. intros h.
  apply obind_Some in h as [shapes [hs h]].
  have hall := map_option_out_map_Some _ _ _ hs.
  rw map_map (map_option_out_map_All2 _ (inst_shape σ #|mfix|) mfix shapes).
  { eapply All2_impl; [exact hall|]. cbn. intros d sh hd. now apply def_shape_inst. }
  cbn [obind]. destruct shapes as [|sh rest]; [discriminate|]. cbn [map].
  destruct forallb eqn:hf; [|discriminate].
  rw forallb_map. cbn [inst_shape fs_ind fs_fixed].
  rw (_ : forallb _ rest = true).
  { eapply All_forallb, All_impl; [eapply forallb_All; exact hf|]. cbn. intros sh'.
    intros hx. move/andP: hx => [h1 h2]. rw h1 /=. rw (eqb_eq _ _ h2) eqb_refl //. }
  destruct uniform_block eqn:hu in h; [|discriminate].
  destruct (lk _) as [mdecl|] eqn:hl; try discriminate.
  have hb := hlk _ _ hl.
  destruct recargs_prefix_ok eqn:hra in h; [|discriminate].
  apply obind_Some in h as [obss [hobss [= <-]]].
  rw length_map.
  have hmind : All (fun sh' => inductive_mind (fs_ind sh') = inductive_mind (fs_ind sh) /\
                               fs_fixed sh' = fs_fixed sh) (sh :: rest).
  { constructor; [auto|]. eapply forallb_All in hf. eapply All_impl; [exact hf|].
    cbn. intros x hx. move/andP: hx => [h1 h2]. split; now apply eqb_eq. }
  have hfacts : All (fun sh' => #|fs_tele sh'| = 1 + fs_nidx sh' + fs_nfixed sh' /\
                                #|fs_fixed sh'| = fs_nfixed sh') (sh :: rest).
  { eapply All2_All_right; [exact hall|]. cbn. intros d sh' hd. now apply def_shape_facts in hd. }
  have hnf : All (fun sh' => fs_nfixed sh' = fs_nfixed sh) (sh :: rest).
  { have hsh : #|fs_fixed sh| = fs_nfixed sh.
    { pose proof hfacts as hf'. depelim hf'. now destruct a. }
    eapply All_impl; [eapply All_mix; [exact hmind|exact hfacts]|]. cbn.
    intros x [[_ hx] [_ hx']]. rw -hx' hx hsh //. }
  rw (uniform_block_inst _ _ _ _ hnf hu) hra.
  have htele : All (fun sh' => #|fs_tele sh'| = 1 + fs_nidx sh' + fs_nfixed sh) (sh :: rest).
  { eapply All_impl; [eapply All_mix; [exact hnf|exact hfacts]|]. cbn.
    intros x [hx [hx' _]]. rw -hx //. }
  have hnT : All (fun sh' => fs_nidxT sh' <= fs_nidx sh') (sh :: rest).
  { eapply All2_All_right; [exact hall|]. cbn. intros d sh' hd. now apply def_shape_nidxT in hd. }
  rw -!map_cons map_map (map_option_out_map_All2 _ (map (inst_ob σ)) _ obss).
  2:{ cbn [obind]. now rw concat_map. }
  apply map_option_out_map_Some in hobss.
  eapply All2_impl; [eapply All2_All_mix_left;
    [eapply All_mix; [eapply All_mix; [eapply All_mix; [exact hmind|exact hnf]|exact htele]|exact hnT]
    |exact hobss]|].
  cbn. intros sh' ob' [[[[[hm _] hn] ht] hT] ho]. rw -map_cons.
  eapply (def_obligations_inst _ _ _ _ _ _ σ (fs_nfixed sh)); eauto.
Qed.

Theorem fix_obligations_inst {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {wfΣ : wf Σ} mfix σ obs :
  fix_obligations Σ mfix = Some obs ->
  fix_obligations Σ (inst_mfix mfix σ) = Some (map (inst_ob σ) obs).
Proof. exact (fix_obligations_lk_inst _ (closed_lookup_ind Σ) mfix σ obs). Qed.

(** ** What the guard checks of a block

    The facts the set model needs beyond the obligations, read off a
    successful check: the codomains of the products of a definition up to
    its return type [B'] are propositional exactly when [B'] is, all the
    definitions of the block return propositions or none does, and they
    recurse on the inductive at the same uniform parameters [Pf], which
    live in [Δ_fixed], and the same universe instance. *)

Lemma def_shape_checks Σ d sh : def_shape Σ d = Some sh ->
  sorted_prods (Sort.is_propositional sh.(fs_score)) (S d.(rarg) + #|sh.(fs_rest)|) d.(dtype) /\
  firstn sh.(fs_nup) sh.(fs_pars) = map (lift0 (S #|sh.(fs_rest)| + sh.(fs_nidx))) sh.(fs_fpars).
Proof.
  rw /def_shape /def_shape_lk /lookup_ind. destruct strip_prods as [[Δ T]|] eqn:e; cbn [obind]; [|discriminate].
  destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  destruct (strip_up_s X sA0) as [X' sA] eqn:ex.
  destruct X' as [| | | | | | | | | | ind ui args| | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  destruct (lookup_env Σ (inductive_mind ind)) as [[|mdecl]|]; cbn [obind]; try discriminate.
  have hP := uniform_prefix_le (inductive_mind ind) mdecl.
  intros h. rw /obind in h.
  repeat (match type of h with context [match ?x with _ => _ end] => destruct x eqn:? end;
          try discriminate h).
  injection h as <-. cbn [fs_score fs_rest fs_pars fs_fpars fs_nidx fs_nup].
  match goal with H : strip_prods_s _ _ _ = Some _ |- _ => rw (strip_prods_s_length _ _ _ _ _ _ H) end.
  match goal with H : _ && sorted_prods _ _ _ && _ = true |- _ => move/andP: H => [/andP [hp0 hs] _] end.
  have hp := eqb_eq _ _ hp0.
  split; [exact hs|]. rw firstn_map firstn_firstn (Nat.min_l _ _ hP).
  rw -{1}hp map_map. apply map_ext => x. rw simpl_lift //; lia.
Qed.

Lemma fix_obligations_shapes Σ mfix obs shapes :
  fix_obligations Σ mfix = Some obs ->
  map_option_out (map (def_shape Σ) mfix) = Some shapes ->
  forall k k' sh sh', nth_error shapes k = Some sh -> nth_error shapes k' = Some sh' ->
    Sort.is_propositional sh.(fs_score) = Sort.is_propositional sh'.(fs_score) /\
    sh.(fs_u) = sh'.(fs_u) /\ sh.(fs_fpars) = sh'.(fs_fpars).
Proof.
  rw /fix_obligations /fix_obligations_lk. intros h hs. rw hs /= in h.
  destruct shapes as [|sh0 rest]; [discriminate|].
  destruct forallb in h; [|discriminate]. destruct uniform_block eqn:hu in h; [|discriminate].
  have hall : forall k sh, nth_error (sh0 :: rest) k = Some sh ->
    Sort.is_propositional sh.(fs_score) = Sort.is_propositional sh0.(fs_score) /\
    sh.(fs_u) = sh0.(fs_u) /\ sh.(fs_fpars) = sh0.(fs_fpars).
  { intros [|k] sh; cbn; [intros [= <-]; auto|]. intros hk.
    have := proj1 (forallb_forall _ _) hu _ (nth_error_In _ _ hk).
    move/andP => [/andP [h1 h2] h3].
    split; [exact (eqb_eq _ _ h1)|]. split; [exact (eqb_eq _ _ h2)|exact (eqb_eq _ _ h3)]. }
  intros k k' sh sh' hk hk'.
  destruct (hall _ _ hk) as (a1 & a2 & a3), (hall _ _ hk') as (b1 & b2 & b3).
  repeat split; congruence.
Qed.

Lemma def_shape_nth Σ mfix shapes k d sh :
  map_option_out (map (def_shape Σ) mfix) = Some shapes ->
  nth_error mfix k = Some d -> nth_error shapes k = Some sh -> def_shape Σ d = Some sh.
Proof.
  intros hs hd hsh. exact (All2_nth_error _ _ _ (map_option_out_map_Some _ _ _ hs) hd hsh).
Qed.

(** (R1) The products of a definition up to [B'] are propositional
    exactly when [B'] is. *)
Lemma fix_obligations_sorted_prods Σ mfix obs shapes :
  fix_obligations Σ mfix = Some obs ->
  map_option_out (map (def_shape Σ) mfix) = Some shapes ->
  forall k d sh, nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    if Sort.is_propositional sh.(fs_score)
    then proprods (S d.(rarg) + #|sh.(fs_rest)|) d.(dtype)
    else relprods (S d.(rarg) + #|sh.(fs_rest)|) d.(dtype).
Proof.
  intros _ hs k d sh hd hsh. exact (proj1 (def_shape_checks _ _ _ (def_shape_nth _ _ _ _ _ _ hs hd hsh))).
Qed.

(** (R1) The definitions of a block all return propositions, or none does. *)
Lemma fix_obligations_propositional Σ mfix obs shapes :
  fix_obligations Σ mfix = Some obs ->
  map_option_out (map (def_shape Σ) mfix) = Some shapes ->
  ∑ b : bool, forall k sh, nth_error shapes k = Some sh -> Sort.is_propositional sh.(fs_score) = b.
Proof.
  intros ho hs. destruct shapes as [|sh0 rest] eqn:e.
  - exists false. intros [] ?; discriminate.
  - exists (Sort.is_propositional sh0.(fs_score)). intros k sh hk.
    rw -e in hk hs. subst shapes.
    exact (proj1 (fix_obligations_shapes _ _ _ _ ho hs k 0 sh sh0 hk eq_refl)).
Qed.

(** The uniform parameters, under [Δ_fixed], and the universe instance of a
    block. *)
Definition block_pars (shapes : list fix_def_shape) : list term :=
  match shapes with sh :: _ => sh.(fs_fpars) | [] => [] end.

Definition block_u (shapes : list fix_def_shape) : Instance.t :=
  match shapes with sh :: _ => sh.(fs_u) | [] => Instance.empty end.

Lemma map_option_out_nth {A B} (f : A -> option B) l l' k b :
  map_option_out (map f l) = Some l' -> nth_error l' k = Some b ->
  ∑ a, nth_error l k = Some a × f a = Some b.
Proof.
  intros hs hk. have hall := map_option_out_map_Some _ _ _ hs.
  destruct (nth_error l k) as [a|] eqn:ha.
  - exists a. split; [reflexivity|]. exact (All2_nth_error _ _ _ hall ha hk).
  - exfalso. apply nth_error_None in ha. apply All2_length in hall.
    apply nth_error_Some_length in hk. lia.
Qed.

(** (R2) The definitions of a block recurse at the uniform parameters
    [block_pars shapes], which do not mention [Δ_idx x Δ_rest], and at the
    universe instance [block_u shapes]; the other parameters of the match
    are among [Δ_idx]. *)
Lemma fix_obligations_block_pars Σ mfix obs shapes :
  fix_obligations Σ mfix = Some obs ->
  map_option_out (map (def_shape Σ) mfix) = Some shapes ->
  forall k sh, nth_error shapes k = Some sh ->
    firstn sh.(fs_nup) sh.(fs_pars) = map (lift0 (S #|sh.(fs_rest)| + sh.(fs_nidx))) (block_pars shapes) /\
    sh.(fs_u) = block_u shapes /\ sh.(fs_fpars) = block_pars shapes.
Proof.
  intros ho hs k sh hk. destruct shapes as [|sh0 rest] eqn:e; [destruct k; discriminate|].
  rw -e in hk hs. subst shapes. cbn [block_pars block_u].
  destruct (map_option_out_nth _ _ _ _ _ hs hk) as [d [hd hdef]].
  destruct (fix_obligations_shapes _ _ _ _ ho hs k 0 sh sh0 hk eq_refl) as (_ & hu & hf).
  rw -hf -hu. split; [|split; reflexivity].
  exact (proj2 (def_shape_checks _ _ _ hdef)).
Qed.

Lemma fix_obligations_pars Σ mfix obs shapes :
  fix_obligations Σ mfix = Some obs ->
  map_option_out (map (def_shape Σ) mfix) = Some shapes ->
  ∑ (Pf : list term) (u0 : Instance.t), forall k sh, nth_error shapes k = Some sh ->
    firstn sh.(fs_nup) sh.(fs_pars) = map (lift0 (S #|sh.(fs_rest)| + sh.(fs_nidx))) Pf /\ sh.(fs_u) = u0.
Proof.
  intros ho hs. exists (block_pars shapes), (block_u shapes). intros k sh hk.
  destruct (fix_obligations_block_pars _ _ _ _ ho hs k sh hk) as (h1 & h2 & _). split; assumption.
Qed.

(** The number of uniform parameters of a definition is that of its
    inductive block. *)
Lemma def_shape_nup Σ d sh : def_shape Σ d = Some sh ->
  ∑ mdecl, (lookup_env Σ sh.(fs_ind).(inductive_mind) = Some (InductiveDecl mdecl)) ×
    sh.(fs_nup) = uniform_prefix sh.(fs_ind).(inductive_mind) mdecl.
Proof.
  rw /def_shape /def_shape_lk /lookup_ind. destruct strip_prods as [[Δ T]|] eqn:e; cbn [obind]; [|discriminate].
  destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  destruct (strip_up_s X sA0) as [X' sA] eqn:ex.
  destruct X' as [| | | | | | | | | | ind ui args| | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  destruct (lookup_env Σ (inductive_mind ind)) as [[|mdecl]|] eqn:hl; cbn [obind]; try discriminate.
  intros h. rw /obind in h.
  repeat (match type of h with context [match ?x with _ => _ end] => destruct x eqn:? end;
          try discriminate h).
  injection h as <-. exists mdecl. split; [exact hl|reflexivity].
Qed.

(** (K7) The binders [Δ_idx] of a definition have the types of the
    non-uniform parameters and the indices of its inductive, at its uniform
    parameters and universe instance. *)
Lemma def_shape_indices Σ d sh : def_shape Σ d = Some sh ->
  ∑ mdecl idecl,
    (lookup_env Σ sh.(fs_ind).(inductive_mind) = Some (InductiveDecl mdecl)) ×
    (nth_error mdecl.(ind_bodies) sh.(fs_ind).(inductive_ind) = Some idecl) ×
    idx_check sh.(fs_fpars) sh.(fs_u) (uniform_params mdecl sh.(fs_nup))
      (nu_tele mdecl idecl sh.(fs_nup)) (firstn sh.(fs_nidx) (tl sh.(fs_tele))).
Proof.
  rw /def_shape /def_shape_lk /lookup_ind. destruct strip_prods as [[Δ T]|] eqn:e; cbn [obind]; [|discriminate].
  destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  destruct (strip_up_s X sA0) as [X' sA] eqn:ex.
  destruct X' as [| | | | | | | | | | ind ui args| | | | | | | | nlit_ind nlit_value | ]; try discriminate.
  destruct (lookup_env Σ (inductive_mind ind)) as [[|mdecl]|] eqn:hl; cbn [obind]; try discriminate.
  intros h. rw /obind in h.
  repeat (match type of h with context [match ?x with _ => _ end] => destruct x eqn:? end;
          try discriminate h).
  injection h as <-. cbn [fs_ind fs_nidx fs_tele fs_fpars fs_u fs_nup tl].
  match goal with H : _ && sorted_prods _ _ _ && _ = true |- _ => move/andP: H => [_ hix] end.
  move: hix. rw /indices_ok. destruct nth_error as [idecl|] eqn:hi; [|discriminate].
  move/andP => [/andP [hb _] he0]. exists mdecl, idecl. split; [exact hl|]. split; [exact hi|].
  split; [|exact (eqb_eq _ _ he0)].
  apply Forall_forall => x hx. have := proj1 (forallb_forall _ _) hb x hx.
  destruct (decl_body x); [discriminate|reflexivity].
Qed.

Lemma fix_obligations_indices Σ mfix obs shapes kn mdecl :
  fix_obligations Σ mfix = Some obs ->
  map_option_out (map (def_shape Σ) mfix) = Some shapes ->
  lookup_env Σ kn = Some (InductiveDecl mdecl) ->
  (forall k sh, nth_error shapes k = Some sh -> sh.(fs_ind).(inductive_mind) = kn) ->
  forall k sh idecl, nth_error shapes k = Some sh ->
    nth_error mdecl.(ind_bodies) sh.(fs_ind).(inductive_ind) = Some idecl ->
    idx_check (block_pars shapes) (block_u shapes) (uniform_params mdecl (uniform_prefix kn mdecl))
      (nu_tele mdecl idecl (uniform_prefix kn mdecl)) (firstn sh.(fs_nidx) (tl sh.(fs_tele))).
Proof.
  intros ho hs hl hkn k sh idecl hk hi.
  destruct (map_option_out_nth _ _ _ _ _ hs hk) as [d [_ hdef]].
  destruct (def_shape_indices _ _ _ hdef) as (mdecl' & idecl' & hl' & hi' & he).
  destruct (def_shape_nup _ _ _ hdef) as (mdecl'' & hl'' & hnup).
  rw (hkn k sh hk) hl in hl' hl''. injection hl' as <-. injection hl'' as <-.
  rw hi in hi'. injection hi' as <-.
  destruct (fix_obligations_block_pars _ _ _ _ ho hs k sh hk) as (_ & hu & hf).
  rw -hu -hf -(hkn k sh hk) -hnup //.
Qed.

(** (K8) The recursive arguments of the constructors of the inductive
    block of a guarded fixpoint are at the uniform parameters of the
    block. *)
Lemma fix_obligations_recargs Σ mfix obs shapes kn mdecl :
  fix_obligations Σ mfix = Some obs ->
  map_option_out (map (def_shape Σ) mfix) = Some shapes ->
  lookup_env Σ kn = Some (InductiveDecl mdecl) ->
  (forall k sh, nth_error shapes k = Some sh -> sh.(fs_ind).(inductive_mind) = kn) ->
  forall j idecl c cdecl q dd Δd ind' u' args' s',
    nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) c = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn ->
    map strip_lifts (firstn (uniform_prefix kn mdecl) args') =
      firstn (uniform_prefix kn mdecl)
        (to_extended_list_k mdecl.(ind_params) (#|Δd| + (#|cdecl.(cstr_args)| - S q))).
Proof.
  intros _ _ _ _ j idecl c cdecl q dd Δd ind' u' args' s' hj hc hq hb hd hi.
  have hra := uniform_prefix_ok kn mdecl.
  have h1 := proj1 (forallb_forall _ _) hra _ (nth_error_In _ _ hj). cbn beta in h1.
  have h2 := proj1 (forallb_forall _ _) h1 _ (nth_error_In _ _ hc). cbn beta in h2.
  have hq' : In q (seq 0 #|cstr_args cdecl|).
  { apply in_seq. apply nth_error_Some_length in hq. lia. }
  have h3 := proj1 (forallb_forall _ _) h2 _ hq'.
  move: h3. rw /recarg_prefix_ok hq hb hd hi eqb_refl. intros h. exact (eqb_eq _ _ h).
Qed.

(** (K7 and K8) What the model asks of the inductive of a guarded block:
    the number of uniform parameters of each definition is that of the
    block; the binders of the non-uniform parameters and the indices of
    each definition, at its own uniform parameters and universe instance;
    and the uniform parameters of the recursive arguments. *)
Lemma fix_obligations_kernel_checks Σ mfix obs shapes kn mdecl :
  fix_obligations Σ mfix = Some obs ->
  map_option_out (map (def_shape Σ) mfix) = Some shapes ->
  lookup_env Σ kn = Some (InductiveDecl mdecl) ->
  (forall k sh, nth_error shapes k = Some sh -> sh.(fs_ind).(inductive_mind) = kn) ->
  (forall k sh, nth_error shapes k = Some sh -> sh.(fs_nup) = uniform_prefix kn mdecl) /\
  (forall k sh idecl, nth_error shapes k = Some sh ->
     nth_error mdecl.(ind_bodies) sh.(fs_ind).(inductive_ind) = Some idecl ->
     idx_check sh.(fs_fpars) sh.(fs_u) (uniform_params mdecl sh.(fs_nup))
       (nu_tele mdecl idecl sh.(fs_nup)) (firstn sh.(fs_nidx) (tl sh.(fs_tele)))) /\
  (forall j idecl c cdecl q dd Δd ind' u' args' s',
     nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) c = Some cdecl ->
     nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
     decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
     ind'.(inductive_mind) = kn ->
     map strip_lifts (firstn (uniform_prefix kn mdecl) args') =
       firstn (uniform_prefix kn mdecl)
         (to_extended_list_k mdecl.(ind_params) (#|Δd| + (#|cdecl.(cstr_args)| - S q)))).
Proof.
  intros ho hs hl hkn. split; [|split; [|exact (fix_obligations_recargs _ _ _ _ _ _ ho hs hl hkn)]].
  - intros k sh hk.
    destruct (map_option_out_nth _ _ _ _ _ hs hk) as [d [_ hdef]].
    destruct (def_shape_nup _ _ _ hdef) as (mdecl' & hl' & hnup).
    rw (hkn k sh hk) hl in hl'. injection hl' as <-. rw hnup (hkn k sh hk) //.
  - intros k sh idecl hk hi.
    destruct (map_option_out_nth _ _ _ _ _ hs hk) as [d [_ hdef]].
    destruct (def_shape_indices _ _ _ hdef) as (mdecl' & idecl' & hl' & hi' & he).
    rw (hkn k sh hk) hl in hl'. injection hl' as <-. rw hi in hi'. injection hi' as <-.
    exact he.
Qed.

(** ** The guard under instantiation and renaming *)

Lemma rename_mfix_inst mfix f : rename_mfix mfix f = inst_mfix mfix (ren f).
Proof.
  rw /rename_mfix /inst_mfix. apply map_ext => d. apply map_def_eq_spec.
  - apply rename_inst.
  - rw rename_inst. apply inst_ext. intros j. now rw ren_shiftn.
Qed.

Lemma skeleton_accepted_inst {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) {wfΣ : wf Σ} mfix σ :
  skeleton_accepted Σ mfix -> skeleton_accepted Σ (inst_mfix mfix σ).
Proof.
  rw /skeleton_accepted guard_skeleton_inst_mfix.
  destruct fix_obligations_lk eqn:e; [|intros; discriminate].
  rw (fix_obligations_lk_inst _ (closed_lookup_skeleton Σ) _ _ _ e) //.
Qed.

Section StructuralLaws.
Context {cf : checker_flags}.
#[local] Existing Instance structural_guard_checker.

Lemma structural_fix_guard_inst {pc : PositivityCriterion} (Σ : global_env_ext) {wfΣ : wf Σ} Γ Δ mfix σ :
  fix_guard Σ Δ mfix -> fix_guard Σ Γ (inst_mfix mfix σ).
Proof.
  rw /fix_guard !structural_guard_spec /=. exact (skeleton_accepted_inst Σ.1 (wfΣ := wfΣ) _ _).
Qed.

End StructuralLaws.
