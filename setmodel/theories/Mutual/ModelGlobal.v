(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWeakeningEnv PCUICCumulativitySpec.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require PCUICFixShapeInst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelPCUICLemmas ModelInterp ModelSound ModelRecursive ModelW ModelRel ModelFix ModelFixOk ModelFixSol ModelFixType ModelQuot
  ConsistencySpec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.

(** * The interpretation of a global environment

    A constant denotes its body, interpreted in the environment before it, at
    the valuation its universe instance determines, and an axiom the element
    the choice operator [ChoiceOp] chooses in its type; a block denotes the
    constructions of [ModelInductive], or the least fixed point of
    [ModelRecursive] when it is recursive.  Extending a modelled environment
    by a declaration that provides what [decl_ok] asks keeps it modelled
    ([env_model_cons]), so every typing derivation in it is sound
    ([sound_in]); [ModelBlocks] shows that every supported block provides
    it. *)

Module ModelGlobal (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelFixType.ModelFixType Z.
Import L.

Set Default Goal Selector "!".

(** A constant denotes its body, an axiom the element [ZFchoice] chooses in
    its type: [∅] when the type is a true proposition ([ZFchoice_empty]),
    and in a model of [IZFU_AC] an element of any inhabited type. *)
Definition const_val (g : genv) (v : valuation) (cb : constant_body) : ZFSet :=
  match cb.(cst_body) with
  | Some b => interp g v (fun _ => ∅) b
  | None =>
    match cb.(cst_quot) with
    | Some k => quot_val g v k cb.(cst_type)
    | None => ZFchoice (interp g v (fun _ => ∅) cb.(cst_type))
    end
  end.

Lemma wfm_prod P k na s1 s2 A B :
  wfm P k (tProd na s1 s2 A B) = true -> wfm P k A = true /\ wfm P (S k) B = true.
Proof. cbn. intros h. apply andb_prop in h. exact h. Qed.

Definition const_of (g : genv) (kn : kername) (cb : constant_body) :
    kername -> Instance.t -> valuation -> ZFSet :=
  fun c u v => if c == kn then const_val g (subst_instance_valuation u v) cb else g.(g_const) c u v.

(** A block's constructors and branches denote the constructions of
    [ModelInductive] over the declarations before it. *)
Definition ctor_of (g : genv) (kn : kername) (mdecl : mutual_inductive_body) :
    inductive -> nat -> Instance.t -> valuation -> list ZFSet -> ZFSet :=
  fun ind k u v args =>
    if ind.(inductive_mind) == kn then
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl => ctor_sem mdecl idecl k u v args
      | None => ∅
      end
    else g.(g_ctor) ind k u v args.

Definition branch_of (g : genv) (kn : kername) (mdecl : mutual_inductive_body) :
    inductive -> nat -> Instance.t -> valuation -> list ZFSet -> ZFSet -> list ZFSet :=
  fun ind k u v pv cv =>
    if ind.(inductive_mind) == kn then
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl => branch_sem g mdecl idecl k u v pv cv
      | None => []
      end
    else g.(g_branch) ind k u v pv cv.

(** Whether a block's constructors mention it nowhere. *)
Definition variant_ctor_b (kn : kername) (cdecl : constructor_body) : bool :=
  forallb (fun d => no_ind_occ kn d.(decl_type) && option_default (no_ind_occ kn) d.(decl_body) true)
    cdecl.(cstr_args) &&
  forallb (no_ind_occ kn) cdecl.(cstr_indices).

Definition block_noocc (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl => forallb (variant_ctor_b kn) idecl.(ind_ctors)) mdecl.(ind_bodies).

Lemma variant_ctor_b_spec kn cdecl : variant_ctor_b kn cdecl -> variant_ctor kn cdecl.
Proof.
  unfold variant_ctor_b, variant_ctor. intros h. rtoProp. split; [|assumption].
  apply Forall_forall. intros d hd. eapply forallb_forall in H; [|exact hd]. rtoProp. now split.
Qed.

Lemma variant_ctor_b_complete kn cdecl : variant_ctor kn cdecl -> variant_ctor_b kn cdecl.
Proof.
  unfold variant_ctor_b, variant_ctor. intros [h1 h2]. rtoProp. split; [|exact h2].
  apply forallb_forall. intros d hd. eapply Forall_forall in h1; [|exact hd].
  destruct h1 as [ha hb]. now rw ha hb.
Qed.

Lemma variant_block_noocc kn mdecl : variant_decl kn mdecl -> block_noocc kn mdecl = true.
Proof.
  intros h. unfold block_noocc. apply forallb_forall. intros idecl hin.
  eapply Forall_forall in h; [|exact hin].
  apply forallb_forall. intros cdecl hc. apply variant_ctor_b_complete.
  eapply Forall_forall in h; [|exact hc]. exact h.
Qed.

Lemma block_noocc_ctors kn mdecl i idecl :
  block_noocc kn mdecl = true -> nth_error mdecl.(ind_bodies) i = Some idecl ->
  Forall (variant_ctor kn) idecl.(ind_ctors).
Proof.
  intros h hn. unfold block_noocc in h. eapply forallb_forall in h; [|exact (nth_error_In _ _ hn)].
  apply Forall_forall. intros cdecl hc. apply variant_ctor_b_spec.
  eapply forallb_forall in h; [|exact hc]. exact h.
Qed.

(** The declarations before a block, with the block's constructors and
    branches: what its least fixed point is taken over. *)
Definition block_base (g : genv) (kn : kername) (mdecl : mutual_inductive_body) : genv :=
  mk_genv g.(g_const) g.(g_ind) (ctor_of g kn mdecl) (branch_of g kn mdecl).

(** A block's inductive types: a variant's are the sets of its constructors'
    values, where its parameters fit, whose fields that are proofs hold the
    one proof; a recursive block's are the fibres of its least fixed
    point. *)
Definition ind_of (g : genv) (kn : kername) (mdecl : mutual_inductive_body) :
    inductive -> Instance.t -> valuation -> list ZFSet -> ZFSet :=
  fun ind u v args =>
    if ind.(inductive_mind) == kn then
      if block_noocc kn mdecl then
        match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
        | Some idecl =>
          { x ϵ ind_sem g mdecl idecl u v args ∣
            pars_fit g mdecl (subst_instance_valuation u v) args ∧ projs_ok idecl x }
        | None => ∅
        end
      else fib (bbnd mdecl (subst_instance_valuation u v))
             (block_lfp (block_base g kn mdecl) kn mdecl (subst_instance_valuation u v))
             ind.(inductive_ind) args
    else g.(g_ind) ind u v args.

Fixpoint genv_of (decls : global_declarations) : genv :=
  match decls with
  | [] => mk_genv (fun _ _ _ => ∅) (fun _ _ _ _ => ∅) (fun _ _ _ _ _ => ∅) (fun _ _ _ _ _ _ => [])
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_of rest in
    mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl mdecl) :: rest =>
    let g := genv_of rest in
    mk_genv g.(g_const) (ind_of g kn mdecl) (ctor_of g kn mdecl) (branch_of g kn mdecl)
  end.

Lemma vagree_sym v v' : vagree v v' -> vagree v' v.
Proof. intros [h1 h2]. split; intros; [now rw h1|now rw h2]. Qed.

Lemma vagree_inst u1 u2 v1 v2 :
  inst_agree u1 u2 v1 v2 -> vagree (subst_instance_valuation u1 v1) (subst_instance_valuation u2 v2).
Proof. intros [hm hp]. split; [exact hm|intros n; exact (hp n)]. Qed.

Lemma comp_ext A A' (P P' : ZFSet -> SProp) :
  A ≡ A' -> (forall x, P x -> P' x) -> (forall x, P' x -> P x) -> { x ϵ A ∣ P x } ≡ { x ϵ A' ∣ P' x }.
Proof.
  intros e h1 h2. destruct e. apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp;
    destruct hx as [hx hp]; split; try exact hx; [exact (h1 _ hp)|exact (h2 _ hp)].
Qed.

Lemma comp_true A (P : ZFSet -> SProp) : (∀ x ∈ A, P x) -> { x ϵ A ∣ P x } ≡ A.
Proof.
  intros hp. apply ZFext; intros x hx; [apply ZFincomp in hx; exact (fstS hx)|].
  apply ZFincomp. split; [exact hx|exact (hp x hx)].
Qed.


Lemma comp_sorted v s A (P : ZFSet -> SProp) :
  A ∈ interp_sort v s -> { x ϵ A ∣ P x } ∈ interp_sort v s.
Proof.
  unfold interp_sort. destruct Sort.to_csort.
  1-2: intros h; apply ZFinpower; apply ZFinpower in h; intros x hx; apply ZFincomp in hx; exact (h x (fstS hx)).
  intros h. exact (setComp_sorting _ h).
Qed.

Lemma pars_fit_vagree g mdecl w w' args :
  genv_ok g -> vagree w w' -> pars_fit g mdecl w args -> pars_fit g mdecl w' args.
Proof.
  intros hg hw [h1 h2]. split; [exact h1|].
  exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_vagree _ _ _ _ hg hw) (fun _ => eqS_refl _) h2).
Qed.

Lemma block_base_ok g kn mdecl : genv_ok g -> genv_ok (block_base g kn mdecl).
Proof.
  intros hg. pose proof hg as hg'. destruct hg' as [hc [hi [hk hb]]].
  split; [exact hc|split; [exact hi|split]].
  - intros ind k u1 u2 v1 v2 args [hm hp]. cbn. unfold ctor_of.
    destruct (inductive_mind ind == kn); [|now apply hk; split].
    destruct nth_error; reflexivity.
  - intros ind k u1 u2 v1 v2 pv cv [hm hp]. cbn. unfold branch_of.
    destruct (inductive_mind ind == kn); [|now apply hb; split].
    destruct nth_error; [|reflexivity].
    apply branch_sem_agree, ind_agree_vagree; [exact hg|]. split; [exact hm|exact hp].
Qed.

(** ** One more declaration over a global interpretation

    Run 221: the step of [genv_of] over any [g] ([step_of]; moved here from
    [ModelRealizedEnv] and [ModelGenericBlocks]); [genv_of] is its
    iteration, and the facts about [genv_of] are instances. *)

(** A plain block extends [g] as in [genv_of]. *)
Definition block_step (g : genv) (kn : kername) (mdecl : mutual_inductive_body) : genv :=
  mk_genv g.(g_const) (ind_of g kn mdecl) (ctor_of g kn mdecl) (branch_of g kn mdecl).

(** The interpretation of one more declaration over [g]. *)
Definition step_of (g : genv) (kn : kername) (d : global_decl) : genv :=
  match d with
  | ConstantDecl cb => mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | InductiveDecl mdecl => block_step g kn mdecl
  end.


Lemma const_step_ok g kn cb : genv_ok g -> genv_ok (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)).
Proof.
  intros IH. pose proof IH as IH'. destruct IH' as [hc [hi [hk hb]]].
  split; [|split; [|split]]; [|exact hi|exact hk|exact hb].
  intros c u1 u2 v1 v2 [hm hp]. unfold const_of, const_val. cbn.
  destruct (c == kn); [|now apply hc; split].
  destruct cst_body; [|destruct cst_quot; [|apply (fequal ZFchoice)]].
  2: { apply (quot_val_ext _ _ _ _ (fun _ _ => true)); [|easy|reflexivity].
       intros k t γ _. apply interp_agree; [exact IH|]; split; [exact hm|exact hp]. }
  all: apply interp_agree; [exact IH|]; split; [exact hm|exact hp].
Qed.

Lemma block_step_ok g kn mdecl : genv_ok g -> genv_ok (block_step g kn mdecl).
Proof.
  intros IH. have hbase := block_base_ok _ kn mdecl IH.
  pose proof hbase as hbase'. destruct hbase' as [hc [_ [hk hb]]].
  pose proof IH as IH'. destruct IH' as [hc0 [hi _]].
  split; [exact hc0|split; [|split; [exact hk|exact hb]]].
  intros ind u1 u2 v1 v2 args hu. cbn. unfold ind_of.
  destruct (inductive_mind ind == kn); [|now apply hi].
  destruct block_noocc.
  + destruct nth_error; [|reflexivity]. apply comp_ext.
    * apply ind_sem_agree, ind_agree_vagree; [exact IH|]. exact (vagree_inst _ _ _ _ hu).
    * intros x [h1 h2]. split; [exact (pars_fit_vagree _ _ _ _ _ IH (vagree_inst _ _ _ _ hu) h1)|exact h2].
    * intros x [h1 h2]. split; [|exact h2].
      exact (pars_fit_vagree _ _ _ _ _ IH (vagree_sym _ _ (vagree_inst _ _ _ _ hu)) h1).
  + exact (fib_vagree mdecl _ _ _ _ args (block_lfp_inv _ kn mdecl) (vagree_inst _ _ _ _ hu)).
Qed.

Lemma step_ok g kn d : genv_ok g -> genv_ok (step_of g kn d).
Proof. destruct d; cbn; [apply const_step_ok|apply block_step_ok]. Qed.

Lemma block_step_rec g kn mdecl :
  block_noocc kn mdecl = false ->
  block_step g kn mdecl = gV (block_base g kn mdecl) kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl).
Proof. intros h. unfold block_step, ind_of, gV, block_base. now rw h. Qed.

Lemma step_fresh g kn d c u v :
  c <> kn -> (step_of g kn d).(g_const) c u v = g.(g_const) c u v.
Proof.
  intros hc. destruct d; cbn; [|reflexivity].
  unfold const_of. destruct (eqb_spec c kn); [contradiction|reflexivity].
Qed.

Lemma step_head g kn cb u v :
  (step_of g kn (ConstantDecl cb)).(g_const) kn u v = const_val g (subst_instance_valuation u v) cb.
Proof. cbn. unfold const_of. now rw eqb_refl. Qed.

Lemma genv_of_ok decls : genv_ok (genv_of decls).
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH].
  - split; [|split; [|split]]; intros; reflexivity.
  - exact (step_ok _ kn (ConstantDecl cb) IH).
  - exact (step_ok _ kn (InductiveDecl mdecl) IH).
Qed.

(** A recursive block's global interpretation is the one its least fixed
    point is read in. *)
Lemma genv_of_rec kn mdecl rest :
  block_noocc kn mdecl = false ->
  genv_of ((kn, InductiveDecl mdecl) :: rest) =
  gV (block_base (genv_of rest) kn mdecl) kn mdecl (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl).
Proof. exact (block_step_rec (genv_of rest) kn mdecl). Qed.
Lemma genv_of_fresh kn d rest c u v :
  c <> kn -> (genv_of ((kn, d) :: rest)).(g_const) c u v = (genv_of rest).(g_const) c u v.
Proof. destruct d as [cb|mdecl]; [exact (step_fresh (genv_of rest) kn (ConstantDecl cb) c u v)|exact (step_fresh (genv_of rest) kn (InductiveDecl mdecl) c u v)]. Qed.

Lemma genv_of_head kn cb rest u v :
  (genv_of ((kn, ConstantDecl cb) :: rest)).(g_const) kn u v =
  const_val (genv_of rest) (subst_instance_valuation u v) cb.
Proof. exact (step_head (genv_of rest) kn cb u v). Qed.

Lemma declared_name_fresh univs retro kn rest c :
  fresh_global kn rest -> declared_name (mk_global_env univs rest retro) c -> c <> kn.
Proof.
  intros hfresh hc ->. unfold declared_name in hc. cbn in hc.
  apply existsb_exists in hc. destruct hc as [[c d] [hin e]]. cbn in e.
  apply eqb_eq in e. subst c.
  unfold fresh_global in hfresh. rw Forall_forall in hfresh.
  exact (hfresh _ hin eq_refl).
Qed.

Lemma step_agree_fresh {g : genv} univs retro kn d rest :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro)) (step_of g kn d) g.
Proof.
  intros hfresh.
  have fr : forall c, declared_name (mk_global_env univs rest retro) c -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn) as [e|]; [|reflexivity].
    exfalso. exact (declared_name_fresh univs retro kn rest c hfresh hc e). }
  destruct d as [cb|mdecl]; (split; [|split; [|split]]); cbn; try (intros; reflexivity).
  - intros c u v hc. unfold const_of. now rw (fr c hc).
  - intros ind u v args hc. unfold ind_of. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of. now rw (fr _ hc).
Qed.


(** The interpretation of the declarations before a fresh one agrees with
    the extended one on the names declared before it. *)
Lemma genv_agree_fresh univs retro kn d rest :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro)) (genv_of ((kn, d) :: rest)) (genv_of rest).
Proof. destruct d as [cb|mdecl]; [exact (step_agree_fresh (g:=genv_of rest) univs retro kn (ConstantDecl cb) rest)|exact (step_agree_fresh (g:=genv_of rest) univs retro kn (InductiveDecl mdecl) rest)]. Qed.

Lemma interp_step_fresh {g : genv} univs retro kn d rest v γ k t :
  fresh_global kn rest ->
  wfm (declared_name (mk_global_env univs rest retro)) k t ->
  interp (step_of g kn d) v γ t ≡ interp g v γ t.
Proof.
  intros hfresh ht. exact (interp_genv _ _ _ k _ _ _ ht (step_agree_fresh univs retro kn d rest hfresh)).
Qed.

(** The interpretation of a term over the declarations before a fresh one
    does not see it. *)
Lemma interp_genv_fresh univs retro kn d rest v γ k t :
  fresh_global kn rest ->
  wfm (declared_name (mk_global_env univs rest retro)) k t ->
  interp (genv_of ((kn, d) :: rest)) v γ t ≡ interp (genv_of rest) v γ t.
Proof. destruct d as [cb|mdecl]; [exact (interp_step_fresh (g:=genv_of rest) univs retro kn (ConstantDecl cb) rest v γ k t)|exact (interp_step_fresh (g:=genv_of rest) univs retro kn (InductiveDecl mdecl) rest v γ k t)]. Qed.

Lemma declared_cons_inv univs retro kn d rest c cb :
  fresh_global kn rest ->
  declared_constant (mk_global_env univs ((kn, d) :: rest) retro) c cb ->
  (c = kn /\ d = ConstantDecl cb) \/
  (c <> kn /\ declared_constant (mk_global_env univs rest retro) c cb).
Proof.
  intros hfresh [e|hin].
  - left. injection e as -> ->. now split.
  - right. split; [|exact hin].
    intros ->. unfold fresh_global in hfresh. rw Forall_forall in hfresh.
    exact (hfresh _ hin eq_refl).
Qed.

Lemma declared_name_cons univs retro kn d rest c :
  declared_name (mk_global_env univs rest retro) c ->
  declared_name (mk_global_env univs ((kn, d) :: rest) retro) c.
Proof. unfold declared_name. cbn. intros ->. now rw orb_true_r. Qed.

(** ** Telescopes all of whose types satisfy a property *)

Section Tall.
Context (g : genv) (v : valuation).

Fixpoint tall (Q : ZFSet -> SProp) (T : list context_decl) (γ : nat -> ZFSet) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => tall Q T (scons (interp g v γ b) γ)
    | None => Q (interp g v γ d.(decl_type)) ∧
              (∀ a ∈ interp g v γ d.(decl_type), tall Q T (scons a γ))
    end
  end.

Lemma tall_app Q T1 T2 γ :
  tall Q T1 γ -> (forall bs, tsat g v T1 γ bs -> tall Q T2 (tenv g v T1 γ bs)) ->
  tall Q (T1 ++ T2) γ.
Proof.
  induction T1 as [|[na [b|] ty s] T1 IH] in γ |- *; cbn.
  - intros _ h. exact (h [] ttS).
  - intros h1 h2. exact (IH _ h1 h2).
  - intros [hq h1] h2. split; [exact hq|]. intros a ha.
    apply (IH _ (h1 a ha)). intros bs hbs. apply (h2 (a :: bs)). cbn.
    split; [exact ha|exact hbs].
Qed.

Lemma tall_tsmall n T γ : tall (fun X => X ∈ 𝕍 n) T γ -> tsmall g v n T γ.
Proof.
  induction T as [|[na [b|] ty s] T IH] in γ |- *; cbn; [intros h; exact h|apply IH|].
  intros [h1 h2]. split; [exact h1|]. intros a ha. exact (IH _ (h2 a ha)).
Qed.

Lemma tall_empty T γ bs :
  tall (fun X => X ∈ 𝒫 oneS) T γ -> tsat g v T γ bs -> #|bs| = context_assumptions T ->
  all_in (fun x => x ≡ ∅) bs.
Proof.
  induction T as [|[na [b|] ty s] T IH] in γ, bs |- *; cbn.
  - intros _ _ hl. destruct bs; [exact ttS|discriminate].
  - exact (IH _ _).
  - intros [hq h] hs hl. destruct bs as [|a bs]; [discriminate|]. cbn in hs, hl.
    destruct hs as [ha hs]. split.
    + exact (in_prop_empty _ _ hq ha).
    + exact (IH _ _ (h a ha) hs ltac:(lia)).
Qed.

End Tall.

(** The declarations of a product type, and its codomain, are in the
    fragment when it is. *)
Lemma wfm_it_mkProd P Γ : forall k s T, wfm P k (it_mkProd_or_LetIn Γ s T) ->
  tclosed P k (List.rev Γ) /\ wfm P (#|Γ| + k) T.
Proof.
  induction Γ as [|d Γ IH]; intros k s T h.
  - split; [reflexivity|exact h].
  - change (it_mkProd_or_LetIn (d :: Γ) s T) with
      (it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn d s) (mkProd_or_LetIn d s T)) in h.
    destruct (IH _ _ _ h) as [h1 h2]. cbn [List.rev]. rw tclosed_app h1 List.length_rev. cbn [length].
    unfold mkProd_or_LetIn in h2. destruct d as [na [b|] ty sd]; cbn in h2 |- *.
    + apply andb_prop in h2 as [h2 h4]. apply andb_prop in h2 as [h2 h3]. apply andb_prop in h2 as [hb hty].
      rw hb hty. split; [reflexivity|exact h3].
    + apply andb_prop in h2 as [hty h3]. rw hty. split; [reflexivity|exact h3].
Qed.

Lemma genv_agree_sym P g1 g2 : genv_agree P g1 g2 -> genv_agree P g2 g1.
Proof.
  intros [hc [hi [hk hb]]]. split; [|split; [|split]]; intros; apply sym.
  - now apply hc. - now apply hi. - now apply hk. - now apply hb.
Qed.

Lemma sat_ctx_genv P g1 g2 v γ Γ :
  genv_agree P g1 g2 -> tclosed P 0 (List.rev Γ) -> sat_ctx g1 v γ Γ -> sat_ctx g2 v γ Γ.
Proof.
  intros hg. induction Γ as [|[na [b|] ty s] Γ IH] in γ |- *; cbn; [intros _ h; exact h| |];
    rw tclosed_app List.length_rev Nat.add_0_r; cbn; intros h;
    apply andb_prop in h as [h1 h2]; apply andb_prop in h2 as [h2 _].
  - apply andb_prop in h2 as [hty hb].
    intros [hs [hm hbv]]. split; [exact (IH _ h1 hs)|]. split.
    + exact (transpS (fun X => _ ∈ X) (interp_genv _ _ _ _ _ _ P hty hg) hm).
    + exact (trans hbv (interp_genv _ _ _ _ _ _ P hb hg)).
  - apply andb_prop in h2 as [hty _].
    intros [hs [hm hbv]]. split; [exact (IH _ h1 hs)|]. split; [|exact hbv].
    exact (transpS (fun X => _ ∈ X) (interp_genv _ _ _ _ _ _ P hty hg) hm).
Qed.

Lemma tagree_noocc g1 g2 v kn T :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true) T ->
  tagree g1 v g2 v T.
Proof.
  intros hc hg. induction 1 as [|[na [b|] ty s] T [hty hb] _ IH]; cbn in *; [exact ttS| |].
  - split; [intros γ; exact (interp_genv_noocc _ _ _ _ γ kn hc hg hty)|].
    split; [intros γ; exact (interp_genv_noocc _ _ _ _ γ kn hc hg hb)|exact IH].
  - split; [intros γ; exact (interp_genv_noocc _ _ _ _ γ kn hc hg hty)|exact IH].
Qed.

Lemma map_interp_noocc g1 g2 v kn γ l :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  forallb (no_ind_occ kn) l -> map (interp g1 v γ) l ≡ map (interp g2 v γ) l.
Proof.
  intros hc hg. induction l as [|t l IH]; cbn; [reflexivity|].
  intros h. apply andb_prop in h as [h1 h2].
  exact (fequal2 (fun x y => x :: y) (interp_genv_noocc _ _ _ _ γ kn hc hg h1) (IH h2)).
Qed.

Lemma ind_agree_noocc P g1 g2 v kn mdecl idecl :
  genv_agree P g1 g2 -> tclosed P 0 (List.rev mdecl.(ind_params)) ->
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  Forall (variant_ctor kn) idecl.(ind_ctors) ->
  ind_agree g1 v g2 v mdecl idecl.
Proof.
  intros hP hp hc hg hv. split; [exact (tagree_tclosed _ _ _ _ _ _ hP hp)|].
  intros k cdecl hk.
  destruct (proj1 (Forall_forall _ _) hv cdecl (nth_error_In _ _ hk)) as [ha hi].
  split.
  - apply (tagree_noocc _ _ _ kn _ hc hg). unfold ctel. now apply Forall_rev.
  - intros γ. exact (map_interp_noocc _ _ _ _ _ _ hc hg hi).
Qed.

(** The interpretations of two declarations under the same name agree
    elsewhere, and so do the extended and the original environment. *)
Lemma step_agree_other {g : genv} kn d (rest : global_declarations) :
  genv_agree (fun c => negb (kn == c)) (step_of g kn d) g.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  destruct d as [cb|mdecl]; (split; [|split; [|split]]); cbn; try (intros; reflexivity).
  - intros c u v hc. unfold const_of. now rw (fr c hc).
  - intros ind u v args hc. unfold ind_of. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of. now rw (fr _ hc).
Qed.

Lemma genv_agree_other kn d rest :
  genv_agree (fun c => negb (kn == c)) (genv_of ((kn, d) :: rest)) (genv_of rest).
Proof. destruct d as [cb|mdecl]; [exact (step_agree_other (g:=genv_of rest) kn (ConstantDecl cb) rest)|exact (step_agree_other (g:=genv_of rest) kn (InductiveDecl mdecl) rest)]. Qed.

Lemma genv_agree_trans P g1 g2 g3 :
  genv_agree P g1 g2 -> genv_agree P g2 g3 -> genv_agree P g1 g3.
Proof.
  intros [hc [hi [hk hb]]] [hc' [hi' [hk' hb']]]. split; [|split; [|split]]; intros.
  - eapply trans; [now apply hc|now apply hc'].
  - eapply trans; [now apply hi|now apply hi'].
  - eapply trans; [now apply hk|now apply hk'].
  - eapply trans; [now apply hb|now apply hb'].
Qed.

(** ** Contexts that a declaration's well-formedness types *)

Section SortsCtx.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).

Lemma sorts_ctx_sat Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v E, satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v (fun n => E (#|Δ| + n)) Γ -> sat_ass g v E Δ -> sat_ctx g v E (Δ ++ Γ).
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn.
  - intros _ v E _ h _. exact h.
  - intros [hΔ hj] v E hv hΓ [hs hb].
    have hrest := IH _ hΔ v (fun n => E (S n)) hv hΓ hs.
    split; [exact hrest|].
    destruct (lift_sort hj) as [_ hbt]. destruct (hsnd _ _ _ hbt) as [_ [hm]].
    pose proof (hm v _ hv hrest) as hmv.
    split; [exact (transpS (fun x => x ∈ _) (sym hb) hmv)|exact hb].
  - destruct us as [|u us]; [intros []|].
    intros [hΔ _] v E hv hΓ [hs hm].
    split; [exact (IH _ hΔ v _ hv hΓ hs)|split; [exact hm|exact ttS]].
Qed.

Lemma sorts_ctx_tall Q Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v, satisfies v (global_ext_constraints Σ) ->
  (forall s, In s us -> forall X, X ∈ interp_sort v s -> Q X) ->
  forall γ, sat_ctx g v γ Γ -> tall g v Q (List.rev Δ) γ.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn [List.rev].
  - intros _ v _ _ γ _. exact ttS.
  - intros [hΔ _] v hv hq γ hγ. apply tall_app; [exact (IH _ hΔ v hv hq γ hγ)|].
    intros bs _. cbn. exact ttS.
  - destruct us as [|u us]; [intros []|].
    intros [hΔ [hj [e]]] v hv hq γ hγ.
    apply tall_app; [exact (IH _ hΔ v hv (fun s hs => hq s (or_intror hs)) γ hγ)|].
    intros bs hbs. cbn. split; [|intros a _; exact ttS].
    set (E := tenv g v (List.rev Δ) γ bs).
    assert (hsh : sat_ctx g v (fun n => E (#|Δ| + n)) Γ).
    { apply (sat_ctx_ext g v Γ γ); [|exact hγ]. intros i. apply sym. unfold E.
      have e' := tenv_shift g v (List.rev Δ) γ bs i. rw List.length_rev in e'. exact e'. }
    have hsat := sorts_ctx_sat Γ Δ us hΔ v E hv hsh (tsat_sat_ass g v Δ γ bs hbs).
    destruct (lift_sort hj) as [hty _]. destruct (hsnd _ _ _ hty) as [_ [hm]].
    pose proof (hm v E hv hsat) as hX. rw interp_tSort in hX.
    exact (hq s (or_introl (eq_sym e)) _ hX).
Qed.

Lemma wfl_tclosed Γ :
  All_local_env (lift_typing typing Σ) Γ -> tclosed (declared_name Σ.1) 0 (List.rev Γ).
Proof.
  induction 1 as [|Γ na s t hΓ IH hj|Γ na s b t hΓ IH hj]; cbn; [reflexivity| |];
    rw tclosed_app IH List.length_rev Nat.add_0_r; cbn.
  - destruct (lift_sort hj) as [hty _]. destruct (hsnd _ _ _ hty) as [hw _]. now rw hw.
  - destruct (lift_sort hj) as [hty hb].
    destruct (hsnd _ _ _ hty) as [hw _]. destruct (hsnd _ _ _ hb) as [hw' _]. now rw hw hw'.
Qed.

Lemma sorts_tclosed Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  tclosed (declared_name Σ.1) #|Γ| (List.rev Δ).
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn [List.rev]; [reflexivity| |].
  - intros [hΔ hj]. rw tclosed_app (IH _ hΔ) List.length_rev. cbn.
    destruct (lift_sort hj) as [hty hb].
    destruct (hsnd _ _ _ hty) as [hw _]. destruct (hsnd _ _ _ hb) as [hw' _].
    cbn in hw, hw'. rw app_context_length in hw hw'. now rw hw hw'.
  - destruct us as [|u us]; [intros []|]. intros [hΔ [hj _]].
    rw tclosed_app (IH _ hΔ) List.length_rev. cbn.
    destruct (lift_sort hj) as [hty _]. destruct (hsnd _ _ _ hty) as [hw _].
    cbn in hw. rw app_context_length in hw. now rw hw.
Qed.

(** The indices of a constructor are in the telescope of the indices of its
    type, at values of its arguments: they are typed against it. *)
Lemma cindices_tsat mdecl indices cdecl cunivs :
  sorts_local_ctx (lift_typing typing) Σ mdecl.(ind_params) cdecl.(cstr_args) cunivs ->
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) (mdecl.(ind_params) ,,, cdecl.(cstr_args))
    cdecl.(cstr_indices) (List.rev (lift_context #|cdecl.(cstr_args)| 0 indices)) ->
  forall v pv bs, satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v (penv g v mdecl pv) mdecl.(ind_params) ->
  tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
  tsat g v (List.rev indices) (penv g v mdecl pv) (cindices g v mdecl cdecl pv bs).
Proof.
  intros hargs hidx v pv bs hv hp hbs.
  set (E := tenv g v (ctel cdecl) (penv g v mdecl pv) bs).
  assert (hsh : forall i, E (#|cdecl.(cstr_args)| + i) ≡ penv g v mdecl pv i).
  { intros i. unfold E. have e' := tenv_shift g v (ctel cdecl) (penv g v mdecl pv) bs i.
    unfold ctel in e' |- *. rw List.length_rev in e'. exact e'. }
  assert (hE : sat_ctx g v E (cdecl.(cstr_args) ++ mdecl.(ind_params))).
  { apply (sorts_ctx_sat _ _ _ hargs v E hv).
    - apply (sat_ctx_ext g v _ (penv g v mdecl pv)); [|exact hp]. intros i. exact (sym (hsh i)).
    - exact (tsat_sat_ass g v _ _ _ hbs). }
  assert (hidx' : ctx_inst (fun _ t T => Box (forall γ, sat_ctx g v γ (cdecl.(cstr_args) ++ mdecl.(ind_params)) ->
                                  interp g v γ t ∈ interp g v γ T))
                    (mdecl.(ind_params) ,,, cdecl.(cstr_args)) cdecl.(cstr_indices)
                    (List.rev (lift_context #|cdecl.(cstr_args)| 0 indices))).
  { eapply ctx_inst_impl; [exact hidx|]. intros t U hj. destruct (hsnd _ _ _ hj.1) as [_ [hm]].
    constructor. intros γ hγ. exact (hm v γ hv hγ). }
  have hci := ctx_inst_tsat g v (fun γ => sat_ctx g v γ (cdecl.(cstr_args) ++ mdecl.(ind_params))) _ _ _ hidx' E hE.
  apply (fstS (tsat_lift_context g v _ _ _ _ _)) in hci.
  refine (tsat_ext g v _ _ _ _ _ hci). intros i. cbn. exact (hsh i).
Qed.
End SortsCtx.

Lemma ctx_inst_forallb {Q : context -> term -> term -> Type} (p : term -> bool) Γ l T :
  ctx_inst Q Γ l T -> (forall t U, Q Γ t U -> p t) -> forallb p l.
Proof.
  induction 1 as [|na s t i inst Δ h _ IH|na s b t inst Δ _ IH]; intros hp; cbn;
    [reflexivity| |exact (IH hp)].
  now rw (hp _ _ h) (IH hp).
Qed.

(** Singleton elimination: a proposition that eliminates into a non
    propositional sort has at most one constructor, whose arguments are all
    propositions.  For a strict proposition the kernel also allows data
    fields its indices determine; [hsp] excludes those
    ([SupportedSpec.sprop_elim_proofs]). *)
Lemma singleton_elim (Σ : global_env_ext) kelim ctors cunivs fin (sort s : Sort.t) :
  check_ind_sorts Σ kelim ctors cunivs fin sort ->
  #|ctors| = #|cunivs| ->
  (sort = sSProp -> Forall (fun ss => forallb Sort.is_sprop ss) cunivs) ->
  Sort.is_propositional sort -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination kelim s ->
  cunivs = [] \/ exists ss, cunivs = [ss] /\ forallb Sort.is_propositional ss.
Proof.
  intros [_ [hm]] hl hsp hp hs ha.
  destruct kelim as [a|]; [|discriminate ha].
  destruct a; cbn in ha; [destruct s; discriminate|rw hs in ha; discriminate|].
  destruct sort; try discriminate hp; cbn in hm.
  - specialize (hsp eq_refl).
    destruct ctors as [|cd [|? ?]], cunivs as [|ss [|? ?]]; cbn in hl, hm; try discriminate hl;
      try contradiction; [now left|].
    right. exists ss. split; [reflexivity|].
    inversion hsp as [|? ? hss _]; subst. revert hss. apply forallb_impl.
    intros x _. now destruct x.
  - destruct cunivs as [|ss [|? ?]]; cbn in hm; [now left| |discriminate].
    destruct (forallb Sort.is_propositional ss) eqn:e; [|discriminate].
    right. exists ss. now split.
Qed.

(** The sorts of a context's assumptions whose binders are irrelevant are
    [SProp]. *)
Lemma sorts_fields_sprop {cf : checker_flags} (Σ : global_env_ext) Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forallb (fun d => match d.(decl_body) with
    | Some _ => true
    | None => match d.(decl_name).(binder_relevance) with
      | Irrelevant => true | Relevant => false end
    end) Δ ->
  forallb Sort.is_sprop us.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in us |- *; intros sorted proofs.
  - destruct us; [reflexivity|destruct sorted].
  - destruct sorted as [tail typed]. exact (ih _ tail proofs).
  - destruct us as [|u us]; [destruct sorted|].
    destruct sorted as [tail [typed [equal]]]. cbn in proofs. apply andb_prop in proofs as [proofs rest].
    cbn. rw (ih _ tail rest) andb_true_r. cbn in equal. subst sd.
    destruct typed as [_ [v [_ [[same relevance]]]]]. cbn in same. subst v.
    destruct na as [name [|]]; try discriminate proofs.
    destruct u; [reflexivity|discriminate relevance|discriminate relevance].
Qed.

Lemma cunivs_sprop {cf : checker_flags} Σ kn mdecl i idecl
    (hb : on_ind_body (lift_typing typing) Σ kn mdecl i idecl) :
  Forall (fun cd => is_true (constructor_fields_are_proofs cd)) idecl.(ind_ctors) ->
  Forall (fun ss => forallb Sort.is_sprop ss) (ind_cunivs hb).
Proof.
  intros h. have ha := onConstructors hb. clear -h ha.
  induction ha as [|cd ss cds sss oc _ IH]; [constructor|].
  inversion h as [|? ? hcd ht]; subst. constructor; [|exact (IH ht)].
  exact (sorts_fields_sprop _ _ _ _ (on_cargs oc) hcd).
Qed.

(** What [singleton_elim] asks of a body of a supported block. *)
Lemma singleton_elim_body {cf : checker_flags} Σ kn mdecl i idecl s
    (hb : on_ind_body (lift_typing typing) Σ kn mdecl i idecl) :
  sprop_elim_proofs mdecl -> nth_error mdecl.(ind_bodies) i = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  ind_cunivs hb = [] \/ exists ss, ind_cunivs hb = [ss] /\ forallb Sort.is_propositional ss.
Proof.
  intros hsp hn hp hs ha.
  apply (singleton_elim _ _ _ _ _ _ s (ind_sorts hb) (All2_length (onConstructors hb))); try assumption.
  intros e. apply cunivs_sprop.
  have h := proj1 (Forall_forall _ _) hsp idecl (nth_error_In _ _ hn).
  exact (h e s hs ha).
Qed.

Lemma declared_minductive_cons_inv univs retro kn d rest c m :
  fresh_global kn rest ->
  declared_minductive (mk_global_env univs ((kn, d) :: rest) retro) c m ->
  (c = kn /\ d = InductiveDecl m) \/
  (c <> kn /\ declared_minductive (mk_global_env univs rest retro) c m).
Proof.
  intros hfresh [e|hin].
  - left. injection e as -> ->. now split.
  - right. split; [|exact hin].
    intros ->. unfold fresh_global in hfresh. rw Forall_forall in hfresh.
    exact (hfresh _ hin eq_refl).
Qed.

Lemma tclosed_impl (P Q : kername -> bool) k T :
  (forall c, P c -> Q c) -> tclosed P k T -> tclosed Q k T.
Proof.
  intros h. induction T as [|d T IH] in k |- *; cbn; [easy|].
  intros hd. apply andb_prop in hd as [hd h3]. apply andb_prop in hd as [h1 h2].
  rw (wfm_impl _ _ _ _ h h1) (IH _ h3).
  destruct (decl_body d); cbn in *; [now rw (wfm_impl _ _ _ _ h h2)|reflexivity].
Qed.

Lemma ind_closed_impl (P Q : kername -> bool) mdecl idecl :
  (forall c, P c -> Q c) -> ind_closed P mdecl idecl -> ind_closed Q mdecl idecl.
Proof.
  intros h [h1 h2 h3]. split; [exact h1|exact (tclosed_impl _ _ _ _ h h2)|].
  eapply Forall_impl; [exact h3|]. intros cdecl [ha [hi hl]].
  split; [exact (tclosed_impl _ _ _ _ h ha)|split; [|exact hl]].
  eapply forallb_impl; [|exact hi]. intros t _. now apply wfm_impl.
Qed.

(** The global interpretation of a block together with the declarations
    before it. *)
Definition gself (Σr : global_env) (kn : kername) (mdecl : mutual_inductive_body) : genv :=
  genv_of ((kn, InductiveDecl mdecl) :: Σr.(declarations)).

(** What the environment's interpretation provides: for every constant, the
    syntactic invariant of its type and body, the membership of its value in
    its type and the equation with its body; for every inductive, everything
    [model_sound] assumes of it, and the induction principle on its values. *)
Record env_model {cf : checker_flags} (Σ : global_env) : Type := {
  em_wfm : forall c cb, declared_constant Σ c cb ->
    wfm (declared_name Σ) 0 cb.(cst_type) /\
    forall b, cb.(cst_body) = Some b -> wfm (declared_name Σ) 0 b;
  em_type : forall φ c cb u v γ,
    declared_constant Σ c cb -> consistent_instance_ext (Σ, φ) cb.(cst_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ∈
         interp (genv_of Σ.(declarations)) v γ (subst_instance u cb.(cst_type)));
  em_body : forall c cb b u v γ,
    declared_constant Σ c cb -> cb.(cst_body) = Some b ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ≡
         interp (genv_of Σ.(declarations)) v γ (subst_instance u b));
  em_quot : forall c cb k u v,
    declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ≡
         quot_val (genv_of Σ.(declarations)) (subst_instance_valuation u v) k cb.(cst_type));
  em_quot_ty : forall c cb k, declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    cb.(cst_body) = None /\ exists q m e, cb.(cst_type) = quot_type q m e k;
  em_quot_lift : forall c cb u v, declared_constant Σ c cb -> cb.(cst_quot) = Some QuotLift ->
    Box (lift_ok (genv_of Σ.(declarations)) (subst_instance_valuation u v) cb.(cst_type));
  em_ind : forall φ ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u v) args ->
    Box ((genv_of Σ.(declarations)).(g_ind) ind u v args ≡
         ind_sem (genv_of Σ.(declarations)) mdecl idecl u v args);
  em_sub : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args ->
    Box (pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u v) args ∧
         x ∈ ind_sem (genv_of Σ.(declarations)) mdecl idecl u v args ∧ projs_ok idecl x);
  em_empty : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ~ ind_informative idecl ->
    pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u v) args ->
    Box ((genv_of Σ.(declarations)).(g_ind) ind u v args ∈
         interp_sort v (subst_instance_sort u idecl.(ind_sort)));
  em_noctors : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args -> Box FalseS;
  em_ctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    Box ((genv_of Σ.(declarations)).(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args);
  em_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    Box ((genv_of Σ.(declarations)).(g_branch) ind k u v pv cv ≡
         branch_sem (genv_of Σ.(declarations)) mdecl idecl k u v pv cv);
  em_closed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl;
  em_udecl : forall kn mdecl, declared_minductive Σ kn mdecl ->
    on_udecl Σ.(universes) mdecl.(ind_universes);
  em_small : forall ind mdecl idecl k cdecl v pv,
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    Box (tsmall (genv_of Σ.(declarations)) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (genv_of Σ.(declarations)) v mdecl pv));
  em_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  em_single_args : forall ind mdecl idecl (s : sort) cdecl v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (genv_of Σ.(declarations)) v (ctel cdecl) (penv (genv_of Σ.(declarations)) v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs);
  em_irr : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort);
  em_proj_rec : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl -> idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args)));
  em_field_prop : forall ind mdecl idecl cdecl v pv bs, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_projs) <> [] -> nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (genv_of Σ.(declarations)) v (ctel cdecl) (penv (genv_of Σ.(declarations)) v mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    Box (nth j bs ∅ ≡ ∅);
  em_uniq : forall kn m m', declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m';
  em_prim_free : Σ.(retroknowledge) = Retroknowledge.empty;
  em_rec : forall kn mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    declared_minductive Σ kn mdecl ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    rec_step (genv_of Σ.(declarations)) kn mdecl u v P ->
    forall j a x,
      x ∈ (genv_of Σ.(declarations)).(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a ->
      Box (P j a x);
  em_recarg : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl;
  em_idxcl : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices));
  em_cidx : forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σ ind mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    tsat (genv_of Σ.(declarations)) v (ctel cdecl) (penv (genv_of Σ.(declarations)) v mdecl pv) bs ->
    Box (tsat (genv_of Σ.(declarations)) v (List.rev idecl.(ind_indices))
           (penv (genv_of Σ.(declarations)) v mdecl pv) (cindices (genv_of Σ.(declarations)) v mdecl cdecl pv bs));
  (* The interpretation of a block ignores the levels its variance declares
     irrelevant (TO_REVIEW notes 116.4 and 118.5). *)
  em_var : forall φ ind mdecl idecl vr u u' v args, declared_inductive Σ ind mdecl idecl ->
    mdecl.(ind_variance) = Some vr ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u' ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v) ->
    pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u v) args ->
    pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u' v) args ->
    Box ((genv_of Σ.(declarations)).(g_ind) ind u v args ≡ (genv_of Σ.(declarations)).(g_ind) ind u' v args)
}.
(** What a global interpretation [g] of an environment [Σ] provides: for
    every constant, the syntactic invariant of its type and body, the
    membership of its value in its type and the equation with its body; for
    every inductive, everything [model_sound] assumes of it, and the
    induction principle on its values.  Run 221: one record for both the
    ordinary model ([env_model], at [genv_of], with the trivial premise
    [Sp]) and the realized one ([realized_env_model], at any [g], where the
    premise [Sp] of [gm_sub] and [gm_rec] is the universe constraints). *)
Record genv_model {cf : checker_flags} (Sp : global_env -> universes_decl -> valuation -> Prop)
    (Σ : global_env) (g : genv) : Type := {
  gm_ok : genv_ok g;
  gm_wfm : forall c cb, declared_constant Σ c cb ->
    wfm (declared_name Σ) 0 cb.(cst_type) /\
    forall b, cb.(cst_body) = Some b -> wfm (declared_name Σ) 0 b;
  gm_type : forall φ c cb u v γ,
    declared_constant Σ c cb -> consistent_instance_ext (Σ, φ) cb.(cst_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    Box (g.(g_const) c u v ∈
         interp g v γ (subst_instance u cb.(cst_type)));
  gm_body : forall c cb b u v γ,
    declared_constant Σ c cb -> cb.(cst_body) = Some b ->
    Box (g.(g_const) c u v ≡
         interp g v γ (subst_instance u b));
  gm_quot : forall c cb k u v,
    declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    Box (g.(g_const) c u v ≡
         quot_val g (subst_instance_valuation u v) k cb.(cst_type));
  gm_quot_ty : forall c cb k, declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    cb.(cst_body) = None /\ exists q m e, cb.(cst_type) = quot_type q m e k;
  gm_quot_lift : forall c cb u v, declared_constant Σ c cb -> cb.(cst_quot) = Some QuotLift ->
    Box (lift_ok g (subst_instance_valuation u v) cb.(cst_type));
  gm_ind : forall φ ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    Box (g.(g_ind) ind u v args ≡
         ind_sem g mdecl idecl u v args);
  gm_sub : forall φ ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> Sp Σ φ v ->
    x ∈ g.(g_ind) ind u v args ->
    Box (pars_fit g mdecl (subst_instance_valuation u v) args ∧
         x ∈ ind_sem g mdecl idecl u v args ∧ projs_ok idecl x);
  gm_empty : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ~ ind_informative idecl ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    Box (g.(g_ind) ind u v args ∈
         interp_sort v (subst_instance_sort u idecl.(ind_sort)));
  gm_noctors : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    x ∈ g.(g_ind) ind u v args -> Box FalseS;
  gm_ctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    Box (g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args);
  gm_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    Box (g.(g_branch) ind k u v pv cv ≡
         branch_sem g mdecl idecl k u v pv cv);
  gm_closed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl;
  gm_udecl : forall kn mdecl, declared_minductive Σ kn mdecl ->
    on_udecl Σ.(universes) mdecl.(ind_universes);
  gm_small : forall ind mdecl idecl k cdecl v pv,
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    Box (tsmall g v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv g v mdecl pv));
  gm_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  gm_single_args : forall ind mdecl idecl (s : sort) cdecl v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs);
  gm_irr : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort);
  gm_proj_rec : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl -> idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args)));
  gm_field_prop : forall ind mdecl idecl cdecl v pv bs, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_projs) <> [] -> nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    Box (nth j bs ∅ ≡ ∅);
  gm_uniq : forall kn m m', declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m';
  gm_prim_free : Σ.(retroknowledge) = Retroknowledge.empty;
  gm_rec : forall φ kn mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    declared_minductive Σ kn mdecl -> Sp Σ φ v ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    rec_step g kn mdecl u v P ->
    forall j a x,
      x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a ->
      Box (P j a x);
  gm_recarg : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl;
  gm_idxcl : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices));
  gm_cidx : forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σ ind mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    Box (tsat g v (List.rev idecl.(ind_indices))
           (penv g v mdecl pv) (cindices g v mdecl cdecl pv bs));
  (* The interpretation of a block ignores the levels its variance declares
     irrelevant (TO_REVIEW notes 116.4 and 118.5). *)
  gm_var : forall φ ind mdecl idecl vr u u' v args, declared_inductive Σ ind mdecl idecl ->
    mdecl.(ind_variance) = Some vr ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u' ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    pars_fit g mdecl (subst_instance_valuation u' v) args ->
    Box (g.(g_ind) ind u v args ≡ g.(g_ind) ind u' v args)
}.

(** The ordinary model is the instance of [genv_model] at [genv_of] with
    the trivial premise; [env_model] keeps its own constructor, whose
    fields have no [gm_ok] (a property of [genv_of], [genv_of_ok]) and no
    premise on [em_sub] and [em_rec].  Run 221. *)
Definition env_gm {cf : checker_flags} (Σ : global_env) (m : env_model Σ) :
  genv_model (fun _ _ _ => True) Σ (genv_of Σ.(declarations)) :=
  @Build_genv_model cf (fun _ _ _ => True) Σ (genv_of Σ.(declarations)) (genv_of_ok _)
    (em_wfm _ m)
    (em_type _ m)
    (em_body _ m)
    (em_quot _ m)
    (em_quot_ty _ m)
    (em_quot_lift _ m)
    (em_ind _ m)
    (fun φ ind mdecl idecl u v args x hd hinf _ hx => em_sub _ m ind mdecl idecl u v args x hd hinf hx)
    (em_empty _ m)
    (em_noctors _ m)
    (em_ctor _ m)
    (em_branch _ m)
    (em_closed _ m)
    (em_udecl _ m)
    (em_small _ m)
    (em_single_ctors _ m)
    (em_single_args _ m)
    (em_irr _ m)
    (em_proj_rec _ m)
    (em_field_prop _ m)
    (em_uniq _ m)
    (em_prim_free _ m)
    (fun φ kn mdecl u v P hd _ => em_rec _ m kn mdecl u v P hd)
    (em_recarg _ m)
    (em_idxcl _ m)
    (em_cidx _ m)
    (em_var _ m).

Definition gm_env {cf : checker_flags} (Σ : global_env)
  (m : genv_model (fun _ _ _ => True) Σ (genv_of Σ.(declarations))) : env_model Σ :=
  @Build_env_model cf Σ
    (gm_wfm _ _ _ m)
    (gm_type _ _ _ m)
    (gm_body _ _ _ m)
    (gm_quot _ _ _ m)
    (gm_quot_ty _ _ _ m)
    (gm_quot_lift _ _ _ m)
    (gm_ind _ _ _ m)
    (fun ind mdecl idecl u v args x hd hinf hx => gm_sub _ _ _ m Monomorphic_ctx ind mdecl idecl u v args x hd hinf I hx)
    (gm_empty _ _ _ m)
    (gm_noctors _ _ _ m)
    (gm_ctor _ _ _ m)
    (gm_branch _ _ _ m)
    (gm_closed _ _ _ m)
    (gm_udecl _ _ _ m)
    (gm_small _ _ _ m)
    (gm_single_ctors _ _ _ m)
    (gm_single_args _ _ _ m)
    (gm_irr _ _ _ m)
    (gm_proj_rec _ _ _ m)
    (gm_field_prop _ _ _ m)
    (gm_uniq _ _ _ m)
    (gm_prim_free _ _ _ m)
    (fun kn mdecl u v P hd => gm_rec _ _ _ m Monomorphic_ctx kn mdecl u v P hd I)
    (gm_recarg _ _ _ m)
    (gm_idxcl _ _ _ m)
    (gm_cidx _ _ _ m)
    (gm_var _ _ _ m).

(** A model with a premise is one with any stronger premise. *)
Definition gm_weaken {cf : checker_flags} (Sp Sp' : global_env -> universes_decl -> valuation -> Prop)
  (h : forall Σ φ v, Sp' Σ φ v -> Sp Σ φ v) (Σ : global_env) (g : genv) (m : genv_model Sp Σ g) :
  genv_model Sp' Σ g :=
  @Build_genv_model cf Sp' Σ g (gm_ok _ _ _ m)
    (gm_wfm _ _ _ m)
    (gm_type _ _ _ m)
    (gm_body _ _ _ m)
    (gm_quot _ _ _ m)
    (gm_quot_ty _ _ _ m)
    (gm_quot_lift _ _ _ m)
    (gm_ind _ _ _ m)
    (fun φ ind mdecl idecl u v args x hd hinf hs hx => gm_sub _ _ _ m φ ind mdecl idecl u v args x hd hinf (h _ _ _ hs) hx)
    (gm_empty _ _ _ m)
    (gm_noctors _ _ _ m)
    (gm_ctor _ _ _ m)
    (gm_branch _ _ _ m)
    (gm_closed _ _ _ m)
    (gm_udecl _ _ _ m)
    (gm_small _ _ _ m)
    (gm_single_ctors _ _ _ m)
    (gm_single_args _ _ _ m)
    (gm_irr _ _ _ m)
    (gm_proj_rec _ _ _ m)
    (gm_field_prop _ _ _ m)
    (gm_uniq _ _ _ m)
    (gm_prim_free _ _ _ m)
    (fun φ kn mdecl u v P hd hs => gm_rec _ _ _ m φ kn mdecl u v P hd (h _ _ _ hs))
    (gm_recarg _ _ _ m)
    (gm_idxcl _ _ _ m)
    (gm_cidx _ _ _ m)
    (gm_var _ _ _ m).

(** The valuation a declaration is interpreted at satisfies the constraints
    of the declaration's universe declaration.  Only the environment's
    universes matter, so any well-formed environment with the same ones
    serves. *)
Lemma instance_valuation_satisfies {cf : checker_flags} (Σ Σ0 : global_env) φ univs u v :
  wf Σ0 -> Σ0.(universes) = Σ.(universes) -> on_udecl Σ.(universes) univs ->
  consistent_instance_ext (Σ, φ) univs u ->
  satisfies v (global_ext_constraints (Σ, φ)) ->
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ, univs)).
Proof.
  destruct Σ as [univs0 decls retro], Σ0 as [univs1 decls0 retro0]; cbn.
  intros wfΣ -> hud hu hv.
  change (satisfies (subst_instance_valuation u v)
            (global_ext_constraints (mk_global_env univs0 decls0 retro0, univs))).
  eapply satisfies_subst_instance; [|exact hv].
  eapply (consistent_instance_valid_constraints (mk_global_env univs0 decls0 retro0)); [|exact hu].
  split; [exact wfΣ|].
  destruct univs as [|ctx]; [intros x hx; cbn in hx; ucsets|].
  now apply on_udecl_on_udecl_prop.
Qed.

(** A type without constructors is empty, so it is in its sort. *)
Lemma ind_sem_noctors_sorted g mdecl idecl u v args :
  idecl.(ind_ctors) = [] ->
  ind_sem g mdecl idecl u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort)).
Proof.
  intros hc. unfold ind_sem.
  destruct (Sort.is_propositional (ind_sort idecl)) eqn:hprop.
  - rw interp_sort_prop; [now rw is_propositional_subst_instance|].
    apply ZFinpower. intros x hx. apply ZFincomp in hx. destruct hx as [hx _].
    unfold ind_carrier in hx. now rw hprop in hx.
  - rw interp_sort_relevant; [now rw is_propositional_subst_instance|].
    assert (e : { x ϵ ind_carrier g (subst_instance_valuation u v) mdecl idecl
                    (firstn (ind_npars mdecl) args) ∣
                  is_ctor_val g (subst_instance_valuation u v) mdecl idecl
                    (firstn (ind_npars mdecl) args) (skipn (ind_npars mdecl) args) x } ≡ ∅).
    { apply ZFext; intros x hx; [|destruct (ZFinempty x hx)].
      apply ZFincomp in hx. destruct hx as [_ [k [bs [_ hfit]]]].
      unfold ctor_fits in hfit. rw hc in hfit. destruct k; destruct hfit. }
    refine (transpS (fun X => X ∈ _) (sym e) _). apply empty_in_univ.
Qed.

(** The blocks of fixpoints that pass the kernel's checks on
    recursor-shaped blocks: they are solved by [fix_ok_block], with the
    block hypotheses of [block_hyps_of]. *)
Definition fix_blocks {cf : checker_flags} (Σ : global_env_ext) (g : genv) : Type :=
  forall Γ mfix, fix_prems Σ g Γ mfix ->
    (forall obs (bf : block_facts Σ mfix obs),
       fix_block_checks (bf_shapes _ _ _ bf) (bf_kn _ _ _ bf) (bf_mdecl _ _ _ bf)).

(** The guard facts the model needs (run 221, S5b): every block of
    fixpoints that passes the guard is a block of [fix_blocks], and no
    block of cofixpoints passes it.  The generic soundness and block
    developments below take them as a parameter; the structural guard
    provides them ([structural_guard_sound]). *)
Record guard_sound {cf : checker_flags} : Type := {
  gs_fix : forall (Σ : global_env_ext) (g : genv), fix_blocks Σ g;
  gs_cofix : forall (Σ : global_env_ext) Γ mfix, cofix_guard Σ Γ mfix -> False }.

(** ** The concrete instance of the boundary records

    At a model [g] of an environment with [genv_model Sp] whose blocks
    of fixpoints have their solutions ([fix_blocks]); the cofixpoint field
    holds because the structural guard rejects every cofixpoint.  The
    premise [Sp] of [gm_sub] and [gm_rec] must follow from the universe
    constraints ([hS]); it does for both instances ([env_model],
    [realized_env_model]).  Run 221: generic in [Sp] and [g]; the former
    [env_model]/[genv_of] and [realized_env_model] copies are instances. *)
Section GenericSound.
Context {cf : checker_flags} (Sp : global_env -> universes_decl -> valuation -> Prop)
  (hS : forall Σ φ v, satisfies v (global_ext_constraints (Σ, φ)) -> Sp Σ φ v)
  (GS : guard_sound).

(** The indices of a value of an inductive type are in the telescope of
    its indices: it is a constructor's value, whose indices are. *)
Lemma gm_indices (Σ : global_env) (g : genv) φ (Σ0 : global_env) :
  genv_model Sp Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
  ind_informative idecl -> consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σ, φ)) -> x ∈ g.(g_ind) ind u v args ->
  Box (tsat g (subst_instance_valuation u v) (List.rev idecl.(ind_indices))
         (penv g (subst_instance_valuation u v) mdecl (firstn mdecl.(ind_npars) args))
         (skipn mdecl.(ind_npars) args)).
Proof.
  intros hm wf0 e ind mdecl idecl u v args x hd hinf hu hv hx. constructor.
  destruct (gm_sub _ _ _ hm φ ind mdecl idecl u v args x hd hinf (hS _ _ _ hv) hx) as [[[hle hp] [hxs _]]].
  have hv' := instance_valuation_satisfies Σ Σ0 φ _ u v wf0 e (gm_udecl _ _ _ hm _ _ (proj1 hd)) hu hv.
  unfold ind_sem in hxs. apply ZFincomp in hxs. destruct hxs as [_ [k [bs [_ hfit]]]].
  unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
  destruct hfit as [hbl [hbs hci]].
  have hnp := ic_npars _ _ _ (gm_closed _ _ _ hm _ _ _ hd).
  destruct (Nat.leb_spec (ind_npars mdecl) #|args|) as [hle'|]; [|destruct hle].
  have hpv : #|firstn (ind_npars mdecl) args| = context_assumptions (ind_params mdecl) by (rw length_firstn; lia).
  destruct (gm_cidx _ _ _ hm ind mdecl idecl k cdecl _ _ bs hd hk hv' hpv hp hbs) as [h].
  exact (transpS (fun l => tsat _ _ _ _ l) hci h).
Qed.

Lemma gm_const_interp (Σ : global_env) (g : genv) φ :
  genv_model Sp Σ g -> const_interp (Σ, φ) g.
Proof.
  intros hm. constructor.
  - intros c cb u v γ hc hu hv. destruct (gm_type _ _ _ hm φ c cb u v γ hc hu hv) as [h]. exact h.
  - intros c cb b u v γ hc hb. destruct (gm_body _ _ _ hm c cb b u v γ hc hb) as [h]. exact h.
  - intros c cb k u v hc hk. destruct (gm_quot _ _ _ hm c cb k u v hc hk) as [h]. exact h.
  - intros c cb k hc hk. exact (proj2 (gm_quot_ty _ _ _ hm c cb k hc hk)).
  - intros c cb u v hc hk. destruct (gm_quot_lift _ _ _ hm c cb u v hc hk) as [h]. exact h.
Qed.

Lemma gm_decl_facts (Σ : global_env) (g : genv) φ :
  genv_model Sp Σ g -> decl_facts (Σ, φ).
Proof.
  intros hm. constructor.
  - exact (gm_closed _ _ _ hm).
  - exact (gm_single_ctors _ _ _ hm).
  - exact (gm_irr _ _ _ hm).
  - exact (gm_proj_rec _ _ _ hm).
  - exact (gm_uniq _ _ _ hm).
  - exact (gm_prim_free _ _ _ hm).
Qed.

Lemma gm_ind_fix_interp (Σ : global_env) (g : genv) φ (Σ0 : global_env) :
  genv_model Sp Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  ind_fix_interp (Σ, φ) g.
Proof.
  intros hm wf0 e. constructor.
  - intros ind mdecl idecl u v args hd hinf hu hv hpf.
    destruct (gm_ind _ _ _ hm φ ind mdecl idecl u v args hd hinf hu hv hpf) as [h]. exact h.
  - intros ind mdecl idecl u v args x hd hinf hv hx.
    destruct (gm_sub _ _ _ hm φ ind mdecl idecl u v args x hd hinf (hS _ _ _ hv) hx) as [h]. exact h.
  - intros ind mdecl idecl u v args hd hni _ _ hpf.
    destruct (gm_empty _ _ _ hm ind mdecl idecl u v args hd hni hpf) as [h]. exact h.
  - intros ind mdecl idecl vr u u' v args hd hvr hu hu' hv hag hpf hpf'.
    destruct (gm_var _ _ _ hm φ ind mdecl idecl vr u u' v args hd hvr hu hu' hv hag hpf hpf') as [h]. exact h.
  - intros. destruct (gm_ctor _ _ _ hm ind k mdecl idecl u v args ltac:(assumption)) as [h]. exact h.
  - intros. destruct (gm_branch _ _ _ hm ind k mdecl idecl u v pv cv ltac:(assumption)) as [h]. exact h.
  - intros ind mdecl idecl k cdecl u v pv hd hk hu hv hps hpv hf.
    have hv' := instance_valuation_satisfies Σ Σ0 φ _ u v wf0 e (gm_udecl _ _ _ hm _ _ (proj1 hd)) hu hv.
    destruct (gm_small _ _ _ hm ind mdecl idecl k cdecl _ pv hd hk hv' hps hpv hf) as [h]. exact h.
  - intros ind mdecl idecl s cdecl u v pv bs hd hip hs hel hk hu hv hpv hf hbl hbs.
    have hv' := instance_valuation_satisfies Σ Σ0 φ _ u v wf0 e (gm_udecl _ _ _ hm _ _ (proj1 hd)) hu hv.
    destruct (gm_single_args _ _ _ hm ind mdecl idecl s cdecl _ pv bs hd hip hs hel hk hv' hpv hf hbl hbs)
      as [h].
    exact h.
  - intros ind mdecl idecl cdecl u v pv bs hd hne hk hu hv hpv hf hbl hbs j hj hjs.
    have hv' := instance_valuation_satisfies Σ Σ0 φ _ u v wf0 e (gm_udecl _ _ _ hm _ _ (proj1 hd)) hu hv.
    destruct (gm_field_prop _ _ _ hm ind mdecl idecl cdecl _ pv bs hd hne hk hv' hpv hf hbl hbs j hj hjs) as [h].
    exact h.
  - intros Γ mfix hp. have hh := gs_fix GS (Σ, φ) g Γ mfix hp.
    apply (fix_ok_block (Σ, φ) _ (gm_ok _ _ _ hm)); [| | | | | | | |exact hp|
      intros obs bf;
      exact (block_hyps_of (Σ, φ) _ (gm_ok _ _ _ hm) (gm_closed _ _ _ hm) (gm_uniq _ _ _ hm) (gm_recarg _ _ _ hm)
               (fun ind mdecl idecl u v args x hd hinf hu hv hx =>
                  match gm_indices Σ g φ Σ0 hm wf0 e ind mdecl idecl u v args x hd hinf hu hv hx with
                  | box h => h end)
               (fun ind mdecl idecl u v args x hd hinf hv hx =>
                  match gm_sub _ _ _ hm φ ind mdecl idecl u v args x hd hinf (hS _ _ _ hv) hx with
                  | box h => fstS h end)
               (gm_idxcl _ _ _ hm) Γ mfix obs bf hp (hh obs bf))].
    * intros. destruct (gm_ctor _ _ _ hm ind k mdecl idecl u v args ltac:(assumption)) as [h]. exact h.
    * exact (gm_closed _ _ _ hm).
    * intros. destruct (gm_branch _ _ _ hm ind k mdecl idecl u v pv cv ltac:(assumption)) as [h]. exact h.
    * intros ind mdecl idecl u v args x hd hinf hv hx.
      destruct (gm_sub _ _ _ hm φ ind mdecl idecl u v args x hd hinf (hS _ _ _ hv) hx) as [[h1 [h2 _]]].
      split; [exact h1|exact h2].
    * exact (gm_single_ctors _ _ _ hm).
    * intros ind mdecl idecl s cdecl u v pv bs hd hip hs hel hk hu hv hpv hf hbl hbs.
      have hv' := instance_valuation_satisfies Σ Σ0 φ _ u v wf0 e (gm_udecl _ _ _ hm _ _ (proj1 hd)) hu hv.
      destruct (gm_single_args _ _ _ hm ind mdecl idecl s cdecl _ pv bs hd hip hs hel hk hv' hpv hf hbl hbs)
        as [h].
      exact h.
    * exact (gm_uniq _ _ _ hm).
    * intros kn mdecl u v P hd _ hv hu hs j a x hx.
      destruct (gm_rec _ _ _ hm φ kn mdecl u v P hd (hS _ _ _ hv) hu hs j a x hx) as [h].
      exact h.
  - intros Γ0 mfix0 [_ [hcg _]]. exact (gs_cofix GS _ _ _ hcg).
Qed.

Lemma gm_sound_in_par (Σ : global_env) (g : genv) φ (Σ0 : global_env) :
  genv_model Sp Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) -> sound_par (Σ, φ) g.
Proof.
  intros hm wf0 e.
  exact (model_sound_rec _ _ (gm_ok _ _ _ hm) (gm_const_interp Σ g φ hm)
           (gm_decl_facts Σ g φ hm) (gm_ind_fix_interp Σ g φ Σ0 hm wf0 e)).
Qed.

Lemma gm_sound_in (Σ : global_env) (g : genv) φ (Σ0 : global_env) :
  genv_model Sp Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  (forall Γ t T, (Σ, φ) ⨾ Γ ⊢ t : T -> Pty (Σ, φ) g Γ t T) ×
  (forall Γ  t u A, (Σ, φ) ⨾ Γ ⊢ t ≡ u : A -> Pcm (Σ, φ) g Γ  t u A).
Proof. intros hm wf0 e. exact (fst (gm_sound_in_par Σ g φ Σ0 hm wf0 e)). Qed.
End GenericSound.

(** ** Fixpoints

    Every block of fixpoints that passes the kernel's checks K7 and K8
    ([kernel_fix_checks_ok]) is solved, whatever the block it recurses on
    ([fix_blocks_of_checks]). *)

(** K7 and K8 of the recursor-shaped blocks of an environment. *)
Definition kernel_fix_checks (Σ : global_env) : Prop :=
  forall mfix obs shapes kn mdecl,
    FixShape.fix_obligations Σ mfix = Some obs ->
    map_option_out (map (FixShape.def_shape Σ) mfix) = Some shapes ->
    lookup_env Σ kn = Some (InductiveDecl mdecl) ->
    (forall k sh, nth_error shapes k = Some sh -> sh.(FixShape.fs_ind).(inductive_mind) = kn) ->
    fix_block_checks shapes kn mdecl.

(** The kernel checks them ([def_shape], [fix_obligations]). *)
Lemma kernel_fix_checks_ok (Σ : global_env) : kernel_fix_checks Σ.
Proof.
  intros mfix obs shapes kn mdecl ho hs hl hkn.
  destruct (PCUICFixShapeInst.fix_obligations_kernel_checks Σ mfix obs shapes kn mdecl ho hs hl hkn)
    as [_ [h7 h8]].
  exact {| fc_idx := h7; fc_recpars := h8 |}.
Qed.

(** The blocks of fixpoints pass the checks, given K7 and K8. *)
Lemma fix_blocks_of_checks {cf : checker_flags} (Σ : global_env_ext) (g : genv) :
  kernel_fix_checks Σ.1 -> fix_blocks Σ g.
Proof.
  intros hk Γ mfix hp obs bf.
  destruct (fix_prems_obligations_real Σ g Γ mfix hp) as [obs' ho].
  exact (hk mfix obs' _ _ _ ho (bf_map _ _ _ bf) (bf_lookup _ _ _ bf) (bf_kn_eq _ _ _ bf)).
Qed.

(** The structural guard provides the guard facts. *)
Definition structural_guard_sound {cf : checker_flags} : guard_sound :=
  {| gs_fix := fun Σ g => fix_blocks_of_checks Σ g (kernel_fix_checks_ok Σ.1);
     gs_cofix := fun Σ Γ mfix h => PCUICGuardCorrectProofs.structural_cofix_guard_false _ _ _ h |}.

Lemma sound_in {cf : checker_flags} (Σ : global_env) φ (Σ0 : global_env) :
  env_model Σ -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  (forall Γ t T, (Σ, φ) ⨾ Γ ⊢ t : T -> Pty (Σ, φ) (genv_of Σ.(declarations)) Γ t T) ×
  (forall Γ  t u A, (Σ, φ) ⨾ Γ ⊢ t ≡ u : A ->
     Pcm (Σ, φ) (genv_of Σ.(declarations)) Γ  t u A).
Proof. intros m. exact (gm_sound_in _ (fun _ _ _ _ => I) structural_guard_sound Σ (genv_of Σ.(declarations)) φ Σ0 (env_gm _ m)). Qed.

Lemma sound_in_par {cf : checker_flags} (Σ : global_env) φ (Σ0 : global_env) :
  env_model Σ -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  sound_par (Σ, φ) (genv_of Σ.(declarations)).
Proof. intros m. exact (gm_sound_in_par _ (fun _ _ _ _ => I) structural_guard_sound Σ (genv_of Σ.(declarations)) φ Σ0 (env_gm _ m)). Qed.

Lemma neq_negb (x y : kername) : x <> y -> negb (y == x).
Proof. intros h. destruct (eqb_spec y x); [congruence|reflexivity]. Qed.

(** ** Supported blocks *)



Lemma supported_rec kn m : supported_decl kn m -> block_noocc kn m = false ->
  prop_block kn m \/ rel_block kn m.
Proof. intros [h|h] hno; [|exact h]. now rw (variant_block_noocc _ _ h) in hno. Qed.

Lemma rel_block_relevant kn m i idecl : rel_block kn m ->
  nth_error m.(ind_bodies) i = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false.
Proof.
  intros h hn. eapply Forall_forall in h; [|exact (nth_error_In _ _ hn)]. exact (proj1 h).
Qed.

(** The [let]s of a recursive block's constructors' arguments do not
    mention it. *)
Lemma rec_block_lets kn m i idecl : prop_block kn m \/ rel_block kn m ->
  nth_error m.(ind_bodies) i = Some idecl ->
  Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                         cdecl.(cstr_args)) idecl.(ind_ctors).
Proof.
  intros [h|h] hn; eapply Forall_forall in h; try exact (nth_error_In _ _ hn).
  - exact (proj2 h).
  - eapply Forall_impl; [exact (proj2 h)|]. intros cdecl [hl _]. exact hl.
Qed.

Lemma prop_block_body kn m i idecl : prop_block kn m ->
  nth_error m.(ind_bodies) i = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) /\
  Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                         cdecl.(cstr_args)) idecl.(ind_ctors).
Proof.
  intros h hn. eapply Forall_forall in h; [|exact (nth_error_In _ _ hn)].
  destruct h as [h1 h2]. now split.
Qed.


(** Two global interpretations that agree on the [let]s of a telescope give
    the same values to its variables. *)
Lemma tenv_lets g1 g2 v T γ γ' bs :
  Forall (fun d => option_default (fun b => Box (forall E, interp g1 v E b ≡ interp g2 v E b))
                     d.(decl_body) True) T ->
  (forall i, γ i ≡ γ' i) -> forall i, tenv g1 v T γ bs i ≡ tenv g2 v T γ' bs i.
Proof.
  induction 1 as [|d T hd _ IH] in γ, γ', bs |- *; cbn; [intros e; exact e|].
  intros e. destruct (decl_body d) as [b|]; cbn in hd.
  - apply IH. apply scons_ext; [|exact e]. destruct hd as [hb].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - apply IH. apply scons_ext; [reflexivity|exact e].
Qed.

(** At an instance of the right length, the valuation a block's terms are
    read at does not change when the block's own instance is substituted
    into it. *)
Lemma vagree_abstract mdecl u v :
  #|u| = #|abstract_instance mdecl.(ind_universes)| ->
  vagree (subst_instance_valuation (abstract_ind_instance mdecl) (subst_instance_valuation u v))
    (subst_instance_valuation u v).
Proof.
  intros hl. split; [reflexivity|]. intros i.
  have h := proj2 (inst_agree_abstract u (ind_universes mdecl) v hl) i.
  rw nth_subst_instance_val in h. cbn. exact h.
Qed.


(** The premise of the induction principle on a block's values, in two
    global interpretations that agree on what the block mentions. *)
Lemma rec_step_agree (P0 : kername -> bool) g1 g2 kn mdecl u v P :
  genv_agree P0 g1 g2 -> P0 kn ->
  (forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> ind_closed P0 mdecl idecl) ->
  rec_step g2 kn mdecl u v P -> rec_step g1 kn mdecl u v P.
Proof.
  intros hg hkn hcl H j idecl k cdecl pv iv bs hn hk hpv hp hfit IH1.
  have hcl' := hcl j idecl hn.
  have ha := ind_agree_closed P0 g1 g2 (subst_instance_valuation u v) mdecl idecl hg hcl'.
  apply (H j idecl k cdecl pv iv bs hn hk hpv).
  - exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
  - exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ ha hfit).
  - destruct (sndS ha k cdecl hk) as [ht _].
    pose proof (tenv_agree _ _ _ _ _ _ _ bs ht (penv_agree _ _ _ _ _ pv (fstS ha))) as hE.
    intros q dd Δd ind' u' args' s' hq hb hd hm e he hx.
    have hql := nth_error_Some_length hq.
    assert (hq' : nth_error (ctel cdecl) (#|cstr_args cdecl| - S q) = Some dd).
    { unfold ctel. rw -nth_error_rev; [exact hql|exact hq]. }
    destruct (proj1 (Forall_forall _ _) (ic_ctors _ _ _ hcl') cdecl (nth_error_In _ _ hk)) as [hT _].
    have hw := tclosed_nth _ _ _ _ _ hT hq'.
    pose proof (dsetp_genv P0 g1 g2 (subst_instance_valuation u v) _ #|Δd| dd.(decl_type) _ _ hg hw
                  (fun i => hE (S q + i))) as hds.
    have he1 := transpS (fun X => e ∈ X) (sym hds) he.
    pose proof (trans (map_interp_genv _ _ _ (subst_instance_valuation u v) _ _ _ hg
                         (decompose_prods_wfm _ _ _ _ _ _ _ _ _ hw hd))
                  (map_interp_env g2 (subst_instance_valuation u v) _ _ args'
                     (tenvn_ext #|Δd| _ _ e (fun i => hE (S q + i))))) as eargs.
    pose proof (fequal (fun f => uncn #|Δd| dd.(decl_type) f e) (hE q)) as eunc.
    destruct hg as [_ [hi _]].
    have hx1 := transpS (fun X => _ ∈ X)
                  (sym (trans (hi ind' u v _ ltac:(rw hm; exact hkn)) (fequal (g_ind g2 ind' u v) eargs)))
                  (transpS (fun y => y ∈ _) (sym eunc) hx).
    exact (transp2S (fun l y => P _ l y) eargs eunc (IH1 q dd Δd ind' u' args' s' hq hb hd hm e he1 hx1)).
Qed.

(** Two global interpretations that agree on the parameters and on the
    [let]s of the constructors give the same values to a branch's
    variables. *)
Lemma branch_sem_lets g1 g2 mdecl idecl k u v pv cv :
  tagree g1 (subst_instance_valuation u v) g2 (subst_instance_valuation u v) (ptel mdecl) ->
  (forall cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     Forall (fun d => option_default
       (fun b => Box (forall E, interp g1 (subst_instance_valuation u v) E b ≡
                                interp g2 (subst_instance_valuation u v) E b))
       d.(decl_body) True) (ctel cdecl)) ->
  branch_sem g1 mdecl idecl k u v pv cv ≡ branch_sem g2 mdecl idecl k u v pv cv.
Proof.
  intros hp hl. unfold branch_sem.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|reflexivity].
  have hc := hl cdecl eq_refl.
  induction (seq 0 #|cstr_args cdecl|) as [|i l IH]; [reflexivity|].
  refine (fequal2 (fun x y => x :: y) _ IH).
  apply tenv_lets; [exact hc|]. exact (penv_agree _ _ _ _ _ _ hp).
Qed.

Lemma or_right (kn c : kername) (b : bool) : b -> (kn == c) || b.
Proof. intros ->. now rw orb_true_r. Qed.

Lemma params_sat {cf : checker_flags} (Σ : global_env_ext) g
    (hsnd : forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Pty Σ g Γ t T) Γ v bs :
  All_local_env (lift_typing typing Σ) Γ -> satisfies v (global_ext_constraints Σ) ->
  tsat g v (List.rev Γ) junk bs -> sat_ctx g v (tenv g v (List.rev Γ) junk bs) Γ.
Proof.
  intros hΓ hv hs.
  assert (hw : All_local_env (lift_typing1 (fun Δ t T => (Σ ;;; Δ |- t : T) × Pty Σ g Δ t T)) ([] ,,, Γ)).
  { rw app_context_nil_l. eapply All_local_env_impl; [exact hΓ|]. intros Δ j hj.
    eapply lift_typing_impl; [exact hj|]. intros t T h. exact (h, hsnd _ _ _ h). }
  destruct (wfl_sat Σ g [] Γ hw) as [h].
  pose proof (h v _ hv ttS (tsat_sat_ass g v Γ junk bs hs)) as hc. rw app_nil_r in hc. exact hc.
Qed.

(** The indices of a type of a block are in the fragment, under its
    parameters: its arity is typed. *)
Lemma ind_indices_closed {cf : checker_flags} (Σ : global_env_ext) g
    (hsnd : forall Γ t T, Σ ⨾ Γ ⊢ t : T -> Pty Σ g Γ t T) kn mdecl i idecl :
  on_ind_body (lift_typing typing) Σ kn mdecl i idecl ->
  tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices)).
Proof.
  intros hb. destruct (onArity hb) as [_ [s [hty _]]]. destruct (hsnd _ _ _ hty) as [hw _]. cbn in hw.
  rw (ind_arity_eq hb) in hw. destruct (wfm_it_mkProd _ _ _ _ _ hw) as [_ hw2].
  destruct (wfm_it_mkProd _ _ _ _ _ hw2) as [h _]. rw Nat.add_0_r in h. exact h.
Qed.

Lemma genv_agree_weaken (P Q : kername -> bool) g1 g2 :
  (forall c, Q c -> P c) -> genv_agree P g1 g2 -> genv_agree Q g1 g2.
Proof.
  intros hqp [hc [hi [hk hb]]]. split; [|split; [|split]]; intros *; intros h.
  - exact (hc _ _ _ (hqp _ h)).
  - exact (hi _ _ _ _ (hqp _ h)).
  - exact (hk _ _ _ _ _ (hqp _ h)).
  - exact (hb _ _ _ _ _ _ (hqp _ h)).
Qed.

(** The arities, read off a family [X] of the block's types: sound as soon
    as the fibres of [X] are in their sorts. *)
Definition gAr (rest : global_declarations) kn mdecl (X : vfam) : genv :=
  gV (block_base (genv_of rest) kn (arities_decl mdecl)) kn mdecl X.

(** Both views expose only pending arities to typing. The completed view
    retains the original constructor/branch interpretation, which is useful
    for relating staged source proofs to the global block fixed point. *)
Definition gAr_source (completed : bool) (rest : global_declarations) kn mdecl (X : vfam) : genv :=
  gV (block_base (genv_of rest) kn (if completed then mdecl else arities_decl mdecl)) kn mdecl X.



Lemma variant_arities kn mdecl : variant_decl kn (arities_decl mdecl).
Proof.
  apply Forall_forall. intros x hx. cbn in hx.
  apply in_map_iff in hx as [y [<- _]]. cbn. constructor.
Qed.

Lemma plain_tel_ctor kn mdecl i idecl k cdecl :
  plain_positivity kn mdecl -> nth_error mdecl.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  plain_tel kn (cdecl.(cstr_args) ++ mdecl.(ind_params)).
Proof.
  intros [hpar hb] hn hk. apply (proj2 (List.Forall_app _ _ _)). split.
  - have h := proj1 (Forall_forall _ _) hb idecl (nth_error_In _ _ hn).
    exact (proj1 (Forall_forall _ _) h cdecl (nth_error_In _ _ hk)).
  - eapply Forall_impl; [exact hpar|]. intros d [h1 h2]. split; [exact h2|].
    intros _. now rw h1.
Qed.

Lemma postel_of_ctor {cf : checker_flags} Σ kn mdecl i idecl ind_indices cdecl cunivs :
  plain_tel kn (cdecl.(cstr_args) ++ mdecl.(ind_params)) ->
  on_constructor (lift_typing typing) Σ kn mdecl i idecl ind_indices cdecl cunivs ->
  comparison_positive_constructor (convSpec0 typing) Σ kn mdecl i [] cdecl.(cstr_type) ->
  postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl).
Proof.
  intros hpl oc h. rw (cstr_eq oc) -it_mkProd_or_LetIn_app in h.
  have h' := postel_of _ kn mdecl i _ [] _ _ _ eq_refl hpl h.
  unfold ptel, ctel. rw -List.rev_app_distr. exact h'.
Qed.

(** ** The generic block development

    Run 221: one development for a model [g] of the environment before a
    declaration, [genv_model Sp], where the premise [Sp] of [gm_sub] and
    [gm_rec] follows from the universe constraints ([hS]) and survives the
    removal of the head declaration ([hSu]).  The ordinary development
    ([env_model], [genv_of], trivial [Sp]) and the realized one ([G],
    [genv_model Sp], [Sp] the universe constraints) are its instances. *)
Module GM.

Section Gen.
Context {g : genv} (Sp : global_env -> universes_decl -> valuation -> Prop)
  (hS : forall Σ φ v, satisfies v (global_ext_constraints (Σ, φ)) -> Sp Σ φ v)
  (hSu : forall univs d rest retro φ v,
     Sp (mk_global_env univs (d :: rest) retro) φ v -> Sp (mk_global_env univs rest retro) φ v)
  (GS : forall cf : checker_flags, @guard_sound cf).

(** What an inductive block, checked against the environment [Σr] before
    it, provides: its terms are in scope, its constructors' arguments are
    small when the type is not a proposition, its eliminations are those of
    a singleton when it is, its relevance is that of a proposition when it
    is irrelevant, and the types of its recursive arguments have domains and
    indices that do not mention it and conclude at its own instance. *)
Record block_ok {cf : checker_flags} (Σr : global_env) (g : genv) (kn : kername)
    (mdecl : mutual_inductive_body) : Type := {
  bo_udecl : on_udecl Σr.(universes) mdecl.(ind_universes);
  bo_params : tclosed (declared_name Σr) 0 (List.rev mdecl.(ind_params));
  bo_closed : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    ind_closed (fun c => (kn == c) || declared_name Σr c) mdecl idecl;
  bo_small : forall i idecl k cdecl v pv, nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (block_step g kn mdecl) v (ptel mdecl) junk pv ->
    Box (tsmall (block_step g kn mdecl) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (block_step g kn mdecl) v mdecl pv));
  bo_single_ctors : forall i idecl (s : sort) k cdecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  bo_single_args : forall i idecl (s : sort) cdecl v pv bs,
    nth_error mdecl.(ind_bodies) i = Some idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (block_step g kn mdecl) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (block_step g kn mdecl) v (ctel cdecl) (penv (block_step g kn mdecl) v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs);
  bo_irr : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort);
  bo_pos : forall i idecl k cdecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl);
  bo_proj_rec : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl -> idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl kn i idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args)));
  bo_field_prop : forall i idecl cdecl v pv bs, nth_error mdecl.(ind_bodies) i = Some idecl ->
    idecl.(ind_projs) <> [] -> nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (block_step g kn mdecl) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (block_step g kn mdecl) v (ctel cdecl) (penv (block_step g kn mdecl) v mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    Box (nth j bs ∅ ≡ ∅);
  bo_recarg : forall i idecl k cdecl q dd Δd ind' u' args' s',
    nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn ->
    dom_noocc kn dd.(decl_type) /\ u' = abstract_ind_instance mdecl /\ forallb (no_ind_occ kn) args';
  bo_idxcl : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    tclosed (declared_name Σr) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices));
  bo_cidx : forall i idecl k cdecl v pv bs, nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (block_step g kn mdecl) v (ptel mdecl) junk pv ->
    tsat (block_step g kn mdecl) v (ctel cdecl) (penv (block_step g kn mdecl) v mdecl pv) bs ->
    Box (tsat (block_step g kn mdecl) v (List.rev idecl.(ind_indices)) (penv (block_step g kn mdecl) v mdecl pv)
           (cindices (block_step g kn mdecl) v mdecl cdecl pv bs));
  (** A block with a variance denotes one set at two instances that differ
      at its irrelevant levels only, where the parameters fit at both. *)
  bo_var : forall vr i idecl u u' v v' args, mdecl.(ind_variance) = Some vr ->
    nth_error mdecl.(ind_bodies) i = Some idecl ->
    satisfies (subst_instance_valuation u v) (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    satisfies (subst_instance_valuation u' v') (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v') ->
    pars_fit (block_step g kn mdecl) mdecl (subst_instance_valuation u v) args ->
    pars_fit (block_step g kn mdecl) mdecl (subst_instance_valuation u' v') args ->
    Box ((block_step g kn mdecl).(g_ind) (mkInd kn i) u v args ≡ (block_step g kn mdecl).(g_ind) (mkInd kn i) u' v' args)
}.

(** What a declaration, checked against the environment before it, provides:
    a constant's value inhabits its type (for an axiom, the type contains
    the element [ZFchoice] chooses), an inductive block is supported and
    satisfies [block_ok]. *)
Definition decl_ok {cf : checker_flags} (Σr : global_env) (g : genv) (kn : kername) (d : global_decl) : Type :=
  match d with
  | ConstantDecl cb =>
    on_udecl Σr.(universes) cb.(cst_universes) ×
    wfm (declared_name Σr) 0 cb.(cst_type) ×
    (forall b, cb.(cst_body) = Some b -> wfm (declared_name Σr) 0 b) ×
    (forall k, cb.(cst_quot) = Some k -> cb.(cst_body) = None /\ exists q m e, cb.(cst_type) = quot_type q m e k) ×
    Box (cb.(cst_quot) = Some QuotLift -> forall u v, lift_ok (g) (subst_instance_valuation u v) cb.(cst_type)) ×
    Box (forall v, satisfies v (global_ext_constraints (Σr, cst_universes cb)) ->
           const_val (g) v cb ∈ interp (g) v (fun _ => ∅) cb.(cst_type))
  | InductiveDecl mdecl => supported_decl kn mdecl × block_ok Σr g kn mdecl
  end.


(** The block's own global interpretation agrees with the one before it on
    the declarations before it. *)
Lemma gV_agree_rest univs retro kn m rest R :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro))
    (gV (block_base (g) kn m) kn m R) (g).
Proof.
  intros hfresh.
  have fr : forall c, declared_name (mk_global_env univs rest retro) c -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn) as [e|]; [|reflexivity].
    exfalso. exact (declared_name_fresh univs retro kn rest c hfresh hc e). }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind u v args hc. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of. now rw (fr _ hc).
Qed.

(** The fields that are proofs of a value of a record hold the one proof,
    where the universe constraints hold. *)
Lemma block_projs_ok {cf : checker_flags} univs retro kn m rest
    (bo : block_ok (mk_global_env univs rest retro) g kn m) idecl i w args x :
  nth_error m.(ind_bodies) i = Some idecl ->
  satisfies w (global_ext_constraints (mk_global_env univs rest retro, m.(ind_universes))) ->
  pars_fit (block_step g kn m) m w args ->
  x ∈ ind_sem_v (block_step g kn m) m idecl w args ->
  projs_ok idecl x.
Proof.
  intros hn hw [hle hp] hx. unfold projs_ok.
  destruct (Sort.is_propositional (ind_sort idecl)) eqn:hip; [exact ttS|].
  intros j pdecl hj hps.
  have hne : idecl.(ind_projs) <> [] by (intros e; rw e in hj; destruct j; discriminate).
  destruct (bo_proj_rec _ _ _ _ bo i idecl hn hne) as [cdecl [hcs [hop _]]].
  destruct (proj_sort_eq {| inductive_mind := kn; inductive_ind := i |} _ _ _ _ _ hop hj) as [hjl hsj].
  have hnp := ic_npars _ _ _ (bo_closed _ _ _ _ bo i idecl hn).
  destruct (Nat.leb_spec m.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
  apply in_ind_sem_v in hx. destruct hx as [k [bs [ex hfit]]].
  unfold ctor_fits in hfit. rw hcs in hfit. destruct k as [|k]; [|destruct k; destruct hfit].
  cbn in hfit. destruct hfit as [hbl [hbs _]]. apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
  have hpv : #|firstn m.(ind_npars) args| = context_assumptions m.(ind_params) by (rw length_firstn; lia).
  destruct (bo_field_prop _ _ _ _ bo i idecl cdecl w _ bs hn hne (f_equal (fun l => nth_error l 0) hcs)
              hw hpv hp hbl' hbs j ltac:(lia) ltac:(now rw -hsj)) as [h].
  refine (trans (fequal (fun y => dnth j (psnd y)) ex) _).
  exact (trans (proj_dnth idecl j bs hip ltac:(lia)) h).
Qed.

Section Rec.
  Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
    (kn : kername) (m : mutual_inductive_body) (rest : global_declarations).
  Context (hfresh : fresh_global kn rest).
  Context (bo : block_ok (mk_global_env univs rest retro) g kn m).
  Context (hno : block_noocc kn m = false).
  Context (gok : genv_ok g).

  Abbreviation g0 := (block_base (g) kn m).
  Abbreviation L := (block_lfp g0 kn m).

  Lemma rec_hpar R R' w : tagree (gV g0 kn m R) w (gV g0 kn m R') w (ptel m).
  Proof.
    apply (tagree_tclosed (declared_name (mk_global_env univs rest retro)) _ _ w 0).
    - exact (genv_agree_trans _ _ _ _ (gV_agree_rest univs retro kn m rest R hfresh)
               (genv_agree_sym _ _ _ (gV_agree_rest univs retro kn m rest R' hfresh))).
    - exact (bo_params _ _ _ _ bo).
  Qed.

  Lemma rec_npars i idecl : nth_error m.(ind_bodies) i = Some idecl ->
    m.(ind_npars) = context_assumptions m.(ind_params).
  Proof. intros hn. exact (ic_npars _ _ _ (bo_closed _ _ _ _ bo i idecl hn)). Qed.

  Lemma rec_ind_eq ind idecl u v args :
    satisfies (subst_instance_valuation u v)
      (global_ext_constraints (mk_global_env univs rest retro, m.(ind_universes))) ->
    ind_sem_v (block_step g kn m) m idecl (subst_instance_valuation u v) args ⊂
      bbnd m (subst_instance_valuation u v) (inductive_ind ind) ->
    inductive_mind ind = kn ->
    nth_error m.(ind_bodies) (inductive_ind ind) = Some idecl ->
    pars_fit (block_step g kn m) m (subst_instance_valuation u v) args ∨
      exS ZFSet (fun x => x ∈ (block_step g kn m).(g_ind) ind u v args) ->
    (block_step g kn m).(g_ind) ind u v args ≡
    ind_sem (block_step g kn m) m idecl u v args.
  Proof.
    intros hw hb em hn hpre.
    assert (hpo : forall x,
      pars_fit (block_step g kn m) m (subst_instance_valuation u v) args ->
      x ∈ ind_sem_v (block_step g kn m) m idecl (subst_instance_valuation u v) args ->
      projs_ok idecl x).
    { intros x hf hx. exact (block_projs_ok univs retro kn m rest bo idecl _ _ args x hn hw hf hx). }
    rw (block_step_rec g kn m hno) in hpre hb hpo |- *.
    rw ind_sem_v_eq. cbn [g_ind gV] in hpre |- *. rw em eqb_refl in hpre |- *.
    set (w := subst_instance_valuation u v) in *.
    have hg0 := block_base_ok (g) kn m gok.
    have hnp := rec_npars _ _ hn.
    have hpos := bo_pos _ _ _ _ bo.
    assert (hfit : (if m.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
                   tsat (gV g0 kn m L) w (ptel m) junk (firstn m.(ind_npars) args)).
    { destruct hpre as [[hle hp]|[x hx]]; [split; [exact hle|exact hp]|].
      destruct (fib_lfp_params g0 kn m hg0 hnp rec_hpar hpos w _ idecl args x hn hx) as [h1 [h2 _]].
      split; [exact h1|exact h2]. }
    destruct hfit as [hle hp].
    destruct (Nat.leb_spec m.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
    apply (fib_lfp g0 kn m hg0 hnp rec_hpar hpos w _ idecl args hn hle' hp); [exact hb|].
    intros x hx. apply hpo; [split; [|exact hp]|exact hx].
    destruct (Nat.leb_spec m.(ind_npars) #|args|); [exact ttS|lia].
  Qed.

  (** A relevant type of the block is bounded by its universe, where the
      universe constraints hold and its parameters fit. *)
  Lemma rel_ind_bound idecl j w args :
    nth_error m.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
    satisfies w (global_ext_constraints (mk_global_env univs rest retro, m.(ind_universes))) ->
    pars_fit (block_step g kn m) m w args ->
    ind_sem_v (block_step g kn m) m idecl w args ⊂ bbnd m w j.
  Proof.
    intros hn hrel hw [hle hp] x hx. unfold bbnd. rw hn hrel.
    apply ZFincomp in hx. destruct hx as [hx _]. refine (ZFuniv_trans _ _ _ hx _).
    have hnp := rec_npars _ _ hn.
    destruct (Nat.leb_spec m.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
    have hpv : #|firstn m.(ind_npars) args| = context_assumptions m.(ind_params)
      by (rw length_firstn; lia).
    unfold ind_carrier. rw hrel.
    apply union_list_in_univ. apply all_in_mapi_rec. intros k cdecl hk. cbn.
    destruct (bo_small _ _ _ _ bo j idecl k cdecl w _ hn hk hw hrel hpv hp) as [hs].
    have ht := tset_in_univ _ _ _ _ _ hs.
    apply repl_in_univ; [exact ht|].
    intros e he. apply setMkPair_sorting; [apply tag_in_univ|].
    exact (ZFuniv_trans _ _ _ he ht).
  Qed.

  Lemma rec_sub ind idecl u v args x :
    inductive_mind ind = kn -> nth_error m.(ind_bodies) (inductive_ind ind) = Some idecl ->
    x ∈ (block_step g kn m).(g_ind) ind u v args ->
    pars_fit (block_step g kn m) m (subst_instance_valuation u v) args ∧
    x ∈ ind_sem (block_step g kn m) m idecl u v args ∧ projs_ok idecl x.
  Proof.
    intros em hn hx. rw (block_step_rec g kn m hno) in hx |- *.
    rw ind_sem_v_eq. cbn [g_ind gV] in hx. rw em eqb_refl in hx.
    have hg0 := block_base_ok (g) kn m gok.
    destruct (fib_lfp_params g0 kn m hg0 (rec_npars _ _ hn) rec_hpar (bo_pos _ _ _ _ bo)
                _ _ idecl args x hn hx) as [h1 [h2 [h3 h4]]].
    split; [split; [exact h1|exact h2]|split; [exact h3|exact h4]].
  Qed.

  (** Induction on the values of the block, along its least fixed point:
      the family of the values of the least fixed point of which [P] holds
      at the valuation of the instance is closed under the block's
      operator.  A recursive argument of a constructor whose arguments
      fit in that family, read at a tuple of its domains, is in the
      family at the block's own instance, which agrees with the valuation
      of the instance when the instance has the right length. *)
  Lemma rec_ind
    (hlets : forall i idecl, nth_error m.(ind_bodies) i = Some idecl ->
       Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                              cdecl.(cstr_args)) idecl.(ind_ctors))
    u v P j a x :
    #|u| = #|abstract_instance m.(ind_universes)| ->
    rec_step (block_step g kn m) kn m u v P ->
    x ∈ (block_step g kn m).(g_ind)
          {| inductive_mind := kn; inductive_ind := j |} u v a ->
    P j a x.
  Proof.
    intros hu H hx. rw (block_step_rec g kn m hno) in H hx.
    cbn [g_ind gV inductive_mind inductive_ind] in hx. rw eqb_refl in hx.
    apply ZFincomp in hx. destruct hx as [_ hx].
    have hg0 := block_base_ok (g) kn m gok.
    have hpos := bo_pos _ _ _ _ bo.
    destruct (nth_error m.(ind_bodies) 0) as [idecl0|] eqn:hn0.
    2:{ assert (hnil : m.(ind_bodies) = []) by (destruct (ind_bodies m); [reflexivity|discriminate]).
        assert (hf : vfam_le (blockΨ g0 kn m (fun _ _ _ _ => FalseS)) (fun _ _ _ _ => FalseS)).
        { intros w1 j1 a1 x1. unfold blockΨ. rw hnil. destruct j1; intros h; exact h. }
        destruct (block_lfp_least g0 kn m (fun _ _ _ _ => FalseS) (fun _ _ _ _ _ _ h => h) hf _ _ _ _ hx). }
    have hnp := rec_npars _ _ hn0.
    set (w := subst_instance_valuation u v) in *.
    pose (R := fun w1 j1 a1 x1 => L w1 j1 a1 x1 ∧ (vagree w1 w -> P j1 a1 x1)).
    assert (hRi : vfam_inv R).
    { intros w1 w2 h12 j1 a1 x1 [h1 h2]. split; [exact (block_lfp_inv _ _ _ w1 w2 h12 j1 a1 x1 h1)|].
      intros h2w. apply h2. exact (vagree_trans'' _ _ _ h12 h2w). }
    assert (hRl : vfam_le R L) by (intros w1 j1 a1 x1 h; exact (fstS h)).
    assert (hRc : vfam_le (blockΨ g0 kn m R) R).
    { intros w1 j1 a1 x1 h. split.
      - apply (block_lfp_closed g0 kn m hnp rec_hpar hpos).
        exact (blockΨ_mono g0 kn m hnp rec_hpar hpos R _ hRl w1 j1 a1 x1 h).
      - intros hw. have h1 := blockΨ_inv g0 kn m hg0 R hRi w1 w hw j1 a1 x1 h.
        unfold blockΨ in h1. destruct (nth_error (ind_bodies m) j1) as [idecl|] eqn:hn; [|destruct h1].
        destruct h1 as [hle [hp [hxs _]]].
        apply in_ind_sem_v in hxs. destruct hxs as [k [bs [ex hfit]]].
        destruct (Nat.leb_spec m.(ind_npars) #|a1|) as [hle'|]; [|destruct hle].
        have hpv : #|firstn (ind_npars m) a1| = ind_npars m by (rw length_firstn; lia).
        have hfitL := ctor_fits_vmono g0 kn m hnp hpos R L w j1 idecl _ _ k bs hRl hn hpv hp hfit.
        have hpL := tsat_agree _ _ _ _ _ _ _ _ (rec_hpar R L w) (fun _ => eqS_refl _) hp.
        unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
        destruct hfit as [_ [hts _]].
        assert (hl : Forall (fun d => option_default
                       (fun b => Box (forall E, interp (gV g0 kn m R) w E b ≡ interp (gV g0 kn m L) w E b))
                       d.(decl_body) True) (ctel cdecl)).
        { have hl := hlets _ _ hn. eapply Forall_forall in hl; [|exact (nth_error_In _ _ hk)].
          unfold ctel. apply Forall_rev. eapply Forall_impl; [exact hl|]. intros dd hdd.
          destruct (decl_body dd) as [b|] eqn:eb; [|exact I]. cbn. rw eb in hdd. cbn in hdd.
          constructor. intros E.
          exact (interp_genv_noocc (gV g0 kn m R) (gV g0 kn m L) _ b E kn (fun c u v => eqS_refl _) (gV_agree g0 kn m R L) hdd). }
        pose proof (tenv_lets _ _ _ _ _ _ bs hl (penv_agree _ _ _ _ _ (firstn (ind_npars m) a1) (rec_hpar R L w))) as hE.
        have hP := H j1 idecl k cdecl _ _ bs hn hk hpv hpL hfitL.
        rw firstn_skipn in hP. refine (transpS (fun y => P j1 a1 y) (sym ex) (hP _)).
        intros q dd Δd ind' u' args' s' hq hb hd hm e he _.
        destruct (bo_recarg _ _ _ _ bo _ _ _ _ _ _ _ _ _ _ _ hn hk hq hb hd hm) as [hdom [-> hargs]].
        have hql := nth_error_Some_length hq.
        assert (hq' : nth_error (ctel cdecl) (#|cstr_args cdecl| - S q) = Some dd).
        { unfold ctel. rw -nth_error_rev; [exact hql|exact hq]. }
        have hmem := tsat_nth _ _ _ _ _ _ _ hts hq' hb.
        have hlen : #|ctel cdecl| = #|cstr_args cdecl| by (unfold ctel; now rw List.length_rev).
        have e1 : #|cstr_args cdecl| - S (#|cstr_args cdecl| - S q) = q by lia.
        have e2 : #|cstr_args cdecl| - (#|cstr_args cdecl| - S q) = S q by lia.
        rw hlen e1 e2 in hmem.
        pose proof (dsetp_noocc (gV g0 kn m L) (gV g0 kn m R) w kn #|Δd| dd.(decl_type) _ _
                      (fun c u v => eqS_refl _) (gV_agree g0 kn m L R) hdom (fun i => sym (hE (S q + i))))
          as hds.
        have hres := uncn_in_p _ _ _ _ _ _ _ hmem (transpS (fun X => e ∈ X) hds he).
        rw (decompose_prods_concl_interp _ _ _ _ _ _ _ _ hd) in hres.
        cbn [interp g_ind gV] in hres. rw hm eqb_refl in hres.
        apply ZFincomp in hres. destruct hres as [_ hres].
        have hR := hRi _ _ (vagree_abstract m u v hu) _ _ _ hres.
        pose proof (trans (map_interp_noocc (gV g0 kn m R) (gV g0 kn m L) _ _ _ _ (fun c u v => eqS_refl _) (gV_agree g0 kn m R L) hargs)
                      (map_interp_env (gV g0 kn m L) w _ _ args' (tenvn_ext #|Δd| _ _ e (fun i => hE (S q + i)))))
          as eargs.
        pose proof (fequal (fun f => uncn #|Δd| dd.(decl_type) f e) (hE q)) as eunc.
        exact (transp2S (fun l y => P _ l y) eargs eunc (sndS hR (vagree_refl' w))). }
    exact (sndS (block_lfp_least g0 kn m R hRi hRc w j a x hx) (vagree_refl' w)).
  Qed.

  Lemma rec_noctors ind idecl u v args x :
    inductive_mind ind = kn -> nth_error m.(ind_bodies) (inductive_ind ind) = Some idecl ->
    idecl.(ind_ctors) = [] ->
    x ∈ (block_step g kn m).(g_ind) ind u v args -> FalseS.
  Proof.
    intros em hn hc hx. rw (block_step_rec g kn m hno) in hx. cbn [g_ind gV] in hx. rw em eqb_refl in hx.
    have hg0 := block_base_ok (g) kn m gok.
    destruct (fib_lfp_params g0 kn m hg0 (rec_npars _ _ hn) rec_hpar (bo_pos _ _ _ _ bo) _ _ idecl args x hn hx)
      as [_ [_ [h _]]].
    apply in_ind_sem_v in h. destruct h as [k [bs [_ hf]]].
    unfold ctor_fits in hf. rw hc in hf. destruct k; destruct hf.
  Qed.
End Rec.

(** Extending a modelled environment by a declaration that checks against it. *)
Theorem env_model_cons {cf : checker_flags} univs retro kn d rest (Σ0 : global_env) :
  wf Σ0 -> Σ0.(universes) = univs -> fresh_global kn rest ->
  genv_model Sp (mk_global_env univs rest retro) g ->
  decl_ok (mk_global_env univs rest retro) g kn d ->
  genv_model Sp (mk_global_env univs ((kn, d) :: rest) retro) (step_of g kn d).
Proof.
  intros wf0 e0 hfresh IH hdecl.
  pose proof (gm_ok _ _ _ IH) as hg0. pose proof (step_ok g kn d hg0) as hg1.
  pose proof (genv_agree_sym _ _ _ (step_agree_fresh (g:=g) univs retro kn d rest hfresh)) as hgf.
  pose proof (genv_agree_sym _ _ _ (step_agree_other (g:=g) kn d rest)) as hgo.
  assert (hagree : forall ind m idecl v,
    declared_inductive (mk_global_env univs ((kn, d) :: rest) retro) ind m idecl ->
    (ind.(inductive_mind) = kn -> block_noocc kn m = true) ->
    ind_agree (g) v (step_of g kn d) v m idecl).
  { intros ind m idecl v [hdm hn] hno.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[_ hdm']].
    - destruct hdecl as [_ bo].
      apply (ind_agree_noocc (declared_name (mk_global_env univs rest retro)) _ _ v kn m idecl hgf
               (bo_params _ _ _ _ bo) (fun c u v => eqS_refl _) hgo).
      exact (block_noocc_ctors _ _ _ _ (hno em) hn).
    - exact (ind_agree_closed _ _ _ v m idecl hgf (gm_closed _ _ _ IH ind m idecl (conj hdm' hn))). }
  constructor.
  - exact hg1.
  - intros c cb hc.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [hwty [hwb _]]].
      split; [exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) hwty)|].
      intros b e. exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (hwb b e)).
    + destruct (gm_wfm _ _ _ IH c cb hc') as [h1 h2]. split.
      * exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) h1).
      * intros b hb. exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (h2 b hb)).
  - intros φ c cb u v γ hc hcu hv. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [hud [hwty [_ [_ [_ [hsem]]]]]].
      rw step_head.
      have hv' := instance_valuation_satisfies (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro)
                    Σ0 φ (cst_universes cb) u v wf0 e0 hud hcu hv.
      refine (transpS (fun X => _ ∈ X) _ (hsem _ hv')).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hg1))).
      refine (trans _ (sym (interp_step_fresh (g:=g) univs retro kn _ rest _ γ 0 _ hfresh hwty))).
      apply (interp_closed _ _ 0 _ _ _ _ hwty). intros n hn. lia.
    + destruct (gm_type _ _ _ IH φ c cb u v γ hc' hcu hv) as [h].
      rw step_fresh; [exact hne|].
      destruct (gm_wfm _ _ _ IH c cb hc') as [hwty _].
      refine (transpS (fun X => _ ∈ X) _ h).
      refine (trans (interp_subst_instance _ _ _ _ _ hg0) _).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hg1))).
      exact (sym (interp_step_fresh (g:=g) univs retro kn d rest _ γ 0 _ hfresh hwty)).
  - intros c cb b u v γ hc hb. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [_ [hwb _]]]. have hwb' := hwb b hb.
      rw step_head. unfold const_val. rw hb.
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hg1))).
      refine (trans _ (sym (interp_step_fresh (g:=g) univs retro kn _ rest _ γ 0 _ hfresh hwb'))).
      apply (interp_closed _ _ 0 _ _ _ _ hwb'). intros n hn. lia.
    + destruct (gm_body _ _ _ IH c cb b u v γ hc' hb) as [h].
      rw step_fresh; [exact hne|].
      destruct (gm_wfm _ _ _ IH c cb hc') as [_ hwb].
      refine (trans h _).
      refine (trans (interp_subst_instance _ _ _ _ _ hg0) _).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hg1))).
      exact (sym (interp_step_fresh (g:=g) univs retro kn d rest _ γ 0 _ hfresh (hwb b hb))).
  - intros c cb k u v hc hk. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [hwty [_ [hq _]]]]. destruct (hq k hk) as [hb _].
      rw step_head. unfold const_val. rw hb hk.
      exact (sym (quot_val_ext _ _ _ _ _ (fun k t γ h => interp_step_fresh univs retro kn _ rest _ γ k t hfresh h)
        (wfm_prod _) _ _ hwty)).
    + destruct (gm_quot _ _ _ IH c cb k u v hc' hk) as [h].
      rw step_fresh; [exact hne|].
      destruct (gm_wfm _ _ _ IH c cb hc') as [hwty _].
      refine (trans h _).
      exact (sym (quot_val_ext _ _ _ _ _ (fun k t γ h => interp_step_fresh univs retro kn d rest _ γ k t hfresh h)
        (wfm_prod _) _ _ hwty)).
  - intros c cb k hc hk.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [_ [_ [hq _]]]]. exact (hq k hk).
    + exact (gm_quot_ty _ _ _ IH c cb k hc' hk).
  - intros c cb u v hc hk. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [hwty [_ [_ [[hl] _]]]]].
      exact (lift_ok_ext _ _ _ _ _ (fun k t γ h => interp_step_fresh univs retro kn _ rest _ γ k t hfresh h)
        (wfm_prod _) _ hwty (hl hk u v)).
    + destruct (gm_quot_lift _ _ _ IH c cb u v hc' hk) as [h].
      destruct (gm_wfm _ _ _ IH c cb hc') as [hwty _].
      exact (lift_ok_ext _ _ _ _ _ (fun k t γ h => interp_step_fresh univs retro kn d rest _ γ k t hfresh h)
        (wfm_prod _) _ hwty h).
  - intros φ ind m idecl u v args hd hinf hu hv hpf. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun _ => hno).
        refine (trans _ (ind_sem_agree _ _ _ _ _ _ _ _ _ ha)).
        cbn. unfold ind_of. rw em eqb_refl hno hn. apply comp_true. intros x hx. split.
        -- destruct hpf as [hle hp]. split; [exact hle|].
           exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp).
        -- refine (block_projs_ok univs retro kn m rest bo idecl _ _ args x hn _ _ _).
           ++ exact (instance_valuation_satisfies (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
                       Σ0 φ _ u v wf0 e0 (bo_udecl _ _ _ _ bo) hu hv).
           ++ exact hpf.
           ++ exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) hx).
      * refine (rec_ind_eq univs retro kn m rest hfresh bo hno hg0 ind idecl u v args _ _ em hn (orS_introl _ _ hpf)).
        { exact (instance_valuation_satisfies (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
                   Σ0 φ _ u v wf0 e0 (bo_udecl _ _ _ _ bo) hu hv). }
        destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
        -- exact (ind_sem_v_prop_sub _ _ _ _ _ _ hn (proj1 (prop_block_body _ _ _ _ hpb hn))).
        -- apply (rel_ind_bound univs retro kn m rest bo idecl _ _ args hn
                    (rel_block_relevant _ _ _ _ hrb hn)); [|exact hpf].
           exact (instance_valuation_satisfies (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
                    Σ0 φ _ u v wf0 e0 (bo_udecl _ _ _ _ bo) hu hv).
    + have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      refine (trans _ (ind_sem_agree _ _ _ _ _ _ _ _ _ ha)).
      destruct (step_agree_other (g:=g) kn d rest) as [_ [hi _]].
      refine (trans (hi ind u v args (neq_negb _ _ hne)) _).
      assert (hpf' : pars_fit (g) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (gm_ind _ _ _ IH φ ind m idecl u v args (conj hdm' hn) hinf hu hv hpf') as [h]. exact h.
  - intros φ ind m idecl u v args x hd hinf hsat hx. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun _ => hno).
        assert (hx2 : x ∈ { y ϵ ind_sem (g) m idecl u v args ∣
                              pars_fit (g) m (subst_instance_valuation u v) args ∧
                              projs_ok idecl y }).
        { revert hx. cbn. unfold ind_of. rw em eqb_refl hno hn. intros hx. exact hx. }
        clear hx. apply ZFincomp in hx2. destruct hx2 as [hx [[hle hp] hpo]]. split; [|split].
        -- split; [exact hle|].
           exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
        -- exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) hx).
        -- exact hpo.
      * exact (rec_sub univs retro kn m rest hfresh bo hno hg0 ind idecl u v args x em hn hx).

    + have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      destruct (step_agree_other (g:=g) kn d rest) as [_ [hi _]].
      have hx' := transpS (fun X => x ∈ X) (hi ind u v args (neq_negb _ _ hne)) hx.
      destruct (gm_sub _ _ _ IH φ ind m idecl u v args x (conj hdm' hn) hinf (hSu _ _ _ _ _ _ hsat) hx') as [[[hle hp] [h hpo]]].
      split; [split; [exact hle|]|split; [exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) h)|exact hpo]].
      exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
  - intros ind m idecl u v args hd hni hpf. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * cbn. unfold ind_of. rw em eqb_refl hno hn.
        apply comp_sorted. apply ind_sem_noctors_sorted. destruct (ind_ctors idecl) eqn:hce; [reflexivity|].
        exfalso. apply hni. left. rw hce. discriminate.
      * have hc : ind_ctors idecl = [].
        { destruct (ind_ctors idecl) eqn:hce; [reflexivity|]. exfalso. apply hni. left. rw hce. discriminate. }
        assert (e : (block_step g kn m).(g_ind) ind u v args ≡ ∅).
        { apply ZFext; intros x hx; [|destruct (ZFinempty _ hx)].
          destruct (rec_noctors univs retro kn m rest hfresh bo hno hg0 ind idecl u v args x em hn hc hx). }
        refine (transpS (fun X => X ∈ _) (sym e) _). unfold interp_sort.
        destruct Sort.to_csort; [apply empty_in_power|apply empty_in_power|apply empty_in_univ].
    + have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      destruct (step_agree_other (g:=g) kn d rest) as [_ [hi _]].
      refine (transpS (fun X => X ∈ _) (sym (hi ind u v args (neq_negb _ _ hne))) _).
      assert (hpf' : pars_fit (g) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (gm_empty _ _ _ IH ind m idecl u v args (conj hdm' hn) hni hpf') as [h]. exact h.
  - intros ind m idecl u v args x hd hc hx. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * cbn in hx. unfold ind_of in hx. rw em eqb_refl hno hn in hx.
        apply ZFincomp in hx. destruct hx as [hx _].
        unfold ind_sem in hx. apply ZFincomp in hx. destruct (sndS hx) as [k [bs [_ hf]]].
        unfold ctor_fits in hf. rw hc in hf. destruct k; destruct hf.
      * exact (rec_noctors univs retro kn m rest hfresh bo hno hg0 ind idecl u v args x em hn hc hx).
    + destruct (step_agree_other (g:=g) kn d rest) as [_ [hi _]].
      have hx' := transpS (fun X => x ∈ X) (hi ind u v args (neq_negb _ _ hne)) hx.
      destruct (gm_noctors _ _ _ IH ind m idecl u v args x (conj hdm' hn) hc hx') as [h]. exact h.
  - intros ind k m idecl u v args [hdm hn]. constructor.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + cbn. try unfold ctor_of. rw em eqb_refl hn. reflexivity.
    + destruct (step_agree_other (g:=g) kn d rest) as [_ [_ [hk _]]].
      refine (trans (hk ind k u v args (neq_negb _ _ hne)) _).
      destruct (gm_ctor _ _ _ IH ind k m idecl u v args (conj hdm' hn)) as [h]. exact h.
  - intros ind k m idecl u v pv cv hd. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo].
      refine (trans (_ : _ ≡ branch_sem (g) m idecl k u v pv cv) _).
      { cbn. unfold branch_of. rw em eqb_refl hn. reflexivity. }
      destruct (block_noocc kn m) eqn:hno.
      * exact (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ (hagree ind m idecl _ hd (fun _ => hno))).
      * apply branch_sem_lets.
        -- exact (tagree_tclosed _ _ _ _ 0 _ hgf (bo_params _ _ _ _ bo)).
        -- intros cdecl hk. have hl := rec_block_lets _ _ _ _ (supported_rec _ _ hsup hno) hn.
           eapply Forall_forall in hl; [|exact (nth_error_In _ _ hk)].
           unfold ctel. apply Forall_rev. eapply Forall_impl; [exact hl|]. intros dd hdd.
           destruct (decl_body dd) as [b|] eqn:eb; [|exact I]. cbn. rw eb in hdd. cbn in hdd.
           constructor. intros E.
           exact (interp_genv_noocc (g) (block_step g kn m) _ b E kn (fun c u v => eqS_refl _) hgo hdd).
    + have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      refine (trans _ (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ ha)).
      destruct (step_agree_other (g:=g) kn d rest) as [_ [_ [_ hb]]].
      refine (trans (hb ind k u v pv cv (neq_negb _ _ hne)) _).
      destruct (gm_branch _ _ _ IH ind k m idecl u v pv cv (conj hdm' hn)) as [h]. exact h.
  - intros ind m idecl [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (ind_closed_impl _ _ _ _ (fun c h => h) (bo_closed _ _ _ _ bo _ _ hn)).
    + exact (ind_closed_impl _ _ _ _ (declared_name_cons _ _ _ _ _)
               (gm_closed _ _ _ IH ind m idecl (conj hdm' hn))).
  - intros kn' m hdm.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (bo_udecl _ _ _ _ bo).
    + exact (gm_udecl _ _ _ IH _ _ hdm').
  - intros ind m idecl k cdecl v pv hd hk hv hps hpv hf. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[hne hdm']].
    + destruct hdecl as [_ bo]. destruct (bo_small _ _ _ _ bo _ _ _ _ v pv hn hk hv hps hpv hf) as [h].
      exact h.
    + destruct (hagree ind m idecl v hd (fun e => match hne e with end)) as [hp hc].
      destruct (hc k cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      destruct (gm_small _ _ _ IH ind m idecl k cdecl v pv (conj hdm' hn) hk hv hps hpv hfr) as [hr].
      exact (tsmall_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) hr).
  - intros ind m idecl s k cdecl [hdm hn] hip hs hel hk.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (bo_single_ctors _ _ _ _ bo _ _ _ _ _ hn hip hs hel hk).
    + exact (gm_single_ctors _ _ _ IH ind m idecl s k cdecl (conj hdm' hn) hip hs hel hk).
  - intros ind m idecl s cdecl v pv bs hd hip hs hel hk hv hpv hf hbl hbs. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[hne hdm']].
    + destruct hdecl as [_ bo].
      destruct (bo_single_args _ _ _ _ bo _ _ _ _ v pv bs hn hip hs hel hk hv hpv hf hbl hbs) as [h].
      exact h.
    + destruct (hagree ind m idecl v hd (fun e => match hne e with end)) as [hp hc].
      destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      destruct (gm_single_args _ _ _ IH ind m idecl s cdecl v pv bs (conj hdm' hn) hip hs hel hk hv hpv
                  hfr hbl hbr) as [h].
      exact h.
  - intros ind m idecl [hdm hn] hirr.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (bo_irr _ _ _ _ bo _ _ hn hirr).
    + exact (gm_irr _ _ _ IH ind m idecl (conj hdm' hn) hirr).
  - intros ind m idecl [hdm hn] hne.
    destruct (inductive_mind ind == kn) eqn:hk.
    + have em := eqb_eq _ _ hk.
      have ed : d = InductiveDecl m.
      { destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ e]|[ne _]];
          [exact e|contradiction]. }
      subst d. destruct hdecl as [_ bo]. rw em. exact (bo_proj_rec _ _ _ _ bo _ _ hn hne).
    + have ne : inductive_mind ind <> kn by (intros e; rw e eqb_refl in hk; discriminate).
      have hdm' : declared_minductive (mk_global_env univs rest retro) (inductive_mind ind) m.
      { destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[e _]|[_ h]];
          [contradiction|exact h]. }
      exact (gm_proj_rec _ _ _ IH ind m idecl (conj hdm' hn) hne).
  - intros ind m idecl cdecl v pv bs hd hne hk hv hpv hf hbl hbs j hj hjs. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[hne' hdm']].
    + destruct hdecl as [_ bo].
      destruct (bo_field_prop _ _ _ _ bo _ _ _ v pv bs hn hne hk hv hpv hf hbl hbs j hj hjs) as [h].
      exact h.
    + destruct (hagree ind m idecl v hd (fun e => match hne' e with end)) as [hp hc].
      destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      destruct (gm_field_prop _ _ _ IH ind m idecl cdecl v pv bs (conj hdm' hn) hne hk hv hpv hfr hbl hbr j hj hjs)
        as [h].
      exact h.
  - intros kn' m m' h1 h2.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh h1) as [[e1 hd1]|[ne1 h1']];
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh h2) as [[e2 hd2]|[ne2 h2']].
    + rw hd1 in hd2. now injection hd2.
    + contradiction.
    + contradiction.
    + exact (gm_uniq _ _ _ IH _ _ _ h1' h2').
  - exact (gm_prim_free _ _ _ IH).
  - intros φ kn' m u v P hdm hsat hu H j a x hx. constructor.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[-> ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * (* a variant: its values are its constructors' values, whose arguments do not mention it *)
        revert hx. cbn. unfold ind_of. cbn [inductive_mind inductive_ind]. rw eqb_refl hno.
        destruct (nth_error (ind_bodies m) j) as [idecl|] eqn:hn; [|intros hx; destruct (ZFinempty _ hx)].
        intros hx. apply ZFincomp in hx. destruct hx as [hx [[hle hp] _]].
        apply ZFincomp in hx. destruct hx as [_ [k [bs [ex hfit]]]].
        have hd : declared_inductive (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
                    {| inductive_mind := kn; inductive_ind := j |} m idecl by (split; [exact hdm|exact hn]).
        have ha := hagree _ m idecl (subst_instance_valuation u v) hd (fun _ => hno).
        destruct (Nat.leb_spec m.(ind_npars) #|a|) as [hle'|]; [|destruct hle].
        have hpv : #|firstn (ind_npars m) a| = ind_npars m by (rw length_firstn; lia).
        have hfit' := ctor_fits_agree _ _ _ _ _ _ _ _ _ _ ha hfit.
        unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
        have hP := H j idecl k cdecl _ _ bs hn hk hpv
                     (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp) hfit'.
        rw firstn_skipn in hP. refine (transpS (fun y => P j a y) (sym ex) (hP _)).
        intros q dd Δd ind' u' args' s' hq hb hdec hm. exfalso.
        have hv := block_noocc_ctors _ _ _ _ hno hn.
        eapply Forall_forall in hv; [|exact (nth_error_In _ _ hk)].
        destruct hv as [hv _]. eapply Forall_forall in hv; [|exact (nth_error_In _ _ hq)].
        have hc := decompose_prods_noocc _ _ _ _ _ _ (proj1 hv) hdec. cbn in hc.
        rw hm eqb_refl in hc. discriminate.
      * exact (rec_ind univs retro kn m rest hfresh bo hno hg0
                 (fun i idecl hn => rec_block_lets _ _ _ _ (supported_rec _ _ hsup hno) hn) u v P j a x hu H hx).
    + have hcl : forall j idecl, nth_error (ind_bodies m) j = Some idecl ->
                   ind_closed (declared_name (mk_global_env univs rest retro)) m idecl
        by (intros j' idecl hn; exact (gm_closed _ _ _ IH {| inductive_mind := kn'; inductive_ind := j' |} m idecl
                                         (conj hdm' hn))).
      have H' := rec_step_agree _ _ _ kn' m u v P hgf (declared_name_In _ _ _ hdm') hcl H.
      destruct (step_agree_other (g:=g) kn d rest) as [_ [hi _]].
      have hx' := transpS (fun X => x ∈ X) (hi {| inductive_mind := kn'; inductive_ind := j |} u v a (neq_negb _ _ hne)) hx.
      destruct (gm_rec _ _ _ IH φ kn' m u v P hdm' (hSu _ _ _ _ _ _ hsat) hu H' j a x hx') as [h]. exact h.
  - intros ind m idecl k cdecl q dd Δd ind' u' args' s' [hdm hn] hk hq hb hd hm.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. rw em in hm.
      exact (proj1 (proj2 (bo_recarg _ _ _ _ bo _ _ _ _ _ _ _ _ _ _ _ hn hk hq hb hd hm))).
    + exact (gm_recarg _ _ _ IH ind m idecl k cdecl q dd Δd ind' u' args' s' (conj hdm' hn) hk hq hb hd hm).
  - intros ind m idecl [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (tclosed_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (bo_idxcl _ _ _ _ bo _ _ hn)).
    + exact (tclosed_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (gm_idxcl _ _ _ IH ind m idecl (conj hdm' hn))).
  - intros ind m idecl k cdecl v pv bs hd hk hv hpv hf hbs. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[hne hdm']].
    + destruct hdecl as [_ bo]. destruct (bo_cidx _ _ _ _ bo _ _ _ _ v pv bs hn hk hv hpv hf hbs) as [h]. exact h.
    + destruct (hagree ind m idecl v hd (fun e => match hne e with end)) as [hp hc].
      destruct (hc k cdecl hk) as [ht hci].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      destruct (gm_cidx _ _ _ IH ind m idecl k cdecl v pv bs (conj hdm' hn) hk hv hpv hfr hbr) as [hr].
      have hti := tagree_tclosed _ _ _ v _ _ hgf (gm_idxcl _ _ _ IH ind m idecl (conj hdm' hn)).
      have hr' := tsat_agree _ _ _ _ _ _ _ _ hti (penv_agree _ _ _ _ _ _ hp) hr.
      refine (transpS (fun l => tsat _ v _ _ l) _ hr').
      unfold cindices. refine (trans (hci _) _). apply map_interp_env.
      exact (tenv_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp)).
  - intros φ ind m idecl vr u u' v args hd hvr hu hu' hv hag hpf hpf'. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [_ bo]. destruct ind as [mind i]. cbn in em. subst mind.
      destruct (bo_var _ _ _ _ bo vr i idecl u u' v v args hvr hn
        (instance_valuation_satisfies (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
           Σ0 φ _ u v wf0 e0 (bo_udecl _ _ _ _ bo) hu hv)
        (instance_valuation_satisfies (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
           Σ0 φ _ u' v wf0 e0 (bo_udecl _ _ _ _ bo) hu' hv)
        hag hpf hpf') as [h]. exact h.
    + destruct (step_agree_other (g:=g) kn d rest) as [_ [hi _]].
      refine (trans (hi ind u v args (neq_negb _ _ hne)) _).
      refine (trans _ (sym (hi ind u' v args (neq_negb _ _ hne)))).
      have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      have ha' := hagree ind m idecl (subst_instance_valuation u' v) hd (fun e => match hne e with end).
      assert (hq : pars_fit g m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      assert (hq' : pars_fit g m (subst_instance_valuation u' v) args).
      { destruct hpf' as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha')) (fun _ => eqS_refl _) hp). }
      destruct (gm_var _ _ _ IH φ ind m idecl vr u u' v args (conj hdm' hn) hvr hu hu' hv hag hq hq') as [h].
      exact h.
Qed.


(** The arities of a block, which its constructors are checked against. *)
Lemma block_ok_arities {cf : checker_flags} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) ->
  genv_model Sp (mk_global_env univs rest retro) g ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  block_ok (mk_global_env univs rest retro) g kn (arities_decl mdecl).
Proof.
  intros wfr IH hud hoi.
  destruct (gm_sound_in Sp hS (GS _) _ _ (ind_universes mdecl) _ IH wfr eq_refl) as [snd _].
  have hp := wfl_tclosed _ _ snd _ (onParams hoi).
  split.
  - exact hud.
  - exact hp.
  - intros i idecl hn. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|]; [|discriminate]. cbn in hn. injection hn as <-.
    split; [exact (eq_sym (onNpars hoi))|exact (tclosed_impl _ _ _ _ (fun c h => or_right kn c _ h) hp)|].
    constructor.
  - intros i idecl k cdecl v pv hn hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. destruct k; cbn in hk; discriminate.
  - intros i idecl s k cdecl hn _ _ _ hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. destruct k; cbn in hk; discriminate.
  - intros i idecl s cdecl v pv bs hn _ _ _ hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. cbn in hk; discriminate.
  - intros i idecl hn hirr. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|] eqn:e; [|discriminate]. cbn in hn. injection hn as <-.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) e.
    pose proof (ind_relevance_compat hb) as h. cbn in hirr. rw hirr in h.
    exact (irrelevant_propositional _ h).
  - intros i idecl k cdecl hn hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-.
    destruct k; cbn in hk; discriminate.
  - intros i idecl hn hne. exfalso. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. now apply hne.
  - intros i idecl cdecl v pv bs hn hne. exfalso. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. now apply hne.
  - intros i idecl k cdecl q dd Δd ind' u' args' s' hn hk. exfalso. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-.
    destruct k; cbn in hk; discriminate.
  - intros i idecl hn. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|] eqn:e; [|discriminate]. cbn in hn. injection hn as <-.
    exact (ind_indices_closed _ _ snd _ _ _ _ (Alli_nth_error _ _ _ _ _ _ (onInductives hoi) e)).
  - intros i idecl k cdecl v pv bs hn hk. exfalso. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-.
    destruct k; cbn in hk; discriminate.
  - intros vr i idecl u u' v v' args _ hn _ _ _ _ _. constructor.
    cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|] eqn:e; [|discriminate]. cbn in hn. injection hn as <-.
    assert (hno : block_noocc kn (arities_decl mdecl) = true).
    { unfold block_noocc. apply forallb_forall. intros x hx. cbn in hx.
      apply in_map_iff in hx as [y [<- _]]. reflexivity. }
    unfold block_step. cbn [g_ind]. unfold ind_of. cbn [inductive_mind inductive_ind].
    rw eqb_refl hno. cbn [arities_decl ind_bodies]. rw nth_error_map e. cbn [option_map].
    apply ZFext; intros x hx; apply ZFincomp in hx; destruct hx as [hx _];
      destruct (ZFinempty _ (transpS (fun s => x ∈ s)
        (ind_sem_empty _ (arities_decl mdecl) (arities_body idecl0) _ _ args eq_refl) hx)).
Qed.

(** ** The arities read at the block's least fixed point

    A recursive block of propositions is checked against its arities, in
    which the block has no constructors and no eliminations.  The arities
    environment is still sound when its types are read off the block's least
    fixed point, since they only have to be propositions there.  This is
    what tells the values of a constructor's arguments apart. *)


Lemma gV_agree_rest' univs retro kn m m' rest R :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro))
    (g) (gV (block_base (g) kn m') kn m R).
Proof.
  intros hfresh.
  have fr : forall c, declared_name (mk_global_env univs rest retro) c -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn) as [e|]; [|reflexivity].
    exfalso. exact (declared_name_fresh univs retro kn rest c hfresh hc e). }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind u v args hc. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of. now rw (fr _ hc).
Qed.

(** The arities, read off a family [X] of the block's types: sound as soon
    as the fibres of [X] are in their sorts. *)
Definition gAr (g : genv) kn mdecl (X : vfam) : genv :=
  gV (block_base (g) kn (arities_decl mdecl)) kn mdecl X.

(** Both views expose only pending arities to typing. The completed view
    retains the original constructor/branch interpretation, which is useful
    for relating staged source proofs to the global block fixed point. *)
Definition gAr_source (completed : bool) (g : genv) kn mdecl (X : vfam) : genv :=
  gV (block_base (g) kn (if completed then mdecl else arities_decl mdecl)) kn mdecl X.

Lemma arities_rec_sound_source_par {cf : checker_flags} (completed : bool) univs retro kn mdecl rest φ (X : vfam) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  genv_model Sp (mk_global_env univs rest retro) g ->
  genv_model Sp (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) (block_step g kn (arities_decl mdecl)) ->
  vfam_inv X ->
  fix_blocks (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) (gAr_source completed g kn mdecl X) ->
  (forall u v j idecl args,
     consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
       mdecl.(ind_universes) u ->
     satisfies v (global_ext_constraints
       (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)) ->
     nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
     pars_fit (gAr_source completed g kn mdecl X) mdecl (subst_instance_valuation u v) args ->
     fib (bbnd mdecl (subst_instance_valuation u v)) (X (subst_instance_valuation u v)) j args ∈
       𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) ->
  sound_par (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
    (gAr_source completed g kn mdecl X).
Proof.
  intros wfr hfresh IH hma hXi hfb hX.
  set (gA := gAr_source completed g kn mdecl X).
  assert (hra : genv_agree (declared_name (mk_global_env univs rest retro)) (g) gA)
    by exact (gV_agree_rest' univs retro kn mdecl (if completed then mdecl else arities_decl mdecl) rest _ hfresh).
  have fr : forall c, c <> kn -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn); [contradiction|reflexivity]. }
  assert (hcases : forall ind m idecl,
    declared_inductive (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) ind m idecl ->
    (inductive_mind ind = kn /\ m = arities_decl mdecl) \/
    (inductive_mind ind <> kn /\ declared_inductive (mk_global_env univs rest retro) ind m idecl)).
  { intros ind m idecl [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn _ rest _ _ hfresh hdm) as [[em e]|[hne hdm']].
    - left. split; [exact em|]. now injection e.
    - right. split; [exact hne|exact (conj hdm' hn)]. }
  assert (hagr : forall ind m idecl v, declared_inductive (mk_global_env univs rest retro) ind m idecl ->
    ind_agree (g) v gA v m idecl).
  { intros ind m idecl v hd. exact (ind_agree_closed _ _ _ v m idecl hra (gm_closed _ _ _ IH ind m idecl hd)). }
  assert (hgi : forall ind u v args, inductive_mind ind <> kn ->
    gA.(g_ind) ind u v args = (g).(g_ind) ind u v args).
  { intros ind u v args hne. cbn. now rw (fr _ hne). }
  pose (Σa := mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro).
  assert (hsubA : forall ind m idecl u v args x, declared_inductive Σa ind m idecl ->
    ind_informative idecl -> satisfies v (global_ext_constraints (Σa, φ)) -> x ∈ gA.(g_ind) ind u v args ->
    pars_fit gA m (subst_instance_valuation u v) args ∧ x ∈ ind_sem gA m idecl u v args ∧ projs_ok idecl x).
  { intros ind m idecl u v args x hd hinf hsat hx.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      destruct hinf as [h|h]; apply h; reflexivity.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      rw (hgi ind u v args hne) in hx.
      destruct (gm_sub _ _ _ IH φ ind m idecl u v args x hd' hinf (hS (mk_global_env univs rest retro) _ _ hsat) hx) as [[[hle hp] [h hpo]]].
      split; [split; [exact hle|]|split; [exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) h)|exact hpo]].
      exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp). }
  assert (hctorA : forall ind k m idecl u v args, declared_inductive Σa ind m idecl ->
    gA.(g_ctor) ind k u v args ≡ ctor_sem m idecl k u v args).
  { intros ind k m idecl u v args hd.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error mdecl.(ind_bodies) ind.(inductive_ind)) as [body|] eqn:found; [|discriminate].
      injection hn as <-. unfold gA, gAr_source, gV, block_base. cbn. unfold ctor_of.
      rw em eqb_refl. destruct completed; cbn; rw ?nth_error_map found; reflexivity.
    + cbn. unfold ctor_of. rw (fr _ hne).
      destruct (gm_ctor _ _ _ IH ind k m idecl u v args hd') as [h]. exact h. }
  assert (hbranchA : forall ind k m idecl u v pv cv, declared_inductive Σa ind m idecl ->
    forall cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
    gA.(g_branch) ind k u v pv cv ≡ branch_sem gA m idecl k u v pv cv).
  { intros ind k m idecl u v pv cv hd cdecl constructor.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      cbn in constructor. destruct k; discriminate.
    + cbn. unfold branch_of. rw (fr _ hne).
      have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      refine (trans _ (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ ha)).
      destruct (gm_branch _ _ _ IH ind k m idecl u v pv cv hd') as [h]. exact h. }
  assert (hsingle_argsA : forall ind m idecl (s : sort) cdecl u v pv bs,
    declared_inductive Σa ind m idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext (Σa, φ) m.(ind_universes) u -> satisfies v (global_ext_constraints (Σa, φ)) ->
    #|pv| = context_assumptions m.(ind_params) ->
    tsat gA (subst_instance_valuation u v) (ptel m) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat gA (subst_instance_valuation u v) (ctel cdecl) (penv gA (subst_instance_valuation u v) m pv) bs ->
    all_in (fun x => x ≡ ∅) bs).
  { intros ind m idecl s cdecl u v pv bs hd hip hs hel hk hu hv hpv hf hbl hbs.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      discriminate hk.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      destruct ha as [hp hc]. destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      have hv' := instance_valuation_satisfies (mk_global_env univs rest retro) (mk_global_env univs rest retro)
                    φ _ u v wfr eq_refl (gm_udecl _ _ _ IH _ _ (proj1 hd')) hu hv.
      destruct (gm_single_args _ _ _ IH ind m idecl s cdecl _ pv bs hd' hip hs hel hk hv' hpv hfr hbl hbr)
        as [h].
      exact h. }
  apply (model_sound_par).
  - exact (gV_ok _ kn mdecl (block_base_ok _ kn _ ((gm_ok _ _ _ IH))) _ hXi).
  - intros c cb u v γ hc hu hv. change (g_const gA) with (g_const g).
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    destruct (gm_type _ _ _ IH φ c cb u v γ hc' hu hv) as [h].
    destruct (gm_wfm _ _ _ IH c cb hc') as [hw _].
    refine (transpS (fun X => _ ∈ X) _ h).
    exact (interp_genv _ _ _ 0 _ γ _ (wfm_subst_instance _ _ _ _ hw) hra).
  - intros c cb b u v γ hc hb. change (g_const gA) with (g_const g).
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    destruct (gm_body _ _ _ IH c cb b u v γ hc' hb) as [h].
    destruct (gm_wfm _ _ _ IH c cb hc') as [_ hw].
    refine (trans h _).
    exact (interp_genv _ _ _ 0 _ γ _ (wfm_subst_instance _ _ _ _ (hw b hb)) hra).
  - intros c cb k u v hc hk. change (g_const gA) with (g_const g).
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    destruct (gm_quot _ _ _ IH c cb k u v hc' hk) as [h].
    destruct (gm_wfm _ _ _ IH c cb hc') as [hw _].
    refine (trans h _).
    exact (quot_val_ext _ _ _ _ _ (fun k t γ h => interp_genv _ _ _ k t γ _ h hra) (wfm_prod _) _ _ hw).
  - intros c cb k hc hk.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    exact (proj2 (gm_quot_ty _ _ _ IH c cb k hc' hk)).
  - intros c cb u v hc hk.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    destruct (gm_quot_lift _ _ _ IH c cb u v hc' hk) as [h].
    destruct (gm_wfm _ _ _ IH c cb hc') as [hw _].
    exact (lift_ok_ext _ _ _ _ _ (fun k t γ h => sym (interp_genv _ _ _ k t γ _ h hra)) (wfm_prod _) _ hw h).
  - intros ind m idecl u v args hd hinf hu hv hpf.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      destruct hinf as [h|h]; apply h; reflexivity.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      rw (hgi ind u v args hne).
      refine (trans _ (ind_sem_agree _ _ _ _ _ _ _ _ _ ha)).
      assert (hpf' : pars_fit (g) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (gm_ind _ _ _ IH φ ind m idecl u v args hd' hinf hu hv hpf') as [h]. exact h.
  - exact hsubA.
  - intros ind m idecl u v args hd hni hu hv hpf.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl0|] eqn:e0; [|discriminate].
      injection hn as <-. cbn. rw em eqb_refl.
      destruct (Sort.is_propositional (ind_sort idecl0)) eqn:hprop.
      * rw interp_sort_prop; [rw is_propositional_subst_instance; exact hprop|].
        apply ZFinpower. intros x hx.
        apply ZFincomp in hx. destruct hx as [hx _]. unfold bbnd in hx. rw e0 hprop in hx. exact hx.
      * rw interp_sort_relevant; [rw is_propositional_subst_instance; exact hprop|].
        rw lvl_subst_instance. exact (hX u v _ idecl0 args hu hv e0 hprop hpf).
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      rw (hgi ind u v args hne).
      assert (hpf' : pars_fit (g) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (gm_empty _ _ _ IH ind m idecl u v args hd' hni hpf') as [h]. exact h.
  - exact hctorA.
  - exact hbranchA.
  - exact (gm_closed _ _ _ hma).
  - intros ind m idecl k cdecl u v pv hd hk hu hv hps hpv hf.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      destruct k; discriminate hk.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      destruct ha as [hp hc]. destruct (hc k cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      have hv' := instance_valuation_satisfies (mk_global_env univs rest retro) (mk_global_env univs rest retro)
                    φ _ u v wfr eq_refl (gm_udecl _ _ _ IH _ _ (proj1 hd')) hu hv.
      destruct (gm_small _ _ _ IH ind m idecl k cdecl _ pv hd' hk hv' hps hpv hfr) as [hr].
      exact (tsmall_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) hr).
  - exact (gm_single_ctors _ _ _ hma).
  - exact hsingle_argsA.
  - exact (gm_irr _ _ _ hma).
  - exact (gm_proj_rec _ _ _ hma).
  - intros ind m idecl cdecl u v pv bs hd hne hk hu hv hpv hf hbl hbs j hj hjs.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne' hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-. now apply hne.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      destruct ha as [hp hc]. destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      have hv' := instance_valuation_satisfies (mk_global_env univs rest retro) (mk_global_env univs rest retro)
                    φ _ u v wfr eq_refl (gm_udecl _ _ _ IH _ _ (proj1 hd')) hu hv.
      destruct (gm_field_prop _ _ _ IH ind m idecl cdecl _ pv bs hd' hne hk hv' hpv hfr hbl hbr j hj hjs) as [h].
      exact h.
  - intros Γ mfix hp. have hh := hfb Γ mfix hp.
    apply (fix_ok_block (Σa, φ) gA (gV_ok _ kn mdecl (block_base_ok _ kn _ ((gm_ok _ _ _ IH))) _ hXi));
      [exact hctorA|exact (gm_closed _ _ _ hma)|exact hbranchA| |exact (gm_single_ctors _ _ _ hma)|exact hsingle_argsA
      |exact (gm_uniq _ _ _ hma)| |exact hp|].
    * intros ind m idecl u v args x hd hinf hsat hx.
      destruct (hsubA ind m idecl u v args x hd hinf hsat hx) as [h1 [h2 _]]. split; [exact h1|exact h2].
    * (* the induction principle: the block's arities have no eliminations, the others are
         the environment's *)
      intros kn' m u v P hdm hck hsat hu hs j a x hx.
      destruct (declared_minductive_cons_inv univs retro kn _ rest _ _ hfresh hdm) as [[em e]|[hne hdm']].
      -- subst kn'. injection e as <-.
         cbn in hx. rw eqb_refl in hx. apply ZFincomp in hx. destruct hx as [hx _]. unfold bbnd in hx.
         destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hn; [|destruct (ZFinempty _ hx)].
         have hl : lookup_env Σa kn = Some (InductiveDecl (arities_decl mdecl)) by (cbn; now rw eqb_refl).
         unfold check_recursivity_kind in hck. rw hl in hck. apply andb_prop in hck as [_ hck].
         have h := proj1 (forallb_forall _ _) hck _ (in_map arities_body _ _ (nth_error_In _ _ hn)).
         discriminate h.
      -- have hcl : forall j idecl, nth_error (ind_bodies m) j = Some idecl ->
           ind_closed (declared_name (mk_global_env univs rest retro)) m idecl
           := fun j idecl hn => gm_closed _ _ _ IH {| inductive_mind := kn'; inductive_ind := j |} m idecl (conj hdm' hn).
         have hs' := rec_step_agree _ _ _ kn' m u v P hra (declared_name_In _ _ _ hdm') hcl hs.
         rw (hgi {| inductive_mind := kn'; inductive_ind := j |} u v a hne) in hx.
         destruct (gm_rec _ _ _ IH φ kn' m u v P hdm' (hS (mk_global_env univs rest retro) _ _ hsat) hu hs' j a x hx) as [h]. exact h.
    * intros obs bf.
      refine (block_hyps_of (Σa, φ) gA (gV_ok _ kn mdecl (block_base_ok _ kn _ ((gm_ok _ _ _ IH))) _ hXi)
                (gm_closed _ _ _ hma) (gm_uniq _ _ _ hma) (gm_recarg _ _ _ hma) _
                (fun ind m idecl u v args x hd hinf hsat hx => fstS (hsubA ind m idecl u v args x hd hinf hsat hx))
                (gm_idxcl _ _ _ hma) Γ mfix obs bf hp (hh obs bf)).
      (* the indices of the values: the block's arities have no values, the others are the
         environment's *)
      intros ind m idecl u v args x hd hinf hu hv hx.
      destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
      -- exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
         destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
         destruct hinf as [h|h]; apply h; reflexivity.
      -- have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
         rw (hgi ind u v args hne) in hx.
         destruct (gm_indices Sp hS (mk_global_env univs rest retro) g φ _ IH wfr eq_refl ind m idecl u v args x
                     hd' hinf hu hv hx) as [h].
         exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed _ _ _ _ _ _ hra (gm_idxcl _ _ _ IH _ _ _ hd'))
                  (penv_agree _ _ _ _ _ _ (fstS ha)) h).
  - intros Γ0 mfix0 [_ [hcg _]]. exact (gs_cofix (GS _) _ _ _ hcg).
  - exact (gm_uniq _ _ _ hma).
  - exact (gm_prim_free _ _ _ hma).
  - intros ind m idecl vr u u' v args hd hvr hu hu' hv hag hpf hpf'.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + discriminate hvr.
    + rw (hgi ind u v args hne). rw (hgi ind u' v args hne).
      have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      have ha' := hagr ind m idecl (subst_instance_valuation u' v) hd'.
      assert (hq : pars_fit g m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      assert (hq' : pars_fit g m (subst_instance_valuation u' v) args).
      { destruct hpf' as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha')) (fun _ => eqS_refl _) hp). }
      destruct (gm_var _ _ _ IH φ ind m idecl vr u u' v args hd' hvr hu hu' hv hag hq hq') as [h].
      exact h.
Qed.

Lemma arities_rec_sound_source {cf : checker_flags} (completed : bool) univs retro kn mdecl rest φ (X : vfam) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  genv_model Sp (mk_global_env univs rest retro) g ->
  genv_model Sp (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) (block_step g kn (arities_decl mdecl)) ->
  vfam_inv X ->
  fix_blocks (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) (gAr_source completed g kn mdecl X) ->
  (forall u v j idecl args,
     consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
       mdecl.(ind_universes) u ->
     satisfies v (global_ext_constraints
       (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)) ->
     nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
     pars_fit (gAr_source completed g kn mdecl X) mdecl (subst_instance_valuation u v) args ->
     fib (bbnd mdecl (subst_instance_valuation u v)) (X (subst_instance_valuation u v)) j args ∈
       𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) ->
  (forall Γ t T,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾ Γ ⊢ t : T ->
    Pty (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr_source completed g kn mdecl X) Γ t T) ×
  (forall Γ  t u A,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾
      Γ ⊢ t ≡ u : A ->
    Pcm (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr_source completed g kn mdecl X) Γ  t u A).
Proof.
  intros wfr hfresh IH hma hXi hfb hX.
  exact (fst (arities_rec_sound_source_par completed univs retro kn mdecl rest φ X wfr hfresh IH hma hXi hfb hX)).
Qed.

Lemma arities_rec_sound {cf : checker_flags} univs retro kn mdecl rest φ (X : vfam) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  genv_model Sp (mk_global_env univs rest retro) g ->
  genv_model Sp (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) (block_step g kn (arities_decl mdecl)) ->
  vfam_inv X ->
  fix_blocks (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) (gAr g kn mdecl X) ->
  (forall u v j idecl args,
     consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
       mdecl.(ind_universes) u ->
     satisfies v (global_ext_constraints
       (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)) ->
     nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
     pars_fit (gAr g kn mdecl X) mdecl (subst_instance_valuation u v) args ->
     fib (bbnd mdecl (subst_instance_valuation u v)) (X (subst_instance_valuation u v)) j args ∈
       𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) ->
  (forall Γ t T,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾ Γ ⊢ t : T ->
    Pty (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr g kn mdecl X) Γ t T) ×
  (forall Γ  t u A,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾
      Γ ⊢ t ≡ u : A ->
    Pcm (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr g kn mdecl X) Γ  t u A).
Proof.
 exact (arities_rec_sound_source false univs retro kn mdecl rest φ X).
Qed.

End Gen.
End GM.


(** ** The ordinary environment as an instance of [GM]

    The block development above is generic in the interpretation [g] of
    the environment before the block and in the universe premise of the
    model; the ordinary development is its instance at [genv_of] with the
    trivial premise (run 221). *)
Definition block_ok {cf : checker_flags} (Σr : global_env) (kn : kername)
    (mdecl : mutual_inductive_body) : Type :=
  GM.block_ok Σr (genv_of Σr.(declarations)) kn mdecl.

Definition bo_udecl {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_udecl _ _ _ _ b.
Definition bo_params {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_params _ _ _ _ b.
Definition bo_closed {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_closed _ _ _ _ b.
Definition bo_small {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_small _ _ _ _ b.
Definition bo_single_ctors {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_single_ctors _ _ _ _ b.
Definition bo_single_args {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_single_args _ _ _ _ b.
Definition bo_irr {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_irr _ _ _ _ b.
Definition bo_pos {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_pos _ _ _ _ b.
Definition bo_proj_rec {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_proj_rec _ _ _ _ b.
Definition bo_field_prop {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_field_prop _ _ _ _ b.
Definition bo_recarg {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_recarg _ _ _ _ b.
Definition bo_idxcl {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_idxcl _ _ _ _ b.
Definition bo_cidx {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_cidx _ _ _ _ b.
Definition bo_var {cf : checker_flags} (Σr : global_env) kn mdecl (b : block_ok Σr kn mdecl) :=
  GM.bo_var _ _ _ _ b.

Definition decl_ok {cf : checker_flags} (Σr : global_env) (kn : kername) (d : global_decl) : Type :=
  GM.decl_ok Σr (genv_of Σr.(declarations)) kn d.

Lemma gV_agree_rest univs retro kn m rest R :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro))
    (gV (block_base (genv_of rest) kn m) kn m R) (genv_of rest).
Proof. exact (GM.gV_agree_rest (g:=genv_of rest) univs retro kn m rest R). Qed.

Theorem env_model_cons {cf : checker_flags} univs retro kn d rest (Σ0 : global_env) :
  wf Σ0 -> Σ0.(universes) = univs -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  decl_ok (mk_global_env univs rest retro) kn d ->
  env_model (mk_global_env univs ((kn, d) :: rest) retro).
Proof.
  intros w e f m h. apply gm_env.
  exact (GM.env_model_cons (g:=genv_of rest) (fun _ _ _ => True) (fun _ _ _ _ _ _ x => x) univs retro kn d rest Σ0 w e f (env_gm _ m) h).
Qed.

Lemma block_ok_arities {cf : checker_flags} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) ->
  env_model (mk_global_env univs rest retro) ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  block_ok (mk_global_env univs rest retro) kn (arities_decl mdecl).
Proof.
  intros w m. exact (GM.block_ok_arities (g:=genv_of rest) (fun _ _ _ => True) (fun _ _ _ _ => I) (@structural_guard_sound) univs retro kn mdecl rest w (env_gm _ m)).
Qed.

Lemma gV_agree_rest' univs retro kn m m' rest R :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro))
    (genv_of rest) (gV (block_base (genv_of rest) kn m') kn m R).
Proof. exact (GM.gV_agree_rest' (g:=genv_of rest) univs retro kn m m' rest R). Qed.

Lemma arities_rec_sound_source_par {cf : checker_flags} (completed : bool) univs retro kn mdecl rest φ (X : vfam) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  env_model (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) ->
  vfam_inv X ->
  fix_blocks (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) (gAr_source completed rest kn mdecl X) ->
  (forall u v j idecl args,
     consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
       mdecl.(ind_universes) u ->
     satisfies v (global_ext_constraints
       (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)) ->
     nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
     pars_fit (gAr_source completed rest kn mdecl X) mdecl (subst_instance_valuation u v) args ->
     fib (bbnd mdecl (subst_instance_valuation u v)) (X (subst_instance_valuation u v)) j args ∈
       𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) ->
  sound_par (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
    (gAr_source completed rest kn mdecl X).
Proof.
  intros w f m m'.
  exact (GM.arities_rec_sound_source_par (g:=genv_of rest) (fun _ _ _ => True) (fun _ _ _ _ => I) (@structural_guard_sound) completed univs retro kn mdecl rest φ X w f (env_gm _ m) (env_gm _ m')).
Qed.

Lemma arities_rec_sound_source {cf : checker_flags} (completed : bool) univs retro kn mdecl rest φ (X : vfam) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  env_model (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) ->
  vfam_inv X ->
  fix_blocks (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) (gAr_source completed rest kn mdecl X) ->
  (forall u v j idecl args,
     consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
       mdecl.(ind_universes) u ->
     satisfies v (global_ext_constraints
       (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)) ->
     nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
     pars_fit (gAr_source completed rest kn mdecl X) mdecl (subst_instance_valuation u v) args ->
     fib (bbnd mdecl (subst_instance_valuation u v)) (X (subst_instance_valuation u v)) j args ∈
       𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) ->
  (forall Γ t T,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾ Γ ⊢ t : T ->
    Pty (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr_source completed rest kn mdecl X) Γ t T) ×
  (forall Γ  t u A,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾
      Γ ⊢ t ≡ u : A ->
    Pcm (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr_source completed rest kn mdecl X) Γ  t u A).
Proof.
  intros w f m m'.
  exact (GM.arities_rec_sound_source (g:=genv_of rest) (fun _ _ _ => True) (fun _ _ _ _ => I) (@structural_guard_sound) completed univs retro kn mdecl rest φ X w f (env_gm _ m) (env_gm _ m')).
Qed.

Lemma arities_rec_sound {cf : checker_flags} univs retro kn mdecl rest φ (X : vfam) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  env_model (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) ->
  vfam_inv X ->
  fix_blocks (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) (gAr rest kn mdecl X) ->
  (forall u v j idecl args,
     consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
       mdecl.(ind_universes) u ->
     satisfies v (global_ext_constraints
       (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)) ->
     nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
     pars_fit (gAr rest kn mdecl X) mdecl (subst_instance_valuation u v) args ->
     fib (bbnd mdecl (subst_instance_valuation u v)) (X (subst_instance_valuation u v)) j args ∈
       𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) ->
  (forall Γ t T,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾ Γ ⊢ t : T ->
    Pty (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr rest kn mdecl X) Γ t T) ×
  (forall Γ  t u A,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾
      Γ ⊢ t ≡ u : A ->
    Pcm (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr rest kn mdecl X) Γ  t u A).
Proof.
  intros w f m m'.
  exact (GM.arities_rec_sound (g:=genv_of rest) (fun _ _ _ => True) (fun _ _ _ _ => I) (@structural_guard_sound) univs retro kn mdecl rest φ X w f (env_gm _ m) (env_gm _ m')).
Qed.


End ModelGlobal.
