(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelBlocks ConsistencySpec
  Consistency CheckerConsistencySpec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.

(** * Consistency of well-formed global environments

    [Consistency.v] is about closed terms typed in a well-formed extended
    environment [wf_ext Σ].  What a checker accepts is a global environment
    [wf Σ], and a proof of [False] in it is a declared constant, typed in the
    declarations before it.  Here: no constant of a well-formed environment
    with supported inductive types and safe axioms has type
    [forall P : s, P] for a propositional sort [s] (in either checker
    mode), or a declared inductive type without constructors.  A definition
    denotes the value of its body, a safe axiom the element chosen in its
    type, which its type contains ([safe_axiom_ok]). *)

(** ** The declarations before a declaration *)

Lemma on_global_decls_split {cf : checker_flags} univs retro pre kn d decls' :
  on_global_decls (lift_typing typing) univs retro (pre ++ (kn, d) :: decls') ->
  on_global_decls (lift_typing typing) univs retro decls' ×
  on_global_decls_data (lift_typing typing) univs retro decls' kn d.
Proof.
  induction pre as [|[kn' d'] pre IH]; cbn; intros h; inversion h; subst; [split; assumption|].
  exact (IH X).
Qed.

Lemma only_supported_suffix univs retro pre d decls :
  only_supported (mk_global_env univs (pre ++ d :: decls) retro) ->
  only_supported (mk_global_env univs decls retro).
Proof. unfold only_supported; cbn. intros h. apply Forall_app in h as [_ h]. now inversion h. Qed.

Lemma safe_axioms_decls_suffix em ac pre kn cb decls :
  safe_axioms_decls em ac (pre ++ (kn, ConstantDecl cb) :: decls) ->
  (cb.(cst_body) = None -> cb.(cst_quot) = None -> safe_axiom_type em ac decls cb.(cst_type)) /\
  safe_axioms_decls em ac decls.
Proof.
  induction pre as [|[kn' [cb'|mdecl]] pre IH]; cbn; [exact id| |exact IH].
  intros [_ h]. exact (IH h).
Qed.

(** A declared constant of a well-formed environment with safe axioms is,
    in the extended environment of the declarations before it, which
    inherit the side conditions, either a definition whose body is typed at
    its type, an axiom with a safe type, typed there, or a quotient
    constant with its schema. *)
Lemma wf_constant_prefix {cf : checker_flags} em ac (Σ : global_env) kn cb :
  wf Σ -> only_supported Σ -> safe_axioms_decls em ac Σ.(declarations) ->
  In (kn, ConstantDecl cb) Σ.(declarations) ->
  exists pre decls',
    Σ.(declarations) = pre ++ (kn, ConstantDecl cb) :: decls' /\
    let Σ' := mk_global_env Σ.(universes) decls' Σ.(retroknowledge) in
    only_supported Σ' /\ safe_axioms_decls em ac decls' /\ ∥ wf_ext (Σ', cb.(cst_universes)) ∥ /\
    ((exists b, cb.(cst_body) = Some b /\ ∥ (Σ', cb.(cst_universes)) ;;; [] |- b : cb.(cst_type) ∥) \/
     (cb.(cst_body) = None /\ cb.(cst_quot) = None /\ safe_axiom_type em ac decls' cb.(cst_type) /\
      exists s, ∥ (Σ', cb.(cst_universes)) ;;; [] |- cb.(cst_type) : tSort s ∥) \/
     (exists k, cb.(cst_quot) = Some k /\ cb.(cst_body) = None /\
      quot_schema Σ.(retroknowledge) k = Some cb.(cst_type) /\ quot_names_kinds Σ' kn k /\
      exists s, ∥ (Σ', cb.(cst_universes)) ;;; [] |- cb.(cst_type) : tSort s ∥)).
Proof.
  destruct Σ as [univs decls retro]; cbn.
  intros [hu hdecls] hov hna hin.
  destruct (in_split _ _ hin) as [pre [decls' ->]].
  destruct (on_global_decls_split _ _ _ _ _ _ hdecls) as [hrest hd].
  pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon.
  destruct (safe_axioms_decls_suffix _ _ _ _ _ _ hna) as [hax hna'].
  exists pre, decls'. split; [reflexivity|]. cbn.
  split; [exact (only_supported_suffix _ _ _ _ _ hov)|]. split; [exact hna'|].
  split; [constructor; split; [split; [exact hu|exact hrest]|exact (MRSquash.box hud)]|].
  unfold on_constant_decl in hon. destruct hon as [[hbody' [s [hty _]]] [hq]]. cbn in hbody', hty.
  destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'.
  - left. exists b. split; [reflexivity|]. constructor. exact hbody'.
  - right. unfold on_quot_decl in hq. destruct (cst_quot cb) as [k|] eqn:hk.
    + right. destruct hq as [_ [_ [hs hn]]]. exists k. split; [reflexivity|]. split; [reflexivity|].
      split; [exact hs|]. split; [exact hn|]. exists s. constructor. exact hty.
    + left. split; [reflexivity|]. split; [reflexivity|]. split; [exact (hax eq_refl eq_refl)|].
      exists s. constructor. exact hty.
Qed.

(** Two declarations of a name in an environment without clashes agree. *)
Lemma In_NoDup_fst_eq (decls : global_declarations) kn d d' :
  NoDup (map fst decls) -> In (kn, d) decls -> In (kn, d') decls -> d = d'.
Proof.
  intros hnd h h'.
  rw (lookup_global_Some_iff_In_NoDup _ _ _ hnd) in h.
  rw (lookup_global_Some_iff_In_NoDup _ _ _ hnd) in h'.
  congruence.
Qed.

Module CheckerConsistencyCore (Z : IZFU) (C : ChoiceOp Z).
Import Z.
Module Import M := ModelBlocks.ModelBlocks Z C.
Import L.

(** A declared constant's type, read in the declarations before it, has an
    element: the value of its body, or the element chosen in it for a safe
    axiom. *)
Lemma constant_sem {cf : checker_flags} em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env) kn cb :
  Σ.(retroknowledge) = Retroknowledge.empty ->
  wf Σ -> only_supported Σ -> safe_axioms_decls em ac Σ.(declarations) ->
  In (kn, ConstantDecl cb) Σ.(declarations) ->
  exists pre decls',
    Σ.(declarations) = pre ++ (kn, ConstantDecl cb) :: decls' /\
    let Σ' := mk_global_env Σ.(universes) decls' Σ.(retroknowledge) in
    only_supported Σ' /\ safe_axioms_decls em ac decls' /\ ∥ wf_ext (Σ', cb.(cst_universes)) ∥ /\
    exists v, satisfies v (global_ext_constraints (Σ', cb.(cst_universes))) /\
      Box (exS ZFSet (fun x => x ∈ interp (genv_of decls') v (fun _ => ∅) cb.(cst_type))).
Proof.
  intros hretro.
  intros hwf hov hna hin.
  destruct (wf_constant_prefix em ac Σ kn cb hwf hov hna hin) as (pre & decls' & hsplit & hov' & hna' & [hwf'] & hc).
  exists pre, decls'. split; [exact hsplit|]. cbn. split; [exact hov'|]. split; [exact hna'|].
  split; [constructor; exact hwf'|].
  destruct hwf' as [hwf' hud]. have hwf'' := hwf'. destruct hwf'' as [[hu] hdecls].
  pose proof (env_model_wf em ac hem hac _ _ decls' hretro hu hdecls hov' hna') as hm.
  destruct (sound_in _ cb.(cst_universes) _ hm hwf' eq_refl) as [snd _].
  destruct hud as [[_ [_ [v hv]]]].
  exists v. split; [exact hv|]. constructor.
  destruct hc as [[b [_ [hb]]]|[[_ [_ [hT [s [hty]]]]]|[k [hk [hb [hs [hn [s [hty]]]]]]]]].
  - destruct (snd [] _ _ hb) as [_ [hsem]].
    exact (exS_intro _ _ _ (hsem v (fun _ => ∅) hv ttS)).
  - exact (exS_intro _ _ _ (safe_axiom_ok _ hm hwf' em ac hem hac _ _ s hT hty v hv)).
  - destruct (snd [] _ _ hty) as [_ [_ hhd]].
    exact (exS_intro _ _ _ (quot_mem _ _ _ kn cb k v hm hwf' hk hb hs hn (hhd v (fun _ => ∅) hv ttS))).
Qed.

(** Whether [forall P : s, P] is read as a proposition or as a set of
    functions, applying an element of its denotation to [∅ ∈ ⟦s⟧] lands in
    [∅]. *)
Lemma forall_P_P_empty g v na sA sB s x :
  Sort.is_propositional s = true ->
  x ∈ interp g v (fun _ => ∅) (tProd na sA sB (tSort s) (tRel 0)) -> FalseS.
Proof.
  intros hs h. cbn in h.
  assert (hempty : ∅ ∈ interp_sort v s).
  { rw interp_sort_prop; [exact hs|]. apply empty_in_power. }
  destruct (Sort.is_propositional sB).
  - pose proof (propPi_app _ _ _ ∅ h hempty) as hcontra. cbn in hcontra.
    destruct (ZFinempty _ hcontra).
  - pose proof (app_in_pi _ _ _ _ ∅ h hempty) as hcontra. cbn in hcontra.
    destruct (ZFinempty _ hcontra).
Qed.

(** An inductive type that is not declared denotes [∅]. *)
Lemma g_ind_undeclared (decls : global_declarations) ind u v args :
  lookup_global decls ind.(inductive_mind) = None ->
  (genv_of decls).(g_ind) ind u v args = ∅.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; cbn; [reflexivity|..].
  - destruct (eqb_spec ind.(inductive_mind) kn); [discriminate|exact IH].
  - unfold ind_of. destruct (eqb_spec ind.(inductive_mind) kn); [discriminate|exact IH].
Qed.

Lemma wf_env_no_forall_P_P_gen {cf : checker_flags} em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty ->
  wf Σ -> only_supported Σ -> safe_axioms_decls em ac Σ.(declarations) ->
  forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
  Sort.is_propositional s = true ->
  cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.
Proof.
  intros hretro hwf hov hna kn cb na sA sB s hin hs hty.
  destruct (constant_sem em ac hem hac Σ kn cb hretro hwf hov hna hin) as (pre & decls' & _ & _ & _ & _ & v & _ & [hx]).
  revert hx. rw hty. intros hx.
  enough (hF : FalseS) by destruct hF.
  destruct hx as [x h]. exact (forall_P_P_empty _ v na sA sB s x hs h).
Qed.

Lemma wf_env_no_empty_constant_gen {cf : checker_flags} em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty ->
  wf Σ -> only_supported Σ -> safe_axioms_decls em ac Σ.(declarations) ->
  forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
  declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  cb.(cst_type) = tInd ind u args -> False.
Proof.
  intros hretro.
  intros hwf hov hna kn cb ind u args mdecl idecl hin hdecl hc hty.
  destruct (constant_sem em ac hem hac Σ kn cb hretro hwf hov hna hin)
    as (pre & decls' & hsplit & hov' & hna' & [[hwf' _]] & v & _ & [hx]).
  revert hx. rw hty. intros hx.
  have hwf'' := hwf'. destruct hwf'' as [[hu] hdecls].
  pose proof (env_model_wf em ac hem hac _ _ decls' hretro hu hdecls hov' hna') as hm.
  enough (hF : FalseS) by destruct hF.
  destruct hx as [x h]. cbn in h.
  destruct (lookup_global decls' ind.(inductive_mind)) as [d0|] eqn:hl.
  - (* declared before the constant: the same block, by freshness *)
    have hnd : NoDup (map fst Σ.(declarations)) by exact (NoDup_on_global_decls _ _ _ _ hwf.2).
    have hin0 : In (ind.(inductive_mind), d0) decls' by exact (lookup_global_Some_if_In _ _ _ hl).
    have hin0' : In (ind.(inductive_mind), d0) Σ.(declarations)
      by (rw hsplit; apply in_or_app; right; right; exact hin0).
    have e : d0 = InductiveDecl mdecl by exact (In_NoDup_fst_eq _ _ _ _ hnd hin0' (proj1 hdecl)).
    subst d0.
    have hdecl' : declared_inductive (mk_global_env Σ.(universes) decls' Σ.(retroknowledge)) ind mdecl idecl
      by (split; [exact hin0|exact (proj2 hdecl)]).
    destruct (em_noctors _ hm ind mdecl idecl _ v _ _ hdecl' hc h) as [hF]. exact hF.
  - rw (g_ind_undeclared _ ind _ v _ hl) in h. destruct (ZFinempty _ h).
Qed.

End CheckerConsistencyCore.

Module CheckerConsistencyAxioms (Z : IZFU) : CheckerConsistencyAxiomsSig.
Module ZC := NoChoice Z.
Module Import C := CheckerConsistencyCore Z ZC.

Definition no_em : false = true -> M.em_hyp := fun e => match diff_false_true e with end.
Definition no_ac : false = true -> M.ac_hyp := fun e => match diff_false_true e with end.

Definition wf_env_no_forall_P_P {cf : checker_flags} Σ :=
  @wf_env_no_forall_P_P_gen cf false false no_em no_ac Σ.

Definition wf_env_no_empty_constant {cf : checker_flags} Σ :=
  @wf_env_no_empty_constant_gen cf false false no_em no_ac Σ.

End CheckerConsistencyAxioms.

(** Without axioms. *)
Module CheckerConsistency (Z : IZFU) : CheckerConsistencySig.
Module A := CheckerConsistencyAxioms Z.

Definition wf_env_no_forall_P_P {cf : checker_flags} Σ hretro hwf hni haf :=
  @A.wf_env_no_forall_P_P cf Σ hretro hwf hni (axiom_free_safe_axioms_decls false false Σ haf).

Definition wf_env_no_empty_constant {cf : checker_flags} Σ hretro hwf hni haf :=
  @A.wf_env_no_empty_constant cf Σ hretro hwf hni (axiom_free_safe_axioms_decls false false Σ haf).

End CheckerConsistency.

(** In a model of [IZFU_EM], with excluded middle among the axioms. *)
Module CheckerConsistencyEM (Z : IZFU_EM) : CheckerConsistencyEMSig.
Module ZC := NoChoice Z.
Module Import C := CheckerConsistencyCore Z ZC.

Definition no_ac : false = true -> M.ac_hyp := fun e => match diff_false_true e with end.

Definition wf_env_no_forall_P_P {cf : checker_flags} Σ :=
  @wf_env_no_forall_P_P_gen cf true false (fun _ => Z.ZFem) no_ac Σ.

Definition wf_env_no_empty_constant {cf : checker_flags} Σ :=
  @wf_env_no_empty_constant_gen cf true false (fun _ => Z.ZFem) no_ac Σ.

End CheckerConsistencyEM.

(** In a model of [IZFU_AC], with excluded middle and the axiom of choice
    among the axioms. *)
Module CheckerConsistencyAC (Z : IZFU_AC) : CheckerConsistencyACSig.
Module ZC := ChoiceOf Z.
Module Import C := CheckerConsistencyCore Z ZC.

Definition wf_env_no_forall_P_P {cf : checker_flags} Σ :=
  @wf_env_no_forall_P_P_gen cf true true (fun _ => Z.ZFem) (fun _ => Z.ZFchoice_spec) Σ.

Definition wf_env_no_empty_constant {cf : checker_flags} Σ :=
  @wf_env_no_empty_constant_gen cf true true (fun _ => Z.ZFem) (fun _ => Z.ZFchoice_spec) Σ.

End CheckerConsistencyAC.
