(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst PCUICAlphaAdmissible PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelSound ModelGlobal
  ModelRelBlock ConsistencySpec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape.

(** * Axioms in the model

    An axiom, a constant without a body, denotes the element [ZFchoice]
    chooses in its type ([const_val]).  It is therefore sound when that
    element belongs to the interpretation of its type ([axiom_ok]): when
    its type is a proposition true in the model ([axiom_valid]), whose
    proof [∅] is chosen ([ZFchoice_empty]), or, under global choice
    ([ac_hyp]), when its type has an element ([axiom_inhabited]), as the
    type of the axiom of choice does. *)

Module ModelAxioms (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelRelBlock.ModelRelBlock Z C.
Import L.

Set Default Goal Selector "!".

(** The type [T] of an axiom with universe declaration [φ], read in the
    environment [Σr] before it, is a true proposition. *)
Definition axiom_valid {cf : checker_flags} (Σr : global_env) (φ : universes_decl) (T : term) : SProp :=
  forall v, satisfies v (global_ext_constraints (Σr, φ)) ->
    ∅ ∈ interp (genv_of Σr.(declarations)) v (fun _ => ∅) T.

(** The element chosen in the type [T] of an axiom belongs to it. *)
Definition axiom_ok {cf : checker_flags} (Σr : global_env) (φ : universes_decl) (T : term) : SProp :=
  forall v, satisfies v (global_ext_constraints (Σr, φ)) ->
    ZFchoice (interp (genv_of Σr.(declarations)) v (fun _ => ∅) T) ∈
      interp (genv_of Σr.(declarations)) v (fun _ => ∅) T.

(** The type [T] of an axiom has an element. *)
Definition axiom_inhabited {cf : checker_flags} (Σr : global_env) (φ : universes_decl) (T : term) : SProp :=
  forall v, satisfies v (global_ext_constraints (Σr, φ)) ->
    exS ZFSet (fun x => x ∈ interp (genv_of Σr.(declarations)) v (fun _ => ∅) T).

(** Excluded middle on membership, the one classical principle the model
    uses, for excluded middle in the theory. *)
Definition em_hyp : SProp := forall a A : ZFSet, a ∈ A ∨ ¬ (a ∈ A).

(** Global choice, for the axiom of choice in the theory. *)
Definition ac_hyp : SProp := forall X : ZFSet, exS ZFSet (fun y => y ∈ X) -> ZFchoice X ∈ X.

(** Excluded middle on a strict proposition, from excluded middle on
    membership. *)
Lemma em_prop (hem : em_hyp) (Q : SProp) : Q ∨ ¬ Q.
Proof.
  destruct (hem ∅ (ZFcomp oneS (fun _ => Q))) as [h|h].
  - left. apply ZFincomp in h. exact (sndS h).
  - right. intros q. apply h. apply ZFincomp. split; [exact empty_in_oneS|exact q].
Qed.

(** Global choice proves excluded middle (Diaconescu): the elements chosen
    in [{x ∈ {∅, 1} | x = ∅ ∨ φ}] and [{x ∈ {∅, 1} | x = 1 ∨ φ}] decide
    [φ]. *)
Lemma ac_em (hac : ac_hyp) : em_hyp.
Proof.
  intros a A.
  set (B := ZFpairing ∅ oneS).
  set (U := ZFcomp B (fun x => x ≡ ∅ ∨ a ∈ A)). set (V := ZFcomp B (fun x => x ≡ oneS ∨ a ∈ A)).
  assert (hU : ZFchoice U ∈ U).
  { apply hac. exists ∅. apply ZFincomp. split; [apply ZFinpairing; left; reflexivity|left; reflexivity]. }
  assert (hV : ZFchoice V ∈ V).
  { apply hac. exists oneS. apply ZFincomp. split; [apply ZFinpairing; right; reflexivity|left; reflexivity]. }
  apply ZFincomp in hU. destruct hU as [_ [hu|hφ]]; [|left; exact hφ].
  apply ZFincomp in hV. destruct hV as [_ [hv|hφ]]; [|left; exact hφ].
  right. intros hφ.
  assert (e : U ≡ V).
  { apply ZFext; intros z hz; apply ZFincomp in hz; apply ZFincomp;
      (split; [exact (fstS hz)|right; exact hφ]). }
  pose proof (trans (sym hu) (trans (fequal ZFchoice e) hv)) as e01.
  exact (ZFinempty _ (transpS (fun z => ∅ ∈ z) (sym e01) empty_in_oneS)).
Qed.

Lemma axiom_valid_ok {cf : checker_flags} Σr φ T : axiom_valid Σr φ T -> axiom_ok Σr φ T.
Proof. intros h v hv. exact (ZFchoice_empty _ (h v hv)). Qed.

Lemma axiom_inhabited_ok {cf : checker_flags} (hac : ac_hyp) Σr φ T :
  axiom_inhabited Σr φ T -> axiom_ok Σr φ T.
Proof. intros h v hv. exact (hac _ (h v hv)). Qed.

(** The axioms of [decls] have types satisfying [P], each read in the
    declarations before it.  A quotient constant is not an axiom: the
    model gives it a value ([ModelSound.quot_val]). *)
Fixpoint axioms_ok (P : global_declarations -> term -> Prop) (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl cb) :: rest =>
    (cb.(cst_body) = None -> cb.(cst_quot) = None -> P rest cb.(cst_type)) /\ axioms_ok P rest
  | (_, InductiveDecl _) :: rest => axioms_ok P rest
  end.

Lemma axioms_ok_tail P kn d rest : axioms_ok P ((kn, d) :: rest) -> axioms_ok P rest.
Proof. destruct d; cbn; [intros [_ h]; exact h|exact id]. Qed.

Lemma safe_axioms_ok em ac decls :
  safe_axioms_decls em ac decls -> axioms_ok (fun rest T => safe_axiom_type em ac rest T) decls.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; cbn; [easy| |exact IH].
  intros [h1 h2]. exact (conj h1 (IH h2)).
Qed.


(** ** Generic lemmas *)

(** Takes apart a boolean shape [h : shape x = true] by destructing the
    scrutinees of its matches until only the side conditions are left. *)
Ltac dmatch h :=
  cbv beta iota zeta in h;
  repeat match type of h with
    | context [match ?x with _ => _ end] =>
      destruct x; cbv beta iota zeta in h;
      try discriminate h; try (rw ?andb_false_r in h; discriminate h)
    end.

(** A product into propositions contains [∅] when its codomain does at every
    value of its domain. *)
Lemma empty_in_prod g v γ na sA sB A B :
  Sort.is_propositional sB ->
  (forall a, a ∈ interp g v γ A -> ∅ ∈ interp g v (scons a γ) B) ->
  ∅ ∈ interp g v γ (tProd na sA sB A B).
Proof. intros hs h. cbn. rw hs. apply empty_in_propPi. exact h. Qed.

Lemma type_sort_false s : type_sort s -> Sort.is_propositional s = false.
Proof. unfold type_sort. now destruct (Sort.is_propositional s). Qed.

Section Axioms.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {gsh : GuardShape} (Σr : global_env) (hm : env_model Σr) (wfr : wf Σr).
Local Abbreviation g := (genv_of Σr.(declarations)).

Lemma ind_shaped_inv shape ind :
  ind_shaped shape Σr.(declarations) ind ->
  ∑ mdecl, declared_minductive Σr ind.(inductive_mind) mdecl × (ind.(inductive_ind) = 0) × shape mdecl.
Proof.
  unfold ind_shaped. destruct lookup_global as [[cb|mdecl]|] eqn:hl; try discriminate.
  destruct (inductive_ind ind) eqn:hi; try discriminate.
  intros h. exists mdecl. split; [exact (lookup_global_Some_if_In _ _ _ hl)|]. split; [reflexivity|exact h].
Qed.

Lemma const_shaped_inv shape c :
  const_shaped shape Σr.(declarations) c -> ∑ cb, declared_constant Σr c cb × shape cb.
Proof.
  unfold const_shaped. destruct lookup_global as [[cb|mdecl]|] eqn:hl; try discriminate.
  intros h. exists cb. split; [exact (lookup_global_Some_if_In _ _ _ hl)|exact h].
Qed.

(** The only type of a block. *)
Lemma declared_single ind mdecl idecl idecl' :
  declared_inductive Σr ind mdecl idecl -> mdecl.(ind_bodies) = [idecl'] -> idecl = idecl'.
Proof.
  intros [_ hn] hb. rw hb in hn. destruct (inductive_ind ind) as [|[]]; cbn in hn; congruence.
Qed.

Lemma declared_ind0 ind mdecl idecl :
  declared_minductive Σr ind.(inductive_mind) mdecl -> ind.(inductive_ind) = 0 ->
  mdecl.(ind_bodies) = [idecl] -> declared_inductive Σr ind mdecl idecl.
Proof. intros hdm hi hb. split; [exact hdm|]. now rw hi hb. Qed.

(** A well typed inductive node: its parameters fit the declaration. *)
Lemma ind_node_fit φ Γ ind u args T v γ :
  (Σr, φ) ⨾ Γ ⊢ tInd ind u args : T ->
  satisfies v (global_ext_constraints (Σr, φ)) -> sat_ctx g v γ Γ ->
  ∑ mdecl idecl, declared_inductive Σr ind mdecl idecl ×
    consistent_instance_ext (Σr, φ) mdecl.(ind_universes) u ×
    Box (pars_fit g mdecl (subst_instance_valuation u v) (map (interp g v γ) args)).
Proof.
  intros ht hv hγ.
  destruct (inversion_tInd ht) as [mdecl [idecl [_ [hd [hu hinst]]]]].
  exists mdecl, idecl. split; [exact hd|]. split; [exact hu|].
  destruct (sound_in Σr φ Σr hm wfr eq_refl) as [snd _].
  assert (hinst' : ctx_inst (fun Δ t T => ((Σr, φ) ;;; Δ |- t : T) × Pty (Σr, φ) g Δ t T)
                     Γ args (List.rev (ind_telescope mdecl idecl u))).
  { eapply ctx_inst_impl; [exact hinst|]. intros t U h. exact (h, snd _ _ _ h). }
  destruct (ctx_inst_sem _ _ _ _ _ hinst') as [_ [hs]].
  have hcl := em_closed _ hm _ _ _ hd.
  set (av := map (interp g v γ) args). constructor.
  destruct (ind_telescope_split _ (genv_of_ok _) v u mdecl idecl γ av (ic_npars _ _ _ hcl) (hs v γ hv hγ))
    as [hp _].
  have hlen : mdecl.(ind_npars) <= #|av|.
  { unfold av. rw length_map (ctx_inst_length hinst) (ic_npars _ _ _ hcl).
    unfold ind_telescope. rw context_assumptions_rev context_assumptions_subst_instance.
    rw context_assumptions_app. lia. }
  have hpf := params_fit (Σr, φ) _ _ mdecl γ _ (ic_params _ _ _ hcl) hp.
  split; [|exact hpf]. destruct (Nat.leb_spec mdecl.(ind_npars) #|av|); [exact ttS|lia].
Qed.

(** A proof of a proposition of a block is [∅]. *)
Lemma prop_ind_proof ind mdecl idecl u v args x :
  declared_inductive Σr ind mdecl idecl -> idecl.(ind_ctors) <> [] ->
  Sort.is_propositional idecl.(ind_sort) ->
  x ∈ g.(g_ind) ind u v args -> x ≡ ∅.
Proof.
  intros hd hc hp hx.
  destruct (em_sub _ hm ind mdecl idecl u v args x hd (or_introl hc) hx) as [[_ [hx' _]]].
  unfold ind_sem, ind_carrier in hx'. rw hp in hx'. apply ZFincomp in hx'.
  apply in_oneS. exact (fstS hx').
Qed.

(** A constructor of a block of propositions denotes [∅]. *)
Lemma prop_ctor ind k mdecl idecl u v args :
  declared_inductive Σr ind mdecl idecl -> Sort.is_propositional idecl.(ind_sort) ->
  g.(g_ctor) ind k u v args ≡ ∅.
Proof.
  intros hd hp. destruct (em_ctor _ hm ind k mdecl idecl u v args hd) as [h].
  refine (trans h _). unfold ctor_sem, ctor_val. now rw hp.
Qed.

(** *** Equality *)

Lemma eq_shape_inv mdecl :
  eq_shape mdecl ->
  ∑ dx dA idecl cdecl,
    (mdecl.(ind_npars) = 2) × (mdecl.(ind_params) = [dx; dA]) ×
    (dx.(decl_body) = None) × (dA.(decl_body) = None) × (dx.(decl_type) = tRel 0) ×
    (mdecl.(ind_bodies) = [idecl]) × (Sort.is_propositional idecl.(ind_sort)) ×
    (idecl.(ind_ctors) = [cdecl]) × (cdecl.(cstr_args) = []) × (cdecl.(cstr_indices) = [tRel 0]).
Proof.
  intros h. unfold eq_shape in h. dmatch h.
  do 4 eexists. repeat split; try reflexivity. exact h.
Qed.

Lemma eq_proof ind u v args x :
  ind_shaped eq_shape Σr.(declarations) ind -> x ∈ g.(g_ind) ind u v args -> x ≡ ∅.
Proof.
  intros he hx. destruct (ind_shaped_inv _ _ he) as [mdecl [hdm [hi hsh]]].
  destruct (eq_shape_inv _ hsh) as [dx [dA [idecl [cdecl [hn [hp [hbx [hbA [htx [hb [hprop [hc [ha hidx]]]]]]]]]]]]].
  have hd := declared_ind0 _ _ _ hdm hi hb.
  refine (prop_ind_proof ind _ _ u v args x hd _ hprop hx). rw hc. discriminate.
Qed.

Lemma eq_elim ind u v A x y :
  ind_shaped eq_shape Σr.(declarations) ind -> ∅ ∈ g.(g_ind) ind u v [A; x; y] -> x ≡ y.
Proof.
  intros he hx. destruct (ind_shaped_inv _ _ he) as [mdecl [hdm [hi hsh]]].
  destruct (eq_shape_inv _ hsh) as [dx [dA [idecl [cdecl [hn [hp [hbx [hbA [htx [hb [hprop [hc [ha hidx]]]]]]]]]]]]].
  have hd := declared_ind0 _ _ _ hdm hi hb.
  have hinf : ind_informative idecl by (left; rw hc; discriminate).
  destruct (em_sub _ hm _ _ _ u v _ _ hd hinf hx) as [[_ [hx' _]]].
  have hc' := ind_sem_elim g mdecl idecl u v [A; x] [y] ∅ (eq_sym hn) hx'. clear hx'.
  destruct hc' as [k [bs [_ hfit]]].
  unfold ctor_fits in hfit. rw hc in hfit.
  destruct k as [|k]; [|destruct k; destruct hfit].
  destruct hfit as [_ [_ hix]]. cbn in hix.
  unfold cindices, ctel, penv, ptel in hix. rw hidx ha hp in hix. cbn in hix. rw hbA hbx in hix.
  exact (fequal (List.hd ∅) hix).
Qed.

Lemma eq_intro φ Γ ind u a x y T v γ :
  ind_shaped eq_shape Σr.(declarations) ind ->
  (Σr, φ) ⨾ Γ ⊢ tInd ind u [a; x; y] : T ->
  satisfies v (global_ext_constraints (Σr, φ)) -> sat_ctx g v γ Γ ->
  interp g v γ x ≡ interp g v γ y -> ∅ ∈ interp g v γ (tInd ind u [a; x; y]).
Proof.
  intros he ht hv hγ exy.
  destruct (ind_node_fit φ Γ ind u _ T v γ ht hv hγ) as [mdecl' [idecl' [hd [hu [hpf]]]]].
  destruct (ind_shaped_inv _ _ he) as [mdecl [hdm [hi hsh]]].
  have e := em_uniq _ hm _ _ _ hdm (proj1 hd). subst mdecl'.
  destruct (eq_shape_inv _ hsh) as [dx [dA [idecl [cdecl [hn [hp [hbx [hbA [htx [hb [hprop [hc [ha hidx]]]]]]]]]]]]].
  have ei := declared_single _ _ _ _ hd hb. subst idecl'.
  have hinf : ind_informative idecl by (left; rw hc; discriminate).
  destruct (em_ind _ hm φ ind _ _ u v _ hd hinf hu hv hpf) as [hind].
  cbn [interp]. refine (transpS (fun X => ∅ ∈ X) (sym hind) _).
  set (A := interp g v γ a). set (X := interp g v γ x). set (Y := interp g v γ y).
  change (map (interp g v γ) [a; x; y]) with ([A; X] ++ [Y]).
  have h := ind_sem_intro g mdecl idecl 0 u v [A; X] [Y] [] (eq_sym hn).
  unfold ctor_sem, ctor_val in h. rw hprop in h. apply h.
  unfold ctor_fits. rw hc. cbn [nth_error]. unfold ctel. rw ha. split; [reflexivity|]. split; [exact ttS|].
  unfold cindices, ctel, penv, ptel. rw hidx hp ha. cbn. rw hbA hbx. cbn.
  exact (fequal (fun z => [z]) exy).
Qed.

(** The equality the quotient schema records ([quot_eq_shape]) is of the
    shape [eq_shape]: its parameters and index, listed together, are
    [α : Sort u], [a : α] and the index of type [α]; the well-formedness of
    the environment fixes the number of parameters to two. *)
Lemma quot_eq_shaped e : quot_eq_shape Σr (Some e) -> ind_shaped eq_shape Σr.(declarations) (mkInd e 0).
Proof.
  unfold quot_eq_shape, ind_shaped, lookup_env. cbn [inductive_mind inductive_ind].
  destruct (lookup_global Σr.(declarations) e) as [[cb|m]|] eqn:hl; try (intros []; fail).
  intros [_ [hnp hb]].
  destruct (lookup_on_global_env wfr hl) as [Σ' [_ [_ hoi]]]. cbn in hoi.
  have hn := onNpars hoi. clear hoi.
  destruct m as [fin np nprec params bodies univs var]; cbn in *. subst np.
  destruct bodies as [|b [|b' bs]]; cbn in hb; try solve [destruct hb].
  destruct hb as [hs [hc [hbod hty]]].
  destruct b; cbn in *.
  destruct ind_ctors0 as [|c [|c' cs]]; cbn in hc; try solve [destruct hc]. destruct hc as [ha hi].
  destruct c; cbn in *. subst.
  destruct ind_indices0 as [|i1 [|i2 [|i3 [|i4 idx]]]]; destruct params as [|p1 [|p2 [|p3 [|p4 params]]]];
    cbn in hbod, hty; try discriminate.
  all: repeat match goal with d : context_decl |- _ => destruct d end; cbn in *.
  all: inversion hbod; inversion hty; subst; cbn in hn; try discriminate.
  cbn. reflexivity.
Qed.

(** *** Conjunctions *)

Record two_fields (ta tb : term -> bool) (mdecl : mutual_inductive_body) : Type := {
  tf_dB : context_decl; tf_dA : context_decl; tf_sB : sort; tf_sA : sort;
  tf_idecl : one_inductive_body; tf_cdecl : constructor_body; tf_db : context_decl; tf_da : context_decl;
  tf_npars : mdecl.(ind_npars) = 2;
  tf_params : mdecl.(ind_params) = [tf_dB; tf_dA];
  tf_bB : tf_dB.(decl_body) = None;
  tf_bA : tf_dA.(decl_body) = None;
  tf_tB : tf_dB.(decl_type) = tSort tf_sB;
  tf_tA : tf_dA.(decl_type) = tSort tf_sA;
  tf_pB : Sort.is_propositional tf_sB;
  tf_pA : Sort.is_propositional tf_sA;
  tf_bodies : mdecl.(ind_bodies) = [tf_idecl];
  tf_ctors : tf_idecl.(ind_ctors) = [tf_cdecl];
  tf_args : tf_cdecl.(cstr_args) = [tf_db; tf_da];
  tf_bb : tf_db.(decl_body) = None;
  tf_ba : tf_da.(decl_body) = None;
  tf_ta : ta tf_da.(decl_type);
  tf_tb : tb tf_db.(decl_type) }.

Lemma two_field_inv ta tb mdecl : two_field_shape ta tb mdecl -> two_fields ta tb mdecl.
Proof.
  intros h. unfold two_field_shape in h. dmatch h.
  cbn [forallb] in h. unfold prop_sort in h. rtoProp.
  econstructor; solve [reflexivity|eassumption].
Qed.

(** The constructor of a proposition of [two_field_shape] at parameters
    [X] and [Y] has arguments in the types [a] and [b]. *)
Lemma two_field_elim ta tb ind u v X Y x :
  ind_shaped (two_field_shape ta tb) Σr.(declarations) ind -> x ∈ g.(g_ind) ind u v [X; Y] ->
  ∑ a b, ta a × tb b ×
    Box (X ∈ 𝒫 oneS ∧ Y ∈ 𝒫 oneS ∧
         exS ZFSet (fun b0 => b0 ∈ interp g (subst_instance_valuation u v) (scons Y (scons X junk)) a ∧
           exS ZFSet (fun b1 => b1 ∈ interp g (subst_instance_valuation u v) (scons b0 (scons Y (scons X junk))) b))).
Proof.
  intros ha hx. destruct (ind_shaped_inv _ _ ha) as [mdecl [hdm [hi hsh]]].
  destruct (two_field_inv _ _ _ hsh) as [dB dA sB sA idecl cdecl db da hn hp hbB hbA htB htA hpB hpA hb hc hargs hbb hba hta htb].
  exists da.(decl_type), db.(decl_type). split; [exact hta|]. split; [exact htb|].
  have hd := declared_ind0 _ _ _ hdm hi hb.
  have hinf : ind_informative idecl by (left; rw hc; discriminate).
  destruct (em_sub _ hm _ _ _ u v _ _ hd hinf hx) as [hsub].
  constructor. destruct hsub as [hpf [hx' _]].
  have hc' := ind_sem_elim g mdecl idecl u v [X; Y] [] x (eq_sym hn) hx'. clear hx'.
  destruct hc' as [k [bs [_ hfit]]].
  unfold ctor_fits in hfit. rw hc in hfit.
  destruct k as [|k]; [|destruct k; destruct hfit].
  destruct hfit as [_ [hbs _]]. unfold ctel, penv, ptel in hbs. rw hargs hp in hbs. cbn in hbs.
  rw hbA hbB hba hbb in hbs. cbn in hbs.
  destruct hpf as [_ hpf]. unfold ptel in hpf. rw hn hp in hpf. cbn in hpf. rw hbA hbB in hpf. cbn in hpf.
  rw htA htB in hpf. cbn in hpf. rw (interp_sort_prop _ sA hpA) (interp_sort_prop _ sB hpB) in hpf.
  destruct hpf as [hXs [hYs _]]. split; [exact hXs|]. split; [exact hYs|].
  destruct hbs as [h0 [h1 _]]. exists (List.hd ∅ bs). split; [exact h0|]. exists (List.hd ∅ (tl bs)). exact h1.
Qed.

Lemma and_elim ind u v X Y x :
  ind_shaped and_shape Σr.(declarations) ind -> x ∈ g.(g_ind) ind u v [X; Y] -> ∅ ∈ X ∧ ∅ ∈ Y.
Proof.
  intros ha hx. destruct (two_field_elim _ _ _ _ _ _ _ _ ha hx) as [a [b [hta [htb [h]]]]].
  dmatch hta. dmatch htb. destruct h as [hX [hY [b0 [h0 [b1 h1]]]]]. cbn in h0, h1.
  split.
  - exact (transpS (fun z => z ∈ X) (in_prop_empty X b0 hX h0) h0).
  - exact (transpS (fun z => z ∈ Y) (in_prop_empty Y b1 hY h1) h1).
Qed.

Lemma Iff_elim ind u v X Y x :
  ind_shaped Iff_shape Σr.(declarations) ind -> x ∈ g.(g_ind) ind u v [X; Y] ->
  (∅ ∈ X -> ∅ ∈ Y) ∧ (∅ ∈ Y -> ∅ ∈ X).
Proof.
  intros ha hx. destruct (two_field_elim _ _ _ _ _ _ _ _ ha hx) as [a [b [hta [htb [h]]]]].
  dmatch hta. dmatch htb. unfold prop_sort in hta, htb.
  destruct h as [hX [hY [b0 [h0 [b1 h1]]]]]. cbn in h0, h1. rw hta in h0. rw htb in h1.
  split; intros he.
  - exact (propPi_app _ _ _ _ h0 he).
  - exact (propPi_app _ _ _ _ h1 he).
Qed.

(** Rocq's [iff P Q]. *)
Lemma iff_sem c u v P Q x :
  const_shaped (iff_shape Σr.(declarations)) Σr.(declarations) c ->
  P ∈ 𝒫 oneS -> Q ∈ 𝒫 oneS ->
  x ∈ app (app (g.(g_const) c u v) P) Q -> (∅ ∈ P -> ∅ ∈ Q) ∧ (∅ ∈ Q -> ∅ ∈ P).
Proof.
  intros hc hP hQ h. destruct (const_shaped_inv _ _ hc) as [cb [hdc hsh]].
  unfold iff_shape in hsh. destruct (cst_body cb) as [b|] eqn:hb; [|discriminate].
  dmatch hsh. cbn [forallb] in hsh. rtoProp.
  destruct (em_body _ hm c cb _ u v (fun _ => ∅) hdc hb) as [e].
  have e' := trans e (interp_subst_instance _ _ _ _ _ (genv_of_ok _)). clear e.
  repeat match goal with h : is_true (prop_sort _) |- _ => unfold prop_sort in h end.
  repeat match goal with h : is_true (type_sort _) |- _ => apply type_sort_false in h end.
  cbn in e'.
  repeat match goal with
  | h : Sort.is_propositional ?s = false |- _ => rw h in e'; clear h
  | h : is_true (Sort.is_propositional ?s) |- _ =>
    first [rw h in e' | rw (interp_sort_prop _ s h) in e']; clear h
  end.
  have h1 := transpS (fun F => x ∈ app (app F P) Q) e' h.
  have h2 := transpS (fun F => x ∈ app F Q) (app_lam _ _ _ hP) h1.
  have h3 := transpS (fun F => x ∈ F) (app_lam _ _ _ hQ) h2. cbn beta in h3.
  match goal with ha : is_true (ind_shaped and_shape _ _) |- _ =>
    destruct (and_elim _ _ _ _ _ _ ha h3) as [hpq hqp] end.
  split; intros he; [exact (propPi_app _ _ _ _ hpq he)|exact (propPi_app _ _ _ _ hqp he)].
Qed.

(** *** Validity of the safe axiom types *)

Lemma eq_ctor ind k u v args :
  ind_shaped eq_shape Σr.(declarations) ind -> g.(g_ctor) ind k u v args ≡ ∅.
Proof.
  intros he. destruct (ind_shaped_inv _ _ he) as [mdecl [hdm [hi hsh]]].
  destruct (eq_shape_inv _ hsh) as [dx [dA [idecl [cdecl [hn [hp [hbx [hbA [htx [hb [hprop [hc [ha hidx]]]]]]]]]]]]].
  exact (prop_ctor ind k _ _ u v args (declared_ind0 _ _ _ hdm hi hb) hprop).
Qed.

(** A propositional product in a modelled context contains [∅] when its
    codomain does, in the context extended by a value of its domain. *)
Lemma prod_step φ Γ γ v na sA sB A B T :
  (Σr, φ) ⨾ Γ ⊢ tProd na sA sB A B : T -> Sort.is_propositional sB ->
  sat_ctx g v γ Γ ->
  (forall a, a ∈ interp g v γ A -> sat_ctx g v (scons a γ) (Γ ,, vass na sA A) ->
     (Σr, φ) ⨾ Γ ,, vass na sA A ⊢ B : tSort sB -> ∅ ∈ interp g v (scons a γ) B) ->
  ∅ ∈ interp g v γ (tProd na sA sB A B).
Proof.
  intros ht hs hγ h. apply empty_in_prod; [exact hs|]. intros a ha.
  apply h; [exact ha| |exact (inversion_Prod_codom ht)].
  split; [exact hγ|]. split; [exact ha|exact ttS].
Qed.

(** A relevant product in a modelled context contains [lam ⟦A⟧ f] when [f a]
    belongs to its codomain at every value [a] of its domain. *)
Lemma prod_step_rel φ Γ γ v na sA sB A B T f :
  (Σr, φ) ⨾ Γ ⊢ tProd na sA sB A B : T -> Sort.is_propositional sB = false ->
  satisfies v (global_ext_constraints (Σr, φ)) -> sat_ctx g v γ Γ ->
  (forall a, a ∈ interp g v γ A -> sat_ctx g v (scons a γ) (Γ ,, vass na sA A) ->
     (Σr, φ) ⨾ Γ ,, vass na sA A ⊢ B : tSort sB -> f a ∈ interp g v (scons a γ) B) ->
  lam (interp g v γ A) f ∈ interp g v γ (tProd na sA sB A B).
Proof.
  intros ht hs hv hγ h. cbn [interp]. rw hs. have hB := inversion_Prod_codom ht.
  destruct (sound_in Σr φ Σr hm wfr eq_refl) as [snd _].
  destruct (snd _ _ _ hB) as [_ [hsem]].
  apply lam_in_pi; intros a ha.
  all: assert (hγ' : sat_ctx g v (scons a γ) (Γ ,, vass na sA A))
         by (split; [exact hγ|]; split; [exact ha|exact ttS]).
  - exact (lvl_product_cod v sA sB _ hs (hsem v _ hv hγ')).
  - exact (h a ha hγ' hB).
Qed.

(** The domain of a well typed product is typed by its annotation. *)
Lemma typing_Prod_dom φ Γ na sA sB A B T :
  (Σr, φ) ⨾ Γ ⊢ tProd na sA sB A B : T -> (Σr, φ) ⨾ Γ ⊢ A : tSort sA.
Proof.
  intros h. remember (tProd na sA sB A B) as t eqn:e.
  induction h; try discriminate e; [|exact (IHh1 e)|exact (IHh1 e)|exact (IHh1 e)].
  injection e as -> -> -> -> ->. exact (fst (lift_sort l)).
Qed.

(** Applies [eq_intro] to the equality node of the goal. *)
Ltac eq_intro_tac φ v ht hv hγ :=
  match goal with |- _ ∈ interp _ _ _ (tInd ?i _ _) =>
    match goal with he : is_true (ind_shaped eq_shape _ i) |- _ =>
      refine (eq_intro φ _ i _ _ _ _ _ v _ he ht hv hγ _) end end.

(** [x ≡ ∅] for a proof [hx : x ∈ ⟦eq A a b⟧]. *)
Ltac eq_proof_tac hx :=
  match type of hx with _ ∈ interp _ _ _ (tInd ?i _ _) =>
    match goal with he : is_true (ind_shaped eq_shape _ i) |- _ => exact (eq_proof _ _ _ _ _ he hx) end end.

(** [⟦eq_refl⟧ ≡ ∅]. *)
Ltac eq_ctor_tac :=
  match goal with |- interp _ _ _ (tConstruct ?i ?k ?u ?l) ≡ ∅ =>
    match goal with he : is_true (ind_shaped eq_shape _ i) |- _ => exact (eq_ctor i k u _ _ he) end end.

Lemma pi_valid φ T s :
  proof_irrelevance_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_valid Σr φ T.
Proof.
  intros h hty v hv. unfold proof_irrelevance_type in h. dmatch h.
  cbn [forallb] in h. unfold prop_sort in h. rtoProp.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ hty); [assumption|exact ttS|]. intros P hP hγ1 ht1.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht1); [assumption|exact hγ1|]. intros p hp hγ2 ht2.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht2); [assumption|exact hγ2|]. intros q hq hγ3 ht3.
  eq_intro_tac φ v ht3 hv hγ3.
  cbn in hP. rw interp_sort_prop in hP; [assumption|].
  exact (trans (in_prop_empty P p hP hp) (sym (in_prop_empty P q hP hq))).
Qed.

Lemma uip_valid φ T s :
  uip_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_valid Σr φ T.
Proof.
  intros h hty v hv. unfold uip_type in h. dmatch h.
  cbn [forallb] in h. unfold prop_sort in h. rtoProp.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ hty); [assumption|exact ttS|]. intros U hU hγ1 ht1.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht1); [assumption|exact hγ1|]. intros x hx hγ2 ht2.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht2); [assumption|exact hγ2|]. intros y hy hγ3 ht3.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht3); [assumption|exact hγ3|]. intros p hp hγ4 ht4.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht4); [assumption|exact hγ4|]. intros q hq hγ5 ht5.
  eq_intro_tac φ v ht5 hv hγ5.
  assert (hp0 : p ≡ ∅) by eq_proof_tac hp. assert (hq0 : q ≡ ∅) by eq_proof_tac hq.
  exact (trans hp0 (sym hq0)).
Qed.

Lemma uip_refl_valid φ T s :
  uip_refl_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_valid Σr φ T.
Proof.
  intros h hty v hv. unfold uip_refl_type in h. dmatch h.
  cbn [forallb] in h. unfold prop_sort in h. rtoProp.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ hty); [assumption|exact ttS|]. intros U hU hγ1 ht1.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht1); [assumption|exact hγ1|]. intros x hx hγ2 ht2.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht2); [assumption|exact hγ2|]. intros p hp hγ3 ht3.
  eq_intro_tac φ v ht3 hv hγ3.
  assert (hp0 : p ≡ ∅) by eq_proof_tac hp. refine (trans hp0 (sym _)). eq_ctor_tac.
Qed.

Lemma streicher_k_valid φ T s :
  streicher_k_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_valid Σr φ T.
Proof.
  intros h hty v hv. unfold streicher_k_type in h. dmatch h.
  cbn [forallb] in h. unfold prop_sort, type_sort in h. rtoProp.
  destruct (sound_in Σr φ Σr hm wfr eq_refl) as [snd _].
  apply (prod_step _ _ _ _ _ _ _ _ _ _ hty); [assumption|exact ttS|]. intros U hU hγ1 ht1.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht1); [assumption|exact hγ1|]. intros x hx hγ2 ht2.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht2); [assumption|exact hγ2|]. intros P hP hγ3 ht3.
  have hdom := typing_Prod_dom _ _ _ _ _ _ _ _ ht3.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht3); [assumption|exact hγ3|]. intros k hk hγ4 ht4.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht4); [assumption|exact hγ4|]. intros p hp hγ5 ht5.
  destruct (snd _ _ _ hdom) as [_ [hsem _]].
  have hkP := hsem v _ hv hγ3. cbn [interp] in hkP. rw interp_sort_prop in hkP; [assumption|].
  have hk0 := in_prop_empty _ _ hkP hk.
  assert (hp0 : p ≡ ∅) by eq_proof_tac hp.
  have hk' := transpS (fun z => z ∈ _) hk0 hk. cbn in hk' |- *.
  repeat match goal with e : is_true (negb _) |- _ => apply negb_true_iff in e end.
  repeat match goal with e : Sort.is_propositional ?a = false |- _ => rw e in hk' |- *; clear e end.
  match type of hk' with _ ∈ app _ (g_ctor _ ?i ?k ?u ?w ?l) =>
    match goal with he : is_true (ind_shaped eq_shape _ i) |- _ =>
      exact (transpS (fun z => ∅ ∈ app P z) (trans (eq_ctor i k u w l he) (sym hp0)) hk') end end.
Qed.

Lemma propext_valid φ T s :
  propext_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_valid Σr φ T.
Proof.
  intros h hty v hv. unfold propext_type in h. dmatch h.
  cbn [forallb] in h. unfold prop_sort in h. rtoProp.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ hty); [assumption|exact ttS|]. intros P hP hγ1 ht1.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht1); [assumption|exact hγ1|]. intros Q hQ hγ2 ht2.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht2); [assumption|exact hγ2|]. intros k hk hγ3 ht3.
  eq_intro_tac φ v ht3 hv hγ3.
  cbn in hP, hQ. rw interp_sort_prop in hP; [assumption|]. rw interp_sort_prop in hQ; [assumption|].
  cbn. assert (hiff : (∅ ∈ P -> ∅ ∈ Q) ∧ (∅ ∈ Q -> ∅ ∈ P)).
  { match goal with hi : is_true (is_iff _ _) |- _ => rename hi into hI end.
    unfold is_iff in hI. dmatch hI.
    - unfold type_sort in hI. rtoProp. cbn in hk.
      repeat match goal with e : is_true (negb _) |- _ => apply negb_true_iff in e end.
      repeat match goal with e : Sort.is_propositional ?a = false |- _ => rw e in hk; clear e end.
      exact (iff_sem _ _ _ _ _ _ ltac:(eassumption) hP hQ hk).
    - exact (Iff_elim _ _ _ _ _ _ ltac:(eassumption) hk). }
  destruct hiff as [hpq hqp].
  apply ZFext; intros z hz.
  - have e := in_prop_empty _ _ hP hz. refine (transpS (fun w => w ∈ Q) (sym e) _).
    apply hpq. exact (transpS (fun w => w ∈ P) e hz).
  - have e := in_prop_empty _ _ hQ hz. refine (transpS (fun w => w ∈ P) (sym e) _).
    apply hqp. exact (transpS (fun w => w ∈ Q) e hz).
Qed.

Lemma funext_valid φ T s :
  funext_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_valid Σr φ T.
Proof.
  intros h hty v hv. unfold funext_type in h. dmatch h.
  cbn [forallb] in h. unfold prop_sort, type_sort in h. rtoProp.
  repeat match goal with e : is_true (negb _) |- _ => apply negb_true_iff in e end.
  repeat match goal with e : is_true (@eqb sort _ _ _) |- _ => apply eqb_eq in e; subst end.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ hty); [assumption|exact ttS|]. intros A hA hγ1 ht1.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht1); [assumption|exact hγ1|]. intros B hB hγ2 ht2.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht2); [assumption|exact hγ2|]. intros f hf hγ3 ht3.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht3); [assumption|exact hγ3|]. intros f' hf' hγ4 ht4.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht4); [assumption|exact hγ4|]. intros k hk hγ5 ht5.
  eq_intro_tac φ v ht5 hv hγ5.
  cbn in hf, hf', hk |- *.
  repeat match goal with e : Sort.is_propositional ?a = false |- _ =>
    try rw e in hf; try rw e in hf'; try rw e in hk; clear e end.
  repeat match goal with e : is_true (Sort.is_propositional ?a) |- _ => try rw e in hk; clear e end.
  refine (pi_funext _ _ _ _ _ hf hf' _). intros a ha.
  have h0 := propPi_app _ _ _ _ hk ha. cbn beta in h0.
  match type of h0 with _ ∈ g_ind _ ?i _ _ _ =>
    match goal with he : is_true (ind_shaped eq_shape _ i) |- _ => exact (eq_elim _ _ _ _ _ _ he h0) end end.
Qed.

(** *** Quot.sound *)

(** The value of [Quot.mk] is an abstraction around the class of its last
    argument ([ModelSound.quot_val]). *)
Lemma quot_mk_value_lam mk u v : const_shaped quot_mk_shape Σr.(declarations) mk ->
  exS ZFSet (fun D1 => exS (ZFSet -> ZFSet) (fun D2 => g.(g_const) mk u v ≡ quot_mk_lam D1 D2)).
Proof.
  intros h. destruct (const_shaped_inv _ _ h) as [cb [hd hs]]. unfold quot_mk_shape in hs.
  destruct (cst_quot cb) as [[]|] eqn:hk; try discriminate hs.
  destruct (em_quot _ hm mk cb QuotMk u v hd hk) as [e].
  destruct (em_quot_ty _ hm mk cb QuotMk hd hk) as [_ [q' [m' [e' hT]]]].
  rw hT in e. cbn in e. exact (exS_intro _ _ _ (exS_intro _ _ _ e)).
Qed.

Lemma quot_sound_valid φ T s :
  quot_sound_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_valid Σr φ T.
Proof.
  intros h hty v hv. unfold quot_sound_type in h. dmatch h.
  cbn [forallb] in h. unfold prop_sort, type_sort in h. rtoProp.
  repeat match goal with e : is_true (negb _) |- _ => apply negb_true_iff in e end.
  repeat match goal with e : is_true (_ == _) |- _ => apply eqb_eq in e; subst end.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ hty); [assumption|exact ttS|]. intros A hA hγ1 ht1.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht1); [assumption|exact hγ1|]. intros R hR hγ2 ht2.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht2); [assumption|exact hγ2|]. intros a ha hγ3 ht3.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht3); [assumption|exact hγ3|]. intros b hb hγ4 ht4.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ ht4); [assumption|exact hγ4|]. intros k hk hγ5 ht5.
  eq_intro_tac φ v ht5 hv hγ5.
  cbn in hR, ha, hb, hk |- *.
  repeat match goal with e : Sort.is_propositional ?x = false |- _ =>
    try rw e in hR; try rw e in hk; try rw e; clear e end.
  have hP := app_in_pi _ _ _ _ _ (app_in_pi _ _ _ _ _ hR ha) hb. cbn beta in hP.
  rw interp_sort_prop in hP; [assumption|].
  have hab : qrel R a b := transpS (fun x => x ∈ _) (in_prop_empty _ _ hP hk) hk.
  match goal with he : context [const_shaped quot_mk_shape _ ?c] |- _ =>
    pose proof (quot_mk_value_lam c ui1 v he) as hmk end.
  destruct hmk as [D1 [D2 e]].
  refine (trans (fequal (fun M => app (app (app M A) R) a) e) _).
  refine (trans _ (sym (fequal (fun M => app (app (app M A) R) b) e))).
  exact (quot_mk_eq D1 D2 A R a b ha hb hab).
Qed.

(** The arguments of a well typed inductive node lie in the parameter and
    index telescopes of its declaration. *)
Lemma ind_node_tele φ Γ ind u args T v γ :
  (Σr, φ) ⨾ Γ ⊢ tInd ind u args : T ->
  satisfies v (global_ext_constraints (Σr, φ)) -> sat_ctx g v γ Γ ->
  ∑ mdecl idecl, declared_inductive Σr ind mdecl idecl ×
    Box (tsat g (subst_instance_valuation u v) (List.rev mdecl.(ind_params)) γ
           (firstn mdecl.(ind_npars) (map (interp g v γ) args)) ∧
         tsat g (subst_instance_valuation u v) (List.rev idecl.(ind_indices))
           (tenv g (subst_instance_valuation u v) (List.rev mdecl.(ind_params)) γ
              (map (interp g v γ) args))
           (skipn mdecl.(ind_npars) (map (interp g v γ) args))).
Proof.
  intros ht hv hγ.
  destruct (inversion_tInd ht) as [mdecl [idecl [_ [hd [hu hinst]]]]].
  exists mdecl, idecl. split; [exact hd|].
  destruct (sound_in Σr φ Σr hm wfr eq_refl) as [snd _].
  assert (hinst' : ctx_inst (fun Δ t T => ((Σr, φ) ;;; Δ |- t : T) × Pty (Σr, φ) g Δ t T)
                     Γ args (List.rev (ind_telescope mdecl idecl u))).
  { eapply ctx_inst_impl; [exact hinst|]. intros t U h. exact (h, snd _ _ _ h). }
  destruct (ctx_inst_sem _ _ _ _ _ hinst') as [_ [hs]].
  have hcl := em_closed _ hm _ _ _ hd.
  constructor.
  exact (ind_telescope_split _ (genv_of_ok _) v u mdecl idecl γ _ (ic_npars _ _ _ hcl) (hs v γ hv hγ)).
Qed.

Lemma sprop_eq_shaped decls e :
  ind_shaped sprop_eq_shape decls e -> ind_shaped eq_shape decls e.
Proof.
  unfold ind_shaped. destruct lookup_global as [[]|]; try discriminate.
  destruct inductive_ind; try discriminate. unfold sprop_eq_shape. now intros [-> _]%andb_prop.
Qed.

Lemma sprop_eq_shape_inv mdecl :
  sprop_eq_shape mdecl ->
  ∑ dx dA idecl di sA,
    (mdecl.(ind_npars) = 2) × (mdecl.(ind_params) = [dx; dA]) ×
    (dx.(decl_body) = None) × (dx.(decl_type) = tRel 0) ×
    (dA.(decl_body) = None) × (dA.(decl_type) = tSort sA) × (Sort.is_propositional sA) ×
    (mdecl.(ind_bodies) = [idecl]) × (idecl.(ind_indices) = [di]) ×
    (di.(decl_body) = None) × (di.(decl_type) = tRel 1).
Proof.
  intros h. unfold sprop_eq_shape in h. apply andb_prop in h as [h1 h2].
  unfold eq_shape in h1. dmatch h1. cbn in h2.
  do 5 eexists. repeat split; try reflexivity. exact h2.
Qed.

Lemma sprop_eq_sem φ T :
  sprop_eq_type Σr.(declarations) T -> forall Γ γ v S, (Σr, φ) ⨾ Γ ⊢ T : S ->
  satisfies v (global_ext_constraints (Σr, φ)) -> sat_ctx g v γ Γ ->
  ∅ ∈ interp g v γ T.
Proof.
  induction T; cbn [sprop_eq_type]; intros h Γ γ v S ht hv hγ; try discriminate h.
  - apply andb_prop in h as [hs2 h].
    apply (prod_step _ _ _ _ _ _ _ _ _ _ ht); [exact hs2|exact hγ|].
    intros a ha hγ' ht'. exact (IHT2 h _ _ _ _ ht' hv hγ').
  - destruct args as [|a [|x [|y [|? ?]]]]; try discriminate h.
    have he := sprop_eq_shaped _ _ h.
    refine (eq_intro φ _ _ _ _ _ _ _ v _ he ht hv hγ _).
    destruct (ind_node_tele φ Γ _ _ _ _ v γ ht hv hγ) as [mdecl' [idecl' [hd [[hpar hidx']]]]].
    destruct (ind_shaped_inv _ _ h) as [mdecl [hdm [hi hsh]]].
    have e := em_uniq _ hm _ _ _ hdm (proj1 hd). subst mdecl'.
    destruct (sprop_eq_shape_inv _ hsh) as [dx [dA [idecl [di [sA [hn [hp [hbx [htx [hbA [htA [hsA [hb [hii [hbi hti]]]]]]]]]]]]]]].
    have ei := declared_single _ _ _ _ hd hb. subst idecl'.
    rw hn hp in hpar. rw hn hp hii in hidx'. cbn in hpar, hidx'.
    rw hbx hbA htA htx in hpar. rw hbx hbA hbi hti in hidx'. cbn in hpar, hidx'.
    destruct hpar as [hA [hX _]]. destruct hidx' as [hY _].
    rw interp_sort_prop in hA; [exact hsA|].
    exact (trans (in_prop_empty _ _ hA hX) (sym (in_prop_empty _ _ hA hY))).
Qed.

Lemma sprop_eq_valid φ T s :
  sprop_eq_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_valid Σr φ T.
Proof. intros h hty v hv. exact (sprop_eq_sem φ T h [] _ v _ hty hv ttS). Qed.

(** *** Excluded middle *)

Lemma or_shape_inv mdecl :
  or_shape mdecl ->
  ∑ dB dA idecl c1 c2 d1 d2,
    (mdecl.(ind_npars) = 2) × (mdecl.(ind_params) = [dB; dA]) ×
    (dB.(decl_body) = None) × (dA.(decl_body) = None) ×
    (mdecl.(ind_bodies) = [idecl]) × (Sort.is_propositional idecl.(ind_sort)) ×
    (idecl.(ind_ctors) = [c1; c2]) ×
    (c1.(cstr_args) = [d1]) × (d1.(decl_body) = None) × (d1.(decl_type) = tRel 1) × (c1.(cstr_indices) = []) ×
    (c2.(cstr_args) = [d2]) × (d2.(decl_body) = None) × (d2.(decl_type) = tRel 0) × (c2.(cstr_indices) = []).
Proof.
  intros h. unfold or_shape in h. dmatch h. cbn [forallb] in h. unfold prop_sort in h. rtoProp.
  do 7 eexists. repeat split; try reflexivity. assumption.
Qed.

Lemma or_intro φ Γ ind u a b T v γ :
  ind_shaped or_shape Σr.(declarations) ind ->
  (Σr, φ) ⨾ Γ ⊢ tInd ind u [a; b] : T ->
  satisfies v (global_ext_constraints (Σr, φ)) -> sat_ctx g v γ Γ ->
  (∅ ∈ interp g v γ a) ∨ (∅ ∈ interp g v γ b) -> ∅ ∈ interp g v γ (tInd ind u [a; b]).
Proof.
  intros ho ht hv hγ hab.
  destruct (ind_node_fit φ Γ ind u _ T v γ ht hv hγ) as [mdecl' [idecl' [hd [hu [hpf]]]]].
  destruct (ind_shaped_inv _ _ ho) as [mdecl [hdm [hi hsh]]].
  have e := em_uniq _ hm _ _ _ hdm (proj1 hd). subst mdecl'.
  destruct (or_shape_inv _ hsh) as [dB [dA [idecl [c1 [c2 [d1 [d2 [hn [hp [hbB [hbA [hb [hprop [hc
    [ha1 [hb1 [ht1 [hi1 [ha2 [hb2 [ht2 hi2]]]]]]]]]]]]]]]]]]]]].
  have ei := declared_single _ _ _ _ hd hb. subst idecl'.
  have hinf : ind_informative idecl by (left; rw hc; discriminate).
  destruct (em_ind _ hm φ ind _ _ u v _ hd hinf hu hv hpf) as [hind].
  cbn [interp]. refine (transpS (fun X => ∅ ∈ X) (sym hind) _).
  set (X := interp g v γ a). set (Y := interp g v γ b).
  change (map (interp g v γ) [a; b]) with ([X; Y] ++ []).
  assert (hpenv : forall i, penv g (subst_instance_valuation u v) mdecl [X; Y] i ≡ scons Y (scons X junk) i).
  { intros i. unfold penv, ptel. rw hp. cbn. rw hbA hbB. reflexivity. }
  destruct hab as [hX|hY].
  - have h := ind_sem_intro g mdecl idecl 0 u v [X; Y] [] [∅] (eq_sym hn).
    unfold ctor_sem, ctor_val in h. rw hprop in h. apply h.
    unfold ctor_fits. rw hc. cbn [nth_error]. unfold ctel, cindices. rw ha1 hi1.
    destruct d1 as [? [?|] ? ?]; cbn in hb1, ht1; [discriminate|]. subst. cbn.
    split; [reflexivity|]. split; [|reflexivity]. split; [|exact ttS].
    exact (transpS (fun z => ∅ ∈ z) (sym (hpenv 1)) hX).
  - have h := ind_sem_intro g mdecl idecl 1 u v [X; Y] [] [∅] (eq_sym hn).
    unfold ctor_sem, ctor_val in h. rw hprop in h. apply h.
    unfold ctor_fits. rw hc. cbn [nth_error]. unfold ctel, cindices. rw ha2 hi2.
    destruct d2 as [? [?|] ? ?]; cbn in hb2, ht2; [discriminate|]. subst. cbn.
    split; [reflexivity|]. split; [|reflexivity]. split; [|exact ttS].
    exact (transpS (fun z => ∅ ∈ z) (sym (hpenv 0)) hY).
Qed.

(** Rocq's [not P] is a product over [P]. *)
Lemma not_sem c u v P :
  const_shaped (not_shape Σr.(declarations)) Σr.(declarations) c -> P ∈ 𝒫 oneS ->
  (forall X, ∅ ∈ propPi P (fun _ => X)) -> ∅ ∈ app (g.(g_const) c u v) P.
Proof.
  intros hc hP h. destruct (const_shaped_inv _ _ hc) as [cb [hdc hsh]].
  unfold not_shape in hsh. destruct (cst_body cb) as [b|] eqn:hb; [|discriminate].
  dmatch hsh. unfold prop_sort in hsh. rtoProp.
  repeat match goal with e : is_true (type_sort _) |- _ => apply type_sort_false in e end.
  destruct (em_body _ hm c cb _ u v (fun _ => ∅) hdc hb) as [e].
  have e' := trans e (interp_subst_instance _ _ _ _ _ (genv_of_ok _)). clear e.
  cbn in e'.
  repeat match goal with
  | e : Sort.is_propositional ?s = false |- _ => rw e in e'; clear e
  | e : is_true (Sort.is_propositional ?s) |- _ =>
    first [rw e in e' | rw (interp_sort_prop _ s e) in e']; clear e
  end.
  refine (transpS (fun F => ∅ ∈ app F P) (sym e') _).
  refine (transpS (fun z => ∅ ∈ z) (sym (app_lam _ _ _ hP)) _). apply h.
Qed.

Lemma classic_valid (hem : em_hyp) φ T s :
  classic_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_valid Σr φ T.
Proof.
  intros h hty v hv. unfold classic_type in h. dmatch h. unfold prop_sort in h. rtoProp.
  apply (prod_step _ _ _ _ _ _ _ _ _ _ hty); [assumption|exact ttS|]. intros P hP hγ1 ht1.
  match goal with ho : is_true (ind_shaped or_shape _ ?o) |- _ =>
    refine (or_intro φ _ o _ _ _ _ v _ ho ht1 hv hγ1 _) end.
  cbn in hP. rw interp_sort_prop in hP; [assumption|].
  destruct (hem ∅ P) as [hin|hout]; [left; exact hin|right].
  assert (key : forall X, ∅ ∈ propPi P (fun _ => X)).
  { intros X. apply empty_in_propPi. intros a ha.
    destruct (hout (transpS (fun z => z ∈ P) (in_prop_empty P a hP ha) ha)). }
  match goal with hN : is_true (is_not _ _) |- _ => rename hN into hN0 end.
  unfold is_not in hN0. dmatch hN0.
  - rtoProp. unfold prop_sort in *. cbn.
    match goal with e : is_true (Sort.is_propositional ?a) |- context [Sort.is_propositional ?a] => rw e end.
    apply key.
  - rtoProp. unfold type_sort in *. cbn.
    match goal with e : is_true (negb ?a) |- _ => apply negb_true_iff in e; rw e end.
    exact (not_sem _ _ _ _ ltac:(eassumption) hP key).
Qed.

(** *** The axiom of choice *)

Lemma nonempty_shape_inv mdecl :
  nonempty_shape mdecl ->
  ∑ dA sA idecl cdecl da,
    (mdecl.(ind_npars) = 1) × (mdecl.(ind_params) = [dA]) ×
    (dA.(decl_body) = None) × (dA.(decl_type) = tSort sA) ×
    (mdecl.(ind_bodies) = [idecl]) × (Sort.is_propositional idecl.(ind_sort)) ×
    (idecl.(ind_ctors) = [cdecl]) × (cdecl.(cstr_args) = [da]) ×
    (da.(decl_body) = None) × (da.(decl_type) = tRel 0) × (cdecl.(cstr_indices) = []).
Proof.
  intros h. unfold nonempty_shape in h. dmatch h.
  do 5 eexists. repeat split; try reflexivity. exact h.
Qed.

(** A proof of [Nonempty A] has a field in [A]. *)
Lemma nonempty_elim ind u v A x :
  ind_shaped nonempty_shape Σr.(declarations) ind -> x ∈ g.(g_ind) ind u v [A] ->
  exS ZFSet (fun a => a ∈ A).
Proof.
  intros hne hx. destruct (ind_shaped_inv _ _ hne) as [mdecl [hdm [hi hsh]]].
  destruct (nonempty_shape_inv _ hsh)
    as [dA [sA [idecl [cdecl [da [hn [hp [hbA [htA [hb [hprop [hc [hargs [hba [hta hidx]]]]]]]]]]]]]]].
  have hd := declared_ind0 _ _ _ hdm hi hb.
  have hinf : ind_informative idecl by (left; rw hc; discriminate).
  destruct (em_sub _ hm _ _ _ u v _ _ hd hinf hx) as [[_ [hx' _]]].
  have hc' := ind_sem_elim g mdecl idecl u v [A] [] x (eq_sym hn) hx'. clear hx'.
  destruct hc' as [k [bs [_ hfit]]].
  unfold ctor_fits in hfit. rw hc in hfit.
  destruct k as [|k]; [|destruct k; destruct hfit].
  destruct hfit as [_ [hbs _]]. unfold ctel, penv, ptel in hbs. rw hargs hp in hbs. cbn in hbs.
  rw hbA hba hta in hbs. cbn in hbs.
  destruct hbs as [h0 _]. exact (exS_intro _ _ _ h0).
Qed.

(** The instance in [Type] denotes the choice function [α ↦ (h ↦ ZFchoice
    α)], which needs global choice; the instance in a propositional sort is
    a true proposition, since a proposition with an element contains
    [∅]. *)
Lemma choice_valid (hac : ac_hyp) φ T s :
  choice_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T.
Proof.
  intros h hty. unfold choice_type in h. dmatch h. rtoProp.
  match goal with h : is_true (ind_shaped nonempty_shape _ ?n) |- _ => rename h into hne end.
  match goal with h : is_true (orb _ _) |- _ => destruct (orb_prop _ _ h) as [hrel|hprop] end.
  - apply andb_prop in hrel as [hs1 hs3]. apply negb_true_iff in hs1, hs3.
    apply axiom_inhabited_ok; [exact hac|]. intros v hv.
    match goal with |- context [tProd _ _ _ (tSort ?sA) (tProd _ _ _ ?N _)] =>
      refine (exS_intro _ _ (lam (interp g v (fun _ => ∅) (tSort sA))
                (fun α => lam (interp g v (scons α (fun _ => ∅)) N) (fun _ => ZFchoice α))) _) end.
    apply (prod_step_rel φ [] _ v _ _ _ _ _ _ _ hty); [assumption|exact hv|exact ttS|].
    intros α hα hγ1 ht1.
    apply (prod_step_rel φ _ _ v _ _ _ _ _ _ _ ht1); [assumption|exact hv|exact hγ1|].
    intros k hk hγ2 ht2. cbn in hk |- *. apply hac.
    exact (nonempty_elim _ _ _ _ _ hne hk).
  - apply andb_prop in hprop as [hprop hs3]. apply andb_prop in hprop as [hsA hs1].
    unfold prop_sort in *.
    apply axiom_valid_ok. intros v hv.
    apply (prod_step _ _ _ _ _ _ _ _ _ _ hty); [assumption|exact ttS|]. intros A hA hγ1 ht1.
    apply (prod_step _ _ _ _ _ _ _ _ _ _ ht1); [assumption|exact hγ1|]. intros k hk hγ2 ht2.
    cbn in hA, hk |- *. rw interp_sort_prop in hA; [assumption|].
    destruct (nonempty_elim _ _ _ _ _ hne hk) as [a ha].
    exact (transpS (fun z => z ∈ A) (in_prop_empty A a hA ha) ha).
Qed.

(** *** Indefinite description *)

Record sigma_fields (ps : sort -> bool) (mdecl : mutual_inductive_body) : Type := {
  sg_dP : context_decl; sg_dA : context_decl; sg_idecl : one_inductive_body; sg_cdecl : constructor_body;
  sg_dp : context_decl; sg_dx : context_decl; sg_sa : sort;
  sg_npars : mdecl.(ind_npars) = 2;
  sg_params : mdecl.(ind_params) = [sg_dP; sg_dA];
  sg_bP : sg_dP.(decl_body) = None;
  sg_bA : sg_dA.(decl_body) = None;
  sg_bodies : mdecl.(ind_bodies) = [sg_idecl];
  sg_sort : ps sg_idecl.(ind_sort);
  sg_ctors : sg_idecl.(ind_ctors) = [sg_cdecl];
  sg_args : sg_cdecl.(cstr_args) = [sg_dp; sg_dx];
  sg_indices : sg_cdecl.(cstr_indices) = [];
  sg_bp : sg_dp.(decl_body) = None;
  sg_bx : sg_dx.(decl_body) = None;
  sg_tx : sg_dx.(decl_type) = tRel 1;
  sg_tp : ∑ na sA A B, sg_dp.(decl_type) = tApp na sA sg_sa A B (tRel 1) (tRel 0);
  sg_rel : Sort.is_propositional sg_sa = false }.

Lemma sigma_shape_inv ps mdecl : sigma_shape ps mdecl -> sigma_fields ps mdecl.
Proof.
  intros h. unfold sigma_shape in h. dmatch h. rtoProp.
  match goal with e : is_true (type_sort _) |- _ => apply type_sort_false in e end.
  econstructor; try solve [reflexivity|eassumption]. do 4 eexists. reflexivity.
Qed.

Lemma ex_elim ind u v A P x :
  ind_shaped ex_shape Σr.(declarations) ind -> x ∈ g.(g_ind) ind u v [A; P] ->
  exS ZFSet (fun a => a ∈ A ∧ exS ZFSet (fun p => p ∈ app P a)).
Proof.
  intros he hx. destruct (ind_shaped_inv _ _ he) as [mdecl [hdm [hi hsh]]].
  destruct (sigma_shape_inv _ _ hsh) as [dP dA idecl cdecl dp dx sa hn hp hbP hbA hb _ hc hargs _ hbp hbx htx
    [na [sA' [A' [B' htp]]]] hrel].
  have hd := declared_ind0 _ _ _ hdm hi hb.
  have hinf : ind_informative idecl by (left; rw hc; discriminate).
  destruct (em_sub _ hm _ _ _ u v _ _ hd hinf hx) as [[_ [hx' _]]].
  have hc' := ind_sem_elim g mdecl idecl u v [A; P] [] x (eq_sym hn) hx'. clear hx'.
  destruct hc' as [k [bs [_ hfit]]].
  unfold ctor_fits in hfit. rw hc in hfit.
  destruct k as [|k]; [|destruct k; destruct hfit].
  destruct hfit as [_ [hbs _]]. unfold ctel, penv, ptel in hbs. rw hargs hp in hbs. cbn in hbs.
  rw hbA hbP hbx hbp htx htp in hbs. cbn in hbs. rw hrel in hbs.
  destruct hbs as [h0 [h1 _]]. exact (exS_intro _ _ _ (mkAndS h0 (exS_intro _ _ _ h1))).
Qed.

Lemma sig_intro φ Γ ind u a p T v γ x y :
  ind_shaped sig_shape Σr.(declarations) ind ->
  (Σr, φ) ⨾ Γ ⊢ tInd ind u [a; p] : T ->
  satisfies v (global_ext_constraints (Σr, φ)) -> sat_ctx g v γ Γ ->
  x ∈ interp g v γ a -> y ∈ app (interp g v γ p) x ->
  ⟨ tag 0 ; enc [x; y] ⟩ ∈ interp g v γ (tInd ind u [a; p]).
Proof.
  intros hs ht hv hγ hx hy.
  destruct (ind_node_fit φ Γ ind u _ T v γ ht hv hγ) as [mdecl' [idecl' [hd [hu [hpf]]]]].
  destruct (ind_shaped_inv _ _ hs) as [mdecl [hdm [hi hsh]]].
  have e := em_uniq _ hm _ _ _ hdm (proj1 hd). subst mdecl'.
  destruct (sigma_shape_inv _ _ hsh) as [dP dA idecl cdecl dp dx sa hn hp hbP hbA hb hsort hc hargs hidx
    hbp hbx htx [na [sA' [A' [B' htp]]]] hrel].
  have ei := declared_single _ _ _ _ hd hb. subst idecl'.
  have hinf : ind_informative idecl by (left; rw hc; discriminate).
  destruct (em_ind _ hm φ ind _ _ u v _ hd hinf hu hv hpf) as [hind].
  cbn [interp]. refine (transpS (fun X => _ ∈ X) (sym hind) _).
  set (A := interp g v γ a). set (P := interp g v γ p). fold A in hx. fold P in hy.
  change (map (interp g v γ) [a; p]) with ([A; P] ++ []).
  have h := ind_sem_intro g mdecl idecl 0 u v [A; P] [] [x; y] (eq_sym hn).
  unfold ctor_sem, ctor_val in h. apply type_sort_false in hsort. rw hsort hn in h. apply h.
  unfold ctor_fits. rw hc. cbn [nth_error]. unfold ctel, cindices. rw hargs hidx.
  split; [cbn; rw hbp hbx; reflexivity|]. split; [|reflexivity].
  unfold penv, ptel. rw hp. cbn. rw hbA hbP hbx hbp htx htp. cbn. rw hrel.
  split; [exact hx|]. split; [exact hy|exact ttS].
Qed.

(** The value at [A], [P] and a proof of [exists x, P x] is the tuple of
    an element [x] of [A] chosen among those with [P x] inhabited, and an
    element chosen in [P x]. *)
Definition descr_elt (A P : ZFSet) : ZFSet := ZFchoice (ZFcomp A (fun x => exS ZFSet (fun p => p ∈ app P x))).

Lemma indefinite_description_valid (hac : ac_hyp) φ T s :
  indefinite_description_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T.
Proof.
  intros h hty. unfold indefinite_description_type in h. dmatch h. cbn [forallb] in h. rtoProp.
  repeat match goal with e : is_true (type_sort _) |- _ => apply type_sort_false in e end.
  match goal with he : is_true (ind_shaped ex_shape _ _) |- _ => rename he into hex end.
  match goal with hs : is_true (ind_shaped sig_shape _ _) |- _ => rename hs into hsig end.
  apply axiom_inhabited_ok; [exact hac|]. intros v hv.
  match goal with |- context [tProd _ _ _ (tSort ?sA) (tProd _ _ _ ?PT (tProd _ _ _ ?E _))] =>
    refine (exS_intro _ _ (lam (interp g v (fun _ => ∅) (tSort sA)) (fun A =>
              lam (interp g v (scons A (fun _ => ∅)) PT) (fun P =>
              lam (interp g v (scons P (scons A (fun _ => ∅))) E) (fun _ =>
                ⟨ tag 0 ; enc [descr_elt A P; ZFchoice (app P (descr_elt A P))] ⟩)))) _) end.
  apply (prod_step_rel φ [] _ v _ _ _ _ _ _ _ hty); [assumption|exact hv|exact ttS|].
  intros A hA hγ1 ht1.
  apply (prod_step_rel φ _ _ v _ _ _ _ _ _ _ ht1); [assumption|exact hv|exact hγ1|].
  intros P hP hγ2 ht2.
  apply (prod_step_rel φ _ _ v _ _ _ _ _ _ _ ht2); [assumption|exact hv|exact hγ2|].
  intros k hk hγ3 ht3. cbn in hk.
  destruct (ex_elim _ _ _ _ _ _ hex hk) as [a [ha hpa]].
  assert (hd : descr_elt A P ∈ ZFcomp A (fun x => exS ZFSet (fun p => p ∈ app P x))).
  { apply hac. exact (exS_intro _ _ a (sndS (ZFincomp _ _ _) (mkAndS ha hpa))). }
  apply ZFincomp in hd. destruct hd as [hdA hdP].
  exact (sig_intro φ _ _ _ _ _ _ v _ _ _ hsig ht3 hv hγ3 hdA (hac _ hdP)).
Qed.

(** The value at [A], [P] and a proof of [inhabited A] is the tuple of an
    element [x] of [A] with [P x] inhabited if there is one, and an element
    chosen in [(exists x, P x) -> P x]; excluded middle, which global choice
    proves, decides whether there is one. *)
Definition eps_elt (A P : ZFSet) : ZFSet :=
  ZFchoice (ZFcomp A (fun x => exS ZFSet (fun p => p ∈ app P x) ∨
                               ¬ exS ZFSet (fun y => y ∈ A ∧ exS ZFSet (fun p => p ∈ app P y)))).

Lemma epsilon_valid (hac : ac_hyp) φ T s :
  epsilon_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T.
Proof.
  intros h hty. unfold epsilon_type in h. dmatch h. cbn [forallb] in h. rtoProp.
  repeat match goal with e : is_true (type_sort _) |- _ => apply type_sort_false in e end.
  repeat match goal with e : is_true (prop_sort _) |- _ => unfold prop_sort in e end.
  match goal with hn : is_true (ind_shaped nonempty_shape _ _) |- _ => rename hn into hne end.
  match goal with he : is_true (ind_shaped ex_shape _ _) |- _ => rename he into hex end.
  match goal with hs : is_true (ind_shaped sig_shape _ _) |- _ => rename hs into hsig end.
  apply axiom_inhabited_ok; [exact hac|]. intros v hv.
  match goal with |- context [tProd _ _ _ (tSort ?sA) (tProd _ _ _ ?PT (tProd _ _ _ ?N (tInd _ _ [_; ?L])))] =>
    refine (exS_intro _ _ (lam (interp g v (fun _ => ∅) (tSort sA)) (fun A =>
              lam (interp g v (scons A (fun _ => ∅)) PT) (fun P =>
              lam (interp g v (scons P (scons A (fun _ => ∅))) N) (fun k =>
                ⟨ tag 0 ; enc [eps_elt A P;
                               ZFchoice (app (interp g v (scons k (scons P (scons A (fun _ => ∅)))) L)
                                             (eps_elt A P))] ⟩)))) _) end.
  apply (prod_step_rel φ [] _ v _ _ _ _ _ _ _ hty); [assumption|exact hv|exact ttS|].
  intros A hA hγ1 ht1.
  apply (prod_step_rel φ _ _ v _ _ _ _ _ _ _ ht1); [assumption|exact hv|exact hγ1|].
  intros P hP hγ2 ht2.
  apply (prod_step_rel φ _ _ v _ _ _ _ _ _ _ ht2); [assumption|exact hv|exact hγ2|].
  intros k hk hγ3 ht3. cbn in hk.
  (* [eps_elt A P] belongs to its set, by excluded middle *)
  set (Q := exS ZFSet (fun y => y ∈ A ∧ exS ZFSet (fun p => p ∈ app P y))).
  assert (hd : eps_elt A P ∈ ZFcomp A (fun x => exS ZFSet (fun p => p ∈ app P x) ∨ ¬ Q)).
  { apply hac. destruct (em_prop (ac_em hac) Q) as [[y [hy hpy]]|hnQ].
    - exists y. apply ZFincomp. split; [exact hy|left; exact hpy].
    - destruct (nonempty_elim _ _ _ _ _ hne hk) as [a ha].
      exists a. apply ZFincomp. split; [exact ha|right; exact hnQ]. }
  apply ZFincomp in hd. destruct hd as [hdA hdP].
  refine (sig_intro φ _ _ _ _ _ _ v _ _ _ hsig ht3 hv hγ3 hdA (hac _ _)).
  (* the implication [(exists x, P x) -> P x] at [eps_elt A P] contains [∅] *)
  exists ∅. cbn [interp].
  repeat match goal with e : Sort.is_propositional ?a = false |- context [Sort.is_propositional ?a] => rw e end.
  refine (transpS (fun z => ∅ ∈ z) (sym (app_lam _ _ _ hdA)) _). cbn beta. cbn [interp].
  repeat match goal with e : Sort.is_propositional ?a = false |- context [Sort.is_propositional ?a] => rw e end.
  repeat match goal with e : is_true (Sort.is_propositional ?a) |- context [Sort.is_propositional ?a] => rw e end.
  apply empty_in_propPi. intros w hw. cbn in hw.
  destruct (ex_elim _ _ _ _ _ _ hex hw) as [y [hy hpy]].
  destruct hdP as [[q hq]|hnQ]; [|destruct (hnQ (exS_intro _ _ y (mkAndS hy hpy)))].
  cbn in hP. repeat match goal with e : Sort.is_propositional ?a = false |- _ => rw e in hP; clear e end.
  have hPx := app_in_pi _ _ _ _ _ hP hdA. cbn beta in hPx.
  match goal with e : is_true (Sort.is_propositional ?sP), h : _ ∈ interp_sort _ ?sP |- _ =>
    rw (interp_sort_prop _ sP e) in h end.
  exact (transpS (fun z => z ∈ _) (in_prop_empty _ _ hPx hq) hq).
Qed.

(** Every form of the axiom of choice, well typed in a modelled
    environment, contains the element chosen in it, under global choice. *)
Lemma choice_axiom_valid (hac : ac_hyp) φ T s :
  choice_axiom_type Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T.
Proof.
  unfold choice_axiom_type. intros h hty.
  destruct (choice_type _ T) eqn:e1; [exact (choice_valid hac φ T s e1 hty)|].
  destruct (indefinite_description_type _ T) eqn:e2; [exact (indefinite_description_valid hac φ T s e2 hty)|].
  exact (epsilon_valid hac φ T s h hty).
Qed.

(** Every safe axiom type of a proposition, well typed in a modelled
    environment, is a true proposition; excluded middle needs excluded
    middle on membership. *)
Theorem safe_axiom_valid em (hem : em = true -> em_hyp) φ T s :
  safe_axiom_type em false Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_valid Σr φ T.
Proof.
  unfold safe_axiom_type. cbn [andb]. rw orb_false_r. intros h hty.
  destruct (proof_irrelevance_type _ T) eqn:e1; [exact (pi_valid φ T s e1 hty)|].
  destruct (uip_type _ T) eqn:e2; [exact (uip_valid φ T s e2 hty)|].
  destruct (uip_refl_type _ T) eqn:e3; [exact (uip_refl_valid φ T s e3 hty)|].
  destruct (streicher_k_type _ T) eqn:e4; [exact (streicher_k_valid φ T s e4 hty)|].
  destruct (propext_type _ T) eqn:e5; [exact (propext_valid φ T s e5 hty)|].
  destruct (funext_type _ T) eqn:e6; [exact (funext_valid φ T s e6 hty)|].
  destruct (quot_sound_type _ T) eqn:e7; [exact (quot_sound_valid φ T s e7 hty)|].
  destruct (sprop_eq_type _ T) eqn:e8; [exact (sprop_eq_valid φ T s e8 hty)|].
  destruct em; [|discriminate h].
  exact (classic_valid (hem eq_refl) φ T s h hty).
Qed.

(** Every safe axiom type, well typed in a modelled environment, contains
    the element chosen in it; the axiom of choice needs global choice. *)
Theorem safe_axiom_ok em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp) φ T s :
  safe_axiom_type em ac Σr.(declarations) T -> (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T.
Proof.
  intros h hty.
  destruct ac; [destruct (choice_axiom_type Σr.(declarations) T) eqn:ec|].
  - exact (choice_axiom_valid (hac eq_refl) φ T s ec hty).
  - apply axiom_valid_ok. refine (safe_axiom_valid em hem φ T s _ hty).
    unfold safe_axiom_type in h |- *. rw ec in h. exact h.
  - exact (axiom_valid_ok _ _ _ (safe_axiom_valid em hem φ T s h hty)).
Qed.

End Axioms.

End ModelAxioms.
