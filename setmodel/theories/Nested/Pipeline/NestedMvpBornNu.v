(** * Run 92 (D91-2): nonuniform data parameters of a container become
      indices of its born copies

    [mvp_icontainer] asks every parameter of a container to be uniform
    ([ind_npars_rec = ind_npars]).  [mvp_icontainer_nu] drops that
    conjunct and asks instead that the nonuniform parameters (the last
    [ind_npars - ind_npars_rec] ones, i.e. the [ind_npars - ind_npars_rec]
    innermost entries of [ind_params]) be DATA: their types are not arities
    (predicate/type nonuniform parameters stay forbidden).  Every
    [mvp_icontainer] block passes it ([mvp_icontainer_nu_of]).

    Born keys ([mvp_bixn_key]) then MOVE every target-free argument at a
    nonuniform position, whether or not it mentions a copy-local variable:
    by the run 84 discipline ([NestedMvpBornIx]) a moved argument is a
    capture of the copy, i.e. a leading INDEX, as in Rocq's kernel.  A
    recursive occurrence of the container inside its own constructors at a
    different nonuniform argument (e.g. [All2i .. (S n) ..]) is then the
    same key at another capture argument, so the table stays finite.  On a
    uniform container the moving rule is the run 84 one
    ([mvp_bixn_mvb_uniform]).  The walk, the compile and the iteration are
    the run 92 [NestedMvpBornBeta2] ones over the new key ([_n2]/[_n3]).
    Nothing upstream changes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICTyping.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpBornIx
  NestedMvpBornChecks NestedMvpBornIxK NestedMvpBornIxW NestedMvpNorm NestedMvpNormGen NestedMvpBornStrip NestedMvpBornStripC NestedMvpBornFix NestedMvpInfer NestedMvpBetaChain
  NestedMvpNorm2 NestedMvpBornBeta2 NestedMvpNormGen2.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornStrip.NestedMvpNormGenCopy MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFix.NestedMvpNormGenWl.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Import PCUICEnvironment.

(** ** The relaxed container check *)

Definition mvp_nu_data (cdecl : mutual_inductive_body) : bool :=
  forallb (fun d => negb (isArity d.(decl_type))) (firstn (cdecl.(ind_npars) - cdecl.(ind_npars_rec)) cdecl.(ind_params)).

Definition mvp_icontainer_nu (cdecl : mutual_inductive_body) : bool :=
  (cdecl.(ind_npars_rec) <=? cdecl.(ind_npars)) && mvp_nu_data cdecl &&
  (#|cdecl.(ind_params)| =? cdecl.(ind_npars)) && forallb is_assumption cdecl.(ind_params) &&
  forallb (fun idecl =>
    negb (Sort.is_propositional idecl.(ind_sort)) &&
    forallb (fun c => forallb is_assumption c.(cstr_args)) idecl.(ind_ctors))
    cdecl.(ind_bodies).

Record icontainer_nu_spec (cdecl : mutual_inductive_body) : Prop := {
  icn_le : cdecl.(ind_npars_rec) <= cdecl.(ind_npars);
  icn_data : Forall (fun d => isArity d.(decl_type) = false)
    (firstn (cdecl.(ind_npars) - cdecl.(ind_npars_rec)) cdecl.(ind_params));
  icn_count : #|cdecl.(ind_params)| = cdecl.(ind_npars);
  icn_parameters : Forall (fun d => d.(decl_body) = None) cdecl.(ind_params);
  icn_bodies : Forall (fun idecl =>
    Sort.is_propositional idecl.(ind_sort) = false /\
    Forall (fun c => Forall (fun d => d.(decl_body) = None) c.(cstr_args)) idecl.(ind_ctors))
    cdecl.(ind_bodies) }.

Lemma mvp_nu_data_spec cdecl :
  mvp_nu_data cdecl <-> Forall (fun d => isArity d.(decl_type) = false)
    (firstn (cdecl.(ind_npars) - cdecl.(ind_npars_rec)) cdecl.(ind_params)).
Proof.
  rw /mvp_nu_data. split.
  - intros h. apply forallb_Forall in h. eapply Forall_impl; [exact h|]. cbn.
    intros d. by destruct isArity.
  - intros h. apply Forall_forallb with (1 := h). intros d e. by rw e.
Qed.

Lemma mvp_icontainer_nu_spec cdecl : mvp_icontainer_nu cdecl <-> icontainer_nu_spec cdecl.
Proof.
  rw /mvp_icontainer_nu. split.
  - move/andP => [/andP [/andP [/andP [/Nat.leb_spec0 h0 hd] /Nat.eqb_spec h2] h3] h4].
    constructor; [exact h0|exact (proj1 (mvp_nu_data_spec _) hd)|exact h2|exact (proj1 (forallb_assumption_spec _) h3)|].
    apply forallb_Forall in h4. eapply Forall_impl; [exact h4|]. cbn.
    move=> idecl /andP [hp hc]. split; [destruct Sort.is_propositional; easy|].
    apply forallb_Forall in hc. eapply Forall_impl; [exact hc|]. cbn.
    move=> c h. exact (proj1 (forallb_assumption_spec _) h).
  - intros [h0 hd h2 h3 h4]. rw h2 Nat.eqb_refl (proj2 (Nat.leb_le _ _) h0) (proj2 (mvp_nu_data_spec _) hd) /=.
    apply/andP; split; [exact (proj2 (forallb_assumption_spec _) h3)|].
    apply Forall_forallb with (1 := h4). move=> idecl [hp hc]. rw hp /=.
    apply Forall_forallb with (1 := hc). move=> c h. exact (proj2 (forallb_assumption_spec _) h).
Qed.

(** Every uniform container passes the relaxed check. *)
Lemma mvp_icontainer_nu_of cdecl : mvp_icontainer cdecl -> mvp_icontainer_nu cdecl.
Proof.
  move/mvp_icontainer_spec => [h1 h2 h3 h4]. apply/mvp_icontainer_nu_spec. constructor; try assumption.
  - lia.
  - rw h1 Nat.sub_diag. constructor.
Qed.

(** ** Born keys moving the nonuniform data arguments *)

Section BornNu.
Context {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab} {ft2 : mvp_ftab2}.

(** Argument [a] at parameter position [j] of a container with [nr]
    uniform parameters, at copy depth [d]. *)
Definition mvp_bixn_mvb (nr d j : nat) (a : term) : bool :=
  mvp_bix_mvb target d a || ((nr <=? j) && no_ind_occ target a).

Lemma mvp_bixn_mvb_uniform nr d j a : j < nr -> mvp_bixn_mvb nr d j a = mvp_bix_mvb target d a.
Proof. intros h. rw /mvp_bixn_mvb. destruct (Nat.leb_spec0 nr j); [lia|]. by rw orb_false_r. Qed.

Fixpoint mvp_bixn_kept (nr d j : nat) (ps : list term) : list term :=
  match ps with
  | [] => []
  | a :: ps => (if mvp_bixn_mvb nr d j a then mvp_bix_hole else a) :: mvp_bixn_kept nr d (S j) ps
  end.

Fixpoint mvp_bixn_mvs (nr d j : nat) (ps : list term) : list term :=
  match ps with
  | [] => []
  | a :: ps => (if mvp_bixn_mvb nr d j a then [a] else []) ++ mvp_bixn_mvs nr d (S j) ps
  end.

Fixpoint mvp_bixn_args (nr d p : nat) (cs : list nat) (r j : nat) (ps : list term) : list term :=
  match ps with
  | [] => []
  | a :: ps =>
    if mvp_bixn_mvb nr d j a then tRel (p - 1 - r) :: mvp_bixn_args nr d p cs (S r) (S j) ps
    else lift0 p (mvp_abstract cs d a) :: mvp_bixn_args nr d p cs r (S j) ps
  end.

Fixpoint mvp_bixn_binders (nr d : nat) (u : Instance.t) (cs : list nat) (r j : nat) (prev : list term)
  (ps : list term) (pars : context) : option (list nested_binder) :=
  match ps, pars with
  | [], _ => Some []
  | a :: ps, dc :: pars =>
    if mvp_bixn_mvb nr d j a then
      match mvp_bixn_binders nr d u cs (S r) (S j) (map (lift0 1) prev ++ [tRel 0]) ps pars with
      | Some bs => Some ({| nb_name := dc.(decl_name); nb_sort := subst_instance u dc.(decl_sort);
                            nb_type := subst (List.rev prev) 0 (subst_instance u dc.(decl_type)) |} :: bs)
      | None => None
      end
    else mvp_bixn_binders nr d u cs r (S j) (prev ++ [lift0 r (mvp_abstract cs d a)]) ps pars
  | _ :: _, [] => None
  end.

Definition mvp_bixn_key0 (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (inductive * mvp_key * list nat * list nested_binder * list term) :=
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    match mvp_bcontainer Σ ind with
    | Some (c, b) =>
      let n := c.(ind_npars) in
      let nr := c.(ind_npars_rec) in
      let ps := firstn n args in
      if forallb (fun a => negb (mvp_bix_mvb target d a)) ps && (nr =? n) then
        mvp_bix_key Σ target d cty t
      else
      if mvp_icontainer_nu c && (#|args| =? n + #|b.(ind_indices)|) &&
         existsb (fun a => negb (no_ind_occ target a)) ps &&
         forallb (no_ind_occ target) (skipn n args)
      then
        let kept := mvp_bixn_kept nr d 0 ps in
        let cs := mvp_bix_order d kept (mvp_occ_captures Σ d (tInd ind u (kept ++ skipn n args))) in
        let mvs := mvp_bixn_mvs nr d 0 ps in
        match mvp_born_binders cty 0 (List.rev cs),
              mvp_bixn_binders nr d u cs 0 0 [] ps (List.rev c.(ind_params)) with
        | Some bs, Some ms =>
          if forallb (fun nb => no_ind_occ target nb.(nb_type)) ms then
            Some (ind, (ind.(inductive_mind), u, mvp_bixn_args nr d #|mvs| cs 0 0 ps), cs, bs ++ ms, mvs)
          else None
        | _, _ => None
        end
      else None
    | None => None
    end
  | _ => None
  end.

(** ** Run 120 (D118-1, option B): type-valued arguments are not moved

    With the mode flag [mvp_ftk] on, an argument at a parameter whose
    declared type is a sort is not moved by the run 84 rule when its local
    variables can be captured: it stays in the key and its local variables
    are ordinary captures, so that no capture binder lives one universe
    above the container and the copy keeps the container's sort.  Nonuniform parameters still move (the
    recursion of the container changes them).  With the flag off the key is
    the run 107 one ([mvp_bixn_key0]). *)
Definition mvp_bixn_tyv (pars : context) (j : nat) : bool :=
  match nth_error pars j with
  | Some dc => match dc.(decl_type) with tSort _ => true | _ => false end
  | None => false
  end.

Section KeyB.
Context (cty : nat -> option nested_binder).

(** Every copy-local variable of [a] has a representable capture type
    ([cty], i.e. [mvp_born_capty]: closed up to the parameters and
    target-free). *)
Definition mvp_bixn_capb (d : nat) (a : term) : bool :=
  forallb (fun i => if noccur_between i 1 a then true else
                    match cty i with Some _ => true | None => false end) (seq 0 d).

(** A varying argument at a sort-typed parameter is kept when its local
    variables can be captured; otherwise it moves as before (keeping it
    would refuse the occurrence: [mvp_born_binders] fails). *)
Definition mvp_bixn_mvb_b (pars : context) (nr d j : nat) (a : term) : bool :=
  (if mvp_bixn_tyv pars j then
     (if mvp_bix_mvb target d a then negb (mvp_bixn_capb d a) else false)
   else mvp_bix_mvb target d a) || ((nr <=? j) && no_ind_occ target a).

(** Option B moves no more than the run 107 rule. *)
Lemma mvp_bixn_mvb_b_le pars nr d j a : mvp_bixn_mvb_b pars nr d j a -> mvp_bixn_mvb nr d j a.
Proof.
  rw /mvp_bixn_mvb_b /mvp_bixn_mvb. destruct mvp_bixn_tyv; [|done].
  by destruct (mvp_bix_mvb target d a).
Qed.

Fixpoint mvp_bixn_kept_b (pars : context) (nr d j : nat) (ps : list term) : list term :=
  match ps with
  | [] => []
  | a :: ps => (if mvp_bixn_mvb_b pars nr d j a then mvp_bix_hole else a) :: mvp_bixn_kept_b pars nr d (S j) ps
  end.

Fixpoint mvp_bixn_mvs_b (pars : context) (nr d j : nat) (ps : list term) : list term :=
  match ps with
  | [] => []
  | a :: ps => (if mvp_bixn_mvb_b pars nr d j a then [a] else []) ++ mvp_bixn_mvs_b pars nr d (S j) ps
  end.

Fixpoint mvp_bixn_args_b (pars : context) (nr d p : nat) (cs : list nat) (r j : nat) (ps : list term) : list term :=
  match ps with
  | [] => []
  | a :: ps =>
    if mvp_bixn_mvb_b pars nr d j a then tRel (p - 1 - r) :: mvp_bixn_args_b pars nr d p cs (S r) (S j) ps
    else lift0 p (mvp_abstract cs d a) :: mvp_bixn_args_b pars nr d p cs r (S j) ps
  end.

Fixpoint mvp_bixn_binders_b (pars0 : context) (nr d : nat) (u : Instance.t) (cs : list nat) (r j : nat)
  (prev : list term) (ps : list term) (pars : context) : option (list nested_binder) :=
  match ps, pars with
  | [], _ => Some []
  | a :: ps, dc :: pars =>
    if mvp_bixn_mvb_b pars0 nr d j a then
      match mvp_bixn_binders_b pars0 nr d u cs (S r) (S j) (map (lift0 1) prev ++ [tRel 0]) ps pars with
      | Some bs => Some ({| nb_name := dc.(decl_name); nb_sort := subst_instance u dc.(decl_sort);
                            nb_type := subst (List.rev prev) 0 (subst_instance u dc.(decl_type)) |} :: bs)
      | None => None
      end
    else mvp_bixn_binders_b pars0 nr d u cs r (S j) (prev ++ [lift0 r (mvp_abstract cs d a)]) ps pars
  | _ :: _, [] => None
  end.

End KeyB.

(** Three cases: nothing varies (the run 84 key); every varying argument is
    type-valued and kept (the run 57 capture key, captures in the run 84
    canonical order); otherwise the run 107 key over the option B test. *)
Definition mvp_bixn_key_b (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (inductive * mvp_key * list nat * list nested_binder * list term) :=
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    match mvp_bcontainer Σ ind with
    | Some (c, b) =>
      let n := c.(ind_npars) in
      let nr := c.(ind_npars_rec) in
      let ps := firstn n args in
      let pars := List.rev c.(ind_params) in
      if forallb (fun a => negb (mvp_bix_mvb target d a)) ps && (nr =? n) then
        mvp_bix_key Σ target d cty t
      else if forallb (fun ja : nat * term => negb (mvp_bixn_mvb_b cty pars nr d ja.1 ja.2))
                (combine (seq 0 #|ps|) ps) && (nr =? n) then
        match mvp_born_key Σ target d cty t with
        | Some (ind', k', cs0, bs0) =>
          if #|cs0| <=? 1 then Some (ind', k', cs0, bs0, []) else
          let cs := mvp_bix_order d ps cs0 in
          match mvp_born_binders cty 0 (List.rev cs) with
          | Some bs => Some (ind', (ind.(inductive_mind), u, map (mvp_abstract cs d) ps), cs, bs, [])
          | None => None
          end
        | None => None
        end
      else
      if mvp_icontainer_nu c && (#|args| =? n + #|b.(ind_indices)|) &&
         existsb (fun a => negb (no_ind_occ target a)) ps &&
         forallb (no_ind_occ target) (skipn n args)
      then
        let kept := mvp_bixn_kept_b cty pars nr d 0 ps in
        let cs := mvp_bix_order d kept (mvp_occ_captures Σ d (tInd ind u (kept ++ skipn n args))) in
        let mvs := mvp_bixn_mvs_b cty pars nr d 0 ps in
        match mvp_born_binders cty 0 (List.rev cs),
              mvp_bixn_binders_b cty pars nr d u cs 0 0 [] ps pars with
        | Some bs, Some ms =>
          if forallb (fun nb => no_ind_occ target nb.(nb_type)) ms then
            Some (ind, (ind.(inductive_mind), u, mvp_bixn_args_b cty pars nr d #|mvs| cs 0 0 ps), cs, bs ++ ms, mvs)
          else None
        | _, _ => None
        end
      else None
    | None => None
    end
  | _ => None
  end.

(** The key of the table: the mode flag of the second field table selects
    the rule (off: the run 107 computation, unchanged). *)
Definition mvp_bixn_key (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (inductive * mvp_key * list nat * list nested_binder * list term) :=
  if mvp_ftk then mvp_bixn_key_b d cty t else mvp_bixn_key0 d cty t.

Lemma mvp_bixn_key_off d cty t : mvp_ftk = false -> mvp_bixn_key d cty t = mvp_bixn_key0 d cty t.
Proof. rw /mvp_bixn_key. by move=> ->. Qed.

Fixpoint mvp_bixn_norm (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term) {struct t}
  : mvp_btab * term :=
  match t with
  | tInd ind u args =>
    let fix go (T : mvp_btab) (l : list term) : mvp_btab * list term :=
      match l with
      | [] => (T, [])
      | a :: l => let r := mvp_bixn_norm T d cty a in let r' := go r.1 l in (r'.1, r.2 :: r'.2)
      end in
    let r := go T args in
    match mvp_bixn_key d cty (tInd ind u r.2) with
    | Some (ind', k', cs, bs, mvs) =>
      let T' := mvp_badd_key k' bs r.1 in
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => (T', mvp_born_ref Σ target md T' d ind' k' (mvp_bix_idx cs mvs c r.2))
      | None => (T, t)
      end
    | None => (r.1, tInd ind u r.2)
    end
  | _ => (T, t)
  end.

Fixpoint mvp_bixn_norms (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (l : list term)
  : mvp_btab * list term :=
  match l with
  | [] => (T, [])
  | a :: l => let r := mvp_bixn_norm T d cty a in let r' := mvp_bixn_norms r.1 d cty l in (r'.1, r.2 :: r'.2)
  end.

Definition mvp_bixn_field (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  if no_ind_occ target t then None else
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    let r := mvp_bixn_norms T d cty args in
    match mvp_bixn_key d cty (tInd ind u r.2) with
    | Some (ind', k', cs, bs, mvs) =>
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => Some (mvp_badd_key k' bs r.1, ind', k', mvp_bix_idx cs mvs c r.2)
      | None => None
      end
    | None => None
    end
  | _ => None
  end.

End BornNu.

(** ** The run 92 walk, compile and iteration over the new key *)
Section BornIxB2n.
Context {hxf : mvp_hxf}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.

Definition mvp_bixk_at_n2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_fixed => mvp_bixn_field Σ target md T (#|kc| + q) (mvp_born_capty Σ target k kc C cmd Tc q)
                  (mvp_born_red_b2 Σ target sb k q tc)
  | _ => None
  end.

Fixpoint mvp_bixk_fields_n2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (F : context) : mvp_btab :=
  match F with
  | [] => T
  | d :: F =>
    let T' := match mvp_bixk_at_n2 T C cmd k kc Tc q d.(decl_type) with Some r => r.1.1.1 | None => T end in
    mvp_bixk_fields_n2 T' C cmd k kc Tc (S q) F
  end.

Definition mvp_bixk_step_n2 (T : mvp_btab) (k : mvp_key) : mvp_btab :=
  match mvp_container Σ k with
  | Some cmd =>
    let kc := mvp_bcaps T k in
    fold_left (fun T b => fold_left (fun T c =>
      let Tc := List.rev c.(cstr_args) in mvp_bixk_fields_n2 T k.1.1 cmd k kc Tc 0 Tc)
      b.(ind_ctors) T) cmd.(ind_bodies) T
  | None => T
  end.

Fixpoint mvp_bixk_pass_n2 (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab :=
  match Σr with
  | [] => T
  | (c, _) :: Σr' =>
    let T' := fold_left mvp_bixk_step_n2 (filter (fun k => k.1.1 == c) todo) T in
    mvp_bixk_pass_n2 Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.

Definition mvp_btab_bixk_n2 : mvp_btab :=
  let T0 := mvp_btab_init Σ kn target md in mvp_bixk_pass_n2 Σ T0 (mvp_bkeys T0).

Definition mvp_bixk_closedb_n2 (T : mvp_btab) : bool :=
  (#|mvp_dedup (mvp_bkeys T)| =? #|T|) && forallb (fun k => #|mvp_bixk_step_n2 T k| =? #|T|) (mvp_bkeys T).
End BornIxB2n.
Section BixCompileB2n.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key).

(** The old-key field ([mvp_copy_field_m_sh]) with the switched reduct. *)
Definition mvp_copy_field_m_sh_n2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (m q : nat) (tc : term) : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx) (mvp_base_in Σ keys k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_cap_sort kc k.1.2 cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed =>
    mvp_view_c_sh Σ md ik keys (mvp_view_of_term target (mvp_instance md)
      (mvp_red_sw_b2 Σ target sb (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

(** The new-key field ([mvp_copy_field_K]) with the switched reduct. *)
Definition mvp_copy_field_K_n2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (m q : nat) (tc : term) : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d idx := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (m + d))
    (mvp_cap_args m d ++ map (fun t => subst (List.rev k.2) d (subst_instance k.1.2 t)) idx)
    (mvp_base_in Σ (mvp_bkeys T) k + b) in
  match mvp_classify C uv n (mvp_icounts cmd) q tc with
  | mk_rec b idx => ref b q idx
  | mk_pi na s1 s2 X b idx =>
    nfv_product na (subst_instance k.1.2 s1) (mvp_cap_sort kc k.1.2 cmd (subst_instance k.1.2 s2))
      (subst (List.rev k.2) q (subst_instance k.1.2 X)) (ref b (S q) idx)
  | mk_fixed => mvp_view_ccK Σ md (mvp_bkeys T) (mvp_view_of_term target (mvp_instance md)
      (mvp_red_sw_b2 Σ target sb (subst (List.rev k.2) q (subst_instance k.1.2 tc))))
  end.

Definition mvp_copy_field_bixk_n2 (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term) : nested_field_view :=
  match mvp_bixk_at_n2 sb Σ target md T C cmd k kc Tc q tc with
  | Some (_, ind', k', idx) =>
    nfv_container ind' k'.1.2 k'.2 (mvp_params_at (mvp_npars md) (#|kc| + q)) idx
      (mvp_base_in Σ (mvp_bkeys T) k' + ind'.(inductive_ind))
  | None =>
    if existsb (fun k0 => k == k0) keys then mvp_copy_field_m_sh_n2 C cmd k kc #|kc| q tc
    else mvp_copy_field_K_n2 T C cmd k kc #|kc| q tc
  end.

Definition mvp_copy_sort_sh_n2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (d : context_decl) : sort :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => mvp_cap_sort_u kc k.1.2 cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if mvp_cap_sorts_okb_u kc k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (mvp_cap_sort_u kc k.1.2 cmd (subst_instance k.1.2 s2))
  | mk_fixed => mvp_src_sw_b2 Σ target sb (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)
  end.

Fixpoint mvp_copy_sorts_sh_n2 (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder)
  (q : nat) (T : context) : context :=
  match T with
  | [] => []
  | d :: T => mvp_set_sort (mvp_copy_sort_sh_n2 C cmd k kc q d) d :: mvp_copy_sorts_sh_n2 C cmd k kc (S q) T
  end.

Definition mvp_copy_constructor_bixk_n2 (T : mvp_btab) C cmd k (kc : list nested_binder) (c : constructor_body)
  : ident * nested_constructor_view :=
  let m := #|kc| in
  (c.(cstr_name), nested_parameters_prepend kc
     (mvp_fields (mvp_copy_field_bixk_n2 T C cmd k kc (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_n2 C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q))).

Definition mvp_copy_body_bixk_n2 (T : mvp_btab) C cmd k (kc : list nested_binder) (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := kc; nbv_indices := mvp_copy_indices k b;
     nbv_sort := mvp_cap_sort_u kc k.1.2 cmd (subst_instance k.1.2 b.(ind_sort));
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor_bixk_n2 T C cmd k kc) b.(ind_ctors) |}.

Definition mvp_copies_of_bixk_n2 (T : mvp_btab) (k : mvp_key) : list nested_body_view :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in map (mvp_copy_body_bixk_n2 T k.1.1 cmd k kc) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_copies_T_bixk_n2 (T : mvp_btab) : list nested_body_view :=
  concat (map (mvp_copies_of_bixk_n2 T) (mvp_bkeys T)).

End BixCompileB2n.
Definition mvp_bshare_bixk_n2 {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} (sb : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let sh := mvp_share Σ kn target md in
  let T := mvp_btab_bixk_n2 sb Σ kn target md in
  let cps := mvp_copies_T_bixk_n2 sb Σ target md sh.(msh_ik) sh.(msh_keys) T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.

Section BornFixB2n.
Context {hxf : mvp_hxf}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.

Fixpoint mvp_bixk_pass_n3 (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key)
  : mvp_btab * list mvp_key :=
  match Σr with
  | [] => (T, todo)
  | (c, _) :: Σr' =>
    let T' := fold_left (mvp_bixk_step_n2 sb Σ target md) (filter (fun k => k.1.1 == c) todo) T in
    mvp_bixk_pass_n3 Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.

Lemma mvp_bixk_pass_n3_fst Σr T todo :
  (mvp_bixk_pass_n3 Σr T todo).1 = mvp_bixk_pass_n2 sb Σ target md Σr T todo.
Proof. induction Σr as [|[c ?] Σr IH] in T, todo |- *; [reflexivity|]. cbn. apply IH. Qed.

(** One more pass on the leftover keys, while there are some and the
    table grows; the copy [Σc] of the environment is the measure. *)
Fixpoint mvp_bixk_iter_n3 (Σc : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab :=
  match Σc, todo with
  | [], _ => T
  | _, [] => T
  | _ :: Σc', _ =>
    let r := mvp_bixk_pass_n3 Σ T todo in
    if #|r.1| =? #|T| then r.1 else mvp_bixk_iter_n3 Σc' r.1 r.2
  end.

Definition mvp_bixk_left_n3 : list mvp_key :=
  let T0 := mvp_btab_init Σ kn target md in (mvp_bixk_pass_n3 Σ T0 (mvp_bkeys T0)).2.

Definition mvp_btab_bixk_n3 : mvp_btab :=
  let T0 := mvp_btab_init Σ kn target md in
  let r := mvp_bixk_pass_n3 Σ T0 (mvp_bkeys T0) in
  mvp_bixk_iter_n3 Σ r.1 r.2.
End BornFixB2n.

(** ** The compile over the iterated table *)
Definition mvp_bshare_bixk_n3 {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} (sb : bool) (Σ : global_declarations)
  (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let sh := mvp_share Σ kn target md in
  let T := mvp_btab_bixk_n3 sb Σ kn target md in
  let cps := mvp_copies_T_bixk_n2 sb Σ target md sh.(msh_ik) sh.(msh_keys) T in
  {| bsh_sh := sh ; bsh_T := T ; bsh_cps := cps ;
     bsh_mt := nested_declaration_block target md.(ind_universes) (mvp_params md) sh.(msh_origs) cps |}.

(** ** Untrusted generator over the new table (run 90/92 generators fed
    with the [_n3] tables; no soundness role: certificates are replayed). *)
Definition mvp_ngen_copy_ft_wln_ks {hxf : mvp_hxf} (sb : bool) (wl : list ident) (ks : list kername)
  (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab :=
  let T0 := mvp_btab_bixk_n3 (ft := mvp_ft_nil) (ft2 := mvp_ft2_nil) (orc := mvp_orc_none) sb Σ kn target md in
  let e1 := mvp_ngen_copy_ents_wl wl Σ target ks [] T0 in
  let T1 := mvp_btab_bixk_n3 (ft := mvp_ft_of_list e1) (ft2 := mvp_ft2_nil) (orc := mvp_orc_none) sb Σ kn target md in
  let e2 := List.app (mvp_ngen_copy_ents_wl wl Σ target ks (mvp_bkeys T0) T1) e1 in
  let T2 := mvp_btab_bixk_n3 (ft := mvp_ft_of_list e2) (ft2 := mvp_ft2_nil) (orc := mvp_orc_none) sb Σ kn target md in
  mvp_ft_of_list (List.app (mvp_ngen_copy_ents_wl wl Σ target ks (mvp_bkeys T0 ++ mvp_bkeys T1) T2) e2).

Definition mvp_ngen_copy_ft2n_ks {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (sb : bool) (wl : list ident)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab2 :=
  let T0 := mvp_btab_bixk_n3 (ft2 := mvp_ft2_nil) sb Σ kn target md in
  let e1 := mvp_ngen2_ents wl Σ target ks T0 in
  let T1 := mvp_btab_bixk_n3 (ft2 := mvp_ft2_of_list e1) sb Σ kn target md in
  mvp_ft2_of_list (List.app (mvp_ngen2_ents wl Σ target ks T1) e1).

Definition mvp_bshare_bixk_wln_ks {orc : mvp_orc} {hxf : mvp_hxf} (sb : bool) (wl : list ident)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let ft := mvp_ngen_copy_ft_wln_ks sb wl ks Σ kn target md in
  mvp_bshare_bixk_n3 (ft := ft) (ft2 := mvp_ngen_copy_ft2n_ks (ft := ft) sb wl ks Σ kn target md) sb Σ kn target md.

(** ** Untrusted zeta fix-up (run 92, Q3): a reduct [tUp _ _ (tLetIn ..)]
    or [tLetIn ..] gets its let unfolded ([nc_zeta], possibly under
    [nc2_up]) after its current certificate, then the run 92 rounds. *)
Definition mvp_n2zeta (r : term) : option mvp_nc2 :=
  match r with
  | tLetIn _ _ _ _ _ _ => Some (nc2_old nc_zeta)
  | tUp _ _ (tLetIn _ _ _ _ _ _) => Some (nc2_up (nc2_old nc_zeta))
  | _ => None
  end.

Definition mvp_ngen2z_ents {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}
  (Σ : global_declarations) (target : kername) (ks : list kername) (T : mvp_btab) : list (term × mvp_nc2) :=
  let lk := lookup_global Σ in
  flat_map (fun k =>
   match mvp_container Σ k with
   | Some cmd => flat_map (fun b => flat_map (fun c =>
        let Tc := List.rev c.(cstr_args) in
        flat_map (fun p => let '(q, d) := p in
           let t := subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)) in
           if (match mvp_beta target t with Some _ => true | None => false end) then [] else
           let cb := match mvp_ft2cert t with Some c => c | None =>
                       nc2_old (match mvp_ftcert t with Some c => c | None => nc_id end) end in
           match mvp_nred2 lk (nfl := mvp_ft_nfl) cb t with
           | Some r =>
             match mvp_n2zeta r with
             | Some z =>
               let c1 := nc2_seq cb z in
               let c2 := mvp_n2round lk (nfl := mvp_ft_nfl) target ks
                           (mvp_n2round lk (nfl := mvp_ft_nfl) target ks c1 t) t in
               match mvp_nred2 lk (nfl := mvp_ft_nfl) c2 t with Some _ => [(t, c2)] | None => [] end
             | None => []
             end
           | None => []
           end)
        (combine (seq 0 #|Tc|) Tc)) b.(ind_ctors)) cmd.(ind_bodies)
   | None => [] end) (mvp_bkeys T).

Definition mvp_ngen_copy_ft2nz_ks {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (sb : bool) (wl : list ident)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab2 :=
  let f2 := mvp_ngen_copy_ft2n_ks sb wl ks Σ kn target md in
  let T := mvp_btab_bixk_n3 (ft2 := f2) sb Σ kn target md in
  let z := mvp_ngen2z_ents (ft2 := f2) Σ target ks T in
  let f3 := mvp_ft2_of_list (List.app z (@mvp_ftl2 f2)) in
  let T' := mvp_btab_bixk_n3 (ft2 := f3) sb Σ kn target md in
  mvp_ft2_of_list (List.app (mvp_ngen2z_ents (ft2 := f3) Σ target ks T') (@mvp_ftl2 f3)).

Definition mvp_bshare_bixk_wlnz_ks {orc : mvp_orc} {hxf : mvp_hxf} (sb : bool) (wl : list ident)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_bshared :=
  let ft := mvp_ngen_copy_ft_wln_ks sb wl ks Σ kn target md in
  mvp_bshare_bixk_n3 (ft := ft) (ft2 := mvp_ngen_copy_ft2nz_ks (ft := ft) sb wl ks Σ kn target md) sb Σ kn target md.

(** Iterated zeta fix-up rounds ([nr] rounds, untrusted). *)
Fixpoint mvp_ft2z_rounds {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (nr : nat) (sb : bool)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  (f : mvp_ftab2) : mvp_ftab2 :=
  match nr with
  | 0 => f
  | S nr =>
    let T := mvp_btab_bixk_n3 (ft2 := f) sb Σ kn target md in
    match mvp_ngen2z_ents (ft2 := f) Σ target ks T with
    | [] => f
    | z => mvp_ft2z_rounds nr sb ks Σ kn target md (mvp_ft2_of_list (List.app z (@mvp_ftl2 f)))
    end
  end.

Definition mvp_ngen_copy_ft2nzr_ks {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} (nr : nat) (sb : bool) (wl : list ident)
  (ks : list kername) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab2 :=
  mvp_ft2z_rounds nr sb ks Σ kn target md (mvp_ngen_copy_ft2n_ks sb wl ks Σ kn target md).
