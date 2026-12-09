(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.SetModel.SetTheory MetaRocq.SetModel.SupportedSpec.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.ModelNestedGenv.
Require MetaRocq.SetModel.Nested.ModelNestedEnv MetaRocq.SetModel.Nested.NestedMvpMutualize.
Require MetaRocq.SafeChecker.PCUICNativeTypingData.
(** * Run 76 (V2, design K): the translated environment Σ′ with constants kept

    Design K (user decision, run 76): a nested block is replaced by its
    mutual encoding in Σ′ only when some nested block uses it as a
    container; otherwise it stays a source block (modelled by the existing
    τ step).  Constants are kept verbatim.

    - [mvp_k_nest self t]: the heads of the [tInd] occurrences of [t] whose
      arguments mention [self] (the containers of [self] in [t]);
      [mvp_k_conts decls]: all containers of all blocks of [decls], one
      linear scan.
    - [mvp_k_replb cs kn md]: [kn] is a container ([kn ∈ cs]) and [md] is
      not plain.  It is decided on the source block, so the set of replaced
      names [mvp_k_repl cs decls] is a plain filter, independent of Σ′.
    - [mvp_mutualize_k cs decls]: the structural fold (no fuel).  A replaced
      block is renamed by ρ and compiled under a fresh target name, as in
      run 74; a kept block (plain or source nested) is renamed by ρ and kept
      under its own name; a constant is kept verbatim.
    - [mvp_k_condb cs decls]: the decidable condition R_K of run 75: no
      constant mentions a replaced name, and every block mentions a replaced
      name other than itself only as a type former ([tInd]; no
      [tConstruct]/[tCase]/[tProj]).  Under it the renaming is the identity
      on every constant ([mvp_k_const_fixed]).

    Nothing here is read by a gate. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInductiveRenaming PCUICInduction.
From MetaRocq.SetModel Require Import SupportedSpec SupportedDec NestedMvpIContainer NestedMvpCompile ModelNestedGenv
  NestedMvpMutualize.
Set Default Goal Selector "!".

(** ** Occurrences of inductive names, in every position renamed by [nested_map_names] *)

(** [mvp_k_names pi pe t]: every [tInd] head of [t] satisfies [pi], every
    [tConstruct]/[tCase]/[tProj]/[tNat] head satisfies [pe].  Unlike [no_ind_occ]
    it also inspects annotations, as [nested_map_names] renames them. *)
Fixpoint mvp_k_names (pi pe : kername -> bool) (t : term) : bool :=
 match t with
 | tRel _ | tVar _ | tSort _ | tConst _ _ => true
 | tEvar _ args => forallb (mvp_k_names pi pe) args
 | tProd _ _ _ A B => mvp_k_names pi pe A && mvp_k_names pi pe B
 | tLambda _ _ _ A B u => mvp_k_names pi pe A && mvp_k_names pi pe B && mvp_k_names pi pe u
 | tLetIn _ _ v A u B => mvp_k_names pi pe v && mvp_k_names pi pe A && mvp_k_names pi pe u && mvp_k_names pi pe B
 | tApp _ _ _ A B u a => mvp_k_names pi pe A && mvp_k_names pi pe B && mvp_k_names pi pe u && mvp_k_names pi pe a
 | tInd ind _ args => pi ind.(inductive_mind) && forallb (mvp_k_names pi pe) args
 | tConstruct ind _ _ args => pe ind.(inductive_mind) && forallb (mvp_k_names pi pe) args
 | tNat ind _ => pe ind.(inductive_mind)
 | tStr n _ e => forallb (fun k => pi k && pe k) (string_names_blocks n) && mvp_k_names pi pe e
 | tCase ci p c brs => pe ci.(ci_ind).(inductive_mind)
     && forallb (mvp_k_names pi pe) p.(pparams) && forallb (mvp_k_names pi pe) p.(pindices)
     && forallb (test_decl (mvp_k_names pi pe)) p.(pcontext) && mvp_k_names pi pe p.(preturn)
     && mvp_k_names pi pe c
     && forallb (fun b => forallb (test_decl (mvp_k_names pi pe)) b.(bcontext) && mvp_k_names pi pe b.(bbody)) brs
 | tProj p _ args _ c => pe p.(proj_ind).(inductive_mind) && forallb (mvp_k_names pi pe) args && mvp_k_names pi pe c
 | tFix ds _ | tCoFix ds _ => forallb (test_def (mvp_k_names pi pe) (mvp_k_names pi pe)) ds
 | tPrim p => test_prim (mvp_k_names pi pe) p
 | tUp _ _ A => mvp_k_names pi pe A
 | tUpA T _ g => mvp_k_names pi pe T && mvp_k_names pi pe g
 end.

Lemma mvp_k_ctx_fix (g : term -> term) (q : term -> bool) (ctx : context) :
  onctx (fun t => q t -> g t = t) ctx -> forallb (test_decl q) ctx ->
  map (map_decl g) ctx = ctx.
Proof.
  induction 1 as [|d ctx [hb ht] _ ih]; cbn; [reflexivity|].
  move/andP=> [hd hc]; rw (ih hc).
  unfold test_decl, option_default in hd; move/andP: hd => [hdb hdt].
  destruct d as [na [b|] ty s]; cbn in *; unfold map_decl; cbn;
    rw (ht hdt); [rw (hb hdb)|]; reflexivity.
Qed.

Lemma mvp_k_ctx_fix' (g : term -> term) (q : term -> bool) (ctx : context) :
  All (fun x => test_decl q x * ondecl (fun t => q t -> g t = t) x) ctx ->
  map (map_decl g) ctx = ctx.
Proof.
  intros h; apply (mvp_k_ctx_fix g q).
  - eapply All_impl; [exact h|]; cbn; intros x [_ hx]; exact hx.
  - eapply All_forallb; eapply All_impl; [exact h|]; cbn; intros x [hx _]; exact hx.
Qed.

Lemma mvp_k_names_fix f (pi pe : kername -> bool) t :
  (forall k, pi k -> f k = k) -> (forall k, pe k -> f k = k) ->
  mvp_k_names pi pe t -> nested_map_names f t = t.
Proof.
  intros hi he.
  induction t using term_forall_list_ind; cbn; intros h; rtoProp; f_equal;
    unfold nested_map_inductive in *; try solve [solve_all].
  all: try (match goal with |- {| inductive_mind := _ |} = ?i => destruct i; cbn in *; f_equal; auto end).
  all: try (match goal with |- {| ci_ind := _ |} = ?ci => destruct ci as [[m j] n r]; cbn in *; f_equal; f_equal; auto end).
  all: try (match goal with |- {| proj_ind := _ |} = ?s => destruct s as [[m j] n a]; cbn in *; f_equal; f_equal; auto end).
  all: try (match goal with |- {| pparams := _ |} = ?p => destruct p; cbn in *; f_equal; try solve [solve_all];
             eapply mvp_k_ctx_fix; [destruct X as (?&?&?&?); eassumption|eassumption] end).
  all: try (match goal with |- map (map_def _ _) _ = _ =>
             unfold map_def, test_def in *; solve_all; destruct x; cbn in *; f_equal; auto end).
  all: try (match goal with |- map _ ?l = ?l => solve_all; destruct x; cbn in *; f_equal; [|solve_all];
             eapply mvp_k_ctx_fix'; eassumption end).
  all: try solve [match goal with |- nested_map_string_names _ ?n = ?n =>
    destruct n as [[sS iS] [sC iC] [sL iL] sU sN sO sF];
    cbn [string_names_blocks forallb nested_map_string_names nested_map_inductive inductive_mind] in *;
    rtoProp; repeat f_equal; auto end].
all: destruct n as [[sS iS] [sC iC] [sL iL] sU sN sO sF];
    unfold nested_map_string_names, nested_map_inductive; cbn in *; f_equal; try f_equal; auto.
Qed.

Lemma mvp_k_context_fix f (pi pe : kername -> bool) (Γ : context) :
  (forall k, pi k -> f k = k) -> (forall k, pe k -> f k = k) ->
  forallb (test_decl (mvp_k_names pi pe)) Γ -> nested_map_context f Γ = Γ.
Proof.
  intros hi he h. unfold nested_map_context, map_context.
  induction Γ as [|d Γ IH]; cbn in *; [reflexivity|]. move/andP: h => [hd hΓ]. rw (IH hΓ).
  unfold test_decl, option_default in hd; move/andP: hd => [hdb hdt].
  destruct d as [na [b|] ty s]; cbn in *; unfold map_decl; cbn;
    rw (mvp_k_names_fix f pi pe ty hi he hdt); [rw (mvp_k_names_fix f pi pe b hi he hdb)|]; reflexivity.
Qed.

(** The names of a constant, and of a block, in the positions renamed by
    [rename_cst] and [mvp_rename_mib]. *)
Definition mvp_k_cst_names (pi pe : kername -> bool) (cb : constant_body) : bool :=
  mvp_k_names pi pe cb.(cst_type) && option_default (mvp_k_names pi pe) cb.(cst_body) true.

Definition mvp_k_mib_names (pi pe : kername -> bool) (m : mutual_inductive_body) : bool :=
  forallb (test_decl (mvp_k_names pi pe)) m.(ind_params) &&
  forallb (fun b =>
    forallb (test_decl (mvp_k_names pi pe)) b.(ind_indices) && mvp_k_names pi pe b.(ind_type) &&
    forallb (fun c => forallb (test_decl (mvp_k_names pi pe)) c.(cstr_args) &&
                      forallb (mvp_k_names pi pe) c.(cstr_indices) && mvp_k_names pi pe c.(cstr_type)) b.(ind_ctors) &&
    forallb (fun p => mvp_k_names pi pe p.(proj_type)) b.(ind_projs)) m.(ind_bodies).

Lemma mvp_k_cst_fix f (pi pe : kername -> bool) cb :
  (forall k, pi k -> f k = k) -> (forall k, pe k -> f k = k) ->
  mvp_k_cst_names pi pe cb -> rename_cst f cb = cb.
Proof.
  intros hi he. move/andP=> [ht hb]. destruct cb as [ty [b|] u r q hgt]; cbn in *;
    unfold rename_cst, map_constant_body; cbn; rw (mvp_k_names_fix f pi pe ty hi he ht);
    [rw (mvp_k_names_fix f pi pe b hi he hb)|]; reflexivity.
Qed.

Lemma mvp_k_mib_fix f (pi pe : kername -> bool) m :
  (forall k, pi k -> f k = k) -> (forall k, pe k -> f k = k) ->
  mvp_k_mib_names pi pe m -> mvp_rename_mib f m = m.
Proof.
  intros hi he. move/andP=> [hp hb]. destruct m as [fin np npr par bod uv var].
  unfold mvp_rename_mib. cbn [ind_params ind_bodies ind_finite ind_npars ind_npars_rec ind_universes ind_variance] in *.
  rw (mvp_k_context_fix f pi pe par hi he hp). f_equal.
  induction bod as [|b bod IH]; cbn in *; [reflexivity|]. move/andP: hb => [hb hbod]. rw (IH hbod).
  move/andP: hb => [/andP [/andP [hix hty] hc] hpj]. f_equal.
  destruct b; unfold rename_oib; cbn [ind_name ind_indices ind_sort ind_type ind_type_sort ind_kelim ind_ctors ind_projs ind_relevance] in *.
  rw (mvp_k_context_fix f pi pe _ hi he hix).
  rw (mvp_k_names_fix f pi pe _ hi he hty). f_equal.
  - clear -hi he hc. match goal with |- map _ ?l = ?l => induction l as [|c cs IH] end; cbn in *; [reflexivity|].
    move/andP: hc => [/andP [/andP [ha hi'] ht] hcs]. rw (IH hcs). f_equal.
    destruct c; unfold rename_cstr; cbn [cstr_name cstr_args cstr_indices cstr_type cstr_arity] in *. rw (mvp_k_context_fix f pi pe _ hi he ha).
    rw (mvp_k_names_fix f pi pe _ hi he ht). f_equal.
    clear -hi he hi'. match goal with |- map _ ?l = ?l => induction l as [|a l IHl] end; cbn in *; [reflexivity|].
    move/andP: hi' => [h1 h2]. rw (mvp_k_names_fix f pi pe _ hi he h1) (IHl h2). reflexivity.
  - clear -hi he hpj. match goal with |- map _ ?l = ?l => induction l as [|p ps IH] end; cbn in *; [reflexivity|].
    move/andP: hpj => [hp hps]. rw (IH hps). destruct p; unfold rename_proj; cbn [proj_type proj_name proj_relevance proj_sort] in *.
    rw (mvp_k_names_fix f pi pe _ hi he hp). reflexivity.
Qed.

(** With trivially true predicates, every term passes (so the empty alias
    list renames nothing). *)
Lemma mvp_k_names_all (pi pe : kername -> bool) t :
  (forall k, pi k) -> (forall k, pe k) -> mvp_k_names pi pe t.
Proof.
  intros hi he.
  have hctx : forall ctx : context, onctx (fun t => mvp_k_names pi pe t) ctx -> forallb (test_decl (mvp_k_names pi pe)) ctx.
  { induction 1 as [|d ctx [hb ht] _ ih]; cbn; [reflexivity|]. rw ih andb_true_r.
    unfold test_decl, option_default. destruct (decl_body d); cbn in *; rw ht ?hb; reflexivity. }
  induction t using term_forall_list_ind; cbn; rtoProp; repeat split; auto; try solve [solve_all].
  - apply hctx. destruct X as (?&?&?&?). assumption.
  - unfold tFixProp, test_def in *. solve_all.
  - unfold tFixProp, test_def in *. solve_all.
Qed.

Lemma mvp_k_mib_names_all md : mvp_k_mib_names xpredT xpredT md.
Proof.
  have ht : forall t, mvp_k_names xpredT xpredT t := fun t => mvp_k_names_all xpredT xpredT t (fun _ => eq_refl) (fun _ => eq_refl).
  have hc : forall Γ : context, forallb (test_decl (mvp_k_names xpredT xpredT)) Γ.
  { intros Γ; apply forallb_forall; intros [na [b|] ty s] _; unfold test_decl, option_default; cbn; rw !ht; reflexivity. }
  unfold mvp_k_mib_names. rw hc /=. apply forallb_forall => b _. rw hc ht /=. apply/andP; split.
  - apply forallb_forall => c _. rw hc ht andb_true_r /=. apply forallb_forall => ? _; apply ht.
  - apply forallb_forall => ? _; apply ht.
Qed.

(** The empty alias list renames nothing. *)
Lemma mvp_rename_mib_nil md : mvp_rename_mib (mvp_rho []) md = md.
Proof. apply (mvp_k_mib_fix _ xpredT xpredT); [reflexivity|reflexivity|apply mvp_k_mib_names_all]. Qed.

(** ** Containers *)

(** [mvp_k_nest self t]: the inductive heads [C ≠ self] of [t] applied to an
    argument mentioning [self] (same traversal as the run 75 scan). *)
Fixpoint mvp_k_nest (self : kername) (t : term) : list kername :=
 match t with
 | tInd ind _ args =>
   (if negb (ind.(inductive_mind) == self) && existsb (fun a => negb (no_ind_occ self a)) args
    then [ind.(inductive_mind)] else []) ++ flat_map (mvp_k_nest self) args
 | tProd _ _ _ A B => mvp_k_nest self A ++ mvp_k_nest self B
 | tLambda _ _ _ A B u => mvp_k_nest self A ++ mvp_k_nest self B ++ mvp_k_nest self u
 | tLetIn _ _ v A u B => mvp_k_nest self v ++ mvp_k_nest self A ++ mvp_k_nest self u ++ mvp_k_nest self B
 | tApp _ _ _ A B u a => mvp_k_nest self A ++ mvp_k_nest self B ++ mvp_k_nest self u ++ mvp_k_nest self a
 | tConstruct _ _ _ args => flat_map (mvp_k_nest self) args
 | tUp _ _ A => mvp_k_nest self A
 | tUpA T _ g => mvp_k_nest self T ++ mvp_k_nest self g
 | _ => []
 end.

Definition mvp_k_nest_mib (self : kername) (m : mutual_inductive_body) : list kername :=
  flat_map (fun b => flat_map (fun c => mvp_k_nest self c.(cstr_type)) b.(ind_ctors)) m.(ind_bodies).

(** All the containers used by the blocks of [decls] (one linear pass). *)
Definition mvp_k_conts (decls : global_declarations) : list kername :=
  flat_map (fun d => match d.2 with InductiveDecl md => mvp_k_nest_mib d.1 md | ConstantDecl _ => [] end) decls.

(** ** The replacement decision and the condition R_K *)

Definition mvp_k_replb (cs : list kername) (kn : kername) (md : mutual_inductive_body) : bool :=
  existsb (eqb kn) cs && negb (mvp_mu_plainb kn md).

Definition mvp_k_repl (cs : list kername) (decls : global_declarations) : list kername :=
  flat_map (fun d => match d.2 with InductiveDecl md => if mvp_k_replb cs d.1 md then [d.1] else []
                                 | ConstantDecl _ => [] end) decls.

Definition mvp_k_notin (R : list kername) (k : kername) : bool := negb (existsb (eqb k) R).

(** R_K, per declaration: a constant mentions no replaced name; a block
    mentions a replaced name other than itself only as a type former. *)
Definition mvp_k_decl_okb (R : list kername) (d : kername × global_decl) : bool :=
  match d.2 with
  | ConstantDecl cb => mvp_k_cst_names (mvp_k_notin R) (mvp_k_notin R) cb
  | InductiveDecl md => mvp_k_mib_names xpredT (fun k => mvp_k_notin R k || (k == d.1)) md
  end.

Definition mvp_k_condb (cs : list kername) (decls : global_declarations) : bool :=
  forallb (mvp_k_decl_okb (mvp_k_repl cs decls)) decls.

Lemma mvp_k_notin_spec R k : mvp_k_notin R k <-> ~ In k R.
Proof.
  rw /mvp_k_notin. split.
  - move=> /negP h i. apply h. apply existsb_exists. exists k. split; [exact i|apply eqb_refl].
  - move=> h. apply/negP => /existsb_exists [x [i e]]. apply h. by case: (eqb_spec k x) e => // ->.
Qed.

Lemma mvp_k_repl_cons_ind cs kn md rest :
  mvp_k_repl cs ((kn, InductiveDecl md) :: rest) =
  (if mvp_k_replb cs kn md then [kn] else []) ++ mvp_k_repl cs rest.
Proof. reflexivity. Qed.

Lemma mvp_k_repl_cons_const cs kn cb rest :
  mvp_k_repl cs ((kn, ConstantDecl cb) :: rest) = mvp_k_repl cs rest.
Proof. reflexivity. Qed.

(** ** The translation K *)

Section MutualizeK.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.

Definition mvp_k_step (d' : global_declarations) (ρ : list (kername × kername)) (cs : list kername)
  (kn : kername) (md : mutual_inductive_body) : (kername × mutual_inductive_body) × list (kername × kername) :=
  let md' := mvp_rename_mib (mvp_rho ρ) md in
  if mvp_k_replb cs kn md then let tg := mvp_target_name d' kn in (tg, mvp_compile d' kn tg md', (kn, tg) :: ρ)
  else (kn, md', ρ).

Fixpoint mvp_mutualize_k (cs : list kername) (decls : global_declarations)
  : global_declarations × list (kername × kername) :=
  match decls with
  | [] => ([], [])
  | (kn, ConstantDecl cb) :: rest =>
    let r := mvp_mutualize_k cs rest in ((kn, ConstantDecl cb) :: r.1, r.2)
  | (kn, InductiveDecl md) :: rest =>
    let r := mvp_mutualize_k cs rest in
    let s := mvp_k_step r.1 r.2 cs kn md in
    ((s.1.1, InductiveDecl s.1.2) :: r.1, s.2)
  end.

(** Σ′ (the containers [cs] are those of the whole source environment). *)
Definition mvp_env_k (decls : global_declarations) : global_declarations :=
  (mvp_mutualize_k (mvp_k_conts decls) decls).1.
Definition mvp_rho_k (decls : global_declarations) : kername -> kername :=
  mvp_rho (mvp_mutualize_k (mvp_k_conts decls) decls).2.

Section Fixed.
Context (cs : list kername).
Local Abbreviation mk := (mvp_mutualize_k cs).
Local Abbreviation env' d := (mk d).1.

Lemma mvp_k_step_repl d' ρ kn md :
  mvp_k_replb cs kn md ->
  mvp_k_step d' ρ cs kn md =
  (mvp_target_name d' kn, mvp_compile d' kn (mvp_target_name d' kn) (mvp_rename_mib (mvp_rho ρ) md),
   (kn, mvp_target_name d' kn) :: ρ).
Proof. intros h. by rw /mvp_k_step h. Qed.

(** A kept block (plain, or nested but used as a container by no block) is
    renamed by the aliases and keeps its own name. *)
Lemma mvp_k_step_kept d' ρ kn md :
  mvp_k_replb cs kn md = false -> mvp_k_step d' ρ cs kn md = (kn, mvp_rename_mib (mvp_rho ρ) md, ρ).
Proof. intros h. by rw /mvp_k_step h. Qed.

(** The alias domain is exactly the list of replaced names. *)
Lemma mvp_k_dom decls : map fst (mk decls).2 = mvp_k_repl cs decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  rw /mvp_k_step. case: mvp_k_replb => /=; by rw IH.
Qed.

Lemma mvp_k_cod decls k : In k (map snd (mk decls).2) -> exists d' kn, k = mvp_target_name d' kn.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [easy|exact IH|].
  rw /mvp_k_step. case: mvp_k_replb => /= h; [|exact (IH h)].
  destruct h as [<-|h]; [now do 2 eexists|exact (IH h)].
Qed.

Lemma mvp_k_names_env decls k : In k (map fst (env' decls)) ->
  In k (map fst decls) \/ In k (map snd (mk decls).2).
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [easy| |].
  - move=> [e|h]; [left; now left|destruct (IH h); [left; now right|now right]].
  - rw /mvp_k_step. case: mvp_k_replb => /= -[e|h].
    + right; now left.
    + destruct (IH h); [left; now right|right; now right].
    + left; now left.
    + destruct (IH h); [left; now right|now right].
Qed.

Lemma mvp_k_fresh decls kn :
  fresh_global kn decls -> ~ In kn (map snd (mk decls).2) -> fresh_global kn (env' decls).
Proof. rw !mvp_fresh_global_In. intros f nt i. destruct (mvp_k_names_env decls kn i); auto. Qed.

Lemma mvp_k_target_fresh d' kn : fresh_global (mvp_target_name d' kn) d'.
Proof. exact (mvp_target_name_fresh d' kn). Qed.

(** Constants are carried verbatim. *)
Lemma mvp_k_const_In decls kn cb : In (kn, ConstantDecl cb) decls -> In (kn, ConstantDecl cb) (env' decls).
Proof.
  induction decls as [|[k [c|md]] rest IH]; cbn; [easy| |].
  - move=> [e|h]; [left; exact e|right; exact (IH h)].
  - move=> [e|h]; [discriminate|right; exact (IH h)].
Qed.

Lemma mvp_k_const_lookup rest kn cb :
  lookup_global (env' ((kn, ConstantDecl cb) :: rest)) kn = Some (ConstantDecl cb).
Proof. by rw /= eqb_refl. Qed.

Definition mvp_k_block (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) :=
  (mvp_k_step (env' rest) (mk rest).2 cs kn md).1.2.

Lemma mvp_k_alias rest kn md :
  fresh_global kn rest ->
  mvp_rho (mk ((kn, InductiveDecl md) :: rest)).2 kn = (mvp_k_step (env' rest) (mk rest).2 cs kn md).1.1.
Proof.
  intros f. rw /= /mvp_k_step. case: mvp_k_replb => /=; [apply mvp_rho_hit|].
  apply mvp_rho_notin. rw mvp_k_dom. intros i.
  apply (proj1 (mvp_fresh_global_In _ _) f).
  clear -i. induction rest as [|[k [c|m]] rest IH]; cbn in *; [easy|right; exact (IH i)|].
  move: i; case: mvp_k_replb => /= -; [move=> [<-|i]; [now left|right; exact (IH i)]|move=> i; right; exact (IH i)].
Qed.

Lemma mvp_k_lookup rest kn md :
  fresh_global kn rest ->
  lookup_global (env' ((kn, InductiveDecl md) :: rest)) (mvp_rho (mk ((kn, InductiveDecl md) :: rest)).2 kn) =
  Some (InductiveDecl (mvp_k_block rest kn md)).
Proof. intros f. rw (mvp_k_alias rest kn md f) /= eqb_refl. reflexivity. Qed.

(** Σ′ only grows: a lookup of a name other than the one just declared is
    the lookup in the translated prefix. *)
Lemma mvp_k_lookup_weaken rest kn md k :
  k <> (mvp_k_step (env' rest) (mk rest).2 cs kn md).1.1 ->
  lookup_global (env' ((kn, InductiveDecl md) :: rest)) k = lookup_global (env' rest) k.
Proof. intros ne. rw /=. by case: eqb_spec. Qed.

Lemma mvp_k_lookup_weaken_const rest kn cb k :
  k <> kn -> lookup_global (env' ((kn, ConstantDecl cb) :: rest)) k = lookup_global (env' rest) k.
Proof. intros ne. rw /=. by case: eqb_spec. Qed.

Lemma mvp_k_rho_other rest d k :
  k <> d.1 -> mvp_rho (mk (d :: rest)).2 k = mvp_rho (mk rest).2 k.
Proof.
  destruct d as [kn [cb|md]]; cbn; intros ne; [reflexivity|].
  rw /mvp_k_step. case: mvp_k_replb => //=. apply mvp_rho_miss. now intros e; apply ne.
Qed.

(** Until the first replaced block, Σ′ is Σ (on the real environment:
    every declaration older than [convSpec0]). *)
Lemma mvp_k_norepl decls : mvp_k_repl cs decls = [] -> (mk decls).2 = [] /\ env' decls = decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [easy|intros h; destruct (IH h) as [e1 e2]; by rw e1 e2|].
  case hr: mvp_k_replb => //= h. destruct (IH h) as [e1 e2].
  rw /mvp_k_step hr e1 e2 mvp_rename_mib_nil. by split.
Qed.

(** ** R_K makes the renaming the identity on every constant *)

Lemma mvp_k_const_fixed (R : list kername) (ρ : list (kername × kername)) kn cb :
  (forall k, In k (map fst ρ) -> In k R) ->
  mvp_k_decl_okb R (kn, ConstantDecl cb) -> rename_cst (mvp_rho ρ) cb = cb.
Proof.
  intros hd h. have hfix : forall k, mvp_k_notin R k -> mvp_rho ρ k = k.
  { intros k hk. apply mvp_rho_notin. intros i. exact (proj1 (mvp_k_notin_spec R k) hk (hd k i)). }
  exact (mvp_k_cst_fix _ _ _ cb hfix hfix h).
Qed.

(** Under R_K, every constant of the source is fixed by the aliases of any
    prefix of the translation. *)
Lemma mvp_k_condb_const decls rest kn cb :
  mvp_k_condb cs decls -> In (kn, ConstantDecl cb) decls ->
  (forall k, In k (mvp_k_repl cs rest) -> In k (mvp_k_repl cs decls)) ->
  rename_cst (mvp_rho (mk rest).2) cb = cb.
Proof.
  intros hc i hsub. apply (mvp_k_const_fixed (mvp_k_repl cs decls) _ kn).
  - intros k; rw mvp_k_dom; exact (hsub k).
  - exact (proj1 (forallb_forall _ _) hc _ i).
Qed.

(** Under R_K, a block mentioning no replaced name at all is fixed. *)
Lemma mvp_k_block_fixed (ρ : list (kername × kername)) md :
  mvp_k_mib_names (fun k => negb (existsb (eqb k) (map fst ρ))) (fun k => negb (existsb (eqb k) (map fst ρ))) md ->
  mvp_rename_mib (mvp_rho ρ) md = md.
Proof.
  have hfix : forall k, negb (existsb (eqb k) (map fst ρ)) -> mvp_rho ρ k = k.
  { intros k hk. apply mvp_rho_notin. exact (proj1 (mvp_k_notin_spec _ k) hk). }
  exact (mvp_k_mib_fix _ _ _ md hfix hfix).
Qed.

End Fixed.

(** The suffix property used by [mvp_k_condb_const]: the replaced names of a
    suffix are replaced names of the whole environment. *)
Lemma mvp_k_repl_app cs d1 d2 k : In k (mvp_k_repl cs d2) -> In k (mvp_k_repl cs (d1 ++ d2)).
Proof. rw /mvp_k_repl flat_map_app. intros i. apply in_or_app. now right. Qed.

End MutualizeK.

(* ---- run 212: merged from NestedMvpMutualizeKModel.v ---- *)
Module NestedMvpMutualizeKModel.
(** Run 77 (V2, design K), S1 groundwork: the model steps over the mutualized
    environment Σ′ = [mvp_env_k cs decls].

    A step of [mvp_mutualize_k] either keeps a block (renamed by the ρ of the
    earlier replaced blocks) or replaces a container block by its compiled
    target.  Each case is an existing model step, read through
    [mvp_k_step_kept] / [mvp_k_step_repl]:

    - kept block: the τ step [nested_tau_cons_checked_gen_c] at the renamed
      block [md'] over the prefix Σ′rest ([mvp_k_model_kept]);
    - replaced block: the target step [nested_target_step_cap_gen] at [md']
      over Σ′rest ([mvp_k_model_repl]).

    The premises are those of the existing steps, stated at the renamed block
    over Σ′rest; discharging them from the source derivation over Σ is STR-K
    (see [NESTED_MODEL_HANDOFF.md], run 77).  Nothing new is assumed. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SetModel.SetTheory MetaRocq.SetModel.SupportedSpec MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.ModelNestedEnv MetaRocq.SetModel.Nested.NestedMvpMutualize.

Module NestedMvpMutualizeKModel (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import E := ModelNestedEnv.ModelNestedEnv Z C.
Import E.TauGenv.

Section KModel.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context (cs : list kername).

Local Abbreviation mk := (mvp_mutualize_k cs).

(** A kept block: the τ step at the renamed block over Σ′rest. *)
Theorem mvp_k_model_kept {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  let d' := (mk rest).1 in
  let md' := mvp_rename_mib (mvp_rho (mk rest).2) md in
  let tg := mvp_target_name d' kn in
  mvp_k_replb cs kn md = false ->
  mvp_s2_keys_okb d' kn tg md' = true ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs d' retro) ->
  accepts_production_positivity pc -> fresh_global kn d' ->
  realized_env_model (mk_global_env univs d' retro) g ->
  on_udecl univs md'.(ind_universes) ->
  on_inductive (pc := pc) (lift_typing typing) (mk_global_env univs d' retro, md'.(ind_universes)) kn md' ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: d') Retroknowledge.empty)) md' ->
  mvp_tbl_fok d' tg md' kn -> mvp_nested_cap_okb d' kn md' ->
  realized_env_model (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro)
    (nested_tau_step g kn tg (mvp_compile d' kn tg md') (mvp_caps_fn d' kn tg md') #|md'.(ind_bodies)|).
Proof.
  intros d' md' tg hr. rw /= (mvp_k_step_kept cs _ _ kn md hr) /=.
  exact (nested_tau_cons_checked_gen_c univs retro d' kn md' g).
Qed.

(** A replaced block: the target step at the renamed block over Σ′rest. *)
Theorem mvp_k_model_repl {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  univs retro rest kn md (g : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2} {hpxs : NestedMvpIContainer.mvp_px_sound hxf} :
  let d' := (mk rest).1 in
  let md' := mvp_rename_mib (mvp_rho (mk rest).2) md in
  let tg := mvp_target_name d' kn in
  let mt := mvp_compile d' kn tg md' in
  let Σ0 := mk_global_env univs d' retro in
  mvp_k_replb cs kn md ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> accepts_production_positivity pc ->
  realized_env_model Σ0 g -> on_udecl univs md'.(ind_universes) -> fresh_global kn d' ->
  on_inductive (pc := pc) (lift_typing typing) (Σ0, md'.(ind_universes)) kn md' ->
  mvp_source_okb md' -> mvp_block_okb md' -> forallb is_assumption md'.(ind_params) ->
  mvp_indexed_capb d' kn tg md' ->
  mvp_fields_okb d' kn tg md' -> mvp_copies_validb d' kn tg md' ->
  mvp_order_capb d' kn tg md' -> mvp_copy_sorts_okb d' kn tg md' -> mvp_copy_capb d' kn tg md' ->
  mvp_deps_capb d' kn tg md' -> mvp_s2_keys_okb d' kn tg md' = true ->
  mvp_rho (mk ((kn, InductiveDecl md) :: rest)).2 kn = tg ×
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro) ×
  realized_env_model (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro) (block_step g tg mt) ×
  (forall sel, ModelNestedBlockRealization.iblock_shape mt sel).
Proof.
  intros d' md' tg mt Σ0 hr. rw /= (mvp_k_step_repl cs _ _ kn md hr) /=.
  intros wfr acc IH hud fkn onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
  have [wf' [rm sh]] := nested_target_step_cap_gen univs retro d' kn md' g wfr acc IH hud fkn onI
    hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
  split; [|exact (wf', (rm, sh))].
  exact (mvp_rho_hit _ _ _).
Qed.

End KModel.
End NestedMvpMutualizeKModel.
End NestedMvpMutualizeKModel.

(* ---- run 212: merged from NestedMvpMutualizeKScan.v ---- *)
Module NestedMvpMutualizeKScan.
(** Run 76 (V2, design K): syntactic measurement on the real environment.

    The environment checked by the native gate is the unelaborated
    [typing_environment] (959 declarations) with the [typing] block on top.
    Under design K exactly [convSpec0] is replaced (it is the only non-plain
    block used as a container, by [typing]), and the condition R_K holds.
    Only names and booleans are computed; nothing is compiled or elaborated. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst.
Import MetaRocq.SafeChecker.PCUICNativeTypingData.
Import MetaRocq.SetModel.Nested.NestedMvpMutualize.

Local Open Scope bs_scope.

Definition r76_real_decls : global_declarations :=
  (native_owner.(inductive_mind), InductiveDecl typing_block) :: typing_environment.(declarations).
Definition r76_conv : kername := (MPfile ["PCUICCumulativitySpec"; "PCUIC"; "MetaRocq"], "convSpec0").

Example r76_real_repl : mvp_k_repl (mvp_k_conts r76_real_decls) r76_real_decls = [r76_conv].
Proof. vm_compute. reflexivity. Qed.

Example r76_real_cond : mvp_k_condb (mvp_k_conts r76_real_decls) r76_real_decls = true.
Proof. vm_compute. reflexivity. Qed.
End NestedMvpMutualizeKScan.
