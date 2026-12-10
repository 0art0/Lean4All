(* Distributed under the terms of the MIT license. *)
(** * Run 74 (V2, stage 1): the explicit mutual encoding of an environment

    [mvp_mutualize decls] is the translated environment Σ′ of the V2 plan
    (handoff, "RESUME HERE (run 74"): a structural fold over the global
    declarations, oldest first, without fuel, carrying an association list
    [ρ] from the source name of every nested block to the fresh name of its
    compiled mutual block.

    - A block is first renamed by [ρ] ([mvp_rename_mib]: references to an
      earlier nested block [k] become references to its target [ρ k]; the
      family numbers are kept, which is sound because the originals of a
      compiled block come first).
    - If the renamed block is plain (supported and not nested) it is kept
      under its own name; otherwise it is replaced by
      [mvp_compile Σ′rest kn tg md'] under the fresh name
      [tg := mvp_target_name Σ′rest kn] (decision D3: fresh name plus the
      alias [kn ↦ tg] recorded in [ρ]).  Later nested blocks are compiled
      against Σ′ with the plain [mvp_compile]: their containers are already
      mutual blocks, no born key arises.
    - Constants are dropped: Σ′ is inductive-only.  The V2 arm will only be
      used on a prefix whose inductive blocks are [tConst]-free (a decidable
      condition, documented in the handoff); constants of Σ are interpreted
      directly in the source interpretation, as today.

    Nothing here is read by a gate. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedSpec SupportedDec NestedMvpIContainer NestedMvpCompile ModelNestedGenv.
Set Default Goal Selector "!".

(** ** The alias function *)

Definition mvp_rho (ρ : list (kername × kername)) (k : kername) : kername :=
  match find (fun p => p.1 == k) ρ with Some p => p.2 | None => k end.

Lemma mvp_rho_hit ρ k tg : mvp_rho ((k, tg) :: ρ) k = tg.
Proof. by rw /mvp_rho /= eqb_refl. Qed.

Lemma mvp_rho_miss ρ k k' tg : k <> k' -> mvp_rho ((k, tg) :: ρ) k' = mvp_rho ρ k'.
Proof. intros ne. rw /mvp_rho /=. by case: eqb_spec. Qed.

Lemma mvp_rho_notin ρ k : ~ In k (map fst ρ) -> mvp_rho ρ k = k.
Proof.
  induction ρ as [|[a b] ρ IH]; cbn; [reflexivity|]. intros h.
  rw /mvp_rho /=. case: eqb_spec => [e|_]; [exfalso; apply h; left; exact e|].
  apply IH. intros i; apply h; right; exact i.
Qed.

Lemma mvp_rho_in ρ k : mvp_rho ρ k = k \/ In (mvp_rho ρ k) (map snd ρ).
Proof.
  induction ρ as [|[a b] ρ IH]; cbn; [now left|].
  rw /mvp_rho /=. case: eqb_spec => _; [right; now left|].
  rw -/(mvp_rho ρ k). destruct IH as [e|i]; [now left|right; now right].
Qed.

(** ** Renaming a whole block *)

Definition mvp_rename_mib (f : kername -> kername) (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := m.(ind_finite); ind_npars := m.(ind_npars); ind_npars_rec := m.(ind_npars_rec);
     ind_params := nested_map_context f m.(ind_params);
     ind_bodies := map (rename_oib f) m.(ind_bodies);
     ind_universes := m.(ind_universes); ind_variance := m.(ind_variance) |}.

Lemma mvp_rename_mib_agree f m : rename_mib_agree f m (mvp_rename_mib f m).
Proof. split; cbn; try reflexivity. intros i b h. by rw nth_error_map h. Qed.

Lemma mvp_rename_mib_length f m : #|(mvp_rename_mib f m).(ind_bodies)| = #|m.(ind_bodies)|.
Proof. by rw /= length_map. Qed.

(** The plainness test of the translation (unfolds to [plain_blockb] of
    [ModelNestedGenv]). *)
Definition mvp_mu_plainb (kn : kername) (m : mutual_inductive_body) : bool :=
  supported_declb kn m && plain_declb kn m.

(** ** The translation *)

Section Mutualize.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.

(** The translated declaration of [kn]/[md] over the translated prefix
    [d'] with aliases [ρ]: its name, its block, and the new aliases. *)
Definition mvp_mu_step (d' : global_declarations) (ρ : list (kername × kername)) (kn : kername)
  (md : mutual_inductive_body) : (kername × mutual_inductive_body) × list (kername × kername) :=
  let md' := mvp_rename_mib (mvp_rho ρ) md in
  if mvp_mu_plainb kn md' then (kn, md', ρ)
  else let tg := mvp_target_name d' kn in (tg, mvp_compile d' kn tg md', (kn, tg) :: ρ).

Fixpoint mvp_mutualize (decls : global_declarations) : global_declarations × list (kername × kername) :=
  match decls with
  | [] => ([], [])
  | (_, ConstantDecl _) :: rest => mvp_mutualize rest
  | (kn, InductiveDecl md) :: rest =>
    let r := mvp_mutualize rest in
    let s := mvp_mu_step r.1 r.2 kn md in
    ((s.1.1, InductiveDecl s.1.2) :: r.1, s.2)
  end.

Definition mvp_env' (decls : global_declarations) : global_declarations := (mvp_mutualize decls).1.
Definition mvp_rho_of (decls : global_declarations) : kername -> kername := mvp_rho (mvp_mutualize decls).2.

(** Unfolding equations. *)
Lemma mvp_mutualize_const kn cb rest :
  mvp_mutualize ((kn, ConstantDecl cb) :: rest) = mvp_mutualize rest.
Proof. reflexivity. Qed.

Lemma mvp_mu_step_plain d' ρ kn md :
  mvp_mu_plainb kn (mvp_rename_mib (mvp_rho ρ) md) ->
  mvp_mu_step d' ρ kn md = (kn, mvp_rename_mib (mvp_rho ρ) md, ρ).
Proof. intros h. by rw /mvp_mu_step h. Qed.

Lemma mvp_mu_step_nested d' ρ kn md :
  mvp_mu_plainb kn (mvp_rename_mib (mvp_rho ρ) md) = false ->
  mvp_mu_step d' ρ kn md =
  (mvp_target_name d' kn, mvp_compile d' kn (mvp_target_name d' kn) (mvp_rename_mib (mvp_rho ρ) md),
   (kn, mvp_target_name d' kn) :: ρ).
Proof. intros h. by rw /mvp_mu_step h. Qed.

(** ** Shape of the aliases *)

(** Every alias source is the name of a nested block of the source. *)
Lemma mvp_mutualize_dom decls k : In k (map fst (mvp_mutualize decls).2) -> In k (map fst decls).
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [easy|intros h; right; exact (IH h)|].
  rw /mvp_mu_step. case: mvp_mu_plainb => /= h; [right; exact (IH h)|].
  destruct h as [<-|h]; [now left|right; exact (IH h)].
Qed.

(** Every alias target is a target name over a translated prefix. *)
Lemma mvp_mutualize_cod decls k : In k (map snd (mvp_mutualize decls).2) ->
  exists d' kn, k = mvp_target_name d' kn.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [easy|exact IH|].
  rw /mvp_mu_step. case: mvp_mu_plainb => /= h; [exact (IH h)|].
  destruct h as [<-|h]; [now do 2 eexists|exact (IH h)].
Qed.

(** The names of Σ′ are source names or alias targets. *)
Lemma mvp_mutualize_names decls k : In k (map fst (mvp_env' decls)) ->
  In k (map fst decls) \/ In k (map snd (mvp_mutualize decls).2).
Proof.
  rw /mvp_env'.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [easy|intros h; destruct (IH h); [left; now right|now right]|].
  rw /mvp_mu_step. case: mvp_mu_plainb => /= -[e|h].
  - left; now left.
  - destruct (IH h); [left; now right|now right].
  - right; now left.
  - destruct (IH h); [left; now right|right; now right].
Qed.

(** ** Freshness *)

Lemma mvp_fresh_global_In k (d : global_declarations) : fresh_global k d <-> ~ In k (map fst d).
Proof.
  rw /fresh_global. split.
  - intros h i. apply in_map_iff in i as [x [<- i]]. exact (proj1 (Forall_forall _ _) h x i eq_refl).
  - intros h. apply (proj2 (Forall_forall _ _)). intros x i e. apply h. apply in_map_iff. now exists x.
Qed.

(** A source name fresh for the source prefix and not an alias target is
    fresh for Σ′ (decidable side condition: [negb (k ∈ map snd ρ)]). *)
Lemma mvp_mutualize_fresh decls kn :
  fresh_global kn decls -> ~ In kn (map snd (mvp_mutualize decls).2) -> fresh_global kn (mvp_env' decls).
Proof.
  rw !mvp_fresh_global_In. intros f nt i. destruct (mvp_mutualize_names decls kn i); auto.
Qed.

(** The target of a nested step is fresh for Σ′rest. *)
Lemma mvp_mu_target_fresh d' kn : fresh_global (mvp_target_name d' kn) d'.
Proof. exact (mvp_target_name_fresh d' kn). Qed.

(** ** Lookup through the alias (decision D3) *)

Definition mvp_mu_block (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) :=
  (mvp_mu_step (mvp_env' rest) (mvp_mutualize rest).2 kn md).1.2.

(** The name under which a block [kn] of Σ is declared in Σ′ is the alias of
    [kn] after the step: [kn] itself for a plain block (when [kn] is fresh
    for the source prefix), the fresh target otherwise. *)
Lemma mvp_mutualize_alias rest kn md :
  fresh_global kn rest ->
  mvp_rho_of ((kn, InductiveDecl md) :: rest) kn =
  (mvp_mu_step (mvp_env' rest) (mvp_mutualize rest).2 kn md).1.1.
Proof.
  intros f. rw /mvp_rho_of /= /mvp_mu_step. case: mvp_mu_plainb => /=.
  - apply mvp_rho_notin. intros i. apply mvp_mutualize_dom in i. by apply (proj1 (mvp_fresh_global_In _ _) f).
  - apply mvp_rho_hit.
Qed.

Lemma mvp_mutualize_lookup rest kn md :
  fresh_global kn rest ->
  lookup_global (mvp_env' ((kn, InductiveDecl md) :: rest)) (mvp_rho_of ((kn, InductiveDecl md) :: rest) kn) =
  Some (InductiveDecl (mvp_mu_block rest kn md)).
Proof. intros f. rw (mvp_mutualize_alias rest kn md f) /mvp_env' /= eqb_refl. reflexivity. Qed.

(** Σ′ only grows: an earlier lookup survives a step, provided the earlier
    name is not the new one. *)
Lemma mvp_mutualize_lookup_weaken rest kn md k :
  k <> (mvp_mu_step (mvp_env' rest) (mvp_mutualize rest).2 kn md).1.1 ->
  lookup_global (mvp_env' ((kn, InductiveDecl md) :: rest)) k = lookup_global (mvp_env' rest) k.
Proof. intros ne. rw /mvp_env' /=. by case: eqb_spec. Qed.

(** A nested step leaves the alias of every other source name unchanged. *)
Lemma mvp_mutualize_rho_other rest kn md k :
  k <> kn -> mvp_rho_of ((kn, InductiveDecl md) :: rest) k = mvp_rho_of rest k.
Proof.
  intros ne. rw /mvp_rho_of /= /mvp_mu_step. case: mvp_mu_plainb => //=.
  apply mvp_rho_miss. now intros e; apply ne.
Qed.

End Mutualize.
