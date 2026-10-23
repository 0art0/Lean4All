(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification.

Lemma native_cached_name_present cache names :
 All (fun p : kername * NEP.global_decl => existsb (eqb p.1) names) cache ->
 forall kn d, cached_declaration cache kn = Some d -> In kn names.
Proof.
 induction cache as [|[name entry] rest ih]; intros certified kn d found.
 - discriminate.
 - inversion certified; subst.
   cbn [cached_declaration] in found. destruct (eqb name kn) eqn:same.
   + apply eqb_eq in same. subst name.
     match goal with h : is_true (existsb _ _) |- _ =>
       apply existsb_exists in h; destruct h as [x [member equal]];
       apply eqb_eq in equal; subst; assumption
     end.
   + eapply ih; eassumption.
Qed.

Lemma native_cached_lookup_consistent ds kn d :
 cached_declaration annotated_declaration_cache kn = Some d ->
 In kn (map fst ds) ->
 NEP.lookup_global (map annotate_global ds) kn = Some d.
Proof.
 intro cached. induction ds as [|[name raw] rest ih]; intro present.
 - contradiction.
 - change ((if eqb kn name then
       Some (match cached_declaration annotated_declaration_cache name with
       | Some cached => cached | None => (annotate_global_uncached (name,raw)).2 end)
       else NEP.lookup_global (map annotate_global rest) kn) = Some d).
   destruct (eqb kn name) eqn:same.
   + apply eqb_eq in same. subst name.
     rewrite cached. reflexivity.
   + apply ih. cbn in present. destruct present as [equal|present].
     * subst name. rewrite eqb_refl in same. discriminate.
     * assumption.
Qed.

(** One opaque lookup bridge avoids rechecking the full native dependency
    spine at every beta/delta/iota proof step. The represented environment is
    still the entire quoted prefix, with its actual declaration metadata. *)
Lemma native_cached_lookup kn d :
 cached_declaration annotated_declaration_cache kn = Some d ->
 NEP.lookup_env typing_sigma.1 kn = Some d.
Proof.
 intro found. apply native_cached_lookup_consistent; [exact found|].
 eapply native_cached_name_present; [|exact found].
 apply forallb_All. vm_compute. reflexivity.
Qed.

Lemma native_cached_inductive ind md body :
 cached_declaration annotated_declaration_cache ind.(inductive_mind) =
   Some (NEP.InductiveDecl md) ->
 nth_error md.(NEP.ind_bodies) ind.(inductive_ind) = Some body ->
 NP.lookup_inductive typing_sigma.1 ind = Some (md,body).
Proof.
 intros declared selected.
 unfold NP.lookup_inductive, NP.lookup_inductive_gen, NP.lookup_minductive_gen.
 rewrite (native_cached_lookup _ _ declared). cbn. rewrite selected. reflexivity.
Qed.
