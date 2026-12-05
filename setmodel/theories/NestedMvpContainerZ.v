(* Distributed under the terms of the MIT license. *)
(** * Run 192: let-in containers through their zeta image (R160 §2, checker side)

    [mvp_container_z Σ k] is the container block the let-in layer reads for
    the key [k]: the declared block [cmd0], or its zeta image
    [mvp_zeta_block k.1.1 cmd0] when [cmd0] has let-in constructor fields
    and the image exists.  [mvp_container_z_spec] is the disjunctive
    declaration fact of R160 ([cmd = cmd0 \/ zeta image]); a block without
    let-in fields is read as before ([mvp_container_z_noletb]).

    [mvp_icontainer_z kn cmd0] is the lazy container test: the old test
    first, then the test on the zeta image.

    [zt_recarg_okb kn Γ] decides that no recursive field of a constructor
    telescope is hidden behind a let (a field whose zeta'd type concludes
    in the block [kn] concludes in the same inductive before the zeta map);
    [zt_recarg_okb_spec] reflects it to [zt_recarg_ok], the hypothesis of
    the zeta container model ([container_model_zeta],
    ModelNestedContainerModel.v). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpIContainerNpr NestedMvpCompile NestedMvpZeta.
Set Default Goal Selector "!".

Definition mvp_zeta_or (kn : kername) (c : mutual_inductive_body) : mutual_inductive_body :=
  if mvp_has_letb c then match mvp_zeta_block kn c with Some c' => c' | None => c end else c.

Definition mvp_container_z (Σ : global_declarations) (k : mvp_key) : option mutual_inductive_body :=
  match lookup_global Σ k.1.1 with Some (InductiveDecl c) => Some (mvp_zeta_or k.1.1 c) | _ => None end.

Lemma mvp_zeta_or_spec kn c : mvp_zeta_or kn c = c \/ mvp_zeta_block kn c = Some (mvp_zeta_or kn c).
Proof.
  rw /mvp_zeta_or. destruct (mvp_has_letb c); [|now left].
  destruct (mvp_zeta_block kn c) eqn:e; [now right|now left].
Qed.

Lemma mvp_container_z_spec Σ k cmd : mvp_container_z Σ k = Some cmd ->
  exists cmd0, mvp_container Σ k = Some cmd0 /\ (cmd = cmd0 \/ mvp_zeta_block k.1.1 cmd0 = Some cmd).
Proof.
  rw /mvp_container_z /mvp_container. destruct (lookup_global Σ k.1.1) as [[|c]|]; try discriminate.
  intros [= <-]. exists c. split; [reflexivity|]. exact (mvp_zeta_or_spec k.1.1 c).
Qed.

Lemma mvp_container_z_noletb Σ k cmd : mvp_container Σ k = Some cmd -> mvp_has_letb cmd = false ->
  mvp_container_z Σ k = Some cmd.
Proof.
  rw /mvp_container_z /mvp_container. destruct (lookup_global Σ k.1.1) as [[|c]|]; try discriminate.
  intros [= <-] h. rw /mvp_zeta_or h. reflexivity.
Qed.

Lemma mvp_container_z_none Σ k : mvp_container Σ k = None -> mvp_container_z Σ k = None.
Proof. rw /mvp_container_z /mvp_container. destruct (lookup_global Σ k.1.1) as [[|c]|]; congruence. Qed.

(** The lazy container test: the old one first. *)
Definition mvp_icontainer_z (kn : kername) (cmd0 : mutual_inductive_body) : bool :=
  if mvp_icontainer (mvp_npr_full cmd0) then true
  else mvp_icontainer (mvp_npr_full (mvp_zeta_or kn cmd0)).

Lemma mvp_icontainer_z_of kn cmd0 : mvp_icontainer (mvp_npr_full cmd0) -> mvp_icontainer_z kn cmd0.
Proof. rw /mvp_icontainer_z. now intros ->. Qed.

(** ** Recursive fields are not hidden behind lets *)

Definition zt_recarg_ok (kn : kername) (Γ : context) : Prop :=
  forall q dd, nth_error Γ q = Some dd -> dd.(decl_body) = None ->
  forall Δ ind u args s, decompose_prods (mvp_zt 0 (skipn (S q) Γ) dd.(decl_type)) sProp = (Δ, tInd ind u args, s) ->
  ind.(inductive_mind) = kn ->
  exists Δ0 args0 s0, decompose_prods dd.(decl_type) sProp = (Δ0, tInd ind u args0, s0).

Definition zt_recarg_declb (kn : kername) (Γ : context) (d : context_decl) : bool :=
  match d.(decl_body) with
  | Some _ => true
  | None =>
    match decompose_prods (mvp_zt 0 Γ d.(decl_type)) sProp with
    | (_, tInd ind u _, _) =>
      if eqb ind.(inductive_mind) kn then
        match decompose_prods d.(decl_type) sProp with
        | (_, tInd ind0 u0 _, _) => eqb ind0 ind && eqb u0 u
        | _ => false
        end
      else true
    | _ => true
    end
  end.

Fixpoint zt_recarg_okb (kn : kername) (Γ : context) : bool :=
  match Γ with
  | [] => true
  | d :: Γ => zt_recarg_declb kn Γ d && zt_recarg_okb kn Γ
  end.

Lemma zt_recarg_okb_spec kn Γ : zt_recarg_okb kn Γ -> zt_recarg_ok kn Γ.
Proof.
  induction Γ as [|d Γ IH]; intros h q dd hq; [destruct q; discriminate|].
  cbn in h. move/andP: h => [hd hr].
  destruct q as [|q].
  - cbn in hq. injection hq as <-. intros hbd Δ ind u args s hdec hind.
    move: hd. rw /zt_recarg_declb hbd /= hdec hind eqb_refl.
    destruct (decompose_prods (decl_type d) sProp) as [[Δ0 T0] s0].
    destruct T0 as [] ; try discriminate.
    destruct (eqb_spec ind0 ind) as [->|]; [|discriminate]. destruct (eqb_spec ui u) as [->|]; [|discriminate]. intros _. now exists Δ0, args0, s0.
  - exact (IH hr q dd hq).
Qed.

Definition zt_block_recarg_ok (kn : kername) (md : mutual_inductive_body) : Prop :=
  forall i b k c, nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
  zt_recarg_ok kn c.(cstr_args).

Definition zt_block_recarg_okb (kn : kername) (md : mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c => zt_recarg_okb kn c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).

Lemma zt_block_recarg_okb_spec kn md : zt_block_recarg_okb kn md -> zt_block_recarg_ok kn md.
Proof.
  intros h i b k c hb hc. apply zt_recarg_okb_spec.
  have hb' := proj1 (forallb_forall _ _) h b (nth_error_In _ _ hb).
  exact (proj1 (forallb_forall _ _) hb' c (nth_error_In _ _ hc)).
Qed.
