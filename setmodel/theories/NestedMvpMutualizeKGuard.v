(* Distributed under the terms of the MIT license. *)
(** Run 77 (V2, design K), STR-K (c), guard part: the structural guard is
    monotone under adding constructors.

    The guard reads the environment only through a lookup of inductive
    blocks ([FixShape.fix_obligations_lk lk]); it reads [lk] at the
    inductive of each recursive argument, and needs the block of the
    recursive inductive to have [ind_kelim = Some _] at the bodies it
    recurses on.  Hence when [lk'] refines [lk] — it agrees with [lk]
    wherever [lk] gives a block with an eliminable body, e.g. [lk] reads
    some names in the arities environment ([arities_decl]: no
    constructors, [ind_kelim = None]) — every block accepted under [lk] is
    accepted under [lk'] with the same obligations.  Instances: the
    environments [Σ] and [Σ'] ([fix_obligations_refine],
    [skeleton_accepted_refine]), in particular Σ′^ar → Σ′. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICNamelessDef PCUICAnnotationSkeleton.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
Import FixShape.

(** A block none of whose bodies can be eliminated. *)
Definition mvp_noelimb (m : mutual_inductive_body) : bool :=
  forallb (fun b => match b.(ind_kelim) with Some _ => false | None => true end) m.(ind_bodies).

Definition mvp_lk_refines (lk lk' : kername -> option mutual_inductive_body) : Type :=
  forall k m, lk k = Some m -> (lk' k = Some m) + (mvp_noelimb m = true).

Lemma def_shape_lk_agree lk lk' d sh :
  def_shape_lk lk d = Some sh ->
  lk' sh.(fs_ind).(inductive_mind) = lk sh.(fs_ind).(inductive_mind) ->
  def_shape_lk lk' d = Some sh.
Proof.
  rw /def_shape_lk. case: (strip_prods _ _) => [[Δ T]|] //=.
  case: (strip_up T) => // na sA0 sB X B.
  case: (strip_up_s X sA0) => [[] // ind u args sA].
  move=> h e.
  suff hi : sh.(fs_ind) = ind.
  { have e' : lk' ind.(inductive_mind) = lk ind.(inductive_mind) by rw -hi.
    rw e'. exact h. }
  move: h. case: (lk _) => //= mdecl.
  case: ifP => // _. case: (dbody d) => // ? ? ? ? ? b. case: (strip_lambdas (rarg d) b) => // body /=.
  case: (peel_lambdas body) => nrest core.
  case: (strip_prods_s nrest B sB) => [[[Δr B'] sB']|] //=.
  case: core; try by move=> *. move=> ci p c brs. case: c; try by move=> *. move=> i.
  case: ifP => // _. case: ifP => // _. by move=> [<-].
Qed.

Lemma map_option_out_agree {A B} (f g : A -> option B) (P : B -> Prop) l ls :
  map_option_out (map f l) = Some ls -> Forall P ls ->
  (forall x y, f x = Some y -> P y -> g x = Some y) ->
  map_option_out (map g l) = Some ls.
Proof.
  elim: l ls => [|x l IH] ls /=; [by move=> [<-]|].
  case ex: (f x) => [y|] //. case el: (map_option_out (map f l)) => [ys|] //= [<-] hP hfg.
  have hy : P y by inversion hP.
  have hys : Forall P ys by inversion hP.
  rw (hfg _ _ ex hy) (IH ys el hys hfg). reflexivity.
Qed.

Lemma def_obligations_noelim kn mdecl n shapes sh :
  mvp_noelimb mdecl = true -> def_obligations kn mdecl n shapes sh = None.
Proof.
  move=> hn. rw /def_obligations.
  case e: (nth_error _ _) => [idecl|] //=.
  have -> : match ind_kelim idecl with Some _ => true | None => false end = false.
  { move/forallb_forall: hn => /(_ idecl (nth_error_In _ _ e)). by case: (ind_kelim idecl). }
  reflexivity.
Qed.

Lemma fix_obligations_lk_refine lk lk' mfix l :
  mvp_lk_refines lk lk' ->
  fix_obligations_lk lk mfix = Some l -> fix_obligations_lk lk' mfix = Some l.
Proof.
  move=> hr. rw /fix_obligations_lk.
  case E: (map_option_out (map (def_shape_lk lk) mfix)) => [shapes|] //=.
  case: shapes E => [|sh rest] E //.
  case: ifP => // hall. case: ifP => // hu.
  case ek: (lk _) => [mdecl|] //. case: ifP => // hrp.
  intros h.
  have ek' : lk' sh.(fs_ind).(inductive_mind) = Some mdecl.
  { case: (hr _ _ ek) => // hn.
    exfalso. move: h. rw /= (def_obligations_noelim _ _ _ _ _ hn) //. }
  have E' : map_option_out (map (def_shape_lk lk') mfix) = Some (sh :: rest).
  { apply (map_option_out_agree _ _
      (fun sh' => sh'.(fs_ind).(inductive_mind) = sh.(fs_ind).(inductive_mind)) _ _ E).
    - constructor; [reflexivity|]. apply Forall_forall => sh' hin.
      have := proj1 (forallb_forall _ _) hall sh' hin. move=> /andP [e _]. exact (eqb_eq _ _ e).
    - move=> d y hd hy. apply (def_shape_lk_agree lk lk' d y hd). by rw hy ek ek'. }
  rw E' /= hall hu ek' hrp. exact h.
Qed.

(** ** Instances at environments *)

Definition mvp_env_refines (Σ Σ' : global_env) : Type :=
  forall k m, lookup_ind Σ k = Some m -> (lookup_ind Σ' k = Some m) + (mvp_noelimb m = true).

Lemma fix_obligations_refine Σ Σ' mfix l :
  mvp_env_refines Σ Σ' -> fix_obligations Σ mfix = Some l -> fix_obligations Σ' mfix = Some l.
Proof. exact (fix_obligations_lk_refine (lookup_ind Σ) (lookup_ind Σ') mfix l). Qed.

(** The obligations the typing rule asks for are unchanged on an accepted block. *)
Lemma fix_obligation_list_refine Σ Σ' mfix l :
  mvp_env_refines Σ Σ' -> fix_obligations Σ mfix = Some l ->
  fix_obligation_list Σ' mfix = fix_obligation_list Σ mfix.
Proof.
  move=> hr h. rw /fix_obligation_list h (fix_obligations_refine Σ Σ' mfix l hr h). reflexivity.
Qed.

Lemma mvp_noelimb_skeleton m :
  mvp_noelimb m = true -> mvp_noelimb (nl_mutual_inductive_body (guard_block_skeleton m)) = true.
Proof.
  rw /mvp_noelimb /= !forallb_map. move=> h. apply forallb_forall => b hb.
  move/forallb_forall: h => /(_ b hb). by case: b hb => ? ? ? ? ? [].
Qed.

Lemma skeleton_lookup_refines Σ Σ' :
  mvp_env_refines Σ Σ' -> mvp_lk_refines (skeleton_lookup_ind Σ) (skeleton_lookup_ind Σ').
Proof.
  move=> hr k m. rw /skeleton_lookup_ind.
  case e: (lookup_ind Σ k) => [m0|] //= [<-].
  case: (hr _ _ e) => [->|hn]; [left; reflexivity|right; exact (mvp_noelimb_skeleton _ hn)].
Qed.

Lemma skeleton_accepted_refine Σ Σ' mfix :
  mvp_env_refines Σ Σ' -> skeleton_accepted Σ mfix -> skeleton_accepted Σ' mfix.
Proof.
  move=> hr. rw /skeleton_accepted.
  case e: (fix_obligations_lk _ _) => [l|] // _.
  by rw (fix_obligations_lk_refine _ _ _ l (skeleton_lookup_refines _ _ hr) e).
Qed.

(** The arities form of a block has no eliminable body. *)
Lemma mvp_noelimb_arities m : mvp_noelimb (arities_decl m) = true.
Proof. rw /mvp_noelimb /= forallb_map. apply forallb_forall => b _. reflexivity. Qed.
