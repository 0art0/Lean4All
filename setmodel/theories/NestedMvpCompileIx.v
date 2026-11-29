(** * Run 133 (G2b): the key enumeration and the key-argument compiler at
    indexed inner occurrences (twins, additive)

    Twins of [mvp_occ_k], [mvp_visit], [mvp_visit_arg], [mvp_visit_args],
    [mvp_fields_visit], [mvp_ctor_visit], [mvp_inner_keys],
    [mvp_inner_view] and [mvp_arg_c] (NestedMvpCompile.v) in which

    - the occurrence recogniser is [mvp_iocc_ix] (NestedMvpIContainerIx.v);
    - a key argument may also be an indexed inner occurrence
      ([mvp_inner_occ_ix], read only at [mvp_gsw], and only when the old
      dispatcher [mvp_inner_occ_h] refuses it), directly or under lifts
      (at [mvp_lsw]), never under a lambda;
    - the reference to the copy of such an occurrence is applied, after the
      copy parameters and the captures, to its index arguments compiled as
      the surrounding key argument ([mvp_arg_old] at the same depth; they
      are free of the block).

    The old functions are untouched; the twins are read by nothing in the
    live gate.  With [mvp_gsw] off each twin has the value of the old
    function ([*_ix_off] below). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICClosed.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpNorm NestedMvpCompile NestedMvpIContainerIx.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Section CompileIx.
Context {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Local Notation AO := (mvp_arg_old kn target).
Local Notation LCS := (mvp_lcs Σ kn target md mvp_gsw mvp_lc).
Local Notation CAP := (mvp_occ_captures Σ).

(** The second reading of a key argument: an indexed inner occurrence
    refused by the old dispatcher. *)
Definition mvp_inner_occ_ixn (a : term) : bool :=
  if mvp_inner_occ_h Σ kn a then false else if mvp_gsw then mvp_inner_occ_ix Σ kn a else false.

(** The index arguments of an indexed inner occurrence, compiled. *)
Definition mvp_ix_idx (cs : list nat) (q : nat) (t : term) : list term :=
  match t with
  | tInd ind _ args => map (AO cs q) (skipn (mvp_ind_npars Σ ind args) args)
  | _ => []
  end.

(** The reference to the copy of the indexed inner occurrence [t] (at lambda
    depth 0) of key [k'], read against [K]. *)
Definition mvp_ix_ref (K : list mvp_key) (cs : list nat) (q : nat) (t : term) (ind' : inductive) (k' : mvp_key) : term :=
  tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in Σ K k' + inductive_ind ind')))
    (mvp_instance md) (mvp_params_at (mvp_npars md) #|cs| ++ mvp_ref_idx 0 cs (CAP q t) ++ mvp_ix_idx cs q t).

Fixpoint mvp_occ_k_ix (K : list mvp_key) (g q : nat) (t : term) {struct t} : option (inductive * mvp_key) :=
  match t with
  | tInd ind u args =>
    if mvp_iocc_ix Σ kn (tInd ind u args) && (g <=? q) then
      Some (ind, (ind.(inductive_mind), u, firstn (mvp_ind_npars Σ ind args) (map (fun a =>
        if mvp_inner_occ_h Σ kn a then
          match mvp_occ_k_ix K g (0 + q) a with
          | Some (ind', k') =>
            LCS (0 + q) a (mvp_rewrap 0 (AO (CAP q (tInd ind u args)) q a)
              (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in Σ K k' + inductive_ind ind')))
                (mvp_instance md) (mvp_params_at (mvp_npars md) (0 + #|CAP q (tInd ind u args)|) ++
                  mvp_ref_idx 0 (CAP q (tInd ind u args)) (CAP (0 + q) a))))
          | None => AO (CAP q (tInd ind u args)) q a
          end
        else if mvp_inner_occ_ixn a then
          match mvp_occ_k_ix K g q a with
          | Some (ind', k') =>
            LCS q a (mvp_rewrap 0 (AO (CAP q (tInd ind u args)) q a) (mvp_ix_ref K (CAP q (tInd ind u args)) q a ind' k'))
          | None => AO (CAP q (tInd ind u args)) q a
          end
        else match a with
          | tLambda _ _ _ _ _ b =>
            if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb Σ (S q) b then
              match mvp_occ_k_ix K g (1 + q) b with
              | Some (ind', k') =>
                LCS (1 + q) b (mvp_rewrap 1 (AO (CAP q (tInd ind u args)) q a)
                  (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in Σ K k' + inductive_ind ind')))
                    (mvp_instance md) (mvp_params_at (mvp_npars md) (1 + #|CAP q (tInd ind u args)|) ++
                      mvp_ref_idx 1 (CAP q (tInd ind u args)) (CAP (1 + q) b))))
              | None => AO (CAP q (tInd ind u args)) q a
              end
            else if mvp_gsw then
              if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb Σ (S q) (mvp_strip_up b) then
                match (fix go (c : term) : option (inductive * mvp_key) :=
                         match c with tUp _ _ c' => go c' | _ => mvp_occ_k_ix K g (1 + q) c end) b with
                | Some (ind', k') =>
                  LCS (1 + q) (mvp_strip_up b) (mvp_rewrap 1 (AO (CAP q (tInd ind u args)) q a)
                    (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in Σ K k' + inductive_ind ind')))
                      (mvp_instance md) (mvp_params_at (mvp_npars md) (1 + #|CAP q (tInd ind u args)|) ++
                        mvp_ref_idx 1 (CAP q (tInd ind u args)) (CAP (1 + q) (mvp_strip_up b)))))
                | None => AO (CAP q (tInd ind u args)) q a
                end
              else AO (CAP q (tInd ind u args)) q a
            else AO (CAP q (tInd ind u args)) q a
          | tUp _ _ _ =>
            if mvp_lsw then
              if mvp_inner_occ_h Σ kn (mvp_strip_up a) then
                match (fix go (b : term) : option (inductive * mvp_key) :=
                         match b with tUp _ _ c => go c | _ => mvp_occ_k_ix K g (0 + q) b end) a with
                | Some (ind', k') =>
                  LCS (0 + q) (mvp_strip_up a) (mvp_rewrap 0 (AO (CAP q (tInd ind u args)) q a)
                    (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in Σ K k' + inductive_ind ind')))
                      (mvp_instance md) (mvp_params_at (mvp_npars md) (0 + #|CAP q (tInd ind u args)|) ++
                        mvp_ref_idx 0 (CAP q (tInd ind u args)) (CAP (0 + q) (mvp_strip_up a)))))
                | None => AO (CAP q (tInd ind u args)) q a
                end
              else if mvp_inner_occ_ixn (mvp_strip_up a) then
                match (fix go (b : term) : option (inductive * mvp_key) :=
                         match b with tUp _ _ c => go c | _ => mvp_occ_k_ix K g q b end) a with
                | Some (ind', k') =>
                  LCS q (mvp_strip_up a) (mvp_rewrap 0 (AO (CAP q (tInd ind u args)) q a)
                    (mvp_ix_ref K (CAP q (tInd ind u args)) q (mvp_strip_up a) ind' k'))
                | None => AO (CAP q (tInd ind u args)) q a
                end
              else AO (CAP q (tInd ind u args)) q a
            else AO (CAP q (tInd ind u args)) q a
          | _ => AO (CAP q (tInd ind u args)) q a
          end) args)))
    else None
  | _ => None
  end.

Fixpoint mvp_visit_ix (acc : list mvp_key) (g q : nat) (t : term) {struct t} : list mvp_key :=
  match t with
  | tInd ind u args =>
    if mvp_iocc_ix Σ kn (tInd ind u args) && (g <=? q) then
      let acc' := fold_left (fun acc a =>
        if mvp_inner_occ_h Σ kn a then mvp_visit_ix acc g (0 + q) a
        else if mvp_inner_occ_ixn a then mvp_visit_ix acc g q a
        else match a with
          | tLambda _ _ _ _ _ b =>
            if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb Σ (S q) b then mvp_visit_ix acc g (1 + q) b
            else if mvp_gsw then
              if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb Σ (S q) (mvp_strip_up b) then
                (fix go (c : term) : list mvp_key :=
                   match c with tUp _ _ c' => go c' | _ => mvp_visit_ix acc g (1 + q) c end) b
              else acc
            else acc
          | tUp _ _ _ =>
            if mvp_lsw then
              if mvp_inner_occ_h Σ kn (mvp_strip_up a) || mvp_inner_occ_ixn (mvp_strip_up a) then
                (fix go (b : term) : list mvp_key :=
                   match b with tUp _ _ c => go c | _ => mvp_visit_ix acc g (0 + q) b end) a
              else acc
            else acc
          | _ => acc
          end) args acc in
      match mvp_occ_k_ix acc' g q (tInd ind u args) with
      | Some (_, k) => mvp_add k acc'
      | None => acc'
      end
    else acc
  | _ => acc
  end.

Definition mvp_visit_arg_ix (g q : nat) (acc : list mvp_key) (a : term) : list mvp_key :=
  if mvp_inner_occ_h Σ kn a then mvp_visit_ix acc g (0 + q) a
  else if mvp_inner_occ_ixn a then mvp_visit_ix acc g q a
  else match a with
    | tLambda _ _ _ _ _ b =>
      if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb Σ (S q) b then mvp_visit_ix acc g (1 + q) b
      else if mvp_gsw then
        if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb Σ (S q) (mvp_strip_up b) then mvp_visit_ix acc g (1 + q) (mvp_strip_up b)
        else acc
      else acc
    | tUp _ _ _ =>
      if mvp_lsw then
        if mvp_inner_occ_h Σ kn (mvp_strip_up a) || mvp_inner_occ_ixn (mvp_strip_up a)
        then mvp_visit_ix acc g (0 + q) (mvp_strip_up a) else acc
      else acc
    | _ => acc
    end.

Definition mvp_visit_args_ix (acc : list mvp_key) (g q : nat) (t : term) : list mvp_key :=
  match t with
  | tInd ind u args => if mvp_iocc_ix Σ kn t && (g <=? q) then fold_left (mvp_visit_arg_ix g q) args acc else acc
  | _ => acc
  end.

Fixpoint mvp_fields_visit_ix (acc : list mvp_key) (g q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => acc
  | d :: T => mvp_fields_visit_ix (mvp_visit_args_ix acc g q d.(decl_type)) g (S q) T
  end.

(** The first genuine occurrence, at the twin recogniser. *)
Fixpoint mvp_first_occ_ix_from (q : nat) (T : context) : nat :=
  match T with
  | [] => q
  | d :: T => if mvp_iocc_ix Σ kn d.(decl_type) && negb (no_ind_occ kn d.(decl_type)) then q else mvp_first_occ_ix_from (S q) T
  end.

Definition mvp_ctor_visit_ix (acc : list mvp_key) (T : context) : list mvp_key :=
  mvp_fields_visit_ix acc (mvp_first_occ_ix_from 0 T) 0 T.

Definition mvp_inner_keys_ix : list mvp_key :=
  fold_left (fun acc b => fold_left (fun acc c => mvp_ctor_visit_ix acc (List.rev c.(cstr_args))) b.(ind_ctors) acc)
    md.(ind_bodies) [].

Definition mvp_inner_view_ix (q : nat) (a : term) : option (nat * term) :=
  match mvp_inner_view Σ kn q a with
  | Some v => Some v
  | None =>
    if mvp_inner_occ_ixn a then Some (0, a)
    else match a with
         | tUp _ _ _ => if mvp_lsw then (if mvp_inner_occ_ixn (mvp_strip_up a) then Some (0, mvp_strip_up a) else None) else None
         | _ => None
         end
  end.

Definition mvp_arg_c_ix (g q : nat) (cs : list nat) (a : term) : term :=
  match mvp_inner_view_ix q a with
  | Some (n, t) =>
    match mvp_occ_k_ix mvp_inner_keys_ix g (n + q) t with
    | Some (ind', k') =>
      LCS (n + q) t (mvp_rewrap n (AO cs q a)
        (tInd (mkInd target (#|md.(ind_bodies)| + (mvp_base_in Σ mvp_inner_keys_ix k' + inductive_ind ind')))
          (mvp_instance md) (mvp_params_at (mvp_npars md) (n + #|cs|) ++ mvp_ref_idx n cs (CAP (n + q) t) ++
             (if mvp_inner_occ_ixn t then mvp_ix_idx cs (n + q) t else []))))
    | None => AO cs q a
    end
  | None => AO cs q a
  end.

(** ** With [mvp_gsw] off the new reading is dead *)

Lemma mvp_inner_occ_ixn_off a : mvp_gsw = false -> mvp_inner_occ_ixn a = false.
Proof. rewrite /mvp_inner_occ_ixn. case: (mvp_inner_occ_h Σ kn a) => //. by move=> ->. Qed.

Lemma mvp_inner_occ_ixn_h a : mvp_inner_occ_h Σ kn a = true -> mvp_inner_occ_ixn a = false.
Proof. rewrite /mvp_inner_occ_ixn. by move=> ->. Qed.

Lemma mvp_inner_occ_ixn_ix a : mvp_inner_occ_ixn a = true -> mvp_gsw = true /\ mvp_inner_occ_ix Σ kn a = true.
Proof.
  rewrite /mvp_inner_occ_ixn. case: (mvp_inner_occ_h Σ kn a); [discriminate|]. by case: mvp_gsw.
Qed.

(** An index-free indexed inner occurrence passes no index argument: the
    twin reference extends the old one exactly by the indices. *)
Lemma mvp_ix_idx_nil cs q ind u args : #|args| = mvp_ind_npars Σ ind args -> mvp_ix_idx cs q (tInd ind u args) = [].
Proof. rewrite /mvp_ix_idx. move=> <-. by rewrite skipn_all. Qed.

End CompileIx.

(** ** The twins with [mvp_gsw] off *)

Lemma mvp_up_go_ext {X : Type} (f f' : term -> X) c : f (mvp_strip_up c) = f' (mvp_strip_up c) ->
  (fix go (b : term) : X := match b with tUp _ _ c => go c | _ => f b end) c =
  (fix go (b : term) : X := match b with tUp _ _ c => go c | _ => f' b end) c.
Proof. induction c; cbn [mvp_strip_up]; try (intros h; exact h). intros h. cbn. auto. Qed.

Section Off.
Context {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (hg : mvp_gsw = false).

Lemma mvp_occ_k_ix_off K g t : forall q, mvp_occ_k_ix Σ kn target md K g q t = mvp_occ_k Σ kn target md K g q t.
Proof.
  induction t as [t IH] using mvp_occ_ind_u. intros q.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | |]; try reflexivity.
  cbn [mvp_occ_k_ix mvp_occ_k]. rewrite (mvp_iocc_ix_off _ _ _ hg). destruct (_ && _); [|reflexivity].
  do 3 f_equal. f_equal. apply map_ext_in => a ha.
  destruct (IH _ _ _ eq_refl a ha) as [Pa [Pb [Pu Pg]]].
  rewrite (mvp_inner_occ_ixn_off _ _ a hg) (mvp_inner_occ_ixn_off _ _ (mvp_strip_up a) hg).
  destruct (mvp_inner_occ_h Σ kn a).
  - by rewrite Pa.
  - destruct a; try reflexivity.
    all: first [ rewrite (Pb _ _ _ _ _ _ eq_refl); destruct (_ && _); [reflexivity|]; by rewrite hg
               | destruct mvp_lsw; [|reflexivity]; destruct (mvp_inner_occ_h Σ kn _); [|reflexivity];
                 by erewrite (mvp_up_go_ext (fun b => mvp_occ_k_ix Σ kn target md K g (0 + q) b) (fun b => mvp_occ_k Σ kn target md K g (0 + q) b)) ].
Qed.

Lemma mvp_fold_ext_in {A B : Type} (f f' : A -> B -> A) l acc :
  (forall acc0 b, In b l -> f acc0 b = f' acc0 b) -> fold_left f l acc = fold_left f' l acc.
Proof.
  revert acc; induction l as [|b l IHl]; intros acc h; [reflexivity|].
  cbn. rewrite (h acc b (or_introl eq_refl)). apply IHl. intros ? ? hb. apply h. by right.
Qed.

Lemma mvp_visit_ix_off g t : forall acc q, mvp_visit_ix Σ kn target md acc g q t = mvp_visit Σ kn target md acc g q t.
Proof.
  induction t as [t IH] using mvp_occ_ind_u. intros acc q.
  destruct t as [| | | | | | | | | | ind u args| | | | | | | |]; try reflexivity.
  cbn [mvp_visit_ix mvp_visit]. rewrite (mvp_iocc_ix_off _ _ _ hg). destruct (_ && _); [|reflexivity].
  have ef : fold_left (fun acc a =>
        if mvp_inner_occ_h Σ kn a then mvp_visit_ix Σ kn target md acc g (0 + q) a
        else if mvp_inner_occ_ixn Σ kn a then mvp_visit_ix Σ kn target md acc g q a
        else match a with
          | tLambda _ _ _ _ _ b =>
            if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb Σ (S q) b then mvp_visit_ix Σ kn target md acc g (1 + q) b
            else if mvp_gsw then
              if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb Σ (S q) (mvp_strip_up b) then
                (fix go (c : term) : list mvp_key :=
                   match c with tUp _ _ c' => go c' | _ => mvp_visit_ix Σ kn target md acc g (1 + q) c end) b
              else acc
            else acc
          | tUp _ _ _ =>
            if mvp_lsw then
              if mvp_inner_occ_h Σ kn (mvp_strip_up a) || mvp_inner_occ_ixn Σ kn (mvp_strip_up a) then
                (fix go (b : term) : list mvp_key :=
                   match b with tUp _ _ c => go c | _ => mvp_visit_ix Σ kn target md acc g (0 + q) b end) a
              else acc
            else acc
          | _ => acc
          end) args acc =
    fold_left (fun acc a =>
        if mvp_inner_occ_h Σ kn a then mvp_visit Σ kn target md acc g (0 + q) a
        else match a with
          | tLambda _ _ _ _ _ b =>
            if mvp_lam_inner_occ_h Σ kn a && mvp_lam_capb Σ (S q) b then mvp_visit Σ kn target md acc g (1 + q) b
            else if mvp_gsw then
              if mvp_lam_up_inner_u Σ kn a && mvp_lam_capb Σ (S q) (mvp_strip_up b) then
                (fix go (c : term) : list mvp_key :=
                   match c with tUp _ _ c' => go c' | _ => mvp_visit Σ kn target md acc g (1 + q) c end) b
              else acc
            else acc
          | tUp _ _ _ =>
            if mvp_lsw then
              if mvp_inner_occ_h Σ kn (mvp_strip_up a) then
                (fix go (b : term) : list mvp_key :=
                   match b with tUp _ _ c => go c | _ => mvp_visit Σ kn target md acc g (0 + q) b end) a
              else acc
            else acc
          | _ => acc
          end) args acc.
  { apply mvp_fold_ext_in => acc0 a ha.
    destruct (IH _ _ _ eq_refl a ha) as [Pa [Pb [Pu Pg]]].
    rewrite (mvp_inner_occ_ixn_off _ _ a hg) (mvp_inner_occ_ixn_off _ _ (mvp_strip_up a) hg) orbF.
    destruct (mvp_inner_occ_h Σ kn a); [by rewrite Pa|].
    destruct a; try reflexivity.
    all: first [ rewrite (Pb _ _ _ _ _ _ eq_refl); destruct (_ && _); [reflexivity|]; by rewrite hg
               | destruct mvp_lsw; [|reflexivity]; destruct (mvp_inner_occ_h Σ kn _); [|reflexivity];
                 by erewrite (mvp_up_go_ext (fun b => mvp_visit_ix Σ kn target md acc0 g (0 + q) b) (fun b => mvp_visit Σ kn target md acc0 g (0 + q) b)) ]. }
  rewrite ef mvp_occ_k_ix_off. reflexivity.
Qed.

Lemma mvp_visit_arg_ix_off g q acc a : mvp_visit_arg_ix Σ kn target md g q acc a = mvp_visit_arg Σ kn target md g q acc a.
Proof.
  rewrite /mvp_visit_arg_ix /mvp_visit_arg (mvp_inner_occ_ixn_off _ _ a hg) (mvp_inner_occ_ixn_off _ _ (mvp_strip_up a) hg) orbF.
  destruct (mvp_inner_occ_h Σ kn a); [by rewrite mvp_visit_ix_off|]. destruct a; try reflexivity; by rewrite ?mvp_visit_ix_off.
Qed.

Lemma mvp_visit_args_ix_off acc g q t : mvp_visit_args_ix Σ kn target md acc g q t = mvp_visit_args Σ kn target md acc g q t.
Proof.
  destruct t; try reflexivity. cbn [mvp_visit_args_ix mvp_visit_args]. rewrite (mvp_iocc_ix_off _ _ _ hg).
  destruct (_ && _); [|reflexivity]. apply mvp_fold_ext_in => ? ? _. apply mvp_visit_arg_ix_off.
Qed.

Lemma mvp_fields_visit_ix_off T : forall acc g q, mvp_fields_visit_ix Σ kn target md acc g q T = mvp_fields_visit Σ kn target md acc g q T.
Proof. induction T as [|d T IHT]; intros; [reflexivity|]. cbn. by rewrite mvp_visit_args_ix_off IHT. Qed.

Lemma mvp_first_occ_ix_from_off T : forall q, mvp_first_occ_ix_from Σ kn q T = q + mvp_first_occ Σ kn T.
Proof.
  induction T as [|d T IHT]; intros q; cbn; [lia|]. rewrite /mvp_genuine (mvp_iocc_ix_off _ _ _ hg).
  destruct (_ && _); [lia|]. rewrite IHT. lia.
Qed.

Lemma mvp_inner_keys_ix_off : mvp_inner_keys_ix Σ kn target md = mvp_inner_keys Σ kn target md.
Proof.
  rewrite /mvp_inner_keys_ix /mvp_inner_keys. apply mvp_fold_ext_in => acc b _. apply mvp_fold_ext_in => acc' c _.
  by rewrite /mvp_ctor_visit_ix /mvp_ctor_visit mvp_first_occ_ix_from_off mvp_fields_visit_ix_off.
Qed.

Lemma mvp_inner_view_ix_off q a : mvp_inner_view_ix Σ kn q a = mvp_inner_view Σ kn q a.
Proof.
  rewrite /mvp_inner_view_ix (mvp_inner_occ_ixn_off _ _ a hg) (mvp_inner_occ_ixn_off _ _ (mvp_strip_up a) hg).
  destruct (mvp_inner_view Σ kn q a); [reflexivity|]. by destruct a, mvp_lsw.
Qed.

Lemma mvp_arg_c_ix_off g q cs a : mvp_arg_c_ix Σ kn target md g q cs a = mvp_arg_c Σ kn target md g q cs a.
Proof.
  rewrite /mvp_arg_c_ix /mvp_arg_c mvp_inner_view_ix_off mvp_inner_keys_ix_off.
  destruct (mvp_inner_view Σ kn q a) as [[n t]|]; [|reflexivity].
  rewrite mvp_occ_k_ix_off (mvp_inner_occ_ixn_off _ _ t hg) app_nil_r. reflexivity.
Qed.

End Off.
