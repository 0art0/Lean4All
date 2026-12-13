(* Distributed under the terms of the MIT license. *)
(** The whole-file reference of the compact Lean reader.

    [compact_reference] is [LeanStream.parse_resolve_lean] carrying, beside
    the pending resolution, the sharing skeletons of the expression lines
    ([LeanTranslate.skstate]) and the table of constant skeletons that the
    two-phase driver consumes.  Its result is the triple of the resolved
    declarations in source order, the mutual groups and the skeleton table;
    [None] is a parse or reference error.

    Skeletons are performance data only: the declarations and the groups
    are those of [parse_resolve_lean] ([compact_reference_resolve]), hence
    of [LeanImport.resolve_lean] on the parsed file
    ([compact_reference_spec]). *)
From Stdlib Require Import List.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Export Require Import ExportJson ExportMeta LeanAst LeanFormat LeanQuotient LeanTranslate
  LeanMutualTranslate LeanImport ImportUnified LeanStream.
Import ListNotations.
Local Open Scope ires_scope.
Set Default Goal Selector "!".

(** ** Skeletons along the lines *)

(** The skeleton table after a declaration line: [pending] is the resolution
    after that line and [sk] the skeletons of the expression lines before
    it.  A constant declaration that resolved gets an entry under its
    name. *)
Definition sk_record (pending : pending_state) (d : ldecl) (sk : skstate) (sks : sktable) : sktable :=
  match pending with
  | IOk (st, _) =>
    match rs_decls st, sk_decl sk d with
    | XDConst c :: _, Some k => KernameMap.add (name_key (xc_name c)) k sks
    | _, _ => sks
    end
  | _ => sks
  end.

(** One line: [pending] is the resolution after the line. *)
Definition sk_step (pending : pending_state) (l : lline) (sk : skstate) (sks : sktable) :
  skstate * sktable :=
  match l with
  | LExpr _ _ => (sk_line l sk, sks)
  | LDecl d => (sk, sk_record pending d sk sks)
  | _ => (sk, sks)
  end.

(** ** The reference *)

(** [LeanStream.parse_resolve_items] with the skeletons. *)
Fixpoint compact_items (ticks s : string) ws (pending : pending_state) (sk : skstate) (sks : sktable)
  {struct ticks} : option (pending_state * sktable) :=
  match skip_ws s with
  | String.EmptyString => Some (resolve_tail pending [], sks)
  | s => match ticks with
    | String.EmptyString => None
    | String.String _ ticks => match parse_line s with
      | None => None
      | Some (j, rest) => match jdec_line j with
        | None => None
        | Some l => match line_wf ws l with
          | None => None
          | Some ws =>
            let pending := resolve_next pending l in
            let '(sk, sks) := sk_step pending l sk sks in
            compact_items ticks rest ws pending sk sks
          end
        end
      end
    end
  end.

Definition compact_output : Type := list xdecl * list (list xind) * sktable.

(** The declarations in source order, the groups and the skeletons. *)
Definition compact_result (pending : pending_state) (sks : sktable) : ires compact_output :=
  match pending with
  | IOk (st, groups) => IOk (List.rev (rs_decls st), groups, sks)
  | IReject m => IReject m
  | IDecline m => IDecline m
  end.

Definition compact_reference (s : string) : option (ires compact_output) :=
  match parse_line s with
  | Some (j, rest) => match jdec_meta j with
    | Some m => if meta_wf m then
        match compact_items rest rest wf_init (IOk (rs_start m, [])) sk_init (KernameMap.empty _) with
        | Some (pending, sks) => Some (compact_result pending sks)
        | None => None
        end
      else None
    | None => None end
  | None => None end.

(** ** The bridge to [parse_resolve_lean] *)

Lemma compact_items_resolve ticks s ws pending sk sks :
  option_map fst (compact_items ticks s ws pending sk sks) = parse_resolve_items ticks s ws pending.
Proof.
  induction ticks as [|c ticks ih] in s, ws, pending, sk, sks |- *;
    cbn [compact_items parse_resolve_items]; destruct (skip_ws s) as [|b t]; try reflexivity.
  destruct (parse_line (String.String b t)) as [[j rest]|]; [|reflexivity].
  destruct (jdec_line j) as [l|]; [|reflexivity].
  destruct (line_wf ws l) as [ws'|]; [|reflexivity].
  cbv zeta. destruct (sk_step (resolve_next pending l) l sk sks) as [sk' sks']. apply ih.
Qed.

(** What the driver takes from a pending resolution, without skeletons. *)
Definition resolved_output (pending : pending_state) : ires (list xdecl * list (list xind)) :=
  match pending with
  | IOk (st, groups) => IOk (List.rev (rs_decls st), groups)
  | IReject m => IReject m
  | IDecline m => IDecline m
  end.

Definition drop_skeletons (r : ires compact_output) : ires (list xdecl * list (list xind)) :=
  match r with
  | IOk (ds, groups, _) => IOk (ds, groups)
  | IReject m => IReject m
  | IDecline m => IDecline m
  end.

Lemma drop_skeletons_result pending sks : drop_skeletons (compact_result pending sks) = resolved_output pending.
Proof. destruct pending as [[st groups]|m|m]; reflexivity. Qed.

(** Errors, rejections, declines, declarations and groups are those of
    [parse_resolve_lean]. *)
Theorem compact_reference_resolve s :
  option_map drop_skeletons (compact_reference s) = option_map resolved_output (parse_resolve_lean s).
Proof.
  unfold compact_reference, parse_resolve_lean.
  destruct (parse_line s) as [[j rest]|]; [|reflexivity].
  destruct (jdec_meta j) as [m|]; [|reflexivity].
  destruct (meta_wf m); [|reflexivity].
  rewrite <- (compact_items_resolve rest rest wf_init _ sk_init (KernameMap.empty _)).
  destruct (compact_items rest rest wf_init (IOk (rs_start m, [])) sk_init (KernameMap.empty _)) as [[pending sks]|];
    [|reflexivity].
  cbn [option_map fst]. now rewrite drop_skeletons_result.
Qed.

(** The same, against the parsed file. *)
Corollary compact_reference_spec s :
  option_map drop_skeletons (compact_reference s) =
  option_map (fun f => resolved_output (LeanImport.resolve_lean f)) (parse_lean s).
Proof.
  rewrite compact_reference_resolve, parse_resolve_lean_spec.
  destruct (parse_lean s); reflexivity.
Qed.

(** The pointwise readings. *)
Corollary compact_reference_none s : compact_reference s = None <-> parse_resolve_lean s = None.
Proof.
  pose proof (compact_reference_resolve s) as h.
  destruct (compact_reference s), (parse_resolve_lean s); cbn in h; split; intros e;
    first [reflexivity | discriminate].
Qed.

Corollary compact_reference_ok s ds groups sks :
  compact_reference s = Some (IOk (ds, groups, sks)) ->
  exists st, parse_resolve_lean s = Some (IOk (st, groups)) /\ ds = List.rev (rs_decls st).
Proof.
  intros e. pose proof (compact_reference_resolve s) as h. rewrite e in h.
  destruct (parse_resolve_lean s) as [[[st groups']|m|m]|]; cbn in h; try discriminate.
  injection h as -> ->. now exists st.
Qed.

Corollary compact_reference_reject s m :
  compact_reference s = Some (IReject m) <-> parse_resolve_lean s = Some (IReject m).
Proof.
  pose proof (compact_reference_resolve s) as h.
  destruct (compact_reference s) as [[[[ds groups] sks]|m1|m1]|],
    (parse_resolve_lean s) as [[[st groups']|m2|m2]|]; cbn in h; split; intros e;
    first [discriminate | injection h as h; injection e as e; subst; reflexivity].
Qed.

Corollary compact_reference_decline s m :
  compact_reference s = Some (IDecline m) <-> parse_resolve_lean s = Some (IDecline m).
Proof.
  pose proof (compact_reference_resolve s) as h.
  destruct (compact_reference s) as [[[[ds groups] sks]|m1|m1]|],
    (parse_resolve_lean s) as [[[st groups']|m2|m2]|]; cbn in h; split; intros e;
    first [discriminate | injection h as h; injection e as e; subst; reflexivity].
Qed.
