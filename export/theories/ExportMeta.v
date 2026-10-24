(* Distributed under the terms of the MIT license. *)
(** * The meta line, shared by both dialects

    Both the Lean dialect ([LeanFormat]) and the [rocq4all] dialect start
    with one meta line [{"meta":{...}}], an object with the single key
    [meta].  This file decodes it and looks up the members that decide
    the dialect: [format.version] and [format.dialect].  Lookups use
    [assoc], so the first occurrence of a duplicated key wins (as
    yojson's [List.assoc_opt] in the old OCaml importer; Lean's own JSON
    parser keeps the last one, which only matters for malformed input). *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Export Require Import ExportJson ExportJsonCodec.
Import ListNotations.
Local Open Scope bs_scope.

Definition jenc_meta (m : list (string * json)) : json := JObj [("meta", JObj m)].

Definition jdec_meta (j : json) : option (list (string * json)) :=
  match j with
  | JObj [(k, JObj m)] => if String.eqb k "meta" then Some m else None
  | _ => None
  end.

Lemma jdec_jenc_meta m : jdec_meta (jenc_meta m) = Some m.
Proof. reflexivity. Qed.

Lemma jdec_meta_inv j m : jdec_meta j = Some m -> j = jenc_meta m.
Proof.
  unfold jdec_meta.
  destruct j as [| | | | |[|[k v] [|]]]; try discriminate; [|now destruct v].
  destruct v; try discriminate.
  destruct (String.eqb k "meta") eqn:e; [|discriminate].
  apply string_eqb_spec in e. intros [= <-]. now subst.
Qed.

(** The [format] object of the meta members. *)
Definition meta_format (m : list (string * json)) : option (list (string * json)) :=
  match assoc "format" m with
  | Some (JObj fmt) => Some fmt
  | _ => None
  end.

(** [format.version], if it is a string. *)
Definition format_version (fmt : list (string * json)) : option string :=
  match assoc "version" fmt with
  | Some (JStr v) => Some v
  | _ => None
  end.

(** [format.dialect], present in [rocq4all] files only. *)
Definition format_dialect (fmt : list (string * json)) : option json := assoc "dialect" fmt.

(** Whether the meta members carry [format.dialect]: the [rocq4all]
    parser requires it, the Lean parser refuses it. *)
Definition meta_has_dialect (m : list (string * json)) : bool :=
  match meta_format m with
  | Some fmt =>
    match format_dialect fmt with
    | Some _ => true
    | None => false
    end
  | None => false
  end.
