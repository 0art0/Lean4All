#!/usr/bin/env python3
"""Add the measured transform workers to a copy of the rewritten AST."""
import argparse
from pathlib import Path
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("ast", type=Path, help="Ast.ml after cache_term_hashes.exe")
path = parser.parse_args().ast
source = path.read_text()
before = source.index("let rec lift n k t0 =")
after = source.index('[@@@ocaml.text " val noccur_between', before)
original = source[before:after]
lift, rest = original.split('[@@@ocaml.text " val subst :', 1)
subst = rest[rest.index("let rec subst s k u ="):rest.index('[@@@ocaml.text " val subst1')]
closed = original[original.index("let rec closedn k "):]
helpers = """let transform_mode = Sys.getenv_opt "CSLIB_TRANSFORM"
let skip_closed_transforms = transform_mode = Some "skip"

let known_closed depth term =
  let cutoff = cached_summary term in
  cutoff >= 0 && cutoff <> max_int && cutoff <= depth

let cached_transform_depth current parameter depth term compute =
  let use table =
    let key = term, depth in
    match CachedTransformKeys.find_opt table key with
    | Some answer -> answer
    | None ->
        let answer = compute () in
        if CachedTransformKeys.length table < 100000 then
          CachedTransformKeys.replace table key answer;
        answer in
  match term with
  | Rocq_tRel _ | Rocq_tVar _ | Rocq_tSort _ | Rocq_tConst _ | Rocq_tInd _
    | Rocq_tConstruct _ | Rocq_tInt _ | Rocq_tFloat _ | Rocq_tString _
    | Rocq_tNat _ -> compute ()
  | _ ->
      match !current with
      | Some (same, table) when same == parameter -> use table
      | previous ->
          let table = CachedTransformKeys.create 16 in
          current := Some (parameter, table);
          Fun.protect ~finally:(fun () -> current := previous) (fun () -> use table)

"""

def worker(body, name, args, term):
    prefix = f"{name} {args}".rstrip()
    updated = body
    start = f"let rec {prefix} k {term} ="
    signature = f"let rec {name}_depth {' '.join(x for x in (args, 'depth', 'k', term) if x)} ="
    if not updated.startswith(start):
        raise ValueError(f"Unexpected extracted definition of {name}")
    updated = signature + updated[len(start):]
    choices = {"lift": "if skip_closed_transforms && known_closed depth t0 then t0\n  else ",
               "subst": "if skip_closed_transforms && known_closed depth u then u\n  else ",
               "closedn": "let cutoff = if skip_closed_transforms then cached_summary " + term + " else -1 in\n  if cutoff >= 0 && cutoff <> max_int then cutoff <= depth\n  else "}
    updated = updated.replace("  cached_transform ", "  " + choices[name] + "cached_transform_depth ", 1)
    updated = updated.replace(f" k {term}\n    (fun ()", f" depth {term}\n    (fun ()", 1)
    replacements = [
        (f"{prefix} (S k)", f"{name}_depth {args} (depth + 1) (S k)"),
        (f"{prefix} k'", f"{name}_depth {args} depth' k'"),
        (f"{prefix} k", f"{name}_depth {args} depth k"),
        (f"{prefix} (Nat.add (Datatypes.length b.bcontext) k)", f"{name}_depth {args} (depth + Stdlib.List.length b.bcontext) (Nat.add (Datatypes.length b.bcontext) k)"),
    ]
    for old, new in replacements:
        updated = updated.replace(old, new.replace("  ", " "))
    updated = re.sub(r"(let k' = Nat.add \(Datatypes\.length ([\w.]+)\) k in)", r"\1\n           let depth' = depth + Stdlib.List.length \2 in", updated)
    if name == "subst":
        updated = updated.replace("Some b -> lift k O b", "Some b -> lift_depth k 0 O b")
    if re.search(r"\b" + name + r"\b", updated):
        raise ValueError(f"Unrewritten recursive call in {name}")
    return updated

controls = original.replace("let subst1 t0 k u = subst [t0] k u", "")
parts = [worker(lift, "lift", "n", "t0"), worker(subst, "subst", "s", "u"),
         worker(closed, "closedn", "", "rocq4all_shared_input_0")]
dispatch = """
let lift =
  match transform_mode with
  | Some ("depth" | "skip") -> fun n k t -> lift_depth n (cached_depth_int 0 k) k t
  | _ -> lift
let subst =
  match transform_mode with
  | Some ("depth" | "skip") -> fun s k t -> subst_depth s (cached_depth_int 0 k) k t
  | _ -> subst
let subst1 t0 k u = subst [t0] k u
let closedn =
  match transform_mode with
  | Some ("depth" | "skip") -> fun k t -> closedn_depth (cached_depth_int 0 k) k t
  | _ -> closedn
"""
source = source[:before] + controls + helpers + "\n".join(parts) + dispatch + source[after:]
path.write_text(source)
