"""Install per-call DAG traversal tables in the native extraction."""
from pathlib import Path
import re


def memoize(folder, module, function, arguments, depth=False):
    path = folder / (module + ".ml")
    src = path.read_text()
    signature = f"let rec {function} {arguments} =\n  function"
    if src.count(signature) != 1:
        raise ValueError(f"{module}.{function} signature changed")
    start = src.index(signature)
    end = src.index("[@@@ocaml.text", start)
    # The other arguments are fixed during the traversal. Comparing terms by
    # identity is sufficient. Hash collisions must still check both key fields.
    if depth:
        key_type = "Ast.term * Datatypes.nat"
        equal = "(a,i) (b,j) = a == b && i = j"
        hash_key = "(term,_)"
        key = "term,k"
    else:
        key_type = "Ast.term"
        equal = "a b = a == b"
        hash_key = "term"
        key = "term"
    table = "Memo_" + function
    body = src[start+len(signature):end].rstrip()
    # Verify the invariant arguments at every call, including partial
    # applications under map. Reject changes to the extraction shape.
    pattern = (r"kn ninds (?:k|\(S k\)|\(add \((?:Datatypes\.)?length [^\n]+?\) k\)) u"
               if depth else arguments)
    calls = re.findall(r"\b" + function + " " + pattern + r"\b", " ".join(body.split()))
    if body.count(function) != len(calls):
        raise ValueError(f"review recursive calls to {function}")
    replacement = f"""module {table} = Stdlib.Hashtbl.Make (struct
  type t = {key_type}
  let equal {equal}
  let hash {hash_key} = Ast.cached_hash term
end)
let {function} {arguments} root =
  let memo = {table}.create 32 in
  let rec {function} {arguments} term =
    let key = {key} in
    match {table}.find_opt memo key with
    | Some answer -> answer
    | None ->
        let answer = match term with{body} in
        {table}.add memo key answer;
        answer
  in {function} {arguments} root
"""
    path.write_text(src[:start] + replacement + src[end:])


# Reuse each physical subterm's result for a single traversal. The environment
# and universe instance are fixed inside the generated local recursion.
def share_traversal(folder, module, name, params, term):
    path = folder / (module + ".ml")
    source = path.read_text()
    arguments = r"\s+".join([name, *params.split()])
    header = re.search(r"let rec " + arguments + r"\s+" + term + r"\s*=", source)
    if not header:
        raise SystemExit(f"Cannot find extracted {name}")
    end = source.index("[@@@ocaml.text", header.end())
    body, count = re.subn(r"\b" + arguments + r"\b", "visit", source[header.end():end])
    if not count or name in body:
        raise SystemExit(f"Unexpected recursion in {name}")
    prefix = "" if module == "Ast" else "Ast."
    replacement = f"""
let {name} {params} root =
  let module Memo = Hashtbl.Make (struct
    type t = {prefix}term
    let equal a b = a == b
    let hash = {prefix}cached_hash
  end) in
  let cache = Memo.create 32 in
  let rec visit node =
    match Memo.find_opt cache node with
    | Some result -> result
    | None ->
        let result = compute node in
        Memo.add cache node result;
        result
  and compute {term} ={body}
  in
  visit root
"""
    path.write_text(source[:header.start()] + replacement + source[end:])


def install(folder):
    share_traversal(folder, "TemplateDirectDeclarationCheck", "direct_cast_view_delta",
                    "declarations signature_backend valid_instance", "raw")
    share_traversal(folder, "TemplateContract", "term_forall", "p", "t")
    share_traversal(folder, "Ast", "subst_instance_constr", "u", "c")

    memoize(folder, "DefinitionHeights", "term_dependency_height", "lookup")
    memoize(folder, "PCUICToTemplateOccurrence", "template_no_ind_occ", "kn")
    memoize(folder, "PCUICToTemplate", "abstract_inductive_block", "kn ninds k u", True)
    memoize(folder, "TemplateIndCheck", "name_inductive_block", "kn ninds k u", True)


def replace_once(src, before, after):
    if src.count(before) != 1:
        raise ValueError(f"review native extraction site {before!r}")
    return src.replace(before, after)


def install_annotation(folder):
    path = folder / "LeanTranslate.ml"
    src = path.read_text()
    start = src.index("let rec amemo g k cs ctx t0 a =")
    end = src.index("[@@@ocaml.text", start)
    body = src[start:end]
    body = replace_once(body, "let rec amemo g k cs ctx t0 a =", '''let fast_amemo globals skeleton stamp context term state =
  let cache = Fast_annotation.create () in
  let rec amemo g k cs ctx t0 a =
  if Fast_annotation.unchanged cache t0 then mret (t0, a) else''')
    # The outer identity check subsumes the two original tree walks.
    if body.count("if annotation_fixed t0") != 2:
        raise ValueError("review annotation shortcut")
    body = re.sub(r"if annotation_fixed t0\s+then mret \(t0, a\)\s+else\s+", "", body)
    body = replace_once(body, "       | None ->\n           mbind", '''       | None ->
           let key = Fast_annotation.key cache ctx t0 in
           match Fast_annotation.find cache key with
           | Some result -> am_ret cs s result a
           | None -> mbind''')
    body = replace_once(body, "let (t', a0) = pat in am_ret cs s t' a0))", '''let (t', a0) = pat in
                Fast_annotation.add cache key t';
                am_ret cs s t' a0))
  in amemo globals skeleton stamp context term state''')
    src = replace_once(src, "amemo st0.st_globals kt", "fast_amemo st0.st_globals kt")
    path.write_text(src[:end] + body + src[end:])

    path = folder / "template_first.ml"
    src = replace_once(path.read_text(),
                       "Driver.template_first_translate program state declaration",
                       "Fast_translation.translate program state declaration")
    path.write_text(src)


def install_translation(folder):
    # Reuse the generated recursive cases for all non-application nodes.
    # The new entry point owns its memo. Keep the public tmemo and its
    # persistent result available for callers that retain old states.
    here = Path(__file__).resolve().parent
    ast = folder / "Ast.ml"
    src = ast.read_text()
    start = src.index("let cached_recent_nodes =")
    end = src.index("let cached_Rocq_tRel ", start)
    if "CachedExactTerms.find_opt" not in src[start:end]:
        raise ValueError("review extracted term interning")
    ast.write_text(src[:start] + (here / "fast_intern.ml.inc").read_text() + src[end:])

    path = folder / "LeanTranslate.ml"
    src = replace_once(path.read_text(), "let name_key_shared = Lean_name_key_cache.share",
                       "let name_key_shared = Fast_names.share")
    for name, recursive in (("kn_shared", "false"), ("kn_rec_shared", "true")):
        start = src.index(f"let {name} n mask =")
        end = src.index("[@@@ocaml.text", start)
        if src[start:end].count("(name_key n)") != 1:
            raise ValueError(f"review name rendering in {name}")
        src = src[:end] + f"let {name} = Fast_names.kernel_key {recursive} {name}\n" + src[end:]
    start = src.index("let rec tmemo st env m e k =")
    end = src.index("type amstate =", start)
    body = src[start:end]
    body = replace_once(body, "let rec tmemo", "  and tmemo")
    body = replace_once(body, "StampMemo.find s m", "SpineKeys.find_opt values s")
    body = replace_once(body, "Some p -> mret ((p, st), m)",
                        "Some p -> mret ((Lazy.force p, st), m)")
    start = body.index("                     mbind (tmemo st env m x kx)")
    end = body.index("                 | SkBind", start)
    if "store (app f0 [x0]) (tk_app_kids f0 kf0 kx0)" not in body[start:end]:
        raise ValueError("review extracted application translation")
    body = body[:start] + "                     collect st env m s x kx f kf []\n" + body[end:]
    entry = "let translate_annotated_sk st env e k ="
    src = replace_once(src, entry, (here / "fast_spine.ml.inc").read_text() + body +
                       "  in tmemo st env () e k\n" + entry)
    src = replace_once(src, "tmemo st env StampMemo.empty e k", "tmemo_spine st env e k")
    src = replace_once(src, "  let cache = Fast_annotation.create () in", """  let cache = Fast_annotation.create () in
  let module Answers = Fast_annotation.Annotations in
  let answers = Answers.create 16 in
  let am_find cs s _ = Answers.find_opt answers (cs,s) in
  let am_ret cs s t state =
    match am_find cs s state with
    | Some previous -> mret (previous,state)
    | None -> Answers.add answers (cs,s) t; mret (t,state)
  in""")
    path.write_text(src)

    path = folder / "template_first.ml"
    src = replace_once(path.read_text(), "let translate ?on_declaration",
                       "let translate_unscoped ?on_declaration")
    path.write_text(replace_once(src, "let import_lean started (declarations, groups, skeletons) =", """let translate ?on_declaration started declarations groups skeletons =
  Fast_names.with_scope (fun () ->
    translate_unscoped ?on_declaration started declarations groups skeletons)
let import_lean started (declarations, groups, skeletons) ="""))


def install_expansion(folder):
    # The reference visits the term once for every local definition.
    # Cache expansions only while translating one source declaration.
    path = folder / "LeanTranslate.ml"
    src = path.read_text()
    start = src.index("let rec unfold_local_definitions ctx k t0 =")
    end = src.index("[@@@ocaml.text", start)
    ref = src[start:end]
    if ref.count("unfold_local_definitions") != 2 or "subst [lift0 (S O) body]" not in ref:
        raise ValueError("review local definition substitution")
    impl = Path(__file__).with_name("fast_expansion.ml.inc").read_text()
    path.write_text(src[:start] + ref.replace("unfold_local_definitions",
                    "unfold_local_definitions_reference") + impl + src[end:])
    with path.with_suffix(".mli").open("a") as out:
        out.write("""
val with_expansion : (unit -> 'a) -> 'a
val unfold_local_definitions_reference : Env.context -> nat -> term -> term
""")


def install_projection(folder):
    # Keep the original name validation, inference and projection requests.
    # Thread the same skeleton memo through receiver and argument annotations.
    path = folder / "LeanMutualTranslate.ml"
    src = path.read_text()
    start = src.index("let mutual_annotate_projection groups g ctx encoded c rest =")
    end = src.index("[@@@ocaml.text", start)
    body = src[start:end]
    for before, after in [
        ("mutual_annotate_projection groups g ctx encoded c rest",
         "annotate_with_skeleton groups g ctx encoded receiver arguments"),
        ("mbind (annotate g ctx c)", "mbind (receiver ())"),
        ("(fun c0 ->", "(fun (c0, state) ->"),
        ("mbind (mmap (annotate g ctx) rest)", "mbind (arguments state)"),
        ("(fun rest0 ->", "(fun (rest0, state) ->"),
        ("mret (app p rest0)", "mret (app p rest0, state)"),
    ]:
        body = replace_once(body, before, after)
    path.write_text(src[:start] + body + src[start:])
    with path.with_suffix(".mli").open("a") as out:
        out.write("\nval annotate_with_skeleton : xind list list -> projection_worker\n")

    path = folder / "LeanTranslate.ml"
    signature = """
type projection_worker = genv -> Env.context -> Byte_string.t ->
  (unit -> (call, cret, (term * amstate) ires) orec) ->
  (amstate -> (call, cret, (term list * amstate) ires) orec) ->
  (call, cret, (term * amstate) ires) orec
"""
    with path.with_suffix(".mli").open("a") as out:
        out.write(signature + "val with_projection : projection_worker -> (unit -> 'a) -> 'a\n")
    src = path.read_text()
    start = src.index("let fast_amemo ")
    end = src.index("in amemo globals skeleton stamp context term state", start)
    body = replace_once(src[start:end], """| Rocq_tVar _ ->
                          mbind (annotate g ctx t0) (fun t' -> mret (t', a))""",
                       """| Rocq_tVar (_, _, encoded) ->
                          (match !projection, xs, ks with
                           | Some run, c :: args, _ :: kc :: kargs ->
                               run g ctx encoded
                                 (fun () -> amemo g kc cs ctx c a)
                                 (fun state -> am_list g (amemo g) cs ctx kargs args state)
                           | _ -> mbind (annotate g ctx t0) (fun t' -> mret (t', a)))""")
    path.write_text(src[:start] + signature + """
let projection : projection_worker option ref = ref None
let with_projection worker run =
  let previous = !projection in
  projection := Some worker;
  Fun.protect ~finally:(fun () -> projection := previous) run
""" + body + src[end:])
    path = folder / "template_first.ml"
    call = "translate_unscoped ?on_declaration started declarations groups skeletons"
    path.write_text(replace_once(path.read_text(), call,
        "with_projection (LeanMutualTranslate.annotate_with_skeleton groups) (fun () ->\n      " + call + ")"))


if __name__ == "__main__":
    install(Path.cwd())
    install_annotation(Path.cwd())
    install_translation(Path.cwd())
    install_expansion(Path.cwd())
    install_projection(Path.cwd())
