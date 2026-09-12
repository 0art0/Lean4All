#!/usr/bin/env python3
"""Report statements that are PROVED somewhere and still ASSUMED somewhere.

This development names its open obligations as

    Definition FooStatement {cf : checker_flags} (Σ : global_env_ext) : Type := ...

and consumers take them with [Context (hFoo : FooStatement Σ)].  When such a
statement is later proved, every consumer has to be changed to apply the proof.
Leaving the hypothesis behind is invisible to the compiler, and it makes a
closed result look conditional in its own printed type, which is how one reads
off what is finished.  This script finds those cases.

A pair (statement, assuming file) is ACTIONABLE only when the proof could
actually be used, that is when all of these hold:

  * some Theorem/Lemma/Corollary/Definition CONCLUDES at the statement;
  * that prover does not itself take an open statement as a hypothesis, so its
    proof is unconditional relative to this census;
  * the proving file is not downstream of the assuming file, so the assuming
    file may require it without closing a cycle.

Everything else is STRUCTURAL (the prover sits downstream of the statement, so
the assumption cannot be avoided where it stands) or CONDITIONAL (the proof
rests on statements that are themselves open).  Neither is a defect and neither
affects the exit code.

Usage:
    python3 checkclosure.py            # audit; exit 1 if anything is ACTIONABLE
    python3 checkclosure.py --all      # also list the explained pairs
    python3 checkclosure.py --names    # list every statement the script knows

Build order comes from pcuic/.Makefile.rocq.d, which coqdep generates, so run
`make pcuic` at least once first.  Without it the downstream test cannot be
made and every pair is reported as ACTIONABLE, which is the safe direction.
"""

import collections
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
THEORIES = [
    os.path.join(ROOT, "pcuic", "theories"),
    os.path.join(ROOT, "safechecker", "theories"),
]
DEPFILE = os.path.join(ROOT, "pcuic", ".Makefile.rocq.d")

OPENERS = {"(": ")", "[": "]", "{": "}"}
CLOSERS = {")": "(", "]": "[", "}": "{"}
IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9'.]*")


def strip_comments(text):
    """Remove (* ... *), so a name mentioned in prose is not taken for a use."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text[i:i + 2] == "(*":
            depth += 1
            i += 2
            continue
        if text[i:i + 2] == "*)" and depth:
            depth -= 1
            i += 2
            continue
        if not depth:
            out.append(text[i])
        i += 1
    return "".join(out)


def sentences(text):
    """Split into Rocq sentences: a '.' at bracket depth 0 followed by space."""
    depth, start = 0, 0
    for i, c in enumerate(text):
        if c in OPENERS:
            depth += 1
        elif c in CLOSERS:
            depth = max(0, depth - 1)
        elif c == "." and depth == 0:
            nxt = text[i + 1] if i + 1 < len(text) else "\n"
            if nxt.isspace():
                s = text[start:i].strip()
                if s:
                    yield s
                start = i + 1
    tail = text[start:].strip()
    if tail:
        yield tail


def split_top(s, sep):
    """Split on `sep` occurring at bracket depth 0."""
    parts, depth, last, i = [], 0, 0, 0
    while i < len(s):
        c = s[i]
        if c in OPENERS:
            depth += 1
        elif c in CLOSERS:
            depth = max(0, depth - 1)
        elif depth == 0 and s.startswith(sep, i):
            parts.append(s[last:i])
            i += len(sep)
            last = i
            continue
        i += 1
    parts.append(s[last:])
    return parts


def head_and_type(sentence):
    """(keyword, name, binders, type, body) for a declaration, else None."""
    m = re.match(r"(Theorem|Lemma|Corollary|Definition|Record|Let)\s+([A-Za-z_0-9']+)\b(.*)",
                 sentence, re.S)
    if not m:
        return None
    halves = split_top(m.group(3), ":=")
    body = ":=".join(halves[1:]) if len(halves) > 1 else ""
    parts = split_top(halves[0], ":")
    if len(parts) < 2:
        # `Definition X := forall ...`: no annotation, the body IS the type
        return m.group(1), m.group(2), halves[0], "", body
    return m.group(1), m.group(2), parts[0], ":".join(parts[1:]), body


def is_statement(kw, ty, body):
    """A Definition/Record that names a proposition-as-Type obligation."""
    if kw not in ("Definition", "Record"):
        return False
    if ty.strip() == "Type":
        return True
    if ty.strip():
        return False
    b = body.strip()
    return b.startswith("forall") or len(split_top(b, "->")) > 1


def conclusion(ty):
    """Head identifier of a type's conclusion, after forall and arrows."""
    t = ty.strip()
    while True:
        t = t.strip()
        if t.startswith("forall"):
            t = split_top(t[len("forall"):], ",", )[0] if False else \
                ",".join(split_top(t[len("forall"):], ",")[1:])
            continue
        arrows = split_top(t, "->")
        if len(arrows) > 1:
            t = arrows[-1]
            continue
        break
    t = t.strip().lstrip("@").strip()
    m = IDENT.match(t)
    if not m:
        return None
    return m.group(0).split(".")[-1]


def antecedents(ty):
    """Every top-level arrow component except the conclusion, forall-stripped."""
    t = ty.strip()
    out = []
    while True:
        t = t.strip()
        if t.startswith("forall"):
            t = ",".join(split_top(t[len("forall"):], ",")[1:])
            continue
        arrows = split_top(t, "->")
        if len(arrows) > 1:
            out.extend(arrows[:-1])
            t = arrows[-1]
            continue
        break
    return " ".join(out)


def mentions(text, names):
    out = set()
    for m in IDENT.finditer(text):
        n = m.group(0).split(".")[-1]
        if n in names:
            out.add(n)
    return out


def build_order():
    if not os.path.exists(DEPFILE):
        return None
    direct = collections.defaultdict(set)
    with open(DEPFILE, encoding="utf-8") as h:
        for line in h:
            if ".vo" not in line or ":" not in line:
                continue
            lhs, rhs = line.split(":", 1)
            targets = [t for t in lhs.split() if t.endswith(".vo")]
            if len(targets) != 1:
                continue
            for d in rhs.split():
                if d.endswith(".vo") and d != targets[0]:
                    direct[targets[0]].add(d)
    closure = {}
    for k in list(direct):
        seen, stack = set(), [k]
        while stack:
            for d in direct.get(stack.pop(), ()):
                if d not in seen:
                    seen.add(d)
                    stack.append(d)
        closure[k] = seen
    return closure


def vo_of(path):
    rel = os.path.relpath(path, os.path.join(ROOT, "pcuic"))
    return rel[:-2] + ".vo" if rel.endswith(".v") and not rel.startswith("..") else None


def main():
    src = {}
    for d in THEORIES:
        for f in glob.glob(os.path.join(d, "**", "*.v"), recursive=True):
            with open(f, encoding="utf-8") as h:
                src[f] = strip_comments(h.read())

    parsed = {f: list(sentences(t)) for f, t in src.items()}

    names = set()
    for f, sents in parsed.items():
        for s in sents:
            h = head_and_type(s)
            if h and is_statement(h[0], h[3], h[4]):
                names.add(h[1])

    if "--names" in sys.argv:
        for n in sorted(names):
            print(n)
        return 0

    # per file: hypothesis name -> the statement its Context binds it to
    hyp_stmt = collections.defaultdict(dict)
    for f, sents in parsed.items():
        for s in sents:
            if not s.startswith("Context"):
                continue
            for m in re.finditer(r"\(\s*([A-Za-z_0-9']+)\s*:([^()]*(?:\([^()]*\)[^()]*)*)\)",
                                 s[len("Context"):]):
                used = mentions(m.group(2), names)
                if used:
                    hyp_stmt[f][m.group(1)] = sorted(used)[0]

    # A section-local abbreviation for a DERIVED fact, [Let x : T := body] or
    # [Definition x : T := body], inherits whatever its body leans on.  Without
    # this a hypothesis that has been wired in, so that what used to be a
    # [Context] is now a [Let] applying the derivation to the statements the
    # derivation needs, would look unconditional to the census and every
    # consumer of the abbreviation would be reported as actionable.  Iterated to
    # a fixpoint, since one abbreviation may be defined from another.
    for _ in range(len(names) + 1):
        grew = False
        for f, sents in parsed.items():
            for s in sents:
                h = head_and_type(s)
                if not h or h[0] not in ("Definition", "Let"):
                    continue
                name, body = h[1], h[4]
                if not body.strip() or name in hyp_stmt[f]:
                    continue
                for w in set(IDENT.findall(body)):
                    w = w.split(".")[-1]
                    if w in hyp_stmt[f]:
                        hyp_stmt[f][name] = hyp_stmt[f][w]
                        grew = True
                        break
        if not grew:
            break

    proved = collections.defaultdict(list)
    assumed = collections.defaultdict(list)
    for f, sents in parsed.items():
        for i, s in enumerate(sents):
            if s.startswith("Context"):
                body = s[len("Context"):]
                for n in mentions(body, names):
                    if re.search(r":\s*(?:@)?(?:[A-Za-z_0-9']+\.)?%s\b" % re.escape(n), body):
                        assumed[n].append(f)
                continue
            h = head_and_type(s)
            if not h or h[0] == "Record":
                continue
            _, lemma, binders, ty, body = h
            if conclusion(ty if ty.strip() else body) != lemma and \
               conclusion(ty if ty.strip() else body) in names:
                # what the prover leans on: binders, the type's antecedents, and
                # either its `Proof using` clause or, for a Definition, its body
                # an UNCONDITIONAL proof takes nothing: no antecedents in its
                # type and no explicit binder.  A side condition that is not a
                # named statement still makes the proof conditional, which is
                # why the test is "takes nothing" and not "takes no statement".
                leans = binders + " " + antecedents(ty)
                if antecedents(ty).strip() or re.search(r"\(", binders):
                    leans += " __takes_something__"
                nxt = sents[i + 1] if i + 1 < len(sents) else ""
                if nxt.startswith("Proof using"):
                    for w in nxt[len("Proof using"):].split():
                        if w in hyp_stmt[f]:
                            leans += " " + hyp_stmt[f][w]
                elif body.strip():
                    for w in set(IDENT.findall(body)):
                        if w in hyp_stmt[f]:
                            leans += " " + hyp_stmt[f][w]
                proved[conclusion(ty if ty.strip() else body)].append((f, lemma, leans))

    closure = build_order()
    if closure is None:
        print("note: %s is missing; run `make pcuic` first.  Build order is "
              "unknown, so every pair is reported as ACTIONABLE." % DEPFILE)

    actionable, structural, conditional = [], [], []
    for n in sorted(set(proved) & set(assumed)):
        for af in sorted(set(assumed[n])):
            verdicts = []
            for (pf, lemma, leans) in proved[n]:
                deps = sorted(mentions(leans, names) - {n})
                if "__takes_something__" in leans and not deps:
                    deps = ["a side condition of its own"]
                if deps:
                    verdicts.append(("conditional", pf, lemma, deps))
                    continue
                a_vo, p_vo = vo_of(af), vo_of(pf)
                if closure is not None and a_vo and p_vo and a_vo in closure.get(p_vo, set()):
                    verdicts.append(("structural", pf, lemma, None))
                    continue
                verdicts.append(("actionable", pf, lemma, None))
            # one usable proof is enough to make the assumption avoidable
            act = [v for v in verdicts if v[0] == "actionable"]
            if act:
                actionable.append((n, af, act[0][1], act[0][2]))
            elif any(v[0] == "structural" for v in verdicts):
                v = next(v for v in verdicts if v[0] == "structural")
                structural.append((n, af, v[1], v[2]))
            else:
                v = verdicts[0]
                conditional.append((n, af, v[1], v[2], v[3]))

    def rel(p):
        return os.path.relpath(p, ROOT)

    if "--all" in sys.argv:
        print("STRUCTURAL (the prover sits downstream of the statement):")
        for n, af, pf, lemma in structural:
            print("  %-30s assumed in %-44s proved in %s as %s"
                  % (n, rel(af), rel(pf), lemma))
        print("\nCONDITIONAL (the proof rests on open statements):")
        for n, af, pf, lemma, deps in conditional:
            print("  %-30s assumed in %-44s %s rests on %s"
                  % (n, rel(af), lemma, ", ".join(deps)))
        print()

    if not actionable:
        print("No statement is both provable here and still assumed.")
        print("(%d structural, %d conditional; pass --all to list them.)"
              % (len(structural), len(conditional)))
        return 0

    print("ACTIONABLE: these files assume a statement this tree already proves.")
    print("Apply the proof and delete the hypothesis.\n")
    for n, af, pf, lemma in actionable:
        print("  %s" % n)
        print("      assumed in %s" % rel(af))
        print("      proved in  %s, as %s" % (rel(pf), lemma))
    return 1


if __name__ == "__main__":
    sys.exit(main())
