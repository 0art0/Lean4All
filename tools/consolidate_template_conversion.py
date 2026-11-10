#!/usr/bin/env python3
"""Consolidate the direct Template checker's proof files.

Every safechecker file named TemplateConversion*.v other than the three
algorithm files (TemplateConversion, TemplateConversionPartial,
TemplateConversionTwoContexts) is placed in one of a few group files.  Each
original file becomes a module of the same name inside its group file, so the
names it defines, its local notations, scopes and imports, and qualified
references such as TemplateConversionX.foo behave as before.  The libraries a
module requires are required just before it, outside the module, so that a
library is loaded no earlier than the first module that needed it (loading a
library can have global effects, such as rocq-partial's implicit arguments
for existT); inside each module, the original Require Import / Require Export
statements become Import / Export statements in their original positions.  A
group file exports all its modules at the end.

Groups are computed from the import graph: files are classified into families
(verdict proofs, rank and termination proofs, partial-checker proofs,
two-context proofs, and the tests of each), visited in dependency order, and
packed into groups of at most CAP lines such that the graph between groups
stays acyclic; small groups are then merged into neighbours when that keeps it
acyclic.  The result is deterministic, so the script can be re-run after
merging a branch that still has the separate files.

Usage: tools/consolidate_template_conversion.py [--dry-run]
"""
import collections, glob, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
THEORIES_ROOT = os.path.join(ROOT, 'safechecker', 'theories')
THEORIES = os.path.join(THEORIES_ROOT, 'template-cumulativity-checker')
PROJECT = os.path.join(ROOT, 'safechecker', '_RocqProject.in')
P = 'TemplateConversion'
KEEP = {P, P + 'Partial', P + 'TwoContexts'}
CAP = 3600
LICENSE = '(* Distributed under the terms of the MIT license. *)'

# Group names, keyed by a member that identifies the group.
NAMES = [
    ('Translation', 'Foundations', 'translation, contexts, environment, inference, head reduction, matches and the comparison\'s correctness'),
    ('Simulation', 'Simulations', 'telescopes, projections, spines, syntactic comparison and the simulation of evaluation'),
    ('Positive', 'Agreements', 'acceptance and agreement of comparisons: matches, singletons, recursive blocks, neutrals'),
    ('Completeness', 'Verdicts', 'worker and term agreement, weak-head simulation and the verdict theorems of the fuelled checker'),
    ('Rank', 'HeadRanks', 'the certificate rank, head orders and reader plans'),
    ('RankProgress', 'ComparisonRanks', 'ranked progress of readers, sorts, singletons, applications and comparisons'),
    ('TypeOrigins', 'Origins', 'type origins and the two-context order and graph'),
    ('PartialOrder', 'PartialProofs', 'the partial checker\'s order, graph, simulation and progress'),
    ('PrincipalOrder', 'PrincipalReaders', 'principal sources, readers and eta, and the partial joint induction'),
    ('TwoContextsNeutral', 'SplitNeutrals', 'the two-context checker: neutrals, readers, spines and applications'),
    ('TwoContextsTypeValues', 'SplitTypes', 'the two-context checker: blocks, constructors, types and records'),
    ('TwoContextsCases', 'SplitValues', 'the two-context checker: cases, recursive blocks, values and eta'),
    ('TwoContextsTotal', 'SplitTotality', 'the two-context checker\'s coverage, joint induction and totality'),
    ('Tests', 'DirectTests', 'tests of the fuelled direct checker'),
    ('PartialTests', 'PartialTestSuite', 'tests of the partial checker'),
    ('TwoContextsTests', 'SplitTests', 'tests of the two-context checker'),
]

def statements(text):
    """Yield (start, end, from_prefix, kind, names) for every Require."""
    for m in re.finditer(r'(?:From\s+([\w.]+)\s+)?\bRequire\b', text):
        rest = text[m.end():]
        e = re.search(r'\.(\s|$)', rest)
        body = rest[:e.start()].split()
        kind = None
        if body and body[0] in ('Import', 'Export'):
            kind = body[0]; body = body[1:]
        yield m.start(), m.end() + e.start() + 1, m.group(1), kind, body

def family(n):
    r = n[len(P):]
    if 'Tests' in r:
        return 'TwoContextsTests' if r.startswith('TwoContexts') else ('PartialTests' if r.startswith('Partial') else 'Tests')
    if r.startswith('TwoContexts'): return 'TwoContexts'
    if r.startswith('Partial'): return 'Partial'
    term = {'Rank', 'RankProgress', 'HeadOrder', 'ReaderOrder', 'ReaderPlan', 'ReaderProgress', 'OriginPrefixes',
            'TypeOrigins', 'CertifiedReader', 'ErasedHeadOrder', 'ContextOrder', 'CertificateRenameSize',
            'QueryResidual', 'TypeHeadShape', 'LiteralReader', 'ContextualJoint'}
    if r in term or r.endswith('Progress') or r.startswith('Principal'): return 'Termination'
    return 'Verdict'

def compute_groups(texts):
    names = sorted(texts); S = set(names)
    deps = {n: {w for *_, ws in statements(texts[n]) for w in ws if w in S and w != n} for n in names}
    size = {n: texts[n].count('\n') for n in names}
    order, seen = [], set()
    def visit(n):
        if n in seen: return
        seen.add(n)
        for d in sorted(deps[n]): visit(d)
        order.append(n)
    for n in names: visit(n)
    group, members, fam, gsize = {}, collections.defaultdict(list), {}, collections.Counter()
    gdeps = collections.defaultdict(set)
    def reach(a, b):
        st, vis = [a], set()
        while st:
            x = st.pop()
            if x == b: return True
            if x in vis: continue
            vis.add(x); st.extend(gdeps[x])
        return False
    famgroups, gid = collections.defaultdict(list), 0
    for n in order:
        f = 'keep:' + n if n in KEEP else family(n)
        cap = 10**9 if 'Tests' in f else CAP
        chosen = None
        if not f.startswith('keep'):
            for g in sorted(famgroups[f], key=lambda g: -gsize[g]):
                if gsize[g] + size[n] > cap: continue
                if all(group[d] == g or not reach(group[d], g) for d in deps[n]): chosen = g; break
        if chosen is None:
            gid += 1; chosen = gid; fam[chosen] = f; famgroups[f].append(chosen)
        group[n] = chosen; members[chosen].append(n); gsize[chosen] += size[n]
        for d in deps[n]:
            if group[d] != chosen: gdeps[chosen].add(group[d])
    def recompute():
        gdeps.clear()
        for n in names:
            for d in deps[n]:
                if group[d] != group[n]: gdeps[group[n]].add(group[d])
    def via_other(a, b):
        return any(x != b and reach(x, b) for x in gdeps[a])
    recompute()
    changed = True
    while changed:
        changed = False
        for g in sorted(members, key=lambda g: gsize[g]):
            if fam[g].startswith('keep') or gsize[g] >= 900: continue
            tests = lambda f: 'Tests' in f
            cands = [h for h in members if h != g and not fam[h].startswith('keep') and tests(fam[h]) == tests(fam[g])]
            for h in sorted(cands, key=lambda h: (fam[h] != fam[g], gsize[h])):
                if via_other(g, h) or via_other(h, g): continue
                for n in members[g]: group[n] = h
                members[h].extend(members[g]); gsize[h] += gsize[g]; del members[g]
                recompute(); changed = True; break
            if changed: break
    pos = {n: i for i, n in enumerate(order)}
    result = {}
    for g, ms in members.items():
        ms.sort(key=lambda n: pos[n])
        if len(ms) == 1 and ms[0] in KEEP:
            result[ms[0]] = (ms, None); continue
        label = next(((nm, desc) for anchor, nm, desc in NAMES if P + anchor in ms), None)
        if label is None:
            label = ('Group%d' % g, 'proofs of the direct checker')
        result[P + label[0]] = (ms, label[1])
    # group order: topological over groups
    gname = {n: name for name, (ms, _) in result.items() for n in ms}
    gd = collections.defaultdict(set)
    for n in names:
        for d in deps[n]:
            if gname[d] != gname[n]: gd[gname[n]].add(gname[d])
    gorder, seen = [], set()
    def gvisit(x):
        if x in seen: return
        seen.add(x)
        for y in sorted(gd[x]): gvisit(y)
        gorder.append(x)
    for x in sorted(result): gvisit(x)
    return result, gname, gorder

def partial_loaders(texts):
    """The safechecker files whose original dependency closure loads
    Partial.Util, which makes both arguments of existT implicit."""
    sources = dict(texts)
    for f in glob.glob(os.path.join(THEORIES_ROOT, '**', '*.v'), recursive=True):
        sources.setdefault(os.path.basename(f)[:-2], open(f).read())
    memo = {}
    def loads(n, stack=()):
        if n in memo: return memo[n]
        if n in stack or n not in sources: return False
        result = False
        for _, _, frm, _, ws in statements(sources[n]):
            if frm and frm.startswith('Partial'): result = True
            for w in ws:
                if w in sources and loads(w, stack + (n,)): result = True
        memo[n] = result
        return result
    return {n for n in sources if loads(n)}

def qualify(text, here, gname):
    """Prefix qualified references TemplateConversionX.y to a module merged
    into another group with that group's name: a module of a library that is
    loaded but not imported is only reachable through the library's name."""
    def sub(m):
        n = m.group(1)
        g = gname.get(n)
        if g is None or n in KEEP or g == here or m.group(0).startswith(g + '.'):
            return m.group(0)
        return g + '.' + m.group(0)
    return re.sub(r'(?<![\w.])(' + P + r'\w*)\.(?!v\b)(?=[A-Za-z_])', sub, text)

EXISTT_PARTIAL = 'Arguments existT {A P}.'
EXISTT_DEFAULT = 'Arguments existT [A]%_type_scope P%_function_scope x _.'

def render(name, ms, desc, texts, gname, loaders):
    seenreq = set()
    modules = []
    for n in ms:
        hoisted = []
        t = texts[n]
        out, last = [], 0
        for s, e, frm, kind, ws in statements(t):
            out.append(t[last:s]); last = e
            imports = []
            for w in ws:
                if w in gname and w not in KEEP:
                    g = gname[w]
                    if g != name:
                        key = ('MetaRocq.SafeChecker', g)
                        if key not in seenreq: seenreq.add(key); hoisted.append(key)
                        imports.append(g + '.' + w)
                    else:
                        imports.append(w)
                else:
                    key = (frm, w)
                    if key not in seenreq: seenreq.add(key); hoisted.append(key)
                    imports.append(w)
            out.append('%s %s.' % (kind, ' '.join(imports)) if kind else '')
        out.append(t[last:])
        body = qualify(''.join(out), name, gname)
        body = body.replace(LICENSE, '').strip('\n')
        byfrom = collections.OrderedDict()
        for frm, w in hoisted: byfrom.setdefault(frm, []).append(w)
        reqs = ''.join(('From %s Require %s.\n' % (frm, ' '.join(ws))) if frm else 'Require %s.\n' % ' '.join(ws)
                       for frm, ws in byfrom.items())
        # loading a group file can load rocq-partial where the original file
        # did not; restore the implicit arguments of existT the file had
        existt = EXISTT_PARTIAL if n in loaders else EXISTT_DEFAULT
        modules.append('(** * [%s] *)\n%sModule %s.\n%s\n%s\nEnd %s.\n' % (n, reqs, n, existt, body, n))
    lines = [LICENSE,
             '(** %s.\n\n    This file gathers the following modules, each of which was a file of\n    its own; [tools/consolidate_template_conversion.py] produced it. *)' % desc[0].upper() + desc[1:] if desc else '']
    lines[1] = '(** %s%s.\n\n    Each module below was a file of its own; the file was produced by\n    [tools/consolidate_template_conversion.py]. *)' % (desc[0].upper(), desc[1:])
    lines.append('')
    lines.extend(modules)
    lines.append('Export %s.\n' % ' '.join(ms))
    return '\n'.join(lines)

def main():
    dry = '--dry-run' in sys.argv
    os.chdir(THEORIES)
    texts = {f[:-2]: open(f).read() for f in glob.glob(P + '*.v')}
    result, gname, gorder = compute_groups(texts)
    loaders = partial_loaders(texts)
    for name in gorder:
        ms, desc = result[name]
        print('%-40s %3d modules' % (name, len(ms)))
    if dry: return
    # write group files, delete merged originals
    for name in gorder:
        ms, desc = result[name]
        if desc is None: continue
        content = render(name, ms, desc, texts, gname, loaders)
        for n in ms:
            if os.path.exists(n + '.v'): os.remove(n + '.v')
            for ext in ('.vo', '.vos', '.vok', '.glob'):
                if os.path.exists(n + ext): os.remove(n + ext)
            aux = '.%s.aux' % n
            if os.path.exists(aux): os.remove(aux)
        open(name + '.v', 'w').write(content)
    # rewrite Requires of merged modules in every other file of the repository
    merged = {n: g for n, g in gname.items() if n not in KEEP}
    for path in glob.glob(os.path.join(ROOT, '**', '*.v'), recursive=True):
        base = os.path.basename(path)[:-2]
        if base in result and result[base][1] is not None: continue
        t = open(path).read()
        if not any(n in t for n in merged): continue
        out, last = [], 0
        for s, e, frm, kind, ws in statements(t):
            if not any(w in merged for w in ws): continue
            new, seen = [], set()
            for w in ws:
                w2 = merged.get(w, w)
                if w2 not in seen: seen.add(w2); new.append(w2)
            out.append(t[last:s])
            out.append('%sRequire %s%s.' % ('From %s ' % frm if frm else '', kind + ' ' if kind else '', ' '.join(new)))
            last = e
        out.append(t[last:])
        open(path, 'w').write(qualify(''.join(out), None, merged))
    # project file: replace the merged entries by the group files, at the first member's position
    lines = open(PROJECT).read().split('\n')
    placed, outl = set(), []
    for l in lines:
        m = re.match(r'theories/template-cumulativity-checker/(\w+)\.v$', l.strip())
        if m and m.group(1) in merged:
            g = merged[m.group(1)]
            if g not in placed:
                placed.add(g)
            continue
        outl.append(l)
    # append groups in dependency order after the TwoContexts algorithm file entry
    anchor = next(i for i, l in enumerate(outl) if l.strip() == 'theories/template-cumulativity-checker/%sTwoContexts.v' % P)
    groups = [g for g in gorder if result[g][1] is not None]
    outl[anchor + 1:anchor + 1] = ['theories/template-cumulativity-checker/%s.v' % g for g in groups]
    open(PROJECT, 'w').write('\n'.join(outl))

if __name__ == '__main__':
    main()
