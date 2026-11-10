#!/usr/bin/env python3
"""Compare nested environment results and model-build counts with the pre-sharing worker.

The baseline is compiled from its algorithm definitions only, against the current
libraries. All instrumentation and generated files stay in a temporary directory.
Universe validation and comparison remain enabled. Requires a built source tree.
"""
import argparse
import os
import re
from pathlib import Path
from checker_layout import project_flags, template_dir
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--switch', default='rocq-dev')
parser.add_argument('--baseline', default='05884b448', help='Git revision before prepared nested sharing')
args = parser.parse_args()
root = Path(__file__).resolve().parent.parent
prefix = ['opam', 'exec', f'--switch={args.switch}', '--']
env = os.environ.copy()
env['OCAMLPATH'] = str(template_dir(root)) + (':' + env['OCAMLPATH'] if env.get('OCAMLPATH') else '')

# Modules merged since the baseline, keyed by their current file.
MERGED_MODULES = {
    'TemplateCheckCompleteness': 'TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateConstructorSortCompleteness TemplateProjectionFieldCompleteness TemplateElaborationCompleteness TemplateGlobalApplicationCompleteness TemplateCaseCompleteness TemplateFixpointCompleteness TemplateProjectionCompleteness TemplateTypingCompleteness'.split(),
    'TemplateConstructorCompleteness': 'TemplateConstructorCheckingCompleteness'.split(),
    'TemplateStaged': 'TemplateStagedEnvironment TemplateStagedConversion TemplateStagedReaders TemplateStagedReduction TemplateStagedHeadProgress TemplateStagedPrincipalReaders TemplateStagedTotality'.split(),
    'TemplateStagedTests': 'TemplateStagedEnvironmentTests TemplateStagedConversionTests TemplateStagedReductionTests TemplateStagedReaderTests TemplateStagedPrincipalReaderTests TemplateStagedTotalityTests TemplateStagedDirectCheckTests'.split(),
    'TemplateDirectCheck': 'TemplateDirectCheckHeads'.split(),
    'TemplateDirectCheckApplication': 'TemplateDirectCheckArguments TemplateDirectCheckSpines'.split(),
    'TemplateDirectCheckEliminations': 'TemplateDirectCheckCaseShape TemplateDirectCheckCaseContext TemplateDirectCheckCase TemplateDirectCheckProjection TemplateDirectCheckRecursive TemplateDirectCheckCasts'.split(),
    'TemplateDirectCheckCompleteness': 'TemplateDirectCheckAcceptance TemplateDirectCheckCaseAcceptance TemplateDirectCheckAcceptanceHelpers'.split(),
    'TemplateDirectCheckTests': 'TemplateDirectCheckUniverseTests TemplateDirectCheckHeadTests TemplateDirectCheckCaseTests TemplateDirectCheckProjectionTests TemplateDirectCheckRecursiveTests'.split(),
    'TemplateDirectConstructorCheck': 'TemplateDirectBlockConstructors TemplateDirectConstructorSortCompleteness TemplateStagedHeads TemplateStagedDirectCheck TemplateStagedConstructorCheck TemplateStagedBlockConstructors'.split(),
    'TemplateDirectInductive': 'TemplateDirectInductiveSorts TemplateDirectBlockPositivity TemplateDirectInductiveSortTransport TemplateDirectProjectionFields TemplateDirectInductiveCheck TemplateDirectInductiveAssembly TemplateDirectInductiveMetadata TemplateDirectInductiveTyping'.split(),
    'TemplateDirectInductiveCorrectness': 'TemplateDirectInductiveCompleteness'.split(),
    'TemplateDirectInductiveTests': 'TemplateDirectConstructorTests TemplateDirectBlockConstructorTests TemplateDirectInductiveSortTests'.split(),
    'TemplateDirectPositivity': 'TemplateDirectPositivityReduction TemplateDirectPositivityReflection TemplateDirectPositivityTotal TemplateDirectPositivityCorrectness TemplateDirectPositivityCompleteness TemplateDirectPositivityAPI'.split(),
    'PCUICIndProjCheck': 'PCUICEqualityDec'.split(),
    'TemplateAnnotationSearch': 'PCUICCacheArguments'.split(),
    'TemplateBidirectional': 'PCUICGlobalTelescopeClosure'.split(),
    'PCUICCertifiedNormalComputation': 'PCUICComputationalTypeReduction'.split(),
    'TemplateRecovery': 'TemplateRecoveryVariables TemplateRecoverySkeleton'.split(),
    'PartialFixpoint': 'PartialFixpointGraph'.split(),
    'PCUICEnvUniverses': ['TemplateEnvUniverses'],
    'PCUICNativeTypingCasePositivityTests': 'PCUICNativeTypingConversionCasePositivityTests'.split(),
}
MERGED_RENAME = {old: new for new, olds in MERGED_MODULES.items() for old in olds}

def old_file(name):
    text = subprocess.check_output(['git', 'show', f'{args.baseline}:safechecker/theories/{name}.v'], cwd=root, text=True)
    text = re.sub(r'\b(' + '|'.join(sorted(MERGED_RENAME, key=len, reverse=True)) + r')\b',
                  lambda m: MERGED_RENAME[m.group(1)], text)
    # Historical algorithm prefixes import helpers from their former checker home.
    owners = {module: 'MetaRocq.PCUIC' for module in (
        'PCUICAbstractUniverseIdentity', 'PCUICTelescopeType', 'PCUICConstructorType',
        'PCUICIndProjCheck', 'PCUICEnvUniverses')}
    owners.update(PartialFixpoint='MetaRocq.Utils',
                  TemplateSyntaxEquality='MetaRocq.TemplatePCUIC',
                  TemplateEnvWalk='MetaRocq.TemplatePCUIC')
    def imports(match):
        mode, modules = match.groups()
        return '\n'.join(f'From {owners.get(module, "MetaRocq.SafeChecker")} Require {mode} {module}.'
                         for module in modules.split())
    text = re.sub(r'From\s+MetaRocq\.SafeChecker\s+Require\s+(Import|Export)\s+'
                  r'(\w+(?:\.\w+)*(?:\s+\w+(?:\.\w+)*)*)\s*\.', imports, text)
    for module, owner in owners.items():
        text = text.replace(f'MetaRocq.SafeChecker.{module}', f'{owner}.{module}')
    return text

old_env = old_file('TemplateDirectEnvCheck')
algorithm = old_env[old_env.index('Section Algorithm.'):old_env.index('End Algorithm.') + len('End Algorithm.')]
global_env = old_env[old_env.index('Definition direct_global_environment '):old_env.index('Theorem direct_global_environment_correct')]
# Freeze the old arity entry points too: otherwise this baseline would silently
# inherit optimizations made to the imported current arity worker.
old_arity = old_file('TemplateDirectArityCheck')
arity = old_arity[old_arity.index('Section Algorithm.'):old_arity.index('End Algorithm.') + len('End Algorithm.')]
arity_workers = old_arity[old_arity.index('Definition direct_prepared_arities_worker '):old_arity.index('Definition direct_arities_domain ')]
old_nested = old_file('TemplateNestedInductiveCheck')
# The baseline predates the merged module layout; map its imports to it.
old_nested = re.sub(r'\bTemplateNestedPositivityTypedExhaustive\b', 'TemplateNestedPositivityTypedChecker',
                    re.sub(r'\bTemplateNestedPositivity\b', 'TemplateNestedPositivityChecker', old_nested))
# The baseline's prefix redefines the old positivity-check type; the frozen
# entry point runs the current body worker, so it takes the current type.
nested = old_nested[old_nested.index('Definition nested_inductive (sprop'):].replace(
    '(positivity : nested_positivity_check)', '(positivity : TemplateNestedPositivityLinks.nested_positivity_check)', 1)
source = '''From Stdlib Require Import Extraction ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes UniversesDec UnivConstraintType.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityLinks TemplateNestedKernel TemplateNestedKernelTests TemplateDirectInductiveTests TemplateDirectDeclarationTests TemplateDirectEnvCheck TemplateDirectInductive TemplateDirectArityCheck TemplateDirectDeclarationCheck TemplateStaged TemplateConversion.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
From Partial Require Import Util Partial.
''' + old_env[:old_env.index('Definition direct_ext_levels')] + old_nested[:old_nested.index('Definition nested_finish_constructor_checks')] + old_arity[:old_arity.index('Definition direct_context_assumptions')] + '''
Module Baseline.
''' + algorithm + '\n' + global_env + '\n' + arity + '\n' + arity_workers + '\n' + nested + '''
End Baseline.
Definition baseline_run sprop raw :=
 let guard := @template_recursive_guard inductive_test_template_guard in
 Baseline.direct_global_environment sprop (direct_completed_guard guard)
   (Baseline.nested_inductive sprop guard TemplateNestedPositivityLinks.template_nested_positivity_check) raw.
Definition shared_run := @run_template_nested_kernel_environment inductive_test_template_guard.
Definition sharing_constant name udecl :=
 (declaration_test_kn name, Ast.Env.ConstantDecl
   {| Ast.Env.cst_type := declaration_test_type; Ast.Env.cst_body := None;
      Ast.Env.cst_universes := udecl; Ast.Env.cst_relevance := Relevant;
      Ast.Env.cst_quot := None ; Ast.Env.cst_height := 0 |}).
Definition sharing_monomorphic := direct_prefix declaration_test_univs Retroknowledge.empty
 [sharing_constant "A" Monomorphic_ctx; sharing_constant "B" Monomorphic_ctx;
  sharing_constant "C" Monomorphic_ctx; sharing_constant "D" Monomorphic_ctx].
Definition sharing_poly lower := Polymorphic_ctx ([nAnon], UnivConstraintSet.singleton
 (if lower then (Universe.succ (Universe.make LevelExpr.set), ConstraintType.Le, Universe.make (Level.lvar 0,0))
  else (Universe.make (Level.lvar 0,0), ConstraintType.Le, (Universe.make LevelExpr.set)))).
Definition sharing_siblings := direct_prefix declaration_test_univs Retroknowledge.empty
 [sharing_constant "A" Monomorphic_ctx; sharing_constant "upper" (sharing_poly false);
  sharing_constant "B" Monomorphic_ctx; sharing_constant "lower" (sharing_poly true);
  sharing_constant "C" Monomorphic_ctx].
Definition sharing_bad_local := direct_prefix declaration_test_univs Retroknowledge.empty
 [sharing_constant "bad" (Polymorphic_ctx ([nAnon], UnivConstraintSet.union
    (constraints_of_udecl (sharing_poly true)) (constraints_of_udecl (sharing_poly false))));
  sharing_constant "A" Monomorphic_ctx; sharing_constant "B" Monomorphic_ctx].
Extraction Language OCaml.
Separate Extraction baseline_run shared_run nested_env_positive nested_env_repeated
 nested_env_negative nested_env_bad_type nested_env_mutual nested_env_sprop_uniform sharing_monomorphic sharing_siblings sharing_bad_local.
'''
harness = '''let execute run = run.Partial.value (Obj.repr ())
let measure f =
 UniverseState.preparation_count := 0;
 let result = execute (f ()) in
 result, !(UniverseState.preparation_count)
let () =
 let open SharingExtraction in
 let open TemplateNestedKernelTests in
 let cases = ["positive", false, nested_env_positive, true;
              "repeated", false, nested_env_repeated, true;
              "negative", false, nested_env_negative, false;
              "ill-typed", false, nested_env_bad_type, false;
              "mutual", false, nested_env_mutual, true;
              "SProp", true, nested_env_sprop_uniform, true;
              "monomorphic constants", false, sharing_monomorphic, true;
              "independent polymorphic siblings", false, sharing_siblings, true;
              "contradictory local constraints", false, sharing_bad_local, false] in
 Stdlib.List.iter (fun (name,sprop,raw,expected) ->
  let before,old_count = measure (fun () -> baseline_run sprop raw) in
  let after,new_count = measure (fun () -> shared_run sprop raw) in
  if before <> after then failwith (name ^ ": changed result or checked output");
  let accepted = match after with Datatypes.Some _ -> true | Datatypes.None -> false in
  if accepted <> expected then failwith (name ^ ": unexpected verdict");
  if new_count > old_count || (accepted && new_count >= old_count) then
    failwith (name ^ ": universe preparations were not reduced");
  Printf.printf "PASS %s: identical result, model preparations %d -> %d\\n%!"
     name old_count new_count) cases
'''
with tempfile.TemporaryDirectory(prefix='rocq-nested-sharing-') as scratch:
    work = Path(scratch)
    mappings = []
    for folder, ns in [('utils','Utils'), ('common','Common'), ('pcuic','PCUIC'),
                       ('template','Template'), ('template','TemplatePCUIC'),
                       ('safechecker','SafeChecker'), ('export','Export')]:
        mappings += project_flags(root, folder, ns)
    (work / 'SharingExtraction.v').write_text(source)
    subprocess.run([*prefix, 'rocq', 'compile', *mappings, 'SharingExtraction.v'], cwd=work, env=env, check=True, timeout=120)
    # Count model preparations without changing their arguments or results.
    with (work / 'UniverseState.ml').open('a') as out:
        out.write('''\nlet preparation_count = ref 0
let original_prepare = prepare_universe_state
let prepare_universe_state levels constraints =
 incr preparation_count; original_prepare levels constraints
''')
    with (work / 'UniverseState.mli').open('a') as out:
        out.write('\nval preparation_count : int ref\n')
    (work / 'SharingSmoke.ml').write_text(harness)
    sources = sorted(p.name for p in work.iterdir() if p.suffix in ('.ml','.mli'))
    ordered = subprocess.check_output([*prefix, 'ocamldep', '-sort', *sources], cwd=work, env=env, text=True, timeout=60).split()
    compiler = [*prefix, 'ocamlfind', 'ocamlopt', '-package', 'rocq-runtime.kernel', '-rectypes']
    for item in ordered:
        subprocess.run([*compiler, '-w', '-a', '-c', item], cwd=work, env=env, check=True, timeout=60)
    objects = [str(Path(item).with_suffix('.cmx')) for item in ordered if item.endswith('.ml')]
    subprocess.run([*compiler, '-linkpkg', '-o', 'sharing-smoke', *objects], cwd=work, env=env, check=True, timeout=60)
    subprocess.run([str(work / 'sharing-smoke')], cwd=work, env=env, check=True, timeout=60)
