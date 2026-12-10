import argparse
from pathlib import Path
import json
import os
import resource
import shutil
import subprocess
import sys
import textwrap
import time

def main():
    root = Path(__file__).resolve().parents[3]
    parser = argparse.ArgumentParser(description="Extract the standalone LN comparison pilot")
    parser.add_argument("output", type=Path, help="new directory for the executable and build logs")
    parser.add_argument("--dependencies", type=Path, default=root,
                        help="checkout or build overlay with the compiled reference pipeline")
    args = parser.parse_args()
    deps = args.dependencies.resolve()
    logs = scratch = args.output.resolve()
    scratch.mkdir(parents=True)
    build = scratch / 'native'
    build.mkdir()

    env = dict(os.environ, OCAMLPATH=str(deps/'template'))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_STACK, (-1, -1))
    rocq_dev = ['opam', 'exec', '--switch=rocq-dev', '--']
    stages = []

    def run(label, cmd, *, cwd, capture=False):
        start = time.monotonic()
        with (logs/f'pilot-{label}.log').open('w') as log:
            result = subprocess.run(cmd, cwd=cwd, env=env, check=False, text=True,
                                    stdout=subprocess.PIPE if capture else log, stderr=log)
        stages.append({'step': label, 'seconds': time.monotonic()-start, 'exit': result.returncode})
        (logs/'pilot-build.json').write_text(json.dumps(stages, indent=2))
        result.check_returncode()
        return result.stdout

    extract = scratch/'LNComparisonPilot.v'
    extract.write_text(textwrap.dedent('''
    From MetaRocq.Pipeline Require Import Driver.
    From MetaRocq.SafeChecker Require Import TemplateLNConstantCheck
      TemplateDirectUniverseLevels TemplateNatStagedContext TemplateDirectCheck
      TemplateGuardSpecification TemplateStaged TemplateKernelView
      TemplateConversion TemplateDirectConversionModel TemplateLNEnvironment
      TemplateNestedKernel TemplateNestedPositivityLinks TemplateNestedUniformPositivity
      TemplateDirectInductive.
    From MetaRocq.Export Require Import LeanStream LeanImport ExportJsonEnv.
    From Stdlib Require Import Extraction.
    Definition pilot_ln_environment complete use_cache fuel :=
      TemplateLNEnvironment.check_environment_with_mode complete use_cache true
        (direct_completed_guard (@template_recursive_guard Driver.executable_template_guard))
        (nested_inductive true (@template_recursive_guard Driver.executable_template_guard)
          template_uniform_positivity_check) fuel.
    Definition pilot_encoded_environment :=
      TemplateLNEnvironment.check_environment_encoded true
        (direct_completed_guard (@template_recursive_guard Driver.executable_template_guard))
        (nested_inductive true (@template_recursive_guard Driver.executable_template_guard)
          template_uniform_positivity_check).
    Definition pilot_reference_environment :=
      @run_template_nested_kernel_environment Driver.executable_template_guard true.
    Set Extraction Output Directory "native".
    Separate Extraction DeclarationIndexExtract.indexed_positivity_rank
      TemplateLNConstantCheck.probe_with_cache
      TemplateLNConstantCheck.with_fallback_with_cache TemplateLNConstantCheck.check_staged_with_mode
      TemplateNatStagedContext.direct_arithmetic_constant_check Driver.executable_template_guard
      LeanStream.parse_resolve_lean LeanImport.resolved_import
      TemplateKernelView.kernel_decls_view
      direct_ext_levels direct_ext_constraints direct_sortb direct_prepared_instanceb
      template_recursive_guard stage_completed template_prepared_universes
      template_summary_of completed_direct_signatures
      pilot_ln_environment pilot_encoded_environment pilot_reference_environment
      TemplateLNConstantCheck.check_encoded_view
      Kernames.string_of_kername ExportJsonEnv.print_env.
    '''))
    sys.path.insert(0, str(deps / 'tools'))
    from checker_layout import checker_flags, project_flags
    proof_cmd = rocq_dev + ['rocq', 'c']
    for component, namespace in [
        ('utils', 'Utils'), ('common', 'Common'), ('pcuic', 'PCUIC'),
        ('template', 'Template'), ('template', 'TemplatePCUIC'),
        ('export', 'Export'),
    ]:
        proof_cmd += project_flags(deps, component, namespace)
    proof_cmd += checker_flags(deps)
    compiled_ln = deps / 'safechecker/theories/template-typechecker/TemplateLNEnvironment.vo'
    if deps != root and not compiled_ln.is_file():
        proof_cmd += ['-R', str(root / 'safechecker/theories/template-typechecker'),
                      'MetaRocq.SafeChecker']
    proof_cmd += ['-R', str(deps / 'pipeline'), 'MetaRocq.Pipeline', str(extract)]
    run('extract', proof_cmd, cwd=scratch)
    for name in ['whnf_evidence.ml','whnf_memo.ml','argument_memo.ml','ln_comparison_memo.ml',
                 'ln_declaration_memo.ml','oracle_memo.ml',
                 'context_evidence.ml','context_prefix.ml','declaration_progress.ml',
                 'declaration_progress.mli','numeral_candidate_cache.ml','numeral_candidate_cache.mli',
                 'lean_name_key_cache.ml','lean_name_key_cache.mli','environment_preparation_cache.ml',
                 'syntax_sharing.ml','declaration_index_cache.ml','byte_string.ml','lean_string_runtime.ml','natlit_glue.ml']:
        shutil.copy2(root/'pipeline'/name, build/name)
    # Extract the policy paired with the current source's representation pass.
    policy = scratch / 'policy'
    (policy / 'extracted_recent').mkdir(parents=True)
    for name in ['RecentIntern.v', 'RecentInternExtract.v', 'LNReplayPolicy.v', 'LNReplayExtract.v']:
        shutil.copy2(root / 'pipeline' / name, policy / name)
        run(name, rocq_dev + ['rocq', 'compile', '-R', '.', 'MetaRocq.Pipeline', name], cwd=policy)
    for name in ['recent_intern.ml', 'recent_intern.mli', 'ln_replay_policy.ml', 'ln_replay_policy.mli']:
        shutil.copy2(policy / 'extracted_recent' / name, build / name)
    packages = ['-package', 'rocq-runtime.kernel,unix,zarith']
    tool = rocq_dev + ['ocamlfind']
    sources = sorted(p.name for p in build.iterdir() if p.suffix in {'.ml','.mli'} and p.stem != 'pilot')
    order = run('order', tool + ['ocamldep', '-sort', *sources], cwd=build, capture=True).split()
    run('hoist', [str(deps/'pipeline/hoist_bytestring_literals.exe'),
        *sorted(p.name for p in build.glob('TemplateNat*.ml'))], cwd=build)
    run('reference-interfaces', tool+['ocamlopt', '-w', '-a', '-bin-annot', *packages, '-c', *order], cwd=build)
    interfaces = build/'reference_interfaces'
    interfaces.mkdir(exist_ok=True)
    for interface in build.glob('*.cmi'):
        shutil.copy2(interface, interfaces/interface.name)
    run('metadata', [str(deps/'pipeline/cache_term_hashes.exe'),
        str(root/'pipeline/term_hash_helpers.ml.inc'), *[name for name in order if name.endswith('.ml')]], cwd=build)
    # The representation pass introduces the dependency from Ast to Recent_intern.
    order = run('native-order', tool + ['ocamldep', '-sort', *sources], cwd=build, capture=True).split()
    run('native', tool+['ocamlopt', '-w', '-a', '-bin-annot', *packages, '-c', *order], cwd=build)
    shutil.copy2(Path(__file__).with_name('pilot.ml'), build/'pilot.ml')
    run('link', tool+['ocamlopt', *packages, '-linkpkg',
        *[str(Path(name).with_suffix('.cmx')) for name in order if name.endswith('.ml')],
        'pilot.ml', '-o', str(scratch/'pilot.exe')], cwd=build)


if __name__ == '__main__':
    main()
