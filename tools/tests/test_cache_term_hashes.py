"""Compiler identity/hygiene controls for the native cached-term representation."""
from pathlib import Path
import resource
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PIPELINE = ROOT / 'pipeline'
PACKAGES = 'rocq-runtime.kernel,unix,zarith'


class CachedTermPassTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not (PIPELINE / '_build/reference_interfaces/Ast.cmi').exists():
            raise unittest.SkipTest('build the native pipeline first')
        _, hard = resource.getrlimit(resource.RLIMIT_STACK)
        resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))

    def test_constructor_identity_aliases_and_shadowing(self):
        with tempfile.TemporaryDirectory(prefix='rocq4all-hash-pass-') as directory:
            directory = Path(directory)
            source = directory / 'Fixture.ml'
            source.write_text('''
module Root = Ast
module Rocq4all_Cached_Term_Ast_0 = struct let unused = 0 end
module Foreign = struct type term = Rocq_tRel of int end
module F (Ast : sig type term = Rocq_tRel of int end) = struct
  type term = Ast.term = Rocq_tRel of int
  let local = Ast.Rocq_tRel 7
  let read = function Ast.Rocq_tRel x -> x
  let actual = Root.Rocq_tRel Datatypes.O
end
module Instance = F(Foreign)
let local cached_Rocq_tRel =
 let t = Root.Rocq_tRel Datatypes.O in
 match [Some t] with [Some (Root.Rocq_tRel Datatypes.O)] -> cached_Rocq_tRel | _ -> 0
let () =
 assert (local 9 = 9);
 assert (Instance.read Instance.local = 7);
 assert (TemplateSyntaxEquality.eqb_template_term Instance.actual (Ast.Rocq_tRel Datatypes.O));
 assert (match PCUICAst.Rocq_tRel Datatypes.O with PCUICAst.Rocq_tRel Datatypes.O -> true | _ -> false);
 print_endline "PASS typed constructor identity and hygiene"
''')
            subprocess.run(['ocamlfind', 'ocamlc', '-bin-annot', '-I',
                            str(PIPELINE / '_build/reference_interfaces'), '-package', PACKAGES,
                            '-c', source.name], cwd=directory, check=True, capture_output=True)
            subprocess.run([str(PIPELINE / 'cache_term_hashes.exe'),
                            str(PIPELINE / 'term_hash_helpers.ml.inc'), source.name],
                           cwd=directory, check=True, capture_output=True)
            subprocess.run(['ocamlfind', 'ocamlopt', '-I', str(PIPELINE / '_build'),
                            '-package', PACKAGES, '-linkpkg', str(PIPELINE / '_build/pipeline.cmxa'),
                            source.name, '-o', 'fixture.exe'], cwd=directory, check=True, capture_output=True)
            result = subprocess.run([str(directory / 'fixture.exe')], check=True, capture_output=True)
            self.assertEqual(result.stdout, b'PASS typed constructor identity and hygiene\n')

    def test_unsupported_term_schema_leaves_source_intact(self):
        with tempfile.TemporaryDirectory(prefix='rocq4all-hash-schema-') as directory:
            directory = Path(directory)
            source = directory / 'Ast.ml'
            original = 'type term = Rocq_tRel of int\nlet x = Rocq_tRel 0\n'
            source.write_text(original)
            subprocess.run(['ocamlc', '-bin-annot', '-c', source.name], cwd=directory, check=True)
            result = subprocess.run([str(PIPELINE / 'cache_term_hashes.exe'),
                                     str(PIPELINE / 'term_hash_helpers.ml.inc'), source.name],
                                    cwd=directory, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b'unsupported Ast.term constructor schema', result.stderr)
            self.assertEqual(source.read_text(), original)
            self.assertFalse((directory / 'Ast.ml.new').exists())

    def test_added_shared_record_field_leaves_source_intact(self):
        for module, declaration in (
                ('Ast', "type 'a predicate = { puinst: int; pparams: 'a list; "
                        "pcontext: int list; preturn: 'a; pinvert: 'a list option; added: bool }\n"),
                ('Ast', "type 'a branch = { bcontext: int list; bbody: 'a; added: bool }\n"),
                ('TemplateBasicAst', "type 'a def = { dname: int; dtype: 'a; "
                                     "dbody: 'a; rarg: int; added: bool }\n")):
            with self.subTest(module=module, declaration=declaration):
                with tempfile.TemporaryDirectory(prefix='rocq4all-sharing-schema-') as directory:
                    directory = Path(directory)
                    source = directory / (module + '.ml')
                    source.write_text(declaration)
                    subprocess.run(['ocamlc', '-bin-annot', '-c', source.name],
                                   cwd=directory, check=True)
                    result = subprocess.run([str(PIPELINE / 'cache_term_hashes.exe'),
                                             str(PIPELINE / 'term_hash_helpers.ml.inc'), source.name],
                                            cwd=directory, capture_output=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(b'unsupported exact-sharing record schema', result.stderr)
                    self.assertEqual(source.read_text(), declaration)

    def test_context_prefix_root_scope_and_eta_hygiene(self):
        with tempfile.TemporaryDirectory(prefix='rocq4all-prefix-scope-') as directory:
            directory = Path(directory)
            (directory / 'Context_prefix.ml').write_text(
                'let share a b c d e f g h i compute = compute ()\n')
            source = directory / 'TemplateDirectDeclarationCheck.ml'
            source.write_text("""
module Rocq4all_Context_Reference_0 = struct let n = 3 end
module Nested = struct let direct_context n = n + 2 end
let direct_context a b c d e f g h = function
 | [] -> a + Rocq4all_Context_Reference_0.n
 | x::_ -> let direct_context n = n + 4 in direct_context x
let () = assert (direct_context 1 0 0 0 0 0 0 0 [] = 4);
 assert (direct_context 0 0 0 0 0 0 0 0 [7] = 11);
 assert (Nested.direct_context 3 = 5)
""")
            subprocess.run(['ocamlc','-bin-annot','-c',source.name],cwd=directory,check=True)
            subprocess.run([str(PIPELINE/'cache_term_hashes.exe'),
                str(PIPELINE/'term_hash_helpers.ml.inc'),source.name],cwd=directory,check=True)
            subprocess.run(['ocamlc','Context_prefix.ml',source.name,'-o','test.exe'],
                cwd=directory,check=True)
            subprocess.run([str(directory/'test.exe')],cwd=directory,check=True)

    def test_context_prefix_schema_fails_before_rewrite(self):
        with tempfile.TemporaryDirectory(prefix='rocq4all-prefix-schema-') as directory:
            directory = Path(directory)
            source = directory / 'TemplateDirectDeclarationCheck.ml'
            original = 'let direct_context a b = a + b\n'
            source.write_text(original)
            subprocess.run(['ocamlc', '-bin-annot', '-c', source.name], cwd=directory, check=True)
            result = subprocess.run([str(PIPELINE / 'cache_term_hashes.exe'),
                                     str(PIPELINE / 'term_hash_helpers.ml.inc'), source.name],
                                    cwd=directory, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b'unsupported context sharing argument schema', result.stderr)
            self.assertEqual(source.read_text(), original)

    def test_context_evidence_rejects_added_context_fields(self):
        with tempfile.TemporaryDirectory(prefix='rocq4all-context-schema-') as directory:
            directory = Path(directory)
            source = directory / 'TemplateBasicAst.ml'
            original = "type 't context_decl = {decl_name:int;decl_body:'t option;decl_type:'t;extra:bool}\n"
            source.write_text(original)
            subprocess.run(['ocamlc', '-bin-annot', '-c', source.name], cwd=directory, check=True)
            result = subprocess.run([str(PIPELINE / 'cache_term_hashes.exe'),
                                     str(PIPELINE / 'term_hash_helpers.ml.inc'), source.name],
                                    cwd=directory, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b'unsupported exact-sharing record schema', result.stderr)
            self.assertEqual(source.read_text(), original)

    def test_context_evidence_rejects_added_binder_fields(self):
        with tempfile.TemporaryDirectory(prefix='rocq4all-binder-schema-') as directory:
            directory = Path(directory)
            source = directory / 'BasicAst.ml'
            original = "type 'a binder_annot = {binder_name:'a;binder_relevance:int;extra:bool}\n"
            source.write_text(original)
            subprocess.run(['ocamlc', '-bin-annot', '-c', source.name], cwd=directory, check=True)
            result = subprocess.run([str(PIPELINE / 'cache_term_hashes.exe'),
                                     str(PIPELINE / 'term_hash_helpers.ml.inc'), source.name],
                                    cwd=directory, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b'unsupported exact-sharing record schema', result.stderr)
            self.assertEqual(source.read_text(), original)

    def test_changed_demand_accessor_schema_leaves_source_intact(self):
        with tempfile.TemporaryDirectory(prefix='rocq4all-demand-schema-') as directory:
            directory = Path(directory)
            source = directory / 'TemplateSyntaxSummary.ml'
            original = 'let syntax_demand_literal term extra = term || extra\n'
            source.write_text(original)
            subprocess.run(['ocamlc', '-bin-annot', '-c', source.name], cwd=directory, check=True)
            result = subprocess.run([str(PIPELINE / 'cache_term_hashes.exe'),
                                     str(PIPELINE / 'term_hash_helpers.ml.inc'), source.name],
                                    cwd=directory, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b'unsupported literal-demand accessor schema', result.stderr)
            self.assertEqual(source.read_text(), original)

    def test_nested_demand_helpers_are_not_rewritten(self):
        with tempfile.TemporaryDirectory(prefix='rocq4all-demand-shadow-') as directory:
            directory = Path(directory)
            source = directory / 'TemplateSyntaxSummary.ml'
            source.write_text("""
module Inner = struct let syntax_demand_literal _ _ = 17 end
let answer () = let syntax_demand_constant _ _ = 23 in
  Inner.syntax_demand_literal () () + syntax_demand_constant () ()
let () = assert (answer () = 40)
""")
            subprocess.run(['ocamlc', '-bin-annot', '-c', source.name], cwd=directory, check=True)
            subprocess.run([str(PIPELINE / 'cache_term_hashes.exe'),
                            str(PIPELINE / 'term_hash_helpers.ml.inc'), source.name],
                           cwd=directory, check=True)
            subprocess.run(['ocamlc', source.name, '-o', 'shadow.exe'], cwd=directory, check=True)
            subprocess.run([str(directory / 'shadow.exe')], check=True)


if __name__ == '__main__':
    unittest.main()
