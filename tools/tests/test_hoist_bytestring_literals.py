"""Compile and execute generated literals before and after the extraction pass."""
import random
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TOOL = ROOT / "pipeline/hoist_bytestring_literals.exe"


def literal(raw):
    tail = "Byte_string.empty"
    for c in reversed(raw):
        tail = "Byte_string.cons ('\\%03d', %s)" % (c, tail)
    return tail


class HoistLiterals(unittest.TestCase):
    def test_compiled_semantics_dynamic_tails_and_capture(self):
        rng = random.Random(3901)
        values = [b"", bytes(range(256)), b'"\\\x00\xff', b"same-prefix" * 8]
        values += [bytes(rng.randrange(256) for _ in range(n)) for n in (1, 2, 63, 64, 65, 127)]
        source = "let __rocq4all_bytes_0 = Byte_string.of_string \"occupied\"\n"
        source += "let dynamic tail = Byte_string.cons ('x', tail)\n"
        source += "let local __rocq4all_bytes_1 = let value = " + literal(b"fixed") + " in\n"
        source += 'assert (Byte_string.to_string value = "fixed"); assert (Byte_string.to_string __rocq4all_bytes_1 = "argument")\n'
        source += "let values () = [" + ";".join(literal(s) for s in values) + "]\n"
        source += """let () =
  local (Byte_string.of_string "argument");
  assert (Byte_string.to_string __rocq4all_bytes_0 = "occupied");
  assert (Byte_string.to_string (dynamic (Byte_string.of_string "a")) = "xa");
  assert (Byte_string.to_string (dynamic (Byte_string.of_string "b")) = "xb");
  Stdlib.List.iter (fun value ->
    let s = Byte_string.to_string value in
    Printf.printf "%d:" (String.length s); output_string stdout s; print_newline ()) (values ())
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copyfile(ROOT / "pipeline/byte_string.ml", root / "byte_string.ml")
            file = root / "fixture.ml"
            file.write_text(source)

            def execute(name):
                subprocess.run(["ocamlfind", "ocamlopt", "-package", "unix", "-linkpkg",
                                "byte_string.ml", "fixture.ml", "-o", name], cwd=root,
                               check=True, capture_output=True)
                return subprocess.run([str(root / name)], check=True, capture_output=True).stdout

            before = execute("before.exe")
            subprocess.run([str(TOOL), str(file)], check=True, capture_output=True)
            self.assertIn("__rocq4all_bytes_2", file.read_text())
            self.assertIn("let dynamic tail", file.read_text())
            self.assertEqual(before, execute("after.exe"))
            # A second pass has no literal constructor chains left to move.
            first = file.read_bytes()
            subprocess.run([str(TOOL), str(file)], check=True, capture_output=True)
            self.assertEqual(first, file.read_bytes())
            self.assertFalse(list(root.glob(".hoisted-*")))

    def test_shadowed_runtime_is_rejected_without_replacing_source(self):
        sources = [
            "module Byte_string = struct let empty = 0 let cons _ = 1 end\nlet v = Byte_string.cons ('x', Byte_string.empty)\n",
            "module F (Byte_string : sig val empty : int val cons : char * int -> int end) = struct let v = Byte_string.cons ('x', Byte_string.empty) end\n",
            "let f () = let module Byte_string = struct let empty = 0 let cons _ = 1 end in Byte_string.cons ('x', Byte_string.empty)\n",
        ]
        for source in sources:
            with self.subTest(source=source), tempfile.TemporaryDirectory() as tmp:
                file = Path(tmp) / "fixture.ml"
                file.write_text(source)
                result = subprocess.run([str(TOOL), str(file)], capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(file.read_text(), source)
                self.assertFalse(list(Path(tmp).glob(".hoisted-*")))



if __name__ == "__main__":
    unittest.main()
