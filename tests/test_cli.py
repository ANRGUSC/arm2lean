from contextlib import redirect_stdout, redirect_stderr
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
from struct import pack, pack_into
import tempfile
import unittest
from unittest.mock import patch

from arm2lean.__main__ import main
from arm2lean.elf import Image, HEADER, PROGRAM, SECTION
from arm2lean.proof import annotation, result

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
C = EXAMPLES / "bigger.elf"
RUST = EXAMPLES / "rust_bigger.elf"


class Extraction(unittest.TestCase):
    def test_exact_words(self):
        for path, words in [(C, [0x6b01001f, 0x1a818000, 0xd65f03c0]),
                            (RUST, [0x6b00003f, 0x1a808020, 0xd65f03c0])]:
            image = Image(path.read_bytes())
            self.assertEqual(image.extract("bigger").words(), words)
            with self.assertRaises(ValueError):
                image.extract("unknown")

    def test_bad_header(self):
        data = C.read_bytes()
        for offset, value in [(0, 0), (4, 1), (5, 2), (16, 1), (18, 62), (60, 0)]:
            bad = bytearray(data)
            bad[offset] = value
            with self.subTest(offset=offset), self.assertRaises(ValueError):
                Image(bad)
        for cut in (0, 32, len(data) - 1):
            with self.assertRaises(ValueError):
                Image(data[:cut])

    def test_wrong_section_or_mapping(self):
        data = C.read_bytes()
        image = Image(data)
        section, addr, length = image.symbols["bigger"][0]
        ph, sh = HEADER.unpack_from(data)[5:7]
        table = next(s for s in image.sections if s[1] == 2)
        symbol = data.index(pack("<QQ", addr, length), table[4], table[4] + table[5])
        segment = next(pos for pos in range(ph, ph + PROGRAM.size * HEADER.unpack_from(data)[10], PROGRAM.size)
                       if PROGRAM.unpack_from(data, pos)[:2] == (1, 5))
        for offset, value in [(symbol, addr + 1), (symbol + 8, 0), (symbol + 8, length + 4),
                              (sh + SECTION.size * section + 24, 0), (segment + 32, 0)]:
            bad = bytearray(data)
            pack_into("<Q", bad, offset, value)
            with self.subTest(offset=offset), self.assertRaises(ValueError):
                Image(bad).extract("bigger")

    def test_restricted_grammar(self):
        line = "//@ arm2lean bigger: result == max(w0, w1)\n"
        for source in ["", line * 2]:
            with self.assertRaises(ValueError):
                annotation(source, "bigger")
        for expr in ["max(w0,x1)", "w0 + w8", "x0 - x1\naxiom trust : False", "max(a0,a1)"]:
            with self.assertRaises(ValueError):
                result("result == " + expr)


class Commands(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name) / "Result.lean"
        self.report = Path(tmp.name) / "report.json"

    def invoke(self, *args, expected=0):
        with redirect_stdout(StringIO()) as output:
            code = main([str(arg) for arg in (*args, "--report", self.report)])
        self.assertEqual(code, expected, output.getvalue())
        report = json.loads(self.report.read_text())
        self.assertEqual(report, json.loads(output.getvalue()))
        return report

    def verify(self, path, *spec, expected=0):
        return self.invoke("verify", path, "--symbol", "bigger", "--output", self.out,
                           *spec, expected=expected)

    def test_inventory_and_emit_are_unchecked(self):
        scan = self.invoke("scan", C)
        self.assertEqual(scan["status"], "inventory")
        self.assertEqual(scan["functions"][0]["symbol"], "bigger")
        report = self.invoke("emit", C, "--symbol", "bigger", "--output", self.out,
                             "--contract", "result == min(w0,w1)")
        self.assertEqual(report["status"], "unchecked")

    def test_output_cannot_replace_input(self):
        path = self.out.with_suffix(".elf")
        path.write_bytes(C.read_bytes())
        with redirect_stderr(StringIO()):
            self.assertNotEqual(main(["scan", str(path), "--report", str(path)]), 0)
        self.assertEqual(path.read_bytes(), C.read_bytes())

    def test_output_cannot_replace_contracts(self):
        self.out.write_text("//@ arm2lean bigger: result == max(w0,w1)")
        with redirect_stderr(StringIO()):
            self.assertNotEqual(main(["emit", str(C), "--symbol", "bigger", "--output",
                                      str(self.out), "--contracts", str(self.out)]), 0)
        self.assertEqual(self.out.read_text(), "//@ arm2lean bigger: result == max(w0,w1)")

    def test_reproducible_nested_output(self):
        self.out = self.out.parent / "build" / "C.lean"
        self.report = self.report.parent / "reports" / "C.json"
        self.verify(C, "--contracts", EXAMPLES / "bigger.c")
        source = self.out.read_bytes()
        self.invoke("emit", C, "--symbol", "bigger", "--output", self.out,
                    "--contract", "result == max(w0, w1)")
        self.assertEqual(source, self.out.read_bytes())

    def test_missing_lake(self):
        with patch.dict("os.environ", PATH=""):
            report = self.verify(C, "--contracts", EXAMPLES / "bigger.c", expected=1)
        self.assertEqual(report["status"], "failed")
        self.assertFalse(self.out.exists())

    def test_compiler_examples(self):
        for path, source in [(C, "bigger.c"), (RUST, "bigger.rs")]:
            report = self.verify(path, "--contracts", EXAMPLES / source)
            self.assertEqual(report["status"], "verified")
            self.assertNotIn("sorryAx", report["lean"])
            self.assertEqual(report["proof_sha256"], sha256(self.out.read_bytes()).hexdigest())
            self.assertIn(report["elf_sha256"], self.out.read_text())

    def test_false_contract_preserves_previous_file(self):
        self.out.write_text("previous")
        report = self.verify(C, "--contract", "result == min(w0,w1)", expected=1)
        self.assertIn("error", report["error"])
        self.assertEqual(self.out.read_text(), "previous")

    def test_changed_code(self):
        data = bytearray(C.read_bytes())
        offset = Image(data).extract("bigger").offset
        altered = self.out.with_suffix(".elf")
        for replacement in [0xffffffff, 0xd65f03c0, 0x1a818020]:
            pack_into("<I", data, offset + 4, replacement)
            altered.write_bytes(data)
            report = self.verify(altered, "--contracts", EXAMPLES / "bigger.c", expected=1)
            self.assertEqual(report["status"], "failed")
            self.assertFalse(self.out.exists())

class SumLoop(unittest.TestCase):
    def test_loop_and_wrong_stride(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            elf = path/'sum.elf'
            data = bytearray((EXAMPLES/'sum.elf').read_bytes())
            start = Image(data).extract('sum').offset
            for changed in (False,True):
                if changed:
                    pack_into('<I',data,start+16,0xb840850a)  # advance eight bytes
                elf.write_bytes(data)
                buf = StringIO()
                with redirect_stdout(buf):
                    rc=main(['verify',str(elf),'--symbol','sum','--contracts',
                             str(EXAMPLES/'sum.c'),'--output',str(path/'Sum.lean')])
                report=json.loads(buf.getvalue())
                if changed:
                    self.assertNotEqual(rc,0)
                    self.assertEqual(report['status'],'failed')
                else:
                    self.assertEqual(rc,0)
                    self.assertEqual(report['status'],'verified')
                    self.assertIn('[propext, Classical.choice, Quot.sound]',report['lean'])
