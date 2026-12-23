"""Ensure that changing just the raw words in the final theorem breaks the proof."""
import os
import subprocess
import unittest
from campaign.machine import ROOT, audit


class Binding(unittest.TestCase):
    def test_bad_words(self):
        source = (ROOT / "pwm_us.lean").read_text()
        prefix, statement = source.split("theorem linked_portable")
        for instruction, mutant in [("53047c00", "53057c00"), ("00455513", "00555513")]:
            with self.subTest(word=mutant):
                self.assertEqual(statement.count(instruction), 1)
                path = ROOT / ("Wrong"+mutant+".lean")
                path.write_text(prefix+"theorem linked_portable"+statement.replace(instruction,mutant))
                run = subprocess.run(["lean", path], capture_output=True, text=True, timeout=45,
                                     env=dict(os.environ, LEAN_PATH=str(ROOT.resolve())))
                self.assertNotEqual(run.returncode, 0)
                self.assertIn("type mismatch", run.stdout.lower())

    def test_bad_dependencies(self):
        source = (ROOT / "pwm_us.lean").read_text()
        log = (ROOT / "pwm_us.log").read_text()
        audit("pwm_us", source, log)
        for bad in ["sorryAx", "a64_correct._native.bv_decide.ax_1_5", "unproven"]:
            tampered = log.replace("a64_machine' depends on axioms: [", "a64_machine' depends on axioms: ["+bad+", ")
            with self.assertRaises(ValueError):
                audit("pwm_us", source, tampered)


if __name__ == "__main__":
    unittest.main()
