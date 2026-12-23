"""Reject wrong machine words even when every other column remains identical."""
from pathlib import Path
import tempfile
import unittest
from campaign.images import rows
from campaign.prove import check, render
from campaign import a64, rv32


class Negative(unittest.TestCase):
    def setUp(self):
        self.row, = [r for r in rows() if r['id']=='pwm_us']

    def test_wrong_shift(self):
        for arch, bad in [('a64','53057c00'),('rv32','00555513')]:
            row=self.row.copy()
            row[arch+'_words']=bad+' '+row[arch+'_words'].split()[1]
            with tempfile.TemporaryDirectory() as d:
                output=Path(d)/'Wrong.lean'
                src=render(row,'(x >>> 4)',['a64','rv32'],10)
                self.assertEqual(check(('wrong_'+arch,src,output,30))['status'],'failed')
                self.assertIn('counterexample',output.with_suffix('.log').read_text().lower())

    def test_unmodeled_code(self):
        with self.assertRaises(ValueError):
            a64.lift(dict(self.row,a64_words='ffffffff d65f03c0'))
        with self.assertRaises(ValueError):
            rv32.lift(dict(self.row,rv32_words='0000006f'))

    def test_bad_pool(self):
        row,=[r for r in rows() if r['id']=='key']
        with self.assertRaises(ValueError):
            a64.lift(dict(row,a64_rodata='00'*48))

if __name__=='__main__':
    unittest.main()
