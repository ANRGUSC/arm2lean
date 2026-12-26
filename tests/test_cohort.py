"""The cohort importer on small images built here, and the separate byte checker.
Needs clang, ld.lld and pyelftools; the frozen cohort itself is not needed."""
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools/cohort'))
CLANG = os.environ.get('CLANG', '/usr/bin/clang')
LLD = os.environ.get('LLD', '/usr/bin/ld.lld')
try:
    import elftools  # noqa: F401
    READY = bool(shutil.which(CLANG) and shutil.which(LLD))
except ImportError:
    READY = False

C = r'''
typedef unsigned u32;
extern u32 absent(u32);
static volatile u32 seen = 7;
static const u32 squares[4] = {0, 1, 4, 9};
__attribute__((noinline)) static u32 inc(u32 x) { return x + seen; }
__attribute__((noinline)) static u32 dec(u32 x) { return x - squares[x & 3]; }
static u32 (*const table[2])(u32) = {inc, dec};
u32 plain(u32 x) { return x + 1; }
u32 calls(u32 x) { return table[x & 1](x) * 3; }
u32 jumps(u32 k, u32 x) {
  switch (k) { case 0: return inc(x); case 1: return x * 5; case 2: return x ^ 77; case 3: return dec(x); case 4: return x >> 3;
    case 5: return x - 9; case 6: return ~x;
    case 7: return x * x; case 8: return x << 7; case 9: return x | 6; case 10: return x & 99; case 11: return x + 1234; case 12: return -x;
    case 13: return x / 7; case 14: return x % 11; default: return 0; } }
u32 lost(u32 x) { return x ? absent(x) : 0; }
void wild(void) { __asm__ volatile("adr x8, wild\nadd x8, x8, x0\nbr x8"); }
u32 tail(u32 x) { return table[x & 1](x); }
u32 goes(u32 k) { static const void *const at[3] = {&&a, &&b, &&c}; goto *at[k % 3]; a: return seen; b: return k * 3; c: return 5; }
void spills(void) { __asm__ volatile("adr x8, 1f\nstr x8, [sp, #-16]!\nldr x9, [sp], #16\nbr x9\n1: nop"); }
u32 paged(u32 k, u32 x) { u32 s = 0; for (u32 i = 0; i < k; i++) { s += seen; if (s & 1) s += squares[x & 3]; } return s; }
'''


@unittest.skipUnless(READY, 'needs clang, ld.lld and pyelftools')
class ImporterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.dir = pathlib.Path(cls.tmp.name)
        cls.env = mock.patch.dict(os.environ, {'CC2LEAN_COHORT': os.environ.get('CC2LEAN_COHORT', str(cls.dir))})
        cls.env.start()  # for these tests only
        (cls.dir / 't.c').write_text(C + 'void host(void) { __asm__ volatile(".inst 0x9ac34c00"); }\n')

    @classmethod
    def tearDownClass(cls):
        cls.env.stop()
        cls.tmp.cleanup()

    def image(self, entry):
        import importer
        obj, elf = self.dir / 't.o', self.dir / f'{entry}.elf'
        subprocess.run([CLANG, '--target=aarch64-unknown-none-elf', '-mgeneral-regs-only', '-Os', '-ffreestanding', '-c', self.dir / 't.c', '-o', obj], check=True)
        subprocess.run([LLD, '-static', '--gc-sections', '-T', ROOT / 'bench/image.ld', '-e', entry, f'--defsym=absent={importer.ABSENT:#x}',
                        obj, '-o', elf], check=True)
        im = importer.Image(elf, entry).explore()
        return im, im.summary(), elf

    def refused(self, entry):
        import importer
        with self.assertRaises(importer.Refused) as e:
            self.image(entry)
        return e.exception.cause

    def test_reach(self):
        im, s, _ = self.image('plain')
        self.assertEqual((s['functions'], len(s['ranges'])), (1, 1))
        im, s, _ = self.image('calls')
        self.assertEqual(s['indirect_targets'], ['inc', 'dec'])
        self.assertEqual(s['functions'], 3)
        self.assertEqual([r['size'] for r in s['ranges'] if r['writable']], [4])
        im, s, _ = self.image('tail')  # the same through a tail call
        self.assertEqual(s['indirect_targets'], ['inc', 'dec'])
        im, s, _ = self.image('jumps')
        self.assertEqual(s['jump_tables'], 1)
        self.assertEqual(len(next(iter(im.tables.values()))), 15)
        im, s, _ = self.image('paged')  # addresses built before the loop and used in it
        self.assertEqual([r['size'] for r in s['ranges'] if r['writable']], [4])
        at = next(a for a, n in im.names.items() if 'squares' in n)
        self.assertIn((at, at + 16), im.data)

    def test_refusals(self):
        self.assertEqual(self.refused('lost'), 'missing symbol')
        for entry in ('wild', 'goes', 'spills'):
            self.assertEqual(self.refused(entry), 'unresolved indirect jump', entry)
        self.assertEqual(self.refused('host'), 'unsupported instruction')

    def test_wrong_function(self):
        import importer
        _, _, elf = self.image('plain')
        with self.assertRaises(importer.Refused):
            importer.Image(elf, 'calls')

    def test_byte_check(self):
        import check_image
        import importer
        im, s, elf = self.image('calls')
        text, data = importer.lean_module(im, s, 'T'), elf.read_bytes()
        self.assertEqual(check_image.check(text, data), sum(r['size'] for r in s['ranges']))
        self.assertIsInstance(check_image.check(text.replace('0x', '0x1', 1), data), str)
        k = text.index('[0x') + 4
        self.assertIsInstance(check_image.check(text[:k] + ('1' if text[k] != '1' else '2') + text[k + 1:], data), str)
        self.assertIsInstance(check_image.check(text, data[:-1] + bytes([data[-1] ^ 1])), str)

    def test_arguments(self):
        """Nine arguments: the last one is on the stack, and small ones have junk above them."""
        try:
            import calls
        except ImportError:
            self.skipTest('needs unicorn')
        ps = [{'kind': 'u8'}, {'kind': 'u64'}, {'kind': 'region', 'mode': 'in'}] + [{'kind': 'i32'}] * 5 + [{'kind': 'u16'}]
        c = calls.Call('T', 0, ps, ([5, 1 << 63, 1, 2, 3, 4, 5, 0xbeef], [b'abc']))
        self.assertEqual((c.regs[0] & 255, c.regs[1], c.regs[2], c.regs[7] & 0xffffffff), (5, 1 << 63, c.addr[0], 5))
        self.assertNotEqual(c.regs[0], 5)
        self.assertEqual((len(c.stack), c.stack[:2], c.sp % 16), (8, b'\xef\xbe', 0))
        self.assertNotEqual(c.stack[2:], bytes(6))


if __name__ == '__main__':
    unittest.main()
