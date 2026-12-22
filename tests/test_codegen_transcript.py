import unittest

from cpp_contracts.executable.codegen.actions import BackendError
from cpp_contracts.executable.codegen.transcript import kernel_observations


SUMMARY = ('"/one": 3 modules checked; left for last: 1 large proof; not checked: '
           '0 files with statements alone, 0 second files with the same items; not read: 0 other files')
OTHER = ('"/two": 0 modules checked; not checked: 0 files with statements alone, '
         '1 second file with the same items; not read: 0 other files')
CENSUS = '-- it rests on 3 other items; items that took an answer from native code: 1; axioms: none'
GUARD = ('antt-core: these have no proof, and --allow-axioms (names with no quotes, a comma between two) '
         'does not name them: "Prim.Axiom.ac", "Prim.Axiom.lem"')
LINES = ['kernel: new', SUMMARY, OTHER, 'kernel: proved', SUMMARY, OTHER, 'checked: 42 items',
         '', '"A.test" {𝓁 κ} : "A.type"', CENSUS, '', 'sealed "B.test" : "B.type"', CENSUS]


def read(lines, code=0, **options):
    raw = ('\n'.join(lines) + '\n').encode() if isinstance(lines, list) else lines
    args = dict(roots=['A.test', 'B.test'], directories=['/one', '/two'], whole_exit=code)
    return kernel_observations(raw, **{**args, **options})


class TranscriptTests(unittest.TestCase):
    def test_sealed_dependency_requires_exact_type_and_unfolding(self):
        first = LINES[:8] + ['"A.test" {𝓁} : "A.type"', CENSUS, '']
        view = 'sealed "A.test" {𝓁} : Sub ("A.type") [Υ "A.@{test}" ↦ "A.test.@unfolding" {𝓁} *]'
        report = read(first + [view, ''] + LINES[11:])
        self.assertEqual(len(report['root_records']), 2)
        for changed in [view.replace('A.type', 'B.type'), view.replace('@{test}', '@{other}'),
                        view.replace('A.test.@', 'B.test.@'), view.replace('𝓁', 'κ'), view + ' extra']:
            with self.subTest(changed=changed), self.assertRaises(BackendError):
                read(first + [changed, ''] + LINES[11:])
        with self.assertRaises(BackendError):
            read(first + [view, CENSUS] + LINES[11:])

    def test_report_observations_only(self):
        report = read(LINES)
        self.assertEqual(report['outcome'], 'unproved')
        self.assertFalse(report['global_rejection'])
        self.assertEqual(report['checked_items'], 42)
        first, second = report['root_records']
        self.assertEqual(first['raw_statement_line'], 9)
        self.assertEqual(first['statement'], LINES[8])
        self.assertEqual(second['statement'], LINES[11])
        self.assertEqual(second['native_dependencies'], 1)
        self.assertEqual(second['dependencies'], 3)

    def test_dependency_definitions_are_not_root_observations(self):
        definition = [LINES[8], '"A.test" = λ x. x']
        lines = LINES[:7] + definition + LINES[7:10] + definition + LINES[10:]
        self.assertEqual(read(lines)['root_records'][0]['raw_statement_line'], 11)
        for bad in (['"A.test" {𝓁 κ} : "other"', definition[1]],
                    [LINES[8], '"C.test" = λ x. x'], [LINES[8], '"A.test" = ']):
            with self.subTest(bad=bad), self.assertRaises(BackendError):
                read(LINES[:7] + bad + LINES[7:])
        with self.assertRaises(BackendError):
            read(LINES[:7] + definition + LINES[10:])

    def test_terminal_rejection_is_preserved(self):
        report = read(LINES + [GUARD], 1)
        self.assertEqual(report['kernel_exit'], 1)
        self.assertTrue(report['global_rejection'])
        self.assertEqual(report['outcome'], 'unproved')

    def test_refuse_missing_duplicate_or_reordered_phase_evidence(self):
        for lines in [LINES[3:], LINES[:3] + LINES, LINES[:3] + LINES[4:],
                      LINES[:4] + [OTHER, SUMMARY] + LINES[6:], LINES[:6] + LINES[7:],
                      LINES[:7] + [SUMMARY] + LINES[7:], LINES[:7] + LINES[6:]]:
            with self.subTest(lines=lines), self.assertRaises(BackendError):
                read(lines)
        for changed in ['1 file with statements alone', '0 files with statements alone, limited']:
            with self.subTest(changed=changed), self.assertRaises(BackendError):
                read([line.replace('0 files with statements alone', changed) for line in LINES])

    def test_refuse_misassociated_census(self):
        for lines in [LINES[:-1], LINES[:8] + LINES[11:] + LINES[8:10],
                      LINES[:8] + [LINES[8]] + LINES[8:], LINES[:9] + [''] + LINES[9:],
                      LINES[:9] + [CENSUS.replace('none', '"assumed"')] + LINES[10:],
                      LINES[:8] + ['"A.test.extra" : foo'] + LINES[9:],
                      LINES[:8] + ['"A.test" = let x : foo'] + LINES[9:],
                      LINES + ['"C" : Other', CENSUS]]:
            with self.subTest(lines=lines), self.assertRaises(BackendError):
                read(lines)

    def test_exit_must_match_final_diagnostic(self):
        for code, tail in [(True, [GUARD]), (False, []), (124, []), (-9, []), (0, [GUARD]),
                           (1, []), (1, [GUARD, GUARD]), (1, [GUARD, 'more']),
                           (1, ['antt-core: other failure', GUARD]), (1, [GUARD + 'x'])]:
            with self.subTest(code=code, tail=tail), self.assertRaises(BackendError):
                read(LINES + tail, code)

    def test_reject_bad_framing_and_ambiguous_inputs(self):
        for raw in [b'\xff\n', b'\x00\n', '\n'.join(LINES).encode(), b'\r\n', None]:
            with self.subTest(raw=raw), self.assertRaises(BackendError):
                read(raw)
        for args in [dict(roots=[]), dict(roots=['A.test'] * 2), dict(roots=['B.test', 'A.test']),
                     dict(directories=['/two', '/one']), dict(directories=['/one'] * 2)]:
            with self.subTest(args=args), self.assertRaises(BackendError):
                read(LINES, **args)
