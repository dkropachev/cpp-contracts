"""One positive actual-source/full-store MIR gate; no native target execution.

Only the exact finite CI method is selected. The ordinary lifetime fixture's
other positive/negative bodies remain inputs, and are never run as native code.
"""
import copy
from dataclasses import asdict
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import tempfile
import traceback
import unittest

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / 'tests/fixtures/preservation'
SCOPE = FIXTURES / 'exceptional-scope.json'
CONTRACTS = FIXTURES / 'exceptional-contracts.nonbinding.hpp'
RATTLE = Path('/opt/rattle/rattle')
ANTT = RATTLE / 'build/cargo/release/antt'
CORE = Path('/usr/local/bin/antt-core')
BAZEL = Path('/usr/local/bin/bazel')


def file_hash(path):
    value = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            value.update(block)
    return value.hexdigest()


def write(path, value):
    Path(path).write_text(json.dumps(value, indent=2) + '\n')


def binding_shape(binding):
    """Remove only the two genuinely path/context-dependent provenance fields."""
    result = copy.deepcopy(binding)
    for key in ('input_fingerprint', 'dependency_fingerprint'):
        value = result['profiles']['c++23-dev'].pop(key)
        if not isinstance(value, str) or re.fullmatch('[0-9a-f]{64}', value) is None:
            raise ValueError('missing actual observing-context binding fingerprint')
    return hashlib.sha256(json.dumps(result, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def source_portability(source, scope):
    source = Path(source)
    for name, expected in scope['source_files'].items():
        if file_hash(source / name) != expected:
            raise ValueError('original C++ body/driver bytes changed: ' + name)
    lines = (source / 'src/cases.cc.contracts.hpp').read_bytes().splitlines(keepends=True)
    nonbinding = b''.join(line for line in lines if not line.startswith(b'//@ bind '))
    if nonbinding != CONTRACTS.read_bytes() or hashlib.sha256(nonbinding).hexdigest() != scope['nonbinding_sidecar_sha256']:
        raise ValueError('original complete nonbinding annotation/type/model bytes changed')
    bindings = [json.loads(line[len(b'//@ bind '):]) for line in lines if line.startswith(b'//@ bind ')]
    if (len(bindings) != scope['binding_count'] or len({row['id'] for row in bindings}) != len(bindings)
            or sorted(row['id'] for row in bindings) != scope['all_target_ids']):
        raise ValueError('original complete canonical binding set changed')
    if {row['id']: binding_shape(row) for row in bindings} != scope['binding_nonprovenance_sha256']:
        raise ValueError('binding changed beyond the two observing-context fingerprints')
    return {'original_cpp_bytes_equal': True, 'all_nonbinding_bytes_equal': True,
            'all_other_binding_fields_equal': True, 'bindings': bindings,
            'allowed_provenance_fields': scope['allowed_binding_provenance_fields'],
            'proof_status': 'unproved; portability/input guards only'}


def input_tree(source):
    return {str(path.relative_to(source)): file_hash(path) for path in sorted(Path(source).rglob('*'))
            if path.is_file() and '.git' not in path.relative_to(source).parts}


def program_shape(project, scope):
    project = Path(project)
    layout = json.loads((project / 'specification/inputs/executable-layout.json').read_text())
    context = json.loads((project / 'specification/inputs/ast-context-0.json').read_text())
    rattle = (project / 'src/main.rt').read_text()
    obligations = (project / 'antt/src/Lib.antt').read_text()
    mirror = (project / 'proofs/Lib.antt').read_text()
    if (layout['cells'] != scope['expected_cells'] or len(context['object_relation']) != scope['expected_object_pairs']
            or context['input_relation'] != scope['input_relation']):
        raise ValueError('original ten-object/72-cell/environment relation changed')
    if ('pub fn verified(p0: u32, p1: u64, p2: u64, cell_index: u64) -> u64' not in rattle
            or 'ensures { result ≡ specs.source p0 p1 p2 cell_index }' not in rattle):
        raise ValueError('original machine domain or literal compiler contract changed')
    for name in ('ast_to_ir_context_0', 'ast_to_mir_operand_context_0', 'ir_to_mir_operand'):
        line = next((line for line in obligations.splitlines() if line.startswith(name + ' :')), '')
        expected_domain = ['(p0 : ℕ)', '(p1 : ℕ)', '(p2 : ℕ)']
        if name == 'ir_to_mir_operand':
            expected_domain.append('(cell_index : ℕ)')
        expected_domain.append('p0 < 4294967296')
        actual_domain = [part.strip() for part in line.split(' : ', 1)[-1].split('→')[:-1]]
        if actual_domain != expected_domain:
            raise ValueError('original full uint32/all-Nat source relation domain changed')
    selectors = {int(v) for v in re.findall(r'^pub selector_([0-9]+) ', mirror, re.M)}
    if (selectors != set(range(72)) or 'pub selector_tail ' not in mirror
            or '72 ≤ known.args.cell_index' not in mirror or 'coverage 72 known.args.cell_index' not in mirror
            or 'from Rattle.checked.crate.needs use verified-returns-goal' not in mirror):
        raise ValueError('actual compiler goal/full-store selector/arbitrary tail omitted')
    return {'cells': 72, 'object_pairs': 10, 'input_relation': [0, 1, 2],
            'source_environment_domain': 'ALL Nat p1,p2; only source bound p0<2^32',
            'machine_parameters': 'p0:u32,p1:u64,p2:u64,cell_index:u64',
            'proof_status': 'unproved; generated-input completeness guard only'}


def source_census(check):
    symbol = check['command'][check['command'].index('--show') + 1]
    if (check['status'] != 'checked' or check['exit_code'] != 0
            or file_hash(check['log']) != check['log_sha256']
            or check['command'][check['command'].index('--kernel') + 1] != 'both'):
        raise ValueError('actual source BOTH check is not successful/current')
    lines = Path(check['log']).read_text().splitlines()
    matches = [i for i, line in enumerate(lines) if '"' + symbol + '" :' in line]
    if not matches or 'axioms: none' not in lines[matches[-1] + 1] or lines[-1].strip() != 'passed':
        raise ValueError('exact selected raw type/adjacent no-axioms census missing')
    return {'root': symbol, 'raw_type': lines[matches[-1]], 'census': lines[matches[-1] + 1]}


@unittest.skipUnless(ANTT.is_file() and CORE.is_file() and BAZEL.is_file() and (RATTLE / 'build/rattle').is_file(),
                     'requires accepted full Rattle image; strict CI rejects a skip')
class PreservationFullMirTests(unittest.TestCase):
    def test_original_exceptional_complete_state_to_actual_mir(self):
        # Importing this helper never selects its component/native tests.
        from test_lifetime_components import prepare_source
        retained = os.environ.get('CPP_CONTRACTS_TEST_ARTIFACTS')
        if retained:
            artifacts = Path(retained).resolve()
            artifacts.mkdir(parents=True, exist_ok=False)
        else:
            temporary = tempfile.TemporaryDirectory()
            self.addCleanup(temporary.cleanup)
            artifacts = Path(temporary.name)
        try:
            self.check_positive(artifacts, prepare_source)
        except BaseException as error:
            write(artifacts / 'failure.json', {'error': repr(error), 'traceback': traceback.format_exc(),
                  'scope': 'failed/interrupted positive full gate; never a proof pass or negative witness'})
            raise

    def check_positive(self, artifacts, prepare_source):
        from cpp_contracts.lifetime.evidence import LifetimeEvidence
        from cpp_contracts.preservation.ast import capture
        from cpp_contracts.preservation.receipts import require_same_strategy_receipt
        from cpp_contracts.preservation.source_stage import LiteralStateSourceStrategy
        from cpp_contracts.preservation.state_operand import require_current_literal_operand_inputs
        from cpp_contracts.verification import BuildResources, ProofTools, verify
        from cpp_contracts.verification.check import source_inputs, snapshot
        from cpp_contracts.verification.evidence import stage_reference, validate_history
        from cpp_contracts.verification.strategy import strategy_identity, select_backend, verification_input_fingerprint

        scope = json.loads(SCOPE.read_text())
        actual_as = resource.getrlimit(resource.RLIMIT_AS)
        self.assertEqual(actual_as, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
        write(artifacts / 'process-limits.json', {'RLIMIT_AS': actual_as, 'scope': 'actual positive checker process; no AS bound added'})
        paths, options = prepare_source(artifacts / 'source')
        portable = source_portability(paths[0], scope)
        original_tree = input_tree(paths[0])
        git = ['git', '--no-optional-locks', '-C', str(paths[0])]
        revision = subprocess.check_output([*git, 'rev-parse', 'HEAD'], text=True, timeout=30).strip()
        self.assertEqual(subprocess.check_output([*git, 'status', '--porcelain'], text=True, timeout=30), '')
        (artifacts / 'source-git-log.txt').write_text(subprocess.check_output(
            [*git, 'log', '--format=fuller', '--stat'], text=True, timeout=30))
        write(artifacts / 'portability.json', {**portable, 'source_revision': revision,
              'historical_source_revision': scope['historical_source_revision'], 'source_files': original_tree,
              'revision_policy': 'fresh actual CI context, not relabelled historical674', 'old_proofs_reused': False})
        evidence = LifetimeEvidence(builtin_targets=())
        strategy = LiteralStateSourceStrategy(*paths, source_evidence=evidence, **options)
        tools = ProofTools(RATTLE, ANTT, CORE, BAZEL, timeout=3600,
                           build_resources=BuildResources(jobs=1, memory_mb=12000))
        lock = json.loads(paths[3].read_text())
        identity = strategy_identity(strategy)
        tool_identity = tools.identity(lock, proof_scope='full')
        write(artifacts / 'strategy-before.json', identity)
        write(artifacts / 'tools-before.json', tool_identity)
        before_receipts = []
        before_ast = capture(*paths, builtin_targets=(), builtin_receipts=before_receipts, **options)
        write(artifacts / 'input-ast-before.json', before_ast)
        write(artifacts / 'builtin-before.json', before_receipts)
        ir, contracts, joined = source_inputs(*paths, extension=strategy.extension, source_evidence=evidence,
            evidence_stage='preflight', evidence_directory=artifacts / 'source-evidence-preflight', **options)
        write(artifacts / 'input-ir-before.json', ir)
        write(artifacts / 'input-contracts-before.json', contracts)
        self.assertEqual([p['id'] for p in ir['profiles']], scope['profile_ids'])
        self.assertEqual([(p['status'], len(p['functions'])) for p in ir['profiles']],
                         [('extracted', 84), *[('unexamined', 0)] * 5])
        self.assertEqual(sorted(f['id'] for f in ir['profiles'][0]['functions']), scope['all_target_ids'])
        selected = (('c++23-dev', scope['selected_target']),)
        contract = joined[selected[0]]
        preview = artifacts / 'preflight-generated'
        manifest = strategy.generate(ir, *selected[0], contract, contracts, preview, tools.rattle_root, tools.antt_root)
        manifest = select_backend(manifest, backend=tools.backend, semantics=ir['semantics'], project=preview,
            proof_scope='full', input_fingerprint=verification_input_fingerprint(ir, *selected[0], contract, contracts))
        write(artifacts / 'preflight-manifest.json', asdict(manifest))
        self.assertEqual(list(manifest.source_contracts), scope['source_contracts'])
        program_shape(preview, scope)
        generated = snapshot(preview, proof_scope='full')
        self.assertEqual(set(manifest.files), set(generated))
        write(artifacts / 'preflight-generated.json', generated)
        # One production gate. Fresh source9 are required within this NEW full
        # project; no standalone assessment or old proof/cache/status is reused.
        report = verify(*paths, artifacts / 'assessment', tools, strategy=strategy, source_evidence=evidence,
                        checked_targets=selected, **options)
        after_ir, after_contracts, _ = source_inputs(*paths, extension=strategy.extension, source_evidence=evidence,
            evidence_stage='postflight', evidence_directory=artifacts / 'source-evidence-postflight', **options)
        after_receipts = []
        after_ast = capture(*paths, builtin_targets=(), builtin_receipts=after_receipts, **options)
        write(artifacts / 'input-ir-after.json', after_ir)
        write(artifacts / 'input-contracts-after.json', after_contracts)
        write(artifacts / 'input-ast-after.json', after_ast)
        write(artifacts / 'builtin-after.json', after_receipts)
        self.assertEqual(ir, after_ir)
        self.assertEqual(contracts, after_contracts)
        self.assertEqual(before_ast, after_ast)
        self.assertEqual(before_receipts, after_receipts)
        self.assertEqual(before_receipts, [])
        self.assertEqual(ir, json.loads((artifacts / 'assessment/input-ir.json').read_text()))
        self.assertEqual(contracts, json.loads((artifacts / 'assessment/input-contracts.json').read_text()))
        self.assertEqual(input_tree(paths[0]), original_tree)
        self.assertEqual(source_portability(paths[0], scope), portable)
        self.assertEqual(subprocess.check_output([*git, 'rev-parse', 'HEAD'], text=True, timeout=30).strip(), revision)
        self.assertEqual(subprocess.check_output([*git, 'status', '--porcelain'], text=True, timeout=30), '')
        self.assertEqual(strategy_identity(strategy), identity)
        self.assertEqual(tools.identity(lock, proof_scope='full'), tool_identity)
        require_same_strategy_receipt(identity, artifacts / 'strategy-before.json')
        initial, final = report['source_evidence']['initial'], report['source_evidence']['final']
        validate_history(initial, final)
        post = stage_reference(artifacts / 'source-evidence-postflight')
        validate_history(final, post)
        for reference in (initial, final, post):
            self.assertEqual(reference['identity'], initial['identity'])
            self.assertEqual(reference['ir_fingerprint'], initial['ir_fingerprint'])
        rows = {(p['id'], r['target_id']): r for p in report['profiles'] for r in p['functions']}
        self.assertEqual(set(rows), {('c++23-dev', fid) for fid in scope['all_target_ids']})
        self.assertTrue({'standard-scalar-allocation-v1', 'cxx-scalar-exception-unwinding-v1',
                         'restricted-cpp-ast-state-model-v5'} <= set(report['external_assumptions']))
        self.assertEqual(report['proof_scope'], 'full')
        self.assertEqual(report['status'], 'incomplete')
        self.assertEqual(report['checked_targets'], [list(selected[0])])
        self.assertEqual([p['status'] for p in report['profiles']], ['checked', *['unexamined'] * 5])
        for pair, row in rows.items():
            if pair != selected[0]:
                self.assertEqual((row['outcome'], row['checks'], row['reason']),
                                 ('unproved', {}, 'not selected for proof checking'))
        item = rows[selected[0]]
        self.assertEqual(item['binding']['contract']['predicates'], contract['predicates'])
        project = Path(item['obligations']['source_contract']).parents[2]
        require_current_literal_operand_inputs(project)
        shape = program_shape(project, scope)
        self.assertEqual(snapshot(project, proof_scope='full'), generated)
        self.assertEqual(set(item['manifest']['files']), set(generated))
        self.assertEqual(list(item['manifest']['source_contracts']), scope['source_contracts'])
        context = json.loads((project / 'specification/inputs/ast-context-0.json').read_text())
        observations = [o for p in before_ast['profiles'] if p['id'] == 'c++23-dev'
                        for o in p['observations'] if o['target_id'] == scope['selected_target']]
        self.assertEqual(observations, [context['observation']])
        checks = item['checks']
        self.assertEqual(len(checks), 12)
        self.assertTrue(all(c['status'] == 'checked' and c['exit_code'] == 0 for c in checks.values()), checks)
        censuses = [source_census(c) for name, c in checks.items()
                    if name not in {'source_contract', 'ir_to_rattle_mir', 'backend_action_graph'}]
        self.assertEqual([c['root'] for c in censuses], scope['source_contracts'])
        self.assertEqual(item['outcome'], 'conditional')
        self.assertTrue(checks['ir_to_rattle_mir']['command'])
        self.assertTrue(checks['backend_action_graph']['selected_verdict'])
        write(artifacts / 'receipt.json', {'status': 'selected-positive-full-gate-checked', 'global_status': 'incomplete',
              'selected_outcome': item['outcome'], 'source_revision': revision, 'checked_targets': report['checked_targets'],
              'whole_source_rows': len(rows), 'unselected_rows_unproved': 83, 'source_censuses': censuses, 'checks': checks,
              'source_evidence': {**report['source_evidence'], 'postflight': post}, 'shape': shape, 'generated_inputs': generated,
              'whole_source_ir_contracts_ast_builtin_initial_final_equal': True, 'all_original_clauses_and_other_binding_fields_equal': True,
              'standalone_source_assessments_rerun': 0, 'old_proofs_reused': False, 'negative_checks_run': 0,
              'native_target_execution': False, 'backend_ABI_or_process_assurance': False,
              'scope': 'one original exceptional actual AST/same V/literal/generated Rattle MIR under declared TCB; full issue15 pending'})
