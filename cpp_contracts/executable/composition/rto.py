"""Untrusted bounded RTO data extraction; checksums/decoder equalities need kernel proof.

Every file byte is retained. Python structural parsing is candidate generation,
not the reference decoder, source origin, or a CanLink/IsPiece witness.
"""
from pathlib import Path
import hashlib
from ..encoding import checksum
from .capture import CompositionError

class Refusal(CompositionError):
    """The bounded candidate grammar cannot represent this input."""
    pass

class Reader:

    def __init__(self, data, base=0):
        self.data = data
        self.at = 0
        self.base = base

    def take(self, n):
        if type(n) is not int or n < 0 or n > len(self.data) - self.at:
            raise Refusal('truncated candidate at ' + str(self.base + self.at))
        start = self.at
        self.at += n
        return self.data[start:self.at]

    def word(self, n):
        return int.from_bytes(self.take(n), 'little')

    def compact(self):
        n = self.word(1)
        if n == 255:
            n = self.word(4)
            if n < 255:
                raise Refusal('noncanonical compact')
        return n

    def listed(self, f):
        n = self.compact()
        if n > len(self.data) - self.at:
            raise Refusal('list count beyond bounded data')
        return [f() for _ in range(n)]

    def packed(self, n=4):
        return self.take(self.word(n))

    def text(self):
        raw = self.take(self.compact())
        raw.decode('utf8', errors='strict')
        return list(raw)

    def done(self):
        if self.at != len(self.data):
            raise Refusal('candidate has trailing payload at ' + str(self.base + self.at))

    def words(self):
        raw = self.packed()
        if len(raw) % 8:
            raise Refusal('restricted candidate requires complete words')
        return [int.from_bytes(raw[i:i + 8], 'little') for i in range(0, len(raw), 8)]

    def symbol(self):
        tag = self.word(1)
        kinds = ['Function', 'Static', 'ThreadLocal', 'Runtime', 'Marker', 'Recipe', 'Thunk', 'Descriptors', 'Shortcut']
        if tag >= len(kinds):
            raise Refusal('unknown Symbol')
        if tag == 3:
            tag = self.word(1)
            names = ['Start', 'Overflow', 'MapPages', 'UnmapPages', 'Spawn', 'Wait', 'Wake', 'Copy', 'Settings', 'SystemCall', 'Table', 'IgnoreAction', 'Panic', 'Fill', 'Compare', 'RemapPages', 'Remainder']
            if tag >= len(names):
                raise Refusal('unknown Runtime')
            return ['Runtime', names[tag]] + ([self.word(8)] if tag == 9 else [self.word(1)] if tag == 10 else [])
        if tag == 4:
            tag = self.word(1)
            names = ['LoadAddress', 'PointersStart', 'PointersEnd', 'LocalsStart', 'LocalsEnd', 'FirstLocal', 'LocalsAlign']
            if tag >= len(names):
                raise Refusal('unknown Marker')
            return ['Marker', names[tag]]
        return [kinds[tag], self.word(8)]

    def declaration(self):
        return {'symbol': self.symbol(), 'name': self.text(), 'interface': list(self.packed())}

    def field(self):
        tag = self.word(1)
        names = ['Near', 'FarLow', 'FarHigh', 'WordLow', 'WordHigh', 'Address', 'NearOrStub', 'AddressOrStub']
        if tag >= len(names):
            raise Refusal('unknown relocation Field')
        return [names[tag]] + ([self.word(1)] if tag == 5 else [self.word(4)] if tag in [6, 7] else [])

    def relocation(self):
        return {'offset': self.word(4), 'field': self.field(), 'target': self.symbol()}

    def pointer(self):
        return {'offset': self.word(8), 'target': self.symbol(), 'addend': self.word(8)}

    def contents(self):
        tag = self.word(1)
        names = ['Code', 'Constant', 'Variable', 'Zeroed', 'ThreadLocal', 'Cache']
        if tag >= len(names):
            raise Refusal('unknown Contents')
        if tag == 0:
            raw = self.packed()
            relocs = self.listed(self.relocation)
            if any((x['offset'] + (7 if x['field'][0] in ['Address', 'AddressOrStub'] else 4) > len(raw) for x in relocs)):
                raise Refusal('relocation outside code')
            return {'kind': 'Code', 'bytes': list(raw), 'relocations': relocs}
        if tag in [1, 2]:

            remaining = 65536

            def run():
                nonlocal remaining
                raw = self.packed(8)
                zeros = self.word(8)
                if len(raw) + zeros > remaining:
                    raise Refusal('rope span above64KiB')
                remaining -= len(raw) + zeros
                return raw + b'\x00' * zeros
            raw = b''.join(self.listed(run))
            return {'kind': names[tag], 'bytes': list(raw), 'pointers': self.listed(self.pointer), 'align': self.word(8)}
        return {'kind': names[tag], 'size': self.word(8), 'align': self.word(8)}

    def definition(self):
        return {'declaration': self.declaration(), 'contents': self.contents()}

def data_file(data, decode):
    if len(data) < 8:
        raise Refusal('missing file checksum')
    if checksum(data[:-8]) != data[-8:]:
        raise Refusal('object file component checksum differs')
    r = Reader(data[:-8])
    value = decode(r)
    r.done()
    return value

def reify_object(path):
    return _read_object(path, limit=65536, visit=None)


def _read_object(path, *, limit, visit):
    """Keep small literals for proof generation or visit one checked block at a time."""
    path = Path(path).resolve(strict=True)
    if not path.is_file():
        raise Refusal('RTO input is not a regular file')
    if path.stat().st_size > limit:
        raise Refusal(f'RTO bound{limit // 1024}KiB')
    with path.open('rb') as stream:
        raw = stream.read(limit + 1)
    if len(raw) > limit:
        raise Refusal(f'RTO bound{limit // 1024}KiB')
    line, sep, rest = raw.partition(b'\n')
    parts = line.split(b' ')
    if not sep or len(parts) != 3 or parts[0] != b'rattle' or (parts[2] != b'object'):
        raise Refusal('not object envelope')
    if not parts[1] or not parts[1].isascii():
        raise Refusal('invalid compiler source hash')
    r = Reader(rest, len(line) + 1)
    encoded_versions = r.packed(8)

    def versions(rr):
        return {'own': rr.listed(lambda: [rr.text(), rr.word(8)]), 'used': rr.listed(lambda: [rr.text(), rr.word(8)])}
    versions_ = data_file(encoded_versions, versions)
    limits_file = r.take(12)
    depth = data_file(limits_file, lambda rr: rr.word(4))
    offset = len(line) + 1 + r.at
    payload = r.take(len(r.data) - r.at)
    if len(payload) < 24:
        raise Refusal('missing listing footer')
    head_len = data_file(payload[-24:-12], lambda rr: rr.word(4))
    whole_len = data_file(payload[-12:], lambda rr: rr.word(4))
    if not 0 < head_len <= whole_len <= len(payload) - 24:
        raise Refusal('invalid listing bounds')
    front = payload[:len(payload) - 24 - whole_len]
    tail = payload[len(front):]
    head = tail[-24 - head_len:-24]

    def listed(rr):
        finder = [rr.words() for _ in range(5)]
        loose = rr.listed(lambda: rr.word(4))
        marked = rr.listed(lambda: [rr.word(8), rr.word(8), rr.word(8)])
        waiting = rr.listed(lambda: [rr.word(8), rr.listed(lambda: rr.word(8))])
        imports = rr.listed(lambda: {'symbol': rr.symbol(), 'sum': rr.word(8), 'start': rr.word(4), 'end': rr.word(4)})
        return {'finder_words': finder, 'loose': loose, 'marked': marked, 'waiting': waiting, 'imports': imports, 'front': rr.word(8), 'declared': rr.word(4)}
    listing = data_file(head, listed)
    if listing['front'] != len(front) or listing['declared'] > len(tail) - 24 - head_len:
        raise Refusal('listing front/declarations out of range')
    declared = tail[:listing['declared']]
    listing_imports = []
    cursor = 0
    for row in listing['imports']:
        if not cursor == row['start'] < row['end'] <= len(declared):
            raise Refusal('listing import span')
        rr = Reader(declared[row['start']:row['end']])
        declaration = rr.declaration()
        rr.done()
        # compiler/backend/object/src/directory.rt, Declaration::sum
        name = int.from_bytes(checksum(bytes(declaration['name'])), 'little')
        interface = int.from_bytes(checksum(bytes(declaration['interface'])), 'little')
        if row['symbol'] != declaration['symbol'] or row['sum'] != (3 * name + interface) % (1 << 64):
            raise Refusal('listing import symbol or sum differs')
        listing_imports.append(declaration)
        cursor = row['end']
    if cursor != len(declared):
        raise Refusal('unaccounted listing declaration bytes')
    if len(front) < 12:
        raise Refusal('missing object index footer')
    index_len = data_file(front[-12:], lambda rr: rr.word(4))
    if not 0 < index_len <= len(front) - 12:
        raise Refusal('index length')
    index_file = front[-12 - index_len:-12]

    def index(rr):
        return {'imports': rr.listed(rr.declaration), 'lengths': rr.words(), 'checksums': list(rr.packed())}
    idx = data_file(index_file, index)
    block_data = front[:-12 - index_len]
    at = 0
    defs = []
    blocks = []
    if sum(idx['lengths']) != len(block_data):
        raise Refusal('incomplete/extra object blocks')
    checksums = bytearray()
    def visit_block(reader, ordinal):
        count = reader.compact()
        if count > len(reader.data) - reader.at:
            raise Refusal('definition count beyond bounded block')
        for position in range(count):
            visit(ordinal, position, reader.definition())

    for ordinal, length in enumerate(idx['lengths']):
        block = block_data[at:at + length]
        checksums.extend(block[-8:])
        if visit is None:
            values = data_file(block, lambda rr: rr.listed(rr.definition))
            defs += values
            blocks.append({'offset': offset + at, 'length': length, 'literal': list(block), 'definitions': values})
        else:
            data_file(block, lambda rr: visit_block(rr, ordinal))
        at += length
    if list(checksums) != idx['checksums']:
        raise Refusal('stored checksum list does not select these blocks')
    if listing_imports != idx['imports']:
        raise Refusal('listing and index import candidate mismatch')
    if visit is not None:
        return {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw),
                'compiler': parts[1].decode('ascii'), 'depth': depth,
                'versions': versions_, 'imports': idx['imports'], 'blocks': len(idx['lengths'])}
    return {'kind': 'untrusted-complete-small-RTO-candidate', 'file': str(path), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw), 'literal': list(raw), 'envelope': {'compiler_source_hash': parts[1].decode('ascii'), 'kind': 'object', 'versions_literal': list(encoded_versions), 'versions_candidate': versions_, 'limits_literal': list(limits_file), 'max_type_depth_candidate': depth, 'object_payload_offset': offset}, 'object': {'definitions': defs, 'imports': idx['imports']}, 'object_payload_literal': list(payload), 'front_literal': list(front), 'listing_tail_literal': list(tail), 'index_literal': list(index_file), 'index': idx, 'blocks': blocks, 'listing_head_literal': list(head), 'listing_candidate': listing, 'listing_import_candidates': listing_imports, 'checked_roots': [], 'outcome': 'unproved', 'checksum_validation': 'component file checksums and import sums matched; page data and kernel decoder equalities remain unproved', 'origin': 'Absent from RTO; not an IsPiece/HasOrigin witness.'}
