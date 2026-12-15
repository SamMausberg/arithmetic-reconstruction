"""Verify the edition's source addresses and digests with the Python standard library."""
import csv
import json
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import re
from zipfile import ZipFile

csv.field_size_limit(32 * 1024 * 1024)  # Some reflected certificates have long types.

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ZipFile(ROOT / 'audit/history/Source-history.zip')
NAMES = set(ARCHIVE.namelist())


def read(name):
    with (ROOT / 'audit' / (name + '.csv')).open(encoding='utf-8-sig', newline='') as fh:
        return list(csv.DictReader(fh))


@lru_cache(maxsize=None)
def source(file, version=None):
    if version is None:
        raw = (ROOT / file).read_bytes()
    else:
        key = version + '/' + file
        raw = ARCHIVE.read(key if key in NAMES else 'shared/' + file)
    return raw.decode('utf8').splitlines()


def check(test, row):
    if not test:
        raise ValueError(row)


# Check the reverse direction too. Reconstruct the list of source files
# from each original tree, including the subdirectory of figure inputs.
check(ARCHIVE.testzip() is None, 'Source archive checksum')
kinds = ('proof|lemma|theorem|proposition|example|corollary\\*?|definition|'
         'principal|opening|firstmain|secondmain|mainthm|headline|mainresult|'
         'first|wmopening|cmopening')
begins = re.compile(r'\\begin\{(' + kinds + r')\}')
bibrows = read('history/bibliography')
for edition in ('1', '2'):
    files = sorted({k.split('/', 1)[1] for k in NAMES if
                    k.startswith((edition + '/src/', 'shared/src/')) and k.endswith('.tex')})
    labels, results, keys = Counter(), Counter(), Counter()
    for path in files:
        for no, line in enumerate(source(path, edition),1):
            for lab in re.findall(r'\\label\{([^}]+)\}',line):
                labels[path,no,lab] += 1
            for _ in begins.findall(line):
                results[path,no] += 1
            for key in re.findall(r'\\bibitem\{([^}]+)\}',line):
                keys[path,key] += 1
    table = Counter((r['File'],int(r['Line']),r['Original label'])
                    for r in read('history/Labels') if r['Attachment']==edition)
    index = Counter((r['Source'],int(r['Line'])) for r in read('history/Origins')
                    if r['Attachment']==edition)
    cited = Counter((r['original_source'],r['old_key']) for r in bibrows
                    if edition in r['upload'] and r['old_key']!='inline')
    check(labels==table, ('Label coverage',labels-table,table-labels))
    check(results==index, ('Results coverage',results-index,index-results))
    check(keys==cited, ('Bibliography coverage',keys-cited,cited-keys))
    print('Attachment',edition,':',sum(labels.values()),'source labels,',
          sum(results.values()),'statement and proof environments,',
          sum(keys.values()),'bibliography items. Complete index coverage.')
bookfiles = [ROOT/'manuscript/opening.tex']+list((ROOT/'manuscript/chapters').rglob('*.tex'))
current = Counter((p.relative_to(ROOT).as_posix(),no)
                  for p in bookfiles for no,line in enumerate(p.read_text().splitlines(),1)
                  for _ in begins.findall(line))
check(current == Counter((r['File'],int(r['Line'])) for r in read('Results')),
      'Current environment coverage')

for row in read('history/Labels'):
    lines = source(row['File'], row['Attachment'])
    check(r'\label{' + row['Original label'] + '}' in lines[int(row['Line']) - 1], row)
print('All original label addresses match the two source snapshots.')

ids = {row['ID'] for row in read('Results')}
for name in ('Results', 'Origins'):
    rows = read('history/Origins' if name == 'Origins' else name)
    for row in rows:
        if name == 'Origins':
            lines = source(row['Source'], row['Attachment'])
            keys = row['Result ID'].split()
            check(keys and all(key in ids for key in keys), row)
        else:
            lines = source(row['File'])
        block = '\n'.join(lines[int(row['Line']) - 1:int(row['End'])])
        spans = re.finditer(r'\\begin\{([a-z]+\*?)\}.*?\\end\{\1\}', block, flags=re.S)
        check(any(sha256(m.group().encode()).hexdigest() == row['SHA256'] for m in spans), row)
    print(len(rows), name, 'spans verified against the recorded source bytes.')
print('All result IDs in Origins.csv resolve.')
ARCHIVE.close()

def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def records(path):
    with path.open(encoding='utf-8-sig', newline='') as stream:
        yield from csv.DictReader(stream)


def labels_in(path, text):
    return [(path, i, key) for i, line in enumerate(text.splitlines(), 1)
            for key in re.findall(r'\\label\{([^}]+)\}', line)]


history = ROOT / 'audit/history'
local_sources = [r for r in read('Citation-checks') if r['Basis of identification'] == 'Supplied item']
for row in local_sources:
    location = row['Evidence or archive path']
    if location.startswith('Source-history.zip / '):
        check(location.removeprefix('Source-history.zip / ') in NAMES, row)
    else:
        path = (ROOT / location).resolve()
        check(path.is_relative_to(ROOT) and path.is_file(), row)
print(len(local_sources), 'cited files located in the collection and its source archive.')

notes = read('Witness-labels')
old_labels, new_labels = Counter(), Counter()
with ZipFile(history / 'Paper-and-checks.zip') as paper:
    for name in paper.namelist():
        if name.startswith('paper/source/') and name.endswith('.tex'):
            old_labels.update(labels_in(name[6:], paper.read(name).decode()))
    # The note's final section on sources and verification is now in the guides.
    check(old_labels.pop(('source/boundary.tex', 2, 'sec:boundary')) == 1, 'Source appendix')
for path in (ROOT / 'manuscript/chapters/witnesses').glob('*.tex'):
    new_labels.update(x for x in labels_in(str(path.relative_to(ROOT)), path.read_text())
                      if x[2].startswith('fw:'))
check(old_labels == Counter((r['Note source'], int(r['Original line']), r['Original label'])
                             for r in notes if r['Original label']), 'Original note labels')
check(new_labels == Counter((r['File'], int(r['Line']), r['Current label'])
                             for r in notes), 'Integrated note labels')
for r in notes:
    if r['Original label']:
        check('fw:' + r['Original label'] == r['Current label'], r)
print(sum(old_labels.values()), 'mathematical labels from the note and', len(notes),
      'current labels agree with their source addresses.')

lean = ROOT / 'lean'
audit = lean / 'audit'
origin = list(records(lean / 'Origins.csv'))
inputs = {r['Source']: r['SHA256'] for r in records(audit / 'Inputs.csv')}
for path, expected in inputs.items():
    check(digest(lean / path) == expected, path)
modules = {r['Module']: r for r in records(audit / 'Modules.csv')}
check(set(modules) == {'Arithmetic'} | {r['Module'] for r in origin}, 'Lean module coverage')
check({r['Source'] for r in modules.values()} == {s for s in inputs if s.endswith('.lean')},
      'Verified Lean sources')
for r in modules.values():
    check(inputs[r['Source']] == r['SHA256'], r)
for r in origin:
    check(modules[r['Module']]['Source'] == r['Source'] and
          inputs[r['Source']] == r['Current SHA256'], r)
for name in sorted({r['Origin'] for r in origin} - {'Added here'}):
    with ZipFile(history / name) as archive:
        check(archive.testzip() is None, name)
        src = [r for r in origin if r['Origin'] == name]
        check({r['Original file'] for r in src} == {s for s in archive.namelist() if s.endswith('.lean')},
              ('Lean files from', name))
        for r in src:
            check(sha256(archive.read(r['Original file'])).hexdigest() == r['Original SHA256'], r)
        print(len(src), 'Lean sources matched to', name)
report = json.loads((audit / 'Verification.json').read_text())
check(len(modules) == report['local_modules'], 'Local module total')
check(sum(int(r['Declarations']) for r in modules.values()) == report['local_declarations'],
      'Declaration total')
check(set(report['transitive_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}, 'Axioms')
check(report.get('warnings_as_errors') is True and report.get('local_build') == 'fresh',
      'The release inventory must come from make proofs with warnings treated as errors.')
counts = Counter(r['Module'] for r in records(audit / 'Statements.csv'))
check(sum(counts.values()) == report['theorem_constants'] and
      counts == Counter({m: int(r['Theorem constants']) for m, r in modules.items()}),
      'Theorem inventory')
print(len(inputs), 'inputs agree with the fresh Lean build, including', len(modules), 'modules.')

index = read('Proof-index')
numbers = {r['Number']: r for r in read('Results')
           if r['File'].startswith('manuscript/chapters/witnesses/') and r['Kind'] != 'proof'}
check(len(index) == len(numbers) and {r['Result'] for r in index} == set(numbers),
      'Statement index coverage')
extract = {r['PDF destination']: r['Extract page'] for r in notes}
for r in index:
    t = numbers[r['Result']]
    check((r['Book'], r['TeX'], r['Extracts']) ==
          (t['Page'], t['File'] + '#L' + t['Line'], extract[t['PDF destination']]), r)
    if r['Lean entry points']:
        for link in r['Lean entry points'].split('; '):
            path, _, line = link.partition('#L')
            check(path in inputs and (not line or 0 < int(line) <= len(source('lean/' + path))), link)
print(len(index), 'statements matched to the book, extracts and source files.')
print('PASS')
