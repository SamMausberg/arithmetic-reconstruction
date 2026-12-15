"""Keep the extracts synchronized with the typeset volume.

Run once after building the volume. Run with --check after building the
extracts. The shared material is included directly in both documents.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1] / 'manuscript'


def labels(doc):
    aux = (ROOT / 'build' / (doc+'.aux')).read_text(encoding='utf8')
    return dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}', aux))


def put(name, lines):
    target = ROOT / (name+'.tex')
    new = '\n'.join(lines).rstrip()+'\n'
    if not target.exists() or new != target.read_text(encoding='utf8'):
        target.write_text(new, encoding='utf8')


book = labels('Arithmetic-reconstruction')
if '--check' in sys.argv:
    note = labels('Finite-witnesses')
    shared = {key for key in book if key.startswith('fw:')}
    if shared != {key for key in note if key.startswith('fw:')}:
        sys.exit('Shared labels differ between the volume and the extracts')
    compare = {k for k in note if k != 'refbegin'}
    wrong = [k for k in compare if book.get(k) != note[k]]
    if wrong:
        sys.exit('Reference mismatch: ' + ', '.join(wrong))
    print(f'All {len(compare)} common labels agree, including the chapter and result numbers.')
    sys.exit(0)

chapters = ROOT / 'chapters/witnesses'
references = set()
for path in [*chapters.glob('*.tex'), *(ROOT/'openings').glob('1[5-8].tex')]:
    for kind, target in re.findall(r'\\AR(unit|ref|thm)\{(.*?)\}', path.read_text(encoding='utf8')):
        references.add(('unit:' if kind == 'unit' else '') + target)
put('book-numbers', [
    '% Printed references to earlier chapters of Arithmetic reconstruction.',
    *(r'\expandafter\def\csname book-'+k+r'\endcsname{'+book[k]+'}' for k in sorted(references))
])
lines = []
for file, title in [('storage', 'Exact storage for four readers'),
                    ('tensor', 'Tensor powers of a list of subspaces'),
                    ('arithmetic', 'Weights and kernel thresholds')]:
    src = (chapters / (file+'.tex')).read_text(encoding='utf8')
    keys = re.findall(r'\\label\{([^}]+)\}', src)
    first = book[keys[0]].split('.')[0]
    lines.append(r'\clearpage\thispagestyle{start}\newmark{'+title+'}')
    lines.append(r'\pdfbookmark[0]{From Chapter '+first+': '+title+'}{extract'+first+'}')
    counters = {'chapter': int(first)}
    for kind, code in [('section','sec'), ('theorem','thm'), ('equation','eq')]:
        key = next((k for k in keys if k.startswith('fw:'+code+':')), None)
        counters[kind] = int(book[key].split('.')[1])-1 if key else 0
    lines.append(''.join(r'\setcounter{'+k+'}{'+str(v)+'}' for k,v in counters.items()))
    lines.extend([r'\begingroup',r'\input{chapters/witnesses/macros}',
                  r'\input{chapters/witnesses/'+file+'}',r'\endgroup'])
put('extracts', lines)

