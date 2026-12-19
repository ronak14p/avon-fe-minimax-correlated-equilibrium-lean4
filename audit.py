"""Check coverage of source declarations and Lean's reported dependencies."""
import csv
import hashlib
import re
import subprocess
import sys
from pathlib import Path


def check(condition, msg):
    if not condition:
        raise SystemExit(msg)


def declarations():
    names = []
    for path in sorted(Path('Games').glob('*.lean')):
        ns = []
        source = path.read_text()
        for line in source.splitlines():
            if line.startswith("namespace "):
                ns.extend(line.split()[1].split("."))
            if line.startswith("end "):
                parts = line.split()[1].split(".")
                check(ns[-len(parts):] == parts, f"Namespace mismatch in {path}")
                del ns[-len(parts):]
            if match := re.fullmatch(r'(?:@\[simp\] )?theorem (\w+).*', line):
                names.append(".".join(ns + [match[1]]))
            elif re.search(r'\b(theorem|lemma)\b', line):
                raise ValueError(line)
        check(not ns, f"Namespace left open in {path}")
    check(names and len(set(names)) == len(names), 'Empty or duplicate theorem list')
    return names


names = declarations()
commands = 'import Games\n\n' + ''.join('#print axioms ' + n + '\n' for n in names)
if sys.argv[1:] == ['generate']:
    Path('Audit.lean').write_text(commands)
    sys.exit()
check(Path('Audit.lean').read_text() == commands, "Incomplete audit source")
report = Path('axioms.txt').read_text().strip()
pattern = r"'([\w.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
records = re.findall(pattern, report)
check(not re.sub(pattern, '', report).strip(), 'Unexpected Lean output')
check([name for name, _ in records] == names, 'Incomplete audit output')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
used = set()
for name, deps in records:
    items = {s.strip() for s in deps.split(',') if s.strip()}
    check(items <= allowed, f'Unexpected dependencies in {name}')
    used |= items
print(f"Audited {len(records)} theorems. Dependencies: {', '.join(sorted(used))}")
ledger = list(csv.DictReader(Path('assumptions.tsv').open(), delimiter='\t'))
check(all(len(r) == 4 and all(r.values()) for r in ledger), 'Malformed ledger')
covered = [n for r in ledger for n in r['theorems'].split(',')]
check(sorted(covered) == sorted(n.split('.')[-1] for n in names), 'Ledger coverage mismatch')
pages = subprocess.check_output(['pdfinfo','main.pdf'], text=True)
count = int(re.search(r'Pages:\s+(\d+)', pages)[1])
check(11 <= count <= 14, 'Page count outside range')
print(f'{count} pages, {len(ledger)} assumption groups')
pdf_text = subprocess.check_output(['pdftotext','main.pdf','-'], text=True)
bad = re.compile(re.escape(str(Path.home())) + r'|[A-Za-z0-9._+-]+@[a-zA-Z0-9.-]+\.[A-Za-z]{2,}')
files = sorted(p for p in Path('.').rglob('*') if p.is_file() and
               p.parts[0] not in {'.lake','.git','__pycache__'} and p.name != 'SHA256SUMS.txt')
checks = []
for path in files:
    data = path.read_bytes()
    content = pdf_text + pages if path.suffix == '.pdf' else data.decode()
    check(not bad.search(content), f'Unexpected identifying string in {path}')
    checks.append(f'{hashlib.sha256(data).hexdigest()}  {path}\n')
Path('SHA256SUMS.txt').write_text(''.join(checks))
