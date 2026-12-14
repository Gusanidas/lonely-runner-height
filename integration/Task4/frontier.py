"""Reproduce the 4.36 Boolean proof from the two pinned Apache-2.0 source trees."""
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FRONTIER = HERE / '.lake/frontier'
BASE = FRONTIER / '.lake/packages/cslib'
TARGET = HERE.parents[1] / 'Height/Task4/Vendor'
ENTRY = 'CslibFrontier.Computability.Circuit.Boolean.Unbounded.BazziRazborovDNF'
IMPORT = re.compile(r'^((?:(?:public|private|meta) )*import )(Cslib[.\w]+)', re.M)
seen = set()


def extract(name, output):
    if name in seen:
        return
    seen.add(name)
    path = Path(*name.split('.')).with_suffix('.lean')
    src = (FRONTIER if name.startswith('CslibFrontier.') else BASE) / path
    code = src.read_text()
    if name == 'Cslib.Init':
        # Batteries.Linter.Basic does not exist on v4.36. No proof uses this linter.
        code = code.replace('public import Cslib.Foundations.Lint.Basic\n', '')
    if name == 'CslibFrontier.Probability.Fooling.Sandwiching':
        # Only the coupled gap predicate and Boolean negation are used. Omit LP
        # duality, hash families, finite fields and k-wise independence.
        lines = code.splitlines(keepends=True)
        code = (''.join(lines[:9]) +
                'public import CslibFrontier.Foundations.BooleanAnalysis.Degree\n'
                'public import Mathlib.Algebra.Order.BigOperators.Expect\n'
                'import Mathlib.Tactic.Linarith\nimport Mathlib.Tactic.Ring\n\n' +
                ''.join(lines[96:104]).replace('BigOperators Matrix','BigOperators') +
                ''.join(lines[120:126] + lines[611:623]) +
                '\nend Cslib.BitString\n\nend\n')
    for _, dep in IMPORT.findall(code):
        extract(dep, output)
    code = IMPORT.sub(r'\1Height.Task4.Vendor.\2', code)
    dest = output / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    header = '-- Adapted for Height.Task4 on Lean 4.36. See integration/Task4/frontier.py.\n'
    dest.write_text(header + code)


if __name__ == '__main__':
    for repo, rev in [(FRONTIER, 'f61f1457a08e0ae33d76abe94d6bc226e7f20bd6'),
                      (BASE, '25276c4f91decbefca686493af028a1319b293a0')]:
        head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
        if head != rev:
            raise SystemExit(f'Unexpected revision in {repo}: {head}')
        subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=repo, check=True)
    with tempfile.TemporaryDirectory(dir=HERE / '.lake') as tmp:
        output = Path(tmp)
        extract(ENTRY, output)
        (output / 'LICENSE').write_bytes((FRONTIER / 'LICENSE').read_bytes())
        subprocess.run(['patch', '-s', '-p1', '-i', HERE / 'frontier.patch'],
                       cwd=output, check=True)

        def files(folder):
            return {p.relative_to(folder): p.read_bytes()
                    for p in folder.rglob('*') if p.is_file()}

        actual, expected = files(TARGET), files(output)
        mismatches = [str(k) for k in actual.keys() | expected.keys()
                      if actual.get(k) != expected.get(k)]
        if mismatches:
            raise SystemExit(f'Vendored files differ: {sorted(mismatches)}')
        print(f'Checked {len(seen)} Boolean modules against both pins and frontier.patch.')
