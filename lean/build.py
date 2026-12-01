"""Build selected Lean modules against an existing Mathlib checkout, offline."""
from pathlib import Path
import argparse
import os
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--mathlib', type=Path, required=True)
parser.add_argument('--modules', nargs='+', help='Module names or unique file stems')
args = parser.parse_args()
root = Path(__file__).resolve().parent
mathlib = args.mathlib.resolve()
output = root / '.lake/build/lib/lean'
paths = [output, mathlib / '.lake/build/lib/lean']
for checkout in (mathlib, root):
    paths += sorted((checkout / '.lake/packages').glob('*/.lake/build/lib/lean'))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))

sources = {
    '.'.join(path.relative_to(root).with_suffix('').parts): path
    for path in [*root.glob('*.lean'), *(root / 'F4Proofs').rglob('*.lean')]
    if '.ipynb_checkpoints' not in path.parts
}
built = set()


def build(name):
    if name in built:
        return
    source = sources[name]
    for dep in re.findall(r'^(?:public\s+)?import\s+([\w.]+)', source.read_text(), re.M):
        if dep in sources:
            build(dep)
    target = output / source.relative_to(root).with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    print('Building', name, flush=True)
    subprocess.run(['lean', '-o', str(target), str(source)], cwd=root, env=env, check=True)
    built.add(name)


for requested in args.modules or []:
    if requested in sources:
        build(requested)
        continue
    stem = requested.rsplit('.', 1)[-1] if requested.startswith(('F4Support.', 'SquareMQ.')) else requested
    matches = [name for name, path in sources.items() if path.stem == stem]
    if len(matches) != 1:
        parser.error(f'Unknown or ambiguous module: {requested}')
    build(matches[0])
build('F4Support')
