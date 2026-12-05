#!/usr/bin/env python3
"""Mechanical port of proof files of QuantQJ/oeis-proofs (directory lean-verified/Proofs) to Lean's
module system.
Usage: port.py <checkout of QuantQJ/oeis-proofs> <this repository> <LibDir> <Source>=<Target> ...
Example: port.py ../oeis-proofs . OeisA055246 C2Common=C2Common A055246=Proof
For each file: the leading ordinary comment stays first; then a line `module` and a blank line are
inserted; each `import X` becomes `public import X`, where an import of `Proofs.<Source>` is renamed
to `<LibDir>.<Target>`; a blank line and `@[expose] public section` are inserted after the last
import. Nothing else is touched."""
import os, sys
src, dst, lib = sys.argv[1], sys.argv[2], sys.argv[3]
pairs = [a.split('=') for a in sys.argv[4:]]
ren = {'Proofs.' + s: lib + '.' + t for s, t in pairs}
for s, t in pairs:
    lines = open(os.path.join(src, 'lean-verified', 'Proofs', s + '.lean')).read().split('\n')
    pre = []
    if lines[0].startswith('/-') and not lines[0].startswith('/-!'):
        e = next(i for i, l in enumerate(lines) if l.rstrip().endswith('-/'))
        pre, lines = lines[:e + 1], lines[e + 1:]
    k = 0; last = -1
    while k < len(lines) and (lines[k].startswith('import ') or lines[k].strip() == ''):
        if lines[k].startswith('import '): last = k
        k += 1
    assert last >= 0 and not any(l.startswith('import ') for l in lines[last + 1:]), s
    head = []
    for l in lines[:last + 1]:
        if l.startswith('import '):
            m = l[len('import '):].strip()
            assert m == 'Mathlib' or m in ren, (s, m)
            l = 'public import ' + ren.get(m, m)
        head.append(l)
    out = pre + ['module', ''] + head + ['', '@[expose] public section'] + lines[last + 1:]
    os.makedirs(os.path.join(dst, lib), exist_ok=True)
    open(os.path.join(dst, lib, t + '.lean'), 'w').write('\n'.join(out))
    print('ported', s, '->', lib + '/' + t + '.lean', len(out) - 1 if out[-1] == '' else len(out), 'lines')
