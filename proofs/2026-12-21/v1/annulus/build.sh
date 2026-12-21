#!/bin/sh
# Check the exact sources, compile in dependency order, then replay each module.
# Requires Git, Python 3.9+, Lean 4.35.0, leanchecker and a built Mathlib checkout.
# MATHLIB_ROOT points at mathlib4. For a sibling-package layout set LAKE_PACKAGES
# to the directory containing Mathlib's dependency checkouts.
# With elan and the tools above, prepare the dependency in a separate folder.
# git clone https://github.com/leanprover-community/mathlib4.git mathlib4
# git -C mathlib4 checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679
# (cd mathlib4 && lake exe cache get)
# MATHLIB_ROOT="$PWD/mathlib4" sh build.sh
# Study and instructions at https://math.hopperlabs.ai/results/annulus/
# The following license applies to these Lean sources and this script.
# MIT License
#
# Copyright (c) 2026 HopperLabs
#
# Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
# associated documentation files (the "Software"), to deal in the Software without restriction, including
# without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
# following conditions:
#
# The above copyright notice and this permission notice shall be included in all copies or substantial
# portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
# LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
# EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
# IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
# USE OR OTHER DEALINGS IN THE SOFTWARE.
set -eu
cd "$(dirname "$0")"
: "${MATHLIB_ROOT:?Set MATHLIB_ROOT to the pinned, built mathlib4 checkout}"
test "$(git -C "$MATHLIB_ROOT" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679 || {
  echo 'Expected Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679' >&2
  exit 1
}
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
lean --version | grep 'version 4.35.0,.*eb6cafb7290e'
export PATH="$(lean --print-prefix)/bin:$PATH"
command -v leanchecker >/dev/null
python3 -IB - <<'PY'
from pathlib import Path
import hashlib, os, re, subprocess, tempfile

def require(condition, reason):
    if not condition:
        raise SystemExit(reason)

order = 'CheckedNat CheckedTable Annulus AfterAnnulus RadiusRegimes Cartesian'.split()
libraries = [Path(os.environ['MATHLIB_ROOT']).resolve()]
require((libraries[0]/'.lake/build/lib/lean/Mathlib.olean').is_file(), 'Build Mathlib first')
packages = Path(os.environ.get('LAKE_PACKAGES', libraries[0]/'.lake/packages'))
libraries.extend(sorted(p for p in packages.iterdir() if p.is_dir() and p.resolve()!=libraries[0]))
sums = {name:sha for sha,name in (s.split('  ',1) for s in Path('sources.sha256').read_text().splitlines())}
require(set(sums) == {n+'.lean' for n in order} == {p.name for p in Path('.').glob('*.lean')}, 'Unexpected source inventory')
with tempfile.TemporaryDirectory(prefix='lean-replay-') as temp:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp]+[str(p/'.lake/build/lib/lean') for p in libraries if (p/'.lake/build/lib/lean').is_dir()]))
    control = subprocess.run(['lean','-j1','--stdin'],input='example : (0 : Nat) = 1 := by decide\n',
                             env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(control.returncode != 0 and '0 = 1' in control.stdout and 'error:' in control.stdout, 'Negative control failed')
    total = 0
    for name in order:
        src = Path(name+'.lean')
        require(hashlib.sha256(src.read_bytes()).hexdigest()==sums[src.name], 'Changed input '+src.name)
        print('Compiling',name, flush=True)
        msg = subprocess.run(['lean','-j3','-o',str(Path(temp)/(name+'.olean')),src.name],
                             env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if msg.returncode:
            raise SystemExit(msg.stdout)
        expected = re.findall(r"^#print axioms ([\w'.]+)$",src.read_text(),re.M)
        reports = re.findall(r"^'([\w'.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",msg.stdout,re.M)
        require(expected and [n for n,_ in reports]==expected, 'Incomplete axiom reports in '+name)
        for theorem,deps in reports:
            used = {s.strip() for s in deps.split(',') if s.strip()}
            require(used <= {'propext','Classical.choice','Quot.sound'}, 'Unexpected axioms at '+theorem)
        check = subprocess.run(['leanchecker','-v',name],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
        require(check.returncode==0 and 'replaying '+name in check.stdout, 'Replay failure '+name+'\n'+check.stdout)
        total += len(reports)
        print('Replayed',name,len(reports),flush=True)
    require(total == 1467, 'Unexpected number of declarations')
    print('Checked',total,'named results including supporting lemmas')
PY
