# Reproducing the finite checks

## Environment

Run commands from the repository root. The preparation run used Windows, CPython 3.13.9, NumPy 2.1.3, SciPy 1.15.3 and PowerShell 7.7.0. Most scripts target Python 3.10 or newer. The pinned scientific environment below was tested on Python 3.13. Use a 64-bit interpreter. Keep assertions enabled even if the script does not enforce this itself.

```sh
python -m venv .venv
# Activate using .venv\Scripts\Activate.ps1 on Windows PowerShell
# or source .venv/bin/activate on a POSIX shell.
python -B -c "import sys; print(sys.version, sys.flags.optimize); assert __debug__"
python -m pip install -r requirements-l24.txt
python -B -c "import numpy, scipy; print(numpy.__version__, scipy.__version__)"
```

Only `Z24_reverse.py` needs the two pip packages. Skip installation for the other scripts. Full L33 and the optional C# helpers use the external `pwsh` command (PowerShell 7.4+ with .NET 8+ recommended). They compile the included C# in memory. No GPU, downloads or network connection are needed to run the experiments after setup.

## File integrity

The manifest covers 33 Python files, three PowerShell helpers, one transcript and three JSON certificates. Use this check before reproducing a run. Different end-of-line conventions can change a digest.

```sh
python -B -c "import csv,hashlib,pathlib; rows=list(csv.DictReader(open('MANIFEST.csv',encoding='utf-8'))); bad=[r['file'] for r in rows if hashlib.sha256(pathlib.Path(r['file']).read_bytes()).hexdigest()!=r['sha256']]; print(len(rows),bad); assert len(rows)==40 and not bad"
```

## Commands and coverage

The [README](README.md) gives the short run. For the November audit, use the isolated procedure below. Run other historical Python checks with `python -B experiments/FILENAME.py` using the names in [MANIFEST.csv](MANIFEST.csv). The prefix example defines functions only. The following cases have special requirements.

### November 2026 audit

`experiments/collatz_audit.py` is the original Python 3.10+ standard-library script from 25 November 2026. The standalone file and archived copy match the original SHA-256 manifest. The historical report mentioned by the script is outside this repository.

**Run a copy in a fresh directory.** The program overwrites `audit_results.json` and `survival_levels.csv` next to the script. The JSON and terminal output can include local paths for Lean and Lake. Review them before sharing. From the repository root, use these commands to make a fresh working copy and repeat the original run.

```sh
python -B -c "from pathlib import Path; from shutil import copyfile; p=Path('audit-run'); p.mkdir(); copyfile('experiments/collatz_audit.py',p/'collatz_audit.py')"
python -B audit-run/collatz_audit.py --blocks 16 --scan 1000000
```

Use another empty directory if `audit-run` exists. In the reference run, the residue tree and the direct scan agreed at depths 0 through 16 for all 500,000 positive odd starts up to one million. At depth 16 the tree contains 43,046,721 classes modulo 2 × 16^16. The least positive representative is 517,841,339,369, outside the direct scan. The audit also checks periodic prefixes, compression identities and a bounded rational interval search.

The rerun with CPython 3.13.9 reproduced the original 17 data rows byte for byte. The SHA-256 of the CSV including its UTF-8 signature is `31d31b2f6692136bd5030c6441de73a709ebdb1f90077510c9fd50ca94610c73`. The JSON differed only in Python version and elapsed time on this machine. Other environments can also differ in the Lean and Lake fields.

For a second check, compare all classes at depths 1 through 7 using the two implementations.

```sh
python -B -c "from itertools import product; from experiments import collatz_audit as a, prefix_residues as p; assert __debug__; assert all(sorted(a.cylinder(tuple(j for c in w for j in a.BLOCKS[c]))[0] for w in product('PQR',repeat=k))==p.residues(k)[0] for k in range(1,8)); print('3279 classes matched')"
```

These are finite checks. They do not rule out an infinite trajectory for a larger start.

### Aligned blocks and witnesses

```sh
python -B experiments/Collatz_H1.py --small
pwsh -NoProfile -File experiments/H1_MITM.ps1 -Workers 2
python -B experiments/verify_L20_L21.py
```

The small H1 search concerns positive odd starts below 2^21. The helper runs its small direct regressions by default. The Python replay reads the adjacent historical `H1_search.txt`. It checks the listed witnesses and overlaps. Exhaustiveness of the original large runs requires a separate search. Reserve the H1 `--full` option and the helper's `-Large` and `-Extend` modes for a planned compute run.

### Mahler branch

```sh
python -B experiments/verify_L22.py
python -B experiments/Z24_cuts.py
python -B experiments/Z24_reverse.py
pwsh -NoProfile -File experiments/Z24_integer.ps1 -Workers 2
```

L22 also covers L23. The reverse and forward programs use different implementations. Compare their bounds at matching parameters. The Z-number experiments have their own hypotheses.

### L33 difference search

```sh
python -B experiments/verify_L33.py --analysis-only
python -B experiments/verify_L33.py --workers 4
```

The first command deliberately prints `PARTIAL TEST`. The second calls `pair_L33.ps1` for k = 9 through 2599. The main array alone needs about 308 MiB. The reference run reported `tested=104556195737 extended=187937 longest_bound=42 at=148`. These count word–level combinations and surviving **differences**. The value 42 is a difference length. It gives no maximum for a Collatz trajectory. The exact comparisons are distinct from rounded decimal output.

### L36–L39 certificates

```sh
python -B experiments/verify_L36.py
python -B experiments/verify_L37.py --certificate experiments/L36_certificate.json
python -B experiments/verify_L38.py
python -B experiments/verify_L39.py --l38 experiments/L38_certificate.json
```

Require `L36 rows PASS` for the 941-row check and `L38 independent 8-generator check: PASS` for the cross-check. L39 also reads its own JSON. Treat any unexpected skip as incomplete even with exit code zero. To regenerate the L36 or L38 certificate, copy its script into an empty temporary directory and run that copy with `--export`. Both use exclusive creation. Compare parsed JSON to avoid newline differences.

### L48–L52 loops

```sh
python -B experiments/verify_L48.py
python -B experiments/verify_L49.py
python -B experiments/verify_L50.py
python -B experiments/verify_L51.py --quick
python -B experiments/verify_L51.py
python -B experiments/verify_L52.py --quick --recut
python -B experiments/verify_L52.py --jobs 3 --recut
```

L51 quick mode omits both mask sieves. L52 quick mode checks the range construction but sieves only four sets. The last command sieves the 390 sets defined in the script and changes the split on two small cases. Reduce `--jobs` to 1 for lower peak memory. The expected full tuple in the code is `(390, 1845469458, 304984, 2)`. The final two entries counted as hits are signed sequences, not two positive orbits.

## What to record

Record the Git commit, OS, interpreter and package versions, command, range, random seeds, worker count, exit status, skipped checks, elapsed time, output and input digests. Retain the script's fixed seeds, for example 122129 in L29–L30. Compare integer outputs and certificate contents before comparing decimal columns. In L32 the FFT is numerical. Match it to the tolerances in the source.

For the first release, all 31 original Python scripts exited successfully in at least one mode using the environment above. The initial run used H1 small, L33 analysis-only, L51 quick, L52 quick with recut and the other scripts' defaults. The extracted prefix example was checked on residues modulo 32 and the Q example. The full L33, L51 and L52 commands and the two standalone helpers above also ran successfully. The L52 full run printed `PASS all 390 sets (390, 1845469458, 304984, 2)`. No broad H1 search or independent proof certification is implied.
