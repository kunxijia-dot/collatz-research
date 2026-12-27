# Collatz research

Finite experiments and verification scripts for a restricted family of odd Collatz trajectories, with a related branch on Mahler's Z-numbers. **The general Collatz conjecture and the restricted H1 question remain open in this work.**

## Start with one block

On an odd integer, record the exponent of 2 removed after each `3n + 1` step. Group three successive exponents starting at the initial term. This project studies the aligned blocks P = (1,1,2), Q = (1,2,1), R = (2,1,1). Their input residues are 7, 27 and 9 modulo 32, respectively. For example, 27 → 41 → 31 → 47 gives Q.

Use an ordinary Python interpreter with assertions enabled. Avoid `-O`, `-OO` and `PYTHONOPTIMIZE`. From the repository root, try these small checks with the standard library.

```sh
python -B -c "import sys; print(sys.version); assert __debug__"
python -B -c "from experiments.prefix_residues import residues; print(residues(1))"
python -B experiments/Collatz_H1.py --small
python -B experiments/verify_L20_L21.py
python -B experiments/verify_L52.py --quick --recut
```

The first residue list should be `([7, 9, 27], 32)`. The H1 check ends with `checked 5 243` and an elapsed time. L20–L21 checks recorded witnesses. The L52 short sieve examines four sets and prints `PASS short run (4, 5907534, 1034, 2)`.

## What is being tested?

Writing the odd state as `n = 2y − 1` turns an allowed block into `16y_next = 27y + d` with `d` in `{4, 6, 9}`. H1 asks whether a positive integer can stay in this restricted system forever. A long surviving prefix is finite. Different depths can have different starting points.

| Stage | Question | Where to look |
| --- | --- | --- |
| Prefixes and H1 | Which residue classes survive aligned blocks? | [Original audit](experiments/collatz_audit.py) · [Prefix functions](experiments/prefix_residues.py) · [Small regression](experiments/Collatz_H1.py) |
| L16–L21 | Which inequalities, rank tests and witnesses can be checked exactly? | [L16–L17 certificate](experiments/L16_L17_Certificate.py) · [L20–L21](experiments/verify_L20_L21.py) |
| L22–L24 | How do restricted words and the separate Z-number model compare? | [L22–L23](experiments/verify_L22.py) · [Reverse check](experiments/Z24_reverse.py) |
| L27–L33 | How are repeats, Fourier tests and a finite difference search related? | [L29–L30](experiments/verify_L29_L30.py) · [L33](experiments/verify_L33.py) |
| L34–L42 | Which equalities, shifts and trajectory constructions survive the finite tests? | [L37](experiments/verify_L37.py) · [L39](experiments/verify_L39.py) · [L42](experiments/verify_L42.py) |
| L43–L52 | What constraints do ratios, loops and position sets impose? | [L48](experiments/verify_L48.py) · [L51](experiments/verify_L51.py) · [L52](experiments/verify_L52.py) |

The [November 2026 audit](experiments/collatz_audit.py) compares a residue tree with a direct scan of odd starts. Its [reproduction instructions](REPRODUCE.md#november-2026-audit) explain the output files and the finite scope of the results.

## Reproduce and interpret

Read the [run guide](REPRODUCE.md) before starting larger jobs. The [file inventory](MANIFEST.csv) lists the individual scripts, inputs and SHA-256 digests. Keep the files in [experiments](experiments/) together. Several programs locate certificates relative to their own path.

A successful assertion records a check at the stated parameters. A mathematical theorem also needs the proof that these parameters cover its hypotheses and that each reduction is valid. In particular, the symbolic construction in L48 supplies no permanent positive integer, and the 390 sets in the L52 sieve form a conditional subfamily.

## Provenance and reuse

This is a research snapshot. It contains 32 historical Python files and one Python example extracted from the research log. The stage labels follow the original notes. Some scripts cover multiple stages. The repository makes no claim of complete historical coverage, peer review or priority. Generative AI assisted with derivations, programming and organization. The manuscript and private notes are excluded.

When reporting a result, cite the commit, script, exact command, parameter bounds and environment. Include any skipped checks. Code and accompanying software documentation are available under the [MIT License](LICENSE).
