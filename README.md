# q-deformed-bw-counterexample

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24736601.svg)](https://doi.org/10.5281/zenodo.24736601)

The q-deformed Böttcher–Wenzel inequality fails for traceless matrices: a short paper, a Lean 4 proof and the
numerical study behind it.

- Paper: [paper/main.pdf](paper/main.pdf) (source: [paper/main.tex](paper/main.tex))
- Lean 4 proof: [QCommutatorCounterexample.lean](QCommutatorCounterexample.lean)
- Numerics: [numerics/qbw_numeric.py](numerics/qbw_numeric.py), [numerics/results.txt](numerics/results.txt)

## The result

For complex `n × n` matrices, `q > 0` and the Frobenius norm, Chruściński, Kimura, Ohno and Singal
(Linear Algebra Appl. 646 (2022) 95–106, [arXiv:2202.11520](https://arxiv.org/abs/2202.11520)) conjectured that

```
‖AB − qBA‖² ≤ (1 + q²) ‖A‖² ‖B‖²      whenever A or B is traceless,
```

and proved it for `n = 2`. This repository shows that the conjecture is false for every `q ≠ 1` and every `n ≥ 3`.

With

```
      ⎛ 0   s   0 ⎞            ⎛ −q   0   0 ⎞
A  =  ⎜ 0  −1   0 ⎟ ,    B  =  ⎜  b   1   0 ⎟ ,      tr A = 0,
      ⎝ 0   0   1 ⎠            ⎝  0   0   0 ⎠
```

the difference of the two sides is exactly

```
‖AB − qBA‖² − (1 + q²)‖A‖²‖B‖²  =  2q(1 − q)·b·s − (1 + 2q²)·b² − (2(1 + q²)² − (1 − q)²),
```

which is positive for `b = sign(1 − q)` and `s > (2q⁴ + 5q² + 2q + 2) / (2q|1 − q|)`.
For `q = 2`, `s = 15`, `b = −1` the entries are integers and the two sides are `6812` and `6810`.

The paper also shows that the inequality can fail when **both** matrices are traceless, in every dimension
`n > 2 + q + 1/q` (so for `n ≥ 5` when `0.382 < q < 2.618`, `q ≠ 1`), and that the trace conditions lose all effect
on the optimal constant as `n → ∞`.

## What is and is not established

| Claim | Status |
|---|---|
| The exact formula above, for all real `q`, `s`, `b` | Proved, checked by the Lean kernel |
| The conjecture fails for every `q > 0`, `q ≠ 1` (complex `3 × 3` matrices, `tr A = 0`) | Proved, checked by the Lean kernel |
| Failure with both matrices traceless: the general formula for dimension `m + 2` | Proved in the paper by direct computation; not formalized |
| Failure with both matrices traceless at `q = 2`, `n = 5` (integer matrices, `16 417 164 > 16 416 720`) | Checked by the Lean kernel |
| The trace conditions do not matter as `n → ∞` | Proved in the paper; not formalized |
| Size of the violation (under 2% for `n ≤ 6`) and the table in the paper | Numerical lower bounds from a local optimizer, not rigorous |
| With both matrices traceless the inequality holds for `n ≤ 2 + q + 1/q`, in particular for `n = 3, 4` | **Open.** Supported only by the numerics |

The case `n = 2` and the case of a normal matrix, both proved in the original paper, are not affected.

Novelty has not been confirmed by a specialist. The search for earlier counterexamples covered the original paper,
its two sequels (arXiv:2208.10005, arXiv:2403.04199) and a web search. If you know an earlier source, please open an
issue.

## How it was checked

- `QCommutatorCounterexample.lean` compiles with Lean `v4.33.1` and Mathlib at commit
  `0df444a360eaa60ab8c11dca51a86af692955474`: no errors, no warnings, no `sorry`, and `#print axioms` on the four
  main theorems reports only `propext`, `Classical.choice` and `Quot.sound`.
- Negative controls: the same file with a wrong coefficient in the formula, and with the `5 × 5` margin raised from
  `444` to `445`, both fail to compile.
- The formula for the family, the second family and both integer examples were also verified symbolically (SymPy).
- `LeftToSolve/` holds the first counterexample found (integer `3 × 3` matrices at `q = 2`, `106 482 > 106 480`)
  as it was accepted on [Left to Solve](https://lefttosolve.com/p/arxiv-2202.11520): `statement.lean` and `proof.lean`,
  unchanged. Those two files compile inside the Left to Solve repository, not stand-alone.

To re-check the main file: install [elan](https://github.com/leanprover/elan), then in this directory

```
lake exe cache get
lake build
```

The check reported above was run by calling `lean` directly on the file against a Mathlib build at the commit
named above; the `lakefile.toml` here pins the same commit.

To re-run the numerics: `python numerics/qbw_numeric.py table 2 3 4` (needs NumPy and SciPy).

## How to cite

Use the "Cite this repository" button, or:

```bibtex
@misc{patil2026qbw,
  author       = {Patil, D. and {Gemini} and {Claude}},
  title        = {The $q$-deformed {B}{\"o}ttcher--{W}enzel inequality fails for traceless matrices},
  year         = {2026},
  howpublished = {Preprint and Lean 4 formalization},
  doi          = {10.5281/zenodo.24736601},
  url          = {https://doi.org/10.5281/zenodo.24736601}
}
```

DOI for all versions: [10.5281/zenodo.24736601](https://doi.org/10.5281/zenodo.24736601). DOI for release v1.0.0:
[10.5281/zenodo.24736602](https://doi.org/10.5281/zenodo.24736602). The same release with the paper as a separate
PDF file on Zenodo: [10.5281/zenodo.24736702](https://doi.org/10.5281/zenodo.24736702).

## Authors and how the result was produced

Authors: D. Patil, Gemini (AI system, Google), Claude (AI system, Anthropic).

The first counterexample and its Lean proof (the files in `LeftToSolve/`) were produced by Gemini, run through the
Antigravity agent and operated by D. Patil. Claude read the original paper and its sequels, found the two explicit
families and the limit statement, ran the numerical study, wrote and checked `QCommutatorCounterexample.lean`, and
wrote the paper. D. Patil posed the task, operated both systems and directed the work.

The two AI systems are listed as authors because the mathematics and the text are theirs, and D. Patil does not wish
to claim credit for them. An AI system cannot take responsibility for a paper: D. Patil is responsible for the
contents of this repository and is the person to contact. Apart from the machine-checked statements, no human
mathematician has refereed the argument.

## Licence

- `QCommutatorCounterexample.lean`, `LeftToSolve/*.lean` and `numerics/qbw_numeric.py`: Apache License 2.0
  ([LICENSE](LICENSE)); see [NOTICE](NOTICE).
- The paper, `numerics/results.txt` and this README: Creative Commons Attribution 4.0 International (CC BY 4.0).
