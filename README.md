# Matching Linear Sample Bounds for Testing Product-State Satisfiability of Dense Quantum k-SAT

Zicheng Han, Xuhong Liu, Shuai Shao, and Xiande Zhang.

This follow-up technical report improves the canonical sampling upper bound from $O_{k,d}(\varepsilon^{-1}\log(2/\varepsilon))$ to $O_{k,d}(\varepsilon^{-1})$ for fixed locality $k$ and local dimension $d$. A matching lower bound gives $\Theta_{k,d}(\varepsilon^{-1})$ sample complexity for fixed $k,d\geq 2$. [STOC 2027 public submission #35](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/35.pdf)

[Download the technical report (PDF)](https://github.com/JUSTCALLMEMARS/dense-quantum-ksat/releases/download/v1.0.0/matching-linear-sample-bounds-dense-quantum-ksat.pdf) · [Version v1.0.0](https://github.com/JUSTCALLMEMARS/dense-quantum-ksat/releases/tag/v1.0.0)

The PDF's final page contains the post-submission note, the correction to Remark 1.3, updated comparisons with prior work, and the corrections to Equation (8) and the proof of Proposition 6.2. The SHA-256 of the release PDF is `7b79e4cdc6283139e9213b7b6fe88fff610fb1cfcb01859d3fef3732e0f285d7`.

## AI methodology

The main result reported here was obtained using **GPT-6.2 Astra** after the STOC 2027 submission deadline. The companion Lean 4 project formalizes the main theorem and the bounds used to prove it.

## Lean 4

| English report | Lean declaration |
| --- | --- |
| Theorem 1.2 and its explicit quantifiers | [`QSat.theorem1_explicit`](QSat/Main.lean#L24) |
| Theorem 3.1, paired sampling | [`QSat.theorem3`](QSat/Main.lean#L9) |
| Theorem 5.2, i.i.d. sampling estimate | [`QSat.iid_sampling`](QSat/Main.lean#L13) |
| Proposition 6.1, dimension-dependent lower bound | [`QSat.proposition6`](QSat/Lower.lean#L33) |
| Proposition 6.2, diagonal lower-bound construction | [`QSat.DiagonalLower.construction`](QSat/DiagonalLower.lean#L113) |
| Corollary 1.4, classical canonical sampling | [`QSat.ClassicalCSP.classical_order`](QSat/Corollaries.lean#L100) |

The project pins Lean 4.33.0 and mathlib v4.33.0 in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json). With Elan and Git installed, run these commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[`Audit.lean`](Audit.lean) checks the explicit statement of the main theorem and prints the axiom dependencies of the audited declarations. The [中文证明索引](PROOF_INDEX.zh-CN.md) uses the numbering of the November 19 Chinese manuscript.
