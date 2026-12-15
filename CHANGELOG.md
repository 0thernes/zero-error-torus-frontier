# Changelog

All notable changes to `zero-error-torus-frontier` are documented in this file.
Format follows [Keep a Changelog 1.1.0](https://keepachangelog.com/en/1.1.0/) and Semantic Versioning 2.0.0.

## [1.1.0] - 2026-12-15

### Fixed
- **Paper & Frozen PDF (`paper/main.tex`, `paper/references.bib`, `dist/Donahue_2026_zero_error_torus_frontier.pdf`, `dist/arxiv_submission.tar.gz`):** Resolved all `v1.0.0` prose/table errata logged in `ERRATA.md` (items 1–13): replaced "four world records" with accurate Codenotti–Gerace–Resta (2003, Table 1, $d=4$) comparisons showing $C_{25}, C_{29}$ above CGR and $C_{27}, C_{31}$ below CGR; added CGR (2003) and BPZ `shannon-capacity-lean` bibliography entries; corrected Lovász $\vartheta(C_n)$ decimals in Table 2 and `data/witnesses.json`; moved external last-digit tightness out of Theorem T2; removed "Open Problem #2 of Tandon", "first", and "paradox" overclaims; aligned Theorem T1c and T4b ($\|w_v\|^2 = D$) hypotheses verbatim with Lean `Challenge.lean`; and updated Table 1 to cite the accurate Lean aliases `t2b_c27_lower_bound` and `t2d_c31_lower_bound`.
- **Metadata & Manifests:** Bumped `VERSION`, `CITATION.cff`, `pyproject.toml`, `repo.yaml`, and `formalization.yaml` to `1.1.0`, updated `repo.yaml` description, and refreshed `MANIFEST.sha256` & `data/MANIFEST.sha256`.

## [1.0.0] - 2026-11-25

> **Correction (2026-11-26):** this entry keeps the `v1.0.0` wording. An independent statement audit found that: T3c does not resolve any published open problem (it is a two-alphabet form of the BPZ combining rule, Tandon arXiv:2608.30273, Proposition 1); the $C_{27}$ and $C_{31}$ lower bounds are below values published in 2003 (Codenotti–Gerace–Resta, Table 1), so only the $C_{25}$ and $C_{29}$ bounds exceed the largest published values found; "first" for T4d rests on no priority search, and T4d is Haemers's Schläfli-graph example rather than a "paradox"; and the Lean values are $12.344196091426841$, $13.319390984674515$, $14.319949949077991$, $15.308776193986504$, not the decimals printed below. See [`ERRATA.md`](ERRATA.md).

### Added
- **Zero-Mathlib Lean 4.35.0 Formalization (`lean/`):**
  - `GraphCore.lean`: finite graphs, strong products $G \boxtimes H$, strong powers $G^{\boxtimes d}$, cycle graphs $C_n$, independence sets, and exact integer power-lifting witnesses.
  - `CosetQuotient.lean`: Theorems T1a–T1f — $H_{\mathrm{BPZ}}$ (49-ball) and $H^*$ (45-ball) algebraic coset-quotient compression, exact double-counting ceilings, Intra-Coset Obstruction Theorem, infinite $H_{\mathrm{BPZ}}$ helical staircase ($n=4m+1, m \equiv 0,1 \pmod 4$), infinite $H^*$ staircase ($n=8k+1, k \ge 3$) with automatic $n^2$-port systems for all $n=16j+9$, and the 5-line Baumert Pullback Homomorphism Theorem.
  - `SeparationCalculus.lean`: Theorems T3a–T3c — 7-letter separation graph $G_7$ induced-$C_5$ anatomy, exact $\Theta(G_7)=3$, weighted fractional-clique-cover barrier $\alpha_w(G_7^{\boxtimes k}) \le \bar{\chi}_f(G_7,w)^k$, General Multi-Alphabet Two-Sided Heterogeneous Composition Theorem (resolving Tandon `arXiv:2608.30273` Open Problem #2), and pure-kernel (zero `native_decide`) admissibility verification of `T2a`, `T3c`, `T3e`, `C4a`, `C4b`.
  - `WorldRecords.lean`: Theorems T2a–T2d — pure-kernel zero-`native_decide` certificates establishing four consecutive new odd-cycle Shannon capacity lower bounds: $\Theta(C_{25}) \ge 12.344196091426840$, $\Theta(C_{27}) \ge 13.319390984674516$, $\Theta(C_{29}) \ge 14.319949949077992$, and $\Theta(C_{31}) \ge 15.308776193986503$.
  - `HaemersParadox.lean`: Theorems T4a–T4d — General Haemers Rank Theorem over any `SimpleField F`, Exact Integer Orthogonal-Handle Sandwich Theorem, Lovász's Pentagon Theorem ($\Theta(C_5)=\sqrt{5}$ via $\mathbb{Z}[\sqrt{5}]$ idempotent $M_5^2 = 5(\sqrt{5}-1)M_5$), and the first zero-Mathlib 6-kernel proof of Haemers's 1979 Schläfli super-multiplicativity paradox ($\alpha(G_{27}^{\boxtimes d}) \le 3^d$, $\alpha(\overline{G_{27}}^{\boxtimes d}) \le 7^d$, $\alpha(G_{27} \boxtimes \overline{G_{27}}) \ge 27 > 21$).
  - `NonVacuity.lean`, `AdversarialTests.lean`, `Challenge.lean`, `Solution.lean`, `PalomarChallenge.lean`, `PalomarSolution.lean`, `VerifyAxioms.lean`, `comparator.json`, `formalization.yaml`.
- **Multi-Language Engines (`rust/`, `native/`, `python/`, `reference/`, `tests/`):**
  - Stdlib-only Rust engine (`rust/`) for torus coset packing, $H^*$ port synthesis, Baumert pullback port extraction, 7-letter optimization, and Schläfli verification.
  - Zero-warning ISO C11 independent verifier + standalone fuzz harness + ASan/UBSan target (`native/`).
  - Exact 80-digit Python oracle (`reference/capacity_oracle.py`), full verification suite, 5 publication vector PDF figures, Hypothesis property tests, differential tests across Lean/Rust/C11/Python, metamorphic tests, golden snapshots, and 100%-kill mutation tests.
- **Publication & Interactive Dissemination (`paper/`, `dist/`, `docs/site/`):**
  - Publication-grade AMS-LaTeX preprint compiled via Tectonic (0 warnings, 0 overfull hboxes), frozen `dist/Donahue_2026_zero_error_torus_frontier.pdf`, and clean-room verified `dist/arxiv_submission.tar.gz`.
  - Interactive WCAG 2.2 AA GitHub Pages proof blueprint DAG and live torus/separation-graph explorer (`docs/site/`).
  - Three complete hardening cycles documented in `HARDENING_LOG.md` and `docs/reviews/`.
