# Cubic Threshold Concentration Breaks the Fifth-Power Barrier in Commuting-Operator Parallel Repetition

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.16` (December 16, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25314932](https://doi.org/10.5281/zenodo.25314932)  
**Hexagon:** [hexagon:2612.03250](https://hexagonmath.org/2612.03250)

This repository contains the frozen manuscript (`v1.16`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Cubic Threshold Concentration Breaks the Fifth-Power Barrier in Commuting-Operator Parallel Repetition*.

## Summary

We prove cubic threshold concentration for parallel repetition of every finite two-player one-round game in the commuting-operator model. When a game has value `v < 1` and `d` answer pairs, the probability that the players win at least a `(v + δ)`-fraction of `k` repetitions is at most `exp(-δ³ k / [128 (1 + 8 κ_μ^spec)(1 + log d)])`, where `κ_μ^spec` is a spectral constant depending on `μ` only through maximal correlation on support components, sharpening earlier `μ`-independent fifth-power bounds to `δ³` for each fixed `μ` on arbitrary Hilbert spaces with no finite-tracial closure. We extend the bound to payoffs in `[0, 1]` and countable question alphabets with a uniform component spectral gap, obtain question-size-independent bounds for free, anchored, and expander games, and prove cubic-overhead two-sided amplification for `MIP^co(2, 1)`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/commuting_operator_parallel_repetition_v1.16.pdf` | Frozen `v1.16` manuscript PDF (37 pages; 19-page main body) |
| `paper/commuting_operator_parallel_repetition.tex` | Public LaTeX source for `v1.16` |
| `paper/figures/` | Standalone figure PDFs (`fig1_parrep_landscape.pdf`, `fig2_spectral_poincare_and_anchoring.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`ParRep`, `21` unconditional `PROVED` + `8` conditional `PROVED GIVEN` = `29` mapped declarations, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file and configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`lean/` & `comparator/` — `21` unconditional `PROVED` + `8` conditional `PROVED GIVEN`, `0` custom axioms):** Theorems 1.1–1.3 are proved in Lean 4 as bounds for finite games with a Boolean predicate, taking as given the output of Section 4 (the purification, transport, and exposure bounds of Lemmas 3.2, 3.3, and 4.1), whose operator theory is not yet in Lean's library; the extensions in Theorem 1.4 to countable question sets and to payoffs in `[0, 1]` are not formalized. Checked with `lake comparator` using `nanoda 0.4.32`. From the Section 4 input, we derive the conditioning estimate of Proposition 5.3 in Lean and use it for the threshold and soundness bounds; the completeness bounds require no further assumptions.
- **Crosswalk to frozen `v1.16`:**
  1. All `21` theorem, lemma, proposition, and remark numbers, all `33` tagged equations, and all subsection numbers in `v1.16` match the Lean companion (`lean/CLAIM_MAP.tsv` line numbers reflect an earlier draft; all mathematical labels are unchanged).
  2. In Section 5.1 (`sec5_1_hgr_mem_Icc`), `v1.16` writes `σ₂^full`; the Lean proof verifies `σ₂ ∈ [0, 1]` on every component distribution.
  3. In Theorem 1.2(1), the Lean proof additionally establishes the explicit `κ` constants (`= 2` and `= 0`), which `v1.16` streamlines in the printed statement.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/AUDIT.md`](lean/AUDIT.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

```bash
cd lean
bash scripts/check.sh
```

For the comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
