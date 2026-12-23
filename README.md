# Cubic Threshold Concentration Breaks the Fifth-Power Barrier in Commuting-Operator Parallel Repetition

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/CLNYR.YLKPP  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25564528  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25314932  
**Hexagon:** https://hexagonmath.org/2612.03250  

## Summary

We prove cubic threshold concentration for parallel repetition of every finite two-player one-round game in the commuting-operator model. When a game has value `v < 1` and `d` answer pairs, the probability that the players win at least a `(v + δ)`-fraction of `k` repetitions is at most `exp(-δ³ k / [128 (1 + 8 κ_μ^spec)(1 + log d)])`, where `κ_μ^spec` is a spectral constant depending on `μ` only through maximal correlation on support components, sharpening earlier `μ`-independent fifth-power bounds to `δ³` for each fixed `μ` on arbitrary Hilbert spaces with no finite-tracial closure. We extend the bound to payoffs in `[0, 1]` and countable question alphabets with a uniform component spectral gap, obtain question-size-independent bounds for free, anchored, and expander games, and prove cubic-overhead two-sided amplification for `MIP^co(2, 1)`.

## Repository Contents

- `paper/commuting_operator_parallel_repetition_v2.pdf` — Frozen `v2` manuscript PDF (37 pages).
- `paper/commuting_operator_parallel_repetition_v2.tex` — Public LaTeX source for `v2` (with `paper/figures/`).
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1.16`](https://github.com/david44hello/paper_commuting-operator-parallel-repetition/tree/v1.16/lean), Apache License 2.0).
- Earlier release: tag [`v1.16`](https://github.com/david44hello/paper_commuting-operator-parallel-repetition/tree/v1.16).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_commuting-operator-parallel-repetition/tree/v1.16/lean (checked with `lake comparator` using `nanoda` 0.4.32). 21 of 29 checked statements are proved unconditionally (component combination and tensor-power boosting in Lemmas 2.2 and 2.3, maximal-correlation bounds in Section 5.1, spectral inequalities in Lemma 5.1, strict spectral gap, attainment, and sharpness on finite components in Proposition 5.2 parts 1–2 and Theorem 1.4 part 3, the zero-value case of Theorem 1.1, marginal, sampling, transfer, and anchoring identities in Lemmas 6.1, 6.2, and 6.4 and Proposition 6.3, Hoeffding's inequality in Section 7.1, and completeness and round-count choice in Theorem 1.3), and 8 (Proposition 5.3, the threshold and all-wins bounds of Theorem 1.1, the free, anchored, and expander bounds of Theorem 1.2, and the soundness bounds of Theorem 1.3) are proved from the unformalized exposure-bound output of Section 4 from Lemmas 3.2 part 1, 3.3, Section 4.1, and Lemma 4.1 part 2 for Proposition 5.3, and the resulting conditioning bound of Proposition 5.3 for Theorems 1.1–1.3, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Lemmas 2.1, 3.1–3.3, and 4.1, Proposition 5.2 part 3, Proposition 7.1, Remark 7.2, the finite-dimensional tensor-product value, countable question sets, non-Boolean payoffs, private verifier coins, verifier-family complexity readings, and the unconditional statements of Theorems 1.1–1.4 and Proposition 5.3 are not formalized as stated.

## How to Verify

```bash
cd lean
bash scripts/check.sh
```

For the comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:50:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
