# Lean proofs: parallel repetition and cubic threshold concentration for commuting-operator games

This folder proves in Lean 4 the numerical bounds in the paper's Theorems 1.1, 1.2 and 1.3 for finite two-player one-round games with a Boolean acceptance predicate and commuting-operator strategies on complex Hilbert spaces: the cubic threshold bound and the all-wins bound, the bounds for free, anchored and spectral-expander games, and the two-sided error amplification. The proofs take one input of the paper as an explicit hypothesis, the output of its Section 4 (resolvent purification, the transport of measurements and the exposure telescope), which needs operator theory that is not in Lean's mathematical library. Lean derives the conditioning estimate of Proposition 5.3 from that input and uses it for the threshold and soundness bounds; the completeness bounds need no assumption. The Poincaré inequality of Lemma 5.1, Lemmas 2.2 and 2.3 and Hoeffding's inequality are also proved.

What is proved, what is taken as given, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 29 distinct declarations across 26 mapped rows (7 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
