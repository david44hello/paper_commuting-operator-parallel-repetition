# What to read

This folder states in Lean 4 the numerical bounds of the paper's Theorems 1.1, 1.2 and 1.3 for finite two-player one-round games with a Boolean acceptance predicate and commuting-operator strategies on complex Hilbert spaces. It proves them from one input of the paper taken as an explicit hypothesis: the output of Section 4 (`ExposureBound`), which the paper obtains from Lemma 3.2(1), Lemma 3.3, the identities of Section 4.1 and the exposure telescope of Lemma 4.1(2). These use resolvent purification in Bochner L² spaces, spectral measures and Douglas factorization, which are beyond Lean's mathematical library (Mathlib). Lean derives the conditioning estimate of Proposition 5.3 from that input and uses it for the threshold and soundness bounds. The completeness bounds need no assumption. Also proved in Lean: the two-projections Poincaré inequality, the component combination of Lemma 2.2, the tensor-power construction of Lemma 2.3, Lemmas 6.1, 6.2 and 6.4, Proposition 6.3 for Boolean games, and Hoeffding's inequality. The Lean files contain no axioms of their own.

The docstrings of the Lean files name the paper by its working title, *Exponential Parallel Repetition, Spectral-Gap Cubic Threshold Concentration, and Two-Sided Error Amplification for General Commuting-Operator Nonlocal Games*; the paper is printed as *Cubic Parallel Repetition Breaks the Finite-Dimensional Barrier in Quantum Games*.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or what is outside the formalization. The statements are in [ParRep/Paper/Statements.lean](ParRep/Paper/Statements.lean) and the shared definitions in [ParRep/Defs.lean](ParRep/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## The definitions

- A game has finite question sets `X`, `Y`, finite answer sets `A`, `B`, weights `μ` on `X × Y` (a probability distribution, `Game.IsProb`) and a Boolean predicate `V`. The answer count is `d = |A| |B|`.
- A commuting-operator strategy (`COStrategy`) on a complex Hilbert space `H` is a unit vector `ψ` and, for every question, a family of positive operators summing to the identity, with every operator of Alice commuting with every operator of Bob. Its answer probabilities are `⟨ψ, M_{x,a} N_{y,b} ψ⟩`.
- `ωqc G` is the supremum of the winning probabilities of all commuting-operator strategies on complex Hilbert spaces of a fixed universe. A strategy for `k` copies of `G` (`RepStrategy`) is a strategy for the game whose questions and answers are `k`-tuples; `winLaw` is the joint law of the `k` win indicators under the product distribution `μ^{⊗k}`. `ωqcAtLeast G k m` is the value of the game that accepts when at least `m` of the `k` copies are won.
- `hgr ν` is the Hirschfeld–Gebelein–Rényi maximal correlation of weights `ν` on `X × Y`, with value `0` when no admissible pair of functions exists. The support graph joins two question pairs of positive mass that share a coordinate; `compLaw` is the conditional law on a connected component, `compGame` the game with that law, and `κspec` the supremum of `2/(1 − σ₂(μ_j))` over components with more than one pair (`0` if there is none).
- `Game.anchor α` is the `α`-anchored game of Section 6.3, with the extra question `⊥` written `none`.

## What is taken as given

`ExposureBound G` states the output of Section 4 for every number of copies `k`, every strategy for `k` copies and every proper set `C` of tested coordinates with `p = p_C > 0`. There are a complex Hilbert space `K`, a commuting-operator strategy `T` for one copy of `G` on `K`, vectors `f(x, y)`, `g(y)`, `h(x)` in `K` and weights `Q ≤ μ^{⊗k}` of total mass `p` such that:

- `μ(x, y) ‖f(x, y)‖²` gives the average question law of the untested coordinates under `Q`: for every function `Z`, `(k − |C|) ∑ μ(x, y) ‖f(x, y)‖² Z(x, y) = ∑ Q(x, y) ∑_{i ∉ C} Z(x_i, y_i)`;
- the accepting form of `T` at `f`, averaged with weights `μ(x, y)`, gives `p s̄`, where `s̄` is the average conditional win probability off `C`;
- the two exposure errors `∑ μ(x, y) ‖f(x, y) − g(y)‖²` and `∑ μ(x, y) ‖f(x, y) − h(x)‖²` add up to at most `2 p τ`, where `τ = (log(1/p) + |C| log d)/(k − |C|)`.

In the paper, `f`, `g` and `h` collect the purified vectors `Ψ_{i,r,x,y}`, `Ψ_{i,r,y}` and `Ψ_{i,r,x}` of all untested coordinates and transcripts, and `T` the transported measurements of Lemma 3.3. `prop_5_3_conditioning` proves the conclusion of Proposition 5.3 from it (`ConditioningBound`). The rows for Theorems 1.1, 1.2 and the soundness halves of Theorem 1.3 take `ConditioningBound` for the game in question (the anchored game for Theorem 1.2(2) and Theorem 1.3(2)), so with `prop_5_3_conditioning` they hold given `ExposureBound`.

## Proved

- Theorem 1.1: the threshold bound (6.7) and the all-wins bound (6.8) (`thm_1_1_threshold`, `thm_1_1_all_wins`), and `Pr[W_k ≥ 1] = 0` when `ω_qc(G) = 0` (`thm_1_1_zero_value`). `κ_μ^spec < ∞` is Proposition 5.2(1).
- Theorem 1.2: free games (`σ₂(μ) = 0`, `κ_μ^spec ≤ 2` with its exact values, and the bound with 2176), anchored games (the value identity, connected support, `σ₂(μ_⊥) = (1 − α) σ₂^full(μ₀) ≤ 1 − α`, `κ ≤ 2/α` and the bound with `α`), and expander games (`κ ≤ 2/γ` and the bound with `γ`).
- Theorem 1.3: completeness and soundness of both amplifications, with the constants 8, 1024, 128 and 2162688, and the bound `2^{−n}` for `k(n) = ⌈2162688 Δ⁻³ (1 + L) n⌉` when `d ≤ 2^L`.
- Lemma 2.2, Lemma 2.3 for Boolean games (the tensor-power construction and the boosting statement), Proposition 5.3 given `ExposureBound`, Lemma 5.1 (both inequalities), Proposition 5.2(1) and the finite case of 5.2(2) (attainment and equality), `σ₂ ∈ [0, 1]`, Lemma 6.1, Lemma 6.2, Proposition 6.3 for Boolean games, Lemma 6.4(1) and (2), and Hoeffding's inequality for independent Bernoulli indicators (W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist. Assoc. 58 (1963), Theorem 2), which Theorem 1.3 uses.

## Not formalized

Lemmas 2.1, 3.1–3.3 and 4.1, whose output enters as `ExposureBound`. Theorem 1.4(1) (countable question sets) and 1.4(2) (payoffs in `[0, 1]`), the private-coin form of Theorem 1.3 and the Bernoulli-indicator case of Proposition 6.3: the Lean games have finite question sets and a Boolean predicate. The reading of Theorem 1.3(2) for verifier families in MIP^co(2, 1); only the bound for the choice of `k(n)` is formalized. Proposition 5.2(3) (comparison with path-counting constants) and the countable cases of Proposition 5.2(2). The bound for the finite-dimensional value ω\* in Theorem 1.1 and Remark 5.4, and Proposition 7.1, which need ω\*.

## Where Lean takes another route

Theorem 1.1 is proved at each number of copies `k` directly from the conclusion of Proposition 5.3, by bounding successive power moments `E[(W_k/k)^t]` of the fraction of won copies, instead of through Lemma 6.2, Proposition 6.3 and the tensor-power boosting of Lemma 2.3. These three are proved as rows of their own: Lemma 6.2 as printed, Lemma 2.3 and Proposition 6.3 for finite Boolean games. Lemma 5.1 is proved for finite laws and functions with values in any complex inner product space. In `ExposureBound` the purified vectors of all untested coordinates and transcripts are placed in one orthogonal sum with weights `w_i(r)/m`, so the averages over coordinates of Section 5.2 become single sums.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the theorems of `ParRep/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md).
- `#print axioms` for each of the 29 theorems: only `propext`, `Classical.choice` and `Quot.sound`, as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats eight of them.
- The Lean kernel replayed the 26 modules containing declarations. The root module contains imports only.
- The export of the whole library (54,227 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche` and `con-ron` (verified mode), NanoDa 0.4.19 and NanoDa 0.4.32. All seven passed. `lean4lean` and NanoDa count quotient and inductive declarations differently, so their record counts differ.
- `lake comparator` on the 29 theorems: four runs, standard and `--paranoid`, once with the NanoDa 0.4.19 bundled with the comparator and once with NanoDa 0.4.32. All four passed.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
