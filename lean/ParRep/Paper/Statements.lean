-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Defs
public import ParRep.Proofs.Conditioning
public import ParRep.Proofs.Combination
public import ParRep.Proofs.Boost
public import ParRep.Proofs.Components
public import ParRep.Proofs.AnchorApp
public import ParRep.Proofs.Anchor
public import ParRep.Proofs.Completeness
public import ParRep.Proofs.Hoeffding
public import ParRep.Proofs.TensorPower
public import ParRep.Proofs.Transfer
public import ParRep.Proofs.Poincare
public import ParRep.Proofs.HGRBasic
public import ParRep.Proofs.Sampling
public import ParRep.Proofs.AnchorValue
public import ParRep.Proofs.Consequences
public import ParRep.Proofs.Marginal
public import ParRep.Proofs.Threshold

/-!
# Statements

One theorem per formalized claim of the paper *Exponential Parallel Repetition, Spectral-Gap Cubic
Threshold Concentration, and Two-Sided Error Amplification for General Commuting-Operator Nonlocal
Games*. Each docstring names the result of the paper.

Theorems 1.1–1.3 are stated for finite games with a Boolean predicate and for commuting-operator
strategies on complex Hilbert spaces. Their threshold and soundness bounds take as an explicit
hypothesis the conclusion of the paper's Proposition 5.3 (`ConditioningBound`). Every other step is
proved, including the tensor-power construction of Lemma 2.3 (`lem_2_3_tensor_power`) and
Hoeffding's inequality (`sec7_1_hoeffding`).
-/

@[expose] public section

open Finset

namespace ParRep

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-! ## Section 2.3: component combination -/

/-- Lemma 2.2 (component combination): `∑_j λ_j ω_qc(G_j) ≤ ω_qc(G)`, where `λ_j = μ(H_j)` and `G_j` is
the game with the question law conditioned on the support component `H_j`. -/
theorem lem_2_2_combination (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb) :
    (∑ c : G.Comp, G.compMass c * ωqc.{u} (G.compGame c)) ≤ ωqc.{u} G :=
  lem_2_2_combination_proof G hG

/-! ## Section 2.4: tensor-power boosting -/

/-- Lemma 2.3, the construction in its proof: for every strategy for `k` copies and every `N ≥ 1`,
the `N`-fold Hilbert-space tensor power is a strategy for `N k` copies under which the `N` blocks of
win indicators are independent, each with the law of the original strategy. -/
theorem lem_2_3_tensor_power (G : Game X Y A B) : TensorPowerLaw.{u} G :=
  tensor_power_law_proof G

/-- Lemma 2.3 (`N`-fold tensor-power boosting): if `Pr[W_K ≥ ⌈q K⌉] ≤ e^{-c K}` for every `K ≥ k₀` and
every commuting-operator strategy for `K` copies, then the same bound holds for every `k ≥ 1`. Since
`W_K` is an integer, `W_K ≥ q K` and `W_K ≥ ⌈q K⌉` are the same event, so this is both forms of the
lemma. -/
theorem lem_2_3_boosting (G : Game X Y A B) (hG : G.IsProb) (q c : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hc : 0 < c) (k₀ : ℕ) (hk₀ : 1 ≤ k₀)
    (hbound : ∀ K : ℕ, k₀ ≤ K → ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (S : RepStrategy X Y A B K H),
      probAtLeast (winLaw G S) ⌈q * K⌉₊ ≤ Real.exp (-(c * K)))
    {k : ℕ} (hk : 1 ≤ k) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : RepStrategy X Y A B k H) :
    probAtLeast (winLaw G S) ⌈q * k⌉₊ ≤ Real.exp (-(c * k)) :=
  lem_2_3_boosting_proof G hG q c hq0 hq1 hc k₀ hk₀ hbound hk H S

/-! ## Section 5.1: maximal correlation and the two-projections Poincaré inequality -/

/-- Section 5.1: by Cauchy–Schwarz, `σ₂(ν) ∈ [0, 1]` for every probability law `ν` on `X × Y`. -/
theorem sec5_1_hgr_mem_Icc (ν : X → Y → ℝ) (hν0 : ∀ x y, 0 ≤ ν x y)
    (hν1 : ∑ x, ∑ y, ν x y = 1) : 0 ≤ hgr ν ∧ hgr ν ≤ 1 :=
  sec5_1_hgr_mem_Icc_proof ν hν0 hν1

/-- Lemma 5.1, inequality (5.2): the Hilbert-space two-projections Poincaré inequality
`Var_ν(f) ≤ (1 - σ₂(ν))⁻¹ (‖f - P_Y f‖² + ‖f - P_X f‖²)` for a finite law `ν` with `σ₂(ν) < 1` and
`f` with values in a complex inner product space. -/
theorem lem_5_1_poincare {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ν : X → Y → ℝ) (hν0 : ∀ x y, 0 ≤ ν x y) (hν1 : ∑ x, ∑ y, ν x y = 1) (hσ : hgr ν < 1)
    (f : X → Y → E) :
    ∑ x, ∑ y, ν x y * ‖f x y - meanVec ν f‖ ^ 2 ≤
      (1 / (1 - hgr ν)) *
        (∑ x, ∑ y, ν x y * ‖f x y - condExpY ν f y‖ ^ 2 +
          ∑ x, ∑ y, ν x y * ‖f x y - condExpX ν f x‖ ^ 2) :=
  lem_5_1_poincare_proof ν hν0 hν1 hσ f

/-- Lemma 5.1, inequality (5.3): the same bound with any function `g` of `y` and any function `h`
of `x` in place of `P_Y f` and `P_X f`. -/
theorem lem_5_1_poincare_any {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ν : X → Y → ℝ) (hν0 : ∀ x y, 0 ≤ ν x y) (hν1 : ∑ x, ∑ y, ν x y = 1) (hσ : hgr ν < 1)
    (f : X → Y → E) (g : Y → E) (h : X → E) :
    ∑ x, ∑ y, ν x y * ‖f x y - meanVec ν f‖ ^ 2 ≤
      (1 / (1 - hgr ν)) *
        (∑ x, ∑ y, ν x y * ‖f x y - g y‖ ^ 2 + ∑ x, ∑ y, ν x y * ‖f x y - h x‖ ^ 2) :=
  lem_5_1_poincare_any_proof ν hν0 hν1 hσ f g h

/-- Proposition 5.2(1): on every connected component `H_j` of the support with `|H_j| > 1`,
`σ₂(μ_j) < 1`; in particular `κ_μ^spec < ∞` for every finite game (Theorem 1.1). -/
theorem prop_5_2_1_strict (G : Game X Y A B) (hG : G.IsProb) (c : G.Comp)
    (hc : 1 < G.compSize c) : hgr (G.compLaw c) < 1 :=
  prop_5_2_1_strict_proof G hG c hc

/-- Proposition 5.2(2), finite case: when both marginals of a finite law `ν` have at least two
points of positive mass, `σ₂(ν)` is attained by a pair of real functions of mean zero and second
moment one. -/
theorem prop_5_2_2_attained (ν : X → Y → ℝ) (hν0 : ∀ x y, 0 ≤ ν x y)
    (hν1 : ∑ x, ∑ y, ν x y = 1)
    (hX : 2 ≤ (univ.filter fun x => 0 < margX ν x).card)
    (hY : 2 ≤ (univ.filter fun y => 0 < margY ν y).card) :
    ∃ (u : X → ℝ) (v : Y → ℝ),
      ∑ x, margX ν x * u x = 0 ∧ ∑ y, margY ν y * v y = 0 ∧
      ∑ x, margX ν x * u x ^ 2 = 1 ∧ ∑ y, margY ν y * v y ^ 2 = 1 ∧
      ∑ x, ∑ y, ν x y * u x * v y = hgr ν :=
  prop_5_2_2_attained_proof ν hν0 hν1 hX hY

/-- Proposition 5.2(2), finite case (and Theorem 1.4(3)): the constant `(1 - σ₂(ν))⁻¹` in (5.2) is
exact; equality holds for `f(x, y) = (u(x) + v(y)) e` with `(u, v)` a pair attaining `σ₂(ν)` and
`e` a unit vector. -/
theorem prop_5_2_2_sharp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ν : X → Y → ℝ) (hν0 : ∀ x y, 0 ≤ ν x y) (hν1 : ∑ x, ∑ y, ν x y = 1) (hσ : hgr ν < 1)
    (u : X → ℝ) (v : Y → ℝ) (hu0 : ∑ x, margX ν x * u x = 0) (hv0 : ∑ y, margY ν y * v y = 0)
    (hu1 : ∑ x, margX ν x * u x ^ 2 = 1) (hv1 : ∑ y, margY ν y * v y ^ 2 = 1)
    (huv : ∑ x, ∑ y, ν x y * u x * v y = hgr ν) (e : E) (he : ‖e‖ = 1) :
    ∑ x, ∑ y, ν x y * ‖((u x + v y : ℝ) : ℂ) • e - meanVec ν (fun x y => ((u x + v y : ℝ) : ℂ) • e)‖ ^ 2 =
      (1 / (1 - hgr ν)) *
        (∑ x, ∑ y, ν x y *
            ‖((u x + v y : ℝ) : ℂ) • e - condExpY ν (fun x y => ((u x + v y : ℝ) : ℂ) • e) y‖ ^ 2 +
          ∑ x, ∑ y, ν x y *
            ‖((u x + v y : ℝ) : ℂ) • e - condExpX ν (fun x y => ((u x + v y : ℝ) : ℂ) • e) x‖ ^ 2) :=
  prop_5_2_2_sharp_proof ν hν0 hν1 hσ u v hu0 hv0 hu1 hv1 huv e he

/-! ## Section 5.2: the mean-vector Pythagorean conditioning bound -/

/-- Proposition 5.3 (mean-vector Pythagorean conditioning bound), from the output of Section 4
(`ExposureBound`: Lemmas 3.2(1), 3.3, the identities of Section 4.1 and Lemma 4.1(2)): for every
`k`, every strategy for `k` copies and every proper `C` with `p_C > 0`,
`s̄ ≤ ω_qc(G) + √(τ/2) + 2√(κ_μ^spec τ)`. -/
theorem prop_5_3_conditioning (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (h4 : ExposureBound.{u} G) : ConditioningBound.{u} G (ωqc.{u} G) (κspec G) :=
  prop_5_3_conditioning_proof G hG h4

/-! ## Section 6.1: the classical tested-set transfer -/

/-- Lemma 6.1: under every commuting-operator strategy for `k` repetitions, each coordinate win
probability satisfies `E[I_i] ≤ ω_qc(G)`. -/
theorem lem_6_1_marginal (G : Game X Y A B) (hG : G.IsProb) {k : ℕ} (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RepStrategy X Y A B k H) (i : Fin k) :
    (∑ ω, if ω i = true then winLaw G S ω else 0) ≤ ωqc.{u} G :=
  lem_6_1_marginal_proof G hG H S i

/-- Lemma 6.1 and Theorem 1.1 (last sentence): if `ω_qc(G) = 0`, then `Pr[W_k ≥ 1] = 0` under every
commuting-operator strategy for `k` repetitions. -/
theorem thm_1_1_zero_value (G : Game X Y A B) (hG : G.IsProb) (h0 : ωqc.{u} G = 0) {k : ℕ}
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RepStrategy X Y A B k H) : probAtLeast (winLaw G S) 1 = 0 :=
  thm_1_1_zero_value_proof G hG h0 H S

/-- Lemma 6.2 (upper-tail tested-set sampling): for any law `P` of `{0,1}`-valued `(I_1, …, I_k)`,
`0 < q₀ < q < 1`, `0 < ε < 1` and `p_H = Pr[W ≥ ⌈q k⌉] > 0`, with
`ℓ = ⌈log(4/(ε p_H)) / log(q/q₀)⌉ ≥ 1` there is `C ⊆ [k]` with `|C| ≤ ℓ`, `p_C ≥ p_H q^ℓ / 2` and
`Pr[W < q₀ k | E_C] ≤ ε`. -/
theorem lem_6_2_sampling {k : ℕ} (P : (Fin k → Bool) → ℝ) (hP0 : ∀ ω, 0 ≤ P ω)
    (hP1 : ∑ ω, P ω = 1) (q₀ q ε : ℝ) (hq₀ : 0 < q₀) (hq₀q : q₀ < q) (hq : q < 1) (hε0 : 0 < ε)
    (hε1 : ε < 1) (pH : ℝ) (hpH : pH = probAtLeast P ⌈q * k⌉₊) (hpH0 : 0 < pH) (ℓ : ℕ)
    (hℓ : ℓ = ⌈Real.log (4 / (ε * pH)) / Real.log (q / q₀)⌉₊) :
    1 ≤ ℓ ∧ ∃ C : Finset (Fin k), C.card ≤ ℓ ∧ 1 / 2 * pH * q ^ ℓ ≤ probAll P C ∧
      (∑ ω, if (wins ω : ℝ) < q₀ * k ∧ ∀ j ∈ C, ω j = true then P ω else 0) / probAll P C ≤ ε :=
  lem_6_2_sampling_proof P hP0 hP1 q₀ q ε hq₀ hq₀q hq hε0 hε1 pH hpH hpH0 ℓ hℓ

/-- Proposition 6.3 (conditioning-to-threshold transfer), Boolean games: if every proper `C` with
`p_C > 0` and `τ(C) < τ₀` has `s̄ ≤ v + δ/4`, then `Pr[W_k ≥ ⌈(v + δ) k⌉] ≤ exp(-δ τ₀ k/(8(1 + log d)))`
for every `k ≥ 1` and every commuting-operator strategy for `k` repetitions. -/
theorem prop_6_3_transfer (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (hv : ωqc.{u} G < 1) (δ τ₀ : ℝ) (hδ : 0 < δ)
    (hδv : δ < 1 - ωqc.{u} G) (hτ₀ : 0 < τ₀) (hτ₀δ : τ₀ ≤ δ / 4)
    (h61 : ∀ (k : ℕ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (S : RepStrategy X Y A B k H) (C : Finset (Fin k)), C ≠ univ →
      0 < probAll (winLaw G S) C → condCost (answerCount A B) (winLaw G S) C < τ₀ →
      condWinAvg (winLaw G S) C ≤ ωqc.{u} G + δ / 4)
    {k : ℕ} (hk : 1 ≤ k) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : RepStrategy X Y A B k H) :
    probAtLeast (winLaw G S) ⌈(ωqc.{u} G + δ) * k⌉₊ ≤
      Real.exp (-(δ * τ₀ / (8 * (1 + Real.log (answerCount A B))) * k)) :=
  prop_6_3_transfer_proof G hG hv (tensor_power_law_proof G) δ τ₀ hδ hδv hτ₀ hτ₀δ h61 hk H S

/-! ## Theorem 1.1 -/

/-- Theorem 1.1 (cubic threshold concentration), inequality (6.7):
`Pr[W_k ≥ ⌈(v + δ) k⌉] ≤ exp(-δ³ k / (128 (1 + 8 κ_μ^spec) (1 + log d)))` for every `0 < δ < 1 - v`,
`k ≥ 1` and commuting-operator strategy for `k` repetitions, where `v = ω_qc(G) < 1`. -/
theorem thm_1_1_threshold (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (hv : ωqc.{u} G < 1) (h53 : ConditioningBound.{u} G (ωqc.{u} G) (κspec G))
     (δ : ℝ) (hδ : 0 < δ) (hδv : δ < 1 - ωqc.{u} G) {k : ℕ}
    (hk : 1 ≤ k) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RepStrategy X Y A B k H) :
    probAtLeast (winLaw G S) ⌈(ωqc.{u} G + δ) * k⌉₊ ≤
      Real.exp (-(δ ^ 3 * k / (128 * (1 + 8 * κspec G) * (1 + Real.log (answerCount A B))))) :=
  thm_1_1_threshold_proof G hG hv h53 δ hδ hδv hk H S

/-- Theorem 1.1, inequality (6.8): the all-wins bound
`ω_qc(G^{⊗k}) ≤ exp(-(1 - v)³ k / (128 (1 + 8 κ_μ^spec) (1 + log d)))` for every `k ≥ 1`. -/
theorem thm_1_1_all_wins (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (hv : ωqc.{u} G < 1) (h53 : ConditioningBound.{u} G (ωqc.{u} G) (κspec G))
    {k : ℕ} (hk : 1 ≤ k) :
    ωqcRep.{u} G k ≤
      Real.exp (-((1 - ωqc.{u} G) ^ 3 * k /
        (128 * (1 + 8 * κspec G) * (1 + Real.log (answerCount A B))))) :=
  thm_1_1_all_wins_proof G hG hv h53 hk

/-! ## Section 6.3: anchored games -/

/-- Lemma 6.4(1), connectedness: the support of `μ_⊥` is connected. -/
theorem lem_6_4_connected (G : Game X Y A B) (hG : G.IsProb) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (G.anchor α).supportGraph.Connected :=
  lem_6_4_connected_proof G hG α hα0 hα1

/-- Lemma 6.4(1), identity (6.9): `σ₂(μ_⊥) = (1 - α) σ₂^full(μ) ≤ 1 - α` (on the single component of
the support of `μ_⊥`). -/
theorem lem_6_4_hgr (G : Game X Y A B) (hG : G.IsProb) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (c : (G.anchor α).Comp) :
    hgr ((G.anchor α).compLaw c) = (1 - α) * hgr G.μ ∧ (1 - α) * hgr G.μ ≤ 1 - α :=
  lem_6_4_hgr_proof G hG α hα0 hα1 c

/-- Lemma 6.4(1): `κ_{μ_⊥}^spec = 2/(1 - (1 - α) σ₂^full(μ)) ≤ 2/α`, and `κ_{μ_⊥}^spec = 2` when
`σ₂^full(μ) = 0`. -/
theorem lem_6_4_kappa (G : Game X Y A B) (hG : G.IsProb) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    κspec (G.anchor α) = 2 / (1 - (1 - α) * hgr G.μ) ∧ κspec (G.anchor α) ≤ 2 / α ∧
      (hgr G.μ = 0 → κspec (G.anchor α) = 2) :=
  lem_6_4_kappa_proof G hG α hα0 hα1

/-- Lemma 6.4(2), identity (6.10): `ω_qc(G_⊥) = 1 - (1 - α)² (1 - ω_qc(G))`. -/
theorem lem_6_4_value (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ωqc.{u} (G.anchor α) = 1 - (1 - α) ^ 2 * (1 - ωqc.{u} G) :=
  lem_6_4_value_proof G hG α hα0 hα1

/-! ## Theorem 1.2 -/

/-- Theorem 1.2(1) (free games): for a product distribution `μ = μ_X × μ_Y`, `σ₂(μ) = 0`,
`κ_μ^spec ≤ 2` (equal to `2` when `|supp μ| > 1` and `0` when `|supp μ| = 1`), and
`Pr[W_k ≥ ⌈(v + δ) k⌉] ≤ exp(-δ³ k/(2176 (1 + log d)))`. -/
theorem thm_1_2_free (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (pX : X → ℝ) (pY : Y → ℝ) (hprod : ∀ x y, G.μ x y = pX x * pY y) (hv : ωqc.{u} G < 1)
    (h53 : ConditioningBound.{u} G (ωqc.{u} G) (κspec G))  :
    hgr G.μ = 0 ∧ κspec G ≤ 2 ∧ (1 < Nat.card G.Supp → κspec G = 2) ∧
      (Nat.card G.Supp = 1 → κspec G = 0) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 - ωqc.{u} G → ∀ k : ℕ, 1 ≤ k →
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (S : RepStrategy X Y A B k H),
          probAtLeast (winLaw G S) ⌈(ωqc.{u} G + δ) * k⌉₊ ≤
            Real.exp (-(δ ^ 3 * k / (2176 * (1 + Real.log (answerCount A B))))) :=
  thm_1_2_free_proof G hG pX pY hprod hv h53

/-- Theorem 1.2(2) (anchored games): for `0 < α < 1` and a base game with `ω_qc(G₀) < 1`,
`v_⊥ = ω_qc(G_⊥) = 1 - (1 - α)²(1 - ω_qc(G₀)) < 1`, `μ_⊥` has connected support with
`σ₂(μ_⊥) = (1 - α) σ₂^full(μ₀) ≤ 1 - α`, `κ_{μ_⊥}^spec ≤ 2/α`, and
`Pr[W_k ≥ ⌈(v_⊥ + δ) k⌉] ≤ exp(-α δ³ k/(2176 (1 + log d)))`. -/
theorem thm_1_2_anchored (G₀ : Game X Y A B) [Nonempty A] [Nonempty B] (hG₀ : G₀.IsProb)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hv₀ : ωqc.{u} G₀ < 1)
    (h53 : ConditioningBound.{u} (G₀.anchor α) (ωqc.{u} (G₀.anchor α)) (κspec (G₀.anchor α)))
     :
    ωqc.{u} (G₀.anchor α) = 1 - (1 - α) ^ 2 * (1 - ωqc.{u} G₀) ∧ ωqc.{u} (G₀.anchor α) < 1 ∧
      (G₀.anchor α).supportGraph.Connected ∧
      (∀ c : (G₀.anchor α).Comp, hgr ((G₀.anchor α).compLaw c) = (1 - α) * hgr G₀.μ) ∧
      (1 - α) * hgr G₀.μ ≤ 1 - α ∧ κspec (G₀.anchor α) ≤ 2 / α ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 - ωqc.{u} (G₀.anchor α) → ∀ k : ℕ, 1 ≤ k →
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (S : RepStrategy (Option X) (Option Y) A B k H),
          probAtLeast (winLaw (G₀.anchor α) S) ⌈(ωqc.{u} (G₀.anchor α) + δ) * k⌉₊ ≤
            Real.exp (-(α * δ ^ 3 * k / (2176 * (1 + Real.log (answerCount A B))))) :=
  thm_1_2_anchored_proof G₀ hG₀ α hα0 hα1 hv₀ h53

/-- Theorem 1.2(3) (spectral-expander games): if every component with `|H_j| > 1` has
`σ₂(μ_j) ≤ 1 - γ` for some `γ ∈ (0, 1]`, then `κ_μ^spec ≤ 2/γ` and
`Pr[W_k ≥ ⌈(v + δ) k⌉] ≤ exp(-γ δ³ k/(2176 (1 + log d)))`. -/
theorem thm_1_2_expander (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (hv : ωqc.{u} G < 1) (h53 : ConditioningBound.{u} G (ωqc.{u} G) (κspec G))
     (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hgap : ∀ c : G.Comp, 1 < G.compSize c → hgr (G.compLaw c) ≤ 1 - γ) :
    κspec G ≤ 2 / γ ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 - ωqc.{u} G → ∀ k : ℕ, 1 ≤ k →
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (S : RepStrategy X Y A B k H),
          probAtLeast (winLaw G S) ⌈(ωqc.{u} G + δ) * k⌉₊ ≤
            Real.exp (-(γ * δ ^ 3 * k / (2176 * (1 + Real.log (answerCount A B))))) :=
  thm_1_2_expander_proof G hG hv h53 γ hγ0 hγ1 hgap

/-- Section 7.1 (Hoeffding's inequality [Hoe63, Theorem 2], used for completeness): for `k`
independent `Bernoulli(p)` indicators and `t ≤ p`, `Pr[W_k < t k] ≤ exp(-2 (p - t)² k)`. -/
theorem sec7_1_hoeffding : HoeffdingBernoulli :=
  hoeffding_bernoulli_proof

/-! ## Theorem 1.3 -/

/-- Theorem 1.3(1), completeness: if `ω_qc(G) ≥ c`, the threshold game `Γ_k` (accept iff
`W_k ≥ ⌈t k⌉`, `t = (c + s)/2`) has value at least `1 - exp(-Δ² k/8)`, `Δ = c - s`. -/
theorem thm_1_3_fixed_completeness (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (s c : ℝ) (hs : 0 ≤ s) (hsc : s < c) (hc : c ≤ 1)
    (hvc : c ≤ ωqc.{u} G) {k : ℕ} (hk : 1 ≤ k) :
    1 - Real.exp (-((c - s) ^ 2 * k / 8)) ≤ ωqcAtLeast.{u} G k ⌈(c + s) / 2 * k⌉₊ :=
  thm_1_3_fixed_completeness_proof G hG (tensor_power_law_proof G) hoeffding_bernoulli_proof s c hs hsc hc hvc hk

/-- Theorem 1.3(1), soundness, inequality (7.1): if `ω_qc(G) ≤ s`, then
`ω_qc(Γ_k) ≤ exp(-Δ³ k/(1024 (1 + 8 κ_μ^spec)(1 + log d)))`. -/
theorem thm_1_3_fixed_soundness (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (h53 : ConditioningBound.{u} G (ωqc.{u} G) (κspec G))
    (s c : ℝ) (hs : 0 ≤ s) (hsc : s < c) (hc : c ≤ 1) (hvs : ωqc.{u} G ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    ωqcAtLeast.{u} G k ⌈(c + s) / 2 * k⌉₊ ≤
      Real.exp (-((c - s) ^ 3 * k /
        (1024 * (1 + 8 * κspec G) * (1 + Real.log (answerCount A B))))) :=
  thm_1_3_fixed_soundness_proof G hG h53 s c hs hsc hc hvs hk

/-- Theorem 1.3(2), completeness, inequality (7.2): if `ω_qc(G) ≥ c`, the anchored threshold game
`Γ_{k,1/2}` (accept iff `W_k ≥ ⌈t_⊥ k⌉`, `t_⊥ = 1 - (2 - c - s)/8`) has value at least
`1 - exp(-Δ² k/128)`. -/
theorem thm_1_3_anchored_completeness (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (hG : G.IsProb) (s c : ℝ)
    (hs : 0 ≤ s) (hsc : s < c) (hc : c ≤ 1) (hvc : c ≤ ωqc.{u} G) {k : ℕ}
    (hk : 1 ≤ k) :
    1 - Real.exp (-((c - s) ^ 2 * k / 128)) ≤
      ωqcAtLeast.{u} (G.anchor (1 / 2)) k ⌈(1 - (2 - c - s) / 8) * k⌉₊ :=
  thm_1_3_anchored_completeness_proof G hG (tensor_power_law_proof (G.anchor (1 / 2))) hoeffding_bernoulli_proof s c hs hsc hc hvc hk

/-- Theorem 1.3(2), soundness, inequality (7.3): if `ω_qc(G) ≤ s`, then
`ω_qc(Γ_{k,1/2}) ≤ exp(-Δ³ k/(2162688 (1 + log d)))`. -/
theorem thm_1_3_anchored_soundness (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (hG : G.IsProb)
    (h53 : ConditioningBound.{u} (G.anchor (1 / 2)) (ωqc.{u} (G.anchor (1 / 2)))
      (κspec (G.anchor (1 / 2)))) (s c : ℝ) (hs : 0 ≤ s) (hsc : s < c)
    (hc : c ≤ 1) (hvs : ωqc.{u} G ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    ωqcAtLeast.{u} (G.anchor (1 / 2)) k ⌈(1 - (2 - c - s) / 8) * k⌉₊ ≤
      Real.exp (-((c - s) ^ 3 * k / (2162688 * (1 + Real.log (answerCount A B))))) :=
  thm_1_3_anchored_soundness_proof G hG h53 s c hs hsc hc hvs hk

/-- Theorem 1.3(2), the number of parallel copies: with `d ≤ 2^L` and
`k = ⌈2162688 Δ⁻³ (1 + L) n⌉`, both error bounds (7.2) and (7.3) are at most `2^{-n}`. -/
theorem thm_1_3_rounds (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (L n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdL : d ≤ 2 ^ L) (k : ℕ) (hk : k = ⌈2162688 * (Δ ^ 3)⁻¹ * (1 + L) * n⌉₊) :
    Real.exp (-(Δ ^ 2 * k / 128)) ≤ (2 : ℝ)⁻¹ ^ n ∧
      Real.exp (-(Δ ^ 3 * k / (2162688 * (1 + Real.log d)))) ≤ (2 : ℝ)⁻¹ ^ n :=
  thm_1_3_rounds_proof Δ hΔ0 hΔ1 L n d hn hd hdL k hk

end ParRep
