-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Defs
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Support components and maximal correlation (Proposition 5.2(1)(2))

Elementary facts on marginals and on the Hirschfeld–Gebelein–Rényi maximal correlation `hgr`:
the correlation set is bounded by `1` (`2 g h ≤ g² + h²`), symmetric, and empty when a marginal has
at most one point of positive mass; `0 ≤ hgr ν ≤ 1`; the correlation of centered functions is at
most `hgr ν` times the mean of their second moments. Then Proposition 5.2(2) (attainment, by
compactness of the normalized pairs supported on the marginal supports) and Proposition 5.2(1)
(strictness on a component, since `E[(u(X) - v(Y))²] = 0` and connectedness force a constant), and
the facts that the conditional law `μ_j` of a component is a probability law.
-/

@[expose] public section

open Finset

namespace ParRep

variable {X Y A B : Type*} [Fintype X] [Fintype Y]

/-! ## Marginals -/

omit [Fintype X] in
theorem comp_margX_nonneg {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (x : X) :
    0 ≤ margX ν x :=
  Finset.sum_nonneg fun y _ => hν0 x y

omit [Fintype Y] in
theorem comp_margY_nonneg {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (y : Y) :
    0 ≤ margY ν y :=
  Finset.sum_nonneg fun x _ => hν0 x y

omit [Fintype X] in
theorem comp_le_margX {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (x : X) (y : Y) :
    ν x y ≤ margX ν x :=
  Finset.single_le_sum (f := fun y' => ν x y') (fun y' _ => hν0 x y') (Finset.mem_univ y)

omit [Fintype Y] in
theorem comp_le_margY {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (x : X) (y : Y) :
    ν x y ≤ margY ν y :=
  Finset.single_le_sum (f := fun x' => ν x' y) (fun x' _ => hν0 x' y) (Finset.mem_univ x)

theorem comp_sum_margX (ν : X → Y → ℝ) : ∑ x, margX ν x = ∑ x, ∑ y, ν x y := rfl

theorem comp_sum_margY (ν : X → Y → ℝ) : ∑ y, margY ν y = ∑ x, ∑ y, ν x y :=
  Finset.sum_comm

theorem comp_sum_mul_left (ν : X → Y → ℝ) (f : X → ℝ) :
    ∑ x, ∑ y, ν x y * f x = ∑ x, margX ν x * f x := by
  simp only [margX, Finset.sum_mul]

theorem comp_sum_mul_right (ν : X → Y → ℝ) (f : Y → ℝ) :
    ∑ x, ∑ y, ν x y * f y = ∑ y, margY ν y * f y := by
  rw [Finset.sum_comm]
  simp only [margY, Finset.sum_mul]

/-- Centering on the `X` side shifts the mean. -/
theorem comp_centered_mean (ν : X → Y → ℝ) (hν1 : ∑ x, ∑ y, ν x y = 1) (g : X → ℝ) (a : ℝ) :
    ∑ x, margX ν x * (g x - a) = ∑ x, margX ν x * g x - a := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, comp_sum_margX, hν1, one_mul]

/-- Centering on the `Y` side shifts the mean. -/
theorem comp_centered_mean_Y (ν : X → Y → ℝ) (hν1 : ∑ x, ∑ y, ν x y = 1) (h : Y → ℝ) (b : ℝ) :
    ∑ y, margY ν y * (h y - b) = ∑ y, margY ν y * h y - b := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, comp_sum_margY, hν1, one_mul]

/-- The second moment of a shifted function on the `X` side. -/
theorem comp_centered_sq (ν : X → Y → ℝ) (hν1 : ∑ x, ∑ y, ν x y = 1) (g : X → ℝ) (a : ℝ) :
    ∑ x, margX ν x * (g x - a) ^ 2 =
      ∑ x, margX ν x * g x ^ 2 - 2 * a * ∑ x, margX ν x * g x + a ^ 2 := by
  have hpt : ∀ x, margX ν x * (g x - a) ^ 2 =
      margX ν x * g x ^ 2 - 2 * a * (margX ν x * g x) + a ^ 2 * margX ν x := fun x => by ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    comp_sum_margX, hν1, mul_one]

/-- The second moment of a shifted function on the `Y` side. -/
theorem comp_centered_sq_Y (ν : X → Y → ℝ) (hν1 : ∑ x, ∑ y, ν x y = 1) (h : Y → ℝ) (b : ℝ) :
    ∑ y, margY ν y * (h y - b) ^ 2 =
      ∑ y, margY ν y * h y ^ 2 - 2 * b * ∑ y, margY ν y * h y + b ^ 2 := by
  have hpt : ∀ y, margY ν y * (h y - b) ^ 2 =
      margY ν y * h y ^ 2 - 2 * b * (margY ν y * h y) + b ^ 2 * margY ν y := fun y => by ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    comp_sum_margY, hν1, mul_one]

/-- The correlation of shifted functions. -/
theorem comp_centered_corr (ν : X → Y → ℝ) (hν1 : ∑ x, ∑ y, ν x y = 1) (g : X → ℝ) (h : Y → ℝ)
    (a b : ℝ) :
    ∑ x, ∑ y, ν x y * (g x - a) * (h y - b) =
      ∑ x, ∑ y, ν x y * g x * h y - b * ∑ x, margX ν x * g x - a * ∑ y, margY ν y * h y +
        a * b := by
  have hpt : ∀ x y, ν x y * (g x - a) * (h y - b) =
      ν x y * g x * h y - b * (ν x y * g x) - a * (ν x y * h y) + a * b * ν x y :=
    fun x y => by ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [comp_sum_mul_left ν g, comp_sum_mul_right ν h, hν1, mul_one]

/-! ## Bounds on the correlation set -/

theorem comp_hgrSet_le_one {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) {r : ℝ}
    (hr : r ∈ hgrSet ν) : r ≤ 1 := by
  obtain ⟨g, h, -, -, hg2, hh2, rfl⟩ := hr
  have hpt : ∀ x y, ν x y * g x * h y ≤ ν x y * g x ^ 2 / 2 + ν x y * h y ^ 2 / 2 := by
    intro x y
    nlinarith [mul_nonneg (hν0 x y) (sq_nonneg (g x - h y))]
  calc ∑ x, ∑ y, ν x y * g x * h y
      ≤ ∑ x, ∑ y, (ν x y * g x ^ 2 / 2 + ν x y * h y ^ 2 / 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = (∑ x, ∑ y, ν x y * g x ^ 2) / 2 + (∑ x, ∑ y, ν x y * h y ^ 2) / 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_div]
    _ = 1 := by
        rw [comp_sum_mul_left ν (fun x => g x ^ 2), comp_sum_mul_right ν (fun y => h y ^ 2), hg2,
          hh2]
        norm_num

theorem comp_neg_mem_hgrSet {ν : X → Y → ℝ} {r : ℝ} (hr : r ∈ hgrSet ν) : -r ∈ hgrSet ν := by
  obtain ⟨g, h, hg0, hh0, hg2, hh2, rfl⟩ := hr
  refine ⟨fun x => -g x, h, ?_, hh0, ?_, hh2, ?_⟩
  · simp only [mul_neg, Finset.sum_neg_distrib, hg0, neg_zero]
  · simpa only [neg_sq] using hg2
  · simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]

theorem comp_hgrSet_bddAbove {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) :
    BddAbove (hgrSet ν) :=
  ⟨1, fun _ hr => comp_hgrSet_le_one hν0 hr⟩

theorem comp_le_hgr {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) {r : ℝ} (hr : r ∈ hgrSet ν) :
    r ≤ hgr ν :=
  le_csSup (comp_hgrSet_bddAbove hν0) hr

theorem comp_hgr_nonneg {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) : 0 ≤ hgr ν := by
  rcases (hgrSet ν).eq_empty_or_nonempty with he | ⟨r, hr⟩
  · rw [hgr, he, Real.sSup_empty]
  · have h1 := comp_le_hgr hν0 hr
    have h2 := comp_le_hgr hν0 (comp_neg_mem_hgrSet hr)
    linarith

theorem comp_hgr_le_one {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) : hgr ν ≤ 1 :=
  Real.sSup_le (fun _ hr => comp_hgrSet_le_one hν0 hr) zero_le_one

/-- Section 5.1: `σ₂(ν) ∈ [0, 1]` for every probability law `ν` (by `2 g h ≤ g² + h²`). -/
theorem comp_hgr_mem_Icc (ν : X → Y → ℝ) (hν0 : ∀ x y, 0 ≤ ν x y)
    (_hν1 : ∑ x, ∑ y, ν x y = 1) : 0 ≤ hgr ν ∧ hgr ν ≤ 1 :=
  ⟨comp_hgr_nonneg hν0, comp_hgr_le_one hν0⟩

/-- If a function has zero second moment under the `X`-marginal, every correlation vanishes. -/
theorem comp_corr_eq_zero_X {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (g : X → ℝ) (h : Y → ℝ)
    (hV : ∑ x, margX ν x * g x ^ 2 = 0) : ∑ x, ∑ y, ν x y * g x * h y = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
    mul_nonneg (comp_margX_nonneg hν0 x) (sq_nonneg (g x))).mp hV
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rcases mul_eq_zero.mp (hz x (mem_univ x)) with h0 | h0
  · rw [le_antisymm ((comp_le_margX hν0 x y).trans_eq h0) (hν0 x y)]
    ring
  · rw [(pow_eq_zero_iff two_ne_zero).mp h0]
    ring

/-- If a function has zero second moment under the `Y`-marginal, every correlation vanishes. -/
theorem comp_corr_eq_zero_Y {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (g : X → ℝ) (h : Y → ℝ)
    (hV : ∑ y, margY ν y * h y ^ 2 = 0) : ∑ x, ∑ y, ν x y * g x * h y = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
    mul_nonneg (comp_margY_nonneg hν0 y) (sq_nonneg (h y))).mp hV
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rcases mul_eq_zero.mp (hz y (mem_univ y)) with h0 | h0
  · rw [le_antisymm ((comp_le_margY hν0 x y).trans_eq h0) (hν0 x y)]
    ring
  · rw [(pow_eq_zero_iff two_ne_zero).mp h0]
    ring

/-- The correlation of centered functions is at most `σ₂(ν)` times the mean of their second
moments (normalize both functions, or use that a zero second moment kills the correlation). -/
theorem comp_corr_le_hgr {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (g : X → ℝ) (h : Y → ℝ)
    (hg0 : ∑ x, margX ν x * g x = 0) (hh0 : ∑ y, margY ν y * h y = 0) :
    ∑ x, ∑ y, ν x y * g x * h y ≤
      hgr ν * ((∑ x, margX ν x * g x ^ 2 + ∑ y, margY ν y * h y ^ 2) / 2) := by
  have hVg : 0 ≤ ∑ x, margX ν x * g x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (comp_margX_nonneg hν0 x) (sq_nonneg _)
  have hVh : 0 ≤ ∑ y, margY ν y * h y ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (comp_margY_nonneg hν0 y) (sq_nonneg _)
  have hσ := comp_hgr_nonneg hν0
  have hR : 0 ≤ hgr ν * ((∑ x, margX ν x * g x ^ 2 + ∑ y, margY ν y * h y ^ 2) / 2) :=
    mul_nonneg hσ (by linarith)
  rcases hVg.eq_or_lt with hg | hg
  · rw [comp_corr_eq_zero_X hν0 g h hg.symm]
    exact hR
  rcases hVh.eq_or_lt with hh | hh
  · rw [comp_corr_eq_zero_Y hν0 g h hh.symm]
    exact hR
  obtain ⟨s, hs2, hs⟩ : ∃ s : ℝ, s ^ 2 = ∑ x, margX ν x * g x ^ 2 ∧ 0 < s :=
    ⟨_, Real.sq_sqrt hVg, Real.sqrt_pos.mpr hg⟩
  obtain ⟨t, ht2, ht⟩ : ∃ t : ℝ, t ^ 2 = ∑ y, margY ν y * h y ^ 2 ∧ 0 < t :=
    ⟨_, Real.sq_sqrt hVh, Real.sqrt_pos.mpr hh⟩
  have hmem : (∑ x, ∑ y, ν x y * g x * h y) / (s * t) ∈ hgrSet ν := by
    refine ⟨fun x => g x / s, fun y => h y / t, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [mul_div_assoc', ← Finset.sum_div, hg0, zero_div]
    · simp only [mul_div_assoc', ← Finset.sum_div, hh0, zero_div]
    · simp only [div_pow, mul_div_assoc', ← Finset.sum_div, ← hs2]
      exact div_self (pow_pos hs 2).ne'
    · simp only [div_pow, mul_div_assoc', ← Finset.sum_div, ← ht2]
      exact div_self (pow_pos ht 2).ne'
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      field_simp
  have hle := comp_le_hgr hν0 hmem
  rw [div_le_iff₀ (mul_pos hs ht)] at hle
  have hst : s * t ≤ (∑ x, margX ν x * g x ^ 2 + ∑ y, margY ν y * h y ^ 2) / 2 := by
    nlinarith [sq_nonneg (s - t)]
  calc ∑ x, ∑ y, ν x y * g x * h y ≤ hgr ν * (s * t) := hle
    _ ≤ _ := mul_le_mul_of_nonneg_left hst hσ

/-! ## Degenerate marginals: the correlation set is empty -/

/-- If at most one point has positive weight, a mean-zero function has zero second moment. -/
theorem comp_sq_sum_eq_zero {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hcard : (univ.filter fun i => 0 < p i).card < 2) (g : ι → ℝ)
    (hg0 : ∑ i, p i * g i = 0) : ∑ i, p i * g i ^ 2 = 0 := by
  have hone := Finset.card_le_one.mp (Nat.lt_succ_iff.mp hcard)
  by_cases hex : ∃ i0, 0 < p i0
  · obtain ⟨i0, hi0⟩ := hex
    have hzero : ∀ i, i ≠ i0 → p i = 0 := by
      intro i hi
      refine le_antisymm (not_lt.mp fun h => hi ?_) (hp i)
      exact hone i (by simp [h]) i0 (by simp [hi0])
    have hsum : ∀ f : ι → ℝ, ∑ i, p i * f i = p i0 * f i0 := fun f =>
      Finset.sum_eq_single i0 (fun i _ hi => by simp [hzero i hi]) (by simp)
    rw [hsum] at hg0
    rw [hsum fun i => g i ^ 2]
    have hg : g i0 = 0 := by
      rcases mul_eq_zero.mp hg0 with h | h
      · exact absurd h hi0.ne'
      · exact h
    simp [hg]
  · push Not at hex
    exact Finset.sum_eq_zero fun i _ => by simp [le_antisymm (hex i) (hp i)]

theorem comp_hgrSet_eq_empty_X {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y)
    (hX : (univ.filter fun x => 0 < margX ν x).card < 2) : hgrSet ν = ∅ := by
  ext r
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨g, h, hg0, -, hg2, -, -⟩
  have := comp_sq_sum_eq_zero (margX ν) (comp_margX_nonneg hν0) hX g hg0
  linarith

theorem comp_hgrSet_eq_empty_Y {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y)
    (hY : (univ.filter fun y => 0 < margY ν y).card < 2) : hgrSet ν = ∅ := by
  ext r
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨g, h, -, hh0, -, hh2, -⟩
  have := comp_sq_sum_eq_zero (margY ν) (comp_margY_nonneg hν0) hY h hh0
  linarith

/-! ## Proposition 5.2(2): attainment -/

/-- With two points of positive weight there is a function of mean zero and second moment one. -/
theorem comp_exists_unit {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (h2 : 2 ≤ (univ.filter fun i => 0 < p i).card) :
    ∃ u : ι → ℝ, ∑ i, p i * u i = 0 ∧ ∑ i, p i * u i ^ 2 = 1 := by
  classical
  have h1 : 1 < (univ.filter fun i => 0 < p i).card := by omega
  obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
  have hD : 0 < p i1 * p i2 * (p i1 + p i2) := mul_pos (mul_pos hi1 hi2) (add_pos hi1 hi2)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ^ 2 * (p i1 * p i2 * (p i1 + p i2)) = 1 :=
    ⟨1 / Real.sqrt (p i1 * p i2 * (p i1 + p i2)), by
      rw [div_pow, one_pow, Real.sq_sqrt hD.le, one_div, inv_mul_cancel₀ hD.ne']⟩
  refine ⟨fun i => if i = i1 then c * p i2 else if i = i2 then -(c * p i1) else 0, ?_, ?_⟩
  · rw [Finset.sum_eq_add_of_mem i1 i2 (mem_univ _) (mem_univ _) hne
      (fun i _ hi => by simp [hi.1, hi.2])]
    beta_reduce
    rw [ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
    ring
  · rw [Finset.sum_eq_add_of_mem i1 i2 (mem_univ _) (mem_univ _) hne
      (fun i _ hi => by simp [hi.1, hi.2])]
    beta_reduce
    rw [ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
    linear_combination hc

theorem comp_mul_proj (p a : ℝ) (hp : 0 ≤ p) : p * (if 0 < p then a else 0) = p * a := by
  split_ifs with h
  · rfl
  · rw [le_antisymm (not_lt.mp h) hp]
    simp

theorem comp_mul_proj_sq (p a : ℝ) (hp : 0 ≤ p) :
    p * (if 0 < p then a else 0) ^ 2 = p * a ^ 2 := by
  split_ifs with h
  · rfl
  · rw [le_antisymm (not_lt.mp h) hp]
    simp

/-- A function of second moment one, set to zero off the support, takes values in `[-R, R]`. -/
theorem comp_proj_mem_Icc {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (u : ι → ℝ)
    (hu : ∑ i, p i * u i ^ 2 = 1) (R : ℝ) (hR : 1 + ∑ i, 1 / p i ≤ R) (i : ι) :
    (if 0 < p i then u i else 0) ∈ Set.Icc (-R) R := by
  have hsum : 0 ≤ ∑ i, 1 / p i := Finset.sum_nonneg fun i _ => one_div_nonneg.mpr (hp i)
  split_ifs with h
  · have h1 : p i * u i ^ 2 ≤ 1 := hu ▸ Finset.single_le_sum (f := fun i => p i * u i ^ 2)
        (fun j _ => mul_nonneg (hp j) (sq_nonneg _)) (mem_univ i)
    have h2 : u i ^ 2 ≤ 1 / p i := by
      rw [le_div_iff₀ h, mul_comm]
      exact h1
    have h3 : 1 / p i ≤ ∑ i, 1 / p i := Finset.single_le_sum (f := fun i => 1 / p i)
        (fun j _ => one_div_nonneg.mpr (hp j)) (mem_univ i)
    constructor <;> nlinarith [sq_nonneg (u i - 1 / 2), sq_nonneg (u i + 1 / 2)]
  · constructor <;> linarith

/-- Setting functions to zero off the marginal supports does not change the correlation. -/
theorem comp_corr_proj {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (u : X → ℝ) (v : Y → ℝ) :
    ∑ x, ∑ y, ν x y * (if 0 < margX ν x then u x else 0) * (if 0 < margY ν y then v y else 0) =
      ∑ x, ∑ y, ν x y * u x * v y := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rcases (hν0 x y).eq_or_lt with h | h
  · rw [← h]
    simp
  · rw [ite_eq_left (h.trans_le (comp_le_margX hν0 x y)),
      ite_eq_left (h.trans_le (comp_le_margY hν0 x y))]

/-- Proposition 5.2(2), finite case: `σ₂(ν)` is attained when both marginals have at least two
points of positive mass. -/
theorem prop_5_2_2_attained_proof (ν : X → Y → ℝ) (hν0 : ∀ x y, 0 ≤ ν x y)
    (_hν1 : ∑ x, ∑ y, ν x y = 1)
    (hX : 2 ≤ (univ.filter fun x => 0 < margX ν x).card)
    (hY : 2 ≤ (univ.filter fun y => 0 < margY ν y).card) :
    ∃ (u : X → ℝ) (v : Y → ℝ),
      ∑ x, margX ν x * u x = 0 ∧ ∑ y, margY ν y * v y = 0 ∧
      ∑ x, margX ν x * u x ^ 2 = 1 ∧ ∑ y, margY ν y * v y ^ 2 = 1 ∧
      ∑ x, ∑ y, ν x y * u x * v y = hgr ν := by
  have hmX := comp_margX_nonneg hν0
  have hmY := comp_margY_nonneg hν0
  have hSX : 0 ≤ ∑ x, 1 / margX ν x := Finset.sum_nonneg fun x _ => one_div_nonneg.mpr (hmX x)
  have hSY : 0 ≤ ∑ y, 1 / margY ν y := Finset.sum_nonneg fun y _ => one_div_nonneg.mpr (hmY y)
  -- The feasible pairs, cut down to a compact box.
  let R : ℝ := 1 + ∑ x, 1 / margX ν x + ∑ y, 1 / margY ν y
  let K : Set ((X → ℝ) × (Y → ℝ)) :=
    {uv | ∑ x, margX ν x * uv.1 x = 0} ∩ {uv | ∑ y, margY ν y * uv.2 y = 0} ∩
      {uv | ∑ x, margX ν x * uv.1 x ^ 2 = 1} ∩ {uv | ∑ y, margY ν y * uv.2 y ^ 2 = 1}
  let Box : Set ((X → ℝ) × (Y → ℝ)) :=
    (Set.univ.pi fun _ : X => Set.Icc (-R) R) ×ˢ (Set.univ.pi fun _ : Y => Set.Icc (-R) R)
  have hKc : IsClosed K := by
    refine ((IsClosed.inter ?_ ?_).inter ?_).inter ?_ <;>
      exact isClosed_eq (by fun_prop) continuous_const
  have hBox : IsCompact Box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hcomp : IsCompact (K ∩ Box) := hBox.inter_left hKc
  have hmem : ∀ (g : X → ℝ) (h : Y → ℝ), ∑ x, margX ν x * g x = 0 →
      ∑ y, margY ν y * h y = 0 → ∑ x, margX ν x * g x ^ 2 = 1 → ∑ y, margY ν y * h y ^ 2 = 1 →
      ((fun x => if 0 < margX ν x then g x else 0),
        (fun y => if 0 < margY ν y then h y else 0)) ∈ K ∩ Box := by
    intro g h hg0 hh0 hg2 hh2
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩
    · show ∑ x, margX ν x * (if 0 < margX ν x then g x else 0) = 0
      exact (Finset.sum_congr rfl fun x _ => comp_mul_proj _ _ (hmX x)).trans hg0
    · show ∑ y, margY ν y * (if 0 < margY ν y then h y else 0) = 0
      exact (Finset.sum_congr rfl fun y _ => comp_mul_proj _ _ (hmY y)).trans hh0
    · show ∑ x, margX ν x * (if 0 < margX ν x then g x else 0) ^ 2 = 1
      exact (Finset.sum_congr rfl fun x _ => comp_mul_proj_sq _ _ (hmX x)).trans hg2
    · show ∑ y, margY ν y * (if 0 < margY ν y then h y else 0) ^ 2 = 1
      exact (Finset.sum_congr rfl fun y _ => comp_mul_proj_sq _ _ (hmY y)).trans hh2
    · exact Set.mem_univ_pi.mpr fun x =>
        comp_proj_mem_Icc (margX ν) hmX g hg2 R (by simp only [R]; linarith) x
    · exact Set.mem_univ_pi.mpr fun y =>
        comp_proj_mem_Icc (margY ν) hmY h hh2 R (by simp only [R]; linarith) y
  obtain ⟨u0, hu00, hu02⟩ := comp_exists_unit (margX ν) hX
  obtain ⟨v0, hv00, hv02⟩ := comp_exists_unit (margY ν) hY
  have hne : (K ∩ Box).Nonempty := ⟨_, hmem u0 v0 hu00 hv00 hu02 hv02⟩
  have hcont : Continuous fun uv : (X → ℝ) × (Y → ℝ) => ∑ x, ∑ y, ν x y * uv.1 x * uv.2 y := by
    fun_prop
  obtain ⟨uv, huv, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hgreat : IsGreatest (hgrSet ν) (∑ x, ∑ y, ν x y * uv.1 x * uv.2 y) := by
    refine ⟨⟨uv.1, uv.2, huv.1.1.1.1, huv.1.1.1.2, huv.1.1.2, huv.1.2, rfl⟩, ?_⟩
    rintro r ⟨g, h, hg0, hh0, hg2, hh2, rfl⟩
    rw [← comp_corr_proj hν0 g h]
    exact isMaxOn_iff.mp hmax _ (hmem g h hg0 hh0 hg2 hh2)
  exact ⟨uv.1, uv.2, huv.1.1.1.1, huv.1.1.1.2, huv.1.1.2, huv.1.2, hgreat.csSup_eq.symm⟩

/-! ## Components: the conditional law is a probability law -/

omit [Fintype X] [Fintype Y] in
theorem comp_exists_rep (G : Game X Y A B) (c : G.Comp) :
    ∃ p : G.Supp, G.supportGraph.connectedComponentMk p = c :=
  SimpleGraph.ConnectedComponent.ind
    (β := fun c => ∃ p : G.Supp, G.supportGraph.connectedComponentMk p = c) (fun p => ⟨p, rfl⟩) c

omit [Fintype X] [Fintype Y] in
theorem comp_inComp_rep (G : Game X Y A B) {c : G.Comp} {p : G.Supp}
    (hp : G.supportGraph.connectedComponentMk p = c) : G.InComp c p.1.1 p.1.2 :=
  ⟨p.2, hp⟩

open Classical in
theorem comp_compMass_pos (G : Game X Y A B) (hG : G.IsProb) (c : G.Comp) :
    0 < G.compMass c := by
  obtain ⟨p, hp⟩ := comp_exists_rep G c
  have hin := comp_inComp_rep G hp
  unfold Game.compMass
  have hterm : ∀ x y, 0 ≤ (if G.InComp c x y then G.μ x y else 0) := fun x y => by
    split_ifs
    exacts [hG.1 x y, le_rfl]
  calc 0 < G.μ p.1.1 p.1.2 := p.2
    _ = (if G.InComp c p.1.1 p.1.2 then G.μ p.1.1 p.1.2 else 0) := (ite_eq_left hin).symm
    _ ≤ ∑ y, (if G.InComp c p.1.1 y then G.μ p.1.1 y else 0) :=
        Finset.single_le_sum (f := fun y => if G.InComp c p.1.1 y then G.μ p.1.1 y else 0)
          (fun y _ => hterm _ y) (mem_univ _)
    _ ≤ ∑ x, ∑ y, (if G.InComp c x y then G.μ x y else 0) :=
        Finset.single_le_sum (f := fun x => ∑ y, if G.InComp c x y then G.μ x y else 0)
          (fun x _ => Finset.sum_nonneg fun y _ => hterm x y) (mem_univ _)

theorem comp_compLaw_nonneg (G : Game X Y A B) (hG : G.IsProb) (c : G.Comp) (x : X) (y : Y) :
    0 ≤ G.compLaw c x y := by
  unfold Game.compLaw
  split_ifs
  exacts [div_nonneg (hG.1 x y) (comp_compMass_pos G hG c).le, le_rfl]

open Classical in
theorem comp_compLaw_sum (G : Game X Y A B) (hG : G.IsProb) (c : G.Comp) :
    ∑ x, ∑ y, G.compLaw c x y = 1 := by
  have hm := comp_compMass_pos G hG c
  have hpt : ∀ x y, G.compLaw c x y =
      (if G.InComp c x y then G.μ x y else 0) / G.compMass c := by
    intro x y
    unfold Game.compLaw
    split_ifs <;> simp
  simp_rw [hpt, ← Finset.sum_div]
  exact div_self hm.ne'

theorem comp_compLaw_pos (G : Game X Y A B) (hG : G.IsProb) {c : G.Comp} {x : X} {y : Y}
    (h : G.InComp c x y) : 0 < G.compLaw c x y := by
  unfold Game.compLaw
  rw [ite_eq_left h]
  exact div_pos h.1 (comp_compMass_pos G hG c)

theorem comp_inComp_of_pos (G : Game X Y A B) {c : G.Comp} {x : X} {y : Y}
    (h : 0 < G.compLaw c x y) : G.InComp c x y := by
  by_contra hn
  unfold Game.compLaw at h
  rw [ite_eq_right hn] at h
  exact lt_irrefl 0 h

theorem comp_hgr_compLaw_nonneg (G : Game X Y A B) (hG : G.IsProb) (c : G.Comp) :
    0 ≤ hgr (G.compLaw c) :=
  comp_hgr_nonneg (comp_compLaw_nonneg G hG c)

theorem comp_hgr_compLaw_le_one (G : Game X Y A B) (hG : G.IsProb) (c : G.Comp) :
    hgr (G.compLaw c) ≤ 1 :=
  comp_hgr_le_one (comp_compLaw_nonneg G hG c)

/-! ## Proposition 5.2(1): strictness -/

omit [Fintype X] [Fintype Y] in
/-- Along a walk inside the component, a pair `(u, v)` with `u(x) = v(y)` on the component keeps
`u` constant. -/
theorem comp_walk_const (G : Game X Y A B) (c : G.Comp) (u : X → ℝ) (v : Y → ℝ)
    (hkey : ∀ q : G.Supp, G.supportGraph.connectedComponentMk q = c → u q.1.1 = v q.1.2)
    {a b : G.Supp} (w : G.supportGraph.Walk a b) (ha : G.supportGraph.connectedComponentMk a = c) :
    u a.1.1 = u b.1.1 := by
  induction w with
  | nil => rfl
  | @cons a p1 b hadj w ih =>
    have hp1 : G.supportGraph.connectedComponentMk p1 = c :=
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans ha
    rw [← ih hp1]
    rcases hadj.2 with h | h
    · rw [h]
    · rw [hkey a ha, hkey p1 hp1, h]

/-- The attained case of Proposition 5.2(1). -/
theorem comp_hgr_lt_one_of_attained (G : Game X Y A B) (hG : G.IsProb) (c : G.Comp)
    (hX : 2 ≤ (univ.filter fun x => 0 < margX (G.compLaw c) x).card)
    (hY : 2 ≤ (univ.filter fun y => 0 < margY (G.compLaw c) y).card) :
    hgr (G.compLaw c) < 1 := by
  have hν0 := comp_compLaw_nonneg G hG c
  have hν1 := comp_compLaw_sum G hG c
  obtain ⟨u, v, hu0, -, hu1, hv1, huv⟩ := prop_5_2_2_attained_proof _ hν0 hν1 hX hY
  refine lt_of_le_of_ne (comp_hgr_le_one hν0) fun heq => ?_
  -- `E[(u(X) - v(Y))²] = 2 - 2 σ₂ = 0`.
  have hsq : ∑ x, ∑ y, G.compLaw c x y * (u x - v y) ^ 2 = 0 := by
    calc ∑ x, ∑ y, G.compLaw c x y * (u x - v y) ^ 2
        = ∑ x, ∑ y, (G.compLaw c x y * u x ^ 2 + G.compLaw c x y * v y ^ 2 -
            2 * (G.compLaw c x y * u x * v y)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x, ∑ y, G.compLaw c x y * u x ^ 2 + ∑ x, ∑ y, G.compLaw c x y * v y ^ 2 -
            2 * ∑ x, ∑ y, G.compLaw c x y * u x * v y := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = 0 := by
          rw [comp_sum_mul_left _ (fun x => u x ^ 2), comp_sum_mul_right _ (fun y => v y ^ 2), hu1,
            hv1, huv, heq]
          norm_num
  have hterm : ∀ x y, 0 < G.compLaw c x y → u x = v y := by
    intro x y hxy
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hν0 x y) (sq_nonneg (u x - v y))).mp hsq x (mem_univ x)
    have hxy' := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      mul_nonneg (hν0 x y) (sq_nonneg (u x - v y))).mp hx y (mem_univ y)
    rcases mul_eq_zero.mp hxy' with h | h
    · exact absurd h hxy.ne'
    · exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  have hkey : ∀ q : G.Supp, G.supportGraph.connectedComponentMk q = c → u q.1.1 = v q.1.2 :=
    fun q hq => hterm _ _ (comp_compLaw_pos G hG (comp_inComp_rep G hq))
  -- Connectedness forces `u` to be constant on the `X`-support of `μ_j`.
  obtain ⟨p0, hp0⟩ := comp_exists_rep G c
  have hconst : ∀ x, 0 < margX (G.compLaw c) x → u x = u p0.1.1 := by
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y, 0 < G.compLaw c x y := by
      by_contra hn
      push Not at hn
      have : margX (G.compLaw c) x ≤ 0 := Finset.sum_nonpos fun y _ => hn y
      linarith
    obtain ⟨hμ, hmk⟩ := comp_inComp_of_pos G hy
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hp0.trans hmk.symm)
    exact (comp_walk_const G c u v hkey w hp0).symm
  have hsumX : ∑ x, margX (G.compLaw c) x = 1 := by
    rw [comp_sum_margX]
    exact hν1
  have hpt : ∀ n : ℕ, ∀ x, margX (G.compLaw c) x * u x ^ n =
      margX (G.compLaw c) x * u p0.1.1 ^ n := by
    intro n x
    rcases (comp_margX_nonneg hν0 x).eq_or_lt with h | h
    · rw [← h]
      simp
    · rw [hconst x h]
  have e1 : ∑ x, margX (G.compLaw c) x * u x = u p0.1.1 := by
    have := Finset.sum_congr rfl fun x (_ : x ∈ univ) => hpt 1 x
    simp only [pow_one] at this
    rw [this, ← Finset.sum_mul, hsumX, one_mul]
  have e2 : ∑ x, margX (G.compLaw c) x * u x ^ 2 = u p0.1.1 ^ 2 := by
    rw [Finset.sum_congr rfl fun x _ => hpt 2 x, ← Finset.sum_mul, hsumX, one_mul]
  rw [e1] at hu0
  rw [e2, hu0] at hu1
  norm_num at hu1

/-- Proposition 5.2(1): on every connected component `H_j` of the support with `|H_j| > 1`,
`σ₂(μ_j) < 1`. -/
theorem prop_5_2_1_strict_proof [Fintype A] [Fintype B] (G : Game X Y A B) (hG : G.IsProb)
    (c : G.Comp) (_hc : 1 < G.compSize c) : hgr (G.compLaw c) < 1 := by
  have hν0 := comp_compLaw_nonneg G hG c
  by_cases h2 : 2 ≤ (univ.filter fun x => 0 < margX (G.compLaw c) x).card ∧
      2 ≤ (univ.filter fun y => 0 < margY (G.compLaw c) y).card
  · exact comp_hgr_lt_one_of_attained G hG c h2.1 h2.2
  · rw [not_and_or, not_le, not_le] at h2
    rcases h2 with h | h
    · rw [hgr, comp_hgrSet_eq_empty_X hν0 h, Real.sSup_empty]
      exact one_pos
    · rw [hgr, comp_hgrSet_eq_empty_Y hν0 h, Real.sSup_empty]
      exact one_pos

end ParRep
