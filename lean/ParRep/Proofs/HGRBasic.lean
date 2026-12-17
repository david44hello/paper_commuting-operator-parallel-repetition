-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Defs

/-!
# Basic facts about the HGR maximal correlation (Section 5.1)

For a nonnegative weight `ν` on `X × Y`: every element of `hgrSet ν` is at most `1` (by
`g h ≤ (g² + h²)/2`), the set is symmetric under `g ↦ -g`, so `0 ≤ σ₂(ν) ≤ 1`
(`sec5_1_hgr_mem_Icc_proof`). We also prove the scalar maximal-correlation bound
`E_ν[g(X) h(Y)] ≤ σ₂(ν)/2 · (‖g‖² + ‖h‖²)` for every pair of mean-zero real functions
(`hgrb_scalar_bound`), including the degenerate case of a zero-norm function.
-/

@[expose] public section

open Finset

namespace ParRep

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ## Marginals -/

omit [Fintype X] in
theorem hgrb_margX_nonneg {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (x : X) :
    0 ≤ margX ν x :=
  Finset.sum_nonneg fun y _ => hν0 x y

omit [Fintype Y] in
theorem hgrb_margY_nonneg {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (y : Y) :
    0 ≤ margY ν y :=
  Finset.sum_nonneg fun x _ => hν0 x y

omit [Fintype X] in
theorem hgrb_le_margX {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (x : X) (y : Y) :
    ν x y ≤ margX ν x :=
  Finset.single_le_sum (f := fun y => ν x y) (fun y _ => hν0 x y) (Finset.mem_univ y)

omit [Fintype Y] in
theorem hgrb_le_margY {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (x : X) (y : Y) :
    ν x y ≤ margY ν y :=
  Finset.single_le_sum (f := fun x => ν x y) (fun x _ => hν0 x y) (Finset.mem_univ x)

/-- `∑_{x,y} ν(x,y) φ(x) = ∑_x ν_X(x) φ(x)`. -/
theorem hgrb_sum_X (ν : X → Y → ℝ) (φ : X → ℝ) :
    ∑ x, ∑ y, ν x y * φ x = ∑ x, margX ν x * φ x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [margX, Finset.sum_mul]

/-- `∑_{x,y} ν(x,y) ψ(y) = ∑_y ν_Y(y) ψ(y)`. -/
theorem hgrb_sum_Y (ν : X → Y → ℝ) (ψ : Y → ℝ) :
    ∑ x, ∑ y, ν x y * ψ y = ∑ y, margY ν y * ψ y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [margY, Finset.sum_mul]

/-! ## Bounds on the HGR set -/

/-- Every correlation in `hgrSet ν` is at most `1` (`g h ≤ (g² + h²)/2`). -/
theorem hgrb_mem_le_one {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) {r : ℝ}
    (hr : r ∈ hgrSet ν) : r ≤ 1 := by
  obtain ⟨g, h, -, -, hg2, hh2, rfl⟩ := hr
  have key : ∀ x y, ν x y * g x * h y ≤ ν x y * g x ^ 2 / 2 + ν x y * h y ^ 2 / 2 := by
    intro x y
    nlinarith [mul_nonneg (hν0 x y) (sq_nonneg (g x - h y))]
  calc ∑ x, ∑ y, ν x y * g x * h y
      ≤ ∑ x, ∑ y, (ν x y * g x ^ 2 / 2 + ν x y * h y ^ 2 / 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => key x y
    _ = (∑ x, ∑ y, ν x y * g x ^ 2) / 2 + (∑ x, ∑ y, ν x y * h y ^ 2) / 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_div]
    _ = 1 := by
        rw [hgrb_sum_X ν (fun x => g x ^ 2), hgrb_sum_Y ν (fun y => h y ^ 2), hg2, hh2]
        norm_num

theorem bddAbove_hgrSet {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) : BddAbove (hgrSet ν) :=
  ⟨1, fun _ hr => hgrb_mem_le_one hν0 hr⟩

theorem mem_hgrSet_le_hgr {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) {r : ℝ}
    (hr : r ∈ hgrSet ν) : r ≤ hgr ν :=
  le_csSup (bddAbove_hgrSet hν0) hr

theorem hgr_le_one {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) : hgr ν ≤ 1 :=
  Real.sSup_le (fun _ hr => hgrb_mem_le_one hν0 hr) zero_le_one

/-- `hgrSet ν` is symmetric: replacing `g` by `-g` negates the correlation. -/
theorem hgrb_neg_mem {ν : X → Y → ℝ} {r : ℝ} (hr : r ∈ hgrSet ν) : -r ∈ hgrSet ν := by
  obtain ⟨g, h, hg0, hh0, hg2, hh2, rfl⟩ := hr
  refine ⟨fun x => -g x, h, ?_, hh0, ?_, hh2, ?_⟩
  · simp only [mul_neg, Finset.sum_neg_distrib, hg0, neg_zero]
  · simp only [neg_sq, hg2]
  · simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]

theorem hgr_nonneg {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) : 0 ≤ hgr ν := by
  rcases (hgrSet ν).eq_empty_or_nonempty with hempty | ⟨r, hr⟩
  · rw [hgr, hempty, Real.sSup_empty]
  · have h1 := mem_hgrSet_le_hgr hν0 hr
    have h2 := mem_hgrSet_le_hgr hν0 (hgrb_neg_mem hr)
    linarith

set_option linter.unusedVariables false in
/-- Section 5.1: `σ₂(ν) ∈ [0, 1]` for every probability law `ν` on `X × Y`. -/
theorem sec5_1_hgr_mem_Icc_proof (ν : X → Y → ℝ) (hν0 : ∀ x y, 0 ≤ ν x y)
    (hν1 : ∑ x, ∑ y, ν x y = 1) : 0 ≤ hgr ν ∧ hgr ν ≤ 1 :=
  ⟨hgr_nonneg hν0, hgr_le_one hν0⟩

/-! ## The scalar maximal-correlation bound -/

/-- If `∑_x ν_X(x) g(x)² = 0`, then `ν(x, y) g(x) = 0` for all `x, y`. -/
theorem hgrb_degenerate_X {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (g : X → ℝ)
    (hA : ∑ x, margX ν x * g x ^ 2 = 0) (x : X) (y : Y) : ν x y * g x = 0 := by
  have hterm : margX ν x * g x ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (hgrb_margX_nonneg hν0 x) (sq_nonneg (g x))).1 hA x (Finset.mem_univ x)
  have h1 : ν x y * g x ^ 2 ≤ margX ν x * g x ^ 2 :=
    mul_le_mul_of_nonneg_right (hgrb_le_margX hν0 x y) (sq_nonneg _)
  have h2 : 0 ≤ ν x y * g x ^ 2 := mul_nonneg (hν0 x y) (sq_nonneg _)
  have h3 : ν x y * g x ^ 2 = 0 := by linarith
  have h4 : (ν x y * g x) ^ 2 = 0 := by
    have : (ν x y * g x) ^ 2 = ν x y * (ν x y * g x ^ 2) := by ring
    rw [this, h3, mul_zero]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h4

/-- If `∑_y ν_Y(y) h(y)² = 0`, then `ν(x, y) h(y) = 0` for all `x, y`. -/
theorem hgrb_degenerate_Y {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (h : Y → ℝ)
    (hB : ∑ y, margY ν y * h y ^ 2 = 0) (x : X) (y : Y) : ν x y * h y = 0 := by
  have hterm : margY ν y * h y ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      mul_nonneg (hgrb_margY_nonneg hν0 y) (sq_nonneg (h y))).1 hB y (Finset.mem_univ y)
  have h1 : ν x y * h y ^ 2 ≤ margY ν y * h y ^ 2 :=
    mul_le_mul_of_nonneg_right (hgrb_le_margY hν0 x y) (sq_nonneg _)
  have h2 : 0 ≤ ν x y * h y ^ 2 := mul_nonneg (hν0 x y) (sq_nonneg _)
  have h3 : ν x y * h y ^ 2 = 0 := by linarith
  have h4 : (ν x y * h y) ^ 2 = 0 := by
    have : (ν x y * h y) ^ 2 = ν x y * (ν x y * h y ^ 2) := by ring
    rw [this, h3, mul_zero]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h4

/-- The scalar HGR bound in arithmetic–geometric form: for real `g`, `h` of mean zero under the
marginals of `ν`, `∑ ν g h ≤ σ₂(ν)/2 · (∑ ν_X g² + ∑ ν_Y h²)`. -/
theorem hgrb_scalar_bound {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (g : X → ℝ) (h : Y → ℝ)
    (hg : ∑ x, margX ν x * g x = 0) (hh : ∑ y, margY ν y * h y = 0) :
    ∑ x, ∑ y, ν x y * g x * h y ≤
      hgr ν / 2 * (∑ x, margX ν x * g x ^ 2 + ∑ y, margY ν y * h y ^ 2) := by
  have hA : 0 ≤ ∑ x, margX ν x * g x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hgrb_margX_nonneg hν0 x) (sq_nonneg _)
  have hB : 0 ≤ ∑ y, margY ν y * h y ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hgrb_margY_nonneg hν0 y) (sq_nonneg _)
  have hσ := hgr_nonneg hν0
  generalize hAdef : ∑ x, margX ν x * g x ^ 2 = A at hA ⊢
  generalize hBdef : ∑ y, margY ν y * h y ^ 2 = B at hB ⊢
  rcases hA.eq_or_lt with hA0 | hApos
  · have hz : ∑ x, ∑ y, ν x y * g x * h y = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        rw [hgrb_degenerate_X hν0 g (hAdef.trans hA0.symm) x y, zero_mul]
    rw [hz]
    exact mul_nonneg (by linarith) (by linarith)
  rcases hB.eq_or_lt with hB0 | hBpos
  · have hz : ∑ x, ∑ y, ν x y * g x * h y = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        rw [mul_right_comm, hgrb_degenerate_Y hν0 h (hBdef.trans hB0.symm) x y, zero_mul]
    rw [hz]
    exact mul_nonneg (by linarith) (by linarith)
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hApos
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hBpos
  have hsA2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  have hsB2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
  have hmem : (∑ x, ∑ y, ν x y * g x * h y) / (Real.sqrt A * Real.sqrt B) ∈ hgrSet ν := by
    refine ⟨fun x => g x / Real.sqrt A, fun y => h y / Real.sqrt B, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      have : ∀ x, margX ν x * (g x / Real.sqrt A) = margX ν x * g x / Real.sqrt A :=
        fun x => by ring
      simp only [this]
      rw [← Finset.sum_div, hg, zero_div]
    · dsimp only
      have : ∀ y, margY ν y * (h y / Real.sqrt B) = margY ν y * h y / Real.sqrt B :=
        fun y => by ring
      simp only [this]
      rw [← Finset.sum_div, hh, zero_div]
    · dsimp only
      have : ∀ x, margX ν x * (g x / Real.sqrt A) ^ 2 = margX ν x * g x ^ 2 / Real.sqrt A ^ 2 :=
        fun x => by ring
      simp only [this]
      rw [← Finset.sum_div, hAdef, hsA2, div_self hApos.ne']
    · dsimp only
      have : ∀ y, margY ν y * (h y / Real.sqrt B) ^ 2 = margY ν y * h y ^ 2 / Real.sqrt B ^ 2 :=
        fun y => by ring
      simp only [this]
      rw [← Finset.sum_div, hBdef, hsB2, div_self hBpos.ne']
    · dsimp only
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
  have hle := mem_hgrSet_le_hgr hν0 hmem
  rw [div_le_iff₀ (mul_pos hsA hsB)] at hle
  have hamgm : Real.sqrt A * Real.sqrt B ≤ (A + B) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B)]
  calc ∑ x, ∑ y, ν x y * g x * h y ≤ hgr ν * (Real.sqrt A * Real.sqrt B) := hle
    _ ≤ hgr ν * ((A + B) / 2) := mul_le_mul_of_nonneg_left hamgm hσ
    _ = hgr ν / 2 * (A + B) := by ring

end ParRep
