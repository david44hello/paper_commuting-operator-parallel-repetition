-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Poincare
public import ParRep.Proofs.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # Mean-vector estimates for the accepting quadratic form -/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

namespace Extraction

open scoped InnerProductSpace

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


section Forms

omit [Fintype X] [Fintype Y]

theorem mass_bounds (G : Game X Y A B) (T : COStrategy X Y A B H) (x : X) (y : Y) (u : H) :
    0 ≤ acceptMass G T x y u ∧ acceptMass G T x y u ≤ ‖u‖^2 := by
  have hn (a : A) (b : B) : 0 ≤ (⟪u, T.M x a (T.N y b u)⟫_ℂ).re := by
    have h : (T.M x a * T.N y b).IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp (Commute.mul_nonneg
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr (T.M_pos x a))
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr (T.N_pos y b)) (T.comm x a y b))
    exact h.re_inner_nonneg_right u
  unfold acceptMass
  constructor
  · exact sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (by split <;> simp) (hn a b)
  calc
    _ ≤ ∑ a, ∑ b, (⟪u, T.M x a (T.N y b u)⟫_ℂ).re := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split <;> simp [hn a b]
    _ = _ := by
      simp only [← Complex.re_sum, ← inner_sum, ← map_sum, ← _root_.sum_apply, T.N_sum, T.M_sum,
        one_apply_eq_self, poinc_re_inner_self]

theorem mass_scale (G : Game X Y A B) (T : COStrategy X Y A B H) (x : X) (y : Y) (u : H)
    (r : ℝ) :
    acceptMass G T x y ((r : ℂ) • u) = r^2 * acceptMass G T x y u := by
  simp only [acceptMass, mul_sum, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem square_identity (G : Game X Y A B) (T : COStrategy X Y A B H)
    (x : X) (y : Y) (u w : H) (t : ℝ) :
    acceptMass G T x y ((u - w) - (t : ℂ) • (u + w)) =
      acceptMass G T x y (u - w) + t^2 * acceptMass G T x y (u + w) -
        2*t * (acceptMass G T x y u - acceptMass G T x y w) := by
  simp only [acceptMass, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [map_add, map_sub, map_smul, inner_sub_left, inner_add_left, inner_sub_right,
    inner_add_right, inner_smul_right, inner_smul_left, Complex.conj_ofReal, Complex.add_re,
    Complex.sub_re, Complex.re_ofReal_mul]
  ring

theorem compare_mass (G : Game X Y A B) (T : COStrategy X Y A B H)
    (x : X) (y : Y) (u w : H) (t : ℝ) :
    2*t * (acceptMass G T x y u - acceptMass G T x y w) ≤
      ‖u - w‖^2 + 2*t^2 * (‖u‖^2 + ‖w‖^2) := by
  have h := (mass_bounds G T x y ((u - w) - (t : ℂ) • (u + w))).1
  rw [square_identity] at h
  have hplus : ‖u + w‖^2 ≤ 2 * (‖u‖^2 + ‖w‖^2) := by
    linarith only [poinc_norm_add_sq u w, poinc_norm_sub_sq u w, sq_nonneg ‖u-w‖]
  linarith only [h, (mass_bounds G T x y (u - w)).2,
    mul_le_mul_of_nonneg_left ((mass_bounds G T x y (u+w)).2.trans hplus) (sq_nonneg t)]

end Forms

theorem normalized {G : Game X Y A B} (hG : G.IsProb) (T : COStrategy X Y A B H) (u : H) :
    ∑ x, ∑ y, G.μ x y * acceptMass G T x y u ≤ ωqc.{u} G * ‖u‖^2 := by
  by_cases h : u = 0
  · simp [h, acceptMass]
  have hp := norm_pos_iff.mpr h
  have hs : ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  let S := { T with ψ := ((‖u‖⁻¹ : ℝ) : ℂ) • u, norm_ψ := hs }
  have hv := value_le_ωqc hG S
  have he : (∑ x, ∑ y, G.μ x y * acceptMass G T x y u) = value G S * ‖u‖^2 := by
    have ht : value G S = ∑ x, ∑ y, G.μ x y * acceptMass G T x y S.ψ := by
      simp only [value, S, COStrategy.prob, acceptMass, mul_sum, mul_assoc]
    rw [ht]
    simp only [sum_mul, S, mass_scale]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)

omit [CompleteSpace H] in
theorem variance (ν : X → Y → ℝ) (hν : ∑ x, ∑ y, ν x y = 1) (f : X → Y → H) :
    (∑ x, ∑ y, ν x y * ‖f x y‖^2) = ‖meanVec ν f‖^2 +
      ∑ x, ∑ y, ν x y * ‖f x y - meanVec ν f‖^2 := by
  let z := meanVec ν f
  have hz : (∑ x, ∑ y, ν x y * (⟪f x y, z⟫_ℂ).re) = ‖z‖^2 := by
    rw [← poinc_re_inner_self z]
    change _ = (⟪meanVec ν f, z⟫_ℂ).re
    simp only [meanVec, sum_inner, Complex.re_sum, poinc_re_inner_smul_left]
  have he (x : X) (y : Y) : ν x y * ‖f x y - z‖^2 =
      ν x y * ‖f x y‖^2 - 2 * (ν x y * (⟪f x y, z⟫_ℂ).re) + ν x y * ‖z‖^2 := by
    rw [poinc_norm_sub_sq]; ring
  change _ = ‖z‖^2 + ∑ x, ∑ y, ν x y * ‖f x y - z‖^2
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hz, hν]
  ring

/-- A quadratic version of the error estimate (5.11). The free parameter
is optimized once after averaging over components. -/
theorem extraction_bound {G : Game X Y A B} (hG : G.IsProb) (T : COStrategy X Y A B H)
    (f : X → Y → H) {t : ℝ} (ht : 0 ≤ t) :
    2*t * (∑ x, ∑ y, G.μ x y * acceptMass G T x y (f x y)) ≤
      (2*t * ωqc.{u} G + 4*t^2) * (∑ x, ∑ y, G.μ x y * ‖f x y‖^2) +
      ∑ x, ∑ y, G.μ x y * ‖f x y - meanVec G.μ f‖^2 := by
  let z := meanVec G.μ f
  have he : (∑ x, ∑ y, G.μ x y * ‖z‖^2) = ‖z‖^2 := by
    simp only [← sum_mul, hG.2, one_mul]
  have hvar := variance G.μ hG.2 f
  have hz : ‖z‖^2 ≤ ∑ x, ∑ y, G.μ x y * ‖f x y‖^2 := by
    rw [hvar]
    exact le_add_of_nonneg_right (sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (hG.1 x y) (sq_nonneg _))
  have hcmp : 2*t * (∑ x, ∑ y, G.μ x y * acceptMass G T x y (f x y)) ≤
      2*t * (∑ x, ∑ y, G.μ x y * acceptMass G T x y z) +
      2*t^2 * ((∑ x, ∑ y, G.μ x y * ‖f x y‖^2) + (∑ x, ∑ y, G.μ x y * ‖z‖^2)) +
      ∑ x, ∑ y, G.μ x y * ‖f x y - z‖^2 := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (compare_mass G T x y (f x y) z t) (hG.1 x y)]
  rw [he] at hcmp
  have hm := (normalized hG T z).trans (mul_le_mul_of_nonneg_left hz (ωqc_nonneg hG))
  change _ ≤ _ + ∑ x, ∑ y, G.μ x y * ‖f x y - z‖^2
  linarith only [hcmp, mul_le_mul_of_nonneg_left hm ht, mul_le_mul_of_nonneg_left hz (sq_nonneg t)]

end Extraction

end ParRep
