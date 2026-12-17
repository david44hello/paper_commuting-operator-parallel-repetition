-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Hoeffding
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Conditioning a bounded score of independent question pairs

A chord bounds the one-coordinate exponential by the Bernoulli moment
generating function. The product law then bounds the centered exponential
of the sum. The elementary tangent inequality for exp handles conditioning
directly, including the case in which the tested event is certain.
-/

@[expose] public section

open Finset

noncomputable section

namespace ParRep


namespace Drift

open Real

variable {X Y A B : Type*} [Fintype X] [Fintype Y] {G : Game X Y A B}

theorem chord {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (x : ℝ) :
    exp (x * z) ≤ exp x * (z + (1-z) * exp (-x)) := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ 0) hz (sub_nonneg.mpr hz')
    (show z + (1-z) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  rw [mul_add, ← mul_assoc, mul_right_comm _ _ (exp _), ← exp_add, add_neg_cancel, exp_zero]
  rwa [mul_comm x z, mul_comm (exp x) z, one_mul]

theorem centered {Z : X → Y → ℝ} (hG : G.IsProb) (hZ : ∀ x y, 0 ≤ Z x y ∧ Z x y ≤ 1)
    {v t : ℝ} (hv : (∑ x, ∑ y, G.μ x y * Z x y) ≤ v) (ht : 0 ≤ t) :
    (∑ x, ∑ y, G.μ x y * exp (t * (Z x y - v))) ≤ exp (t^2/8) := by
  let u := ∑ x, ∑ y, G.μ x y * Z x y
  have hu : 0 ≤ u := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (hG.1 x y) (hZ x y).1
  have hu' : u ≤ 1 := by
    refine le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) hG.2.le
    exact mul_le_of_le_one_right (hG.1 x y) (hZ x y).2
  have hmgf := Bernoulli.mgf_le (sub_nonneg.mpr hu') (sub_le_self _ hu) ht
  calc
    _ ≤ ∑ x, ∑ y, exp (t - t*v) *
        (G.μ x y * Z x y + (G.μ x y - G.μ x y * Z x y) * exp (-t)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rw [mul_sub, exp_sub, exp_sub]
      have h := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (chord (hZ x y).1 (hZ x y).2 t) (exp_pos (t*v)).le) (hG.1 x y)
      exact h.trans_eq (by ring)
    _ = exp (t - t*v) * Bernoulli.mgf (1-u) t := by
      simp only [← mul_sum, sum_add_distrib, ← sum_mul, sum_sub_distrib, hG.2]
      unfold Bernoulli.mgf u
      ring
    _ ≤ exp (t - t*v) * exp (t^2/8 - (1-u)*t) :=
      mul_le_mul_of_nonneg_left hmgf (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      change u ≤ v at hv
      linarith only [mul_le_mul_of_nonneg_left hv ht]

variable {k : ℕ}

theorem factor (f : Fin k → X → Y → ℝ) :
    (∑ x : Fin k → X, ∑ y : Fin k → Y, ∏ i, f i (x i) (y i)) =
      ∏ i, ∑ x, ∑ y, f i x y := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum]

theorem product_mgf (hG : G.IsProb) {Z : X → Y → ℝ} (hZ : ∀ x y, 0 ≤ Z x y ∧ Z x y ≤ 1)
    {v t : ℝ} (hv : (∑ x, ∑ y, G.μ x y * Z x y) ≤ v) (ht : 0 ≤ t)
    (D : Finset (Fin k)) :
    (∑ x, ∑ y, G.μRep k x y *
      exp (t * ((∑ i ∈ D, Z (x i) (y i)) - D.card * v))) ≤ exp (D.card * (t^2/8)) := by
  let f := fun (i : Fin k) x y =>
    G.μ x y * (if i ∈ D then exp (t * (Z x y - v)) else 1)
  have he (x : Fin k → X) (y : Fin k → Y) :
      G.μRep k x y * exp (t * ((∑ i ∈ D, Z (x i) (y i)) - D.card * v)) =
        ∏ i, f i (x i) (y i) := by
    unfold f Game.μRep
    rw [prod_mul_distrib, ← prod_filter]
    simp only [filter_mem_eq_inter, univ_inter]
    rw [← exp_sum, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  simp_rw [he]
  rw [factor f]
  calc
    _ ≤ ∏ i : Fin k, if i ∈ D then exp (t^2/8) else 1 := by
      apply prod_le_prod₀
      · intro i _
        exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
          mul_nonneg (hG.1 x y) (by split <;> positivity)
      intro i _
      by_cases hi : i ∈ D
      · simpa only [f, hi, ↓reduceIte] using centered hG hZ hv ht
      · simp [f, hi, hG.2]
    _ = _ := by
      rw [← prod_filter]
      simp [exp_nat_mul]

theorem tangent_sum {U V : Type*} [Fintype U] [Fintype V] (Q W : U → V → ℝ)
    (hQ : ∀ x y, 0 ≤ Q x y) {p z : ℝ} (hp : ∑ x, ∑ y, Q x y = p)
    (hz : ∑ x, ∑ y, Q x y * W x y = p * z) :
    p * exp z ≤ ∑ x, ∑ y, Q x y * exp (W x y) := by
  calc
    _ = ∑ x, ∑ y, ((Q x y * W x y - Q x y * z + Q x y) * exp z) := by
      simp only [← sum_mul, sum_add_distrib, sum_sub_distrib, hz, hp, sub_self, zero_add]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (add_one_le_exp (W x y - z)) (exp_pos z).le) (hQ x y)
      rw [← exp_add, sub_add_cancel] at h
      linarith

theorem estimate (hG : G.IsProb) (D : Finset (Fin k)) (hm : 0 < (D.card : ℝ))
    {v p u τ : ℝ} (hp : 0 < p) (ht : 0 ≤ τ) (hlog : -log p ≤ D.card * τ)
    (Z : X → Y → ℝ) (hZ : ∀ x y, 0 ≤ Z x y ∧ Z x y ≤ 1)
    (hv : (∑ x, ∑ y, G.μ x y * Z x y) ≤ v)
    (Q : (Fin k → X) → (Fin k → Y) → ℝ)
    (hQ : ∀ x y, 0 ≤ Q x y ∧ Q x y ≤ G.μRep k x y)
    (hq : ∑ x, ∑ y, Q x y = p)
    (hu : D.card * u = ∑ x, ∑ y, Q x y * ∑ i ∈ D, Z (x i) (y i)) :
    u ≤ p * (v + sqrt (τ/2)) := by
  let z := u / p - v
  suffices z ≤ sqrt (τ/2) by
    rw [mul_comm, ← div_le_iff₀ hp]
    unfold z at this
    linarith
  rcases le_or_gt z 0 with hz | hz
  · exact hz.trans (sqrt_nonneg _)
  let t := 4 * z
  let W := fun (x : Fin k → X) (y : Fin k → Y) => t * ((∑ i ∈ D, Z (x i) (y i)) - D.card * v)
  have hW : (∑ x, ∑ y, Q x y * W x y) = p * (t * (D.card * z)) := by
    have he (x : Fin k → X) (y : Fin k → Y) :
        Q x y * W x y = t * (Q x y * (∑ i ∈ D, Z (x i) (y i)) - Q x y * (D.card * v)) := by
      unfold W; ring
    simp only [he, ← mul_sum, sum_sub_distrib, ← sum_mul, ← hu, hq]
    unfold z
    field_simp
  have hmg : p * exp (t * (D.card * z)) ≤ exp (D.card * (t^2/8)) := by
    refine (tangent_sum Q W (fun x y => (hQ x y).1) hq hW).trans ?_
    refine le_trans ?_ (product_mgf hG hZ hv (show 0 ≤ t by unfold t; positivity) D)
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (hQ x y).2 (exp_pos _).le
  have h := log_le_log (mul_pos hp (exp_pos _)) hmg
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp, log_exp] at h
  have hs : z ^ 2 ≤ τ / 2 := by
    apply le_of_mul_le_mul_left _ hm
    unfold t at h
    linarith only [h, hlog]
  nlinarith only [hs, sq_sqrt (by positivity : 0 ≤ τ / 2), sqrt_nonneg (τ/2), hz]

end Drift

end ParRep
