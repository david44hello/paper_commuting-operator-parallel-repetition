-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Hoeffding's bound for a finite product of Bernoulli laws

The derivative of the centered log moment generating function has slope
at most one quarter. Integrating the resulting inequalities twice gives
the one-variable bound. The remaining argument uses only finite sums.
-/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

open Real

namespace Bernoulli

def mgf (p x : ℝ) : ℝ := 1 - p + p * exp (-x)

def slope (p x : ℝ) : ℝ := p - p * exp (-x) / mgf p x - x / 4

def gap (p x : ℝ) : ℝ := log (mgf p x) + p * x - x^2 / 8

variable {p : ℝ}

theorem mgf_pos (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (x : ℝ) : 0 < mgf p x := by
  rcases h₀.eq_or_lt with h | h
  · simp [← h, mgf]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h₁) (mul_pos h (exp_pos _))

theorem mgf_deriv (p x : ℝ) : HasDerivAt (mgf p) (-(p * exp (-x))) x := by
  simpa only [mul_neg, mul_one] using!
    (((hasDerivAt_id' x).neg.exp.const_mul p).const_add (1 - p))

theorem slope_antitone (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : Antitone (slope p) := by
  let f' := fun x => -((mgf p x - 2 * p * exp (-x))^2 / (4 * mgf p x ^ 2))
  refine antitone_of_hasDerivAt_nonpos (f' := f') ?_ ?_
  · intro x
    have hm := (mgf_pos h₀ h₁ x).ne'
    have he := (hasDerivAt_id' x).neg.exp.const_mul p
    have h := (((he.div (mgf_deriv p x) hm).const_sub p).sub ((hasDerivAt_id' x).div_const 4))
    convert h using 1
    · rfl
    unfold f'
    simp only [Pi.neg_apply]
    field_simp
    ring
  · intro x
    exact neg_nonpos.mpr (by positivity)

theorem gap_deriv (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (x : ℝ) :
    HasDerivAt (gap p) (slope p x) x := by
  have h := (((mgf_deriv p x).log (mgf_pos h₀ h₁ x).ne').add
    ((hasDerivAt_id' x).const_mul p)).sub (((hasDerivAt_id' x).pow 2).div_const 8)
  convert h using 1
  · rfl
  unfold slope
  ring

theorem mgf_le (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    mgf p x ≤ exp (x ^ 2 / 8 - p * x) := by
  have hd := gap_deriv h₀ h₁
  have ha : AntitoneOn (gap p) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt) ?_
    intro y hy
    have hy' : 0 ≤ y := interior_subset hy
    have he := slope_antitone h₀ h₁ hy'
    have hz : slope p 0 = 0 := by simp [slope, mgf]
    exact he.trans hz.le
  have hz : gap p 0 = 0 := by simp [gap, mgf]
  have hh := (ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx).trans hz.le
  rw [← log_le_iff_le_exp (mgf_pos h₀ h₁ x)]
  unfold gap at hh
  linarith

theorem product_mgf (p x : ℝ) (k : ℕ) :
    ∑ ω : Fin k → Bool,
      (∏ i, if ω i then p else 1 - p) * exp (-x * wins ω) = mgf p x ^ k := by
  let f := fun b : Bool => if b then p * exp (-x) else 1 - p
  have h : (∑ b, f b) = mgf p x := by simp [f, mgf, add_comm]
  calc
    _ = ∑ ω : Fin k → Bool, ∏ i, f (ω i) := by
      refine sum_congr rfl fun ω _ => ?_
      rw [wins, ← sum_boole, mul_sum, exp_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      cases ω i <;> simp [f]
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin k => Bool) (fun _ b => f b)]
      simp only [h, prod_const, card_univ, Fintype.card_fin]

end Bernoulli

open Bernoulli

/-- The lower-tail estimate for independent Bernoulli indicators. -/
theorem hoeffding_bernoulli_proof : HoeffdingBernoulli := by
  intro k p t h₀ h₁ ht
  let x := 4 * (p - t)
  have hx : 0 ≤ x := mul_nonneg (by norm_num) (sub_nonneg.mpr ht)
  apply le_of_mul_le_mul_right _ (exp_pos (-x * (t * k)))
  rw [sum_mul]
  calc
    _ ≤ ∑ ω : Fin k → Bool,
        (∏ i, if ω i then p else 1 - p) * exp (-x * wins ω) := by
      refine sum_le_sum fun ω _ => ?_
      have hw : 0 ≤ ∏ i, if ω i then p else 1 - p :=
        prod_nonneg fun i _ => by split <;> linarith
      split
      next h =>
        exact mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.le (neg_nonpos.mpr hx))) hw
      next =>
        rw [zero_mul]
        exact mul_nonneg hw (exp_pos _).le
    _ = mgf p x ^ k := product_mgf p x k
    _ ≤ exp (x ^ 2 / 8 - p * x) ^ k :=
      pow_le_pow_left₀ (mgf_pos h₀ h₁ x).le (mgf_le h₀ h₁ hx) _
    _ = _ := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      unfold x
      ring

end ParRep
