-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Moments

/-! # Tested-set sampling for an arbitrary joint law of Boolean indicators -/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

open Real Tested

theorem lem_6_2_sampling_proof {k : ℕ} (P : (Fin k → Bool) → ℝ) (hP0 : ∀ ω, 0 ≤ P ω)
    (hP1 : ∑ ω, P ω = 1) (q₀ q ε : ℝ) (hq₀ : 0 < q₀) (hq₀q : q₀ < q) (hq : q < 1) (hε0 : 0 < ε)
    (hε1 : ε < 1) (pH : ℝ) (hpH : pH = probAtLeast P ⌈q * k⌉₊) (hpH0 : 0 < pH) (ℓ : ℕ)
    (hℓ : ℓ = ⌈Real.log (4 / (ε * pH)) / Real.log (q / q₀)⌉₊) :
    1 ≤ ℓ ∧ ∃ C : Finset (Fin k), C.card ≤ ℓ ∧ 1 / 2 * pH * q ^ ℓ ≤ probAll P C ∧
      (∑ ω, if (wins ω : ℝ) < q₀ * k ∧ ∀ j ∈ C, ω j = true then P ω else 0) / probAll P C ≤ ε := by
  have hpH1 : pH ≤ 1 := hpH ▸ probAtLeast_le_one hP0 hP1 _
  have hr := log_pos ((one_lt_div hq₀).mpr hq₀q)
  have hq' := hq₀.trans hq₀q
  have hA : 0 < log (4 / (ε * pH)) := by
    apply log_pos
    rw [one_lt_div (by positivity)]
    nlinarith
  constructor
  · rw [hℓ]
    exact Nat.ceil_pos.mpr (div_pos hA hr)
  rcases k.eq_zero_or_pos with rfl | hk
  · refine ⟨∅, by simp, ?_, ?_⟩
    · have hm := (mul_le_of_le_one_left (pow_nonneg hq'.le ℓ) hpH1).trans (pow_le_one₀ hq'.le hq.le)
      simp only [probAll, notMem_empty, false_implies, implies_true, ↓reduceIte, hP1]
      linarith
    · simp [wins, hε0.le]
  have hpow : q₀ ^ ℓ ≤ ε * (pH * q ^ ℓ) / 4 := by
    have hl := (div_le_iff₀ hr).mp
      (show log (4 / (ε * pH)) / log (q / q₀) ≤ (ℓ : ℝ) by rw [hℓ]; apply Nat.le_ceil)
    rw [← log_pow, log_le_log_iff (by positivity) (by positivity), div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)] at hl
    linarith
  let Q := fun ω : Fin k → Bool => if (wins ω : ℝ) < q₀ * k then P ω else 0
  have hl : pH * q ^ ℓ ≤ moment P ℓ := hpH ▸ moment_lower hP0 hk hq'.le ℓ
  have hu : moment Q ℓ ≤ ε * (pH * q ^ ℓ) / 4 :=
    (moment_upper hP0 ℓ hq₀.le hP1).trans hpow
  obtain ⟨C, hC, ht⟩ := choose_test hk ℓ (fun ω => P ω - ε⁻¹ * Q ω)
  rw [moment_sub_mul, restricted_sub_mul] at ht
  have ht' := mul_le_mul_of_nonneg_left ht hε0.le
  simp only [mul_sub, ← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul] at ht'
  change _ ≤ ε * probAll P C - restricted Q C at ht'
  have hb : 0 ≤ restricted Q C := by
    unfold restricted Q
    refine sum_nonneg fun ω _ => ?_
    split_ifs <;> simp [hP0 ω]
  have ha := mul_pos hpH0 (pow_pos hq' ℓ)
  have hc : 1 / 2 * pH * q ^ ℓ ≤ probAll P C := by
    apply le_of_mul_le_mul_left _ hε0
    linarith only [ht', hb, hu, mul_le_mul_of_nonneg_left hl hε0.le, mul_pos hε0 ha]
  refine ⟨C, hC, hc, (div_le_iff₀ (lt_of_lt_of_le (by positivity) hc)).mpr ?_⟩
  have hQ : (∑ ω, if (wins ω : ℝ) < q₀ * k ∧ ∀ j ∈ C, ω j = true then P ω else 0) =
      restricted Q C := by
    unfold restricted Q
    exact sum_congr rfl fun ω _ => by by_cases hh : (wins ω : ℝ) < q₀ * k <;> simp [hh]
  rw [hQ]
  linarith only [ht', hu, mul_le_mul_of_nonneg_left hl hε0.le, mul_pos hε0 ha]

end ParRep
