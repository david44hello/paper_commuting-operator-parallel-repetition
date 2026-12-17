-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.TensorPower

/-! # Passing from large repetition lengths to every positive length -/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

set_option linter.unusedVariables false in
theorem lem_2_3_boosting_proof (G : Game X Y A B) (hG : G.IsProb) (q c : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hc : 0 < c) (k₀ : ℕ) (hk₀ : 1 ≤ k₀)
    (hbound : ∀ K : ℕ, k₀ ≤ K → ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (S : RepStrategy X Y A B K H),
      probAtLeast (winLaw G S) ⌈q * K⌉₊ ≤ Real.exp (-(c * K)))
    {k : ℕ} (hk : 1 ≤ k) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : RepStrategy X Y A B k H) :
    probAtLeast (winLaw G S) ⌈q * k⌉₊ ≤ Real.exp (-(c * k)) := by
  obtain ⟨H', _, _, _, T, hind⟩ := tensor_power_law_proof G k k₀ H S hk₀
  have ht := hbound (k₀ * k) (Nat.le_mul_of_pos_right _ hk) H' T
  apply le_of_pow_le_pow_left₀ (show k₀ ≠ 0 from Nat.ne_of_gt hk₀) (Real.exp_pos _).le
  rw [← Real.exp_nat_mul, show (k₀ : ℝ) * -(c * k) = -(c * ↑(k₀ * k)) by rw [Nat.cast_mul]; ring]
  exact (Blocks.block_bound _ _ (winLaw_nonneg hG T) hind q).trans ht

end ParRep
