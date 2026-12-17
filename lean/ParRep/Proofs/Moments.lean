-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Basic

/-! # Sampling by repeated averaging

For a signed weight, testing all wins at one uniformly chosen index multiplies the
weight by the fraction of wins. Iteration and the existence of an index at least as
good as the average realize the moment inequality by a single deterministic set.
-/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

namespace Tested

variable {k : ℕ}

def restricted (f : (Fin k → Bool) → ℝ) (C : Finset (Fin k)) : ℝ :=
  ∑ ω, if ∀ j ∈ C, ω j = true then f ω else 0

def moment (f : (Fin k → Bool) → ℝ) (t : ℕ) : ℝ :=
  ∑ ω, ((wins ω : ℝ) / k) ^ t * f ω

theorem wins_mul (ω : Fin k → Bool) (r : ℝ) :
    (wins ω : ℝ) * r = ∑ i, if ω i = true then r else 0 := by
  rw [wins, ← sum_boole, sum_mul]
  simp [ite_mul]

theorem wins_sum (P : (Fin k → Bool) → ℝ) (C : Finset (Fin k)) :
    restricted (fun ω => wins ω * P ω) C = ∑ i, probAllAnd P C i := by
  unfold restricted probAllAnd
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hw : ∀ j ∈ C, ω j = true 
  · simp only [iff_true_intro hw, and_true, ↓reduceIte, wins_mul]
  · simp [hw]

theorem wins_split (P : (Fin k → Bool) → ℝ) (C : Finset (Fin k)) :
    restricted (fun ω => wins ω * P ω) C =
      C.card * probAll P C + ∑ i ∈ Cᶜ, probAllAnd P C i := by
  rw [wins_sum, ← sum_add_sum_compl C]
  congr 1
  have hi (i : Fin k) (h : i ∈ C) : probAllAnd P C i = probAll P C := by
    unfold probAllAnd probAll
    refine sum_congr rfl fun ω _ => ?_
    by_cases hw : ∀ j ∈ C, ω j = true
    · simp [hw i h]
    · simp [hw]
  rw [sum_congr rfl hi]
  simp

theorem choose_test (hk : 0 < k) (t : ℕ) (f : (Fin k → Bool) → ℝ) :
    ∃ C : Finset (Fin k), C.card ≤ t ∧ moment f t ≤ restricted f C := by
  induction t generalizing f with
  | zero => exact ⟨∅, le_rfl, by simp [moment, restricted]⟩
  | succ t ih =>
    let g := fun ω : Fin k → Bool => ((wins ω : ℝ) / k) * f ω
    obtain ⟨C, hC, h⟩ := ih g
    have hsum : ∑ _ : Fin k, restricted g C = ∑ i, restricted f (insert i C) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold restricted
      rw [mul_sum, sum_comm (s := univ) (t := univ)]
      refine sum_congr rfl fun ω _ => ?_
      by_cases hw : ∀ j ∈ C, ω j = true
      · simp only [forall_mem_insert, iff_true_intro hw, and_true, ↓reduceIte, g]
        rw [← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hk.ne'), wins_mul]
      · simp [hw]
    have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty hsum.le
    refine ⟨insert i C, (card_insert_le i C).trans (Nat.succ_le_succ hC), ?_⟩
    simpa only [moment, g, pow_succ, mul_assoc] using h.trans hi

theorem moment_lower {P : (Fin k → Bool) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (hk : 0 < k)
    {q : ℝ} (hq : 0 ≤ q) (t : ℕ) :
    probAtLeast P ⌈q * k⌉₊ * q ^ t ≤ moment P t := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold probAtLeast moment
  rw [sum_mul]
  refine sum_le_sum fun ω _ => ?_
  split
  next h =>
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hq ((le_div_iff₀ hk').mpr (Nat.ceil_le.mp h)) t) (hP ω)
  next =>
    rw [zero_mul]
    exact mul_nonneg (by positivity) (hP ω)

theorem moment_upper {P : (Fin k → Bool) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (t : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (h₁ : ∑ ω, P ω = 1) :
    moment (fun ω => if (wins ω : ℝ) < q * k then P ω else 0) t ≤ q ^ t := by
  calc
    _ ≤ ∑ ω, q ^ t * P ω := by
      refine sum_le_sum fun ω _ => ?_
      dsimp only
      split
      next h =>
        have hk : (0 : ℝ) < k := by
          by_contra! ha
          exact (not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos hq ha).trans (Nat.cast_nonneg _))) h
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hk).mpr h.le) t) (hP ω)
      next => rw [mul_zero]; exact mul_nonneg (by positivity) (hP ω)
    _ = _ := by rw [← mul_sum, h₁, mul_one]

theorem restricted_sub_mul (P Q : (Fin k → Bool) → ℝ) (C : Finset (Fin k)) (b : ℝ) :
    restricted (fun ω => P ω - b * Q ω) C = restricted P C - b * restricted Q C := by
  unfold restricted
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  split <;> simp

theorem moment_sub_mul (P Q : (Fin k → Bool) → ℝ) (t : ℕ) (b : ℝ) :
    moment (fun ω => P ω - b * Q ω) t = moment P t - b * moment Q t := by
  unfold moment
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => by ring

theorem moment_wins (hk : 0 < k) (P : (Fin k → Bool) → ℝ) (t : ℕ) :
    moment (fun ω => wins ω * P ω) t = k * moment P (t + 1) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold moment
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [pow_succ]
  field_simp

end Tested

end ParRep
