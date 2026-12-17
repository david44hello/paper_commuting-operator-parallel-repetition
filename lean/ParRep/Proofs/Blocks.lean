-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Moments

/-! # Independent blocks and threshold boosting -/

@[expose] public section

open Finset

noncomputable section

namespace ParRep


namespace Blocks

variable {k N : ℕ}

def split (N k : ℕ) (D : Type*) : (Fin (N*k) → D) ≃ (Fin N → Fin k → D) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl D)).trans (Equiv.curry _ _ _)

theorem split_apply {D : Type*} (ω : Fin (N*k) → D) (t : Fin N) (i : Fin k) :
    split N k D ω t i = ω (finProdFinEquiv (t,i)) := rfl

theorem wins_eq (ω : Fin (N*k) → Bool) :
    (wins ω : ℝ) = ∑ t, (wins (split N k Bool ω t) : ℝ) := by
  simp only [wins, ← sum_boole, split_apply]
  rw [← finProdFinEquiv.sum_comp (fun i => if ω i = true then (1:ℝ) else 0), Fintype.sum_prod_type]
  simp only [sum_boole]
  rfl

theorem all_imply {q : ℝ} {ω : Fin (N*k) → Bool}
    (h : ∀ t, ⌈q * k⌉₊ ≤ wins (split N k Bool ω t)) :
    ⌈q * ↑(N*k)⌉₊ ≤ wins ω := by
  apply Nat.ceil_le.mpr
  rw [wins_eq]
  have ht := sum_le_sum (s := univ) (fun t _ => Nat.ceil_le.mp (h t))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  rw [Nat.cast_mul]
  exact le_trans (by ring_nf; exact le_rfl) ht

theorem block_bound (P : (Fin k → Bool) → ℝ) (Q : (Fin (N*k) → Bool) → ℝ)
    (hQ : ∀ ω, 0 ≤ Q ω)
    (hind : ∀ ω, Q ω = ∏ t : Fin N, P (fun i => ω (finProdFinEquiv (t, i))))
    (q : ℝ) :
    probAtLeast P ⌈q*k⌉₊ ^ N ≤ probAtLeast Q ⌈q*↑(N*k)⌉₊ := by
  let f := fun z : Fin k → Bool => if ⌈q * k⌉₊ ≤ wins z then P z else 0
  have hprod : probAtLeast P ⌈q*k⌉₊ ^ N =
      ∑ ω, ∏ t, f (split N k Bool ω t) := by
    rw [(split N k Bool).sum_comp (fun z => ∏ t, f (z t))]
    rw [← Fintype.prod_sum (κ := fun _ : Fin N => Fin k → Bool) (fun _ z => f z)]
    simp [f, probAtLeast]
  rw [hprod]
  refine sum_le_sum fun ω _ => ?_
  unfold f
  rw [Fintype.prod_ite_zero]
  split
  next h =>
    rw [ite_eq_left (all_imply h), hind]
    exact le_rfl
  next => split <;> simp [hQ ω]

end Blocks

end ParRep
