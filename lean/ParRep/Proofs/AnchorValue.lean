-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Basic

/-! # The exact effect of anchoring on the commuting-operator value -/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


variable {G : Game X Y A B}

omit [Fintype A] [Fintype B] in
theorem Game.anchor_isProb (hG : G.IsProb) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (G.anchor α).IsProb := by
  have hx : ∀ x, 0 ≤ margX G.μ x := fun x => sum_nonneg fun y _ => hG.1 x y
  have hy : ∀ y, 0 ≤ margY G.μ y := fun y => sum_nonneg fun x _ => hG.1 x y
  have h : 0 < 1 - α := by linarith
  constructor
  · intro x y
    cases x <;> cases y <;> simp only [Game.anchor] <;>
      first | exact mul_nonneg (by positivity) (hx _) | exact mul_nonneg (by positivity) (hy _) |
        exact mul_nonneg (by positivity) (hG.1 _ _) | positivity
  · have hmx : ∑ x, margX G.μ x = 1 := hG.2
    have hmy : ∑ y, margY G.μ y = 1 := by unfold margY; rw [sum_comm, hG.2]
    simp only [Fintype.sum_option, Game.anchor, sum_add_distrib, ← mul_sum, hmx, hmy, hG.2]
    ring

namespace Anchor

def restrict (S : COStrategy (Option X) (Option Y) A B H) : COStrategy X Y A B H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  M x := S.M (some x)
  N y := S.N (some y)
  M_pos x := S.M_pos (some x)
  N_pos y := S.N_pos (some y)
  M_sum x := S.M_sum (some x)
  N_sum y := S.N_sum (some y)
  comm x a y := S.comm (some x) a (some y)

def extend (S : COStrategy X Y A B H) (x₀ : X) (y₀ : Y) :
    COStrategy (Option X) (Option Y) A B H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  M x := S.M (x.getD x₀)
  N y := S.N (y.getD y₀)
  M_pos x := S.M_pos (x.getD x₀)
  N_pos y := S.N_pos (y.getD y₀)
  M_sum x := S.M_sum (x.getD x₀)
  N_sum y := S.N_sum (y.getD y₀)
  comm x a y := S.comm (x.getD x₀) a (y.getD y₀)

theorem value_eq (hG : G.IsProb) (α : ℝ) (S : COStrategy (Option X) (Option Y) A B H) :
    value (G.anchor α) S = 1 - (1 - α)^2 * (1 - value G (restrict S)) := by
  have hmx : ∑ x, margX G.μ x = 1 := hG.2
  have hmy : ∑ y, margY G.μ y = 1 := by unfold margY; rw [sum_comm, hG.2]
  have h (x : Option X) (y : Option Y) (b : ℝ) :
      (∑ a, ∑ w, b * S.prob x y a w) = b := by simp only [← mul_sum, S.prob_sum, mul_one]
  have hp (x : X) (y : Y) (a : A) (b : B) :
      S.prob (some x) (some y) a b = (restrict S).prob x y a b := rfl
  unfold value
  simp only [Fintype.sum_option, Game.anchor, ↓reduceIte, mul_one, h, hp, sum_add_distrib]
  simp only [← mul_sum, hmx, hmy, mul_one]
  rw [mul_sub ((1 - α)^2) 1 _, mul_one]
  simp only [mul_sum, mul_assoc]
  ring_nf
  rfl

end Anchor

theorem lem_6_4_value_proof (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ωqc.{u} (G.anchor α) = 1 - (1 - α) ^ 2 * (1 - ωqc.{u} G) := by
  have hGa := Game.anchor_isProb hG hα0 hα1
  have hp : 0 < (1 - α)^2 := pow_pos (sub_pos.mpr hα1) _
  have hle : (1 - α)^2 ≤ 1 := by nlinarith
  apply le_antisymm
  · refine Real.sSup_le ?_ ?_
    · rintro _ ⟨H, _, _, _, S, rfl⟩
      rw [Anchor.value_eq hG]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (value_le_ωqc hG (Anchor.restrict S)) _) hp.le) _
    · nlinarith only [hle, mul_nonneg hp.le (ωqc_nonneg.{u} hG)]
  · have hx : Nonempty X := by
      by_contra! he
      simpa using hG.2
    have hy : Nonempty Y := by
      by_contra! he
      simpa using hG.2
    obtain ⟨x⟩ := hx
    obtain ⟨y⟩ := hy
    suffices ωqc.{u} G ≤ 1 - (1 - ωqc.{u} (G.anchor α)) / (1 - α)^2 by
      have hh := (div_le_iff₀ hp).mp (le_sub_comm.mp this)
      linarith
    have hne : (qcValues.{u} G).Nonempty := by
      obtain ⟨H, _, _, _, ⟨S⟩⟩ := strategy_exists.{u} X Y A B
      exact ⟨_, H, inferInstance, inferInstance, inferInstance, S, rfl⟩
    apply csSup_le hne
    rintro _ ⟨H, _, _, _, S, rfl⟩
    rw [le_sub_comm, div_le_iff₀ hp]
    have h := value_le_ωqc hGa (Anchor.extend S x y)
    rw [Anchor.value_eq hG] at h
    change 1 - (1 - α)^2 * (1 - value G S) ≤ _ at h
    linarith

end ParRep
