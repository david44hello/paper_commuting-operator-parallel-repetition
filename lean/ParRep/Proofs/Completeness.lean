-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.AnchorValue
public import ParRep.Proofs.Blocks

/-! # Completeness by independent repetitions of a nearly optimal strategy -/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Complete

theorem sum_one {D : Type*} [Fintype D] {R : Type*} [AddCommMonoid R]
    (f : (Fin 1 → D) → R) :
    ∑ x, f x = ∑ x, f (fun _ => x) :=
  ((Equiv.funUnique (Fin 1) D).symm.sum_comp f).symm

def single (S : COStrategy X Y A B H) : RepStrategy X Y A B 1 H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  M x a := S.M (x 0) (a 0)
  N y b := S.N (y 0) (b 0)
  M_pos x a := S.M_pos _ _
  N_pos y b := S.N_pos _ _
  M_sum x := by rw [sum_one]; exact S.M_sum _
  N_sum y := by rw [sum_one]; exact S.N_sum _
  comm x a y b := S.comm _ _ _ _

theorem single_law {G : Game X Y A B} (hG : G.IsProb) (S : COStrategy X Y A B H)
    (ω : Fin 1 → Bool) :
    winLaw G (single S) ω = if ω 0 then value G S else 1 - value G S := by
  have h : winLaw G (single S) (fun _ => true) = value G S := by
    have he (x : X) (y : Y) (a : A) (b : B) :
        (G.winVec (k := 1) (fun _ => x) (fun _ => y) (fun _ => a) (fun _ => b) =
          fun _ => true) ↔ G.V x y a b = true := by simp [Game.winVec, funext_iff]
    simp only [winLaw, sum_one, he, Game.μRep, Fintype.prod_unique, value, COStrategy.prob, single]
  have hω : ω = fun _ => ω 0 := by funext i; rw [Subsingleton.elim i 0]
  rw [hω]
  cases ω 0
  · have ht := winLaw_sum hG (single S)
    rw [sum_one, Fintype.sum_bool, h] at ht
    simp
    linarith
  · simpa using h

theorem independent {G : Game X Y A B} (hG : G.IsProb) (h23 : TensorPowerLaw.{u} G)
    (S : COStrategy X Y A B H) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (H' : Type u) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H') (_ : CompleteSpace H')
      (T : RepStrategy X Y A B k H'), ∀ ω, winLaw G T ω =
        ∏ i, (if ω i then value G S else 1 - value G S) := by
  suffices ∀ n : ℕ, n = k * 1 →
    ∃ (H' : Type u) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H') (_ : CompleteSpace H')
      (T : RepStrategy X Y A B n H'), ∀ ω, winLaw G T ω =
        ∏ i, (if ω i then value G S else 1 - value G S) from this k (Nat.mul_one k).symm
  rintro _ rfl
  obtain ⟨H', nH, iH, cH, T, hT⟩ := h23 1 k H (single S) hk
  refine ⟨H', nH, iH, cH, T, fun ω => ?_⟩
  rw [hT, ← finProdFinEquiv.prod_comp (fun i => if ω i then value G S else 1 - value G S),
    Fintype.prod_prod_type]
  refine prod_congr rfl fun t _ => ?_
  rw [Fintype.prod_unique, single_law hG]
  rfl

theorem tail {k : ℕ} {P : (Fin k → Bool) → ℝ} (h₁ : ∑ ω, P ω = 1) (t : ℝ) :
    probAtLeast P ⌈t * k⌉₊ = 1 - ∑ ω, if (wins ω : ℝ) < t * k then P ω else 0 := by
  rw [eq_sub_iff_add_eq, probAtLeast, ← sum_add_distrib, ← h₁]
  refine sum_congr rfl fun ω _ => ?_
  simp only [Nat.ceil_le]
  split
  next h => simp [not_lt.mpr h]
  next h => simp [lt_of_not_ge h]

end Complete

open Complete

set_option linter.unusedVariables false in
theorem thm_1_3_fixed_completeness_proof (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (h23 : TensorPowerLaw.{u} G) (hHoe : HoeffdingBernoulli) (s c : ℝ) (hs : 0 ≤ s) (hsc : s < c)
    (hc : c ≤ 1) (hvc : c ≤ ωqc.{u} G) {k : ℕ} (hk : 1 ≤ k) :
    1 - Real.exp (-((c - s) ^ 2 * k / 8)) ≤ ωqcAtLeast.{u} G k ⌈(c + s) / 2 * k⌉₊ := by
  obtain ⟨p, ⟨H, _, _, _, S, rfl⟩, hp⟩ :
      ∃ p ∈ qcValues.{u} G, c - (c-s)/4 < p := by
    by_contra! h
    have hu : ωqc.{u} G ≤ c - (c-s)/4 := Real.sSup_le h (by linarith)
    linarith
  obtain ⟨H', _, _, _, T, hT⟩ := independent hG h23 S k hk
  refine le_trans ?_ (le_ωqcAtLeast hG T _)
  rw [tail (winLaw_sum hG T)]
  simp_rw [hT]
  have hm := value_mem_Icc hG S
  refine sub_le_sub_left ((hHoe k (value G S) ((c+s)/2) hm.1 hm.2 (by linarith)).trans
    (Real.exp_le_exp.mpr (neg_le_neg ?_))) _
  have hd : (c-s)^2/8 ≤ 2 * (value G S - (c+s)/2)^2 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ value G S - (c+s)/2 - (c-s)/4)
      (by linarith : 0 ≤ value G S - (c+s)/2 + (c-s)/4)]
  linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) k)]

theorem thm_1_3_anchored_completeness_proof (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (hG : G.IsProb) (h23 : TensorPowerLaw.{u} (G.anchor (1 / 2))) (hHoe : HoeffdingBernoulli)
    (s c : ℝ) (hs : 0 ≤ s) (hsc : s < c) (hc : c ≤ 1) (hvc : c ≤ ωqc.{u} G) {k : ℕ}
    (hk : 1 ≤ k) :
    1 - Real.exp (-((c - s) ^ 2 * k / 128)) ≤
      ωqcAtLeast.{u} (G.anchor (1 / 2)) k ⌈(1 - (2 - c - s) / 8) * k⌉₊ := by
  have ha : (0 : ℝ) < 1/2 := by norm_num
  have hb : (1/2 : ℝ) < 1 := by norm_num
  have hv := lem_6_4_value_proof.{u} G hG _ ha hb
  have ht := thm_1_3_fixed_completeness_proof (G.anchor (1/2)) (Game.anchor_isProb hG ha hb)
    h23 hHoe (1 - (1 - s) / 4) (1 - (1 - c) / 4)
    (by linarith) (by linarith) (by linarith) (by linarith) hk
  rw [show (1 - (1 - c) / 4 + (1 - (1 - s) / 4)) / 2 = 1 - (2 - c - s) / 8 by ring,
    show (1 - (1 - c) / 4 - (1 - (1 - s) / 4)) ^ 2 * k / 8 = (c - s)^2 * k / 128 by ring] at ht
  exact ht

end ParRep
