-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Anchor
public import ParRep.Proofs.Consequences

/-! # Threshold and soundness bounds for anchored games -/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem thm_1_2_anchored_proof (G₀ : Game X Y A B) [Nonempty A] [Nonempty B] (hG₀ : G₀.IsProb)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hv₀ : ωqc.{u} G₀ < 1)
    (h53 : ConditioningBound.{u} (G₀.anchor α) (ωqc.{u} (G₀.anchor α)) (κspec (G₀.anchor α)))
     :
    ωqc.{u} (G₀.anchor α) = 1 - (1 - α) ^ 2 * (1 - ωqc.{u} G₀) ∧ ωqc.{u} (G₀.anchor α) < 1 ∧
      (G₀.anchor α).supportGraph.Connected ∧
      (∀ c : (G₀.anchor α).Comp, hgr ((G₀.anchor α).compLaw c) = (1 - α) * hgr G₀.μ) ∧
      (1 - α) * hgr G₀.μ ≤ 1 - α ∧ κspec (G₀.anchor α) ≤ 2 / α ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 - ωqc.{u} (G₀.anchor α) → ∀ k : ℕ, 1 ≤ k →
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (S : RepStrategy (Option X) (Option Y) A B k H),
          probAtLeast (winLaw (G₀.anchor α) S) ⌈(ωqc.{u} (G₀.anchor α) + δ) * k⌉₊ ≤
            Real.exp (-(α * δ ^ 3 * k / (2176 * (1 + Real.log (answerCount A B))))) := by
  have he := lem_6_4_value_proof.{u} G₀ hG₀ α hα0 hα1
  have hv : ωqc.{u} (G₀.anchor α) < 1 := by
    rw [he]
    exact sub_lt_self _ (mul_pos (pow_pos (sub_pos.mpr hα1) _) (sub_pos.mpr hv₀))
  have hc := lem_6_4_connected_proof G₀ hG₀ α hα0 hα1
  have hh := lem_6_4_hgr_proof G₀ hG₀ α hα0 hα1
  have hk := (lem_6_4_kappa_proof G₀ hG₀ α hα0 hα1).2.1
  let p : (G₀.anchor α).Supp := ⟨(none, none), show 0 < α ^ 2 by positivity⟩
  exact ⟨he, hv, hc, fun c => (hh c).1, (hh ((G₀.anchor α).supportGraph.connectedComponentMk p)).2,
    hk, gap_threshold _ (Game.anchor_isProb hG₀ hα0 hα1) hv h53 α hα0 hα1.le hk⟩

theorem thm_1_3_anchored_soundness_proof (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (hG : G.IsProb)
    (h53 : ConditioningBound.{u} (G.anchor (1 / 2)) (ωqc.{u} (G.anchor (1 / 2)))
      (κspec (G.anchor (1 / 2)))) (s c : ℝ) (hs : 0 ≤ s) (hsc : s < c)
    (hc : c ≤ 1) (hvs : ωqc.{u} G ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    ωqcAtLeast.{u} (G.anchor (1 / 2)) k ⌈(1 - (2 - c - s) / 8) * k⌉₊ ≤
      Real.exp (-((c - s) ^ 3 * k / (2162688 * (1 + Real.log (answerCount A B))))) := by
  have ha : (0 : ℝ) < 1/2 := by norm_num
  have hb : (1/2 : ℝ) < 1 := by norm_num
  have hv := lem_6_4_value_proof.{u} G hG _ ha hb
  have hκ := (lem_6_4_kappa_proof G hG _ ha hb).2.1
  have ht := thm_1_3_fixed_soundness_proof (G.anchor (1/2)) (Game.anchor_isProb hG ha hb)
    h53 (1 - (1 - s) / 4) (1 - (1 - c) / 4)
    (by linarith) (by linarith) (by linarith) (by linarith) hk
  rw [show (1 - (1 - c) / 4 + (1 - (1 - s) / 4)) / 2 = 1 - (2 - c - s) / 8 by ring] at ht
  refine ht.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hL := Real.log_nonneg (answerCount_pos (A := A) (B := B))
  have hκ₀ := κspec_nonneg (Game.anchor_isProb hG ha hb)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hd := sub_pos.mpr hsc
  linarith only [mul_le_mul_of_nonneg_right hκ
    (show 0 ≤ (c - s) ^ 3 * k * (1 + Real.log (answerCount A B)) by positivity)]

end ParRep
