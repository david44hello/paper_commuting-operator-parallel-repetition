-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Threshold

/-! # Threshold consequences for expanders, free games and soundness -/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem gap_threshold (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (hv : ωqc.{u} G < 1) (h53 : ConditioningBound.{u} G (ωqc.{u} G) (κspec G))
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hg : κspec G ≤ 2 / γ)
    (δ : ℝ) (hδ : 0 < δ) (hδv : δ < 1 - ωqc.{u} G) (k : ℕ) (hk : 1 ≤ k) (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RepStrategy X Y A B k H) :
    probAtLeast (winLaw G S) ⌈(ωqc.{u} G + δ) * k⌉₊ ≤
      Real.exp (-(γ * δ ^ 3 * k / (2176 * (1 + Real.log (answerCount A B))))) := by
  refine (thm_1_1_threshold_proof G hG hv h53 δ hδ hδv hk H S).trans
    (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hL := Real.log_nonneg (answerCount_pos (A := A) (B := B))
  have hκ := κspec_nonneg hG
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : γ * (128 * (1 + 8 * κspec G)) ≤ 2176 := by
    linarith only [hγ1, (le_div_iff₀ hγ0).mp hg]
  linarith only [mul_le_mul_of_nonneg_right h (show
    0 ≤ δ ^ 3 * k * (1 + Real.log (answerCount A B)) by positivity)]

theorem thm_1_2_expander_proof (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (hv : ωqc.{u} G < 1) (h53 : ConditioningBound.{u} G (ωqc.{u} G) (κspec G))
     (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hgap : ∀ c : G.Comp, 1 < G.compSize c → hgr (G.compLaw c) ≤ 1 - γ) :
    κspec G ≤ 2 / γ ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 - ωqc.{u} G → ∀ k : ℕ, 1 ≤ k →
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (S : RepStrategy X Y A B k H),
          probAtLeast (winLaw G S) ⌈(ωqc.{u} G + δ) * k⌉₊ ≤
            Real.exp (-(γ * δ ^ 3 * k / (2176 * (1 + Real.log (answerCount A B))))) := by
  have hκ : κspec G ≤ 2 / γ := by
    refine Real.iSup_le ?_ (by positivity)
    intro c
    exact div_le_div_of_nonneg_left (by norm_num) hγ0 (by linarith [hgap c.val c.property])
  exact ⟨hκ, gap_threshold G hG hv h53 γ hγ0 hγ1 hκ⟩

set_option linter.unusedVariables false in
theorem thm_1_3_fixed_soundness_proof (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (h53 : ConditioningBound.{u} G (ωqc.{u} G) (κspec G)) 
    (s c : ℝ) (hs : 0 ≤ s) (hsc : s < c) (hc : c ≤ 1) (hvs : ωqc.{u} G ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    ωqcAtLeast.{u} G k ⌈(c + s) / 2 * k⌉₊ ≤
      Real.exp (-((c - s) ^ 3 * k /
        (1024 * (1 + 8 * κspec G) * (1 + Real.log (answerCount A B))))) := by
  have hδ : 0 < (c - s) / 2 := by linarith
  have hδv : (c - s) / 2 < 1 - ωqc.{u} G := by linarith
  apply ωqcAtLeast_le G k _ (Real.exp_pos _).le
  intro H _ _ _ S
  have ht : ωqc.{u} G + (c - s) / 2 ≤ (c + s) / 2 := by linarith
  have hm := Nat.ceil_mono (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg k))
  have hu := thm_1_1_threshold_proof G hG (by linarith) h53 _ hδ hδv hk H S
  rw [show (c - s) ^ 3 * k / (1024 * (1 + 8 * κspec G) * (1 + Real.log (answerCount A B))) =
      ((c - s) / 2) ^ 3 * k / (128 * (1 + 8 * κspec G) * (1 + Real.log (answerCount A B))) by
        have hL := Real.log_nonneg (answerCount_pos (A := A) (B := B))
        have hκ := κspec_nonneg hG
        field_simp
        ring]
  refine le_trans ?_ hu
  unfold probAtLeast
  refine sum_le_sum fun ω _ => ?_
  split
  next h => rw [ite_eq_left (hm.trans h)]
  next => split <;> simp [winLaw_nonneg hG S ω]

theorem thm_1_3_rounds_proof (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (L n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdL : d ≤ 2 ^ L) (k : ℕ) (hk : k = ⌈2162688 * (Δ ^ 3)⁻¹ * (1 + L) * n⌉₊) :
    Real.exp (-(Δ ^ 2 * k / 128)) ≤ (2 : ℝ)⁻¹ ^ n ∧
      Real.exp (-(Δ ^ 3 * k / (2162688 * (1 + Real.log d)))) ≤ (2 : ℝ)⁻¹ ^ n := by
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : Real.log d ≤ (L : ℝ) := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < d)
      (show (d : ℝ) ≤ 2 ^ L by exact_mod_cast hdL)
    rw [Real.log_pow] at h
    exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂)
  have hK : 2162688 * (Δ ^ 3)⁻¹ * (1 + L) * n ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have hK' : 2162688 * (1 + (L : ℝ)) * n ≤ Δ ^ 3 * k := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hK (pow_nonneg hΔ0.le 3))
    field_simp
    exact le_rfl
  have hn' : (n : ℝ) * Real.log 2 ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) h₂
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg, ← Real.exp_nat_mul,
    mul_neg, Real.exp_le_exp, Real.exp_le_exp, neg_le_neg_iff, neg_le_neg_iff]
  constructor
  · apply hn'.trans
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
    have hh : Δ ^ 3 ≤ Δ ^ 2 := by nlinarith [mul_nonneg (sq_nonneg Δ) (sub_nonneg.mpr hΔ1)]
    linarith only [hK', mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) n),
      (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  · apply hn'.trans
    have hd₀ := Real.log_nonneg hd'
    rw [le_div_iff₀ (by positivity)]
    linarith only [hK', mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) n)]


namespace Free

omit [Fintype A] [Fintype B] in
theorem zero_hgr (G : Game X Y A B) (hG : G.IsProb) (pX : X → ℝ) (pY : Y → ℝ)
    (hprod : ∀ x y, G.μ x y = pX x * pY y) : hgr G.μ = 0 := by
  have hm (x : X) (y : Y) : G.μ x y = margX G.μ x * margY G.μ y := by
    unfold margX margY
    calc
      _ = ∑ y', ∑ x', G.μ x y * G.μ x' y' := by
        rw [sum_comm]
        simp only [← mul_sum, hG.2, mul_one]
      _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun y' _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun x' _ => by simp only [hprod]; ring
  have hz : ∀ z ∈ hgrSet G.μ, z = 0 := by
    rintro _ ⟨g, h, hg, _, _, _, rfl⟩
    calc
      _ = (∑ x, margX G.μ x * g x) * (∑ y, margY G.μ y * h y) := by
        rw [sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by rw [hm x y]; ring
      _ = 0 := by rw [hg, zero_mul]
  exact le_antisymm (Real.sSup_le (fun z h => (hz z h).le) le_rfl)
    (Real.sSup_nonneg fun z h => (hz z h).ge)

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
theorem same_comp (G : Game X Y A B) (pX : X → ℝ) (pY : Y → ℝ)
    (hprod : ∀ x y, G.μ x y = pX x * pY y) (hG : ∀ x y, 0 ≤ G.μ x y)
    (p : G.Supp) (c : G.Comp) : G.supportGraph.connectedComponentMk p = c := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h q =>
    have hmul : G.μ p.val.1 q.val.2 * G.μ q.val.1 p.val.2 =
        G.μ p.val.1 p.val.2 * G.μ q.val.1 q.val.2 := by simp only [hprod]; ring
    have hr : 0 < G.μ p.val.1 q.val.2 :=
      pos_of_mul_pos_left (hmul.symm ▸ mul_pos p.property q.property) (hG _ _)
    let r : G.Supp := ⟨(p.val.1, q.val.2), hr⟩
    have ha : ∀ u v : G.Supp, (u.val.1 = v.val.1 ∨ u.val.2 = v.val.2) →
        G.supportGraph.connectedComponentMk u = G.supportGraph.connectedComponentMk v := by
      intro u v h
      by_cases e : u = v
      · rw [e]
      · exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (show G.supportGraph.Adj u v from ⟨e,h⟩))
    exact (ha p r (.inl rfl)).trans (ha r q (.inr rfl))

open Classical in
omit [Fintype A] [Fintype B] in
theorem full_comp (G : Game X Y A B) (hG : G.IsProb) (pX : X → ℝ) (pY : Y → ℝ)
    (hprod : ∀ x y, G.μ x y = pX x * pY y) (c : G.Comp) :
    G.compSize c = Nat.card G.Supp ∧ G.compLaw c = G.μ := by
  have he := fun p => same_comp G pX pY hprod hG.1 p c
  have hc (x : X) (y : Y) : (if G.InComp c x y then G.μ x y else 0) = G.μ x y := by
    rcases (hG.1 x y).eq_or_lt with h | h
    · simp [← h]
    exact ite_eq_left (show G.InComp c x y from ⟨h, he _⟩)
  constructor
  · unfold Game.compSize
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv he)
  · have hm : G.compMass c = 1 := by simp only [Game.compMass, hc, hG.2]
    funext x y
    simpa only [Game.compLaw, hm, div_one] using hc x y

end Free

theorem thm_1_2_free_proof (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (pX : X → ℝ) (pY : Y → ℝ) (hprod : ∀ x y, G.μ x y = pX x * pY y) (hv : ωqc.{u} G < 1)
    (h53 : ConditioningBound.{u} G (ωqc.{u} G) (κspec G))  :
    hgr G.μ = 0 ∧ κspec G ≤ 2 ∧ (1 < Nat.card G.Supp → κspec G = 2) ∧
      (Nat.card G.Supp = 1 → κspec G = 0) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 - ωqc.{u} G → ∀ k : ℕ, 1 ≤ k →
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (S : RepStrategy X Y A B k H),
          probAtLeast (winLaw G S) ⌈(ωqc.{u} G + δ) * k⌉₊ ≤
            Real.exp (-(δ ^ 3 * k / (2176 * (1 + Real.log (answerCount A B))))) := by
  classical
  have hz := Free.zero_hgr G hG pX pY hprod
  have he := Free.full_comp G hG pX pY hprod
  have hg (c : G.Comp) (_ : 1 < G.compSize c) : hgr (G.compLaw c) ≤ 1 - 1 := by
    rw [(he c).2, hz, sub_self]
  obtain ⟨hκ, ht⟩ := thm_1_2_expander_proof G hG hv h53 1 zero_lt_one le_rfl hg
  refine ⟨hz, by simpa using hκ, ?_, ?_, ?_⟩
  · intro h
    have : Nonempty G.Supp := (Nat.card_pos_iff.mp (show 0 < Nat.card G.Supp by omega)).1
    obtain ⟨p⟩ := this
    let c := G.supportGraph.connectedComponentMk p
    have : Nonempty {b : G.Comp // 1 < G.compSize b} := ⟨⟨c, (he c).1.symm ▸ h⟩⟩
    unfold κspec
    simp only [fun i => (he i).2, hz, sub_zero, div_one, ciSup_const]
  · intro h
    have : IsEmpty {b : G.Comp // 1 < G.compSize b} := by
      refine ⟨fun b => ?_⟩
      have hh := b.property
      rw [(he b.val).1, h] at hh
      exact lt_irrefl _ hh
    unfold κspec
    simp
  · intro δ hδ hδv k hk H _ _ _ S
    simpa only [one_mul] using ht δ hδ hδv k hk H S

end ParRep
