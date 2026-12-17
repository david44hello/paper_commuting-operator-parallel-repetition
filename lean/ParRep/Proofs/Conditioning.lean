-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Combination
public import ParRep.Proofs.Quadratic
public import ParRep.Proofs.Drift

/-! # Conditioning by mean-vector extraction

From the identities and exposure estimate of Section 4 we prove
Proposition 5.3. Apply Poincaré in each support component, then the
accepting-form comparison with a common parameter. Optimize only after
summing over components. A conditional moment inequality controls the
change of component weights.
-/

@[expose] public section

open Finset

noncomputable section

namespace ParRep


open scoped Classical
open Real Combination

namespace Extraction

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {G : Game X Y A B}

omit [Fintype A] [Fintype B] [CompleteSpace H] in
theorem singleton_error (hG : G.IsProb) (c : G.Comp) (hc : G.compSize c ≤ 1) (f : X → Y → H) :
    ∑ x, ∑ y, G.compLaw c x y * ‖f x y - meanVec (G.compLaw c) f‖^2 = 0 := by
  have hu : ∀ a b : {p : G.Supp // G.supportGraph.connectedComponentMk p = c}, a = b :=
    Fintype.card_le_one_iff.mp hc
  have hn := (Game.compLaw_prob hG c).1
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  rcases (hn x y).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
  have ht (x' : X) (y' : Y) :
      ((G.compLaw c x' y' : ℝ) : ℂ) • f x' y' = ((G.compLaw c x' y' : ℝ) : ℂ) • f x y := by
    rcases (hn x' y').eq_or_lt with hz | hp'
    · rw [← hz, Complex.ofReal_zero, zero_smul, zero_smul]
    obtain ⟨p, ep⟩ := comp_inComp_of_pos G hp
    obtain ⟨q, eq⟩ := comp_inComp_of_pos G hp'
    have hxy : (x,y) = (x',y') := congrArg (fun p => p.val.val)
      (hu ⟨⟨(x,y),p⟩,ep⟩ ⟨⟨(x',y'),q⟩,eq⟩)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    rfl
  have hsum : (∑ x', ∑ y', ((G.compLaw c x' y' : ℝ) : ℂ)) = 1 := by
    exact_mod_cast (Game.compLaw_prob hG c).2
  have hm : meanVec (G.compLaw c) f = f x y := by
    unfold meanVec
    simp only [ht, ← sum_smul, hsum, one_smul]
  simp [hm]

omit [CompleteSpace H] in
theorem component_error (hG : G.IsProb) (c : G.Comp) (f : X → Y → H) (g : Y → H) (h : X → H) :
    (∑ x, ∑ y, G.compLaw c x y * ‖f x y - meanVec (G.compLaw c) f‖^2) ≤
      κspec G / 2 * ∑ x, ∑ y, G.compLaw c x y * (‖f x y - g y‖^2 + ‖f x y - h x‖^2) := by
  obtain ⟨hn,h₁⟩ := Game.compLaw_prob hG c
  have hnn : 0 ≤ ∑ x, ∑ y, G.compLaw c x y * (‖f x y - g y‖^2 + ‖f x y - h x‖^2) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hn x y) (by positivity)
  rcases le_or_gt (G.compSize c) 1 with hc | hc
  · rw [singleton_error hG c hc f]
    exact mul_nonneg (div_nonneg (κspec_nonneg hG) (by norm_num)) hnn
  have hσ := prop_5_2_1_strict_proof G hG c hc
  have hκ : 2 / (1 - hgr (G.compLaw c)) ≤ κspec G := by
    unfold κspec
    exact le_ciSup (f := fun b : {b : G.Comp // 1 < G.compSize b} =>
      2 / (1 - hgr (G.compLaw b.val))) (Set.finite_range _).bddAbove ⟨c,hc⟩
  have hu := lem_5_1_poincare_any_proof _ hn h₁ hσ f g h
  simp only [mul_add, sum_add_distrib] at hnn ⊢
  apply hu.trans
  rw [← mul_add]
  rw [div_eq_mul_inv] at hκ
  exact mul_le_mul_of_nonneg_right (by rw [one_div]; linarith only [hκ]) hnn

def componentScore (G : Game X Y A B) (x : X) (y : Y) :=
  if p : 0 < G.μ x y then
    ωqc.{u} (G.compGame (G.supportGraph.connectedComponentMk ⟨(x,y),p⟩)) else 0

theorem score_bounds (hG : G.IsProb) (x : X) (y : Y) :
    0 ≤ componentScore.{u} G x y ∧ componentScore.{u} G x y ≤ 1 := by
  unfold componentScore
  split
  · exact ⟨ωqc_nonneg (comp_prob hG _), ωqc_le_one (comp_prob hG _)⟩
  · norm_num

theorem score_eq (c : G.Comp) (x : X) (y : Y) (hp : 0 < G.compLaw c x y) :
    componentScore.{u} G x y = ωqc.{u} (G.compGame c) := by
  obtain ⟨h, he⟩ := comp_inComp_of_pos G hp
  unfold componentScore
  rw [dite_eq_left h, he]

theorem weighted_score (hG : G.IsProb) (c : G.Comp) (f : X → Y → ℝ) :
    (∑ x, ∑ y, G.compLaw c x y * (f x y * componentScore.{u} G x y)) =
      ωqc.{u} (G.compGame c) * ∑ x, ∑ y, G.compLaw c x y * f x y := by
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rcases ((Game.compLaw_prob hG c).1 x y).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul, mul_zero]
  rw [score_eq c x y hp]
  ring

theorem mean_score [Nonempty A] [Nonempty B] (hG : G.IsProb) :
    (∑ x, ∑ y, G.μ x y * componentScore.{u} G x y) ≤ ωqc.{u} G := by
  rw [← average hG (componentScore.{u} G)]
  refine le_trans ?_ (lem_2_2_combination_proof G hG)
  refine le_of_eq (sum_congr rfl fun c _ => ?_)
  have hh := weighted_score.{u} hG c (fun _ _ => 1)
  simp only [mul_one, one_mul, (Game.compLaw_prob hG c).2] at hh
  rw [hh]

theorem global_bound (hG : G.IsProb) (T : COStrategy X Y A B H)
    (f : X → Y → H) (g : Y → H) (h : X → H) {t : ℝ} (ht : 0 ≤ t) :
    2*t * (∑ x, ∑ y, G.μ x y * acceptMass G T x y (f x y)) ≤
      2*t * (∑ x, ∑ y, G.μ x y * (‖f x y‖^2 * componentScore.{u} G x y)) +
      4*t^2 * (∑ x, ∑ y, G.μ x y * ‖f x y‖^2) +
      κspec G / 2 * (∑ x, ∑ y, G.μ x y * (‖f x y - g y‖^2 + ‖f x y - h x‖^2)) := by
  rw [← average hG (fun x y => acceptMass G T x y (f x y)),
    ← average hG (fun x y => ‖f x y‖^2 * componentScore.{u} G x y),
    ← average hG (fun x y => ‖f x y‖^2),
    ← average hG (fun x y => ‖f x y - g y‖^2 + ‖f x y - h x‖^2)]
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  rw [weighted_score hG c (fun x y => ‖f x y‖^2)]
  have hu := extraction_bound (comp_prob hG c) T f ht
  change 2*t * (∑ x, ∑ y, G.compLaw c x y * acceptMass G T x y (f x y)) ≤
    (2*t * ωqc.{u} (G.compGame c) + 4*t^2) * (∑ x, ∑ y, G.compLaw c x y * ‖f x y‖^2) +
    ∑ x, ∑ y, G.compLaw c x y * ‖f x y - meanVec (G.compLaw c) f‖^2 at hu
  have hv := hu.trans (add_le_add_right (component_error hG c f g h) _)
  linarith only [mul_le_mul_of_nonneg_left hv (Game.compMass_pos hG c).le]

theorem optimize {κ v p a w τ : ℝ} (hp : 0 < p) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hm : w ≤ p * (v + sqrt (τ/2)))
    (h : ∀ t : ℝ, 0 ≤ t → 2*t*(p*a) ≤ 2*t*w + 4*t^2*p + κ/2 * (2*p*τ)) :
    a ≤ v + sqrt (τ/2) + 2 * sqrt (κ*τ) := by
  let d := a - (v + sqrt (τ/2))
  have hn := sqrt_nonneg (κ*τ)
  rcases le_or_gt d 0 with hd | hd
  · unfold d at hd
    linarith
  have hsq : d^2 ≤ 4*κ*τ := by
    apply le_of_mul_le_mul_left _ hp
    have hx := h (d/4) (by positivity)
    have hy := mul_le_mul_of_nonneg_left hm hd.le
    unfold d at hx hy ⊢
    linarith only [hx,hy]
  suffices d ≤ 2 * sqrt (κ*τ) by unfold d at this; linarith
  nlinarith only [hsq, sq_sqrt (mul_nonneg hκ hτ), hn, hd]

end Extraction

open Extraction

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem prop_5_3_conditioning_proof (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (h4 : ExposureBound.{u} G) : ConditioningBound.{u} G (ωqc.{u} G) (κspec G) := by
  intro k H _ _ _ S C hc hp
  obtain ⟨K, _, _, _, T, f, g, h, Q, hQ, hq, hf, hw, he⟩ := h4 k H S C hc hp
  let p := probAll (winLaw G S) C
  let D := Cᶜ
  let τ := condCost (answerCount A B) (winLaw G S) C
  have hm : (D.card : ℝ) = (k : ℝ) - C.card := by
    have hle : C.card ≤ k := by simpa using card_le_univ C
    rw [show D.card = k - C.card by simp [D, card_compl], Nat.cast_sub hle]
  have hm' : 0 < (D.card : ℝ) := by
    have hne : D.Nonempty := by
      rw [nonempty_iff_ne_empty]
      simpa [D] using hc
    exact_mod_cast card_pos.mpr hne
  have hp₁ : p ≤ 1 := by
    change probAll (winLaw G S) C ≤ _
    rw [← hq]
    exact (sum_le_sum fun x _ => sum_le_sum fun y _ => (hQ x y).2).trans (μRep_sum hG k).le
  have hd : 1 ≤ (answerCount A B : ℝ) := by
    exact_mod_cast (show 0 < answerCount A B from Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  have hlog := log_nonneg hd
  have hp' : 0 < p := hp
  have ht : -log p ≤ (D.card : ℝ) * τ := by
    unfold τ condCost
    rw [← hm, mul_div_cancel₀ _ hm'.ne', one_div, log_inv]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hlog)
  have ht₀ : 0 ≤ τ := nonneg_of_mul_nonneg_right
    ((neg_nonneg.mpr (log_nonpos hp'.le hp₁)).trans ht) hm'
  have hmass : (∑ x, ∑ y, G.μ x y * ‖f x y‖^2) = p := by
    have hh := hf (fun _ _ => 1)
    simp only [mul_one, sum_const, nsmul_eq_mul, ← sum_mul, hq] at hh
    rw [← hm] at hh
    exact mul_left_cancel₀ hm'.ne' (hh.trans (mul_comm _ _))
  have hu := hf (componentScore.{u} G)
  rw [← hm] at hu
  simp only [mul_assoc] at hu
  have hd := Drift.estimate hG D hm' hp' ht₀ ht (componentScore.{u} G)
    (score_bounds hG) (mean_score hG) Q hQ hq hu
  apply optimize hp' (κspec_nonneg hG) ht₀ hd
  intro t ht
  have hh := global_bound hG T f g h ht
  rw [hw, hmass] at hh
  exact hh.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left he (div_nonneg (κspec_nonneg hG) (by norm_num))) _)

end ParRep
