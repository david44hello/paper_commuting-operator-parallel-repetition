-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Sampling
public import ParRep.Proofs.Threshold
public import ParRep.Proofs.Blocks

/-! # Transfer from a small-cost implication

Use the sampling lemma for large repetition lengths and tensor powers to
remove the length restriction. In contrast to the direct moment argument
this uses only the small-cost conclusion (6.1).
-/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

namespace Transfer

open Real Tested

variable {k : ℕ} {P : (Fin k → Bool) → ℝ}

/-- On the tested event the average normalized total number of wins
is at least `q₀ (1 - ε)`. The tested coordinates contribute at most ε. -/
theorem high_average (hP : ∀ ω, 0 ≤ P ω) (hk : 0 < k) {v δ : ℝ} (hv : 0 ≤ v)
    (hδ : 0 < δ) (hδv : v + δ < 1) (C : Finset (Fin k)) (hp : 0 < probAll P C)
    (hsize : (C.card : ℝ) ≤ δ / 8 * k)
    (hb : (∑ ω, if (wins ω : ℝ) < (v + δ / 2) * k ∧ ∀ j ∈ C, ω j = true then P ω else 0) /
      probAll P C ≤ δ / 8) :
    v + δ / 4 < condWinAvg P C := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let q₀ := v + δ / 2
  have hq₀ : 0 < q₀ := by unfold q₀; positivity
  let b := ∑ ω, if (wins ω : ℝ) < q₀ * k ∧ ∀ j ∈ C, ω j = true then P ω else 0
  have hlo : q₀ * k * (probAll P C - b) ≤ restricted (fun ω => wins ω * P ω) C := by
    unfold probAll b restricted
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    dsimp only
    by_cases hw : ∀ j ∈ C, ω j = true
    · simp only [iff_true_intro hw, and_true, ↓reduceIte]
      split
      next => rw [sub_self, mul_zero]; exact mul_nonneg (Nat.cast_nonneg _) (hP ω)
      next h => rw [sub_zero]; exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (hP ω)
    · simp [hw]
  have hck : (C.card : ℝ) < k := by
    nlinarith only [hv, hsize, hδv, hk', mul_pos (by linarith : 0 < 1 - δ / 8) hk']
  have hbc : b ≤ δ / 8 * probAll P C := (div_le_iff₀ hp).mp hb
  have hcalc : v + δ / 4 + δ / 8 < q₀ * (1 - δ / 8) := by
    unfold q₀
    nlinarith
  rw [wins_split] at hlo
  unfold condWinAvg
  rw [← sum_div, lt_div_iff₀ (sub_pos.mpr hck), lt_div_iff₀ hp]
  linarith only [hlo, mul_le_mul_of_nonneg_left hbc (mul_pos hq₀ hk').le,
    mul_lt_mul_of_pos_right hcalc (mul_pos hk' hp), mul_le_mul_of_nonneg_right hsize hp.le,
    mul_nonneg (mul_nonneg (by positivity : 0 ≤ v + δ / 4) (Nat.cast_nonneg (α := ℝ) C.card)) hp.le]

theorem budget {q δ T L K m r : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hT : 0 ≤ T) (ht : T ≤ δ / 4)
    (hL : 1 ≤ L) (hK : 0 ≤ K) (hm : m * (δ / 2) ≤ q * (2 * r))
    (hr : r = δ * T / (8 * L) * K) :
    m ≤ δ / 8 * K ∧ 2 * r + m * (-log q + (L - 1)) ≤ 3/4 * T * K := by
  have hl : 0 < L := by linarith
  have he : r * (8 * L) = δ * T * K := by rw [hr]; field_simp
  have hb : m * (2 * L) ≤ q * T * K := by
    apply le_of_mul_le_mul_left _ hδ
    linarith only [mul_le_mul_of_nonneg_right hm hl.le, congrArg (fun z => q * z) he]
  have hlog : q * (-log q) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hq)) hq.le
    rw [log_inv, mul_sub, mul_inv_cancel₀ hq.ne'] at hh
    linarith
  have hqL : q * (-log q + (L - 1)) ≤ L := by
    linarith only [hlog, mul_le_mul_of_nonneg_right hq₁ (sub_nonneg.mpr hL)]
  have hr' : r ≤ T * K / 8 := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [he, mul_le_mul_of_nonneg_right (hδ₁.trans hL) (mul_nonneg hT hK)]
  constructor
  · apply le_of_mul_le_mul_left _ hl
    linarith only [hb, mul_le_mul_of_nonneg_right (hq₁.trans hL) (mul_nonneg hT hK),
      mul_le_mul_of_nonneg_right ht (mul_nonneg hl.le hK)]
  have hlq : 0 ≤ -log q + (L - 1) :=
    add_nonneg (neg_nonneg.mpr (log_nonpos hq.le hq₁)) (sub_nonneg.mpr hL)
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_right hb hlq, mul_le_mul_of_nonneg_right hqL (mul_nonneg hT hK),
    mul_le_mul_of_nonneg_left hr' hl.le]

theorem large {v δ T : ℝ} {d : ℕ} (hv : 0 ≤ v) (hδ : 0 < δ) (hδv : v + δ < 1)
    (hT : 0 < T) (ht : T ≤ δ / 4) (hd : 1 ≤ (d : ℝ)) (hk : 0 < k)
    (hP : ∀ ω, 0 ≤ P ω) (h₁ : ∑ ω, P ω = 1)
    (hcomp : ∀ C : Finset (Fin k), C ≠ univ → 0 < probAll P C → condCost d P C < T →
      condWinAvg P C ≤ v + δ / 4)
    (hlarge : log (4 / (δ / 8)) + log ((v + δ) / (v + δ / 2)) ≤ δ * T / (8 * (1 + log d)) * k)
    (hlarge' : log 2 ≤ δ * T / (8 * (1 + log d)) * k) :
    probAtLeast P ⌈(v + δ) * k⌉₊ ≤ exp (-(δ * T / (8 * (1 + log d)) * k)) := by
  let q := v + δ
  let q₀ := v + δ / 2
  let ε := δ / 8
  let L := 1 + log d
  let r := δ * T / (8 * L) * k
  let R := log (q / q₀)
  let p := probAtLeast P ⌈q * k⌉₊
  let m := ⌈log (4 / (ε * p)) / R⌉₊
  have hq : 0 < q := by unfold q; positivity
  have hq₀ : 0 < q₀ := by unfold q₀; positivity
  have hqq : q₀ < q := by unfold q₀ q; linarith
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε < 1 := by unfold ε; linarith
  have hR : 0 < R := log_pos ((one_lt_div hq₀).mpr hqq)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  by_contra! h
  change exp (-r) < p at h
  have hp := (exp_pos _).trans h
  have hp₁ : p ≤ 1 := probAtLeast_le_one hP h₁ _
  have hlp : -log p < r := by linarith [Real.lt_log_iff_exp_lt hp |>.mpr h]
  have hrq : δ/2 ≤ q * R := by
    have hr := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq₀ hq)) hq.le
    rw [log_div hq₀.ne' hq.ne', mul_sub q (q₀ / q), mul_div_cancel₀ _ hq.ne'] at hr
    unfold R
    rw [log_div hq.ne' hq₀.ne']
    linarith only [hr, show q₀ = q - δ/2 by unfold q₀ q; ring]
  have hmr : (m : ℝ) * R ≤ 2 * r := by
    have hp4 := log_pos ((one_lt_div (mul_pos he hp)).mpr
      (by nlinarith : ε * p < 4))
    have hm : (m : ℝ) < log (4 / (ε * p)) / R + 1 :=
      Nat.ceil_lt_add_one (div_pos hp4 hR).le
    have ha := mul_lt_mul_of_pos_right hm hR
    rw [add_mul, div_mul_cancel₀ _ hR.ne', one_mul, ← div_div] at ha
    change log (4 / ε) + R ≤ r at hlarge
    rw [log_div (by positivity) hp.ne'] at ha
    linarith
  have hm : (m : ℝ) * (δ / 2) ≤ q * (2 * r) := by
    linarith only [mul_le_mul_of_nonneg_left hmr hq.le,
      mul_le_mul_of_nonneg_left hrq (Nat.cast_nonneg (α := ℝ) m)]
  have hL : 1 ≤ L := le_add_of_nonneg_right (log_nonneg hd)
  obtain ⟨hsize, hcost⟩ := budget hq hδv.le hδ (by linarith) hT.le ht hL hk'.le hm rfl
  obtain ⟨_, C, hC, hCp, hb⟩ :=
    lem_6_2_sampling_proof P hP h₁ q₀ q ε hq₀ hqq hδv he he' p rfl hp m rfl
  have hCp' : 0 < probAll P C := lt_of_lt_of_le (by positivity) hCp
  have hCm : (C.card : ℝ) ≤ m := by exact_mod_cast hC
  have hsize' : (C.card : ℝ) < k / 4 := by
    linarith only [hCm, hsize, mul_lt_mul_of_pos_right (by linarith : δ < 2) hk']
  have hne : C ≠ univ := by
    rintro rfl
    rw [card_univ, Fintype.card_fin] at hsize'
    linarith
  have hlow := high_average hP hk hv hδ hδv C hCp' (hCm.trans hsize) hb
  apply hlow.not_ge (hcomp C hne hCp' ?_)
  have hc := log_le_log (by positivity) hCp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) hp.ne',
    one_div, log_inv, log_pow] at hc
  unfold condCost
  rw [div_lt_iff₀ (by linarith), one_div, log_inv]
  change log 2 ≤ r at hlarge'
  change 2 * r + (m : ℝ) * (-log q + (1 + log d - 1)) ≤ _ at hcost
  linarith only [mul_lt_mul_of_pos_left hsize' hT, hcost, hlarge', hc, hlp,
    mul_le_mul_of_nonneg_right hCm (log_nonneg hd)]

end Transfer
universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

open Real

set_option linter.unusedVariables false in
theorem prop_6_3_transfer_proof (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (hv : ωqc.{u} G < 1) (h23 : TensorPowerLaw.{u} G) (δ τ₀ : ℝ) (hδ : 0 < δ)
    (hδv : δ < 1 - ωqc.{u} G) (hτ₀ : 0 < τ₀) (hτ₀δ : τ₀ ≤ δ / 4)
    (h61 : ∀ (k : ℕ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (S : RepStrategy X Y A B k H) (C : Finset (Fin k)), C ≠ univ →
      0 < probAll (winLaw G S) C → condCost (answerCount A B) (winLaw G S) C < τ₀ →
      condWinAvg (winLaw G S) C ≤ ωqc.{u} G + δ / 4)
    {k : ℕ} (hk : 1 ≤ k) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : RepStrategy X Y A B k H) :
    probAtLeast (winLaw G S) ⌈(ωqc.{u} G + δ) * k⌉₊ ≤
      Real.exp (-(δ * τ₀ / (8 * (1 + Real.log (answerCount A B))) * k)) := by
  let q := ωqc.{u} G + δ
  let c := δ * τ₀ / (8 * (1 + log (answerCount A B)))
  let b := max (log (4 / (δ / 8)) + log (q / (ωqc.{u} G + δ / 2))) (log 2)
  have hd : 1 ≤ (answerCount A B : ℝ) := answerCount_pos
  have hl := log_nonneg hd
  have hc : 0 < c := by unfold c; positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨n, hn⟩ := exists_nat_gt (b / (c * k))
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos _
  have hb : b ≤ c * ↑(N * k) := by
    rw [Nat.cast_mul]
    have hne : (n : ℝ) ≤ N := by exact_mod_cast Nat.le_succ _
    linarith only [(div_lt_iff₀ (mul_pos hc hk')).mp hn,
      mul_le_mul_of_nonneg_right hne (mul_pos hc hk').le]
  obtain ⟨H', _, _, _, S', hind⟩ := h23 k N H S hN
  have hW := winLaw_nonneg hG S'
  have hbig := Transfer.large (ωqc_nonneg hG) hδ (by linarith) hτ₀ hτ₀δ hd
    (show 0 < N*k from Nat.mul_pos hN hk) hW (winLaw_sum hG S')
    (h61 _ H' S') ((le_max_left _ _).trans hb) ((le_max_right _ _).trans hb)
  apply le_of_pow_le_pow_left₀ hN.ne' (exp_pos _).le
  rw [← exp_nat_mul, show (N : ℝ) * -(δ * τ₀ / (8 * (1 + log (answerCount A B))) * k) =
    -(δ * τ₀ / (8 * (1 + log (answerCount A B))) * ↑(N * k)) by rw [Nat.cast_mul]; ring]
  exact (Blocks.block_bound _ _ hW hind q).trans hbig

end ParRep
