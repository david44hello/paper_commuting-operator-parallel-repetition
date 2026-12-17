-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Moments

/-! # A direct moment proof of the threshold bound

We use Proposition 5.3 at a single repetition length. The entropy term in the
conditioning cost is bounded by its tangent at the current moment. Applying
the sampling inequality to a signed weight lets us use that tangent without
a Jensen argument over random sets. The endpoint gives the all-wins bound.
-/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

namespace Tested

open Real

variable {k : ℕ} {P : (Fin k → Bool) → ℝ}

theorem probAll_bounds (hP : ∀ ω, 0 ≤ P ω) (h₁ : ∑ ω, P ω = 1) (C : Finset (Fin k)) :
    0 ≤ probAll P C ∧ probAll P C ≤ 1 := by
  unfold probAll
  exact ⟨sum_nonneg fun ω _ => by split <;> simp [hP ω],
    (sum_le_sum fun ω _ => by split <;> simp [hP ω]).trans h₁.le⟩

theorem tangent {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    p * log (1 / p) ≤ p * log (1 / a) + a - p := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha hp)) hp.le
  rw [log_div ha.ne' hp.ne', mul_sub p (a / p), mul_div_cancel₀ _ hp.ne'] at h
  rw [one_div, one_div, log_inv, log_inv]
  linarith

theorem sqrt_bound {τ κ δ : ℝ} (hτ : 0 ≤ τ) (hκ : 0 ≤ κ) (hδ : 0 < δ) :
    sqrt (τ / 2) + 2 * sqrt (κ * τ) ≤ δ / 8 + (2 * (1 + 8 * κ) / δ) * τ := by
  have h₁ := sq_sqrt (show 0 ≤ τ / 2 by positivity)
  have h₂ := sq_sqrt (show 0 ≤ κ * τ by positivity)
  have hs : (sqrt (τ / 2) + 2 * sqrt (κ * τ)) ^ 2 ≤ (1 + 8 * κ) * τ := by
    nlinarith only [h₁, h₂, sq_nonneg (sqrt (τ / 2) - 2 * sqrt (κ * τ))]
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hδ]
  nlinarith only [hs, sq_nonneg (sqrt (τ / 2) + 2 * sqrt (κ * τ) - δ / 4)]

theorem restricted_wins_le {d : ℕ} {v κ δ : ℝ} (hP : ∀ ω, 0 ≤ P ω) (h₁ : ∑ ω, P ω = 1)
    (hd : 1 ≤ (d : ℝ)) (hv : 0 ≤ v) (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (C : Finset (Fin k)) (hC : (C.card : ℝ) < k)
    (hc : 0 < probAll P C → condWinAvg P C ≤
      v + sqrt (condCost d P C / 2) + 2 * sqrt (κ * condCost d P C)) :
    restricted (fun ω => wins ω * P ω) C ≤
      ((v + δ / 8) * k + C.card) * probAll P C +
      (2 * (1 + 8 * κ) / δ) *
        (probAll P C * (log (1 / probAll P C) + C.card * log d)) := by
  rw [wins_split]
  obtain ⟨hp₀, hp₁⟩ := probAll_bounds hP h₁ C
  rcases hp₀.eq_or_lt with hp | hp
  · have hzero (i : Fin k) : probAllAnd P C i ≤ 0 := by
      refine le_trans ?_ hp.ge
      unfold probAllAnd probAll
      refine sum_le_sum fun ω _ => ?_
      by_cases h : ω i = true <;> simp [h]
      split <;> simp [hP ω]
    simpa only [← hp, mul_zero, zero_mul, zero_add] using
      (show (∑ i ∈ Cᶜ, probAllAnd P C i) ≤ 0 from sum_nonpos fun i _ => hzero i)
  have hden := sub_pos.mpr hC
  have hτ : 0 ≤ condCost d P C :=
    div_nonneg (add_nonneg (log_nonneg ((le_div_iff₀ hp).mpr (by simpa using hp₁)))
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hd))) hden.le
  have ht := sqrt_bound hτ hκ hδ
  have h : condWinAvg P C ≤
      v + δ / 8 + (2 * (1 + 8 * κ) / δ) * condCost d P C := by linarith [hc hp]
  unfold condWinAvg condCost at h
  rw [← sum_div, div_le_iff₀ hden, add_mul,
    mul_assoc (_ / δ) (_ / _), div_mul_cancel₀ _ hden.ne', div_le_iff₀ hp] at h
  linarith only [h, mul_nonneg (mul_nonneg (show 0 ≤ v + δ / 8 by positivity)
    (Nat.cast_nonneg (α := ℝ) C.card)) hp.le]

theorem moment_step (hk : 0 < k) (t : ℕ) {a α r : ℝ}
    (ha : a ≤ moment P t) (hα : 0 ≤ α)
    (h : ∀ C : Finset (Fin k), C.card ≤ t →
      restricted (fun ω => wins ω * P ω) C ≤
        r * k * probAll P C + α * (a - probAll P C)) :
    moment P (t + 1) ≤ r * moment P t := by
  obtain ⟨C, hC, htest⟩ := choose_test hk t
    (fun ω => (wins ω : ℝ) * P ω - (r * k - α) * P ω)
  rw [moment_sub_mul, restricted_sub_mul, moment_wins hk] at htest
  change _ ≤ _ - _ * probAll P C at htest
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) by exact_mod_cast hk)
  linarith only [htest, h C hC, mul_le_mul_of_nonneg_left ha hα]

theorem size_budget {q δ T L K m r : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hδ : δ ≤ 1) (hT : 0 ≤ T) (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hm : m < q * T * K / (4 * L)) (hr : r = δ * T * K / (8 * L)) :
    m ≤ T * K / 4 ∧ r + m * (-log q + (L - 1)) ≤ T * K := by
  have hl : 0 < L := by linarith
  have hm' := (lt_div_iff₀ (by positivity : 0 < 4 * L)).mp hm
  have hlog : q * (-log q) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hq)) hq.le
    rw [log_inv, mul_sub, mul_inv_cancel₀ hq.ne'] at hh
    linarith
  have hqL : q * (-log q + (L - 1)) ≤ L := by
    linarith only [hlog, mul_le_mul_of_nonneg_right hq₁ (sub_nonneg.mpr hL)]
  have hr' : r ≤ T * K / 8 := by
    rw [hr, div_le_iff₀ (by positivity : 0 < 8 * L)]
    linarith only [mul_le_mul_of_nonneg_right (hδ.trans hL) (mul_nonneg hT hK)]
  constructor
  · exact hm.le.trans ((div_le_iff₀ (by positivity : 0 < 4 * L)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right (hq₁.trans hL) (mul_nonneg hT hK)]))
  have hlq : 0 ≤ -log q + (L - 1) :=
    add_nonneg (neg_nonneg.mpr (log_nonpos hq.le hq₁)) (sub_nonneg.mpr hL)
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_right hm'.le hlq,
    mul_le_mul_of_nonneg_right hqL (mul_nonneg hT hK),
    mul_le_mul_of_nonneg_left hr' hl.le, mul_nonneg hl.le (mul_nonneg hT hK)]

theorem affine_cost {p a T K m α v δ b : ℝ}
    (hp : 0 ≤ p) (ha : 0 < a) (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hT : T ≤ δ) (hαT : α * T = δ / 8)
    (hm : m ≤ T * K / 4) (hb : log (1 / a) + b ≤ T * K) :
    ((v + δ / 8) * K + m) * p + α * (p * (log (1 / p) + b)) ≤
      (v + δ / 2) * K * p + α * (a - p) := by
  have hg : p * (log (1 / p) + b) ≤ p * (T * K) + a - p := by
    rcases hp.eq_or_lt with h | h
    · simp [← h, ha.le]
    linarith only [tangent ha h, mul_le_mul_of_nonneg_left hb hp]
  have hm' : m ≤ δ * K / 4 := by linarith only [hm, mul_le_mul_of_nonneg_right hT hK]
  linarith only [mul_le_mul_of_nonneg_left hg hα, mul_le_mul_of_nonneg_right hm' hp,
    congrArg (fun z => z * K * p) hαT]

theorem moment_end {q δ r : ℝ} (hq : 0 < q) (_hδ : 0 < δ) (hδq : δ ≤ q)
    {n : ℕ} (hn : r ≤ n * (δ / (2*q))) :
    (q - δ / 2) ^ n ≤ exp (-r) * q ^ n := by
  rw [← div_le_iff₀ (pow_pos hq n), ← div_pow]
  calc
    _ ≤ exp (-(δ / (2*q))) ^ n := by
      refine pow_le_pow_left₀ (div_nonneg (by linarith) hq.le) ?_ n
      apply le_trans _ (add_one_le_exp _)
      field_simp
      linarith
    _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; linarith

/-- Fixed-length transfer of the mean-vector bound to a tail estimate,
including the endpoint `v + δ = 1`. -/
theorem direct {d : ℕ} {κ v δ : ℝ} (hd : 1 ≤ (d : ℝ))
    (hv : 0 ≤ v) (hκ : 0 ≤ κ) (hδ : 0 < δ) (hq₁ : v + δ ≤ 1)
    (hk : 0 < k) (hP : ∀ ω, 0 ≤ P ω) (h₁ : ∑ ω, P ω = 1)
    (hc : ∀ C : Finset (Fin k), C ≠ univ → 0 < probAll P C → condWinAvg P C ≤
      v + sqrt (condCost d P C / 2) + 2 * sqrt (κ * condCost d P C)) :
    probAtLeast P ⌈(v + δ) * k⌉₊ ≤ exp (-(δ ^ 3 * k / (128 * (1 + 8 * κ) * (1 + log d)))) := by
  let q := v + δ
  let L := 1 + log d
  let T := δ ^ 2 / (16 * (1 + 8 * κ))
  let α := 2 * (1 + 8 * κ) / δ
  let r := δ * T * k / (8 * L)
  let n := ⌈q * T * k / (4 * L)⌉₊
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < q := by unfold q; positivity
  have hL : 1 ≤ L := le_add_of_nonneg_right (log_nonneg hd)
  have hl : 0 < L := by linarith
  have hT : 0 < T := by unfold T; positivity
  have hδ₁ : δ ≤ 1 := by linarith
  have hTδ : T ≤ δ := by
    unfold T
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hα : 0 ≤ α := by unfold α; positivity
  have hαT : α * T = δ / 8 := by unfold α T; field_simp; ring
  have hr : δ ^ 3 * k / (128 * (1 + 8 * κ) * (1 + log d)) = r := by
    change δ ^ 3 * k / (128 * (1 + 8 * κ) * L) = r
    unfold r T
    field_simp
    ring
  rw [hr]
  by_contra! hp
  have hlow (t : ℕ) : exp (-r) * q ^ t < moment P t :=
    (mul_lt_mul_of_pos_right hp (pow_pos hq t)).trans_le (moment_lower hP hk hq.le t)
  have hupp (t : ℕ) (ht : t ≤ n) : moment P t ≤ (q - δ / 2) ^ t := by
    induction t with
    | zero => simp [moment, h₁]
    | succ t ih =>
      have ht' : (t : ℝ) < q * T * k / (4 * L) := Nat.lt_ceil.mp ht
      obtain ⟨htK, hb⟩ := size_budget hq hq₁ hδ₁ hT.le hL hk'.le ht' (show r = _ from rfl)
      rw [pow_succ']
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht))
        (show 0 ≤ q - δ / 2 by unfold q; linarith))
      refine moment_step hk t (hlow t).le hα ?_
      intro C hC
      have hct : (C.card : ℝ) ≤ t := by exact_mod_cast hC
      have hck : (C.card : ℝ) < k := by
        linarith only [hk', hct, htK, mul_le_mul_of_nonneg_right (hTδ.trans hδ₁) hk'.le]
      have hne : C ≠ univ := by
        rintro rfl
        simp at hck
      have hb' : log (1 / (exp (-r) * q ^ t)) + C.card * log d ≤ T * k := by
        rw [one_div, log_inv, log_mul (exp_pos _).ne' (pow_pos hq t).ne', log_exp, log_pow]
        unfold L at hb
        linarith only [hb, mul_le_mul_of_nonneg_right hct (log_nonneg hd)]
      rw [show q - δ / 2 = v + δ / 2 by unfold q; ring]
      exact (restricted_wins_le hP h₁ hd hv hκ hδ C hck (hc C hne)).trans
        (affine_cost (probAll_bounds hP h₁ C).1 (by positivity) hα hk'.le hTδ hαT
          (hct.trans htK) hb')
  have hn : r ≤ (n : ℝ) * (δ / (2*q)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    unfold r
    field_simp
    linarith
  exact (hlow n).not_ge ((hupp n le_rfl).trans (moment_end hq hδ (by unfold q; linarith) hn))

end Tested

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem answerCount_pos [Nonempty A] [Nonempty B] : 1 ≤ (answerCount A B : ℝ) := by
  exact_mod_cast (show 0 < answerCount A B from Nat.mul_pos Fintype.card_pos Fintype.card_pos)

-- The endpoint proof below works even without the separate strict-value premise.
set_option linter.unusedVariables false in
theorem thm_1_1_threshold_proof (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (hv : ωqc.{u} G < 1) (h53 : ConditioningBound.{u} G (ωqc.{u} G) (κspec G))
     (δ : ℝ) (hδ : 0 < δ) (hδv : δ < 1 - ωqc.{u} G) {k : ℕ}
    (hk : 1 ≤ k) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RepStrategy X Y A B k H) :
    probAtLeast (winLaw G S) ⌈(ωqc.{u} G + δ) * k⌉₊ ≤
      Real.exp (-(δ ^ 3 * k / (128 * (1 + 8 * κspec G) * (1 + Real.log (answerCount A B))))) := by
  exact Tested.direct (P := winLaw G S) (answerCount_pos (A := A) (B := B))
    (ωqc_nonneg hG) (κspec_nonneg hG) hδ (by linarith only [hv, hδv]) hk
    (winLaw_nonneg hG S) (winLaw_sum hG S) (h53 k H S)

theorem thm_1_1_all_wins_proof (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb)
    (hv : ωqc.{u} G < 1) (h53 : ConditioningBound.{u} G (ωqc.{u} G) (κspec G))
     {k : ℕ} (hk : 1 ≤ k) :
    ωqcRep.{u} G k ≤
      Real.exp (-((1 - ωqc.{u} G) ^ 3 * k /
        (128 * (1 + 8 * κspec G) * (1 + Real.log (answerCount A B))))) := by
  apply ωqcAtLeast_le G k k (Real.exp_pos _).le
  intro H _ _ _ S
  have h := Tested.direct (P := winLaw G S) (answerCount_pos (A := A) (B := B))
    (ωqc_nonneg hG) (κspec_nonneg hG) (sub_pos.mpr hv) (by linarith) hk
    (winLaw_nonneg hG S) (winLaw_sum hG S) (h53 k H S)
  simpa only [add_sub_cancel, one_mul, Nat.ceil_natCast] using h

end ParRep
