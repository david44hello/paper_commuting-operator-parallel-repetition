-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Moments
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Restricting a repeated strategy to one coordinate -/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Marginal

open scoped InnerProductSpace Classical

variable {k : ℕ}

def coarse (T : (Fin k → A) → H →L[ℂ] H) (i : Fin k) (a : A) :=
  ∑ u ∈ univ.filter (fun u => u i = a), T u

omit [CompleteSpace H] in
theorem coarse_sum (T : (Fin k → A) → H →L[ℂ] H) (i : Fin k) :
    ∑ a, coarse T i a = ∑ u, T u := by
  classical
  unfold coarse
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

def oneCoord (S : RepStrategy X Y A B k H) (i : Fin k)
    (x : Fin k → X) (y : Fin k → Y) : COStrategy X Y A B H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  M p := coarse (S.M (Function.update x i p)) i
  N q := coarse (S.N (Function.update y i q)) i
  M_pos p a := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sum_nonneg fun u _ => ContinuousLinearMap.nonneg_iff_isPositive.mpr (S.M_pos _ u))
  N_pos q b := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sum_nonneg fun w _ => ContinuousLinearMap.nonneg_iff_isPositive.mpr (S.N_pos _ w))
  M_sum p := by rw [coarse_sum, S.M_sum]
  N_sum q := by rw [coarse_sum, S.N_sum]
  comm p a q b := by
    unfold coarse
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun u _ => S.comm _ _ _ _

omit [Fintype X] [Fintype Y] in
theorem prob_one (S : RepStrategy X Y A B k H) (i : Fin k)
    (x : Fin k → X) (y : Fin k → Y) (p : X) (q : Y) (a : A) (b : B) :
    (oneCoord S i x y).prob p q a b =
      ∑ u ∈ univ.filter (fun u : Fin k → A => u i = a),
        ∑ w ∈ univ.filter (fun w : Fin k → B => w i = b),
        S.prob (Function.update x i p) (Function.update y i q) u w := by
  simp only [COStrategy.prob, oneCoord, coarse, _root_.sum_apply, map_sum, inner_sum,
    Complex.re_sum]
  rw [sum_comm]

def score (G : Game X Y A B) (S : RepStrategy X Y A B k H) (i : Fin k)
    (x : Fin k → X) (y : Fin k → Y) : ℝ :=
  ∑ u, ∑ w, S.prob x y u w * (if G.winVec x y u w i then 1 else 0)

private theorem collapse {D E : Type*} [Fintype D] [Fintype E] (π : D → E) (F : E → D → ℝ) :
    (∑ a, ∑ u ∈ univ.filter (fun u => π u = a), F a u) = ∑ u, F (π u) u := by
  simp only [sum_filter]
  rw [sum_comm]
  simp

theorem value_one (G : Game X Y A B) (S : RepStrategy X Y A B k H) (i : Fin k)
    (x : Fin k → X) (y : Fin k → Y) :
    value G (oneCoord S i x y) =
      ∑ p, ∑ q, G.μ p q * score G S i (Function.update x i p) (Function.update y i q) := by
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [prob_one, mul_sum, score, Game.winVec, Function.update_self]
  have h (a : A) :
      (∑ b, ∑ u ∈ univ.filter (fun u : Fin k → A => u i = a),
        ∑ w ∈ univ.filter (fun w : Fin k → B => w i = b),
          G.μ p q * (if G.V p q a b then 1 else 0) *
            S.prob (Function.update x i p) (Function.update y i q) u w) =
      ∑ u ∈ univ.filter (fun u : Fin k → A => u i = a), ∑ w,
        G.μ p q * (if G.V p q a (w i) then 1 else 0) *
          S.prob (Function.update x i p) (Function.update y i q) u w := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    exact collapse (fun w : Fin k → B => w i) (fun b w =>
      G.μ p q * (if G.V p q a b then 1 else 0) *
        S.prob (Function.update x i p) (Function.update y i q) u w)
  simp_rw [h]
  rw [collapse (fun u : Fin k → A => u i)]
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  ring

def swapAt (i : Fin k) :
    ((Fin k → X) × (Fin k → Y) × X × Y) ≃ ((Fin k → X) × (Fin k → Y) × X × Y) :=
  let f : ((Fin k → X) × (Fin k → Y) × X × Y) → ((Fin k → X) × (Fin k → Y) × X × Y) :=
    fun (x, y, p, q) => (Function.update x i p, Function.update y i q, x i, y i)
  have hf : Function.Involutive f := by rintro ⟨x, y, p, q⟩; simp [f]
  hf.toPerm

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
theorem swap_weight (G : Game X Y A B) (i : Fin k) (x : Fin k → X) (y : Fin k → Y)
    (p : X) (q : Y) :
    G.μRep k (Function.update x i p) (Function.update y i q) * G.μ (x i) (y i) =
      G.μRep k x y * G.μ p q := by
  unfold Game.μRep
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => G.μ (x j) (y j)) (mem_univ i)]
  rw [Function.update_self, Function.update_self]
  have h : ∏ j ∈ univ.erase i, G.μ (Function.update x i p j) (Function.update y i q j) =
      ∏ j ∈ univ.erase i, G.μ (x j) (y j) := by
    refine prod_congr rfl fun j hj => ?_
    simp [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h]
  ring

omit [Fintype A] [Fintype B] in
theorem resample {G : Game X Y A B} (hG : G.IsProb) (i : Fin k)
    (f : (Fin k → X) → (Fin k → Y) → ℝ) :
    ∑ x, ∑ y, G.μRep k x y * f x y =
      ∑ x, ∑ y, G.μRep k x y * (∑ p, ∑ q,
        G.μ p q * f (Function.update x i p) (Function.update y i q)) := by
  let g := fun z : (Fin k → X) × (Fin k → Y) × X × Y =>
    G.μRep k z.1 z.2.1 * (G.μ z.2.2.1 z.2.2.2 * f z.1 z.2.1)
  have h := (swapAt (X := X) (Y := Y) i).sum_comp g
  have hz (x : Fin k → X) (y : Fin k → Y) (p : X) (q : Y) :
      g (swapAt i (x, y, p, q)) =
      G.μRep k x y * (G.μ p q * f (Function.update x i p) (Function.update y i q)) := by
    change G.μRep k (Function.update x i p) (Function.update y i q) *
      (G.μ (x i) (y i) * _) = _
    rw [← mul_assoc, swap_weight, mul_assoc]
    rfl
  simp only [Fintype.sum_prod_type, hz] at h
  simp only [mul_sum]
  rw [h]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [g, ← mul_sum, ← sum_mul, hG.2, one_mul]

end Marginal

open Marginal

theorem lem_6_1_marginal_proof (G : Game X Y A B) (hG : G.IsProb) {k : ℕ} (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RepStrategy X Y A B k H) (i : Fin k) :
    (∑ ω, if ω i = true then winLaw G S ω else 0) ≤ ωqc.{u} G := by
  have h : (∑ ω, if ω i = true then winLaw G S ω else 0) =
      ∑ x, ∑ y, G.μRep k x y * score G S i x y := by
    simpa only [score, mul_ite, mul_one, mul_zero] using
      winLaw_expect G S (fun ω => if ω i then 1 else 0)
  rw [h, resample hG i]
  calc
    _ ≤ ∑ x, ∑ y, G.μRep k x y * ωqc.{u} G := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left ?_ (μRep_nonneg hG x y)
      rw [← value_one]
      exact value_le_ωqc hG _
    _ = _ := by simp only [← sum_mul, μRep_sum hG, one_mul]

theorem thm_1_1_zero_value_proof (G : Game X Y A B) (hG : G.IsProb) (h0 : ωqc.{u} G = 0) {k : ℕ}
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RepStrategy X Y A B k H) : probAtLeast (winLaw G S) 1 = 0 := by
  have hn := winLaw_nonneg hG S
  apply le_antisymm _ (sum_nonneg fun ω _ => by split <;> simp [hn ω])
  calc
    _ ≤ ∑ ω, (wins ω : ℝ) * winLaw G S ω := by
      refine sum_le_sum fun ω _ => ?_
      split
      next h => exact le_mul_of_one_le_left (hn ω) (by exact_mod_cast h)
      next => exact mul_nonneg (Nat.cast_nonneg _) (hn ω)
    _ ≤ 0 := by
      simp_rw [Tested.wins_mul]
      rw [sum_comm]
      exact sum_nonpos fun i _ => (lem_6_1_marginal_proof G hG H S i).trans h0.le

end ParRep
