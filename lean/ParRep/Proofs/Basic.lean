-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Defs
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Commuting measurements, repeated win laws and component measures -/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped InnerProductSpace

omit [Fintype X] [Fintype Y] in
theorem COStrategy.prob_nonneg (S : COStrategy X Y A B H) (x : X) (y : Y) (a : A) (b : B) :
    0 ≤ S.prob x y a b := by
  have h : (S.M x a * S.N y b).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (Commute.mul_nonneg
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (S.M_pos x a))
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (S.N_pos y b)) (S.comm x a y b))
  exact h.re_inner_nonneg_right S.ψ

omit [Fintype X] [Fintype Y] in
theorem COStrategy.prob_sum (S : COStrategy X Y A B H) (x : X) (y : Y) :
    ∑ a, ∑ b, S.prob x y a b = 1 := by
  simp only [COStrategy.prob, ← Complex.re_sum, ← inner_sum, ← map_sum,
    ← _root_.sum_apply, S.N_sum, S.M_sum]
  simp [inner_self_eq_norm_sq_to_K, S.norm_ψ]

/-- Constant answers on a one-dimensional space provide a strategy in every universe. -/
theorem strategy_exists (X Y A B : Type*) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (COStrategy X Y A B H) := by
  classical
  let a₀ : A := Classical.arbitrary A
  let b₀ : B := Classical.arbitrary B
  refine ⟨EuclideanSpace ℂ (ULift.{u} Unit), inferInstance, inferInstance, inferInstance, ⟨{
    ψ := PiLp.single 2 (ULift.up ()) (1 : ℂ)
    norm_ψ := by simp [PiLp.norm_single]
    M := fun _ a => if a = a₀ then 1 else 0
    N := fun _ b => if b = b₀ then 1 else 0
    M_pos := ?_
    N_pos := ?_
    M_sum := ?_
    N_sum := ?_
    comm := ?_
  }⟩⟩
  · intro x a; split <;> first | exact ContinuousLinearMap.isPositive_one | exact ContinuousLinearMap.isPositive_zero
  · intro y b; split <;> first | exact ContinuousLinearMap.isPositive_one | exact ContinuousLinearMap.isPositive_zero
  · intro x; simp
  · intro y; simp
  · intro x a y b; split <;> simp

variable {G : Game X Y A B}

theorem value_mem_Icc (hG : G.IsProb) (S : COStrategy X Y A B H) :
    0 ≤ value G S ∧ value G S ≤ 1 := by
  constructor
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hG.1 x y) (by split <;> simp)) (S.prob_nonneg x y a b)
  · unfold value
    refine le_trans ?_ hG.2.le
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    calc
      _ ≤ ∑ a, ∑ b, G.μ x y * S.prob x y a b := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_
          (S.prob_nonneg x y a b)
        split <;> simp [hG.1 x y]
      _ = G.μ x y := by simp_rw [← mul_sum, S.prob_sum, mul_one]

theorem qcValues_bddAbove (hG : G.IsProb) : BddAbove (qcValues.{u} G) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨_, _, _, _, S, rfl⟩
  exact (value_mem_Icc hG S).2

theorem value_le_ωqc (hG : G.IsProb) (S : COStrategy X Y A B H) : value G S ≤ ωqc.{u} G :=
  le_csSup (qcValues_bddAbove hG) ⟨H, inferInstance, inferInstance, inferInstance, S, rfl⟩

theorem ωqc_nonneg (hG : G.IsProb) : 0 ≤ ωqc.{u} G := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, _, S, rfl⟩
  exact (value_mem_Icc hG S).1

theorem ωqc_le_one (hG : G.IsProb) : ωqc.{u} G ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨_, _, _, _, S, rfl⟩
  exact (value_mem_Icc hG S).2

variable {k : ℕ}

omit [Fintype A] [Fintype B] in
theorem μRep_nonneg (hG : G.IsProb) (x : Fin k → X) (y : Fin k → Y) : 0 ≤ G.μRep k x y :=
  prod_nonneg fun i _ => hG.1 (x i) (y i)

omit [Fintype A] [Fintype B] in
theorem μRep_sum (hG : G.IsProb) (k : ℕ) : ∑ x, ∑ y, G.μRep k x y = 1 := by
  unfold Game.μRep
  have h (x : Fin k → X) :
      (∑ y : Fin k → Y, ∏ i, G.μ (x i) (y i)) = ∏ i, ∑ y, G.μ (x i) y :=
    (Fintype.prod_sum (κ := fun _ : Fin k => Y) fun i y => G.μ (x i) y).symm
  simp_rw [h]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => X) (fun _ x => ∑ y, G.μ x y)]
  simp [hG.2]

theorem winLaw_nonneg (hG : G.IsProb) (S : RepStrategy X Y A B k H) (ω : Fin k → Bool) :
    0 ≤ winLaw G S ω := by
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (μRep_nonneg hG x y) (by split <;> simp)) (S.prob_nonneg x y a b)

theorem winLaw_expect (G : Game X Y A B) (S : RepStrategy X Y A B k H)
    (f : (Fin k → Bool) → ℝ) :
    ∑ ω, winLaw G S ω * f ω =
      ∑ x, ∑ y, G.μRep k x y * ∑ a, ∑ b, S.prob x y a b * f (G.winVec x y a b) := by
  unfold winLaw
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp [mul_ite, ite_mul, mul_assoc]

theorem winLaw_sum (hG : G.IsProb) (S : RepStrategy X Y A B k H) :
    ∑ ω, winLaw G S ω = 1 := by
  simpa only [mul_one, S.prob_sum, μRep_sum hG] using winLaw_expect G S (fun _ => 1)

theorem probAtLeast_le_one {P : (Fin k → Bool) → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (h₁ : ∑ ω, P ω = 1) (m : ℕ) : probAtLeast P m ≤ 1 := by
  refine le_trans (sum_le_sum fun ω _ => ?_) h₁.le
  split <;> simp [hP ω]

theorem ωqcAtLeast_le (G : Game X Y A B) (k m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (S : RepStrategy X Y A B k H), probAtLeast (winLaw G S) m ≤ r) :
    ωqcAtLeast.{u} G k m ≤ r := by
  refine Real.sSup_le ?_ hr
  rintro _ ⟨H, _, _, _, S, rfl⟩
  exact hs H S

theorem le_ωqcAtLeast (hG : G.IsProb) (S : RepStrategy X Y A B k H) (m : ℕ) :
    probAtLeast (winLaw G S) m ≤ ωqcAtLeast.{u} G k m := by
  unfold ωqcAtLeast
  refine le_csSup ⟨1, ?_⟩ ⟨H, inferInstance, inferInstance, inferInstance, S, rfl⟩
  rintro _ ⟨_, _, _, _, T, rfl⟩
  exact probAtLeast_le_one (winLaw_nonneg hG T) (winLaw_sum hG T) m

open Classical in
omit [Fintype A] [Fintype B] in
theorem Game.compMass_pos (hG : G.IsProb) (c : G.Comp) : 0 < G.compMass c := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h p =>
    unfold Game.compMass
    have hp : G.InComp (G.supportGraph.connectedComponentMk p) p.val.1 p.val.2 := ⟨p.property, rfl⟩
    have hn (x : X) (y : Y) : 0 ≤
        if G.InComp (G.supportGraph.connectedComponentMk p) x y then G.μ x y else 0 := by
      split <;> simp [hG.1 x y]
    exact sum_pos' (fun x _ => sum_nonneg fun y _ => hn x y)
      ⟨p.val.1, mem_univ _, sum_pos' (fun y _ => hn _ y)
        ⟨p.val.2, mem_univ _, by rw [ite_eq_left hp]; exact p.property⟩⟩

open Classical in
omit [Fintype A] [Fintype B] in
theorem Game.compLaw_prob (hG : G.IsProb) (c : G.Comp) :
    (∀ x y, 0 ≤ G.compLaw c x y) ∧ ∑ x, ∑ y, G.compLaw c x y = 1 := by
  have hc := Game.compMass_pos hG c
  constructor
  · intro x y
    unfold Game.compLaw
    split
    · exact div_nonneg (hG.1 x y) hc.le
    · exact le_rfl
  · simpa only [Game.compMass, sum_div, ite_div, zero_div, Game.compLaw] using div_self hc.ne'


/- Nonnegativity does not require a strict gap. The inequality `2uv ≤ u² + v²`
controls every member of the defining supremum. -/
omit [Fintype A] [Fintype B] in
theorem κspec_nonneg (hG : G.IsProb) : 0 ≤ κspec G := by
  apply Real.iSup_nonneg
  intro c
  apply div_nonneg (by norm_num)
  apply sub_nonneg.mpr
  have hn := (Game.compLaw_prob hG c.val).1
  let ν := G.compLaw c.val
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨g, h, -, -, hg, hh, rfl⟩
  calc
    _ ≤ ∑ x, ∑ y, (ν x y * g x ^ 2 + ν x y * h y ^ 2) / 2 := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      change ν x y * g x * h y ≤ _
      nlinarith only [mul_nonneg (show 0 ≤ ν x y from hn x y) (sq_nonneg (g x - h y))]
    _ = 1 := by
      have hx : ∑ x, ∑ y, ν x y * g x ^ 2 = 1 := by
        simpa only [margX, sum_mul] using hg
      have hy : ∑ x, ∑ y, ν x y * h y ^ 2 = 1 := by
        rw [sum_comm]
        simpa only [margY, sum_mul] using hh
      simp only [← sum_div, sum_add_distrib, hx, hy]
      norm_num

end ParRep
