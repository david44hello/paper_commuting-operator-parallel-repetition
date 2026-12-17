-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.HilbertProduct

/-! # Finite products of commuting-operator strategies -/

@[expose] public section

open Finset

noncomputable section

namespace ParRep


namespace HilbertProduct

open scoped InnerProductSpace
universe u

variable {X Y A B : Type*} [Fintype A] [Fintype B]
variable {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem joint_im (S : COStrategy X Y A B E) (x : X) (y : Y) (a : A) (b : B) :
    (⟪S.ψ, S.M x a (S.N y b S.ψ)⟫_ℂ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm, (S.M_pos x a).inner_left_eq_inner_right, (S.N_pos y b).inner_left_eq_inner_right]
  change ⟪S.ψ, (S.N y b * S.M x a) S.ψ⟫_ℂ = _
  rw [← S.comm]
  rfl

variable {n : ℕ}

omit [CompleteSpace E] [CompleteSpace F] in
theorem cons_sum {I : Type*} [Fintype I]
    (f : I → E →L[ℂ] E) (g : (Fin n → I) → F →L[ℂ] F)
    (hf : ∑ i, f i = 1) (hg : ∑ j, g j = 1) :
    ∑ v : Fin (n+1) → I, onPair (f (v 0)) (g (fun i => v i.succ)) = 1 := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp
    (fun v => onPair (f (v 0)) (g (fun i : Fin n => v i.succ))), Fintype.sum_prod_type]
  simpa only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ] using onPair_sum f g hf hg

def step (S : COStrategy X Y A B E) (T : RepStrategy X Y A B n F) :
    RepStrategy X Y A B (n+1) (Space E F) where
  ψ := pair S.ψ T.ψ
  norm_ψ := by rw [pair_norm, S.norm_ψ, T.norm_ψ, one_mul]
  M x a := onPair (S.M (x 0) (a 0)) (T.M (fun i => x i.succ) (fun i => a i.succ))
  N y b := onPair (S.N (y 0) (b 0)) (T.N (fun i => y i.succ) (fun i => b i.succ))
  M_pos x a := onPair_positive (S.M_pos _ _) (T.M_pos _ _)
  N_pos y b := onPair_positive (S.N_pos _ _) (T.N_pos _ _)
  M_sum x := cons_sum (S.M (x 0)) (T.M (fun i => x i.succ)) (S.M_sum _) (T.M_sum _)
  N_sum y := cons_sum (S.N (y 0)) (T.N (fun i => y i.succ)) (S.N_sum _) (T.N_sum _)
  comm x a y b := by rw [← onPair_mul, ← onPair_mul, S.comm, T.comm]

theorem step_prob (S : COStrategy X Y A B E) (T : RepStrategy X Y A B n F)
    (x : Fin (n+1) → X) (y : Fin (n+1) → Y) (a : Fin (n+1) → A) (b : Fin (n+1) → B) :
    (step S T).prob x y a b = S.prob (x 0) (y 0) (a 0) (b 0) *
      T.prob (fun i => x i.succ) (fun i => y i.succ) (fun i => a i.succ) (fun i => b i.succ) := by
  simp only [COStrategy.prob, step, pair_apply, pair_inner, Complex.mul_re, joint_im S, zero_mul,
    sub_zero]

def empty (S : COStrategy X Y A B E) : RepStrategy X Y A B 0 E where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  M _ _ := 1
  N _ _ := 1
  M_pos _ _ := ContinuousLinearMap.isPositive_one
  N_pos _ _ := ContinuousLinearMap.isPositive_one
  M_sum _ := by simp
  N_sum _ := by simp
  comm _ _ _ _ := rfl

/-- Tensoring the raw question-to-answer kernel allows arbitrary question
distributions to be supplied afterwards. -/
theorem finite_power (S : COStrategy X Y A B E) (N : ℕ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : RepStrategy X Y A B N H), ∀ x y a b,
        T.prob x y a b = ∏ i, S.prob (x i) (y i) (a i) (b i) := by
  induction N with
  | zero =>
    refine ⟨E, inferInstance, inferInstance, inferInstance, empty S, fun x y a b => ?_⟩
    simp [COStrategy.prob, empty, inner_self_eq_norm_sq_to_K, S.norm_ψ]
  | succ n ih =>
    obtain ⟨F, _, _, _, T, hT⟩ := ih
    refine ⟨Space E F, inferInstance, inferInstance, inferInstance, step S T, fun x y a b => ?_⟩
    rw [step_prob, hT, Fin.prod_univ_succ]

end HilbertProduct

end ParRep
