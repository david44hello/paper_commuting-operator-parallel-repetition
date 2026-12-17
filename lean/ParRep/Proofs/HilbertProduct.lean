-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-! # Operators on the completed Hilbert tensor product

Mathlib supplies the inner product and the bounded map on the algebraic
tensor product. We extend to the completion, checking multiplication
and adjoints on elementary tensors and then passing to the closure.
-/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

namespace HilbertProduct

open UniformSpace
open scoped InnerProductSpace TensorProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

abbrev Space (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] := Completion (E ⊗[ℂ] F)

def onPair (f : E →L[ℂ] E) (g : F →L[ℂ] F) : Space E F →L[ℂ] Space E F :=
  (TensorProduct.mapL f g).completion

def pair (x : E) (y : F) : Space E F := (x ⊗ₜ[ℂ] y : E ⊗[ℂ] F)

theorem pair_apply (f : E →L[ℂ] E) (g : F →L[ℂ] F) (x : E) (y : F) :
    onPair f g (pair x y) = pair (f x) (g y) :=
  ContinuousLinearMap.completion_apply_coe _ _

theorem pair_inner (x x' : E) (y y' : F) :
    ⟪pair x y, pair x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ := by
  rw [pair, pair, Completion.inner_coe, TensorProduct.inner_tmul]

theorem pair_norm (x : E) (y : F) : ‖pair x y‖ = ‖x‖ * ‖y‖ := by
  rw [pair, Completion.norm_coe, TensorProduct.norm_tmul]

/-- The linear span of elementary tensors is dense. -/
theorem pair_induction {P : Space E F → Prop} (z : Space E F)
    (hc : IsClosed {w | P w}) (hp : ∀ x y, P (pair x y))
    (ha : ∀ u v, P u → P v → P (u + v)) : P z := by
  refine Completion.induction_on z hc ?_
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul x y => exact hp x y
  | add a b h k =>
    rw [Completion.coe_add]
    exact ha _ _ h k

theorem ext_pair {f g : Space E F →L[ℂ] Space E F}
    (h : ∀ x y, f (pair x y) = g (pair x y)) : f = g := by
  apply ContinuousLinearMap.ext
  intro w
  refine pair_induction w (isClosed_eq f.continuous g.continuous) h ?_
  intro u v hu hv
  rw [map_add, map_add, hu, hv]

theorem ext_inner_pair {f g : Space E F →L[ℂ] Space E F}
    (h : ∀ x y u v, ⟪f (pair x y), pair u v⟫_ℂ = ⟪g (pair x y), pair u v⟫_ℂ) :
    f = g := by
  refine ext_pair fun x y => ext_inner_right ℂ fun z => ?_
  refine pair_induction z (isClosed_eq (by fun_prop) (by fun_prop)) (h x y) ?_
  intro u v hu hv
  rw [inner_add_right, inner_add_right, hu, hv]

theorem onPair_mul (f f' : E →L[ℂ] E) (g g' : F →L[ℂ] F) :
    onPair (f * f') (g * g') = onPair f g * onPair f' g' := by
  apply ext_pair
  intro x y
  simp only [pair_apply, mul_apply_eq_comp]

theorem onPair_sum {I J : Type*} [Fintype I] [Fintype J] (f : I → E →L[ℂ] E)
    (g : J → F →L[ℂ] F) (hf : ∑ i, f i = 1) (hg : ∑ j, g j = 1) :
    ∑ i, ∑ j, onPair (f i) (g j) = 1 := by
  apply ext_inner_pair
  intro x y u v
  simp only [_root_.sum_apply, sum_inner, pair_apply, pair_inner, one_apply_eq_self]
  simp only [← mul_sum, ← sum_mul, ← sum_inner, ← _root_.sum_apply, hf, hg,
    one_apply_eq_self]

variable [CompleteSpace E] [CompleteSpace F]

theorem onPair_star (f : E →L[ℂ] E) (g : F →L[ℂ] F) :
    star (onPair f g) = onPair (star f) (star g) := by
  apply ext_inner_pair
  intro x y u v
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    pair_apply, pair_inner]

theorem onPair_positive {f : E →L[ℂ] E} {g : F →L[ℂ] F} (hf : f.IsPositive)
    (hg : g.IsPositive) : (onPair f g).IsPositive := by
  obtain ⟨u, hu, _, eu⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hf.isSelfAdjoint hf.spectrumRestricts
  obtain ⟨v, hv, _, ev⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hg.isSelfAdjoint hg.spectrumRestricts
  rw [← eu, ← ev, onPair_mul]
  apply ContinuousLinearMap.nonneg_iff_isPositive.mp
  have h := star_mul_self_nonneg (onPair u v)
  rwa [onPair_star, hu.star_eq, hv.star_eq] at h

end HilbertProduct

end ParRep
