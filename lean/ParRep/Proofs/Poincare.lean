-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.HGRBasic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The two-projections Poincaré inequality (Lemma 5.1, Proposition 5.2(2))

For a finite law `ν` on `X × Y` with `σ₂(ν) < 1` and `f : X → Y → E` (`E` a complex inner product
space):

* `lem_5_1_poincare_proof`: `Var_ν(f) ≤ (1 - σ₂)⁻¹ (‖f - P_Y f‖² + ‖f - P_X f‖²)` (5.2);
* `lem_5_1_poincare_any_proof`: the same with any `g(y)`, `h(x)` in place of `P_Y f`, `P_X f` (5.3);
* `prop_5_2_2_sharp_proof`: equality for `f = (u(x) + v(y)) e` with `(u, v)` attaining `σ₂`.

Proof (as in the paper): center `f`; put `a = P_Y f̃`, `b = P_X f̃`. The vector-valued correlation
`Re ⟨a, b⟩` is reduced to the scalar HGR bound through an orthonormal basis of the finite-dimensional
span of the values of `a` and `b`, using real and imaginary parts (`poinc_vec_hgr`). Then
`‖a‖² + ‖b‖² = Re ⟨f̃, a + b⟩` and `‖a + b‖² ≤ (1 + σ₂)(‖a‖² + ‖b‖²)` give
`‖a‖² + ‖b‖² ≤ (1 + σ₂) ‖f̃‖²`, and Pythagoras gives `‖f - P_Y f‖² = ‖f̃‖² - ‖a‖²` (and likewise
for `X`). Points `y` with `ν_Y(y) = 0` carry no mass and are handled by `ν(x, y) = 0`.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace ComplexConjugate

namespace ParRep

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ## Inner-product algebra with real weights -/

omit [Fintype X] [Fintype Y] in
theorem poinc_re_inner_smul_left (r : ℝ) (u w : E) :
    (⟪((r : ℝ) : ℂ) • u, w⟫_ℂ).re = r * (⟪u, w⟫_ℂ).re := by
  rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

omit [Fintype X] [Fintype Y] in
theorem poinc_re_inner_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → E) (w : E) :
    (⟪∑ i ∈ s, ((c i : ℝ) : ℂ) • u i, w⟫_ℂ).re = ∑ i ∈ s, c i * (⟪u i, w⟫_ℂ).re := by
  rw [sum_inner, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => poinc_re_inner_smul_left _ _ _

omit [Fintype X] [Fintype Y] in
theorem poinc_inner_sum_smul_right {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : E) (u : ι → E) :
    ⟪v, ∑ i ∈ s, ((c i : ℝ) : ℂ) • u i⟫_ℂ = ∑ i ∈ s, ((c i : ℝ) : ℂ) * ⟪v, u i⟫_ℂ := by
  rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ => inner_smul_right _ _ _

omit [Fintype X] [Fintype Y] in
theorem poinc_norm_add_sq (u w : E) :
    ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + 2 * (⟪u, w⟫_ℂ).re + ‖w‖ ^ 2 :=
  norm_add_sq (𝕜 := ℂ) u w

omit [Fintype X] [Fintype Y] in
theorem poinc_norm_sub_sq (u w : E) :
    ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪u, w⟫_ℂ).re + ‖w‖ ^ 2 :=
  norm_sub_sq (𝕜 := ℂ) u w

omit [Fintype X] [Fintype Y] in
theorem poinc_re_inner_self (u : E) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) u

omit [Fintype X] [Fintype Y] in
theorem poinc_norm_ofReal_smul_sq (c : ℝ) (e : E) :
    ‖((c : ℝ) : ℂ) • e‖ ^ 2 = c ^ 2 * ‖e‖ ^ 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

omit [Fintype X] [Fintype Y] in
/-- `2 t (Re⟨u, p⟩ + Re⟨u, q⟩) ≤ t² ‖u‖² + ‖p + q‖²`, from `‖t u - (p + q)‖² ≥ 0`. -/
theorem poinc_pt (t : ℝ) (u p q : E) :
    2 * t * ((⟪u, p⟫_ℂ).re + (⟪u, q⟫_ℂ).re) ≤
      t ^ 2 * ‖u‖ ^ 2 + (‖p‖ ^ 2 + 2 * (⟪p, q⟫_ℂ).re + ‖q‖ ^ 2) := by
  have h0 := sq_nonneg ‖((t : ℝ) : ℂ) • u - (p + q)‖
  rw [poinc_norm_sub_sq, poinc_norm_add_sq, poinc_re_inner_smul_left, inner_add_right,
    Complex.add_re, poinc_norm_ofReal_smul_sq] at h0
  linarith

/-! ## Conditional expectations -/

omit [Fintype Y] in
theorem poinc_margY_smul_condExpY {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (f : X → Y → E)
    (y : Y) : ((margY ν y : ℝ) : ℂ) • condExpY ν f y = ∑ x, ((ν x y : ℝ) : ℂ) • f x y := by
  by_cases hy : margY ν y = 0
  · have hz : ∀ x, ν x y = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hν0 x y).1 hy x (Finset.mem_univ x)
    simp [hy, hz]
  · rw [condExpY, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    field_simp

omit [Fintype X] in
theorem poinc_margX_smul_condExpX {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (f : X → Y → E)
    (x : X) : ((margX ν x : ℝ) : ℂ) • condExpX ν f x = ∑ y, ((ν x y : ℝ) : ℂ) • f x y := by
  by_cases hx : margX ν x = 0
  · have hz : ∀ y, ν x y = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hν0 x y).1 hx y (Finset.mem_univ y)
    simp [hx, hz]
  · rw [condExpX, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    field_simp

omit [Fintype Y] in
/-- `∑_x ν(x, y) (f(x, y) - (P_Y f)(y)) = 0` for every `y`. -/
theorem poinc_sum_smul_sub_condExpY {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y)
    (f : X → Y → E) (y : Y) :
    ∑ x, ((ν x y : ℝ) : ℂ) • (f x y - condExpY ν f y) = 0 := by
  simp only [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum,
    ← poinc_margY_smul_condExpY hν0 f y]
  exact sub_self _

omit [Fintype X] in
/-- `∑_y ν(x, y) (f(x, y) - (P_X f)(x)) = 0` for every `x`. -/
theorem poinc_sum_smul_sub_condExpX {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y)
    (f : X → Y → E) (x : X) :
    ∑ y, ((ν x y : ℝ) : ℂ) • (f x y - condExpX ν f x) = 0 := by
  simp only [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum,
    ← poinc_margX_smul_condExpX hν0 f x]
  exact sub_self _

/-- Pythagoras for `P_Y`: `‖f - g‖² = ‖f - P_Y f‖² + ‖P_Y f - g‖²` for every function `g` of `y`. -/
theorem poinc_pythag_Y {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (f : X → Y → E) (g : Y → E) :
    ∑ x, ∑ y, ν x y * ‖f x y - g y‖ ^ 2 =
      ∑ x, ∑ y, ν x y * ‖f x y - condExpY ν f y‖ ^ 2 +
        ∑ x, ∑ y, ν x y * ‖condExpY ν f y - g y‖ ^ 2 := by
  have hpt : ∀ x y, ν x y * ‖f x y - g y‖ ^ 2 =
      ν x y * ‖f x y - condExpY ν f y‖ ^ 2 +
        2 * (ν x y * (⟪f x y - condExpY ν f y, condExpY ν f y - g y⟫_ℂ).re) +
        ν x y * ‖condExpY ν f y - g y‖ ^ 2 := by
    intro x y
    have hsplit : f x y - g y = (f x y - condExpY ν f y) + (condExpY ν f y - g y) := by abel
    rw [hsplit, poinc_norm_add_sq]
    ring
  have hcross : ∑ x, ∑ y, ν x y * (⟪f x y - condExpY ν f y, condExpY ν f y - g y⟫_ℂ).re = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    have h := poinc_re_inner_sum_left Finset.univ (fun x => ν x y)
      (fun x => f x y - condExpY ν f y) (condExpY ν f y - g y)
    rw [poinc_sum_smul_sub_condExpY hν0 f y, inner_zero_left, Complex.zero_re] at h
    exact h.symm
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hcross]

/-- Pythagoras for `P_X`: `‖f - h‖² = ‖f - P_X f‖² + ‖P_X f - h‖²` for every function `h` of `x`. -/
theorem poinc_pythag_X {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (f : X → Y → E) (h : X → E) :
    ∑ x, ∑ y, ν x y * ‖f x y - h x‖ ^ 2 =
      ∑ x, ∑ y, ν x y * ‖f x y - condExpX ν f x‖ ^ 2 +
        ∑ x, ∑ y, ν x y * ‖condExpX ν f x - h x‖ ^ 2 := by
  have hpt : ∀ x y, ν x y * ‖f x y - h x‖ ^ 2 =
      ν x y * ‖f x y - condExpX ν f x‖ ^ 2 +
        2 * (ν x y * (⟪f x y - condExpX ν f x, condExpX ν f x - h x⟫_ℂ).re) +
        ν x y * ‖condExpX ν f x - h x‖ ^ 2 := by
    intro x y
    have hsplit : f x y - h x = (f x y - condExpX ν f x) + (condExpX ν f x - h x) := by abel
    rw [hsplit, poinc_norm_add_sq]
    ring
  have hcross : ∑ x, ∑ y, ν x y * (⟪f x y - condExpX ν f x, condExpX ν f x - h x⟫_ℂ).re = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hh := poinc_re_inner_sum_left Finset.univ (fun y => ν x y)
      (fun y => f x y - condExpX ν f x) (condExpX ν f x - h x)
    rw [poinc_sum_smul_sub_condExpX hν0 f x, inner_zero_left, Complex.zero_re] at hh
    exact hh.symm
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hcross]

/-- `P_Y` is best approximation: `‖f - P_Y f‖² ≤ ‖f - g‖²`. -/
theorem poinc_condExpY_le {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (f : X → Y → E) (g : Y → E) :
    ∑ x, ∑ y, ν x y * ‖f x y - condExpY ν f y‖ ^ 2 ≤ ∑ x, ∑ y, ν x y * ‖f x y - g y‖ ^ 2 := by
  rw [poinc_pythag_Y hν0 f g]
  have : 0 ≤ ∑ x, ∑ y, ν x y * ‖condExpY ν f y - g y‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hν0 x y) (sq_nonneg _)
  linarith

/-- `P_X` is best approximation: `‖f - P_X f‖² ≤ ‖f - h‖²`. -/
theorem poinc_condExpX_le {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (f : X → Y → E) (h : X → E) :
    ∑ x, ∑ y, ν x y * ‖f x y - condExpX ν f x‖ ^ 2 ≤ ∑ x, ∑ y, ν x y * ‖f x y - h x‖ ^ 2 := by
  rw [poinc_pythag_X hν0 f h]
  have : 0 ≤ ∑ x, ∑ y, ν x y * ‖condExpX ν f x - h x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hν0 x y) (sq_nonneg _)
  linarith

omit [Fintype Y] in
/-- On a `y` of positive mass, `P_Y (f - m) = P_Y f - m` for a constant vector `m`. -/
theorem poinc_condExpY_sub_const {ν : X → Y → ℝ} (f : X → Y → E) (m : E) {y : Y}
    (hy : margY ν y ≠ 0) : condExpY ν (fun x y => f x y - m) y = condExpY ν f y - m := by
  have h1 : ∑ x', ν x' y / margY ν y = 1 := by
    rw [← Finset.sum_div]
    exact div_self hy
  simp only [condExpY, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [← Complex.ofReal_sum, h1, Complex.ofReal_one, one_smul]

omit [Fintype X] in
/-- On an `x` of positive mass, `P_X (f - m) = P_X f - m` for a constant vector `m`. -/
theorem poinc_condExpX_sub_const {ν : X → Y → ℝ} (f : X → Y → E) (m : E) {x : X}
    (hx : margX ν x ≠ 0) : condExpX ν (fun x y => f x y - m) x = condExpX ν f x - m := by
  have h1 : ∑ y', ν x y' / margX ν x = 1 := by
    rw [← Finset.sum_div]
    exact div_self hx
  simp only [condExpX, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [← Complex.ofReal_sum, h1, Complex.ofReal_one, one_smul]

/-! ## The vector-valued HGR bound -/

/-- Parseval on the finite-dimensional span of finitely many vectors. -/
theorem poinc_parseval {K : Submodule ℂ E} [FiniteDimensional ℂ K] {v w : E} (hv : v ∈ K)
    (hw : w ∈ K) :
    ⟪v, w⟫_ℂ = ∑ i, conj ⟪((stdOrthonormalBasis ℂ K i : K) : E), v⟫_ℂ *
      ⟪((stdOrthonormalBasis ℂ K i : K) : E), w⟫_ℂ := by
  have h := (stdOrthonormalBasis ℂ K).sum_inner_mul_inner ⟨v, hv⟩ ⟨w, hw⟩
  simp only [Submodule.coe_inner] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_conj_symm]

/-- The vector-valued HGR bound: for `a` (a function of `y`) and `b` (a function of `x`) of mean zero
under the marginals of `ν`, `∑ ν Re⟨a(y), b(x)⟩ ≤ σ₂(ν)/2 · (∑ ν_X ‖b‖² + ∑ ν_Y ‖a‖²)`. -/
theorem poinc_vec_hgr {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (a : Y → E) (b : X → E)
    (ha : ∑ y, ((margY ν y : ℝ) : ℂ) • a y = 0) (hb : ∑ x, ((margX ν x : ℝ) : ℂ) • b x = 0) :
    ∑ x, ∑ y, ν x y * (⟪a y, b x⟫_ℂ).re ≤
      hgr ν / 2 * (∑ x, margX ν x * ‖b x‖ ^ 2 + ∑ y, margY ν y * ‖a y‖ ^ 2) := by
  classical
  let K : Submodule ℂ E := Submodule.span ℂ (Set.range a ∪ Set.range b)
  have : FiniteDimensional ℂ K :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range a).union (Set.finite_range b))
  have haK : ∀ y, a y ∈ K := fun y => Submodule.subset_span (Or.inl ⟨y, rfl⟩)
  have hbK : ∀ x, b x ∈ K := fun x => Submodule.subset_span (Or.inr ⟨x, rfl⟩)
  set ee : Fin (Module.finrank ℂ K) → E := fun i => ((stdOrthonormalBasis ℂ K i : K) : E)
    with hee
  -- real and imaginary coordinates
  set pr : Fin (Module.finrank ℂ K) → Y → ℝ := fun i y => (⟪ee i, a y⟫_ℂ).re with hpr
  set pim : Fin (Module.finrank ℂ K) → Y → ℝ := fun i y => (⟪ee i, a y⟫_ℂ).im with hpim
  set qr : Fin (Module.finrank ℂ K) → X → ℝ := fun i x => (⟪ee i, b x⟫_ℂ).re with hqr
  set qim : Fin (Module.finrank ℂ K) → X → ℝ := fun i x => (⟪ee i, b x⟫_ℂ).im with hqim
  have hF1 : ∀ x y, (⟪a y, b x⟫_ℂ).re = ∑ i, (qr i x * pr i y + qim i x * pim i y) := by
    intro x y
    rw [poinc_parseval (haK y) (hbK x), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hpr, hpim, hqr, hqim, hee, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hF2 : ∀ y, ‖a y‖ ^ 2 = ∑ i, (pr i y ^ 2 + pim i y ^ 2) := by
    intro y
    rw [← poinc_re_inner_self, poinc_parseval (haK y) (haK y), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hpr, hpim, hee, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hF3 : ∀ x, ‖b x‖ ^ 2 = ∑ i, (qr i x ^ 2 + qim i x ^ 2) := by
    intro x
    rw [← poinc_re_inner_self, poinc_parseval (hbK x) (hbK x), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hqr, hqim, hee, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  -- mean-zero coordinates
  have hcoordY : ∀ i, ∑ y, ((margY ν y : ℝ) : ℂ) * ⟪ee i, a y⟫_ℂ = 0 := by
    intro i
    rw [← poinc_inner_sum_smul_right, ha, inner_zero_right]
  have hcoordX : ∀ i, ∑ x, ((margX ν x : ℝ) : ℂ) * ⟪ee i, b x⟫_ℂ = 0 := by
    intro i
    rw [← poinc_inner_sum_smul_right, hb, inner_zero_right]
  have hpr0 : ∀ i, ∑ y, margY ν y * pr i y = 0 := by
    intro i
    have h := congrArg Complex.re (hcoordY i)
    rw [Complex.re_sum, Complex.zero_re] at h
    simpa only [Complex.re_ofReal_mul] using h
  have hpim0 : ∀ i, ∑ y, margY ν y * pim i y = 0 := by
    intro i
    have h := congrArg Complex.im (hcoordY i)
    rw [Complex.im_sum, Complex.zero_im] at h
    simpa only [Complex.im_ofReal_mul] using h
  have hqr0 : ∀ i, ∑ x, margX ν x * qr i x = 0 := by
    intro i
    have h := congrArg Complex.re (hcoordX i)
    rw [Complex.re_sum, Complex.zero_re] at h
    simpa only [Complex.re_ofReal_mul] using h
  have hqim0 : ∀ i, ∑ x, margX ν x * qim i x = 0 := by
    intro i
    have h := congrArg Complex.im (hcoordX i)
    rw [Complex.im_sum, Complex.zero_im] at h
    simpa only [Complex.im_ofReal_mul] using h
  -- the bound
  have hL : ∑ x, ∑ y, ν x y * (⟪a y, b x⟫_ℂ).re =
      ∑ i, (∑ x, ∑ y, ν x y * qr i x * pr i y + ∑ x, ∑ y, ν x y * qim i x * pim i y) := by
    calc ∑ x, ∑ y, ν x y * (⟪a y, b x⟫_ℂ).re
        = ∑ x, ∑ y, ∑ i, (ν x y * qr i x * pr i y + ν x y * qim i x * pim i y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hF1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ x, ∑ i, ∑ y, (ν x y * qr i x * pr i y + ν x y * qim i x * pim i y) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ y, (ν x y * qr i x * pr i y + ν x y * qim i x * pim i y) :=
          Finset.sum_comm
      _ = ∑ i, (∑ x, ∑ y, ν x y * qr i x * pr i y + ∑ x, ∑ y, ν x y * qim i x * pim i y) := by
          simp only [Finset.sum_add_distrib]
  have hBsum : ∑ x, margX ν x * ‖b x‖ ^ 2 =
      ∑ i, ∑ x, margX ν x * qr i x ^ 2 + ∑ i, ∑ x, margX ν x * qim i x ^ 2 := by
    simp_rw [hF3, Finset.mul_sum, mul_add]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib]
  have hAsum : ∑ y, margY ν y * ‖a y‖ ^ 2 =
      ∑ i, ∑ y, margY ν y * pr i y ^ 2 + ∑ i, ∑ y, margY ν y * pim i y ^ 2 := by
    simp_rw [hF2, Finset.mul_sum, mul_add]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib]
  have hstep : ∑ i, (∑ x, ∑ y, ν x y * qr i x * pr i y + ∑ x, ∑ y, ν x y * qim i x * pim i y) ≤
      ∑ i, (hgr ν / 2 * (∑ x, margX ν x * qr i x ^ 2 + ∑ y, margY ν y * pr i y ^ 2) +
        hgr ν / 2 * (∑ x, margX ν x * qim i x ^ 2 + ∑ y, margY ν y * pim i y ^ 2)) :=
    Finset.sum_le_sum fun i _ =>
      add_le_add (hgrb_scalar_bound hν0 (qr i) (pr i) (hqr0 i) (hpr0 i))
        (hgrb_scalar_bound hν0 (qim i) (pim i) (hqim0 i) (hpim0 i))
  rw [hL, hBsum, hAsum]
  refine hstep.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-! ## Lemma 5.1 -/

/-- Lemma 5.1 for a function of `ν`-mean zero. -/
theorem poinc_centered {ν : X → Y → ℝ} (hν0 : ∀ x y, 0 ≤ ν x y) (hσ : hgr ν < 1)
    (f : X → Y → E) (hf : ∑ x, ∑ y, ((ν x y : ℝ) : ℂ) • f x y = 0) :
    ∑ x, ∑ y, ν x y * ‖f x y‖ ^ 2 ≤
      (1 / (1 - hgr ν)) *
        (∑ x, ∑ y, ν x y * ‖f x y - condExpY ν f y‖ ^ 2 +
          ∑ x, ∑ y, ν x y * ‖f x y - condExpX ν f x‖ ^ 2) := by
  set σ := hgr ν with hσdef
  have hσ0 : 0 ≤ σ := hgr_nonneg hν0
  set a : Y → E := condExpY ν f with hadef
  set b : X → E := condExpX ν f with hbdef
  have ha : ∑ y, ((margY ν y : ℝ) : ℂ) • a y = 0 := by
    simp only [hadef, poinc_margY_smul_condExpY hν0]
    rw [Finset.sum_comm]
    exact hf
  have hb : ∑ x, ((margX ν x : ℝ) : ℂ) • b x = 0 := by
    simp only [hbdef, poinc_margX_smul_condExpX hν0]
    exact hf
  -- the four quadratic quantities
  have hfa : ∑ x, ∑ y, ν x y * (⟪f x y, a y⟫_ℂ).re = ∑ y, margY ν y * ‖a y‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h := poinc_re_inner_sum_left Finset.univ (fun x => ν x y) (fun x => f x y) (a y)
    rw [← poinc_margY_smul_condExpY hν0 f y, poinc_re_inner_smul_left, poinc_re_inner_self] at h
    exact h.symm
  have hfb : ∑ x, ∑ y, ν x y * (⟪f x y, b x⟫_ℂ).re = ∑ x, margX ν x * ‖b x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have h := poinc_re_inner_sum_left Finset.univ (fun y => ν x y) (fun y => f x y) (b x)
    rw [← poinc_margX_smul_condExpX hν0 f x, poinc_re_inner_smul_left, poinc_re_inner_self] at h
    exact h.symm
  have haa : ∑ x, ∑ y, ν x y * ‖a y‖ ^ 2 = ∑ y, margY ν y * ‖a y‖ ^ 2 :=
    hgrb_sum_Y ν (fun y => ‖a y‖ ^ 2)
  have hbb : ∑ x, ∑ y, ν x y * ‖b x‖ ^ 2 = ∑ x, margX ν x * ‖b x‖ ^ 2 :=
    hgrb_sum_X ν (fun x => ‖b x‖ ^ 2)
  have hC := poinc_vec_hgr hν0 a b ha hb
  -- the residuals
  have hY : ∑ x, ∑ y, ν x y * ‖f x y - a y‖ ^ 2 =
      ∑ x, ∑ y, ν x y * ‖f x y‖ ^ 2 - 2 * ∑ x, ∑ y, ν x y * (⟪f x y, a y⟫_ℂ).re +
        ∑ x, ∑ y, ν x y * ‖a y‖ ^ 2 := by
    simp only [poinc_norm_sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have hX : ∑ x, ∑ y, ν x y * ‖f x y - b x‖ ^ 2 =
      ∑ x, ∑ y, ν x y * ‖f x y‖ ^ 2 - 2 * ∑ x, ∑ y, ν x y * (⟪f x y, b x⟫_ℂ).re +
        ∑ x, ∑ y, ν x y * ‖b x‖ ^ 2 := by
    simp only [poinc_norm_sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  -- the key quadratic inequality with `t = 1 + σ`
  have hsum : ∑ x, ∑ y, (2 * (1 + σ) * (ν x y * (⟪f x y, a y⟫_ℂ).re) +
        2 * (1 + σ) * (ν x y * (⟪f x y, b x⟫_ℂ).re)) ≤
      ∑ x, ∑ y, ((1 + σ) ^ 2 * (ν x y * ‖f x y‖ ^ 2) + ν x y * ‖a y‖ ^ 2 +
        2 * (ν x y * (⟪a y, b x⟫_ℂ).re) + ν x y * ‖b x‖ ^ 2) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have h := mul_le_mul_of_nonneg_left (poinc_pt (1 + σ) (f x y) (a y) (b x)) (hν0 x y)
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hY, hX, hfa, hfb, haa, hbb] at *
  generalize hV : ∑ x, ∑ y, ν x y * ‖f x y‖ ^ 2 = V at *
  generalize hA : ∑ y, margY ν y * ‖a y‖ ^ 2 = A at *
  generalize hB : ∑ x, margX ν x * ‖b x‖ ^ 2 = B at *
  generalize hCC : ∑ x, ∑ y, ν x y * (⟪a y, b x⟫_ℂ).re = C at *
  have h1 : (1 + σ) * (A + B) ≤ (1 + σ) * ((1 + σ) * V) := by nlinarith
  have h2 : A + B ≤ (1 + σ) * V := le_of_mul_le_mul_left h1 (by linarith)
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
  nlinarith

/-- Lemma 5.1, inequality (5.2). -/
theorem lem_5_1_poincare_proof {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ν : X → Y → ℝ) (hν0 : ∀ x y, 0 ≤ ν x y) (hν1 : ∑ x, ∑ y, ν x y = 1) (hσ : hgr ν < 1)
    (f : X → Y → E) :
    ∑ x, ∑ y, ν x y * ‖f x y - meanVec ν f‖ ^ 2 ≤
      (1 / (1 - hgr ν)) *
        (∑ x, ∑ y, ν x y * ‖f x y - condExpY ν f y‖ ^ 2 +
          ∑ x, ∑ y, ν x y * ‖f x y - condExpX ν f x‖ ^ 2) := by
  have hft : ∑ x, ∑ y, ((ν x y : ℝ) : ℂ) • (f x y - meanVec ν f) = 0 := by
    have h1 : ∑ x, ∑ y, ((ν x y : ℝ) : ℂ) = 1 := by exact_mod_cast hν1
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [h1, one_smul]
    exact sub_self _
  have h := poinc_centered hν0 hσ (fun x y => f x y - meanVec ν f) hft
  have hRY : ∑ x, ∑ y, ν x y * ‖f x y - condExpY ν f y‖ ^ 2 =
      ∑ x, ∑ y, ν x y *
        ‖(f x y - meanVec ν f) - condExpY ν (fun x y => f x y - meanVec ν f) y‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rcases (hν0 x y).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hy : margY ν y ≠ 0 := (hpos.trans_le (hgrb_le_margY hν0 x y)).ne'
      rw [poinc_condExpY_sub_const f (meanVec ν f) hy, sub_sub_sub_cancel_right]
  have hRX : ∑ x, ∑ y, ν x y * ‖f x y - condExpX ν f x‖ ^ 2 =
      ∑ x, ∑ y, ν x y *
        ‖(f x y - meanVec ν f) - condExpX ν (fun x y => f x y - meanVec ν f) x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rcases (hν0 x y).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hx : margX ν x ≠ 0 := (hpos.trans_le (hgrb_le_margX hν0 x y)).ne'
      rw [poinc_condExpX_sub_const f (meanVec ν f) hx, sub_sub_sub_cancel_right]
  rw [hRY, hRX]
  exact h

/-- Lemma 5.1, inequality (5.3). -/
theorem lem_5_1_poincare_any_proof {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ν : X → Y → ℝ) (hν0 : ∀ x y, 0 ≤ ν x y) (hν1 : ∑ x, ∑ y, ν x y = 1) (hσ : hgr ν < 1)
    (f : X → Y → E) (g : Y → E) (h : X → E) :
    ∑ x, ∑ y, ν x y * ‖f x y - meanVec ν f‖ ^ 2 ≤
      (1 / (1 - hgr ν)) *
        (∑ x, ∑ y, ν x y * ‖f x y - g y‖ ^ 2 + ∑ x, ∑ y, ν x y * ‖f x y - h x‖ ^ 2) := by
  refine (lem_5_1_poincare_proof ν hν0 hν1 hσ f).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.2 (sub_pos.2 hσ).le)
  exact add_le_add (poinc_condExpY_le hν0 f g) (poinc_condExpX_le hν0 f h)

/-! ## Proposition 5.2(2): sharpness -/

/-- Proposition 5.2(2) for a function `F` given pointwise by `F(x, y) = (u(x) + v(y)) e`. -/
theorem poinc_sharp_aux (ν : X → Y → ℝ) (hν0 : ∀ x y, 0 ≤ ν x y) (hν1 : ∑ x, ∑ y, ν x y = 1)
    (hσ : hgr ν < 1) (u : X → ℝ) (v : Y → ℝ) (hu0 : ∑ x, margX ν x * u x = 0)
    (hv0 : ∑ y, margY ν y * v y = 0) (hu1 : ∑ x, margX ν x * u x ^ 2 = 1)
    (hv1 : ∑ y, margY ν y * v y ^ 2 = 1) (huv : ∑ x, ∑ y, ν x y * u x * v y = hgr ν) (e : E)
    (he : ‖e‖ = 1) (F : X → Y → E) (hF : ∀ x y, F x y = ((u x + v y : ℝ) : ℂ) • e) :
    ∑ x, ∑ y, ν x y * ‖F x y - meanVec ν F‖ ^ 2 =
      (1 / (1 - hgr ν)) *
        (∑ x, ∑ y, ν x y * ‖F x y - condExpY ν F y‖ ^ 2 +
          ∑ x, ∑ y, ν x y * ‖F x y - condExpX ν F x‖ ^ 2) := by
  set σ := hgr ν with hσdef
  have hpos : 0 < 1 - σ := sub_pos.2 hσ
  have hnorm : ∀ c : ℝ, ‖((c : ℝ) : ℂ) • e‖ ^ 2 = c ^ 2 := fun c => by
    rw [poinc_norm_ofReal_smul_sq, he, one_pow, mul_one]
  -- the mean vector vanishes
  have hsum0 : ∑ x, ∑ y, ν x y * (u x + v y) = 0 := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hgrb_sum_X ν u, hgrb_sum_Y ν v, hu0, hv0, add_zero]
  have hm : meanVec ν F = 0 := by
    simp only [meanVec, hF, smul_smul, ← Complex.ofReal_mul, ← Finset.sum_smul,
      ← Complex.ofReal_sum]
    rw [hsum0, Complex.ofReal_zero, zero_smul]
  -- the variance is `2 (1 + σ)`
  have hV : ∑ x, ∑ y, ν x y * ‖F x y - meanVec ν F‖ ^ 2 = 2 * (1 + σ) := by
    simp only [hm, sub_zero, hF, hnorm]
    have : ∀ x y, ν x y * (u x + v y) ^ 2 =
        ν x y * u x ^ 2 + 2 * (ν x y * u x * v y) + ν x y * v y ^ 2 := fun x y => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hgrb_sum_X ν (fun x => u x ^ 2), hgrb_sum_Y ν (fun y => v y ^ 2), hu1, hv1, huv]
    ring
  -- the two residuals are each at most `1 - σ²`
  have hRY : ∑ x, ∑ y, ν x y * ‖F x y - condExpY ν F y‖ ^ 2 ≤ 1 - σ ^ 2 := by
    refine (poinc_condExpY_le hν0 F (fun y => (((1 + σ) * v y : ℝ) : ℂ) • e)).trans (le_of_eq ?_)
    have hpt : ∀ x y, ν x y * ‖F x y - (((1 + σ) * v y : ℝ) : ℂ) • e‖ ^ 2 =
        ν x y * u x ^ 2 - 2 * σ * (ν x y * u x * v y) + σ ^ 2 * (ν x y * v y ^ 2) :=
      fun x y => by
        rw [hF, ← sub_smul, ← Complex.ofReal_sub, hnorm]
        ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hgrb_sum_X ν (fun x => u x ^ 2), hgrb_sum_Y ν (fun y => v y ^ 2), hu1, hv1, huv]
    ring
  have hRX : ∑ x, ∑ y, ν x y * ‖F x y - condExpX ν F x‖ ^ 2 ≤ 1 - σ ^ 2 := by
    refine (poinc_condExpX_le hν0 F (fun x => (((1 + σ) * u x : ℝ) : ℂ) • e)).trans (le_of_eq ?_)
    have hpt : ∀ x y, ν x y * ‖F x y - (((1 + σ) * u x : ℝ) : ℂ) • e‖ ^ 2 =
        ν x y * v y ^ 2 - 2 * σ * (ν x y * u x * v y) + σ ^ 2 * (ν x y * u x ^ 2) :=
      fun x y => by
        rw [hF, ← sub_smul, ← Complex.ofReal_sub, hnorm]
        ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hgrb_sum_X ν (fun x => u x ^ 2), hgrb_sum_Y ν (fun y => v y ^ 2), hu1, hv1, huv]
    ring
  -- Lemma 5.1 gives the reverse inequality
  have hP := lem_5_1_poincare_proof ν hν0 hν1 hσ F
  rw [hV] at hP ⊢
  generalize hR1 : ∑ x, ∑ y, ν x y * ‖F x y - condExpY ν F y‖ ^ 2 = R1 at *
  generalize hR2 : ∑ x, ∑ y, ν x y * ‖F x y - condExpX ν F x‖ ^ 2 = R2 at *
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hpos] at hP
  have hR : R1 + R2 = 2 * (1 + σ) * (1 - σ) := by nlinarith
  rw [hR, one_div, ← div_eq_inv_mul, mul_div_assoc, div_self hpos.ne', mul_one]

/-- Proposition 5.2(2), finite case: equality in (5.2) for `f(x, y) = (u(x) + v(y)) e`. -/
theorem prop_5_2_2_sharp_proof {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ν : X → Y → ℝ) (hν0 : ∀ x y, 0 ≤ ν x y) (hν1 : ∑ x, ∑ y, ν x y = 1) (hσ : hgr ν < 1)
    (u : X → ℝ) (v : Y → ℝ) (hu0 : ∑ x, margX ν x * u x = 0) (hv0 : ∑ y, margY ν y * v y = 0)
    (hu1 : ∑ x, margX ν x * u x ^ 2 = 1) (hv1 : ∑ y, margY ν y * v y ^ 2 = 1)
    (huv : ∑ x, ∑ y, ν x y * u x * v y = hgr ν) (e : E) (he : ‖e‖ = 1) :
    ∑ x, ∑ y, ν x y * ‖((u x + v y : ℝ) : ℂ) • e - meanVec ν (fun x y => ((u x + v y : ℝ) : ℂ) • e)‖ ^ 2 =
      (1 / (1 - hgr ν)) *
        (∑ x, ∑ y, ν x y *
            ‖((u x + v y : ℝ) : ℂ) • e - condExpY ν (fun x y => ((u x + v y : ℝ) : ℂ) • e) y‖ ^ 2 +
          ∑ x, ∑ y, ν x y *
            ‖((u x + v y : ℝ) : ℂ) • e - condExpX ν (fun x y => ((u x + v y : ℝ) : ℂ) • e) x‖ ^ 2) :=
  poinc_sharp_aux ν hν0 hν1 hσ u v hu0 hv0 hu1 hv1 huv e he
    (fun x y => ((u x + v y : ℝ) : ℂ) • e) fun _ _ => rfl

end ParRep
