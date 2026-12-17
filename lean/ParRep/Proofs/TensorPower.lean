-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.ProductStrategy
public import ParRep.Proofs.Blocks

/-! # Independent blocks of a commuting-operator strategy

We group the coordinates of a repeated game into blocks, tensor the
strategies and reindex every question, answer and indicator. The
block laws factor even when their probabilities vanish.
-/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


namespace Blocks

variable {k N : ℕ}

/-- View a strategy on N blocks as a strategy on N k coordinates. -/
def flatten (T : RepStrategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B) N H) :
    RepStrategy X Y A B (N*k) H where
  ψ := T.ψ
  norm_ψ := T.norm_ψ
  M x a := T.M (split N k X x) (split N k A a)
  N y b := T.N (split N k Y y) (split N k B b)
  M_pos _ _ := T.M_pos _ _
  N_pos _ _ := T.N_pos _ _
  M_sum x := ((split N k A).sum_comp (T.M (split N k X x))).trans (T.M_sum _)
  N_sum y := ((split N k B).sum_comp (T.N (split N k Y y))).trans (T.N_sum _)
  comm _ _ _ _ := T.comm _ _ _ _

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
theorem μ_split (G : Game X Y A B) (x : Fin (N*k) → X) (y : Fin (N*k) → Y) :
    G.μRep (N*k) x y = ∏ t, G.μRep k (split N k X x t) (split N k Y y t) := by
  unfold Game.μRep
  rw [← finProdFinEquiv.prod_comp (fun i => G.μ (x i) (y i)), Fintype.prod_prod_type]
  rfl

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
theorem win_split (G : Game X Y A B) (x : Fin (N*k) → X) (y : Fin (N*k) → Y)
    (a : Fin (N*k) → A) (b : Fin (N*k) → B) (ω : Fin (N*k) → Bool) :
    (if G.winVec x y a b = ω then (1 : ℝ) else 0) =
      ∏ t, if G.winVec (split N k X x t) (split N k Y y t)
        (split N k A a t) (split N k B b t) = split N k Bool ω t then (1 : ℝ) else 0 := by
  have he : (G.winVec x y a b = ω) ↔ ∀ t,
      G.winVec (split N k X x t) (split N k Y y t)
        (split N k A a t) (split N k B b t) = split N k Bool ω t :=
    ((split N k Bool).injective.eq_iff).symm.trans funext_iff
  simp only [Fintype.prod_ite_zero, prod_const_one, he]

theorem flatten_law (G : Game X Y A B) (S : RepStrategy X Y A B k H)
    {H' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (T : RepStrategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B) N H')
    (hp : ∀ x y a b, T.prob x y a b = ∏ i, S.prob (x i) (y i) (a i) (b i))
    (ω : Fin (N*k) → Bool) :
    winLaw G (flatten T) ω = ∏ t : Fin N, winLaw G S (split N k Bool ω t) := by
  unfold winLaw
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (split N k X) _ _ fun x => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (split N k Y) _ _ fun y => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (split N k A) _ _ fun a => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (split N k B) _ _ fun b => ?_
  have hv : (flatten T).prob x y a b = T.prob (split N k X x) (split N k Y y)
      (split N k A a) (split N k B b) := rfl
  rw [hv, hp, μ_split, win_split, ← prod_mul_distrib, ← prod_mul_distrib]

end Blocks

/-- The tensor-power construction in Lemma 2.3. Neither normalization of
the question weights nor nonemptiness of the answer sets is needed. -/
theorem tensor_power_law_proof (G : Game X Y A B) : TensorPowerLaw.{u} G := by
  intro k N H _ _ _ S _
  obtain ⟨H', _, _, _, T, hp⟩ := HilbertProduct.finite_power S N
  exact ⟨H', inferInstance, inferInstance, inferInstance, Blocks.flatten T,
    Blocks.flatten_law G S T hp⟩

end ParRep
