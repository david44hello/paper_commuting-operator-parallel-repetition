-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Definitions

Finite two-player one-round nonlocal games with a Boolean acceptance predicate, commuting-operator
strategies on complex Hilbert spaces, the commuting-operator value, the joint law of the coordinate
win indicators under a strategy for `k` parallel repetitions, the Hirschfeld–Gebelein–Rényi maximal
correlation, the support components of the question distribution, the spectral constant
`κ_μ^spec`, and the `α`-anchored game (Sections 1.2, 2.1, 2.3, 5.1, 6.1 and 6.3 of the paper).
-/

@[expose] public section

open scoped InnerProductSpace
open Finset

noncomputable section

namespace ParRep

universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-! ## Games (Section 2.1) -/

/-- A two-player one-round game `G = (X, Y, A, B, μ, V)` with finite question and answer sets,
question weights `μ` and Boolean acceptance predicate `V`. -/
structure Game (X Y A B : Type*) where
  /-- The question distribution `μ(x, y)`. -/
  μ : X → Y → ℝ
  /-- The acceptance predicate `V(x, y, a, b)`. -/
  V : X → Y → A → B → Bool

/-- `μ` is a probability distribution on `X × Y`. -/
def Game.IsProb (G : Game X Y A B) : Prop :=
  (∀ x y, 0 ≤ G.μ x y) ∧ ∑ x, ∑ y, G.μ x y = 1

/-- The answer alphabet product `d = |A| |B|`. -/
def answerCount (A B : Type*) [Fintype A] [Fintype B] : ℕ :=
  Fintype.card A * Fintype.card B

/-! ## Commuting-operator strategies (Section 2.1) -/

/-- A commuting-operator strategy on a complex Hilbert space `H`: a unit vector `ψ`, a POVM
`{M x a}_a` for every `x`, a POVM `{N y b}_b` for every `y`, and `[M x a, N y b] = 0`. -/
structure COStrategy (X Y A B : Type*) [Fintype A] [Fintype B] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The shared unit vector. -/
  ψ : H
  norm_ψ : ‖ψ‖ = 1
  /-- Alice's measurement operators. -/
  M : X → A → H →L[ℂ] H
  /-- Bob's measurement operators. -/
  N : Y → B → H →L[ℂ] H
  M_pos : ∀ x a, (M x a).IsPositive
  N_pos : ∀ y b, (N y b).IsPositive
  M_sum : ∀ x, ∑ a, M x a = 1
  N_sum : ∀ y, ∑ b, N y b = 1
  comm : ∀ x a y b, M x a * N y b = N y b * M x a

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The probability `⟨ψ, M x a N y b ψ⟩` of answers `(a, b)` on questions `(x, y)`. -/
def COStrategy.prob (S : COStrategy X Y A B H) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  (⟪S.ψ, S.M x a (S.N y b S.ψ)⟫_ℂ).re

/-- The winning probability `ω(G; S)` of a strategy. -/
def value (G : Game X Y A B) (S : COStrategy X Y A B H) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.V x y a b then 1 else 0) * S.prob x y a b

/-- The values of all commuting-operator strategies on complex Hilbert spaces in universe `u`. -/
def qcValues (G : Game X Y A B) : Set ℝ :=
  {r | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (S : COStrategy X Y A B H), value G S = r}

/-- The commuting-operator value `ω_qc(G)`: the supremum of `ω(G; S)` over all commuting-operator
strategies `S` on complex Hilbert spaces (of universe `u`). -/
def ωqc (G : Game X Y A B) : ℝ :=
  sSup (qcValues.{u} G)

/-! ## Parallel repetition (Sections 2.1 and 6.1) -/

/-- The question distribution `μ^{⊗k}` of `k` parallel repetitions. -/
def Game.μRep (G : Game X Y A B) (k : ℕ) (x : Fin k → X) (y : Fin k → Y) : ℝ :=
  ∏ i, G.μ (x i) (y i)

/-- The coordinate win indicators `(I_1, …, I_k)` of a transcript. -/
def Game.winVec (G : Game X Y A B) {k : ℕ} (x : Fin k → X) (y : Fin k → Y) (a : Fin k → A)
    (b : Fin k → B) : Fin k → Bool :=
  fun i => G.V (x i) (y i) (a i) (b i)

/-- A commuting-operator strategy for `k` parallel repetitions of a game with question sets `X`, `Y`
and answer sets `A`, `B`. -/
abbrev RepStrategy (X Y A B : Type*) [Fintype A] [Fintype B] (k : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  COStrategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B) H

/-- The joint law of the win indicators `(I_1, …, I_k)` under a strategy for `k` repetitions. -/
def winLaw (G : Game X Y A B) {k : ℕ} (S : RepStrategy X Y A B k H) (ω : Fin k → Bool) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b,
    G.μRep k x y * (if G.winVec x y a b = ω then 1 else 0) * S.prob x y a b

/-! ## Events of the win indicators (Section 6.1) -/

/-- The number of ones `W = ∑ I_i` of an indicator vector. -/
def wins {k : ℕ} (ω : Fin k → Bool) : ℕ :=
  (univ.filter fun i => ω i = true).card

/-- `Pr[W ≥ m]` under a law `P` of `(I_1, …, I_k)`. -/
def probAtLeast {k : ℕ} (P : (Fin k → Bool) → ℝ) (m : ℕ) : ℝ :=
  ∑ ω, if m ≤ wins ω then P ω else 0

/-- `p_C = Pr(E_C)`, where `E_C` is the event that every coordinate of `C` is won. -/
def probAll {k : ℕ} (P : (Fin k → Bool) → ℝ) (C : Finset (Fin k)) : ℝ :=
  ∑ ω, if ∀ j ∈ C, ω j = true then P ω else 0

/-- `Pr(I_i = 1 and E_C)`. -/
def probAllAnd {k : ℕ} (P : (Fin k → Bool) → ℝ) (C : Finset (Fin k)) (i : Fin k) : ℝ :=
  ∑ ω, if ω i = true ∧ ∀ j ∈ C, ω j = true then P ω else 0

/-- The average conditional win probability `s̄ = (1/(k-|C|)) ∑_{i ∉ C} Pr(I_i = 1 | E_C)`. -/
def condWinAvg {k : ℕ} (P : (Fin k → Bool) → ℝ) (C : Finset (Fin k)) : ℝ :=
  (∑ i ∈ Cᶜ, probAllAnd P C i / probAll P C) / ((k : ℝ) - C.card)

/-- The per-coordinate conditioning cost `τ(C) = (log(1/p_C) + |C| log d)/(k - |C|)`. -/
def condCost {k : ℕ} (d : ℕ) (P : (Fin k → Bool) → ℝ) (C : Finset (Fin k)) : ℝ :=
  (Real.log (1 / probAll P C) + C.card * Real.log d) / ((k : ℝ) - C.card)

/-- The value of the threshold game that runs `k` copies of `G` in parallel and accepts if and only if
`W_k ≥ m`: the supremum over strategies for `k` repetitions (on complex Hilbert spaces of universe
`u`) of `Pr[W_k ≥ m]` (Theorem 1.3). -/
def ωqcAtLeast (G : Game X Y A B) (k m : ℕ) : ℝ :=
  sSup {r | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (S : RepStrategy X Y A B k H), probAtLeast (winLaw G S) m = r}

/-- The all-wins value `ω_qc(G^{⊗k}) = sup Pr[W_k = k]`. -/
def ωqcRep (G : Game X Y A B) (k : ℕ) : ℝ :=
  ωqcAtLeast.{u} G k k

/-- Hoeffding's inequality [Hoe63] for `k` independent `Bernoulli(p)` indicators: for `t ≤ p`,
`Pr[W_k < t k] ≤ exp(-2 (p - t)² k)`. -/
def HoeffdingBernoulli : Prop :=
  ∀ (k : ℕ) (p t : ℝ), 0 ≤ p → p ≤ 1 → t ≤ p →
    (∑ ω : Fin k → Bool, if (wins ω : ℝ) < t * k then ∏ i, (if ω i then p else 1 - p) else 0) ≤
      Real.exp (-(2 * (p - t) ^ 2 * k))

/-! ## The paper's operator-algebraic steps, as statements

`ConditioningBound` states the conclusion of Proposition 5.3 and `ExposureBound` the output of
Section 4; the paper proves them with Bochner `L²` resolvent purification, spectral measures and
Douglas factorization. Theorems that use them take them as explicit hypotheses. `TensorPowerLaw`
states the construction of Lemma 2.3. -/

/-- The conclusion of Proposition 5.3 (mean-vector Pythagorean conditioning bound) for `G` with
value `v` and spectral constant `κ`: for every `k`, every strategy for `k` repetitions and every
proper `C ⊊ [k]` with `p_C > 0`, `s̄ ≤ v + √(τ/2) + 2√(κ τ)`. -/
def ConditioningBound (G : Game X Y A B) (v κ : ℝ) : Prop :=
  ∀ (k : ℕ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RepStrategy X Y A B k H) (C : Finset (Fin k)), C ≠ univ → 0 < probAll (winLaw G S) C →
    condWinAvg (winLaw G S) C ≤
      v + Real.sqrt (condCost (answerCount A B) (winLaw G S) C / 2) +
        2 * Real.sqrt (κ * condCost (answerCount A B) (winLaw G S) C)

/-- The accepting quadratic form `∑_{a,b} V(x, y, a, b) ⟨z, M_{x,a} N_{y,b} z⟩` of a commuting
measurement pair at a vector `z` (Section 4.1, the operators `W_{i,r,x,y}`). -/
def acceptMass (G : Game X Y A B) (T : COStrategy X Y A B H) (x : X) (y : Y) (z : H) : ℝ :=
  ∑ a, ∑ b, (if G.V x y a b then 1 else 0) * (⟪z, T.M x a (T.N y b z)⟫_ℂ).re

/-- The output of Section 4 (Lemmas 2.1, 3.2(1), 3.3, the identities of Section 4.1 and the mixed
exposure telescope of Lemma 4.1(2)) for `G`: for every `k`, every strategy for `k` copies and every
proper `C ⊊ [k]` with `p = p_C > 0` and `m = k - |C|`, there are a complex Hilbert space `K`, a
commuting-operator strategy `T` for one copy of `G` on `K` (the transported measurements), vectors
`f(x, y)`, `g(y)`, `h(x)` in `K` (the purified vectors `Ψ_{i,r,x,y}`, `Ψ_{i,r,y}`, `Ψ_{i,r,x}` of all
untested coordinates `i` and transcripts `r`, in an orthogonal sum with weights `w_i(r)/m`) and a
sublaw `Q ≤ μ^{⊗k}` of mass `p` (the questions jointly with the tested event `E_C`) such that the
squared norms of `f` give the average untested-coordinate question law under `Q`, the accepting
form gives `p s̄`, and the two exposure errors together are at most `2 p τ`. -/
def ExposureBound (G : Game X Y A B) : Prop :=
  ∀ (k : ℕ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RepStrategy X Y A B k H) (C : Finset (Fin k)), C ≠ univ → 0 < probAll (winLaw G S) C →
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (T : COStrategy X Y A B K) (f : X → Y → K) (g : Y → K) (h : X → K)
      (Q : (Fin k → X) → (Fin k → Y) → ℝ),
      (∀ x y, 0 ≤ Q x y ∧ Q x y ≤ G.μRep k x y) ∧
      (∑ x, ∑ y, Q x y) = probAll (winLaw G S) C ∧
      (∀ Z : X → Y → ℝ, ((k : ℝ) - C.card) * (∑ x, ∑ y, G.μ x y * ‖f x y‖ ^ 2 * Z x y) =
        ∑ x, ∑ y, Q x y * ∑ i ∈ Cᶜ, Z (x i) (y i)) ∧
      (∑ x, ∑ y, G.μ x y * acceptMass G T x y (f x y)) =
        probAll (winLaw G S) C * condWinAvg (winLaw G S) C ∧
      (∑ x, ∑ y, G.μ x y * (‖f x y - g y‖ ^ 2 + ‖f x y - h x‖ ^ 2)) ≤
        2 * probAll (winLaw G S) C * condCost (answerCount A B) (winLaw G S) C

/-- The conclusion of Lemma 2.3's construction (the `N`-fold tensor power of a strategy): for every
strategy for `k` repetitions and every `N ≥ 1` there is a strategy for `N k` repetitions (on a
complex Hilbert space of the same universe) under which the `N` blocks of `k` win indicators are
independent, each with the law of the original strategy. -/
def TensorPowerLaw (G : Game X Y A B) : Prop :=
  ∀ (k N : ℕ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RepStrategy X Y A B k H), 1 ≤ N →
    ∃ (H' : Type u) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H') (_ : CompleteSpace H')
      (S' : RepStrategy X Y A B (N * k) H'), ∀ ω : Fin (N * k) → Bool,
        winLaw G S' ω = ∏ t : Fin N, winLaw G S (fun i => ω (finProdFinEquiv (t, i)))

/-! ## Maximal correlation (Sections 1.2 and 5.1) -/

/-- The `X`-marginal of weights `ν` on `X × Y`. -/
def margX (ν : X → Y → ℝ) (x : X) : ℝ := ∑ y, ν x y

/-- The `Y`-marginal of weights `ν` on `X × Y`. -/
def margY (ν : X → Y → ℝ) (y : Y) : ℝ := ∑ x, ν x y

/-- The correlations `E_ν[g(X) h(Y)]` over real functions `g`, `h` of mean zero and second moment one
under the marginals of `ν`. -/
def hgrSet (ν : X → Y → ℝ) : Set ℝ :=
  {r | ∃ (g : X → ℝ) (h : Y → ℝ),
    ∑ x, margX ν x * g x = 0 ∧ ∑ y, margY ν y * h y = 0 ∧
    ∑ x, margX ν x * g x ^ 2 = 1 ∧ ∑ y, margY ν y * h y ^ 2 = 1 ∧
    r = ∑ x, ∑ y, ν x y * g x * h y}

/-- The Hirschfeld–Gebelein–Rényi maximal correlation `σ₂(ν)`; it is `0` when no such pair of
functions exists (the paper's convention; `sSup ∅ = 0` in `ℝ`). -/
def hgr (ν : X → Y → ℝ) : ℝ :=
  sSup (hgrSet ν)

/-! ## Vector-valued functions on a question support (Section 5.1) -/

section VectorValued

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The `ν`-mean vector `f̄ = ∑_{x,y} ν(x, y) f(x, y)`. -/
def meanVec (ν : X → Y → ℝ) (f : X → Y → E) : E :=
  ∑ x, ∑ y, (ν x y : ℂ) • f x y

/-- The conditional expectation `(P_Y f)(y) = ∑_{x'} ν(x' | y) f(x', y)` (a function of `y`). -/
def condExpY (ν : X → Y → ℝ) (f : X → Y → E) (y : Y) : E :=
  ∑ x', ((ν x' y / margY ν y : ℝ) : ℂ) • f x' y

/-- The conditional expectation `(P_X f)(x) = ∑_{y'} ν(y' | x) f(x, y')` (a function of `x`). -/
def condExpX (ν : X → Y → ℝ) (f : X → Y → E) (x : X) : E :=
  ∑ y', ((ν x y' / margX ν x : ℝ) : ℂ) • f x y'

end VectorValued

/-! ## Support components (Sections 1.2 and 2.3) -/

/-- The support `H = {(x, y) : μ(x, y) > 0}` as a type. -/
abbrev Game.Supp (G : Game X Y A B) : Type _ :=
  {p : X × Y // 0 < G.μ p.1 p.2}

/-- The support graph: two distinct pairs of `H` are adjacent if they share `x` or share `y`. -/
def Game.supportGraph (G : Game X Y A B) : SimpleGraph G.Supp where
  Adj p q := p ≠ q ∧ (p.1.1 = q.1.1 ∨ p.1.2 = q.1.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A connected component `H_j` of the support graph. -/
abbrev Game.Comp (G : Game X Y A B) : Type _ :=
  G.supportGraph.ConnectedComponent

open Classical in
/-- The number of question pairs `|H_j|` in a component. -/
def Game.compSize (G : Game X Y A B) (c : G.Comp) : ℕ :=
  Fintype.card {p : G.Supp // G.supportGraph.connectedComponentMk p = c}

open Classical in
/-- Whether `(x, y)` lies in the component `c`. -/
def Game.InComp (G : Game X Y A B) (c : G.Comp) (x : X) (y : Y) : Prop :=
  ∃ h : 0 < G.μ x y, G.supportGraph.connectedComponentMk ⟨(x, y), h⟩ = c

open Classical in
/-- The mass `λ_j = μ(H_j)` of a component. -/
def Game.compMass (G : Game X Y A B) (c : G.Comp) : ℝ :=
  ∑ x, ∑ y, if G.InComp c x y then G.μ x y else 0

open Classical in
/-- The conditional law `μ_j = μ(· | H_j)` of a component. -/
def Game.compLaw (G : Game X Y A B) (c : G.Comp) (x : X) (y : Y) : ℝ :=
  if G.InComp c x y then G.μ x y / G.compMass c else 0

/-- The component game `G_j = (X, Y, A, B, μ_j, V)`: the same predicate with the question law
conditioned on the component (Section 2.3). -/
def Game.compGame (G : Game X Y A B) (c : G.Comp) : Game X Y A B :=
  ⟨G.compLaw c, G.V⟩

/-- The spectral constant `κ_μ^spec = sup_{j : |H_j| > 1} 2/(1 - σ₂(μ_j))` (Section 1.2), with value
`0` when every component is a singleton. -/
def κspec (G : Game X Y A B) : ℝ :=
  ⨆ c : {c : G.Comp // 1 < G.compSize c}, 2 / (1 - hgr (G.compLaw c.1))

/-! ## Anchored games (Section 6.3) -/

/-- The `α`-anchored game `G_⊥`: questions `X ∪ {⊥}`, `Y ∪ {⊥}` (as `Option`), weights
`(1-α)² μ(x,y)`, `α(1-α) μ_X(x)`, `α(1-α) μ_Y(y)`, `α²`, and acceptance whenever a player gets `⊥`. -/
def Game.anchor (G : Game X Y A B) (α : ℝ) : Game (Option X) (Option Y) A B where
  μ
    | some x, some y => (1 - α) ^ 2 * G.μ x y
    | some x, none => α * (1 - α) * margX G.μ x
    | none, some y => α * (1 - α) * margY G.μ y
    | none, none => α ^ 2
  V
    | some x, some y, a, b => G.V x y a b
    | _, _, _, _ => true

end ParRep

end
