-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.ProductStrategy
public import ParRep.Proofs.Components

/-! # Combining strategies on distinct support components

On any supported question pair the two players can independently
identify their common component. Each plays the corresponding factor of
a tensor product and acts by the identity on the other. Taking suprema
one at a time avoids any assumption of attainment.
-/

@[expose] public section

open Finset

noncomputable section

namespace ParRep

open scoped Classical InnerProductSpace

namespace Combination

open HilbertProduct

universe u
variable {X Y A B : Type*} [Fintype A] [Fintype B]
variable {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [Fintype A] [Fintype B] in
theorem unique (G : Game X Y A B) {c d : G.Comp} {x u : X} {y v : Y}
    (h : G.InComp c x y) (h' : G.InComp d u v) (he : x = u ∨ y = v) : c = d := by
  obtain ⟨hp, rfl⟩ := h
  obtain ⟨hq, rfl⟩ := h'
  by_cases e : (⟨(x,y),hp⟩ : G.Supp) = ⟨(u,v),hq⟩
  · rw [e]
  exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
    (show G.supportGraph.Adj ⟨(x,y),hp⟩ ⟨(u,v),hq⟩ from ⟨e,he⟩))

omit [CompleteSpace E] [CompleteSpace F] in
theorem sum_left {I : Type*} [Fintype I] (f : I → E →L[ℂ] E) (hf : ∑ i, f i = 1) :
    ∑ i, onPair (f i) (1 : F →L[ℂ] F) = 1 := by
  simpa using onPair_sum f (fun _ : Unit => (1 : F →L[ℂ] F)) hf (by simp)

omit [CompleteSpace E] [CompleteSpace F] in
theorem sum_right {I : Type*} [Fintype I] (g : I → F →L[ℂ] F) (hg : ∑ i, g i = 1) :
    ∑ i, onPair (1 : E →L[ℂ] E) (g i) = 1 := by
  simpa using onPair_sum (fun _ : Unit => (1 : E →L[ℂ] E)) g (by simp) hg

def select (S : COStrategy X Y A B E) (T : COStrategy X Y A B F)
    (U : X → Prop) (V : Y → Prop) : COStrategy X Y A B (Space E F) where
  ψ := pair S.ψ T.ψ
  norm_ψ := by rw [pair_norm, S.norm_ψ, T.norm_ψ, one_mul]
  M x a := if U x then onPair (S.M x a) 1 else onPair 1 (T.M x a)
  N y b := if V y then onPair (S.N y b) 1 else onPair 1 (T.N y b)
  M_pos x a := by
    split
    · exact onPair_positive (S.M_pos _ _) ContinuousLinearMap.isPositive_one
    · exact onPair_positive ContinuousLinearMap.isPositive_one (T.M_pos _ _)
  N_pos y b := by
    split
    · exact onPair_positive (S.N_pos _ _) ContinuousLinearMap.isPositive_one
    · exact onPair_positive ContinuousLinearMap.isPositive_one (T.N_pos _ _)
  M_sum x := by
    by_cases hx : U x
    · simp only [hx, ↓reduceIte]; exact sum_left _ (S.M_sum _)
    · simp only [hx, ↓reduceIte]; exact sum_right _ (T.M_sum _)
  N_sum y := by
    by_cases hy : V y
    · simp only [hy, ↓reduceIte]; exact sum_left _ (S.N_sum _)
    · simp only [hy, ↓reduceIte]; exact sum_right _ (T.N_sum _)
  comm x a y b := by
    split_ifs <;> simp only [← onPair_mul, mul_one, one_mul, S.comm, T.comm]

theorem select_prob (S : COStrategy X Y A B E) (T : COStrategy X Y A B F)
    (U : X → Prop) (V : Y → Prop) (x : X) (y : Y) (h : U x ↔ V y) (a : A) (b : B) :
    (select S T U V).prob x y a b = if U x then S.prob x y a b else T.prob x y a b := by
  by_cases hx : U x
  · simp only [COStrategy.prob, select, hx, h.mp hx, ↓reduceIte, pair_apply, one_apply_eq_self,
      pair_inner, inner_self_eq_norm_sq_to_K, T.norm_ψ, RCLike.ofReal_one, one_pow, mul_one]
  · simp only [COStrategy.prob, select, hx, mt h.mpr hx, ↓reduceIte, pair_apply, one_apply_eq_self,
      pair_inner, inner_self_eq_norm_sq_to_K, S.norm_ψ, RCLike.ofReal_one, one_pow, one_mul]

variable [Fintype X] [Fintype Y] {G : Game X Y A B}

def join (G : Game X Y A B) (c : G.Comp) (S : COStrategy X Y A B E)
    (T : COStrategy X Y A B F) : COStrategy X Y A B (Space E F) :=
  select S T (fun x => ∃ y, G.InComp c x y) (fun y => ∃ x, G.InComp c x y)

omit [Fintype X] [Fintype Y] in
theorem join_prob {c d : G.Comp} (S : COStrategy X Y A B E) (T : COStrategy X Y A B F)
    {x : X} {y : Y} (h : G.InComp d x y) (a : A) (b : B) :
    (join G c S T).prob x y a b = if d = c then S.prob x y a b else T.prob x y a b := by
  have hx : (∃ y', G.InComp c x y') ↔ d = c := by
    constructor
    · rintro ⟨_, hu⟩; exact unique G h hu (.inl rfl)
    · rintro rfl; exact ⟨_, h⟩
  have hy : (∃ x', G.InComp c x' y) ↔ d = c := by
    constructor
    · rintro ⟨_, hu⟩; exact unique G h hu (.inr rfl)
    · rintro rfl; exact ⟨_, h⟩
  unfold join
  rw [select_prob S T _ _ x y (hx.trans hy.symm)]
  simp only [hx]

theorem join_value (c d : G.Comp) (S : COStrategy X Y A B E) (T : COStrategy X Y A B F) :
    value (G.compGame d) (join G c S T) =
      if d = c then value (G.compGame d) S else value (G.compGame d) T := by
  unfold value
  split <;> rename_i he <;> refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  all_goals
    by_cases hd : G.InComp d x y
    · simp only [join_prob S T hd, he, ↓reduceIte]
    · simp [Game.compGame, Game.compLaw, hd]

omit [Fintype A] [Fintype B] in
theorem average (hG : G.IsProb) (f : X → Y → ℝ) :
    ∑ c : G.Comp, G.compMass c * (∑ x, ∑ y, G.compLaw c x y * f x y) =
      ∑ x, ∑ y, G.μ x y * f x y := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rcases (hG.1 x y).eq_or_lt with h | h
  · simp [Game.compLaw, ← h]
  let c := G.supportGraph.connectedComponentMk ⟨(x,y),h⟩
  have hc : G.InComp c x y := ⟨h,rfl⟩
  rw [sum_eq_single c]
  · rw [Game.compLaw, ite_eq_left hc, ← mul_assoc, mul_div_cancel₀ _
      (Game.compMass_pos hG c).ne']
  · intro d _ hne
    have hn : ¬ G.InComp d x y := fun hd => hne (unique G hd hc (.inl rfl))
    simp [Game.compLaw, hn]
  · simp

theorem average_value (hG : G.IsProb) (S : COStrategy X Y A B E) :
    ∑ c : G.Comp, G.compMass c * value (G.compGame c) S = value G S := by
  simpa only [value, Game.compGame, mul_sum, mul_assoc] using!
    average hG (fun x y => ∑ a, ∑ b, (if G.V x y a b then 1 else 0) * S.prob x y a b)

omit [Fintype A] [Fintype B] in
theorem comp_prob (hG : G.IsProb) (c : G.Comp) : (G.compGame c).IsProb :=
  Game.compLaw_prob hG c

theorem finite_sup [Nonempty A] [Nonempty B] (hG : G.IsProb) (s : Finset G.Comp) (z : ℝ)
    (hz : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (S : COStrategy X Y A B H), (∑ c ∈ s, G.compMass c * value (G.compGame c) S) ≤ z) :
    (∑ c ∈ s, G.compMass c * ωqc.{u} (G.compGame c)) ≤ z := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    obtain ⟨H, _, _, _, ⟨S⟩⟩ := strategy_exists.{u} X Y A B
    simpa using hz H S
  | @insert c s hc ih =>
    rw [sum_insert hc, ← le_sub_iff_add_le, ← le_div_iff₀' (Game.compMass_pos hG c)]
    have hne : (qcValues.{u} (G.compGame c)).Nonempty := by
      obtain ⟨H, _, _, _, ⟨S⟩⟩ := strategy_exists.{u} X Y A B
      exact ⟨_, H, inferInstance, inferInstance, inferInstance, S, rfl⟩
    apply csSup_le hne
    rintro _ ⟨E, _, _, _, S, rfl⟩
    rw [le_div_iff₀' (Game.compMass_pos hG c), le_sub_comm]
    apply ih
    intro F _ _ _ T
    have ht := hz (Space E F) (join G c S T)
    rw [sum_insert hc, join_value, ite_eq_left rfl, add_comm, ← le_sub_iff_add_le] at ht
    apply le_trans _ ht
    refine sum_le_sum fun d hd => ?_
    have h : d ≠ c := fun he => hc (he ▸ hd)
    rw [join_value, ite_eq_right h]

end Combination

open Combination
universe u

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem lem_2_2_combination_proof (G : Game X Y A B) [Nonempty A] [Nonempty B] (hG : G.IsProb) :
    (∑ c : G.Comp, G.compMass c * ωqc.{u} (G.compGame c)) ≤ ωqc.{u} G := by
  refine finite_sup hG univ _ ?_
  intro H _ _ _ T
  rw [average_value hG T]
  exact value_le_ωqc hG T

end ParRep
