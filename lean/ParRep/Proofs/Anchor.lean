-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ParRep.Proofs.AnchorValue
public import ParRep.Proofs.HGRBasic

/-! # Anchoring and maximal correlation

Pull a test function back by averaging over the independent replacement
of its argument by the anchor symbol. For centered functions this contracts
the squared norm by at least a factor of `1 - α`. Zero extension in the
opposite direction gives the exact value, without requiring attainment.
-/

@[expose] public section

open Finset

noncomputable section

namespace ParRep


variable {X Y A B : Type*} [Fintype X] [Fintype Y]

theorem lem_6_4_connected_proof (G : Game X Y A B) (hG : G.IsProb) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (G.anchor α).supportGraph.Connected := by
  let a : (G.anchor α).Supp := ⟨(none, none), show 0 < α ^ 2 by positivity⟩
  have step (p q : (G.anchor α).Supp) (h : p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) :
      (G.anchor α).supportGraph.Reachable p q := by
    by_cases he : p = q
    · rw [he]
    exact SimpleGraph.Adj.reachable (show (G.anchor α).supportGraph.Adj p q from ⟨he,h⟩)
  have to_a (p : (G.anchor α).Supp) : (G.anchor α).supportGraph.Reachable p a := by
    rcases p with ⟨⟨_|x, _|y⟩, hp⟩
    · exact step _ _ (.inl rfl)
    · exact step _ _ (.inl rfl)
    · exact step _ _ (.inr rfl)
    · have hn : 0 < G.μ x y := pos_of_mul_pos_right
        (show 0 < (1 - α)^2 * G.μ x y from hp) (sq_nonneg _)
      have hx := hn.trans_le (hgrb_le_margX hG.1 x y)
      let r : (G.anchor α).Supp := ⟨(some x, none),
        mul_pos (mul_pos hα0 (sub_pos.mpr hα1)) hx⟩
      exact (step ⟨(some x, some y),hp⟩ r (.inl rfl)).trans (step r a (.inr rfl))
  have : Nonempty (G.anchor α).Supp := ⟨a⟩
  exact ⟨fun p q => (to_a p).trans (to_a q).symm⟩

namespace Anchor

open scoped Classical

theorem full (G : Game X Y A B) (hG : G.IsProb) (hc : G.supportGraph.Connected)
    (c : G.Comp) : G.compLaw c = G.μ := by
  have : Subsingleton G.Comp := hc.preconnected.subsingleton_connectedComponent
  have ht (x : X) (y : Y) : (if G.InComp c x y then G.μ x y else 0) = G.μ x y := by
    rcases (hG.1 x y).eq_or_lt with h | h
    · simp [← h]
    exact ite_eq_left (show G.InComp c x y from ⟨h, Subsingleton.elim _ _⟩)
  have hm : G.compMass c = 1 := by simp only [Game.compMass, ht, hG.2]
  funext x y
  simpa only [Game.compLaw, hm, div_one] using ht x y

theorem size (G : Game X Y A B) (hG : G.IsProb) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (c : (G.anchor α).Comp) : 1 < (G.anchor α).compSize c := by
  have : Subsingleton (G.anchor α).Comp :=
    (lem_6_4_connected_proof G hG α hα0 hα1).preconnected.subsingleton_connectedComponent
  have hp : ∃ x y, 0 < G.μ x y := by
    by_contra! h
    have he (x : X) (y : Y) := le_antisymm (h x y) (hG.1 x y)
    simpa [he] using hG.2
  obtain ⟨x,y,hxy⟩ := hp
  let a : (G.anchor α).Supp := ⟨(none,none), show 0 < α^2 by positivity⟩
  let b : (G.anchor α).Supp := ⟨(some x,some y), mul_pos (pow_pos (sub_pos.mpr hα1) _) hxy⟩
  unfold Game.compSize
  rw [Fintype.one_lt_card_iff]
  exact ⟨⟨a, Subsingleton.elim _ _⟩, ⟨b, Subsingleton.elim _ _⟩, fun h => by
    have := congrArg (fun z => z.val.val.1) h
    cases this⟩

def pull (α : ℝ) (g : Option X → ℝ) (x : X) := (1-α) * g (some x) + α * g none

theorem corr (G : Game X Y A B) (hG : G.IsProb) (α : ℝ)
    (g : Option X → ℝ) (h : Option Y → ℝ) :
    ∑ x, ∑ y, (G.anchor α).μ x y * g x * h y =
      ∑ x, ∑ y, G.μ x y * pull α g x * pull α h y := by
  have ha : α ^ 2 * g none * h none = ∑ x, ∑ y, G.μ x y * (α ^ 2 * g none * h none) := by
    simp only [← sum_mul, hG.2, one_mul]
  have hb : (∑ y, α * (1 - α) * margY G.μ y * g none * h (some y)) =
      ∑ x, ∑ y, α * (1 - α) * G.μ x y * g none * h (some y) := by
    rw [sum_comm (s := (univ : Finset X))]
    simp only [margY, mul_sum, sum_mul]
  simp only [Fintype.sum_option, Game.anchor]
  rw [ha, hb]
  simp only [margX, mul_sum, sum_mul, sum_add_distrib]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold pull
  ring

theorem meanX (G : Game X Y A B) (hG : G.IsProb) (α : ℝ) (g : Option X → ℝ) :
    ∑ x, margX (G.anchor α).μ x * g x = ∑ x, margX G.μ x * pull α g x := by
  rw [← hgrb_sum_X, ← hgrb_sum_X]
  have h : ∀ y : Y, pull α (fun _ => 1) y = 1 := fun _ => by unfold pull; ring
  simpa only [h, mul_one] using corr G hG α g (fun _ => 1)

theorem meanY (G : Game X Y A B) (hG : G.IsProb) (α : ℝ) (h : Option Y → ℝ) :
    ∑ y, margY (G.anchor α).μ y * h y = ∑ y, margY G.μ y * pull α h y := by
  rw [← hgrb_sum_Y, ← hgrb_sum_Y]
  have h' : ∀ x : X, pull α (fun _ => 1) x = 1 := fun _ => by unfold pull; ring
  simpa only [h', mul_one] using corr G hG α (fun _ => 1) h

theorem second (p : X → ℝ) (hp : ∑ x, p x = 1) {α : ℝ} (ha : 0 < α) (g : Option X → ℝ)
    (h₁ : ∑ x, p x * pull α g x = 0)
    (h₂ : ∑ x, p x * pull α (fun y => g y ^ 2) x = 1) :
    ∑ x, p x * (pull α g x)^2 ≤ 1-α := by
  calc
    _ = ∑ x, ((1-α) * (p x * pull α (fun y => g y ^ 2) x) +
        2 * α * g none * (p x * pull α g x) - p x * (α * g none ^ 2)) := by
      refine sum_congr rfl fun x _ => ?_
      unfold pull
      ring
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, hp, h₁, h₂]
      nlinarith only [mul_nonneg ha.le (sq_nonneg (g none))]

def liftZero (g : X → ℝ) : Option X → ℝ
  | none => 0
  | some x => g x

theorem lift_mean (p : X → ℝ) (g : X → ℝ) (α : ℝ) :
    ∑ x, p x * pull α (liftZero g) x = (1-α) * ∑ x, p x * g x := by
  simp only [pull, liftZero, mul_zero, add_zero, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem lift_sq (p : X → ℝ) (g : X → ℝ) (α : ℝ) :
    ∑ x, p x * pull α (fun y => liftZero g y ^ 2) x = (1-α) * ∑ x, p x * g x ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [pull, liftZero]
  ring

theorem exact_hgr (G : Game X Y A B) (hG : G.IsProb) (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    hgr (G.anchor α).μ = (1 - α) * hgr G.μ := by
  have hn := (Game.anchor_isProb hG ha hb).1
  have hσ := hgr_nonneg hG.1
  have h' := sub_pos.mpr hb
  apply le_antisymm
  · refine Real.sSup_le ?_ (mul_nonneg h'.le hσ)
    rintro _ ⟨g,h,hg,hh,hg₂,hh₂,rfl⟩
    rw [meanX G hG] at hg
    rw [meanY G hG] at hh
    rw [meanX G hG α (fun x => g x ^ 2)] at hg₂
    rw [meanY G hG α (fun y => h y ^ 2)] at hh₂
    have hmx : ∑ x, margX G.μ x = 1 := hG.2
    have hmy : ∑ y, margY G.μ y = 1 := by unfold margY; rw [sum_comm, hG.2]
    rw [corr G hG]
    refine (hgrb_scalar_bound hG.1 _ _ hg hh).trans ?_
    have hbound := add_le_add (second _ hmx ha g hg hg₂) (second _ hmy ha h hh hh₂)
    linarith only [mul_le_mul_of_nonneg_left hbound hσ]
  · rw [mul_comm, ← le_div_iff₀ h']
    refine Real.sSup_le ?_ (div_nonneg (hgr_nonneg hn) h'.le)
    rintro _ ⟨g,h,hg,hh,hg₂,hh₂,rfl⟩
    have hg' : ∑ x, margX (G.anchor α).μ x * liftZero g x = 0 := by
      rw [meanX G hG, lift_mean, hg, mul_zero]
    have hh' : ∑ y, margY (G.anchor α).μ y * liftZero h y = 0 := by
      rw [meanY G hG, lift_mean, hh, mul_zero]
    have hu := hgrb_scalar_bound hn _ _ hg' hh'
    rw [corr G hG, meanX G hG α (fun x => liftZero g x ^ 2),
      meanY G hG α (fun y => liftZero h y ^ 2), lift_sq, lift_sq, hg₂, hh₂] at hu
    have he : (∑ x, ∑ y, G.μ x y * pull α (liftZero g) x * pull α (liftZero h) y) =
        (1 - α)^2 * ∑ x, ∑ y, G.μ x y * g x * h y := by
      simp only [mul_sum, pull, liftZero]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [he] at hu
    rw [le_div_iff₀ h']
    apply le_of_mul_le_mul_left _ h'
    linarith only [hu]

end Anchor

theorem lem_6_4_hgr_proof (G : Game X Y A B) (hG : G.IsProb) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (c : (G.anchor α).Comp) :
    hgr ((G.anchor α).compLaw c) = (1 - α) * hgr G.μ ∧ (1 - α) * hgr G.μ ≤ 1 - α := by
  rw [Anchor.full _ (Game.anchor_isProb hG hα0 hα1) (lem_6_4_connected_proof G hG α hα0 hα1)]
  exact ⟨Anchor.exact_hgr G hG α hα0 hα1,
    mul_le_of_le_one_right (sub_nonneg.mpr hα1.le) (hgr_le_one hG.1)⟩

theorem lem_6_4_kappa_proof (G : Game X Y A B) (hG : G.IsProb) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    κspec (G.anchor α) = 2 / (1 - (1 - α) * hgr G.μ) ∧ κspec (G.anchor α) ≤ 2 / α ∧
      (hgr G.μ = 0 → κspec (G.anchor α) = 2) := by
  classical
  let a : (G.anchor α).Supp := ⟨(none,none), show 0 < α ^ 2 by positivity⟩
  let c := (G.anchor α).supportGraph.connectedComponentMk a
  have : Nonempty {b : (G.anchor α).Comp // 1 < (G.anchor α).compSize b} :=
    ⟨⟨c, Anchor.size G hG α hα0 hα1 c⟩⟩
  have he := lem_6_4_hgr_proof G hG α hα0 hα1
  unfold κspec
  simp only [fun i => (he i).1, ciSup_const]
  refine ⟨trivial, div_le_div_of_nonneg_left (by norm_num) hα0 (by linarith [(he c).2]), ?_⟩
  intro h
  simp [h]

end ParRep
