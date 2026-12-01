/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MolloyJohansson.Uniform

/-! # A good partial colouring (Bernshteyn, Lemma 3.5)

A uniformly random proper partial `L`-colouring `φ` of a triangle-free graph is analysed with the
lopsided Local Lemma. Conditioned on `φ` outside the neighbourhood `N(v)`, the colours on `N(v)`
are independent and uniform from `{blank} ∪ (available colours)` (`N(v)` is independent), which is
the setting of `local_estimate`. The bad event at `v`: `v` is uncoloured and either fewer than `ℓ`
colours of `L v` remain available, or some available colour is available at more than `m`
uncoloured neighbours.
-/

@[expose] public section

namespace MolloyJohansson

open Finset

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α)

/-- Proper partial `L`-colourings (`none` = uncoloured). -/
def IsPPC (φ : V → Option α) : Prop :=
  (∀ v c, φ v = some c → c ∈ L v) ∧ ∀ u v, G.Adj u v → ∀ c, φ u = some c → φ v ≠ some c

/-- The finite set of proper partial `L`-colourings. -/
noncomputable def ppcSet : Finset (V → Option α) := by
  classical exact univ.filter (IsPPC G L)

theorem mem_ppcSet {φ : V → Option α} : φ ∈ ppcSet G L ↔ IsPPC G L φ := by
  unfold ppcSet; simp

/-- Colours of `L v` not used on the neighbourhood of `v`. -/
def avail (φ : V → Option α) (v : V) : Finset α :=
  (L v).filter (fun c => ∀ w, G.Adj v w → φ w ≠ some c)

/-- Number of uncoloured neighbours of `v` at which `c` is available. -/
def cdeg (φ : V → Option α) (v : V) (c : α) : ℕ :=
  (univ.filter (fun w => G.Adj v w ∧ φ w = none ∧ c ∈ avail G L φ w)).card

/-- The bad event at `v`. -/
def BadAt (ℓ m : ℕ) (φ : V → Option α) (v : V) : Prop :=
  φ v = none ∧ ((avail G L φ v).card < ℓ ∨ ∃ c ∈ avail G L φ v, m < cdeg G L φ v c)

/-- The ball of radius 2 around `v`. -/
def ball2 (v : V) : Finset V :=
  insert v (G.neighborFinset v ∪ (G.neighborFinset v).biUnion (fun w => G.neighborFinset w))

theorem mem_ball2 {v x : V} : x ∈ ball2 G v ↔ x = v ∨ G.Adj v x ∨ ∃ w, G.Adj v w ∧ G.Adj w x := by
  simp [ball2]

theorem mem_ball2_comm {v x : V} : x ∈ ball2 G v ↔ v ∈ ball2 G x := by
  simp only [mem_ball2]
  constructor
  · rintro (h | h | ⟨w, h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨w, h2.symm, h1.symm⟩)
  · rintro (h | h | ⟨w, h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨w, h2.symm, h1.symm⟩)

theorem card_ball2_le (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (v : V) :
    (ball2 G v).card ≤ 1 + Δ + Δ * Δ := by
  unfold ball2
  refine le_trans (card_insert_le _ _) ?_
  have h1 := card_union_le (G.neighborFinset v) ((G.neighborFinset v).biUnion (fun w => G.neighborFinset w))
  have h2 : ((G.neighborFinset v).biUnion (fun w => G.neighborFinset w)).card ≤ Δ * Δ := by
    refine le_trans card_biUnion_le ?_
    calc ∑ w ∈ G.neighborFinset v, (G.neighborFinset w).card ≤ ∑ _w ∈ G.neighborFinset v, Δ :=
          sum_le_sum fun w _ => by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔ w
      _ ≤ Δ * Δ := by
          rw [sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
          exact Nat.mul_le_mul_right _ (hΔ v)
  have h3 : (G.neighborFinset v).card ≤ Δ := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔ v
  omega

/-- `BadAt v` only depends on `φ` on the ball of radius 2 around `v`. -/
theorem badAt_congr (ℓ m : ℕ) {φ φ' : V → Option α} (v : V)
    (h : ∀ x ∈ ball2 G v, φ x = φ' x) : BadAt G L ℓ m φ v ↔ BadAt G L ℓ m φ' v := by
  have hv : φ v = φ' v := h v ((mem_ball2 G).2 (Or.inl rfl))
  have hN : ∀ w, G.Adj v w → φ w = φ' w := fun w hw => h w ((mem_ball2 G).2 (Or.inr (Or.inl hw)))
  have hNN : ∀ w x, G.Adj v w → G.Adj w x → φ x = φ' x :=
    fun w x hw hx => h x ((mem_ball2 G).2 (Or.inr (Or.inr ⟨w, hw, hx⟩)))
  have hav : avail G L φ v = avail G L φ' v := by
    ext c; simp only [avail, mem_filter]
    constructor
    · rintro ⟨hc, hh⟩; exact ⟨hc, fun w hw => hN w hw ▸ hh w hw⟩
    · rintro ⟨hc, hh⟩; exact ⟨hc, fun w hw => (hN w hw).symm ▸ hh w hw⟩
  have hav' : ∀ w, G.Adj v w → avail G L φ w = avail G L φ' w := by
    intro w hw; ext c; simp only [avail, mem_filter]
    constructor
    · rintro ⟨hc, hh⟩; exact ⟨hc, fun x hx => hNN w x hw hx ▸ hh x hx⟩
    · rintro ⟨hc, hh⟩; exact ⟨hc, fun x hx => (hNN w x hw hx).symm ▸ hh x hx⟩
  have hcd : ∀ c, cdeg G L φ v c = cdeg G L φ' v c := by
    intro c; unfold cdeg
    congr 1
    refine filter_congr fun w _ => ?_
    constructor
    · rintro ⟨hw, h1, h2⟩; exact ⟨hw, hN w hw ▸ h1, hav' w hw ▸ h2⟩
    · rintro ⟨hw, h1, h2⟩; exact ⟨hw, (hN w hw).symm ▸ h1, (hav' w hw).symm ▸ h2⟩
  unfold BadAt
  rw [hv, hav]
  simp_rw [hcd]

end MolloyJohansson
