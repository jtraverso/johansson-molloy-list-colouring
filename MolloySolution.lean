/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import MolloyJohansson.Main

/-! # The Johansson–Molloy theorem (proofs of the statements of `MolloyChallenge`) -/

@[expose] public section

namespace MolloyJohansson

universe u w

theorem list_colouring (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → G.CliqueFree 3 → (∀ v, G.degree v ≤ Δ) →
      ∀ {α : Type w} (L : V → Finset α), (∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) →
        ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v :=
  jm_list ε hε

theorem list_colouring_explicit {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (Δ : ℕ)
    (hΔ : (1000 / (ε / (4 * (1 + ε))) ^ 2) ^ (1 / (ε / (4 * (1 + ε)))) ≤ (Δ : ℝ))
    (hdeg : ∀ v, G.degree v ≤ Δ) {α : Type w} (L : V → Finset α)
    (hL : ∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v :=
  jm_list_explicit G hG ε hε0 hε1 Δ hΔ hdeg L hL

theorem colorable (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → G.CliqueFree 3 → (∀ v, G.degree v ≤ Δ) →
        G.Colorable ⌈(1 + ε) * Δ / Real.log Δ⌉₊ :=
  jm_colorable ε hε

theorem chromaticNumber_le (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree → G.CliqueFree 3 →
        G.chromaticNumber ≤ ⌈(1 + ε) * G.maxDegree / Real.log G.maxDegree⌉₊ :=
  jm_chromaticNumber_le ε hε

end MolloyJohansson
