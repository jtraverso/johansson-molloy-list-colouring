/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-! # The Johansson–Molloy theorem (statements)

Triangle-free graphs of maximum degree at most `Δ` are `L`-colourable from any lists of size at
least `(1 + ε) Δ / ln Δ`, for `Δ` large (Molloy, JCTB 2019; Bernshteyn, Random Structures
Algorithms 2019). An `L`-colouring is written out explicitly: `f v ∈ L v` and adjacent vertices
get different colours.
-/

@[expose] public section

namespace MolloyJohansson

universe u w

/-- **Johansson–Molloy theorem for list colouring** (Molloy 2019, Theorem 1). For every `ε > 0`
there is `Δ₀` such that for every `Δ ≥ Δ₀`, every triangle-free graph with all degrees at most `Δ`
can be properly coloured from any lists of at least `(1 + ε) Δ / ln Δ` colours. -/
theorem list_colouring (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → G.CliqueFree 3 → (∀ v, G.degree v ≤ Δ) →
      ∀ {α : Type w} (L : V → Finset α), (∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) →
        ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  sorry

/-- The list-colouring theorem with an explicit threshold: for `0 < ε ≤ 1` and `a = ε/(4(1+ε))`
it suffices that `Δ ≥ (1000 / a²)^(1/a)`. -/
theorem list_colouring_explicit {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (Δ : ℕ)
    (hΔ : (1000 / (ε / (4 * (1 + ε))) ^ 2) ^ (1 / (ε / (4 * (1 + ε)))) ≤ (Δ : ℝ))
    (hdeg : ∀ v, G.degree v ≤ Δ) {α : Type w} (L : V → Finset α)
    (hL : ∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  sorry

/-- **Johansson–Molloy theorem, ordinary colouring.** -/
theorem colorable (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → G.CliqueFree 3 → (∀ v, G.degree v ≤ Δ) →
        G.Colorable ⌈(1 + ε) * Δ / Real.log Δ⌉₊ := by
  sorry

/-- **Johansson–Molloy theorem, chromatic number form**: `χ(G) ≤ ⌈(1 + ε) Δ(G) / ln Δ(G)⌉` for
triangle-free `G` with `Δ(G) ≥ Δ₀`. -/
theorem chromaticNumber_le (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree → G.CliqueFree 3 →
        G.chromaticNumber ≤ ⌈(1 + ε) * G.maxDegree / Real.log G.maxDegree⌉₊ := by
  sorry

end MolloyJohansson
