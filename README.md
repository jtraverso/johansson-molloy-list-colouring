# The Johansson–Molloy theorem in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

Johansson (1996) proved that triangle-free graphs of maximum degree Δ have chromatic number
O(Δ / ln Δ); Molloy (*The list chromatic number of graphs with small clique number*, JCTB 134,
2019, arXiv:1701.09133) proved the bound (1 + o(1)) Δ / ln Δ, even for list colouring. This package
formalizes Molloy's theorem for list colouring, following Bernshteyn's short Local Lemma proof
(*The Johansson–Molloy theorem for DP-coloring*, Random Structures & Algorithms 54, 2019,
arXiv:1708.03843, Section 3).

## Statements (`MolloyChallenge.lean`, namespace `MolloyJohansson`)

```lean
theorem list_colouring (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → G.CliqueFree 3 → (∀ v, G.degree v ≤ Δ) →
      ∀ {α : Type w} (L : V → Finset α), (∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) →
        ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v

theorem list_colouring_explicit {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (Δ : ℕ)
    (hΔ : (1000 / (ε / (4 * (1 + ε))) ^ 2) ^ (1 / (ε / (4 * (1 + ε)))) ≤ (Δ : ℝ))
    (hdeg : ∀ v, G.degree v ≤ Δ) {α : Type w} (L : V → Finset α)
    (hL : ∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v

theorem colorable (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → G.CliqueFree 3 → (∀ v, G.degree v ≤ Δ) →
        G.Colorable ⌈(1 + ε) * Δ / Real.log Δ⌉₊

theorem chromaticNumber_le (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree → G.CliqueFree 3 →
        G.chromaticNumber ≤ ⌈(1 + ε) * G.maxDegree / Real.log G.maxDegree⌉₊
```

`Δ` is any upper bound on the degrees (this contains the case `Δ = G.maxDegree`). The explicit
threshold is `Δ ≥ (1000/a²)^(1/a)` with `a = ε/(4(1+ε))`, for `0 < ε ≤ 1`; for general `ε` the
proof uses `min ε 1`. No attempt was made to optimise it.

## Proof (`MolloyJohansson/*.lean`)

* `LLL.lean`: the lopsided Lovász Local Lemma (symmetric form `e p (d+1) ≤ 1`) on a finite sample
  space with the counting measure, with no independence assumption, and the corollary
  `lll_fibres`: the lopsided hypothesis follows from a frequency bound in every fibre of a
  "restriction" map that determines all far-away events.
* `Product.lean`: independent choices (finite product spaces of the EGJ library). The exponential
  moment bound `E[θ^#surviving colours] ≤ ∏_c (1 − (1−θ) P(c survives))`, proved by exposing one
  coordinate at a time; this is the negative-correlation Chernoff bound of Panconesi–Srinivasan
  used by Molloy and Bernshteyn, proved directly for this "balls into bins" situation.
* `Uniform.lean`: uniform choices from `{blank} ∪ s(i)`. Molloy's convexity bound
  `E[#survivors] ≥ |T| exp(−|ι|/|T|)`, the lower tail, and the degree tail
  `P(c survives and > m blank neighbours have c available) ≤ 2^{−(m+1)}`, from the identity
  `E[2^D · 1(c survives)] = 1` (this replaces Bernshteyn's case distinction + Chernoff bound).
* `Partial.lean`, `PartialStep.lean`: Bernshteyn's Lemma 3.5. A uniformly random proper partial
  `L`-colouring; conditioned on the colouring outside `N(v)`, the colours on `N(v)` are independent
  uniform choices (observation (#), using that `G` is triangle-free); the bad event at `v` is
  determined by the colouring on the ball of radius 2. The Local Lemma gives a partial colouring
  in which every uncoloured vertex keeps `≥ ℓ` available colours and every available colour is
  available at `≤ m` uncoloured neighbours, `16 m ≤ ℓ`.
* `Final.lean`: the finishing lemma (Reed; Bernshteyn's appendix), with degree bound `ℓ/16`
  instead of `ℓ/8` because events are indexed by ordered pairs.
* `Numerics.lean`: the explicit inequalities (`ℓ = ⌊Δ^{2a}⌋`, `m = ⌊ℓ/16⌋`).
* `Main.lean`: assembly; reduction from arbitrary colour types to finite ones.

Reused registered work (lake `require`, no code copied): the finite product probability spaces
`pE`, `pE_prod`, `rmean` (exposure) of *Pseudorandom hypergraph matchings* (Ehard–Glock–Joos,
PALOMAR-2026-10-17-000004, jtraverso/pseudorandom-hypergraph-matchings @ 3957f3c).

## Divergences from the papers

* List colouring only (Bernshteyn's DP-colouring generalisation and Molloy's Theorem 2 for
  `K_r`-free graphs are not formalized).
* The finishing step uses the simple Local Lemma version of Lemma 3.4 (degrees `≤ ℓ/16`) instead
  of the Aharoni–Haxell theorem, as allowed in Bernshteyn's appendix.
* Constants: `ℓ = Δ^{ε/(2(1+ε))}` instead of `Δ^{ε/2}`; the explicit threshold above.
* Bernshteyn's justification of the negative correlation of the "colour is hit" indicators is a
  one-line remark; here it is replaced by a complete exposure argument (`rmean_theta_surv_le`).

## Building

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`:

```
lake exe cache get
lake build
```

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
