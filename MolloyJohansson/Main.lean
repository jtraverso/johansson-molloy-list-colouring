/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MolloyJohansson.PartialStep
public import MolloyJohansson.Final
public import MolloyJohansson.Numerics

/-! # The Johansson–Molloy theorem for list colouring

Assembly: a good partial colouring (`exists_good_partial`) is completed with the finishing lemma
(`final_colouring`) applied to the graph induced on the uncoloured vertices with the lists of
available colours.
-/

@[expose] public section

namespace MolloyJohansson

open Finset

universe u w

/-- The theorem with a finite colour type, `0 < ε ≤ 1` and the explicit threshold. -/
theorem list_colouring_core {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (Δ : ℕ)
    (hΔ : (1000 / (ε / (4 * (1 + ε))) ^ 2) ^ (1 / (ε / (4 * (1 + ε)))) ≤ (Δ : ℝ))
    (hdeg : ∀ v, G.degree v ≤ Δ) (L : V → Finset α)
    (hL : ∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  classical
  obtain ⟨K, ℓ, m, μ₀, hKn, hK1, hΔ1, hℓ6, hm16, hμ, hp⟩ := numerics ε hε0 hε1 Δ hΔ
  have hKL : ∀ v, K ≤ (L v).card := fun v => hKn _ (hL v)
  choose L' hL'L hL'c using fun v => exists_subset_card_eq (hKL v)
  obtain ⟨φ, hφ, hgood⟩ := exists_good_partial G L' hG Δ K ℓ m hΔ1 hdeg hL'c hK1 μ₀ hμ hp
  have hgood' : ∀ v, φ v = none → ℓ ≤ (avail G L' φ v).card ∧
      ∀ c ∈ avail G L' φ v, cdeg G L' φ v c ≤ m := by
    intro v hv
    have := hgood v
    simp only [BadAt, hv, eq_self_iff_true, true_and, not_or, not_lt, not_exists, not_and] at this
    exact ⟨this.1, this.2⟩
  let U := {v // φ v = none}
  let G' : SimpleGraph U := SimpleGraph.comap (fun u : U => u.1) G
  let L'' : U → Finset α := fun u => avail G L' φ u.1
  have hℓL : ∀ u : U, ℓ ≤ (L'' u).card := fun u => (hgood' u.1 u.2).1
  have hdegU : ∀ u : U, ∀ c ∈ L'' u,
      (univ.filter (fun w : U => G'.Adj u w ∧ c ∈ L'' w)).card ≤ m := by
    intro u c hc
    refine le_trans (le_of_eq ?_) ((hgood' u.1 u.2).2 c hc)
    unfold cdeg
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext w
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, G',
      SimpleGraph.comap_adj, L'']
    constructor
    · rintro ⟨w', ⟨h1, h2⟩, rfl⟩; exact ⟨h1, w'.2, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨w, h2⟩, ⟨h1, h3⟩, rfl⟩
  obtain ⟨g, hgL, hgP⟩ := final_colouring G' L'' ℓ m hℓ6 hm16 hℓL hdegU
  have hsome : ∀ v, φ v ≠ none → ∃ c, φ v = some c := fun v h => Option.ne_none_iff_exists'.1 h
  let col : V → α := fun v =>
    if h : φ v = none then g ⟨v, h⟩ else (φ v).get (Option.ne_none_iff_isSome.1 h)
  have col_none : ∀ v (h : φ v = none), col v = g ⟨v, h⟩ := fun v h => by
    simp only [col]; rw [dif_pos h]
  have col_some : ∀ v c, φ v = some c → col v = c := fun v c hc => by
    have h : φ v ≠ none := by rw [hc]; exact Option.some_ne_none c
    simp only [col]; rw [dif_neg h]; exact Option.get_of_mem _ hc
  refine ⟨col, fun v => ?_, fun a b hab => ?_⟩
  · by_cases h : φ v = none
    · rw [col_none v h]
      exact hL'L v (mem_filter.1 (hgL ⟨v, h⟩)).1
    · obtain ⟨c, hc⟩ := hsome v h
      rw [col_some v c hc]
      exact hL'L v (hφ.1 v c hc)
  · by_cases ha : φ a = none <;> by_cases hb : φ b = none
    · rw [col_none a ha, col_none b hb]
      exact hgP ⟨a, ha⟩ ⟨b, hb⟩ (by simpa [G'] using hab)
    · obtain ⟨c, hc⟩ := hsome b hb
      rw [col_none a ha, col_some b c hc]
      have := (mem_filter.1 (hgL ⟨a, ha⟩)).2 b hab
      intro h; exact this (h ▸ hc)
    · obtain ⟨c, hc⟩ := hsome a ha
      rw [col_some a c hc, col_none b hb]
      have := (mem_filter.1 (hgL ⟨b, hb⟩)).2 a hab.symm
      intro h; exact this (h.symm ▸ hc)
    · obtain ⟨c, hc⟩ := hsome a ha
      obtain ⟨c', hc'⟩ := hsome b hb
      rw [col_some a c hc, col_some b c' hc']
      intro h; subst h
      exact hφ.2 a b hab c hc hc'

/-- Reduction to a finite colour type. -/
theorem jm_list_explicit {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (Δ : ℕ)
    (hΔ : (1000 / (ε / (4 * (1 + ε))) ^ 2) ^ (1 / (ε / (4 * (1 + ε)))) ≤ (Δ : ℝ))
    (hdeg : ∀ v, G.degree v ≤ Δ) {α : Type w} (L : V → Finset α)
    (hL : ∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  classical
  set C : Finset α := univ.biUnion L
  let L₁ : V → Finset {c // c ∈ C} := fun v => (L v).subtype (· ∈ C)
  have hL₁ : ∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L₁ v).card := by
    intro v
    have : (L₁ v).card = (L v).card := by
      simp only [L₁, card_subtype]
      congr 1
      exact filter_true_of_mem fun c hc => mem_biUnion.2 ⟨v, mem_univ v, hc⟩
    rw [this]; exact hL v
  obtain ⟨f, hfL, hfP⟩ := list_colouring_core G hG ε hε0 hε1 Δ hΔ hdeg L₁ hL₁
  refine ⟨fun v => (f v).1, fun v => (mem_subtype.1 (hfL v)), fun a b hab h => hfP a b hab ?_⟩
  exact Subtype.ext h

/-- The threshold used for general `ε`. -/
noncomputable def threshold (ε : ℝ) : ℕ :=
  ⌈(1000 / (min ε 1 / (4 * (1 + min ε 1))) ^ 2) ^ (1 / (min ε 1 / (4 * (1 + min ε 1))))⌉₊ + 2

/-- **Johansson–Molloy for list colouring.** -/
theorem jm_list (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → G.CliqueFree 3 → (∀ v, G.degree v ≤ Δ) →
      ∀ {α : Type w} (L : V → Finset α), (∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) →
        ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  refine ⟨threshold ε, fun {V} _ G _ Δ hΔ hG hdeg α L hL => ?_⟩
  set ε' := min ε 1
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hΔ' : (1000 / (ε' / (4 * (1 + ε'))) ^ 2) ^ (1 / (ε' / (4 * (1 + ε')))) ≤ (Δ : ℝ) := by
    have h1 := Nat.le_ceil ((1000 / (ε' / (4 * (1 + ε'))) ^ 2) ^ (1 / (ε' / (4 * (1 + ε')))))
    have h2 : (threshold ε : ℝ) ≤ Δ := by exact_mod_cast hΔ
    unfold threshold at h2
    push_cast at h2
    linarith
  have hΔ2 : (2 : ℝ) ≤ Δ := by
    have : 2 ≤ Δ := le_trans (Nat.le_add_left 2 _) hΔ
    exact_mod_cast this
  have hlog : 0 < Real.log Δ := Real.log_pos (by linarith)
  refine jm_list_explicit G hG ε' hε'0 hε'1 Δ hΔ' hdeg L fun v => le_trans ?_ (hL v)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hlog.le
  linarith [min_le_left ε 1]

/-- **Johansson–Molloy for ordinary colouring.** -/
theorem jm_colorable (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → G.CliqueFree 3 → (∀ v, G.degree v ≤ Δ) →
        G.Colorable ⌈(1 + ε) * Δ / Real.log Δ⌉₊ := by
  obtain ⟨Δ₀, h⟩ := jm_list.{u, 0} ε hε
  refine ⟨Δ₀, fun {V} _ G _ Δ hΔ hG hdeg => ?_⟩
  obtain ⟨f, _, hf⟩ := h G Δ hΔ hG hdeg (fun _ => (univ : Finset (Fin ⌈(1 + ε) * Δ / Real.log Δ⌉₊)))
    fun v => by rw [card_univ, Fintype.card_fin]; exact Nat.le_ceil _
  exact ⟨SimpleGraph.Coloring.mk f fun {a b} hab => hf a b hab⟩

/-- **Johansson–Molloy, chromatic number form.** -/
theorem jm_chromaticNumber_le (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree → G.CliqueFree 3 →
        G.chromaticNumber ≤ ⌈(1 + ε) * G.maxDegree / Real.log G.maxDegree⌉₊ := by
  obtain ⟨Δ₀, h⟩ := jm_colorable.{u} ε hε
  exact ⟨Δ₀, fun {V} _ G _ hΔ hG =>
    (h G G.maxDegree hΔ hG fun v => G.degree_le_maxDegree v).chromaticNumber_le⟩

end MolloyJohansson
