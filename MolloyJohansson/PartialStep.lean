/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MolloyJohansson.Partial

/-! # The fibres of the restriction away from `N(v)` and the good partial colouring

Fix `v` and a proper partial colouring `ψ` which is blank on `N(v)`. The proper partial colourings
agreeing with `ψ` off `N(v)` are exactly the extensions of `ψ` by independent choices
`y w ∈ {blank} ∪ avail ψ w` (`w ∈ N(v)`), because `N(v)` is independent and no two vertices of
`N(v)` have a common neighbour inside `N(v)`. This gives Bernshteyn's observation (#) and, with
`local_estimate`, the fibre bound needed by `lll_fibres`.
-/

@[expose] public section

namespace MolloyJohansson

open Finset

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α)

/-- Blank out the neighbourhood of `v`. -/
def offN (v : V) (φ : V → Option α) : V → Option α :=
  fun w => if G.Adj v w then none else φ w

/-- Extend `ψ` by choices on `N(v)`. -/
def extN (v : V) (ψ : V → Option α) (y : {w // G.Adj v w} → Option α) : V → Option α :=
  fun w => if h : G.Adj v w then y ⟨w, h⟩ else ψ w

theorem cnt_eq_zero_of {Ω : Type*} (Ω₀ : Finset Ω) {P : Ω → Prop} (h : ∀ ω ∈ Ω₀, ¬ P ω) :
    cnt Ω₀ P = 0 := by
  classical
  rw [cnt_eq, filter_false_of_mem h, card_empty, Nat.cast_zero]

theorem no_tri (hG : G.CliqueFree 3) {v w x : V} (hw : G.Adj v w) (hx : G.Adj w x) :
    ¬ G.Adj v x := by
  intro hvx
  exact hG {v, w, x} (SimpleGraph.is3Clique_triple_iff.2 ⟨hw, hvx, hx⟩)

section Fibre

variable {G L} (hG : G.CliqueFree 3) (v : V) {φ₀ : V → Option α} (hφ₀ : IsPPC G L φ₀)
include hG hφ₀

/-- Available colours at a neighbour do not depend on the choices made on `N(v)`. -/
theorem avail_extN (y : {w // G.Adj v w} → Option α) {w : V} (hw : G.Adj v w) :
    avail G L (extN G v (offN G v φ₀) y) w = avail G L (offN G v φ₀) w := by
  ext c; simp only [avail, mem_filter]
  have : ∀ x, G.Adj w x → extN G v (offN G v φ₀) y x = offN G v φ₀ x := by
    intro x hx
    simp [extN, no_tri G hG hw hx]
  constructor
  · rintro ⟨hc, hh⟩; exact ⟨hc, fun x hx => this x hx ▸ hh x hx⟩
  · rintro ⟨hc, hh⟩; exact ⟨hc, fun x hx => (this x hx).symm ▸ hh x hx⟩

/-- Extensions by admissible choices are proper partial colourings in the fibre. -/
theorem extN_mem (y : {w // G.Adj v w} → Option α)
    (hy : y ∈ choiceSpace (fun i : {w // G.Adj v w} => avail G L (offN G v φ₀) i.1)) :
    IsPPC G L (extN G v (offN G v φ₀) y) ∧ offN G v (extN G v (offN G v φ₀) y) = offN G v φ₀ := by
  have hy' : ∀ i : {w // G.Adj v w}, ∀ c, y i = some c → c ∈ avail G L (offN G v φ₀) i.1 := by
    intro i c hc
    have := Fintype.mem_piFinset.1 hy i
    rw [hc] at this
    exact Finset.some_mem_insertNone.1 this
  refine ⟨⟨fun w c hc => ?_, fun a b hab c ha hb => ?_⟩, ?_⟩
  · by_cases hw : G.Adj v w
    · simp only [extN, hw, dif_pos] at hc
      exact (mem_filter.1 (hy' _ c hc)).1
    · simp only [extN, hw, dif_neg, not_false_eq_true, offN, if_false] at hc
      exact hφ₀.1 w c hc
  · by_cases ha' : G.Adj v a <;> by_cases hb' : G.Adj v b
    · exact no_tri G hG ha' hab hb'
    · simp only [extN, ha', hb', dif_pos, dif_neg, not_false_eq_true] at ha hb
      exact (mem_filter.1 (hy' _ c ha)).2 b hab hb
    · simp only [extN, ha', hb', dif_pos, dif_neg, not_false_eq_true] at ha hb
      exact (mem_filter.1 (hy' _ c hb)).2 a hab.symm ha
    · simp only [extN, ha', hb', dif_neg, not_false_eq_true, offN, if_false] at ha hb
      exact hφ₀.2 a b hab c ha hb
  · funext w
    by_cases hw : G.Adj v w
    · simp [offN, hw]
    · simp [offN, extN, hw]

/-- Every element of the fibre is an extension. -/
theorem fibre_extN {φ : V → Option α} (hφ : IsPPC G L φ) (hr : offN G v φ = offN G v φ₀) :
    extN G v (offN G v φ₀) (fun i => φ i.1) = φ ∧
      (fun i : {w // G.Adj v w} => φ i.1) ∈
        choiceSpace (fun i : {w // G.Adj v w} => avail G L (offN G v φ₀) i.1) := by
  constructor
  · funext w
    by_cases hw : G.Adj v w
    · simp [extN, hw]
    · have := congrFun hr w
      simp only [offN, hw, if_false] at this
      simp [extN, hw, offN, this]
  · rw [choiceSpace, Fintype.mem_piFinset]
    intro i
    rcases hc : φ i.1 with _ | c
    · exact Finset.none_mem_insertNone
    · rw [Finset.some_mem_insertNone]
      simp only [avail, mem_filter]
      refine ⟨hφ.1 _ c hc, fun x hx => ?_⟩
      have hvx := no_tri G hG i.2 hx
      have := congrFun hr x
      simp only [offN, hvx, if_false] at this
      simp only [offN, hvx, if_false]
      rw [← this]
      exact hφ.2 _ x hx c hc

/-- Counting in a fibre = counting in the choice space. -/
theorem cnt_fibre (Q : (V → Option α) → Prop) :
    cnt (ppcSet G L) (fun φ => offN G v φ = offN G v φ₀ ∧ Q φ) =
      cnt (choiceSpace (fun i : {w // G.Adj v w} => avail G L (offN G v φ₀) i.1))
        (fun y => Q (extN G v (offN G v φ₀) y)) := by
  classical
  rw [cnt_eq, cnt_eq]
  congr 1
  refine card_bij' (fun φ _ => fun i => φ i.1) (fun y _ => extN G v (offN G v φ₀) y) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [mem_filter, mem_ppcSet] at hφ
    obtain ⟨h1, h2⟩ := fibre_extN hG v hφ₀ hφ.1 hφ.2.1
    refine mem_filter.2 ⟨h2, ?_⟩
    rw [h1]; exact hφ.2.2
  · intro y hy
    simp only [mem_filter] at hy
    obtain ⟨h1, h2⟩ := extN_mem hG v hφ₀ y hy.1
    exact mem_filter.2 ⟨(mem_ppcSet G L).2 h1, h2, hy.2⟩
  · intro φ hφ
    simp only [mem_filter, mem_ppcSet] at hφ
    exact (fibre_extN hG v hφ₀ hφ.1 hφ.2.1).1
  · intro y _
    funext i
    simp [extN, i.2]

/-- The bad event at `v` on an extension, in terms of the choices. -/
theorem badAt_extN (ℓ m : ℕ) (hv : φ₀ v = none) (y : {w // G.Adj v w} → Option α) :
    BadAt G L ℓ m (extN G v (offN G v φ₀) y) v ↔
      ((survSet id (L v) y).card < ℓ ∨ ∃ c ∈ L v, (∀ i, y i ≠ some c) ∧
        m < (univ.filter (fun i : {w // G.Adj v w} =>
          y i = none ∧ c ∈ avail G L (offN G v φ₀) i.1)).card) := by
  have hvv : extN G v (offN G v φ₀) y v = none := by
    simp [extN, offN, SimpleGraph.irrefl, hv]
  have hav : avail G L (extN G v (offN G v φ₀) y) v = survSet id (L v) y := by
    ext c
    simp only [avail, survSet, mem_filter, id]
    constructor
    · rintro ⟨hc, hh⟩
      exact ⟨hc, fun i => by have := hh i.1 i.2; simpa [extN, i.2] using this⟩
    · rintro ⟨hc, hh⟩
      refine ⟨hc, fun w hw => ?_⟩
      have := hh ⟨w, hw⟩
      simpa [extN, hw] using this
  have hcd : ∀ c, cdeg G L (extN G v (offN G v φ₀) y) v c =
      (univ.filter (fun i : {w // G.Adj v w} =>
        y i = none ∧ c ∈ avail G L (offN G v φ₀) i.1)).card := by
    intro c
    unfold cdeg
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hw, h1, h2⟩
      refine ⟨⟨w, hw⟩, ⟨by simpa [extN, hw] using h1, ?_⟩, rfl⟩
      rwa [avail_extN hG v hφ₀ y hw] at h2
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      refine ⟨i.2, by simpa [extN, i.2] using h1, ?_⟩
      rwa [avail_extN hG v hφ₀ y i.2]
  unfold BadAt
  rw [hav]
  simp only [hvv, true_and, hcd]
  constructor
  · rintro (h | ⟨c, hc, hm⟩)
    · exact Or.inl h
    · simp only [survSet, mem_filter, id] at hc
      exact Or.inr ⟨c, hc.1, hc.2, hm⟩
  · rintro (h | ⟨c, hc, hs, hm⟩)
    · exact Or.inl h
    · refine Or.inr ⟨c, ?_, hm⟩
      simp only [survSet, mem_filter, id]
      exact ⟨hc, hs⟩

end Fibre

/-- **Good partial colouring (Bernshteyn, Lemma 3.5).** -/
theorem exists_good_partial (hG : G.CliqueFree 3) (Δ K ℓ m : ℕ) (hΔ1 : 1 ≤ Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hL : ∀ v, (L v).card = K) (hK : 1 ≤ K) (μ₀ : ℝ)
    (hμ : μ₀ ≤ (K : ℝ) * Real.exp (-(Δ : ℝ) / K))
    (hp : Real.exp 1 * (2 ^ ℓ * Real.exp (-μ₀ / 2) + K * (1 / 2 : ℝ) ^ (m + 1)) *
      ((Δ * (1 + Δ + Δ * Δ) : ℕ) + 1) ≤ 1) :
    ∃ φ, IsPPC G L φ ∧ ∀ v, ¬ BadAt G L ℓ m φ v := by
  classical
  set p : ℝ := 2 ^ ℓ * Real.exp (-μ₀ / 2) + K * (1 / 2 : ℝ) ^ (m + 1)
  set Γ : V → Finset V := fun v => (G.neighborFinset v).biUnion (ball2 G)
  have hΓ : ∀ v, (Γ v).card ≤ Δ * (1 + Δ + Δ * Δ) := by
    intro v
    refine le_trans card_biUnion_le ?_
    calc ∑ w ∈ G.neighborFinset v, (ball2 G w).card ≤ ∑ _w ∈ G.neighborFinset v, (1 + Δ + Δ * Δ) :=
          sum_le_sum fun w _ => card_ball2_le G Δ hΔ w
      _ ≤ Δ * (1 + Δ + Δ * Δ) := by
          rw [sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
          exact Nat.mul_le_mul_right _ (hΔ v)
  have hΩ : (ppcSet G L).Nonempty :=
    ⟨fun _ => none, (mem_ppcSet G L).2 ⟨fun v c h => by simp at h, fun u v _ c h => by simp at h⟩⟩
  have hd : 1 ≤ Δ * (1 + Δ + Δ * Δ) := by nlinarith
  obtain ⟨φ, hφ, hgood⟩ : ∃ φ ∈ ppcSet G L, ∀ v, ¬ BadAt G L ℓ m φ v := by
    refine lll_fibres (ppcSet G L) hΩ (fun v φ => BadAt G L ℓ m φ v) Γ _ p hd hΓ
      (by positivity) hp (fun v => offN G v) ?_ ?_
    · -- determination of far events
      intro v u hu _ φ _ φ' _ hr
      refine badAt_congr G L ℓ m u fun x hx => ?_
      have hxv : ¬ G.Adj v x := by
        intro hvx
        apply hu
        simp only [Γ, mem_biUnion, SimpleGraph.mem_neighborFinset]
        exact ⟨x, hvx, (mem_ball2_comm G).1 hx⟩
      have := congrFun hr x
      simpa [offN, hxv] using this
    · -- the fibre bound
      intro v ψ
      beta_reduce
      by_cases hex : ∃ φ₀ ∈ ppcSet G L, offN G v φ₀ = ψ
      · obtain ⟨φ₀, hφ₀m, rfl⟩ := hex
        have hφ₀ := (mem_ppcSet G L).1 hφ₀m
        have hfib : cnt (ppcSet G L) (fun φ => offN G v φ = offN G v φ₀) =
            ((choiceSpace (fun i : {w // G.Adj v w} => avail G L (offN G v φ₀) i.1)).card : ℝ) := by
          have := cnt_fibre hG v hφ₀ (fun _ => True)
          simp only [and_true] at this
          rw [this, cnt_eq, filter_true_of_mem fun _ _ => trivial]
        rw [hfib]
        by_cases hv : φ₀ v = none
        · rw [cnt_fibre hG v hφ₀ (fun φ => BadAt G L ℓ m φ v)]
          rw [cnt_congr _ fun y _ => badAt_extN hG v hφ₀ ℓ m hv y]
          have hT : (L v).Nonempty := by rw [← card_pos, hL v]; omega
          have hdeg : (Fintype.card {w // G.Adj v w} : ℝ) ≤ Δ := by
            have : Fintype.card {w // G.Adj v w} = G.degree v := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Fintype.card_coe]
              exact Fintype.card_congr (Equiv.subtypeEquivRight fun w => by simp)
            rw [this]; exact_mod_cast hΔ v
          have := local_estimate (fun i : {w // G.Adj v w} => avail G L (offN G v φ₀) i.1) (L v) hT
            ℓ m Δ μ₀ hdeg (by rw [hL v]; exact hμ)
          rw [hL v] at this
          exact this
        · have h0 : cnt (ppcSet G L) (fun φ => offN G v φ = offN G v φ₀ ∧ BadAt G L ℓ m φ v) = 0 :=
            cnt_eq_zero_of _ fun φ _ h => by
              obtain ⟨hr, hb, _⟩ := h
              have := congrFun hr v
              simp only [offN, SimpleGraph.irrefl, if_false] at this
              exact hv (this ▸ hb)
          rw [h0]
          exact mul_nonneg (by positivity) (Nat.cast_nonneg _)
      · push Not at hex
        have h0 : cnt (ppcSet G L) (fun φ => offN G v φ = ψ ∧ BadAt G L ℓ m φ v) = 0 :=
          cnt_eq_zero_of _ fun φ hφ h => hex φ hφ h.1
        rw [h0]
        exact mul_nonneg (by positivity) (cnt_nonneg _ _)

  exact ⟨φ, (mem_ppcSet G L).1 hφ, hgood⟩

end MolloyJohansson
