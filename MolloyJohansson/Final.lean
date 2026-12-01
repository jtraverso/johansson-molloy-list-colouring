/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MolloyJohansson.LLL

/-! # The finishing lemma (Reed; Haxell; Bernshteyn's appendix)

If every list has at least `ℓ ≥ 6` colours and every colour `c ∈ L v` lies in the lists of at
most `m` neighbours of `v`, where `16 m ≤ ℓ`, then `G` is `L`-colourable. Proof: truncate the lists
to exactly `ℓ` colours, colour every vertex independently and uniformly from its list, and apply
the Local Lemma to the events "the edge `uv` is monochromatic in colour `c`".
-/

@[expose] public section

namespace MolloyJohansson

open Finset

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-- Counting the triples `(x, w, c)` (or `(w, x, c)`) through a fixed vertex `x`. -/
theorem card_star_le (G : SimpleGraph V) [DecidableRel G.Adj] (M : V → Finset α) (ℓ m : ℕ)
    (hM : ∀ v, (M v).card = ℓ)
    (hdeg : ∀ v, ∀ c ∈ M v, (univ.filter (fun w => G.Adj v w ∧ c ∈ M w)).card ≤ m) (x : V) :
    (univ.filter (fun j : V × V × α => j.1 = x ∧ G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧
        j.2.2 ∈ M j.2.1)).card ≤ ℓ * m ∧
    (univ.filter (fun j : V × V × α => j.2.1 = x ∧ G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧
        j.2.2 ∈ M j.2.1)).card ≤ ℓ * m := by
  constructor
  · have hsub : univ.filter (fun j : V × V × α => j.1 = x ∧ G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧
        j.2.2 ∈ M j.2.1) ⊆ (M x).biUnion (fun c =>
          (univ.filter (fun w => G.Adj x w ∧ c ∈ M w)).image (fun w => (x, w, c))) := by
      rintro ⟨a, w, c⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨rfl, hadj, hc1, hc2⟩ := h
      simp only [mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨c, hc1, w, ⟨hadj, hc2⟩, rfl⟩
    refine le_trans (card_le_card hsub) (le_trans card_biUnion_le ?_)
    calc ∑ c ∈ M x, ((univ.filter (fun w => G.Adj x w ∧ c ∈ M w)).image
          (fun w => (x, w, c))).card ≤ ∑ _c ∈ M x, m :=
          sum_le_sum fun c hc => le_trans card_image_le (hdeg x c hc)
      _ = ℓ * m := by rw [sum_const, hM, smul_eq_mul]
  · have hsub : univ.filter (fun j : V × V × α => j.2.1 = x ∧ G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧
        j.2.2 ∈ M j.2.1) ⊆ (M x).biUnion (fun c =>
          (univ.filter (fun w => G.Adj x w ∧ c ∈ M w)).image (fun w => (w, x, c))) := by
      rintro ⟨w, a, c⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨rfl, hadj, hc1, hc2⟩ := h
      simp only [mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨c, hc2, w, ⟨hadj.symm, hc1⟩, rfl⟩
    refine le_trans (card_le_card hsub) (le_trans card_biUnion_le ?_)
    calc ∑ c ∈ M x, ((univ.filter (fun w => G.Adj x w ∧ c ∈ M w)).image
          (fun w => (w, x, c))).card ≤ ∑ _c ∈ M x, m :=
          sum_le_sum fun c hc => le_trans card_image_le (hdeg x c hc)
      _ = ℓ * m := by rw [sum_const, hM, smul_eq_mul]

/-- Numerical condition of the finishing lemma. -/
theorem final_numeric (ℓ m : ℕ) (hℓ : 6 ≤ ℓ) (hm : 16 * m ≤ ℓ) :
    Real.exp 1 * (1 / ((ℓ : ℝ) * ℓ)) * ((4 * ℓ * m + 1 : ℕ) + 1) ≤ 1 := by
  have hℓ' : (6 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm' : (16 : ℝ) * m ≤ ℓ := by exact_mod_cast hm
  have he := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < (ℓ : ℝ) * ℓ := by positivity
  rw [mul_one_div, div_mul_eq_mul_div, div_le_one hpos]
  push_cast
  have h4 : (4 : ℝ) * ℓ * m ≤ ℓ * ℓ / 4 := by nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [Real.exp_pos 1]

/-- **Finishing lemma.** -/
theorem final_colouring (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (ℓ m : ℕ)
    (hℓ : 6 ≤ ℓ) (hm : 16 * m ≤ ℓ) (hL : ∀ v, ℓ ≤ (L v).card)
    (hdeg : ∀ v, ∀ c ∈ L v, (univ.filter (fun w => G.Adj v w ∧ c ∈ L w)).card ≤ m) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  choose M hML hMc using fun v => exists_subset_card_eq (hL v)
  have hdegM : ∀ v, ∀ c ∈ M v, (univ.filter (fun w => G.Adj v w ∧ c ∈ M w)).card ≤ m :=
    fun v c hc => le_trans (card_le_card fun w hw => by
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact ⟨hw.1, hML w hw.2⟩) (hdeg v c (hML v hc))
  set Ω₀ : Finset (V → α) := Fintype.piFinset M
  have hΩ : Ω₀.Nonempty := by
    rw [Fintype.piFinset_nonempty]
    intro v; rw [← card_pos, hMc v]; omega
  set A : V × V × α → (V → α) → Prop := fun i f => G.Adj i.1 i.2.1 ∧ f i.1 = i.2.2 ∧ f i.2.1 = i.2.2
  set Γ : V × V × α → Finset (V × V × α) := fun i => univ.filter (fun j : V × V × α =>
    (j.1 = i.1 ∨ j.1 = i.2.1 ∨ j.2.1 = i.1 ∨ j.2.1 = i.2.1) ∧ G.Adj j.1 j.2.1 ∧
      j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1)
  have hΓ : ∀ i, (Γ i).card ≤ 4 * ℓ * m + 1 := by
    intro i
    have h1 := card_star_le G M ℓ m hMc hdegM i.1
    have h2 := card_star_le G M ℓ m hMc hdegM i.2.1
    have hsub : Γ i ⊆ ((univ.filter (fun j : V × V × α => j.1 = i.1 ∧ G.Adj j.1 j.2.1 ∧
        j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1)) ∪ (univ.filter (fun j : V × V × α => j.1 = i.2.1 ∧
        G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1))) ∪
        ((univ.filter (fun j : V × V × α => j.2.1 = i.1 ∧ G.Adj j.1 j.2.1 ∧
        j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1)) ∪ (univ.filter (fun j : V × V × α => j.2.1 = i.2.1 ∧
        G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1))) := by
      intro j hj
      simp only [Γ, mem_filter, mem_univ, true_and] at hj
      simp only [mem_union, mem_filter, mem_univ, true_and]
      rcases hj.1 with h | h | h | h
      · exact Or.inl (Or.inl ⟨h, hj.2⟩)
      · exact Or.inl (Or.inr ⟨h, hj.2⟩)
      · exact Or.inr (Or.inl ⟨h, hj.2⟩)
      · exact Or.inr (Or.inr ⟨h, hj.2⟩)
    refine le_trans (card_le_card hsub) ?_
    refine le_trans (card_union_le _ _) ?_
    have := card_union_le (univ.filter (fun j : V × V × α => j.1 = i.1 ∧ G.Adj j.1 j.2.1 ∧
        j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1)) (univ.filter (fun j : V × V × α => j.1 = i.2.1 ∧
        G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1))
    have := card_union_le (univ.filter (fun j : V × V × α => j.2.1 = i.1 ∧ G.Adj j.1 j.2.1 ∧
        j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1)) (univ.filter (fun j : V × V × α => j.2.1 = i.2.1 ∧
        G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1))
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  set r : V × V × α → (V → α) → (V → Option α) :=
    fun i f w => if w = i.1 ∨ w = i.2.1 then none else some (f w)
  have hmem : ∀ f ∈ Ω₀, ∀ v, f v ∈ M v := fun f hf v => Fintype.mem_piFinset.1 hf v
  obtain ⟨f, hf, hfA⟩ : ∃ f ∈ Ω₀, ∀ i, ¬ A i f := by
    refine lll_fibres Ω₀ hΩ A Γ (4 * ℓ * m + 1) (1 / ((ℓ : ℝ) * ℓ)) (by omega) hΓ
      (by positivity) (final_numeric ℓ m hℓ hm) r ?_ ?_
    · -- determination
      rintro ⟨u, v, c⟩ ⟨u', v', c'⟩ hj _ f hf f' hf' hr
      simp only [Γ, mem_filter, mem_univ, true_and, not_and] at hj
      by_cases hx : u' = u ∨ u' = v ∨ v' = u ∨ v' = v
      · have hno := hj hx
        have : ∀ g ∈ Ω₀, ¬ A (u', v', c') g := by
          rintro g hg ⟨hadj, h1, h2⟩
          have e1 : g u' = c' := h1
          have e2 : g v' = c' := h2
          exact hno hadj (e1 ▸ hmem g hg u') (e2 ▸ hmem g hg v')
        exact ⟨fun h => absurd h (this f hf), fun h => absurd h (this f' hf')⟩
      · push Not at hx
        have e1 : f u' = f' u' := by
          have := congrFun hr u'
          simp only [r, hx.1, hx.2.1, or_self, if_false, Option.some.injEq] at this
          exact this
        have e2 : f v' = f' v' := by
          have := congrFun hr v'
          simp only [r, hx.2.2.1, hx.2.2.2, or_self, if_false, Option.some.injEq] at this
          exact this
        simp only [A, e1, e2]
    · -- fibre bound
      rintro ⟨u, v, c⟩ ψ
      classical
      by_cases hA : ∃ f₀ ∈ Ω₀, r (u, v, c) f₀ = ψ ∧ A (u, v, c) f₀
      · obtain ⟨f₀, hf₀, hr₀, hadj, hu₀, hv₀⟩ := hA
        have huv : u ≠ v := hadj.ne
        -- at most one outcome in the fibre lies in `A`
        have h1 : cnt Ω₀ (fun f => r (u, v, c) f = ψ ∧ A (u, v, c) f) ≤ 1 := by
          rw [cnt_eq]
          have : (Ω₀.filter (fun f => r (u, v, c) f = ψ ∧ A (u, v, c) f)).card ≤ 1 := by
            rw [card_le_one]
            intro f hf g hg
            simp only [mem_filter] at hf hg
            funext w
            by_cases hw : w = u ∨ w = v
            · rcases hw with rfl | rfl
              · rw [hf.2.2.2.1, hg.2.2.2.1]
              · rw [hf.2.2.2.2, hg.2.2.2.2]
            · have := congrFun (hf.2.1.trans hg.2.1.symm) w
              simp only [r, hw, if_false, Option.some.injEq] at this
              exact this
          exact_mod_cast this
        -- the fibre has at least `ℓ²` outcomes
        have h2 : (ℓ : ℝ) * ℓ ≤ cnt Ω₀ (fun f => r (u, v, c) f = ψ) := by
          rw [cnt_eq]
          have hinj : Set.InjOn (fun ab : α × α => Function.update (Function.update f₀ u ab.1) v ab.2)
              ↑(M u ×ˢ M v) := by
            rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
            have hu := congrFun h u
            have hv := congrFun h v
            simp only [Function.update_self, Function.update_of_ne huv] at hu hv
            simp only [hu, hv]
          have hmaps : ∀ ab ∈ M u ×ˢ M v, Function.update (Function.update f₀ u ab.1) v ab.2 ∈
              Ω₀.filter (fun f => r (u, v, c) f = ψ) := by
            rintro ⟨a, b⟩ hab
            rw [mem_product] at hab
            simp only [mem_filter, Ω₀, Fintype.mem_piFinset]
            refine ⟨fun w => ?_, ?_⟩
            · by_cases hwv : w = v
              · subst hwv; simpa using hab.2
              · by_cases hwu : w = u
                · subst hwu; simp [Function.update_of_ne hwv, hab.1]
                · simp [Function.update_of_ne hwv, Function.update_of_ne hwu, hmem f₀ hf₀ w]
            · rw [← hr₀]; funext w
              by_cases hw : w = u ∨ w = v
              · simp only [r, hw, if_true]
              · push Not at hw
                simp only [r, hw.1, hw.2, or_self, if_false, Function.update_of_ne hw.1,
                  Function.update_of_ne hw.2]
          have := card_le_card_of_injOn _ hmaps hinj
          rw [card_product, hMc, hMc] at this
          exact_mod_cast this
        have hpos : (0 : ℝ) < (ℓ : ℝ) * ℓ := by
          have : (6 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
          positivity
        calc cnt Ω₀ (fun f => r (u, v, c) f = ψ ∧ A (u, v, c) f) ≤ 1 := h1
          _ = 1 / ((ℓ : ℝ) * ℓ) * ((ℓ : ℝ) * ℓ) := by field_simp
          _ ≤ 1 / ((ℓ : ℝ) * ℓ) * cnt Ω₀ (fun f => r (u, v, c) f = ψ) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      · push Not at hA
        have : cnt Ω₀ (fun f => r (u, v, c) f = ψ ∧ A (u, v, c) f) ≤ 0 := by
          rw [cnt_eq]
          have : Ω₀.filter (fun f => r (u, v, c) f = ψ ∧ A (u, v, c) f) = ∅ :=
            filter_false_of_mem fun f hf h => hA f hf h.1 h.2
          rw [this]; simp
        exact le_trans this (mul_nonneg (by positivity) (cnt_nonneg _ _))

  refine ⟨f, fun v => hML v (hmem f hf v), fun u v huv hfe => hfA (u, v, f u) ⟨huv, rfl, ?_⟩⟩
  exact hfe.symm

end MolloyJohansson
