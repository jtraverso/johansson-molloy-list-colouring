/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-! # A lopsided Lovász Local Lemma for uniform finite sample spaces

The sample space is a finite set `Ω₀` with the uniform (counting) measure, so probabilities are
cardinalities. Events `A i` are indexed by a finite type `ι`; each `i` has a set `Γ i` of at most
`d` "dependent" indices. The lopsided hypothesis asks that for every set `S` of indices disjoint
from `Γ i` and not containing `i`, the event `A i` has conditional probability at most `p` given
that none of the events in `S` occurs. If `e p (d + 1) ≤ 1` then some outcome avoids all events.

No independence is required (this is the form used by Bernshteyn for a uniformly random proper
partial colouring). `lll_fibres` derives the lopsided hypothesis from a fibrewise bound: if every
event `A j` with `j ∉ Γ i` is determined by a "restriction" `r i ω`, and in every fibre of `r i`
the event `A i` has relative frequency at most `p`, the hypothesis holds.
-/

@[expose] public section

namespace MolloyJohansson

open Finset

/-- Number of outcomes of `Ω₀` satisfying `P`, as a real number. -/
noncomputable def cnt {Ω : Type*} (Ω₀ : Finset Ω) (P : Ω → Prop) : ℝ := by
  classical exact ((Ω₀.filter P).card : ℝ)

theorem cnt_eq {Ω : Type*} (Ω₀ : Finset Ω) (P : Ω → Prop) [DecidablePred P] :
    cnt Ω₀ P = ((Ω₀.filter P).card : ℝ) := by
  unfold cnt
  congr 2
  exact Finset.filter_congr_decidable _ _ _

theorem cnt_nonneg {Ω : Type*} (Ω₀ : Finset Ω) (P : Ω → Prop) : 0 ≤ cnt Ω₀ P := by
  unfold cnt; positivity

theorem cnt_mono {Ω : Type*} (Ω₀ : Finset Ω) {P Q : Ω → Prop} (h : ∀ ω ∈ Ω₀, P ω → Q ω) :
    cnt Ω₀ P ≤ cnt Ω₀ Q := by
  classical
  rw [cnt_eq, cnt_eq]
  exact_mod_cast card_le_card fun ω hω => by
    simp only [mem_filter] at hω ⊢
    exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem cnt_congr {Ω : Type*} (Ω₀ : Finset Ω) {P Q : Ω → Prop} (h : ∀ ω ∈ Ω₀, P ω ↔ Q ω) :
    cnt Ω₀ P = cnt Ω₀ Q :=
  le_antisymm (cnt_mono Ω₀ fun ω hω => (h ω hω).1) (cnt_mono Ω₀ fun ω hω => (h ω hω).2)

/-- Splitting a count according to a second predicate. -/
theorem cnt_split {Ω : Type*} (Ω₀ : Finset Ω) (P Q : Ω → Prop) :
    cnt Ω₀ P = cnt Ω₀ (fun ω => P ω ∧ Q ω) + cnt Ω₀ (fun ω => P ω ∧ ¬ Q ω) := by
  classical
  rw [cnt_eq, cnt_eq, cnt_eq]
  have h := card_filter_add_card_filter_not (s := Ω₀.filter P) Q
  rw [filter_filter, filter_filter] at h
  exact_mod_cast h.symm

theorem cnt_pos_iff {Ω : Type*} (Ω₀ : Finset Ω) (P : Ω → Prop) :
    0 < cnt Ω₀ P ↔ ∃ ω ∈ Ω₀, P ω := by
  classical
  rw [cnt_eq]
  constructor
  · intro h
    have : 0 < (Ω₀.filter P).card := by exact_mod_cast h
    obtain ⟨ω, hω⟩ := card_pos.1 this
    exact ⟨ω, (mem_filter.1 hω).1, (mem_filter.1 hω).2⟩
  · rintro ⟨ω, hω, hP⟩
    have : 0 < (Ω₀.filter P).card := card_pos.2 ⟨ω, mem_filter.2 ⟨hω, hP⟩⟩
    exact_mod_cast this

section LLL

variable {Ω ι : Type*} [DecidableEq ι]

/-- `(d/(d+1))^d ≥ e⁻¹`. -/
theorem one_sub_inv_pow_ge (d : ℕ) (hd : 1 ≤ d) :
    Real.exp (-1) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 1 - 1 / ((d : ℝ) + 1) = (1 + 1 / (d : ℝ))⁻¹ := by
    field_simp; ring
  rw [h1, inv_pow]
  have h2 : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := by
    calc (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / d)) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          have := Real.add_one_le_exp (1 / (d : ℝ)); linarith
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) h2

/-- The main induction of the Local Lemma: every avoidance count is positive and every event has
conditional frequency at most `1/(d+1)` given that the events of `S` are avoided. -/
theorem lll_claim (Ω₀ : Finset Ω) (hΩ : Ω₀.Nonempty) (A : ι → Ω → Prop) (Γ : ι → Finset ι)
    (d : ℕ) (p : ℝ) (hd : 1 ≤ d) (hΓ : ∀ i, (Γ i).card ≤ d)
    (hp : Real.exp 1 * p * (d + 1) ≤ 1)
    (hA : ∀ i (S : Finset ι), i ∉ S → Disjoint S (Γ i) →
      cnt Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S, ¬ A j ω) ≤ p * cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω)) :
    ∀ n (S : Finset ι), S.card = n → 0 < cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω) ∧
      ∀ i, i ∉ S → cnt Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S, ¬ A j ω) ≤
        1 / ((d : ℝ) + 1) * cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω) := by
  set x : ℝ := 1 / ((d : ℝ) + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hx1' : x < 1 := by
    rw [hx, div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  -- removing one more event
  have hins : ∀ (S : Finset ι) (j : ι), j ∉ S →
      cnt Ω₀ (fun ω => ∀ k ∈ insert j S, ¬ A k ω) =
        cnt Ω₀ (fun ω => ∀ k ∈ S, ¬ A k ω) - cnt Ω₀ (fun ω => A j ω ∧ ∀ k ∈ S, ¬ A k ω) := by
    intro S j _
    rw [cnt_split Ω₀ (fun ω => ∀ k ∈ S, ¬ A k ω) (A j)]
    have e1 : cnt Ω₀ (fun ω => ∀ k ∈ insert j S, ¬ A k ω) =
        cnt Ω₀ (fun ω => (∀ k ∈ S, ¬ A k ω) ∧ ¬ A j ω) :=
      cnt_congr Ω₀ fun ω _ => by simp only [mem_insert, forall_eq_or_imp]; tauto
    have e2 : cnt Ω₀ (fun ω => A j ω ∧ ∀ k ∈ S, ¬ A k ω) =
        cnt Ω₀ (fun ω => (∀ k ∈ S, ¬ A k ω) ∧ A j ω) :=
      cnt_congr Ω₀ fun ω _ => by tauto
    rw [e1, e2]; ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS
  -- positivity
  have hpos : 0 < cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω) := by
    rcases S.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · subst h
      rw [cnt_pos_iff]
      obtain ⟨ω, hω⟩ := hΩ
      exact ⟨ω, hω, by simp⟩
    · have hT : (S.erase j).card < n := by
        rw [← hS]; exact card_erase_lt_of_mem hj
      obtain ⟨hTpos, hTb⟩ := ih _ hT (S.erase j) rfl
      have hjT : j ∉ S.erase j := notMem_erase j S
      have := hins (S.erase j) j hjT
      rw [insert_erase hj] at this
      rw [this]
      have hb := hTb j hjT
      nlinarith
  refine ⟨hpos, fun i hi => ?_⟩
  set S2 := S.filter (fun j => j ∉ Γ i) with hS2
  set S1 := S.filter (fun j => j ∈ Γ i) with hS1
  -- product bound on removing the events of `S1`
  have hchain : ∀ T ⊆ S1, (1 - x) ^ T.card * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω) ≤
      cnt Ω₀ (fun ω => ∀ j ∈ S2 ∪ T, ¬ A j ω) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert j T hjT ihT =>
      intro hsub
      have hjS1 : j ∈ S1 := hsub (mem_insert_self j T)
      have hTS1 : T ⊆ S1 := fun k hk => hsub (mem_insert_of_mem hk)
      have hjS : j ∈ S := (mem_filter.1 hjS1).1
      have hjΓ : j ∈ Γ i := (mem_filter.1 hjS1).2
      have hjU : j ∉ S2 ∪ T := by
        simp only [mem_union, not_or]
        exact ⟨fun h => (mem_filter.1 h).2 hjΓ, hjT⟩
      have hsubS : S2 ∪ T ⊆ S.erase j := by
        intro k hk
        rcases mem_union.1 hk with hk | hk
        · exact mem_erase.2 ⟨fun h => hjU (h ▸ mem_union_left _ hk), (mem_filter.1 hk).1⟩
        · exact mem_erase.2 ⟨fun h => hjT (h ▸ hk), (mem_filter.1 (hTS1 hk)).1⟩
      have hcard : (S2 ∪ T).card < n := by
        rw [← hS]
        exact lt_of_le_of_lt (card_le_card hsubS) (card_erase_lt_of_mem hjS)
      obtain ⟨_, hUb⟩ := ih _ hcard (S2 ∪ T) rfl
      have hb := hUb j hjU
      have heq : S2 ∪ insert j T = insert j (S2 ∪ T) := by
        ext k; simp only [mem_union, mem_insert]; tauto
      rw [heq, hins _ j hjU, card_insert_of_notMem hjT, pow_succ]
      have := ihT hTS1
      have hc0 := cnt_nonneg Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω)
      have hpow0 : 0 ≤ (1 - x) ^ T.card := pow_nonneg (by linarith) _
      nlinarith
  have hS21 : S2 ∪ S1 = S := by
    ext k; simp only [hS2, hS1, mem_union, mem_filter]; tauto
  have hmain := hchain S1 (subset_refl _)
  rw [hS21] at hmain
  have hS1card : S1.card ≤ d :=
    le_trans (card_le_card fun k hk => (mem_filter.1 hk).2) (hΓ i)
  have hpow : Real.exp (-1) ≤ (1 - x) ^ S1.card :=
    le_trans (one_sub_inv_pow_ge d hd) (pow_le_pow_of_le_one (by linarith) (by linarith) hS1card)
  have hi2 : i ∉ S2 := fun h => hi (mem_filter.1 h).1
  have hdisj : Disjoint S2 (Γ i) := by
    rw [disjoint_left]; intro k hk; exact (mem_filter.1 hk).2
  have hAS2 := hA i S2 hi2 hdisj
  have hmono : cnt Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S, ¬ A j ω) ≤
      cnt Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S2, ¬ A j ω) :=
    cnt_mono Ω₀ fun ω _ h => ⟨h.1, fun j hj => h.2 j (mem_filter.1 hj).1⟩
  have hB2 := cnt_nonneg Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω)
  have hp0 : 0 ≤ p ∨ p < 0 := le_or_gt 0 p
  -- p * B2 ≤ p * e * B_S ≤ x * B_S
  have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hepos := Real.exp_pos 1
  have hxe : Real.exp 1 * p ≤ x := by
    rw [hx, le_div_iff₀ (by positivity)]; linarith
  rcases hp0 with hp0 | hp0
  · have h1 : Real.exp (-1) * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω) ≤
        cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω) :=
      le_trans (mul_le_mul_of_nonneg_right hpow hB2) hmain
    have h2 : p * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω) ≤
        Real.exp 1 * p * cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω) := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hepos.le hp0)
      calc p * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω)
          = Real.exp 1 * p * (Real.exp (-1) * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω)) := by
            rw [show Real.exp 1 * p * (Real.exp (-1) * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω)) =
              (Real.exp 1 * Real.exp (-1)) * (p * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω)) by ring,
              he, one_mul]
        _ ≤ _ := this
    have h3 := mul_le_mul_of_nonneg_right hxe hpos.le
    linarith
  · have : cnt Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S2, ¬ A j ω) ≤ 0 := by nlinarith
    have := cnt_nonneg Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S, ¬ A j ω)
    nlinarith

/-- **Lopsided Lovász Local Lemma** (symmetric form, uniform finite sample space). -/
theorem lopsided_lll [Fintype ι] (Ω₀ : Finset Ω) (hΩ : Ω₀.Nonempty) (A : ι → Ω → Prop)
    (Γ : ι → Finset ι) (d : ℕ) (p : ℝ) (hd : 1 ≤ d) (hΓ : ∀ i, (Γ i).card ≤ d)
    (hp : Real.exp 1 * p * (d + 1) ≤ 1)
    (hA : ∀ i (S : Finset ι), i ∉ S → Disjoint S (Γ i) →
      cnt Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S, ¬ A j ω) ≤ p * cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω)) :
    ∃ ω ∈ Ω₀, ∀ i, ¬ A i ω := by
  obtain ⟨h, _⟩ := lll_claim Ω₀ hΩ A Γ d p hd hΓ hp hA _ univ rfl
  obtain ⟨ω, hω, hA'⟩ := (cnt_pos_iff _ _).1 h
  exact ⟨ω, hω, fun i => hA' i (mem_univ i)⟩

/-- A fibrewise frequency bound gives a conditional frequency bound for every event that is
constant on the fibres. -/
theorem cnt_le_of_fibres {Ω' : Type*} (Ω₀ : Finset Ω) (r : Ω → Ω') (P B : Ω → Prop) (p : ℝ)
    (hp : 0 ≤ p) (hB : ∀ ω ∈ Ω₀, ∀ ω' ∈ Ω₀, r ω = r ω' → (B ω ↔ B ω'))
    (hfib : ∀ ψ, cnt Ω₀ (fun ω => r ω = ψ ∧ P ω) ≤ p * cnt Ω₀ (fun ω => r ω = ψ)) :
    cnt Ω₀ (fun ω => P ω ∧ B ω) ≤ p * cnt Ω₀ B := by
  classical
  set t := Ω₀.image r
  have key : ∀ (Q : Ω → Prop), cnt Ω₀ Q =
      ∑ ψ ∈ t, cnt Ω₀ (fun ω => r ω = ψ ∧ Q ω) := by
    intro Q
    rw [cnt_eq]
    rw [card_eq_sum_card_fiberwise (f := r) (t := t)
      (fun ω hω => mem_image_of_mem r (mem_filter.1 hω).1)]
    push_cast
    refine sum_congr rfl fun ψ _ => ?_
    rw [cnt_eq, filter_filter]
    congr 2
    ext ω; simp only [mem_filter]; tauto
  rw [key (fun ω => P ω ∧ B ω), key B, mul_sum]
  refine sum_le_sum fun ψ _ => ?_
  by_cases h : ∃ ω₀ ∈ Ω₀, r ω₀ = ψ ∧ B ω₀
  · obtain ⟨ω₀, hω₀, hr, hB0⟩ := h
    have e1 : cnt Ω₀ (fun ω => r ω = ψ ∧ P ω ∧ B ω) = cnt Ω₀ (fun ω => r ω = ψ ∧ P ω) :=
      cnt_congr Ω₀ fun ω hω => by
        constructor
        · exact fun h => ⟨h.1, h.2.1⟩
        · exact fun h => ⟨h.1, h.2, (hB ω hω ω₀ hω₀ (h.1.trans hr.symm)).2 hB0⟩
    have e2 : cnt Ω₀ (fun ω => r ω = ψ ∧ B ω) = cnt Ω₀ (fun ω => r ω = ψ) :=
      cnt_congr Ω₀ fun ω hω => by
        constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, (hB ω hω ω₀ hω₀ (h.trans hr.symm)).2 hB0⟩
    rw [e1, e2]; exact hfib ψ
  · push Not at h
    have e1 : cnt Ω₀ (fun ω => r ω = ψ ∧ P ω ∧ B ω) = 0 := by
      have : cnt Ω₀ (fun ω => r ω = ψ ∧ P ω ∧ B ω) ≤ cnt Ω₀ (fun _ => False) :=
        cnt_mono Ω₀ fun ω hω hh => h ω hω hh.1 hh.2.2
      have h0 : cnt Ω₀ (fun _ => False) = 0 := by simp [cnt]
      linarith [cnt_nonneg Ω₀ (fun ω => r ω = ψ ∧ P ω ∧ B ω)]
    rw [e1]
    exact mul_nonneg hp (cnt_nonneg _ _)

/-- **Lopsided Local Lemma via fibres.** Each index `i` comes with a restriction map `r i`; every
event `A j` with `j ∉ Γ i`, `j ≠ i` is constant on the fibres of `r i` (inside `Ω₀`), and `A i`
has relative frequency at most `p` in every fibre of `r i`. -/
theorem lll_fibres [Fintype ι] {Ω' : Type*} (Ω₀ : Finset Ω) (hΩ : Ω₀.Nonempty)
    (A : ι → Ω → Prop) (Γ : ι → Finset ι) (d : ℕ) (p : ℝ) (hd : 1 ≤ d)
    (hΓ : ∀ i, (Γ i).card ≤ d) (hp0 : 0 ≤ p) (hp : Real.exp 1 * p * (d + 1) ≤ 1)
    (r : ι → Ω → Ω')
    (hdet : ∀ i j, j ∉ Γ i → j ≠ i → ∀ ω ∈ Ω₀, ∀ ω' ∈ Ω₀, r i ω = r i ω' → (A j ω ↔ A j ω'))
    (hfib : ∀ i ψ, cnt Ω₀ (fun ω => r i ω = ψ ∧ A i ω) ≤ p * cnt Ω₀ (fun ω => r i ω = ψ)) :
    ∃ ω ∈ Ω₀, ∀ i, ¬ A i ω := by
  refine lopsided_lll Ω₀ hΩ A Γ d p hd hΓ hp fun i S hiS hdisj => ?_
  refine cnt_le_of_fibres Ω₀ (r i) (A i) _ p hp0 (fun ω hω ω' hω' hr => ?_) (hfib i)
  have : ∀ j ∈ S, (A j ω ↔ A j ω') := fun j hj =>
    hdet i j (disjoint_left.1 hdisj hj) (fun h => hiS (h ▸ hj)) ω hω ω' hω' hr
  constructor
  · intro h j hj; rw [← this j hj]; exact h j hj
  · intro h j hj; rw [this j hj]; exact h j hj

end LLL

end MolloyJohansson
