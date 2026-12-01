/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MolloyJohansson.LLL
public import MolloyJohansson.Product

/-! # Uniform independent choices from `{blank} ∪ s i`: the local estimate

Every coordinate `i : ι` chooses uniformly from `insertNone (s i)` (`none` = blank). This is the
conditional law of a uniformly random proper partial colouring on the neighbourhood of a vertex of
a triangle-free graph (Bernshteyn's observation (#)). We prove Molloy's coupon-collector estimate
(Lemma 3.6 of Bernshteyn):

* the expected number of surviving colours of a set `T` is at least `|T| exp(-|ι| / |T|)`
  (convexity), and the number of survivors has a Chernoff lower tail;
* a colour `c` survives and has more than `m` blank coordinates `i` with `c ∈ s i` with probability
  at most `2^{-(m+1)}`.
-/

@[expose] public section

namespace MolloyJohansson

open Finset Pseudorandom

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Uniform choice from `{blank} ∪ s i` (blank is `none`). -/
noncomputable def unifP (s : ι → Finset α) : ι → Option α → ℝ :=
  fun i a => if a ∈ insertNone (s i) then 1 / ((s i).card + 1 : ℝ) else 0

theorem sum_unifP_mul (s : ι → Finset α) (i : ι) (g : Option α → ℝ) :
    ∑ a, unifP s i a * g a = (g none + ∑ c ∈ s i, g (some c)) / ((s i).card + 1 : ℝ) := by
  unfold unifP
  simp_rw [ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, sum_insertNone, ← mul_sum, ← mul_add]
  field_simp

theorem unifP_isPMF (s : ι → Finset α) : IsPMF (unifP s) := by
  refine ⟨fun i a => by unfold unifP; split_ifs <;> positivity, fun i => ?_⟩
  have := sum_unifP_mul s i (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, mul_one] at this
  rw [this, add_comm]
  exact div_self (by positivity)

/-- The sample space of the uniform choices. -/
def choiceSpace (s : ι → Finset α) : Finset (ι → Option α) :=
  Fintype.piFinset fun i => insertNone (s i)

theorem card_choiceSpace (s : ι → Finset α) :
    ((choiceSpace s).card : ℝ) = ∏ i, ((s i).card + 1 : ℝ) := by
  unfold choiceSpace
  rw [Fintype.card_piFinset]
  push_cast
  simp [card_insertNone]

/-- Sums over the sample space are expectations under `unifP`. -/
theorem pE_unifP (s : ι → Finset α) (f : (ι → Option α) → ℝ) :
    pE (unifP s) f = (∑ x ∈ choiceSpace s, f x) / ∏ i, ((s i).card + 1 : ℝ) := by
  unfold pE pw unifP
  simp_rw [prod_ite_zero]
  rw [eq_div_iff (prod_ne_zero_iff.2 fun i _ => by positivity)]
  simp_rw [ite_mul, zero_mul, mem_univ, true_imp_iff]
  rw [← sum_filter, sum_mul]
  have hX : univ.filter (fun x : ι → Option α => ∀ i, x i ∈ insertNone (s i)) = choiceSpace s := by
    ext x; simp [choiceSpace, Fintype.mem_piFinset]
  rw [hX]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_div_distrib, prod_const_one]
  field_simp

theorem cnt_choiceSpace (s : ι → Finset α) (P : (ι → Option α) → Prop) [DecidablePred P] :
    cnt (choiceSpace s) P =
      ((choiceSpace s).card : ℝ) * pE (unifP s) (fun x => if P x then 1 else 0) := by
  rw [pE_unifP, card_choiceSpace, cnt_eq, sum_boole]
  have hN : (∏ i, ((s i).card + 1 : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
  field_simp

/-- Hitting probability of a colour under `unifP`. -/
theorem hitP_unifP (s : ι → Finset α) (i : ι) (c : α) :
    hitP id (unifP s) i c = if c ∈ s i then 1 / ((s i).card + 1 : ℝ) else 0 := by
  unfold hitP
  have : univ.filter (fun a : Option α => id a = some c) = {some c} := by
    ext a; simp
  rw [this, sum_singleton]
  unfold unifP
  simp

/-- `E[2^D 1(c survives)] = 1` gives the degree tail. -/
theorem deg_tail (s : ι → Finset α) (c : α) (m : ℕ) :
    pE (unifP s) (fun x => if (∀ i, x i ≠ some c) ∧
      m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card then 1 else 0) ≤
        (1 / 2 : ℝ) ^ (m + 1) := by
  set w : ι → Option α → ℝ := fun i a =>
    if a = some c then 0 else if a = none ∧ c ∈ s i then 2 else 1
  have hw0 : ∀ i a, 0 ≤ w i a := fun i a => by simp only [w]; split_ifs <;> norm_num
  have hpt : ∀ x : ι → Option α,
      (if (∀ i, x i ≠ some c) ∧ m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card
        then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ (m + 1) * ∏ i, w i (x i) := by
    intro x
    split_ifs with hx
    · obtain ⟨hs, hD⟩ := hx
      have : ∏ i, w i (x i) = ∏ i, (if x i = none ∧ c ∈ s i then (2 : ℝ) else 1) :=
        prod_congr rfl fun i _ => by simp only [w, if_neg (hs i)]
      rw [this, prod_ite, prod_const, prod_const_one, mul_one]
      rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hD
    · exact mul_nonneg (by positivity) (prod_nonneg fun i _ => hw0 i (x i))
  refine le_trans (pE_mono (unifP_isPMF s) hpt) ?_
  rw [pE_const_mul, pE_prod]
  have h1 : ∀ i, ∑ a, unifP s i a * w i a = 1 := by
    intro i
    rw [sum_unifP_mul, div_eq_one_iff_eq (by positivity)]
    have hs : ∑ c' ∈ s i, w i (some c') = (s i).card - (if c ∈ s i then 1 else 0) := by
      have : ∀ c' ∈ s i, w i (some c') = 1 - (if c' = c then 1 else 0) := by
        intro c' _; simp only [w]; by_cases h : c' = c <;> simp [h]
      rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq']
    have hn : w i none = if c ∈ s i then 2 else 1 := by simp [w]
    rw [hs, hn]; split_ifs <;> ring
  simp [h1]

/-- Molloy's convexity bound on the expected number of surviving colours. -/
theorem surv_mass_ge (s : ι → Finset α) (T : Finset α) (hT : T.Nonempty) :
    (T.card : ℝ) * Real.exp (-(Fintype.card ι : ℝ) / T.card) ≤
      ∑ c ∈ T, ∏ i, (1 - hitP id (unifP s) i c) := by
  set t : α → ℝ := fun c => ∑ i, (if c ∈ s i then 1 / ((s i).card : ℝ) else 0)
  -- (a) each survival probability is at least `exp (-t c)`
  have ha : ∀ c, Real.exp (-t c) ≤ ∏ i, (1 - hitP id (unifP s) i c) := by
    intro c
    simp only [t, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    rw [hitP_unifP]
    split_ifs with hc
    · have hn : (1 : ℝ) ≤ (s i).card := by exact_mod_cast card_pos.2 ⟨c, hc⟩
      have hn0 : (0 : ℝ) < (s i).card := by linarith
      have h1 : 1 + 1 / ((s i).card : ℝ) ≤ Real.exp (1 / (s i).card) := by
        have := Real.add_one_le_exp (1 / ((s i).card : ℝ)); linarith
      rw [Real.exp_neg]
      have h2 : 1 - 1 / (((s i).card : ℝ) + 1) = (1 + 1 / ((s i).card : ℝ))⁻¹ := by
        field_simp; ring
      rw [h2]
      exact inv_anti₀ (by positivity) h1
    · simp
  -- (b) the total of the exponents is at most `|ι|`
  have hb : ∑ c ∈ T, t c ≤ Fintype.card ι := by
    simp only [t]
    rw [sum_comm]
    calc ∑ i, ∑ c ∈ T, (if c ∈ s i then 1 / ((s i).card : ℝ) else 0) ≤ ∑ _i : ι, (1 : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          rcases (s i).eq_empty_or_nonempty with he | hne
          · simp [he]
          · have hpos : (0 : ℝ) < (s i).card := by exact_mod_cast card_pos.2 hne
            rw [mul_one_div, div_le_one hpos]
            exact_mod_cast card_le_card fun c hc => (mem_filter.1 hc).2
      _ = Fintype.card ι := by simp
  -- (c) convexity of `exp`
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast card_pos.2 hT
  have hc := (convexOn_exp).map_sum_le (t := T) (w := fun _ => 1 / (T.card : ℝ))
    (p := fun c => -t c) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hc
  rw [← mul_sum, ← mul_sum] at hc
  have hc' : (T.card : ℝ) * Real.exp (1 / T.card * ∑ c ∈ T, -t c) ≤ ∑ c ∈ T, Real.exp (-t c) := by
    have := mul_le_mul_of_nonneg_left hc hTpos.le
    rwa [← mul_assoc, mul_one_div_cancel hTpos.ne', one_mul] at this
  calc (T.card : ℝ) * Real.exp (-(Fintype.card ι : ℝ) / T.card)
      ≤ (T.card : ℝ) * Real.exp (1 / T.card * ∑ c ∈ T, -t c) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hTpos.le
        rw [sum_neg_distrib, neg_div, mul_neg, one_div_mul_eq_div]
        exact neg_le_neg (div_le_div_of_nonneg_right hb hTpos.le)
    _ ≤ ∑ c ∈ T, Real.exp (-t c) := hc'
    _ ≤ ∑ c ∈ T, ∏ i, (1 - hitP id (unifP s) i c) := sum_le_sum fun c _ => ha c

/-- **The local estimate.** In the uniform choice space, the proportion of outcomes in which fewer
than `ℓ` colours of `T` survive, or some surviving colour `c ∈ T` has more than `m` blank
coordinates `i` with `c ∈ s i`, is at most `2^ℓ exp(-μ₀/2) + |T| 2^{-(m+1)}`, for any
`μ₀ ≤ |T| exp(-Δ/|T|)` with `|ι| ≤ Δ`. -/
theorem local_estimate (s : ι → Finset α) (T : Finset α) (hT : T.Nonempty) (ℓ m : ℕ) (Δ μ₀ : ℝ)
    (hΔ : (Fintype.card ι : ℝ) ≤ Δ) (hμ : μ₀ ≤ (T.card : ℝ) * Real.exp (-Δ / T.card)) :
    cnt (choiceSpace s) (fun x => (survSet id T x).card < ℓ ∨
        ∃ c ∈ T, (∀ i, x i ≠ some c) ∧ m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card) ≤
      (2 ^ ℓ * Real.exp (-μ₀ / 2) + T.card * (1 / 2 : ℝ) ^ (m + 1)) * (choiceSpace s).card := by
  rw [cnt_choiceSpace, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hP := unifP_isPMF s
  have hpt : ∀ x : ι → Option α,
      (if (survSet id T x).card < ℓ ∨
        ∃ c ∈ T, (∀ i, x i ≠ some c) ∧ m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card
        then (1 : ℝ) else 0) ≤
      (if (survSet id T x).card < ℓ then 1 else 0) + ∑ c ∈ T,
        (if (∀ i, x i ≠ some c) ∧ m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card
          then 1 else 0) := by
    intro x
    have hs : ∀ c, (0 : ℝ) ≤ (if (∀ i, x i ≠ some c) ∧
        m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card then 1 else 0) := fun c => by
      split_ifs <;> norm_num
    split_ifs with h1 h2
    · linarith [sum_nonneg fun c (_ : c ∈ T) => hs c]
    · obtain ⟨c, hc, hcb⟩ := h1.resolve_left h2
      have := single_le_sum (f := fun c => (if (∀ i, x i ≠ some c) ∧
        m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card then (1 : ℝ) else 0))
        (fun c _ => hs c) hc
      simp only [if_pos hcb] at this
      linarith
    · linarith [sum_nonneg fun c (_ : c ∈ T) => hs c]
    · linarith [sum_nonneg fun c (_ : c ∈ T) => hs c]
  refine le_trans (pE_mono hP hpt) ?_
  rw [pE_add, pE_sum]
  refine add_le_add ?_ ?_
  · refine le_trans (pE_surv_lt_le id (unifP s) hP T ℓ) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg ?_) (by norm_num))
    refine le_trans hμ (le_trans ?_ (surv_mass_ge s T hT))
    have hTpos : (0 : ℝ) < T.card := by exact_mod_cast card_pos.2 hT
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hTpos.le
    exact div_le_div_of_nonneg_right (neg_le_neg hΔ) hTpos.le
  · calc ∑ c ∈ T, pE (unifP s) (fun x => if (∀ i, x i ≠ some c) ∧
          m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card then (1 : ℝ) else 0)
        ≤ ∑ _c ∈ T, (1 / 2 : ℝ) ^ (m + 1) := sum_le_sum fun c _ => deg_tail s c m
      _ = T.card * (1 / 2 : ℝ) ^ (m + 1) := by rw [sum_const, nsmul_eq_mul]

end MolloyJohansson
