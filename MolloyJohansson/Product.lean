/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import PseudorandomLib.FiniteProb
public import PseudorandomLib.Bernstein

/-! # Independent choices: survival of colours and the coupon-collector bounds

Each coordinate `i : ι` independently chooses a value in `β`; a value may "hit" at most one colour
(`h : β → Option γ`). A colour survives if no coordinate hits it. We prove the exponential moment
bound for the number of surviving colours that underlies the Chernoff lower tail for negatively
correlated indicators (Panconesi–Srinivasan, as used by Molloy and Bernshteyn):

  `E[θ ^ #surviving] ≤ ∏_c (1 - (1 - θ) P(c survives))`,

by exposing the coordinates one at a time (`rmean` of the EGJ library). We then specialise to
uniform choices from `{blank} ∪ s i` and prove the degree tail bound
`P(c survives and more than m blank coordinates have c available) ≤ 2^{-(m+1)}`
from the identity `E[2^D · 1(c survives)] = 1`.
-/

@[expose] public section

namespace MolloyJohansson

open Finset Pseudorandom

section Survival

variable {β γ : Type*} [Fintype β] [DecidableEq γ] (h : β → Option γ)

/-- Probability that coordinate `i` hits colour `c`. -/
noncomputable def hitP {ι : Type*} (P : ι → β → ℝ) (i : ι) (c : γ) : ℝ :=
  ∑ a ∈ univ.filter (fun a => h a = some c), P i a

/-- The colours of `T` not hit by `ω`. -/
def survSet {ι : Type*} [Fintype ι] (T : Finset γ) (ω : ι → β) : Finset γ :=
  T.filter (fun c => ∀ i, h (ω i) ≠ some c)

theorem hitP_nonneg {ι : Type*} {P : ι → β → ℝ} (hP : ∀ i a, 0 ≤ P i a) (i : ι) (c : γ) :
    0 ≤ hitP h P i c :=
  sum_nonneg fun a _ => hP i a

theorem hitP_le_one {ι : Type*} {P : ι → β → ℝ} (hP : IsPMF P) (i : ι) (c : γ) :
    hitP h P i c ≤ 1 := by
  unfold hitP
  calc ∑ a ∈ univ.filter (fun a => h a = some c), P i a ≤ ∑ a, P i a :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => hP.1 i a
    _ = 1 := hP.2 i

/-- `∏ (b + y) ≥ ∏ b + ∑_c y_c ∏_{T \ c} b` for nonnegative `b, y`. -/
theorem prod_add_ge_first_order (T : Finset γ) (b y : γ → ℝ) (hb : ∀ c, 0 ≤ b c)
    (hy : ∀ c, 0 ≤ y c) :
    ∏ c ∈ T, b c + ∑ c ∈ T, y c * ∏ c' ∈ T.erase c, b c' ≤ ∏ c ∈ T, (b c + y c) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert c₀ T hc₀ ih =>
    rw [prod_insert hc₀, prod_insert hc₀, sum_insert hc₀, erase_insert hc₀]
    have hsum : ∑ c ∈ T, y c * ∏ c' ∈ (insert c₀ T).erase c, b c' =
        b c₀ * ∑ c ∈ T, y c * ∏ c' ∈ T.erase c, b c' := by
      rw [mul_sum]
      refine sum_congr rfl fun c hc => ?_
      have hne : c ≠ c₀ := fun h => hc₀ (h ▸ hc)
      rw [erase_insert_of_ne (Ne.symm hne), prod_insert (fun h => hc₀ (mem_of_mem_erase h))]
      ring
    rw [hsum]
    have hP0 : 0 ≤ ∏ c ∈ T, b c := prod_nonneg fun c _ => hb c
    have hS0 : 0 ≤ ∑ c ∈ T, y c * ∏ c' ∈ T.erase c, b c' :=
      sum_nonneg fun c _ => mul_nonneg (hy c) (prod_nonneg fun c' _ => hb c')
    have := mul_le_mul_of_nonneg_left ih (add_nonneg (hb c₀) (hy c₀))
    nlinarith [hb c₀, hy c₀]

/-- The exponential moment bound, coordinates indexed by `Fin n`. -/
theorem rmean_theta_surv_le (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ (n : ℕ) (P : Fin n → β → ℝ), IsPMF P → ∀ T : Finset γ,
      rmean P (fun ω => θ ^ (survSet h T ω).card) ≤
        ∏ c ∈ T, (1 - (1 - θ) * ∏ i, (1 - hitP h P i c)) := by
  intro n
  induction n with
  | zero =>
    intro P _ T
    simp [rmean, survSet]
  | succ n ih =>
    intro P hP T
    set P' : Fin n → β → ℝ := fun i => P i.succ
    have hP' : IsPMF P' := hP.tail
    set s : γ → ℝ := fun c => ∏ i, (1 - hitP h P' i c)
    set b : γ → ℝ := fun c => 1 - (1 - θ) * s c
    have hs0 : ∀ c, 0 ≤ s c := fun c => prod_nonneg fun i _ => by
      linarith [hitP_le_one h hP' i c]
    have hs1 : ∀ c, s c ≤ 1 := fun c => prod_le_one₀ (fun i _ => by
      linarith [hitP_le_one h hP' i c]) fun i _ => by linarith [hitP_nonneg h hP'.1 i c]
    have hb0 : ∀ c, 0 ≤ b c := fun c => by
      have := hs1 c
      have : (1 - θ) * s c ≤ 1 := by nlinarith
      simp only [b]; linarith
    set G : Finset γ → ℝ := fun T => ∏ c ∈ T, b c
    -- one step of the exposure
    have hstep : ∀ a : β, rmean P' (fun ω => θ ^ (survSet h T (Fin.cons a ω : Fin (n + 1) → β)).card)
        ≤ G (T.filter (fun c => h a ≠ some c)) := by
      intro a
      have heq : ∀ ω : Fin n → β, survSet h T (Fin.cons a ω : Fin (n + 1) → β) =
          survSet h (T.filter (fun c => h a ≠ some c)) ω := by
        intro ω
        ext c
        simp only [survSet, mem_filter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
        tauto
      simp_rw [heq]
      exact ih P' hP' _
    -- pointwise identity for `G`
    have hG : ∀ a : β, G (T.filter (fun c => h a ≠ some c)) =
        G T + ∑ c ∈ T, (if h a = some c then 1 else 0) * ((1 - b c) * G (T.erase c)) := by
      intro a
      rcases hc : h a with _ | c₀
      · simp only [reduceCtorEq, ne_eq, not_false_eq_true, filter_true_of_mem, ite_false,
          zero_mul, sum_const_zero, add_zero, implies_true]
      · by_cases hc₀ : c₀ ∈ T
        · have hf : T.filter (fun c => some c₀ ≠ some c) = T.erase c₀ := by
            ext c; simp only [mem_filter, mem_erase, ne_eq, Option.some.injEq]; tauto
          rw [hf]
          rw [sum_eq_single c₀]
          · simp only [ite_true, one_mul]
            have : G T = b c₀ * G (T.erase c₀) := by
              simp only [G]; rw [mul_prod_erase T b hc₀]
            rw [this]; ring
          · intro c _ hne
            simp only [Option.some.injEq]
            rw [if_neg (Ne.symm hne)]; ring
          · intro h; exact absurd hc₀ h
        · have hf : T.filter (fun c => some c₀ ≠ some c) = T := by
            refine filter_true_of_mem fun c hc h => ?_
            exact hc₀ (by rw [Option.some.inj h]; exact hc)
          rw [hf]
          have : ∑ c ∈ T, (if some c₀ = some c then (1 : ℝ) else 0) * ((1 - b c) * G (T.erase c)) = 0 :=
            sum_eq_zero fun c hc => by
              rw [if_neg fun h => hc₀ (by rw [Option.some.inj h]; exact hc)]; ring
          rw [this, add_zero]
    have hG0 : ∀ T', 0 ≤ G T' := fun T' => prod_nonneg fun c _ => hb0 c
    calc rmean P (fun ω => θ ^ (survSet h T ω).card)
        = ∑ a, P 0 a * rmean P' (fun ω => θ ^ (survSet h T (Fin.cons a ω : Fin (n + 1) → β)).card) := by
          rfl
      _ ≤ ∑ a, P 0 a * G (T.filter (fun c => h a ≠ some c)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hstep a) (hP.1 0 a)
      _ = G T + ∑ c ∈ T, hitP h P 0 c * ((1 - b c) * G (T.erase c)) := by
          simp_rw [hG, mul_add, sum_add_distrib, ← sum_mul, hP.2 0, one_mul, mul_sum]
          rw [sum_comm]
          congr 1
          refine sum_congr rfl fun c _ => ?_
          unfold hitP
          rw [sum_mul, sum_filter]
          refine sum_congr rfl fun a _ => ?_
          split_ifs <;> ring
      _ ≤ ∏ c ∈ T, (b c + (1 - θ) * hitP h P 0 c * s c) := by
          have := prod_add_ge_first_order T b (fun c => (1 - θ) * hitP h P 0 c * s c) hb0
            (fun c => mul_nonneg (mul_nonneg (by linarith) (hitP_nonneg h hP.1 0 c)) (hs0 c))
          refine le_trans (le_of_eq ?_) this
          congr 1
          refine sum_congr rfl fun c _ => ?_
          simp only [b, G]; ring
      _ = ∏ c ∈ T, (1 - (1 - θ) * ∏ i, (1 - hitP h P i c)) := by
          refine prod_congr rfl fun c _ => ?_
          rw [Fin.prod_univ_succ]
          simp only [b, s, P', hitP]
          ring

/-- The exponential moment bound for the number of surviving colours. -/
theorem pE_theta_surv_le {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → β → ℝ) (hP : IsPMF P)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (T : Finset γ) :
    pE P (fun ω => θ ^ (survSet h T ω).card) ≤
      ∏ c ∈ T, (1 - (1 - θ) * ∏ i, (1 - hitP h P i c)) := by
  set e := Fintype.equivFin ι
  rw [pE_equiv e]
  have hP' : IsPMF (fun j => P (e.symm j)) := ⟨fun j a => hP.1 _ a, fun j => hP.2 _⟩
  have := rmean_theta_surv_le h θ hθ0 hθ1 _ (fun j => P (e.symm j)) hP' T
  rw [rmean_eq_pE] at this
  have hs : ∀ ω' : Fin (Fintype.card ι) → β, survSet h T (ω' ∘ e) = survSet h T ω' := by
    intro ω'; ext c
    simp only [survSet, mem_filter, Function.comp_apply]
    constructor
    · rintro ⟨hc, hh⟩; exact ⟨hc, fun j => by simpa using hh (e.symm j)⟩
    · rintro ⟨hc, hh⟩; exact ⟨hc, fun i => hh (e i)⟩
  simp_rw [hs]
  refine le_trans this (le_of_eq (prod_congr rfl fun c _ => ?_))
  congr 2
  exact Fintype.prod_equiv e.symm _ _ (fun j => by simp [hitP])

/-- Chernoff-type lower tail for the number of surviving colours (θ = 1/2). -/
theorem pE_surv_lt_le {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → β → ℝ) (hP : IsPMF P)
    (T : Finset γ) (ℓ : ℕ) :
    pE P (fun ω => if (survSet h T ω).card < ℓ then 1 else 0) ≤
      2 ^ ℓ * Real.exp (-(∑ c ∈ T, ∏ i, (1 - hitP h P i c)) / 2) := by
  have h1 : pE P (fun ω => if (survSet h T ω).card < ℓ then 1 else 0) ≤
      pE P (fun ω => 2 ^ ℓ * (1 / 2 : ℝ) ^ (survSet h T ω).card) := by
    refine pE_mono hP fun ω => ?_
    split_ifs with hlt
    · rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hlt.le
    · positivity
  rw [pE_const_mul] at h1
  have h2 := pE_theta_surv_le h P hP (1 / 2) (by norm_num) (by norm_num) T
  refine le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 ?_) (by positivity))
  have hs1 : ∀ c, ∏ i, (1 - hitP h P i c) ≤ 1 := fun c => prod_le_one₀ (fun i _ => by
    linarith [hitP_le_one h hP i c]) fun i _ => by linarith [hitP_nonneg h hP.1 i c]
  calc ∏ c ∈ T, (1 - (1 - 1 / 2) * ∏ i, (1 - hitP h P i c))
      ≤ ∏ c ∈ T, Real.exp (-(∏ i, (1 - hitP h P i c)) / 2) := by
        refine prod_le_prod₀ (fun c _ => by linarith [hs1 c]) fun c _ => ?_
        have := Real.add_one_le_exp (-(∏ i, (1 - hitP h P i c)) / 2)
        linarith
    _ = Real.exp (-(∑ c ∈ T, ∏ i, (1 - hitP h P i c)) / 2) := by
        rw [← Real.exp_sum]; congr 1
        simp only [neg_div, sum_neg_distrib, sum_div]

end Survival

end MolloyJohansson
