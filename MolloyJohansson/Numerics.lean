/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-! # The numerical conditions

For `0 < ε ≤ 1` put `a = ε / (4 (1 + ε))` and suppose `Δ ≥ (1000 / a²)^(1/a)`. With
`x = (1 + ε) Δ / ln Δ`, `K = ⌈x⌉`, `ℓ = ⌊Δ^{2a}⌋`, `m = ⌊ℓ / 16⌋` and `μ₀ = x exp(-Δ/x)` we check
all inequalities used by the proof: `6 ≤ ℓ`, `16 m ≤ ℓ`, `μ₀ ≤ K exp(-Δ/K)` and the Local Lemma
condition `e p (D + 1) ≤ 1` for `p = 2^ℓ exp(-μ₀/2) + K 2^{-(m+1)}`, `D = Δ (1 + Δ + Δ²)`.
-/

@[expose] public section

namespace MolloyJohansson

open Real

/-- Polynomial inequality behind the first half of the Local Lemma condition. -/
theorem poly_ineq1 (a y : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (hy : 1000 / a ^ 2 ≤ y) :
    y ^ 2 + 3 * y / a + 4 ≤ a * y ^ 3 / 2 := by
  have hY : 1000 ≤ 1000 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hy0 : 1000 ≤ y := le_trans hY hy
  have hay : 1000 / a ≤ a * y := by
    rw [div_le_iff₀ ha0]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < a ^ 2)).1 hy
    nlinarith
  have h1000a : 1000 ≤ 1000 / a := by rw [le_div_iff₀ ha0]; nlinarith
  have h3 : 3 * y / a ≤ y ^ 2 := by
    rw [div_le_iff₀ ha0]
    nlinarith
  have h4 : a * y ^ 3 / 2 = (a * y) * y ^ 2 / 2 := by ring
  rw [h4]
  nlinarith

/-- Polynomial inequality behind the second half of the Local Lemma condition. -/
theorem poly_ineq2 (a y : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (hy : 1000 / a ^ 2 ≤ y) :
    128 * y / a + 129 ≤ y ^ 2 := by
  have hY : 1000 ≤ 1000 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hy0 : 1000 ≤ y := le_trans hY hy
  have hya : 1000 / a ≤ y := by
    refine le_trans ?_ hy
    rw [div_le_div_iff₀ ha0 (by positivity)]
    nlinarith
  have : 128 * y / a ≤ 128 / 1000 * y ^ 2 := by
    rw [div_le_iff₀ ha0]
    have := (div_le_iff₀ ha0).1 hya
    nlinarith
  nlinarith

theorem eight_e_le : 8 * exp 1 ≤ exp 4 := by
  have h4 : exp 4 = exp 1 * exp 1 ^ 3 := by rw [← pow_succ', ← Real.exp_nat_mul]; norm_num
  have h1 : (2.7 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (8 : ℝ) ≤ exp 1 ^ 3 :=
    calc (8 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  rw [h4]
  calc 8 * exp 1 ≤ exp 1 ^ 3 * exp 1 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos 1).le
    _ = exp 1 * exp 1 ^ 3 := mul_comm _ _

/-- `(1/2)^n ≤ exp(-n/2)`. -/
theorem half_pow_le (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ exp (-(n : ℝ) / 2) := by
  have h : (1 / 2 : ℝ) ≤ exp (-1 / 2) := by
    have h2 : exp (1 / 2) ≤ 2 := by
      have := Real.log_two_gt_d9
      calc exp (1 / 2) ≤ exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 2 := Real.exp_log (by norm_num)
    have e : exp (-1 / 2) = (exp (1 / 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [e]
    calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div 2
      _ ≤ (exp (1 / 2))⁻¹ := inv_anti₀ (Real.exp_pos _) h2
  calc (1 / 2 : ℝ) ^ n ≤ exp (-1 / 2) ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = exp (-(n : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- The second half of the Local Lemma condition. -/
theorem half_B (K Δ m : ℕ) (Lg y a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (hyY : 1000 / a ^ 2 ≤ y)
    (hL4 : 4 ≤ Lg) (hLy : Lg ≤ y / a) (hΔexp : (Δ : ℝ) = exp Lg) (hKΔ : (K : ℝ) ≤ Δ)
    (hm : y ^ 2 - 1 < 16 * ((m : ℝ) + 1)) :
    exp 1 * (K * (1 / 2 : ℝ) ^ (m + 1)) * (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
  have hΔ1 : (1 : ℝ) ≤ Δ := by rw [hΔexp]; exact Real.one_le_exp (by linarith)
  have hD : (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) ≤ 4 * (Δ : ℝ) ^ 3 := by
    push_cast; nlinarith
  have hhalf := half_pow_le (m + 1)
  have hpoly := poly_ineq2 a y ha0 ha1 hyY
  have h4L : 4 * Lg ≤ 4 * y / a := by
    have := mul_le_mul_of_nonneg_left hLy (by norm_num : (0 : ℝ) ≤ 4)
    linarith [show 4 * (y / a) = 4 * y / a by ring]
  have hexp : exp (4 * Lg) * exp (-((m + 1 : ℕ) : ℝ) / 2) ≤ exp (-4) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    push_cast
    have : 128 * y / a = 32 * (4 * y / a) := by ring
    linarith
  have hΔ4 : (Δ : ℝ) ^ 4 = exp (4 * Lg) := by rw [hΔexp, ← Real.exp_nat_mul]; norm_num
  have he : exp 1 * exp (-4) ≤ 1 / 8 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 4)]; linarith [eight_e_le]
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc exp 1 * (K * (1 / 2 : ℝ) ^ (m + 1)) * (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1)
      ≤ exp 1 * ((Δ : ℝ) * exp (-((m + 1 : ℕ) : ℝ) / 2)) * (4 * (Δ : ℝ) ^ 3) := by
        gcongr
    _ = 4 * exp 1 * ((Δ : ℝ) ^ 4 * exp (-((m + 1 : ℕ) : ℝ) / 2)) := by ring
    _ ≤ 4 * exp 1 * exp (-4) := by rw [hΔ4]; gcongr
    _ ≤ 1 / 2 := by nlinarith [Real.exp_pos 1, Real.exp_pos (-4)]

/-- The numerical package. -/
theorem numerics (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (Δ : ℕ)
    (hΔ : (1000 / (ε / (4 * (1 + ε))) ^ 2) ^ (1 / (ε / (4 * (1 + ε)))) ≤ (Δ : ℝ)) :
    ∃ K ℓ m : ℕ, ∃ μ₀ : ℝ, (∀ n : ℕ, (1 + ε) * Δ / Real.log Δ ≤ n → K ≤ n) ∧ 1 ≤ K ∧ 1 ≤ Δ ∧
      6 ≤ ℓ ∧ 16 * m ≤ ℓ ∧ μ₀ ≤ (K : ℝ) * exp (-(Δ : ℝ) / K) ∧
      exp 1 * (2 ^ ℓ * exp (-μ₀ / 2) + K * (1 / 2 : ℝ) ^ (m + 1)) *
        ((Δ * (1 + Δ + Δ * Δ) : ℕ) + 1) ≤ 1 := by
  set a := ε / (4 * (1 + ε)) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 8 := by
    rw [ha, div_le_iff₀ (by positivity)]; linarith
  have ha1' : a ≤ 1 := by linarith
  set Y := 1000 / a ^ 2 with hYdef
  have hY : 64000 ≤ Y := by
    rw [hYdef, le_div_iff₀ (by positivity)]
    nlinarith
  -- `y = Δ^a ≥ Y`
  have hΔpos : (0 : ℝ) < Δ := by
    have : 0 < Y ^ (1 / a) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  set Lg := Real.log Δ with hLg
  set y := exp (Lg * a) with hy
  have hyΔ : (Δ : ℝ) ^ a = y := Real.rpow_def_of_pos hΔpos a
  have hYy : Y ≤ y := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hΔ ha0.le
    rw [← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ ha0.ne', Real.rpow_one] at h1
    rw [← hyΔ]; exact h1
  have hy0 : 64000 ≤ y := le_trans hY hYy
  have hyY : 1000 / a ^ 2 ≤ y := hYy
  -- `log Δ`
  have ht : Lg * a = Real.log y := by rw [hy, Real.log_exp]
  have hlogy : 4 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : exp 4 ≤ 64000 := by
      have h := Real.exp_one_lt_d9
      have h4 : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 4
        _ ≤ 64000 := by norm_num
    linarith
  have hLa : 4 ≤ Lg * a := by rw [ht]; exact hlogy
  have hL4 : 4 ≤ Lg := by nlinarith
  have hLy : Lg ≤ y / a := by
    rw [le_div_iff₀ ha0, ht]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < y)
    linarith
  have hΔexp : (Δ : ℝ) = exp Lg := (Real.exp_log hΔpos).symm
  have hΔ1 : 1 ≤ Δ := by
    have : (1 : ℝ) ≤ Δ := by rw [hΔexp]; exact Real.one_le_exp (by linarith)
    exact_mod_cast this
  -- the parameters
  set x := (1 + ε) * Δ / Lg with hx
  have hxpos : 0 < x := by positivity
  set K := ⌈x⌉₊ with hK
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by rw [hK]; positivity)
  have hKx : (K : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos.le
  have hxK : x ≤ K := Nat.le_ceil x
  set ℓ := ⌊y ^ 2⌋₊ with hℓ
  have hℓy : (ℓ : ℝ) ≤ y ^ 2 := Nat.floor_le (by positivity)
  have hyℓ : y ^ 2 - 1 < ℓ := by
    have := Nat.lt_floor_add_one (y ^ 2); rw [← hℓ] at this; linarith
  set m := ℓ / 16 with hm
  have hm16 : 16 * m ≤ ℓ := Nat.mul_div_le ℓ 16
  have hm1 : (ℓ : ℝ) < 16 * ((m : ℝ) + 1) := by
    have : ℓ < 16 * (m + 1) := by omega
    exact_mod_cast this
  set μ₀ := x * exp (-(Δ : ℝ) / x) with hμ₀
  refine ⟨K, ℓ, m, μ₀, fun n hn => Nat.ceil_le.2 hn, hK1, hΔ1, ?_, hm16, ?_, ?_⟩
  · -- `6 ≤ ℓ`
    have : (6 : ℝ) < ℓ := by nlinarith
    exact_mod_cast this.le
  · -- `μ₀ ≤ K exp(-Δ/K)`
    have hKpos : (0 : ℝ) < K := lt_of_lt_of_le hxpos hxK
    refine mul_le_mul hxK (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hKpos.le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hΔpos.le hxpos hxK
  · -- the Local Lemma condition
    -- lower bound on μ₀
    have hμ : a * y ^ 3 ≤ μ₀ := by
      have e1 : (Δ : ℝ) / x = Lg / (1 + ε) := by
        rw [hx]; field_simp
      have e2 : μ₀ = (1 + ε) / Lg * exp (4 * a * Lg) := by
        calc μ₀ = x * exp (-(Lg / (1 + ε))) := by rw [hμ₀, neg_div, e1]
          _ = (1 + ε) / Lg * (exp Lg * exp (-(Lg / (1 + ε)))) := by
              rw [hx, hΔexp]; ring
          _ = (1 + ε) / Lg * exp (4 * a * Lg) := by
              rw [← Real.exp_add]
              congr 2
              rw [ha]; field_simp; ring
      have e3 : exp (4 * a * Lg) = y ^ 4 := by
        rw [hy, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e2, e3]
      have hLpos : 0 < Lg := by linarith
      have : y ^ 4 / Lg ≥ a * y ^ 3 := by
        rw [ge_iff_le, le_div_iff₀ hLpos]
        have := mul_le_mul_of_nonneg_left hLy (by positivity : (0 : ℝ) ≤ a * y ^ 3)
        have e : a * y ^ 3 * (y / a) = y ^ 4 := by field_simp
        linarith
      calc a * y ^ 3 ≤ y ^ 4 / Lg := this
        _ ≤ (1 + ε) * (y ^ 4 / Lg) := le_mul_of_one_le_left (by positivity) (by linarith)
        _ = (1 + ε) / Lg * y ^ 4 := by ring
    -- bound on `D + 1`
    have hD : (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) ≤ 4 * exp (3 * Lg) := by
      have h3 : exp (3 * Lg) = (Δ : ℝ) ^ 3 := by
        rw [hΔexp, ← Real.exp_nat_mul]; norm_num
      rw [h3]; push_cast
      have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
      nlinarith
    have hD0 : (0 : ℝ) ≤ ((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1 := by positivity
    have he4 := eight_e_le
    -- first half
    have hA : exp 1 * (2 ^ ℓ * exp (-μ₀ / 2)) * (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ^ ℓ ≤ exp (y ^ 2) := by
        calc (2 : ℝ) ^ ℓ ≤ exp 1 ^ ℓ := pow_le_pow_left₀ (by norm_num)
              (by linarith [Real.exp_one_gt_d9]) ℓ
          _ = exp ℓ := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ exp (y ^ 2) := Real.exp_le_exp.2 hℓy
      have hpoly := poly_ineq1 a y ha0 ha1' hyY
      have hexp : exp (y ^ 2) * exp (-μ₀ / 2) * exp (3 * Lg) ≤ exp (-4) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have : 3 * Lg ≤ 3 * y / a := by
          have := mul_le_mul_of_nonneg_left hLy (by norm_num : (0 : ℝ) ≤ 3)
          linarith [show 3 * (y / a) = 3 * y / a by ring]
        linarith
      have he : exp 1 * exp (-4) ≤ 1 / 8 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 4)]; linarith
      calc exp 1 * (2 ^ ℓ * exp (-μ₀ / 2)) * (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1)
          ≤ exp 1 * (exp (y ^ 2) * exp (-μ₀ / 2)) * (4 * exp (3 * Lg)) := by
            gcongr
        _ = 4 * exp 1 * (exp (y ^ 2) * exp (-μ₀ / 2) * exp (3 * Lg)) := by ring
        _ ≤ 4 * exp 1 * exp (-4) := by gcongr
        _ ≤ 1 / 2 := by nlinarith [Real.exp_pos 1, Real.exp_pos (-4)]
    -- second half
    have hKΔ : (K : ℝ) ≤ Δ := by
      have hLpos : (0 : ℝ) < Lg := by linarith
      have h1 : x ≤ (Δ : ℝ) / 2 := by
        rw [hx, div_le_iff₀ hLpos]
        have e1 : (1 + ε) * (Δ : ℝ) ≤ 2 * Δ := mul_le_mul_of_nonneg_right (by linarith) hΔpos.le
        have e2 := mul_le_mul_of_nonneg_left hL4 (by positivity : (0 : ℝ) ≤ (Δ : ℝ) / 2)
        linarith
      have h2 : (2 : ℝ) ≤ Δ := by
        rw [hΔexp]; linarith [Real.add_one_le_exp Lg]
      linarith
    have hm' : y ^ 2 - 1 < 16 * ((m : ℝ) + 1) := lt_trans hyℓ hm1
    have hB := half_B K Δ m Lg y a ha0 ha1' hyY hL4 hLy hΔexp hKΔ hm'
    have : exp 1 * (2 ^ ℓ * exp (-μ₀ / 2) + K * (1 / 2 : ℝ) ^ (m + 1)) *
        (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) =
        exp 1 * (2 ^ ℓ * exp (-μ₀ / 2)) * (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) +
        exp 1 * (K * (1 / 2 : ℝ) ^ (m + 1)) * (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) := by ring
    rw [this]; linarith

end MolloyJohansson
