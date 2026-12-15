module
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs96

theorem combinatorics_graph_prop_of_prime_sum_lem {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes} {sh : Nat.Primes → ℝ}
    {r n E hi : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {inf_place_fld_8 a m ℓ β T η K z lq d ce artinGaloisDef_1328 complex_analytic_eq_lem_248 sumDef_148 idealNormIdealDiscrDef_2 X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (h_mem_hyp_1648 : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ inf_place_fld_8) (ha : 0 < a) (hβ : 0 < β) (h_mem_hyp_2266 : β ≤ a)
    (h_le_hyp_7224 : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hnr : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * inf_place_fld_8 + k * ℓ ^ c)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hhi : ∀ α, 0 ≤ hi α ∧ hi α ≤ c * a / m)
    (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ)) (h_coeff_eq_hyp_48 : ∀ Q, 0 ≤ sh Q ∧ sh Q ≤ 1)
    (hη : 0 ≤ η) (h_mem_hyp_2258 : η * m ≤ 1) (hK : 0 ≤ K) (h_le_hyp_7728 : K * η ≤ 2 * ℓ) (h_step_hyp_21172 : 0 ≤ z) (h_norm_sum_le_hyp_2 : z ≤ m * ℓ ^ 3)
    (hd : 1 ≤ d) (h_log_lt_hyp_62 : 0 ≤ lq) (hlq : lq ≤ 2 * ℓ) (hce : 0 ≤ ce) (h_step_hyp_40126 : 0 ≤ artinGaloisDef_1328) (prop_fld_2202 : artinGaloisDef_1328 ≤ ℓ)
    (h_ne_zero_hyp_96 : 0 ≤ idealNormIdealDiscrDef_2) (h_log_ne_zero_hyp : idealNormIdealDiscrDef_2 ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : complex_analytic_eq_lem_248 ≤ ∑ α, r α * a * (idealNormIdealDiscrDef_2 + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) + k * a * ℓ ^ c)
    (h_step_hyp_40508 : sumDef_148 ≤ k * a * ℓ ^ c)
    (h_eq_hyp_322 : (∑ α, r α) * inf_place_fld_8 * a * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      complex_analytic_eq_lem_248 + sumDef_148 - (1 - η) * idealNormIdealDiscrDef_2 * ∑ α, (r α * a - hi α) +
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * artinGaloisDef_1328 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) +
        (k : ℝ) * (10 ^ 4 * artinGaloisDef_1328 ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * idealNormIdealDiscrDef_2 + 2 * a + 10 * β))
    (hX : X ≤ ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 200 * c * ℓ / m) :
    X ≤ 4 * lq / d + 10 ^ 7 * (c + ce + 1) ^ 2 * ℓ ^ (2 * c + 8) / m := by
  have hm : 2 ≤ m := hℓ.trans h_mem_hyp_1648
  have hm0 : 0 < m := by linarith only [hm]
  have hm' : m ≠ 0 := hm0.ne'
  have val_fld_2864 : 0 < T := by linarith only [hm, h_le_hyp_7224]
  have hT' : T ≠ 0 := val_fld_2864.ne'
  have h_step_hyp_7750 : 0 < ℓ := by linarith only [hℓ]
  have h_le_hyp_1620 : 0 ≤ ℓ := h_step_hyp_7750.le
  have h_le_hyp_13276 : (1 : ℝ) ≤ ℓ := by linarith only [hℓ]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : ∀ Q : Nat.Primes, 0 < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have h_log_hyp_64 : ∀ Q : Nat.Primes, 0 ≤ Real.log ((Q : ℕ) : ℝ) := fun Q =>
    Real.log_nonneg (by exact_mod_cast Q.2.one_lt.le)
  have hw : ∀ Q : Nat.Primes, 0 ≤ sh Q * Real.log ((Q : ℕ) : ℝ) := fun Q =>
    mul_nonneg (h_coeff_eq_hyp_48 Q).1 (h_log_hyp_64 Q)
  have deriv_coeff_nat_deg_le_lem_6 : ℓ ^ (2 * c + 8) = (ℓ ^ c) ^ 2 * ℓ ^ 8 := by rw [pow_add, pow_mul']
  rw [deriv_coeff_nat_deg_le_lem_6]
  set u := ℓ ^ c with hu
  have hu2 : ℓ ≤ u := by rw [hu]; exact le_self_pow₀ h_le_hyp_13276 (by omega)
  have hu0 : 0 < u := by linarith only [hu2, hℓ]
  have hu1 : 1 ≤ u := by linarith only [hu2, hℓ]
  have hsr : (k : ℝ) / 2 ≤ ∑ α, r α := by
    calc (k : ℝ) / 2 = ∑ _α : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun α _ => (hr α).1
  have h_le_hyp_2748 : ∑ α, r α ≤ 2 * k := by
    calc ∑ α, r α ≤ ∑ _α : Fin k, (2 : ℝ) := Finset.sum_le_sum fun α _ => (hr α).2
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_lt_hyp_202 : 0 ≤ ∑ α, hi α := Finset.sum_nonneg fun α _ => (hhi α).1
  have h_sum_le_hyp_10 : ∑ α, hi α ≤ k * (c * a / m) := by
    calc ∑ α, hi α ≤ ∑ _α : Fin k, (c * a / m : ℝ) := Finset.sum_le_sum fun α _ => (hhi α).2
      _ = k * (c * a / m) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_sum_hyp_266 : ∑ α, r α * a * (idealNormIdealDiscrDef_2 + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) =
      a * idealNormIdealDiscrDef_2 * ∑ α, r α + a * (lq / d) * ∑ α, r α * n α + a * (lq / d) * ∑ α, r α +
        a * (2 * ce + 3) * ℓ * ∑ α, r α := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h_sum_hyp_290 : ∑ α, (r α * a - hi α) = (∑ α, r α) * a - ∑ α, hi α := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  set MatrixLinearNs1250 := ∑ α, r α with h_step_hyp_39036
  set h_sum_eq_hyp_10 := ∑ α, r α * n α with h_step_hyp_3022
  set h_sum_eq_hyp_38 := ∑ α, hi α with h_step_hyp_12680
  set Sf := ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q with h_step_hyp_51934
  have h_lt_hyp_2270 : 0 < MatrixLinearNs1250 := by linarith only [hsr, h_lt_hyp_660]
  have h_le_hyp_5262 : 0 < inf_place_fld_8 := lt_of_lt_of_le (div_pos hm0 hu0) hκ
  have h_ne_zero_hyp_1368 : 0 < MatrixLinearNs1250 * inf_place_fld_8 * a := mul_pos (mul_pos h_lt_hyp_2270 h_le_hyp_5262) ha
  have hka : (k : ℝ) * a * m ≤ 2 * u * (MatrixLinearNs1250 * inf_place_fld_8 * a) := by
    have h1 : m ≤ u * inf_place_fld_8 := by rw [div_le_iff₀ hu0] at hκ; linarith only [hκ]
    have e1 := mul_le_mul_of_nonneg_left h1 h_lt_hyp_660.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hsr] : (k : ℝ) ≤ 2 * MatrixLinearNs1250)
      (mul_pos hu0 h_le_hyp_5262).le
    have matrix_linear_eq_lem_9940 : (k : ℝ) * m ≤ 2 * MatrixLinearNs1250 * (u * inf_place_fld_8) := by linarith only [e1, e2]
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 ha.le
    linarith only [matrix_linear_eq_lem_662]
  have hα : ∀ α (Q : Nat.Primes), 4 * n α * E α / ((Q : ℕ) : ℝ) + β / T * Real.log (r α * a / β) +
      4 * η * s α Q * (K * η) ≤ a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) + 2 * a / T := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨core_arithmetic_le_lem_1142, hn1⟩ := hn α
    obtain ⟨h_step_hyp_4904, val_fld_2826⟩ := hE α
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨hr1, norm_le_lem_480⟩ := hr α
    have t1 : 4 * n α * E α ≤ 8 * c * a := by
      have h := mul_le_mul hn1 val_fld_2826 h_step_hyp_4904 (by linarith only [hm0])
      have e : 2 * m * (c * a / m) = 2 * c * a := by field_simp
      linarith only [h, e]
    have h_eq_hyp_3670 : 4 * n α * E α / ((Q : ℕ) : ℝ) ≤ 8 * c * a / ((Q : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right t1 hq.le
    have t2 : β / T * Real.log (r α * a / β) ≤ 2 * a / T := by
      have hr0 : 0 < r α := by linarith only [hr1]
      have hx : 0 < r α * a / β := div_pos (mul_pos hr0 ha) hβ
      have hl : Real.log (r α * a / β) ≤ r α * a / β := by
        have := Real.log_le_sub_one_of_pos hx; linarith only [this]
      have h := mul_le_mul_of_nonneg_left hl (div_nonneg hβ.le val_fld_2864.le)
      have e : β / T * (r α * a / β) = r α * a / T := by field_simp
      have e2 : r α * a / T ≤ 2 * a / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right norm_le_lem_480 ha.le) val_fld_2864.le
      linarith only [h, e, e2]
    have matrix_linear_le_lem_2088 : 4 * η * s α Q * (K * η) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      have h_lt_hyp_1656 : 0 ≤ 4 * η := by linarith only [hη]
      have hb : 0 ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) :=
        mul_nonneg h_lt_hyp_1656 (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
      have h1 : 4 * η * s α Q * (K * η) ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 h_lt_hyp_1656) h_le_hyp_7728 (mul_nonneg hK hη) hb
      have e : 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) = 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) := by
        field_simp; ring
      have h2 : 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by have := mul_pos h_step_hyp_7750 ha; linarith only [this]) hq.le) h_mem_hyp_2258
      linarith only [h1, e, h2]
    have matrix_linear_eq_lem_9940 : a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) = 8 * c * a / ((Q : ℕ) : ℝ) + 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      ring
    linarith only [h_eq_hyp_3670, t2, matrix_linear_le_lem_2088, matrix_linear_eq_lem_9940]
  have h_step_hyp_12044 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
      k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 * k * a := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
        k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hα α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left (c := (k : ℝ) * (a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) +
        2 * a / T) + (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ?_ (hw Q)) (le_of_eq ?_)
      · linarith only [hsum]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (k * a * (8 * c + 16 * ℓ + 2 * u + 100) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * (sh Q * Real.log ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = k * a * (8 * c + 16 * ℓ + 2 * u + 100) *
            ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) +
          2 * k * a / T * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 2 * k * a / T * (2 * T) := by
        have h_ne_zero_hyp_1732 : 0 ≤ (k : ℝ) * a := (mul_pos h_lt_hyp_660 ha).le
        have hC : 0 ≤ (k : ℝ) * a * (8 * c + 16 * ℓ + 2 * u + 100) :=
          mul_nonneg h_ne_zero_hyp_1732 (by linarith only [hc0, h_step_hyp_7750, hu0])
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hC)
          (mul_le_mul_of_nonneg_left hS0 (div_nonneg (by linarith only [h_ne_zero_hyp_1732]) val_fld_2864.le))
      _ = _ := by field_simp <;> ring
  have hsq : Real.sqrt z ≤ m * ℓ ^ 2 := by
    have h4 : 4 ≤ m * ℓ := by nlinarith only [hm, hℓ]
    have e : 0 ≤ m * ℓ ^ 3 * (m * ℓ - 1) :=
      mul_nonneg (mul_nonneg hm0.le (pow_nonneg h_le_hyp_1620 3)) (by linarith only [h4])
    have h : z ≤ (m * ℓ ^ 2) ^ 2 := by nlinarith only [h_norm_sum_le_hyp_2, e]
    calc Real.sqrt z ≤ Real.sqrt ((m * ℓ ^ 2) ^ 2) := Real.sqrt_le_sqrt h
      _ = m * ℓ ^ 2 := Real.sqrt_sq (mul_pos hm0 (pow_pos h_step_hyp_7750 2)).le
  have h_closed_hyp_28 : artinGaloisDef_1328 ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ h_step_hyp_40126 prop_fld_2202 2
  have hB0 : 0 ≤ 2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ := by
    have h1 := mul_nonneg (mul_nonneg hc0 hce) h_le_hyp_1620
    have h2 := pow_nonneg h_le_hyp_1620 4
    linarith only [h1, h2]
  have hβ' : ∀ α (Q : Nat.Primes), 3 * β / T +
      10 ^ 4 * artinGaloisDef_1328 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
      ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤
      3 * β / T + a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨h_step_hyp_11896, h_step_hyp_596⟩ := hhi α
    have h_mem_hyp_2608 : 0 ≤ (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) :=
      mul_nonneg (inv_nonneg.2 (sq_nonneg m))
        (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
    have t1 : 10 ^ 4 * artinGaloisDef_1328 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z ≤
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by
      have h1 : 10 ^ 4 * artinGaloisDef_1328 ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z ≤
          10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [h_closed_hyp_28]) h_mem_hyp_2608) hsq (Real.sqrt_nonneg z)
          (mul_nonneg (by positivity) h_mem_hyp_2608)
      have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) =
          2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by field_simp <;> ring
      calc _ = 10 ^ 4 * artinGaloisDef_1328 ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z := by ring
        _ ≤ _ := h1
        _ = _ := e
    have t2 : 3 * η * s α Q ≤ 6 * a / ((Q : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hs1 (by linarith only [hη] : (0 : ℝ) ≤ 3 * η)
      have e : 3 * η * (2 * m * a / ((Q : ℕ) : ℝ)) = 6 * a / ((Q : ℕ) : ℝ) * (η * m) := by ring
      have h2 : 6 * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 6 * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by linarith only [ha]) hq.le) h_mem_hyp_2258
      linarith only [h, e, h2]
    have matrix_linear_le_lem_2088 : ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤ 2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by
      have h0 : 0 ≤ ce * (2 * m) * ℓ := mul_nonneg (mul_nonneg hce (by linarith only [hm0])) h_le_hyp_1620
      have h := mul_le_mul_of_nonneg_left h_step_hyp_596 h0
      have e : ce * (2 * m) * ℓ * (c * a / m) = 2 * c * ce * ℓ * a := by field_simp <;> ring
      exact div_le_div_of_nonneg_right (by linarith only [h, e]) hq.le
    have matrix_linear_eq_lem_9940 : a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) =
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) + 6 * a / ((Q : ℕ) : ℝ) +
          2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by ring
    linarith only [t1, t2, matrix_linear_le_lem_2088, matrix_linear_eq_lem_9940]
  have h_step_hyp_43784 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * artinGaloisDef_1328 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
      6 * k * β + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * artinGaloisDef_1328 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
        3 * k * β / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hβ' α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left hsum (hw Q)) (le_of_eq ?_)
      ring
    calc _ ≤ ∑ Q ∈ Ps, (3 * k * β / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = 3 * k * β / T * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * k * β / T * (2 * T) + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hS0
            (div_nonneg (by have := mul_pos h_lt_hyp_660 hβ; linarith only [this]) val_fld_2864.le))
          (mul_le_mul_of_nonneg_left hS1 (mul_nonneg (mul_pos h_lt_hyp_660 ha).le hB0))
      _ = _ := by field_simp <;> ring
  have h_step_hyp_21620 : (k : ℝ) * (10 ^ 4 * artinGaloisDef_1328 ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * idealNormIdealDiscrDef_2 + 2 * a + 10 * β) ≤
      k * a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by
    have h_diff_hyp : 0 ≤ (m ^ 2)⁻¹ * (2 * a) := mul_nonneg (inv_nonneg.2 (sq_nonneg m)) (by linarith only [ha])
    have h1 : 10 ^ 4 * artinGaloisDef_1328 ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z ≤
        10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [h_closed_hyp_28]) h_diff_hyp) hsq (Real.sqrt_nonneg z)
        (mul_nonneg (by positivity) h_diff_hyp)
    have h2 := mul_le_mul h1 h_log_ne_zero_hyp h_ne_zero_hyp_96
      (mul_nonneg (mul_nonneg (by positivity) h_diff_hyp) (mul_nonneg hm0.le (sq_nonneg ℓ)))
    have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) * (m * ℓ ^ 2) = 2 * 10 ^ 4 * a * ℓ ^ 6 := by
      field_simp <;> ring
    have e2 : 10 ^ 4 * artinGaloisDef_1328 ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * idealNormIdealDiscrDef_2 =
        10 ^ 4 * artinGaloisDef_1328 ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z * idealNormIdealDiscrDef_2 := by ring
    have h3 : 10 ^ 4 * artinGaloisDef_1328 ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * idealNormIdealDiscrDef_2 + 2 * a + 10 * β ≤
        a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by linarith only [h2, e, e2, h_mem_hyp_2266]
    have := mul_le_mul_of_nonneg_left h3 h_lt_hyp_660.le
    linarith only [this]
  have h_abs_le_hyp_180 : complex_analytic_eq_lem_248 + sumDef_148 - (1 - η) * idealNormIdealDiscrDef_2 * ∑ α, (r α * a - hi α) ≤
      4 * (MatrixLinearNs1250 * inf_place_fld_8 * a) * (lq / d) +
        k * a * (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := by
    rw [h_sum_hyp_290]
    have h_mem_hyp_2914 : η * idealNormIdealDiscrDef_2 ≤ ℓ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left h_log_ne_zero_hyp hη
      have h2 := mul_le_mul_of_nonneg_right h_mem_hyp_2258 (sq_nonneg ℓ)
      linarith only [h, h2]
    have h_le_hyp_13706 : a * MatrixLinearNs1250 ≤ 2 * k * a := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_2748 ha.le; linarith only [this]
    have core_arithmetic_le_lem_4728 : η * idealNormIdealDiscrDef_2 * (a * MatrixLinearNs1250) ≤ ℓ ^ 2 * (2 * k * a) :=
      mul_le_mul h_mem_hyp_2914 h_le_hyp_13706 (mul_nonneg ha.le h_lt_hyp_2270.le) (sq_nonneg ℓ)
    have core_arithmetic_le_lem_2850 : (1 - η) * idealNormIdealDiscrDef_2 * h_sum_eq_hyp_38 ≤ k * c * a * ℓ ^ 2 := by
      have h := mul_le_mul h_log_ne_zero_hyp h_sum_le_hyp_10 h_lt_hyp_202 (mul_nonneg hm0.le (sq_nonneg ℓ))
      have e : m * ℓ ^ 2 * (k * (c * a / m)) = k * c * a * ℓ ^ 2 := by field_simp <;> ring
      have h3 : 0 ≤ η * (idealNormIdealDiscrDef_2 * h_sum_eq_hyp_38) := mul_nonneg hη (mul_nonneg h_ne_zero_hyp_96 h_lt_hyp_202)
      linarith only [h, e, h3]
    have hqd0 : 0 ≤ lq / d := div_nonneg h_log_lt_hyp_62 (by linarith only [hd])
    have h_step_hyp_9328 : lq / d ≤ 2 * ℓ := (div_le_self h_log_lt_hyp_62 hd).trans hlq
    have core_arithmetic_le_lem_3670 : a * (lq / d) * h_sum_eq_hyp_10 + a * (lq / d) * MatrixLinearNs1250 ≤
        4 * (MatrixLinearNs1250 * inf_place_fld_8 * a) * (lq / d) + 2 * ℓ * (k * a * (u + 2)) := by
      have h0 : 0 ≤ a * (lq / d) := mul_nonneg ha.le hqd0
      have hs' : h_sum_eq_hyp_10 + MatrixLinearNs1250 ≤ 4 * MatrixLinearNs1250 * inf_place_fld_8 + k * u + 2 * k := by linarith only [hnr, h_le_hyp_2748]
      have h := mul_le_mul_of_nonneg_left hs' h0
      have h2 : lq / d * (k * a * (u + 2)) ≤ 2 * ℓ * (k * a * (u + 2)) :=
        mul_le_mul_of_nonneg_right h_step_hyp_9328 (mul_nonneg (mul_pos h_lt_hyp_660 ha).le (by linarith only [hu0]))
      linarith only [h, h2]
    have core_arithmetic_le_lem_3792 : a * (2 * ce + 3) * ℓ * MatrixLinearNs1250 ≤ a * (2 * ce + 3) * ℓ * (2 * k) :=
      mul_le_mul_of_nonneg_left h_le_hyp_2748 (mul_nonneg (mul_nonneg ha.le (by linarith only [hce])) h_le_hyp_1620)
    linarith only [hDA, h_sum_hyp_266, h_step_hyp_40508, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792]
  have val_fld_5610 : 1 ≤ (c : ℝ) + ce + 1 := by linarith only [hc0, hce]
  obtain ⟨ArtinGaloisNs674, val_fld_1540⟩ : ∃ ArtinGaloisNs674 : ℝ, ArtinGaloisNs674 = ((c : ℝ) + ce + 1) ^ 2 := ⟨_, rfl⟩
  rw [← val_fld_1540]
  have h_step_hyp_31332 : (c : ℝ) + ce + 1 ≤ ArtinGaloisNs674 := by rw [val_fld_1540]; nlinarith only [val_fld_5610]
  have h_le_hyp_11658 : (c : ℝ) ≤ ArtinGaloisNs674 := by linarith only [h_step_hyp_31332, hce]
  have h_le_hyp_2974 : ce ≤ ArtinGaloisNs674 := by linarith only [h_step_hyp_31332, hc0]
  have h_le_hyp_870 : (1 : ℝ) ≤ ArtinGaloisNs674 := by linarith only [h_step_hyp_31332, hc0, hce]
  have h_le_hyp_11604 : (c : ℝ) * ce ≤ ArtinGaloisNs674 := by
    rw [val_fld_1540, sq]
    exact mul_le_mul (by linarith only [hce]) (by linarith only [hc0]) hce (by linarith only [val_fld_5610])
  have p1 : ℓ ≤ ℓ ^ 6 := le_self_pow₀ h_le_hyp_13276 (by norm_num)
  have p2 : ℓ ^ 2 ≤ ℓ ^ 6 := pow_le_pow_right₀ h_le_hyp_13276 (by norm_num)
  have matrix_linear_le_lem_512 : ℓ ^ 4 ≤ ℓ ^ 6 := pow_le_pow_right₀ h_le_hyp_13276 (by norm_num)
  have core_arithmetic_iff_lem_736 : ℓ ^ 5 ≤ ℓ ^ 6 := pow_le_pow_right₀ h_le_hyp_13276 (by norm_num)
  have p0 : 1 ≤ ℓ ^ 6 := one_le_pow₀ h_le_hyp_13276
  have key : ∀ x y w : ℝ, 0 ≤ x → x ≤ ArtinGaloisNs674 → 0 ≤ y → y ≤ u → 0 ≤ w → w ≤ ℓ ^ 6 →
      0 ≤ x * y * w ∧ x * y * w ≤ ArtinGaloisNs674 * u * ℓ ^ 6 := fun x y w hx hX hy hY hw' hW =>
    ⟨mul_nonneg (mul_nonneg hx hy) hw',
      mul_le_mul (mul_le_mul hX hY hy (by linarith only [h_le_hyp_870])) hW hw'
        (mul_nonneg (by linarith only [h_le_hyp_870]) hu0.le)⟩
  have sqrtNormIntegralDef := pow_nonneg h_le_hyp_1620 2
  obtain ⟨val_fld_3160, val_fld_6122⟩ := key 1 1 1 zero_le_one h_le_hyp_870 zero_le_one hu1 zero_le_one p0
  obtain ⟨h_step_hyp_33264, h_step_hyp_4900⟩ := key c 1 1 hc0 h_le_hyp_11658 zero_le_one hu1 zero_le_one p0
  obtain ⟨h_step_hyp_53130, h_step_hyp_31950⟩ := key ce 1 ℓ hce h_le_hyp_2974 zero_le_one hu1 h_le_hyp_1620 p1
  obtain ⟨h_step_hyp_23812, h_step_hyp_29890⟩ := key c 1 ℓ hc0 h_le_hyp_11658 zero_le_one hu1 h_le_hyp_1620 p1
  obtain ⟨h_step_hyp_46610, h_step_hyp_19280⟩ := key 1 1 ℓ zero_le_one h_le_hyp_870 zero_le_one hu1 h_le_hyp_1620 p1
  obtain ⟨h_step_hyp_31730, h_step_hyp_63016⟩ := key 1 1 (ℓ ^ 2) zero_le_one h_le_hyp_870 zero_le_one hu1 sqrtNormIntegralDef p2
  obtain ⟨h_step_hyp_43742, h_step_hyp_32456⟩ := key 1 u ℓ zero_le_one h_le_hyp_870 hu0.le le_rfl h_le_hyp_1620 p1
  obtain ⟨h_step_hyp_45178, h_step_hyp_35462⟩ := key 1 u 1 zero_le_one h_le_hyp_870 hu0.le le_rfl zero_le_one p0
  obtain ⟨h_step_hyp_43122, h_step_hyp_44740⟩ := key 1 1 (ℓ ^ 4) zero_le_one h_le_hyp_870 zero_le_one hu1 (pow_nonneg h_le_hyp_1620 4) matrix_linear_le_lem_512
  obtain ⟨h_step_hyp_33874, h_step_hyp_2776⟩ := key 1 1 (ℓ ^ 5) zero_le_one h_le_hyp_870 zero_le_one hu1 (pow_nonneg h_le_hyp_1620 5) core_arithmetic_iff_lem_736
  obtain ⟨h_step_hyp_58360, h_step_hyp_62536⟩ := key 1 1 (ℓ ^ 6) zero_le_one h_le_hyp_870 zero_le_one hu1 (pow_nonneg h_le_hyp_1620 6) le_rfl
  obtain ⟨h_step_hyp_11084, h_step_hyp_15020⟩ := key (c * ce) 1 (ℓ ^ 2) (mul_nonneg hc0 hce) h_le_hyp_11604 zero_le_one hu1 sqrtNormIntegralDef p2
  obtain ⟨h_step_hyp_29626, h_step_hyp_18820⟩ := key (c * ce) 1 ℓ (mul_nonneg hc0 hce) h_le_hyp_11604 zero_le_one hu1 h_le_hyp_1620 p1
  obtain ⟨h_step_hyp_55414, h_step_hyp_10366⟩ := key c 1 (ℓ ^ 2) hc0 h_le_hyp_11658 zero_le_one hu1 sqrtNormIntegralDef p2
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 +
      (6 + (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2)) + (2 * 10 ^ 4 * ℓ ^ 6 + 12) +
      (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    linarith only [val_fld_3160, h_step_hyp_33264, h_step_hyp_53130, h_step_hyp_23812, h_step_hyp_46610, h_step_hyp_31730, h_step_hyp_43742, h_step_hyp_45178, h_step_hyp_43122, h_step_hyp_33874, h_step_hyp_58360, h_step_hyp_11084, h_step_hyp_29626, h_step_hyp_55414]
  have h_step_hyp_48220 : P ≤ 2 * 10 ^ 5 * (ArtinGaloisNs674 * u * ℓ ^ 6) := by
    rw [hP]
    linarith only [val_fld_3160, h_step_hyp_33264, h_step_hyp_53130, h_step_hyp_23812, h_step_hyp_46610, h_step_hyp_31730, h_step_hyp_43742, h_step_hyp_45178, h_step_hyp_43122, h_step_hyp_33874, h_step_hyp_58360, h_step_hyp_11084, h_step_hyp_29626, h_step_hyp_55414,
      val_fld_6122, h_step_hyp_4900, h_step_hyp_31950, h_step_hyp_29890, h_step_hyp_19280, h_step_hyp_63016, h_step_hyp_32456, h_step_hyp_35462, h_step_hyp_44740, h_step_hyp_2776, h_step_hyp_62536, h_step_hyp_15020, h_step_hyp_18820, h_step_hyp_10366]
  have h_finite_hyp_88 : MatrixLinearNs1250 * inf_place_fld_8 * a * Sf ≤ 4 * (MatrixLinearNs1250 * inf_place_fld_8 * a) * (lq / d) + k * a * P := by
    have abs_eq_lem_1206 : (k : ℝ) * β ≤ k * a := mul_le_mul_of_nonneg_left h_mem_hyp_2266 h_lt_hyp_660.le
    rw [hP]
    linarith only [h_eq_hyp_322, h_step_hyp_12044, h_step_hyp_43784, h_step_hyp_21620, h_abs_le_hyp_180, abs_eq_lem_1206]
  have h_le_hyp_8234 : Sf ≤ 4 * (lq / d) + 2 * u * P / m := by
    have h1 : (k : ℝ) * a * P ≤ MatrixLinearNs1250 * inf_place_fld_8 * a * (2 * u * P / m) := by
      rw [show MatrixLinearNs1250 * inf_place_fld_8 * a * (2 * u * P / m) = 2 * u * (MatrixLinearNs1250 * inf_place_fld_8 * a) * P / m by ring, le_div_iff₀ hm0]
      have := mul_le_mul_of_nonneg_right hka hP0
      linarith only [this]
    have h2 : MatrixLinearNs1250 * inf_place_fld_8 * a * Sf ≤ MatrixLinearNs1250 * inf_place_fld_8 * a * (4 * (lq / d) + 2 * u * P / m) := by
      linarith only [h_finite_hyp_88, h1]
    exact le_of_mul_le_mul_left h2 h_ne_zero_hyp_1368
  have hnum : 2 * u * P + 200 * c * ℓ ≤ 10 ^ 7 * ArtinGaloisNs674 * (u ^ 2 * ℓ ^ 8) := by
    have h_prod_ne_zero_hyp_6 : 0 ≤ ArtinGaloisNs674 * u * ℓ ^ 6 := mul_nonneg (mul_nonneg (by linarith only [h_le_hyp_870]) hu0.le) (pow_nonneg h_le_hyp_1620 6)
    have h_le_hyp_8298 : ArtinGaloisNs674 * u * ℓ ^ 6 ≤ ArtinGaloisNs674 * u * ℓ ^ 6 * u := le_mul_of_one_le_right h_prod_ne_zero_hyp_6 hu1
    have h_le_hyp_7412 : ArtinGaloisNs674 * u * ℓ ^ 6 * u ≤ ArtinGaloisNs674 * u * ℓ ^ 6 * u * ℓ ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg h_prod_ne_zero_hyp_6 hu0.le) (one_le_pow₀ h_le_hyp_13276)
    have mvpoly_poly_ideal_exists_lem_42 : 2 * u * P ≤ 2 * u * (2 * 10 ^ 5 * (ArtinGaloisNs674 * u * ℓ ^ 6)) :=
      mul_le_mul_of_nonneg_left h_step_hyp_48220 (by linarith only [hu0])
    linarith only [mvpoly_poly_ideal_exists_lem_42, h_le_hyp_8298, h_le_hyp_7412, h_step_hyp_29890, h_prod_ne_zero_hyp_6]
  have e1 : 4 * lq / d = 4 * (lq / d) := by ring
  have e2 : 2 * u * P / m + 200 * c * ℓ / m = (2 * u * P + 200 * c * ℓ) / m := by ring
  have h3 : (2 * u * P + 200 * c * ℓ) / m ≤ 10 ^ 7 * ArtinGaloisNs674 * (u ^ 2 * ℓ ^ 8) / m :=
    div_le_div_of_nonneg_right hnum hm0.le
  linarith only [hX, hY, h_le_hyp_8234, e1, e2, h3]

end AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs96
