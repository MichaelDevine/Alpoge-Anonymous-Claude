module
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree.CoreArithmeticNs532

theorem combinatorics_graph_prop_of_prime_lem_18 {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes}
    {r n E : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {inf_place_fld_8 a m ℓ β T η K z h_step_hyp_42798 complex_analytic_eq_lem_248 sumDef_148 X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (h_mem_hyp_1648 : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ inf_place_fld_8) (ha : 0 < a) (hβ : 0 < β) (h_mem_hyp_2266 : β ≤ a)
    (h_le_hyp_7224 : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ))
    (hη : 0 ≤ η) (h_mem_hyp_2258 : η * m ≤ 1) (hK : 0 ≤ K) (h_le_hyp_7728 : K * η ≤ 2 * ℓ) (h_norm_sum_le_hyp_2 : z ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : complex_analytic_eq_lem_248 ≤ 4 * ((∑ α, r α) * inf_place_fld_8 * a) * (h_step_hyp_42798 + 3 / m) + k * a * (4 * ℓ ^ (c + 2)))
    (h_step_hyp_40508 : sumDef_148 ≤ k * a * ℓ ^ c)
    (h_eq_hyp_322 : (∑ α, r α) * inf_place_fld_8 * a * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      complex_analytic_eq_lem_248 + sumDef_148 + (k : ℝ) * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
          (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z +
            2 * m * a / ((Q : ℕ) : ℝ) / T) +
        (k : ℝ) * β)
    (hX : X ≤ ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 48 * c * ℓ / m) :
    X ≤ 4 * h_step_hyp_42798 + (5000 + 100 * c) * ℓ ^ (2 * c + 4) / m := by
  have hm : 2 ≤ m := hℓ.trans h_mem_hyp_1648
  have hm0 : 0 < m := by linarith only [hm]
  have val_fld_2864 : 0 < T := by linarith only [hm, h_le_hyp_7224]
  have h_step_hyp_7750 : 0 < ℓ := by linarith only [hℓ]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : ∀ Q : Nat.Primes, 0 < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have h_log_hyp_64 : ∀ Q : Nat.Primes, 0 ≤ Real.log ((Q : ℕ) : ℝ) := fun Q =>
    Real.log_nonneg (by exact_mod_cast Q.2.one_lt.le)
  have deriv_coeff_nat_deg_le_lem_6 : ℓ ^ (c + 2) = ℓ ^ c * ℓ ^ 2 := pow_add _ _ _
  have hpow2 : ℓ ^ (2 * c + 4) = (ℓ ^ c * ℓ ^ 2) ^ 2 := by
    rw [show 2 * c + 4 = (c + 2) + (c + 2) by ring, pow_add, deriv_coeff_nat_deg_le_lem_6]; ring
  rw [deriv_coeff_nat_deg_le_lem_6] at hDA
  rw [hpow2]
  set u := ℓ ^ c with hu
  have hu2 : ℓ ≤ u := by rw [hu]; exact le_self_pow₀ (by linarith only [hℓ]) (by omega)
  have hu0 : 0 < u := by linarith only [hu2, hℓ]
  have hsr : (k : ℝ) / 2 ≤ ∑ α, r α := by
    calc (k : ℝ) / 2 = ∑ _α : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun α _ => (hr α).1
  have h_lt_hyp_2270 : 0 < ∑ α, r α := by linarith only [hsr, h_lt_hyp_660]
  have h_le_hyp_5262 : 0 < inf_place_fld_8 := lt_of_lt_of_le (div_pos hm0 hu0) hκ
  set A := (∑ α, r α) * inf_place_fld_8 * a with hA
  have h_ne_zero_hyp_1368 : 0 < A := mul_pos (mul_pos h_lt_hyp_2270 h_le_hyp_5262) ha
  have hka : (k : ℝ) * a ≤ 2 * u * A / m := by
    rw [le_div_iff₀ hm0]
    have h1 : m ≤ u * inf_place_fld_8 := by rw [div_le_iff₀ hu0] at hκ; linarith only [hκ]
    have e1 := mul_le_mul_of_nonneg_left h1 h_lt_hyp_660.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hsr] : (k : ℝ) ≤ 2 * ∑ α, r α)
      (mul_pos hu0 h_le_hyp_5262).le
    have matrix_linear_eq_lem_9940 : (k : ℝ) * m ≤ 2 * (∑ α, r α) * (u * inf_place_fld_8) := by linarith only [e1, e2]
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 ha.le
    rw [hA]; linarith only [matrix_linear_eq_lem_662]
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
  have h_step_hyp_12044 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
      k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 * k * a := by
    have hper : ∀ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
        k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * Real.log ((Q : ℕ) : ℝ) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hα α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left (c := (k : ℝ) * (a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) +
        2 * a / T) + (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ?_ (h_log_hyp_64 Q)) (le_of_eq ?_)
      · linarith only [hsum]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * Real.log ((Q : ℕ) : ℝ)) := Finset.sum_le_sum hper
      _ = k * a * (8 * c + 16 * ℓ + 2 * u + 100) * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) +
          2 * k * a / T * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 2 * k * a / T * (2 * T) := by
        have h_ne_zero_hyp_1732 : 0 ≤ (k : ℝ) * a := (mul_pos h_lt_hyp_660 ha).le
        have hC : 0 ≤ (k : ℝ) * a * (8 * c + 16 * ℓ + 2 * u + 100) :=
          mul_nonneg h_ne_zero_hyp_1732 (by linarith only [hc0, h_step_hyp_7750, hu0])
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hC)
          (mul_le_mul_of_nonneg_left hS0 (div_nonneg (by linarith only [h_ne_zero_hyp_1732]) val_fld_2864.le))
      _ = _ := by field_simp; ring
  have hsq : Real.sqrt z ≤ m * ℓ := by
    have h : z ≤ (m * ℓ) ^ 2 := by
      have e : 0 ≤ m * ℓ ^ 2 * (m - 1) :=
        mul_nonneg (mul_nonneg hm0.le (sq_nonneg ℓ)) (by linarith only [hm])
      nlinarith only [h_norm_sum_le_hyp_2, e]
    calc Real.sqrt z ≤ Real.sqrt ((m * ℓ) ^ 2) := Real.sqrt_le_sqrt h
      _ = m * ℓ := Real.sqrt_sq (mul_pos hm0 h_step_hyp_7750).le
  have h_step_hyp_43784 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
        (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 2 * m * a / ((Q : ℕ) : ℝ) / T) ≤
      2 * β + (600 * ℓ + 2) * a * (2 * ℓ + 2) := by
    have hper : ∀ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
        (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 2 * m * a / ((Q : ℕ) : ℝ) / T) ≤
        β / T * Real.log ((Q : ℕ) : ℝ) + (600 * ℓ + 2) * a * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hq := hQ Q
      have hq' := hq.ne'
      have hm' := hm0.ne'
      have t1 : 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z ≤ 600 * ℓ * a / ((Q : ℕ) : ℝ) := by
        have h0 : (0 : ℝ) ≤ 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) :=
          mul_nonneg (by positivity) (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
        have h := mul_le_mul_of_nonneg_left hsq h0
        have e : 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * (m * ℓ) = 600 * ℓ * a / ((Q : ℕ) : ℝ) := by
          field_simp; ring
        linarith only [h, e]
      have t2 : 2 * m * a / ((Q : ℕ) : ℝ) / T ≤ 2 * a / ((Q : ℕ) : ℝ) := by
        have e : 2 * m * a / ((Q : ℕ) : ℝ) / T = 2 * a / ((Q : ℕ) : ℝ) * (m / T) := by
          field_simp
        rw [e]
        exact mul_le_of_le_one_right (div_nonneg (by linarith only [ha]) hq.le) (div_le_one_of_le₀ h_le_hyp_7224 val_fld_2864.le)
      refine le_trans (mul_le_mul_of_nonneg_left (c := β / T + 600 * ℓ * a / ((Q : ℕ) : ℝ) +
        2 * a / ((Q : ℕ) : ℝ)) ?_ (h_log_hyp_64 Q)) (le_of_eq ?_)
      · linarith only [t1, t2]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (β / T * Real.log ((Q : ℕ) : ℝ) +
          (600 * ℓ + 2) * a * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = β / T * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) +
          (600 * ℓ + 2) * a * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ β / T * (2 * T) + (600 * ℓ + 2) * a * (2 * ℓ + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hS0 (div_nonneg hβ.le val_fld_2864.le))
          (mul_le_mul_of_nonneg_left hS1 (mul_nonneg (by linarith only [h_step_hyp_7750]) ha.le))
      _ = _ := by field_simp
  have h_le_hyp_464 := mul_le_mul_of_nonneg_left h_step_hyp_43784 h_lt_hyp_660.le
  have h_step_hyp_62428 : (k : ℝ) * β ≤ k * a := mul_le_mul_of_nonneg_left h_mem_hyp_2266 h_lt_hyp_660.le
  set CoreArithmeticNs1442 := ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q with h_step_hyp_52528
  have h_eq_hyp_1326 : A * CoreArithmeticNs1442 ≤ 4 * A * (h_step_hyp_42798 + 3 / m) + k * a * ((8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 +
      4 * (u * ℓ ^ 2) + u + 2 + (600 * ℓ + 2) * (2 * ℓ + 2) + 1) := by
    linarith only [h_eq_hyp_322, h_step_hyp_12044, hDA, h_step_hyp_40508, h_le_hyp_464, h_step_hyp_62428]
  have f1 : 2 * ℓ ^ 2 ≤ u * ℓ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hu2, hℓ]) (sq_nonneg ℓ)
  have linear_recurrence_eq_lem_96 : 2 * ℓ ≤ ℓ ^ 2 := by nlinarith only [hℓ]
  have f2 : 4 * ℓ ≤ u * ℓ ^ 2 := by linarith only [f1, linear_recurrence_eq_lem_96]
  have linear_recurrence_eq_lem_228 : 8 ≤ u * ℓ ^ 2 := by linarith only [f2, hℓ]
  have linear_recurrence_eq_lem_836 : u * 4 ≤ u * ℓ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hℓ]) hu0.le
  have linear_recurrence_eq_lem_360 : u * ℓ * 2 ≤ u * ℓ * ℓ := mul_le_mul_of_nonneg_left hℓ (mul_pos hu0 h_step_hyp_7750).le
  have linear_recurrence_iff_lem_14 : (c : ℝ) * (4 * ℓ) ≤ c * (u * ℓ ^ 2) := mul_le_mul_of_nonneg_left f2 hc0
  have matrix_linear_eq_zero_lem_944 : (c : ℝ) * 8 ≤ c * (u * ℓ ^ 2) := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_228 hc0
  have h_step_hyp_18628 : (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 + 4 * (u * ℓ ^ 2) + u + 2 +
      (600 * ℓ + 2) * (2 * ℓ + 2) + 1 ≤ (1011 + 6 * c) * (u * ℓ ^ 2) := by
    linarith only [f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944]
  have h_ne_zero_hyp_1732 : 0 ≤ (k : ℝ) * a := (mul_pos h_lt_hyp_660 ha).le
  have hB0 : 0 ≤ (1011 + 6 * (c : ℝ)) * (u * ℓ ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left h_step_hyp_18628 h_ne_zero_hyp_1732
  have h2 := mul_le_mul_of_nonneg_right hka hB0
  have hfin : A * CoreArithmeticNs1442 ≤ A * (4 * h_step_hyp_42798 + 12 / m + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m) := by
    have e : 2 * u * A / m * ((1011 + 6 * c) * (u * ℓ ^ 2)) =
        A * (2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m) := by ring
    have e2 : 4 * A * (h_step_hyp_42798 + 3 / m) = A * (4 * h_step_hyp_42798 + 12 / m) := by ring
    linarith only [h_eq_hyp_1326, h1, h2, e, e2]
  have h_eq_hyp_5440 := le_of_mul_le_mul_left hfin h_ne_zero_hyp_1368
  have g1 : 4 * (u * (u * ℓ ^ 2)) ≤ (u * ℓ ^ 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (by nlinarith only [hℓ] : (4 : ℝ) ≤ ℓ ^ 2)
      (mul_pos hu0 (mul_pos hu0 (by positivity : (0 : ℝ) < ℓ ^ 2))).le
    have e : ℓ ^ 2 * (u * (u * ℓ ^ 2)) = (u * ℓ ^ 2) ^ 2 := by ring
    linarith only [h, e]
  have g2 := mul_le_mul_of_nonneg_left g1 hc0
  have coreArithmeticDef_2204 : 12 ≤ (u * ℓ ^ 2) ^ 2 := by nlinarith only [linear_recurrence_eq_lem_228]
  have artin_galois_eq_lem_10278 : ℓ ≤ (u * ℓ ^ 2) ^ 2 := by nlinarith only [f2, linear_recurrence_eq_lem_228, hℓ]
  have artin_galois_eq_lem_1364 := mul_le_mul_of_nonneg_left artin_galois_eq_lem_10278 hc0
  have artin_galois_eq_lem_4184 : 0 ≤ (c : ℝ) * (u * ℓ ^ 2) ^ 2 := by positivity
  have hnum : 12 + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) + 48 * c * ℓ ≤
      (5000 + 100 * c) * (u * ℓ ^ 2) ^ 2 := by
    linarith only [g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184]
  have log_height_le_lem_26 := div_le_div_of_nonneg_right hnum hm0.le
  have e : (12 + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) + 48 * c * ℓ) / m =
      12 / m + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m + 48 * c * ℓ / m := by ring
  linarith only [hX, h_eq_hyp_5440, hY, log_height_le_lem_26, e]


theorem sum_le_lem_1218 {k c : ℕ} {r nn : Fin k → ℝ} {a inf_place_fld_8 ℓ lq h_step_hyp_42798 m nb : ℝ} (ha : 0 ≤ a)
    (hr : ∀ α, 0 ≤ r α ∧ r α ≤ 2) (hℓ : 2 ≤ ℓ) (h_log_lt_hyp_62 : 0 ≤ lq) (hlq : lq ≤ h_step_hyp_42798 + 3 / m) (h_le_hyp_10020 : lq ≤ 2 * ℓ)
    (hnb : nb * lq ≤ ℓ ^ (c + 2)) (hn : ∑ α, r α * nn α ≤ (4 * ∑ α, r α) * inf_place_fld_8 + k * ℓ ^ c) (hκ : 0 ≤ inf_place_fld_8) :
    ∑ α, r α * a * ((nn α + nb) * lq) + k * a * ℓ ^ c ≤
      4 * ((∑ α, r α) * inf_place_fld_8 * a) * (h_step_hyp_42798 + 3 / m) + k * a * (4 * ℓ ^ (c + 2)) := by
  have e : ∑ α, r α * a * ((nn α + nb) * lq) = a * lq * ∑ α, r α * nn α + a * (nb * lq) * ∑ α, r α := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h_step_hyp_14068 : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ => (hr α).1
  have h_le_hyp_668 : ∑ α, r α ≤ 2 * k := by
    calc ∑ α, r α ≤ ∑ _α : Fin k, (2 : ℝ) := Finset.sum_le_sum fun α _ => (hr α).2
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_le_hyp_13276 : 1 ≤ ℓ := by linarith only [hℓ]
  have hp1 : 2 * (ℓ ^ c * ℓ) ≤ ℓ ^ (c + 2) := by
    rw [pow_add, sq]
    have := mul_le_mul_of_nonneg_left (by nlinarith only [hℓ] : 2 * ℓ ≤ ℓ * ℓ) (by positivity : (0 : ℝ) ≤ ℓ ^ c)
    linarith only [this]
  have hp2 : ℓ ^ c ≤ ℓ ^ (c + 2) := pow_le_pow_right₀ h_le_hyp_13276 (by omega)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have matrix_linear_ne_zero_lem_686 : 0 ≤ a * lq := mul_nonneg ha h_log_lt_hyp_62
  have t1 := mul_le_mul_of_nonneg_left hn matrix_linear_ne_zero_lem_686
  have t2 : a * lq * (k * ℓ ^ c) ≤ k * a * ℓ ^ (c + 2) := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_10020 (by positivity : (0 : ℝ) ≤ k * a * ℓ ^ c)
    have h2 := mul_le_mul_of_nonneg_left hp1 (by positivity : (0 : ℝ) ≤ k * a)
    nlinarith only [this, h2]
  have matrix_linear_le_lem_2088 : a * (nb * lq) * ∑ α, r α ≤ k * a * (2 * ℓ ^ (c + 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hnb ha
    have h2 := mul_le_mul h1 h_le_hyp_668 h_step_hyp_14068 (by positivity)
    nlinarith only [h2]
  have matrix_linear_lt_lem_352 : a * lq * ((4 * ∑ α, r α) * inf_place_fld_8) ≤ 4 * ((∑ α, r α) * inf_place_fld_8 * a) * (h_step_hyp_42798 + 3 / m) := by
    have := mul_le_mul_of_nonneg_left hlq (by positivity : (0 : ℝ) ≤ 4 * ((∑ α, r α) * inf_place_fld_8 * a))
    nlinarith only [this]
  have matrix_linear_eq_lem_12402 := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ k * a)
  rw [e]
  nlinarith only [t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402]

end AnalyticZeroFree.CoreArithmeticNs532
