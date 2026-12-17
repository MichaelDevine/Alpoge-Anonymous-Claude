module
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833.AuxNs1021

theorem le_of_log_sqrt_lem_2 {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes}
    {r n E : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {aux_sym_6518 a m ℓ β T η K z h_step_37787 aux_sym_2868 aux_sym_2374 X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (h_step_20545 : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ aux_sym_6518) (ha : 0 < a) (hβ : 0 < β) (h_step_29591 : β ≤ a)
    (h_step_25893 : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ))
    (hη : 0 ≤ η) (h_step_29504 : η * m ≤ 1) (hK : 0 ≤ K) (h_step_27655 : K * η ≤ 2 * ℓ) (h_step_9658 : z ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : aux_sym_2868 ≤ 4 * ((∑ α, r α) * aux_sym_6518 * a) * (h_step_37787 + 3 / m) + k * a * (4 * ℓ ^ (c + 2)))
    (h_step_35767 : aux_sym_2374 ≤ k * a * ℓ ^ c)
    (h_step_2030 : (∑ α, r α) * aux_sym_6518 * a * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      aux_sym_2868 + aux_sym_2374 + (k : ℝ) * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
          (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z +
            2 * m * a / ((Q : ℕ) : ℝ) / T) +
        (k : ℝ) * β)
    (hX : X ≤ ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 48 * c * ℓ / m) :
    X ≤ 4 * h_step_37787 + (5000 + 100 * c) * ℓ ^ (2 * c + 4) / m := by
  have hm : 2 ≤ m := hℓ.trans h_step_20545
  have hm0 : 0 < m := by linarith only [hm]
  have aux_sym_4786 : 0 < T := by linarith only [hm, h_step_25893]
  have h_step_6812 : 0 < ℓ := by linarith only [hℓ]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : ∀ Q : Nat.Primes, 0 < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have h_step_6634 : ∀ Q : Nat.Primes, 0 ≤ Real.log ((Q : ℕ) : ℝ) := fun Q =>
    Real.log_nonneg (by exact_mod_cast Q.2.one_lt.le)
  have aux_sym_5406 : ℓ ^ (c + 2) = ℓ ^ c * ℓ ^ 2 := pow_add _ _ _
  have hpow2 : ℓ ^ (2 * c + 4) = (ℓ ^ c * ℓ ^ 2) ^ 2 := by
    rw [show 2 * c + 4 = (c + 2) + (c + 2) by ring, pow_add, aux_sym_5406]; ring
  rw [aux_sym_5406] at hDA
  rw [hpow2]
  set u := ℓ ^ c with hu
  have hu2 : ℓ ≤ u := by rw [hu]; exact le_self_pow₀ (by linarith only [hℓ]) (by omega)
  have hu0 : 0 < u := by linarith only [hu2, hℓ]
  have hsr : (k : ℝ) / 2 ≤ ∑ α, r α := by
    calc (k : ℝ) / 2 = ∑ _α : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun α _ => (hr α).1
  have h_step_55350 : 0 < ∑ α, r α := by linarith only [hsr, h_step_17142]
  have h_step_18868 : 0 < aux_sym_6518 := lt_of_lt_of_le (div_pos hm0 hu0) hκ
  set A := (∑ α, r α) * aux_sym_6518 * a with hA
  have h_step_37854 : 0 < A := mul_pos (mul_pos h_step_55350 h_step_18868) ha
  have hka : (k : ℝ) * a ≤ 2 * u * A / m := by
    rw [le_div_iff₀ hm0]
    have h1 : m ≤ u * aux_sym_6518 := by rw [div_le_iff₀ hu0] at hκ; linarith only [hκ]
    have e1 := mul_le_mul_of_nonneg_left h1 h_step_17142.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hsr] : (k : ℝ) ≤ 2 * ∑ α, r α)
      (mul_pos hu0 h_step_18868).le
    have aux_sym_7858 : (k : ℝ) * m ≤ 2 * (∑ α, r α) * (u * aux_sym_6518) := by linarith only [e1, e2]
    have aux_sym_755 := mul_le_mul_of_nonneg_right aux_sym_7858 ha.le
    rw [hA]; linarith only [aux_sym_755]
  have hα : ∀ α (Q : Nat.Primes), 4 * n α * E α / ((Q : ℕ) : ℝ) + β / T * Real.log (r α * a / β) +
      4 * η * s α Q * (K * η) ≤ a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) + 2 * a / T := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨aux_sym_1930, hn1⟩ := hn α
    obtain ⟨h_step_4308, aux_sym_4735⟩ := hE α
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨hr1, aux_sym_4352⟩ := hr α
    have t1 : 4 * n α * E α ≤ 8 * c * a := by
      have h := mul_le_mul hn1 aux_sym_4735 h_step_4308 (by linarith only [hm0])
      have e : 2 * m * (c * a / m) = 2 * c * a := by field_simp
      linarith only [h, e]
    have h_step_20771 : 4 * n α * E α / ((Q : ℕ) : ℝ) ≤ 8 * c * a / ((Q : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right t1 hq.le
    have t2 : β / T * Real.log (r α * a / β) ≤ 2 * a / T := by
      have hr0 : 0 < r α := by linarith only [hr1]
      have hx : 0 < r α * a / β := div_pos (mul_pos hr0 ha) hβ
      have hl : Real.log (r α * a / β) ≤ r α * a / β := by
        have := Real.log_le_sub_one_of_pos hx; linarith only [this]
      have h := mul_le_mul_of_nonneg_left hl (div_nonneg hβ.le aux_sym_4786.le)
      have e : β / T * (r α * a / β) = r α * a / T := by field_simp
      have e2 : r α * a / T ≤ 2 * a / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right aux_sym_4352 ha.le) aux_sym_4786.le
      linarith only [h, e, e2]
    have aux_sym_9222 : 4 * η * s α Q * (K * η) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      have h_step_40032 : 0 ≤ 4 * η := by linarith only [hη]
      have hb : 0 ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) :=
        mul_nonneg h_step_40032 (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
      have h1 : 4 * η * s α Q * (K * η) ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 h_step_40032) h_step_27655 (mul_nonneg hK hη) hb
      have e : 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) = 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) := by
        field_simp; ring
      have h2 : 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by have := mul_pos h_step_6812 ha; linarith only [this]) hq.le) h_step_29504
      linarith only [h1, e, h2]
    have aux_sym_7858 : a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) = 8 * c * a / ((Q : ℕ) : ℝ) + 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      ring
    linarith only [h_step_20771, t2, aux_sym_9222, aux_sym_7858]
  have h_step_10607 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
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
        2 * a / T) + (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ?_ (h_step_6634 Q)) (le_of_eq ?_)
      · linarith only [hsum]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * Real.log ((Q : ℕ) : ℝ)) := Finset.sum_le_sum hper
      _ = k * a * (8 * c + 16 * ℓ + 2 * u + 100) * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) +
          2 * k * a / T * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 2 * k * a / T * (2 * T) := by
        have h_step_46655 : 0 ≤ (k : ℝ) * a := (mul_pos h_step_17142 ha).le
        have hC : 0 ≤ (k : ℝ) * a * (8 * c + 16 * ℓ + 2 * u + 100) :=
          mul_nonneg h_step_46655 (by linarith only [hc0, h_step_6812, hu0])
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hC)
          (mul_le_mul_of_nonneg_left hS0 (div_nonneg (by linarith only [h_step_46655]) aux_sym_4786.le))
      _ = _ := by field_simp; ring
  have hsq : Real.sqrt z ≤ m * ℓ := by
    have h : z ≤ (m * ℓ) ^ 2 := by
      have e : 0 ≤ m * ℓ ^ 2 * (m - 1) :=
        mul_nonneg (mul_nonneg hm0.le (sq_nonneg ℓ)) (by linarith only [hm])
      nlinarith only [h_step_9658, e]
    calc Real.sqrt z ≤ Real.sqrt ((m * ℓ) ^ 2) := Real.sqrt_le_sqrt h
      _ = m * ℓ := Real.sqrt_sq (mul_pos hm0 h_step_6812).le
  have h_step_38681 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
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
        exact mul_le_of_le_one_right (div_nonneg (by linarith only [ha]) hq.le) (div_le_one_of_le₀ h_step_25893 aux_sym_4786.le)
      refine le_trans (mul_le_mul_of_nonneg_left (c := β / T + 600 * ℓ * a / ((Q : ℕ) : ℝ) +
        2 * a / ((Q : ℕ) : ℝ)) ?_ (h_step_6634 Q)) (le_of_eq ?_)
      · linarith only [t1, t2]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (β / T * Real.log ((Q : ℕ) : ℝ) +
          (600 * ℓ + 2) * a * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = β / T * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) +
          (600 * ℓ + 2) * a * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ β / T * (2 * T) + (600 * ℓ + 2) * a * (2 * ℓ + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hS0 (div_nonneg hβ.le aux_sym_4786.le))
          (mul_le_mul_of_nonneg_left hS1 (mul_nonneg (by linarith only [h_step_6812]) ha.le))
      _ = _ := by field_simp
  have h_step_1651 := mul_le_mul_of_nonneg_left h_step_38681 h_step_17142.le
  have h_step_55275 : (k : ℝ) * β ≤ k * a := mul_le_mul_of_nonneg_left h_step_29591 h_step_17142.le
  set aux_sym_3673 := ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q with h_step_46499
  have h_step_7688 : A * aux_sym_3673 ≤ 4 * A * (h_step_37787 + 3 / m) + k * a * ((8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 +
      4 * (u * ℓ ^ 2) + u + 2 + (600 * ℓ + 2) * (2 * ℓ + 2) + 1) := by
    linarith only [h_step_2030, h_step_10607, hDA, h_step_35767, h_step_1651, h_step_55275]
  have f1 : 2 * ℓ ^ 2 ≤ u * ℓ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hu2, hℓ]) (sq_nonneg ℓ)
  have aux_sym_1305 : 2 * ℓ ≤ ℓ ^ 2 := by nlinarith only [hℓ]
  have f2 : 4 * ℓ ≤ u * ℓ ^ 2 := by linarith only [f1, aux_sym_1305]
  have aux_sym_2616 : 8 ≤ u * ℓ ^ 2 := by linarith only [f2, hℓ]
  have aux_sym_9157 : u * 4 ≤ u * ℓ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hℓ]) hu0.le
  have aux_sym_3991 : u * ℓ * 2 ≤ u * ℓ * ℓ := mul_le_mul_of_nonneg_left hℓ (mul_pos hu0 h_step_6812).le
  have aux_sym_2362 : (c : ℝ) * (4 * ℓ) ≤ c * (u * ℓ ^ 2) := mul_le_mul_of_nonneg_left f2 hc0
  have aux_sym_6272 : (c : ℝ) * 8 ≤ c * (u * ℓ ^ 2) := mul_le_mul_of_nonneg_left aux_sym_2616 hc0
  have h_step_16455 : (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 + 4 * (u * ℓ ^ 2) + u + 2 +
      (600 * ℓ + 2) * (2 * ℓ + 2) + 1 ≤ (1011 + 6 * c) * (u * ℓ ^ 2) := by
    linarith only [f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272]
  have h_step_46655 : 0 ≤ (k : ℝ) * a := (mul_pos h_step_17142 ha).le
  have hB0 : 0 ≤ (1011 + 6 * (c : ℝ)) * (u * ℓ ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left h_step_16455 h_step_46655
  have h2 := mul_le_mul_of_nonneg_right hka hB0
  have hfin : A * aux_sym_3673 ≤ A * (4 * h_step_37787 + 12 / m + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m) := by
    have e : 2 * u * A / m * ((1011 + 6 * c) * (u * ℓ ^ 2)) =
        A * (2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m) := by ring
    have e2 : 4 * A * (h_step_37787 + 3 / m) = A * (4 * h_step_37787 + 12 / m) := by ring
    linarith only [h_step_7688, h1, h2, e, e2]
  have h_step_31354 := le_of_mul_le_mul_left hfin h_step_37854
  have g1 : 4 * (u * (u * ℓ ^ 2)) ≤ (u * ℓ ^ 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (by nlinarith only [hℓ] : (4 : ℝ) ≤ ℓ ^ 2)
      (mul_pos hu0 (mul_pos hu0 (by positivity : (0 : ℝ) < ℓ ^ 2))).le
    have e : ℓ ^ 2 * (u * (u * ℓ ^ 2)) = (u * ℓ ^ 2) ^ 2 := by ring
    linarith only [h, e]
  have g2 := mul_le_mul_of_nonneg_left g1 hc0
  have aux_sym_8244 : 12 ≤ (u * ℓ ^ 2) ^ 2 := by nlinarith only [aux_sym_2616]
  have aux_sym_10718 : ℓ ≤ (u * ℓ ^ 2) ^ 2 := by nlinarith only [f2, aux_sym_2616, hℓ]
  have aux_sym_1654 := mul_le_mul_of_nonneg_left aux_sym_10718 hc0
  have aux_sym_4651 : 0 ≤ (c : ℝ) * (u * ℓ ^ 2) ^ 2 := by positivity
  have hnum : 12 + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) + 48 * c * ℓ ≤
      (5000 + 100 * c) * (u * ℓ ^ 2) ^ 2 := by
    linarith only [g1, g2, aux_sym_8244, aux_sym_1654, aux_sym_4651]
  have aux_sym_2075 := div_le_div_of_nonneg_right hnum hm0.le
  have e : (12 + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) + 48 * c * ℓ) / m =
      12 / m + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m + 48 * c * ℓ / m := by ring
  linarith only [hX, h_step_31354, hY, aux_sym_2075, e]


theorem sum_le_lem_359 {k c : ℕ} {r nn : Fin k → ℝ} {a aux_sym_6518 ℓ lq h_step_37787 m nb : ℝ} (ha : 0 ≤ a)
    (hr : ∀ α, 0 ≤ r α ∧ r α ≤ 2) (hℓ : 2 ≤ ℓ) (h_step_49658 : 0 ≤ lq) (hlq : lq ≤ h_step_37787 + 3 / m) (h_step_35727 : lq ≤ 2 * ℓ)
    (hnb : nb * lq ≤ ℓ ^ (c + 2)) (hn : ∑ α, r α * nn α ≤ (4 * ∑ α, r α) * aux_sym_6518 + k * ℓ ^ c) (hκ : 0 ≤ aux_sym_6518) :
    ∑ α, r α * a * ((nn α + nb) * lq) + k * a * ℓ ^ c ≤
      4 * ((∑ α, r α) * aux_sym_6518 * a) * (h_step_37787 + 3 / m) + k * a * (4 * ℓ ^ (c + 2)) := by
  have e : ∑ α, r α * a * ((nn α + nb) * lq) = a * lq * ∑ α, r α * nn α + a * (nb * lq) * ∑ α, r α := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h_step_12408 : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ => (hr α).1
  have h_step_2433 : ∑ α, r α ≤ 2 * k := by
    calc ∑ α, r α ≤ ∑ _α : Fin k, (2 : ℝ) := Finset.sum_le_sum fun α _ => (hr α).2
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_step_47870 : 1 ≤ ℓ := by linarith only [hℓ]
  have hp1 : 2 * (ℓ ^ c * ℓ) ≤ ℓ ^ (c + 2) := by
    rw [pow_add, sq]
    have := mul_le_mul_of_nonneg_left (by nlinarith only [hℓ] : 2 * ℓ ≤ ℓ * ℓ) (by positivity : (0 : ℝ) ≤ ℓ ^ c)
    linarith only [this]
  have hp2 : ℓ ^ c ≤ ℓ ^ (c + 2) := pow_le_pow_right₀ h_step_47870 (by omega)
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have aux_sym_8854 : 0 ≤ a * lq := mul_nonneg ha h_step_49658
  have t1 := mul_le_mul_of_nonneg_left hn aux_sym_8854
  have t2 : a * lq * (k * ℓ ^ c) ≤ k * a * ℓ ^ (c + 2) := by
    have := mul_le_mul_of_nonneg_left h_step_35727 (by positivity : (0 : ℝ) ≤ k * a * ℓ ^ c)
    have h2 := mul_le_mul_of_nonneg_left hp1 (by positivity : (0 : ℝ) ≤ k * a)
    nlinarith only [this, h2]
  have aux_sym_9222 : a * (nb * lq) * ∑ α, r α ≤ k * a * (2 * ℓ ^ (c + 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hnb ha
    have h2 := mul_le_mul h1 h_step_2433 h_step_12408 (by positivity)
    nlinarith only [h2]
  have aux_sym_8421 : a * lq * ((4 * ∑ α, r α) * aux_sym_6518) ≤ 4 * ((∑ α, r α) * aux_sym_6518 * a) * (h_step_37787 + 3 / m) := by
    have := mul_le_mul_of_nonneg_left hlq (by positivity : (0 : ℝ) ≤ 4 * ((∑ α, r α) * aux_sym_6518 * a))
    nlinarith only [this]
  have aux_sym_9739 := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ k * a)
  rw [e]
  nlinarith only [t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739]

end aux_sym_9833.AuxNs1021
