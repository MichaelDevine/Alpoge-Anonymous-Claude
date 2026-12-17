module
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833.Field.AuxNs305.LogSqrtNs

theorem le_of_log_sqrt_lem {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes} {sh : Nat.Primes → ℝ}
    {r n E hi : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {aux_sym_6518 a m ℓ β T η K z lq d ce aux_sym_9065 aux_sym_2868 aux_sym_2374 aux_sym_9989 X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (h_step_20545 : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ aux_sym_6518) (ha : 0 < a) (hβ : 0 < β) (h_step_29591 : β ≤ a)
    (h_step_25893 : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hnr : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * aux_sym_6518 + k * ℓ ^ c)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hhi : ∀ α, 0 ≤ hi α ∧ hi α ≤ c * a / m)
    (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ)) (h_step_45126 : ∀ Q, 0 ≤ sh Q ∧ sh Q ≤ 1)
    (hη : 0 ≤ η) (h_step_29504 : η * m ≤ 1) (hK : 0 ≤ K) (h_step_27655 : K * η ≤ 2 * ℓ) (h_step_18726 : 0 ≤ z) (h_step_9658 : z ≤ m * ℓ ^ 3)
    (hd : 1 ≤ d) (h_step_49658 : 0 ≤ lq) (hlq : lq ≤ 2 * ℓ) (hce : 0 ≤ ce) (h_step_35407 : 0 ≤ aux_sym_9065) (aux_sym_10160 : aux_sym_9065 ≤ ℓ)
    (h_step_2706 : 0 ≤ aux_sym_9989) (h_step_8977 : aux_sym_9989 ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : aux_sym_2868 ≤ ∑ α, r α * a * (aux_sym_9989 + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) + k * a * ℓ ^ c)
    (h_step_35767 : aux_sym_2374 ≤ k * a * ℓ ^ c)
    (h_step_2030 : (∑ α, r α) * aux_sym_6518 * a * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      aux_sym_2868 + aux_sym_2374 - (1 - η) * aux_sym_9989 * ∑ α, (r α * a - hi α) +
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * aux_sym_9065 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) +
        (k : ℝ) * (10 ^ 4 * aux_sym_9065 ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * aux_sym_9989 + 2 * a + 10 * β))
    (hX : X ≤ ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 200 * c * ℓ / m) :
    X ≤ 4 * lq / d + 10 ^ 7 * (c + ce + 1) ^ 2 * ℓ ^ (2 * c + 8) / m := by
  have hm : 2 ≤ m := hℓ.trans h_step_20545
  have hm0 : 0 < m := by linarith only [hm]
  have hm' : m ≠ 0 := hm0.ne'
  have aux_sym_4786 : 0 < T := by linarith only [hm, h_step_25893]
  have hT' : T ≠ 0 := aux_sym_4786.ne'
  have h_step_6812 : 0 < ℓ := by linarith only [hℓ]
  have h_step_6045 : 0 ≤ ℓ := h_step_6812.le
  have h_step_47870 : (1 : ℝ) ≤ ℓ := by linarith only [hℓ]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : ∀ Q : Nat.Primes, 0 < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have h_step_6634 : ∀ Q : Nat.Primes, 0 ≤ Real.log ((Q : ℕ) : ℝ) := fun Q =>
    Real.log_nonneg (by exact_mod_cast Q.2.one_lt.le)
  have hw : ∀ Q : Nat.Primes, 0 ≤ sh Q * Real.log ((Q : ℕ) : ℝ) := fun Q =>
    mul_nonneg (h_step_45126 Q).1 (h_step_6634 Q)
  have aux_sym_5406 : ℓ ^ (2 * c + 8) = (ℓ ^ c) ^ 2 * ℓ ^ 8 := by rw [pow_add, pow_mul']
  rw [aux_sym_5406]
  set u := ℓ ^ c with hu
  have hu2 : ℓ ≤ u := by rw [hu]; exact le_self_pow₀ h_step_47870 (by omega)
  have hu0 : 0 < u := by linarith only [hu2, hℓ]
  have hu1 : 1 ≤ u := by linarith only [hu2, hℓ]
  have hsr : (k : ℝ) / 2 ≤ ∑ α, r α := by
    calc (k : ℝ) / 2 = ∑ _α : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun α _ => (hr α).1
  have h_step_10169 : ∑ α, r α ≤ 2 * k := by
    calc ∑ α, r α ≤ ∑ _α : Fin k, (2 : ℝ) := Finset.sum_le_sum fun α _ => (hr α).2
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_step_5248 : 0 ≤ ∑ α, hi α := Finset.sum_nonneg fun α _ => (hhi α).1
  have h_step_4282 : ∑ α, hi α ≤ k * (c * a / m) := by
    calc ∑ α, hi α ≤ ∑ _α : Fin k, (c * a / m : ℝ) := Finset.sum_le_sum fun α _ => (hhi α).2
      _ = k * (c * a / m) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_43570 : ∑ α, r α * a * (aux_sym_9989 + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) =
      a * aux_sym_9989 * ∑ α, r α + a * (lq / d) * ∑ α, r α * n α + a * (lq / d) * ∑ α, r α +
        a * (2 * ce + 3) * ℓ * ∑ α, r α := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h_step_45229 : ∑ α, (r α * a - hi α) = (∑ α, r α) * a - ∑ α, hi α := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  set aux_sym_4890 := ∑ α, r α with h_step_34500
  set h_step_11087 := ∑ α, r α * n α with h_step_2619
  set h_step_47549 := ∑ α, hi α with h_step_11203
  set Sf := ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q with h_step_45993
  have h_step_55350 : 0 < aux_sym_4890 := by linarith only [hsr, h_step_17142]
  have h_step_18868 : 0 < aux_sym_6518 := lt_of_lt_of_le (div_pos hm0 hu0) hκ
  have h_step_37854 : 0 < aux_sym_4890 * aux_sym_6518 * a := mul_pos (mul_pos h_step_55350 h_step_18868) ha
  have hka : (k : ℝ) * a * m ≤ 2 * u * (aux_sym_4890 * aux_sym_6518 * a) := by
    have h1 : m ≤ u * aux_sym_6518 := by rw [div_le_iff₀ hu0] at hκ; linarith only [hκ]
    have e1 := mul_le_mul_of_nonneg_left h1 h_step_17142.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hsr] : (k : ℝ) ≤ 2 * aux_sym_4890)
      (mul_pos hu0 h_step_18868).le
    have aux_sym_7858 : (k : ℝ) * m ≤ 2 * aux_sym_4890 * (u * aux_sym_6518) := by linarith only [e1, e2]
    have aux_sym_755 := mul_le_mul_of_nonneg_right aux_sym_7858 ha.le
    linarith only [aux_sym_755]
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
  have h_step_10607 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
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
        have h_step_46655 : 0 ≤ (k : ℝ) * a := (mul_pos h_step_17142 ha).le
        have hC : 0 ≤ (k : ℝ) * a * (8 * c + 16 * ℓ + 2 * u + 100) :=
          mul_nonneg h_step_46655 (by linarith only [hc0, h_step_6812, hu0])
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hC)
          (mul_le_mul_of_nonneg_left hS0 (div_nonneg (by linarith only [h_step_46655]) aux_sym_4786.le))
      _ = _ := by field_simp <;> ring
  have hsq : Real.sqrt z ≤ m * ℓ ^ 2 := by
    have h4 : 4 ≤ m * ℓ := by nlinarith only [hm, hℓ]
    have e : 0 ≤ m * ℓ ^ 3 * (m * ℓ - 1) :=
      mul_nonneg (mul_nonneg hm0.le (pow_nonneg h_step_6045 3)) (by linarith only [h4])
    have h : z ≤ (m * ℓ ^ 2) ^ 2 := by nlinarith only [h_step_9658, e]
    calc Real.sqrt z ≤ Real.sqrt ((m * ℓ ^ 2) ^ 2) := Real.sqrt_le_sqrt h
      _ = m * ℓ ^ 2 := Real.sqrt_sq (mul_pos hm0 (pow_pos h_step_6812 2)).le
  have h_step_8237 : aux_sym_9065 ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ h_step_35407 aux_sym_10160 2
  have hB0 : 0 ≤ 2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ := by
    have h1 := mul_nonneg (mul_nonneg hc0 hce) h_step_6045
    have h2 := pow_nonneg h_step_6045 4
    linarith only [h1, h2]
  have hβ' : ∀ α (Q : Nat.Primes), 3 * β / T +
      10 ^ 4 * aux_sym_9065 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
      ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤
      3 * β / T + a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨h_step_10482, h_step_476⟩ := hhi α
    have h_step_33655 : 0 ≤ (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) :=
      mul_nonneg (inv_nonneg.2 (sq_nonneg m))
        (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
    have t1 : 10 ^ 4 * aux_sym_9065 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z ≤
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by
      have h1 : 10 ^ 4 * aux_sym_9065 ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z ≤
          10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [h_step_8237]) h_step_33655) hsq (Real.sqrt_nonneg z)
          (mul_nonneg (by positivity) h_step_33655)
      have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) =
          2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by field_simp <;> ring
      calc _ = 10 ^ 4 * aux_sym_9065 ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z := by ring
        _ ≤ _ := h1
        _ = _ := e
    have t2 : 3 * η * s α Q ≤ 6 * a / ((Q : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hs1 (by linarith only [hη] : (0 : ℝ) ≤ 3 * η)
      have e : 3 * η * (2 * m * a / ((Q : ℕ) : ℝ)) = 6 * a / ((Q : ℕ) : ℝ) * (η * m) := by ring
      have h2 : 6 * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 6 * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by linarith only [ha]) hq.le) h_step_29504
      linarith only [h, e, h2]
    have aux_sym_9222 : ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤ 2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by
      have h0 : 0 ≤ ce * (2 * m) * ℓ := mul_nonneg (mul_nonneg hce (by linarith only [hm0])) h_step_6045
      have h := mul_le_mul_of_nonneg_left h_step_476 h0
      have e : ce * (2 * m) * ℓ * (c * a / m) = 2 * c * ce * ℓ * a := by field_simp <;> ring
      exact div_le_div_of_nonneg_right (by linarith only [h, e]) hq.le
    have aux_sym_7858 : a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) =
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) + 6 * a / ((Q : ℕ) : ℝ) +
          2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by ring
    linarith only [t1, t2, aux_sym_9222, aux_sym_7858]
  have h_step_38681 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * aux_sym_9065 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
      6 * k * β + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * aux_sym_9065 ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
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
            (div_nonneg (by have := mul_pos h_step_17142 hβ; linarith only [this]) aux_sym_4786.le))
          (mul_le_mul_of_nonneg_left hS1 (mul_nonneg (mul_pos h_step_17142 ha).le hB0))
      _ = _ := by field_simp <;> ring
  have h_step_19127 : (k : ℝ) * (10 ^ 4 * aux_sym_9065 ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * aux_sym_9989 + 2 * a + 10 * β) ≤
      k * a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by
    have h_step_1054 : 0 ≤ (m ^ 2)⁻¹ * (2 * a) := mul_nonneg (inv_nonneg.2 (sq_nonneg m)) (by linarith only [ha])
    have h1 : 10 ^ 4 * aux_sym_9065 ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z ≤
        10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [h_step_8237]) h_step_1054) hsq (Real.sqrt_nonneg z)
        (mul_nonneg (by positivity) h_step_1054)
    have h2 := mul_le_mul h1 h_step_8977 h_step_2706
      (mul_nonneg (mul_nonneg (by positivity) h_step_1054) (mul_nonneg hm0.le (sq_nonneg ℓ)))
    have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) * (m * ℓ ^ 2) = 2 * 10 ^ 4 * a * ℓ ^ 6 := by
      field_simp <;> ring
    have e2 : 10 ^ 4 * aux_sym_9065 ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * aux_sym_9989 =
        10 ^ 4 * aux_sym_9065 ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z * aux_sym_9989 := by ring
    have h3 : 10 ^ 4 * aux_sym_9065 ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * aux_sym_9989 + 2 * a + 10 * β ≤
        a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by linarith only [h2, e, e2, h_step_29591]
    have := mul_le_mul_of_nonneg_left h3 h_step_17142.le
    linarith only [this]
  have h_step_37676 : aux_sym_2868 + aux_sym_2374 - (1 - η) * aux_sym_9989 * ∑ α, (r α * a - hi α) ≤
      4 * (aux_sym_4890 * aux_sym_6518 * a) * (lq / d) +
        k * a * (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := by
    rw [h_step_45229]
    have h_step_37759 : η * aux_sym_9989 ≤ ℓ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left h_step_8977 hη
      have h2 := mul_le_mul_of_nonneg_right h_step_29504 (sq_nonneg ℓ)
      linarith only [h, h2]
    have h_step_49635 : a * aux_sym_4890 ≤ 2 * k * a := by
      have := mul_le_mul_of_nonneg_left h_step_10169 ha.le; linarith only [this]
    have aux_sym_7635 : η * aux_sym_9989 * (a * aux_sym_4890) ≤ ℓ ^ 2 * (2 * k * a) :=
      mul_le_mul h_step_37759 h_step_49635 (mul_nonneg ha.le h_step_55350.le) (sq_nonneg ℓ)
    have aux_sym_4725 : (1 - η) * aux_sym_9989 * h_step_47549 ≤ k * c * a * ℓ ^ 2 := by
      have h := mul_le_mul h_step_8977 h_step_4282 h_step_5248 (mul_nonneg hm0.le (sq_nonneg ℓ))
      have e : m * ℓ ^ 2 * (k * (c * a / m)) = k * c * a * ℓ ^ 2 := by field_simp <;> ring
      have h3 : 0 ≤ η * (aux_sym_9989 * h_step_47549) := mul_nonneg hη (mul_nonneg h_step_2706 h_step_5248)
      linarith only [h, e, h3]
    have hqd0 : 0 ≤ lq / d := div_nonneg h_step_49658 (by linarith only [hd])
    have h_step_8192 : lq / d ≤ 2 * ℓ := (div_le_self h_step_49658 hd).trans hlq
    have aux_sym_5959 : a * (lq / d) * h_step_11087 + a * (lq / d) * aux_sym_4890 ≤
        4 * (aux_sym_4890 * aux_sym_6518 * a) * (lq / d) + 2 * ℓ * (k * a * (u + 2)) := by
      have h0 : 0 ≤ a * (lq / d) := mul_nonneg ha.le hqd0
      have hs' : h_step_11087 + aux_sym_4890 ≤ 4 * aux_sym_4890 * aux_sym_6518 + k * u + 2 * k := by linarith only [hnr, h_step_10169]
      have h := mul_le_mul_of_nonneg_left hs' h0
      have h2 : lq / d * (k * a * (u + 2)) ≤ 2 * ℓ * (k * a * (u + 2)) :=
        mul_le_mul_of_nonneg_right h_step_8192 (mul_nonneg (mul_pos h_step_17142 ha).le (by linarith only [hu0]))
      linarith only [h, h2]
    have aux_sym_6145 : a * (2 * ce + 3) * ℓ * aux_sym_4890 ≤ a * (2 * ce + 3) * ℓ * (2 * k) :=
      mul_le_mul_of_nonneg_left h_step_10169 (mul_nonneg (mul_nonneg ha.le (by linarith only [hce])) h_step_6045)
    linarith only [hDA, h_step_43570, h_step_35767, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145]
  have aux_sym_9197 : 1 ≤ (c : ℝ) + ce + 1 := by linarith only [hc0, hce]
  obtain ⟨aux_sym_2246, aux_sym_2752⟩ : ∃ aux_sym_2246 : ℝ, aux_sym_2246 = ((c : ℝ) + ce + 1) ^ 2 := ⟨_, rfl⟩
  rw [← aux_sym_2752]
  have h_step_27643 : (c : ℝ) + ce + 1 ≤ aux_sym_2246 := by rw [aux_sym_2752]; nlinarith only [aux_sym_9197]
  have h_step_41928 : (c : ℝ) ≤ aux_sym_2246 := by linarith only [h_step_27643, hce]
  have h_step_10956 : ce ≤ aux_sym_2246 := by linarith only [h_step_27643, hc0]
  have h_step_3076 : (1 : ℝ) ≤ aux_sym_2246 := by linarith only [h_step_27643, hc0, hce]
  have h_step_41733 : (c : ℝ) * ce ≤ aux_sym_2246 := by
    rw [aux_sym_2752, sq]
    exact mul_le_mul (by linarith only [hce]) (by linarith only [hc0]) hce (by linarith only [aux_sym_9197])
  have p1 : ℓ ≤ ℓ ^ 6 := le_self_pow₀ h_step_47870 (by norm_num)
  have p2 : ℓ ^ 2 ≤ ℓ ^ 6 := pow_le_pow_right₀ h_step_47870 (by norm_num)
  have aux_sym_2364 : ℓ ^ 4 ≤ ℓ ^ 6 := pow_le_pow_right₀ h_step_47870 (by norm_num)
  have aux_sym_7726 : ℓ ^ 5 ≤ ℓ ^ 6 := pow_le_pow_right₀ h_step_47870 (by norm_num)
  have p0 : 1 ≤ ℓ ^ 6 := one_le_pow₀ h_step_47870
  have key : ∀ x y w : ℝ, 0 ≤ x → x ≤ aux_sym_2246 → 0 ≤ y → y ≤ u → 0 ≤ w → w ≤ ℓ ^ 6 →
      0 ≤ x * y * w ∧ x * y * w ≤ aux_sym_2246 * u * ℓ ^ 6 := fun x y w hx hX hy hY hw' hW =>
    ⟨mul_nonneg (mul_nonneg hx hy) hw',
      mul_le_mul (mul_le_mul hX hY hy (by linarith only [h_step_3076])) hW hw'
        (mul_nonneg (by linarith only [h_step_3076]) hu0.le)⟩
  have aux_sym_1247 := pow_nonneg h_step_6045 2
  obtain ⟨aux_sym_5306, aux_sym_9997⟩ := key 1 1 1 zero_le_one h_step_3076 zero_le_one hu1 zero_le_one p0
  obtain ⟨h_step_29307, h_step_4306⟩ := key c 1 1 hc0 h_step_41928 zero_le_one hu1 zero_le_one p0
  obtain ⟨h_step_47039, h_step_28171⟩ := key ce 1 ℓ hce h_step_10956 zero_le_one hu1 h_step_6045 p1
  obtain ⟨h_step_21093, h_step_26395⟩ := key c 1 ℓ hc0 h_step_41928 zero_le_one hu1 h_step_6045 p1
  obtain ⟨h_step_41182, h_step_17049⟩ := key 1 1 ℓ zero_le_one h_step_3076 zero_le_one hu1 h_step_6045 p1
  obtain ⟨h_step_27980, h_step_55795⟩ := key 1 1 (ℓ ^ 2) zero_le_one h_step_3076 zero_le_one hu1 aux_sym_1247 p2
  obtain ⟨h_step_38644, h_step_28608⟩ := key 1 u ℓ zero_le_one h_step_3076 hu0.le le_rfl h_step_6045 p1
  obtain ⟨h_step_39893, h_step_31264⟩ := key 1 u 1 zero_le_one h_step_3076 hu0.le le_rfl zero_le_one p0
  obtain ⟨h_step_38077, h_step_39498⟩ := key 1 1 (ℓ ^ 4) zero_le_one h_step_3076 zero_le_one hu1 (pow_nonneg h_step_6045 4) aux_sym_2364
  obtain ⟨h_step_29847, h_step_2385⟩ := key 1 1 (ℓ ^ 5) zero_le_one h_step_3076 zero_le_one hu1 (pow_nonneg h_step_6045 5) aux_sym_7726
  obtain ⟨h_step_51654, h_step_55370⟩ := key 1 1 (ℓ ^ 6) zero_le_one h_step_3076 zero_le_one hu1 (pow_nonneg h_step_6045 6) le_rfl
  obtain ⟨h_step_9737, h_step_13254⟩ := key (c * ce) 1 (ℓ ^ 2) (mul_nonneg hc0 hce) h_step_41733 zero_le_one hu1 aux_sym_1247 p2
  obtain ⟨h_step_26178, h_step_16625⟩ := key (c * ce) 1 ℓ (mul_nonneg hc0 hce) h_step_41733 zero_le_one hu1 h_step_6045 p1
  obtain ⟨h_step_49068, h_step_9120⟩ := key c 1 (ℓ ^ 2) hc0 h_step_41928 zero_le_one hu1 aux_sym_1247 p2
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 +
      (6 + (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2)) + (2 * 10 ^ 4 * ℓ ^ 6 + 12) +
      (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    linarith only [aux_sym_5306, h_step_29307, h_step_47039, h_step_21093, h_step_41182, h_step_27980, h_step_38644, h_step_39893, h_step_38077, h_step_29847, h_step_51654, h_step_9737, h_step_26178, h_step_49068]
  have h_step_42658 : P ≤ 2 * 10 ^ 5 * (aux_sym_2246 * u * ℓ ^ 6) := by
    rw [hP]
    linarith only [aux_sym_5306, h_step_29307, h_step_47039, h_step_21093, h_step_41182, h_step_27980, h_step_38644, h_step_39893, h_step_38077, h_step_29847, h_step_51654, h_step_9737, h_step_26178, h_step_49068,
      aux_sym_9997, h_step_4306, h_step_28171, h_step_26395, h_step_17049, h_step_55795, h_step_28608, h_step_31264, h_step_39498, h_step_2385, h_step_55370, h_step_13254, h_step_16625, h_step_9120]
  have h_step_24276 : aux_sym_4890 * aux_sym_6518 * a * Sf ≤ 4 * (aux_sym_4890 * aux_sym_6518 * a) * (lq / d) + k * a * P := by
    have aux_sym_8713 : (k : ℝ) * β ≤ k * a := mul_le_mul_of_nonneg_left h_step_29591 h_step_17142.le
    rw [hP]
    linarith only [h_step_2030, h_step_10607, h_step_38681, h_step_19127, h_step_37676, aux_sym_8713]
  have h_step_29569 : Sf ≤ 4 * (lq / d) + 2 * u * P / m := by
    have h1 : (k : ℝ) * a * P ≤ aux_sym_4890 * aux_sym_6518 * a * (2 * u * P / m) := by
      rw [show aux_sym_4890 * aux_sym_6518 * a * (2 * u * P / m) = 2 * u * (aux_sym_4890 * aux_sym_6518 * a) * P / m by ring, le_div_iff₀ hm0]
      have := mul_le_mul_of_nonneg_right hka hP0
      linarith only [this]
    have h2 : aux_sym_4890 * aux_sym_6518 * a * Sf ≤ aux_sym_4890 * aux_sym_6518 * a * (4 * (lq / d) + 2 * u * P / m) := by
      linarith only [h_step_24276, h1]
    exact le_of_mul_le_mul_left h2 h_step_37854
  have hnum : 2 * u * P + 200 * c * ℓ ≤ 10 ^ 7 * aux_sym_2246 * (u ^ 2 * ℓ ^ 8) := by
    have h_step_30850 : 0 ≤ aux_sym_2246 * u * ℓ ^ 6 := mul_nonneg (mul_nonneg (by linarith only [h_step_3076]) hu0.le) (pow_nonneg h_step_6045 6)
    have h_step_29740 : aux_sym_2246 * u * ℓ ^ 6 ≤ aux_sym_2246 * u * ℓ ^ 6 * u := le_mul_of_one_le_right h_step_30850 hu1
    have h_step_26524 : aux_sym_2246 * u * ℓ ^ 6 * u ≤ aux_sym_2246 * u * ℓ ^ 6 * u * ℓ ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg h_step_30850 hu0.le) (one_le_pow₀ h_step_47870)
    have aux_sym_10764 : 2 * u * P ≤ 2 * u * (2 * 10 ^ 5 * (aux_sym_2246 * u * ℓ ^ 6)) :=
      mul_le_mul_of_nonneg_left h_step_42658 (by linarith only [hu0])
    linarith only [aux_sym_10764, h_step_29740, h_step_26524, h_step_26395, h_step_30850]
  have e1 : 4 * lq / d = 4 * (lq / d) := by ring
  have e2 : 2 * u * P / m + 200 * c * ℓ / m = (2 * u * P + 200 * c * ℓ) / m := by ring
  have h3 : (2 * u * P + 200 * c * ℓ) / m ≤ 10 ^ 7 * aux_sym_2246 * (u ^ 2 * ℓ ^ 8) / m :=
    div_le_div_of_nonneg_right hnum hm0.le
  linarith only [hX, hY, h_step_29569, e1, e2, h3]

end aux_sym_9833.Field.AuxNs305.LogSqrtNs
