module
public import Mathlib
public import Proofs.Metric.DistLogNnreal11
public import Proofs.Finset.LogFinsetCardNonempty2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

namespace aux_sym_9833.AuxNs1673

theorem aux_le_lem_1976 {N h_step_10489 T T' β ε z Λ M aux_sym_2868 aux_sym_2374 aux_sym_2902 aux_sym_10252 aux_sym_8373 aux_sym_3568 aux_sym_9017 aux_sym_2281 aux_sym_9382 B₁ W b₁ b₂ h_step_11684 aux_sym_8248 err E E' δ : ℝ}
    (hN : 1 ≤ N) (hn : 1 ≤ h_step_10489) (hT : 100 ≤ T) (hT' : 256 * T ^ 2 ≤ T')
    (hε : 0 ≤ ε) (hz : 0 ≤ z) (h_step_36618 : z ≤ T) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (h0 : 0 ≤ aux_sym_3568 + aux_sym_9017 + 2 * B₁ - 2 * b₂ + b₁ + W + (2 * E + E' + 60 * δ) * aux_sym_8248)
    (h_step_43301 : aux_sym_3568 ≤ N * aux_sym_2868 - N * aux_sym_2902 + N * h_step_10489 * (Λ * (β / T') + 100 * ε * √z * M) + aux_sym_2281)
    (h_step_6070 : aux_sym_9017 ≤ N * aux_sym_2374 - N * aux_sym_10252 + N * h_step_10489 * (Λ * (β / T') + 100 * ε * √z * M) + aux_sym_9382)
    (hp : b₁ - 2 * b₂ ≤ N * aux_sym_8373 + h_step_10489 * N * M * err + 2 * h_step_11684 * Λ)
    (hY : h_step_11684 ≤ 10 * T ^ 4 * (h_step_10489 * N)) (h_step_50472 : aux_sym_8248 ≤ M * √(h_step_10489 * N * z))
    (hE : E = 2 * (ε + 1 / T') * √(h_step_10489 * N)) (h_step_42058 : E' = (T ^ 3)⁻¹ * √(h_step_10489 * N)) (hδ : δ = T'⁻¹)
    (h_step_1806 : err ≤ 1 / (4 * T)) (h_step_34305 : 20 * T ^ 4 * Λ ≤ β / 2) (hX : aux_sym_2281 + aux_sym_9382 + 2 * B₁ + W ≤ N * β / 2) :
    aux_sym_2902 + aux_sym_10252 - aux_sym_8373 ≤ aux_sym_2868 + aux_sym_2374 + h_step_10489 * (Λ * (β / T) + 300 * ε * √z * M + M / T) + h_step_10489 * β := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_21873 : 0 < T' := by have : 0 < 256 * T ^ 2 := by positivity
                                   linarith
  have ha : 1 ≤ h_step_10489 * N := one_le_mul_of_one_le_of_one_le hn hN
  have ha0 : 0 ≤ h_step_10489 * N := by linarith
  set s := √(h_step_10489 * N) with hs
  have hss : s * s = h_step_10489 * N := Real.mul_self_sqrt ha0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsa : s ≤ h_step_10489 * N := by nlinarith only [hss, hs0, ha]
  have aux_sym_2965 : √(h_step_10489 * N * z) = s * √z := Real.sqrt_mul ha0 z
  have h_step_18726 : 0 ≤ √z := Real.sqrt_nonneg z
  have h_step_6555 : √z ≤ T := Real.sqrt_le_iff.mpr ⟨aux_sym_4786.le, by nlinarith only [h_step_36618, hT, hz]⟩
  have h_step_36023 : 0 ≤ 2 * E + E' + 60 * δ := by rw [hE, h_step_42058, hδ]; positivity
  have h1 : (2 * E + E' + 60 * δ) * aux_sym_8248 ≤ (2 * E + E' + 60 * δ) * (M * √(h_step_10489 * N * z)) :=
    mul_le_mul_of_nonneg_left h_step_50472 h_step_36023
  have h_step_14821 : 60 * (s / T') ≤ 60 * ((h_step_10489 * N) / T') := by
    have := div_le_div_of_nonneg_right hsa h_step_21873.le
    linarith
  have h_step_12873 : 0 ≤ M * √z := mul_nonneg hM h_step_18726
  have h2 : (2 * E + E' + 60 * δ) * (M * √(h_step_10489 * N * z)) ≤
      h_step_10489 * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by
    rw [hE, h_step_42058, hδ, aux_sym_2965]
    have e1 : (2 * (2 * (ε + 1 / T') * s) + (T ^ 3)⁻¹ * s + 60 * T'⁻¹) * (M * (s * √z)) =
        M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (s * s) + 60 * (s / T')) := by ring
    rw [e1, hss]
    calc M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (h_step_10489 * N) + 60 * (s / T'))
        ≤ M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (h_step_10489 * N) + 60 * ((h_step_10489 * N) / T')) :=
          mul_le_mul_of_nonneg_left (by linarith) h_step_12873
      _ = h_step_10489 * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by ring
  have h_step_26857 : 2 * h_step_11684 * Λ ≤ h_step_10489 * N * (β / 2) := by
    have h3 : 2 * h_step_11684 * Λ ≤ 2 * (10 * T ^ 4 * (h_step_10489 * N)) * Λ :=
      mul_le_mul_of_nonneg_right (by linarith) hΛ
    have h4 : 2 * (10 * T ^ 4 * (h_step_10489 * N)) * Λ = h_step_10489 * N * (20 * T ^ 4 * Λ) := by ring
    have h5 : h_step_10489 * N * (20 * T ^ 4 * Λ) ≤ h_step_10489 * N * (β / 2) := mul_le_mul_of_nonneg_left h_step_34305 ha0
    linarith
  have h_step_11470 : N * β / 2 ≤ h_step_10489 * N * (β / 2) := by
    have : N * β / 2 = 1 * N * (β / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by linarith)) (by linarith)
  have hsum : N * (aux_sym_2902 + aux_sym_10252 - aux_sym_8373) ≤ N * (aux_sym_2868 + aux_sym_2374) + N * h_step_10489 * (2 * (Λ * (β / T')) +
      M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) + h_step_10489 * N * β := by
    have h_step_33883 : h_step_10489 * N * M * err = N * h_step_10489 * (M * err) := by ring
    have hM2 : h_step_10489 * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        N * h_step_10489 * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have aux_sym_4200 : N * h_step_10489 * (2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) =
        2 * (N * h_step_10489 * (Λ * (β / T') + 100 * ε * √z * M)) + N * h_step_10489 * (M * err) +
          N * h_step_10489 * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have hnb : h_step_10489 * N * β = h_step_10489 * N * (β / 2) + h_step_10489 * N * (β / 2) := by ring
    rw [aux_sym_4200, hnb]
    linarith [h0, h_step_43301, h_step_6070, hp, h1, h2, h_step_26857, hX, h_step_11470, h_step_33883, hM2]
  have h_step_42392 : 2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) ≤
      Λ * (β / T) + 300 * ε * √z * M + M / T := by
    have h_step_23329 : T ≤ T ^ 2 := by nlinarith only [hT]
    have hb1 : β / T' ≤ β / (2 * T) := div_le_div_of_nonneg_left hβ (by positivity) (by linarith)
    have hb2 : 2 * (Λ * (β / T')) ≤ Λ * (β / T) := by
      have : β / (2 * T) = β / T / 2 := by field_simp
      have h' := mul_le_mul_of_nonneg_left hb1 hΛ
      rw [this] at h'
      linarith
    have aux_sym_1386 : √z * (64 / T') ≤ 1 / (4 * T) := by
      have : 64 / T' ≤ 64 / (256 * T ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hT'
      have h_step_504 : 64 / (256 * T ^ 2) = 1 / (4 * T) / T := by field_simp; ring
      calc √z * (64 / T') ≤ T * (64 / (256 * T ^ 2)) := mul_le_mul h_step_6555 this (by positivity) aux_sym_4786.le
        _ = 1 / (4 * T) := by rw [h_step_504]; field_simp
    have aux_sym_5010 : √z * (T ^ 3)⁻¹ ≤ 1 / (4 * T) := by
      have h3 : √z * (T ^ 3)⁻¹ ≤ T * (T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right h_step_6555 (by positivity)
      have h4 : T * (T ^ 3)⁻¹ = 1 / T / T := by field_simp
      have h5 : 1 / T / T ≤ 1 / (4 * T) := by
        rw [div_div, one_div_le_one_div (by positivity) (by positivity)]; nlinarith only [hT]
      linarith
    have hq : err + √z * (64 / T' + (T ^ 3)⁻¹) ≤ 1 / T := by
      have : 1 / T = 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) := by field_simp; ring
      have : 0 < 1 / (4 * T) := by positivity
      linarith
    have hMq : M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left hq hM
    have h_step_13855 : 0 ≤ ε * √z * M := by positivity
    have e2 : M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        204 * (ε * √z * M) + M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) := by ring
    have aux_sym_7858 : M / T = M * (1 / T) := by ring
    rw [e2, aux_sym_7858]
    linarith
  have aux_sym_6804 : 0 < N := by linarith
  have hfin : N * (aux_sym_2902 + aux_sym_10252 - aux_sym_8373) ≤ N * (aux_sym_2868 + aux_sym_2374 + h_step_10489 * (Λ * (β / T) + 300 * ε * √z * M + M / T) + h_step_10489 * β) := by
    have := mul_le_mul_of_nonneg_left h_step_42392 (by positivity : (0 : ℝ) ≤ N * h_step_10489)
    linarith
  exact le_of_mul_le_mul_left hfin aux_sym_6804

theorem log_le_lem_676 {T T' N R β G G₁ h_step_10489 z r : ℝ} {aux_sym_6769 c : ℕ} (hT : 100 ≤ T) (hT' : T' = T ^ 20)
    (hN1 : 1 ≤ N) (hN2 : N ≤ T' ^ aux_sym_6769 + 1) (hR : 1 ≤ R) (h_step_44942 : R ^ c ≤ β) (h_step_13241 : T ^ c ≤ β)
    (hc : 200 * (aux_sym_6769 + 3) * (aux_sym_6769 + 3) ≤ c) (h_step_41509 : 0 ≤ Real.log (β * G)) (hG : Real.log (β * G) ≤ 2 * T')
    (h_step_5364 : 0 ≤ Real.log (β * G₁)) (hG₁ : Real.log (β * G₁) ≤ 2 * T') (aux_sym_1930 : 0 ≤ h_step_10489) (hn : h_step_10489 ≤ T)
    (h_step_18726 : 0 ≤ z) (h_step_36618 : z ≤ T) (hr0 : 0 ≤ r) (hr : r ≤ 2 * T ^ 3) :
    (N * R * T' * Real.log (β * G₁)) ^ aux_sym_6769 + (N * R * T' * Real.log (β * G)) ^ aux_sym_6769 +
        2 * (r * (2000 * (√(h_step_10489 * N * z) + 2))) +
        10 ^ 6 * (N * R * T') ^ (aux_sym_6769 + 2) * Real.log (100 * (N * R * T') ^ (aux_sym_6769 + 2) / T'⁻¹) ≤ N * β / 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_8951 : T ^ 5 ≤ T' := by rw [hT']; exact pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_52583 : T ≤ T' := by rw [hT']; exact le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_44204 : (1 : ℝ) ≤ T' := by linarith
  set Q := N * R * T' with hQ
  have h_step_42370 : 1 ≤ N * R := one_le_mul_of_one_le_of_one_le hN1 hR
  have h_step_42540 : T' ≤ Q := by rw [hQ]; nlinarith only [h_step_42370, h_step_44204]
  have h_step_3798 : N ≤ Q := by
    rw [hQ]
    have : N ≤ N * R := le_mul_of_one_le_right (by linarith) hR
    nlinarith only [this, h_step_44204, h_step_42370]
  have h_step_8187 : 1 ≤ Q := by linarith
  have h_step_17208 : 0 ≤ Q := by linarith
  set m := 3 * aux_sym_6769 + 5 with hm
  have aux_sym_5406 : ∀ k : ℕ, k ≤ m → Q ^ k ≤ Q ^ m := fun k hk => pow_le_pow_right₀ h_step_8187 hk
  have hX : ∀ G' : ℝ, 0 ≤ Real.log (β * G') → Real.log (β * G') ≤ 2 * T' →
      (N * R * T' * Real.log (β * G')) ^ aux_sym_6769 ≤ Q ^ m := by
    intro G' h0 h1
    have hb : N * R * T' * Real.log (β * G') ≤ Q ^ 3 := by
      have h2 : 2 * T' ≤ Q ^ 2 := by
        calc 2 * T' ≤ T' * T' := by nlinarith only [h_step_52583, hT]
          _ ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul h_step_42540 h_step_42540 (by linarith) h_step_17208
      calc N * R * T' * Real.log (β * G') ≤ Q * (2 * T') := mul_le_mul_of_nonneg_left h1 h_step_17208
        _ ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_left h2 h_step_17208
        _ = Q ^ 3 := by ring
    calc (N * R * T' * Real.log (β * G')) ^ aux_sym_6769 ≤ (Q ^ 3) ^ aux_sym_6769 := pow_le_pow_left₀ (by positivity) hb aux_sym_6769
      _ = Q ^ (3 * aux_sym_6769) := by rw [← pow_mul]
      _ ≤ Q ^ m := aux_sym_5406 _ (by omega)
  have h_step_27813 := hX G₁ h_step_5364 hG₁
  have hXB := hX G h_step_41509 hG
  have hB : 2 * (r * (2000 * (√(h_step_10489 * N * z) + 2))) ≤ 32000 * Q ^ m := by
    have hx0 : 0 ≤ h_step_10489 * N * z := by positivity
    have hsq : √(h_step_10489 * N * z) ≤ h_step_10489 * N * z + 1 := by
      rw [Real.sqrt_le_left] <;> nlinarith [hx0]
    have hnz : h_step_10489 * z ≤ T ^ 2 := by nlinarith
    have h1 : h_step_10489 * N * z ≤ T ^ 2 * N := by nlinarith
    have h2 : √(h_step_10489 * N * z) + 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have h3 : 2 * (r * (2000 * (√(h_step_10489 * N * z) + 2))) ≤ 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) := by
      have : 0 ≤ √(h_step_10489 * N * z) + 2 := by positivity
      gcongr
    have h4 : 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) = 32000 * (T ^ 5 * N) := by ring
    have h5 : T ^ 5 * N ≤ Q * Q := mul_le_mul (aux_sym_8951.trans h_step_42540) h_step_3798 (by linarith) h_step_17208
    have aux_sym_10106 : Q * Q ≤ Q ^ m := by rw [← sq]; exact aux_sym_5406 2 (by omega)
    linarith
  have hW : 10 ^ 6 * Q ^ (aux_sym_6769 + 2) * Real.log (100 * Q ^ (aux_sym_6769 + 2) / T'⁻¹) ≤ 10 ^ 8 * Q ^ m := by
    have hl : Real.log (100 * Q ^ (aux_sym_6769 + 2) / T'⁻¹) ≤ 100 * Q ^ (aux_sym_6769 + 3) := by
      rw [div_inv_eq_mul]
      have hpos : 0 ≤ 100 * Q ^ (aux_sym_6769 + 2) * T' := by positivity
      calc Real.log (100 * Q ^ (aux_sym_6769 + 2) * T') ≤ 100 * Q ^ (aux_sym_6769 + 2) * T' := Real.log_le_self hpos
        _ ≤ 100 * Q ^ (aux_sym_6769 + 2) * Q := mul_le_mul_of_nonneg_left h_step_42540 (by positivity)
        _ = 100 * Q ^ (aux_sym_6769 + 3) := by ring
    calc 10 ^ 6 * Q ^ (aux_sym_6769 + 2) * Real.log (100 * Q ^ (aux_sym_6769 + 2) / T'⁻¹)
        ≤ 10 ^ 6 * Q ^ (aux_sym_6769 + 2) * (100 * Q ^ (aux_sym_6769 + 3)) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 10 ^ 8 * Q ^ (2 * aux_sym_6769 + 5) := by ring
      _ ≤ 10 ^ 8 * Q ^ m := mul_le_mul_of_nonneg_left (aux_sym_5406 _ (by omega)) (by norm_num)
  have hQb : Q ≤ 2 * R * T ^ (20 * aux_sym_6769 + 20) := by
    have h1 : Q ≤ (T' ^ aux_sym_6769 + 1) * R * T' := by
      rw [hQ]; gcongr
    have h2 : (T' ^ aux_sym_6769 + 1) * R * T' ≤ 2 * R * T' ^ (aux_sym_6769 + 1) := by
      have : 1 ≤ T' ^ aux_sym_6769 := one_le_pow₀ h_step_44204
      have e : 2 * R * T' ^ (aux_sym_6769 + 1) = (T' ^ aux_sym_6769 + T' ^ aux_sym_6769) * R * T' := by ring
      rw [e]; gcongr
    have e2 : T' ^ (aux_sym_6769 + 1) = T ^ (20 * aux_sym_6769 + 20) := by rw [hT', ← pow_mul]; ring_nf
    linarith [e2 ▸ h2]
  set a := 5 + m + (20 * aux_sym_6769 + 20) * m with ha
  have h_step_30683 : 2 * 10 ^ 9 * Q ^ m ≤ T ^ a * R ^ m := by
    have h1 : Q ^ m ≤ (2 * R * T ^ (20 * aux_sym_6769 + 20)) ^ m := pow_le_pow_left₀ h_step_17208 hQb m
    have h2 : (2 * R * T ^ (20 * aux_sym_6769 + 20)) ^ m = 2 ^ m * R ^ m * T ^ ((20 * aux_sym_6769 + 20) * m) := by
      rw [mul_pow, mul_pow, ← pow_mul]
    have h3 : (2 : ℝ) ^ m ≤ T ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
    have h4 : (2 * 10 ^ 9 : ℝ) ≤ T ^ 5 := by
      calc (2 * 10 ^ 9 : ℝ) ≤ 100 ^ 5 := by norm_num
        _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
    have e : T ^ a = T ^ 5 * T ^ m * T ^ ((20 * aux_sym_6769 + 20) * m) := by rw [ha, pow_add, pow_add]
    rw [e]
    calc 2 * 10 ^ 9 * Q ^ m ≤ 2 * 10 ^ 9 * (2 ^ m * R ^ m * T ^ ((20 * aux_sym_6769 + 20) * m)) := by
          rw [← h2]; gcongr
      _ ≤ T ^ 5 * (T ^ m * R ^ m * T ^ ((20 * aux_sym_6769 + 20) * m)) := by gcongr
      _ = T ^ 5 * T ^ m * T ^ ((20 * aux_sym_6769 + 20) * m) * R ^ m := by ring
  have hab : 2 * a ≤ c ∧ 2 * m ≤ c := by
    constructor <;> nlinarith [hc]
  have h_step_6493 : (T ^ a * R ^ m) ^ 2 ≤ β ^ 2 := by
    have h1 : (T ^ a * R ^ m) ^ 2 = T ^ (2 * a) * R ^ (2 * m) := by ring
    rw [h1, sq β]
    exact mul_le_mul ((pow_le_pow_right₀ aux_sym_9572 hab.1).trans h_step_13241) ((pow_le_pow_right₀ hR hab.2).trans h_step_44942)
      (by positivity) (le_trans (by positivity) h_step_13241)
  have h_step_45916 : 0 ≤ β := le_trans (by positivity) h_step_13241
  have h_step_16149 : T ^ a * R ^ m ≤ β := (pow_le_pow_iff_left₀ (by positivity) h_step_45916 two_ne_zero).mp h_step_6493
  have h_step_44000 : 0 ≤ Q ^ m := by positivity
  have h_step_11470 : β ≤ N * β := le_mul_of_one_le_left h_step_45916 hN1
  linarith

theorem log_sqrt_le_of_finset_lem {σ : Type} [Fintype σ] [Nonempty σ] {Ps : Finset Nat.Primes} {N aux_sym_6769 c : ℕ}
    {aux_sym_1756 aux_sym_9892 s : σ → Nat.Primes → ℝ} {aux_sym_3442 : Nat.Primes → ℝ}
    {T T' β ε z R aux_sym_2868 aux_sym_2374 r b₁ b₂ aux_sym_8248 h_step_11684 : ℝ} {sc' aux_sym_1257 : AuxStruct286}
    (hT : 100 ≤ T) (hT' : T' = T ^ 20) (h_step_38920 : T' ^ aux_sym_6769 ≤ N) (hN2 : (N : ℝ) ≤ T' ^ aux_sym_6769 + 1) (hR : 1 ≤ R)
    (h_step_44942 : R ^ c ≤ β) (h_step_13241 : T ^ c ≤ β) (hc : 200 * (aux_sym_6769 + 3) * (aux_sym_6769 + 3) ≤ c)
    (h_step_10953 : 1 ≤ β) (h_step_18580 : Real.log β ≤ T) (h_step_31198 : sc'.T = T') (h_step_30942 : aux_sym_1257.T = T')
    (h_step_52940 : (Fintype.card σ : ℝ) ≤ T) (h_step_18726 : 0 ≤ z) (h_step_36618 : z ≤ T) (hε : 0 ≤ ε) (hr1 : 1 ≤ r)
    (hr : r ≤ 2 * T ^ 3) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T) (h_step_15372 : ∀ P, 0 ≤ aux_sym_3442 P)
    (h0 : 0 ≤ N * (aux_sym_2868 - ∑ P ∈ Ps, Real.log P * ∑ α, (aux_sym_1756 α P - β / T' - 100 * ε * aux_sym_3442 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * aux_sym_1257.G)) ^ aux_sym_6769 +
      (N * (aux_sym_2374 - ∑ P ∈ Ps, Real.log P * ∑ α, (aux_sym_9892 α P - β / T' - 100 * ε * aux_sym_3442 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ aux_sym_6769) +
      2 * (r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2))) - 2 * b₂ + b₁ +
      10 ^ 6 * (N * R * T') ^ (aux_sym_6769 + 2) * Real.log (100 * (N * R * T') ^ (aux_sym_6769 + 2) / T'⁻¹) +
      (2 * (2 * (ε + 1 / T') * Real.sqrt (Fintype.card σ * N)) +
        (T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) + 60 * T'⁻¹) * aux_sym_8248)
    (hp : b₁ - 2 * b₂ ≤ ∑ P ∈ Ps, Real.log P *
      (∑ aux_sym_2730 : σ × Fin N, s aux_sym_2730.1 P * Real.log P + aux_sym_3442 P * (Fintype.card (σ × Fin N) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * aux_sym_2300 (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * h_step_11684))
    (hY : h_step_11684 ≤ 10 * T ^ 4 * (Fintype.card σ * N))
    (h_step_1806 : 3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
      ((T ^ 20)⁻¹ + 2 * aux_sym_2300 (2 * (T ^ 40)⁻¹) (2 * T)) ≤ 1 / (4 * T))
    (h_step_5508 : ∑ P ∈ Ps, Real.log P ≤ 2 * T ^ 2)
    (h_step_50472 : aux_sym_8248 ≤ ∑ P ∈ Ps, Real.log P * (aux_sym_3442 P * Real.sqrt (Fintype.card (σ × Fin N) * z))) :
    ∑ P ∈ Ps, Real.log P * ∑ α, (aux_sym_1756 α P + aux_sym_9892 α P - s α P * Real.log P) ≤
      aux_sym_2868 + aux_sym_2374 + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
        (β / T + 300 * ε * aux_sym_3442 P * Real.sqrt z + aux_sym_3442 P / T) + Fintype.card σ * β := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_44204 : (1 : ℝ) ≤ T' := by rw [hT']; exact one_le_pow₀ aux_sym_9572
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_step_44204) h_step_38920
  have hn : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_step_53347 : 256 * T ^ 2 ≤ T' := by
    rw [hT']
    have h_step_36220 : (256 : ℝ) ≤ T ^ 18 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 18)
    have e : T ^ 20 = T ^ 18 * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right h_step_36220 (by positivity)
  have hβ : 0 ≤ β := le_trans (by positivity) h_step_13241
  have h_step_46413 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hΛ : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => h_step_46413 P
  have hM : 0 ≤ ∑ P ∈ Ps, Real.log P * aux_sym_3442 P := Finset.sum_nonneg fun P _ => mul_nonneg (h_step_46413 P) (h_step_15372 P)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_54013 : ∀ g' : σ → Nat.Primes → ℝ, ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * aux_sym_3442 P * Real.sqrt z) =
      ∑ P ∈ Ps, Real.log P * ∑ α, g' α P - Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * aux_sym_3442 P) := by
    intro g'
    calc ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * aux_sym_3442 P * Real.sqrt z)
        = ∑ P ∈ Ps, (Real.log P * ∑ α, g' α P - Fintype.card σ * (Real.log P * (β / T') +
            100 * ε * Real.sqrt z * (Real.log P * aux_sym_3442 P))) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
  have h_step_43301 : (N : ℝ) * (aux_sym_2868 - ∑ P ∈ Ps, Real.log P * ∑ α, (aux_sym_1756 α P - β / T' - 100 * ε * aux_sym_3442 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * aux_sym_1257.G)) ^ aux_sym_6769 ≤
      N * aux_sym_2868 - N * ∑ P ∈ Ps, Real.log P * ∑ α, aux_sym_1756 α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * aux_sym_3442 P) + (N * R * T' * Real.log (β * aux_sym_1257.G)) ^ aux_sym_6769 := by
    rw [h_step_54013 aux_sym_1756]; ring_nf; exact le_rfl
  have h_step_6070 : (N : ℝ) * (aux_sym_2374 - ∑ P ∈ Ps, Real.log P * ∑ α, (aux_sym_9892 α P - β / T' - 100 * ε * aux_sym_3442 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ aux_sym_6769 ≤
      N * aux_sym_2374 - N * ∑ P ∈ Ps, Real.log P * ∑ α, aux_sym_9892 α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * aux_sym_3442 P) + (N * R * T' * Real.log (β * sc'.G)) ^ aux_sym_6769 := by
    rw [h_step_54013 aux_sym_9892]; ring_nf; exact le_rfl
  have hp' : b₁ - 2 * b₂ ≤ N * ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P +
      Fintype.card σ * N * (∑ P ∈ Ps, Real.log P * aux_sym_3442 P) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * aux_sym_2300 (2 * (T ^ 40)⁻¹) (2 * T))) + 2 * h_step_11684 * ∑ P ∈ Ps, Real.log P := by
    refine le_trans hp (le_of_eq ?_)
    have h_step_3248 : ∀ P : Nat.Primes, ∑ aux_sym_2730 : σ × Fin N, s aux_sym_2730.1 P * Real.log P =
        N * ∑ α, s α P * Real.log P := by
      intro P
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ P ∈ Ps, Real.log P * (∑ aux_sym_2730 : σ × Fin N, s aux_sym_2730.1 P * Real.log P + aux_sym_3442 P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * aux_sym_2300 (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * h_step_11684)
        = ∑ P ∈ Ps, ((N : ℝ) * (Real.log P * ∑ α, s α P * Real.log P) +
            Fintype.card σ * N * (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) +
              10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) * ((T ^ 20)⁻¹ + 2 * aux_sym_2300 (2 * (T ^ 40)⁻¹) (2 * T))) *
              (Real.log P * aux_sym_3442 P) + 2 * h_step_11684 * Real.log P) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [h_step_3248 P, hcard]
          ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
          ring
  have h_step_8953 : aux_sym_8248 ≤ (∑ P ∈ Ps, Real.log P * aux_sym_3442 P) * Real.sqrt (Fintype.card σ * N * z) := by
    refine le_trans h_step_50472 (le_of_eq ?_)
    rw [hcard, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  have h_step_34305 : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ β / 2 := by
    have h1 := h_step_5508
    have h_step_39693 : 7 ≤ c := le_trans (by nlinarith only [Nat.zero_le aux_sym_6769]) hc
    have h7 : T ^ 7 ≤ β := le_trans (pow_le_pow_right₀ aux_sym_9572 h_step_39693) h_step_13241
    have h2 : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ 20 * T ^ 4 * (2 * T ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 40 * T ^ 6 ≤ T ^ 7 / 2 := by
      have e : T ^ 7 = T * T ^ 6 := by ring
      have aux_sym_10106 : 0 < T ^ 6 := by positivity
      rw [e]; nlinarith only [aux_sym_10106, hT]
    linarith
  have h_step_4260 : ∀ aux_sym_5316 : AuxStruct286, aux_sym_5316.T = T' → 0 ≤ Real.log (β * aux_sym_5316.G) ∧ Real.log (β * aux_sym_5316.G) ≤ 2 * T' := by
    intro aux_sym_5316 hs
    have aux_sym_4939 : 1 ≤ aux_sym_5316.G := by linarith [aux_sym_5316.aux_sym_5686, aux_sym_5316.aux_sym_10381]
    refine ⟨Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_4939), ?_⟩
    rw [Real.log_mul (by linarith) (by linarith)]
    have he1 : aux_sym_5316.e ≤ 1 := le_trans aux_sym_5316.aux_sym_2272 (by rw [div_le_one (by linarith [aux_sym_5316.aux_sym_5686])]; linarith [aux_sym_5316.aux_sym_5686])
    have h_step_23409 : Real.log aux_sym_5316.G ≤ Real.log (aux_sym_5316.G / aux_sym_5316.e) :=
      Real.log_le_log (by linarith) (le_div_self (by linarith) aux_sym_5316.aux_sym_1729 he1)
    have hTT' : T ≤ T' := by rw [hT']; exact le_self_pow₀ aux_sym_9572 (by norm_num)
    linarith [aux_sym_5316.log_le_lem_726]
  have hX := log_le_lem_676 (N := (N : ℝ)) (h_step_10489 := (Fintype.card σ : ℝ)) hT hT' hN hN2 hR h_step_44942 h_step_13241 hc (h_step_4260 sc' h_step_31198).1
    (h_step_4260 sc' h_step_31198).2 (h_step_4260 aux_sym_1257 h_step_30942).1 (h_step_4260 aux_sym_1257 h_step_30942).2 (by positivity) h_step_52940 h_step_18726 h_step_36618 (by linarith) hr
  have hfin := aux_le_lem_1976 hN hn hT h_step_53347 hε h_step_18726 h_step_36618 hΛ hM hβ h0 h_step_43301 h_step_6070 hp' hY h_step_8953 rfl rfl rfl
    h_step_1806 h_step_34305 hX
  have eL : ∑ P ∈ Ps, Real.log P * ∑ α, (aux_sym_1756 α P + aux_sym_9892 α P - s α P * Real.log P) =
      ∑ P ∈ Ps, Real.log P * ∑ α, aux_sym_1756 α P + ∑ P ∈ Ps, Real.log P * ∑ α, aux_sym_9892 α P -
        ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have aux_sym_3783 : ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * aux_sym_3442 P * Real.sqrt z + aux_sym_3442 P / T) =
      (∑ P ∈ Ps, Real.log P) * (β / T) + 300 * ε * Real.sqrt z * (∑ P ∈ Ps, Real.log P * aux_sym_3442 P) +
        (∑ P ∈ Ps, Real.log P * aux_sym_3442 P) / T := by
    calc ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * aux_sym_3442 P * Real.sqrt z + aux_sym_3442 P / T)
        = ∑ P ∈ Ps, (Real.log P * (β / T) + 300 * ε * Real.sqrt z * (Real.log P * aux_sym_3442 P) +
            Real.log P * aux_sym_3442 P / T) := Finset.sum_congr rfl fun P _ => by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            ← Finset.sum_div]
  rw [eL, aux_sym_3783]
  exact hfin

end aux_sym_9833.AuxNs1673
