module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518

namespace AuxNs5865

theorem aux_le_lem_3053 {x D N : ℝ} (hD : 0 ≤ D) (hN : 1 ≤ N)
    (h : x ^ 4 ≤ D * N ^ 3) : x ≤ (1 + D) * N ^ (3 / 4 : ℝ) := by
  have aux_sym_6804 : 0 ≤ N := by linarith
  have hq : (N ^ (3 / 4 : ℝ)) ^ 4 = N ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_6804]
    norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
  rw [mul_pow, hq]
  calc x ^ 4 ≤ D * N ^ 3 := h
    _ ≤ (1 + D) ^ 4 * N ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc D ≤ 1 + D := by linarith
        _ ≤ (1 + D) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)

theorem sqrt_le_lem_24 {w : ℝ} {e : ℕ} (hw : 0 ≤ w) (he : 1 ≤ e) (aux_sym_5187 : e ≤ 2) :
    w ^ (1 / e : ℝ) ≤ w + Real.sqrt w := by
  interval_cases e
  · norm_num [Real.sqrt_nonneg]
  · rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
    linarith

theorem sqrt_le_lem_6 {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

theorem aux_le_lem_5342 (κ : ℝ) (hκ : 0 ≤ κ) : ∃ C : ℝ, ∀ (B N : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N →
    B ^ 3 ≤ N → 1 ≤ e → e ≤ 2 →
    1 + B * (2 * κ * B + (2 * κ * B) ^ (1 / e : ℝ)) ≤ C * N ^ (3 / 4 : ℝ) := by
  refine ⟨(2 + 6 * κ) * 2, fun B N e hB hN hBN he aux_sym_5187 => ?_⟩
  have hB0 : 0 ≤ B := by linarith
  have hw : 0 ≤ 2 * κ * B := by positivity
  have h1 := sqrt_le_lem_24 hw he aux_sym_5187
  have h2 := sqrt_le_lem_6 hw
  have aux_sym_4104 : B ^ 2 ≤ (1 + 1) * N ^ (3 / 4 : ℝ) := aux_le_lem_3053 zero_le_one hN
    (calc (B ^ 2) ^ 4 = B ^ 8 := by ring
      _ ≤ B ^ 9 := pow_le_pow_right₀ hB (by norm_num)
      _ = (B ^ 3) ^ 3 := by ring
      _ ≤ N ^ 3 := pow_le_pow_left₀ (by positivity) hBN 3
      _ = 1 * N ^ 3 := by ring)
  have h_step_45557 : B ≤ B ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h2 _)) hB0
  calc 1 + B * (2 * κ * B + (2 * κ * B) ^ (1 / e : ℝ)) ≤ (2 + 6 * κ) * B ^ 2 := by nlinarith
    _ ≤ (2 + 6 * κ) * ((1 + 1) * N ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left aux_sym_4104 (by linarith)
    _ = _ := by ring

theorem aux_le_lem_7849 (K1 D K2 aux_sym_5953 : ℝ) (hD : 0 ≤ D) (hK2 : 0 ≤ K2) (h_step_2971 : 0 ≤ aux_sym_5953) :
    ∃ C : ℝ, ∀ (B N R : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → N ≤ B ^ 3 → B ^ 3 ≤ K1 * N ^ 4 → 0 ≤ R →
      R ^ 4 = D * B → 1 ≤ e → e ≤ 2 →
      1 + B * ((K2 * R * N / B ^ 2 + aux_sym_5953 / B) + (K2 * R * N / B ^ 2 + aux_sym_5953 / B) ^ (1 / e : ℝ)) ≤
        C * N ^ (3 / 4 : ℝ) := by
  set M := max 1 K1 with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hKM : K1 ≤ M := le_max_right _ _
  refine ⟨1 + 2 * K2 * (1 + D) + 2 * aux_sym_5953 + (1 + (2 * K2 ^ 2 * (1 + D * M) + 2 * aux_sym_5953 ^ 2 * M ^ 2)),
    fun B N R e hB hN hNB hBK hR h_step_47396 he aux_sym_5187 => ?_⟩
  have hB0 : 0 < B := by linarith
  have aux_sym_6804 : 0 < N := by linarith
  have aux_sym_1386 : 1 ≤ N ^ (3 / 4 : ℝ) := Real.one_le_rpow hN (by norm_num)
  set w := K2 * R * N / B ^ 2 + aux_sym_5953 / B with hw
  have hw0 : 0 ≤ w := by positivity
  have h_step_32377 : B * w = K2 * (R * N / B) + aux_sym_5953 := by
    rw [hw]
    field_simp
  have hy : R * N / B ≤ (1 + D) * N ^ (3 / 4 : ℝ) := by
    refine aux_le_lem_3053 hD hN ?_
    rw [div_pow, div_le_iff₀ (by positivity), mul_pow, h_step_47396]
    calc D * B * N ^ 4 = D * N ^ 3 * (B * N) := by ring
      _ ≤ D * N ^ 3 * (B * B ^ 3) := by gcongr
      _ = D * N ^ 3 * B ^ 4 := by ring
  have h_step_18645 : B ≤ M * N ^ 2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) ?_
    calc B ^ 3 ≤ K1 * N ^ 4 := hBK
      _ ≤ M * N ^ 4 := mul_le_mul_of_nonneg_right hKM (by positivity)
      _ ≤ M ^ 3 * N ^ 6 := mul_le_mul (le_self_pow₀ hM1 (by norm_num))
          (pow_le_pow_right₀ hN (by norm_num)) (by positivity) (by positivity)
      _ = (M * N ^ 2) ^ 3 := by ring
  have aux_sym_4104 : B ^ 2 ≤ M ^ 2 * N ^ 3 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) ?_
    calc (B ^ 2) ^ 3 = (B ^ 3) ^ 2 := by ring
      _ ≤ (M * N ^ 4) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (hBK.trans (mul_le_mul_of_nonneg_right hKM (by positivity))) 2
      _ = M ^ 2 * N ^ 8 := by ring
      _ ≤ M ^ 6 * N ^ 9 := mul_le_mul (pow_le_pow_right₀ hM1 (by norm_num))
          (pow_le_pow_right₀ hN (by norm_num)) (by positivity) (by positivity)
      _ = (M ^ 2 * N ^ 3) ^ 3 := by ring
  have h_step_39252 : 0 ≤ D * M := mul_nonneg hD (zero_le_one.trans hM1)
  have h_step_2433 : R ^ 2 ≤ (1 + D * M) * N := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) ?_
    calc (R ^ 2) ^ 2 = D * B := by rw [← h_step_47396]; ring
      _ ≤ D * (M * N ^ 2) := mul_le_mul_of_nonneg_left h_step_18645 hD
      _ = D * M * N ^ 2 := by ring
      _ ≤ (1 + D * M) ^ 2 * N ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (D * M)]) (by positivity)
      _ = ((1 + D * M) * N) ^ 2 := by ring
  have hX : B * Real.sqrt w ≤
      (1 + (2 * K2 ^ 2 * (1 + D * M) + 2 * aux_sym_5953 ^ 2 * M ^ 2)) * N ^ (3 / 4 : ℝ) := by
    refine aux_le_lem_3053 (by positivity) hN ?_
    have hs : (B * Real.sqrt w) ^ 2 = K2 * R * N + aux_sym_5953 * B := by
      rw [mul_pow, Real.sq_sqrt hw0, hw]
      field_simp
    calc (B * Real.sqrt w) ^ 4 = (K2 * R * N + aux_sym_5953 * B) ^ 2 := by rw [← hs]; ring
      _ ≤ 2 * (K2 ^ 2 * R ^ 2 * N ^ 2) + 2 * (aux_sym_5953 ^ 2 * B ^ 2) := by
          nlinarith [sq_nonneg (K2 * R * N - aux_sym_5953 * B)]
      _ ≤ 2 * (K2 ^ 2 * ((1 + D * M) * N) * N ^ 2) + 2 * (aux_sym_5953 ^ 2 * (M ^ 2 * N ^ 3)) := by gcongr
      _ = (2 * K2 ^ 2 * (1 + D * M) + 2 * aux_sym_5953 ^ 2 * M ^ 2) * N ^ 3 := by ring
  have hsq := mul_le_mul_of_nonneg_left (sqrt_le_lem_24 hw0 he aux_sym_5187) hB0.le
  have hy' := mul_le_mul_of_nonneg_left hy hK2
  have h_step_41916 := mul_le_mul_of_nonneg_left aux_sym_1386 h_step_2971
  calc 1 + B * (w + w ^ (1 / e : ℝ)) ≤ 1 + 2 * (B * w) + B * Real.sqrt w := by linarith
    _ = 1 + 2 * (K2 * (R * N / B) + aux_sym_5953) + B * Real.sqrt w := by rw [h_step_32377]
    _ ≤ _ := by linarith

end AuxNs5865
end aux_sym_5167.AuxNs288.AuxNs4518
