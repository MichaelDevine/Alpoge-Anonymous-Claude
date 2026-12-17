module
public import Proofs.General.LogLe45
public import Proofs.General.LogLe41
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305
namespace LogNs10

theorem log_le_lem_797 {S G L l B Q Λ k R d aux_sym_9065 : ℝ} (hS : 100 ≤ S) (h_step_50900 : S ^ 50 ≤ G) (hΛ : G ^ 1000 ≤ Λ)
    (h_step_8232 : L ^ 40 ≤ S) (hL : 2 ≤ L) (aux_sym_6640 : 1 ≤ k) (h_step_22207 : k ≤ L ^ 2) (hR1 : 1 ≤ R)
    (hR : R ≤ 100 * l * L ^ 2 + 4) (aux_sym_2961 : 1 ≤ l) (h_step_40934 : l ^ 2 ≤ G) (hB : B ≤ l * S) (hQ : 1 ≤ Q)
    (h_step_6634 : Real.log Q ≤ S ^ (1 / 4 : ℝ)) (aux_sym_6653 : 0 ≤ d) (hdc : d ≤ aux_sym_9065) (h_step_21683 : aux_sym_9065 ^ 10 ≤ S) :
    (k + 1) * (d * (4 * (k * R + 1) * (aux_sym_9065 / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) ≤ (S ^ 9)⁻¹ := by
  have hS1 : 1 ≤ S := by linarith
  have h_step_17680 : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans h_step_50900
  have h_step_298 : 100 ≤ G := by linarith
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_41509 : 0 ≤ G := by linarith
  have aux_sym_9303 : 1 ≤ L := by linarith
  have h_step_22934 : L ≤ G := ((le_self_pow₀ aux_sym_9303 (by norm_num)).trans h_step_8232).trans h_step_17680
  have h_step_50470 : l ≤ G := (le_self_pow₀ aux_sym_2961 (by norm_num)).trans h_step_40934
  have aux_sym_6142 : 0 ≤ k := by linarith
  have h_step_12408 : 0 ≤ R := by linarith
  have h_step_17229 : 0 ≤ l := by linarith
  have aux_sym_7803 : G ^ 2 = G * G := by ring
  have h_step_515 : k ≤ G ^ 2 := h_step_22207.trans (pow_le_pow_left₀ (by linarith) h_step_22934 2)
  have h_step_40477 : l * L ^ 2 ≤ G ^ 3 := by
    have h1 : L ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by linarith) h_step_22934 2
    calc l * L ^ 2 ≤ G * G ^ 2 := mul_le_mul h_step_50470 h1 (by positivity) h_step_41509
      _ = G ^ 3 := by ring
  have aux_sym_7114 : 1 ≤ G ^ 3 := one_le_pow₀ aux_sym_4939
  have h_step_1024 : 10000 ≤ G ^ 2 := by
    have h := mul_le_mul h_step_298 h_step_298 (by norm_num) h_step_41509
    linarith
  have h_step_50127 : R ≤ G ^ 5 := by
    have h := mul_le_mul_of_nonneg_right h_step_1024 (by positivity : (0 : ℝ) ≤ G ^ 3)
    have h5 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
    rw [h5]; linarith
  have hK1 : 1 ≤ k * R + 1 := by have := mul_nonneg aux_sym_6142 h_step_12408; linarith
  have hK0 : 0 ≤ k * R + 1 := by linarith
  have hKG : k * R + 1 ≤ G ^ 8 := by
    have h7 : k * R ≤ G ^ 7 := by
      calc k * R ≤ G ^ 2 * G ^ 5 := mul_le_mul h_step_515 h_step_50127 h_step_12408 (by positivity)
        _ = G ^ 7 := by ring
    have h_step_21241 : G ^ 8 = G * G ^ 7 := by ring
    have h_step_30050 : 1 ≤ G ^ 7 := one_le_pow₀ aux_sym_4939
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 7)
    rw [h_step_21241]; linarith
  have h_step_48726 : k + 1 ≤ G ^ 3 := by
    have h3 : G ^ 3 = G * G ^ 2 := by ring
    have h21 : 1 ≤ G ^ 2 := one_le_pow₀ aux_sym_4939
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 2)
    rw [h3]; linarith
  have h_step_50404 : l * B ≤ G ^ 2 := by
    calc l * B ≤ l * (l * S) := mul_le_mul_of_nonneg_left hB h_step_17229
      _ = l ^ 2 * S := by ring
      _ ≤ G * G := mul_le_mul h_step_40934 h_step_17680 (by linarith) h_step_41509
      _ = G ^ 2 := by ring
  have hX : k * (l * B) ≤ G ^ 4 := by
    calc k * (l * B) ≤ k * G ^ 2 := mul_le_mul_of_nonneg_left h_step_50404 aux_sym_6142
      _ ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right h_step_515 (by positivity)
      _ = G ^ 4 := by ring
  have h_step_28299 : Real.log (2 * k * (k * R + 1)) ≤ G ^ 11 := by
    have hpos : 0 ≤ 2 * k * (k * R + 1) := by positivity
    have hb : 2 * k * (k * R + 1) ≤ G ^ 11 := by
      have h_step_42554 : k * (k * R + 1) ≤ G ^ 10 := by
        calc k * (k * R + 1) ≤ G ^ 2 * G ^ 8 := mul_le_mul h_step_515 hKG hK0 (by positivity)
          _ = G ^ 10 := by ring
      calc 2 * k * (k * R + 1) = 2 * (k * (k * R + 1)) := by ring
        _ ≤ G * G ^ 10 := mul_le_mul (by linarith) h_step_42554 (by positivity) h_step_41509
        _ = G ^ 11 := by ring
    exact (Real.log_le_self hpos).trans hb
  have h_step_23803 : Real.log Q ≤ G := by
    have h : S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have h_step_50216 : Real.log k ≤ G ^ 2 := (Real.log_le_self aux_sym_6142).trans h_step_515
  have hY : Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k ≤ G ^ 12 := by
    have h_step_35702 : G ≤ G ^ 11 := le_self_pow₀ aux_sym_4939 (by norm_num)
    have h_step_7246 : G ^ 2 ≤ G ^ 11 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    have h12 : G ^ 12 = G * G ^ 11 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 11)
    rw [h12]; linarith
  have hK2 : (k * R + 1) ^ 2 ≤ G ^ 16 := by
    calc (k * R + 1) ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ hK0 hKG 2
      _ = G ^ 16 := by ring
  have aux_sym_5944 : k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 29 := by
    have h1 : (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 28 := by
      calc _ ≤ (k * R + 1) ^ 2 * G ^ 12 := mul_le_mul_of_nonneg_left hY (by positivity)
        _ ≤ G ^ 16 * G ^ 12 := mul_le_mul_of_nonneg_right hK2 (by positivity)
        _ = G ^ 28 := by ring
    have h4 : G ^ 4 ≤ G ^ 28 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    have h_step_47760 : G ^ 29 = G * G ^ 28 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 28)
    rw [h_step_47760]; linarith
  have hN : (k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) +
      (k * R + 1) ^ 2 * (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))
      ≤ 8000 * G ^ 56 := by
    have hA : 2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k)) ≤ 2000 * G ^ 45 := by
      calc _ ≤ 2000 * (k * R + 1) ^ 2 * G ^ 29 := mul_le_mul_of_nonneg_left aux_sym_5944 (by positivity)
        _ ≤ 2000 * G ^ 16 * G ^ 29 := by gcongr
        _ = 2000 * G ^ 45 := by ring
    have hA' : 4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))) ≤ 8000 * G ^ 53 := by
      calc _ ≤ 4 * (k * R + 1) * (2000 * G ^ 45) := mul_le_mul_of_nonneg_left hA (by positivity)
        _ ≤ 4 * G ^ 8 * (2000 * G ^ 45) := by gcongr
        _ = 8000 * G ^ 53 := by ring
    calc _ ≤ (k + 1) * (8000 * G ^ 53) := mul_le_mul_of_nonneg_left hA' (by positivity)
      _ ≤ G ^ 3 * (8000 * G ^ 53) := by gcongr
      _ = 8000 * G ^ 56 := by ring
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_step_1348 : 0 < S ^ 9 := by positivity
  have h_step_13127 : aux_sym_9065 ≤ S := by
    rcases le_or_gt aux_sym_9065 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans h_step_21683
  have hc0 : 0 ≤ aux_sym_9065 := aux_sym_6653.trans hdc
  have aux_sym_4071 : d * aux_sym_9065 / 1000 ≤ G ^ 2 := by
    have h1 : d * aux_sym_9065 ≤ S * S := mul_le_mul (hdc.trans h_step_13127) h_step_13127 hc0 (by linarith)
    have h2 : S * S ≤ G ^ 2 := by
      rw [sq]; exact mul_le_mul h_step_17680 h_step_17680 (by linarith) h_step_41509
    have h3 : 0 ≤ d * aux_sym_9065 := mul_nonneg aux_sym_6653 hc0
    linarith
  have hfin : G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ Λ := by
    have h_step_256 : S ^ 9 ≤ G ^ 9 := pow_le_pow_left₀ (by linarith) h_step_17680 9
    have h_step_38534 : 8000 ≤ G ^ 2 := by linarith
    calc G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ G ^ 2 * (G ^ 2 * G ^ 56) * G ^ 9 := by gcongr
      _ = G ^ 69 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
      _ ≤ Λ := hΛ
  have h_step_34625 : 0 ≤ d * aux_sym_9065 / 1000 := by have := mul_nonneg aux_sym_6653 hc0; linarith
  have key : d * aux_sym_9065 / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ G ^ 2 * (8000 * G ^ 56) := by
    rcases le_total 0 ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) with h | h
    · exact mul_le_mul aux_sym_4071 hN h (by positivity)
    · have h1 : d * aux_sym_9065 / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_step_34625 h
      have h2 : 0 ≤ G ^ 2 * (8000 * G ^ 56) := by positivity
      linarith
  have hrw : (k + 1) * (d * (4 * (k * R + 1) * (aux_sym_9065 / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) =
      d * aux_sym_9065 / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ := by ring
  rw [hrw, div_le_iff₀ h_step_24673, inv_mul_eq_div, le_div_iff₀ h_step_1348]
  calc _ ≤ G ^ 2 * (8000 * G ^ 56) * S ^ 9 := mul_le_mul_of_nonneg_right key h_step_1348.le
    _ ≤ Λ := hfin

theorem log_le_lem_256 {S L l a lq k R d aux_sym_9065 : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (h_step_8232 : L ^ 42 ≤ S) (hl : S ^ 60 ≤ l)
    (h_step_44425 : Real.log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (aux_sym_2439 : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (aux_sym_9068 : 3 ≤ k) (h_step_22207 : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4)
    (aux_sym_1538 : 1 ≤ d) (hdc : d ≤ aux_sym_9065) (aux_sym_10160 : aux_sym_9065 ≤ L) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + aux_sym_9065 * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 42 := by
  have h_step_26582 : L ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) h_step_8232
  have h0 := aux_sym_9833.log_le_lem_227 hS hL h_step_26582 hl h_step_44425 ha0 ha aux_sym_2439 hq aux_sym_9068 h_step_22207 hR1 hR
  have aux_sym_2961 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hl
  have aux_sym_8910 : 0 < k * l := by positivity
  rw [div_le_iff₀ aux_sym_8910] at h0 ⊢
  have hT : 0 ≤ 20 * k ^ 2 * (l * a + 4) * (l + l * a + 4) := by positivity
  have h_step_48463 : 36 ≤ 4 * k ^ 2 * R := by nlinarith
  have h_step_28299 : 1 ≤ Real.log (4 * k ^ 2 * R) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h_step_40286 : Real.log (4 * d * k ^ 2 * R) = Real.log (4 * k ^ 2 * R) + Real.log d := by
    rw [show 4 * d * k ^ 2 * R = (4 * k ^ 2 * R) * d by ring, Real.log_mul (by positivity) (by positivity)]
  have h_step_38942 : 0 ≤ Real.log d := Real.log_nonneg aux_sym_1538
  have h_step_42921 : Real.log d ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hc0 : 0 ≤ aux_sym_9065 := by linarith
  have hA : aux_sym_9065 * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ 2000 * L ^ 2 * Real.log (4 * k ^ 2 * R) := by
    have h1 : aux_sym_9065 * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ L * (Real.log (4 * k ^ 2 * R) + L) :=
      mul_le_mul aux_sym_10160 (by linarith) (by positivity) (by linarith)
    have h2 : L * Real.log (4 * k ^ 2 * R) ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by
      have : L ≤ L ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h3 : L ^ 2 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := le_mul_of_one_le_right (by positivity) h_step_28299
    have h4 : 0 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by positivity
    nlinarith
  have aux_sym_6142 : 0 ≤ k ^ 3 * R ^ 2 := by positivity
  have hB' : aux_sym_9065 * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R) ≤
      L ^ 2 * (2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by
    rw [h_step_40286]
    calc aux_sym_9065 * k ^ 3 * R ^ 2 * (Real.log (4 * k ^ 2 * R) + Real.log d)
        = k ^ 3 * R ^ 2 * (aux_sym_9065 * (Real.log (4 * k ^ 2 * R) + Real.log d)) := by ring
      _ ≤ k ^ 3 * R ^ 2 * (2000 * L ^ 2 * Real.log (4 * k ^ 2 * R)) := mul_le_mul_of_nonneg_left hA aux_sym_6142
      _ = _ := by ring
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hC : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) ≤
      L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4))) :=
    le_mul_of_one_le_left (mul_nonneg aux_sym_2439 hT) hL2
  calc _ ≤ L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) +
        2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by linarith
    _ ≤ L ^ 2 * (l * L ^ 40 * (k * l)) := mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = l * L ^ 42 * (k * l) := by ring

end LogNs10
end aux_sym_9833.Field.AuxNs305
