module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodLog14

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.SqrtNnrealNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

private lemma aux_le_lem_9311 {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hab : b + 1 / 1000 ≤ a) :
    T ^ (-a) ≤ T ^ (-b) / 10 ^ 5 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_34892 : (10 : ℝ) ^ 5 ≤ T ^ (a - b) := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (10 : ℝ) ^ 5 = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := h1.symm
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by linarith)
  have hsplit : T ^ (-a) = T ^ (-b) * (T ^ (a - b))⁻¹ := by
    rw [← Real.rpow_neg aux_sym_4786.le, ← Real.rpow_add aux_sym_4786]
    ring_nf
  rw [hsplit, div_eq_mul_inv]
  gcongr

theorem aux_sym_3816 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {M P : ℕ} (hM : 1 ≤ M) (hP : 2 * P ≤ M)
    (h_step_26114 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {t : ℝ≥0} (ht : sc.T ^ 10 ≤ (t : ℝ)) {δ o' x : ℝ} (ho' : 0 ≤ o')
    (hx : 0 ≤ x) :
    (δ * Real.sqrt M + aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt M + 20 * max o' (M * sc.e) + 100 / t +
        2 * (Real.sqrt P * (x / 2 + o₁ sc + 30 / t) + M * (aux_sym_7357.aux_decl_302 sc 1 + 30 / t)) +
        aux_sym_7357.aux_decl_302 sc 3 * Real.sqrt M + 10 / t) / Real.sqrt M + 2 * aux_sym_7357.aux_decl_302 sc 1 ≤
      δ + 100 * o' + 2 * o₁ sc + 100 / t + x := by
  obtain ⟨aux_sym_8951, -, he⟩ := hT
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_8951
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  set o := o₁ sc with h_step_16635
  set s := Real.sqrt (M : ℝ) with h_step_2211
  set p := Real.sqrt (P : ℝ) with h_step_12248
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs1 : 1 ≤ s := by rw [h_step_2211]; exact Real.one_le_sqrt.mpr hM1
  have hs0 : 0 < s := by linarith
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hss : s * s = M := Real.mul_self_sqrt (by positivity)
  have hpp : p * p = P := Real.mul_self_sqrt (by positivity)
  have h_step_31127 : 2 * (P : ℝ) ≤ M := by exact_mod_cast hP
  have h_step_35520 : s ≤ M := by nlinarith
  have hp2 : 2 * p ≤ 1.42 * s := by nlinarith
  have hps : p ≤ s := by linarith
  have h_step_6475 : 0 < o := by rw [h_step_16635, o₁, aux_sym_7357.aux_decl_302]; exact Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_53901 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have aux_sym_9449 : (0 : ℝ) < t := lt_of_lt_of_le h_step_53901 ht
  have ho : o = sc.T ^ (-(1 / 243 : ℝ)) := by rw [h_step_16635, o₁, aux_sym_7357.aux_decl_302]; norm_num
  have aux_sym_4735 : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [aux_sym_7357.aux_decl_302]; norm_num
  have aux_sym_2947 : aux_sym_7357.aux_decl_302 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [aux_sym_7357.aux_decl_302]; norm_num
  have aux_sym_3652 : aux_sym_7357.aux_decl_302 sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [aux_sym_7357.aux_decl_302]; norm_num
  have aux_sym_5336 : aux_sym_7357.aux_decl_302 sc 1 ≤ o / 10 ^ 5 := by rw [aux_sym_4735, ho]; exact aux_le_lem_9311 aux_sym_8951 (by norm_num)
  have aux_sym_5555 : aux_sym_7357.aux_decl_302 sc 2 ≤ o / 10 ^ 5 := by rw [aux_sym_2947, ho]; exact aux_le_lem_9311 aux_sym_8951 (by norm_num)
  have aux_sym_3657 : aux_sym_7357.aux_decl_302 sc 3 ≤ o / 10 ^ 5 := by rw [aux_sym_3652, ho]; exact aux_le_lem_9311 aux_sym_8951 (by norm_num)
  have h_step_13636 : M * aux_sym_7357.aux_decl_302 sc 1 ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * aux_sym_7357.aux_decl_302 sc 1 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
          rw [aux_sym_4735]; gcongr
      _ = sc.T ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add aux_sym_4786]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact aux_le_lem_9311 aux_sym_8951 (by norm_num)
  have h_step_29092 : M * sc.e ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) :=
          (mul_le_mul_of_nonneg_left he (by positivity)).trans
            (mul_le_mul_of_nonneg_right h_step_26114 (Real.rpow_nonneg aux_sym_4786.le _))
      _ = sc.T ^ (-(20 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add aux_sym_4786]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact aux_le_lem_9311 aux_sym_8951 (by norm_num)
  have h_step_104 : M / (t : ℝ) ≤ o / 10 ^ 5 := by
    have hti : (1 : ℝ) / t ≤ sc.T ^ (-(10 : ℝ)) := by
      have h_step_42554 : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
      rw [Real.rpow_neg aux_sym_4786.le, h_step_42554, one_div]
      exact inv_anti₀ h_step_53901 ht
    calc (M : ℝ) / t = M * (1 / t) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(10 : ℝ)) := by gcongr
      _ = sc.T ^ (-(10 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add aux_sym_4786]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact aux_le_lem_9311 aux_sym_8951 (by norm_num)
  have hu : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr aux_sym_9449.le
  have h_step_51749 : (M : ℝ) * (t : ℝ)⁻¹ ≤ o / 10 ^ 5 := by rw [← div_eq_mul_inv]; exact h_step_104
  have f1 : (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hM1
  have f2 : p * (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (hps.trans h_step_35520) hu
  have aux_sym_2616 : (t : ℝ)⁻¹ ≤ s * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hs1
  have aux_sym_9157 : p * x ≤ s * x := mul_le_mul_of_nonneg_right hps hx
  have aux_sym_3991 : 2 * p * o ≤ 1.42 * s * o := mul_le_mul_of_nonneg_right hp2 h_step_6475.le
  have aux_sym_2362 : o ≤ s * o := le_mul_of_one_le_left h_step_6475.le hs1
  have aux_sym_6272 : o' ≤ s * o' := le_mul_of_one_le_left ho' hs1
  have aux_sym_1203 : 0 ≤ s * o' := mul_nonneg hs0.le ho'
  have g1 : aux_sym_7357.aux_decl_302 sc 1 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right aux_sym_5336 hs0.le
  have g2 : aux_sym_7357.aux_decl_302 sc 2 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right aux_sym_5555 hs0.le
  have aux_sym_8244 : aux_sym_7357.aux_decl_302 sc 3 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right aux_sym_3657 hs0.le
  have hmax : max o' (M * sc.e) ≤ o' + o / 10 ^ 5 :=
    max_le (by linarith [h_step_6475]) (by linarith [h_step_29092])
  rw [div_add' _ _ _ hs0.ne', div_le_iff₀ hs0]
  simp only [div_eq_mul_inv]
  simp only [div_eq_mul_inv] at h_step_13636 g1 g2 aux_sym_8244 hmax
  linarith [h_step_13636, g1, g2, aux_sym_8244, hmax, f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272, aux_sym_1203, h_step_51749]

end aux_sym_10207.aux_sym_5838.SqrtNnrealNs2
