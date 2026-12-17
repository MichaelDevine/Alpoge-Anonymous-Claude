import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

theorem number_field_log_le_lem_5 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem aux_le_lem_7725 {b b' c L h H d r : ℝ} (hb' : 0 ≤ b') (hb1 : b' < 1)
    (h_step_51704 : b ≤ b') (hL : 0 ≤ L) (h_step_30822 : L ≤ (2 * d - 2) * h + d ^ 2) (aux_sym_1538 : 1 ≤ d) (hdr : d ≤ r)
    (hr : 2 ≤ r) (hh : 0 ≤ h) (h_step_2030 : (2 * r - 2) * h ≤ b * L + c) (h_step_3492 : r * h = d * H)
    (hH : 0 ≤ H) : (1 - b') * H ≤ r * (r ^ 2 + |c|) := by
  have h1 : b * L ≤ b' * L := mul_le_mul_of_nonneg_right h_step_51704 hL
  have h2 : (2 * d - 2) * h ≤ (2 * r - 2) * h := mul_le_mul_of_nonneg_right (by linarith) hh
  have h3 : d ^ 2 ≤ r ^ 2 := by nlinarith
  have h4 : b' * L ≤ b' * ((2 * r - 2) * h + r ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hb'
  have h5 : (1 - b') * ((2 * r - 2) * h) ≤ r ^ 2 + |c| := by
    have : b' * r ^ 2 ≤ r ^ 2 := by nlinarith
    have := le_abs_self c
    nlinarith
  have aux_sym_10106 : H ≤ r * h := by rw [h_step_3492]; nlinarith
  have h7 : r * h ≤ (2 * r - 2) * h * r := by nlinarith
  have hpos : 0 ≤ 1 - b' := by linarith
  calc (1 - b') * H ≤ (1 - b') * (r * h) := mul_le_mul_of_nonneg_left aux_sym_10106 hpos
    _ ≤ (1 - b') * ((2 * r - 2) * h * r) := mul_le_mul_of_nonneg_left h7 hpos
    _ = r * ((1 - b') * ((2 * r - 2) * h)) := by ring
    _ ≤ r * (r ^ 2 + |c|) := mul_le_mul_of_nonneg_left h5 (by linarith)

theorem aux_lem_25641 (fix : numberFieldPolyFinrankDef_34) (aux_sym_5928 : AuxNs295) (h_step_21681 : aevalDef_10)
    (aux_sym_7321 : AuxNs3092) (aux_sym_2866 : AuxNs3606) (aux_sym_8065 : numberFieldFinrankLogDef_92) {a b B : ℝ} (hb : b < 1) :
    ¬ numberFieldPlaceLaurentDef_3 2 2 a b B := by
  intro hF
  obtain ⟨c, hc⟩ := fix 1 2 (X ^ 6 - 2) 6 a b B (by norm_num) aux_sym_5928.1 hF
  have h_step_49532 : 0 ≤ max b 0 := le_max_right _ _
  have h_step_47386 : max b 0 < 1 := max_lt hb one_pos
  have h_step_51704 : b ≤ max b 0 := le_max_left _ _
  obtain ⟨⟨u, v, aux_sym_10642, aux_sym_6589, hsq, hM⟩, -⟩ := h_step_21681 ((3 + 2 * |c|) / (1 - max b 0))
  obtain ⟨F, h_step_43354, iN, θ, hθ, hgen, aux_sym_8921, hh⟩ := aux_sym_7321 u 2 two_pos
  have h_step_28090 : (v : F) ≠ 0 := by exact_mod_cast aux_sym_10642
  have heq : (v : F) ^ 2 = aeval θ (X ^ 6 - 2 : ℤ[X]) := by
    have aux_sym_10106 : θ ^ 6 = (u : F) ^ 3 := by rw [← hθ]; ring
    have h_step_508 := congrArg (fun q : ℚ => (q : F)) aux_sym_6589
    push_cast at h_step_508
    rw [map_sub, map_pow, aeval_X, map_ofNat, aux_sym_10106, h_step_508]
  have key := hc F θ v aux_sym_8921 h_step_28090 heq
  have hL := number_field_log_le_lem_5 F
  have aux_sym_1538 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hc' := le_abs_self c
  have hc0 := abs_nonneg c
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : 3 + 2 * |c| ≤ (1 - max b 0) * logHeight₁ u := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have hu0 : 0 ≤ logHeight₁ u := zero_le_logHeight₁ u
  have hbL : b * Real.log |(NumberField.discr F : ℝ)| ≤
      max b 0 * Real.log |(NumberField.discr F : ℝ)| := mul_le_mul_of_nonneg_right h_step_51704 hL
  simp only [Nat.cast_one, one_mul] at key
  rcases (by omega : finrank ℚ F = 1 ∨ finrank ℚ F = 2) with hd | hd
  · have hD := aux_sym_2866 F θ hgen
    rw [hd] at hD hh
    have hD' : Real.log |(NumberField.discr F : ℝ)| ≤ 1 := by
      have h' := hD
      simp only [Nat.cast_one, mul_one, sub_self, zero_mul, zero_add, one_pow] at h'
      exact h'
    have hh' : 2 * logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 :=
      mul_le_of_le_one_right h_step_49532 hD'
    have : max b 0 * logHeight₁ u ≥ 0 := mul_nonneg h_step_49532 hu0
    nlinarith
  · have hD := aux_sym_8065 F θ u hgen hθ hsq hd
    rw [hd] at hh
    have hh' : logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 * (logHeight₁ u + 2) :=
      mul_le_mul_of_nonneg_left hD h_step_49532
    nlinarith

theorem aux_lem_20366 (fix : numberFieldPolyFinrankDef_34) (aux_sym_5928 : AuxNs295) (h_step_21681 : aevalDef_10)
    (aux_sym_7321 : AuxNs3092) (aux_sym_2866 : AuxNs3606) {a b B : ℝ} (hb : b < 1) (r : ℕ) (hr : 2 ≤ r) :
    ¬ numberFieldPlaceLaurentDef_3 (2 * r - 1) r a b B := by
  intro hF
  have he : 2 * r - 1 = (2 * r - 2) + 1 := by omega
  rw [he] at hF
  have hG := aux_sym_5928.2 r (by omega)
  rw [he] at hG
  obtain ⟨c, hc⟩ := fix (2 * r - 2) r (aux_sym_3862.comp (X ^ r)) (930 * r) a b B (by omega) hG hF
  have h_step_49532 : 0 ≤ max b 0 := le_max_right _ _
  have h_step_47386 : max b 0 < 1 := max_lt hb one_pos
  have h_step_51704 : b ≤ max b 0 := le_max_left _ _
  obtain ⟨-, z, v, aux_sym_10642, aux_sym_6589, hM⟩ := h_step_21681 (((r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1) / (1 - max b 0))
  obtain ⟨F, h_step_43354, iN, θ, hθ, hgen, aux_sym_8921, hh⟩ := aux_sym_7321 z r (by omega)
  have h_step_28090 : (v : F) ≠ 0 := by exact_mod_cast aux_sym_10642
  have heq : (v : F) ^ 2 = aeval θ (aux_sym_3862.comp (X ^ r)) := by
    rw [aeval_comp, map_pow, aeval_X, hθ, ← eq_ratCast (algebraMap ℚ F) z,
      aeval_algebraMap_apply, ← aux_sym_6589, map_pow, eq_ratCast]
  have key := hc F θ v aux_sym_8921 h_step_28090 heq
  have hcast : (((2 * r - 2 : ℕ)) : ℝ) = 2 * (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at key
  have aux_sym_1538 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : (r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1 ≤ (1 - max b 0) * logHeight₁ z := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have := aux_le_lem_7725 h_step_49532 h_step_47386 h_step_51704 (number_field_log_le_lem_5 F)
    (aux_sym_2866 F θ hgen) (by exact_mod_cast aux_sym_1538) (by exact_mod_cast aux_sym_8921) (by exact_mod_cast hr)
    (zero_le_logHeight₁ θ) key hh (zero_le_logHeight₁ z)
  linarith

theorem aux_lem_1946 : auxDef_1112 := by
  intro fix aux_sym_5928 h_step_21681 aux_sym_7321 aux_sym_2866 aux_sym_8065 b hb a B
  exact ⟨aux_lem_25641 fix aux_sym_5928 h_step_21681 aux_sym_7321 aux_sym_2866 aux_sym_8065 hb,
    fun r hr => aux_lem_20366 fix aux_sym_5928 h_step_21681 aux_sym_7321 aux_sym_2866 hb r hr⟩

end aux_sym_5167.aux_sym_7962.AuxNs1254
