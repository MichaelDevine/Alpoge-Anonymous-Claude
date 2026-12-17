import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank20
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_lem_7684 : auxDef_6438 := by
  intro aux_sym_9614 aux_sym_9862 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch h_step_8071 h_step_49311 l P hl hE hfP
  have := hx.closed
  by_contra hn
  push Not at hn
  set H0 := aux_decl_224 K ({1, x} : Finset K) with h_step_8519
  set aux_sym_5432 := aux_sym_347 K t + H0 with h_step_4308
  obtain ⟨w, hwl, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := l) (by rintro rfl; simp at hl)
  have h_step_45958 : l = K ∙ w := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hwl) (by rw [finrank_span_singleton hw0, hl])).symm
  obtain ⟨M, hM⟩ := (aux_sym_9614 L Ω K t x ht hx W G ⊥ w).1 h_step_8071.span (by simpa using hw0)
  have hst := (h_step_8071.step ⊥ w M hM).1
  rw [bot_sup_eq, h_step_8071.bot.1, sub_zero, ← h_step_45958] at hst
  set a := B P P
  set b := B P aux_sym_5432
  set cc := B aux_sym_5432 aux_sym_5432
  set β := B (aux_sym_347 K t) aux_sym_5432
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * |b| + |cc|) / a + |β| / B (aux_sym_347 K t) P + 1)
  have aux_sym_7635 : 0 ≤ (2 * |b| + |cc|) / a := div_nonneg (by positivity) hn.le
  have aux_sym_4725 : 0 ≤ |β| / B (aux_sym_347 K t) P := div_nonneg (abs_nonneg _) hfP.le
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have aux_sym_10627 : 2 * |b| + |cc| < m * a := by
    have : (2 * |b| + |cc|) / a < m := by linarith
    rwa [div_lt_iff₀ hn] at this
  have hmf : |β| < m * B (aux_sym_347 K t) P := by
    have : |β| / B (aux_sym_347 K t) P < m := by linarith
    rwa [div_lt_iff₀ hfP] at this
  have hm0 : (0 : ℝ) < m := by linarith
  have aux_sym_1714 : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hmN : 0 < m := by exact_mod_cast hm0
  set q : ℚ := 1 / (m : ℚ) with hq
  have hqr : (q : ℝ) = 1 / m := by rw [hq]; push_cast; ring
  have h_step_8840 : ∀ X, B X (P - q • aux_sym_5432) = B X P - q * B X aux_sym_5432 := fun X => by
    simp only [map_sub, map_smul, Rat.smul_def]
  have h_step_46695 : ∀ X, B (P - q • aux_sym_5432) X = B P X - q * B aux_sym_5432 X := fun X => by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  have h_step_40482 : B (P - q • aux_sym_5432) (P - q • aux_sym_5432) = a - 2 * q * b + q ^ 2 * cc := by
    rw [h_step_46695, h_step_8840, h_step_8840, hB.symm aux_sym_5432 P]; ring
  have hfq : B (aux_sym_347 K t) (P - q • aux_sym_5432) = B (aux_sym_347 K t) P - q * β := h_step_8840 _
  have aux_sym_1386 : (q : ℝ) * m = 1 := by rw [hqr]; field_simp
  have aux_sym_2439 : (0 : ℝ) < q := by rw [hqr]; positivity
  have aux_sym_5336 : 0 < B (P - q • aux_sym_5432) (P - q • aux_sym_5432) := by
    rw [h_step_40482]
    have e1 : -(2 * q * b) ≥ -(2 * q * |b|) := by nlinarith [le_abs_self b]
    have e2 : (q : ℝ) ^ 2 * cc ≥ -(q * |cc|) := by
      have h3 : (q : ℝ) ≤ 1 := by nlinarith
      have h4 : (q : ℝ) ^ 2 * cc ≥ (q : ℝ) ^ 2 * (-|cc|) :=
        mul_le_mul_of_nonneg_left (neg_abs_le cc) (by positivity)
      have h5 : (q : ℝ) ^ 2 * |cc| ≤ q * |cc| :=
        mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg cc)
      linarith
    have aux_sym_7858 : (q : ℝ) * (2 * |b| + |cc|) < 1 * a := by
      rw [← aux_sym_1386]; nlinarith
    nlinarith
  have aux_sym_5555 : 0 < B (aux_sym_347 K t) (P - q • aux_sym_5432) := by
    rw [hfq]
    have : (q : ℝ) * |β| < 1 * B (aux_sym_347 K t) P := by rw [← aux_sym_1386]; nlinarith
    nlinarith [le_abs_self β]
  have hP' := aux_sym_9862 L Ω K t x ht hx B hB _ aux_sym_5336 aux_sym_5555
  have h1 : aux_sym_7037 L Ω (c l - q • aux_sym_5432) := by
    have := aux_lem_10632 hE hP'
    rwa [show c l - P + (P - q • aux_sym_5432) = c l - q • aux_sym_5432 by abel] at this
  have h2 : aux_sym_7037 L Ω ((m : ℚ) • c l - aux_sym_5432) := by
    have := aux_lem_22417 (q := (m : ℚ)) (by positivity) h1
    rwa [smul_sub, smul_smul, hq, mul_one_div_cancel aux_sym_1714, one_smul] at this
  have aux_sym_8385 : aux_sym_9993 L Ω ((m : ℚ) • (M - D) - aux_sym_5432) ((m : ℚ) • c l - aux_sym_5432) := by
    obtain ⟨s0, hs0, h0⟩ := hst.symm
    exact aux_sym_9993.aux_sym_60 ⟨s0 ^ m, pow_ne_zero _ hs0, fun V hV => by rw [aux_eq_lem_6359, aux_eq_lem_6359, h0 V hV, mul_pow, map_pow]⟩
      aux_sym_9993.rfl
  obtain ⟨s, hs0, h_step_7101⟩ := aux_iff_lem_1130.mp (aux_sym_8385.aux_sym_2994 h2)
  refine h_step_49311 w hw0 m hmN s hs0 fun V hV => ?_
  obtain ⟨u, hu⟩ := aux_lem_7490 D V
  have hu' := aux_iff_lem_112.mp hu
  have hu0 := aux_ne_zero_lem_173 hu
  obtain ⟨g, hg0, hg⟩ := aux_ne_zero_lem_979 M V
  obtain ⟨τ, h_step_31128, hτ⟩ := aux_ne_zero_lem_979 (aux_sym_347 K t) V
  obtain ⟨ξ, h_step_12211, hξ⟩ := aux_ne_zero_lem_979 H0 V
  have h_step_4463 : V.valuation τ ≠ 0 := by simpa using h_step_31128
  have h_step_32574 : V.valuation ξ ≠ 0 := by simpa using h_step_12211
  have h_step_9735 : V.valuation g ≠ 0 := by simpa using hg0
  have hvu : V.valuation u ≠ 0 := by simpa using hu0
  have hk : V.valuation (s * (u / g) ^ m) * (V.valuation τ * V.valuation ξ) ≤ 1 := by
    have hs := h_step_7101 V hV
    rw [aux_eq_lem_4440, aux_eq_lem_6359, aux_eq_lem_4440, h_step_4308, aux_lem_32305, ← hg, ← hu', ← hτ, ← hξ] at hs
    rw [map_mul, map_pow, map_div₀]
    calc V.valuation s * (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ)
        ≤ (V.valuation g / V.valuation u) ^ m / (V.valuation τ * V.valuation ξ) *
            (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ) :=
          mul_le_mul_left (mul_le_mul_left hs _) _
      _ = 1 := by
        rw [div_pow, div_pow]
        simp only [div_eq_mul_inv]
        rw [show V.valuation g ^ m * (V.valuation u ^ m)⁻¹ * (V.valuation τ * V.valuation ξ)⁻¹ *
            (V.valuation u ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation τ * V.valuation ξ) =
            (V.valuation g ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation u ^ m * (V.valuation u ^ m)⁻¹) *
            ((V.valuation τ * V.valuation ξ) * (V.valuation τ * V.valuation ξ)⁻¹) by ac_rfl]
        rw [mul_inv_cancel₀ (pow_ne_zero _ h_step_9735), mul_inv_cancel₀ (pow_ne_zero _ hvu),
          mul_inv_cancel₀ (mul_ne_zero h_step_4463 h_step_32574), one_mul, one_mul]
  have hτ1 : 1 ≤ V.valuation τ := by rw [hτ, alg_hom_lem_127]; exact le_max_left _ _
  have h_step_54331 : V.valuation (algebraMap Ω K t) ≤ V.valuation τ := by rw [hτ, alg_hom_lem_127]; exact le_max_right _ _
  have h_step_28908 : 1 ≤ V.valuation ξ := by rw [hξ, h_step_8519, alg_hom_eq_lem_222]; exact le_max_left _ _
  have h_step_4490 : V.valuation x ≤ V.valuation ξ := by
    rw [hξ, h_step_8519, alg_hom_eq_lem_222]
    simpa using le_max_right (1 : V.ValueGroup) (V.valuation x)
  set y := s * (u / g) ^ m
  refine ⟨u / g, u, div_ne_zero hu0 hg0, hu, ?_, ?_, ?_, ?_⟩
  · rw [div_div_cancel₀ hu0, iff_of_finset_lem_33]
    obtain ⟨z, hz, hz'⟩ := (hM.2 V hV g).mpr hg.le
    rw [Submodule.mem_bot] at hz
    simpa [hz] using hz'
  · rw [← V.valuation_le_one_iff]
    refine le_trans ?_ hk
    exact le_mul_of_one_le_right' (one_le_mul hτ1 h_step_28908)
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (h_step_54331.trans (le_mul_of_one_le_right' h_step_28908)) _
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (h_step_4490.trans (le_mul_of_one_le_left' hτ1)) _

end aux_sym_5167.AuxNs6225.AuxNs4727
