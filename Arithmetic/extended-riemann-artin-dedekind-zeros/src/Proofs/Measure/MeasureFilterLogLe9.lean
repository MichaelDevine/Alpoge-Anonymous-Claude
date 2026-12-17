module

public import Proofs.Measure.MeasureFilterExp5
public import Proofs.Polynomial.PolyMatrixDet56
public import Proofs.Measure.MeasureFilterExpLe4
public import Proofs.Measure.MeasurableMeasureZmodLe13
public import Proofs.Measure.MeasureFilterNnrealLe12
public import Proofs.Measure.MeasureFilterNnrealLe11
public import Proofs.Metric.DistLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureFilterNs6

theorem aux_le_lem_3484 {P Θ u e₁ e₂ a b S : ℝ} (hΘ : 100 ≤ Θ) (hP : 1 ≤ P) (hu0 : 0 < u)
    (h_step_41377 : u * (P * Θ ^ 2) ≤ 1) (he₁ : 0 ≤ e₁) (h_step_38418 : e₁ ≤ u) (he₂ : 0 ≤ e₂) (h_step_10796 : e₂ ≤ u)
    (ha : 0 ≤ a) (ha' : a ≤ P) (hb : 0 ≤ b) (hb' : b ≤ P) (hS : 0 < S) :
    (a + b) * (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) +
      (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) ^ 2 / 2 ≤ 1 / 2 := by
  have h_step_21241 : 8 * S * (u ^ 2 / (8 * S)) = u ^ 2 := by field_simp
  rw [h_step_21241, Real.sqrt_sq hu0.le]
  set E := 2 * (e₁ + e₂ + 4 * u) + u with hE
  have h_step_4308 : 0 ≤ E := by rw [hE]; linarith
  have h_step_2807 : E ≤ 13 * u := by rw [hE]; linarith
  have h_step_8675 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_step_46859 : u * P * 10000 ≤ 1 := by
    have h1 : u * P * 10000 ≤ u * P * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left h_step_8675 (mul_nonneg hu0.le (by linarith))
    nlinarith
  have hu : u * 10000 ≤ 1 := by nlinarith
  have h1 : (a + b) * E ≤ (2 * P) * (13 * u) :=
    mul_le_mul (by linarith) h_step_2807 h_step_4308 (by linarith)
  have h2 : E ^ 2 ≤ (13 * u) ^ 2 := pow_le_pow_left₀ h_step_4308 h_step_2807 2
  nlinarith

theorem aux_lt_lem_112 {G u Λ B₁ B₂ : ℝ} (hG : 100 ≤ G) (hu0 : 0 < u) (hu1 : u ≤ 1) (huG : 1 ≤ u * G)
    (hΛ : G ^ 13 ≤ Λ) (hB₁ : B₁ ≤ G ^ 2) (hB₂ : B₂ ≤ G ^ 2) :
    1 / 2 + (B₁ + B₂ + 2000 * (G ^ 2 + 2 * u) * (2 * (G ^ 2 + 2 * u) / u)) /
      (u ^ 2 / (8 * (G ^ 2 + 2 * u)) * Λ) < 1 := by
  set S := G ^ 2 + 2 * u with h_step_38171
  have aux_sym_7803 : (10000 : ℝ) ≤ G ^ 2 := by nlinarith
  have hS1 : G ^ 2 ≤ S := by rw [h_step_38171]; linarith
  have aux_sym_6639 : S ≤ 3 * G ^ 2 := by rw [h_step_38171]; linarith
  have hS0 : 0 < S := by linarith
  have h_step_41509 : 0 < G := by linarith
  have hinv : 1 / u ≤ G := by rw [div_le_iff₀ hu0]; linarith
  have hnum : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 2 * G ^ 2 + 4000 * S ^ 2 * G := by
    have e : 2000 * S * (2 * S / u) = 4000 * S ^ 2 * (1 / u) := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 4000 * S ^ 2)
    linarith
  have h_step_36126 : S ^ 2 ≤ 9 * G ^ 4 := by nlinarith
  have h_step_45989 : 2 * G ^ 2 + 4000 * S ^ 2 * G ≤ 36002 * G ^ 5 := by
    have h1 : 4000 * S ^ 2 * G ≤ 36000 * G ^ 5 := by nlinarith
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 5 := by
      have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    linarith
  have hu2 : 1 ≤ u ^ 2 * G ^ 2 := by nlinarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < u ^ 2 / (8 * S) * Λ := by positivity
  have aux_sym_4670 : (100000000 : ℝ) ≤ G ^ 4 := by nlinarith
  have h_step_2030 : 16 * S * (36002 * G ^ 5) * G ^ 2 < Λ := by
    have h1 : 16 * S * (36002 * G ^ 5) * G ^ 2 ≤ 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 := by
      have : 0 ≤ (36002 * G ^ 5) * G ^ 2 := by positivity
      nlinarith
    have h2 : 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 = 1728096 * G ^ 9 := by ring
    have h3 : 1728096 * G ^ 9 < G ^ 4 * G ^ 9 := by
      have : 0 < G ^ 9 := by positivity
      nlinarith
    have h4 : G ^ 4 * G ^ 9 = G ^ 13 := by ring
    linarith
  have h_step_43002 : (B₁ + B₂ + 2000 * S * (2 * S / u)) / (u ^ 2 / (8 * S) * Λ) < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    have hN : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 36002 * G ^ 5 := hnum.trans h_step_45989
    have aux_sym_6804 : 0 ≤ 36002 * G ^ 5 := by positivity
    have aux_sym_8976 : Λ ≤ u ^ 2 * G ^ 2 * Λ := by nlinarith
    have e : 1 / 2 * (u ^ 2 / (8 * S) * Λ) = u ^ 2 * Λ / (16 * S) := by field_simp; ring
    rw [e, lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * S)]
    have h5 : 16 * S * (36002 * G ^ 5) * G ^ 2 < u ^ 2 * G ^ 2 * Λ := lt_of_lt_of_le h_step_2030 aux_sym_8976
    have aux_sym_10106 : (B₁ + B₂ + 2000 * S * (2 * S / u)) * (16 * S) ≤ 36002 * G ^ 5 * (16 * S) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h7 : 36002 * G ^ 5 * (16 * S) * G ^ 2 < u ^ 2 * Λ * G ^ 2 := by linarith
    have h_step_44214 : 0 < G ^ 2 := by positivity
    have h_step_21241 := lt_of_mul_lt_mul_right h7 h_step_44214.le
    linarith
  linarith

end aux_sym_10207.Filter.MeasureFilterNs6

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem log_nnreal_le_lem_23 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : AuxStruct286, aux_sym_6649 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], AuxNs3837 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.AuxNs3805 sc' (Q' i) (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q' α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q', AuxNs2909 B →
      5 * κ * (aux_sym_7106 m : ℝ) * (aux_sym_9676 - ε / 2) - 1 ≤
        aux_sym_6129 ((nnrealDef_97 (κ := κ) ϖ R' K).Y B) ((AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y B) := by
  obtain ⟨aux_sym_8497, aux_sym_741, ha⟩ := AuxNs6427.log_nnreal_le_lem_49 hH
  obtain ⟨aux_sym_7783, cp, hp⟩ := AuxNs6427.log_nnreal_le_lem_41 hH
  obtain ⟨cs, hs⟩ := aux_le_lem_389 (aux_sym_8497 + 2) 0
  refine ⟨aux_sym_8497 + aux_sym_7783, aux_sym_741 + cp + cs + 416, ?_⟩
  intro w sc g hE ε Θ r κ m N aux_sym_6804 ϖ i₀ kl aux_sym_2565 hS R' h_step_17547 h_step_3500 sc' h_step_42058 hω hT hG hn Q' h_step_54612 h_step_43154 h_step_36063 K J' B hB
  have h_step_45884 := hE.aux_le_lem_4673
  have aux_sym_8343 : AuxNs3837 ((g.β * sc.T) ^ aux_sym_741) Q' := h_step_43154.mono (pow_le_pow_right₀ h_step_45884 (by omega))
  have hfp : AuxNs3837 ((g.β * sc.T) ^ cp) Q' := h_step_43154.mono (pow_le_pow_right₀ h_step_45884 (by omega))
  obtain ⟨⟨R₁, B₁, e₁, hx, hR₁, hB₁, he₁⟩, ⟨R₂, B₂, e₂, hy, hR₂, hB₂, he₂⟩, hnx, hny⟩ :=
    ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) R' h_step_17547 h_step_3500 sc'
      (h_step_42058.mono (by omega)) hω hT hG hn Q' aux_sym_8343 h_step_36063 K J' B hB
  have hM := hp w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) R' h_step_17547 h_step_3500
    sc' (h_step_42058.mono (by omega)) hω hT hG hn Q' hfp h_step_36063 K J' B hB
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_298 : (100 : ℝ) ≤ sc.G := h_step_49552.trans sc.aux_sym_10381
  have hu0 : 0 < aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_pos_of_pos (by linarith) _
  have hu1 := aux_le_lem_9782 sc 5
  have h_step_51153 : aux_sym_7357.aux_decl_302 sc 4 ≤ aux_sym_7357.aux_decl_302 sc 5 := aux_le_lem_3757 sc 4
  have h_step_3958 : sc.T⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := sc.T) (by linarith) (show (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5) by norm_num)
    rw [Real.rpow_neg_one] at h
    unfold aux_sym_7357.aux_decl_302
    exact h
  have huG : 1 ≤ aux_sym_7357.aux_decl_302 sc 5 * sc.G := by
    have h1 : 1 ≤ aux_sym_7357.aux_decl_302 sc 5 * sc.T := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)] at h_step_3958
      linarith [mul_comm sc.T (aux_sym_7357.aux_decl_302 sc 5)]
    have h2 : aux_sym_7357.aux_decl_302 sc 5 * sc.T ≤ aux_sym_7357.aux_decl_302 sc 5 * sc.G := mul_le_mul_of_nonneg_left sc.aux_sym_10381 hu0.le
    linarith
  have hΛ : (sc.G ^ 32) ^ 13 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans hE.fld_1990
  have h_step_23152 : sc.G ≤ sc.G ^ 32 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_51163 : (100 : ℝ) ≤ sc.G ^ 32 := h_step_298.trans h_step_23152
  have h_step_22691 : 1 ≤ aux_sym_7357.aux_decl_302 sc 5 * sc.G ^ 32 := huG.trans (mul_le_mul_of_nonneg_left h_step_23152 hu0.le)
  have hR₁' : R₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₁
  have hR₂' : R₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_step_51105 : B₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₁
  have h_step_26018 : B₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hS.aux_sym_1209]
  have aux_sym_4595 := hs sc Θ hS.aux_sym_1209 (le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) hS.fld_748)
  have hP1 : (1 : ℝ) ≤ Θ ^ aux_sym_8497 := one_le_pow₀ h_step_36657
  have h_step_41377 : aux_sym_7357.aux_decl_302 sc 5 * (Θ ^ aux_sym_8497 * Θ ^ 2) ≤ 1 := by
    rw [← pow_add]
    have : 0 ≤ Θ ^ (aux_sym_8497 + 2) := by positivity
    simp only [pow_zero] at aux_sym_4595
    nlinarith
  have h_step_25182 : 0 ≤ e₁ := by obtain ⟨z, -, hz⟩ := hx; exact dist_nonneg.trans hz
  have h_step_20872 : 0 ≤ e₂ := by obtain ⟨z, -, hz⟩ := hy; exact dist_nonneg.trans hz
  have hS0 : 0 < (sc.G ^ 32) ^ 2 + 2 * aux_sym_7357.aux_decl_302 sc 5 := by positivity
  have hK : 0 < aux_sym_7357.aux_decl_302 sc 5 ^ 2 / (8 * ((sc.G ^ 32) ^ 2 + 2 * aux_sym_7357.aux_decl_302 sc 5)) := by positivity
  have hD := aux_sym_10207.AuxNs124.DistNs2.aux_le_lem_5367 w hx hy hu0 (by linarith : R₁ + 2 * aux_sym_7357.aux_decl_302 sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * aux_sym_7357.aux_decl_302 sc 5)
    (by linarith : R₂ + 2 * aux_sym_7357.aux_decl_302 sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * aux_sym_7357.aux_decl_302 sc 5) hK sc.ω hM (by norm_num)
    (MeasureFilterNs6.aux_lt_lem_112 h_step_51163 hu0 hu1 h_step_22691 hΛ h_step_51105 h_step_26018)
  have hL := MeasureFilterNs6.aux_le_lem_3484 hS.aux_sym_1209 hP1 hu0 h_step_41377 h_step_25182 (he₁.trans h_step_51153) h_step_20872 (he₂.trans h_step_51153)
    (aux_sym_6881 _) hnx (aux_sym_6881 _) hny hS0
  linarith

end aux_sym_10207.Filter
