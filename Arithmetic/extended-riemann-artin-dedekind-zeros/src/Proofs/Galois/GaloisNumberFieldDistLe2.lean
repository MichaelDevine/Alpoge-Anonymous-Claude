module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldAlgHomLe38
public import Proofs.Galois.GaloisNumberFieldDistEqZero3
public import Proofs.Galois.GaloisNumberFieldAlgHomLe33
public import Proofs.Galois.GaloisNumberFieldDistLe12

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1123

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_875 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p ∈ R.finsetDef_14, ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      haveI := AuxStruct101.fld_337
      ∑ k, (R.fld_382 p.1).b (R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
          ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) - AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) / 2 ≤
        (R.fld_382 p.1).b (R.auxDef_9476 X) ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := AuxNs1514.aux_le_lem_4586 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := AuxNs1514.dist_sqrt_eq_zero_lem (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := aux_sym_10207.GaloisNumberFieldNs85.aux_le_lem_7161 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_step_22687 (le_trans (le_max_left _ _) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_step_22687 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₃, hx₃⟩ := h₃ h_step_22687 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) aux_sym_10075 aux_sym_1105 c B
  refine ⟨max 16 (max x₁ (max x₂ x₃)), fun AuxStruct101 R hx p hp X aux_sym_7894 aux_sym_5952 => ?_⟩
  have h_step_49250 : (16 : ℝ) ≤ AuxStruct101.x := le_trans (le_max_left _ _) hx
  have hxm : max x₁ (max x₂ x₃) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have hS := hx₁ AuxStruct101 R (le_trans (le_max_left _ _) hxm) p hp X aux_sym_7894 aux_sym_5952
  obtain ⟨hvol, hN⟩ := hx₂ AuxStruct101 R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxm) p hp X aux_sym_7894 aux_sym_5952
  have hD := hx₃ AuxStruct101 R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxm) p X aux_sym_7894 aux_sym_5952
  haveI := AuxStruct101.fld_337
  have hlip := aux_sym_10207.GaloisNumberFieldNs115.aux_sym_2541 (R.fld_382 p.1)
    (aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k)) (R.auxDef_9476 X) hvol
  rw [dist_comm] at hlip
  generalize h_step_16601 : dist (R.auxDef_9476 X)
    (aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k)) = D at hD hlip
  generalize h_step_3918 : dist ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) AuxNs423.o = N at hN hlip
  have hD0 : 0 ≤ D := h_step_16601 ▸ dist_nonneg
  have aux_sym_6804 : 0 ≤ N := h_step_3918 ▸ dist_nonneg
  have hxp : 0 < AuxStruct101.x := by linarith
  have hI1 : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
  have h_step_52889 : 0 < Real.sqrt AuxStruct101.I := Real.sqrt_pos.2 (by linarith)
  have ha₀ : 0 ≤ AuxStruct101.a₀ := by
    by_contra h
    push_neg at h
    have : AuxStruct101.a₀ * Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 4 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h h_step_52889) (pow_pos hxp 4)
    linarith
  have h_step_23411 : AuxStruct101.x ^ (-25 : ℝ) = (AuxStruct101.x ^ 25)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have aux_sym_8291 : AuxStruct101.x ^ (-8 : ℝ) = (AuxStruct101.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h_step_23411] at hD
  rw [aux_sym_8291] at hS ⊢
  have h_step_27693 : 0 < AuxStruct101.x ^ 25 := pow_pos hxp 25
  have h_step_23563 : 0 < AuxStruct101.x ^ 8 := pow_pos hxp 8
  have aux_sym_8433 : D ^ 2 * AuxStruct101.x ^ 25 ≤ AuxStruct101.I := by
    have := mul_le_mul_of_nonneg_right hD h_step_27693.le
    rwa [mul_assoc, inv_mul_cancel₀ h_step_27693.ne', mul_one] at this
  have hN2 : N ^ 2 ≤ AuxStruct101.a₀ ^ 2 * AuxStruct101.I * AuxStruct101.x ^ 8 := by
    have h1 := pow_le_pow_left₀ aux_sym_6804 hN 2
    have h2 : (AuxStruct101.a₀ * Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 4) ^ 2 = AuxStruct101.a₀ ^ 2 * AuxStruct101.I * AuxStruct101.x ^ 8 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul]
    linarith
  have h3 : D ^ 2 * N ^ 2 * AuxStruct101.x ^ 17 ≤ (AuxStruct101.I * AuxStruct101.a₀) ^ 2 := by
    have h4 : D ^ 2 * N ^ 2 * AuxStruct101.x ^ 25 ≤ AuxStruct101.I * (AuxStruct101.a₀ ^ 2 * AuxStruct101.I * AuxStruct101.x ^ 8) := by
      calc D ^ 2 * N ^ 2 * AuxStruct101.x ^ 25 = (D ^ 2 * AuxStruct101.x ^ 25) * N ^ 2 := by ring
        _ ≤ AuxStruct101.I * N ^ 2 := mul_le_mul_of_nonneg_right aux_sym_8433 (sq_nonneg _)
        _ ≤ AuxStruct101.I * (AuxStruct101.a₀ ^ 2 * AuxStruct101.I * AuxStruct101.x ^ 8) := mul_le_mul_of_nonneg_left hN2 (by linarith)
    have h5 : (D ^ 2 * N ^ 2 * AuxStruct101.x ^ 17) * AuxStruct101.x ^ 8 ≤ (AuxStruct101.I * AuxStruct101.a₀) ^ 2 * AuxStruct101.x ^ 8 := by
      calc (D ^ 2 * N ^ 2 * AuxStruct101.x ^ 17) * AuxStruct101.x ^ 8 = D ^ 2 * N ^ 2 * AuxStruct101.x ^ 25 := by ring
        _ ≤ AuxStruct101.I * (AuxStruct101.a₀ ^ 2 * AuxStruct101.I * AuxStruct101.x ^ 8) := h4
        _ = (AuxStruct101.I * AuxStruct101.a₀) ^ 2 * AuxStruct101.x ^ 8 := by ring
    exact le_of_mul_le_mul_right h5 h_step_23563
  have aux_sym_10106 : (D * N * (4 * AuxStruct101.x ^ 8)) ^ 2 ≤ (AuxStruct101.I * AuxStruct101.a₀) ^ 2 := by
    have h7 : (D * N * (4 * AuxStruct101.x ^ 8)) ^ 2 = 16 * (D ^ 2 * N ^ 2 * AuxStruct101.x ^ 16) := by ring
    have h_step_21241 : 16 * (D ^ 2 * N ^ 2 * AuxStruct101.x ^ 16) ≤ D ^ 2 * N ^ 2 * AuxStruct101.x ^ 17 := by
      have h_step_256 : 0 ≤ D ^ 2 * N ^ 2 * AuxStruct101.x ^ 16 := by positivity
      calc 16 * (D ^ 2 * N ^ 2 * AuxStruct101.x ^ 16) ≤ AuxStruct101.x * (D ^ 2 * N ^ 2 * AuxStruct101.x ^ 16) :=
            mul_le_mul_of_nonneg_right h_step_49250 h_step_256
        _ = D ^ 2 * N ^ 2 * AuxStruct101.x ^ 17 := by ring
    linarith
  have h_step_42554 : D * N * (4 * AuxStruct101.x ^ 8) ≤ AuxStruct101.I * AuxStruct101.a₀ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 aux_sym_10106
  have h_step_11541 : D * N ≤ AuxStruct101.I * AuxStruct101.a₀ * (AuxStruct101.x ^ 8)⁻¹ / 4 := by
    have e : AuxStruct101.I * AuxStruct101.a₀ * (AuxStruct101.x ^ 8)⁻¹ / 4 = (AuxStruct101.I * AuxStruct101.a₀) / (4 * AuxStruct101.x ^ 8) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h12 := le_abs_self ((R.fld_382 p.1).b
    (aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
    ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) - (R.fld_382 p.1).b (R.auxDef_9476 X) ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)))
  have hmul : D * N = N * D := mul_comm _ _
  linarith

end aux_sym_10207.AuxNs1123

end
