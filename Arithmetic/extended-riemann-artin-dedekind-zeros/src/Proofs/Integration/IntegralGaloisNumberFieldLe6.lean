module

public import Proofs.Galois.GaloisNumberFieldDistLe2
public import Proofs.Galois.GaloisNumberFieldAlgHomLe15
public import Proofs.Galois.GaloisNumberFieldAlgHomLe26
public import Proofs.Measure.MeasurableMeasureIntegral101

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs3715.integral_exp_le_lem_21 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      ∀ p ∈ R.finsetDef_14,
        ∑ ν : Fin AuxStruct101.N, (R.r' * AuxStruct101.a₀ * integralSumDef_3 (Real.log AuxStruct101.x) (R.S (.inl ν)) -
            AuxStruct101.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
            AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) ≤
          (R.fld_382 p.1).b (R.auxDef_9476 X) ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := AuxNs1123.aux_le_lem_875 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := AuxNs1123.aux_sym_287 hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := AuxNs1123.aux_le_lem_1061 hH β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := AuxNs1123.integral_exp_le_lem_6 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, g₁⟩ := h₁ h_step_22687 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, g₂⟩ := h₂ h_step_22687 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₃, g₃⟩ := h₃ h_step_22687 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₄, g₄⟩ := h₄ h_step_22687 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) aux_sym_10075 aux_sym_1105 c B
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) 1, fun AuxStruct101 R hx X aux_sym_7894 h_step_4137 p hp => ?_⟩
  have hx0 : max (max x₁ x₂) (max x₃ x₄) ≤ AuxStruct101.x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have hB := g₁ AuxStruct101 R (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx0) p hp X aux_sym_7894 h_step_4137
  have hP := g₂ AuxStruct101 R (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx0) p hp X aux_sym_7894 h_step_4137
  have hF := g₃ AuxStruct101 R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx0) p hp X aux_sym_7894 h_step_4137
  have hN := g₄ AuxStruct101 R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx0) p hp
  have hε0 : 0 ≤ (AuxStruct101.I : ℝ) * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) := by
    have aux_sym_5944 : (0 : ℝ) ≤ R.Z := le_trans (by norm_num) R.aux_sym_5516
    have hh : 0 ≤ AuxStruct101.h := le_trans (pow_nonneg aux_sym_5944 _) R.fld_2191
    have ha : 0 ≤ AuxStruct101.a₀ := by unfold aux_sym_2318.a₀; exact mul_nonneg hh (by linarith)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) (Real.rpow_nonneg (by linarith) _)
  set ε : ℝ := (AuxStruct101.I : ℝ) * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) with hε
  have hI : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
  have hcard : (Fintype.card R.AuxStruct203 : ℝ) * (ε / (2 * (Fintype.card R.AuxStruct203 : ℝ))) ≤ ε / 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card R.AuxStruct203) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul]; linarith
    · have hc0 : (0 : ℝ) < Fintype.card R.AuxStruct203 := Nat.cast_pos.mpr h0
      rw [show (Fintype.card R.AuxStruct203 : ℝ) * (ε / (2 * (Fintype.card R.AuxStruct203 : ℝ))) = ε / 2 * ((Fintype.card R.AuxStruct203 : ℝ) / (Fintype.card R.AuxStruct203 : ℝ)) by ring, div_self hc0.ne', mul_one]
  have hcs : (Fintype.card R.AuxStruct203 : ℝ) = (AuxStruct101.N : ℝ) + (Fintype.card (Fin AuxStruct101.I × Fin R.aux_decl_444) : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  have hsum : (AuxStruct101.N : ℝ) * (ε / (4 * (Fintype.card R.AuxStruct203 : ℝ))) + (AuxStruct101.N : ℝ) * (ε / (4 * (Fintype.card R.AuxStruct203 : ℝ))) +
      (Fintype.card (Fin AuxStruct101.I × Fin R.aux_decl_444) : ℝ) * (ε / (2 * (Fintype.card R.AuxStruct203 : ℝ))) ≤ ε / 2 := by
    have h2 : (AuxStruct101.N : ℝ) * (ε / (4 * (Fintype.card R.AuxStruct203 : ℝ))) + (AuxStruct101.N : ℝ) * (ε / (4 * (Fintype.card R.AuxStruct203 : ℝ))) +
        (Fintype.card (Fin AuxStruct101.I × Fin R.aux_decl_444) : ℝ) * (ε / (2 * (Fintype.card R.AuxStruct203 : ℝ))) = ((AuxStruct101.N : ℝ) + (Fintype.card (Fin AuxStruct101.I × Fin R.aux_decl_444) : ℝ)) * (ε / (2 * (Fintype.card R.AuxStruct203 : ℝ))) := by ring
    rw [h2, ← hcs]; exact hcard
  have a1 := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hN ν
  have h_step_17768 := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hF ν
  have a2 := Finset.sum_le_sum (s := Finset.univ) fun bi _ => hP bi
  simp only [Fintype.sum_sum_type] at hB
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_neg] at a1 h_step_17768 a2 hB ⊢
  linarith

end aux_sym_10207
