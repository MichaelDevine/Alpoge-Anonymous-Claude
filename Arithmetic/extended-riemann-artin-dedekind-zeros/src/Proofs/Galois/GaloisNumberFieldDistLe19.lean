module

public import Proofs.Measure.MeasureGaloisNumberFieldLe212
public import Proofs.Measure.MeasureGaloisNumberFieldLe282
public import Proofs.Measure.MeasureGaloisNumberFieldLe59
public import Proofs.Measure.MeasureGaloisNumberFieldLe290
public import Proofs.Measure.MeasureGaloisNumberFieldLe219
public import Proofs.Measure.MeasureGaloisNumberFieldLe240
public import Proofs.Measure.MeasureGaloisNumberFieldLe146
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs3715.aux_sym_4681 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
    let δ : ℝ := (AuxStruct101.x * (1 + aux_sym_153 R.fld_382 R.supp))⁻¹
    ∃ yp aux_sym_10926 y2 : AuxStruct101.w.W.M.F,
      (AuxStruct101.w.IsRat yp (R.Z ^ 20) (AuxStruct101.D + AuxStruct101.I * AuxStruct101.h) ∧ aux_sym_2804 (aux_sym_10645 yp) ≤ δ ∧
        dist yp (R.auxDef_9476 X) ≤ AuxStruct101.x ^ (-11 : ℝ) * Real.sqrt (AuxStruct101.x * AuxStruct101.I) * Real.log AuxStruct101.x) ∧
      (AuxStruct101.w.IsRat aux_sym_10926 (R.Z ^ 20) (AuxStruct101.h / AuxStruct101.x) ∧ aux_sym_2804 (aux_sym_10645 aux_sym_10926) ≤ δ ∧ dist aux_sym_10926 (R.aux_sym_4146 X aux_sym_7894) ≤ (R.sc'.T)⁻¹) ∧
      (AuxStruct101.w.IsRat y2 (R.Z ^ 20) (AuxStruct101.h / AuxStruct101.x) ∧ aux_sym_2804 (aux_sym_10645 y2) ≤ δ ∧
        dist y2 ((AuxStruct101.x ^ 10).toNNReal • R.aux_sym_4354 X aux_sym_7894) ≤ (R.sc'.T)⁻¹) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := AuxNs3919.dist_sqrt_le_lem_5 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := AuxNs3919.dist_le_lem_44 hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := AuxNs3919.exp_log_le_lem_91 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := AuxNs3919.dist_exp_le_lem (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_step_17870, h₅⟩ := AuxNs3919.aux_le_lem_4292 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ (max c₂ (max c₃ (max c₄ h_step_17870)))) c₆, ?_⟩
  intro h_step_22687 hc₀ aux_sym_10075 aux_sym_1105 c B
  have hc := le_trans (le_max_left _ _) hc₀
  have h_step_48336 : c₆ ≤ h_step_22687 := le_trans (le_max_right _ _) hc₀
  have hc₁ : c₁ ≤ h_step_22687 := le_trans (le_max_left _ _) hc
  have hc₂ : c₂ ≤ h_step_22687 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ h_step_22687 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc
  have hc₄ : c₄ ≤ h_step_22687 := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  have h_step_26086 : h_step_17870 ≤ h_step_22687 := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  obtain ⟨x₁, k₁⟩ := h₁ h_step_22687 hc₁ aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, k₂⟩ := h₂ h_step_22687 hc₂ aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₃, k₃⟩ := h₃ h_step_22687 hc₃ aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₄, k₄⟩ := h₄ h_step_22687 hc₄ aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₅, h_step_22847⟩ := h₅ h_step_22687 h_step_26086 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₆, h_step_1136⟩ := h₆ h_step_22687 h_step_48336 aux_sym_10075 aux_sym_1105 c B
  refine ⟨max (max 1 (max x₁ (max x₂ (max x₃ (max x₄ x₅))))) x₆, ?_⟩
  intro AuxStruct101 R hx₀ X aux_sym_7894 h_step_4137 δ
  have hx := le_trans (le_max_left _ _) hx₀
  have h_step_8949 : x₆ ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx₀
  have hxs : max x₁ (max x₂ (max x₃ (max x₄ x₅))) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have hx₁ : x₁ ≤ AuxStruct101.x := le_trans (le_max_left _ _) hxs
  have hx₂ : x₂ ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxs
  have hx₃ : x₃ ≤ AuxStruct101.x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hxs
  have h_step_11152 : x₄ ≤ AuxStruct101.x := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  have h_step_39124 : x₅ ≤ AuxStruct101.x := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  haveI := AuxStruct101.fld_337
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.prime_fld.ne_zero⟩
  obtain ⟨h_step_36273, h_step_51022, h_step_14278, h_step_20773, h_step_559, aux_sym_1266, h_step_16267, hrange, h_step_13691, hdist, h_step_36804, h_step_3592⟩ := k₃ AuxStruct101 R hx₃
  obtain ⟨aux_sym_8118, aux_sym_3777, hc1, aux_sym_514⟩ := h_step_22847 AuxStruct101 R h_step_39124 X aux_sym_7894 h_step_4137
  obtain ⟨-, -, -, hT, hA, -⟩ := h_step_1136 AuxStruct101 R h_step_8949
  obtain ⟨hsplit, hN, -⟩ := AuxNs3919.aux_le_lem_10458 R X aux_sym_7894 h_step_4137 hT hA
  obtain ⟨y, hyR, h_step_33282⟩ := k₁ AuxStruct101 R hx₁ X aux_sym_7894 h_step_4137
  obtain ⟨z, h_step_27280, h_step_43703⟩ := k₂ AuxStruct101 R hx₂ X aux_sym_7894 h_step_4137
  obtain ⟨u, h_step_1129, h_step_51652, hud⟩ := AuxNs3919.dist_log_le_lem_19 AuxStruct101.w hyR h_step_27280 aux_sym_1266 h_step_16267 (hsplit ▸ hN) h_step_33282 h_step_43703 h_step_36273 h_step_51022
  obtain ⟨aux_sym_10926, h_step_10155, hAn, aux_sym_1012⟩ := k₄ AuxStruct101 R h_step_11152 (AuxNs3919.aux_sym_8669 R X aux_sym_7894) aux_sym_8118 hc1 1 le_rfl aux_sym_1266 (AuxNs3919.aux_sym_4404 R)
    h_step_20773 h_step_559
  obtain ⟨y2, h_step_7402, h2n, h_step_38452⟩ := k₄ AuxStruct101 R h_step_11152 (AuxNs3919.aux_sym_5670 R X aux_sym_7894) aux_sym_3777 aux_sym_514 ((AuxStruct101.x ^ 10).toNNReal) h_step_36804 h_step_3592
    (AuxNs3919.aux_sym_4404 R) h_step_20773 h_step_559
  refine ⟨u, aux_sym_10926, y2, ⟨?_, ?_, ?_⟩, ⟨?_, hAn, ?_⟩, ⟨?_, h2n, h_step_38452⟩⟩
  · refine aux_sym_9833.Field.Ext.IsRat.mono h_step_1129 hrange ?_
    linarith
  · exact le_trans h_step_51652 h_step_14278
  · rw [hsplit]; exact le_trans hud hdist
  · exact h_step_10155
  · rw [one_smul] at aux_sym_1012; exact aux_sym_1012
  · exact h_step_7402

end aux_sym_10207
