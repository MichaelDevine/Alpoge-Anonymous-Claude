module
public import Proofs.Measure.MeasureGaloisIntermediateField
public import Proofs.NumberField.NumberFieldMvpolyMatrix34

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain MvPolynomial

namespace AuxNs1953

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma aux_eq_lem_12137 (hF : numberFieldDef_51) (m m' : AuxNs1953 L K g)
    (h_step_44515 : m.auxDef_5676 m') : m.intermediateFieldNumberFieldIdealDef = m'.intermediateFieldNumberFieldIdealDef := by
  funext w
  unfold AuxNs1953.intermediateFieldNumberFieldIdealDef AuxNs1953.numberFieldAlgHomDef_16
  simp only [hF g L K m m' h_step_44515]

private lemma aux_eq_lem_2152 (hF : numberFieldDef_51) (m m' : AuxNs1953 L K g)
    (h_step_44515 : m.auxDef_5676 m') (h_step_4221 : ∀ s, m.integralRingHomAlgHomDef s = m'.integralRingHomAlgHomDef s) :
    m.ringHomComplexLogDef = m'.ringHomComplexLogDef := by
  unfold ringHomComplexLogDef AuxNs1953.ennrealSumDef_2
  simp only [aux_eq_lem_12137 hF m m' h_step_44515, h_step_4221]

omit [NumberField L] in
private lemma aux_lem_22228 (hS : ringHomComplexNormDef_13) (m : AuxNs1953 L K g) (c : L) (hc : c ≠ 0)
    (hm : m.AuxNs315) : (m.smul c hc).AuxNs315 := by
  intro s
  rw [hS g L K m c hc s]
  obtain ⟨h₀, h₁⟩ := hm s
  have aux_sym_9897 : s c ≠ 0 := (map_ne_zero s).2 hc
  have hn : (‖s c‖₊ : ENNReal) ≠ 0 := by simpa using aux_sym_9897
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 hn) h₀.ne', ENNReal.mul_lt_top ?_ h₁⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

end AuxNs1953

theorem aux_lem_30549 : auxDef_10197 := by
  intro h_step_49374 h_step_39220 h_step_29472 h_step_53304 h_step_5444 h_step_37902 h_step_48519 h_step_39518 g
  obtain ⟨M₁, hM₁, hA⟩ := h_step_49374 g
  obtain ⟨M₂, hM₂, hB⟩ := h_step_39220 g
  obtain ⟨M₃, h_step_10582, hC⟩ := h_step_29472 g
  obtain ⟨M₄, h_step_6531, hD⟩ := h_step_5444 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hρ m m' hm hm' => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have h_step_25487 : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  obtain ⟨a, ha, aux_sym_10627⟩ := hA M hM d₁ τ hτ L i y hy hζ h_step_45035 F ρ hρ m m' hm hm'
  obtain ⟨⟨c, -, hc⟩, hfin⟩ := hB M hM d₂ τ hτ L i y hy hζ h_step_45035 F ρ hρ m' hm'
  have aux_sym_8036 := hC M hM d₃ τ hτ L i y hy hζ h_step_45035 F ρ hρ m' hm'
  have aux_sym_1515 : ∀ w, m'.intermediateFieldNumberFieldIdealDef w ≠ ⊤ ∧ m'.intermediateFieldNumberFieldIdealDef w ≠ ⊥ := fun w =>
    ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (hc w), aux_sym_8036 w⟩
  have hp : (m'.smul a ha).AuxNs315 := AuxNs1953.aux_lem_22228 h_step_39518 m' a ha hm'
  have h_step_44515 : m.auxDef_5676 (m'.smul a ha) := by
    change m.aux_sym_198 = (m'.smul a ha).aux_sym_198
    rw [h_step_37902, aux_sym_10627]
  have h_step_4221 : ∀ s, m.integralRingHomAlgHomDef s = (m'.smul a ha).integralRingHomAlgHomDef s :=
    hD M hM h_step_25487 τ hτ L i y hy hζ h_step_45035 F ρ hρ m (m'.smul a ha) hp h_step_44515
  rw [AuxNs1953.aux_eq_lem_2152 h_step_48519 m (m'.smul a ha) h_step_44515 h_step_4221,
    AuxNs1953.aux_eq_lem_11310 h_step_53304 m' a ha hfin aux_sym_1515 hm']

end aux_sym_5167.aux_sym_6953
