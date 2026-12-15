module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart13

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain MvPolynomial

namespace AbelianHeightsNs168

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma polynomial_rings_eq_lem_5434 (hF : IsPolynomialRingsEqPred276) (m m' : AbelianHeightsNs168 L K g)
    (h_step_hyp_50286 : m.PolynomialRingsStruct188 m') : m.PrimeSpectrumInjPrimeSpectrumStruct = m'.PrimeSpectrumInjPrimeSpectrumStruct := by
  funext w
  unfold AbelianHeightsNs168.PrimeSpectrumInjPrimeSpectrumStruct AbelianHeightsNs168.primeSpectrumDef_46
  simp only [hF g L K m m' h_step_hyp_50286]

private lemma polynomial_rings_eq_lem_856 (hF : IsPolynomialRingsEqPred276) (m m' : AbelianHeightsNs168 L K g)
    (h_step_hyp_50286 : m.PolynomialRingsStruct188 m') (h_mem_hyp_368 : ∀ s, m.IsCoeffNormSumEqPred s = m'.IsCoeffNormSumEqPred s) :
    m.mvpolyPolyIdealDef_80 = m'.mvpolyPolyIdealDef_80 := by
  unfold mvpolyPolyIdealDef_80 AbelianHeightsNs168.primeSpectrumSumDef
  simp only [polynomial_rings_eq_lem_5434 hF m m' h_step_hyp_50286, h_mem_hyp_368]

omit [NumberField L] in
private lemma polynomial_rings_prop_lem_1358 (hS : IsNormNeZeroPred18) (m : AbelianHeightsNs168 L K g) (c : L) (hc : c ≠ 0)
    (hm : m.Regular2) : (m.smul c hc).Regular2 := by
  intro s
  rw [hS g L K m c hc s]
  obtain ⟨h₀, h₁⟩ := hm s
  have mvpoly_poly_supp_mem_lem_114 : s c ≠ 0 := (map_ne_zero s).2 hc
  have hn : (‖s c‖₊ : ENNReal) ≠ 0 := by simpa using mvpoly_poly_supp_mem_lem_114
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 hn) h₀.ne', ENNReal.mul_lt_top ?_ h₁⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

end AbelianHeightsNs168

theorem polynomial_rings_eq_lem_6792 : IsArtinGaloisEqPred1592 := by
  intro h_eq_hyp_8652 h_step_hyp_44400 h_step_hyp_33476 h_step_hyp_60222 h_step_hyp_6240 h_step_hyp_42910 h_step_hyp_54796 h_step_hyp_44766 g
  obtain ⟨M₁, hM₁, hA⟩ := h_eq_hyp_8652 g
  obtain ⟨M₂, hM₂, hB⟩ := h_step_hyp_44400 g
  obtain ⟨M₃, h_eq_hyp_1848, hC⟩ := h_step_hyp_33476 g
  obtain ⟨M₄, h_eq_hyp_1144, hD⟩ := h_step_hyp_6240 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hρ m m' hm hm' => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have h_step_hyp_28846 : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  obtain ⟨a, ha, matrix_linear_mem_lem_2736⟩ := hA M hM d₁ τ hτ L i y hy hζ h_step_hyp_50860 F ρ hρ m m' hm hm'
  obtain ⟨⟨c, -, hc⟩, hfin⟩ := hB M hM d₂ τ hτ L i y hy hζ h_step_hyp_50860 F ρ hρ m' hm'
  have coeff_ne_zero_of_val_lem := hC M hM d₃ τ hτ L i y hy hζ h_step_hyp_50860 F ρ hρ m' hm'
  have zmodDef_48 : ∀ w, m'.PrimeSpectrumInjPrimeSpectrumStruct w ≠ ⊤ ∧ m'.PrimeSpectrumInjPrimeSpectrumStruct w ≠ ⊥ := fun w =>
    ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (hc w), coeff_ne_zero_of_val_lem w⟩
  have hp : (m'.smul a ha).Regular2 := AbelianHeightsNs168.polynomial_rings_prop_lem_1358 h_step_hyp_44766 m' a ha hm'
  have h_step_hyp_50286 : m.PolynomialRingsStruct188 (m'.smul a ha) := by
    change m.sum_eq_lem_32 = (m'.smul a ha).sum_eq_lem_32
    rw [h_step_hyp_42910, matrix_linear_mem_lem_2736]
  have h_mem_hyp_368 : ∀ s, m.IsCoeffNormSumEqPred s = (m'.smul a ha).IsCoeffNormSumEqPred s :=
    hD M hM h_step_hyp_28846 τ hτ L i y hy hζ h_step_hyp_50860 F ρ hρ m (m'.smul a ha) hp h_step_hyp_50286
  rw [AbelianHeightsNs168.polynomial_rings_eq_lem_856 h_step_hyp_54796 m (m'.smul a ha) h_step_hyp_50286 h_mem_hyp_368,
    AbelianHeightsNs168.polynomial_rings_eq_of_supp_lem_8 h_step_hyp_60222 m' a ha hfin zmodDef_48 hm']

end Arithmetic2.AbelianHeights
