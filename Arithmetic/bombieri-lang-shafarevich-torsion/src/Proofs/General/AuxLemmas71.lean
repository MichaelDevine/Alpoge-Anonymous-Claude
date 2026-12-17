import Proofs.NumberField.NumberFieldMvpolyMatrix50
import Proofs.Measure.MeasureIntermediateFieldMvpolyIff

namespace AuxNs4304

theorem aux_lem_16984 : auxDef_2219 := by
  intro g M hM hd
  have hL : aux_sym_5756 g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M := (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := aux_exists_lem_577 hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨aux_lem_29294 hM.ne' hd, fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact aux_lem_1235 hM h hρ (aux_lem_29294 hM.ne' hd τ h L i y hy hζ).1 (of_ring_hom_complex_lem_54 hM
    (even_iff_two_dvd.2 (.trans (by decide) h₄)) (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

end AuxNs4304
