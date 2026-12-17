module

public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem iff_of_weierstrass_lem_4 (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (E : WeierstrassCurve ℚ_[p]) : IsModelOfInternal W (C • E) ↔ IsModelOfInternal W E := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D * C, by rw [mul_smul, hD]⟩
  · rintro ⟨D, hD⟩
    exact ⟨D * C⁻¹, by rw [mul_smul, inv_smul_smul, hD]⟩

private theorem eq_of_weierstrass_lem_54 (C : VariableChange ℚ_[p]) (E : WeierstrassCurve ℚ_[p]) :
    oggValues_2 (C • E) = oggValues_2 E := by
  ext f
  simp only [oggValues_2, Set.mem_ofPred_eq, iff_of_weierstrass_lem_4]

private theorem eq_of_weierstrass_lem_22 (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    (C • E).baseChange ℚ_[p] = C.baseChange ℚ_[p] • E.baseChange ℚ_[p] :=
  (map_variableChange E C _).symm

theorem aux_lem_32822 : weierstrassDef_72 := by
  intro C E
  unfold aux_decl_261 conductorExponentInternal
  refine finprod_congr fun p => ?_
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [eq_of_weierstrass_lem_22, eq_of_weierstrass_lem_54]

end AuxNs3019.AuxNs531
