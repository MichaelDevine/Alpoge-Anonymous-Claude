module

public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem abelian_heights_iff_lem_82 (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (E : WeierstrassCurve ℚ_[p]) : IsModelOf W (C • E) ↔ IsModelOf W E := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D * C, by rw [mul_smul, hD]⟩
  · rintro ⟨D, hD⟩
    exact ⟨D * C⁻¹, by rw [mul_smul, inv_smul_smul, hD]⟩

private theorem abelian_heights_eq_lem_1724 (C : VariableChange ℚ_[p]) (E : WeierstrassCurve ℚ_[p]) :
    oggValues (C • E) = oggValues E := by
  ext f
  simp only [oggValues, Set.mem_ofPred_eq, abelian_heights_iff_lem_82]

private theorem abelian_heights_eq_lem_736 (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    (C • E).baseChange ℚ_[p] = C.baseChange ℚ_[p] • E.baseChange ℚ_[p] :=
  (map_variableChange E C _).symm

theorem prime_eq_lem_282 : IsWittSubspaceEqPred1512 := by
  intro C E
  unfold conductor_2 conductorExponent
  refine finprod_congr fun p => ?_
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [abelian_heights_eq_lem_736, abelian_heights_eq_lem_1724]

end Corollaries.ConductorCount
