import Proofs.Measure.MeasureZmodExp4

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_384
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E

def auxDef_6865 (g : aux_sym_4202) : aux_sym_1797 ≃ᵐ aux_sym_1797 where
  toEquiv := g.1.symm
  measurable_toFun := measurable_lem_42 g⁻¹
  measurable_invFun := measurable_lem_42 g

theorem aux_lem_22990 : auxDef_1571 := by
  intro σ _ Z Z' π g _ _ h
  have hP : aux_sym_7730.map (auxDef_6865 g) = aux_sym_7730 := aux_eq_lem_6480 g⁻¹
  have hs : {ω | ∃ α, auxDef_1178 g Z α ω ≠ auxDef_1178 g Z' α ω} =
      (auxDef_6865 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : aux_sym_7730.real ((auxDef_6865 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) =
      aux_sym_7730.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (auxDef_6865 g).map_apply, hP]
  unfold aux_sym_10349 aux_sym_297 at h ⊢
  rw [hs, he]
  exact h

end aux_sym_5167.E.aux_sym_384
