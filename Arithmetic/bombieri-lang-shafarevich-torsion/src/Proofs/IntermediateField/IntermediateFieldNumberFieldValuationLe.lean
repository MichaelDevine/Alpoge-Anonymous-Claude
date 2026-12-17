module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs6183
open aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4104 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
theorem le_of_valuation_derivation_lem_432 [Algebra aux_sym_7787 ℂ] {F : Type} [Field F] [Algebra aux_sym_7787 F] {g : ℕ} {v : Valuation F ℝ≥0}
    {T : Fin g → F} (hT : AuxNs564 v T) (a : F →ₐ[aux_sym_7787] ℂ) (w : Valuation ℂ ℝ≥0) (hw : ∀ y, w (a y) = v y)
    (D : Derivation aux_sym_7787 ℂ ℂ) (hD : ∀ j, w (D (a (T j))) ≤ 1) (y : F) (hy : v y ≤ 1) : w (D (a y)) ≤ 1 := by
  let _ : Algebra F ℂ := a.toRingHom.toAlgebra
  have aux_sym_2955 : ∀ (x : F) (z : ℂ), x • z = a x * z := fun x z => Algebra.smul_def x z
  have _ : IsScalarTower aux_sym_7787 F ℂ := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let D' : Derivation aux_sym_7787 F ℂ := Derivation.mk' (D.toLinearMap ∘ₗ a.toLinearMap) fun x z => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, aux_sym_2955]
    exact D.leibniz (a x) (a z)
  obtain ⟨c, hc, h_step_12033⟩ := hT.span y hy
  have key : D (a y) = ∑ i, a (c i) * D (a (T i)) := by
    have h1 := congrArg D'.liftKaehlerDifferential h_step_12033
    simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul, aux_sym_2955] at h1
    exact h1
  rw [key]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, hw]
  exact mul_le_one' (hc i) (hD i)

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs6183
