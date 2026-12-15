module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs2850
open Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs2408 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
theorem artin_galois_le_lem_3804 [Algebra ArtinGaloisStruct462 ℂ] {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ} {v : Valuation F ℝ≥0}
    {T : Fin g → F} (hT : IsFrame v T) (a : F →ₐ[ArtinGaloisStruct462] ℂ) (w : Valuation ℂ ℝ≥0) (hw : ∀ y, w (a y) = v y)
    (D : Derivation ArtinGaloisStruct462 ℂ ℂ) (hD : ∀ j, w (D (a (T j))) ≤ 1) (y : F) (hy : v y ≤ 1) : w (D (a y)) ≤ 1 := by
  let _ : Algebra F ℂ := a.toRingHom.toAlgebra
  have supp_deg_mem_lem : ∀ (x : F) (z : ℂ), x • z = a x * z := fun x z => Algebra.smul_def x z
  have _ : IsScalarTower ArtinGaloisStruct462 F ℂ := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let D' : Derivation ArtinGaloisStruct462 F ℂ := Derivation.mk' (D.toLinearMap ∘ₗ a.toLinearMap) fun x z => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, supp_deg_mem_lem]
    exact D.leibniz (a x) (a z)
  obtain ⟨c, hc, h_step_hyp_13630⟩ := hT.span y hy
  have key : D (a y) = ∑ i, a (c i) * D (a (T i)) := by
    have h1 := congrArg D'.liftKaehlerDifferential h_step_hyp_13630
    simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul, supp_deg_mem_lem] at h1
    exact h1
  rw [key]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, hw]
  exact mul_le_one' (hc i) (hD i)

end Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs2850
