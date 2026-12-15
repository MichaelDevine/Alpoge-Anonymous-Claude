import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

theorem ArtinGaloisNs130 : IsMatrixLinearExistsPred6 := by
  intro L K L' K' _ _ _ _ _ _ φ p t t' c y c' y' hφ h
  classical
  have hinj := (algebraMap L' K').injective
  choose h_step_hyp_45810 h_step_hyp_10642 using hφ
  let ψ : L →+* L' :=
    { toFun := h_step_hyp_45810
      map_one' := hinj (by rw [h_step_hyp_10642]; simp)
      map_mul' := fun a b => hinj (by rw [map_mul, h_step_hyp_10642, h_step_hyp_10642, h_step_hyp_10642]; simp)
      map_zero' := hinj (by rw [h_step_hyp_10642]; simp)
      map_add' := fun a b => hinj (by rw [map_add, h_step_hyp_10642, h_step_hyp_10642, h_step_hyp_10642]; simp) }
  let _ : Algebra L L' := ψ.toAlgebra
  let _ : Algebra K K' := φ.toAlgebra
  let _ : Algebra L K' := (φ.comp (algebraMap L K)).toAlgebra
  have _ : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq (fun a => (h_step_hyp_10642 a).symm)
  have _ : SMulCommClass L' K K' := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
  let M := KaehlerDifferential.map L L' K K'
  let G : Ω[K⁄L] [⋀^Fin p]→ₗ[K] ⋀[K']^p Ω[K'⁄L'] :=
    { ((exteriorPower.ιMulti K' p).toMultilinearMap.restrictScalars K).compLinearMap
        (fun _ => M) with
      map_eq_zero_of_eq' := fun v i j core_arithmetic_eq_lem_15176 hij =>
        (exteriorPower.ιMulti K' p).map_eq_zero_of_eq (fun k => M (v k)) (by simp [core_arithmetic_eq_lem_15176]) hij }
  let F := exteriorPower.alternatingMapLinearEquiv G
  have key : ∀ (d : K) (z : Fin p → K),
      F (d • V.SchemeSetting.wedgeD L p z) = φ d • V.SchemeSetting.wedgeD L' p (φ ∘ z) := by
    intro d z
    rw [map_smul]
    simp only [V.SchemeSetting.wedgeD, F, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rw [← algebraMap_smul K']
    refine congrArg (algebraMap K K' d • ·) ?_
    show exteriorPower.ιMulti K' p (fun i => M (KaehlerDifferential.D L K (z i))) = _
    congr 1
    funext i
    exact KaehlerDifferential.map_D L L' K K' (z i)
  have hF : ∀ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K),
      F (sum_eq_lem_32 L c y) = sum_eq_lem_32 L' (φ ∘ c) (fun a => φ ∘ y a) := by
    intro t c y
    simp only [sum_eq_lem_32, map_sum, key]
    rfl
  rw [← hF, ← hF, h]

end Arithmetic2.PolynomialRingsNs1682
