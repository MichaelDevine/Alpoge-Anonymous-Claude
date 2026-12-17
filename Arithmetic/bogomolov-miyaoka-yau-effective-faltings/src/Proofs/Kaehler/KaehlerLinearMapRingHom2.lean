import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

theorem AuxNs561 : auxDef_181 := by
  intro L K L' K' _ _ _ _ _ _ φ p t t' c y c' y' hφ h
  classical
  have hinj := (algebraMap L' K').injective
  choose h_step_40457 h_step_9358 using hφ
  let ψ : L →+* L' :=
    { toFun := h_step_40457
      map_one' := hinj (by rw [h_step_9358]; simp)
      map_mul' := fun a b => hinj (by rw [map_mul, h_step_9358, h_step_9358, h_step_9358]; simp)
      map_zero' := hinj (by rw [h_step_9358]; simp)
      map_add' := fun a b => hinj (by rw [map_add, h_step_9358, h_step_9358, h_step_9358]; simp) }
  let _ : Algebra L L' := ψ.toAlgebra
  let _ : Algebra K K' := φ.toAlgebra
  let _ : Algebra L K' := (φ.comp (algebraMap L K)).toAlgebra
  have _ : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq (fun a => (h_step_9358 a).symm)
  have _ : SMulCommClass L' K K' := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
  let M := KaehlerDifferential.map L L' K K'
  let G : Ω[K⁄L] [⋀^Fin p]→ₗ[K] ⋀[K']^p Ω[K'⁄L'] :=
    { ((exteriorPower.ιMulti K' p).toMultilinearMap.restrictScalars K).compLinearMap
        (fun _ => M) with
      map_eq_zero_of_eq' := fun v i j aux_sym_6589 hij =>
        (exteriorPower.ιMulti K' p).map_eq_zero_of_eq (fun k => M (v k)) (by simp [aux_sym_6589]) hij }
  let F := exteriorPower.alternatingMapLinearEquiv G
  have key : ∀ (d : K) (z : Fin p → K),
      F (d • V.aux_sym_956.wedgeD_2 L p z) = φ d • V.aux_sym_956.wedgeD_2 L' p (φ ∘ z) := by
    intro d z
    rw [map_smul]
    simp only [V.aux_sym_956.wedgeD_2, F, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rw [← algebraMap_smul K']
    refine congrArg (algebraMap K K' d • ·) ?_
    show exteriorPower.ιMulti K' p (fun i => M (KaehlerDifferential.D L K (z i))) = _
    congr 1
    funext i
    exact KaehlerDifferential.map_D L L' K K' (z i)
  have hF : ∀ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K),
      F (aux_sym_198 L c y) = aux_sym_198 L' (φ ∘ c) (fun a => φ ∘ y a) := by
    intro t c y
    simp only [aux_sym_198, map_sum, key]
    rfl
  rw [← hF, ← hF, h]

end aux_sym_5167.AuxNs4944
