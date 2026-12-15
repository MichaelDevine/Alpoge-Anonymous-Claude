import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs1226
open ArtinGaloisNs1868.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

theorem core_arithmetic_le_lem_14 {D : CoreArithmeticNs1746 k F} (hD : 2 * (genus k F : ℤ) - 1 ≤ D.degree) :
    (tensorLiouvilleDef_12 D : ℤ) + genus k F = D.degree + 1 := by
  obtain ⟨ω, W, hW⟩ := artin_galois_mem_lem_860 (k := k) (F := F)
  have c := hW.abelianHeightsDef_12
  obtain ⟨t, ht, -⟩ := CoreArithmeticNs2252.ex (k := k) (F := F)
  have d := c.deg_ne_lem.1
  have z : tensorLiouvilleDef_12 (W - D) = 0 := by
    have : (W - D).degree < 0 := by simp; omega
    rw [tensorLiouvilleDef_12, (MatrixLinearNs398.ConvexMeasureNs1422.mk ht).matrix_linear_eq_of_deg_lem_10 this]
    simp
  have := c D
  rw [z] at this
  simpa using this

theorem approx {D E : CoreArithmeticNs1746 k F} (hE : E ≤ D) (h : 2 * (genus k F : ℤ) - 1 ≤ E.degree) {α : CoreArithmeticNs226 k F → F}
    (hα : α ∈ MatrixLinearNs2008 D) : ∃ x ∈ matrixDef_200 D, (α - fun _ => x) ∈ MatrixLinearNs2008 E := by
  have top := artin_galois_le_of_deg_lem_2 (core_arithmetic_le_lem_14 h)
  have m : (⟨α, D, hα⟩ : submoduleDef_132 k F) ∈ IsSubmoduleIffPred36 E := top ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ := submodule_exists_lem_2.1 m
  refine ⟨f, ?_, hf⟩
  change (fun _ => f) ∈ MatrixLinearNs2008 D
  have e : (fun _ => f) = α - (α - fun _ => f) := by abel
  rw [e]
  exact sub_mem hα (artin_galois_le_lem_3802 hE hf)

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs1226

namespace Arithmetic2.CoreArithmeticNs50

theorem matrix_linear_eq_lem_13204 (_h : CoreArithmeticStruct452) : ConvexMeasureNs280 := by
  intro K L _ _ _ _ _ _
  exact ⟨fun D hD => MatrixLinearNs1226.core_arithmetic_le_lem_14 hD, fun D E hE h α hα => MatrixLinearNs1226.approx hE h hα⟩

end Arithmetic2.CoreArithmeticNs50
