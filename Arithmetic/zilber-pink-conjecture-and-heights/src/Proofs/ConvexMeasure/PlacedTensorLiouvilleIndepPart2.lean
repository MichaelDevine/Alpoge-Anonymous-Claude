module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart9

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S → CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T →
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : Data2 M k)
    (hE : ∀ v a, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 Unit ((E.z v).step a)) (h_exp_le_hyp_114 : ∀ v a, CoreArithmeticNs170.ConvexMeasureNs104 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.matrixLinearDef_38.convex_measure_eq_lem_120 p = E.matrixLinearDef_38.convex_measure_eq_lem_120 p ⊞₂ E'.matrixLinearDef_38.convex_measure_eq_lem_120 p := by
  let D : Data2 M k := ⟨E''.g, E''.det, E''.IsMatrixLePred24, E''.z, fun v => E.R v + E'.R v,
    fun v => by rw [hz v]; exact (E.int v).box (E'.int v)⟩
  have hs : CoreArithmeticNs2876.MatrixLinearNs708 𝒰 𝒰' E E' D :=
    { prod := fun _ _ _ _ S T hS hT => h S T hS hT, word := hE, prop_fld_1024 := h_exp_le_hyp_114, g' := hg.1, g'' := hg.2,
      z := hz, R := fun _ => rfl }
  simpa [hs.add hp] using sum_eq_lem_1406 D E'' (.refl _) 0 (fun _ => ⟨1, by simp [D]⟩) (fun _ => by simp [D])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
end ConvexMeasureNs2026
end PlacedTensorLiouville
