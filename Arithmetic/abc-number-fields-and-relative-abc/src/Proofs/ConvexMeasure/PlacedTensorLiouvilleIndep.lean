module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart2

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
  let D : Data2 M k :=
    { E'' with R := fun v => E.R v + E'.R v, int := fun v => hz v ▸ (E.int v).box (E'.int v) }
  have ranges : E''.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.matrixLinearDef_38.convex_measure_eq_lem_120 p := by
    simpa [FilteredRingGrading.convex_measure_eq_lem_2798] using sum_eq_lem_1406 D E'' (.refl _) 0 (fun v => ⟨1, (one_smul K _).symm⟩)
      (fun v => by simp [D, FilteredRingGrading.convex_measure_eq_lem_2798]) (by simp) p 1 one_ne_zero
  exact ranges.trans (CoreArithmeticNs2876.MatrixLinearNs708.add (D := E) (D' := E') (D'' := D) ⟨@h, hE, h_exp_le_hyp_114, hg.1, hg.2, hz, fun _ => rfl⟩ hp)
end ConvexMeasureNs2026
end PlacedTensorLiouville
