module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrixEqPred24
import Proofs.ConvexMeasure.ConvexMeasureNs266CutConvexMeasureEqPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace Full
variable (Z : Full)

theorem convex_measure_eq_of_prime_lem_54 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ConvexMeasureNs1674 ConvexMeasureNs406.CombinatoricsGraphNs34 (Z.Δ ℓ)) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34)
    (hx' : x'.CombinatoricsGraphNs34) (ϑ : ℝ) : Z.Δ ℓ (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = Z.J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) := by
  rcases le_total 0 ϑ with h | h
  · exact ConvexMeasureNs266.convex_measure_eq_lem_3752 Z hℓ R hx hx' h
  rw [ConvexMeasureNs266.convex_measure_eq_lem_5596 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 hx hx',
    ConvexMeasureNs266.convex_measure_eq_lem_5596 Z.model.sum_eq_lem_44.witt_subspace_eq_of_mvpoly_poly_lem_350 hx hx',
    ConvexMeasureNs266.convex_measure_eq_lem_3752 Z hℓ R hx' hx (neg_nonneg.2 h)]
theorem matrix_prime_eq_lem {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ConvexMeasureNs1674 ConvexMeasureNs406.CombinatoricsGraphNs34 (Z.Δ ℓ)) : IsConvexMeasureEqPred138 ConvexMeasureNs406.CombinatoricsGraphNs34 (Z.Δ ℓ) := by
  intro I x x' ϑ hx hx' hc
  refine (Z.convex_measure_eq_of_prime_lem_54 hℓ R hx hx' ϑ).trans ?_
  rw [ConvexMeasureNs266.convex_measure_eq_lem_5966 Z hx hx', Z.rep.convex_measure_eq_lem_724 convex_measure_eq_lem_7592 Z.model hx hx' hc]
theorem convex_measure_eq_of_matrix_prime_lem {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ConvexMeasureNs1674 ConvexMeasureNs406.CombinatoricsGraphNs34 (Z.Δ ℓ)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → ConvexMeasureNs406 CombinatoricsGraphNs16) (b : κ → ℝ) (hx : ∀ i, (x i).CombinatoricsGraphNs34) :
    R.T.artinGaloisDef_56 (R.T.IsAbsExistsPred10 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => R.convex_measure_eq_lem_4730 (x i) (b i))) =
      ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (Z.F (x i)).step (b i)) := by
  have h := ConvexMeasureNs266.convex_measure_eq_lem_4836 Z hℓ R (Z.matrix_prime_eq_lem hℓ R) v hx b
  simp only [ConvexMeasureNs266.convexMeasureDef_820, ConvexMeasureNs266.matrixMatrixDef_286, zero_add] at h
  rwa [convex_measure_eq_of_matrix_lem_132]

end Full

end PlacedTensorLiouville
