module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1812
import Proofs.MatrixLinear.MatrixLinearSpanNsSpanMatrixLinearIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace ConvexMeasureNs1812
variable {T : Type} [Preorder T] (τ : ConvexMeasureNs1812 T)

theorem tensor_liouville_le_of_matrix_lem_6 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l :=
  MatrixLinearSpanNs.tensor_liouville_le_of_matrix_lem_6 τ φ v l

theorem tensor_liouville_eq_lem_928 : Nonempty τ.CoreArithmeticNs866 := by
  classical
  choose M U mono val using fun i : Finset T × ℝ => MatrixLinearSpanNs.matrix_mono_exists_lem_2 τ i.1 i.2
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset T × ℝ))
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ a, ∀ᶠ i in (𝒰 : Filter (Finset T × ℝ)), a ≤ i := fun a =>
    Ultrafilter.of_le _ (eventually_ge_atTop a)
  obtain ⟨N, ψ, -, lim⟩ := ConvexMeasureNs826.tendsto_surj_exists_lem_2 𝒰 (fun i => (M i).toCoreArithmeticNs3730)
    ⟨fun k : ℕ => {i | (k : ℝ) ≤ i.2}, fun k => (matrix_linear_mem_of_mvpoly_poly_lem_134 (∅, k)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun i hi => (exists_nat_gt i.2).elim fun k hk =>
        absurd (Set.mem_iInter.1 hi k) (not_le.2 hk)⟩
  refine ⟨⟨N, fun t => ψ.app Unit (CoreArithmeticNs170.IsSubmoduleIffPred52 fun i => U i t),
    fun a b h => ψ.mono (CoreArithmeticNs170.matrix_linear_iff_lem_296.2 fun i => mono i h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← MatrixLinearSpanNs.matrix_linear_eq_of_matrix_lem_1082 ψ v (fun k => CoreArithmeticNs170.IsSubmoduleIffPred52 fun i => U i (l k)), MatrixLinearSpanNs.matrix_linear_eq_of_matrix_lem_962, ← ψ.matrix_linear_eq_lem_890,
    MatrixLinearSpanNs.matrix_mono_exists_lem]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  refine (matrix_linear_mem_of_mvpoly_poly_lem_134 (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), φ)).mono fun i h => ?_
  have hs : _ ⊆ i.1 := h.1
  refine (val i φ h.2 v l (hs (Finset.mem_insert_self _ _)) fun k => hs ?_).symm
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem l (Finset.mem_univ k))
end ConvexMeasureNs1812

end PlacedTensorLiouville
