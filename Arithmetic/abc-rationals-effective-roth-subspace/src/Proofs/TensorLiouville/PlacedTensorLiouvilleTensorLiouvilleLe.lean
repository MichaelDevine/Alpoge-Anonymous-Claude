module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1812
import Proofs.MatrixLinear.MatrixLinearSpanNsSpanCardEq486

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
  choose M U mono level using fun p : Finset T × ℕ => MatrixLinearSpanNs.matrix_mono_exists_lem_2 τ p.1 p.2
  let 𝒰 : Ultrafilter (Finset T × ℕ) := Ultrafilter.of atTop
  have final : ∀ p, ∀ᶠ q in (𝒰 : Filter (Finset T × ℕ)), p ≤ q := fun p =>
    Ultrafilter.of_le atTop (eventually_ge_atTop p)
  obtain ⟨N, ψ, -, lim⟩ := ConvexMeasureNs826.tendsto_surj_exists_lem_2 𝒰 (fun p => (M p).toCoreArithmeticNs3730)
    ⟨fun n => {p | n ≤ p.2}, fun n => (final (∅, n)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun p hp => Nat.not_succ_le_self _ (Set.mem_iInter.1 hp (p.2 + 1))⟩
  refine ⟨⟨N, fun l => ψ.app Unit (CoreArithmeticNs170.IsSubmoduleIffPred52 fun p => U p l),
    fun l l' h => ψ.mono (CoreArithmeticNs170.matrix_linear_iff_lem_296.2 fun p => mono p h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← MatrixLinearSpanNs.matrix_linear_eq_of_matrix_lem_1082, ← ψ.matrix_linear_eq_lem_890, MatrixLinearSpanNs.matrix_linear_eq_of_matrix_lem_962, MatrixLinearSpanNs.matrix_mono_exists_lem]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [final (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), ⌈φ⌉₊)] with p hp
  refine (level p φ ((Nat.le_ceil φ).trans (Nat.cast_le.2 hp.2)) v l (hp.1 ?_) fun i => hp.1 ?_).symm <;> simp
end ConvexMeasureNs1812

end PlacedTensorLiouville
