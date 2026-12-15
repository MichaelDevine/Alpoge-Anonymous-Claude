module
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2394
open Pointwise

theorem matrix_linear_le_lem_2450 (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.CoreArithmeticNs62 K} {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (hH : H ≤ S.artinGaloisDef_1462 P)
    (log_height_le_lem_26 : MatrixLinearNs18 H) {R : ℕ} (hR : R ≠ 0) : H ≤ S.artinGaloisDef_1462 (R • P) := by
  obtain ⟨K₀, P₀, hgen, rfl⟩ := S.core_arithmetic_exists_lem_110 P
  intro s hs
  obtain ⟨s', h_step_hyp_47668, rfl⟩ := log_height_le_lem_26 R hR s hs
  have h_mem_hyp_2656 : s' ∈ S.artinGaloisDef_1462 P₀ := by
    have h := hH h_step_hyp_47668
    rwa [MatrixLinearNs708.artinGaloisDef_1462, S.matrix_linear_eq_lem_944] at h
  obtain ⟨τ, hτ⟩ := MatrixLinearNs708.CoreArithmeticNs18.core_arithmetic_prop_lem_1742 S hgen
  have key : S.G.map S.homogeneous ((τ (.ofAdd ⟨s', h_mem_hyp_2656⟩) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (R • P₀) =
      R • P₀ + S.const K₀ (R • s') := by
    rw [map_nsmul, hτ, nsmul_add, map_nsmul]
  rw [MatrixLinearNs708.artinGaloisDef_1462, AddAction.mem_stabilizer_iff, ← map_nsmul, S.matrix_linear_eq_lem_944,
    ← MatrixLinearNs708.ArtinGaloisNs2250.artin_galois_eq_lem_1690, ← key, S.matrix_linear_eq_lem_944]

end Corollaries.LogCotangent.ArtinGaloisNs2394
