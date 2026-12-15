import Proofs.CoreArithmetic.WittSubspaceNs918ArtinGalois1172
import Proofs.CoreArithmetic.CoreArithmeticNs3820MatrixLinearExists
import Proofs.CoreArithmetic.JSumMemIdeal
import Proofs.CoreArithmetic.JMatrixLinearEq
import Proofs.CoreArithmetic.JPolynomialRingsEq
import Proofs.CoreArithmetic.J

set_option autoImplicit false
namespace WittSubspaceNs918.CoreArithmeticNs3820
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3820
theorem coreArithmeticDef_2134 : artinGaloisDef_1172 :=
  ⟨core_arithmetic_eq_lem_3384, core_arithmetic_eq_lem_4802, core_arithmetic_eq_lem_14936, CoreArithmeticNs1846.core_arithmetic_eq_lem_12026 ⟨⟩, CoreArithmeticNs1846.core_arithmetic_eq_lem_4004 ⟨⟩, CoreArithmeticNs1846.core_arithmetic_eq_lem_16212 ⟨⟩, MatrixLinearNs642.MatrixLinearNs1470.matrixLinearDef_1116 CoreArithmeticNs2352.matrix_linear_nonempty_lem_12 CoreArithmeticNs2352.combinatorics_graph_eq_lem_462, o.en, A.matrix_linear_eq_lem_8048 core_arithmetic_eq_lem_4802, ConvexMeasureNs386.surjDef_24 core_arithmetic_eq_lem_3384,
    A.core_arithmetic_eq_lem_2928 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802, core_arithmetic_eq_lem_18998 ⟨⟩, core_arithmetic_eq_lem_20220 ⟨⟩, core_arithmetic_eq_lem_5860 ⟨⟩, core_arithmetic_eq_lem_5408 ⟨⟩, core_arithmetic_eq_lem_4066 ⟨⟩, core_arithmetic_eq_lem_4162 ⟨⟩, core_arithmetic_eq_lem_5666 ⟨⟩, core_arithmetic_eq_lem_19792 ⟨⟩, core_arithmetic_eq_lem_19066 ⟨⟩, core_arithmetic_eq_lem_16426 ⟨⟩, core_arithmetic_eq_lem_2702 ⟨⟩,
    core_arithmetic_eq_lem_16782 ⟨⟩, core_arithmetic_eq_lem_6248 ⟨⟩, core_arithmetic_eq_lem_10436 ⟨⟩, core_arithmetic_eq_lem_10956 ⟨⟩, core_arithmetic_eq_lem_11936 ⟨⟩, core_arithmetic_eq_lem_16602 ⟨⟩, core_arithmetic_eq_lem_17234 ⟨⟩, core_arithmetic_eq_lem_19612 ⟨⟩, core_arithmetic_eq_lem_10918 ⟨⟩, core_arithmetic_eq_lem_5534 ⟨⟩, core_arithmetic_eq_lem_17000 ⟨⟩, core_arithmetic_eq_lem_9232 ⟨⟩,
    core_arithmetic_eq_lem_24802 ⟨⟩, core_arithmetic_eq_lem_11352 ⟨⟩⟩
theorem abs_exists_lem {k : ℕ} (hk : 6 ≤ k) : SchemesCurvesNs450 k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have f := ArtinGaloisNs298.J.core_arithmetic_eq_lem_24 (n := n) (by omega)
  exact WittSubspaceNs918.abs_exists_lem coreArithmeticDef_2134 ⟨f.good, f.matrix_linear_eq_zero_lem_420, f.pair, f.as⟩ (matrixLinearDef_8 OptimalSubvarieties.MatrixLinearNs1428.polynomial_rings_eq_lem_4394 (CoreArithmeticNs1846.core_arithmetic_eq_lem_8738 ⟨⟩) f.good)
theorem polynomial_rings_eq_lem_7266 {k : ℕ} (hk : 7 ≤ k) : MatrixLinearNs2076 k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact WittSubspaceNs918.polynomial_rings_eq_lem_7266 coreArithmeticDef_2134 (abs_exists_lem (by omega)) (abs_exists_lem (by omega))
theorem linear_recurrence_eq_zero_of_submodule_matrix_lem_2 {k : ℕ} (hk : 8 ≤ k) (S : WittSubspaceNs1120) (e : IsPolynomialRingsEqPred S) : IsArtinGaloisExistsPred366 k S ∧ CoreArithmeticNs1604 k S :=
  WittSubspaceNs918.linear_recurrence_eq_zero_of_submodule_matrix_lem_2 coreArithmeticDef_2134 hk (abs_exists_lem (by omega)) (ArtinGaloisNs298.J.sum_mem_of_ideal_lem_10 ArtinGaloisNs298.J.matrix_linear_eq_lem_6262 ArtinGaloisNs298.J.core_arithmetic_eq_lem_14142) (ArtinGaloisNs298.J.hb ArtinGaloisNs298.J.core_arithmetic_eq_lem_14142)
    (fun _ _ l => ArtinGaloisNs298.L.abelian_heights_eq_lem_2642 (CoreArithmeticNs1846.core_arithmetic_eq_lem_5518 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_8358 ⟨⟩) ArtinGaloisNs298.J.core_arithmetic_le_lem_4776 (l.mono (by omega) le_rfl)) S
    (core_arithmetic_eq_lem_21088 ⟨⟩ S e) (core_arithmetic_eq_lem_13720 ⟨⟩ S) (core_arithmetic_eq_lem_24558 ⟨⟩ S e) (o.artinGaloisDef_132 S e)
end WittSubspaceNs918.CoreArithmeticNs3820
