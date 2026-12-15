import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284
import Proofs.PolynomialRings.ArtinGaloisNs1422PolynomialRingsEq
import Proofs.MatrixLinear.ArtinGaloisNs1422CoeffEqMvpoly
import Proofs.PolynomialRings.ArtinGaloisNs1422LinearRecurrenceEq
import Proofs.PolynomialRings.ArtinGaloisNs1422SumEqMatrix
import Proofs.MatrixLinear.ArtinGaloisNs1422MatrixLinearExists
import Proofs.PolynomialRings.ArtinGaloisNs1422PolyEqMvpoly
import Proofs.CombinatoricsGraph.ArtinGaloisNs1422DetSumMvpoly
import Proofs.PolynomialRings.ArtinGaloisNs1422PolynomialRingsEqPart2
import Proofs.PolynomialRings.ArtinGaloisNs1422MvpolyPoly320
import Proofs.MatrixLinear.ArtinGaloisNs1422DegEq4
import Proofs.CombinatoricsGraph.ArtinGaloisNs1422CombinatoricsGraphEq

namespace Arithmetic2.AbelianHeightsStateNs

open MvPolynomial ArtinGaloisNs1422

private def wittSubspaceDef_864 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | q + 1, m => wittSubspaceDef_864 q (m ^ 2) + m - 1

private theorem abs_lt_lem_350 : ∀ q m, 0 < m → 0 < wittSubspaceDef_864 q m
  | 0, _, _ => Nat.one_pos
  | q + 1, m, hm => by
    have := abs_lt_lem_350 q (m ^ 2) (pow_pos hm 2)
    simp only [wittSubspaceDef_864]
    omega

private theorem abs_le_lem_2250 : ∀ q m, 0 < m → wittSubspaceDef_864 q m ≤ q * m ^ 2 ^ q + 1
  | 0, _, _ => by simp [wittSubspaceDef_864]
  | q + 1, m, hm => by
    have ih := abs_le_lem_2250 q (m ^ 2) (pow_pos hm 2)
    have deriv_coeff_nat_deg_le_lem_6 : (m ^ 2) ^ 2 ^ q = m ^ 2 ^ (q + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    have hle : m ≤ m ^ 2 ^ (q + 1) := Nat.le_self_pow (pow_ne_zero _ two_ne_zero) m
    rw [deriv_coeff_nat_deg_le_lem_6] at ih
    simp only [wittSubspaceDef_864]
    rw [add_mul, one_mul]
    omega

private theorem polynomial_rings_prop_of_abs_lem_40 : ∀ q m, 0 < m → MvpolyPolyIdealStruct174 q m (wittSubspaceDef_864 q m)
  | 0, m, _ => ideal_eq_lem_388 m
  | q + 1, m, hm =>
    polynomial_rings_eq_lem_4540 polynomial_rings_eq_lem_620 q m _
      (combinatorics_graph_eq_lem_5692 polynomial_rings_eq_lem_3756 polynomial_rings_eq_lem_498 combinatorics_graph_eq_lem_750 mvpoly_poly_eq_lem_1342 polynomial_rings_eq_lem_3772 matrix_linear_eq_lem_13788 q m _ hm
        (abs_lt_lem_350 q (m ^ 2) (pow_pos hm 2)) (polynomial_rings_prop_of_abs_lem_40 q (m ^ 2) (pow_pos hm 2)))

theorem core_arithmetic_eq_lem_5504 : IsMvpolyPolyIdealEqZeroPred := by
  intro q m ι K _ _ _ f hf hz g hg
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases q with
    | zero => exact ideal_eq_lem_388 0 ι K f hf hz g (by simpa [IsFinrankNeZeroPred] using hg)
    | succ q => exact coeff_eq_lem_596 q _ ι K f hf hz g hg
  · exact polynomial_rings_eq_lem_3756 K q (wittSubspaceDef_864 q m) (IsFinrankNeZeroPred q m) _ (abs_le_lem_2250 q m hm)
      (fun g' hg' => polynomial_rings_prop_of_abs_lem_40 q m hm ι K f hf hz g' hg') g hg

end Arithmetic2.AbelianHeightsStateNs
