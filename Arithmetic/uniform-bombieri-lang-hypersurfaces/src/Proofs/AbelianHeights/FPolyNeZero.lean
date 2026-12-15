import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.ArtinGalois.FFramesFrame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F

open AbelianHeightsNs446 Polynomial

theorem poly_ne_zero_lem_42 : AbelianHeightsNs446.F.ArtinGaloisStruct520 := by
  intro K _ _ W _
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have mvpoly_poly_submodule_exists_lem_6 : (W.twoTorsionPolynomial.toPoly.map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three ha).1 mvpoly_poly_submodule_exists_lem_6
  have hd : W.twoTorsionPolynomial.discr ≠ 0 :=
    W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.2 two_ne_zero)
  obtain ⟨hxy, hxz, hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).1 hd
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ t ∈ ({x, y, z} : Multiset (AlgebraicClosure K)),
      aeval t W.twoTorsionPolynomial.toPoly = 0 := by
    intro t ht
    rw [← h3, Cubic.map_roots, mem_roots'] at ht
    have := ht.2
    rwa [IsRoot.def, eval_map_algebraMap] at this
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (y - x) two_pos
  refine ⟨{ e := ![x, y, z], s := s, root := ?_, inj := ?_, sq := by simpa using hs }⟩
  · intro i
    fin_cases i
    · exact witt_subspace_prop_of_mvpoly_poly_lem_138 x (by simp)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_138 y (by simp)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_138 z (by simp)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all


end AbelianHeightsNs446.F
