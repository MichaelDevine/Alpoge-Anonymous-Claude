import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.MatrixLinear.MatrixLinearNs794TensorPower
import Proofs.MatrixLinear.PolynomialRingsNs86PolyCoeffSumMem
import Proofs.MatrixLinear.PolynomialRingsNs86SubmoduleProd2
import Proofs.PolynomialRings.PolynomialRingsNs86PolynomialRingsNs2098
set_option autoImplicit false
open MvPolynomial Arithmetic2.PolynomialRingsNs86 in
theorem CanonicalHeights.P.matrixCoeffSumDef (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) : CanonicalHeights.MvpolyPolyIdealStruct58 := by
  intro ι _ R S hι hS hz
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι CanonicalHeights.Q) S).1 (IsNoetherian.noetherian _)
  choose h d e using fun i => polynomial_rings_eq_lem_7446 matrix_linear_eq_lem_1614 abelianHeightsDef_650 CanonicalHeights.Q ι (Option s) (R + 1) (fun o => o.elim (X i - 1) Subtype.val) (by
      rintro (_ | P)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (totalDegree_one.trans_le (by omega)))
      · obtain ⟨e, l, p⟩ := hS _ (s1 P.2)
        exact p.totalDegree_le.trans (by omega)) fun y => by_contra fun z => by
      obtain ⟨x, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := CanonicalHeights.Q) (K := AlgebraicClosure CanonicalHeights.Q)).2.comp_left y
      simp only [aeval_algebraMap_apply, map_ne_zero, not_exists, not_not] at z
      have := z none
      rw [hz x fun P a => (Submodule.span_le (p := RingHom.ker (eval x))).2 (fun Q c => z (some ⟨Q, c⟩)) (s2.le (Submodule.subset_span a))] at this
      simp at this
  refine ⟨_, (CanonicalHeights.P.MatrixLinearNs794.abelian_heights_le_lem_14 hι (show R + 5 ≤ R + 65536 by omega)).trans (core_arithmetic_eq_lem_17394.2.2.1 0 R _ (core_arithmetic_eq_lem_17394.2.1 0 R)),
    CanonicalHeights.P.MatrixLinearNs794.all fun i => CanonicalHeights.P.MatrixLinearNs794.tensorPower (fun P m => (hS P m).imp fun _ q => q.2) (d i none) ?_⟩
  have := e i
  rw [Fintype.sum_option] at this
  exact (sub_eq_of_eq_add' this.symm).symm.subst (motive := (· ∈ Ideal.span S)) (Ideal.sum_mem _ fun P _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (s1 P.2)))
