module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs1996ArtinGaloisEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Dual

open MvPolynomial Filter ArtinGaloisNs1996

namespace ArtinGaloisNs1286

theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {σ A : Type} [CommRing A] [Algebra ArtinGaloisStruct462 A] {P : MvPolynomial σ ArtinGaloisStruct462} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    aeval (fun c => a * v c) P = a ^ d * aeval v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hs]
  ring

end ArtinGaloisNs1286

open ArtinGaloisNs1286 in
public theorem artin_galois_eq_lem_1380 : IsCoreArithmeticEqPred836 := by
  intro hP _ g M hM τ hEven hτ
  obtain ⟨-, -, -, -, -, hθ⟩ := hP g M hM τ hEven hτ
  obtain ⟨z, hz'⟩ := (dense_of_mem_residual (artin_galois_eventually_of_diff_matrix_lem (J := Unit) τ fun c => (hθ c).1)).nonempty
  have hz : ArtinGaloisNs2004 M τ z := hz'
  have h0 : matrixDef_362 M τ (z ()) (IsMatrixLinearLtPred38 hM) ≠ 0 := hz.artin_galois_ne_zero_of_matrix_lem (hθ _).2 ()
  let F := IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (ArtinGaloisNs1996.IsDiffMatrixMatrixEventuallyPred hM τ (z ())))
  let x : CoreArithmeticNs3768 g M → F := fun c => ⟨ArtinGaloisNs1996.IsDiffMatrixMatrixEventuallyPred hM τ (z ()) c, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩
  refine ⟨F, inferInstance, inferInstance, x, ?_, ?_, ?_⟩
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  · apply Subtype.ext
    rw [OneMemClass.coe_one]
    exact div_self h0
  · intro P d h_eq_hyp_4996
    have hcoe := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ArtinGaloisStruct462) (f := x) F.val) P
    have h_eq_hyp_4880 : (fun c => F.val (x c)) =
        fun c => (matrixDef_362 M τ (z ()) (IsMatrixLinearLtPred38 hM))⁻¹ * matrixDef_362 M τ (z ()) c := by
      funext c
      exact div_eq_inv_mul _ _
    rw [h_eq_hyp_4880, matrix_linear_eq_of_mvpoly_poly_lem_186 h_eq_hyp_4996] at hcoe
    rw [← map_eq_zero_iff F.val Subtype.val_injective, AlgHom.comp_apply] at *
    rw [show F.val (aeval x P) = _ from hcoe, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero h0)),
      artin_galois_iff_of_mvpoly_poly_lem_50]
    constructor
    · intro h w
      rcases hz (rename (fun c => ((), c)) P) with h' | h'
      · simpa [aeval_rename, Function.comp_def, ArtinGaloisNs1996.matrixDef_36] using h' fun _ => w
      · exact absurd (by simpa [aeval_rename, Function.comp_def, ArtinGaloisNs1996.matrixDef_36] using h) h'
    · intro h
      exact h (z ())

end Arithmetic2.AbelianHeights.Dual
