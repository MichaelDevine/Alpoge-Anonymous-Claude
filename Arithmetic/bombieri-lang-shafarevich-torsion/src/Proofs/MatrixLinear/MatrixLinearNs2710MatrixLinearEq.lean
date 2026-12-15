import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.ArtinGalois.MatrixLinearNs2710CoreArithmeticNonempty

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.MatrixLinearNs2710
open MvPolynomial Set
open ArtinGaloisNs3042 (polyIdealPrimeDef)

theorem matrix_linear_eq_lem_128 : UniformPoints2.MvpolyPolyMatrixStruct36 := by
  intro k K _ _ _ _ _ σ _ _ z D polynomial_rings_iff_lem_218 ι _ ξ top _ tg O o m
  classical
  obtain ⟨q, hq⟩ := core_arithmetic_nonempty_lem o m
  have hI : ∀ F ∈ polyIdealPrimeDef k ξ, aeval ξ F = 0 := fun F h => h
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := tg q fun F h => hq F (by rw [hI F h, map_zero]; exact zero_lt_one)
  choose F hF IsArtinGaloisLtPred82 using det_sum_exists_lem (polyIdealPrimeDef k ξ) q (range J) fun w h s => matrix_eq_zero_lem_168 w h (_root_.funext fun a => s _ ⟨a, rfl⟩)
  obtain ⟨d, hd⟩ : ∃ d : MvPolynomial ι k, d = (Matrix.of fun i l : {i // i ∉ range J} => pderiv l.1 (F i)).det := ⟨_, rfl⟩
  have d1 : aeval q d = 1 := by
    rw [hd, AlgHom.map_det, ← Matrix.det_one (n := {i // i ∉ range J})]
    refine congrArg Matrix.det (Matrix.ext fun i l => (IsArtinGaloisLtPred82 i l).trans ?_)
    rw [Matrix.one_apply]
  have v1 : O.valuation (aeval ξ d) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (pm o m d))
    (not_lt.1 fun h => one_ne_zero (d1.symm.trans (hq d h)))
  have galois_mem_lem : ∀ i ∉ range J, ∃ G ∈ polyIdealPrimeDef k ξ, aeval ξ (pderiv i G) = aeval ξ d ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l G) = 0 := fun i n => by
    obtain ⟨G, mG, e⟩ := mvpoly_poly_exists_lem_2 (polyIdealPrimeDef k ξ) hI (fun l : {i // i ∉ range J} => l.1) F hF ⟨i, n⟩
    exact ⟨G, mG, (e ⟨i, n⟩).trans ((if_pos rfl).trans (congrArg _ hd.symm)), fun l n' ne =>
      (e ⟨l, n'⟩).trans (if_neg fun r => ne (congrArg Subtype.val r).symm)⟩
  refine ⟨J, aeval ξ d, ⟨?_, galois_mem_lem⟩, v1, UniformBounds.PolynomialRingsNs554.MatrixLinearNs1734.mvpoly_poly_deriv_eq_lem_264 polynomial_rings_iff_lem_218.2 (mvpoly_poly_matrix_exists_lem_12 polynomial_rings_iff_lem_218.3 top fun δ h i => ?_)⟩
  · rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨d, rfl⟩
  have hr : ∀ l ∈ range J, δ (ξ l) = 0 := by
    rintro _ ⟨a, rfl⟩
    exact h a
  by_cases r : i ∈ range J
  · exact hr i r
  obtain ⟨G, mG, e, e'⟩ := galois_mem_lem i r
  refine matrix_linear_eq_lem_192 δ (hI G mG) i (e.trans_ne fun z => ?_) fun l ne => (em (l ∈ range J)).symm.imp (fun n => e' l n ne) (hr l)
  rw [z, map_zero] at v1
  exact zero_ne_one v1

end UniformPoints2.MatrixLinearNs2710
