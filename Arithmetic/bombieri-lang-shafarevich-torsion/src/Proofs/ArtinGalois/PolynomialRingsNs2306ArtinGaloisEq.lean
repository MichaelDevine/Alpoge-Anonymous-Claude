import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.PolynomialRings.PolynomialRingsNs2306Gen

set_option autoImplicit false
namespace UniformPoints2.PolynomialRingsNs2306
open MvPolynomial Set
theorem artin_galois_eq_lem_8362 (artin_galois_exists_lem_140 : UniformPoints2.ArtinGaloisStruct370) (has_deriv_deriv_eq_lem_10 : UniformPoints2.IsPolynomialRingsEqPred730) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.IsMvpolyPolyIrredExistsPred2 := by
  intro n P ir
  obtain ⟨K, _, _, z, h, t⟩ := gen ir.prime
  obtain ⟨s, hs⟩ := matrix_linear_eq_of_mvpoly_poly_lem ir.prime h t
  have fg : (⊤ : IntermediateField ℂ K).FG := t ▸ IntermediateField.fg_adjoin_of_finite (finite_range z)
  obtain ⟨M, x, wittSubspaceDef_382, t', hx⟩ := artin_galois_exists_lem_140 ℂ K n s hs fg
  obtain ⟨D, polynomial_rings_iff_lem_218, -⟩ := (matrixLinearDef_1116 ℂ K fg (Fin n) s hs).1
  have tg := fun c => has_deriv_deriv_eq_lem_10 ℂ K fg (Fin n) s D polynomial_rings_iff_lem_218 (Fin (M + 1)) _ (linear_recurrence_le_lem wittSubspaceDef_382 t' (hx c).1) (hx c).2
  obtain ⟨A, g, f, h1, h2⟩ := matrix_linear_prop_of_matrix_lem ir.prime h t wittSubspaceDef_382 t' fun c => (hx c).1
  obtain ⟨matrix_linear_eq_lem_4104, hb⟩ := IsWittSubspaceLtPred2 fun c => ArtinGaloisNs3042.polyIdealPrimeDef ℂ fun i => x i / x c
  obtain ⟨mvpoly_poly_eq_lem_1986, d1⟩ := Finite.exists_le fun i => (A i).totalDegree
  obtain ⟨polynomial_rings_eq_lem_4406, d2⟩ := Finite.exists_le fun o : Option (Fin (n + 1)) => (o.elim g f).totalDegree
  obtain ⟨F, polynomial_rings_eq_lem_3844, hF⟩ := hb (M + matrix_linear_eq_lem_4104 + mvpoly_poly_eq_lem_1986 + polynomial_rings_eq_lem_4406) (by omega)
  refine ⟨M + matrix_linear_eq_lem_4104 + mvpoly_poly_eq_lem_1986 + polynomial_rings_eq_lem_4406, M, by omega, A, fun o => o.elim g f, F, fun i => (d1 i).trans (by omega), fun o => (d2 o).trans (by omega), polynomial_rings_eq_lem_3844, h1,
    fun w q k => (h2 w 0 q k.1 k.2.1 k.2.2).1 rfl, fun w c q k l => (h2 w c q k.1 k.2.1 k.2.2).2 _ ((hF c).le (Ideal.subset_span ⟨l, rfl⟩)), fun c q k => ?_⟩
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := tg c q fun G hG => (tensorLiouvilleDef_46 k G ((hF c).ge hG)).1
  exact ⟨J, fun w hw => matrix_eq_zero_lem_168 w fun G hG => (tensorLiouvilleDef_46 k G ((hF c).ge hG)).2 w hw⟩
end UniformPoints2.PolynomialRingsNs2306
