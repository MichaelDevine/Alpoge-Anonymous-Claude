import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticExists
import Proofs.PolynomialRings.CoreArithmeticNs3214PolynomialRingsExists
import Proofs.PolynomialRings.PolynomialRingsNs2202PolynomialRingsEq
set_option autoImplicit false

open MvPolynomial Filter Topology SmoothHypersurfaces
open Matrix hiding vec

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs1394
variable {N : ℕ} {J : Type} {G : J → MatrixLinearNs2040 N} {x : E N}

theorem mvpoly_poly_tot_deg_le_lem_20 (x z : E N) : trace (matrix_linear_iff_of_submodule_lem_24 x * matrix_linear_iff_of_submodule_lem_24 z) = tensorLiouvilleDef_126 z x * tensorLiouvilleDef_126 x z / (tensorLiouvilleDef_126 x x * tensorLiouvilleDef_126 z z) := by
  show ∑ i, ∑ j, x i * star (x j) / tensorLiouvilleDef_126 x x * (z j * star (z i) / tensorLiouvilleDef_126 z z) =
    (∑ i, star (z i) * x i) * (∑ j, star (x j) * z j) / _
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem submodule_abs_le_of_matrix_lem (h : ∀ j, eval x (G j) = 0) {w : E N} (hw : derivSumDef_2 G x w = 0) {f : MatrixLinearNs2040 N} (hf : f ∈ gen G) :
    eval x f = 0 ∧ ∑ i, eval x (pderiv i f) * w i = 0 := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨j, rfl⟩ := m
    exact ⟨h j, congrFun hw j⟩
  | zero => simp
  | add f g _ _ a b =>
    refine ⟨by rw [map_add, a.1, b.1, add_zero], ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib, a.2, b.2, add_zero]
  | smul g f _ a =>
    refine ⟨by rw [smul_eq_mul, map_mul, a.1, mul_zero], ?_⟩
    simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum,
      a.2, mul_zero]

theorem deriv_eq_zero_of_mvpoly_poly_lem {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d) (h : ∀ j, eval x (G j) = 0) : derivSumDef_2 G x x = 0 := by
  refine _root_.funext fun j => ?_
  have := congrArg (eval x) (hG j).sum_X_mul_pderiv
  rw [map_nsmul, h j, smul_zero, map_sum] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [map_mul, eval_X, mul_comm]

end MatrixLinearNs1394

theorem ideal_eq_lem_334 : IsMvpolyPolyCompactIffPred := fun N J G x => by
  refine ⟨⟨fun h => ⟨h.1, fun j => h.2 _ (Ideal.subset_span ⟨j, rfl⟩)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩,
    fun h w => ⟨fun hw => _root_.funext fun j => hw _ (Ideal.subset_span ⟨j, rfl⟩), fun hw f hf => (MatrixLinearNs1394.submodule_abs_le_of_matrix_lem h.2 hw hf).2⟩,
    fun a ha => ?_, fun h => ⟨PolynomialRingsNs2202.cont_eq_lem_70 h, PolynomialRingsNs1846.polynomial_rings_exists_lem_146 h, fun z hz => ⟨fun e => PolynomialRingsNs2202.poly_eq_lem_2 hz e.symm, ?_⟩⟩,
    fun d hG h => ⟨MatrixLinearNs1394.deriv_eq_zero_of_mvpoly_poly_lem hG h.2, fun a ha => ⟨⟨smul_ne_zero ha h.1, fun j => ?_⟩, fun w => ?_⟩⟩⟩
  · exact (MatrixLinearNs1394.submodule_abs_le_of_matrix_lem (w := 0) h.2 (_root_.funext fun j => by simp [derivSumDef_2]) hf).1
  · by_cases h : x = 0
    · rw [h, smul_zero]
    · exact PolynomialRingsNs2202.polynomial_rings_eq_lem_5762 h ha
  · have e : tensorLiouvilleDef_126 z x = star (tensorLiouvilleDef_126 x z) := by simp [tensorLiouvilleDef_126, dotProduct, mul_comm]
    rw [MatrixLinearNs1394.mvpoly_poly_tot_deg_le_lem_20, e]
    simp [PolynomialRingsNs1846.polynomial_rings_exists_lem_146 h, PolynomialRingsNs1846.polynomial_rings_exists_lem_146 hz]
  · rw [PolynomialRingsNs1846.tensorLiouvilleDef_6 (hG j), h.2 j, mul_zero]
  · rw [PolynomialRingsNs1846.polynomial_rings_eq_lem_2268 hG, smul_eq_zero_iff_right (pow_ne_zero _ ha)]

end ProjectiveVarieties.CoreArithmeticNs3214
