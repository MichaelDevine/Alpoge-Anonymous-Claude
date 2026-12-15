import Proofs.CoreArithmetic.JPolynomialRingsEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe

set_option autoImplicit false
namespace PureShimuraBounds.J
open PureShimura
variable {F : Sc} {D : PolynomialRingsNs280} {R : ℕ}
def MatrixLinearNs1014 (F : Sc) : Prop := ∀ R, A 9 R ≤ F R
theorem artin_galois_le_lem_2288 (g : PolynomialRingsNs712 F) : MatrixLinearNs1014 F := g.le
theorem core_arithmetic_iff_lem_1048 : K.IsMvpolyPolyDerivIffPred2 ℂ := K.P.matrix_linear_eq_of_mvpoly_poly_lem_274 ℂ
theorem core_arithmetic_le_lem_512 : K.IsMvpolyPolyDerivIffPred2 ℝ := K.P.matrix_linear_eq_of_mvpoly_poly_lem_274 ℝ
theorem linear_recurrence_eq_lem_96 (g : ArtinGaloisStruct594 F) {k : ℕ} (R : ℕ) (h : k ≤ 13 := by decide) : ack k R ≤ F R := (ack_mono_left R h).trans (g.linear_recurrence_eq_lem_96 R)
theorem core_arithmetic_le_lem_846 (g : PolynomialRingsNs712 F) (s : ArtinGaloisNs818 D R) (j : ℕ) : ArtinGaloisNs818 D (F^[j] R) := matrix_linear_le_lem_1994 s (abs_le_of_mono_lem_12 g j.zero_le R)
theorem core_arithmetic_eq_lem_11926 (F : Sc) (R : ℕ) : IsCombinatoricsGraphLePred60 F R = F (F^[98] R) := Function.iterate_succ_apply' F 98 R
theorem core_arithmetic_eq_lem_9398 (F : Sc) (R : ℕ) : IsCombinatoricsGraphLePred60 F R = F (F (F^[97] R)) := (core_arithmetic_eq_lem_11926 F R).trans (congrArg F (Function.iterate_succ_apply' F 97 R))
theorem abs_lt_lem_492 (F : Sc) (R : ℕ) : IsCombinatoricsGraphLePred60 F R = F (F (F (F^[96] R))) := (core_arithmetic_eq_lem_9398 F R).trans (congrArg (F <| F ·) (Function.iterate_succ_apply' F 96 R))
theorem norm_abs_le_lem_8 (b : ContainsSpecialLinear R) : ConvexMeasureSitesNs 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
theorem core_arithmetic_le_lem_6268 (g : PolynomialRingsNs712 F) (R : ℕ) : R + 2 ≤ F R :=
  (show R + 2 ≤ A 1 R from le_trans (by omega) (add_lt_ack 6 R).le).trans ((ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)).trans (g.le R))
theorem core_arithmetic_le_lem_6118 (g : PolynomialRingsNs712 F) {j : ℕ} (h : j ≤ 882 := by decide) : A j (F R) ≤ IsCombinatoricsGraphLePred60 F R := ArtinGaloisNs2270.core_arithmetic_le_lem_4370 g h
end PureShimuraBounds.J
