import Proofs.ComplexAnalytic.QComplexAnalyticEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.CoreArithmeticNs1968ArtinGaloisIff
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix Complex PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.L Filter Topology
variable {D : PolynomialRingsNs280} {s : PolynomialRingsNs1658} {E : MatrixLinearNs718 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : CoreArithmeticNs1920 s.s.N ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
  {Z Z' a : IsPolynomialRingsEqPred490 s.s.N ℂ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l} {U : MatrixLinearNs1520 D.n} {t : IsPolynomialRingsEqPred490 D.n ℤ}
variable {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P : ArtinGaloisNs1088 e}
theorem core_arithmetic_eq_lem_10280 : IsArtinGaloisEqPred654 := fun _ _ gt matrix_linear_le_lem_368 det_deriv_eq_lem_6 mvpoly_poly_eq_lem_1152 D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c₁, h, h₁⟩ := matrix_linear_le_lem_368 D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₂, -, h₂⟩ := det_deriv_eq_lem_6 D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₃, -, h₃⟩ := mvpoly_poly_eq_lem_1152 g.toPolynomialRingsNs1658
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (matrix_linear_eq_lem_8956 G.1.2.2 fun z m => by rw [matrix_eq_lem_1910, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (complex_analytic_eq_lem_80 B G A)
  refine h₃ p e.toLoc (congrArg CoreArithmeticNs3436.toPolynomialRingsNs1658 o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))
end PureShimura.CoreArithmeticNs1968.Q
