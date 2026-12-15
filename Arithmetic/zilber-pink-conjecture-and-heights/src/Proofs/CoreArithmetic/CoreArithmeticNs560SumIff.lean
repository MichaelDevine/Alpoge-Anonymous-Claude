import Proofs.ArtinGalois.CoreArithmeticNs3752PolyCoeffNat
import Proofs.ConvexMeasure.MatrixLinearNs310TensorLiouvilleLt
import Proofs.CoreArithmetic.MatrixLinearNs310ArtinGaloisExists
import Proofs.MatrixLinear.MatrixLinearNs248IntegralExists
import Proofs.ConvexMeasure.ConvexMeasureNs1412CombinatoricsGraphEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs3368MatrixLinearEqPart3
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.MatrixLinear.StdMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs560
open Matrix PureShimura PureShimura.CoreArithmeticNs3740 PureShimura.MatrixLinearNs1676.Std
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)

theorem sum_iff_lem {m n : ℕ} {ι : Matrix (Fin m) (Fin n) ℚ} {a b : Matrix (Fin m) (Fin m) ℚ} {a' b' : Matrix (Fin n) (Fin n) ℚ} (h : a * ι = ι * a')
    (k : b * ι = ι * b') : (1 + a + (1 + b)) * ι = ι * (1 + a' + (1 + b')) := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h, k]
theorem witt_subspace_eq_lem_6 {m : ℕ} (a b : Matrix (Fin m) (Fin m) ℚ) : (1 + a + (1 + b)).map (Rat.cast : ℚ → ℝ) = 1 + a.map Rat.cast + (1 + b.map Rat.cast) :=
  show (Rat.castHom ℝ).mapMatrix _ = _ by simp only [map_add, map_one]; rfl
theorem coreArithmeticDef_72 {n R : ℕ} (l : n ≤ R) (r : 65536 ≤ R) : 8192 * (n + 1) ^ 2 ≤ R ^ 4 :=
  calc _ ≤ 8192 * (2 * R) ^ 2 := by gcongr; omega
    _ = 32768 * 1 * R ^ 2 := by ring
    _ ≤ R * R * R ^ 2 := by gcongr <;> omega
    _ = R ^ 4 := by ring
theorem artin_galois_exists_lem_806 (tensorKronecker : ArtinGaloisStruct496) (sp : MatrixLinearNs310.AnalyticZeroFree) (complexAnalyticDef_134 : MatrixLinearNs1676.IsSubmoduleExistsPred8) {η : ℝ} (val_fld_3528 : 0 < η) {D₀ : PolynomialRingsNs280} {y₀ t₀} (C : CoreArithmeticNs3740.CutOutInWeight D₀ y₀ t₀) {n R : ℕ} (b : PureShimuraBounds.ContainsSpecialLinear R)
    (s : ((MatrixLinearNs332 D₀ y₀ t₀).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (CoreArithmeticNs3500 η))).p R) (D : PolynomialRingsNs280) (ι X t) (a : IsPolynomialRingsNeZeroPred D) (l : D.n ≤ n) (u : IsMatrixPrimeNormExistsPred4 D₀ D ι X X) (v : W.WittSubspaceNs304 D ι t₀ t) :
    complexAnalyticDef_106 (A 1 (A 1 R)) η D (coreArithmeticDef_224 ι y₀) fun i => artin_galois_iff_lem_86 (t i) := by
  obtain ⟨_, _, -, complexAnalyticDef_134⟩ := complexAnalyticDef_134 D₀ y₀ t₀ C n
  obtain ⟨-, ⟨hy, -⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := complexAnalyticDef_134 D ι X t a l u v
  have r : 65536 ≤ R := b
  have r1 : R ≤ A 1 R := ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl
  have l' : D.n ≤ R := l.trans s.2.1
  have m := MatrixLinearNs310.MatrixLinearNs248.matrix_linear_exists_of_lin_indep_matrix_lem D₀ D ι X X _ (1 + t₀ 0 + (1 + t₀ 1)) (1 + t 0 + (1 + t 1)) u (sum_iff_lem (v 0).1 (v 1).1)
    (fun ω k => (sum_iff_lem ((v 0).2 ω k).symm ((v 1).2 ω k).symm).symm) (MatrixLinearNs310.core_arithmetic_prop_of_abs_lem_46 t₀ b (artin_galois_iff_lem_370.1 s.1.1.1).2.1.1 fun k i j =>
        ⟨(s.1.2.2 k i j).2, (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (s.1.2.2 k i j).1)⟩)
  rw [show artin_galois_iff_lem_86 (1 + t 0 + (1 + t 1)) = 1 + artin_galois_iff_lem_86 (t 0) + (1 + artin_galois_iff_lem_86 (t 1)) from witt_subspace_eq_lem_6 _ _] at m
  exact sp D _ _ η _ _ (MatrixLinearNs310.ConvexMeasureNs1412.core_arithmetic_le_lem_4224 tensorKronecker _ _ (le_trans (coreArithmeticDef_72 l' r) (show R ^ 4 ≤ A 1 R from ArtinGaloisNs2270.tensorPower (j := 0) b le_rfl (le_trans (by norm_num) r))))
    (fun i => let k := matrix_linear_eq_lem_10362 (polynomial_rings_eq_lem_4406 i).1 (polynomial_rings_eq_lem_4406 i).2.1; ⟨k.1, k.2, (polynomial_rings_eq_lem_4406 i).2.2.1, hy⟩) mvpoly_poly_eq_lem_1986 m ((inv_mul_cancel₀ val_fld_3528.ne').ge.trans
      (mul_le_mul_of_nonneg_right (((le_abs_self _).trans s.2.2).trans (Nat.cast_le.2 r1)) val_fld_3528.le)) (MatrixLinearNs310.core_arithmetic_le_lem_6684 (by omega))
theorem abs_sum_eq_lem_10 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (tr : ArtinGaloisNs3102) (tensorKronecker : ArtinGaloisStruct496) (gp : IsPolynomialRingsIffPred) (ha : SubmoduleStruct32) (core_arithmetic_ne_zero_lem_632 : IsCardNePred2) : MatrixLinearNs310.AnalyticZeroFree :=
  MatrixLinearNs310.abs_sum_eq_lem_10 cn matrix_linear_le_lem_368 tr tensorKronecker gp ha MatrixLinearNs310.artin_galois_exists_lem_670 MatrixLinearNs310.mvpoly_poly_deriv_eq_lem_24 (CoreArithmeticNs3740.ConvexMeasureNs1412.card_eq_lem_12 tensorKronecker gp core_arithmetic_ne_zero_lem_632)

end PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs560
