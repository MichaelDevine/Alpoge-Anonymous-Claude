import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists
import Proofs.CoreArithmetic.CoreArithmeticNs2398MatrixMatrix98
import Proofs.ArtinGalois.MatrixLinearNs1270PolynomialRings2
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs2398
open Matrix PureShimura.MatrixLinearNs1270
variable {a b c : Type}
theorem prime_exists_lem_40 {N : ℕ+} {A B : Matrix a b ℤ} (k : IsAbsPropPred2 (ZMod N) A = IsAbsPropPred2 (ZMod N) B) (i : a) (j : b) : ((N : ℕ) : ℤ) ∣ (A - B) i j :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun k i) j).symm
def card_abs_prod_le_lem (N : ℕ+) : CoreArithmeticNs2548 →+* ZMod N := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).comp CoreArithmeticNs2548.subtype
theorem matrix_eq_lem_990 [Fintype b] (N : ℕ+) (A : Matrix a b CoreArithmeticNs2548) (B : Matrix b c CoreArithmeticNs2548) : matrix_linear_exists_lem_470 N (A * B) = matrix_linear_exists_lem_470 N A * matrix_linear_exists_lem_470 N B := Matrix.map_mul (f := card_abs_prod_le_lem N)
theorem matrix_zmod_eq_lem_28 (N : ℕ+) (A : Matrix a b ℤ) : matrix_linear_exists_lem_470 N (IsAbsPropPred2 CoreArithmeticNs2548 A) = IsAbsPropPred2 (ZMod N) A := by ext i j; exact map_intCast (card_abs_prod_le_lem N) _
theorem artin_galois_eq_lem_6632 (N : ℕ+) (A : Matrix a b CoreArithmeticNs2548) : ∃ r, IsAbsPropPred2 (ZMod N) r = matrix_linear_exists_lem_470 N A := ⟨(matrix_linear_exists_lem_470 N A).map ZMod.cast, by ext i j; exact ZMod.intCast_zmod_cast _⟩
theorem matrix_eq_lem_1872 (A : Matrix a b ℤ) : matrixMatrixDef_14 (matrixMatrixDef_208 A) = IsAbsPropPred2 ℝ A := by ext i j; exact Rat.cast_intCast _
end TorsionPoints.P.CoreArithmeticNs2398

open Matrix PureShimura.MatrixLinearNs1270 TorsionPoints.P.CoreArithmeticNs2398 in
theorem TorsionPoints.P.matrix_linear_eq_zero_of_mvpoly_poly_lem_66 (_ : TorsionPoints.IsPolynomialRingsExistsPred32) (a1 : MatrixLinearNs2372.IsArtinGaloisExistsPred268) : TorsionPoints.IsAbelianHeightsEqPred454 := by
  rintro k ι _ _ L ⟨h, τ, E, φ, rfl, hτ, hE, matrix_eq_zero_lem_168, hj, hm⟩
  obtain ⟨α, sp, ⟨a, b, poly_prop_of_coeff_lem_4, f⟩, N₀, o, g⟩ := matrix_linear_prop_of_matrix_lem rfl hE matrix_eq_zero_lem_168
  obtain ⟨s1, s2⟩ := MatrixLinearNs2372.CoreArithmeticNs4000.matrix_linear_eq_lem_13876 MatrixLinearNs2372.abelian_heights_eq_lem_1568 sp hτ
  simp only [matrix_eq_lem_1872] at f
  refine ⟨_, ⟨s1, fun σ fx => ?_⟩, a, b, poly_prop_of_coeff_lem_4, f _ _ _ hj (by rw [mul_neg, neg_mul]; exact congrArg Neg.neg s2)⟩
  obtain ⟨s, rfl⟩ : ∃ s : SchemesCurvesNs450 k, s.1 = σ := ⟨⟨σ, (mem_fixingSubgroup_iff _).2 fx⟩, rfl⟩
  obtain ⟨u, ⟨u', mk, hu⟩, hφ⟩ := hm s
  refine PureShimura.MatrixLinearNs1270.prime_spectrum_ideal_norm_ideal_le_lem_2 MatrixLinearNs2372.matrix_linear_eq_lem_7998 MatrixLinearNs2372.abelian_heights_eq_lem_1568 a1 mk sp o fun N MatrixLinearNs996 val_iff_lem_160 => ?_
  obtain ⟨N, rfl⟩ : ∃ N' : ℕ+, N' = N := ⟨⟨N, MatrixLinearNs996⟩, rfl⟩
  obtain ⟨r, hr⟩ := artin_galois_eq_lem_6632 N (L.ρ s)
  obtain ⟨r', hr'⟩ := artin_galois_eq_lem_6632 N (L.ρ s⁻¹)
  obtain ⟨c, -, hc⟩ := mk.mul N MatrixLinearNs996
  refine g N val_iff_lem_160 (u' N) r r' c (fun i => prime_exists_lem_40 ?_) hc (prime_exists_lem_40 ?_)
  · rw [matrix_eq_lem_372, matrix_eq_lem_372, hr, ← hu, ← matrix_zmod_eq_lem_28, ← matrix_eq_lem_990, ← matrix_eq_lem_990, hφ]
  · rw [matrix_eq_lem_372, hr, hr', ← matrix_eq_lem_990, ← map_mul, mul_inv_cancel, map_one, ← matrix_zmod_eq_lem_28]
    exact congrArg (matrix_linear_exists_lem_470 N) (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
