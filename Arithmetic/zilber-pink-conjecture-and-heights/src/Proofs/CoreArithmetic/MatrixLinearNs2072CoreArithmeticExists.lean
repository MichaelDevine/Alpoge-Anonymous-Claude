import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearIff
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.CoreArithmetic.MatrixLinearNs2644Den
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearNs1018
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
open Matrix PureShimura.L PureShimura.MatrixLinearNs826.MatrixLinearNs1796 PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint)
section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
end
variable {D₀ D : PolynomialRingsNs280} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem core_arithmetic_exists_lem_212 (s₀ : IsPolynomialRingsNeZeroPred D₀) {s : CoreArithmeticNs1920 D₀.n ℚ} (h : ∀ ω ∈ IsMvpolyPolyExistsPred54 D₀, ω * s = s * ω) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 s)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 3) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ D ι N X, IsMatrixPrimeNormExistsPred4 D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t = t * ω) ∧ IsMatrixMatrixExistsPred24 ((N + 2) ^ c) t := .up (.abelianHeightsDef_120 (ext s₀ h) fun R b z => PureShimuraBounds.W.CoreArithmeticNs16.polynomial_rings_eq_lem_4610 b s₀ (PureShimuraBounds.CoreArithmeticNs3752.artin_galois_iff_lem_370.1 z.1).2.1 h (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs2644.den b z.2))
theorem core_arithmetic_eq_lem_726 : MatrixLinearNs1246 := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := matrix_linear_eq_of_det_abs_lem a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have constantZero : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (prod_exists_lem a).e), (prod_exists_lem a).h⟩, a.2.2.2⟩, det_eq_lem_346 a, matrix_linear_eq_lem_4126 i ?_,
    fun t => matrix_linear_le_lem_1340 (matrix_linear_prop_lem_1406 a i t) ((Nat.le_mul_of_pos_right _ constantZero).trans l), fun t => abelian_heights_le_lem_1046 (matrix_linear_prop_lem_1582 a h i t) l,
    fun e j => ⟨fun t => by simpa using matrix_linear_prop_lem_1406 a j t, fun t => by simpa [e] using matrix_linear_prop_lem_1582 a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
