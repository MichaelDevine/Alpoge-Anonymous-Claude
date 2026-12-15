import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixMatrixExists
import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixLinearIff
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620
open ArtinGaloisNs790
open scoped InnerProductSpace
noncomputable section
namespace CoreArithmeticNs1650

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgClosureLoc10} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}

theorem witt_subspace_eq_lem_1474 : IsMatrixMatrixExistsPred6 Ω Ω (LinearMap.id : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n) := ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem core_arithmetic_prop_of_matrix_lem_56 {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ} {φ : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n'}
    {ψ : PolynomialRingsStruct384 n' →ₗ[ℚ] PolynomialRingsStruct384 m} (k : IsMatrixMatrixExistsPred6 Ω Ω' φ) (k' : IsMatrixMatrixExistsPred6 Ω' W ψ) : IsMatrixMatrixExistsPred6 Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def inj (i : ι) : PolynomialRingsStruct384 (m i) →ₗ[ℚ] PolynomialRingsStruct384 (Σ i, m i) where
  toFun a := core_arithmetic_exists_of_log_surj_lem (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

set_option linter.unusedSectionVars false

theorem core_arithmetic_eq_lem_18462 (i j : ι) (a : PolynomialRingsStruct384 (m j)) : matrix_linear_iff_of_submodule_lem_24 i (inj j a) = Pi.single (M := fun i => PolynomialRingsStruct384 (m i)) j a i :=
  rfl

theorem matrix_eq_lem_2846 (i : ι) : IsMatrixMatrixExistsPred6 (blockDiagonal' W) (W i) (matrix_linear_iff_of_submodule_lem_24 i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (core_arithmetic_eq_lem_4628 (linear_recurrence_eq_of_computable_lem a) i).symm⟩

theorem matrix_eq_lem_2964 (i : ι) : IsMatrixMatrixExistsPred6 (W i) (blockDiagonal' W) (inj i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (core_arithmetic_eq_lem_4628 (Ω := W) (linear_recurrence_eq_of_computable_lem (inj i a)) j) x).trans ?_
    exact congrFun (Pi.apply_single (fun j => matrixDef_828 (W j)) (fun _ => map_zero _) i a j) x⟩

theorem core_arithmetic_eq_lem_15634 (y : ∀ i, PolynomialRingsStruct384 (m i) →ₗ[ℚ] PolynomialRingsStruct384 (m i)) (i a) : matrix_linear_iff_of_submodule_lem_24 i (coreArithmeticDef_856 y a) = y i (matrix_linear_iff_of_submodule_lem_24 i a) := rfl

end

end CoreArithmeticNs1650

end
