import Proofs.MatrixLinear.ConstantTupleMatrixLinearLePart3
import Proofs.MatrixLinear.ConstantTupleMatrixLinear1070Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open MatrixLinearNs1690

namespace Place
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def IsPrimeCoeffLtPred (l : L) (h : 0 < dep l) : ConvexMeasureNs106 dep := ⟨(l, 0), h⟩

theorem coeff_eq_lem_426 (l : L) (h : 0 < dep l) : (threeSiteGhzOrWittVar p dep K l).coeff 0 = X (IsPrimeCoeffLtPred l h) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  exact dif_pos h

theorem matrix_linear_mem_lem_1114 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (IsPrimeCoeffLtPred l h) ^ p ^ m) ^ j : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := WittSubspaceNs372.supp_mem_lem_30 (p := p) (K := K) (ω := ω) (IsPrimeCoeffLtPred l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * val_iff_lem_160 p (IsPrimeCoeffLtPred l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact supp_abs_exists_lem_4 (e ▸ h1) j

theorem artin_galois_mem_lem_384 [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : ArtinGaloisNs1088 p L K} {Q : CoreArithmeticNs16 K dep}
    (h : mvpoly_poly_eq_lem_4 dep K y Q ∈ IsSubmoduleAbsLePred4 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : CoreArithmeticNs16 K dep) : R * Q ^ a * R' ∈ submoduleDef_36 dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine witt_subspace_mem_lem_166 hω ?_ _
  rw [submoduleDef_36, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact WittSubspaceNs372.matrix_linear_le_lem_1962 (abs_mem_lem_22 h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

end Place
open Place

end Arithmetic2.ConstantTuple
