module
public import Proofs.WittSubspace.CoreArithmeticNs138Matrix532

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
open Polynomial NumberField IsDedekindDomain Arithmetic2.One Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

private theorem matrix_linear_eq_zero_lem_1626 (matrixLinearDef_1242 : CoreArithmeticNs2298) {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) :
    MatrixLinearNs108 x₀ (0 : Fin d → ℚ) = 0 := by
  have h := matrixLinearDef_1242 F d x₀ 1 0 0
  simp only [one_smul, add_zero, Rat.cast_one, one_mul] at h
  simpa using h

private theorem sum_mem_lem_864 (matrixLinearDef_1242 : CoreArithmeticNs2298) {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F)
    {ι : Type} (t : Finset ι) (c : ι → ℚ) (u : ι → Fin d → ℚ) :
    MatrixLinearNs108 x₀ (∑ b ∈ t, c b • u b) = ∑ b ∈ t, (c b : F) * MatrixLinearNs108 x₀ (u b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_zero_lem_1626 matrixLinearDef_1242 x₀
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, matrixLinearDef_1242 F d x₀ (c a) (u a), ih]

private theorem sum_eq_of_matrix_lem_266 {s d : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ) (a : Fin s) :
    (C * v) a = ∑ b, C a b • v b := by
  funext l
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem matrix_eq_lem_1410 (matrixLinearDef_1242 : CoreArithmeticNs2298) {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ) :
    matrixDef_532 x₀ ψ (C * v) = (Rat.castHom L).mapMatrix C * matrixDef_532 x₀ ψ v := by
  ext a a'
  rw [Matrix.mul_apply]
  simp only [matrixDef_532, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom]
  rw [sum_eq_of_matrix_lem_266, sum_mem_lem_864 matrixLinearDef_1242 x₀ Finset.univ (C a) (fun b => v b), map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_mul, map_ratCast]

theorem matrix_det_eq_lem_340 : IsWittSubspaceEqPred1350 := by
  intro matrixLinearDef_1242 F L _ _ _ _ d s x₀ ψ C v
  rw [matrix_eq_lem_1410 matrixLinearDef_1242, Matrix.det_mul, ← RingHom.map_det, Rat.coe_castHom]

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
