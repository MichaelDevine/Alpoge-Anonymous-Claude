import Proofs.MatrixLinear.AllDegreesFormLawsIdealFinrankLogPart2
import Proofs.CombinatoricsGraph.AllDegreesFormRegularMatrixLinearEq

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

namespace CoreArithmeticNs3104

abbrev Plane (F : Type) [Field F] [NumberField F] : Type := Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)

variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F))

open Classical in
def finrankMatrixDef (ι : Type) : Matrix (ι × Plane F) ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) ℤ :=
  Matrix.of fun k x =>
    Sum.elim (fun j => if k.1 = j.1 then e.repr (ω j.2, 0) k.2 else 0)
      (fun j => if k.1 = j.1 then e.repr (0, ω j.2) k.2 else 0) x

open Classical in
def finrankMatrixDef_2 (ι : Type) : Matrix ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) (ι × Plane F) ℤ :=
  Matrix.of fun x k =>
    Sum.elim (fun j => if j.1 = k.1 then ω.repr (e k.2).1 j.2 else 0)
      (fun j => if j.1 = k.1 then ω.repr (e k.2).2 j.2 else 0) x

def finrankMatrixSumDef {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix (κ × Plane F) (ι × Plane F) ℤ :=
  Matrix.of fun k i => e.repr (t k.1 i.1 • e i.2) k.2

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem sum_eq_of_finrank_lem_12 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).1 q * e.repr v p = ω.repr v.1 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.fst_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_fst, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_eq_of_finrank_lem_10 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).2 q * e.repr v p = ω.repr v.2 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.snd_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_snd, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_eq_lem_2042 (x : 𝓞 F) (p : Plane F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr x r = e.repr (x, 0) p := by
  have hx : ((x, 0) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((ω r, 0) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_eq_lem_1994 (x : 𝓞 F) (p : Plane F) :
    ∑ r, e.repr (0, ω r) p * ω.repr x r = e.repr (0, x) p := by
  have hx : ((0, x) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((0, ω r) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_eq_lem_226 (v : 𝓞 F × 𝓞 F) (p : Plane F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr v.1 r + ∑ r, e.repr (0, ω r) p * ω.repr v.2 r = e.repr v p := by
  rw [sum_eq_lem_2042, sum_eq_lem_1994, ← Finsupp.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem sum_eq_lem_1444 (c : 𝓞 F) (v : 𝓞 F × 𝓞 F) (p : Plane F) :
    ∑ p', e.repr (c • e p') p * e.repr v p' = e.repr (c • v) p := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [smul_comm c (e.repr v p') (e p'), map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem matrix_abs_lt_lem_16 [DecidableEq ι] : finrankMatrixDef_2 ω e ι * finrankMatrixDef ω e ι = 1 := by
  ext (⟨i, q⟩ | ⟨i, q⟩) (⟨j, r⟩ | ⟨j, r⟩) <;>
    simp [Matrix.mul_apply, finrankMatrixDef, finrankMatrixDef_2, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
      sum_eq_of_finrank_lem_12, sum_eq_of_finrank_lem_10, Finsupp.single_apply, ite_and, @eq_comm _ q r, -Fintype.sum_sum_type]

theorem matrix_eq_lem_3010 [DecidableEq ι] : finrankMatrixDef ω e ι * finrankMatrixDef_2 ω e ι = 1 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [finrankMatrixDef, finrankMatrixDef_2, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, ite_add_ite,
    sum_eq_lem_226, Finsupp.single_apply, ite_and, @eq_comm _ p' p, -Fintype.sum_sum_type]

theorem matrix_eq_lem_138 (t : Matrix κ ι (𝓞 F)) :
    finrankMatrixDef ω e κ * Matrix.fromBlocks (lin_indep_eq_lem ω t) 0 0 (lin_indep_eq_lem ω t) = finrankMatrixSumDef e t * finrankMatrixDef ω e ι := by
  classical
  ext ⟨k, p⟩ (⟨i, q⟩ | ⟨i, q⟩) <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [finrankMatrixDef, finrankMatrixSumDef, lin_indep_eq_lem, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
      ite_mul, mul_ite, sum_eq_lem_2042, sum_eq_lem_1994, sum_eq_lem_1444, -Fintype.sum_sum_type]

omit [Fintype ι] [Fintype κ] in
theorem finrank_matrix_lt_lem_2 (t : Matrix κ ι ℤ) : lin_indep_eq_lem ω (matrixMatrixDef_262 (𝓞 F) t) = matrixMatrixDef_176 (Fin (finrank ℚ F)) t := by
  ext k i
  simp only [lin_indep_eq_lem, matrixMatrixDef_262, matrixMatrixDef_176, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← zsmul_eq_mul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

omit [Fintype ι] [Fintype κ] in
theorem matrix_inj_lt_lem_6 (t : Matrix κ ι ℤ) : finrankMatrixSumDef e (matrixMatrixDef_262 (𝓞 F) t) = matrixMatrixDef_176 (Plane F) t := by
  ext k i
  simp only [finrankMatrixSumDef, matrixMatrixDef_262, matrixMatrixDef_176, Matrix.of_apply, Matrix.map_apply]
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem inj_prop_of_matrix_lem_32 {g : Matrix κ ι (𝓞 F)} (hg : Function.Injective g.mulVec) :
    Function.Injective (finrankMatrixSumDef e g).mulVec := by
  classical
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have hfac : finrankMatrixSumDef e g = finrankMatrixDef ω e κ * Matrix.fromBlocks (lin_indep_eq_lem ω g) 0 0 (lin_indep_eq_lem ω g) *
      finrankMatrixDef_2 ω e ι := by
    rw [matrix_eq_lem_138, Matrix.mul_assoc, matrix_eq_lem_3010, Matrix.mul_one]
  have hR : Function.Injective (lin_indep_eq_lem ω g).mulVec := MatrixLinearRegularNs4.inj_prop_of_matrix_lem_22 ω hg
  have hB : Function.Injective (Matrix.fromBlocks (lin_indep_eq_lem ω g) 0 0 (lin_indep_eq_lem ω g)).mulVec := by
    intro v w h
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have h₁ := hR (by simpa using congrArg (· ∘ Sum.inl) h)
    have h₂ := hR (by simpa using congrArg (· ∘ Sum.inr) h)
    funext x
    rcases x with x | x
    · exact congrFun h₁ x
    · exact congrFun h₂ x
  have hC : Function.Injective (finrankMatrixDef ω e κ).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrix_abs_lt_lem_16] using congrArg (finrankMatrixDef_2 ω e κ).mulVec h
  have hC' : Function.Injective (finrankMatrixDef_2 ω e ι).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrix_eq_lem_3010] using congrArg (finrankMatrixDef ω e ι).mulVec h
  intro v w h
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hC' (hB (hC h))

omit [Fintype ι] [Fintype κ] in
theorem finrank_log_le_of_matrix_lem (he : IsFinrankLogExpLePred e) (t : Matrix κ ι (𝓞 F)) (k : κ × Plane F) (i : ι × Plane F) :
    |(finrankMatrixSumDef e t k i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (t k.1 i.1 : F) :=
  he _ _ _

end CoreArithmeticNs3104

end Arithmetic2.AllDegreesForm
