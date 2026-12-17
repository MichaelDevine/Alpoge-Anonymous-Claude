import Proofs.NumberField.NumberFieldPlaceMatrix56
import Proofs.NumberField.NumberFieldMatrixFinrankEq32

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

namespace AuxNs5333

abbrev AuxNs1909 (F : Type) [Field F] [NumberField F] : Type := Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)

variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (AuxNs1909 F) ℤ (𝓞 F × 𝓞 F))

open Classical in
def matrixFinrankDef (ι : Type) : Matrix (ι × AuxNs1909 F) ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) ℤ :=
  Matrix.of fun k x =>
    Sum.elim (fun j => if k.1 = j.1 then e.repr (ω j.2, 0) k.2 else 0)
      (fun j => if k.1 = j.1 then e.repr (0, ω j.2) k.2 else 0) x

open Classical in
def matrixFinrankDef_3 (ι : Type) : Matrix ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) (ι × AuxNs1909 F) ℤ :=
  Matrix.of fun x k =>
    Sum.elim (fun j => if j.1 = k.1 then ω.repr (e k.2).1 j.2 else 0)
      (fun j => if j.1 = k.1 then ω.repr (e k.2).2 j.2 else 0) x

def aux_sym_6273 {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix (κ × AuxNs1909 F) (ι × AuxNs1909 F) ℤ :=
  Matrix.of fun k i => e.repr (t k.1 i.1 • e i.2) k.2

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem sum_eq_of_finrank_lem_5 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).1 q * e.repr v p = ω.repr v.1 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.fst_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_fst, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_eq_of_finrank_lem_4 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).2 q * e.repr v p = ω.repr v.2 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.snd_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_snd, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_eq_lem_721 (x : 𝓞 F) (p : AuxNs1909 F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr x r = e.repr (x, 0) p := by
  have hx : ((x, 0) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((ω r, 0) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_eq_lem_706 (x : 𝓞 F) (p : AuxNs1909 F) :
    ∑ r, e.repr (0, ω r) p * ω.repr x r = e.repr (0, x) p := by
  have hx : ((0, x) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((0, ω r) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_eq_lem_66 (v : 𝓞 F × 𝓞 F) (p : AuxNs1909 F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr v.1 r + ∑ r, e.repr (0, ω r) p * ω.repr v.2 r = e.repr v p := by
  rw [sum_eq_lem_721, sum_eq_lem_706, ← Finsupp.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem sum_eq_lem_495 (c : 𝓞 F) (v : 𝓞 F × 𝓞 F) (p : AuxNs1909 F) :
    ∑ p', e.repr (c • e p') p * e.repr v p' = e.repr (c • v) p := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [smul_comm c (e.repr v p') (e p'), map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem aux_eq_lem_2981 [DecidableEq ι] : matrixFinrankDef_3 ω e ι * matrixFinrankDef ω e ι = 1 := by
  ext (⟨i, q⟩ | ⟨i, q⟩) (⟨j, r⟩ | ⟨j, r⟩) <;>
    simp [Matrix.mul_apply, matrixFinrankDef, matrixFinrankDef_3, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
      sum_eq_of_finrank_lem_5, sum_eq_of_finrank_lem_4, Finsupp.single_apply, ite_and, @eq_comm _ q r, -Fintype.sum_sum_type]

theorem aux_eq_lem_16554 [DecidableEq ι] : matrixFinrankDef ω e ι * matrixFinrankDef_3 ω e ι = 1 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [matrixFinrankDef, matrixFinrankDef_3, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, ite_add_ite,
    sum_eq_lem_66, Finsupp.single_apply, ite_and, @eq_comm _ p' p, -Fintype.sum_sum_type]

theorem matrix_eq_lem_20 (t : Matrix κ ι (𝓞 F)) :
    matrixFinrankDef ω e κ * Matrix.fromBlocks (aux_decl_46 ω t) 0 0 (aux_decl_46 ω t) = aux_sym_6273 e t * matrixFinrankDef ω e ι := by
  classical
  ext ⟨k, p⟩ (⟨i, q⟩ | ⟨i, q⟩) <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [matrixFinrankDef, aux_sym_6273, aux_decl_46, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
      ite_mul, mul_ite, sum_eq_lem_721, sum_eq_lem_706, sum_eq_lem_495, -Fintype.sum_sum_type]

omit [Fintype ι] [Fintype κ] in
theorem finrank_eq_of_matrix_lem_2 (t : Matrix κ ι ℤ) : aux_decl_46 ω (aux_sym_9362 (𝓞 F) t) = matrixDef_199 (Fin (finrank ℚ F)) t := by
  ext k i
  simp only [aux_decl_46, aux_sym_9362, matrixDef_199, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← zsmul_eq_mul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

omit [Fintype ι] [Fintype κ] in
theorem eq_of_matrix_lem_920 (t : Matrix κ ι ℤ) : aux_sym_6273 e (aux_sym_9362 (𝓞 F) t) = matrixDef_199 (AuxNs1909 F) t := by
  ext k i
  simp only [aux_sym_6273, aux_sym_9362, matrixDef_199, Matrix.of_apply, Matrix.map_apply]
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem matrix_injective_lem_26 {g : Matrix κ ι (𝓞 F)} (hg : Function.Injective g.mulVec) :
    Function.Injective (aux_sym_6273 e g).mulVec := by
  classical
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have hfac : aux_sym_6273 e g = matrixFinrankDef ω e κ * Matrix.fromBlocks (aux_decl_46 ω g) 0 0 (aux_decl_46 ω g) *
      matrixFinrankDef_3 ω e ι := by
    rw [matrix_eq_lem_20, Matrix.mul_assoc, aux_eq_lem_16554, Matrix.mul_one]
  have hR : Function.Injective (aux_decl_46 ω g).mulVec := AuxNs5864.matrix_injective_lem_20 ω hg
  have hB : Function.Injective (Matrix.fromBlocks (aux_decl_46 ω g) 0 0 (aux_decl_46 ω g)).mulVec := by
    intro v w h
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have h₁ := hR (by simpa using congrArg (· ∘ Sum.inl) h)
    have h₂ := hR (by simpa using congrArg (· ∘ Sum.inr) h)
    funext x
    rcases x with x | x
    · exact congrFun h₁ x
    · exact congrFun h₂ x
  have hC : Function.Injective (matrixFinrankDef ω e κ).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, aux_eq_lem_2981] using congrArg (matrixFinrankDef_3 ω e κ).mulVec h
  have hC' : Function.Injective (matrixFinrankDef_3 ω e ι).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, aux_eq_lem_16554] using congrArg (matrixFinrankDef ω e ι).mulVec h
  intro v w h
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hC' (hB (hC h))

omit [Fintype ι] [Fintype κ] in
theorem finrank_exp_le_of_matrix_lem (he : numberFieldFinrankExpDef_7 e) (t : Matrix κ ι (𝓞 F)) (k : κ × AuxNs1909 F) (i : ι × AuxNs1909 F) :
    |(aux_sym_6273 e t k i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (t k.1 i.1 : F) :=
  he _ _ _

end AuxNs5333

end aux_sym_5167.aux_sym_10058
