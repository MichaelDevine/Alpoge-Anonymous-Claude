import Proofs.AbelianHeights.CoreArithmeticNs750AbelianHeightsStruct220

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750

namespace CoreArithmeticNs3290

theorem core_arithmetic_eq_lem_14718 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) (p : Prop) [Decidable p] :
    z.val (if p then (1 : K) else 0) = if p then 1 else 0 := by
  split_ifs
  · simp only [Arithmetic2.V.CoreArithmeticNs62.val, z.A.one_mem, ↓reduceDIte]
    exact z.φ.map_one
  · simp only [Arithmetic2.V.CoreArithmeticNs62.val, z.A.zero_mem, ↓reduceDIte]
    exact z.φ.map_zero

end CoreArithmeticNs3290

theorem core_arithmetic_eq_lem_24230 : CoreArithmeticNs3290 := by
  intro F _ 𝒢 κ γ e y he hy
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨l, hl⟩ := hy i
  have h := congrFun hg l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row, Germ.polynomial_rings_eq_lem_4394,
    Matrix.of_apply, Function.comp_apply, hl, 𝒢.dual, he.eq_iff, CoreArithmeticNs3290.core_arithmetic_eq_lem_14718] at h
  simpa [he.eq_iff, hi] using h

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
