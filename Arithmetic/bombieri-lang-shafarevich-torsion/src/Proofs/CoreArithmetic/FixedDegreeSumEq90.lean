import Proofs.WittSubspace.FixedDegreeSubmoduleStruct22

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

namespace CoreArithmeticNs1162

private theorem sum_eq_lem_90 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : CombinatoricsGraphNs4 dep) :
    ∑ l, absDef_436 p b l = Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) b := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end CoreArithmeticNs1162

open CoreArithmeticNs1162 in
theorem core_arithmetic_ne_zero_lem_688 : CoreArithmeticNs1162 := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [sum_eq_lem_90]
  simp only [deg_ne_lem, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end Arithmetic2.FixedDegree
