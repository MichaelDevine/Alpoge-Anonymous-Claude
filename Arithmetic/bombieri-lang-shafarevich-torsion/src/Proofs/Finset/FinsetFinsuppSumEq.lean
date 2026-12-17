import Proofs.WittVector.WittMvpolyMatrix4

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249.AuxNs4096.aux_sym_9450

namespace AuxNs2076

private theorem finsupp_sum_lem {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : aux_sym_87 dep) :
    ∑ l, aux_sym_8248 p b l = Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) b := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end AuxNs2076

open AuxNs2076 in
theorem aux_lem_29130 : AuxNs2076 := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [finsupp_sum_lem]
  simp only [aux_sym_377, aux_sym_3308, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end aux_sym_5167.AuxNs1036
