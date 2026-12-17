import Proofs.WittVector.WittMvpolyMatrix4

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

namespace AuxNs4319

theorem sum_eq_lem_612 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : aux_sym_87 dep) :
    ∑ l, aux_sym_8248 p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem aux_lem_15331 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : aux_sym_87 fun _ : ι => m + 1) : aux_sym_377 p 1 b = ((∑ l, aux_sym_8248 p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_eq_lem_612]
  simp only [aux_sym_377, aux_sym_3308, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end AuxNs4319

theorem aux_lem_1136 : AuxNs4319 := by
  intro p _ m K ι _ _ _ P d h
  rw [submoduleDef_45, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show aux_sym_377 p 1 b ≤ d
  rw [AuxNs4319.aux_lem_15331, div_le_iff₀ hp]
  exact_mod_cast h b hb

end aux_sym_5167.AuxNs1036
