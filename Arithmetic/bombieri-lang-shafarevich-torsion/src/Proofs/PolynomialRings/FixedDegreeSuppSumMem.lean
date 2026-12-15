import Proofs.WittSubspace.FixedDegreeSubmoduleStruct22

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

namespace PolynomialRingsNs1490

theorem supp_sum_mem_lem_42 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : CombinatoricsGraphNs4 dep) :
    ∑ l, absDef_436 p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem convex_measure_eq_lem_3452 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : CombinatoricsGraphNs4 fun _ : ι => m + 1) : deg_ne_lem p 1 b = ((∑ l, absDef_436 p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [supp_sum_mem_lem_42]
  simp only [deg_ne_lem, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end PolynomialRingsNs1490

theorem polynomial_rings_lt_lem_6 : PolynomialRingsNs1490 := by
  intro p _ m K ι _ _ _ P d h
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show deg_ne_lem p 1 b ≤ d
  rw [PolynomialRingsNs1490.convex_measure_eq_lem_3452, div_le_iff₀ hp]
  exact_mod_cast h b hb

end Arithmetic2.FixedDegree
