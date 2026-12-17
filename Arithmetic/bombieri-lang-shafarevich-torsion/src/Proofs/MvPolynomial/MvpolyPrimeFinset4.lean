module
public import Proofs.WittVector.WittMvpolyRingHom8

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_33121 : primeFinsuppDef := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [aux_sym_377, aux_sym_3308, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_6310.auxDef_11020, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

end aux_sym_5167.AuxNs477.AuxNs306
