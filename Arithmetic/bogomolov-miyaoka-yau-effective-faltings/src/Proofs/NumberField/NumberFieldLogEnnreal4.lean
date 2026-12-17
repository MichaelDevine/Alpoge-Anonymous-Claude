import Proofs.NumberField.NumberFieldFinrankNorm2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263

theorem aux_lem_5873 (h : AuxNs3717) : logFinsetSumDef_23 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.auxDef_9267 ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.auxDef_9267 ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold AuxNs4244.logDef_89 AuxNs4244.aux_decl_345
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
