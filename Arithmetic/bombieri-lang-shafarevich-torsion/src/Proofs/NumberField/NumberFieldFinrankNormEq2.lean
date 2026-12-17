import Proofs.NumberField.NumberFieldFinrankNorm2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058

namespace AuxNs1377

theorem log_sum_eq_lem_20 (n : ℕ) :
    Real.log n = ∑ ℓ ∈ AuxNs1028.AuxStruct10.aux_decl_429 n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem aux_eq_lem_11188 (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem log_eq_lem_77 {z : ℤ} (hz : z ≠ 0) : aux_sym_17 z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [aux_sym_17, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end AuxNs1377

open AuxNs1377 in
theorem aux_decl_841 : AuxNs1377 := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have aux_sym_5417 : aux_sym_4393 a = ∑ ℓ ∈ AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [aux_sym_4393, log_eq_lem_77 hz, log_sum_eq_lem_20, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [aux_eq_lem_11188, mul_div_assoc]
  refine ⟨aux_sym_5417, ?_⟩
  rw [numberFieldFinrankNormDef_9, aux_sym_5417]
  by_cases hq : q ∈ AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have aux_sym_6589 : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [aux_eq_lem_11188]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, aux_sym_6589]
    simp

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
