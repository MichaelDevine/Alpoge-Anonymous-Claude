module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs2543

namespace AuxNs272

open Finset

variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

theorem aux_eq_lem_95 (a b : K) (n : ℕ) :
    D^[n] (a * b) = ∑ aux_sym_9412 ∈ antidiagonal n, (n.choose aux_sym_9412.1 : K) * (D^[aux_sym_9412.1] a * D^[aux_sym_9412.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => D^[i] a * D^[j] b), map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun aux_sym_9412 hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hc : (n.choose aux_sym_9412.2 : K) = n.choose aux_sym_9412.1 := by
      rw [← hij, Nat.choose_symm_add]
    rw [hc, Derivation.leibniz, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, Function.iterate_succ_apply']
    ring

theorem aux_eq_zero_lem_17 (n : ℕ) : D^[n + 1] 1 = 0 := by
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero D) n

noncomputable def aux_sym_10313 : K →+* PowerSeries K where
  toFun z := PowerSeries.mk fun n => D^[n] z / n.factorial
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | n
    · simp
    · simp [aux_eq_zero_lem_17]
  map_mul' a b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, aux_eq_lem_95, sum_div]
    refine sum_congr rfl fun aux_sym_9412 hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [PowerSeries.coeff_mk]
    have h := Nat.add_choose_mul_factorial_mul_factorial aux_sym_9412.1 aux_sym_9412.2
    rw [← Nat.choose_symm_add, hij] at h
    have hc : (n.choose aux_sym_9412.1 : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h' : (n.factorial : K) = n.choose aux_sym_9412.1 * aux_sym_9412.1.factorial * aux_sym_9412.2.factorial := by
      exact_mod_cast h.symm
    rw [h']
    field_simp
  map_zero' := by
    ext n
    simp [Function.iterate_fixed (map_zero D)]
  map_add' a b := by
    ext n
    simp [add_div]

end AuxNs272

theorem aux_decl_174 : AuxNs272 := fun _ _ _ D =>
  ⟨AuxNs272.aux_sym_10313 D, fun _ _ => by simp [AuxNs272.aux_sym_10313]⟩

end aux_sym_5167.AuxNs288.AuxNs2543
