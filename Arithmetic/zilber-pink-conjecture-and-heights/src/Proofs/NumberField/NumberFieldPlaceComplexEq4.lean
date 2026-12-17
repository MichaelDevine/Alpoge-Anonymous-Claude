import Mathlib
import Proofs.NumberField.NumberFieldPlaceIdeal19
import Proofs.NumberField.NumberFieldPlaceIdeal20
import Proofs.NumberField.NumberFieldPlaceIdealMem5
import Proofs.NumberField.NumberFieldPlaceComplex11
import Proofs.NumberField.NumberFieldPlaceFinrankLe96

namespace AuxNs288

namespace aux_sym_956

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem complex_prod_eq_lem_3 {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s * aux_sym_8698 N K s = ∏ χ : DirichletCharacter ℂ N, χ.LFunction s := by
  have hN : N ≠ 0 := NeZero.ne N
  have hs0 : 0 < s.re := by linarith
  have hsum : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)),
      LSeriesSummable
        (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s :=
    fun χ _ ↦ aux_sym_1858 χ hs
  have h_step_55675 : (fun n : ℕ ↦ (aux_sym_193.aux_sym_3132 K n : ℂ) / (Real.log n : ℂ)) =
      (∑ χ : DirichletCharacter ℂ N,
        fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) +
      fun n : ℕ ↦ (aux_sym_461 N K n : ℂ) / (Real.log n : ℂ) := by
    funext n
    rw [Pi.add_apply, Finset.sum_apply, complex_sum_lem_20 (N := N) n, add_div,
      Finset.sum_div]
  have hL : LSeries (fun n : ℕ ↦ (aux_sym_193.aux_sym_3132 K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ χ : DirichletCharacter ℂ N,
        LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s +
      LSeries (fun n : ℕ ↦ (aux_sym_461 N K n : ℂ) / (Real.log n : ℂ)) s := by
    rw [h_step_55675, LSeries_add (LSeriesSummable.sum hsum) (complex_log_lem_2 hN hs0),
      LSeries_sum hsum]
  rw [aux_sym_193.complex_exp_eq_lem_7 hs, complex_exp_lem_22 hN hs0, hL, ← Complex.exp_add,
    add_neg_cancel_right, Complex.exp_sum]
  exact Finset.prod_congr rfl fun χ _ ↦ (aux_sym_5708 χ hs).symm

end aux_sym_956

end AuxNs288
