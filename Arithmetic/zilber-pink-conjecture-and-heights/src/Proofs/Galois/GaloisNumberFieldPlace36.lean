import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceFinrankLe96
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Galois.GaloisNumberFieldPlaceEq23

namespace AuxNs288
namespace AuxNs4586

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma aux_sym_8932 {f : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s) :
    LSeriesSummable (fun n ↦ f n / (Real.log n : ℂ)) s := by
  have hn : Summable (fun n ↦ ‖LSeries.term f s n‖) := summable_norm_iff.mpr hf
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded (hn.mul_left (Real.log 2)⁻¹) (fun n ↦ ?_)
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> (simp [LSeries.term]; try positivity)
  · have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast h)
    have aux_sym_1930 : n ≠ 0 := by omega
    simp only [LSeries.term, aux_sym_1930, ite_false]
    rw [div_right_comm, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h2 hl) (norm_nonneg _)

theorem prod_eq_of_complex_lem_8 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta L s = ∏ ψ ∈ aux_decl_572 K L, (aux_sym_857 hr ψ).complexCoeffDef s := by
  have hsum : ∀ ψ ∈ aux_decl_572 K L,
      LSeriesSummable (fun n ↦ (aux_sym_857 hr ψ).aux_sym_184 n / (Real.log n : ℂ)) s :=
    fun ψ _ ↦ aux_sym_8932 (aux_sym_851.aux_sym_3772 _ hs)
  rw [aux_sym_193.complex_exp_eq_lem_7 hs,
    Finset.prod_congr rfl (fun ψ _ ↦ aux_sym_851.aux_sym_7053 (aux_sym_857 hr ψ) hs),
    ← Complex.exp_sum, ← LSeries_sum hsum]
  congr 1
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  simp only [Finset.sum_apply]
  rw [← Finset.sum_div, ← complex_sum_eq_lem_44 hr hab n]

end

end AuxNs4586
end AuxNs288
