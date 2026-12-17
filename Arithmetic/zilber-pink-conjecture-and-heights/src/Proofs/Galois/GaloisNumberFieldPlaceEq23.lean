import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceFinrankLe98
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Galois.GaloisNumberFieldPlace16
import Proofs.Galois.GaloisNumberFieldPlaceEq10

namespace AuxNs288
namespace AuxNs4586

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem complex_sum_eq_lem_44 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (n : ℕ) :
    (aux_sym_193.aux_sym_3132 L n : ℂ) = ∑ ψ ∈ aux_decl_572 K L, (aux_sym_857 hr ψ).aux_sym_184 n := by
  classical
  have hT := aux_sym_193.aux_sym_10192 (K := K) n
  have hsupp : ∀ {M : Type} [AddCommMonoid M] (f : HeightOneSpectrum (𝓞 K) → ℕ → M),
      (∀ v k, 1 ≤ k → n < Ideal.absNorm v.asIdeal → f v k = 0) →
      (Function.support fun v => ∑ k ∈ Finset.Icc 1 n, f v k) ⊆ hT.toFinset := by
    intro M _ f hf v aux_sym_6589
    have hle : Ideal.absNorm v.asIdeal ≤ n := by
      by_contra hle
      exact aux_sym_6589 (Finset.sum_eq_zero fun k hk => hf v k (Finset.mem_Icc.1 hk).1 (not_le.1 hle))
    simpa using hle
  have aux_sym_5406 : ∀ (v : HeightOneSpectrum (𝓞 K)) (k : ℕ), 1 ≤ k → n < Ideal.absNorm v.asIdeal →
      Ideal.absNorm v.asIdeal ^ k ≠ n := fun v k hk h =>
    (lt_of_lt_of_le h (Nat.le_self_pow (by omega) _)).ne'
  rw [ideal_log_eq_lem_6 (K := K) (L := L) n,
    finsum_eq_sum_of_support_subset _ (hsupp (fun v j =>
      if Ideal.absNorm v.asIdeal ^ j = n ∧ v.asIdeal.inertiaDegIn (𝓞 L) ∣ j then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0)
      fun v k hk h => by simp [aux_sym_5406 v k hk h])]
  unfold aux_sym_851.aux_sym_184
  rw [Finset.sum_congr rfl fun ψ _ => finsum_eq_sum_of_support_subset _ (hsupp (fun v k =>
      if Ideal.absNorm v.asIdeal ^ k = n then
        (aux_sym_857 hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
      fun v k hk h => by simp [aux_sym_5406 v k hk h])]
  rw [Complex.ofReal_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.ofReal_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases h : Ideal.absNorm v.asIdeal ^ k = n
  · simp only [h, true_and, ↓reduceIte]
    rw [← Finset.sum_mul, complex_sum_mem_lem_2 hr hab v (Finset.mem_Icc.1 hk).1]
    split_ifs <;> simp
  · simp [h]

end

end AuxNs4586
end AuxNs288
