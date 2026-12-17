import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceFinrankLe98
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Galois.GaloisNumberFieldIdeal4

namespace AuxNs288
namespace AuxNs4586

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem ideal_complex_eq_lem_5 (hr : galoisNumberFieldPlaceDef) (σ : Gal(L/K)) (n : ℕ) :
    complex_sum_aux_2 hr σ n = ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * aux_sym_2043 hr σ v k else 0 := by
  classical
  set S := (aux_sym_193.aux_sym_10192 (K := K) n).toFinset with hS
  have key : ∀ g : HeightOneSpectrum (𝓞 K) → ℕ → ℂ,
      (∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then g v k else 0) =
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then g v k else 0 := by
    intro g
    apply finsum_eq_sum_of_support_subset
    intro v aux_sym_6589
    rw [Function.mem_support] at aux_sym_6589
    obtain ⟨k, hk, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_6589
    have aux_sym_11025 : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact aux_sym_8036 (by simp [h])
    have aux_sym_6640 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    rw [hS, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← aux_sym_11025]
    exact Nat.le_self_pow aux_sym_6640 _
  have e1 : ∀ ψ ∈ aux_decl_572 K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (aux_sym_857 hr ψ).aux_sym_184 n =
      (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then
          (aux_sym_857 hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)
        else 0 := by
    intro ψ _
    congr 1
    have h := key (fun v k ↦
      (aux_sym_857 hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
    beta_reduce at h
    exact h
  have e2 := key (fun v k ↦ (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * aux_sym_2043 hr σ v k)
  beta_reduce at e2
  rw [e2]
  unfold complex_sum_aux_2
  rw [Finset.sum_congr rfl e1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h
  · simp only [aux_sym_2043, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ ↦ by ring
  · simp

end

end AuxNs4586
end AuxNs288
