import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace29
import Proofs.NumberField.NumberFieldPlaceIdeal13

namespace AuxNs288

namespace AuxNs3766

namespace aux_sym_28

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
theorem ideal_complex_eq_lem_2 (hm : m ≠ ⊥) [Finite (aux_sym_5508 K M m)] (n : ℕ) :
    ∑ᶠ χ : aux_sym_5508 K M m →* ℂˣ, (aux_sym_10301 hm χ).aux_sym_184 n =
      ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
            idealAlgHomDef K M m (v.asIdeal ^ k) ⊤ then
          (Nat.card (aux_sym_5508 K M m) : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0 := by
  have : IsCancelMul (aux_sym_5508 K M m) := aux_lem_20153 K M m
  have : Finite (aux_sym_5508 K M m →* ℂˣ) := aux_lem_27889
  let : Fintype (aux_sym_5508 K M m →* ℂˣ) := Fintype.ofFinite _
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).preimage
      (fun a _ b _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
  set S := hfin.toFinset with hS
  have hsupp : ∀ (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v k, f v k ≠ 0 → Ideal.absNorm v.asIdeal ^ k = n) →
      (Function.support fun v => ∑ k ∈ Finset.Icc 1 n, f v k) ⊆ (S : Set _) := by
    intro f hf v aux_sym_6589
    rw [Function.mem_support] at aux_sym_6589
    obtain ⟨k, hk, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_6589
    have aux_sym_6640 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have heq := hf v k aux_sym_8036
    rw [hS, Set.Finite.coe_toFinset]
    show Ideal.absNorm v.asIdeal ≤ n
    rw [← heq]
    exact Nat.le_self_pow (by omega) _
  have hL : ∀ χ : aux_sym_5508 K M m →* ℂˣ, (aux_sym_10301 hm χ).aux_sym_184 n =
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
        (aux_sym_10301 hm χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)
          else 0 := by
    intro χ
    unfold aux_sym_851.aux_sym_184
    exact finsum_eq_sum_of_support_subset _
      (hsupp _ (fun v k h => by by_contra h'; exact h (by simp [h'])))
  rw [finsum_eq_sum_of_support_subset _
    (hsupp _ (fun v k h => by by_contra h'; exact h (by simp [h'])))]
  rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl (fun χ _ => hL χ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have aux_sym_6640 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have h_step_6597 := complex_card_lem (M := M) hm v k aux_sym_6640
  rw [finsum_eq_sum_of_fintype] at h_step_6597
  by_cases hA : Ideal.absNorm v.asIdeal ^ k = n
  · simp only [hA, ↓reduceIte, true_and]
    rw [← Finset.sum_mul, h_step_6597]
    split_ifs <;> simp
  · simp [hA]

end aux_sym_28

end AuxNs3766

end AuxNs288
