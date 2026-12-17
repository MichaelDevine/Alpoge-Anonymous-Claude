import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceComplex6
import Proofs.NumberField.NumberFieldPlaceIdeal10
import Proofs.NumberField.NumberFieldPlaceComplex5
import Proofs.NumberField.NumberFieldPlaceIdeal17

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem of_number_field_ideal_lem_7 (hhk : numberFieldComplexDerivDef_4) {c d : aux_sym_851 K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    {M : Type} [Field M] [NumberField M] (hd : numberFieldComplexDerivDef_2 d M) : numberFieldComplexDerivDef_2 c M := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, h_step_39519, aux_sym_8526⟩ := hd
  set T : Finset ℕ := (Ideal.absNorm a).primeFactors with h_step_53689
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have h_step_55367 : Ideal.absNorm a ≠ 0 := fun h0 => ha (Ideal.absNorm_eq_zero_iff.mp h0)
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → c.aux_sym_184 n = d.aux_sym_184 n := by
    intro n hn
    unfold aux_sym_851.aux_sym_184
    refine finsum_congr (fun v => Finset.sum_congr rfl (fun k hk => ?_))
    split_ifs with h_step_10227
    · have aux_sym_6640 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnot : ¬ a ≤ v.asIdeal := by
        intro hle
        have hdvd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm a := Ideal.absNorm_dvd_absNorm_of_le hle
        have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
          intro h1
          exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        obtain ⟨p, hp, h_step_40064⟩ := Nat.exists_prime_and_dvd hne1
        have hpT : p ∈ T := Nat.mem_primeFactors.mpr ⟨hp, h_step_40064.trans hdvd, h_step_55367⟩
        apply hn p hpT
        rw [← h_step_10227]
        exact h_step_40064.trans (dvd_pow_self _ (by omega))
      rw [h v.asIdeal v.isMaximal hnot]
    · rfl
  obtain ⟨aux_sym_8442, h_step_30459, h_step_6748, h_step_38103⟩ := AuxNs288.AuxNs3937.complex_deriv_ne_zero_of_prime_lem c T hT
  obtain ⟨aux_sym_7833, aux_sym_1012, h_step_17980, h_step_2518⟩ := AuxNs288.AuxNs3937.complex_deriv_ne_zero_of_prime_lem d T hT
  have hS : (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.aux_sym_184 n / (Real.log n : ℂ) else 0) =
      (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then d.aux_sym_184 n / (Real.log n : ℂ) else 0) := by
    funext n
    split_ifs with hn
    · rw [hvm n hn]
    · rfl
  have h_step_42221 : ∀ s : ℂ, 1 < s.re → aux_sym_8442 s * c.complexCoeffDef s = aux_sym_7833 s * d.complexCoeffDef s := by
    intro s hs
    rw [h_step_38103 s hs, h_step_2518 s hs, hS]
  have hP : c.aux_sym_72 ↔ d.aux_sym_72 := AuxNs288.AuxNs3937.iff_of_ideal_lem_3 hhk a ha h
  obtain ⟨aux_sym_3081, hfc, h_step_30023⟩ := AuxNs288.AuxNs3937.complex_deriv_lem_106 hhk c
  classical
  refine ⟨aux_sym_3081, fun s ↦ aux_sym_7833 s * E s, fun s ↦ aux_sym_8442 s * g s, hfc, aux_sym_1012.mul hE, h_step_30459.mul hg, h_step_30023, ?_, ?_⟩
  · intro s hs
    exact mul_ne_zero (h_step_17980 s hs) (h_step_39519 s hs)
  · intro s hs
    have hpr : (if c.aux_sym_72 then s - 1 else 1) = (if d.aux_sym_72 then s - 1 else 1) := by
      by_cases hc : c.aux_sym_72
      · simp [hc, hP.mp hc]
      · simp [hc, mt hP.mpr hc]
    have h1 := aux_sym_8526 s hs
    have h2 := h_step_42221 s hs
    have h3 := h_step_30023 s hs
    have h4 := hfeq s hs
    calc aux_sym_3081 s * (aux_sym_8442 s * g s) = (if c.aux_sym_72 then s - 1 else 1) * (aux_sym_8442 s * c.complexCoeffDef s) * g s := by
          rw [h3]; ring
      _ = (if d.aux_sym_72 then s - 1 else 1) * (aux_sym_7833 s * d.complexCoeffDef s) * g s := by rw [hpr, h2]
      _ = aux_sym_7833 s * (f s * g s) := by rw [h4]; ring
      _ = aux_sym_7833 s * E s * ((s - 1) * dedekindZeta M s) := by rw [h1]; ring

end

end AuxNs288.AuxNs3937
