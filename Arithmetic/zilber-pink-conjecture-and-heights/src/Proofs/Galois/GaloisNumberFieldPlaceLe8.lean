import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace9
import Proofs.Galois.GaloisNumberFieldPlaceSubset
import Proofs.Galois.GaloisNumberFieldPlace19
import Proofs.NumberField.NumberFieldPlaceFinrankLt11
import Proofs.NumberField.NumberFieldPlaceFinrank77
import Proofs.NumberField.NumberFieldPlaceIdealEqZero4
import Proofs.NumberField.NumberFieldPlaceIdealLe20
import Proofs.NumberField.NumberFieldPlaceComplex4
import Proofs.NumberField.NumberFieldPlaceTendstoLe
import Proofs.Galois.GaloisNumberFieldPlace17
import Proofs.NumberField.NumberFieldPlaceComplexEq2
import Proofs.NumberField.NumberFieldPlaceIdealLe21
import Proofs.Galois.GaloisNumberFieldPlace29
import Proofs.Galois.GaloisNumberFieldPlace20
import Proofs.Galois.GaloisNumberFieldPlace30
import Proofs.NumberField.NumberFieldPlaceFinrankLe96

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

private lemma complex_norm_le_of_galois_lem (hH : numberFieldComplexDerivDef_4) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (aux_sym_28.aux_sym_5508 K M m)] [Finite (aux_sym_28.aux_sym_5508 K M m →* ℂˣ)] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ∑ᶠ χ : aux_sym_28.aux_sym_5508 K M m →* ℂˣ, Real.log ‖(aux_sym_28.aux_sym_10301 hm χ).complexCoeffDef s‖ ≤
        Real.log (dedekindZeta K s).re + C := by
  have hB : ∀ χ : aux_sym_28.aux_sym_5508 K M m →* ℂˣ, χ ≠ 1 → ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖(aux_sym_28.aux_sym_10301 hm χ).complexCoeffDef s‖ ≤ B := fun χ hχ =>
    aux_sym_28.norm_le_of_number_field_lem_9 hH _ (aux_sym_28.of_complex_lem_188 hm χ hχ)
  classical
  choose! B hB using hB
  let _ := Fintype.ofFinite (aux_sym_28.aux_sym_5508 K M m →* ℂˣ)
  refine ⟨∑ χ, Real.log (max (B χ) 1), fun s hs1 aux_sym_4074 => ?_⟩
  have aux_sym_8919 : 1 < ((s : ℂ)).re := by simpa using hs1
  have hpos : ∀ χ : aux_sym_28.aux_sym_5508 K M m →* ℂˣ, 0 < ‖(aux_sym_28.aux_sym_10301 hm χ).complexCoeffDef s‖ :=
    fun χ => norm_pos_iff.mpr (aux_sym_851.ne_zero_of_complex_lem_62 _ aux_sym_8919)
  rw [finsum_eq_sum_of_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : aux_sym_28.aux_sym_5508 K M m →* ℂˣ))]
  have h1 : Real.log ‖(aux_sym_28.aux_sym_10301 hm (1 : aux_sym_28.aux_sym_5508 K M m →* ℂˣ)).complexCoeffDef s‖ ≤
      Real.log (dedekindZeta K s).re :=
    Real.log_le_log (hpos 1) (aux_sym_28.norm_le_of_number_field_lem_8 _ s hs1)
  have h2 : ∑ χ ∈ Finset.univ.erase (1 : aux_sym_28.aux_sym_5508 K M m →* ℂˣ),
      Real.log ‖(aux_sym_28.aux_sym_10301 hm χ).complexCoeffDef s‖ ≤
      ∑ χ ∈ Finset.univ.erase (1 : aux_sym_28.aux_sym_5508 K M m →* ℂˣ), Real.log (max (B χ) 1) := by
    refine Finset.sum_le_sum fun χ hχ => ?_
    exact Real.log_le_log (hpos χ)
      ((hB χ (Finset.ne_of_mem_erase hχ) s hs1 aux_sym_4074).trans (le_max_left _ _))
  have h3 : ∑ χ ∈ Finset.univ.erase (1 : aux_sym_28.aux_sym_5508 K M m →* ℂˣ), Real.log (max (B χ) 1) ≤
      ∑ χ, Real.log (max (B χ) 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun χ _ _ => Real.log_nonneg (le_max_right _ _)
  linarith

private lemma finrank_card_le_of_galois_lem_3 (hH : numberFieldComplexDerivDef_4) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (aux_sym_28.aux_sym_5508 K M m)] [Finite (aux_sym_28.aux_sym_5508 K M m →* ℂˣ)] :
    (Nat.card (aux_sym_28.aux_sym_5508 K M m) : ℝ) ≤ Module.finrank K M := by
  obtain ⟨C₁, hC₁⟩ := aux_sym_28.eventually_nhds_eq_zero_of_number_field_lem K
  obtain ⟨C₂, hC₂⟩ := aux_sym_28.eventually_nhds_eq_zero_of_number_field_lem M
  obtain ⟨C₃, h_step_28926⟩ := aux_sym_28.log_eq_zero_of_number_field_lem M
  obtain ⟨C₄, h_step_30400⟩ := aux_sym_28.finrank_ideal_le_lem_4 (K := K) (M := M) hm
  obtain ⟨C₅, h_step_22597⟩ := aux_sym_28.ideal_prime_le_of_number_field_lem_2 M
  obtain ⟨C₆, h_step_37439⟩ := complex_norm_le_of_galois_lem hH K M m hm
  set h : ℝ := (Nat.card (aux_sym_28.aux_sym_5508 K M m) : ℝ) with h_step_20419
  set n : ℝ := (Module.finrank K M : ℝ) with h_step_51294
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine aux_sym_28.le_of_eventually_nhds_lem h n (n * (C₁ + C₆) + h * (C₂ + C₃ + C₄ + C₅)) ?_
  filter_upwards [hC₁, hC₂, Ioo_mem_nhdsGT one_lt_two] with s hK hM hs
  obtain ⟨-, -, hK⟩ := hK
  obtain ⟨-, -, hM⟩ := hM
  obtain ⟨hs1, aux_sym_4074⟩ := hs
  have hb := (h_step_28926 s hs1).2.2
  have hcov : (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))) ⊆
      {P | (Ideal.absNorm P.asIdeal).Prime} ∪ {P | ¬ (Ideal.absNorm P.asIdeal).Prime} := by
    intro P _
    by_cases hP : (Ideal.absNorm P.asIdeal).Prime
    · exact Set.mem_union_left _ hP
    · exact Set.mem_union_right _ hP
  have hc1 := aux_sym_28.aux_le_lem_3843 hcov hs1
  have aux_sym_514 := aux_sym_28.aux_le_lem_2246 {P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) |
    (Ideal.absNorm P.asIdeal).Prime} {P | ¬ (Ideal.absNorm P.asIdeal).Prime} hs1
  have hc3 := h_step_30400 s hs1
  have h_step_8279 := h_step_22597 s hs1
  have hd := aux_sym_28.aux_le_lem_3843 (aux_sym_28.aux_subset_lem_194 K M m) hs1
  have he := aux_sym_28.complex_norm_le_lem_126 (M := M) hm s hs1
  have hf := h_step_37439 s hs1 aux_sym_4074.le
  have hK' := (abs_le.mp hK).2
  have hM' := (abs_le.mp hM).1
  have aux_sym_7635 := mul_le_mul_of_nonneg_left (show Real.log (1 / (s - 1)) ≤
    Real.log (dedekindZeta M s).re + C₂ by linarith) hh
  have aux_sym_4725 := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta M s).re ≤
    n * (aux_sym_28.idealDef_66 K M m).primeIdealZetaSum s + C₃ + C₄ + C₅ by linarith) hh
  have aux_sym_5959 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) hh
  have aux_sym_6145 := mul_le_mul_of_nonneg_left (he.trans hf) hn
  have aux_sym_8537 := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta K s).re ≤
    Real.log (1 / (s - 1)) + C₁ by linarith) hn
  nlinarith [aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537]

theorem aux_lem_9049 (hH : numberFieldComplexDerivDef_4) : galoisNumberFieldFinrankDef_19 := by
  intro K M _ _ _ _ _ _ m hm
  rw [← aux_sym_28.card_eq_lem_129 K M m]
  rcases finite_or_infinite (aux_sym_28.aux_sym_5508 K M m) with hfin | hinf
  · have := aux_sym_28.aux_lem_20153 K M m
    have : Finite (aux_sym_28.aux_sym_5508 K M m →* ℂˣ) := aux_sym_28.aux_lem_27889
    exact_mod_cast finrank_card_le_of_galois_lem_3 hH K M m hm
  · rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

end AuxNs3766

end AuxNs288
