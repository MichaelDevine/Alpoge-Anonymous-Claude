module

public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisNs2542
public import Proofs.ArtinGalois.CoreArithmeticNs3454CoreArithmeticIff

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace ArtinGaloisNs2542

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_prop_of_val_lem_4 {O : ValuationSubring K} {π : K} (hπ : π ∈ O) (hlt : O.valuation π < 1)
    (coeff_ne_zero_of_val_lem : π ≠ 0)
    (h_eq_hyp_7502 : ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a) :
    IsValIffPred K O π := by
  refine ⟨hπ, coeff_ne_zero_of_val_lem, fun x _ ↦ ⟨fun hxl ↦ ?_, ?_⟩⟩
  · by_cases hx0 : x = 0
    · exact ⟨0, O.zero_mem, by rw [hx0, mul_zero]⟩
    obtain ⟨a, b, hab⟩ := h_eq_hyp_7502 x hx0
    have h_le_hyp_8336 : O.valuation π ≠ 0 := (_root_.map_ne_zero _).2 coeff_ne_zero_of_val_lem
    have h_coeff_hyp_50 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 hπ
    have hba : b < a := by
      by_contra h
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [pow_add, ← mul_assoc, mul_comm (O.valuation x), mul_assoc] at hab
      have h1 : O.valuation x * O.valuation π ^ d = 1 :=
        mul_left_cancel₀ (pow_ne_zero a h_le_hyp_8336) (hab.trans (mul_one _).symm)
      exact absurd h1 (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h_coeff_hyp_50 d)) hxl))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hba
    have hvx : O.valuation x = O.valuation π ^ (d + 1) := by
      rw [add_assoc, pow_add, mul_comm (O.valuation π ^ b)] at hab
      exact mul_right_cancel₀ (pow_ne_zero b h_le_hyp_8336) hab
    refine ⟨x / π, (O.valuation_le_one_iff _).1 ?_, by field_simp⟩
    rw [map_div₀, hvx, pow_succ, mul_div_cancel_right₀ _ h_le_hyp_8336]
    exact pow_le_one' h_coeff_hyp_50 d
  · rintro ⟨y, hy, rfl⟩
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff y).2 hy)) hlt

theorem matrix_linear_exists_lem_970 [CharZero k] {s : K} (hs : Transcendental k s) [FiniteDimensional k⟮s⟯ K]
    {O : ValuationSubring K} (hO : IsArtinGaloisMemPred28 k K O) (h_eq_hyp_2826 : s ∈ O) (hx : ∃ x : K, x ∉ O) :
    ∃ π : K, IsValIffPred K O π := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let A := Algebra.adjoin k ({s} : Set K)
  have : IsPrincipalIdealRing A := ArtinGaloisNs108.ideal_prop_lem_62 hs
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain (A := A) (K := k⟮s⟯) (L := K)
  have : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension (A := A) (K := k⟮s⟯) (L := K)
  have val_fld_5022 : ∀ c : C, (c : K) ∈ O := fun c ↦ (ArtinGaloisNs108.core_arithmetic_iff_lem_858 s c).2 c.2 O hO h_eq_hyp_2826
  let φ : C →+* O := (algebraMap C K).codRestrict O val_fld_5022
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hunit : ∀ c : C, c ∉ p → O.valuation (c : K) = 1 := fun c hc ↦ by
    have : IsUnit (φ c) := by
      simpa [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    exact (O.valuation_eq_one_iff (φ c)).1 this
  have hp : p ≠ ⊥ := by
    intro hp
    obtain ⟨x, h_eq_hyp_5250⟩ := hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    apply h_eq_hyp_5250
    have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have abelian_heights_eq_lem_1782 : b ∉ p := by rw [hp, Ideal.mem_bot]; exact polynomial_rings_eq_lem_496
    rw [← O.valuation_le_one_iff, map_div₀, show O.valuation (algebraMap C K b) = 1 from hunit b abelian_heights_eq_lem_1782, div_one]
    exact (O.valuation_le_one_iff _).2 (val_fld_5022 a)
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp R
  have hψ : ∀ y : p.primeCompl, IsUnit (φ y) := fun y ↦
    not_not.1 fun hn ↦ y.2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
  let ψ : R →+* O := IsLocalization.lift hψ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have deriv_coeff_nat_deg_le_lem_6 : ∀ c : C, c ≠ 0 → ∃ n : ℕ, O.valuation (c : K) = O.valuation ((ψ ϖ : O) : K) ^ n := by
    intro c hc
    have hc' : algebraMap C R c ≠ 0 := fun h ↦ hc (IsLocalization.injective R p.primeCompl_le_nonZeroDivisors
      (by rw [h, map_zero]))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hϖ
    have hφ : φ c = ψ (algebraMap C R c) := (IsLocalization.lift_eq hψ c).symm
    have hK : (c : K) = ((ψ u : O) : K) * ((ψ ϖ : O) : K) ^ n := by
      change ((φ c : O) : K) = _
      rw [hφ, hu, map_mul, map_pow]
      rfl
    refine ⟨n, ?_⟩
    rw [hK, map_mul, map_pow, (O.valuation_eq_one_iff _).1 ((u.isUnit).map ψ), one_mul]
  set π : K := ((ψ ϖ : O) : K)
  have h_eq_hyp_7502 : ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
    intro x hx0
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hx0 (by rw [map_zero, zero_div])
    obtain ⟨m, hm⟩ := deriv_coeff_nat_deg_le_lem_6 a ha0
    obtain ⟨n, hn⟩ := deriv_coeff_nat_deg_le_lem_6 b polynomial_rings_eq_lem_496
    have hvb : O.valuation (algebraMap C K b) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 polynomial_rings_eq_lem_496)
    refine ⟨m, n, ?_⟩
    rw [map_div₀, ← show O.valuation (algebraMap C K b) = _ from hn, div_mul_cancel₀ _ hvb]
    exact hm
  obtain ⟨c, hcp, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have h_val_hyp_50 : O.valuation (c : K) < 1 := (O.valuation_lt_one_iff (φ c)).1 hcp
  obtain ⟨n, hn⟩ := deriv_coeff_nat_deg_le_lem_6 c hc0
  have h_coeff_hyp_50 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 (ψ ϖ).2
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    rintro rfl
    rw [hn, pow_zero] at h_val_hyp_50
    exact lt_irrefl _ h_val_hyp_50
  have h_le_hyp_8336 : O.valuation π ≠ 0 := by
    intro h
    have h_le_hyp_10988 : (c : K) ≠ 0 := fun h' ↦ hc0 (Subtype.ext h')
    rw [h, zero_pow core_arithmetic_le_lem_1142] at hn
    exact h_le_hyp_10988 ((map_eq_zero _).1 hn)
  have hlt : O.valuation π < 1 := by
    refine lt_of_le_of_ne h_coeff_hyp_50 fun h ↦ ?_
    rw [hn, h, one_pow] at h_val_hyp_50
    exact lt_irrefl _ h_val_hyp_50
  exact ⟨π, artin_galois_prop_of_val_lem_4 (ψ ϖ).2 hlt (fun h ↦ h_le_hyp_8336 (by rw [h, map_zero])) h_eq_hyp_7502⟩

end ArtinGaloisNs2542

open ArtinGaloisNs2542 in
theorem abs_eq_lem_396 : ArtinGaloisNs2542 := by
  intro k K _ _ _ _ t ht hfin O hO hx
  rcases O.mem_or_inv_mem t with h | h
  · exact matrix_linear_exists_lem_970 ht hO h hx
  · have ht' : Transcendental k t⁻¹ := fun h' ↦ ht (by simpa using h'.inv)
    have heq : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)))
    have : FiniteDimensional k⟮t⁻¹⟯ K := by rw [heq]; exact hfin
    exact matrix_linear_exists_lem_970 ht' hO h hx

end Arithmetic2.CoreArithmeticNs3454
