module
public import Proofs.AbelianHeights.LinearRecurrenceNs154FieldMvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial NumberField IsDedekindDomain

namespace AbelianHeightsNs114

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem nat_deg_eq_lem_34 (g : (𝓞 F)[X]) (a b : 𝓞 F) (hb : b ≠ 0) :
    ((Arithmetic2.WittSubspaceNs82.coeffSumDef_4 (mvpolyPolyCoeffDef_26 g) a b : 𝓞 F) : F) =
      (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  rw [aeval_eq_sum_range, Finset.mul_sum]
  simp only [Arithmetic2.WittSubspaceNs82.coeffSumDef_4, mvpolyPolyCoeffDef_26, MvPolynomial.eval_mul, MvPolynomial.eval_X, map_sum,
    MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [hk, Nat.add_sub_cancel_left, Algebra.smul_def, div_pow]
  field_simp
  ring

theorem val_eq_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    v.valuation F (x : F) = v.intValuation x :=
  v.valuation_of_algebraMap x

theorem val_lt_of_prime_spectrum_nat_deg_lem (g : (𝓞 F)[X]) (a b : 𝓞 F) (hb : b ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (h : v.intValuation (Arithmetic2.WittSubspaceNs82.coeffSumDef_4 (mvpolyPolyCoeffDef_26 g) a b) <
      max (v.intValuation a) (v.intValuation b) ^ (g.natDegree + 1)) :
    1 < v.valuation F ((a : F) / b) ∨ v.valuation F (aeval ((a : F) / b) g) < 1 := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  rcases lt_or_ge (v.intValuation b) (v.intValuation a) with hlt | hle
  · left
    by_contra hn
    rw [not_lt] at hn
    have hmul : v.valuation F (a : F) = v.valuation F ((a : F) / b) * v.valuation F (b : F) := by
      rw [← map_mul, div_mul_cancel₀ _ hb']
    rw [val_eq_of_prime_spectrum_lem, val_eq_of_prime_spectrum_lem] at hmul
    exact absurd (hmul ▸ mul_le_of_le_one_left' hn) (not_le.2 hlt)
  · right
    rw [max_eq_right hle] at h
    by_contra hn
    rw [not_lt] at hn
    have key := congrArg (v.valuation F) (nat_deg_eq_lem_34 g a b hb)
    rw [map_mul, map_pow, val_eq_of_prime_spectrum_lem, val_eq_of_prime_spectrum_lem] at key
    exact absurd (key ▸ le_mul_of_one_le_right' hn) (not_le.2 h)

theorem prime_spectrum_val_abs_lt_lem (g : (𝓞 F)[X]) (x : F) (hg : aeval x g ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) (aeval x g)⁻¹)).subset ?_
  rintro v (core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176)
  · exact Or.inl core_arithmetic_eq_lem_15176
  · right
    show 1 < v.valuation F (aeval x g)⁻¹
    by_contra hn
    rw [not_lt] at hn
    have h1 : v.valuation F (aeval x g) * v.valuation F (aeval x g)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have h2 : v.valuation F (aeval x g) * v.valuation F (aeval x g)⁻¹ < 1 :=
      calc v.valuation F (aeval x g) * v.valuation F (aeval x g)⁻¹ ≤ v.valuation F (aeval x g) * 1 := by
            gcongr
        _ < 1 := by rw [mul_one]; exact core_arithmetic_eq_lem_15176
    rw [h1] at h2
    exact lt_irrefl 1 h2

end AbelianHeightsNs114

open AbelianHeightsNs114 in
theorem prime_spectrum_eq_lem_16 : AbelianHeightsNs114 := by
  intro F _ _ g a b hb hg
  unfold Arithmetic2.WittSubspaceNs82.IsPrimeSpectrumIdealNormIdealLtPred10 IsMvpolyPolyPrimeSpectrumLtPred2
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set Q : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | 1 < v.valuation F ((a : F) / b) ∨ v.valuation F (aeval ((a : F) / b) g) < 1}
  set P : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | v.intValuation (Arithmetic2.WittSubspaceNs82.coeffSumDef_4 (mvpolyPolyCoeffDef_26 g) a b) <
      max (v.intValuation a) (v.intValuation b) ^ (g.natDegree + 1)}
  have hQ : Q.Finite := prime_spectrum_val_abs_lt_lem g _ hg
  have hPQ : P ⊆ Q := fun v core_arithmetic_eq_lem_15176 => val_lt_of_prime_spectrum_nat_deg_lem g a b hb v core_arithmetic_eq_lem_15176
  have hP : P.Finite := hQ.subset hPQ
  show ∑ᶠ v ∈ P, Real.log (Ideal.absNorm v.asIdeal) ≤ ∑ᶠ v ∈ Q, Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ hP, finsum_mem_eq_finite_toFinset_sum _ hQ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v core_arithmetic_eq_lem_15176 => hQ.mem_toFinset.2 (hPQ (hP.mem_toFinset.1 core_arithmetic_eq_lem_15176)))
    fun v _ _ => Real.log_natCast_nonneg _

end Arithmetic2.LinearRecurrenceNs154
