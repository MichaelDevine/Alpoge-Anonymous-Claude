import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.AbelianHeights.GLogHeightFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.G.ArtinGaloisNs1436

open AbelianHeightsNs446 AbelianHeightsNs446.G NumberField IsDedekindDomain IntermediateField

theorem abelian_heights_ne_zero_lem_148 : G.LogHeightStruct6 := by
  intro F _ _ y q
  have hy : abelianHeightsDef_340 y ≠ 0 := fun h => by have := congrFun h 0; simp [abelianHeightsDef_340] at this
  have hq : abelianHeightsDef_340 q ≠ 0 := fun h => by have := congrFun h 0; simp [abelianHeightsDef_340] at this
  let f : Fin 11 → Fin 6 × Fin 6 :=
    ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1),(0,2),(0,3),(0,4),(0,5)]
  have core_arithmetic_eq_lem_15176 : Core.primeSpectrumDef_30 y q = (fun a : Fin 6 × Fin 6 => abelianHeightsDef_340 y a.1 * abelianHeightsDef_340 q a.2) ∘ f := by
    funext i; fin_cases i <;> simp [Core.primeSpectrumDef_30, abelianHeightsDef_340, f]
  rw [core_arithmetic_eq_lem_15176, ← Height.logHeight_fun_mul_eq hy hq]
  exact Height.logHeight_comp_le f _

theorem abelian_heights_eq_zero_lem_182 {F : Type} [Field F] [CharZero F] {x : F} (hx : ¬ IsIntegral ℚ x) : affineHeight x = 0 := by
  simp [affineHeight, absLogHeight₁, absMulHeight₁, hx]

theorem abelian_heights_eq_lem_2416 : G.LogStruct4 := by
  intro F _ _ x
  by_cases hx : IsIntegral ℚ x
  · haveI : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    haveI : NumberField ℚ⟮x⟯ := {}
    have hg : algebraMap ℚ⟮x⟯ F (AdjoinSimple.gen ℚ x) = x := AdjoinSimple.algebraMap_gen ℚ x
    have a1 := abelian_heights_eq_lem_3204 ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)
    have a2 := abelian_heights_eq_lem_3204 ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (1 - AdjoinSimple.gen ℚ x)
    have a3 := abelian_heights_eq_lem_3204 ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)⁻¹
    rw [map_sub, map_one, hg] at a2
    rw [map_inv₀, hg] at a3
    rw [hg] at a1
    have mvpoly_poly_eq_lem_1986 := abelian_heights_eq_lem_2766 ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)
    have polynomial_rings_eq_lem_4406 := abelian_heights_eq_lem_2766 ℚ⟮x⟯ (1 - AdjoinSimple.gen ℚ x)
    have polynomial_rings_eq_lem_3516 := abelian_heights_eq_lem_2766 ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)⁻¹
    have c := Height.logHeight₁_sub_le (1 : ℚ⟮x⟯) (AdjoinSimple.gen ℚ x)
    rw [Height.logHeight₁_one, totalWeight_eq_finrank, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406] at c
    rw [Height.logHeight₁_inv, mvpoly_poly_eq_lem_1986] at polynomial_rings_eq_lem_3516
    have hd : (0 : ℝ) < (Module.finrank ℚ ℚ⟮x⟯ : ℝ) := by exact_mod_cast Module.finrank_pos
    constructor
    · rw [a1, a2]
      have : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * affineHeight (1 - AdjoinSimple.gen ℚ x) ≤
          (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * (affineHeight (AdjoinSimple.gen ℚ x) + Real.log 2) := by linarith
      exact le_of_mul_le_mul_left this hd
    · rw [a1, a3]
      exact (mul_left_cancel₀ hd.ne' polynomial_rings_eq_lem_3516).symm
  · have h1 : ¬ IsIntegral ℚ (1 - x) := fun h => hx (by
      have := (isIntegral_one (R := ℚ) (B := F)).sub h
      simpa using this)
    have h2 : ¬ IsIntegral ℚ x⁻¹ := fun h => hx (by simpa using h.inv)
    rw [abelian_heights_eq_zero_lem_182 hx, abelian_heights_eq_zero_lem_182 h1, abelian_heights_eq_zero_lem_182 h2]
    exact ⟨by have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num); linarith, rfl⟩

theorem prime_spectrum_fin_place_val_iff_lem : G.PrimeSpectrumFinPlaceInjStruct := by
  intro F _ _
  exact ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.1 h,
    fun w x => by rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]⟩

section Ab
variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem prime_spectrum_val_iff_lem_6 (x : F) : Core.primeSpectrumPrimeSpectrumDef_4 w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.primeSpectrumPrimeSpectrumDef_4, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_eq_one_iff (w.valuation F x)
    (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w).ne'

theorem prime_spectrum_ideal_norm_ideal_iff_lem_2 (x : F) : Core.primeSpectrumPrimeSpectrumDef_4 w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.primeSpectrumPrimeSpectrumDef_4, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem ideal_norm_ideal_val_ne_zero_lem (x : F) (h : Core.primeSpectrumPrimeSpectrumDef_4 w x < 1) : Core.primeSpectrumPrimeSpectrumDef_4 w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    unfold Core.primeSpectrumPrimeSpectrumDef_4
    rw [map_zero]; positivity
  have core_arithmetic_eq_lem_15176 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have he : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  rw [Core.primeSpectrumPrimeSpectrumDef_4, NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176] at h ⊢
  push_cast at h ⊢
  have hn := (zpow_lt_one_iff_right₀ he).1 h
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ he.le (by omega)

theorem prime_spectrum_ideal_iff_lem (m : ℤ) : Core.primeSpectrumPrimeSpectrumDef_4 w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.primeSpectrumPrimeSpectrumDef_4 w (m : F) < 1) := by
  refine ⟨NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w m, ?_⟩
  have := w.adicAbv_coe_lt_one_iff (K := F) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) (m : 𝓞 F)
  rw [map_intCast] at this
  exact this.symm

theorem ideal_iff_of_prime_lem_4 (p : ℕ) (hp : p.Prime) (h_eq_hyp_6708 : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) :
    (m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m := by
  constructor
  · intro hm
    by_contra hnd
    have hc : IsCoprime (p : ℤ) m := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp)).2 hnd
    obtain ⟨a, b, hab⟩ := hc
    have h1 : ((a * p + b * m : ℤ) : 𝓞 F) ∈ w.asIdeal := by
      push_cast
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h_eq_hyp_6708) (w.asIdeal.mul_mem_left _ hm)
    rw [hab] at h1
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h1))
  · rintro ⟨k, rfl⟩
    push_cast
    exact w.asIdeal.mul_mem_right _ h_eq_hyp_6708

theorem ideal_norm_ideal_le_of_prime_lem_2 (p : ℕ) (hp : p.Prime) (h_eq_hyp_6708 : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
  have h1 : ((Ideal.absNorm w.asIdeal : ℤ) : 𝓞 F) ∈ w.asIdeal := by
    have := Ideal.absNorm_mem w.asIdeal
    simpa using this
  have h2 := (ideal_iff_of_prime_lem_4 w p hp h_eq_hyp_6708 _).1 h1
  have h3 : p ∣ Ideal.absNorm w.asIdeal := by exact_mod_cast h2
  have h4 : 0 < Ideal.absNorm w.asIdeal := lt_trans one_pos (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  exact_mod_cast Nat.le_of_dvd h4 h3

theorem val_iff_lem_98 : ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.primeSpectrumPrimeSpectrumDef_4 w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.primeSpectrumPrimeSpectrumDef_4 w x = 1) := by
  refine ⟨(w.valuation F).valuationSubring, fun x => ?_⟩
  have he := Valuation.isEquiv_valuation_valuationSubring (w.valuation F)
  exact ⟨by rw [prime_spectrum_ideal_norm_ideal_iff_lem_2]; exact (he.le_one_iff_le_one).symm, by rw [prime_spectrum_val_iff_lem_6]; exact (he.eq_one_iff_eq_one).symm⟩

end Ab

theorem abelian_heights_eq_lem_2418 : G.PrimeSpectrumIdealNormIdealStruct2 := by
  intro F _ _ w
  exact ⟨prime_spectrum_val_iff_lem_6 w, prime_spectrum_ideal_norm_ideal_iff_lem_2 w, ideal_norm_ideal_val_ne_zero_lem w, prime_spectrum_ideal_iff_lem w, fun p hp h_eq_hyp_6708 => ⟨ideal_norm_ideal_le_of_prime_lem_2 w p hp h_eq_hyp_6708, ideal_iff_of_prime_lem_4 w p hp h_eq_hyp_6708⟩, val_iff_lem_98 w⟩



end AbelianHeightsNs446.G.ArtinGaloisNs1436

namespace AbelianHeightsNs446.G

theorem abelian_heights_eq_lem_1254 : LogHeightStruct6 := ArtinGaloisNs1436.abelian_heights_ne_zero_lem_148

theorem abelian_heights_eq_lem_1194 : LogStruct4 := ArtinGaloisNs1436.abelian_heights_eq_lem_2416

theorem abelian_heights_eq_lem_134 : PrimeSpectrumFinPlaceInjStruct := ArtinGaloisNs1436.prime_spectrum_fin_place_val_iff_lem

theorem abelian_heights_eq_lem_2968 : PrimeSpectrumIdealNormIdealStruct2 := ArtinGaloisNs1436.abelian_heights_eq_lem_2418

end AbelianHeightsNs446.G
