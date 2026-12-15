import Mathlib
import Proofs.AbelianHeights.FAbelianHeightsEq
import Proofs.AbelianHeights.AbelianHeightsNs240CyclicIdealNormIdeal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F.AbelianHeightsNs432

open NumberField IsDedekindDomain

noncomputable section

theorem finrank_eq_lem_244 {E L : Type} [Field E] [Field L] [CharZero E] [CharZero L]
    (f : E →+* L) : Module.finrank ℚ f.toRatAlgHom.fieldRange = Module.finrank ℚ E :=
  ((AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finrank_eq).symm

theorem finrank_le_lem_194 {E L : Type} [Field E] [Field L] [NumberField E] [CharZero L]
    (ι τ : E →+* L) : Module.finrank ℚ (ArtinGaloisFramesNs ι τ) ≤ Module.finrank ℚ E ^ 2 := by
  have h := IntermediateField.finrank_sup_le ι.toRatAlgHom.fieldRange τ.toRatAlgHom.fieldRange
  rw [finrank_eq_lem_244, finrank_eq_lem_244] at h
  unfold ArtinGaloisFramesNs
  rw [sq]
  exact h

theorem abelian_heights_eq_lem_2072 {E F : Type} [Field E] [Field F] (φ : E →+* F) (y : Fin 5 → E) :
    (fun i => φ (G.abelianHeightsDef_340 y i)) = G.abelianHeightsDef_340 (fun i => φ (y i)) := by
  funext i
  fin_cases i <;> simp [G.abelianHeightsDef_340]

theorem abelian_heights_ne_zero_lem_176 {E : Type} [Field E] (y : Fin 5 → E) : G.abelianHeightsDef_340 y ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [G.abelianHeightsDef_340] at this

theorem abelian_heights_prop_of_log_height_finrank_lem_6 (h_step_hyp_54766 : Core.Core) (h_step_hyp_41708 : G.LogHeightStruct6) (h_step_hyp_51080 : G.AbelianHeightsStruct142)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (sumDef_200 : Fin 5 → E) (h_step_hyp_58940 : CoreArithmeticNs3170 sumDef_200) (ht : τ (sumDef_200 0) ≠ ι (sumDef_200 0)) (absSumDef_12 : ℕ) (h_le_hyp_4358 : 1024 ≤ absSumDef_12)
    (hh : ¬ affineHeight (sumDef_200 0) ≤ (Core.abelianHeightsDef_240 absSumDef_12 : ℝ)) (h_not_hyp_146 : ¬ Core.MatrixLinearNs1300 sumDef_200 (Core.abelianHeightsDef_240 absSumDef_12)) (h_poly_hyp_20 : ℝ)
    (hB : Height.logHeight (G.abelianHeightsDef_340 sumDef_200) / (Module.finrank ℚ E : ℝ) ≤ h_poly_hyp_20)
    (P : Finset ℕ) (polynomial_rings_lt_lem_158 : ℕ → HeightOneSpectrum (𝓞 (ArtinGaloisFramesNs ι τ))) (hinj : Set.InjOn polynomial_rings_lt_lem_158 P)
    (diff_on_diff_exists_lem_8 : ∀ p ∈ P, Real.log p ≤
      Real.log (Core.primeSpectrumPrimeSpectrumDef_4 (polynomial_rings_lt_lem_158 p) (ArtinGaloisFramesNs.right ι τ (sumDef_200 0) - ArtinGaloisFramesNs.left ι τ (sumDef_200 0)))⁻¹)
    (hT : ∀ p ∈ P, ∀ k ≤ Core.abelianHeightsDef_240 absSumDef_12,
      Core.WittSubspaceNs48 (polynomial_rings_lt_lem_158 p) (fun i => ArtinGaloisFramesNs.left ι τ (sumDef_200 i)) (fun i => ArtinGaloisFramesNs.right ι τ (sumDef_200 i)) k) :
    ∑ p ∈ P, Real.log p ≤
      (Module.finrank ℚ (ArtinGaloisFramesNs ι τ) : ℝ) * (2 * h_poly_hyp_20 / absSumDef_12 + (Core.abelianHeightsDef_240 absSumDef_12 : ℝ)) := by
  classical
  set artinGaloisDef_1050 : Fin 5 → ArtinGaloisFramesNs ι τ := fun i => ArtinGaloisFramesNs.left ι τ (sumDef_200 i) with polynomial_rings_eq_lem_5492
  set h_step_hyp_21458 : Fin 5 → ArtinGaloisFramesNs ι τ := fun i => ArtinGaloisFramesNs.right ι τ (sumDef_200 i) with h_eq_hyp_6618
  have gy : CoreArithmeticNs3170 artinGaloisDef_1050 := (h_step_hyp_51080 E (ArtinGaloisFramesNs ι τ) (ArtinGaloisFramesNs.left ι τ) sumDef_200 0).1.mpr h_step_hyp_58940
  have submoduleDef_162 : CoreArithmeticNs3170 h_step_hyp_21458 := (h_step_hyp_51080 E (ArtinGaloisFramesNs ι τ) (ArtinGaloisFramesNs.right ι τ) sumDef_200 0).1.mpr h_step_hyp_58940
  have ht' : h_step_hyp_21458 0 - artinGaloisDef_1050 0 ≠ 0 := by
    intro h0
    apply ht
    have := congrArg Subtype.val (sub_eq_zero.mp h0)
    exact this
  have h_eq_hyp_4166 : (0 : ℝ) < Module.finrank ℚ (ArtinGaloisFramesNs ι τ) := by exact_mod_cast Module.finrank_pos
  have h_finrank_lt_hyp_2 : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hK : (0 : ℝ) < absSumDef_12 := by exact_mod_cast (show (0 : ℕ) < absSumDef_12 by omega)
  rcases h_step_hyp_54766 (ArtinGaloisFramesNs ι τ) artinGaloisDef_1050 h_step_hyp_21458 gy submoduleDef_162 ht' absSumDef_12 h_le_hyp_4358 with h1 | h1 | h1
  · exfalso; apply hh
    rwa [show artinGaloisDef_1050 0 = ArtinGaloisFramesNs.left ι τ (sumDef_200 0) from rfl, AbelianHeightsNs446.G.abelian_heights_eq_lem_3204] at h1
  · exfalso; exact h_not_hyp_146 ((h_step_hyp_51080 E (ArtinGaloisFramesNs ι τ) (ArtinGaloisFramesNs.left ι τ) sumDef_200 _).2.mp h1)
  · have hS := h1 (P.image polynomial_rings_lt_lem_158) (by
      intro w hw k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact hT p hp k hk)
    have h_eq_hyp_7082 := AbelianHeightsNs446.G.abelian_heights_eq_lem_746 E (ArtinGaloisFramesNs ι τ) (ArtinGaloisFramesNs.left ι τ) (Fin 6) (G.abelianHeightsDef_340 sumDef_200) (abelian_heights_ne_zero_lem_176 sumDef_200)
    have hq3 := AbelianHeightsNs446.G.abelian_heights_eq_lem_746 E (ArtinGaloisFramesNs ι τ) (ArtinGaloisFramesNs.right ι τ) (Fin 6) (G.abelianHeightsDef_340 sumDef_200) (abelian_heights_ne_zero_lem_176 sumDef_200)
    rw [abelian_heights_eq_lem_2072] at h_eq_hyp_7082 hq3
    have h4 := h_step_hyp_41708 (ArtinGaloisFramesNs ι τ) artinGaloisDef_1050 h_step_hyp_21458
    have core_arithmetic_eq_lem_15176 : Height.logHeight (Core.primeSpectrumDef_30 artinGaloisDef_1050 h_step_hyp_21458) / (Module.finrank ℚ (ArtinGaloisFramesNs ι τ) : ℝ) ≤ 2 * h_poly_hyp_20 := by
      rw [div_le_iff₀ h_eq_hyp_4166]
      have e1 : Height.logHeight (G.abelianHeightsDef_340 artinGaloisDef_1050) =
          Height.logHeight (G.abelianHeightsDef_340 sumDef_200) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (ArtinGaloisFramesNs ι τ) := by
        rw [← h_eq_hyp_7082, div_mul_cancel₀ _ h_eq_hyp_4166.ne']
      have e2 : Height.logHeight (G.abelianHeightsDef_340 h_step_hyp_21458) =
          Height.logHeight (G.abelianHeightsDef_340 sumDef_200) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (ArtinGaloisFramesNs ι τ) := by
        rw [← hq3, div_mul_cancel₀ _ h_eq_hyp_4166.ne']
      nlinarith
    have hsum : ∑ p ∈ P, Real.log p ≤ ∑ w ∈ P.image polynomial_rings_lt_lem_158, Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w (h_step_hyp_21458 0 - artinGaloisDef_1050 0))⁻¹ := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_le_sum diff_on_diff_exists_lem_8
    rw [← Finset.sum_div] at hS
    rw [div_le_iff₀ h_eq_hyp_4166] at hS
    have : Height.logHeight (Core.primeSpectrumDef_30 artinGaloisDef_1050 h_step_hyp_21458) / (Module.finrank ℚ (ArtinGaloisFramesNs ι τ) : ℝ) / (absSumDef_12 : ℝ) ≤
        2 * h_poly_hyp_20 / absSumDef_12 := div_le_div_of_nonneg_right core_arithmetic_eq_lem_15176 hK.le
    nlinarith

theorem log_sum_le_of_card_lem_4 {Z : Type} [DecidableEq Z] (Ps : Finset ℕ) (g : ℕ → Z) (D : ℕ)
    (hD : (Ps.image g).card ≤ D) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ Ps.image g, ∑ p ∈ Ps with g p = z, Real.log p ≤ B) :
    ∑ p ∈ Ps, Real.log p ≤ D * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Ps.image g) (g := g)
    (fun p hp => Finset.mem_image_of_mem g hp)]
  calc _ ≤ ∑ _z ∈ Ps.image g, B := Finset.sum_le_sum hB
    _ = (Ps.image g).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact_mod_cast hD

section h_step_hyp_12924

variable {F : Type} [Field F] [NumberField F]

theorem abelian_heights_le_of_prime_spectrum_lem_18 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (a + b) ≤ max (Core.primeSpectrumPrimeSpectrumDef_4 w a) (Core.primeSpectrumPrimeSpectrumDef_4 w b) := by
  rw [AbelianHeightsNs240.prime_spectrum_fin_place_val_lt_lem, AbelianHeightsNs240.prime_spectrum_fin_place_val_lt_lem, AbelianHeightsNs240.prime_spectrum_fin_place_val_lt_lem]
  exact FinitePlace.add_le _ _ _

theorem prime_spectrum_lt_lem (w : HeightOneSpectrum (𝓞 F)) (a : F) : Core.primeSpectrumPrimeSpectrumDef_4 w (-a) = Core.primeSpectrumPrimeSpectrumDef_4 w a :=
  AbsoluteValue.map_neg _ a

theorem abelian_heights_eq_of_prime_spectrum_lem_20 (w : HeightOneSpectrum (𝓞 F)) {a b : F} (hb : Core.primeSpectrumPrimeSpectrumDef_4 w b = 1)
    (hab : Core.primeSpectrumPrimeSpectrumDef_4 w (a - b) < 1) : Core.primeSpectrumPrimeSpectrumDef_4 w a = 1 := by
  have h1 : Core.primeSpectrumPrimeSpectrumDef_4 w a ≤ 1 := by
    have := abelian_heights_le_of_prime_spectrum_lem_18 w (a - b) b
    rw [sub_add_cancel, hb] at this
    exact this.trans (max_le hab.le le_rfl)
  have h2 : 1 ≤ Core.primeSpectrumPrimeSpectrumDef_4 w a := by
    have := abelian_heights_le_of_prime_spectrum_lem_18 w (-(a - b)) a
    rw [neg_sub, sub_add_cancel, hb] at this
    have hba : Core.primeSpectrumPrimeSpectrumDef_4 w (b - a) < 1 := by rw [← neg_sub, prime_spectrum_lt_lem]; exact hab
    rcases le_max_iff.mp this with h | h
    · exact absurd h (not_le.mpr hba)
    · exact h
  exact le_antisymm h1 h2

end h_step_hyp_12924

end

end AbelianHeightsNs446.F.AbelianHeightsNs432
