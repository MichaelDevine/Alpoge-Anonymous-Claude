module
public import Proofs.AbelianHeights.PrimeSpectrumFin

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain Module

section Valuation

variable {L' L'' : Type} [Field L'] [NumberField L'] [Field L''] [NumberField L''] [Algebra L' L'']
  {w' : HeightOneSpectrum (𝓞 L')} {w'' : HeightOneSpectrum (𝓞 L'')}

private theorem val_iff_of_prime_spectrum_lem_18 (h : IsAbovePlace w' w'') (c : L') :
    w''.valuation L'' (algebraMap L' L'' c) ≤ 1 ↔ w'.valuation L' c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have prop_fld_290 : algebraMap L' L'' c ≠ 0 := (map_ne_zero _).2 hc
  rw [← not_lt, ← not_lt, Valuation.one_lt_val_iff _ hc, Valuation.one_lt_val_iff _ prop_fld_290,
    ← map_inv₀ (algebraMap L' L'') c, h]

private theorem val_eq_of_prime_spectrum_lem_48 (h : IsAbovePlace w' w'') {u : L'}
    (hu : w'.valuation L' u = 1) : w''.valuation L'' (algebraMap L' L'' u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have abs_sum_le_lem_246 : w''.valuation L'' (algebraMap L' L'' u) ≠ 0 := by simpa using hu0
  refine le_antisymm ((val_iff_of_prime_spectrum_lem_18 h u).2 hu.le) ?_
  have hinv := (val_iff_of_prime_spectrum_lem_18 h u⁻¹).2 (by rw [map_inv₀, hu, inv_one])
  rw [map_inv₀, map_inv₀] at hinv
  exact (inv_le_one₀ (zero_lt_iff.2 abs_sum_le_lem_246)).1 hinv

private theorem ideal_eq_of_prime_spectrum_lem_36 (h : IsAbovePlace w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) (x : L') :
    placeOrder w'' (algebraMap L' L'' x) =
      placeOrder w' x * placeOrder w'' (algebraMap L' L'' π) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [placeOrder]
  have nat_deg_lt_fld_2 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  set k := placeOrder w' x with hk
  have hvx : w'.valuation L' x = WithZero.exp (-k) := by
    rw [hk, placeOrder, neg_neg, WithZero.exp_log (by simpa using hx)]
  have hu : w'.valuation L' (x * (π ^ k)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, hπ, hvx, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  have hx' : x = x * (π ^ k)⁻¹ * π ^ k := (inv_mul_cancel_right₀ (zpow_ne_zero k nat_deg_lt_fld_2) x).symm
  have core_arithmetic_eq_lem_15176 : w''.valuation L'' (algebraMap L' L'' x) =
      w''.valuation L'' (algebraMap L' L'' π) ^ k := by
    conv_lhs => rw [hx']
    rw [map_mul, map_mul, val_eq_of_prime_spectrum_lem_48 h hu, one_mul, map_zpow₀, map_zpow₀]
  rw [placeOrder, core_arithmetic_eq_lem_15176, WithZero.log_zpow, smul_eq_mul, placeOrder, mul_neg]

private theorem abelian_heights_ne_zero_of_val_lem_2 (h : IsAbovePlace w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) :
    placeOrder w'' (algebraMap L' L'' π) ≠ 0 := by
  have nat_deg_lt_fld_2 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have abs_sum_le_lem_246 : w''.valuation L'' (algebraMap L' L'' π) ≠ 0 := by simpa using nat_deg_lt_fld_2
  have hlt : w''.valuation L'' (algebraMap L' L'' π) < 1 :=
    (h π).2 (by rw [hπ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))
  intro h0
  have diff_on_diff_exists_lem_8 : WithZero.log (w''.valuation L'' (algebraMap L' L'' π)) = 0 := by
    simpa [placeOrder] using h0
  rw [← WithZero.exp_log abs_sum_le_lem_246, diff_on_diff_exists_lem_8, WithZero.exp_zero] at hlt
  exact lt_irrefl _ hlt

private theorem ideal_norm_ideal_log_eq_lem_4 {L : Type} [Field L] [NumberField L] [Algebra L L']
    [Algebra L L''] [IsScalarTower L L' L''] (w : HeightOneSpectrum (𝓞 L))
    (h : IsAbovePlace w' w'') (c : L') :
    normalizedLogAbs w w'' (algebraMap L' L'' c) = normalizedLogAbs w w' c := by
  obtain ⟨π, hπ⟩ := w'.valuation_exists_uniformizer L'
  have he : (placeOrder w'' (algebraMap L' L'' π) : ℝ) ≠ 0 := by
    exact_mod_cast abelian_heights_ne_zero_of_val_lem_2 h hπ
  unfold normalizedLogAbs
  rw [IsScalarTower.algebraMap_apply L L' L'', ideal_eq_of_prime_spectrum_lem_36 h hπ c,
    ideal_eq_of_prime_spectrum_lem_36 h hπ (algebraMap L L' (Ideal.absNorm w.asIdeal : L))]
  push_cast
  rw [mul_right_comm (placeOrder w' c : ℝ), mul_div_mul_right _ _ he]

end Valuation

section WittSubspaceWeightsNs4

variable {g : ℕ} (L' L'' K' K'' : Type) [Field L'] [Field L''] [Algebra L' L''] [Field K']
  [Field K''] [Algebra L' K'] [Algebra L'' K''] [Algebra K' K''] [Algebra L' K'']
  [IsScalarTower L' L'' K''] [IsScalarTower L' K' K'']

private def abelianHeightsDef_678 : Ω[K''⁄L''] [⋀^Fin g]→ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  { (exteriorPower.ιMulti K'' g).toMultilinearMap.restrictScalars K' with
    map_eq_zero_of_eq' := fun v _ _ h hij =>
      (exteriorPower.ιMulti K'' g).map_eq_zero_of_eq v h hij }

private def abelianHeightsDef_540 : ⋀[K']^g Ω[K'⁄L'] →ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  exteriorPower.alternatingMapLinearEquiv
    ((abelianHeightsDef_678 (g := g) L'' K' K'').compLinearMap
      (KaehlerDifferential.map L' L'' K' K''))

private theorem abelian_heights_eq_lem_1472 (v : Fin g → Ω[K'⁄L']) :
    abelianHeightsDef_540 L' L'' K' K'' (exteriorPower.ιMulti K' g v) =
      exteriorPower.ιMulti K'' g (fun i => KaehlerDifferential.map L' L'' K' K'' (v i)) := by
  rw [abelianHeightsDef_540, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem abelian_heights_eq_lem_1308 (a : K') (x : ⋀[K']^g Ω[K'⁄L']) :
    abelianHeightsDef_540 L' L'' K' K'' (a • x) = algebraMap K' K'' a • abelianHeightsDef_540 L' L'' K' K'' x := by
  rw [map_smul, algebraMap_smul]

private theorem abelian_heights_eq_lem_478 (u : K'ˣ) :
    KaehlerDifferential.map L' L'' K' K'' ((u : K')⁻¹ • KaehlerDifferential.D L' K' u) =
      ((Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) : K'')⁻¹ •
        KaehlerDifferential.D L'' K'' (Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) := by
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul K'', map_inv₀]
  rfl

private theorem abelian_heights_prop_lem_244 (h_step_hyp_15784 : ValuationSubring K'') (c : K')
    (ω : ⋀[K']^g Ω[K'⁄L']) (h : InLogLattice (h_step_hyp_15784.comap (algebraMap K' K'')) c ω) :
    InLogLattice h_step_hyp_15784 (algebraMap K' K'' c) (abelianHeightsDef_540 L' L'' K' K'' ω) := by
  obtain ⟨n, a, u, ha, rfl⟩ := h
  refine ⟨n, fun j => algebraMap K' K'' (a j),
    fun j i => Units.map (algebraMap K' K'').toMonoidHom (u j i), fun j => ha j, ?_⟩
  rw [abelian_heights_eq_lem_1308, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abelian_heights_eq_lem_1308, abelian_heights_eq_lem_1472]
  congr 2
  funext i
  exact abelian_heights_eq_lem_478 L' L'' K' K'' (u j i)

private theorem abelian_heights_eq_lem_1390 {L K : Type} [Field L] [Field K] [Algebra L K] [Algebra K K']
    [Algebra K K''] [IsScalarTower K K' K''] (m : AbelianHeightsNs168 L K g) :
    abelianHeightsDef_540 L' L'' K' K'' (m.primeSpectrumCoeffDef L' K') = m.primeSpectrumCoeffDef L'' K'' := by
  simp only [AbelianHeightsNs168.primeSpectrumCoeffDef, abelian_heights_eq_lem_1308, abelian_heights_eq_lem_1472, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply]

end WittSubspaceWeightsNs4

theorem val_iff_lem_360 : IsPrimeSpectrumEqPred := by
  intro g L K _ _ _ _ m w ℓ L' L'' _ _ _ _ _ _ _ _ K' K'' _ _ _ _ _ _ _ _ _ _ _ w' w'' h_step_hyp_15784 hw hO hℓ
  have hmem : ∀ c : L', algebraMap L' K' c ∈ h_step_hyp_15784.comap (algebraMap K' K'') ↔
      w'.valuation L' c ≤ 1 := by
    intro c
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply L' L'' K'', hO, val_iff_of_prime_spectrum_lem_18 hw]
  refine ⟨hmem, ?_⟩
  rintro t ⟨c, hc, h_step_hyp_7594, rfl⟩
  rw [← ideal_norm_ideal_log_eq_lem_4 w hw c]
  apply hℓ
  refine ⟨algebraMap L' L'' c, (map_ne_zero _).2 hc, ?_, rfl⟩
  have mvpoly_poly_coeff_eq_lem_106 := abelian_heights_prop_lem_244 L' L'' K' K'' h_step_hyp_15784 _ _ h_step_hyp_7594
  rwa [abelian_heights_eq_lem_1390, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply L' L'' K''] at mvpoly_poly_coeff_eq_lem_106

end Arithmetic2.AbelianHeights
