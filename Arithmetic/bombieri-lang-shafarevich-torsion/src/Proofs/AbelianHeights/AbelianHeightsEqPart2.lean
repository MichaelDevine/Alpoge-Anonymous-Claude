module
public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain Module

section WittSubspaceNs1140

variable {L : Type} [Field L] [NumberField L]

private theorem abelian_heights_eq_lem_956 (w : HeightOneSpectrum (𝓞 L)) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrder w (x * y) = placeOrder w x + placeOrder w y := by
  unfold placeOrder
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem ideal_norm_ideal_ne_zero_lem_6 (w : HeightOneSpectrum (𝓞 L)) (x : L) (n : ℤ) :
    placeOrder w (x ^ n) = n * placeOrder w x := by
  unfold placeOrder
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem abelian_heights_eq_lem_2658 (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    placeOrder w x⁻¹ = -placeOrder w x := by
  unfold placeOrder
  rw [map_inv₀, WithZero.log_inv]

private theorem val_iff_of_prime_spectrum_lem_52 (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 < placeOrder w x ↔ w.valuation L x < 1 := by
  unfold placeOrder
  rw [neg_pos, WithZero.log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 hx), WithZero.exp_zero]

private theorem ideal_norm_ideal_ne_zero_of_prime_spectrum_lem (w : HeightOneSpectrum (𝓞 L)) :
    (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

private theorem ideal_norm_ideal_lt_lem (w : HeightOneSpectrum (𝓞 L)) :
    0 < placeOrder w (Ideal.absNorm w.asIdeal : L) := by
  rw [val_iff_of_prime_spectrum_lem_52 w (ideal_norm_ideal_ne_zero_of_prime_spectrum_lem w), ← map_natCast (algebraMap (𝓞 L) L)]
  exact (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)

variable {L' : Type} [Field L'] [NumberField L'] [Algebra L L']
  {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}

private theorem abelian_heights_iff_lem_60 (h : IsAbovePlace w w') {x : L} (hx : x ≠ 0) :
    0 < placeOrder w' (algebraMap L L' x) ↔ 0 < placeOrder w x := by
  rw [val_iff_of_prime_spectrum_lem_52 _ ((map_ne_zero _).2 hx), val_iff_of_prime_spectrum_lem_52 _ hx, h]

private theorem abelian_heights_eq_zero_lem_162 (h : IsAbovePlace w w') {x : L} (hx : x ≠ 0)
    (h0 : placeOrder w x = 0) : placeOrder w' (algebraMap L L' x) = 0 := by
  rcases lt_trichotomy (placeOrder w' (algebraMap L L' x)) 0 with hlt | heq | hgt
  · have hinv : 0 < placeOrder w' (algebraMap L L' x⁻¹) := by
      rw [map_inv₀, abelian_heights_eq_lem_2658]
      omega
    rw [abelian_heights_iff_lem_60 h (inv_ne_zero hx), abelian_heights_eq_lem_2658] at hinv
    omega
  · exact heq
  · rw [abelian_heights_iff_lem_60 h hx] at hgt
    omega

private theorem abelian_heights_eq_lem_1152 (h : IsAbovePlace w w') {x N : L} (hx : x ≠ 0)
    (hN : N ≠ 0) :
    placeOrder w' (algebraMap L L' x) * placeOrder w N =
      placeOrder w x * placeOrder w' (algebraMap L L' N) := by
  have hx' : algebraMap L L' x ≠ 0 := (map_ne_zero _).2 hx
  have hN' : algebraMap L L' N ≠ 0 := (map_ne_zero _).2 hN
  have hy : x ^ placeOrder w N * N ^ (-placeOrder w x) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hN)
  have h0 : placeOrder w (x ^ placeOrder w N * N ^ (-placeOrder w x)) = 0 := by
    rw [abelian_heights_eq_lem_956 w (zpow_ne_zero _ hx) (zpow_ne_zero _ hN), ideal_norm_ideal_ne_zero_lem_6, ideal_norm_ideal_ne_zero_lem_6]
    ring
  have h1 := abelian_heights_eq_zero_lem_162 (L' := L') h hy h0
  rw [map_mul, map_zpow₀, map_zpow₀, abelian_heights_eq_lem_956 w' (zpow_ne_zero _ hx') (zpow_ne_zero _ hN'),
    ideal_norm_ideal_ne_zero_lem_6, ideal_norm_ideal_ne_zero_lem_6] at h1
  linear_combination h1

private theorem abelian_heights_eq_lem_1712 {x y : L'} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedLogAbs w w' (x * y) = normalizedLogAbs w w' x + normalizedLogAbs w w' y := by
  unfold normalizedLogAbs
  rw [abelian_heights_eq_lem_956 w' hx hy]
  push_cast
  ring

private theorem ideal_norm_ideal_log_eq_lem_4 (h : IsAbovePlace w w') {c : L} (hc : c ≠ 0) :
    normalizedLogAbs w w' (algebraMap L L' c) =
      -((placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) := by
  have hN := ideal_norm_ideal_ne_zero_of_prime_spectrum_lem w
  have h_lt_hyp_1972 : 0 < placeOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) :=
    (abelian_heights_iff_lem_60 h hN).2 (ideal_norm_ideal_lt_lem w)
  have key : (placeOrder w' (algebraMap L L' c) : ℝ) * placeOrder w (Ideal.absNorm w.asIdeal : L) =
      placeOrder w c * placeOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) := by
    exact_mod_cast abelian_heights_eq_lem_1152 h hc hN
  have coeff_ne_zero_of_val_lem : (placeOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) : ℝ) ≠ 0 := by
    exact_mod_cast h_lt_hyp_1972.ne'
  unfold normalizedLogAbs
  rw [key, mul_div_assoc, div_self coeff_ne_zero_of_val_lem, mul_one, neg_mul]

end WittSubspaceNs1140

private theorem abelian_heights_iff_lem_42 {g : ℕ} {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') {b : K'} (hb : b ≠ 0) (x : K') (ω : ⋀[K']^g Ω[K'⁄L']) :
    InLogLattice O x (b • ω) ↔ InLogLattice O (x * b⁻¹) ω := by
  constructor
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    calc ω = b⁻¹ • (b • ω) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      _ = _ := by rw [hω, smul_smul, mul_comm]
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    rw [hω, smul_smul, mul_comm x, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]

private theorem abelian_heights_eq_of_prime_spectrum_lem_22 (hF : IsPolynomialRingsNeZeroPred36) {g : ℕ} {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g) {c : L} (hc : c ≠ 0)
    (w : HeightOneSpectrum (𝓞 L)) {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L']
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K') :
    (m.smul c hc).primeSpectrumDef_46 w w' O =
      (fun t => t + normalizedLogAbs w w' (algebraMap L L' c)) '' m.primeSpectrumDef_46 w w' O := by
  have sumDef_264 := hF g L K m c hc L' K'
  have ha : algebraMap L L' c ≠ 0 := (map_ne_zero _).2 hc
  have hb : algebraMap L K' c = algebraMap L' K' (algebraMap L L' c) :=
    IsScalarTower.algebraMap_apply L L' K' c
  have polynomial_rings_eq_lem_496 : algebraMap L' K' (algebraMap L L' c) ≠ 0 := (map_ne_zero _).2 ha
  ext t
  simp only [AbelianHeightsNs168.primeSpectrumDef_46, Set.mem_ofPred_eq, Set.mem_image]
  rw [sumDef_264, hb]
  constructor
  · rintro ⟨c', hc', h_step_hyp_7594, rfl⟩
    have prop_fld_290 : c' * (algebraMap L L' c)⁻¹ ≠ 0 := mul_ne_zero hc' (inv_ne_zero ha)
    refine ⟨normalizedLogAbs w w' (c' * (algebraMap L L' c)⁻¹), ⟨_, prop_fld_290, ?_, rfl⟩, ?_⟩
    · rw [abelian_heights_iff_lem_42 O polynomial_rings_eq_lem_496] at h_step_hyp_7594
      rwa [map_mul, map_inv₀]
    · rw [← abelian_heights_eq_lem_1712 prop_fld_290 ha, inv_mul_cancel_right₀ ha]
  · rintro ⟨s, ⟨c'', prop_fld_290, h_step_hyp_7594, rfl⟩, rfl⟩
    refine ⟨c'' * algebraMap L L' c, mul_ne_zero prop_fld_290 ha, ?_, (abelian_heights_eq_lem_1712 prop_fld_290 ha).symm⟩
    rw [abelian_heights_iff_lem_42 O polynomial_rings_eq_lem_496, map_mul, mul_inv_cancel_right₀ polynomial_rings_eq_lem_496]
    exact h_step_hyp_7594

private def abelianHeightsDef_822 (r : ℝ) : EReal ≃o EReal where
  toFun x := x + r
  invFun x := x - r
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' := (EReal.addLECancellable_coe r).add_le_add_iff_right

private theorem abelian_heights_eq_lem_2856 (r : ℝ) (x : EReal) : abelianHeightsDef_822 r x = x + r := rfl

theorem abelian_heights_eq_lem_220 : IsPolynomialRingsEqPred884 := by
  intro hF g L K _ _ _ _ m c hc w
  rw [← abelian_heights_eq_lem_2856]
  unfold AbelianHeightsNs168.PrimeSpectrumInjPrimeSpectrumStruct
  simp only [OrderIso.map_iInf, OrderIso.map_iSup]
  refine iInf_congr fun L' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun K' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun w' =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun hw => iSup_congr fun O =>
    iSup_congr fun _ => iSup_congr fun _ => ?_
  rw [abelian_heights_eq_of_prime_spectrum_lem_22 hF m hc w w' O, ideal_norm_ideal_log_eq_lem_4 hw hc, OrderIso.map_sInf,
    ← sInf_image, Set.image_image, Set.image_image]
  congr 1

end Arithmetic2.AbelianHeights
