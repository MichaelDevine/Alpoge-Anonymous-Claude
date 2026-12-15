module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.AbelianHeights.CorollariesHelpersLePrimeSpectrum
public import Proofs.ComplexAnalytic.ConvexMeasureNs62ComplexAnalyticEq
public import Proofs.CombinatoricsGraph.ConvexMeasureNs62Prime128
public import Proofs.AbelianHeights.ConvexMeasureNs62EqPrimeSpectrum
public import Proofs.CombinatoricsGraph.ConvexMeasureNs62CardCoeffNorm
public import Proofs.AbelianHeights.ConvexMeasureNs62LtPrimeSpectrumPart2
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsLt
public import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticLe

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma abelian_heights_prop_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {z : ℂ}
    (hz : z ∈ matrixZmodPrimeDef p) : IsIntegral ℤ z := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : matrixZmodPrimeDef p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma abelian_heights_mem_of_prime_lem_14 {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (κ' : K →+* ℂ) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∀ x ∈ matrixZmodPrimeDef p, x ∈ κ'.fieldRange := by
  have h1 : IsPrimitiveRoot (κ' ζ) p := hζ.map_of_injective κ'.injective
  have deriv_coeff_nat_deg_le_lem_6 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one deriv_coeff_nat_deg_le_lem_6
  have hle : matrixZmodPrimeDef p ≤ κ'.fieldRange.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    show z ∈ κ'.fieldRange
    exact RingHom.mem_fieldRange.2 ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  exact fun x hx => hle hx

private lemma coeff_nat_deg_dvd_of_mvpoly_poly_lem {R' K E : Type*} [CommRing R'] [Field K] [Field E] (σ : K →+* E)
    (f : R' →+* K) (Q : Polynomial (MvPolynomial (Fin 2) R')) (x₀ x₁ y : K) (e : ℕ)
    (log_height_le_lem_26 : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (mvpolyPolyDef_586 f Q x₀).coeff i)
    (hy : (coeffNatDegSumDef_4 (mvpolyPolyDef_586 f Q x₀) x₁ e).IsRoot y) :
    (∀ i, (X - C (σ x₁)) ^ ((Q.natDegree - i) * e) ∣ (mvpolyPolyDef_586 (σ.comp f) Q (σ x₀)).coeff i) ∧
      (coeffNatDegSumDef_4 (mvpolyPolyDef_586 (σ.comp f) Q (σ x₀)) (σ x₁) e).IsRoot (σ y) := by
  have mvpoly_poly_coeff_eq_lem_106 : (mvpolyPolyDef_586 f Q x₀).map (mapRingHom σ) = mvpolyPolyDef_586 (σ.comp f) Q (σ x₀) := by
    unfold mvpolyPolyDef_586
    rw [Polynomial.map_map]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · fin_cases i <;> simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [← mvpoly_poly_coeff_eq_lem_106, Polynomial.coeff_map]
    simpa using map_dvd (mapRingHom σ) (log_height_le_lem_26 i)
  · rw [← mvpoly_poly_coeff_eq_lem_106, ← polynomial_rings_eq_lem_5756]
    exact hy.map

private lemma abelian_heights_le_lem_226 {p N e E : ℕ} (hp : 10 ^ 40 ≤ p) (he : e ≤ 10 ^ 8 * N) {g : ℝ} (hg : 0 < g) :
    ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E)) ≤
      (E : ℝ) * ⌈g⌉₊ * ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  have h4 := core_arithmetic_le_lem_6636 hp
  have hN : (0 : ℝ) ≤ N := by positivity
  have matrix_linear_eq_zero_lem_1192 : (e : ℝ) ≤ 10 ^ 8 * N := by exact_mod_cast he
  have hX : (N : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 4) ≤
      (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hN]
  have hg' : g ≤ ⌈g⌉₊ := Nat.le_ceil g
  calc ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E))
        = E * g * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by push_cast; ring
    _ ≤ E * ⌈g⌉₊ * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by gcongr
    _ ≤ _ := by gcongr

theorem abelian_heights_prop_of_galois_prime_lem_2 {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] [Algebra L M'] [IsScalarTower L M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = discrMatrixDef (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = absZmodDef_24 k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (h_card_le_hyp_96 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : IsMvpolyPolyInfPlaceExistsPred4 L M W p κ ζ) (h_le_hyp_6852 : jInv W = j 0) (γ₀ : SL(2, ℤ)) (h_step_hyp_15398 : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (h_step_hyp_998 : ∀ c : ℕ, c = 0 ∨ c = 1728 → IsPrimeSpectrumZmodMemPred κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (h_step_hyp_3308 : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (discrMatrixDef (ofComplex z) - discrMatrixDef (τ 1)) ^ e * H z)
    (h_step_hyp_44916 : e ≤ A / p) (ρ : M') (hρ : κ' ρ = H (τ 1)) (h_lt_hyp_894 : ρ ≠ 0)
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ)
    (IsConvexMeasureExistsPred82 : ∀ w ∈ Z, valPrimeSpectrumDef_6 w (6 * p : L) = 0 ∧ 0 ≤ valPrimeSpectrumDef_6 w (j 0) ∧ 0 < g w ∧ g w ≤ valPrimeSpectrumDef_6 w (j 0 - j 1) ∧
             (∀ c : L, c = 0 ∨ c = 1728 → 0 < valPrimeSpectrumDef_6 w (j 0 - c) → g w ≤ valPrimeSpectrumDef_6 w (j 0 - c)) ∧
             ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
               ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    (∀ w' : HeightOneSpectrum (𝓞 M'), IsPrimeSpectrumLePred2 p A (2 * N) ρ
      (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) w'
      ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * ∑ w ∈ Z,
        if IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w then g w * primeSpectrumIdealPrimeSpectrumDef (F := L) w' else 0)) ∧
    ∀ σ : M' →+* ℂ, log ‖σ ρ‖ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) *
      (log⁺ ‖σ (algebraMap L M' (j 0))‖ + log⁺ ‖σ (algebraMap L M' (j 1))‖ + log p ^ 3) := by
  have hι : ∀ x : L, κ' (algebraMap L M' x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply L M M']
    exact (RingHom.congr_fun hκ' _).trans (RingHom.congr_fun h_card_le_hyp_96 x)
  have hE : ∀ x ∈ matrixZmodPrimeDef p, x ∈ κ'.fieldRange :=
    abelian_heights_mem_of_prime_lem_14 κ' (hζ.map_of_injective (algebraMap M M').injective)
  have hcoe : ∀ y : M', ((κ'.rangeRestrictFieldEquiv y : κ'.fieldRange) : ℂ) = κ' y := fun y =>
    RingHom.rangeRestrictFieldEquiv_apply_coe κ' y
  obtain ⟨Q, hQ, IsPolyCoeffNatDegLePred6, hφ⟩ := ConvexMeasureNs256.mvpoly_poly_le_of_matrix_prime_lem hR
  obtain ⟨φ₀, -, hφ₀, h_step_hyp_22848⟩ := hφ (RingEquiv.refl _)
  have hfac : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (matrixZmodPrimeDef p).subtype
      ![discrMatrixDef z₁, discrMatrixDef z₂]) = ∏ ψ ∈ Finset.univ.filter
        (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t), (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    have h := h_step_hyp_22848 z₁ z₂
    rw [RingEquiv.toRingHom_refl, RingHom.comp_id] at h
    simpa only [hφ₀ rfl] using h
  have hj0 : discrMatrixDef (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have h_eq_hyp_5364 : discrMatrixDef (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply ι.injective
    rw [h, map_ofNat]
  have hx : ∀ i, ((κ'.rangeRestrictFieldEquiv (algebraMap L M' (j i)) : κ'.fieldRange) : ℂ) =
      discrMatrixDef (τ i) := fun i => by rw [hcoe, hι, (hτ i).1]
  have h_le_hyp_12802 : H (τ 1) ∈ κ'.fieldRange := by
    rw [← hρ]
    exact RingHom.mem_fieldRange.2 ⟨ρ, rfl⟩
  have h_lt_hyp_1766 : (⟨H (τ 1), h_le_hyp_12802⟩ : κ'.fieldRange) = κ'.rangeRestrictFieldEquiv ρ :=
    Subtype.ext ((hcoe ρ).trans hρ).symm
  obtain ⟨log_height_le_lem_26, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := complex_analytic_prop_of_mvpoly_poly_lem_26 hR Q hQ hfac ψ hψ (τ 0) (τ 1) hj0 h_eq_hyp_5364 e hle
    H hH.continuousAt h_step_hyp_3308 κ'.fieldRange hE _ _ (hx 0) (hx 1) h_le_hyp_12802
  rw [h_lt_hyp_1766] at witt_subspace_prop_of_mvpoly_poly_lem_138
  have hsymm : ∀ y : M', κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (κ'.rangeRestrictFieldEquiv y) = y := fun y => κ'.rangeRestrictFieldEquiv.symm_apply_apply y
  refine ⟨fun w' => ?_, fun σ => ?_⟩
  · obtain ⟨h_step_hyp_42360, h_coeff_eq_hyp_52⟩ := coeff_nat_deg_dvd_of_mvpoly_poly_lem κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (primeDef_128 p κ'.fieldRange hE) Q _ _ _ e log_height_le_lem_26 witt_subspace_prop_of_mvpoly_poly_lem_138
    rw [hsymm, hsymm] at h_step_hyp_42360
    rw [hsymm, hsymm, hsymm] at h_coeff_eq_hyp_52
    have hθ : ∀ x, IsIntegral ℤ ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
        (primeDef_128 p κ'.fieldRange hE)) x) := fun x => by
      rw [← isIntegral_algHom_iff κ'.toIntAlgHom κ'.injective]
      have h : κ'.toIntAlgHom ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
          (primeDef_128 p κ'.fieldRange hE)) x) = (x : ℂ) := by
        show κ' (κ'.rangeRestrictFieldEquiv.symm (primeDef_128 p κ'.fieldRange hE x)) = (x : ℂ)
        rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
        rfl
      rw [h]
      exact abelian_heights_prop_of_prime_lem_16 x.2
    have hbase := abelian_heights_prop_of_mvpoly_poly_lem_32 w' _ hθ Q hQ A p IsPolyCoeffNatDegLePred6 _ _ e h_step_hyp_42360 ρ
      h_coeff_eq_hyp_52
    unfold IsPrimeSpectrumLePred2
    by_cases hex : ∃ w ∈ Z, IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w
    · obtain ⟨w, h_step_hyp_25176, hw'⟩ := hex
      have hsum : (∑ v ∈ Z, if IsPrimeSpectrumIdealPrimeSpectrumEqPred w' v then g v * (primeSpectrumIdealPrimeSpectrumDef (F := L) w' : ℝ)
          else 0) = g w * primeSpectrumIdealPrimeSpectrumDef (F := L) w' := by
        rw [Finset.sum_eq_single w]
        · simp [hw']
        · intro v _ hvw
          have core_arithmetic_eq_lem_15176 : ¬ IsPrimeSpectrumIdealPrimeSpectrumEqPred w' v := fun core_arithmetic_eq_lem_15176 => hvw (HeightOneSpectrum.ext (core_arithmetic_eq_lem_15176.symm.trans hw'))
          simp [core_arithmetic_eq_lem_15176]
        · intro h
          exact absurd h_step_hyp_25176 h
      let w'' : HeightOneSpectrum (𝓞 M) := HeightOneSpectrum.under (𝓞 M) w'
      have h₁ : IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w'' := rfl
      have h₂ : IsPrimeSpectrumIdealPrimeSpectrumEqPred w'' w := by
        show Ideal.comap _ (Ideal.comap _ _) = w.asIdeal
        rw [← hw', Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      have hloc := abelian_heights_prop_of_galois_prime_lem_14 ι hp τ j ξ hτ hζ h_card_le_hyp_96 hΔ P h_le_hyp_6852 γ₀ h_step_hyp_15398 κ' hκ' h_step_hyp_998 hR ψ hψ e
        hle H hH h_step_hyp_3308 ρ hρ h_lt_hyp_894 w w'' w' h₁ h₂ (g w) (IsConvexMeasureExistsPred82 w h_step_hyp_25176)
      have he : e ≤ 10 ^ 8 * N := h_step_hyp_44916.trans (Nat.div_le_of_le_mul (by
        calc A ≤ 10 ^ 8 * p * N := hR.pole
          _ = p * (10 ^ 8 * N) := by ring))
      have h_eq_hyp_1620 := abelian_heights_le_lem_226 (E := primeSpectrumIdealPrimeSpectrumDef (F := M) w' * primeSpectrumIdealPrimeSpectrumDef (F := L) w'')
        hp he (IsConvexMeasureExistsPred82 w h_step_hyp_25176).2.2.1
      have hpb : primeSpectrumPrimeSpectrumDef_8 p A w' (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) ≤ 0 := by
        unfold primeSpectrumPrimeSpectrumDef_8
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (add_nonpos (min_le_left _ _) (min_le_left _ _))
      rw [hsum, abelian_heights_prop_of_prime_spectrum_lem_50 w w'' w' h₁ h₂]
      linarith
    · have hsum : (∑ v ∈ Z, if IsPrimeSpectrumIdealPrimeSpectrumEqPred w' v then g v * (primeSpectrumIdealPrimeSpectrumDef (F := L) w' : ℝ)
          else 0) = 0 :=
        Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => by
          simp [show ¬ IsPrimeSpectrumIdealPrimeSpectrumEqPred w' v from fun h => hex ⟨v, core_arithmetic_eq_lem_15176, h⟩]
      rw [hsum, mul_zero, mul_zero, add_zero]
      exact hbase
  · have h := combinatorics_graph_prop_of_mvpoly_poly_lem_54 hp hR Q hQ
      (fun σ' => by
        obtain ⟨φ', h1, -, h3⟩ := hφ σ'
        exact ⟨φ', h1, h3⟩) κ'.fieldRange hE _ _ _ e log_height_le_lem_26 witt_subspace_prop_of_mvpoly_poly_lem_138
      (σ.comp κ'.rangeRestrictFieldEquiv.symm.toRingHom)
    simpa only [RingHom.comp_apply, hsymm] using h

end Corollaries.ConvexMeasureNs62
