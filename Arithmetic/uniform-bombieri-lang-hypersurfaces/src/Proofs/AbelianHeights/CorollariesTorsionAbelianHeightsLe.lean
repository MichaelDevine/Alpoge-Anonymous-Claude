module
public import Proofs.AbelianHeights.CorollariesAbelianHeights154
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart36
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section h_step_hyp_43856

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma abelian_heights_le_of_val_lem_4 {x : K} (h : u.valuation K x ≤ 1) :
    0 ≤ valPrimeSpectrumDef_6 u x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valPrimeSpectrumDef_6]
  have core_arithmetic_eq_lem_15176 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log core_arithmetic_eq_lem_15176, WithZero.exp_zero]
    exact h
  unfold valPrimeSpectrumDef_6
  omega

private lemma abelian_heights_eq_zero_of_val_lem_4 {x : K} (h : u.valuation K x = 1) :
    valPrimeSpectrumDef_6 u x = 0 := by
  simp [valPrimeSpectrumDef_6, h]

private lemma val_eq_lem_126 {x : K} (hx : x ≠ 0) (h : valPrimeSpectrumDef_6 u x = 0) :
    u.valuation K x = 1 := by
  have core_arithmetic_eq_lem_15176 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [valPrimeSpectrumDef_6] using h
  rw [← WithZero.exp_log core_arithmetic_eq_lem_15176, hl, WithZero.exp_zero]

private lemma val_le_lem_232 (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

end h_step_hyp_43856

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma abelian_heights_prop_lem_640 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma abelian_heights_prop_lem_320 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) :
    WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  · rw [WeierstrassCurve.Affine.Point.map_some]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _

end Torsion

private lemma abelian_heights_eq_lem_1316 {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = jInv W ^ 4 * (jInv W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : jInv W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [jInv, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, jInv]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma val_eq_of_prime_spectrum_lem_48 {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) {x : F} (hx : v.valuation F x = 1) :
    w.valuation L (algebraMap F L x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact zero_ne_one hx
  refine val_eq_lem_126 w ((map_ne_zero _).2 hx0) ?_
  rw [abelian_heights_eq_of_prime_spectrum_lem_44 hwv, abelian_heights_eq_zero_of_val_lem_4 v hx, mul_zero]

theorem abelian_heights_prop_of_prime_spectrum_prime_lem_14
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (val_fld_4384 : IsPrimeZmodEqPred12) (h_step_hyp_20798 : IsPrimeZmodExistsPred22)
    (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250)
    (h_step_hyp_9322 : PolyIdealHasSumStruct2) (h_lt_hyp_898 : PolyIdealHasSumStruct)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (hj₁ : v.valuation F (jInv W) ≤ 1) (prop_fld_236 : ¬ v.valuation F (jInv W) < 1)
    (hj₂ : ¬ v.valuation F (jInv W - 1728) < 1) {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : IsInertiaAt w σ) (hM : AbelianHeightsOrderNs P.e σ M) :
    ∃ s : ZMod p, M = s • 1 := by
  have hj : 0 ≤ valPrimeSpectrumDef_6 v (jInv W) := abelian_heights_le_of_val_lem_4 v hj₁
  have h_ne_hyp_74 : v.valuation F (jInv W) = 1 := le_antisymm hj₁ (not_lt.1 prop_fld_236)
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    exact_mod_cast val_le_lem_232 v 1728
  have h_val_hyp_270 : v.valuation F (jInv W - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hj₁ h1728)) (not_lt.1 hj₂)
  obtain ⟨combinatoricsGraphDef_230, h_lt_hyp_4⟩ : ∃ combinatoricsGraphDef_230 : L, combinatoricsGraphDef_230 = algebraMap F L (jInv W) := ⟨_, rfl⟩
  have h_step_hyp_29518 : w.valuation L combinatoricsGraphDef_230 = 1 := by rw [h_lt_hyp_4]; exact val_eq_of_prime_spectrum_lem_48 hwv h_ne_hyp_74
  have h_val_hyp_316 : w.valuation L (combinatoricsGraphDef_230 - 1728) = 1 := by
    rw [h_lt_hyp_4, ← map_ofNat (algebraMap F L) 1728, ← map_sub]
    exact val_eq_of_prime_spectrum_lem_48 hwv h_val_hyp_270
  set X : (Fin 2 → ZMod p) → L := fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 with hX
  set C : L := algebraMap F L (W.c₄ * W.c₆ / W.Δ) with hC
  set D : L := algebraMap F L W.Δ ^ 2 with hD
  have h_eq_hyp_92 : C ^ 12 = combinatoricsGraphDef_230 ^ 4 * (combinatoricsGraphDef_230 - 1728) ^ 6 / D := by
    rw [hC, ← map_pow, abelian_heights_eq_lem_1316 W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, h_lt_hyp_4]
  have h_step_hyp_35444 : w.valuation L (C ^ 12) * w.valuation L D = 1 := by
    have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
    rw [← map_mul, h_eq_hyp_92, div_mul_cancel₀ _ hD0, map_mul, map_pow, map_pow, h_step_hyp_29518, h_val_hyp_316]
    simp
  have hint : ∀ a, a ≠ 0 → w.valuation L (C * X a) ≤ 1 := by
    intro a ha
    have hY := abelian_heights_prop_of_prime_spectrum_prime_lem h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 hΔ hp hζ P hwv h_le_hyp_9886
      hj a ha
    have h12 : w.valuation L ((C * X a) ^ 12) ≤ 1 := by
      have e : (C * X a) ^ 12 = C ^ 12 * D * (X a ^ 12 / D) := by
        have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
        field_simp
      rw [e, map_mul, map_mul, h_step_hyp_35444, one_mul]
      exact hY
    rw [map_pow] at h12
    exact (pow_le_one_iff (by norm_num)).1 h12
  have h_step_hyp_59742 : ∀ a, σ (X a) = X (M.mulVec a) := by
    intro a
    simp only [hX]
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← abelian_heights_prop_lem_640 σ, hM a]
  have h_eq_hyp_3334 : ∀ a, a ≠ 0 → w.valuation L (C * X (M.mulVec a) - C * X a) < 1 := by
    intro a ha
    have h := hσ (C * X a) (hint a ha)
    rwa [map_mul, hC, AlgEquiv.commutes, ← hC, h_step_hyp_59742] at h
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w.valuation L (C * X a - C * X b) = 1 := by
    intro a b ha hb hab hab'
    have hU := abelian_heights_prop_of_prime_spectrum_prime_lem_2 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 hΔ hp hζ P hwv h_le_hyp_9886
      hj a b ha hb hab hab'
    have e : (C * X a - C * X b) ^ 12 =
        C ^ 12 * D * (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) := by
      have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
      rw [← hD]
      simp only [hX]
      field_simp
      ring
    have h12 : w.valuation L (C * X a - C * X b) ^ 12 = 1 := by
      rw [← map_pow, e, map_mul, map_mul, h_step_hyp_35444, one_mul, hU]
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 h12
  have matrix_linear_eq_lem_7668 : ∀ a, M.mulVec a = a ∨ M.mulVec a = -a := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · left
      simp
    have h_lt_hyp_1186 : M.mulVec a ≠ 0 := by
      intro h0
      have h := hM a
      rw [h0, map_zero] at h
      exact abelian_heights_prop_lem_320 σ
        (fun h' => ha (P.inj_eq_lem_460 (by rw [h', map_zero]))) h
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    have h1 := hsep _ _ h_lt_hyp_1186 ha coeff_ne_zero_of_val_lem.1 coeff_ne_zero_of_val_lem.2
    have h2 := h_eq_hyp_3334 a ha
    rw [h1] at h2
    exact lt_irrefl _ h2
  have h_le_hyp_1826 : 7 ≤ p := by omega
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := h_step_hyp_9506 p {1, -1} M 1 h_le_hyp_1826 hμ fun a => by
    rcases matrix_linear_eq_lem_7668 a with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, by simp [hMU]⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨-1, by simp [hMU]⟩

end Corollaries
