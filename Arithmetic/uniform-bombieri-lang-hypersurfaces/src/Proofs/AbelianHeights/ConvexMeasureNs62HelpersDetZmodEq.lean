module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.AbelianHeights.CorollariesHelpersLePrimeSpectrum
public import Proofs.PolynomialRings.ConvexMeasureNs62MvpolyPoly586
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinearEqPart3
public import Proofs.PolynomialRings.ConvexMeasureNs62ZmodPrime18
public import Proofs.ComplexAnalytic.ConvexMeasureNs62ComplexAnalyticEqPart2
public import Proofs.PolynomialRings.ConvexMeasureNs62PolynomialRingsMvpoly
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart40

@[expose] public section

namespace Corollaries.ConvexMeasureNs62


open AbcStatement IsDedekindDomain NumberField Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma det_zmod_eq_lem_8 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [Matrix.SpecialLinearGroup.det_coe, map_one] at h
  exact h.symm

private lemma zmod_eq_lem_1018 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma zmod_eq_lem_456 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * g⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← zmod_eq_lem_1018, mul_inv_cancel]
  simp

private lemma zmod_eq_lem_878 (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, zmod_eq_lem_456, Matrix.one_mulVec]

private lemma zmod_ne_zero_lem_70 (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := fun h => ha (by
  have e := zmod_eq_lem_878 g⁻¹ a
  rw [inv_inv, h, Matrix.mulVec_zero] at e
  exact e.symm)

private lemma zmod_prop_lem_24 :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [deriv_coeff_nat_deg_le_lem_6, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [deriv_coeff_nat_deg_le_lem_6, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma abelian_heights_mem_lem_146 {M : Type} [Field M] {κ : M →+* ℂ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ p) (K : Subfield ℂ) (hK : ∀ x : M, κ x ∈ K) :
    ∀ x ∈ matrixZmodPrimeDef p, x ∈ K := by
  have hκ : IsPrimitiveRoot (κ ζ) p := hζ.map_of_injective κ.injective
  obtain ⟨i, -, hi⟩ := hκ.eq_pow_of_pow_eq_one zmod_prop_lem_24.pow_eq_one
  have hle : matrixZmodPrimeDef p ≤ K.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz, ← hi, ← map_pow]
    exact hK _
  exact fun x hx => hle hx

private lemma abelian_heights_eq_of_matrix_det_lem_2 {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t) (g h : SL(2, ℤ)) :
    ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t ∧
      ∀ τ z : ℍ, R ψ (g • τ) (h • z) = R ψ' τ z := by
  have h₁ : (ψ * g.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [Matrix.det_mul, det_zmod_eq_lem_8, mul_one, hψ]
  have hd : (h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p))).det = t := by
    rw [Matrix.det_mul, det_zmod_eq_lem_8, one_mul, h₁]
  refine ⟨_, hd, fun τ z => ?_⟩
  rw [(hR.convex_measure_eq_of_cont_lem_46 ψ g h τ (h • z) hψ).2]
  have e := (hR.convex_measure_eq_of_cont_lem_46 _ g h τ z hd).1
  rwa [← Matrix.mul_assoc, zmod_eq_lem_456, Matrix.one_mul] at e

end Helpers

theorem abelian_heights_prop_of_prime_spectrum_galois_lem_2 {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] [FiniteDimensional L M] [IsGalois L M] {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (P : IsMvpolyPolyInfPlaceExistsPred4 L M W p κ ζ) {w'' : HeightOneSpectrum (𝓞 M)}
    {w : HeightOneSpectrum (𝓞 L)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w'' w) (h_le_hyp_9434 : valPrimeSpectrumDef_6 w (6 * p : L) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (jInv W - c) < 1) (K : Subfield ℂ)
    (hK : ∀ x : M, κ x ∈ K) (v' : Valuation K ℝ≥0) (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 κ w'' K hK v')
    (h_step_hyp_998 : IsPrimeSpectrumZmodMemPred K p c) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (matrix_linear_mem_lem_1702 : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (γ₀ : SL(2, ℤ)) (h_step_hyp_15398 : P.τ = γ₀ • τ₀) (prop_fld_236 : discrMatrixDef τ₀ ∈ K) (hj₁ : discrMatrixDef τ₁ ∈ K)
    (h0 : discrMatrixDef τ₁ ≠ 0) (h1728 : discrMatrixDef τ₁ ≠ 1728)
    (h_step_hyp_19986 : ∀ k a, absZmodDef_24 k p a τ₀ ∈ K) (h_step_hyp_42484 : ∀ k a, absZmodDef_24 k p a τ₁ ∈ K)
    (h_step_hyp_10114 : ∀ k a, a ≠ 0 → v' (⟨_, h_step_hyp_42484 k (S.mulVec a)⟩ - ⟨_, h_step_hyp_19986 k a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) (h_step_hyp_31538 : v' (⟨_, prop_fld_236⟩ - (c : K)) ≤ ε)
    (h_step_hyp_41382 : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_step_hyp_3308 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (discrMatrixDef (ofComplex z) - discrMatrixDef τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  classical
  obtain ⟨-, h_mem_hyp_660, h_le_hyp_7008, -, val_fld_4384, h_step_hyp_20798, -⟩ := core_arithmetic_prop_lem_1950
  obtain ⟨h_mem_hyp_3164, h_mem_hyp_1868, -, matrix_eq_zero_lem_168, -, -⟩ := core_arithmetic_eq_lem_20694
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have hcyc := abelian_heights_mem_lem_146 hζ K hK
  obtain ⟨g, hg⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_4 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 core_arithmetic_eq_lem_4080 h_mem_hyp_3164 matrix_eq_zero_lem_168
    core_arithmetic_eq_lem_788 core_arithmetic_eq_lem_25612 hΔ hp' hζ P hwv h_le_hyp_9434 hc hjc K hK v' schemes_curves_eq_lem_3492 h_step_hyp_998
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : SL(2, ℤ), γ₀ * g₁ = g := ⟨γ₀⁻¹ * g, mul_inv_cancel_left _ _⟩
  have hm₀ : IsPrimeSpectrumPropPred26 κ w'' p (IsPrimeSpectrumEqZeroPred c) τ₀ (abelianHeightsDef_154 c) g₁ K v' := by
    intro a ha
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hg _ (zmod_ne_zero_lem_70 γ₀ ha)
    have e₁ : absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a τ₀ =
        absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) P.τ := by
      rw [h_step_hyp_15398, h_mem_hyp_660]
    have e₂ : absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a (g₁ • abelianHeightsDef_154 c) =
        absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) (g • abelianHeightsDef_154 c) := by
      rw [← h_mem_hyp_660 (IsPrimeSpectrumEqZeroPred c) p γ₀ a, smul_smul, hg₁]
    have hk₁ : absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a τ₀ ∈ K := by rw [e₁]; exact h₁
    have hk₂ : absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a (g₁ • abelianHeightsDef_154 c) ∈ K := by rw [e₂]; exact h₂
    have q₁ : (⟨_, hk₁⟩ : K) = ⟨_, h₁⟩ := Subtype.ext e₁
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    exact ⟨hk₁, hk₂, by rw [q₂]; exact hle₂, by rw [q₁, q₂]; exact hlt⟩
  obtain ⟨γ, h_step_hyp_36822, s, hscard, hs⟩ := matrix_linear_prop_of_matrix_det_lem_88 hp' ψ S hS matrix_linear_mem_lem_1702
  have hm₁ : IsPrimeSpectrumPropPred26 κ w'' p (IsPrimeSpectrumEqZeroPred c) τ₁ (abelianHeightsDef_154 c) (γ * g₁) K v' := by
    intro b' hb'
    obtain ⟨a, rfl⟩ : ∃ a, S.mulVec a = b' :=
      ⟨(γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b', by rw [← h_step_hyp_36822]; exact zmod_eq_lem_878 γ b'⟩
    have ha : a ≠ 0 := by
      rintro rfl
      exact hb' (Matrix.mulVec_zero S)
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hm₀ a ha
    have e₂ : absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p (S.mulVec a) ((γ * g₁) • abelianHeightsDef_154 c) =
        absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a (g₁ • abelianHeightsDef_154 c) := by
      rw [← h_step_hyp_36822, mul_smul, h_mem_hyp_660]
    have hk₂ : absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p (S.mulVec a) ((γ * g₁) • abelianHeightsDef_154 c) ∈ K := by
      rw [e₂]; exact h₂
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    refine ⟨h_step_hyp_42484 _ _, hk₂, by rw [q₂]; exact hle₂, ?_⟩
    rw [q₂, ← sub_add_sub_cancel _ (⟨_, h_step_hyp_19986 (IsPrimeSpectrumEqZeroPred c) a⟩ : K)]
    exact Valuation.map_add_lt _ (h_step_hyp_10114 _ a ha) hlt
  obtain ⟨T₁, hl₁, he₁, hv₁, h_step_hyp_40250, hu₁⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_26 h_mem_hyp_660 h_le_hyp_7008 h_step_hyp_20798
    matrix_card_zmod_eq_lem matrix_eq_zero_lem_168 core_arithmetic_eq_lem_25612 hp' hζ hwv h_le_hyp_9434 hc K hK v' schemes_curves_eq_lem_3492 h_step_hyp_998 hm₀
    (N * s.card)
  obtain ⟨T₂, hl₂, he₂, hv₂, h_step_hyp_13748, hu₂⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_26 h_mem_hyp_660 h_le_hyp_7008 h_step_hyp_20798
    matrix_card_zmod_eq_lem matrix_eq_zero_lem_168 core_arithmetic_eq_lem_25612 hp' hζ hwv h_le_hyp_9434 hc K hK v' schemes_curves_eq_lem_3492 h_step_hyp_998 hm₁
    (N * s.card)
  have hs' : ∀ X ∈ s, CombinatoricsGraphNs160 ψ X ∧
      CoreArithmeticNs3616 X (g₁ • abelianHeightsDef_154 c) ((γ * g₁) • abelianHeightsDef_154 c) ∧ -X ∉ s := by
    intro X hX
    obtain ⟨hh, hneg, h_eq_hyp_1168⟩ := hs X hX
    exact ⟨hh, by rw [mul_smul]; exact h_eq_hyp_1168 _, hneg⟩
  obtain ⟨Q, ιF, _, F, h_eq_hyp_5318, hQi, h_le_hyp_1082, h_eq_hyp_6570, ⟨k₀, hk₀⟩, h_irred_hyp_62⟩ :=
    polynomial_rings_prop_of_matrix_det_lem_2 hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have hF : ∀ i, AnalyticAt ℂ (fun z => F i τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F i τ₀ (ofComplex z)) τ₁ := by
    intro i
    obtain ⟨g', h', hgh⟩ := h_irred_hyp_62 i
    obtain ⟨ψ', hψ', h_iff_hyp_58⟩ := abelian_heights_eq_of_matrix_det_lem_2 hR hψ g' h'
    obtain ⟨B, φ, matrix_linear_eq_lem_5150, -⟩ := he₂ h'
    have hT : AnalyticAt ℂ (fun z => T₂ (h' • ofComplex z)) τ₁ :=
      (UpperHalfPlane.mdifferentiable_iff.1 matrix_linear_eq_lem_5150.1).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    have hB : AnalyticAt ℂ (fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z)) τ₁ :=
      analyticAt_const.mul hT
    have hA := hle ψ' hψ'
    have q : (fun z => F i τ₀ (ofComplex z)) =
        (fun z => R ψ' τ₀ (ofComplex z)) * fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, h_iff_hyp_58, mul_assoc]
    rw [q]
    refine ⟨hA.1.mul hB, ?_⟩
    rw [analyticOrderAt_mul hA.1 hB]
    exact le_add_right hA.2
  obtain ⟨log_height_le_lem_26, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ :=
    complex_analytic_prop_of_mvpoly_poly_lem_24 Q h_eq_hyp_5318 F h_eq_hyp_6570 τ₀ τ₁ ⟨_, prop_fld_236⟩ ⟨_, hj₁⟩ rfl rfl h0 h1728 e hF
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with h_lt_hyp_1960
  obtain ⟨B, φ, matrix_linear_eq_lem_5150, -⟩ := he₂ 1
  have hT₂ : ContinuousAt (fun z => T₂ (ofComplex z)) τ₁ := by
    have h := (UpperHalfPlane.mdifferentiable_iff.1 matrix_linear_eq_lem_5150.1).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    simpa only [Function.comp_def, one_smul] using h.continuousAt
  have h_coeff_lt_hyp : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul hT₂
  have h_eventually_hyp_226 : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (discrMatrixDef (ofComplex z) - discrMatrixDef τ₁) ^ e * H' z := by
    filter_upwards [h_step_hyp_3308] with z hz
    rw [hk₀, hz, h_lt_hyp_1960]
    ring
  have h_mem_hyp_38 : H' τ₁ ∈ K := by
    simp only [h_lt_hyp_1960, ofComplex_apply]
    exact mul_mem (mul_mem hHK h_step_hyp_40250) h_step_hyp_13748
  set w' : ℕ := if c = 0 then 3 else 2 with hw'
  have h_lt_hyp_640 : 0 < w' := by rw [hw']; split_ifs <;> norm_num
  have h_le_hyp_2068 : (w' : ℝ) ≤ 3 := by rw [hw']; split_ifs <;> norm_num
  have h_eq_hyp_1620 := polynomial_rings_prop_of_mvpoly_poly_lem_472 v' Q h_eq_hyp_5318 (c : K) ⟨_, prop_fld_236⟩ ⟨_, hj₁⟩ w' e
    (N * s.card) h_lt_hyp_640 ε hε prop_fld_734 h_step_hyp_31538 h_step_hyp_41382
    (fun i d => mvpoly_poly_coeff_le_lem_126 v' c (Q.coeff i) (hQi i) d)
    (fun i d hd => complex_analytic_prop_of_mvpoly_poly_lem_10 h_mem_hyp_1868 matrix_eq_zero_lem_168 hc (Q.coeff i) g₁ (γ * g₁) _ (h_le_hyp_1082 i) d hd)
    log_height_le_lem_26 _ (witt_subspace_prop_of_mvpoly_poly_lem_138 k₀ H' h_coeff_lt_hyp h_eventually_hyp_226 h_mem_hyp_38)
  have zmodDef_48 : v' ⟨H' τ₁, h_mem_hyp_38⟩ = v' ⟨H τ₁, hHK⟩ := by
    have q : (⟨H' τ₁, h_mem_hyp_38⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨T₁ τ₀, h_step_hyp_40250⟩ * ⟨T₂ τ₁, h_step_hyp_13748⟩ := by
      ext
      simp [h_lt_hyp_1960, ofComplex_apply]
    rw [q, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one]
  rw [← zmodDef_48]
  refine h_eq_hyp_1620.trans (NNReal.rpow_le_rpow_of_exponent_ge hε prop_fld_734 ?_)
  rw [hscard]
  have h3 : ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / 3 ≤
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / w' :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast h_lt_hyp_640) h_le_hyp_2068
  push_cast at h3 ⊢
  linarith

end Corollaries.ConvexMeasureNs62
