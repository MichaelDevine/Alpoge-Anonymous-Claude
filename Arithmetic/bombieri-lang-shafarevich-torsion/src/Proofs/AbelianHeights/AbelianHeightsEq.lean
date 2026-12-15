module
public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain MvPolynomial

namespace AbelianHeightsNs168

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem abelian_heights_eq_of_supp_lem (h₀ : IsPrimeSpectrumLogSuppNePred) (h₁ : LogNormAbsStruct)
    (h₂ : PrimeSpectrumIdealNormIdealStruct24) (h₃ : IsNormNeZeroPred18) (h₄ : IsPrimeSpectrumIdealNormIdealNeZeroPred) (m : AbelianHeightsNs168 L K g)
    (c : L) (hc : c ≠ 0) (hfin : (Function.support m.PrimeSpectrumInjPrimeSpectrumStruct).Finite)
    (zmodDef_48 : ∀ w, m.PrimeSpectrumInjPrimeSpectrumStruct w ≠ ⊤ ∧ m.PrimeSpectrumInjPrimeSpectrumStruct w ≠ ⊥) (hreg : m.Regular2) :
    (m.smul c hc).mvpolyPolyIdealDef_80 = m.mvpolyPolyIdealDef_80 := by
  obtain ⟨hsupp, hsum⟩ := h₂ L c hc
  set a : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => -((placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) with ha
  have hF : ∀ w, m.PrimeSpectrumInjPrimeSpectrumStruct w = ((m.PrimeSpectrumInjPrimeSpectrumStruct w).toReal : EReal) :=
    fun w => (EReal.coe_toReal (zmodDef_48 w).1 (zmodDef_48 w).2).symm
  have hF' : ∀ w, (m.smul c hc).PrimeSpectrumInjPrimeSpectrumStruct w = (((m.PrimeSpectrumInjPrimeSpectrumStruct w).toReal + a w : ℝ) : EReal) := by
    intro w
    rw [h₄ g L K m c hc w, EReal.coe_add, ← hF w]
  have h_supp_eq_hyp_36 : (Function.support fun w => (m.PrimeSpectrumInjPrimeSpectrumStruct w).toReal).Finite := by
    refine hfin.subset fun w hw h0 => hw ?_
    simp only [h0, EReal.toReal_zero]
  have h_supp_eq_hyp_70 : (Function.support a).Finite := by
    refine hsupp.subset fun w hw h0 => hw ?_
    simp only [ha, h0, neg_zero]
  have h_eq_hyp_4742 : (m.smul c hc).Regular2 := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    rw [h₃ g L K m c hc s]
    refine ⟨ENNReal.mul_pos (pow_ne_zero 2 (by simpa using hs)) (hreg s).1.ne', ?_⟩
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (hreg s).2
  have h_supp_eq_hyp_56 : (Function.support (m.smul c hc).PrimeSpectrumInjPrimeSpectrumStruct).Finite := by
    refine (h_supp_eq_hyp_36.union h_supp_eq_hyp_70).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    apply hw
    rw [hF' w, h.1, h.2]
    simp
  have h_step_hyp_30842 : ∀ w, (m.smul c hc).PrimeSpectrumInjPrimeSpectrumStruct w ≠ ⊤ ∧ (m.smul c hc).PrimeSpectrumInjPrimeSpectrumStruct w ≠ ⊥ := fun w => by
    rw [hF' w]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have e₁ : ∀ w, ((m.smul c hc).PrimeSpectrumInjPrimeSpectrumStruct w).toReal = (m.PrimeSpectrumInjPrimeSpectrumStruct w).toReal + a w := fun w => by
    rw [hF' w, EReal.toReal_coe]
  have h_mem_hyp_368 : ∀ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log ((m.smul c hc).IsCoeffNormSumEqPred s).toReal =
      Real.log ‖s c‖ + (1 / 2 : ℝ) * Real.log (m.IsCoeffNormSumEqPred s).toReal := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    have hpos : 0 < (m.IsCoeffNormSumEqPred s).toReal := ENNReal.toReal_pos (hreg s).1.ne' (hreg s).2.ne
    rw [h₃ g L K m c hc s, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnnorm,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hs)) hpos.ne', Real.log_pow]
    push_cast
    ring
  have hsa : ∑ᶠ w, a w = -Real.log |(Algebra.norm ℚ c : ℝ)| := by
    rw [ha, finsum_neg_distrib, hsum]
  rw [h₀ g L K _ h_eq_hyp_4742 h_supp_eq_hyp_56 h_step_hyp_30842, h₀ g L K m hreg hfin zmodDef_48, EReal.coe_eq_coe_iff]
  simp only [e₁]
  rw [finsum_add_distrib h_supp_eq_hyp_36 h_supp_eq_hyp_70, hsa, Finset.sum_congr rfl fun s _ => h_mem_hyp_368 s,
    Finset.sum_add_distrib, h₁ L c hc]
  ring

end AbelianHeightsNs168

theorem MvpolyPolyMatrixStruct62 (h : IsMatrixPrimeEqPred2) {g : ℕ} (M : ℕ) (L : Type) [Field L]
    (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
      IsMvpolyPolyPropPred40 L i τ M F ρ := by
  have := h g M L i τ hτ
  let Q := MvPolynomial (CoreArithmeticNs3768 g M) L ⧸ mvpolyPolyIdealDef_176 L i τ M
  refine ⟨FractionRing Q, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L Q (FractionRing Q)).comp (Ideal.Quotient.mkₐ L _), ?_⟩
  unfold IsMvpolyPolyPropPred40
  ext P
  simp only [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [IsFractionRing.to_map_eq_zero_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

namespace AbelianHeightsNs168

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem abelian_heights_eq_lem_3028 (h₅ : IsPolynomialRingsEqPred276) (h₆ : IsCoeffExistsPred32)
    (h₇ : IsCoeffLePred6) (h₈ : IsPolynomialRingsEqPred112) (m m' : AbelianHeightsNs168 L K g)
    (h_step_hyp_50286 : m.PolynomialRingsStruct188 m') : m.mvpolyPolyIdealDef_80 = m'.mvpolyPolyIdealDef_80 := by
  have hfin : ∀ w, m.PrimeSpectrumInjPrimeSpectrumStruct w = m'.PrimeSpectrumInjPrimeSpectrumStruct w := by
    intro w
    unfold AbelianHeightsNs168.PrimeSpectrumInjPrimeSpectrumStruct AbelianHeightsNs168.primeSpectrumDef_46
    simp only [h₅ g L K m m' h_step_hyp_50286]
  obtain ⟨n, n', hle, hx, hf, hle', hx', hf', h_eq_hyp_6194⟩ := h₆ g L K m m'
  have hn : n.PolynomialRingsStruct188 n' := by
    have e₁ : m.sum_eq_lem_32 = n.sum_eq_lem_32 := by simp only [AbelianHeightsNs168.sum_eq_lem_32, hf, hx]
    have e₂ : m'.sum_eq_lem_32 = n'.sum_eq_lem_32 := by simp only [AbelianHeightsNs168.sum_eq_lem_32, hf', hx']
    unfold AbelianHeightsNs168.PolynomialRingsStruct188
    rw [← e₁, ← e₂]
    exact h_step_hyp_50286
  have h_mem_hyp_368 : ∀ s, m.IsCoeffNormSumEqPred s = m'.IsCoeffNormSumEqPred s := fun s => by
    rw [h₇ g L K m n hle hx hf s, h₈ g L K n n' h_eq_hyp_6194 hn s, ← h₇ g L K m' n' hle' hx' hf' s]
  unfold mvpolyPolyIdealDef_80 AbelianHeightsNs168.primeSpectrumSumDef
  simp only [hfin, h_mem_hyp_368]

end AbelianHeightsNs168

theorem abelian_heights_prop_lem_274 (h₁ : IsDiffMatrixEqPred2) (h₂ : IsPolynomialRingsEqPred776)
    (h₃ : IsMatrixLtPred24) (h₄ : IsPolynomialRingsEqPred1258)
    (h₅ : IsPolynomialRingsEqPred218) : IsMvpolyPolyMatrixExistsPred162 :=
  h₅ (h₄ h₃ (h₂ h₁))

theorem abelian_heights_prop_of_mvpoly_poly_lem_14 (hP : IsMatrixPrimeEqPred2) (hR : IsMvpolyPolyMatrixExistsPred162) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
        IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
          IsMvpolyPolyPropPred40 L i τ M F ρ ∧ ∃ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 := by
  obtain ⟨M₀, h₀, hR'⟩ := hR g
  refine ⟨M₀, h₀, fun M hM hd τ hτ L _ _ i y hy => ?_⟩
  obtain ⟨F, _, _, ρ, hρ⟩ := MvpolyPolyMatrixStruct62 hP M L i τ hτ
  exact ⟨F, _, _, ρ, hρ, hR' M hM hd τ hτ L i y hy F ρ hρ⟩

namespace AbelianHeightsNs168

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

end AbelianHeightsNs168

theorem abelian_heights_prop_lem_666 (h₁ : IsPrimeSpectrumValIffPred2) (h₂ : IsPolynomialRingsEqPred1068) :
    IsPrimeSpectrumInjEqPred :=
  h₂ h₁

end Arithmetic2.AbelianHeights
