module
public import Proofs.Measure.MeasureIntermediateFieldNumberField3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain MvPolynomial

namespace AuxNs1953

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem aux_eq_lem_12590 (h₀ : numberFieldRingHomComplexDef_2) (h₁ : numberFieldRingHomComplexDef_18)
    (h₂ : numberFieldIdealNormDef) (h₃ : ringHomComplexNormDef_13) (h₄ : numberFieldIdealLogDef_3) (m : AuxNs1953 L K g)
    (c : L) (hc : c ≠ 0) (hfin : (Function.support m.intermediateFieldNumberFieldIdealDef).Finite)
    (aux_sym_1515 : ∀ w, m.intermediateFieldNumberFieldIdealDef w ≠ ⊤ ∧ m.intermediateFieldNumberFieldIdealDef w ≠ ⊥) (hreg : m.AuxNs315) :
    (m.smul c hc).ringHomComplexLogDef = m.ringHomComplexLogDef := by
  obtain ⟨hsupp, hsum⟩ := h₂ L c hc
  set a : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => -((aux_sym_3788 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) with ha
  have hF : ∀ w, m.intermediateFieldNumberFieldIdealDef w = ((m.intermediateFieldNumberFieldIdealDef w).toReal : EReal) :=
    fun w => (EReal.coe_toReal (aux_sym_1515 w).1 (aux_sym_1515 w).2).symm
  have hF' : ∀ w, (m.smul c hc).intermediateFieldNumberFieldIdealDef w = (((m.intermediateFieldNumberFieldIdealDef w).toReal + a w : ℝ) : EReal) := by
    intro w
    rw [h₄ g L K m c hc w, EReal.coe_add, ← hF w]
  have h_step_31591 : (Function.support fun w => (m.intermediateFieldNumberFieldIdealDef w).toReal).Finite := by
    refine hfin.subset fun w hw h0 => hw ?_
    simp only [h0, EReal.toReal_zero]
  have h_step_55131 : (Function.support a).Finite := by
    refine hsupp.subset fun w hw h0 => hw ?_
    simp only [ha, h0, neg_zero]
  have h_step_27461 : (m.smul c hc).AuxNs315 := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    rw [h₃ g L K m c hc s]
    refine ⟨ENNReal.mul_pos (pow_ne_zero 2 (by simpa using hs)) (hreg s).1.ne', ?_⟩
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (hreg s).2
  have h_step_48581 : (Function.support (m.smul c hc).intermediateFieldNumberFieldIdealDef).Finite := by
    refine (h_step_31591.union h_step_55131).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    apply hw
    rw [hF' w, h.1, h.2]
    simp
  have h_step_27226 : ∀ w, (m.smul c hc).intermediateFieldNumberFieldIdealDef w ≠ ⊤ ∧ (m.smul c hc).intermediateFieldNumberFieldIdealDef w ≠ ⊥ := fun w => by
    rw [hF' w]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have e₁ : ∀ w, ((m.smul c hc).intermediateFieldNumberFieldIdealDef w).toReal = (m.intermediateFieldNumberFieldIdealDef w).toReal + a w := fun w => by
    rw [hF' w, EReal.toReal_coe]
  have h_step_4221 : ∀ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log ((m.smul c hc).integralRingHomAlgHomDef s).toReal =
      Real.log ‖s c‖ + (1 / 2 : ℝ) * Real.log (m.integralRingHomAlgHomDef s).toReal := by
    intro s
    have hs : s c ≠ 0 := (map_ne_zero s).2 hc
    have hpos : 0 < (m.integralRingHomAlgHomDef s).toReal := ENNReal.toReal_pos (hreg s).1.ne' (hreg s).2.ne
    rw [h₃ g L K m c hc s, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnnorm,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hs)) hpos.ne', Real.log_pow]
    push_cast
    ring
  have hsa : ∑ᶠ w, a w = -Real.log |(Algebra.norm ℚ c : ℝ)| := by
    rw [ha, finsum_neg_distrib, hsum]
  rw [h₀ g L K _ h_step_27461 h_step_48581 h_step_27226, h₀ g L K m hreg hfin aux_sym_1515, EReal.coe_eq_coe_iff]
  simp only [e₁]
  rw [finsum_add_distrib h_step_31591 h_step_55131, hsa, Finset.sum_congr rfl fun s _ => h_step_4221 s,
    Finset.sum_add_distrib, h₁ L c hc]
  ring

end AuxNs1953

theorem mvpoly_alg_hom_exists_of_matrix_lem_2 (h : matrixRingHomComplexDef_3) {g : ℕ} (M : ℕ) (L : Type) [Field L]
    (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : AuxNs1421 τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
      mvpolyMatrixRingHomDef_8 L i τ M F ρ := by
  have := h g M L i τ hτ
  let Q := MvPolynomial (aux_sym_10374 g M) L ⧸ mvpolyMatrixIdealDef_10 L i τ M
  refine ⟨FractionRing Q, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L Q (FractionRing Q)).comp (Ideal.Quotient.mkₐ L _), ?_⟩
  unfold mvpolyMatrixRingHomDef_8
  ext P
  simp only [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [IsFractionRing.to_map_eq_zero_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

namespace AuxNs1953

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem aux_eq_lem_15476 (h₅ : numberFieldDef_51) (h₆ : coeffDef_41)
    (h₇ : ringHomComplexCoeffDef_3) (h₈ : ringHomComplexDef_9) (m m' : AuxNs1953 L K g)
    (h_step_44515 : m.auxDef_5676 m') : m.ringHomComplexLogDef = m'.ringHomComplexLogDef := by
  have hfin : ∀ w, m.intermediateFieldNumberFieldIdealDef w = m'.intermediateFieldNumberFieldIdealDef w := by
    intro w
    unfold AuxNs1953.intermediateFieldNumberFieldIdealDef AuxNs1953.numberFieldAlgHomDef_16
    simp only [h₅ g L K m m' h_step_44515]
  obtain ⟨n, n', hle, hx, hf, hle', hx', hf', h_step_35653⟩ := h₆ g L K m m'
  have hn : n.auxDef_5676 n' := by
    have e₁ : m.aux_sym_198 = n.aux_sym_198 := by simp only [AuxNs1953.aux_sym_198, hf, hx]
    have e₂ : m'.aux_sym_198 = n'.aux_sym_198 := by simp only [AuxNs1953.aux_sym_198, hf', hx']
    unfold AuxNs1953.auxDef_5676
    rw [← e₁, ← e₂]
    exact h_step_44515
  have h_step_4221 : ∀ s, m.integralRingHomAlgHomDef s = m'.integralRingHomAlgHomDef s := fun s => by
    rw [h₇ g L K m n hle hx hf s, h₈ g L K n n' h_step_35653 hn s, ← h₇ g L K m' n' hle' hx' hf' s]
  unfold ringHomComplexLogDef AuxNs1953.ennrealSumDef_2
  simp only [hfin, h_step_4221]

end AuxNs1953

theorem aux_lem_12329 (h₁ : matrixComplexDerivDef_22) (h₂ : auxDef_6920)
    (h₃ : matrixRingHomComplexDef_11) (h₄ : auxDef_10723)
    (h₅ : auxDef_2268) : numberFieldMvpolyMatrixDef_57 :=
  h₅ (h₄ h₃ (h₂ h₁))

theorem number_field_mvpoly_lt_lem (hP : matrixRingHomComplexDef_3) (hR : numberFieldMvpolyMatrixDef_57) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
        ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
          mvpolyMatrixRingHomDef_8 L i τ M F ρ ∧ ∃ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 := by
  obtain ⟨M₀, h₀, hR'⟩ := hR g
  refine ⟨M₀, h₀, fun M hM hd τ hτ L _ _ i y hy => ?_⟩
  obtain ⟨F, _, _, ρ, hρ⟩ := mvpoly_alg_hom_exists_of_matrix_lem_2 hP M L i τ hτ
  exact ⟨F, _, _, ρ, hρ, hR' M hM hd τ hτ L i y hy F ρ hρ⟩

namespace AuxNs1953

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

end AuxNs1953

theorem aux_lem_30218 (h₁ : intermediateFieldNumberFieldKaehlerDef_2) (h₂ : auxDef_9161) :
    intermediateFieldNumberFieldAlgHomDef_7 :=
  h₂ h₁

end aux_sym_5167.aux_sym_6953
