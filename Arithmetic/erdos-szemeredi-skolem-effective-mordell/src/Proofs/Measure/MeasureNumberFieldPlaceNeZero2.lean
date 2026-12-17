module

public import Proofs.Galois.GaloisIntermediateFieldNumberField8
import Proofs.Measure.MeasureIntegrableIntegralLe11
import Proofs.Measure.MeasurableMeasureIntermediateFieldLe
import Proofs.Measure.MeasurableMeasureIntegrableNeZero
import Proofs.Measure.MeasureIntegralIntermediateFieldEq
import Proofs.Measure.MeasureMatrixLinearMap
import Proofs.Measure.MeasureIntermediateFieldKaehlerEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly3
import Proofs.IntermediateField.IntermediateFieldValuationDerivationNeZero2
import Proofs.IntermediateField.IntermediateFieldDerivationPoly12
import Proofs.General.AlgHom10
import Proofs.Galois.GaloisIntermediateFieldValuationIff
import Proofs.Valuation.ValuationPolySubmoduleIff
import Proofs.IntermediateField.IntermediateFieldValuationFinrankIff
import Proofs.Galois.GaloisIntermediateFieldPolyEq3
import Proofs.Galois.GaloisIntermediateFieldDerivationEq
import Proofs.IntermediateField.IntermediateFieldValuationPolyLt2
import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq3
import Proofs.IntermediateField.IntermediateFieldPlaceValuationNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq3
import Proofs.NumberField.NumberFieldValuationKaehlerIff
import Proofs.Kaehler.KaehlerLinearMapAlgHom3
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceIff
import Proofs.General.AuxLemmas602
import Proofs.Measure.MeasurableMeasureIntegralEq4
import Proofs.Measure.MeasurableMeasureMvpolyLe
import Proofs.Matrix.MatrixDetRingHomEq
import Proofs.NumberField.NumberFieldPlaceFinrankEq10
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly47
import Proofs.NumberField.NumberFieldPlaceFinrankEq
import Proofs.NumberField.NumberFieldFinrankRingHomEq6
import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndep4
import Proofs.NumberField.NumberFieldFinrankRingHomEq5
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace
import Proofs.NumberField.NumberFieldPlaceFinrankEq16
import Proofs.Measure.MeasureNumberFieldPlaceNeZero
import Proofs.NumberField.NumberFieldFinrankIdealLe2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module AuxNs6654

private theorem number_field_place_ne_zero_lem_4 {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (h_step_16022 : matrixDetComplexDef_7 g M b₀)
    (h_step_37416 : numberFieldMvpolyMatrixDef_8 g M hM) (h_step_28045 : numberFieldMvpolyMatrixDef_49 g M hM δ)
    (h_step_7988 : numberFieldMvpolyMatrixDef_10 g M hM) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
        ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        mvpolyMatrixIdealDef_3 L i τ M →
        ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
          mvpolyMatrixRingHomDef_8 L i τ M F ρ → numberFieldMvpolyMatrixDef_16 hM ρ y N₁ →
          ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
            y ≠ 0 ∧ ∃ a : L, a ≠ 0 ∧
              (∀ w : HeightOneSpectrum (𝓞 L),
                ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                  Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) : ℝ) :
                    EReal) ≤ m.intermediateFieldNumberFieldIdealDef w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) +
                Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) : ℝ) : EReal) ≤
                  ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s) := by
  have h_step_25364 := aux_lem_32920
  have h_step_39252 := aux_lem_17465
  have h_step_27307 := aux_lem_10336 aux_lem_17833
    aux_lem_13814
  have h_step_17935 := aux_lem_29634
  have hGE := aux_lem_21332
  have h_step_40563 := aux_lem_29652
  have h_step_49898 := aux_lem_9869 aux_lem_2968
    aux_lem_31799 aux_lem_31305
    aux_lem_32067 aux_lem_29945
    aux_lem_2659 aux_lem_7517
    aux_lem_15473 aux_lem_19759
    aux_lem_2809 aux_lem_30644 aux_lem_32866
  have h_step_11635 := aux_lem_23569
  have h_step_9006 := aux_lem_23431
  have h_step_11272 := aux_lem_30832
  have h_step_23409 := aux_lem_10229
  have h_step_16709 := aux_lem_29733
  have h_step_51366 := aux_lem_7125
  have h_step_5444 := aux_lem_15460
  intro τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hρ hnorm m hm
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨aux_sym_6518, h_step_30784⟩ := hy
    have h0 : ∀ c, matrixComplexDef_138 M τ c = 0 := fun c => by
      have := congrFun h_step_30784 c
      simpa using this
    have h := h_step_16022 τ hτ
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  obtain ⟨m₀, hBI, hs⟩ := hnorm
  have h_step_54353 : ρ (X (aux_sym_5276 hM)) ≠ 0 := by
    intro h0
    have hmem : X (aux_sym_5276 hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h0
    rw [show RingHom.ker ρ = mvpolyMatrixIdealDef_10 L i τ M from hρ] at hmem
    obtain ⟨z, hz⟩ := h_step_25364 g M τ hτ (aux_sym_5276 hM)
    apply hz
    have := congrFun (RingHom.mem_ker.mp hmem) z
    simpa [MvPolynomial.eval₂Hom_X'] using this
  have h_step_16605 : ∀ {τ' : Matrix (Fin g) (Fin g) ℂ} {σ : aux_sym_10374 g M ≃ aux_sym_10374 g M}
      {ε : aux_sym_10374 g M → ℂ} {κ : ℂ} {s : L →+* ℂ}, AuxNs1421 τ' → (∀ c, ‖ε c‖ = 1) →
      (fun c => ε c * matrixComplexDef_138 M τ' (σ c)) = κ • (s ∘ y) → κ ≠ 0 := by
    intro τ' σ ε κ s hτ' hε hκ h_step_18868
    have h0 : ∀ c, matrixComplexDef_138 M τ' c = 0 := fun c => by
      have h := congrFun hκ (σ.symm c)
      simp only [h_step_18868, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at h
      rcases mul_eq_zero.mp h with h' | h'
      · have := hε (σ.symm c)
        rw [h', norm_zero] at this
        exact absurd this zero_ne_one
      · exact h'
    have h := h_step_16022 τ' hτ'
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  have h_step_54101 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨τ', σ, ε, κ, hτ', hε, aux_sym_5181, hκ, h_step_51422⟩ := hs i
  obtain ⟨a, ha, aux_sym_4336⟩ := h_step_17935 h_step_39252 h_step_27307 g M hM L F ρ i τ' σ ε m m₀
    (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) hτ' hε aux_sym_5181
    (h_step_7988 τ hτ L i y hy F ρ hρ i τ' σ ε hτ' hε aux_sym_5181)
    (h_step_37416 τ hτ L i y hy hζ h_step_45035 F ρ hρ i τ' σ ε hτ' hε aux_sym_5181)
    (mul_ne_zero (pow_ne_zero _ (h_step_16605 hτ' hε hκ)) (pow_ne_zero _ h_step_54101)) h_step_51422 hm
  refine ⟨hy0, a, ha, fun w => ?_, fun s => ?_⟩
  · have hfp := h_step_11272 hGE h_step_40563 h_step_49898 h_step_11635 h_step_9006 g M hM L y F ρ m m₀ a N₁ δ h_step_54353 hy0 ha hN₁ hBI
      (h_step_28045 τ hτ L i y hy F ρ hρ) aux_sym_4336 w
    apply h_step_23409 g L _ m w
    intro L' _ _ _ K' _ _ _ _ _ _ w' hinj hadj h_step_25307
    obtain ⟨O, h1, h2, -, h4⟩ := hfp L' K' w' hinj hadj h_step_25307
    exact ⟨O, h1, h2, h4⟩
  · obtain ⟨τ', σ, ε, κ, hτ', hε, aux_sym_5181, hκ, h_step_51422⟩ := hs s
    have h1 := h_step_39252 g M hM L F ρ s τ' σ ε m m₀ (algebraMap L _ a) hτ' hε aux_sym_5181 aux_sym_4336
    have h2 := h_step_51366 g M L F ρ s τ' σ ε hτ' hε aux_sym_5181 a
    have hc : ∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ' σ ε z =
        s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
      filter_upwards [h1, h2, h_step_51422] with z e1 e2 aux_sym_7858
      rw [e1, aux_sym_7858]
      change mvpolyMatrixRingHomDef_22 s τ' σ ε ρ (algebraMap L F a) z * _ = _
      rw [e2]
      ring
    have hle := h_step_16709 g M hM L F ρ s τ' σ ε m _ hτ' hε aux_sym_5181
      (h_step_7988 τ hτ L i y hy F ρ hρ s τ' σ ε hτ' hε aux_sym_5181) hc
    have hr := h_step_5444 g M L s τ' σ ε y a κ b₀ _ ha hb₀ hε hκ (h_step_16022 τ' hτ') (hm s).2.ne hle
    rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hr

theorem aux_lem_2842 : auxDef_9201 := by
  intro L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g), fun M hM h_step_53786 d => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans h_step_53786
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans h_step_53786
  obtain ⟨hN₁, hb₀, h_step_49430, h_step_16022, h_step_37416, h_step_28045, h_step_7988⟩ := h₁ M hM hdvd
  have hloc := number_field_place_ne_zero_lem_4 hM hN₁ hb₀ h_step_16022 h_step_37416 h_step_28045 h_step_7988
  have hN : 0 < N g M * (δ g M).factorial ^ (4 * g) :=
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  intro τ hτ K _ _ i y hd hy hζ h_step_45035 F _ _ ρ hρ m hm
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, aux_sym_3246⟩ := h_step_49430 τ hτ K i y hy hζ h_step_45035
  have hclosed : ∀ k : intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsAlgebraic K k →
      k ∈ Set.range (algebraMap K (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) :=
    hAlg g M hM hrel τ hτ K i y hy h_step_45035 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_step_44265, h_step_4356, hcomp⟩ :=
    aux_lem_20431 g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ h_step_45035 hclosed
  obtain ⟨m', hm', hle⟩ := aux_lem_1964 aux_lem_28203
    aux_lem_24865 aux_lem_25834
    (aux_lem_17203 aux_lem_11807 aux_lem_19383)
    g K K₁ (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : ringHomComplexDef_4 i₁ (matrixComplexDef_138 M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, h_step_4221⟩ :=
    hloc τ hτ K₁ i₁ _ hy₁ hζ₁ h_step_4356 F₁ ρ₁ h_step_44265 (aux_sym_3246 F₁ ρ₁ h_step_44265) m' hm'
  have key := aux_lem_22741 g K₁ _ m' (aux_sym_10374 g M) _ a _ _ hy0 ha hN hb
    hfin h_step_4221
  rw [aux_lem_19184 K K₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have h_step_7012 : (Module.finrank ℚ K₁ : ℝ) = d * Module.finrank K K₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    ring
  apply aux_le_lem_4208 hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [h_step_7012, logSqrtDef_9]
  ring

end aux_sym_5167.aux_sym_6953
