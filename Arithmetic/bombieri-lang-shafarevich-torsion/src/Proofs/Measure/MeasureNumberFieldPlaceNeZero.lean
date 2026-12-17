module
public import Proofs.Measure.MeasureIntegralIntermediateField
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly5
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq2
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe4
public import Proofs.IntermediateField.IntermediateFieldValuationFinrank
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation20
public import Proofs.NumberField.NumberFieldKaehlerMvpoly
public import Proofs.Galois.GaloisIntermediateFieldNumberField4
public import Proofs.Measure.MeasureNumberFieldMvpoly3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module

theorem number_field_place_ne_zero_lem_2 (hIn : auxDef_10957) (h_step_25364 : matrixComplexDef_61)
    (h_step_39252 : numberFieldMvpolyMatrixDef_59) (h_step_27307 : numberFieldMvpolyMatrixDef_33)
    (h_step_17935 : auxDef_13063) (hGE : intermediateFieldNumberFieldAlgHomDef_3) (h_step_40563 : intermediateFieldNumberFieldAlgHomDef_5)
    (h_step_49898 : intermediateFieldNumberFieldKaehlerDef) (h_step_11635 : numberFieldAlgHomComapDef) (h_step_9006 : numberFieldAlgHomDef_9)
    (h_step_11272 : auxDef_13304) (h_step_23409 : intermediateFieldNumberFieldIdealDef_2) (h_step_16709 : numberFieldMvpolyMatrixDef_54)
    (h_step_51366 : mvpolyMatrixRingHomDef_29) (h_step_5444 : matrixDetRingHomDef_8) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
      numberFieldMvpolyMatrixDef_28 g M hM N₁ ∧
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
                  Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.intermediateFieldNumberFieldIdealDef w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s) := by
  obtain ⟨M₁, hM₁, h₁⟩ := hIn g
  refine ⟨M₁, hM₁, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, δ, b₀, hN₁, hb₀, h_step_49430, h_step_16022, h_step_37416, h_step_28045, h_step_7988⟩ := h₁ M hM hdvd
  refine ⟨N₁ * δ.factorial ^ (4 * g), (2 * Real.pi) ^ g * Real.sqrt b₀, N₁,
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos δ) _),
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀), h_step_49430,
    fun τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hρ hnorm m hm => ?_⟩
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
    have hc : ∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ' σ ε z = s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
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

theorem aux_lem_9869 (h_step_14279 : intermediateFieldDerivationAlgHomDef_5)
    (h_step_9924 : auxDef_3371) (h_step_25957 : auxDef_4931)
    (h_step_45038 : polyAlgHomCoeffDef_5) (h_step_4375 : auxDef_11908)
    (h_step_23616 : intermediateFieldAlgHomComapDef_3) (h_step_37841 : auxDef_1918)
    (h_step_30872 : auxDef_1541) (h_step_5809 : auxDef_11690)
    (h_step_56150 : auxDef_841) (h_step_21287 : intermediateFieldAlgHomPrimeDef_2)
    (h_step_49898 : auxDef_11141) : intermediateFieldNumberFieldKaehlerDef :=
  have hU : algHomComapDef_3 := h_step_4375 h_step_45038
  h_step_49898 (aux_lem_26737 (h_step_25957 (h_step_9924 h_step_14279))
    (h_step_30872 (aux_lem_3777 h_step_23616 (h_step_37841 hU)))
    (aux_lem_32586 (h_step_5809 hU)
      (aux_lem_18264 (h_step_56150 hU h_step_23616 (h_step_37841 hU)))) (aux_lem_15831 (aux_lem_25703 h_step_21287 hU)))

theorem aux_lem_23746 (hIn : auxDef_10957) (h_step_25364 : matrixComplexDef_61)
    (h_step_39252 : numberFieldMvpolyMatrixDef_59) (aux_sym_2352 : integralComplexDerivDef_4)
    (h_step_53972 : integralNumberFieldMvpolyDef) (h_step_27307 : auxDef_11318)
    (h_step_17935 : auxDef_13063) (hGE : intermediateFieldNumberFieldAlgHomDef_3) (h_step_40563 : intermediateFieldNumberFieldAlgHomDef_5)
    (h_step_51169 : intermediateFieldNumberFieldKaehlerDef) (h_step_11635 : numberFieldAlgHomComapDef)
    (h_step_9006 : numberFieldAlgHomDef_9) (h_step_11272 : auxDef_13304) (h_step_23409 : intermediateFieldNumberFieldIdealDef_2)
    (h_step_16709 : numberFieldMvpolyMatrixDef_54) (h_step_51366 : mvpolyMatrixRingHomDef_29) (h_step_5444 : matrixDetRingHomDef_8) :
    numberFieldPlaceMvpolyDef_39 := by
  intro g
  obtain ⟨M₀, h_step_7816, h⟩ := number_field_place_ne_zero_lem_2 hIn h_step_25364 h_step_39252 (h_step_27307 aux_sym_2352 h_step_53972) h_step_17935 hGE h_step_40563
    h_step_51169 h_step_11635 h_step_9006 h_step_11272 h_step_23409 h_step_16709 h_step_51366 h_step_5444 g
  refine ⟨M₀, h_step_7816, fun M hM hdvd => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, -, hloc⟩ := h M hM hdvd
  refine ⟨N, b, N₁, hN, hb, fun τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, h_step_4221⟩ := hloc τ hτ L i y hy hζ h_step_45035 F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin, h_step_4221⟩

theorem aux_le_lem_4208 {c r : ℝ} {x : EReal} (hc : 0 < c)
    (h : (c : EReal) * x ≤ ((c * r : ℝ) : EReal)) : x ≤ (r : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [EReal.coe_mul_top_of_pos hc] at h
    exact absurd h (not_le.mpr (EReal.coe_lt_top _))
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_left h hc)

theorem aux_lem_3211 (hIn : auxDef_10957) (h_step_25364 : matrixComplexDef_61)
    (h_step_39252 : numberFieldMvpolyMatrixDef_59) (aux_sym_2352 : integralComplexDerivDef_4)
    (h_step_53972 : integralNumberFieldMvpolyDef) (h_step_27307 : auxDef_11318)
    (h_step_17935 : auxDef_13063) (hGE : intermediateFieldNumberFieldAlgHomDef_3) (h_step_40563 : intermediateFieldNumberFieldAlgHomDef_5)
    (h_step_51169 : intermediateFieldNumberFieldKaehlerDef) (h_step_11635 : numberFieldAlgHomComapDef)
    (h_step_9006 : numberFieldAlgHomDef_9) (h_step_11272 : auxDef_13304) (h_step_23409 : intermediateFieldNumberFieldIdealDef_2)
    (h_step_16709 : numberFieldMvpolyMatrixDef_54) (h_step_51366 : mvpolyMatrixRingHomDef_29) (h_step_5444 : matrixDetRingHomDef_8)
    (h_step_5812 : numberFieldPlaceFinrankDef_48) (h_step_41740 : numberFieldMvpolyMatrixDef_34) (h_step_12701 : numberFieldFinrankAlgHomDef_16)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), numberFieldMvpolyMatrixDef_4 g M hM)
    (hBC : numberFieldFinrankRingHomDef_16) : numberFieldMvpolyMatrixDef_29 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := number_field_place_ne_zero_lem_2 hIn h_step_25364 h_step_39252 (h_step_27307 aux_sym_2352 h_step_53972) h_step_17935 hGE h_step_40563
    h_step_51169 h_step_11635 h_step_9006 h_step_11272 h_step_23409 h_step_16709 h_step_51366 h_step_5444 g
  refine ⟨M₁, hM₁, fun M hM hdvd d => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, h_step_49430, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ h_step_45035 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, aux_sym_3246⟩ := h_step_49430 τ hτ L i y hy hζ h_step_45035
  have hclosed : ∀ k : intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) :=
    hAlg g M hM τ hτ L i y hy h_step_45035 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_step_44265, h_step_4356, hcomp⟩ := h_step_41740 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_step_45035 hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : ringHomComplexDef_4 i₁ (matrixComplexDef_138 M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, h_step_4221⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_step_4356 F₁ ρ₁ h_step_44265 (aux_sym_3246 F₁ ρ₁ h_step_44265) m' hm'
  have key := h_step_5812 g L₁ _ m' (aux_sym_10374 g M) _ a N b hy0 ha hN hb hfin h_step_4221
  rw [h_step_12701 L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have h_step_7012 : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply aux_le_lem_4208 hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [h_step_7012]
  ring

end aux_sym_5167.aux_sym_6953
