module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11
import Proofs.Measure.MeasureIntegrableIntegralLe11
import Proofs.Measure.MeasurableMeasureIntermediateFieldLe
import Proofs.Measure.MeasurableMeasureIntegrableNeZero
import Proofs.Measure.MeasureIntegralIntermediateFieldEq
import Proofs.Measure.MeasureMatrixLinearMap
import Proofs.Measure.MeasureIntermediateFieldKaehlerEq
import Proofs.Measure.MeasurableMeasureIntegralEq4
import Proofs.Measure.MeasurableMeasureMvpolyLe
import Proofs.Matrix.MatrixDetRingHomEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly47
import Proofs.NumberField.NumberFieldPlaceFinrankEq
import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndep4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module Height AuxNs6654
open scoped Nat

private theorem finrank_log_of_number_field_lem_4 (h_step_52727 : AuxNs1945) (h_step_23787 : AuxNs1097)
    {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (h_step_16022 : matrixDetComplexDef_7 g M b₀)
    (h_step_37416 : numberFieldMvpolyMatrixDef_8 g M hM) (h_step_28045 : numberFieldMvpolyMatrixDef_49 g M hM δ)
    (h_step_7988 : numberFieldMvpolyMatrixDef_10 g M hM) (hAlg : numberFieldMvpolyMatrixDef_4 g M hM)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : AuxNs1421 τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : aux_sym_10374 g M → L) (hy : ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (h_step_45035 : mvpolyMatrixIdealDef_3 L i τ M)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (hnorm : numberFieldMvpolyMatrixDef_16 hM ρ y N₁)
    (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (hm : m.AuxNs315) (h_step_5457 : auxDef_10208 m) :
    auxDef_326 m (2 * logHeight y / finrank ℚ L + Real.log ((N₁ * δ ! ^ (6 * g) : ℕ) : ℝ) -
      Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀)) := by
  have h_step_25364 := aux_lem_32920
  have h_step_39252 := aux_lem_17465
  have h_step_27307 := aux_lem_10336 aux_lem_17833
    aux_lem_13814
  have h_step_17935 := aux_lem_29634
  have h_step_16709 := aux_lem_29733
  have h_step_51366 := aux_lem_7125
  have h_step_5444 := aux_lem_15460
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
  have hN : 0 < N₁ * δ ! ^ (6 * g) := Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt b₀ :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  have h_step_29552 := h_step_52727 g M hM L y F ρ m m₀ a N₁ δ h_step_54353 hy0 hN₁ hBI
    (h_step_28045 τ hτ L i y hy F ρ hρ) aux_sym_4336 (hAlg τ hτ L i y hy h_step_45035 hζ F ρ hρ)
  refine h_step_23787 g L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (aux_sym_10374 g M) m y a (N₁ * δ ! ^ (6 * g)) _
    hy0 ha hN hb hm h_step_5457 h_step_29552 fun s => ?_
  obtain ⟨τ', σ, ε, κ, hτ', hε, aux_sym_5181, hκ, h_step_51422⟩ := hs s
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
  linarith

public theorem aux_lem_29628 : logSqrtDef_7 := by
  intro h_step_52727 h_step_23787 h_step_14141 L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g),
    fun M hM h_step_53786 τ hτ K _ _ i y hy hζ h_step_45035 F _ _ ρ hρ m hm h_step_5457 => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans h_step_53786
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans h_step_53786
  obtain ⟨hN₁, hb₀, h_step_49430, h_step_16022, h_step_37416, h_step_28045, h_step_7988⟩ := h₁ M hM hdvd
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, aux_sym_3246⟩ := h_step_49430 τ hτ K i y hy hζ h_step_45035
  have hclosed := hAlg g M hM hrel τ hτ K i y hy h_step_45035 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, ψ, h_step_44265, h_step_4356, hcomp⟩ :=
    aux_lem_20431 g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ h_step_45035 hclosed
  obtain ⟨m', h_step_40667, hcoeff, h_step_4221⟩ := aux_lem_24865 g K K₁ _ _ ψ hcomp m
  have hm' : m'.AuxNs315 := fun s => by
    rw [h_step_4221 s]
    exact hm _
  obtain ⟨hiff, h_step_7145⟩ := h_step_14141 g K K₁ _ _ ψ m m' hcomp h_step_40667 hcoeff h_step_4221
  have hy₁ : ringHomComplexDef_4 i₁ (matrixComplexDef_138 M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  have key := finrank_log_of_number_field_lem_4 h_step_52727 h_step_23787 hM hN₁ hb₀ h_step_16022 h_step_37416 h_step_28045 h_step_7988
    (hAlg g M hM hrel) τ hτ K₁ i₁ _ hy₁ hζ₁ h_step_4356 F₁ ρ₁ h_step_44265 (aux_sym_3246 F₁ ρ₁ h_step_44265) m' hm'
    (hiff.mpr h_step_5457)
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hn : (0 : ℝ) < finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 2 * logHeight (algebraMap K K₁ ∘ y) / finrank ℚ K₁ +
      Real.log ((N g M * (δ g M)! ^ (6 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) =
      2 * logHeight y / finrank ℚ K + (Real.log ((N g M * (δ g M)! ^ (6 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))) := by
    rw [aux_lem_19184 K K₁ _ y, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    field_simp
    ring
  exact h_step_7145 _ (hH ▸ key)

end aux_sym_5167.aux_sym_6953.AuxNs4886
